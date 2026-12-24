import EvmOpt.EffRun

/-! Whole programs: evmopt's instructions plus control flow, run on raw bytecode. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

inductive PInstr
  | eff (x : EffInstr)
  | pc | jumpdest | jump | jumpi | stop | ret | revert | invalid
  deriving DecidableEq, Repr, Inhabited

namespace PInstr

def bytes : PInstr → List UInt8
  | eff x => x.bytes
  | pc => [0x58] | jumpdest => [0x5b] | jump => [0x56] | jumpi => [0x57]
  | stop => [0x00] | ret => [0xf3] | revert => [0xfd] | invalid => [0xfe]

def size (i : PInstr) : Nat := i.bytes.length

end PInstr

instance (code : ByteArray) (p : Nat) (bs : List UInt8) : Decidable (CodeAt code p bs) :=
  inferInstanceAs (Decidable (∀ i (h : i < bs.length), ∃ h' : p + i < code.size, code[p + i] = bs[i]))

/-- One non-halting instruction `i` at `s.pc`. -/
def PInstr.exec (i : PInstr) (s : State) : Option State :=
  match i with
  | eff x => x.exec s.fork s
  | pc =>
    if Gas.baseCost s.fork .PC ≤ s.gasAvailable ∧ s.stack.length < 1024 then
      some { s with stack := s.pc :: s.stack, pc := s.pc + UInt256.ofNat 1,
                    gasAvailable := s.gasAvailable - Gas.baseCost s.fork .PC }
    else none
  | jumpdest =>
    if Gas.baseCost s.fork .JUMPDEST ≤ s.gasAvailable ∧ s.stack.length ≤ 1024 then
      some { s with pc := s.pc + UInt256.ofNat 1,
                    gasAvailable := s.gasAvailable - Gas.baseCost s.fork .JUMPDEST }
    else none
  | jump => match s.stack with
    | dest :: rest =>
      if Gas.baseCost s.fork .JUMP ≤ s.gasAvailable ∧ rest.length ≤ 1024 ∧
          Decode.isValidJumpDest s.executionEnv.code dest.toNat = true then
        some { s with stack := rest, pc := dest,
                      gasAvailable := s.gasAvailable - Gas.baseCost s.fork .JUMP }
      else none
    | _ => none
  | jumpi => match s.stack with
    | dest :: cond :: rest =>
      if Gas.baseCost s.fork .JUMPI ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
        if UInt256.isTrue cond then
          if Decode.isValidJumpDest s.executionEnv.code dest.toNat = true then
            some { s with stack := rest, pc := dest,
                          gasAvailable := s.gasAvailable - Gas.baseCost s.fork .JUMPI }
          else none
        else some { s with stack := rest, pc := s.pc + UInt256.ofNat 1,
                           gasAvailable := s.gasAvailable - Gas.baseCost s.fork .JUMPI }
      else none
    | _ => none
  | _ => none

/-- A halting instruction, or a jump that aborts. -/
def PInstr.halt (i : PInstr) (s : State) : Option State :=
  match i, s.stack with
  | stop, _ => if s.stack.length ≤ 1024 then some { s with halt := .Success, hReturn := .empty } else none
  | ret, off :: size :: rest =>
    if Gas.returnTotal s off size ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        halt := .Returned, hReturn := MachineState.readPadded s.memory off.toNat size.toNat
        stack := rest, gasAvailable := s.gasAvailable - Gas.returnTotal s off size
        activeWords := s.activeWordsAfterUInt256 off.toNat size.toNat }
    else none
  | revert, off :: size :: rest =>
    if Operation.availableInFork .REVERT s.fork = true ∧
        Gas.revertTotal s off size ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        halt := .Reverted, hReturn := MachineState.readPadded s.memory off.toNat size.toNat
        stack := rest, gasAvailable := s.gasAvailable - Gas.revertTotal s off size
        activeWords := s.activeWordsAfterUInt256 off.toNat size.toNat }
    else none
  | invalid, _ =>
    if s.stack.length ≤ 1024 then some { s with halt := .Exception .InvalidInstruction } else none
  | jump, dest :: rest =>
    if Gas.baseCost s.fork .JUMP ≤ s.gasAvailable ∧ rest.length ≤ 1024 ∧
        Decode.isValidJumpDest s.executionEnv.code dest.toNat = false then
      some { s with halt := .Exception .BadJumpDestination }
    else none
  | jumpi, dest :: cond :: rest =>
    if Gas.baseCost s.fork .JUMPI ≤ s.gasAvailable ∧ rest.length ≤ 1024 ∧ UInt256.isTrue cond ∧
        Decode.isValidJumpDest s.executionEnv.code dest.toNat = false then
      some { s with halt := .Exception .BadJumpDestination }
    else none
  | _, _ => none

def ofByte (code : ByteArray) (p : Nat) (b : UInt8) : Option PInstr :=
  match b with
  | 0x58 => some .pc | 0x5b => some .jumpdest | 0x56 => some .jump | 0x57 => some .jumpi
  | 0x00 => some .stop | 0xf3 => some .ret | 0xfd => some .revert | 0xfe => some .invalid
  | 0x50 => some (.eff (.base .pop))
  | _ =>
    let n := b.toNat
    if 0x5f ≤ n ∧ n ≤ 0x7f then
      some (.eff (.base (.push ((code.extract (p + 1) (p + 1 + (n - 0x5f))).toList))))
    else if 0x80 ≤ n ∧ n ≤ 0x8f then some (.eff (.base (.dup (Fin.ofNat 16 (n - 0x80)))))
    else if 0x90 ≤ n ∧ n ≤ 0x9f then some (.eff (.base (.swap (Fin.ofNat 16 (n - 0x90)))))
    else
      ((allOps.map PInstr.eff).find? (·.bytes == [b]))
where
  allOps : List EffInstr :=
    ([.ADD, .MUL, .SUB, .DIV, .SDIV, .MOD, .SMOD, .ADDMOD, .MULMOD, .SIGNEXTEND, .LT, .GT, .SLT,
      .SGT, .EQ, .ISZERO, .AND, .OR, .XOR, .NOT, .BYTE, .SHL, .SHR, .SAR, .CLZ].map
        (.base ∘ .op)) ++
    ([.ADDRESS, .ORIGIN, .CALLER, .CALLVALUE, .CALLDATALOAD, .CALLDATASIZE, .GASPRICE,
      .RETURNDATASIZE, .BLOCKHASH, .COINBASE, .TIMESTAMP, .NUMBER, .PREVRANDAO, .GASLIMIT, .CHAINID,
      .SELFBALANCE, .BASEFEE].map (.base ∘ .env)) ++
    ([.MLOAD, .MSTORE, .MSTORE8, .SLOAD, .SSTORE, .TLOAD, .TSTORE, .KECCAK256, .CALLDATACOPY,
      .CODECOPY, .MCOPY, .LOG 0, .LOG 1, .LOG 2, .LOG 3, .LOG 4].map .mem)

/-- The instruction at `p`; `none` if it is not modelled or its immediate is cut off. -/
def decodeP (code : ByteArray) (p : Nat) : Option PInstr :=
  if h : p < code.size then
    (ofByte code p code[p]).filter fun i => decide (CodeAt code p i.bytes)
  else none

theorem decodeP_codeAt {code : ByteArray} {p : Nat} {i : PInstr} (h : decodeP code p = some i) :
    CodeAt code p i.bytes ∧ p < code.size := by
  unfold decodeP at h
  split at h <;> try contradiction
  next hp => exact ⟨by simpa using (Option.filter_eq_some_iff.1 h).2, hp⟩

/-- `i` is the instruction at `s.pc`, and takes `s` to `s'`. -/
def PStep (i : PInstr) (s s' : State) : Prop :=
  decodeP s.executionEnv.code s.pc.toNat = some i ∧ i.exec s = some s'

inductive PRun : State → State → Prop
  | refl (s) : PRun s s
  | step {i s s1 s2} : PStep i s s1 → PRun s1 s2 → PRun s s2

theorem decodedOp_byte {s : State} {b : UInt8} {op : Operation}
    (hc : CodeAt s.executionEnv.code s.pc.toNat [b])
    (hd : ∀ (code : ByteArray) (p : Nat) (h : p < code.size), code[p] = b →
      Decode.decodeAt code p = some (op, none))
    (ha : op.availableInFork s.fork = true) : s.decodedOp = some op := by
  obtain ⟨hpc, h0⟩ := hc 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hpc h0
  simp [State.decodedOp, State.decoded, hd _ _ hpc h0, ha]

set_option hygiene false in
local macro "ctl" : tactic => `(tactic| (
  refine decodedOp_byte hc ?_ ?_
  · intro code p h h0; unfold Decode.decodeAt; rw [dif_pos h, h0]; rfl
  · first | assumption | rfl | simp [Operation.availableInFork]))

theorem PInstr.exec_step {i : PInstr} {s s' : State} (hr : Ready s)
    (hc : CodeAt s.executionEnv.code s.pc.toNat i.bytes) (hx : i.exec s = some s') : Step s s' := by
  cases i with
  | eff x => exact EffInstr.exec_step hr hc hx
  | pc =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next h => 
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.pc s (by ctl) h.1 h.2)
  | jumpdest =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next h => 
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.jumpdest s (by ctl) h.1
      (by simp [Operation.pushArity, Operation.popArity]; exact h.2))
  | jump =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dest rest hs =>
    split at hx <;> try contradiction
    next h => 
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.jump s dest rest (by ctl) h.1 hs h.2.2
      (by simp [hs, Operation.pushArity, Operation.popArity]; omega))
  | jumpi =>
    simp only [PInstr.exec] at hx
    split at hx <;> try contradiction
    next dest cond rest hs =>
    split at hx <;> try contradiction
    next h => 
    split at hx
    · next ht =>
      split at hx <;> try contradiction
      next hv =>
      simp only [Option.some.injEq] at hx; subst hx
      exact Step.running hr.running hr.notPrecompile (StepRunning.jumpi_taken s dest cond rest (by ctl)
        h.1 hs ht hv (by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · next ht =>
      simp only [Option.some.injEq] at hx; subst hx
      exact Step.running hr.running hr.notPrecompile (StepRunning.jumpi_notTaken s dest cond rest
        (by ctl) h.1 hs ht (by simp [hs, Operation.pushArity, Operation.popArity]; omega))
  | stop => cases hx
  | ret => cases hx
  | revert => cases hx
  | invalid => cases hx

theorem PStep.step {i : PInstr} {s s' : State} (hr : Ready s) (h : PStep i s s') : Step s s' :=
  i.exec_step hr (decodeP_codeAt h.1).1 h.2

theorem PInstr.halt_step {i : PInstr} {s s' : State} (hr : Ready s)
    (hc : CodeAt s.executionEnv.code s.pc.toNat i.bytes) (hx : i.halt s = some s') : Step s s' := by
  cases i with
  | stop =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.stop s (by ctl)
      (by simp [Operation.pushArity, Operation.popArity]; exact h))
  | ret =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next heq hs =>
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.return_ s _ _ _ (by ctl) hs h.1
      (by simp [hs, Operation.pushArity, Operation.popArity]; omega))
  | revert =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next heq hs =>
    split at hx <;> try contradiction
    next h =>
    obtain ⟨ha, hg, hl⟩ := h
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.revert s _ _ _ (by ctl) hs hg
      (by simp [hs, Operation.pushArity, Operation.popArity]; omega))
  | eff _ => simp [PInstr.halt] at hx
  | pc => simp [PInstr.halt] at hx
  | jumpdest => simp [PInstr.halt] at hx
  | invalid =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.invalidOpcode s (by ctl)
      (by simp [Operation.pushArity, Operation.popArity]; exact h))
  | jump =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next hs =>
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.jumpBadDest s _ _ (by ctl)
      (by simp [hs, Operation.pushArity, Operation.popArity]; omega) h.1 hs h.2.2)
  | jumpi =>
    simp only [PInstr.halt] at hx
    split at hx <;> try contradiction
    next hs =>
    split at hx <;> try contradiction
    next h =>
    simp only [Option.some.injEq] at hx; subst hx
    exact Step.running hr.running hr.notPrecompile (StepRunning.jumpiBadDest s _ _ _ (by ctl)
      (by simp [hs, Operation.pushArity, Operation.popArity]; omega) h.1 hs h.2.2.1 h.2.2.2)

end EvmOpt
