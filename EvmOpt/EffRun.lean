import EvmOpt.Step

/-! Blocks with memory, storage and KECCAK256. The block state is the full frame
    `State`; each operation updates exactly the fields its `StepRunning` rule updates,
    including the dynamic gas, while `pc` is advanced separately. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

inductive MemOp
  | MLOAD | MSTORE | MSTORE8 | SLOAD | SSTORE | TLOAD | TSTORE | KECCAK256
  | CALLDATACOPY | CODECOPY | MCOPY | LOG (n : Fin 5)
  deriving DecidableEq, Repr, Inhabited, Ord, Hashable

namespace MemOp

def toOp : MemOp → Operation
  | MLOAD => .MLOAD | MSTORE => .MSTORE | MSTORE8 => .MSTORE8 | SLOAD => .SLOAD
  | SSTORE => .SSTORE | TLOAD => .TLOAD | TSTORE => .TSTORE | KECCAK256 => .KECCAK256
  | CALLDATACOPY => .CALLDATACOPY | CODECOPY => .CODECOPY | MCOPY => .MCOPY | LOG n => .Log ⟨n⟩

def byte : MemOp → UInt8
  | MLOAD => 0x51 | MSTORE => 0x52 | MSTORE8 => 0x53 | SLOAD => 0x54 | SSTORE => 0x55
  | TLOAD => 0x5c | TSTORE => 0x5d | KECCAK256 => 0x20
  | CALLDATACOPY => 0x37 | CODECOPY => 0x39 | MCOPY => 0x5e | LOG n => 0xa0 + UInt8.ofNat n.val

/-- Effect on the frame, minus `pc`; `none` on underflow, overflow, out of gas or a
    static-context violation. -/
def exec (m : MemOp) (s : State) : Option State :=
  match m, s.stack with
  | MLOAD, off :: rest =>
    if Gas.mloadTotal s off ≤ s.gasAvailable ∧ rest.length + 1 ≤ 1024 then
      some { s with
        stack := MachineState.readWord s.memory off.toNat :: rest
        gasAvailable := s.gasAvailable - Gas.mloadTotal s off
        activeWords := s.activeWordsAfterUInt256 off.toNat 32 }
    else none
  | MSTORE, off :: v :: rest =>
    if Gas.mstoreTotal s off ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.mstoreTotal s off
        memory := MachineState.writeBytes s.memory (Data.Bytes.natToBytesPadded v.toNat 32)
          off.toNat
        activeWords := s.activeWordsAfterUInt256 off.toNat 32 }
    else none
  | MSTORE8, off :: v :: rest =>
    if Gas.mstore8Total s off ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.mstore8Total s off
        memory := MachineState.writeBytes s.memory (ByteArray.mk #[UInt8.ofNat (v.toNat % 256)])
          off.toNat
        activeWords := s.activeWordsAfterUInt256 off.toNat 1 }
    else none
  | SLOAD, key :: rest =>
    if Gas.sloadTotal s key ≤ s.gasAvailable ∧ rest.length + 1 ≤ 1024 then
      some { s with
        stack := ((s.accountMap s.executionEnv.address).storage key) :: rest
        gasAvailable := s.gasAvailable - Gas.sloadTotal s key
        substate := s.substate.addAccessedStorageKey (s.executionEnv.address, key) }
    else none
  | SSTORE, key :: v :: rest =>
    if s.executionEnv.permitStateMutation = true ∧
        Gas.sstoreSentry s.fork (s.gasAvailable - Gas.baseCost s.fork .SSTORE) = false ∧
        Gas.sstoreTotal s key v ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.sstoreTotal s key v
        accountMap := s.accountMap.set s.executionEnv.address
          { s.accountMap s.executionEnv.address with
              storage := (s.accountMap s.executionEnv.address).storage.set key v }
        substate :=
          { s.substate.addAccessedStorageKey (s.executionEnv.address, key) with
              refundBalance :=
                let δ := Gas.sstoreRefund s.fork
                           (s.substate.originalStorage s.executionEnv.address key)
                           ((s.accountMap s.executionEnv.address).storage key) v
                let rb : Int := (s.substate.refundBalance.toNat : Int) + δ
                UInt256.ofNat (if rb < 0 then 0 else rb.toNat) } }
    else none
  | TLOAD, key :: rest =>
    if Gas.baseCost s.fork .TLOAD ≤ s.gasAvailable ∧ rest.length + 1 ≤ 1024 then
      some { s with
        stack := ((s.accountMap s.executionEnv.address).tstorage key) :: rest
        gasAvailable := s.gasAvailable - Gas.baseCost s.fork .TLOAD }
    else none
  | TSTORE, key :: v :: rest =>
    if s.executionEnv.permitStateMutation = true ∧ Gas.baseCost s.fork .TSTORE ≤ s.gasAvailable
      ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.baseCost s.fork .TSTORE
        accountMap := s.accountMap.set s.executionEnv.address
          { s.accountMap s.executionEnv.address with
              tstorage := (s.accountMap s.executionEnv.address).tstorage.set key v } }
    else none
  | KECCAK256, off :: size :: rest =>
    if Gas.keccakTotal s off size ≤ s.gasAvailable ∧ rest.length + 1 ≤ 1024 then
      some { s with
        stack := EvmSemantics.keccak256 (MachineState.readPadded s.memory off.toNat size.toNat)
          :: rest
        gasAvailable := s.gasAvailable - Gas.keccakTotal s off size
        activeWords := s.activeWordsAfterUInt256 off.toNat size.toNat }
    else none
  | CALLDATACOPY, dst :: src :: sz :: rest =>
    if Gas.calldatacopyTotal s dst sz ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.calldatacopyTotal s dst sz
        activeWords := s.activeWordsAfterUInt256 dst.toNat sz.toNat
        memory := MachineState.writeBytes s.memory
          (MachineState.readPadded s.executionEnv.calldata src.toNat sz.toNat) dst.toNat }
    else none
  | CODECOPY, dst :: src :: sz :: rest =>
    if Gas.codecopyTotal s dst sz ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.codecopyTotal s dst sz
        activeWords := s.activeWordsAfterUInt256 dst.toNat sz.toNat
        memory := MachineState.writeBytes s.memory
          (MachineState.readPadded s.executionEnv.code src.toNat sz.toNat) dst.toNat }
    else none
  | MCOPY, dst :: src :: sz :: rest =>
    if Gas.mcopyTotal s dst src sz ≤ s.gasAvailable ∧ rest.length ≤ 1024 then
      some { s with
        stack := rest
        gasAvailable := s.gasAvailable - Gas.mcopyTotal s dst src sz
        memory := MachineState.writeBytes s.memory
          (MachineState.readPadded s.memory src.toNat sz.toNat) dst.toNat
        activeWords := s.activeWordsAfterUInt256_2 dst.toNat sz.toNat src.toNat sz.toNat }
    else none
  | LOG n, off :: size :: rest =>
    if s.executionEnv.permitStateMutation = true ∧ n.val ≤ rest.length ∧
        Gas.logTotal s n off size ≤ s.gasAvailable ∧ (rest.drop n.val).length ≤ 1024 then
      some { s with
        stack := rest.drop n.val
        gasAvailable := s.gasAvailable - Gas.logTotal s n off size
        activeWords := s.activeWordsAfterUInt256 off.toNat size.toNat
        substate := s.substate.appendLog
          { address := s.executionEnv.address
            topics := (rest.take n.val).toArray
            data := MachineState.readPadded s.memory off.toNat size.toNat } }
    else none
  | _, _ => none

end MemOp

/-- `tag k` is an assembler-provided constant (`PUSH [tag] k` and friends): symbolic only;
    it must be assembled into a real PUSH before it can run. -/
inductive EffInstr
  | base (i : Instr)
  | mem (m : MemOp)
  | tag (k : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev EffBlock := List EffInstr

namespace EffInstr

def toOp : EffInstr → Operation
  | base i => i.toOp
  | mem m => m.toOp
  | tag _ => .Push ⟨2⟩

/-- For `tag`, a size estimate (the assembler typically emits PUSH2). -/
def bytes : EffInstr → List UInt8
  | base i => i.bytes
  | mem m => [m.byte]
  | tag _ => [0x61, 0, 0]

def size (x : EffInstr) : Nat := x.bytes.length

/-- Effect on the frame without the pc advance. -/
def effect (f : Fork) (x : EffInstr) (s : State) : Option State :=
  match x with
  | base i =>
    match i.exec f s s.stack with
    | some stk =>
      if i.cost f ≤ s.gasAvailable then
        some { s with stack := stk, gasAvailable := s.gasAvailable - i.cost f }
      else none
    | none => none
  | mem m => m.exec s
  | tag _ => none

/-- One instruction: its effect, then `pc` past it. -/
def exec (f : Fork) (x : EffInstr) (s : State) : Option State :=
  if x.toOp.availableInFork f then
    (x.effect f s).map fun s' => { s' with pc := s.pc + UInt256.ofNat x.size }
  else none

end EffInstr

def EffBlock.run (f : Fork) : EffBlock → State → Option State
  | [], s => some s
  | x :: b, s => (x.exec f s).bind (EffBlock.run f b)

def EffBlock.encode (b : EffBlock) : List UInt8 := b.flatMap EffInstr.bytes

theorem opcodeOf_mem (m : MemOp) : Decode.opcodeOf m.byte = some m.toOp := by
  cases m with
  | LOG n => revert n; decide
  | _ => rfl

theorem decodedOp_mem {s : State} {m : MemOp}
    (hc : CodeAt s.executionEnv.code s.pc.toNat [m.byte])
    (ha : m.toOp.availableInFork s.fork = true) : s.decodedOp = some m.toOp := by
  obtain ⟨hpc, h0⟩ := hc 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hpc h0
  have hd : Decode.decodeAt s.executionEnv.code s.pc.toNat = some (m.toOp, none) := by
    unfold Decode.decodeAt
    rw [dif_pos hpc, h0, opcodeOf_mem]
    cases m <;> rfl
  simp [State.decodedOp, State.decoded, hd, ha]

set_option hygiene false in
local macro "memcase" : tactic => `(tactic| (
  simp only [MemOp.exec, hs] at hx
  split at hx <;> try contradiction
  rename_i hcond
  simp only [Option.some.injEq] at hx
  subst hx))

theorem EffInstr.exec_step {s s' : State} {x : EffInstr} (hr : Ready s)
    (hc : CodeAt s.executionEnv.code s.pc.toNat x.bytes)
    (hx : x.exec s.fork s = some s') : Step s s' := by
  unfold EffInstr.exec at hx
  split at hx <;> try contradiction
  next ha =>
  obtain ⟨s1, he, rfl⟩ := Option.map_eq_some_iff.1 hx
  clear hx
  have hx := he
  cases x with
  | base i =>
    simp only [EffInstr.effect] at hx
    split at hx <;> try contradiction
    next stk hi =>
    split at hx <;> try contradiction
    next hg =>
    simp only [Option.some.injEq] at hx
    subst hx
    exact Instr.exec_step hr hc hg hi
  | tag _ => simp [EffInstr.effect] at hx
  | mem m =>
    simp only [EffInstr.effect] at hx
    have hop := decodedOp_mem hc ha
    cases m <;> simp only [EffInstr.size, EffInstr.bytes, List.length_cons,
      List.length_nil, Nat.zero_add]
    · rcases hs : s.stack with _ | ⟨off, rest⟩
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.mload (s := s) (offset := off)
        (rest := rest) (h_op := hop) (h_stack := hs) (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨off, _ | ⟨v, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.mstore (s := s) (offset := off)
        (value := v) (rest := rest) (h_op := hop) (h_stack := hs) (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨off, _ | ⟨v, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.mstore8 (s := s) (offset := off)
        (value := v) (rest := rest) (h_op := hop) (h_stack := hs) (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨key, rest⟩
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.sload (s := s) (key := key)
        (rest := rest) (h_op := hop) (h_stack := hs) (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨key, _ | ⟨v, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.sstore (s := s) (key := key)
        (value := v) (rest := rest) (h_op := hop) (h_perm := hcond.1) (h_stack := hs)
        (h_sentry := hcond.2.1) (h_gas := hcond.2.2.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨key, rest⟩
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.tload (s := s) (key := key)
        (rest := rest) (h_op := hop) (h_stack := hs) (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨key, _ | ⟨v, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.tstore (s := s) (key := key)
        (value := v) (rest := rest) (h_op := hop) (h_perm := hcond.1) (h_stack := hs)
        (h_gas := hcond.2.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨off, _ | ⟨sz, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.keccak256 (s := s)
        (offset := off) (size := sz) (rest := rest) (h_op := hop) (h_stack := hs)
        (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨dst, _ | ⟨src, _ | ⟨sz, rest⟩⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.calldatacopy (s := s)
        (destOff := dst) (srcOff := src) (sz := sz) (rest := rest) (h_op := hop) (h_stack := hs)
        (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨dst, _ | ⟨src, _ | ⟨sz, rest⟩⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.codecopy (s := s)
        (destOff := dst) (srcOff := src) (sz := sz) (rest := rest) (h_op := hop) (h_stack := hs)
        (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rcases hs : s.stack with _ | ⟨dst, _ | ⟨src, _ | ⟨sz, rest⟩⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      exact Step.running hr.running hr.notPrecompile (StepRunning.mcopy (s := s)
        (destOff := dst) (srcOff := src) (sz := sz) (rest := rest) (h_op := hop) (h_stack := hs)
        (h_gas := hcond.1)
        (h_cap := by simp [hs, Operation.pushArity, Operation.popArity]; omega))
    · rename_i n
      rcases hs : s.stack with _ | ⟨off, _ | ⟨sz, rest⟩⟩
      · simp [MemOp.exec, hs] at hx
      · simp [MemOp.exec, hs] at hx
      memcase
      obtain ⟨hperm, hn, hgas, hcap⟩ := hcond
      exact Step.running hr.running hr.notPrecompile (StepRunning.log (s := s) (n := n)
        (offset := off) (size := sz) (topics := rest.take n.val) (rest := rest.drop n.val)
        (h_op := hop) (h_perm := hperm) (h_topics_n := by simp [hn])
        (h_stack := by simp [hs]) (h_gas := hgas)
        (h_cap := by
          simp only [List.length_drop] at hcap
          simp [hs, Operation.pushArity, Operation.popArity]; omega))

theorem effect_preserves {f : Fork} {x : EffInstr} {s s1 : State} (h : x.effect f s = some s1) :
    s1.halt = s.halt ∧ s1.executionEnv = s.executionEnv := by
  cases x with
  | base i =>
    simp only [EffInstr.effect] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | tag _ => simp [EffInstr.effect] at h
  | mem m =>
    simp only [EffInstr.effect, MemOp.exec] at h
    split at h <;> (try contradiction) <;> (split at h <;> try contradiction) <;>
      (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩)

theorem EffBlock.encode_cons (x : EffInstr) (b : EffBlock) : EffBlock.encode
    (x :: b) = x.bytes ++ EffBlock.encode b := by
  simp [EffBlock.encode]

/-- **Concrete semantics agree with the spec.** If the code at `pc` is `b` and `EffBlock.run` succeeds, the
    specification executes `b` to exactly `EffBlock.run`'s final state. -/
theorem EffBlock.run_spec (b : EffBlock) : ∀ (s s' : State), Ready s →
    CodeAt s.executionEnv.code s.pc.toNat (EffBlock.encode b) →
    s.pc.toNat + (EffBlock.encode b).length < UInt256.size →
    EffBlock.run s.fork b s = some s' → Steps s s' := by
  induction b with
  | nil => intro s s' _ _ _ h; simp [EffBlock.run] at h; subst h; exact Steps.refl _
  | cons x b ih =>
    intro s s' hr hc hpc h
    simp only [EffBlock.run, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    rw [EffBlock.encode_cons] at hc hpc
    rw [List.length_append] at hpc
    obtain ⟨hcx, hcb⟩ := CodeAt.append.1 hc
    have hstep := EffInstr.exec_step hr hcx h1
    unfold EffInstr.exec at h1
    split at h1 <;> try contradiction
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨hhalt, henv⟩ := effect_preserves he
    have hpc1 : (s.pc + UInt256.ofNat x.size).toNat = s.pc.toNat + x.size :=
      toNat_pc_add (by unfold EffInstr.size; omega)
    refine Steps.trans hstep (ih _ s' ⟨?_, ?_⟩ ?_ ?_ ?_)
    · simpa [hhalt] using hr.running
    · simpa [henv] using hr.notPrecompile
    · simp only [henv]; rw [hpc1]; exact hcb
    · simp only; rw [hpc1]; unfold EffInstr.size; omega
    · have hf : ({ e with pc := s.pc + UInt256.ofNat x.size } : State).fork = s.fork := by
        simp [State.fork, henv]
      rw [hf]; exact h2

end EvmOpt
