import EvmOpt.ProgSim

/-! `RETURNDATASIZE` as a two-gas constant: one identity call at entry fixes it for the whole run.
    The rewrite comes from an untrusted search with a certificate; `RetSize.check` decides. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

theorem ofNat_add (a b : Nat) : UInt256.ofNat a + UInt256.ofNat b = UInt256.ofNat (a + b) := by
  apply UInt256.ext_toNat
  rw [UInt256.toNat_add', UInt256.toNat_ofNat', UInt256.toNat_ofNat', UInt256.toNat_ofNat',
    ← Nat.add_mod]

theorem push_step {s : State} {e : Ext} {bs : List UInt8} {p c : Nat} (hr : Ready s)
    (hf : s.fork ≥ .Shanghai) (hb : bs.length ≤ 32) (hlen : s.stack.length < 1024)
    (hp : e.pc = UInt256.ofNat p) (hp' : p < 2 ^ 32)
    (hc : CodeAt e.code p (Instr.push bs).bytes) (hcost : (Instr.push bs).cost s.fork = c)
    (hg : c ≤ e.gas) :
    Step (e.put s) ({ e with pc := UInt256.ofNat (p + (bs.length + 1)), gas := e.gas - c }.put
      { s with stack := pushVal bs :: s.stack }) := by
  have hav : (Instr.push bs).toOp.availableInFork s.fork = true := by
    by_cases hne : bs = []
    · subst hne; revert hf; generalize s.fork = f; cases f <;> decide
    · have hm : min bs.length 32 = bs.length := Nat.min_eq_left hb
      simp [Instr.toOp, Operation.availableInFork, hm, hne]
  have hpn : e.pc.toNat = p := by
    rw [hp]; exact toNat_ofNat_lt (Nat.lt_trans hp' (by decide))
  refine PInstr.exec_step (i := .eff (.base (.push bs))) (ready_put hr)
    (show CodeAt e.code e.pc.toNat _ by rw [hpn]; exact hc) ?_
  have hx : (Instr.push bs).exec s.fork (e.put s) (e.put s).stack = some (pushVal bs :: s.stack) :=
    Instr.exec_eq_some.2 ⟨hav, by simp only [Instr.stackOp, hb, if_true]; rfl, by
      simp only [List.length_cons]; omega⟩
  show EffInstr.exec s.fork _ _ = _
  simp only [EffInstr.exec, EffInstr.effect, hx, hcost]
  rw [if_pos (show (EffInstr.base (.push bs)).toOp.availableInFork s.fork = true from hav),
    if_pos (show c ≤ (e.put s).gasAvailable from hg)]
  have hs' : (EffInstr.base (.push bs)).size = bs.length + 1 := by
    simp [EffInstr.size, EffInstr.bytes, Instr.bytes]
  have hpc : (e.put s).pc + UInt256.ofNat (bs.length + 1) = UInt256.ofNat (p + (bs.length + 1)) := by
    show e.pc + _ = _; rw [hp, ofNat_add]
  simp only [Option.map_some, hs', hpc]; rfl

/-- The code that makes the call, `kb` being the constant's bytes. -/
def primeCode (kb : List UInt8) : List UInt8 :=
  [0x5b, 0x5f, 0x5f] ++ (Instr.push kb).bytes ++ [0x5f, 0x60, 0x04, 0x5a, 0xfa, 0x50]

/-- Everything the entry sequence costs in a frame like `s`. -/
def primeGas (s : State) (K : UInt256) : Nat := callGas s K + 28

/-- `s` inside the entry sequence. -/
def entry (s : State) (e : Ext) (stk : List UInt256) (p g : Nat) : State :=
  { e with pc := UInt256.ofNat p, gas := g }.put { s with stack := stk }

theorem pc_nat {p : Nat} (h : p < 2 ^ 32) : (UInt256.ofNat p).toNat = p :=
  toNat_ofNat_lt (Nat.lt_trans h (by decide))

section
variable {s : State} {e : Ext} {p g : Nat}

theorem entry_push {stk : List UInt256} {bs : List UInt8} (hr : Ready s) (hf : s.fork ≥ .Shanghai)
    (hb : bs.length ≤ 32) (hlen : stk.length < 1024) (hp : p < 2 ^ 32)
    (hc : CodeAt e.code p (Instr.push bs).bytes) (c : Nat) (hcost : (Instr.push bs).cost s.fork = c)
    (hg : c ≤ g) : Step (entry s e stk p g)
      (entry s e (pushVal bs :: stk) (p + (bs.length + 1)) (g - c)) :=
  push_step (s := { s with stack := stk }) (e := { e with pc := UInt256.ofNat p, gas := g })
    ⟨hr.1, hr.2⟩ hf hb hlen rfl hp hc hcost hg

theorem entry_jump {T : Nat} (hr : Ready s) (hp : p < 2 ^ 32) (hT : T < 2 ^ 32)
    (hc : CodeAt e.code p [0x56]) (hv : Decode.isValidJumpDest e.code T = true) (hg : 8 ≤ g) :
    Step (entry s e [UInt256.ofNat T] p g) (entry s e [] T (g - 8)) := by
  refine PInstr.exec_step (i := .jump) ⟨hr.1, hr.2⟩
    (show CodeAt e.code (UInt256.ofNat p).toNat [0x56] by rw [pc_nat hp]; exact hc) ?_
  show (if Gas.baseCost s.fork .JUMP ≤ g ∧ ([] : List UInt256).length ≤ 1024 ∧
    Decode.isValidJumpDest e.code (UInt256.ofNat T).toNat = true then
    some { entry s e [UInt256.ofNat T] p g with
      stack := [], pc := UInt256.ofNat T, gasAvailable := g - Gas.baseCost s.fork .JUMP } else none) = _
  rw [cost_jump, pc_nat hT, if_pos ⟨hg, by simp, hv⟩]; rfl

theorem entry_jumpdest (hr : Ready s) (hp : p < 2 ^ 32) (hc : CodeAt e.code p [0x5b]) (hg : 1 ≤ g) :
    Step (entry s e [] p g) (entry s e [] (p + 1) (g - 1)) := by
  refine PInstr.exec_step (i := .jumpdest) ⟨hr.1, hr.2⟩
    (show CodeAt e.code (UInt256.ofNat p).toNat [0x5b] by rw [pc_nat hp]; exact hc) ?_
  have hj : ∀ f : Fork, Gas.baseCost f .JUMPDEST = 1 := by intro f; cases f <;> rfl
  show (if Gas.baseCost s.fork .JUMPDEST ≤ g ∧ ([] : List UInt256).length ≤ 1024 then
    some { entry s e [] p g with
      pc := UInt256.ofNat p + UInt256.ofNat 1, gasAvailable := g - Gas.baseCost s.fork .JUMPDEST }
    else none) = _
  rw [hj, if_pos ⟨hg, by simp⟩, ofNat_add]; rfl

theorem entry_pop {v : UInt256} (hr : Ready s) (hp : p < 2 ^ 32) (hc : CodeAt e.code p [0x50])
    (hg : 2 ≤ g) : Step (entry s e [v] p g) (entry s e [] (p + 1) (g - 2)) := by
  refine PInstr.exec_step (i := .eff (.base .pop)) ⟨hr.1, hr.2⟩
    (show CodeAt e.code (UInt256.ofNat p).toNat [0x50] by rw [pc_nat hp]; exact hc) ?_
  have hj : ∀ f : Fork, Instr.cost f .pop = 2 := by intro f; cases f <;> rfl
  have hav : ∀ f : Fork, (EffInstr.base .pop).toOp.availableInFork f = true := by
    intro f; cases f <;> rfl
  show EffInstr.exec s.fork (.base .pop) (entry s e [v] p g) = _
  have hx : Instr.exec s.fork (entry s e [v] p g) .pop [v] = some [] :=
    Instr.exec_eq_some.2 ⟨hav _, rfl, by simp⟩
  have hs : (entry s e [v] p g).stack = [v] := rfl
  simp only [EffInstr.exec, hav, if_true, EffInstr.effect, hs, hx, hj]
  rw [if_pos (show 2 ≤ (entry s e [v] p g).gasAvailable from hg)]
  show some { entry s e [] p (g - 2) with pc := UInt256.ofNat p + UInt256.ofNat 1 } = _
  rw [ofNat_add]; rfl

theorem entry_gas {stk : List UInt256} (hr : Ready s) (hp : p < 2 ^ 32)
    (hc : CodeAt e.code p [0x5a]) (hg : 2 ≤ g) (hl : stk.length < 1024) :
    Step (entry s e stk p g) (entry s e (UInt256.ofNat (g - 2) :: stk) (p + 1) (g - 2)) := by
  have hj : ∀ f : Fork, Gas.baseCost f .GAS = 2 := by intro f; cases f <;> rfl
  have hop : (entry s e stk p g).decodedOp = some .GAS :=
    decodedOp_byte (show CodeAt e.code (UInt256.ofNat p).toNat [0x5a] by rw [pc_nat hp]; exact hc)
      (by intro code p h h0; unfold Decode.decodeAt; rw [dif_pos h, h0]; rfl) rfl
  have := Step.running (s := entry s e stk p g) hr.1 hr.2
    (StepRunning.gas _ hop (by rw [hj]; exact hg) hl)
  rw [hj] at this
  have hpc : (entry s e stk p g).pc.succ = UInt256.ofNat (p + 1) := ofNat_add p 1
  rw [hpc] at this
  exact this
end

theorem staticcall_op {t : State} (hf : t.fork ≥ .Shanghai)
    (hc : CodeAt t.executionEnv.code t.pc.toNat [0xfa]) : t.decodedOp = some .STATICCALL :=
  decodedOp_byte hc (by intro code p h h0; unfold Decode.decodeAt; rw [dif_pos h, h0]; rfl)
    (by revert hf; generalize t.fork = f; cases f <;> decide)

/-- **The entry sequence**: `RETURNDATASIZE` becomes the constant, and nothing the program can
    otherwise see changes. -/
theorem prime_steps {s : State} {e : Ext} {tb kb : List UInt8} {T sl : Nat} (hr : Ready s)
    (hf : s.fork ≥ .Shanghai) (hst : s.stack = []) (hdep : s.executionEnv.depth < 1024)
    (hid : s.executionEnv.precompileConfig.disables Precompile.identityAddress = false)
    (hpc : e.pc = UInt256.ofNat 0) (htb : tb ≠ [] ∧ tb.length ≤ 32) (hT : pushVal tb = UInt256.ofNat T)
    (hT' : T + 100 < 2 ^ 32) (hc0 : CodeAt e.code 0 ((Instr.push tb).bytes ++ [0x56]))
    (hv : Decode.isValidJumpDest e.code T = true) (hc : CodeAt e.code T (primeCode kb))
    (hkb : kb ≠ [] ∧ kb.length ≤ 32) (hK : (pushVal kb).toNat ≤ 4096)
    (haw : e.aw = s.activeWords) (hacc : e.acc = s.substate.accessedAccounts)
    (hg : s.gasAvailable + sl + primeGas s (pushVal kb) ≤ e.gas) (hsl : 11 ≤ sl)
    (hg' : e.gas < 2 ^ 256) :
    ∃ e1 : Ext, Steps (e.put s) (e1.put s) ∧ e1.code = e.code ∧
      UInt256.ofNat e1.rd.size = pushVal kb ∧ s.activeWords.toNat ≤ e1.aw.toNat ∧
      e1.pc.toNat = T + (primeCode kb).length ∧ s.gasAvailable + sl ≤ e1.gas := by
  have hlb : ∀ bs : List UInt8, (Instr.push bs).bytes.length = bs.length + 1 := by
    intro bs; simp [Instr.bytes]
  have hlen : (primeCode kb).length = kb.length + 10 := by simp [primeCode, Instr.bytes]
  have hsplit : primeCode kb = [0x5b] ++ ((Instr.push []).bytes ++ ((Instr.push []).bytes ++
      ((Instr.push kb).bytes ++ ((Instr.push []).bytes ++ ((Instr.push [0x04]).bytes ++
        ([0x5a] ++ ([0xfa] ++ [0x50]))))))) := by simp [primeCode, Instr.bytes]
  rw [hsplit] at hc
  simp only [CodeAt.append, hlb, List.length_cons, List.length_nil, Nat.zero_add] at hc hc0
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  have p0 : ∀ f : Fork, (Instr.push []).cost f = 2 := by intro f; cases f <;> rfl
  have hv4 : pushVal [0x04] = UInt256.ofNat 4 := by rw [pushVal_eq]; rfl
  unfold primeGas at hg
  have h0 : e.put s = entry s e [] 0 e.gas := by
    unfold entry; rw [← hpc, ← hst]
  have a1 := entry_push (g := e.gas) (stk := []) hr hf htb.2 (by simp) (by decide) hc0.1 3
    (cost_push htb.1 htb.2) (by omega)
  rw [Nat.zero_add, hT] at a1
  have a2 := entry_jump (s := s) (g := e.gas - 3) hr (by omega) (by omega) hc0.2 hv (by omega)
  have a3 := entry_jumpdest (s := s) (g := e.gas - 3 - 8) hr (by omega) c0 (by omega)
  have a4 := entry_push (g := e.gas - 3 - 8 - 1) (stk := []) hr hf (by simp) (by simp) (by omega) c1 2
    (p0 _) (by omega)
  have a5 := entry_push (g := e.gas - 3 - 8 - 1 - 2) (stk := [pushVal []]) hr hf (by simp) (by simp)
    (by omega) c2 2 (p0 _) (by omega)
  have a6 := entry_push (g := e.gas - 3 - 8 - 1 - 2 - 2) (stk := [pushVal [], pushVal []]) hr hf hkb.2
    (by simp) (by omega) c3 3 (cost_push hkb.1 hkb.2) (by omega)
  have a7 := entry_push (g := e.gas - 3 - 8 - 1 - 2 - 2 - 3) (stk := [pushVal kb, pushVal [], pushVal []])
    hr hf (by simp) (by simp) (by omega) c4 2 (p0 _) (by omega)
  have a8 := entry_push (g := e.gas - 3 - 8 - 1 - 2 - 2 - 3 - 2)
    (stk := [pushVal [], pushVal kb, pushVal [], pushVal []]) hr hf (by simp) (by simp)
    (by omega) c5 3 (cost_push (by simp) (by simp)) (by omega)
  have a9 := entry_gas (s := s) (g := e.gas - 3 - 8 - 1 - 2 - 2 - 3 - 2 - 3)
    (stk := [pushVal [0x04], pushVal [], pushVal kb, pushVal [], pushVal []]) hr
    (by omega) c6 (by omega) (by simp)
  simp only [List.length_nil, List.length_cons, Nat.zero_add] at a4 a5 a6 a7 a8 a9 c7 c8
  generalize hG : e.gas - 3 - 8 - 1 - 2 - 2 - 3 - 2 - 3 - 2 = G at a9
  generalize hP : T + 1 + 1 + 1 + (kb.length + 1) + 1 + (1 + 1) + 1 = P at a9 c7 c8
  have hPT : P + 2 = T + (kb.length + 10) := by omega
  rw [hv4, pushVal_nil] at a8 a9
  rw [pushVal_nil] at a4 a5 a6 a7
  have hcg : ∀ stk p g, callGas (entry s e stk p g) (pushVal kb) = callGas s (pushVal kb) := by
    intro stk p g
    unfold callGas Gas.staticcallCommitted Gas.accountColdSurcharge Gas.delegationAccessCost
      Substate.isWarmAccount
    simp only [entry, Ext.put, haw, hacc]; rfl
  obtain ⟨out, acc, hout, hcall⟩ := call_steps
    (t := entry s e [UInt256.ofNat G, UInt256.ofNat 4, ⟨0⟩, pushVal kb, ⟨0⟩, ⟨0⟩] P G) (rest := []) (K := pushVal kb)
    (ga := UInt256.ofNat G) ⟨hr.1, hr.2⟩ hf hdep hid
    (staticcall_op hf (show CodeAt e.code (UInt256.ofNat P).toNat [0xfa] by
      rw [pc_nat (by omega)]; exact c7)) rfl (by simp) hK
    (by rw [toNat_ofNat_lt (by omega)]; exact Nat.le_refl _)
    (by rw [hcg]; show _ ≤ G; omega)
  rw [hcg] at hcall
  let e1 : Ext :=
    { e with
      rd := out, hr := out, acc := acc
      aw := (entry s e [] P G).activeWordsAfterUInt256_2 0 (pushVal kb).toNat 0 0 }
  have hp1 : (entry s e [UInt256.ofNat G, UInt256.ofNat 4, ⟨0⟩, pushVal kb, ⟨0⟩, ⟨0⟩] P G).pc +
      UInt256.ofNat 1 = UInt256.ofNat (P + 1) := ofNat_add P 1
  rw [hp1] at hcall
  have hcall' : Steps (entry s e [UInt256.ofNat G, UInt256.ofNat 4, ⟨0⟩, pushVal kb, ⟨0⟩, ⟨0⟩] P G)
    (entry s e1 [UInt256.ofNat 1] (P + 1) (G - callGas s (pushVal kb))) := hcall
  have a10 := entry_pop (s := s) (e := e1) (g := G - callGas s (pushVal kb)) (v := UInt256.ofNat 1) hr
    (p := P + 1) (by omega) c8 (by omega)
  refine ⟨{ e1 with pc := UInt256.ofNat (P + 1 + 1), gas := G - callGas s (pushVal kb) - 2 },
    ?_, rfl, ?_, ?_, ?_, ?_⟩
  · have hfin : Ext.put { e1 with pc := UInt256.ofNat (P + 1 + 1), gas := G - callGas s (pushVal kb) - 2 } s
        = entry s e1 [] (P + 1 + 1) (G - callGas s (pushVal kb) - 2) := by
      unfold entry; rw [← hst]
    rw [h0, hfin]
    exact .trans a1 (.trans a2 (.trans a3 (.trans a4 (.trans a5 (.trans a6 (.trans a7 (.trans a8
      (.trans a9 (steps_append hcall' (steps_one a10))))))))))
  · show UInt256.ofNat out.size = _
    rw [hout]; apply UInt256.ext_toNat; exact toNat_ofNat_lt (lt256 _)
  · have h1 := aw2_mono (s := s) (e := { e with pc := UInt256.ofNat P, gas := G })
      (by simp only [haw]; exact Nat.le_refl _) ⟨0⟩ (pushVal kb) ⟨0⟩ ⟨0⟩
    refine Nat.le_trans ?_ h1
    simp only [State.activeWordsAfterUInt256_2]
    rw [toNat_ofNat_lt (awAfter_lt (awAfter_lt (lt256 _) (lt256 _) (lt256 _)) (lt256 _) (lt256 _))]
    exact Nat.le_trans (awAfter_ge _ _ _) (awAfter_ge _ _ _)
  · show (UInt256.ofNat (P + 1 + 1)).toNat = _
    rw [pc_nat (by omega), hlen]; omega
  · show _ ≤ G - callGas s (pushVal kb) - 2; omega

/-- What the search hands over with a rewrite. -/
structure RetSize.Cert where
  target : List UInt8
  const : List UInt8
  table : Table
  layout : Layout

/-- Is `code'` a sound rewrite of `code`? -/
def RetSize.check (c : RetSize.Cert) (code code' : ByteArray) : Bool :=
  let T := (pushVal c.target).toNat
  progOk c.layout c.table (pushVal c.const) code code' &&
  (c.table.at 0).any (leStk []) &&
  decide ((c.target ≠ [] ∧ c.target.length ≤ 32) ∧ (c.const ≠ [] ∧ c.const.length ≤ 32) ∧
    (pushVal c.const).toNat ≤ 4096 ∧ T + 100 < 2 ^ 32 ∧ 11 ≤ c.layout.slack 0 ∧
    c.layout.slack 0 ≤ 11 ∧ c.layout.to 0 = T + (primeCode c.const).length ∧
    CodeAt code' 0 ((Instr.push c.target).bytes ++ [0x56]) ∧ CodeAt code' T (primeCode c.const)) &&
  Decode.isValidJumpDest code' T

/-- `s` at the start of a call to `code'` with `g` gas. -/
def startWith (s : State) (code' : ByteArray) (g : Nat) : State :=
  { s with executionEnv := { s.executionEnv with code := code' }, gasAvailable := g }

/-- **The rewrite is right.** Whenever the original, called with the state `s`, halts in `s'`
    (`STOP`, `RETURN`, `REVERT`, `INVALID` or a bad jump), the rewrite called with at least
    `primeGas + 11` more gas halts the same way, with the same output, storage, balances, logs and
    refunds, and with no less gas left. -/
theorem retsize_spec {c : RetSize.Cert} {code code' : ByteArray}
    (hchk : RetSize.check c code code' = true) {s s' : State} {g : Nat} (hr : Ready s)
    (hcode : s.executionEnv.code = code) (hpc : s.pc = UInt256.ofNat 0) (hst : s.stack = [])
    (hf : s.fork ≥ .Shanghai) (hdep : s.executionEnv.depth < 1024)
    (hid : s.executionEnv.precompileConfig.disables Precompile.identityAddress = false)
    (hg : s.gasAvailable + primeGas s (pushVal c.const) + 11 ≤ g) (hg' : g < 2 ^ 256)
    (hrun : PHalts s s') :
    ∃ t, Steps (startWith s code' g) t ∧ t.halt = s'.halt ∧
      ((∀ x, s'.halt ≠ .Exception x) → t.hReturn = s'.hReturn) ∧ t.accountMap = s'.accountMap ∧
      t.substate = { s'.substate with accessedAccounts := t.substate.accessedAccounts } ∧
      t.callStack = s'.callStack ∧ s'.gasAvailable ≤ t.gasAvailable := by
  simp only [RetSize.check, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hP, h0⟩, htb, hkb, hK, hT, hs1, hs2, hto, hc0, hc⟩, hv⟩ := hchk
  have hz : s.pc.toNat = 0 := by rw [hpc]; rfl
  have hk : Known c.table s := covers_known h0 hz (by rw [hst]; exact ⟨[], rfl, rfl, by simp⟩)
  let e : Ext := { code := code', rd := s.returnData, hr := s.hReturn, el := s.execLength,
                   acc := s.substate.accessedAccounts, aw := s.activeWords, gas := g, pc := s.pc }
  have hTv : pushVal c.target = UInt256.ofNat (pushVal c.target).toNat := by
    apply UInt256.ext_toNat; exact (toNat_ofNat_lt (lt256 _)).symm
  obtain ⟨e1, st, h1, h2, h3, h4, h5⟩ := prime_steps (s := s) (e := e) (sl := c.layout.slack 0) hr hf hst
    hdep hid hpc htb hTv hT hc0 hv hc hkb hK rfl rfl (by show _ ≤ g; omega) hs1 hg'
  obtain ⟨e2, st2, g1, g2, -⟩ := sim_halts hP (e := e1)
    ⟨hcode, h1, hr, hf, hk, h2, h3, by rw [h4, hz, hto], by rw [hz]; exact h5⟩ hrun
  exact ⟨e2.put s', steps_append st st2, rfl, g1, rfl, rfl, rfl, g2⟩

end EvmOpt
