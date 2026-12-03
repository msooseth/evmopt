import EvmOpt.EffLift

/-! The checker and its soundness. Asm blocks may contain `EffInstr.tag k`, which the
    assembler replaces by `PUSH (ρ k)`; `EffBlock.check` treats tags as opaque atoms, and its
    acceptance implies that the assembled blocks agree for every assignment `ρ`. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

def normE (E : List (MemOp × List Term)) : List (MemOp × List Term) :=
  E.map fun e => (e.1, e.2.map norm)

/-- The offset of an MSTORE to a constant address. -/
def constStore : MemOp × List Term → Option UInt256
  | (.MSTORE, [.const a, _]) => some a
  | _ => none

/-- Two MSTOREs to constant addresses whose 32-byte ranges are disjoint: they commute. -/
def storesCommute (e f : MemOp × List Term) : Bool :=
  match constStore e, constStore f with
  | some a, some b => decide (a.toNat + 32 ≤ b.toNat) || decide (b.toNat + 32 ≤ a.toNat)
  | _, _ => false

/-- The effect lists (normalised) agree up to swapping adjacent commuting stores, and at every
    gas-dependent effect (SSTORE) the candidate has spent no more static gas. -/
def effMatch : List (MemOp × List Term) → List (MemOp × List Term) → List Nat → List Nat → Bool
  | e :: E, e' :: E', g :: G, g' :: G' =>
    (e == e' && (!e.1.gasDep || decide (g' ≤ g)) && effMatch E E' G G') ||
    (match E, E', G, G' with
     | f :: E, f' :: E', _ :: G, _ :: G' =>
       e == f' && f == e' && storesCommute e f && effMatch E E' G G'
     | _, _, _, _ => false)
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- Accepts `b'` only if it has the same effects (normalised arguments) in the same order up to
    swapping commuting stores, the same normalised stack result, no deeper reads, no less
    stack room, no more stack-instruction gas, and none more before any SSTORE. -/
def EffBlock.check (f : Fork) (b b' : EffBlock) : Bool :=
  match EffBlock.lift f b, EffBlock.lift f b' with
  | some X, some X' =>
    effMatch (normE X.E) (normE X'.E) X.G X'.G && decide (X'.S.d ≤ X.S.d) &&
    decide (X.S.slack + ((X.S.d : Int) - X'.S.d) ≤ X'.S.slack) && decide (X'.sc ≤ X.sc) &&
    (X.S.ts.map norm == (X'.S.ts ++ vars X'.S.d (X.S.d - X'.S.d)).map norm)
  | _, _ => false

/-- A stack-only block is an effect block without effects; one checker serves both. -/
def StackBlock.check (f : Fork) (b b' : StackBlock) : Bool :=
  EffBlock.check f (b.map .base) (b'.map .base)

theorem conc_eq_of_norm {ρ : Ctx} {S S' : SState} (hd : S'.d ≤ S.d) (hl : S.d ≤ ρ.stk.length)
    (hts : S.ts.map norm = (S'.ts ++ vars S'.d (S.d - S'.d)).map norm) :
    conc ρ S' = conc ρ S := by
  have hv := vars_eval ρ S'.d (S.d - S'.d) (by omega)
  simp only [conc]
  have hdrop : ρ.stk.drop S'.d = (ρ.stk.drop S'.d).take (S.d - S'.d) ++ ρ.stk.drop S.d := by
    conv => lhs; rw [← List.take_append_drop (S.d - S'.d) (ρ.stk.drop S'.d)]
    rw [List.drop_drop]; congr 2; omega
  rw [hdrop, ← hv, ← List.append_assoc, ← List.map_append, eval_eq_of_norm_eq hts]

def EffInstr.assemble (ρ : Nat → List UInt8) : EffInstr → EffInstr
  | .tag k => .base (.push (ρ k))
  | x => x

def assemble (ρ : Nat → List UInt8) (b : EffBlock) : EffBlock := b.map (EffInstr.assemble ρ)

/-- Tag values: what the assembled PUSH pushes. -/
def tagVal (ρ : Nat → List UInt8) (k : Nat) : UInt256 := pushVal (ρ k)

def Term.subst (v : Nat → UInt256) : Term → Term
  | .app1 o a => .app1 o (a.subst v)
  | .app2 o a b => .app2 o (a.subst v) (b.subst v)
  | .app3 o a b c => .app3 o (a.subst v) (b.subst v) (c.subst v)
  | .env1 e a => .env1 e (a.subst v)
  | .tag k => .const (v k)
  | t => t

theorem Term.eval_subst (v : Nat → UInt256) (ρ : Ctx) :
    ∀ t : Term, (t.subst v).eval ρ = t.eval { ρ with tags := v }
  | .var _ => rfl
  | .const _ => rfl
  | .env0 _ => rfl
  | .eff _ => rfl
  | .tag _ => rfl
  | .app1 o a => by simp only [Term.subst, Term.eval, eval_subst v ρ a]
  | .env1 e a => by simp only [Term.subst, Term.eval, eval_subst v ρ a]
  | .app2 o a b => by simp only [Term.subst, Term.eval, eval_subst v ρ a, eval_subst v ρ b]
  | .app3 o a b c => by
    simp only [Term.subst, Term.eval, eval_subst v ρ a, eval_subst v ρ b, eval_subst v ρ c]

def SState.subst (v : Nat → UInt256) (S : SState) : SState :=
  { S with ts := S.ts.map (Term.subst v) }

def EffSState.subst (v : Nat → UInt256) (X : EffSState) : EffSState :=
  { X with S := X.S.subst v, E := X.E.map fun e => (e.1, e.2.map (Term.subst v)) }

theorem vars_subst (v : Nat → UInt256) (a n : Nat) : (vars a n).map (Term.subst v) = vars a n := by
  simp [vars, Term.subst]

theorem ensure_subst (v : Nat → UInt256) (k : Nat) (S : SState) :
    ensure k (S.subst v) = (ensure k S).subst v := by
  simp [ensure, SState.subst, vars_subst]

theorem mkApp_subst (v : Nat → UInt256) (o : ArithOp) (ts : List Term) :
    mkApp o (ts.map (Term.subst v)) = (mkApp o ts).subst v := by
  unfold mkApp
  rcases ArithOp.arity_cases o with h | h | h <;>
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, ts⟩⟩⟩ <;> simp [h, Term.subst]

theorem mkEnv_subst (v : Nat → UInt256) (e : EnvOp) (ts : List Term) :
    mkEnv e (ts.map (Term.subst v)) = (mkEnv e ts).subst v := by
  unfold mkEnv
  have : e.arity = 0 ∨ e.arity = 1 := by cases e <;> simp [EnvOp.arity]
  rcases this with h | h <;> rcases ts with _ | ⟨a, ts⟩ <;> simp [h, Term.subst]

theorem sym_subst (v : Nat → UInt256) (i : Instr) (ts : List Term) :
    i.sym (ts.map (Term.subst v)) = (i.sym ts).map (Term.subst v) := by
  cases i with
  | push bs => simp [Instr.sym, Term.subst]
  | dup n =>
    simp only [Instr.sym, List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[n.val]? <;> simp [Term.subst]
  | swap n =>
    simp only [Instr.sym]
    rw [exchange_map]
    cases ts.exchange 0 (n.val + 1) <;> simp
  | pop => simp [Instr.sym, List.map_tail]
  | op o => simp [Instr.sym, mkApp_subst, List.map_drop]
  | env e => simp [Instr.sym, mkEnv_subst, List.map_drop]

theorem sstep_subst (v : Nat → UInt256) (i : Instr) (S : SState) :
    Instr.sstep i (S.subst v) = (Instr.sstep i S).subst v := by
  simp only [Instr.sstep]
  rw [ensure_subst]
  simp only [SState.subst, sym_subst, List.length_map]

theorem EffInstr.sstep_assemble (f : Fork) (ρ : Nat → List UInt8)
    (hρ : ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32) (x : EffInstr)
    (X : EffSState) : EffInstr.sstep f (x.assemble ρ) (X.subst (tagVal ρ)) =
    (EffInstr.sstep f x X).map (·.subst (tagVal ρ)) := by
  cases x with
  | base i =>
    simp only [EffInstr.assemble, EffInstr.sstep]
    split <;> simp [EffSState.subst, sstep_subst]
  | mem m =>
    simp only [EffInstr.assemble, EffInstr.sstep]
    split
    · have he := ensure_subst (tagVal ρ) m.arity X.S
      simp only [Option.map_some, Option.some.injEq]
      show _ = EffSState.subst (tagVal ρ) _
      simp only [EffSState.subst] at he ⊢
      rw [he]
      cases m.pushes <;> simp [SState.subst, List.map_drop, List.map_take, Term.subst]
    · rfl
  | tag k =>
    obtain ⟨h1, h2⟩ := hρ k
    simp only [EffInstr.assemble, EffInstr.sstep, Option.map_some]
    have hm : min (ρ k).length 32 = (ρ k).length := Nat.min_eq_left h2
    have hne : (ρ k).length ≠ 0 := by omega
    have hst : (Instr.push (ρ k)).static f = true := by
      simp [Instr.static, Instr.toOp, Operation.availableInFork, hm, hne, h2]
    rw [if_pos hst]
    have hc : (Instr.push (ρ k)).cost f = tagCost := by
      simp [Instr.cost, Instr.toOp, Gas.baseCost, tagCost, hm, hne]
    simp only [Option.some.injEq, EffSState.subst, SState.subst, SState.push, Instr.sstep, ensure,
      Instr.need, Instr.sym, hc, List.map_cons, Term.subst, tagVal]
    simp [vars]

theorem EffBlock.srun_assemble (f : Fork) (ρ : Nat → List UInt8)
    (hρ : ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32) : ∀ (b : EffBlock)
    (X : EffSState), EffBlock.srun f (assemble ρ b) (X.subst (tagVal ρ)) =
    (EffBlock.srun f b X).map (·.subst (tagVal ρ)) := by
  intro b
  induction b with
  | nil => intro X; rfl
  | cons x b ih =>
    intro X
    simp only [assemble, List.map_cons, EffBlock.srun] at ih ⊢
    rw [EffInstr.sstep_assemble f ρ hρ]
    cases EffInstr.sstep f x X with
    | none => rfl
    | some X1 => simp only [Option.map_some, Option.bind_some]; exact ih X1

theorem assemble_noTags (ρ : Nat → List UInt8) (b : EffBlock) :
    ∀ x ∈ assemble ρ b, x.isTag = false := by
  intro x hx
  simp only [assemble, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  cases y <;> rfl

theorem conc_subst (v : Nat → UInt256) (ρ : Ctx) (S : SState) :
    conc ρ (S.subst v) = conc { ρ with tags := v } S := by
  simp [conc, SState.subst, Term.eval_subst]

section
open EvmSemantics.MachineState

theorem ByteArray.ext_getD {x y : ByteArray} (hs : x.size = y.size)
    (h : ∀ i : Nat, x[i]?.getD 0 = y[i]?.getD 0) : x = y := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i h1 h2
  have := h i
  have e1 : x[i]? = x.data[i]? := rfl
  have e2 : y[i]? = y.data[i]? := rfl
  rw [e1, e2, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  exact this

theorem writeBytes_comm (m X Y : ByteArray) (a b : Nat) (hx : 0 < X.size) (hy : 0 < Y.size)
    (hd : a + X.size ≤ b ∨ b + Y.size ≤ a) :
    writeBytes (writeBytes m X a) Y b = writeBytes (writeBytes m Y b) X a := by
  apply ByteArray.ext_getD
  · simp only [writeBytes_size]; simp only [Nat.pos_iff_ne_zero.mp hx, Nat.pos_iff_ne_zero.mp hy,
      if_false]; omega
  · intro i
    simp only [writeBytes_getElem?_getD]
    split <;> split <;> first | rfl | omega

theorem natToBytesPadded_size (n w : Nat) : (Data.Bytes.natToBytesPadded n w).size = w := by
  simp [Data.Bytes.natToBytesPadded, ByteArray.size]

theorem activeWordsAfter_comm (c a b sa sb : Nat) :
    activeWordsAfter (activeWordsAfter c a sa) b sb = activeWordsAfter (activeWordsAfter c b sb) a sa := by
  unfold activeWordsAfter
  dsimp only
  simp only [Nat.max_def]
  repeat' split
  all_goals omega

theorem activeWordsAfter_lt (c a : Nat) (hc : c < UInt256.size) (ha : a < UInt256.size) :
    activeWordsAfter c a 32 < UInt256.size := by
  unfold activeWordsAfter
  have : UInt256.size = 2 ^ 256 := rfl
  dsimp only
  simp only [Nat.max_def]
  repeat' split
  all_goals omega

theorem memCost_mono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  unfold memCost
  have := Nat.pow_le_pow_left h 2
  have := Nat.div_le_div_right (c := 512) this
  omega

theorem le_activeWordsAfter (c a s : Nat) : c ≤ activeWordsAfter c a s := by
  unfold activeWordsAfter; dsimp only; simp only [Nat.max_def]; repeat' split
  all_goals omega

theorem mstore_swap_state (t : State) (a x b y : UInt256)
    (hd : a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat) :
    (MemOp.MSTORE.apply [b, y] (MemOp.MSTORE.apply [a, x] t).2).2 =
      (MemOp.MSTORE.apply [a, x] (MemOp.MSTORE.apply [b, y] t).2).2 := by
  have hc := t.activeWords.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [MemOp.apply, State.activeWordsAfterUInt256]
  rw [UInt256.toNat_ofNat_small (activeWordsAfter_lt _ _ hc ha),
    UInt256.toNat_ofNat_small (activeWordsAfter_lt _ _ hc hb), activeWordsAfter_comm,
    writeBytes_comm _ _ _ _ _ (by rw [natToBytesPadded_size]; omega)
      (by rw [natToBytesPadded_size]; omega) (by simp only [natToBytesPadded_size]; omega)]

theorem mstore_swap_cost (t : State) (a x b y : UInt256) :
    MemOp.MSTORE.costAt [a, x] t + MemOp.MSTORE.costAt [b, y] (MemOp.MSTORE.apply [a, x] t).2 =
      MemOp.MSTORE.costAt [b, y] t + MemOp.MSTORE.costAt [a, x] (MemOp.MSTORE.apply [b, y] t).2 := by
  have hc := t.activeWords.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [MemOp.costAt, MemOp.apply, Gas.mstoreTotal, State.activeWordsAfterUInt256,
    memExpansionDelta]
  rw [UInt256.toNat_ofNat_small (activeWordsAfter_lt _ _ hc ha),
    UInt256.toNat_ofNat_small (activeWordsAfter_lt _ _ hc hb), activeWordsAfter_comm _ b.toNat]
  have h1 := le_activeWordsAfter t.activeWords.toNat a.toNat 32
  have h2 := le_activeWordsAfter t.activeWords.toNat b.toNat 32
  have h3 := le_activeWordsAfter (activeWordsAfter t.activeWords.toNat a.toNat 32) b.toNat 32
  have h4 := le_activeWordsAfter (activeWordsAfter t.activeWords.toNat b.toNat 32) a.toNat 32
  rw [activeWordsAfter_comm] at h4
  have := memCost_mono h1; have := memCost_mono h2; have := memCost_mono h3; have := memCost_mono h4
  omega

end

def EffRep (σ0 : State) (stk0 : List UInt256) (v : Nat → UInt256) :
    List (MemOp × List Term) → List (MemOp × List Term) → Prop
  | e :: E, n :: N => e.1 = n.1 ∧
      (∀ R, e.2.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) = n.2.map (·.eval ⟨σ0, stk0, R, v⟩)) ∧
      EffRep σ0 stk0 v E N
  | [], [] => True
  | _, _ => False

theorem Term.eval_effs_zero (σ : State) (stk R : List UInt256) (v : Nat → UInt256) (t : Term) :
    t.eval ⟨σ, stk, R ++ [0], v⟩ = t.eval ⟨σ, stk, R, v⟩ := by
  have hg : ∀ i, (R ++ [0]).getD i 0 = R.getD i 0 := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega : R.length ≤ i)]
      cases h : [(0 : UInt256)][i - R.length]? <;> simp_all [List.getElem?_cons]
  induction t <;> simp_all [Term.eval]

theorem constStore_vals {σ0 : State} {stk0 : List UInt256} {v : Nat → UInt256}
    {e n : MemOp × List Term} {a : UInt256} (hn : constStore n = some a) (h1 : e.1 = n.1)
    (h2 : ∀ R, e.2.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) = n.2.map (·.eval ⟨σ0, stk0, R, v⟩)) :
    e.1 = .MSTORE ∧ ∃ w : Term, ∀ R, e.2.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) =
      [a, w.eval ⟨σ0, stk0, R, v⟩] := by
  unfold constStore at hn
  split at hn <;> try contradiction
  next w =>
  simp only [Option.some.injEq] at hn; subst hn
  exact ⟨h1, w, fun R => by rw [h2 R]; rfl⟩

theorem effMatch_sound_aux (σ0 : State) (stk0 : List UInt256) (v : Nat → UInt256) (g0 : Nat) :
    ∀ (k : Nat) (N N' : List (MemOp × List Term)) (G G' : List Nat) (E E' : List (MemOp × List Term))
      (t : State) (R : List UInt256) (g : Nat), N.length ≤ k →
    effMatch N N' G G' = true → EffRep σ0 stk0 v E N → EffRep σ0 stk0 v E' N' →
    effRun σ0 stk0 E t R g = effRun σ0 stk0 E' t R g ∧
      (effGuard σ0 stk0 g0 E G t R g = true → effGuard σ0 stk0 g0 E' G' t R g = true)
  | _, [], N', G, G', E, E', _, _, _, _, hm, hr, hr' => by
    rcases N' with _ | ⟨_, _⟩ <;> rcases G with _ | ⟨_, _⟩ <;> rcases G' with _ | ⟨_, _⟩ <;>
      simp [effMatch] at hm
    rcases E with _ | ⟨_, _⟩ <;> rcases E' with _ | ⟨_, _⟩ <;> simp [EffRep] at hr hr'
    exact ⟨rfl, fun _ => by simp [effGuard]⟩
  | 0, _ :: _, _, _, _, _, _, _, _, _, hk, _, _, _ => by simp at hk
  | k + 1, (n, na) :: N, N', G, G', E, E', t, R, g, hk, hm, hr, hr' => by
    rcases N' with _ | ⟨⟨n', na'⟩, N'⟩
    · simp [effMatch] at hm
    rcases G with _ | ⟨g1, G⟩
    · simp [effMatch] at hm
    rcases G' with _ | ⟨g1', G'⟩
    · simp [effMatch] at hm
    rcases E with _ | ⟨⟨m, a⟩, E⟩
    · simp [EffRep] at hr
    rcases E' with _ | ⟨⟨m', a'⟩, E'⟩
    · simp [EffRep] at hr'
    obtain ⟨h1, h2, hrE⟩ := hr
    obtain ⟨h1', h2', hrE'⟩ := hr'
    simp only at h1 h1' h2 h2'
    subst h1 h1'
    unfold effMatch at hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨⟨heq, hgas⟩, hm⟩ | hm
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hv : a.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) =
          a'.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) := by rw [h2 R, h2' R]
      have ih := effMatch_sound_aux σ0 stk0 v g0 k N N' G G' E E'
        (m.apply (a.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩)) t).2
        (R ++ [(m.apply (a.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩)) t).1.headD 0])
        (g + m.costAt (a.map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩)) t) (by simp at hk; omega) hm hrE hrE'
      refine ⟨?_, ?_⟩
      · simp only [effRun]; rw [← hv]; exact ih.1
      · simp only [effGuard, Bool.and_eq_true]
        rw [← hv]
        refine fun ⟨hg1, hg2⟩ => ⟨?_, ih.2 hg2⟩
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hgas
        rcases hgas with hd | hle
        · rw [MemOp.guard_indep m hd t _ (g0 - g1 - g)]; exact hg1
        · exact MemOp.guard_mono m t (by omega) hg1
    · rcases N with _ | ⟨f, N2⟩
      · simp at hm
      rcases N' with _ | ⟨f', N2'⟩
      · simp at hm
      rcases G with _ | ⟨_, G2⟩
      · simp at hm
      rcases G' with _ | ⟨_, G2'⟩
      · simp at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hf', hf⟩, hc⟩, hm⟩ := hm
      subst hf' hf
      rcases E with _ | ⟨⟨q, qa⟩, E2⟩
      · exact absurd hrE (by simp [EffRep])
      rcases E' with _ | ⟨⟨p', pa'⟩, E2'⟩
      · exact absurd hrE' (by simp [EffRep])
      obtain ⟨hq1, hq2, hrE2⟩ := hrE
      obtain ⟨hp1, hp2, hrE2'⟩ := hrE'
      simp only at hq1 hq2 hp1 hp2
      subst q p'
      unfold storesCommute at hc
      split at hc <;> try contradiction
      rename_i A B hA hB
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hm1, w, hw⟩ := constStore_vals (e := (m, a)) hA rfl h2
      obtain ⟨-, w', hw'⟩ := constStore_vals (e := (m, pa')) hA rfl hp2
      obtain ⟨hm2, u, hu⟩ := constStore_vals (e := (m', a')) hB rfl h2'
      obtain ⟨-, u', hu'⟩ := constStore_vals (e := (m', qa)) hB rfl hq2
      simp only at hm1 hm2
      subst hm1 hm2
      have hz := fun (t : Term) => Term.eval_effs_zero σ0 stk0 R v t
      have hww : w'.eval ⟨σ0, stk0, R, v⟩ = w.eval ⟨σ0, stk0, R, v⟩ := by
        have := (hw' R).symm.trans ((hp2 R).trans ((h2 R).symm.trans (hw R)))
        simpa using this
      have huu : u'.eval ⟨σ0, stk0, R, v⟩ = u.eval ⟨σ0, stk0, R, v⟩ := by
        have := (hu' R).symm.trans ((hq2 R).trans ((h2' R).symm.trans (hu R)))
        simpa using this
      have ha := hw R
      have ha' := hu R
      have hqa := hu' (R ++ [0])
      have hpa := hw' (R ++ [0])
      simp only [hz, hww, huu] at ha ha' hqa hpa
      have r1 : ∀ (A X : UInt256) (t : State), (MemOp.MSTORE.apply [A, X] t).1 = [] :=
        fun _ _ _ => rfl
      have ih := effMatch_sound_aux σ0 stk0 v g0 k N2 N2' G2 G2' E2 E2'
        (MemOp.MSTORE.apply [B, u.eval ⟨σ0, stk0, R, v⟩]
          (MemOp.MSTORE.apply [A, w.eval ⟨σ0, stk0, R, v⟩] t).2).2
        (R ++ [0] ++ [0])
        (g + (MemOp.MSTORE.costAt [A, w.eval ⟨σ0, stk0, R, v⟩] t +
          MemOp.MSTORE.costAt [B, u.eval ⟨σ0, stk0, R, v⟩]
            (MemOp.MSTORE.apply [A, w.eval ⟨σ0, stk0, R, v⟩] t).2))
        (by simp at hk; omega) hm hrE2 hrE2'
      simp only [effRun, effGuard, ha, ha', hqa, hpa, r1, List.headD_nil, Nat.add_assoc]
      rw [mstore_swap_state t _ _ _ _ hc.symm, mstore_swap_cost t B]
      simp only [MemOp.guard, Bool.true_and]
      exact ih

theorem effMatch_sound (σ0 : State) (stk0 : List UInt256) (v : Nat → UInt256) (g0 : Nat)
    {N N' : List (MemOp × List Term)} {G G' : List Nat} {E E' : List (MemOp × List Term)}
    (t : State) (R : List UInt256) (g : Nat) (hm : effMatch N N' G G' = true)
    (hr : EffRep σ0 stk0 v E N) (hr' : EffRep σ0 stk0 v E' N') :
    effRun σ0 stk0 E t R g = effRun σ0 stk0 E' t R g ∧
      (effGuard σ0 stk0 g0 E G t R g = true → effGuard σ0 stk0 g0 E' G' t R g = true) :=
  effMatch_sound_aux σ0 stk0 v g0 N.length N N' G G' E E' t R g (Nat.le_refl _) hm hr hr'

theorem effRep_subst (σ0 : State) (stk0 : List UInt256) (v : Nat → UInt256) :
    ∀ E : List (MemOp × List Term),
    EffRep σ0 stk0 v (E.map fun e => (e.1, e.2.map (Term.subst v))) (normE E)
  | [] => trivial
  | e :: E => ⟨rfl, fun R => by simp [Term.eval_subst, norm_eval], effRep_subst σ0 stk0 v E⟩

/-- **Soundness with assembler constants.** If `EffBlock.check` accepts `b'` for `b` (tags as
    atoms), then for every tag assignment, the assembled `b'` reaches the frame the
    assembled `b` reaches, except `pc`, with at least as much gas. -/
theorem EffBlock.check_sound_tags {f : Fork} {b b' : EffBlock} {s0 s1 : State} (ρ : Nat → List
    UInt8)
    (hρ : ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32) (hc : EffBlock.check f b b' = true)
    (hl : s0.stack.length ≤ 1024) (h : EffBlock.run f (assemble ρ b) s0 = some s1) :
    ∃ s2, EffBlock.run f (assemble ρ b') s0 = some s2 ∧
      s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable := by
  unfold EffBlock.check at hc
  split at hc <;> try contradiction
  next X X' hX hX' =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hE, hd⟩, hsl⟩, hsc⟩, hts⟩ := hc
  have hinit : EffSState.init.subst (tagVal ρ) = EffSState.init := by
    simp [EffSState.subst, EffSState.init, SState.subst, SState.init]
  have hA := EffBlock.srun_assemble f ρ hρ b EffSState.init
  have hA' := EffBlock.srun_assemble f ρ hρ b' EffSState.init
  rw [hinit] at hA hA'
  unfold EffBlock.lift at hX hX'
  rw [hX] at hA; rw [hX'] at hA'
  simp only [Option.map_some] at hA hA'
  have h1 := EffBlock.srun_eq_run f s0 _ _ _ s0 (assemble_noTags ρ b) (EffInv_init s0 hl) hA
  have h2 := EffBlock.srun_eq_run f s0 _ _ _ s0 (assemble_noTags ρ b') (EffInv_init s0 hl) hA'
  rw [h1] at h
  have hM := effMatch_sound s0 s0.stack (tagVal ρ) s0.gasAvailable s0 [] 0 hE
    (effRep_subst s0 s0.stack (tagVal ρ) X.E) (effRep_subst s0 s0.stack (tagVal ρ) X'.E)
  have hr : effRun s0 s0.stack (X'.subst (tagVal ρ)).E s0 [] 0 =
      effRun s0 s0.stack (X.subst (tagVal ρ)).E s0 [] 0 := hM.1.symm
  unfold EffFinal at h h2
  rw [hr] at h2
  dsimp only at h h2
  split at h <;> try contradiction
  next hcond =>
  obtain ⟨c1, c2, c3, c4⟩ := hcond
  have c4' := hM.2 c4
  simp only [Option.some.injEq] at h
  subst h
  simp only [EffSState.subst, SState.subst] at c1 c2 c3 c4' h2 ⊢
  have hc1 : X'.S.d ≤ s0.stack.length := by omega
  have hc2 : (s0.stack.length : Int) - X'.S.d ≤ X'.S.slack := by omega
  have hc3 : X'.sc + (effRun s0 s0.stack (List.map (fun e => (e.fst, List.map (Term.subst (tagVal
      ρ)) e.snd))
      X.E) s0 [] 0).2.2 ≤ s0.gasAvailable := by omega
  simp only [hc1, hc2, hc3, c4', and_self, ↓reduceIte] at h2
  refine ⟨_, h2, ?_, by simp only; omega⟩
  simp only
  have e1 := conc_subst (tagVal ρ) ⟨s0, s0.stack, (effRun s0 s0.stack (X.subst (tagVal ρ)).E s0 []
      0).2.1, fun _ => 0⟩ X'.S
  have e2 := conc_subst (tagVal ρ) ⟨s0, s0.stack, (effRun s0 s0.stack (X.subst (tagVal ρ)).E s0 []
      0).2.1, fun _ => 0⟩ X.S
  simp only [SState.subst, EffSState.subst] at e1 e2
  rw [e1, e2, conc_eq_of_norm hd c1 hts]

theorem assemble_id (ρ : Nat → List UInt8) :
    ∀ (b : EffBlock), (∀ x ∈ b, x.isTag = false) → assemble ρ b = b
  | [], _ => rfl
  | x :: b, h => by
    simp only [assemble, List.map_cons] at *
    have hx := h x (by simp)
    have := assemble_id ρ b (fun y hy => h y (by simp [hy]))
    simp only [assemble] at this
    rw [this]
    cases x <;> simp_all [EffInstr.assemble, EffInstr.isTag]

/-- **Checker soundness.** If `EffBlock.check` accepts `b'` for `b`, then from any frame on
    which `b` runs, `b'` runs to the same frame except `pc` and with at least as much gas. -/
theorem EffBlock.check_sound {f : Fork} {b b' : EffBlock} {s0 s1 : State} (hc : EffBlock.check f b
    b' = true)
    (hnt : ∀ x ∈ b, x.isTag = false) (hnt' : ∀ x ∈ b', x.isTag = false)
    (hl : s0.stack.length ≤ 1024) (h : EffBlock.run f b s0 = some s1) :
    ∃ s2, EffBlock.run f b' s0 = some s2 ∧
      s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable := by
  let ρ0 : Nat → List UInt8 := fun _ => [0]
  have hρ : ∀ k, 1 ≤ (ρ0 k).length ∧ (ρ0 k).length ≤ 32 := fun _ => by simp [ρ0]
  rw [← assemble_id ρ0 b hnt] at h
  have := EffBlock.check_sound_tags ρ0 hρ hc hl h
  rwa [assemble_id ρ0 b' hnt'] at this

/-- **End-to-end guarantee for effect blocks.** With the accepted candidate `b'` in the
    code, the specification steps to the frame the original `b` would reach, except `pc`,
    with at least as much gas left. -/
theorem EffBlock.check_spec {b b' : EffBlock} {s s1 : State} (hc : EffBlock.check s.fork b b' =
    true)
    (hnt : ∀ x ∈ b, x.isTag = false) (hnt' : ∀ x ∈ b', x.isTag = false)
    (hready : Ready s) (hcode : CodeAt s.executionEnv.code s.pc.toNat (EffBlock.encode b'))
    (hpc : s.pc.toNat + (EffBlock.encode b').length < UInt256.size) (hl : s.stack.length ≤ 1024)
    (h : EffBlock.run s.fork b s = some s1) :
    ∃ s2, Steps s s2 ∧ s2 = { s1 with gasAvailable := s2.gasAvailable, pc := s2.pc } ∧
      s1.gasAvailable ≤ s2.gasAvailable := by
  obtain ⟨s2, h2, heq, hg⟩ := EffBlock.check_sound hc hnt hnt' hl h
  exact ⟨s2, EffBlock.run_spec b' s s2 hready hcode hpc h2, heq, hg⟩

end EvmOpt
