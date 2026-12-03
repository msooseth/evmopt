import EvmOpt.MemFacts

/-! Effect-changing rewrites. A forward pass over the original's effect list keeps facts
    about memory and storage and drops loads (MLOAD, KECCAK256, SLOAD) whose result is
    already known. The reduced run reaches the original's frame except for duplicates in
    the storage access list. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

inductive Fact
  /-- the word at `p` is `v`, and `[p, p+32)` is active -/
  | mem (p v : Term)
  /-- KECCAK256 of `[o, o+z)` is `v`, and the range is active -/
  | kec (o z v : Term)
  /-- storage slot `k` holds `v` and is warm -/
  | sto (k v : Term)
  deriving DecidableEq, Repr

def Fact.isMem : Fact → Bool
  | .sto _ _ => false
  | _ => true

def Fact.holds (ρ : Ctx) (t : State) : Fact → Prop
  | .mem p v => MachineState.readWord t.memory (p.eval ρ).toNat = v.eval ρ ∧
      MachineState.activeWordsAfter t.activeWords.toNat (p.eval ρ).toNat 32 = t.activeWords.toNat
  | .kec o z v =>
      EvmSemantics.keccak256 (MachineState.readPadded t.memory (o.eval ρ).toNat (z.eval ρ).toNat)
        = v.eval ρ ∧
      MachineState.activeWordsAfter t.activeWords.toNat (o.eval ρ).toNat (z.eval ρ).toNat
        = t.activeWords.toNat
  | .sto k v => (t.accountMap t.executionEnv.address).storage (k.eval ρ) = v.eval ρ ∧
      (t.executionEnv.address, k.eval ρ) ∈ t.substate.accessedStorageKeys

def findMem (p : Term) : List Fact → Option Term
  | .mem q v :: fs => if q = p then some v else findMem p fs
  | _ :: fs => findMem p fs
  | [] => none

def findKec (o z : Term) : List Fact → Option Term
  | .kec o' z' v :: fs => if o' = o ∧ z' = z then some v else findKec o z fs
  | _ :: fs => findKec o z fs
  | [] => none

def findSto (k : Term) : List Fact → Option Term
  | .sto q v :: fs => if q = k then some v else findSto k fs
  | _ :: fs => findSto k fs
  | [] => none

/-- Original effect results as terms over the reduced run's results. -/
def Term.substEff (θ : List Term) : Term → Term
  | .eff i => θ.getD i (.const ⟨0⟩)
  | .app1 o a => .app1 o (a.substEff θ)
  | .app2 o a b => .app2 o (a.substEff θ) (b.substEff θ)
  | .app3 o a b c => .app3 o (a.substEff θ) (b.substEff θ) (c.substEff θ)
  | .env1 e a => .env1 e (a.substEff θ)
  | t => t

/-- Reduction state: kept effects (arguments over the kept effects' results), each original
    effect's result as a term, facts, and which original effects were kept. -/
structure RSt where
  out : List (MemOp × List Term)
  θ : List Term
  facts : List Fact
  keep : List Bool

def RSt.init : RSt := ⟨[], [], [], []⟩

def RSt.keepE (st : RSt) (m : MemOp) (a : List Term) (fs : List Fact) : RSt :=
  ⟨st.out ++ [(m, a)], st.θ ++ [.eff st.out.length], fs, st.keep ++ [true]⟩

def RSt.dropE (st : RSt) (v : Term) : RSt :=
  ⟨st.out, st.θ ++ [v], st.facts, st.keep ++ [false]⟩

def rstep (st : RSt) (e : MemOp × List Term) : RSt :=
  let a := e.2.map fun t => norm (t.substEff st.θ)
  let j := Term.eff st.out.length
  match e.1, a with
  | .MLOAD, [p] => match findMem p st.facts with
    | some v => st.dropE v
    | none => st.keepE e.1 a (st.facts ++ [.mem p j])
  | .KECCAK256, [o, z] => match findKec o z st.facts with
    | some v => st.dropE v
    | none => st.keepE e.1 a (st.facts ++ [.kec o z j])
  | .SLOAD, [k] => match findSto k st.facts with
    | some v => st.dropE v
    | none => st.keepE e.1 a (st.facts ++ [.sto k j])
  | .MSTORE, [p, v] => st.keepE e.1 a (st.facts.filter (!·.isMem) ++ [.mem p v])
  | .MSTORE8, [_, _] => st.keepE e.1 a (st.facts.filter (!·.isMem))
  | .SSTORE, [k, v] => st.keepE e.1 a (st.facts.filter (·.isMem) ++ [.sto k v])
  | _, _ => st.keepE e.1 a []

def reduceE (E : List (MemOp × List Term)) : RSt := E.foldl rstep RSt.init

/-- Static gas before each kept effect. -/
def selectG : List Bool → List Nat → List Nat
  | b :: bs, g :: gs => if b then g :: selectG bs gs else selectG bs gs
  | _, _ => []

/-- Equal frames except the storage access list, which has the same members. -/
def SimSt (t t1 : State) : Prop :=
  ∃ L, t1 = { t with substate := { t.substate with accessedStorageKeys := L } } ∧
    ∀ x, x ∈ t.substate.accessedStorageKeys ↔ x ∈ L

theorem SimSt.refl (t : State) : SimSt t t :=
  ⟨t.substate.accessedStorageKeys, rfl, fun _ => Iff.rfl⟩

theorem SimSt.trans {a b c : State} (h1 : SimSt a b) (h2 : SimSt b c) : SimSt a c := by
  obtain ⟨L1, rfl, h1⟩ := h1
  obtain ⟨L2, rfl, h2⟩ := h2
  exact ⟨L2, rfl, fun x => (h1 x).trans (h2 x)⟩

theorem SimSt.env {t t1 : State} (h : SimSt t t1) : t1.executionEnv = t.executionEnv := by
  obtain ⟨L, rfl, -⟩ := h; rfl

theorem MemOp.apply_sim (m : MemOp) (vals : List UInt256) {t t1 : State} (h : SimSt t t1) :
    (m.apply vals t1).1 = (m.apply vals t).1 ∧ SimSt (m.apply vals t).2 (m.apply vals t1).2 := by
  obtain ⟨L, rfl, hL⟩ := h
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
    first
    | exact ⟨rfl, L, rfl, hL⟩
    | exact ⟨rfl, _ :: L, rfl, fun x => by
        simp only [MemOp.apply, Substate.addAccessedStorageKey, List.mem_cons, hL]⟩

theorem MemOp.costAt_sim (m : MemOp) (vals : List UInt256) {t t1 : State} (h : SimSt t t1) :
    m.costAt vals t1 = m.costAt vals t := by
  obtain ⟨L, rfl, hL⟩ := h
  cases m <;> rcases vals with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> first | rfl |
    simp [MemOp.costAt, Gas.sloadTotal, Gas.sloadColdSurcharge, Gas.sstoreTotal,
      Gas.sstoreColdSurcharge, Substate.isWarmStorageKey, hL, Substate.originalStorage]

theorem activeWordsAfter_ge (c o z : Nat) : c ≤ MachineState.activeWordsAfter c o z := by
  simp only [MachineState.activeWordsAfter, Nat.max_def]
  repeat' split
  all_goals omega

theorem activeWordsAfter_idem (c o z : Nat) :
    MachineState.activeWordsAfter (MachineState.activeWordsAfter c o z) o z =
      MachineState.activeWordsAfter c o z := by
  simp only [MachineState.activeWordsAfter, Nat.max_def]
  repeat' split
  all_goals omega

theorem activeWordsAfter_cover {c c' o z : Nat} (h : MachineState.activeWordsAfter c o z = c)
    (hc : c ≤ c') : MachineState.activeWordsAfter c' o z = c' := by
  simp only [MachineState.activeWordsAfter, Nat.max_def] at *
  repeat' split at h
  all_goals (repeat' split) <;> omega

theorem activeWordsAfter_lt {c o z : Nat} (hc : c < UInt256.size) (ho : o < UInt256.size)
    (hz : z < UInt256.size) : MachineState.activeWordsAfter c o z < UInt256.size := by
  simp only [MachineState.activeWordsAfter, Nat.max_def]
  rw [UInt256.size_eq] at *
  repeat' split
  all_goals omega

theorem toNat_activeWordsAfter (s : State) {o z : Nat} (ho : o < UInt256.size)
    (hz : z < UInt256.size) :
    (s.activeWordsAfterUInt256 o z).toNat = MachineState.activeWordsAfter s.activeWords.toNat o z :=
  UInt256.toNat_ofNat_small (activeWordsAfter_lt (UInt256.toNat_lt _) ho hz)

theorem Term.substEff_eval (θ : List Term) (ρ : Ctx) (R : List UInt256)
    (h : ∀ i, (θ.getD i (.const ⟨0⟩)).eval ρ = R.getD i 0) :
    ∀ t : Term, (t.substEff θ).eval ρ = t.eval { ρ with effs := R }
  | .var _ => rfl
  | .const _ => rfl
  | .env0 _ => rfl
  | .tag _ => rfl
  | .eff i => h i
  | .app1 o a => by simp only [Term.substEff, Term.eval, substEff_eval θ ρ R h a]
  | .env1 e a => by simp only [Term.substEff, Term.eval, substEff_eval θ ρ R h a]
  | .app2 o a b => by
    simp only [Term.substEff, Term.eval, substEff_eval θ ρ R h a, substEff_eval θ ρ R h b]
  | .app3 o a b c => by
    simp only [Term.substEff, Term.eval, substEff_eval θ ρ R h a, substEff_eval θ ρ R h b,
      substEff_eval θ ρ R h c]

def substE (τ : Nat → UInt256) (E : List (MemOp × List Term)) : List (MemOp × List Term) :=
  E.map fun e => (e.1, e.2.map (Term.subst τ))

/-- One `effRun` step. -/
def step1 (σ0 : State) (stk0 : List UInt256) (e : MemOp × List Term)
    (r : State × List UInt256 × Nat) : State × List UInt256 × Nat :=
  let vals := e.2.map (·.eval ⟨σ0, stk0, r.2.1, fun _ => 0⟩)
  ((e.1.apply vals r.1).2, r.2.1 ++ [(e.1.apply vals r.1).1.headD 0], r.2.2 + e.1.costAt vals r.1)

theorem effRun_snoc (σ0 : State) (stk0 : List UInt256) (E : List (MemOp × List Term))
    (e : MemOp × List Term) (t : State) (R : List UInt256) (g : Nat) :
    effRun σ0 stk0 (E ++ [e]) t R g = step1 σ0 stk0 e (effRun σ0 stk0 E t R g) := by
  rcases e with ⟨m, args⟩; rw [effRun_append]; rfl

abbrev ctxT (σ0 : State) (stk0 : List UInt256) (R : List UInt256) (τ : Nat → UInt256) : Ctx :=
  ⟨σ0, stk0, R, τ⟩

theorem map_eval_subst (σ0 : State) (stk0 R : List UInt256) (τ : Nat → UInt256) (l : List Term) :
    (l.map (Term.subst τ)).map (·.eval ⟨σ0, stk0, R, fun _ => 0⟩) = l.map (·.eval (ctxT σ0 stk0 R τ)) := by
  simp [Function.comp_def, Term.eval_subst]

/-- The original run `r` and the reduced run `r1` after the same original prefix. -/
structure Sim (σ0 : State) (stk0 : List UInt256) (τ : Nat → UInt256) (st : RSt)
    (r r1 : State × List UInt256 × Nat) : Prop where
  sim : SimSt r.1 r1.1
  lenR : r.2.1.length = st.θ.length
  lenR1 : r1.2.1.length = st.out.length
  theta : ∀ X i, (st.θ.getD i (.const ⟨0⟩)).eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) = r.2.1.getD i 0
  facts : ∀ F ∈ st.facts, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++ X) τ) r.1
  gas : r1.2.2 ≤ r.2.2
  keepLen : st.keep.length = st.θ.length
  outLen : st.out.length = st.keep.count true

theorem getD_snoc {α : Type} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [if_pos h, List.getElem?_append_left h]
  · rw [if_neg h, List.getElem?_append_right (by omega)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl

theorem sim_keep {σ0 : State} {stk0 : List UInt256} {τ : Nat → UInt256} {st : RSt}
    {r r1 : State × List UInt256 × Nat} (h : Sim σ0 stk0 τ st r r1) (m : MemOp)
    (args a : List Term)
    (ha : ∀ X, a.map (·.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ)) = args.map (·.eval (ctxT σ0 stk0 r.2.1 τ)))
    (fs : List Fact)
    (hf : ∀ F ∈ fs, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++
        [(m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).1.headD 0] ++ X) τ)
        (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2) :
    Sim σ0 stk0 τ (st.keepE m a fs) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r)
      (step1 σ0 stk0 (m, a.map (Term.subst τ)) r1) := by
  obtain ⟨hs, hl, hl1, hθ, -, hg, hk, ho⟩ := h
  have ha0 := ha []
  simp only [List.append_nil] at ha0
  unfold step1
  simp only [map_eval_subst, ha0]
  generalize args.map (·.eval (ctxT σ0 stk0 r.2.1 τ)) = vals at hf ⊢
  obtain ⟨hres, hs'⟩ := MemOp.apply_sim m vals hs
  refine ⟨hs', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [RSt.keepE, hl]
  · simp [RSt.keepE, hl1]
  · intro X i
    simp only [RSt.keepE, hres]
    rw [getD_snoc, getD_snoc]
    simp only [List.append_assoc, List.singleton_append]
    rw [← hl]
    by_cases hi : i < r.2.1.length
    · rw [if_pos hi, if_pos hi]
      have := hθ ((m.apply vals r.1).1.headD 0 :: X) i
      exact this
    · rw [if_neg hi, if_neg hi]
      by_cases he : i = r.2.1.length
      · rw [if_pos he, if_pos he]
        simp only [Term.eval, ctxT, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), hl1]
        simp
      · rw [if_neg he, if_neg he]; rfl
  · intro F hF X
    simp only [RSt.keepE, hres] at hF ⊢
    have := hf F hF X
    simpa [List.append_assoc] using this
  · simp only; rw [MemOp.costAt_sim m vals hs]; omega
  · simp [RSt.keepE, hk]
  · simp [RSt.keepE, ho]

theorem sim_drop {σ0 : State} {stk0 : List UInt256} {τ : Nat → UInt256} {st : RSt}
    {r r1 : State × List UInt256 × Nat} (h : Sim σ0 stk0 τ st r r1) (m : MemOp)
    (args : List Term) (v : Term)
    (hv : ∀ X, v.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) =
      (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).1.headD 0)
    (hs : SimSt (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2 r1.1)
    (hf : ∀ F ∈ st.facts, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++ X) τ)
        (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2) :
    Sim σ0 stk0 τ (st.dropE v) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r) r1 := by
  obtain ⟨-, hl, hl1, hθ, -, hg, hk, ho⟩ := h
  unfold step1
  simp only [map_eval_subst]
  refine ⟨hs, ?_, hl1, ?_, hf, ?_, ?_, ?_⟩
  · simp [RSt.dropE, hl]
  · intro X i
    simp only [RSt.dropE]
    rw [getD_snoc, getD_snoc, ← hl]
    by_cases hi : i < r.2.1.length
    · rw [if_pos hi, if_pos hi]; exact hθ X i
    · rw [if_neg hi, if_neg hi]
      by_cases he : i = r.2.1.length
      · rw [if_pos he, if_pos he]; exact hv X
      · rw [if_neg he, if_neg he]; rfl
  · simp only; omega
  · simp [RSt.dropE, hk]
  · simp [RSt.dropE, ho]

theorem Fact.holds_mono {ρ : Ctx} {t t' : State} (F : Fact) (h : F.holds ρ t)
    (hmem : F.isMem = true → t'.memory = t.memory ∧ t.activeWords.toNat ≤ t'.activeWords.toNat)
    (hsto : F.isMem = false → t'.executionEnv = t.executionEnv ∧
      (t'.accountMap t.executionEnv.address).storage = (t.accountMap t.executionEnv.address).storage ∧
      ∀ x, x ∈ t.substate.accessedStorageKeys → x ∈ t'.substate.accessedStorageKeys) :
    F.holds ρ t' := by
  cases F with
  | mem p v =>
    obtain ⟨hm, ha⟩ := hmem rfl
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hm]; exact h1, activeWordsAfter_cover h2 ha⟩
  | kec o z v =>
    obtain ⟨hm, ha⟩ := hmem rfl
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hm]; exact h1, activeWordsAfter_cover h2 ha⟩
  | sto k v =>
    obtain ⟨he, hs, hk⟩ := hsto rfl
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · rw [he, hs]; exact h1
    · rw [he]; exact hk _ h2

theorem findMem_mem {p v : Term} : ∀ {fs : List Fact}, findMem p fs = some v → Fact.mem p v ∈ fs
  | [], h => by simp [findMem] at h
  | .mem q w :: fs, h => by
    simp only [findMem] at h
    split at h
    · next hq => simp only [Option.some.injEq] at h; subst hq; subst h; simp
    · exact List.mem_cons_of_mem _ (findMem_mem h)
  | .kec _ _ _ :: fs, h => List.mem_cons_of_mem _ (findMem_mem (by simpa [findMem] using h))
  | .sto _ _ :: fs, h => List.mem_cons_of_mem _ (findMem_mem (by simpa [findMem] using h))

theorem findKec_mem {o z v : Term} : ∀ {fs : List Fact}, findKec o z fs = some v → Fact.kec o z v ∈ fs
  | [], h => by simp [findKec] at h
  | .kec o' z' w :: fs, h => by
    simp only [findKec] at h
    split at h
    · next hq => simp only [Option.some.injEq] at h; obtain ⟨rfl, rfl⟩ := hq; subst h; simp
    · exact List.mem_cons_of_mem _ (findKec_mem h)
  | .mem _ _ :: fs, h => List.mem_cons_of_mem _ (findKec_mem (by simpa [findKec] using h))
  | .sto _ _ :: fs, h => List.mem_cons_of_mem _ (findKec_mem (by simpa [findKec] using h))

theorem findSto_mem {k v : Term} : ∀ {fs : List Fact}, findSto k fs = some v → Fact.sto k v ∈ fs
  | [], h => by simp [findSto] at h
  | .sto q w :: fs, h => by
    simp only [findSto] at h
    split at h
    · next hq => simp only [Option.some.injEq] at h; subst hq; subst h; simp
    · exact List.mem_cons_of_mem _ (findSto_mem h)
  | .kec _ _ _ :: fs, h => List.mem_cons_of_mem _ (findSto_mem (by simpa [findSto] using h))
  | .mem _ _ :: fs, h => List.mem_cons_of_mem _ (findSto_mem (by simpa [findSto] using h))

theorem facts_shift {σ0 : State} {stk0 : List UInt256} {τ : Nat → UInt256} {fs : List Fact}
    {R1 : List UInt256} {t t' : State} (x : UInt256)
    (h : ∀ F ∈ fs, ∀ X, F.holds (ctxT σ0 stk0 (R1 ++ X) τ) t)
    (hmem : t'.memory = t.memory ∨ (∀ F ∈ fs, F.isMem = false))
    (haw : t.activeWords.toNat ≤ t'.activeWords.toNat)
    (hsto : (t'.executionEnv = t.executionEnv ∧
      (t'.accountMap t.executionEnv.address).storage = (t.accountMap t.executionEnv.address).storage ∧
      ∀ x, x ∈ t.substate.accessedStorageKeys → x ∈ t'.substate.accessedStorageKeys) ∨
      (∀ F ∈ fs, F.isMem = true)) :
    ∀ F ∈ fs, ∀ X, F.holds (ctxT σ0 stk0 (R1 ++ [x] ++ X) τ) t' := by
  intro F hF X
  have := h F hF ([x] ++ X)
  rw [← List.append_assoc] at this
  apply F.holds_mono this
  · intro hm
    rcases hmem with hmem | hmem
    · exact ⟨hmem, haw⟩
    · simp [hmem F hF] at hm
  · intro hm
    rcases hsto with hsto | hsto
    · exact hsto
    · simp [hsto F hF] at hm

theorem filter_isMem_false {fs : List Fact} : ∀ F ∈ fs.filter (!·.isMem), F.isMem = false := by
  intro F hF; simp at hF; simpa using hF.2

theorem filter_isMem_true {fs : List Fact} : ∀ F ∈ fs.filter (·.isMem), F.isMem = true := by
  intro F hF; simp at hF; exact hF.2

theorem awU_toNat (s : State) (o : UInt256) (z : Nat) (hz : z < UInt256.size) :
    (s.activeWordsAfterUInt256 o.toNat z).toNat =
      MachineState.activeWordsAfter s.activeWords.toNat o.toNat z :=
  toNat_activeWordsAfter s (UInt256.toNat_lt o) hz

theorem awU_ge (s : State) (o : UInt256) (z : Nat) (hz : z < UInt256.size) :
    s.activeWords.toNat ≤ (s.activeWordsAfterUInt256 o.toNat z).toNat := by
  rw [awU_toNat s o z hz]; exact activeWordsAfter_ge _ _ _

theorem awU_cover (s : State) (o : UInt256) (z : Nat) (hz : z < UInt256.size)
    (h : MachineState.activeWordsAfter s.activeWords.toNat o.toNat z = s.activeWords.toNat) :
    s.activeWordsAfterUInt256 o.toNat z = s.activeWords :=
  UInt256.ext_toNat (by rw [awU_toNat s o z hz, h])

theorem sim_step {σ0 : State} {stk0 : List UInt256} {τ : Nat → UInt256} {st : RSt}
    {r r1 : State × List UInt256 × Nat} (h : Sim σ0 stk0 τ st r r1) (m : MemOp)
    (args : List Term) :
    ∃ r1', Sim σ0 stk0 τ (rstep st (m, args)) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r) r1' ∧
      (((rstep st (m, args)).out = st.out ∧ r1' = r1) ∨
       (∃ a, (rstep st (m, args)).out = st.out ++ [(m, a)] ∧
         r1' = step1 σ0 stk0 (m, a.map (Term.subst τ)) r1)) := by
  have ha : ∀ X, (args.map fun t => norm (t.substEff st.θ)).map
      (·.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ)) = args.map (·.eval (ctxT σ0 stk0 r.2.1 τ)) := by
    intro X
    simp only [List.map_map, Function.comp_def, norm_eval]
    apply List.map_congr_left
    intro t _
    exact Term.substEff_eval st.θ _ r.2.1 (h.theta X) t
  have keep : ∀ (a : List Term) (fs : List Fact),
      (∀ X, a.map (·.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ)) = args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) →
      (∀ F ∈ fs, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++
        [(m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).1.headD 0] ++ X) τ)
        (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2) →
      rstep st (m, args) = st.keepE m a fs →
      ∃ r1', Sim σ0 stk0 τ (rstep st (m, args)) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r) r1' ∧
      (((rstep st (m, args)).out = st.out ∧ r1' = r1) ∨
       (∃ a, (rstep st (m, args)).out = st.out ++ [(m, a)] ∧
         r1' = step1 σ0 stk0 (m, a.map (Term.subst τ)) r1)) := by
    intro a fs ha' hf hr
    rw [hr]
    exact ⟨_, sim_keep h m args a ha' fs hf, Or.inr ⟨a, rfl, rfl⟩⟩
  have drop : ∀ (v : Term),
      (∀ X, v.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) =
        (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).1.headD 0) →
      SimSt (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2 r1.1 →
      (∀ F ∈ st.facts, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++ X) τ)
        (m.apply (args.map (·.eval (ctxT σ0 stk0 r.2.1 τ))) r.1).2) →
      rstep st (m, args) = st.dropE v →
      ∃ r1', Sim σ0 stk0 τ (rstep st (m, args)) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r) r1' ∧
      (((rstep st (m, args)).out = st.out ∧ r1' = r1) ∨
       (∃ a, (rstep st (m, args)).out = st.out ++ [(m, a)] ∧
         r1' = step1 σ0 stk0 (m, a.map (Term.subst τ)) r1)) := by
    intro v hv hs hf hr
    rw [hr]
    exact ⟨_, sim_drop h m args v hv hs hf, Or.inl ⟨rfl, rfl⟩⟩
  have hjx : ∀ x X, (Term.eff st.out.length).eval (ctxT σ0 stk0 (r1.2.1 ++ [x] ++ X) τ) = x := by
    intro x X
    simp only [Term.eval, ctxT, List.getD_eq_getElem?_getD, ← h.lenR1, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]; simp
  generalize hav : args.map (fun t => norm (t.substEff st.θ)) = a at ha
  generalize hvals : args.map (·.eval (ctxT σ0 stk0 r.2.1 τ)) = vals at ha keep drop
  have fallback : rstep st (m, args) = st.keepE m a [] →
      ∃ r1', Sim σ0 stk0 τ (rstep st (m, args)) (step1 σ0 stk0 (m, args.map (Term.subst τ)) r) r1' ∧
      (((rstep st (m, args)).out = st.out ∧ r1' = r1) ∨
       (∃ a, (rstep st (m, args)).out = st.out ++ [(m, a)] ∧
         r1' = step1 σ0 stk0 (m, a.map (Term.subst τ)) r1)) :=
    keep a [] ha (by simp)
  have one : ∀ p, a = [p] → vals = [p.eval (ctxT σ0 stk0 r1.2.1 τ)] ∧
      ∀ X, p.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) = p.eval (ctxT σ0 stk0 r1.2.1 τ) := by
    intro p hp; subst hp
    have h0 := ha []; simp only [List.append_nil, List.map_cons, List.map_nil] at h0
    refine ⟨h0.symm, fun X => ?_⟩
    have h1 := ha X; simp only [List.map_cons, List.map_nil] at h1
    have := h1.trans h0.symm; simpa using this
  have two : ∀ p q, a = [p, q] → vals = [p.eval (ctxT σ0 stk0 r1.2.1 τ), q.eval (ctxT σ0 stk0 r1.2.1 τ)] ∧
      (∀ X, p.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) = p.eval (ctxT σ0 stk0 r1.2.1 τ)) ∧
      (∀ X, q.eval (ctxT σ0 stk0 (r1.2.1 ++ X) τ) = q.eval (ctxT σ0 stk0 r1.2.1 τ)) := by
    intro p q hp; subst hp
    have h0 := ha []; simp only [List.append_nil, List.map_cons, List.map_nil] at h0
    refine ⟨h0.symm, fun X => ?_, fun X => ?_⟩
    · have h1 := ha X; simp only [List.map_cons, List.map_nil] at h1
      have := h1.trans h0.symm; simp only [List.cons.injEq] at this; exact this.1
    · have h1 := ha X; simp only [List.map_cons, List.map_nil] at h1
      have := h1.trans h0.symm; simp only [List.cons.injEq] at this; exact this.2.1
  have hsub : ∀ {t' : State}, t'.memory = r.1.memory → r.1.activeWords.toNat ≤ t'.activeWords.toNat →
      t'.executionEnv = r.1.executionEnv → t'.accountMap = r.1.accountMap →
      (∀ x, x ∈ r.1.substate.accessedStorageKeys → x ∈ t'.substate.accessedStorageKeys) →
      ∀ x, ∀ F ∈ st.facts, ∀ X, F.holds (ctxT σ0 stk0 (r1.2.1 ++ [x] ++ X) τ) t' := by
    intro t' h1 h2 h3 h4 h5 x
    exact facts_shift x h.facts (Or.inl h1) h2 (Or.inl ⟨h3, by rw [h4], h5⟩)
  cases m
  case MLOAD =>
    rcases a with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · exact fallback (by simp [rstep, hav] <;> rfl)
    rotate_left
    · exact fallback (by simp [rstep, hav] <;> rfl)
    obtain ⟨hv0, hpX⟩ := one p rfl
    subst hv0
    cases hf : findMem p st.facts with
    | some v =>
      have hF := h.facts _ (findMem_mem hf)
      have hcov := (hF []).2
      simp only [List.append_nil] at hcov
      have hst : (MemOp.MLOAD.apply [p.eval (ctxT σ0 stk0 r1.2.1 τ)] r.1).2 = r.1 := by
        simp only [MemOp.apply]; rw [awU_cover _ _ _ (by decide) hcov]
      apply drop v
      · intro X
        have := (hF X).1
        simp only [Fact.holds, hpX] at this
        simp only [MemOp.apply, List.headD_cons]; exact this.symm
      · rw [hst]; exact h.sim
      · rw [hst]; exact h.facts
      · simp [rstep, hav, hf] <;> rfl
    | none =>
      apply keep [p] (st.facts ++ [.mem p (.eff st.out.length)]) ha
      · generalize hpv : p.eval (ctxT σ0 stk0 r1.2.1 τ) = pv at hpX
        have happ : MemOp.MLOAD.apply [pv] r.1 = ([MachineState.readWord r.1.memory pv.toNat],
            { r.1 with activeWords := r.1.activeWordsAfterUInt256 pv.toNat 32 }) := rfl
        rw [happ]
        intro F hF X
        rcases List.mem_append.1 hF with hF | hF
        · exact hsub (t' := { r.1 with activeWords := r.1.activeWordsAfterUInt256 pv.toNat 32 })
            rfl (awU_ge _ _ _ (by decide)) rfl rfl (fun _ h => h) _ F hF X
        · simp only [List.mem_singleton] at hF; subst hF
          refine ⟨?_, ?_⟩
          · show MachineState.readWord r.1.memory _ = _
            rw [hpX, hjx]; rfl
          · show MachineState.activeWordsAfter (r.1.activeWordsAfterUInt256 pv.toNat 32).toNat _ 32 = _
            rw [hpX, awU_toNat _ _ _ (by decide), activeWordsAfter_idem]
      · simp [rstep, hav, hf] <;> rfl
  all_goals sorry

end EvmOpt
