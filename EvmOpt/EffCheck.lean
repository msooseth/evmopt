import EvmOpt.EffLift

/-! The checker and its soundness. Asm blocks may contain `EffInstr.tag k`, which the
    assembler replaces by `PUSH (ρ k)`; `EffBlock.check` treats tags as opaque atoms, and its
    acceptance implies that the assembled blocks agree for every assignment `ρ`. -/

namespace EvmOpt
open EvmSemantics EvmSemantics.EVM

def normE (E : List (MemOp × List Term)) : List (MemOp × List Term) :=
  E.map fun e => (e.1, e.2.map norm)

/-- At every gas-dependent effect (SSTORE) the candidate has spent no more static gas. -/
def gasOk : List (MemOp × List Term) → List Nat → List Nat → Bool
  | e :: E, g :: G, g' :: G' => (!e.1.gasDep || decide (g' ≤ g)) && gasOk E G G'
  | [], [], [] => true
  | _, _, _ => false

/-- Accepts `b'` only if it has the same effects (normalised arguments) in the same order,
    the same normalised stack result, no deeper reads, no less stack room, no more
    stack-instruction gas, and none more before any SSTORE. -/
def EffBlock.check (f : Fork) (b b' : EffBlock) : Bool :=
  match EffBlock.lift f b, EffBlock.lift f b' with
  | some X, some X' =>
    normE X.E == normE X'.E && decide (X'.S.d ≤ X.S.d) &&
    decide (X.S.slack + ((X.S.d : Int) - X'.S.d) ≤ X'.S.slack) && decide (X'.sc ≤ X.sc) &&
    gasOk X.E X.G X'.G &&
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
    (hρ : ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32) (x : EffInstr) (X : EffSState) :
    EffInstr.sstep f (x.assemble ρ) (X.subst (tagVal ρ)) = (EffInstr.sstep f x X).map (·.subst
        (tagVal ρ)) := by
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
    (hρ : ∀ k, 1 ≤ (ρ k).length ∧ (ρ k).length ≤ 32) :
    ∀ (b : EffBlock) (X : EffSState),
    EffBlock.srun f (assemble ρ b) (X.subst (tagVal ρ)) = (EffBlock.srun f b X).map (·.subst
        (tagVal ρ)) := by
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

/-- `effRun` only sees its arguments' values. -/
theorem effRun_congr (σ0 : State) (stk0 : List UInt256) :
    ∀ (E1 E2 : List (MemOp × List Term)) (t : State) (R : List UInt256) (g : Nat),
    E1.map (·.1) = E2.map (·.1) →
    (∀ (i : Nat) (h1 : i < E1.length) (h2 : i < E2.length) (R' : List UInt256),
      E1[i].2.map (·.eval ⟨σ0, stk0, R', fun _ => 0⟩) =
        E2[i].2.map (·.eval ⟨σ0, stk0, R', fun _ => 0⟩)) →
    effRun σ0 stk0 E1 t R g = effRun σ0 stk0 E2 t R g
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | (m1, a1) :: E1, (m2, a2) :: E2, t, R, g, hm, ha => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    have h0 := ha 0 (by simp) (by simp) R
    simp only [List.getElem_cons_zero] at h0
    simp only [effRun, h0]
    apply effRun_congr σ0 stk0 E1 E2 _ _ _ hm
    intro i h1 h2 R'
    have := ha (i + 1) (by simp; omega) (by simp; omega) R'
    simpa using this

theorem effGuard_congr (σ0 : State) (stk0 : List UInt256) (g0 : Nat) :
    ∀ (E1 E2 : List (MemOp × List Term)) (G1 G2 : List Nat) (t : State) (R : List UInt256)
      (g : Nat),
    E1.map (·.1) = E2.map (·.1) →
    (∀ (i : Nat) (h1 : i < E1.length) (h2 : i < E2.length) (R' : List UInt256),
      E1[i].2.map (·.eval ⟨σ0, stk0, R', fun _ => 0⟩) =
        E2[i].2.map (·.eval ⟨σ0, stk0, R', fun _ => 0⟩)) →
    gasOk E1 G1 G2 = true →
    effGuard σ0 stk0 g0 E1 G1 t R g = true → effGuard σ0 stk0 g0 E2 G2 t R g = true
  | [], [], _, _, _, _, _, _, _, _, _ => by simp [effGuard]
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp at h
  | (m1, a1) :: E1, (m2, a2) :: E2, [], _, _, _, _, _, _, hg, _ => by simp [gasOk] at hg
  | (m1, a1) :: E1, (m2, a2) :: E2, _ :: _, [], _, _, _, _, _, hg, _ => by simp [gasOk] at hg
  | (m1, a1) :: E1, (m2, a2) :: E2, g1 :: G1, g2 :: G2, t, R, g, hm, ha, hg, h => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨rfl, hm⟩ := hm
    have h0 := ha 0 (by simp) (by simp) R
    simp only [List.getElem_cons_zero] at h0
    simp only [gasOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq] at hg
    simp only [effGuard, Bool.and_eq_true, h0] at h ⊢
    refine ⟨?_, effGuard_congr σ0 stk0 g0 E1 E2 G1 G2 _ _ _ hm ?_ hg.2 h.2⟩
    · rcases hg.1 with hd | hle
      · rw [MemOp.guard_indep m1 hd t _ (g0 - g1 - g)]; exact h.1
      · exact MemOp.guard_mono m1 t (by omega) h.1
    · intro i h1 h2 R'
      have := ha (i + 1) (by simp; omega) (by simp; omega) R'
      simpa using this

theorem gasOk_map (F : MemOp × List Term → List Term) :
    ∀ (E : List (MemOp × List Term)) (G G' : List Nat),
    gasOk (E.map fun e => (e.1, F e)) G G' = gasOk E G G'
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | e :: E, g :: G, g' :: G' => by simp only [List.map_cons, gasOk, gasOk_map F E G G']

theorem conc_subst (v : Nat → UInt256) (ρ : Ctx) (S : SState) :
    conc ρ (S.subst v) = conc { ρ with tags := v } S := by
  simp [conc, SState.subst, Term.eval_subst]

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
  obtain ⟨⟨⟨⟨⟨hE, hd⟩, hsl⟩, hsc⟩, hgas⟩, hts⟩ := hc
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
  -- the effect replays agree: same ops, argument values agree under the tag values
  have hops : (X.subst (tagVal ρ)).E.map (·.1) = (X'.subst (tagVal ρ)).E.map (·.1) := by
    have := congrArg (List.map (·.1)) hE
    simpa [normE, EffSState.subst, Function.comp_def] using this
  have hargs : ∀ (i : Nat) (h1 : i < (X.subst (tagVal ρ)).E.length)
      (h2 : i < (X'.subst (tagVal ρ)).E.length) (R' : List UInt256),
      (X.subst (tagVal ρ)).E[i].2.map (·.eval ⟨s0, s0.stack, R', fun _ => 0⟩) =
        (X'.subst (tagVal ρ)).E[i].2.map (·.eval ⟨s0, s0.stack, R', fun _ => 0⟩) := by
    intro i h1 h2 R'
    have hi := congrArg (fun l => l[i]?) hE
    simp only [normE, List.getElem?_map] at hi
    simp only [EffSState.subst, List.length_map] at h1 h2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hi
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    simp only [EffSState.subst, List.getElem_map, List.map_map]
    have := eval_eq_of_norm_eq (ρ := ⟨s0, s0.stack, R', tagVal ρ⟩) hi.2
    simp only [Function.comp_def, Term.eval_subst]
    exact this
  have hr : effRun s0 s0.stack (X'.subst (tagVal ρ)).E s0 [] 0 =
      effRun s0 s0.stack (X.subst (tagVal ρ)).E s0 [] 0 :=
    effRun_congr _ _ _ _ _ _ _ hops.symm (fun i h1 h2 R' => (hargs i h2 h1 R').symm)
  unfold EffFinal at h h2
  rw [hr] at h2
  dsimp only at h h2
  split at h <;> try contradiction
  next hcond =>
  obtain ⟨c1, c2, c3, c4⟩ := hcond
  have c4' := effGuard_congr _ _ _ _ _ _ X'.G _ _ _ hops hargs
    (by simpa [EffSState.subst, gasOk_map] using hgas) c4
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

/-- **Stage 8 checker soundness.** If `EffBlock.check` accepts `b'` for `b`, then from any frame on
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
