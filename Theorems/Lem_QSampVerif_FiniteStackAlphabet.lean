import Definitions.Def_QAlgorithms_ClassicalStringComputability

set_option autoImplicit false

namespace QSampVerif.FiniteStackAlphabet

open Turing Turing.TM2

noncomputable section

attribute [local instance] FinTM2.σFin FinTM2.ΛFin

variable {tm : FinTM2}

noncomputable local instance (k : tm.K) : DecidableEq (tm.Γ k) := Classical.decEq _

/-- All symbols pushed by a statement, including both branches and every possible
finite local state at each push. -/
noncomputable def statementSymbols : TM2.Stmt tm.Γ tm.Λ tm.σ → ∀ k, Finset (tm.Γ k)
  | .push j f q, k =>
    statementSymbols q k ∪ (if h : j = k then Finset.univ.image (fun v => h ▸ f v) else ∅)
  | .peek _ _ q, k | .pop _ _ q, k | .load _ q, k => statementSymbols q k
  | .branch _ q₁ q₂, k => statementSymbols q₁ k ∪ statementSymbols q₂ k
  | .goto _, _ | .halt, _ => ∅

/-- It suffices for a restricted alphabet to contain the values of each push. -/
def Fits (A : ∀ k, Finset (tm.Γ k)) : TM2.Stmt tm.Γ tm.Λ tm.σ → Prop
  | .push k f q => (∀ v, f v ∈ A k) ∧ Fits A q
  | .peek _ _ q | .pop _ _ q | .load _ q => Fits A q
  | .branch _ q₁ q₂ => Fits A q₁ ∧ Fits A q₂
  | .goto _ | .halt => True

private theorem fits_mono {A B : ∀ k, Finset (tm.Γ k)}
    (h : ∀ k, A k ⊆ B k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Fits A q → Fits B q := by
  induction q with
  | push k f q ih => exact fun hA => ⟨fun v => h k (hA.1 v), ih hA.2⟩
  | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact fun hA => ⟨ih₁ hA.1, ih₂ hA.2⟩
  | goto _ | halt => exact id

private theorem fits_statementSymbols (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Fits (statementSymbols q) q := by
  induction q with
  | push k f q ih =>
    refine ⟨fun v => ?_, fits_mono (fun j => Finset.subset_union_left) q ih⟩
    simp only [statementSymbols, Finset.mem_union]
    exact .inr (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ =>
    exact ⟨fits_mono (fun j => Finset.subset_union_left) q₁ ih₁,
      fits_mono (fun j => Finset.subset_union_right) q₂ ih₂⟩
  | goto _ | halt => trivial

/-- Every symbol reachable from a stack whose initial contents lie in the seed is
in the finite set obtained by adding the machine's possible writes. -/
noncomputable def pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) : Finset (tm.Γ k) :=
  seed k ∪ Finset.univ.biUnion (fun l => statementSymbols (tm.m l) k)

theorem seed_subset_pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) :
    seed k ⊆ pool tm seed k := Finset.subset_union_left

theorem fits_pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (l : tm.Λ) :
    Fits (pool tm seed) (tm.m l) := by
  apply fits_mono _ _ (fits_statementSymbols (tm.m l))
  intro k x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩)

/-- A finite alphabet represented by a finite set of symbols of the original machine. -/
abbrev Restricted (A : ∀ k, Finset (tm.Γ k)) (k : tm.K) := {x : tm.Γ k // x ∈ A k}

/-- The program keeps its finite labels and local state, and uses finite subtypes
for its stack symbols. Reads send each symbol to its original value. -/
def restrict (A : ∀ k, Finset (tm.Γ k)) :
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) → Fits A q → TM2.Stmt (Restricted A) tm.Λ tm.σ
  | .push k f q, h => .push k (fun v => ⟨f v, h.1 v⟩) (restrict A q h.2)
  | .peek k f q, h => .peek k (fun v b => f v (b.map Subtype.val)) (restrict A q h)
  | .pop k f q, h => .pop k (fun v b => f v (b.map Subtype.val)) (restrict A q h)
  | .load f q, h => .load f (restrict A q h)
  | .branch f q₁ q₂, h => .branch f (restrict A q₁ h.1) (restrict A q₂ h.2)
  | .goto f, _ => .goto f
  | .halt, _ => .halt

private def eraseStacks (A : ∀ k, Finset (tm.Γ k)) (S : ∀ k, List (Restricted A k)) :
    ∀ k, List (tm.Γ k) := fun k => (S k).map Subtype.val

private theorem eraseStacks_update (A : ∀ k, Finset (tm.Γ k)) (S : ∀ k, List (Restricted A k))
    (k : tm.K) (xs : List (Restricted A k)) :
    eraseStacks A (Function.update S k xs) = Function.update (eraseStacks A S) k (xs.map Subtype.val) := by
  funext j
  by_cases hj : j = k
  · subst j
    simp [eraseStacks]
  · simp [eraseStacks, Function.update_of_ne hj]

/-- Forget the restriction on the alphabet, preserving symbols, order, state and labels. -/
def erase (A : ∀ k, Finset (tm.Γ k)) (cfg : TM2.Cfg (Restricted A) tm.Λ tm.σ) : tm.Cfg :=
  ⟨cfg.l, cfg.var, eraseStacks A cfg.stk⟩

theorem erase_stepAux (A : ∀ k, Finset (tm.Γ k)) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (h : Fits A q) (v : tm.σ)
    (S : ∀ k, List (Restricted A k)) :
    erase A (TM2.stepAux (restrict A q h) v S) = TM2.stepAux q v (eraseStacks A S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih, eraseStacks_update]
    rfl
  | peek k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih h]
    simp only [eraseStacks, List.head?_map]
    rfl
  | pop k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih h, eraseStacks_update]
    simp only [eraseStacks, List.head?_map, List.map_tail]
    rfl
  | load f q ih => exact ih _ _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases he : f v with
    | false => simpa only [restrict, TM2.stepAux, he, Bool.cond_false] using ih₂ h.2 v S
    | true => simpa only [restrict, TM2.stepAux, he, Bool.cond_true] using ih₁ h.1 v S
  | goto f | halt => rfl

/-- On each step, forgetting the finite subtype gives the exact original transition. -/
theorem erase_step (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l))
    (cfg : TM2.Cfg (Restricted A) tm.Λ tm.σ) :
    (TM2.step (fun l => restrict A (tm.m l) (h l)) cfg).map (erase A) = tm.step (erase A cfg) := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    change some (erase A (TM2.stepAux (restrict A (tm.m l) (h l)) v S)) = _
    exact congrArg some (erase_stepAux A (tm.m l) (h l) v S)

theorem erase_injective (A : ∀ k, Finset (tm.Γ k)) : Function.Injective (erase A) := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  have hLabel : l = l' := congrArg (fun c : tm.Cfg => c.l) h
  have hState : v = v' := congrArg (fun c : tm.Cfg => c.var) h
  have hS : S = S' := by
    funext k
    apply (List.map_injective_iff (f := Subtype.val)).mpr Subtype.val_injective
    exact congrArg (fun c : tm.Cfg => c.stk k) h
  cases hLabel
  cases hState
  cases hS
  rfl

@[instance_reducible] private def finiteAlphabet (A : ∀ k, Finset (tm.Γ k)) (k : tm.K) : Fintype (Restricted A k) :=
  Fintype.ofFinset (A k) fun _ => Iff.rfl

private def transportStep (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l)) :=
  TM2.step (fun l => restrict A (tm.m l) (h l))

private theorem erase_iterate (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l)) (t : ℕ)
    (a : Option (TM2.Cfg (Restricted A) tm.Λ tm.σ)) :
    ((flip bind (transportStep A h))^[t] a).map (erase A) =
      (flip bind tm.step)^[t] (a.map (erase A)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (flip bind (transportStep A h))^[t] a = b
    cases b with
    | none => rfl
    | some cfg => exact erase_step A h cfg

/-- A restriction simulates the original bounded execution with the same number
of steps whenever the initial and terminal configurations are represented. -/
def restrictExecution (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l))
    (a b : TM2.Cfg (Restricted A) tm.Λ tm.σ) (t : ℕ)
    (run : StateTransition.EvalsToInTime tm.step (erase A a) (some (erase A b)) t) :
    StateTransition.EvalsToInTime (transportStep A h) a (some b) t := by
  refine ⟨⟨run.steps, ?_⟩, run.steps_le_m⟩
  apply Option.map_injective (erase_injective A)
  exact (erase_iterate A h run.steps (some a)).trans run.evals_in_steps

private def boolSymbols (M : TM2ComputableAux Bool Bool) (k : M.tm.K) : Finset (M.tm.Γ k) :=
  (if h : M.tm.k₀ = k then Finset.univ.image (fun b => h ▸ M.inputAlphabet.symm b) else ∅) ∪
    (if h : M.tm.k₁ = k then Finset.univ.image (fun b => h ▸ M.outputAlphabet.symm b) else ∅)

private abbrev boolPool (M : TM2ComputableAux Bool Bool) := pool M.tm (boolSymbols M)

private theorem input_mem (M : TM2ComputableAux Bool Bool) (x : M.tm.Γ M.tm.k₀) :
    x ∈ boolPool M M.tm.k₀ := by
  apply seed_subset_pool M.tm (boolSymbols M) M.tm.k₀
  simp only [boolSymbols, Finset.mem_union]
  left
  exact Finset.mem_image.mpr ⟨M.inputAlphabet x, Finset.mem_univ _, M.inputAlphabet.symm_apply_apply x⟩

private theorem output_mem (M : TM2ComputableAux Bool Bool) (x : M.tm.Γ M.tm.k₁) :
    x ∈ boolPool M M.tm.k₁ := by
  apply seed_subset_pool M.tm (boolSymbols M) M.tm.k₁
  simp only [boolSymbols, Finset.mem_union]
  right
  exact Finset.mem_image.mpr ⟨M.outputAlphabet x, Finset.mem_univ _, M.outputAlphabet.symm_apply_apply x⟩

private def restrictEquiv {α : Type} {A : Finset α} (e : α ≃ Bool) (h : ∀ x, x ∈ A) :
    {x : α // x ∈ A} ≃ Bool where
  toFun x := e x.val
  invFun b := ⟨e.symm b, h _⟩
  left_inv x := by ext; exact e.symm_apply_apply x.val
  right_inv b := e.apply_symm_apply b

private def finiteMachine (M : TM2ComputableAux Bool Bool) : FinTM2 where
  K := M.tm.K
  kDecidableEq := M.tm.kDecidableEq
  kFin := M.tm.kFin
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := Restricted (boolPool M)
  Λ := M.tm.Λ
  main := M.tm.main
  ΛFin := M.tm.ΛFin
  σ := M.tm.σ
  initialState := M.tm.initialState
  σFin := M.tm.σFin
  Γk₀Fin := finiteAlphabet (boolPool M) M.tm.k₀
  m l := restrict (boolPool M) (M.tm.m l) (fits_pool _ _ l)

/-- Restrict every work stack to its finite alphabet, keeping the input and output
identifications with bits unchanged. -/
def finiteAux (M : TM2ComputableAux Bool Bool) : TM2ComputableAux Bool Bool where
  tm := finiteMachine M
  inputAlphabet := restrictEquiv M.inputAlphabet (input_mem M)
  outputAlphabet := restrictEquiv M.outputAlphabet (output_mem M)

/-- Every machine produced by finite alphabet normalization has finite work stacks' alphabets. -/
@[instance_reducible] def finiteAuxAlphabet (M : TM2ComputableAux Bool Bool) (k : (finiteAux M).tm.K) :
    Fintype ((finiteAux M).tm.Γ k) := finiteAlphabet (boolPool M) k

private theorem init_input (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (initList M w).stk M.k₀ = w := by
  simp [initList]

private theorem halt_output (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (haltList M w).stk M.k₁ = w := by
  simp [haltList]

private theorem erase_input (M : TM2ComputableAux Bool Bool) (w : List Bool) :
    erase (boolPool M) (initList (finiteAux M).tm (w.map (finiteAux M).inputAlphabet.invFun)) =
      initList M.tm (w.map M.inputAlphabet.invFun) := by
  change TM2.Cfg.mk (some M.tm.main) M.tm.initialState (eraseStacks (boolPool M) _) = _
  congr 1
  funext k
  by_cases h : k = M.tm.k₀
  · subst k
    change List.map Subtype.val ((initList (finiteAux M).tm _).stk (finiteAux M).tm.k₀) =
      (initList M.tm _).stk M.tm.k₀
    rw [init_input (finiteAux M).tm, init_input M.tm]
    change List.map Subtype.val (w.map (fun b =>
      (⟨M.inputAlphabet.symm b, input_mem M _⟩ : Restricted (boolPool M) M.tm.k₀))) = _
    rw [List.map_map]
    rfl
  · simp [eraseStacks, initList, finiteAux, finiteMachine, h]

private theorem erase_output (M : TM2ComputableAux Bool Bool) (w : List Bool) :
    erase (boolPool M) (haltList (finiteAux M).tm (w.map (finiteAux M).outputAlphabet.invFun)) =
      haltList M.tm (w.map M.outputAlphabet.invFun) := by
  change TM2.Cfg.mk none M.tm.initialState (eraseStacks (boolPool M) _) = _
  congr 1
  funext k
  by_cases h : k = M.tm.k₁
  · subst k
    change List.map Subtype.val ((haltList (finiteAux M).tm _).stk (finiteAux M).tm.k₁) =
      (haltList M.tm _).stk M.tm.k₁
    rw [halt_output (finiteAux M).tm, halt_output M.tm]
    change List.map Subtype.val (w.map (fun b =>
      (⟨M.outputAlphabet.symm b, output_mem M _⟩ : Restricted (boolPool M) M.tm.k₁))) = _
    rw [List.map_map]
    rfl
  · simp [eraseStacks, haltList, finiteAux, finiteMachine, h]

/-- A polynomial-time witness over Boolean strings admits a machine with finite
alphabets on all stacks, with its original time polynomial. -/
def normalize {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id f where
  toTM2ComputableAux := finiteAux M.toTM2ComputableAux
  time := M.time
  outputsFun w := by
    apply restrictExecution (boolPool M.toTM2ComputableAux)
      (fits_pool _ _)
    rw [erase_input, erase_output]
    exact M.outputsFun w

/-- The value alphabets on all stacks of the normalized witness are finite. -/
@[instance_reducible] def normalizeAlphabet {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) (k : (normalize M).tm.K) :
    Fintype ((normalize M).tm.Γ k) := finiteAuxAlphabet M.toTM2ComputableAux k

end

end QSampVerif.FiniteStackAlphabet
