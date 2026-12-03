import Theorems.Lem_QSampVerif_TriorthogonalHonestNodeSupplied

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical

/-- Physical basis indices for all discarded decoded ciphertexts in an
iterative run, distinct from the original verifier report entries. -/
abbrev HonestCCZTreeDiscarded (v : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => (Fin 14 → HonestCCZTreeDiscarded v d) × (OutsideSelection firstCandidateAddress → Report v)

noncomputable instance honestCCZTreeDiscardedFintype (v d : ℕ) : Fintype (HonestCCZTreeDiscarded v d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Fin 14 → HonestCCZTreeDiscarded v d) ×
      (OutsideSelection firstCandidateAddress → Report v)))

private noncomputable def nodeInput {v : ℕ} (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) :
    RegisterBasis v 42 → Unit → ℂ :=
  encodeRegister v 42 π k (fun a t => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) t)

private noncomputable def takeCandidate {v : ℕ} (p : RegisterKeys v 42 × (RegisterBasis v 42 → Unit → ℂ))
    (aux : OutsideSelection firstCandidateAddress → Report v) : RegisterKeys v 3 × (RegisterBasis v 3 → ℂ) :=
  (p.1 ∘ firstCandidateAddress, fun a => p.2 ((selectedRegister firstCandidateAddress (Report v)).symm (a,aux)) ())

/-- Execute the original physical iterative schedule. Each parent literally
consumes the fourteen ciphertext columns output by its children. A basis
index for each discarded register specifies the corresponding trace slice. -/
noncomputable def honestCCZTreePhysical {v : ℕ} (π : Equiv.Perm (Positions v)) :
    {d : ℕ} → HonestCCZTree v d → HonestCCZTreeReports v d → HonestCCZTreeDiscarded v d →
      Option (RegisterKeys v 3 × (RegisterBasis v 3 → ℂ))
  | _, .leaf k, _, _ => some (k,authenticatedMagicColumn π k)
  | _+1, .node children k fresh, raw, e => do
    let cs ← collectPresent (fun i => honestCCZTreePhysical π (children i) (raw.1 i) (e.1 i))
    let out ← runHonestNodeSupplied π (useChildMagicKeys fresh (fun i => (cs i).1)) (fun i => (cs i).2)
      k (nodeInput π k) raw.2
    pure (takeCandidate out e.2)

private theorem collect_none_of {I A : Type*} (f : I → Option A) (i : I) (h : f i = none) :
    collectPresent f = none := by
  unfold collectPresent
  exact dif_neg (fun hall => by simpa [h] using hall i)

private theorem collect_all {I A : Type*} (f : I → Option A) (b : I → A)
    (h : ∀ i, f i = some (b i)) : collectPresent f = some b := by
  have ht (i : I) : (f i).isSome := by rw [h]; rfl
  unfold collectPresent
  rw [dif_pos ht]
  congr 1
  funext i
  exact Option.some.inj ((Option.some_get (ht i)).trans (h i))

universe u

private theorem bindSome {A B : Type u} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
private theorem bindNone {A B : Type u} (f : A → Option B) : (none >>= f) = none := rfl

private theorem discardedProduct_weight {v d : ℕ}
    (C : Fin 14 → HonestCCZTreeDiscarded v d → ℂ)
    (outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ)
    (hC : ∀ i, (∑ z, ‖C i z‖ ^ 2) = 1) (hOutside : (∑ o, ‖outside o‖ ^ 2) = 1) :
    (∑ e : HonestCCZTreeDiscarded v (d+1), ‖(∏ i, C i (e.1 i)) * outside e.2‖ ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hOutside, mul_one, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i z => ‖C i z‖ ^ 2)]
  simp only [hC, Finset.prod_const_one]

/-- The exact output of a physical iterative execution, at any original
report history, factors into the keyed honest CCZ state and a normalized
independent discarded environment. The verifier rejects exactly when its
own chronological report trace does. -/
theorem honestCCZTreePhysical_certificate {v d : ℕ} (π : Equiv.Perm (Positions v))
    (T : HonestCCZTree v d) (raw : HonestCCZTreeReports v d) :
    match honestCCZTreeTrace π T raw with
    | none => ∀ e, honestCCZTreePhysical π T raw e = none
    | some out => ∃ env : HonestCCZTreeDiscarded v d → ℂ,
      (∑ e, ‖env e‖ ^ 2) = 1 ∧
      ∀ e, honestCCZTreePhysical π T raw e =
        some (out.1, (out.2 * env e) • authenticatedMagicColumn π out.1) := by
  induction T with
  | leaf k =>
    change ∃ env : Unit → ℂ, (∑ e, ‖env e‖ ^ 2) = 1 ∧
      ∀ e, some (k,authenticatedMagicColumn π k) = some (k,(1 * env e) • authenticatedMagicColumn π k)
    exact ⟨fun _ => 1, by simp, by simp⟩
  | @node d children k fresh ih =>
    let tr (i : Fin 14) := honestCCZTreeTrace π (children i) (raw.1 i)
    by_cases hv : ∀ i, (tr i).isSome
    · let child (i : Fin 14) := (tr i).get (hv i)
      have hc (i : Fin 14) : tr i = some (child i) := (Option.some_get (hv i)).symm
      have hC (i : Fin 14) : ∃ C : HonestCCZTreeDiscarded v d → ℂ,
          (∑ e, ‖C e‖ ^ 2) = 1 ∧
          ∀ e, honestCCZTreePhysical π (children i) (raw.1 i) e =
            some ((child i).1, ((child i).2 * C e) • authenticatedMagicColumn π (child i).1) := by
        have h := ih i (raw.1 i)
        change (match tr i with
          | none => _
          | some out => ∃ C : HonestCCZTreeDiscarded v d → ℂ,
              (∑ e, ‖C e‖ ^ 2) = 1 ∧ ∀ e, honestCCZTreePhysical π (children i) (raw.1 i) e =
                some (out.1,(out.2 * C e) • authenticatedMagicColumn π out.1)) at h
        rw [hc] at h
        exact h
      choose C hWeight hCeq using hC
      have hCollect := collect_all tr child hc
      let K := fun i => (child i).1
      let S := useChildMagicKeys fresh K
      let t := honestNodeTrace Unit π S k raw.2
      have hTrace : honestCCZTreeTrace π (.node children k fresh) raw =
          (do let out ← t; pure (out.1 ∘ firstCandidateAddress, (∏ i,(child i).2) * out.2)) := by
        unfold honestCCZTreeTrace
        change (do
          let p ← collectPresent tr
          let out ← honestNodeTrace Unit π (useChildMagicKeys fresh (fun i => (p i).1)) k raw.2
          pure (out.1 ∘ firstCandidateAddress,(∏ i,(p i).2) * out.2)) = _
        rw [hCollect]
        rfl
      have hPhys (e : HonestCCZTreeDiscarded v (d+1)) :
          honestCCZTreePhysical π (.node children k fresh) raw e =
            ((runHonestNode π S k (nodeInput π k) raw.2).map (fun p =>
              (p.1,(∏ i,(child i).2 * C i (e.1 i)) • p.2))).map (fun out => takeCandidate out e.2) := by
        unfold honestCCZTreePhysical
        rw [collect_all _ _ (fun i => hCeq i (e.1 i)), bindSome]
        change (do
          let out ← runHonestNodeSupplied π S
            (fun i => ((child i).2 * C i (e.1 i)) • authenticatedMagicColumn π (K i)) k (nodeInput π k) raw.2
          pure (takeCandidate out e.2)) = _
        rw [runHonestNodeSupplied_child_scale]
        cases runHonestNode π S k (nodeInput π k) raw.2 <;> rfl
      rw [hTrace]
      cases ht : t with
      | none =>
        change ∀ e, honestCCZTreePhysical π (.node children k fresh) raw e = none
        intro e
        rw [hPhys]
        have hZero : runHonestNode π S k (nodeInput π k) raw.2 = none := by
          unfold nodeInput
          rw [runHonestNode_factor, show honestNodeTrace Unit π S k raw.2 = none from ht]
          rfl
        rw [hZero]
        rfl
      | some top =>
        obtain ⟨outside,hOutside,f,hRun,hFactor⟩ := runHonestNode_retained_factor π S k top.1
          (fun _ : Unit => 1) raw.2 top.2 ht
        let env (e : HonestCCZTreeDiscarded v (d+1)) := (∏ i, C i (e.1 i)) * outside e.2
        refine ⟨env,discardedProduct_weight C outside hWeight hOutside,?_⟩
        intro e
        rw [hPhys, show runHonestNode π S k (nodeInput π k) raw.2 = some (top.1,f) from hRun]
        simp only [Option.map_some]
        congr 2
        apply Prod.ext
        · rfl
        · funext a
          change (∏ i,(child i).2 * C i (e.1 i)) *
              f ((selectedRegister firstCandidateAddress (Report v)).symm (a,e.2)) () =
            (((∏ i,(child i).2) * top.2) * env e) * authenticatedMagicColumn π (top.1 ∘ firstCandidateAddress) a
          rw [hFactor, Finset.prod_mul_distrib]
          unfold env
          ring
    · obtain ⟨i,hi⟩ := not_forall.mp hv
      have hi' : tr i = none := by
        cases he : tr i
        · rfl
        · exact (hi (by rw [he]; rfl)).elim
      have hc := ih i (raw.1 i)
      change (match tr i with | none => _ | some _ => _) at hc
      rw [hi'] at hc
      have hTrace : honestCCZTreeTrace π (.node children k fresh) raw = none := by
        unfold honestCCZTreeTrace
        change (collectPresent tr >>= _) = none
        rw [collect_none_of tr i hi']
        rfl
      rw [hTrace]
      intro e
      unfold honestCCZTreePhysical
      rw [collect_none_of _ i (hc (e.1 i))]
      rfl

end QSampVerif.TriorthogonalCCZ
