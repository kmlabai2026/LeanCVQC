import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCleanDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActivePads
import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeHandoff
import Theorems.Lem_QSampVerif_TriorthogonalHonestRetained

set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 1100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

attribute [local irreducible] originalDecoderWorkingOutputEquiv originalDecoderWorkingOutput
  originalDecoderFinalOutsidePads originalDecoderFinalKeys originalDecoderRetainedPad

private noncomputable def magic : Qubits 3 → ℂ := fun b => (magicState (b 0,b 1,b 2) : ℂ)

/-- The ideal physical first magic triple under its original live keys,
tensored with the unchanged external column. -/
noncomputable def originalDecoderLiveMagicColumn {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : R → ℂ)
    (x : RegisterBasis v 3 × R) : ℂ := authenticatedMagicColumn π k x.1 * η x.2

/-- The original clear output before its final retained pad, on the
actual original physical decoder chart and arbitrary outside reference. -/
noncomputable def originalDecoderPlainMagicColumn {v : ℕ} {R : Type*} (η : R → ℂ)
    (x : OriginalDecoderPadReference v R) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (decodedColumns magic magic η) (originalDecoderWorkingOutput x) x.2.2

/-- The actual accepted original magic column is exactly the clear
physical output followed by the final retained pads. -/
theorem originalDecoderMagicColumn_finalPad {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (η : R → ℂ) :
    originalDecoderMagicColumn π o b η =
      originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) (1 : Matrix R R ℂ) *ᵥ
        originalDecoderPlainMagicColumn η := by
  let E := originalDecoderWorkingOutputEquiv v R
  let k := originalDecoderFinalKeys π o b
  let f (x : RegisterBasis v 42 × R) := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (decodedColumns magic magic η) x.1 x.2
  have hPlain (a : OriginalDecoderPadReference v R) :
      originalDecoderPlainMagicColumn η a = f (originalDecoderWorkingOutput a,a.2.2) := rfl
  have hΞ : originalDecoderPlainMagicColumn η ∘ E.symm = f := by
    funext x
    have h := originalDecoderWorkingOutputEquiv_apply (E.symm x)
    change E (E.symm x) = _ at h
    rw [Equiv.apply_symm_apply] at h
    simpa only [Function.comp_apply,hPlain] using congrArg f h.symm
  funext x
  have hPad := originalDecoderFinalOutsidePads_matrix π o b (1 : Matrix R R ℂ)
  dsimp only at hPad
  calc
    _ = encodeRegister v 42 π k (decodedColumns magic magic η) (E x).1 (E x).2 := by
      rw [originalDecoderWorkingOutputEquiv_apply]
      rfl
    _ = applyRegisterPads π k (encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩)
        (decodedColumns magic magic η)) (E x).1 (E x).2 :=
      (applyRegisterPads_encodeRegister π k _ _ _).symm
    _ = ((packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ f) (E x) := by
      rw [matrixTensorIdentity_mulVec,packetBankPadMatrix_mulVec]
      rfl
    _ = _ := by
      have h := Matrix.submatrix_mulVec_equiv (packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ))
        (originalDecoderPlainMagicColumn η) E E
      rw [hΞ] at h
      rw [hPad]
      exact (congrFun h x).symm


/-- Tracing the exact retired original decoder slots leaves the first
magic triple with precisely its retained pads and its joint reference. -/
theorem originalDecoderDecodedColumn_traceInactive {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : R → ℂ) :
    let E := originalDecoderActiveBasis v R
    let C (x : OriginalDecoderPadReference v R) :=
      encodeRegister v 42 π k (decodedColumns magic magic η) (originalDecoderWorkingOutput x) x.2.2
    traceExtracted ((amplitudeDensity C).submatrix E.symm E.symm) =
      amplitudeDensity (originalDecoderLiveMagicColumn π (k ∘ firstCandidateAddress) η) := by
  intro E C
  let F := Equiv.arrowCongr originalDecoderInactiveWorkingEquiv (Equiv.refl (Report v))
  let S := selectedRegister firstCandidateAddress (Report v)
  have hx (o : OriginalDecoderInactiveSlot → Report v) (x : RegisterBasis v 3 × R) :
      originalDecoderWorkingOutput (E.symm (o,x)) = S.symm (x.1,F o) := by
    apply S.injective
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · have h := originalDecoderActiveBasis_report (E.symm (o,x))
      change (E (E.symm (o,x))).2.1 = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    · have h := originalDecoderActiveBasis_inactive (E.symm (o,x))
      change (E (E.symm (o,x))).1 ∘ originalDecoderInactiveWorkingEquiv.symm = _ at h
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
  have hr (o : OriginalDecoderInactiveSlot → Report v) (x : RegisterBasis v 3 × R) :
      (E.symm (o,x)).2.2 = x.2 := by
    have h := congrArg (fun y => y.2.2) (E.apply_symm_apply (o,x))
    exact h
  ext x y
  let g (o : OutsideSelection firstCandidateAddress → Report v) :=
    let W := encodeRegister v 42 π k (decodedColumns magic magic η)
    W (S.symm (x.1,o)) x.2 * star (W (S.symm (y.1,o)) y.2)
  change (∑ o, C (E.symm (o,x)) * star (C (E.symm (o,y)))) = _
  have hg (o : OriginalDecoderInactiveSlot → Report v) :
      C (E.symm (o,x)) * star (C (E.symm (o,y))) = g (F o) := by
    simp only [C,g,hx,hr]
  simp only [hg]
  rw [F.sum_comp]
  exact traceDecodedSecondAndAncillas π k η x.1 y.1 x.2 y.2

end QSampVerif.TriorthogonalCCZ
