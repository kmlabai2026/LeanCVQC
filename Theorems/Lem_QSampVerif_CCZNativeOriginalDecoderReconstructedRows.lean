import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualReconstructed
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhysicalFault

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] decoderPhysicalPadTable decoderReconstructedPadTable originalDecoderPackedInput

private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private noncomputable def originalDecoderPackedFaultRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (ψ : Qubits 42 → R → ℂ) :
    (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ :=
  let C := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val)
  let F := originalDecoderEncodedLogicalInput (v := v) ψ
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) F
  fun w => C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w

/-- The reconstructed fault has one original control component on each
measured old data packet and a separate fixed component on the retained
old data packets. These are the clear rows of the original Bell decoder. -/
noncomputable def originalDecoderReconstructedRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : Keys v) (η : R → ℂ) :
    (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ :=
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
  originalDecoderPackedFaultRows (fun j => unpermutePhysicalPad π.symm (Q j)) (decodedPhaseInput η)

theorem originalDecoderReconstructedRows_formula {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : Keys v) (η : R → ℂ) :
    let d := originalDecoderReconstructedOutsidePauli bad syn
    let C := originalDecoderRetainedPauli (Ref := R) (fun i => ⟨(d i).x ∘ π,(d i).z ∘ π⟩)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderReconstructedRows π bad syn η =
      fun w => C *ᵥ bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ w := by
  intro d C ψ φ
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
  let p (j : Fin 42) := unpermutePhysicalPad π.symm (Q j)
  have hMeas : (fun j => p (decoderHData j)) = clearDecoderDataFault π (decoderMeasuredControlPads bad syn) := by
    funext j
    change unpermutePhysicalPad π.symm (decoderMeasuredControlPads bad syn j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm,clearDecoderDataFault]
  have hKeep : (fun j : OriginalDecoderOutsideData => p j.val) =
      fun j => (⟨(d j).x ∘ π,(d j).z ∘ π⟩ : Pad (Positions v)) := by
    funext j
    change unpermutePhysicalPad π.symm (d j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm]
  change (fun w => originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
    bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w) = _
  rw [hMeas,hKeep]

/-- A Pauli fault on a factored original decoder input keeps every
fresh H column unchanged and routes the fault to the original control
and retained data factors. -/
theorem originalDecoderPackedProduct_dataFault {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (D : RegisterBasis v 42 → R → ℂ) (H : (Fin 11 → BellRecord v) → ℂ)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (hΦ : originalDecoderPackedInput (fun a w r => D a r * H w) =
      fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) :
    originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) p D a r * H w) =
      fun x => (originalDecoderRetainedPauli (Ref := R) (fun j => p j.val) *ᵥ
        bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ (fun j => x.1 ⟨j,Nat.zero_le _⟩)) x.2 := by
  have hMove : (fun a w r => applyRegisterPads (Equiv.refl _) p D a r * H w) =
      fun a w r => applyRegisterPads (Equiv.refl _) p (fun a' r' => D a' r' * H w) a r := by
    funext a w r
    simp only [registerPads_explicit,mul_assoc]
  exact (congrArg originalDecoderPackedInput hMove).trans (originalDecoderPackedInput_dataFault p _ _ hΦ)

end QSampVerif.TriorthogonalCCZ
