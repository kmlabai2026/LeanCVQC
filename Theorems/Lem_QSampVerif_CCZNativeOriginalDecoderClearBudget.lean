import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowBell
import Theorems.Lem_QSampVerif_IdealSource
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

/-- Unpacking and reordering an original physical Bell word preserves all its bits. -/
theorem originalDecoderClearBell_injective {v : ℕ} (π : Equiv.Perm (Positions v)) :
    Function.Injective (originalDecoderClearBell (v := v) π) := by
  intro a b h
  apply (packBellWords v 1).symm.injective
  funext j
  rw [show j = 0 from Subsingleton.elim j 0]
  let l := (packBellWords v 1).symm a 0
  let r := (packBellWords v 1).symm b 0
  have h' : (l.1 ∘ π,l.2 ∘ π) = (r.1 ∘ π,r.2 ∘ π) := h
  change l = r
  apply Prod.ext
  · funext i
    have e := congrFun (congrArg Prod.fst h') (π.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e
  · funext i
    have e := congrFun (congrArg Prod.snd h') (π.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e

/-- Summing every raw Bell outcome preserves the exact marginal on
the arbitrary jointly held reference. -/
theorem originalDecoderBell_marginal {v : ℕ} {Ref : Type*}
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) :
    (∑ w : Fin 11 → BellRecord v, amplitudeDensity (measureRawPairs v 11 φ w)) =
      traceExtracted (amplitudeDensity (fun x : (Fin 11 → BellRecord v) × Ref => φ x.1 x.2)) := by
  let W := bellReadMatrix v 11 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
  have hW : Wᴴ*W=1 := (bellReadMatrix_unitary v 11 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)).1
  ext r s
  simp only [Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,traceExtracted,Matrix.of_apply]
  let x := fun a => φ a r
  let y := fun a => φ a s
  have h (a : Fin 11 → BellRecord v) (b : Ref) : (W *ᵥ (fun i => φ i b)) a = measureRawPairs v 11 φ a b :=
    bellReadMatrix_clean v 11 φ a b
  simp only [← h]
  change (W *ᵥ x) ⬝ᵥ star (W *ᵥ y) = x ⬝ᵥ star y
  rw [dotProduct_comm,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hW,Matrix.vecMul_one,dotProduct_comm]

/-- The original accepted decoder clear rows at each fixed Pauli
history spend at most the incoming joint reference marginal. This
holds for arbitrary coherent data, pads and strict decoded labels. -/
theorem originalDecoderLiteralClearDensity_le_marginal {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → Word v × Word v)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) :
    originalDecoderLiteralClearDensity π cap F decoded q φ (1 : Matrix Ref Ref ℂ) ≤
      traceExtracted (amplitudeDensity (fun x : (Fin 11 → BellRecord v) × Ref => φ x.1 x.2)) := by
  let m : ℕ → ℕ := fun _ => Width v
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  let Y := FutureUseOutcomes m w accept 0 11
  let E := terminalReadOutcomesEquiv w accept 0 11
  let report (y : Y) (j : Fin 11) :=
    originalDecoderClearBell π (nativePacketAbsoluteOutcomes w accept 11 y j+(q j).1)
  have hReport : Function.Injective report := by
    intro y z h
    apply E.symm.injective
    funext j
    apply Subtype.ext
    have e := originalDecoderClearBell_injective π (congrFun h j)
    have equ := add_right_cancel e
    have hAt (x : Y) : nativePacketAbsoluteOutcomes w accept 11 x j = (E.symm x j).val := by
      have hWord := nativePacketAbsoluteOutcomes_fin w accept 11 x j
      exact (congrArg (nativePacketAbsoluteOutcomes w accept 11 x) (Nat.zero_add j.val).symm).trans hWord
    rw [hAt y,hAt z] at equ
    exact equ
  let ξ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  let row (y : Y) := (loadedSuffixPlain m (OriginalDecoderBasis v Ref) (originalDecoderPrepareAt v Ref π) w accept
    0 11 (futureUseMasksEquiv m 0 11 (fun i => q i.val)) y ξ) ∘ (originalDecoderFinalBasis v Ref).symm
  have hRow (y : Y) : row y = measureRawPairs v 11 φ (report y) := by
    funext r
    exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w accept q y ξ ((originalDecoderFinalBasis v Ref).symm r)
  change (∑ y : Y, amplitudeDensity ((1 : Matrix Ref Ref ℂ) *ᵥ row y)) ≤ _
  simp only [Matrix.one_mulVec,hRow]
  rw [← originalDecoderBell_marginal φ]
  let e : Y ↪ (Fin 11 → BellRecord v) := ⟨report,hReport⟩
  change (∑ y : Y, amplitudeDensity (measureRawPairs v 11 φ (e y))) ≤ _
  rw [← Finset.sum_map (f := fun w => amplitudeDensity (measureRawPairs v 11 φ w)) Finset.univ e]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro u _ _
  exact Matrix.PosSemidef.nonneg (Matrix.posSemidef_vecMulVec_self_star _)

end QSampVerif.TriorthogonalCCZ
