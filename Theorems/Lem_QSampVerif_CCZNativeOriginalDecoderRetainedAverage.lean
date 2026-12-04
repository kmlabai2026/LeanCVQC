import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads
import Theorems.Lem_QSampVerif_ProtocolTargetPacketBankAverage

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix Kronecker

/-- Original packets left in the live decoder register at its final
boundary, along with the distinction between old data and receivers. -/
abbrev OriginalDecoderRetainedPacket := OriginalDecoderOutsideData ⊕ Fin 11

/-- The original retained pad book is exactly the independent pads on
the old data packets and fresh receivers in the final physical chart. -/
def originalDecoderRetainedKeyEquiv (v : ℕ) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderRetainedPacket → Pad (Positions v)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm

def originalDecoderRetainedReportEquiv (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ (OriginalDecoderRetainedPacket → Report v) × Ref :=
  (Equiv.prodAssoc (OriginalDecoderOutsideData → Report v) (Fin 11 → Report v) Ref).symm.trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.prodCongr (Equiv.refl _))

theorem originalDecoderRetainedPad_packetBank {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderRetainedReportEquiv v Ref
    originalDecoderRetainedPad π o T =
      (packetBankPadMatrix π (originalDecoderRetainedKeyEquiv v o) ⊗ₖ T).submatrix E E := by
  intro E
  let P := originalDecoderRetainedKeyEquiv v o
  let aKey (x : OriginalDecoderPadReference v Ref) (i : OriginalDecoderRetainedPacket) :=
    rawZIndex π (P i) ((E x).1 i)
  let phase (x : OriginalDecoderPadReference v Ref) (i : OriginalDecoderRetainedPacket) :=
    sign ((P i).z ⬝ᵥ ((E x).1 i+(P i).x))
  ext x y
  have hPull : (E y).1 = aKey x ↔
      y.1 = (fun i => rawZIndex π (o.1 i) (x.1 i)) ∧
        y.2.1 = (fun j => rawZIndex π (o.2 j) (x.2.1 j)) := by
    constructor
    · intro h
      exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun j => congrFun h (.inr j))⟩
    · rintro ⟨h₁,h₂⟩
      funext i
      cases i with
      | inl i => exact congrFun h₁ i
      | inr i => exact congrFun h₂ i
  have hPhase : (∏ i, phase x i) =
      (∏ i : OriginalDecoderOutsideData, sign ((o.1 i).z ⬝ᵥ (x.1 i+(o.1 i).x))) *
        (∏ j : Fin 11, sign ((o.2 j).z ⬝ᵥ (x.2.1 j+(o.2 j).x))) := by
    rw [Fintype.prod_sum_type]
    rfl
  unfold originalDecoderRetainedPad
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,packetBankPadMatrix]
  change (if y.1 = _ ∧ y.2.1 = _ then _ else 0) =
    (if (E y).1 = aKey x then ∏ i, phase x i else 0) * T x.2.2 y.2.2
  rw [hPhase,ite_mul,zero_mul]
  exact if_congr hPull.symm rfl rfl

/-- Averaging only the original retained decoder pad book gives the
physical maximally mixed packet reference, with the exact external
partial trace. The shared trap permutation disappears from this law. -/
theorem originalDecoderRetainedPad_average {v : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v))
    (ρ : Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ) :
    let E := originalDecoderRetainedReportEquiv v Ref
    let U (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    (Fintype.card (OriginalDecoderOutsidePads v) : ℂ)⁻¹ •
      (∑ o : OriginalDecoderOutsidePads v, U o * ρ * (U o)ᴴ) =
      (liveReference (OriginalDecoderRetainedPacket → Report v)
        (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
  intro E U
  unfold U
  simp only [originalDecoderRetainedPad_packetBank]
  exact packetBankPadMatrix_indexed_average_on π E (originalDecoderRetainedKeyEquiv v) ρ

end QSampVerif.TriorthogonalCCZ
