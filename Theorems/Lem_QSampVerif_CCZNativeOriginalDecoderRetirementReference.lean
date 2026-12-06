import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderJointReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original eleven-Bell joint reference is preserved by dropping
the fully consumed Bell chart and summing the exact inactive decoder
labels. The remaining reference is on the original three live packets
and the same external register. -/
theorem originalDecoderTerminalInactive_reference {v : ℕ} {R O : Type*} [Fintype R] [DecidableEq R] [Fintype O]
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11) ℂ) :
    let E := originalDecoderFinalBasis v (OriginalDecoderPadReference v R)
    let D := originalDecoderActiveBasis v R
    let H := (G.submatrix id E.symm).submatrix id D.symm
    let Λ := (liveReference (Inactive v) Ω).submatrix D D
    (∑ a : Inactive v, refMass Ω (discardedResourceResidual H a)) =
      refMass (originalDecoderJointReference Λ 11) G := by
  intro E D H Λ
  let W := G.submatrix id E.symm
  have hRetire : (∑ a : Inactive v, refMass Ω (discardedResourceResidual H a)) = refMass Λ W := by
    have h := originalDecoderInactiveOuter_reference (v := v) W Ω
    dsimp only at h
    exact h
  calc
    _ = refMass Λ W := hRetire
    _ = refMass (Λ.submatrix E E) G := refMass_reindex_columns G Λ E.symm
    _ = _ := congrArg (fun X => refMass X G) (originalDecoderJointReference_terminal Λ).symm

/-- The retirement reference also applies to the enumeration transported
by the actual original physical decoder placement. -/
theorem originalDecoderTerminalInactive_reference_on {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (I : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11))
    (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11) ℂ) :
    let B := OriginalDecoderBasis v (OriginalDecoderPadReference v R) 11
    let E := originalDecoderFinalBasis v (OriginalDecoderPadReference v R)
    let D := originalDecoderActiveBasis v R
    let H := (G.submatrix id E.symm).submatrix id D.symm
    let Λ := (liveReference (Inactive v) Ω).submatrix D D
    (∑ a : Inactive v, refMass Ω (discardedResourceResidual H a)) =
      @refMass B O I _ (originalDecoderJointReference Λ 11) G := by
  intro B E D H Λ
  have h := originalDecoderTerminalInactive_reference Ω G
  dsimp only at h
  exact h.trans (congrArg (fun J : Fintype B => @refMass B O J _ (originalDecoderJointReference Λ 11) G)
    (Subsingleton.elim _ I))

end QSampVerif.TriorthogonalCCZ
