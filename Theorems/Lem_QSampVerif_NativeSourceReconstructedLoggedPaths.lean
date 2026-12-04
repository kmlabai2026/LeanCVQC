import Theorems.Lem_QSampVerif_NativeSourceForcedPhasePaths
import Theorems.Lem_QSampVerif_NativeSourceCanonicalPhase

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem nativeSourceReconstructedPhaseKet_apply {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ L bits) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseKet first next anchor axes decode coins pair z tail ψ u v raw =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
          retainedLayoutBasis n)
      nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n) := rfl

private theorem nativeSourceReconstructedBeforeKet_apply {n κ L : ℕ} (S : QFHEScheme)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (v : Qubits 9) (ψ : QState n) :
    nativeSourceReconstructedBeforeKet S κ L first next anchor axes decode pair z tail r v ψ =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
      retainedRecordedKet v θ ∘ retainedLayoutBasis n := rfl

private theorem nativeSourceReconstructedSectionRecord {n κ L bits : ℕ} {S : QFHEScheme}
    (first : RoundStep n) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (u : Qubits first.outW.length) :
    (((rspAttemptCoinsFromSections setup a).keygen,(rspAttemptCoinsFromSections setup a).encrypt,u) :
      SourceRecord S κ L first) = (a.1,a.2,u) := rfl

private theorem nativeSourceReconstructedPhaseOutput_apply {n κ L : ℕ} (S : QFHEScheme)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ =
      let θ := runLayered tail
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
      nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n) :=
  congrArg (fun χ : QState (regularTagWidth n) => nativeMarkedSecondLinear next anchor [] raw χ)
    (nativeSourceReconstructedBeforeKet_apply S first next anchor axes decode r pair z tail v ψ)

/-- The physical reconstructed compiler's ket is the same reserved
reply used by the retained density, with its cipher coins split out. -/
theorem nativeSourceReconstructedCompiledKet_eq {n κ L bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n))
    (r : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) (ψ : QState n) :
    nativeSourceReconstructedPhaseKet first next anchor axes decode (rspAttemptCoinsFromSections setup a)
      pair z tail ψ r.1 r.2.1 r.2.2 =
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
        (a.1,a.2,r.1) r.2.1 r.2.2 ψ := by
  let c := rspAttemptCoinsFromSections setup a
  let replay (row : SourceRecord S κ L first) :=
    let θ := runLayered tail
      (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z row ψ ∘ retainedLayoutBasis n)
    nativeMarkedSecondLinear next anchor [] r.2.2 (retainedRecordedKet r.2.1 θ ∘ retainedLayoutBasis n)
  have hLeft : nativeSourceReconstructedPhaseKet first next anchor axes decode c pair z tail ψ r.1 r.2.1 r.2.2 =
      replay (c.keygen,c.encrypt,r.1) :=
    nativeSourceReconstructedPhaseKet_apply first next anchor axes decode c pair z tail r.1 r.2.1 r.2.2 ψ
  have hRow : replay (c.keygen,c.encrypt,r.1) = replay (a.1,a.2,r.1) :=
    congrArg replay (nativeSourceReconstructedSectionRecord first setup a r.1)
  have hRight : nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
      (a.1,a.2,r.1) r.2.1 r.2.2 ψ = replay (a.1,a.2,r.1) :=
    nativeSourceReconstructedPhaseOutput_apply S first next anchor axes decode (a.1,a.2,r.1) pair z tail r.2.1 r.2.2 ψ
  exact hLeft.trans (hRow.trans hRight.symm)

/-- The same protected raw branch labels are read after the original
reserved response of the guarded reconstructed circuit. -/
theorem nativeSourceReconstructedLogged_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (question : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r, (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let branches := nativeSourceReconstructedBranches S κ L first next anchor axes question decode pair z tail ψ
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    branches.density Finset.univ next anchor labels =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro branches x
  have h := nativeSourceReconstructedBranches_density_eq k S κ L first next anchor axes question decode pair z tail labels ψ
  exact h.trans (nativeSourceReconstructedPhase_average k S κ L first next anchor axes decode pair z tail labels ψ T e hLabel hKet)

/-- The original reconstructed phase and its reserved reply equal the
average of the guarded circuits on the original prepared question. -/
theorem nativeSourceReconstructedLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r, (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z
        (reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes) (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro choose K x
  have h := nativeSourceReconstructedPhase_paths k S κ L first next anchor axes reference decode pair z history ψ
  exact h.trans (nativeSourceReconstructedLogged_average k S κ L first next anchor axes (preparationQuestion 9 axes)
    decode pair z (reconstructionCircuit (retainedLabelLayout (nativeSourceWidth n k)) axes)
    (nativeSourceLabels history) ψ T e hLabel hKet)

/-- The forced-axis phase preserves the original probability of each
independent twist and axis choice and keeps its two actual replies in
the selected guarded call. -/
theorem nativeSourceForcedLogged_labelPaths {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k))
    (T : (Qubits i.val × SourceAxisRequest) → RSPAttemptCipherCoins S κ L →
      NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ w a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T w a).call.Report)
    (hLabel : ∀ w a r, (T w a).label ((T w a).call.record (e w a r)) = r.2.1)
    (hKet : ∀ (w : Qubits i.val × SourceAxisRequest) a r,
      (T w a).call.ket (e w a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
        nativeSourceReconstructedPhaseOutput S κ L first next anchor (forcedSourceAxes i w.2) decode
          pair z (defectRecordedTail (nativeSourceWidth n k) axes i side w.1) (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let K := nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ w : Qubits i.val × SourceAxisRequest, ∑ a : RSPAttemptCipherCoins S κ L,
        nativeSourceRetainedAdviceWeight S κ L (.inr (((some i,side),pair),z)) • (T w a).call.publicDensityStep
          (fun prev raw => prev ++ [(T w a).label ((T w a).call.record raw)]) x := by
  intro choose K x
  let f : SourcePhysicalPhaseMode := .inr (((some i,side),pair),z)
  have h := nativeSourceForcedPhase_labelPaths k S κ L first next anchor axes reference decode i side pair z history ψ
  refine h.trans (Finset.sum_congr rfl fun w _ => ?_)
  have hAt := nativeSourceReconstructedLogged_average k S κ L first next anchor (forcedSourceAxes i w.2)
    (forcedSourceQuestion i w.2) decode pair z (defectRecordedTail (nativeSourceWidth n k) axes i side w.1)
    (nativeSourceLabels history) ψ (T w) (e w) (hLabel w) (hKet w)
  refine (congrArg (fun V => nativeSourceRetainedExtraWeight f • V) hAt).trans ?_
  simp only [Finset.smul_sum,smul_smul,nativeSourceRetainedAdviceWeight,mul_comm (nativeSourceRetainedExtraWeight f)]
  rfl

end QSampVerif.HNTest.NativeLabel
