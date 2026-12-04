import Theorems.Lem_QSampVerif_NativeSourceMarkedSidePacket
import Theorems.Lem_QSampVerif_NativeSourceMarkedBranchPlacement
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private theorem sourceSiteEffects_smul {n : ℕ} (L : RotationLayout n) (axes : Fin 9 → Axis)
    (v : Qubits 9) (z : ℂ) (ψ : QState n) (sites : List (Fin 9)) :
    applySiteEffects L axes v (z • ψ) sites = z • applySiteEffects L axes v ψ sites := by
  induction sites with
  | nil => rfl
  | cons i t ih =>
    simp only [applySiteEffects,ih]
    funext x
    simp only [siteMix,apply1,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem sourceSignedBranch_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (z : ℂ) (ψ : QState n) :
    MarkedKeepLayout.signedBranch B anchor decoded active good (z • ψ) =
      z • MarkedKeepLayout.signedBranch B anchor decoded active good ψ := by
  funext y
  simp only [MarkedKeepLayout.signedBranch,Matrix.mulVec_smul,map_smul,sourceSiteEffects_smul,← smul_sub]
  by_cases h : y (retainedDefectWire n) = true <;> cases active <;> cases good <;>
    simp only [h,if_pos,if_false,Bool.false_eq_true,Pi.smul_apply,smul_zero]

/-- The fixed physical branch up to its selected and reset retained
label is homogeneous in the first-response amplitude. -/
theorem nativeMarkedBeforeReply_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting)
    (active good : Bool) (t : MarkedContinuationSetting) (label : Qubits 9) (z : ℂ) (ψ : QState n) :
    resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good (z • ψ))) =
      z • resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)) := by
  have hReset (u : QState (regularTagWidth n)) : resetMarkedReport label (z • u) = z • resetMarkedReport label u := by
    funext y
    simp only [resetMarkedReport,reportSlice,Pi.smul_apply]
    split <;> simp only [smul_zero]
  simp only [sourceSignedBranch_smul,Steane.runLayered_smul,hReset]

/-- The actual chronologically measured marked reply is linear on each
fixed raw path. The original fair ciphertext weight can be moved from
its first response to the final physical branch. -/
theorem nativeMarkedRoundBranch_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting)
    (active good : Bool) (t : MarkedContinuationSetting) (message : Str) (label : Qubits 9)
    (z : ℂ) (ψ : QState n) (raw : Qubits B.outW.length) :
    nativeMarkedRoundBranch B anchor decoded active good t message label raw (z • ψ) =
      z • nativeMarkedRoundBranch B anchor decoded active good t message label raw ψ := by
  simp only [nativeMarkedRoundBranch_eq_second,nativeMarkedBeforeReply_smul,map_smul]

private theorem markedPairContinuation_phase (n : ℕ) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (twirl : Qubits 19) (phase : Bool) :
    nativeMarkedContinuationWord n (.paired f) axes twirl phase =
      nativeMarkedContinuationWord n (.paired f) axes twirl false := rfl

/-- On a fixed original cipher record, the first physical response is
weighted by the square root of the original uniform cipher probability. -/
theorem nativeSourceCompiledFirstState_scale {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (q : Question 9) (r : SourceRecord S κ L first) (ψ : QState n) :
    compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r =
      (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • response (some first) (nativeSourceOriginalPacket S κ L first q r).1 ψ
        (show Outcome (some first) from r.2.2) := by
  rcases r with ⟨g,enc,a⟩
  rfl

private theorem markedPairKet_signedBranches {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (ψ : QState n) :
    let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    nativeSourceMarkedPairKet S κ L first next c f axes r ψ ψ =
      (MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).1 recorded,
        MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).2 recorded) := rfl

attribute [local irreducible] nativeSourceMarkedSideRecordOp nativeSourceMarkedPairKet nativeMarkedContinuationWord
  compiledCHSHFirstState nativeSourceOriginalPacket MarkedKeepLayout.signedBranch nativeMarkedRoundBranch

/-- The positive side of the original source operator, before the
reserved raw reply, is the selected physical chart. -/
theorem nativeSourceMarkedSideRecordOp_branch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (axes : SourceAxisRequest) (r : SourceRecord S κ L first)
    (twirl : Qubits 19) (phase : Bool) (label : Qubits 9) (ψ : QState n) :
    let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let t : MarkedContinuationSetting := ⟨.paired f,c.axes,twirl,phase⟩
    nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ =
      resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor decoded true good recorded)) := by
  intro recorded decoded good t
  rw [nativeSourceMarkedSideRecordOp_apply]
  have hPair : nativeSourceMarkedPairKet S κ L first next c f axes r ψ ψ =
      (MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).1 recorded,
        MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).2 recorded) :=
    markedPairKet_signedBranches S κ L first next c f axes r ψ
  simp only [hPair,retainedRecordedKet_chart,t,MarkedContinuationSetting.word,good,
    markedPairContinuation_phase n f c.axes twirl phase]
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true]

/-- The original key and encryption choice supplies exactly its
probability amplitude to the selected marked record on the retained chart. -/
theorem nativeSourceMarkedSideRecordOp_unweighted {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) (phase : Bool)
    (label : Qubits 9) (ψ : QState n) :
    let q := preparationQuestion 9 axes
    let packet := (nativeSourceOriginalPacket S κ L first q r).1
    let firstKet := response (some first) packet ψ (show Outcome (some first) from r.2.2)
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let t : MarkedContinuationSetting := ⟨.paired f,c.axes,twirl,phase⟩
    nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ =
      (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) •
        resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor decoded true good firstKet)) := by
  intro q packet firstKet decoded good t
  let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r
  let factor : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let prepared (v : QState n) := resetMarkedReport label (runLayered (t.word n)
    (MarkedKeepLayout.signedBranch next c.anchor decoded true good v))
  have hFirst : recorded = factor • firstKet := nativeSourceCompiledFirstState_scale S κ L first q r ψ
  have hRecord : nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ = prepared recorded :=
    nativeSourceMarkedSideRecordOp_branch S κ L first next c f right axes r twirl phase label ψ
  have hScale : prepared (factor • firstKet) = factor • prepared firstKet :=
    nativeMarkedBeforeReply_smul next c.anchor decoded true good t label factor firstKet
  exact hRecord.trans ((congrArg prepared hFirst).trans hScale)

/-- Move the original first-reply amplitude through the selected chart
and the reserved physical response. -/
theorem nativeMarkedSecondLinear_scaled_roundBranch {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits next.outW.length) (z : ℂ) (φ ψ : QState n)
    (h : φ = z • ψ) :
    nativeMarkedSecondLinear next anchor message raw (resetMarkedReport label
      (runLayered (t.word n) (MarkedKeepLayout.signedBranch next anchor decoded active good φ))) =
        z • nativeMarkedRoundBranch next anchor decoded active good t message label raw ψ := by
  rw [← nativeMarkedRoundBranch_eq_second,h,nativeMarkedRoundBranch_smul]

end QSampVerif.HNTest.NativeLabel
