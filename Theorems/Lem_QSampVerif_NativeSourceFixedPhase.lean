import Theorems.Lem_QSampVerif_NativeSourcePhaseExtraction

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Classical Matrix

private theorem runLayered_scale_at {n : ℕ} (C : Layered n) (c : ℂ) (ψ : QState n) (x : Qubits n) :
    runLayered C (c • ψ) x = c * runLayered C ψ x := by
  simpa only [nativeCircuitLinear_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun ((nativeCircuitLinear C).map_smul c ψ) x

/-- With the nonchallenged key and encryption coins fixed, the physical
phase dispatcher acts directly on the literal prover response. The one
remaining scalar is exactly the fair coin amplitude in the matrix
experiment. -/
theorem DefectRecordLayout.extractPhaseCircuit_fixedSeed {n m : ℕ} {S : QFHEScheme} {κ L bits : ℕ}
    (D : DefectRecordLayout n m) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits)
    (raw : Qubits first.outW.length) (input : QState n) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (initial : QState m)
    (hInit : ∀ y, D.dirtySpace y → initial y = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ coreWire m 2)) :
    let r : SourceRecord S κ L first := (coins.keygen,coins.encrypt,raw)
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    x (coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
    (∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) =
      Steane.onRegister (regularTagInputWire n) (response (some first) packet input raw) y) →
    c * runLayered (D.extractPhaseCircuit next anchor pair z tail)
      (withPacket (n := m) (packet := 2) initial (fun _ => false)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ coreWire m 2) ∘ D.data) := by
  intro r row packet c H hActive hRow hControl hOutcome hInput
  let C := D.extractPhaseCircuit next anchor pair z tail
  let P := withPacket (n := m) (packet := 2) initial (fun _ => false)
  have hInit' (y : Qubits m) (hy : D.dirtySpace y) : (c • initial) y = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,hInit y hy,mul_zero]
  have hCompiled : compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) input r =
      c • response (some first) packet input raw := rfl
  have hInput' (y : Qubits (regularTagWidth n)) :
      (c • initial) (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = Steane.onRegister (regularTagInputWire n)
        (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
          ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) input r) y := by
    simp only [Pi.smul_apply,hInput,hCompiled,Steane.onRegister]
    split <;> simp only [smul_zero]
  have hPacket : withPacket (n := m) (packet := 2) (c • initial) (fun _ => false) = c • P := by
    funext y
    simp only [P,withPacket,Pi.smul_apply]
    split <;> simp only [smul_zero]
  change c * runLayered C P x = _
  rw [← runLayered_scale_at C c P x,← hPacket]
  exact D.extractPhaseCircuit_recorded S κ L first next anchor axes decode r input pair z tail
    (c • initial) hInit' x hx hActive hRow hControl hOutcome hInput'

end QSampVerif.HNTest.NativeLabel
