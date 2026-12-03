import Theorems.Lem_QSampVerif_HNNativeTwirlCpa
import Theorems.Lem_QSampVerif_NativeMarkedMeasurement
import Theorems.Lem_QSampVerif_HNNativeSourceDecomposition
import Theorems.Lem_QSampVerif_RSPMarkedDefectRecord

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli NativeMarkedOutcome
open scoped Matrix

/-- The marked experiment extracts the complete retained chart into fresh
registers before either projecting it or reconstructing its labels. -/
def nativeMarkedExtraction {n : ℕ} (B : RoundStep n) (anchor : Fin 9) : Layered (regularTagWidth n) :=
  nativeDephasingReadoutWord B anchor 2 false
    (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit)

theorem nativeMarkedExtraction_apply {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState n) :
    runLayered (nativeMarkedExtraction B anchor) (Steane.onRegister (regularTagInputWire n) ψ) =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ) := by
  rw [nativeMarkedExtraction, run_nativeDephasingReadoutWord_source]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rfl

private theorem replace_same_register {m k : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m) (y z : Qubits k) :
    Steane.replaceBits e (Steane.replaceBits e x y) z = Steane.replaceBits e x z := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h,
      Steane.replaceBits_outside _ _ _ _ h]

theorem nativeMarkedExtraction_fiber {n m : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (data : Fin (regularTagWidth n) ↪ Fin m) (ψ : QState m) (x : Qubits m) (φ : QState n)
    (hInput : ∀ z, ψ (Steane.replaceBits data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (y : Qubits (regularTagWidth n)) :
    runLayered (Steane.embedCircuit data (nativeMarkedExtraction B anchor)) ψ (Steane.replaceBits data x y) =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ) y := by
  rw [Steane.runEmbedded_apply, show (Steane.replaceBits data x y) ∘ data = y from
    funext (Steane.replaceBits_inside data x y)]
  have hFib : (fun z => ψ (Steane.replaceBits data (Steane.replaceBits data x y) z)) =
      Steane.onRegister (regularTagInputWire n) φ := by
    funext z
    rw [replace_same_register]
    exact hInput z
  rw [hFib]
  exact congrFun (nativeMarkedExtraction_apply B anchor φ) y

private theorem markedExtraction_keeps_dispatchScratch {n m : ℕ} (D : DefectRecordLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hClean : ∀ x, D.dirtySpace x → ψ x = 0) :
    ∀ x, D.dirtySpace x →
      runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor)) ψ x = 0 := by
  intro x hx
  have hs (j : Fin 42) (z : Qubits (regularTagWidth n)) :
      Steane.replaceBits D.data x z (D.scratch j) = x (D.scratch j) :=
    Steane.replaceBits_outside _ _ _ _ (D.scratchOff j)
  have hZero : (fun z => ψ (Steane.replaceBits D.data x z)) = 0 := by
    funext z
    have hd : D.dirtySpace (Steane.replaceBits D.data x z) := by
      simpa only [DefectRecordLayout.dirtySpace, hs] using hx
    exact hClean _ hd
  have hRun := Steane.runEmbedded_apply D.data (nativeMarkedExtraction B anchor) ψ x
  rw [hZero] at hRun
  have hz : runLayered (nativeMarkedExtraction B anchor) 0 = 0 := by
    rw [← nativeCircuitLinear_apply, map_zero]
  exact hRun.trans (congrFun hz (x ∘ D.data))

/-- On any initialized input fiber, extraction followed by the actual
marked measurement and abort record has the exact good or bad Kraus
amplitude, while an inactive mark preserves the full extracted state. -/
theorem nativeMarkedExtraction_measurement_slice {n m : ℕ}
    (B : RoundStep n) (anchor : Fin 9) (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, D.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬D.dirtySpace x)
    (hDecoded : x (D.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits D.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ D.data
    let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
    runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D R settings) ψ
      (resultBasis R (Function.update x (D.data flag) b)) =
        if x (D.record (.inl 0)) then
          let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 retained (List.finRange 9)
          (if b then good else retained - good) (Function.update y flag false)
        else if b then 0 else retained (Function.update y flag false) := by
  let extract := Steane.embedCircuit D.data (nativeMarkedExtraction B anchor)
  let out := runLayered extract ψ
  let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  have hFib (z : Qubits (regularTagWidth n)) : out (Steane.replaceBits D.data x z) = retained z :=
    nativeMarkedExtraction_fiber B anchor D.data ψ x φ hInput z
  have hClean (z : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
      (h : z (cleanWire (n + 1) regularTagCount j) = true) : out (Steane.replaceBits D.data x z) = 0 :=
    (hFib z).trans (retainedSignedDataChart_clean _ z j h)
  have hOut := markedExtraction_keeps_dispatchScratch D B anchor ψ hψ
  have hEval := markedMeasurementCircuit_slice D R settings hDistinct decoded hDecodedMember
    out hOut x hx hDecoded hClean b
  have hSame : (fun z => out (Steane.replaceBits D.data x z)) = retained := funext hFib
  change runLayered (extract ++ markedMeasurementCircuit D R settings) ψ
    (resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)) = _
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append ..]
  rw [hSame] at hEval
  exact hEval

/-- Move the measured G/B bit to a fresh private history wire and restore
the retained chart's marker to zero before the continuation. -/
def releaseMarkedOutcome {m : ℕ} (marker history : Fin m) (h : marker ≠ history) : Layered m :=
  [[.cnot marker history h], [.cnot history marker h.symm]]

theorem releaseMarkedOutcome_apply {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) (hFresh : x history = false) :
    let y := Function.update (Function.update x history (x marker)) marker false
    runLayered (releaseMarkedOutcome marker history h) ψ y = ψ x := by
  dsimp only
  let y := Function.update (Function.update x history (x marker)) marker false
  change ψ (Function.update
    (Function.update y marker (xor (y marker) (y history))) history
    (xor ((Function.update y marker (xor (y marker) (y history))) history)
      ((Function.update y marker (xor (y marker) (y history))) marker))) = ψ x
  simp only [y, Function.update_self, Function.update_of_ne h.symm,
    Bool.false_xor, Bool.xor_self]
  apply congrArg ψ
  funext j
  by_cases hM : j = marker
  · subst j
    simp [Function.update_of_ne h]
  · by_cases hH : j = history
    · subst j
      simp [hFresh]
    · simp [Function.update_of_ne hM, Function.update_of_ne hH]

/-- The physical dispatcher compares against the same old decrypted label
as the source defect operator, including the forced-axis family. -/
theorem rspMarkedFirstLabel_eq_sourceRecord {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (axes : Fin 9 → Axis) (f : SourceDefectFamily)
    (reference : Question 9) (decode : RSPFirstDecoder) (seed : RSPAttemptCoins S κ L bits)
    (a : Qubits first.outW.length) :
    let measured := markedPreparationAxes (markedPreparationChoice (.paired f)) axes
    let raw : SourceRecord S κ L first := (seed.keygen, seed.encrypt, a)
    rspMarkedFirstLabel decode (.prepare axes) reference (.paired f) seed (List.ofFn a) =
      oldSourceLabel S κ L first measured decode raw := by
  let measured := markedPreparationAxes (markedPreparationChoice (.paired f)) axes
  have hQuestion : rspMarkedFirstQuestion (.prepare axes) reference (.paired f) = preparationQuestion 9 measured :=
    markedPreparationQuestion_paired reference axes f
  have hPacket : rspMarkedFirstPacket (.prepare axes) reference (.paired f) seed =
      rspAttemptFirstPacket (.prepare measured) seed := by
    simp only [rspMarkedFirstPacket, rspAttemptFirstPacket, hQuestion, RSPAttemptRequest.first]
  change _ = oldSourceLabel S κ L first measured decode (seed.keygen, seed.encrypt, a)
  calc
    _ = rspAttemptDecode decode (.prepare measured) seed (List.ofFn a) := by
      simp only [rspMarkedFirstLabel, rspAttemptDecode, hQuestion, hPacket, RSPAttemptRequest.first]
    _ = _ := rspAttemptDecode_eq_original decode (.prepare measured) seed a

end QSampVerif.HNTest.NativeLabel
