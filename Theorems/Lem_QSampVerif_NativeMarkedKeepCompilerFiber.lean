import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The actual kept-call compiler carries the selected G/B branch
through its private continuation and copied answer into the inverse
extractor, with the whole older quantum history present. -/
theorem nativeMarkedKeepCompiler_fiber {n m : ℕ} (K : MarkedKeepLayout n m) (C : MarkedContinuationLayout n m)
    (R : MarkedReentryLayout n m) (hC : C.data = K.defect.data) (hR : R.data = K.defect.data)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (ψ : QState m) (hψ : ∀ y, K.defect.dirtySpace y → ψ y = 0)
    (hHistory : ∀ y, y K.history = true → ψ y = 0)
    (x : Qubits m) (hx : ¬K.defect.dirtySpace x) (hFresh : x K.history = false)
    (hDecoded : x (K.defect.record (.inl 0)) = true → ∀ j : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (K.defect.record (.inr j)) = defectRecordBit decoded (.inr j))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits K.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (label : Qubits 9)
    (z : Qubits (regularTagWidth n)) :
    let before := K.circuit B anchor defectDispatchSettings []
    let a := K.reportedBasis x b
    (∀ y, C.dirtySpace y → runLayered before ψ y = 0) →
    (∀ y, ¬C.dirtySpace (Steane.replaceBits K.defect.data a y)) →
    (∀ y, Steane.replaceBits K.defect.data a y ∘ C.record = selected.record) →
    (∀ y, (∃ j, y (R.answer j) = true) → runLayered (before ++ C.circuit) ψ y = 0) →
    a ∘ R.answer = (fun _ => false) →
    runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ
      (Steane.replaceBits K.defect.data (Steane.replaceBits R.answer a label) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (K.defect.record (.inl 0))) b φ)) y
          else 0) z := by
  intro before a hClean hCont hSelected hAnswer hZero
  let continued := runLayered (before ++ C.circuit) ψ
  let chart := runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (K.defect.record (.inl 0))) b φ)
  have hBlank : Steane.replaceBits R.answer a (fun _ => false) = a :=
    (congrArg (Steane.replaceBits R.answer a) hZero.symm).trans (Steane.replaceBits_restrict R.answer a)
  have hFiber (y : Qubits (regularTagWidth n)) :
      continued (Steane.replaceBits R.data (Steane.replaceBits R.answer a (fun _ => false)) y) = chart y := by
    rw [hBlank,hR]
    exact K.circuit_dispatch_fiber C hC B anchor defectDispatchSettings defectDispatchSettings_nodup decoded hDecodedMember
      ψ hψ hHistory x hx hFresh hDecoded φ hInput b selected y hClean (hCont y) (hSelected y)
  have hRun : runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ = runLayered (R.circuit B anchor) continued := by
    rw [nativeMarkedKeepCompiler_run]
    exact congrArg (runLayered (R.circuit B anchor)) (List.foldl_append ..).symm
  rw [hRun,← hR]
  exact R.circuit_fiber B anchor continued hAnswer a chart hFiber label z

end QSampVerif.HNTest.NativeLabel
