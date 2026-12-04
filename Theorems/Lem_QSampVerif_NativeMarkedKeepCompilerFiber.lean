import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Before extraction, a fixed spectator assignment has the ordinary
prover state on the live coordinates and zeros on the rest of its chart. -/
theorem markedKeepInput_of_chartBlank {n m : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m) (ψ : QState m)
    (hBlank : ∀ j, j ∉ Set.range (regularTagInputWire n) → ∀ x, x (chart j) = true → ψ x = 0)
    (x : Qubits m) :
    let φ : QState n := fun v => ψ (Steane.replaceBits chart x
      (Steane.replaceBits (regularTagInputWire n) (fun _ => false) v))
    ∀ z, ψ (Steane.replaceBits chart x z) = Steane.onRegister (regularTagInputWire n) φ z := by
  intro φ z
  let input : QState (regularTagWidth n) := fun y => ψ (Steane.replaceBits chart x y)
  have hInput (y : Qubits (regularTagWidth n)) (hy : input y ≠ 0) : Steane.outsideZero (regularTagInputWire n) y := by
    intro j hj
    by_contra h
    have hp : y j = true := Bool.eq_true_of_not_eq_false h
    exact hy (hBlank j hj _ ((Steane.replaceBits_inside chart x y j).trans hp))
  exact (congrFun (Steane.onRegister_eq_of_blank (regularTagInputWire n) input hInput) z).symm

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
