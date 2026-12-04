import Theorems.Lem_QSampVerif_NativeSourceExtractionPlacement
import Theorems.Lem_QSampVerif_NativeSourceReconstructionSpectators
import Theorems.Lem_QSampVerif_NativeSourceTwirlSpectators

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag
open scoped Classical

private theorem markedMemoryWord_place {n m : ℕ} (e : Fin n ↪ Fin m)
    (policy : SourceSubstitution SourceDefectFamily) (tape : Qubits 19) (phase : Bool) :
    nativeMarkedMemoryWord m policy tape phase = Steane.embedCircuit (retainedChartPlacement e)
      (nativeMarkedMemoryWord n policy tape phase) := by
  cases policy with
  | real | abort => rfl
  | paired family =>
    cases h : family.1.1 with
    | none => simp only [nativeMarkedMemoryWord,h,Option.elim_none,Steane.embedCircuit,List.map_nil]
    | some j =>
      simpa only [nativeMarkedMemoryWord,h,Option.elim_some,nativeTwirlOuterTapeWord] using
        (nativeTwirlOuterWord_chartPlacement e j family.1.2 (nativeTwirlTapePrefix j tape)).symm
  | ideal =>
    have hPhase : bitPhaseWord (retainedFlagWire m) =
        Steane.embedCircuit (retainedChartPlacement e) (bitPhaseWord (retainedFlagWire n)) := by
      have h := retainedChartPlacement_selector e 0
      change retainedChartPlacement e (retainedFlagWire n) = retainedFlagWire m at h
      change [[Instr.s (retainedFlagWire m)],[Instr.s (retainedFlagWire m)]] =
        [[Instr.s (retainedChartPlacement e (retainedFlagWire n))],
          [Instr.s (retainedChartPlacement e (retainedFlagWire n))]]
      rw [h]
    cases phase <;> simp only [nativeMarkedMemoryWord,nativeIdealMarkedMemoryWord,nativeTwirlOuterTapeWord,
      Bool.false_eq_true,if_false,if_true,List.append_nil,native_embedCircuit_append,
      nativeTwirlOuterWord_chartPlacement,hPhase]

theorem MarkedContinuationSetting.word_place {n m : ℕ} (e : Fin n ↪ Fin m) (t : MarkedContinuationSetting) :
    t.word m = Steane.embedCircuit (retainedChartPlacement e) (t.word n) := by
  let A := retainedLabelLayout n
  let B := retainedLabelLayout m
  let f := retainedChartPlacement e
  have hRec : reconstructionCircuit B t.axes = Steane.embedCircuit f (reconstructionCircuit A t.axes) :=
    reconstructionCircuit_place f A B (fun j => retainedChartPlacement_selector e _) (retainedChartPlacement_selector e 0)
      (retainedChartPlacement_clean e 0) (retainedReportPlacement e) t.axes
  change (nativeMarkedMemoryWord m t.policy t.tape t.phase ++
      (if markedReconstructsLabel t.policy then reconstructionCircuit B t.axes else [])) = _
  cases h : markedReconstructsLabel t.policy <;>
    simp only [MarkedContinuationSetting.word,nativeMarkedContinuationWord,h,Bool.false_eq_true,if_false,if_true,
      List.append_nil,native_embedCircuit_append,markedMemoryWord_place e,hRec,A,B,f]

private theorem replaceChart_fixSpectator {n m : ℕ} (f : Fin n ↪ Fin m) (x : Qubits m) (y z : Qubits n) :
    Steane.replaceBits f (Steane.replaceBits f x y) z = Steane.replaceBits f x z := by
  funext j
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp only [Steane.replaceBits_inside]
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

/-- The local continuation and measured answer copy preserve every earlier fiber. -/
theorem markedContinuationReport_fiber {n m : ℕ} (e : Fin n ↪ Fin m)
    (t : MarkedContinuationSetting) (label : Qubits 9) (ψ : QState (regularTagWidth m))
    (x : Qubits (regularTagWidth m)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits f x z)
    (fun y => resetMarkedReport (n := m) label (runLayered (t.word m) ψ) (Steane.replaceBits f x y)) =
      resetMarkedReport (n := n) label (runLayered (t.word n) φ) := by
  intro f φ
  let A := retainedLabelLayout n
  let R := retainedLabelLayout m
  have hRun (y : Qubits (regularTagWidth n)) :
      runLayered (t.word m) ψ (Steane.replaceBits f x y) = runLayered (t.word n) φ y := by
    have hWord : t.word m = Steane.embedCircuit f (t.word n) := t.word_place e
    rw [hWord,Steane.runEmbedded_apply]
    have hFiber : (fun z => ψ (Steane.replaceBits f (Steane.replaceBits f x y) z)) = φ := by
      funext z
      exact congrArg ψ (replaceChart_fixSpectator f x y z)
    rw [hFiber,show Steane.replaceBits f x y ∘ f = y from funext (Steane.replaceBits_inside f x y)]
  funext y
  have hRead : Steane.replaceBits f x y ∘ R.report = y ∘ A.report := by
    funext j
    change Steane.replaceBits f x y (R.report j) = y (A.report j)
    rw [← retainedReportPlacement e j,Steane.replaceBits_inside]
  have hReport : Steane.replaceBits R.report (Steane.replaceBits f x y) label =
      Steane.replaceBits f x (Steane.replaceBits A.report y label) := replace_localChart_report e x y label
  simp only [resetMarkedReport,reportSlice]
  change (if Steane.replaceBits f x y ∘ R.report = (fun _ => false) then
      runLayered (t.word m) ψ (Steane.replaceBits R.report (Steane.replaceBits f x y) label) else 0) =
    if y ∘ A.report = (fun _ => false) then runLayered (t.word n) φ (Steane.replaceBits A.report y label) else 0
  simp only [hRead,hReport,hRun]

end QSampVerif.HNTest.NativeLabel
