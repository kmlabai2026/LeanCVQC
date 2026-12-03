import Theorems.Lem_QSampVerif_NativeSourceDefectSpectators
import Theorems.Lem_QSampVerif_HNNativeLabelIdeal

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Classical Matrix

private theorem retainedReportPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (i : Fin 9) :
    retainedChartPlacement e ((retainedLabelLayout k).report i) = (retainedLabelLayout d).report i :=
  retainedChartPlacement_clean e ((Fin.castLEEmb (by decide : 10 ≤ regularTagCount)) i.succ)

private theorem replace_localChart_report {k d : ℕ} (e : Fin k ↪ Fin d)
    (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) (v : Qubits 9) :
    Steane.replaceBits (retainedLabelLayout d).report (Steane.replaceBits (retainedChartPlacement e) x y) v =
      Steane.replaceBits (retainedChartPlacement e) x (Steane.replaceBits (retainedLabelLayout k).report y v) := by
  let f := retainedChartPlacement e
  let A := (retainedLabelLayout k).report
  let B := (retainedLabelLayout d).report
  have hb (j : Fin 9) : f (A j) = B j := retainedReportPlacement e j
  funext i
  by_cases hi : i ∈ Set.range B
  · obtain ⟨j,rfl⟩ := hi
    rw [Steane.replaceBits_inside,← hb j,Steane.replaceBits_inside,Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hi]
    by_cases hj : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      have h : j ∉ Set.range A := fun ⟨q,hq⟩ => hi ⟨q,(hb q).symm.trans (congrArg f hq)⟩
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside,Steane.replaceBits_outside _ _ _ _ h]
    · rw [Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj]

private theorem reconstruct_eq_localProjection {n : ℕ} (axes : SourceAxisRequest) (v : Qubits 9)
    (ψ : QState (regularTagWidth n)) (hClean : ∀ a j, a (cleanWire (n+1) regularTagCount j) = true → ψ a = 0)
    (x : Qubits (regularTagWidth n)) :
    let L := retainedLabelLayout n
    reportSlice L v (runLayered (reconstructionCircuit L axes) ψ) x =
      applySiteEffects L.rotation axes v (reportSlice L (fun _ => false) ψ) (List.finRange 9) x := by
  intro L
  let v₀ := reportSlice L (fun _ => false) ψ
  have hRec := retainedReconstruction_projector axes ψ v hClean
  have hEffects := retainedSiteEffects_projector axes v v₀
  have h := congrFun (hRec.trans hEffects.symm) (retainedLayoutBasis n x)
  simpa only [Equiv.symm_apply_apply] using h

/-- The measured native fresh label and its restored workspace agree
on every body spectrum, including arbitrary entanglement with earlier
source outputs. The original output coordinates determine the report
without measuring any spectator. -/
theorem retainedReconstruction_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (axes : SourceAxisRequest) (v : Qubits 9)
    (ψ : QState (regularTagWidth d)) (hClean : ∀ a j, a (cleanWire (d+1) regularTagCount j) = true → ψ a = 0)
    (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth k) := fun z => ψ (Steane.replaceBits f x z)
    retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout d) axes) ψ)
      (retainedLayoutBasis d (Steane.replaceBits f x y)) =
      retainedRecordedKet v (runLayered (reconstructionCircuit (retainedLabelLayout k) axes) φ)
        (retainedLayoutBasis k y) := by
  intro f φ
  let A := retainedLabelLayout k
  let B := retainedLabelLayout d
  have hCleanSmall (a : Qubits (regularTagWidth k)) (j : Fin regularTagCount)
      (hj : a (cleanWire (k+1) regularTagCount j) = true) : φ a = 0 := by
    apply hClean _ j
    rw [← retainedChartPlacement_clean e j]
    exact (Steane.replaceBits_inside f x a _).trans hj
  have hReport (i : Fin 9) : Steane.replaceBits f x y (B.report i) = y (A.report i) :=
    (congrArg (Steane.replaceBits f x y) (retainedReportPlacement e i)).symm.trans
      (Steane.replaceBits_inside f x y (A.report i))
  have hSlice : (fun z => reportSlice B (fun _ => false) ψ (Steane.replaceBits f x z)) =
      reportSlice A (fun _ => false) φ := by
    funext z
    exact congrArg ψ (replace_localChart_report e x z (fun _ => false))
  have hData (i : Fin 9) : f (A.rotation.data i) = B.rotation.data i := retainedChartPlacement_selector e _
  have hControl : f A.rotation.control = B.rotation.control := retainedChartPlacement_selector e 0
  have hProject := applySiteEffects_replaceFiber f A.rotation B.rotation hData hControl axes v
    (reportSlice B (fun _ => false) ψ) (List.finRange 9) x y
  rw [hSlice] at hProject
  have hRec : reportSlice B v (runLayered (reconstructionCircuit B axes) ψ) (Steane.replaceBits f x y) =
      reportSlice A v (runLayered (reconstructionCircuit A axes) φ) y :=
    (reconstruct_eq_localProjection axes v ψ hClean _).trans
      (hProject.trans (reconstruct_eq_localProjection axes v φ hCleanSmall y).symm)
  simp only [retainedRecordedKet,Equiv.symm_apply_apply]
  change (if ∀ i, Steane.replaceBits f x y (B.report i) = false then
    reportSlice B v (runLayered (reconstructionCircuit B axes) ψ) (Steane.replaceBits f x y) else 0) =
    if ∀ i, y (A.report i) = false then reportSlice A v (runLayered (reconstructionCircuit A axes) φ) y else 0
  simp only [hReport,hRec]

end QSampVerif.HNTest.NativeLabel
