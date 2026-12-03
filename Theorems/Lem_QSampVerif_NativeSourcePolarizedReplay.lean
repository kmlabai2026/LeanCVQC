import Theorems.Lem_QSampVerif_NativeSourcePolarizationRelease
import Theorems.Lem_QSampVerif_NativeSourcePolarizedDispatch
import Theorems.Lem_QSampVerif_NativeSourcePolarizedTail

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical Matrix

/-- The native signed marker leaves its success outcome in two fixed
postselection wires while the continuation reuses the retained chart. -/
def polarizedRetainedWord (n : ℕ) (pair : Fin 3) (z : Fin 4) (row : DefectSetting)
    (tail : Layered (regularTagWidth n)) : Layered (regularTagWidth n+1+1) :=
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  sourcePolarizationRecorded C C tail (retainedDefectWire n) (sourceDefectPair pair).1 (sourceDefectPair pair).2 z

/-- Dispatch from the actual recorded inner axes and decoded label. The
retained chart, phase control and saved outcome form the common payload. -/
def polarizedRetainedDispatch {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) : Layered m :=
  NativeWordDispatch.circuit L settings (fun row => (polarizedRetainedWord n pair z row tail).flatten)

theorem polarizedRetainedDispatch_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    ∀ l ∈ polarizedRetainedDispatch L settings pair z tail, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

private theorem polarizedRetained_embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit,List.flatten_cons,List.map_append]

/-- The recorded local phase and its physical continuation agree on
each raw input fiber with the corresponding paired branch operator. -/
theorem polarizedRetainedWord_recorded {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (x : Qubits (regularTagWidth n+1+1))
    (hc : x (sourcePolarizationControl (regularTagWidth n)) = false)
    (hh : x (sourcePolarizationHistory (regularTagWidth n)) = true) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    runLayered (polarizedRetainedWord n pair z row tail) (choiceFresh (zeroControlInput ψ)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n) (x ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H
  unfold polarizedRetainedWord
  rw [sourcePolarizationRecorded_run _ _ _ _ _ _ _ _ x hc hh]
  congr 1
  funext y
  let v := retainedLayoutBasis n y
  let marker := retainedDefectWire n
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  let l := (sourceDefectPair pair).1
  let w := (sourceDefectPair pair).2
  have hA := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode l r input) v
  have hB := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode w r input) v
  change (if (retainedLayoutBasis n).symm v marker then 0
    else runLayered C ψ (Function.update ((retainedLayoutBasis n).symm v) marker l)) = _ at hA
  change (if (retainedLayoutBasis n).symm v marker then 0
    else runLayered C ψ (Function.update ((retainedLayoutBasis n).symm v) marker w)) = _ at hB
  simp only [v,Equiv.symm_apply_apply] at hA hB
  simp only [H,sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Function.comp_apply]
  change (if y marker then 0 else (2⁻¹ : ℂ)*(runLayered C ψ (Function.update y marker l) +
    zPhase z * runLayered C ψ (Function.update y marker w))) =
    (2⁻¹ : ℂ)*((nativeDefectSideOperator S κ L first next anchor axes decode l r *ᵥ input) (retainedLayoutBasis n y)+
      zPhase z * (nativeDefectSideOperator S κ L first next anchor axes decode w r *ᵥ input) (retainedLayoutBasis n y))
  rw [← hA,← hB]
  cases y marker <;> simp

/-- Agreement holds simultaneously on all recorded original raw
histories, including arbitrary amplitudes on the untouched live wires. -/
theorem polarizedRetainedDispatch_recorded {n m : ℕ}
    (layout : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (layout.branch a) x ∨ x (layout.branch a).target = true)
    (initial : QState m) (hInit : ∀ x, dirtySpace x → initial x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (hc : x (layout.data (sourcePolarizationControl (regularTagWidth n))) = false)
    (hh : x (layout.data (sourcePolarizationHistory (regularTagWidth n))) = true) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    row ∈ settings →
    (∀ a ∈ settings, patternMatches (layout.branch a) x = decide (row = a)) →
    (∀ y, initial (Steane.replaceBits layout.data x y) = choiceFresh (zeroControlInput ψ) y) →
    runLayered (polarizedRetainedDispatch layout settings pair z tail) initial x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ layout.data) ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H hRow hMatch hInput
  have hm : ∀ a ∈ settings, patternMatches (layout.branch a) x = decide (some row = some a) := by
    intro a ha
    simpa only [Option.some.injEq] using hMatch a ha
  rw [polarizedRetainedDispatch,NativeWordDispatch.circuit_apply layout settings hDistinct _ dirtySpace hSpace initial hInit x hx
    (some row) hm]
  simp only [if_pos hRow]
  rw [← polarizedRetained_embed_flatten,← runLayered_eq_runLayer_flatten,Steane.runEmbedded_apply,funext hInput]
  exact polarizedRetainedWord_recorded S κ L first next anchor axes decode r input pair z tail (x ∘ layout.data) hc hh

/-- The dispatch table is over the fixed inner axes and nine-bit label.
Its runtime size depends polynomially on the chosen tail and record. -/
theorem polarizedRetainedDispatch_size {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (markerBound recordBound : ℕ)
    (hMarker : ∀ row ∈ settings, numInstr (defectCircuit (retainedDefectLayout n row.2) row.1) ≤ markerBound)
    (hRecord : ∀ row ∈ settings, (L.branch row).pattern.length ≤ recordBound) :
    numInstr (polarizedRetainedDispatch L settings pair z tail) ≤
      settings.length*(75*(2*markerBound+2)+9+numInstr tail)*(2*(2+35*(126*(recordBound+1)+92))+75) := by
  apply NativeWordDispatch.circuit_numInstr_le L settings _ _ recordBound _ hRecord
  intro row hRow
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  have h := sourcePolarizationRecorded_size C C tail (retainedDefectWire n) (sourceDefectPair pair).1 (sourceDefectPair pair).2 z
  change numInstr (polarizedRetainedWord n pair z row tail) ≤ _ at h
  rw [show (polarizedRetainedWord n pair z row tail).flatten.length = numInstr (polarizedRetainedWord n pair z row tail) from
    by simp only [numInstr,List.length_flatten]]
  exact h.trans (by have hm := hMarker row hRow; change numInstr C ≤ markerBound at hm; omega)

end QSampVerif.HNTest.NativeLabel
