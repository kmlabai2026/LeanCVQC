import Theorems.Lem_QSampVerif_NativeSourcePolarizedReplay

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical Matrix

/-- Install a local phase comparison on the actual fixed-size source
formatter record. Its extra two wires store the postselection and
phase outcome without disturbing the immutable axes and raw labels. -/
def DefectRecordLayout.phaseCircuit {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) : Layered (m+1+1) :=
  polarizedRetainedDispatch (extendPolarizedDefectLayout D.dispatchLayout) defectDispatchSettings pair z tail

theorem DefectRecordLayout.phaseCircuit_valid {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    ∀ l ∈ D.phaseCircuit pair z tail, LayerOk l := polarizedRetainedDispatch_valid _ _ _ _ _

/-- The real formatter routing chooses the unique row of the exact
phase instrument after a literal first response, for arbitrary
spectator amplitudes and unchanged original raw records. -/
theorem DefectRecordLayout.phaseCircuit_recorded {n m : ℕ} (D : DefectRecordLayout n m)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState (m+1+1))
    (hInit : ∀ x, D.dirtySpace (x ∘ NativePacket.coreWire m 2) → initial x = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ NativePacket.coreWire m 2)) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    let layout := extendPolarizedDefectLayout D.dispatchLayout
    x (NativePacket.coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (NativePacket.coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (layout.data (sourcePolarizationControl (regularTagWidth n))) = false →
    x (layout.data (sourcePolarizationHistory (regularTagWidth n))) = true →
    (∀ y, initial (Steane.replaceBits layout.data x y) = choiceFresh (zeroControlInput ψ) y) →
    runLayered (D.phaseCircuit pair z tail) initial x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ layout.data) ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H layout hActive hDecoded hc hh hInput
  have hSpace (a : DefectSetting) (_ : a ∈ defectDispatchSettings) (y : Qubits (m+1+1)) :
      D.dirtySpace (y ∘ NativePacket.coreWire m 2) ↔ dirty (layout.branch a) y ∨ y (layout.branch a).target = true :=
    (D.dirtySpace_case a _).trans (extendPolarizedDefectLayout_dirty D.dispatchLayout a y).symm
  have hMatch (a : DefectSetting) (_ : a ∈ defectDispatchSettings) :
      patternMatches (layout.branch a) x = decide (row = a) := by
    rw [extendPolarizedDefectLayout_pattern]
    change patternMatches (D.caseLayout a) (x ∘ NativePacket.coreWire m 2) = _
    have h := D.matches_selected a row (x ∘ NativePacket.coreWire m 2) (fun _ => hDecoded)
    change _ = decide ((if x (NativePacket.coreWire m 2 (D.record (.inl 0))) then some row else none) = some a) at h
    simpa only [hActive,if_true,Option.some.injEq] using h
  exact polarizedRetainedDispatch_recorded layout defectDispatchSettings defectDispatchSettings_nodup S κ L first next anchor
    axes decode r input pair z tail (fun y => D.dirtySpace (y ∘ NativePacket.coreWire m 2)) hSpace initial hInit x hx hc hh
    (defectDispatchSettings_complete row) hMatch hInput

/-- The concrete table introduces only a fixed overhead for the nine
axes and label and the selected native continuation. -/
theorem DefectRecordLayout.phaseCircuit_size {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    numInstr (D.phaseCircuit pair z tail) ≤
      (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  have h := polarizedRetainedDispatch_size (extendPolarizedDefectLayout D.dispatchLayout) defectDispatchSettings pair z tail
    96066 37 (fun row _ => retainedDefectCircuit_numInstr_le n row.1 row.2) (fun row _ => by
      change ((D.caseLayout row).pattern.map _).length ≤ 37
      rw [List.length_map, D.caseLayout_pattern_length])
  rw [defectDispatchSettings_length] at h
  exact h

end QSampVerif.HNTest.NativeLabel
