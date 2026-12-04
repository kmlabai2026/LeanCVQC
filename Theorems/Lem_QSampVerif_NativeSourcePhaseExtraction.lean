import Theorems.Lem_QSampVerif_NativeSourceResolvedPhaseRecord
import Theorems.Lem_QSampVerif_NativeMarkedExtraction

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeLiteralMatch
open scoped Classical Matrix

/-- Appending zero phase wires to the actual source arena creates the
correct zero-control input on every old live chart fiber. -/
theorem extendPolarizedDefectLayout_fiber {n m : ℕ}
    (D : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (ψ : QState m) (x : Qubits (m+1+1)) (t : Qubits (regularTagWidth n+1+1)) :
    let L := extendPolarizedDefectLayout D
    withPacket ψ (fun _ : Fin 2 => false) (Steane.replaceBits L.data x t) =
      choiceFresh (zeroControlInput (fun y => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) y))) t := by
  intro L
  let r := regularTagWidth n
  let y := Steane.replaceBits L.data x t
  have hCore : (y ∘ coreWire m 2) = Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) := by
    funext j
    by_cases h : j ∈ Set.range D.data
    · obtain ⟨i,rfl⟩ := h
      change y (coreWire m 2 (D.data i)) =
        Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) (D.data i)
      unfold y
      rw [← extendPolarizedDefectLayout_data D i,Steane.replaceBits_inside,Steane.replaceBits_inside]
      rfl
    · exact (Steane.replaceBits_outside L.data x t (coreWire m 2 j) (extendPolarizedDefectLayout_old_off D j h)).trans
        (Steane.replaceBits_outside D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) j h).symm
  have h0 : y (packetWire m 2 0) = t (sourcePolarizationControl r) := by
    unfold y
    rw [← extendPolarizedDefectLayout_control D,Steane.replaceBits_inside]
  have h1 : y (packetWire m 2 1) = t (sourcePolarizationHistory r) := by
    change y (packetWire m 2 1) = t (packetWire (r+1) 1 0)
    unfold y
    rw [← extendPolarizedDefectLayout_history D,Steane.replaceBits_inside]
  have hBoth : (y ∘ packetWire m 2 = (fun _ => false)) ↔
      t (sourcePolarizationControl r) = false ∧ t (sourcePolarizationHistory r) = false := by
    constructor
    · intro h
      exact ⟨h0.symm.trans (congrFun h 0),h1.symm.trans (congrFun h 1)⟩
    · rintro ⟨hc,hh⟩
      funext i
      fin_cases i
      · exact h0.trans hc
      · exact h1.trans hh
  have hFresh : (t ∘ packetWire (regularTagWidth n+1) 1 = (fun _ => false)) ↔ t (sourcePolarizationHistory r) = false := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact h
  change withPacket ψ (fun _ : Fin 2 => false) y = _
  have hTail : Fin.tail (t ∘ coreWire (regularTagWidth n+1) 1) = t ∘ sourcePolarizationData r := rfl
  have hControl : (t ∘ coreWire (regularTagWidth n+1) 1) 0 = t (sourcePolarizationControl r) := rfl
  simp only [choiceFresh,withPacket,hBoth,hCore,hFresh,zeroControlInput,hTail,hControl]
  change (if t (sourcePolarizationControl r) = false ∧ t (sourcePolarizationHistory r) = false then
      ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r)) else 0) =
    if t (sourcePolarizationHistory r) = false then
      (if t (sourcePolarizationControl r) = true then 0 else ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r))) else 0
  cases t (sourcePolarizationControl r) <;> cases t (sourcePolarizationHistory r) <;> simp

/-- Run extraction followed by the locally polarized marked family
on the recorded source layout. The two appended wires start clean and
survive as the later acceptance guard. -/
def DefectRecordLayout.extractPhaseCircuit {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) : Layered (m+1+1) :=
  Steane.embedCircuit (coreWire m 2) (Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)) ++
    D.phaseCircuit pair z tail

/-- The native extraction contributes its own gate count. The remaining
cost is the fixed formatter table and its selected live continuation. -/
theorem DefectRecordLayout.extractPhaseCircuit_size {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) :
    numInstr (D.extractPhaseCircuit next anchor pair z tail) ≤ numInstr (nativeMarkedExtraction next anchor) +
      (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  have hApp {d : ℕ} (a b : Layered d) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  simp only [extractPhaseCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_left (D.phaseCircuit_size pair z tail) _

/-- The selected phase stage never populates another protected history
or leaves its initialized dispatch scratch dirty. Both statements hold
before selecting the two stored phase guard bits. -/
theorem DefectRecordLayout.extractPhaseCircuit_support {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState m) (hInit : ∀ y, D.dirtySpace y → initial y = 0) (x : Qubits (m+1+1)) :
    (D.dirtySpace (x ∘ coreWire m 2) ∨ ∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = 0) →
    runLayered (D.extractPhaseCircuit next anchor pair z tail) (withPacket (n := m) (packet := 2) initial (fun _ => false)) x = 0 := by
  intro hZero
  let W := Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)
  let ψ := runLayered W initial
  let ready := withPacket ψ (fun _ : Fin 2 => false)
  let layout := extendPolarizedDefectLayout D.dispatchLayout
  let dirty (a : Qubits (m+1+1)) := D.dirtySpace (a ∘ coreWire m 2)
  have hSpace (s : DefectSetting) (_ : s ∈ defectDispatchSettings) (a : Qubits (m+1+1)) :
      dirty a ↔ NativeLiteralMatch.dirty (layout.branch s) a ∨ a (layout.branch s).target = true :=
    (D.dirtySpace_case s _).trans (extendPolarizedDefectLayout_dirty D.dispatchLayout s a).symm
  have hReady (a : Qubits (m+1+1)) (ha : dirty a) : ready a = 0 := by
    have hScratch := markedExtraction_keeps_dispatchScratch D next anchor initial hInit _ ha
    simp only [ready,withPacket,show ψ (a ∘ coreWire m 2) = 0 from hScratch,ite_self]
  have hSupport : dirty x ∨ ∀ y, ready (Steane.replaceBits layout.data x y) = 0 := by
    rcases hZero with h | h
    · exact Or.inl h
    · right
      have hFiber (u : Qubits (regularTagWidth n)) : ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u) = 0 := by
        have hReplace (v : Qubits (regularTagWidth n)) : Steane.replaceBits D.data
            (Steane.replaceBits D.data (x ∘ coreWire m 2) u) v = Steane.replaceBits D.data (x ∘ coreWire m 2) v := by
          funext j
          by_cases hj : j ∈ Set.range D.data
          · obtain ⟨i,rfl⟩ := hj
            simp only [Steane.replaceBits_inside]
          · simp only [Steane.replaceBits_outside _ _ _ _ hj]
        have hLocal : (fun v => initial (Steane.replaceBits D.data
            (Steane.replaceBits D.data (x ∘ coreWire m 2) u) v)) = (0 : QState (regularTagWidth n)) := funext fun v => by
          rw [hReplace,h]
          rfl
        change runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)) initial
          (Steane.replaceBits D.data (x ∘ coreWire m 2) u) = 0
        rw [Steane.runEmbedded_apply,hLocal]
        exact congrFun (Steane.runLayered_zero (nativeMarkedExtraction next anchor)) _
      intro y
      change withPacket (n := m) (packet := 2) ψ (fun _ => false) (Steane.replaceBits layout.data x y) = 0
      rw [extendPolarizedDefectLayout_fiber]
      change choiceFresh (zeroControlInput (fun u => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u))) y = 0
      rw [show (fun u => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u)) = 0 from funext hFiber]
      simp [choiceFresh,withPacket,zeroControlInput]
  rw [extractPhaseCircuit,show ∀ U V : Layered (m+1+1), ∀ α : QState (m+1+1),
      runLayered (U++V) α = runLayered V (runLayered U α) from fun _ _ _ => List.foldl_append ..,withPacket_embed]
  exact NativeWordDispatch.circuit_support layout defectDispatchSettings
    (fun s => (polarizedRetainedWord n pair z s tail).flatten) dirty hSpace ready hReady x hSupport

/-- The combined physical extraction and phase instrument agrees on
each actual first reply with the normalized phase branch, while all
other original records keep their native coordinates. -/
theorem DefectRecordLayout.extractPhaseCircuit_recorded {n m : ℕ} (D : DefectRecordLayout n m)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState m) (hInit : ∀ y, D.dirtySpace y → initial y = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ coreWire m 2)) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let α := compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    x (coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (packetWire m 2 0) = false →
    x (packetWire m 2 1) = true →
    (∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = Steane.onRegister (regularTagInputWire n) α y) →
    runLayered (D.extractPhaseCircuit next anchor pair z tail) (withPacket (n := m) (packet := 2) initial (fun _ => false)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n) ((x ∘ coreWire m 2) ∘ D.data) := by
  intro row q α H hActive hDecoded hc hh hFiber
  let w := Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)
  let ζ := runLayered w initial
  let pre := withPacket ζ (fun _ : Fin 2 => false)
  let E := extendPolarizedDefectLayout D.dispatchLayout
  let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ α)
  have hζ : ∀ y, D.dirtySpace y → ζ y = 0 :=
    markedExtraction_keeps_dispatchScratch D next anchor initial hInit
  have hPre (y : Qubits (m+1+1)) (hd : D.dirtySpace (y ∘ coreWire m 2)) : pre y = 0 := by
    unfold pre withPacket
    rw [hζ _ hd,ite_self]
  have ha : ∀ t, pre (Steane.replaceBits E.data x t) = choiceFresh (zeroControlInput ψ) t := by
    intro t
    change withPacket ζ (fun _ : Fin 2 => false) (Steane.replaceBits (extendPolarizedDefectLayout D.dispatchLayout).data x t) = _
    rw [extendPolarizedDefectLayout_fiber D.dispatchLayout ζ x t]
    have hs (y : Qubits (regularTagWidth n)) : ζ (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = ψ y :=
      nativeMarkedExtraction_fiber next anchor D.data initial (x ∘ coreWire m 2) α hFiber y
    exact congrArg (fun z => choiceFresh (zeroControlInput z) t) (funext hs)
  have hC : x (E.data (sourcePolarizationControl (regularTagWidth n))) = false := by
    rw [extendPolarizedDefectLayout_control D.dispatchLayout,hc]
  have hH : x (E.data (sourcePolarizationHistory (regularTagWidth n))) = true := by
    change x (E.data (packetWire (regularTagWidth n+1) 1 0)) = true
    rw [extendPolarizedDefectLayout_history D.dispatchLayout,hh]
  have hRead : (x ∘ E.data) ∘ sourcePolarizationData (regularTagWidth n) = (x ∘ coreWire m 2) ∘ D.data := by
    funext i
    exact congrArg x (extendPolarizedDefectLayout_data D.dispatchLayout i)
  rw [extractPhaseCircuit,show ∀ a b : Layered (m+1+1), ∀ p : QState (m+1+1), runLayered (a++b) p = runLayered b (runLayered a p) from
    fun _ _ _ => List.foldl_append ..,withPacket_embed]
  change runLayered (D.phaseCircuit pair z tail) pre x = _
  rw [D.phaseCircuit_recorded S κ L first next anchor axes decode r input pair z tail pre hPre x hx hActive hDecoded hC hH ha]
  exact congrArg (runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)) hRead

end QSampVerif.HNTest.NativeLabel
