import Theorems.Lem_QSampVerif_NativeSourcePolarizedFlags
import Theorems.Lem_QSampVerif_NativeMarkedExtraction

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket HNTest.NativeLabel
open scoped Classical

/-- The original live wires inside one local phase circuit. -/
def sourcePolarizationData (n : ℕ) : Fin n ↪ Fin (n+1+1) :=
  (afterControl n).trans (coreWire (n+1) 1)

/-- The scratch wire starts in zero, then stores the accepted marker. -/
def sourcePolarizationHistory (n : ℕ) : Fin (n+1+1) :=
  packetWire (n+1) 1 0

private theorem polarizationMarker_ne_history {n : ℕ} (marker : Fin n) :
    sourcePolarizationData n marker ≠ sourcePolarizationHistory n := by
  intro h
  have hm := marker.isLt
  have he := congrArg Fin.val h
  change marker.val + 1 = n+1+0 at he
  omega

private def oneMarker {n : ℕ} (marker : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => marker,fun i j _ => Subsingleton.elim i j⟩

private theorem oneMarker_replace {n : ℕ} (marker : Fin n) (x : Qubits n) (b : Bool) :
    Steane.replaceBits (oneMarker marker) x (fun _ => b) = Function.update x marker b := by
  funext i
  by_cases h : i = marker
  · subst i
    exact (Steane.replaceBits_inside (oneMarker marker) x (fun _ => b) (0 : Fin 1)).trans
      (Function.update_self marker b x).symm
  · exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨j,he⟩ => h he.symm)).trans
      (Function.update_of_ne h b x).symm

/-- Execute a phase experiment, place its selected marker into the
now-clean scratch history cell, and run the continuation on the live
coordinates with the original marker restored to zero. -/
def sourcePolarizationRecorded {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) : Layered (n+1+1) :=
  (nativeSourcePolarizationCircuit (a++sourceAlignAcceptedFlags (oneMarker marker) (fun _ => left))
      (b++sourceAlignAcceptedFlags (oneMarker marker) (fun _ => right)) z ++
    releaseMarkedOutcome (sourcePolarizationData n marker) (sourcePolarizationHistory n) (polarizationMarker_ne_history marker)) ++
  Steane.embedCircuit (sourcePolarizationData n) tail

private theorem run_releaseMarkedOutcome {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) :
    runLayered (releaseMarkedOutcome marker history h) ψ x =
      ψ (Function.update (Function.update x marker (xor (x marker) (x history))) history (x marker)) := by
  change ψ (Function.update
    (Function.update x marker (xor (x marker) (x history))) history
    (xor ((Function.update x marker (xor (x marker) (x history))) history)
      ((Function.update x marker (xor (x marker) (x history))) marker))) = _
  simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [Bool.xor_comm (x marker), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem recorded_coordinates {n : ℕ} (x : Qubits (n+1+1))
    (h : x (sourcePolarizationControl n) = false) :
    x ∘ coreWire (n+1) 1 = controlCons false (x ∘ sourcePolarizationData n) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · rfl

private theorem recorded_update_core {n : ℕ} (marker : Fin n) (x : Qubits (n+1+1)) (b c : Bool) :
    Function.update (Function.update x (sourcePolarizationData n marker) b) (sourcePolarizationHistory n) c ∘
        sourcePolarizationData n =
      Function.update (x ∘ sourcePolarizationData n) marker b := by
  funext i
  have hh : sourcePolarizationData n i ≠ sourcePolarizationHistory n := polarizationMarker_ne_history i
  by_cases h : i = marker
  · subst i
    simp only [Function.comp_apply,Function.update_of_ne hh,Function.update_self]
  · simp only [Function.comp_apply,Function.update_of_ne hh,Function.update_of_ne ((sourcePolarizationData n).injective.ne h),
      Function.update_of_ne h]

private theorem recorded_update_control {n : ℕ} (marker : Fin n) (x : Qubits (n+1+1)) (b c : Bool) :
    Function.update (Function.update x (sourcePolarizationData n marker) b) (sourcePolarizationHistory n) c
        (sourcePolarizationControl n) = x (sourcePolarizationControl n) := by
  have hh : sourcePolarizationControl n ≠ sourcePolarizationHistory n := by
    intro h
    have he := congrArg Fin.val h
    change 0 = n+1+0 at he
    omega
  have hm : sourcePolarizationControl n ≠ sourcePolarizationData n marker := by
    intro h
    have he := congrArg Fin.val h
    change 0 = marker.val+1 at he
    omega
  simp only [Function.update_of_ne hh,Function.update_of_ne hm]

private theorem choiceFresh_at {n : ℕ} (φ : QState (n+1)) (x : Qubits (n+1+1)) :
    choiceFresh φ x = if x (sourcePolarizationHistory n) then 0 else φ (x ∘ coreWire (n+1) 1) := by
  have hOne : (x ∘ packetWire (n+1) 1 = fun _ => false) ↔ x (sourcePolarizationHistory n) = false := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      exact (congrArg (fun t => x (packetWire (n+1) 1 t)) hj).trans h
  simp only [choiceFresh,withPacket,hOne]
  cases x (sourcePolarizationHistory n) <;> simp

/-- The postselected recorded slice is the exact physical local phase
state passed to an arbitrary native continuation, on every live
coordinate. The returned amplitude includes the success factor. -/
theorem sourcePolarizationRecorded_run {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) (ψ : QState n)
    (x : Qubits (n+1+1)) (hc : x (sourcePolarizationControl n) = false)
    (hh : x (sourcePolarizationHistory n) = true) :
    runLayered (sourcePolarizationRecorded a b tail marker left right z)
      (choiceFresh (zeroControlInput ψ)) x =
      runLayered tail (fun y => if y marker then 0 else
        (2⁻¹ : ℂ)*(runLayered a ψ (Function.update y marker left)+
          zPhase z*runLayered b ψ (Function.update y marker right))) (x ∘ sourcePolarizationData n) := by
  obtain ⟨_,φ,hRun,hEval⟩ := nativeSourcePolarization_alignedFlags a b (oneMarker marker) (fun _ => left) (fun _ => right) z ψ
  have hAppend {m : ℕ} (u v : Layered m) (χ : QState m) : runLayered (u++v) χ = runLayered v (runLayered u χ) := List.foldl_append ..
  unfold sourcePolarizationRecorded
  rw [hAppend,hAppend,hRun,Steane.runEmbedded_apply]
  congr 1
  funext y
  let q := Steane.replaceBits (sourcePolarizationData n) x y
  have hData : q ∘ sourcePolarizationData n = y := funext (Steane.replaceBits_inside _ _ _)
  have hMarker : q (sourcePolarizationData n marker) = y marker := congrFun hData marker
  have hControl : q (sourcePolarizationControl n) = false := by
    rw [show q (sourcePolarizationControl n) = x (sourcePolarizationControl n) from
      Steane.replaceBits_outside _ _ _ _ (by rintro ⟨i,hi⟩; have he := congrArg Fin.val hi; change i.val+1 = 0 at he; omega)]
    exact hc
  have hHistory : q (sourcePolarizationHistory n) = true :=
    (Steane.replaceBits_outside _ _ _ _ (fun ⟨i,hi⟩ => polarizationMarker_ne_history i hi)).trans hh
  change runLayered (releaseMarkedOutcome _ _ (polarizationMarker_ne_history marker)) (choiceFresh φ) q = _
  rw [run_releaseMarkedOutcome,hMarker,hHistory,choiceFresh_at,Function.update_self]
  cases hy : y marker
  · rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true]
    let p := Function.update (Function.update q (sourcePolarizationData n marker) (xor false true))
      (sourcePolarizationHistory n) false
    have hpC : p (sourcePolarizationControl n) = false := (recorded_update_control _ _ _ _).trans hControl
    have hpD : p ∘ sourcePolarizationData n = Function.update y marker true := by
      rw [recorded_update_core,hData,Bool.false_xor]
    change φ (p ∘ coreWire (n+1) 1) = _
    rw [recorded_coordinates p hpC,hpD,hEval (Function.update y marker true) (fun _ => Function.update_self _ _ _),
      oneMarker_replace,oneMarker_replace,Function.update_idem,Function.update_idem]
  · simp only [if_true]

theorem sourcePolarizationRecorded_size {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) :
    numInstr (sourcePolarizationRecorded a b tail marker left right z) ≤
      75*(numInstr a+numInstr b+2)+9+numInstr tail := by
  obtain ⟨h,_,_,_⟩ := nativeSourcePolarization_alignedFlags a b (oneMarker marker) (fun _ => left) (fun _ => right) z (0 : QState n)
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
  simp only [sourcePolarizationRecorded,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  have hRelease : numInstr (releaseMarkedOutcome (sourcePolarizationData n marker) (sourcePolarizationHistory n)
      (polarizationMarker_ne_history marker)) = 2 := rfl
  rw [hRelease]
  omega

end QSampVerif
