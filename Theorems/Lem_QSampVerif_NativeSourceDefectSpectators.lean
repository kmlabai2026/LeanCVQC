import Theorems.Lem_QSampVerif_NativeSourceChartPlacement
import Theorems.Lem_QSampVerif_NativeSourceLocalPolarization

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Classical

private theorem update_replace_body {k d : ℕ} (e : Fin k ↪ Fin d)
    (x : Qubits d) (y : Qubits k) (i : Fin k) (b : Bool) :
    Steane.replaceBits e x (Function.update y i b) =
      Function.update (Steane.replaceBits e x y) (e i) b := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨h,rfl⟩ := hj
    rw [Steane.replaceBits_inside]
    by_cases he : h = i
    · subst h
      simp only [Function.update_self]
    · rw [Function.update_of_ne he,Function.update_of_ne (e.injective.ne he),Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne (fun h => hj ⟨i,h.symm⟩),
      Steane.replaceBits_outside _ _ _ _ hj]

/-- The retained local projectors preserve each spectator amplitude
under the concrete chart placement. -/
theorem applySiteEffects_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (R : RotationLayout k) (S : RotationLayout d)
    (hData : ∀ i, e (R.data i) = S.data i) (hControl : e R.control = S.control)
    (axes : SourceAxisRequest) (v : Qubits 9) (ψ : QState d)
    (sites : List (Fin 9)) (x : Qubits d) (y : Qubits k) :
    applySiteEffects S axes v ψ sites (Steane.replaceBits e x y) =
      applySiteEffects R axes v (fun z => ψ (Steane.replaceBits e x z)) sites y := by
  induction sites generalizing y with
  | nil => rfl
  | cons i sites ih =>
    simp only [applySiteEffects,siteMix,apply1]
    rw [← hData i,← hControl,Steane.replaceBits_inside,Steane.replaceBits_inside]
    simp only [← update_replace_body,ih]

private theorem retainedDataPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (i : Fin 9) :
    retainedChartPlacement e (retainedDataEmbedding k i) = retainedDataEmbedding d i :=
  retainedChartPlacement_selector e _

private theorem retainedFlagPlacement {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (retainedFlagWire k) = retainedFlagWire d :=
  retainedChartPlacement_selector e 0

private theorem retainedMarkerPlacement {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (retainedDefectWire k) = retainedDefectWire d :=
  retainedChartPlacement_clean e 1

/-- The physical G/B marker of the larger source column gives the
same local selected branch on each arbitrary reference fiber. -/
theorem retainedDefectCircuit_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (axes : SourceAxisRequest) (v : Qubits 9) (ψ : QState (regularTagWidth d))
    (hClean : ∀ x j, x (cleanWire (d+1) regularTagCount j) = true → ψ x = 0)
    (b : Bool) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let f := retainedChartPlacement e
    let φ : QState (regularTagWidth k) := fun z => ψ (Steane.replaceBits f x z)
    runLayered (defectCircuit (retainedDefectLayout d v) axes) ψ
      (Steane.replaceBits f x (Function.update y (retainedDefectWire k) b)) =
      runLayered (defectCircuit (retainedDefectLayout k v) axes) φ (Function.update y (retainedDefectWire k) b) := by
  intro f φ
  have hCleanSmall (u : Qubits (regularTagWidth k)) (j : Fin regularTagCount)
      (h : u (cleanWire (k+1) regularTagCount j) = true) : φ u = 0 := by
    apply hClean _ j
    rw [← retainedChartPlacement_clean e j]
    exact (Steane.replaceBits_inside f x u _).trans h
  rw [update_replace_body,retainedMarkerPlacement e,retainedDefectCircuit_slice axes v ψ hClean b,
    retainedDefectCircuit_slice axes v φ hCleanSmall b,← retainedMarkerPlacement e,← update_replace_body]
  have hG := applySiteEffects_replaceFiber f (retainedDefectLayout k v).rotation (retainedDefectLayout d v).rotation
    (retainedDataPlacement e) (retainedFlagPlacement e) axes v ψ (List.finRange 9) x
    (Function.update y (retainedDefectWire k) false)
  cases b
  · simp only [Bool.false_eq_true,if_false,Pi.sub_apply,hG]
    rfl
  · exact hG

/-- The branch operators in the growing source algebra are the
literal small G/B experiments on the original prover placement,
including any entangled live memory from earlier calls. -/
theorem nativeDefectSideOperator_chartFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep k) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (ψ : QState d)
    (b : Bool) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let input : QState k := fun z => ψ ((wireSubsetBasisEquiv e).symm (z,retainedChartSpectator e x))
    let big := nativeDefectSideOperator S κ L (placeSourceRound e first) (placeSourceRound e next) anchor axes decode b
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r)
    let small := nativeDefectSideOperator S κ L first next anchor axes decode b r
    (big *ᵥ ψ) (retainedLayoutBasis d (Steane.replaceBits (retainedChartPlacement e) x y)) =
      (small *ᵥ input) (retainedLayoutBasis k y) := by
  intro input big small
  let f := retainedChartPlacement e
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let r' := placeFirstRecord e S κ L (Question.frameWidth 9) first r
  let u := sourceSignedDilation (placeSourceRound e next) anchor *ᵥ
    compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q ψ r'
  let v := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
  let ζ := retainedSignedDataChart d u
  let ξ := retainedSignedDataChart k v
  let l := preparationBits (oldSourceLabel S κ L first axes decode r)
  let l' := preparationBits (oldSourceLabel S κ L (placeSourceRound e first) axes decode r')
  have hLab : l' = l :=
    congrArg preparationBits (decodedLabel_placeFirstRecord e S κ L (Question.frameWidth 9) first r q decode)
  have hξ : (fun z => ζ (Steane.replaceBits f x z)) = ξ :=
    funext (retainedRawChart_replaceFiber e S κ L (Question.frameWidth 9) first next anchor q r ψ x)
  let a := Steane.replaceBits f x y
  have ha : a (retainedDefectWire d) = y (retainedDefectWire k) := by
    rw [← retainedMarkerPlacement e]
    exact Steane.replaceBits_inside f x y _
  have hB := congrFun (nativeDefectSideOperator_physical S κ L (placeSourceRound e first)
    (placeSourceRound e next) anchor axes decode b r' ψ) (retainedLayoutBasis d a)
  have hS := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode b r input)
    (retainedLayoutBasis k y)
  change (if (retainedLayoutBasis d).symm (retainedLayoutBasis d a) (retainedDefectWire d) then 0
    else runLayered (defectCircuit (retainedDefectLayout d l') axes) ζ
      (Function.update ((retainedLayoutBasis d).symm (retainedLayoutBasis d a)) (retainedDefectWire d) b)) =
      (big *ᵥ ψ) (retainedLayoutBasis d a) at hB
  change (if (retainedLayoutBasis k).symm (retainedLayoutBasis k y) (retainedDefectWire k) then 0
    else runLayered (defectCircuit (retainedDefectLayout k l) axes) ξ
      (Function.update ((retainedLayoutBasis k).symm (retainedLayoutBasis k y)) (retainedDefectWire k) b)) =
      (small *ᵥ input) (retainedLayoutBasis k y) at hS
  have hBranch := retainedDefectCircuit_replaceFiber e axes l ζ (retainedSignedDataChart_clean u) b x y
  change runLayered (defectCircuit (retainedDefectLayout d l) axes) ζ
      (Steane.replaceBits f x (Function.update y (retainedDefectWire k) b)) =
    runLayered (defectCircuit (retainedDefectLayout k l) axes) (fun z => ζ (Steane.replaceBits f x z))
      (Function.update y (retainedDefectWire k) b) at hBranch
  rw [hξ,update_replace_body,retainedMarkerPlacement e] at hBranch
  rw [← hB,← hS]
  simp only [Equiv.symm_apply_apply,ha,hLab,hBranch,a]


end QSampVerif.HNTest.NativeLabel
