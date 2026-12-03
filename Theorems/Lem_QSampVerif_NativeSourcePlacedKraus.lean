import Theorems.Lem_QSampVerif_NativeSourceIdealRecorded
import Theorems.Lem_QSampVerif_NativeSourceTwirlSpectators
import Theorems.Lem_QSampVerif_NativeSourceReconstructionSpectators

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Classical Matrix

/-- The accepted physical phase ket of a marked branch carries the
precise spectator from the growing source chronology. -/
theorem nativePolarizedBranch_chartFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep k) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (ψ : QState d)
    (pair : Fin 3) (z : Fin 4) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let input : QState k := fun w => ψ ((wireSubsetBasisEquiv e).symm (w,retainedChartSpectator e x))
    let big b := nativeDefectSideOperator S κ L (placeSourceRound e first) (placeSourceRound e next) anchor axes decode b
      (placeFirstRecord e S κ L (Question.frameWidth 9) first r)
    let small b := nativeDefectSideOperator S κ L first next anchor axes decode b r
    let side := sourceDefectPair pair
    (sourcePolarizedBranch (big side.1) (big side.2) z *ᵥ ψ)
      (retainedLayoutBasis d (Steane.replaceBits (retainedChartPlacement e) x y)) =
      (sourcePolarizedBranch (small side.1) (small side.2) z *ᵥ input) (retainedLayoutBasis k y) := by
  intro input big small side
  have h (b : Bool) : (big b *ᵥ ψ) (retainedLayoutBasis d (Steane.replaceBits (retainedChartPlacement e) x y)) =
      (small b *ᵥ input) (retainedLayoutBasis k y) :=
    nativeDefectSideOperator_chartFiber e S κ L first next anchor axes decode r ψ b x y
  simp only [sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,Pi.add_apply,h]

private theorem nativeSourcePlacedWord_fiber {k d : ℕ} (e : Fin k ↪ Fin d) (word : Layered k)
    (ψ : QState d) (x : Qubits d) (y : Qubits k) :
    runLayered (Steane.embedCircuit e word) ψ (Steane.replaceBits e x y) =
      runLayered word (fun z => ψ (Steane.replaceBits e x z)) y := by
  rw [Steane.runEmbedded_apply]
  have hRead : Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside _ _ _)
  have hAgain (z : Qubits k) : Steane.replaceBits e (Steane.replaceBits e x y) z = Steane.replaceBits e x z := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ h,Steane.replaceBits_outside _ _ _ _ h,Steane.replaceBits_outside _ _ _ _ h]
  simp only [hRead,hAgain]

/-- The ideal branch operator of the growing-width source experiment
has exactly the local physical reference reply, twirl word and
reconstructed label on each entangled live-memory fiber. -/
theorem nativeIdealBranchOperator_chartFiber {k d : ℕ} (e : Fin k ↪ Fin d)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep k) (anchor : Fin 9)
    (axes : SourceAxisRequest) (reference : Question 9) (r : SourceRecord S κ L first) (ψ : QState d)
    (coins : IdealTwirlCoins) (v : Qubits 9) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let input : QState k := fun w => ψ ((wireSubsetBasisEquiv e).symm (w,retainedChartSpectator e x))
    let big := nativeIdealBranchOperator S κ L (placeSourceRound e first) (placeSourceRound e next) anchor axes reference v
      (coins,placeFirstRecord e S κ L (Question.frameWidth 9) first r)
    let small := nativeIdealBranchOperator S κ L first next anchor axes reference v (coins,r)
    (big *ᵥ ψ) (retainedLayoutBasis d (Steane.replaceBits (retainedChartPlacement e) x y)) =
      (small *ᵥ input) (retainedLayoutBasis k y) := by
  intro input big small
  let f := retainedChartPlacement e
  let q := reference.fixedCode (Question.frameWidth 9)
  let r' := placeFirstRecord e S κ L (Question.frameWidth 9) first r
  let u := sourceSignedDilation (placeSourceRound e next) anchor *ᵥ
    compiledCHSHFirstState S κ L (Question.frameWidth 9) (placeSourceRound e first) q ψ r'
  let w := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
  let ζ := retainedSignedDataChart d u
  let ξ := retainedSignedDataChart k w
  let A := reconstructionCircuit (retainedLabelLayout d) axes
  let B := reconstructionCircuit (retainedLabelLayout k) axes
  let U := nativeIdealTwirlWord d coins
  let V := nativeIdealTwirlWord k coins
  have hξ : (fun z => ζ (Steane.replaceBits f x z)) = ξ :=
    funext (retainedRawChart_replaceFiber e S κ L (Question.frameWidth 9) first next anchor q r ψ x)
  have hT (a : Qubits (regularTagWidth d)) (j : Fin regularTagCount)
      (ha : a (cleanWire (d+1) regularTagCount j) = true) : runLayered U ζ a = 0 :=
    nativeIdealTwirlWord_cleanKet ζ (retainedSignedDataChart_clean u) coins a j ha
  have hAfter : (fun a => runLayered U ζ (Steane.replaceBits f x a)) = runLayered V ξ := by
    funext a
    have hLarge : U = Steane.embedCircuit f V := (nativeIdealTwirlWord_chartPlacement e coins).symm
    rw [hLarge,nativeSourcePlacedWord_fiber f V ζ x a,hξ]
  have hHead : retainedRecordedKet v (runLayered A (runLayered U ζ)) (retainedLayoutBasis d (Steane.replaceBits f x y)) =
      retainedRecordedKet v (runLayered B (runLayered V ξ)) (retainedLayoutBasis k y) := by
    have h := retainedReconstruction_replaceFiber e axes v (runLayered U ζ) hT x y
    change retainedRecordedKet v (runLayered A (runLayered U ζ)) (retainedLayoutBasis d (Steane.replaceBits f x y)) =
      retainedRecordedKet v (runLayered B (fun a => runLayered U ζ (Steane.replaceBits f x a))) (retainedLayoutBasis k y) at h
    rw [hAfter] at h
    exact h
  have hB : big *ᵥ ψ = (Real.sqrt ((1 / 2 : ℝ)^19) : ℂ) • retainedRecordedKet v (runLayered (U++A) ζ) :=
    nativeIdealBranchOperator_recorded_mulVec S κ L (placeSourceRound e first) (placeSourceRound e next) anchor axes reference r' coins v ψ
  have hS : small *ᵥ input = (Real.sqrt ((1 / 2 : ℝ)^19) : ℂ) • retainedRecordedKet v (runLayered (V++B) ξ) :=
    nativeIdealBranchOperator_recorded_mulVec S κ L first next anchor axes reference r coins v input
  have hApp {n : ℕ} (a b : Layered n) (p : QState n) : runLayered (a++b) p = runLayered b (runLayered a p) := List.foldl_append ..
  rw [hB,hS,hApp,hApp]
  simp only [Pi.smul_apply,hHead,f]

end QSampVerif.HNTest.NativeLabel
