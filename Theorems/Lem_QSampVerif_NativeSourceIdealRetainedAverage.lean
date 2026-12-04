import Theorems.Lem_QSampVerif_NativeSourceIdealTwirlDyad
import Theorems.Lem_QSampVerif_NativeSourceIdealRawWindow

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeCompleteSourceCall nativeMarkedSecondLinear nativeSourceSelectedFirstKet nativeIdealTwirlWord

private theorem nativeSourceIdealDyads_sum {A : Type*} [Fintype A] {m : ℕ}
    (T : NativeSourceReservedBranches m (Qubits 9 × (A ⊕ IdealTwirlCoins × A)))
    (next : RoundStep m) (anchor : Fin 9) (labels : List (Qubits 9)) (w : ℝ) (hW : 0 ≤ w)
    (before : IdealTwirlCoins → A → Qubits 9 → QState (regularTagWidth m))
    (hLabel : ∀ v r, (T.record (v,r)).2.2 = v)
    (hZero : ∀ v r, T.state (v,.inl r) = 0)
    (hScale : ∀ i r v, T.state (v,.inr (i,r)) = (Real.sqrt w : ℂ) • before i r v) :
    let output (i : IdealTwirlCoins) (r : A) (v : Qubits 9) (b : Qubits next.outW.length) :=
      nativeMarkedSecondLinear next anchor [] b (before i r v)
    T.density Finset.univ next anchor labels =
      ∑ i : IdealTwirlCoins, w • ∑ r : A, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length,
        Finsupp.single (labels++[v]) (Matrix.vecMulVec (output i r v b) (star (output i r v b))) := by
  intro output
  have hDyad (i : IdealTwirlCoins) (r : A) (v : Qubits 9) (b : Qubits next.outW.length) :
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,.inr (i,r)))
      Matrix.vecMulVec φ (star φ) = w • Matrix.vecMulVec (output i r v b) (star (output i r v b)) := by
    intro φ
    let B := nativeMarkedSecondLinear next anchor [] b
    have hBefore : T.state (v,.inr (i,r)) = (Real.sqrt w : ℂ) • (Real.sqrt 1 : ℂ) • before i r v := by
      simpa only [Real.sqrt_one,Complex.ofReal_one,one_smul] using hScale i r v
    simpa only [mul_one] using
      nativeSourceWeightedDyad_afterLinear w 1 hW zero_le_one B (T.state (v,.inr (i,r))) (before i r v) hBefore
  let row (v : Qubits 9) (r : A ⊕ IdealTwirlCoins × A) :=
    ∑ b : Qubits next.outW.length,
      let φ := nativeMarkedSecondLinear next anchor [] b (T.state (v,r))
      Finsupp.single (labels++[(T.record (v,r)).2.2]) (Matrix.vecMulVec φ (star φ))
  let term (v : Qubits 9) (i : IdealTwirlCoins) (r : A) (b : Qubits next.outW.length) :=
    Finsupp.single (labels++[v]) (w • Matrix.vecMulVec (output i r v b) (star (output i r v b)))
  have hRow (v : Qubits 9) :
      (∑ r, row v r) = ∑ i : IdealTwirlCoins, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b := by
    rw [Fintype.sum_sum_type]
    have hNone (r : A) : row v (.inl r) = 0 := by
      simp only [row,hZero,map_zero,star_zero,Matrix.vecMulVec_zero,Finsupp.single_zero,Finset.sum_const_zero]
    simp only [hNone,Finset.sum_const_zero,zero_add]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hLabel]
    exact congrArg (Finsupp.single (labels++[v])) (hDyad i r v b)
  calc
    _ = ∑ v : Qubits 9, ∑ r, row v r := Fintype.sum_prod_type _
    _ = ∑ v : Qubits 9, ∑ i : IdealTwirlCoins, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b :=
      Finset.sum_congr rfl fun v _ => hRow v
    _ = ∑ i : IdealTwirlCoins, ∑ v : Qubits 9, ∑ r : A, ∑ b : Qubits next.outW.length, term v i r b := Finset.sum_comm
    _ = ∑ i : IdealTwirlCoins, ∑ r : A, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length, term v i r b :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [term,Finset.smul_sum,Finsupp.smul_single]

private theorem nativeSourceIdealPreparation_zero {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (c : NativeSourceChoice) (hIdeal : c.ideal = true)
    (ψ : QState m) (v : Qubits 9) (r : SourceRecord S κ L first) :
    (nativeSourcePreparationBranches S κ L first next c ψ).state (v,.inl r) = 0 := by
  change (nativeCompleteSourceCall S κ L first next c).op (v,.inl r) *ᵥ ψ = 0
  rw [nativeSourceIdealOp_real_zero S κ L first next c hIdeal v r,Matrix.zero_mulVec]

/-- The original ideal retained density, including both literal replies,
is exactly the weighted sum of selected reference-question word dyads. -/
theorem nativeSourceIdealPreparation_readRaw {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (labels : List (Qubits 9)) (ψ : QState m) :
    let c : NativeSourceChoice := ⟨true,anchor,axes,reference,decode⟩
    let T := nativeSourcePreparationBranches S κ L first next c ψ
    let word (i : IdealTwirlCoins) := nativeIdealTwirlWord m i ++ reconstructionCircuit (retainedLabelLayout m) axes
    let before (i : IdealTwirlCoins) (r : SourceRecord S κ L first) (v : Qubits 9) :=
      nativeSourceSelectedFirstKet S κ L first next anchor reference (word i) r v ψ
    T.density Finset.univ next anchor labels = ∑ i : IdealTwirlCoins, (1/2 : ℝ)^19 •
      ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ b : Qubits next.outW.length,
        let φ := nativeMarkedSecondLinear next anchor [] b (before i r v)
        Finsupp.single (labels++[v]) (Matrix.vecMulVec φ (star φ)) := by
  intro c T word before
  have hLabel (v : Qubits 9) (r : NativePreparationRecord S κ L first) : (T.record (v,r)).2.2 = v := by
    cases r <;> rfl
  have hScale (i : IdealTwirlCoins) (r : SourceRecord S κ L first) (v : Qubits 9) :
      T.state (v,.inr (i,r)) = (Real.sqrt ((1/2 : ℝ)^19) : ℂ) • before i r v :=
    nativeSourceIdealFirstBranch_scaled S κ L first next anchor axes reference decode r i v ψ
  exact @nativeSourceIdealDyads_sum (SourceRecord S κ L first) inferInstance m T next anchor labels
    ((1/2 : ℝ)^19) (by positivity) before hLabel
    (nativeSourceIdealPreparation_zero S κ L first next c rfl ψ) hScale

end QSampVerif.HNTest.NativeLabel
