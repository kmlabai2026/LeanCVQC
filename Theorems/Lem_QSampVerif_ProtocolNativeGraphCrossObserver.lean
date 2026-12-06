import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier
import Theorems.Lem_QSampVerif_PhysicalCrossTerms

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Basis (I S : Type*) := (I → Bool) × S

private theorem protocolNativeWeightedTargetCuts_pos {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) :
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight).PosSemidef := by
  unfold protocolNativeWeightedTargetCuts
  dsimp only
  refine Matrix.posSemidef_sum _ fun a _ => ?_
  split
  · apply Matrix.PosSemidef.conjTranspose_mul_mul_same
    refine Matrix.posSemidef_sum _ fun b _ => ?_
    split
    · exact (nativeAcceptedWeightedEffect_isEffect _ _ _ _ _ _ weight hWeight).1.conjTranspose_mul_mul_same _
    · exact Matrix.PosSemidef.zero
  · exact Matrix.PosSemidef.zero

/-- Each observed output coordinate is the effect of the actual
guarded original continuation on that selected pad. -/
theorem ProtocolNativeSelectedGraphObserver.effect {A O : Type*} [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (p : A → ZMod 2 × ZMod 2) (o : O) :
    ∃ E : Den P, E.PosSemidef ∧ ∀ ρ, observe p ρ o = (E * ρ).trace := by
  rcases hObserve p with h | ⟨tape,history,h⟩
  · exact ⟨0,Matrix.PosSemidef.zero,fun ρ => by rw [h]; simp⟩
  let weight (i : O) : ℝ := if i = o then 1 else 0
  let E := protocolNativeWeightedTargetCuts front prior V P lam C tape (front.rounds (commonInput lam C)) history decode weight
  have hWeight (i : O) : 0 ≤ weight i ∧ weight i ≤ 1 := by unfold weight; split <;> norm_num
  refine ⟨E,protocolNativeWeightedTargetCuts_pos front prior V P lam C tape _ history decode weight hWeight,?_⟩
  intro ρ
  rw [h]
  rfl

private theorem terminalSelectedGauged_crossMatrix {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (P : Matrix (Basis A S) (Basis A S) ℂ)
    (G H : (Drop e → Bool) → Matrix O (Basis A S) ℂ) (ψ φ : Basis I S → ℂ) :
    let J := (Drop e → Bool) × (Drop e → Bool)
    let col (G : (Drop e → Bool) → Matrix O (Basis A S) ℂ) (ψ : Basis I S → ℂ) : Matrix O J ℂ :=
      Matrix.of fun o j => (G j.1 *ᵥ (P *ᵥ fun x => ψ ((mbqcOriginalTerminalSelectionBasis e S).symm (j.2,x)))) o
    mbqcOriginalTerminalSelectedGauged e P G H ψ φ = col G ψ * (1 : Matrix J J ℂ) * (col H φ)ᴴ := by
  classical
  intro J col
  rw [Matrix.mul_one]
  ext x y
  simp only [mbqcOriginalTerminalSelectedGauged,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,col,Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr (by ext; simp) fun _ _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- The literal terminal selected row obeys the physical cross bound
under its actual common positive observer, keeping all original
discarded clear coordinates and raw terminal ciphertext replies. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_observedCross {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (e : A ↪ I) (τ : I → ZMod 4) (aux : Matrix S S ℂ) (p : A → ZMod 2 × ZMod 2) (o : O)
    (G H : Matrix (Qubits P.n) (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let row (G H : Matrix (Qubits P.n) (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :=
      observe p (mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g) o
    ‖row G H ψ φ f g‖ ≤ Real.sqrt (row G G ψ ψ f f).re * Real.sqrt (row H H φ φ g g).re := by
  intro row
  obtain ⟨M,hM,hObs⟩ := hObserve.effect p o
  let pad := mbqcOriginalTerminalBankPauli p aux
  let J := (Drop e → Bool) × (Drop e → Bool)
  let col (G : Matrix (Qubits P.n) (Basis I S) ℂ) (ψ : Basis I S → ℂ) (f : I → MBQCOriginalKeyCharacter) :
      Matrix (Qubits P.n) J ℂ := Matrix.of fun o j =>
    (mbqcOriginalTerminalSelectedOperator e τ G f j.1 *ᵥ (pad *ᵥ fun x =>
      (mbqcOriginalTerminalCharacterGauge f *ᵥ ψ) ((mbqcOriginalTerminalSelectionBasis e S).symm (j.2,x)))) o
  have hRow (A B : Matrix (Qubits P.n) (Basis I S) ℂ) (u v : Basis I S → ℂ) (a b : I → MBQCOriginalKeyCharacter) :
      row A B u v a b = (M * (col A u a * (1 : Matrix J J ℂ) * (col B v b)ᴴ)).trace := by
    unfold row
    rw [hObs,mbqcOriginalTerminalSelectedCoherentAt_gauged]
    apply congrArg (fun D : Den P => (M*D).trace)
    exact terminalSelectedGauged_crossMatrix e pad (mbqcOriginalTerminalSelectedOperator e τ A a)
      (mbqcOriginalTerminalSelectedOperator e τ B b) (mbqcOriginalTerminalCharacterGauge a *ᵥ u)
      (mbqcOriginalTerminalCharacterGauge b *ᵥ v)
  rw [hRow,hRow,hRow]
  exact physicalCrossTerm_norm_le M (1 : Matrix J J ℂ) hM Matrix.PosSemidef.one (col G ψ f) (col H φ g)

/-- Average a physical cross term over a shared nonnegative finite
weight. Both diagonal weights keep the same admitted records. -/
theorem graphWeightedCross_sum_le {I : Type*} [Fintype I]
    (weight l r : I → ℝ) (cross : I → ℂ) (hWeight : ∀ i, 0 ≤ weight i)
    (hL : ∀ i, 0 ≤ l i) (hR : ∀ i, 0 ≤ r i)
    (hCross : ∀ i, ‖cross i‖ ≤ Real.sqrt (l i) * Real.sqrt (r i)) :
    ‖∑ i, (weight i : ℂ) * cross i‖ ≤
      Real.sqrt (∑ i, weight i * l i) * Real.sqrt (∑ i, weight i * r i) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, weight i * (Real.sqrt (l i) * Real.sqrt (r i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hWeight i)]
      exact mul_le_mul_of_nonneg_left (hCross i) (hWeight i)
    _ = ∑ i, Real.sqrt (weight i * l i) * Real.sqrt (weight i * r i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.sqrt_mul (hWeight i),Real.sqrt_mul (hWeight i)]
      calc
        _ = (Real.sqrt (weight i))^2 * (Real.sqrt (l i)*Real.sqrt (r i)) := by rw [Real.sq_sqrt (hWeight i)]
        _ = _ := by ring
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg (hWeight i) (hL i)) (fun i => mul_nonneg (hWeight i) (hR i))

end

end QSampVerif.HNTest.NativeMeasurement
