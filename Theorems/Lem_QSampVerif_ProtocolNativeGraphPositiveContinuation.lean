import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedGauged

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- All actual accepted outputs on a positive incoming graph density
are real and nonnegative. The original guarded Four, CCZ and target
continuation consumes at most the entering trace. -/
theorem protocolNativeTargetCutOutput_positive_trace {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) (ρ : Den P)
    (hρ : ρ.PosSemidef) :
    let result := protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ
    (∀ o, result o = ((result o).re : ℂ) ∧ 0 ≤ (result o).re) ∧
      acceptedL1 result ≤ ρ.trace.re := by
  intro result
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  let T := ProtocolNativeTargetCutPath front prior P lam C start
  let row (path : T) := protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path
  let out (path : T) := nativeAcceptedOutput P next output (prior.rounds x) (targetReadRounds lam C).length
    (row path).1 (row path).2
  have hResult (o : O) : result o = ∑ path : T, out path o :=
    protocolNativeTargetCutOutput_apply front prior V P lam C tape start history decode ρ o
  have hRow (a : T) : (row a).2.PosSemidef :=
    protocolNativeTargetCutTransfer_pos front prior V P lam C tape start history ρ hρ a
  have hNonnegative (a : T) (o : O) : 0 ≤ (out a o).re :=
    nativeAcceptedOutput_nonneg P next output _ _ (row a).1 (row a).2 (hRow a) o
  have hReal (a : T) (o : O) : out a o = ((out a o).re : ℂ) :=
    nativeAcceptedOutput_positive_real P next output _ _ (row a).1 (row a).2 (hRow a) o
  have hPositive (o : O) : result o = ((result o).re : ℂ) ∧ 0 ≤ (result o).re := by
    rw [hResult,Complex.re_sum]
    refine ⟨?_,Finset.sum_nonneg fun a _ => hNonnegative a o⟩
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => hReal a o
  refine ⟨hPositive,?_⟩
  have hNorm (o : O) : ‖result o‖ = (result o).re :=
    (congrArg norm (hPositive o).1).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hPositive o).2])
  simp only [acceptedL1,hNorm]
  simp only [hResult,Complex.re_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun a _ => nativeAcceptedOutput_total_le P next output _ _
    (row a).1 (row a).2 (hRow a)).trans
    (protocolNativeTargetCutTransfer_total_le front prior V P lam C tape start history ρ hρ)

/-- The exact graph selected-pad observer is either zero or its
physically realized original guarded continuation on the same density. -/
def ProtocolNativeSelectedGraphObserver {A O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) : Prop :=
  ∀ p, observe p = 0 ∨ ∃ (tape : Str) (history : Transcript),
    observe p = protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds (commonInput lam C)) history decode

theorem ProtocolNativeSelectedGraphObserver.trace_le {A O : Type*} [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (p : A → ZMod 2 × ZMod 2) (ρ : Den P) (hρ : ρ.PosSemidef) :
    acceptedL1 (observe p ρ) ≤ ρ.trace.re := by
  rcases hObserve p with h | ⟨tape,history,h⟩
  · rw [h]
    simpa only [LinearMap.zero_apply,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero] using
      (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  · rw [h]
    exact (protocolNativeTargetCutOutput_positive_trace front prior V P lam C tape _ history decode ρ hρ).2

/-- The authenticated selected-pad observer preserves positive output
coordinates, including its exact zero branch. -/
theorem ProtocolNativeSelectedGraphObserver.positive {A O : Type*} [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe)
    (p : A → ZMod 2 × ZMod 2) (ρ : Den P) (hρ : ρ.PosSemidef) (o : O) :
    observe p ρ o = ((observe p ρ o).re : ℂ) ∧ 0 ≤ (observe p ρ o).re := by
  rcases hObserve p with h | ⟨tape,history,h⟩
  · simp [h]
  · rw [h]
    exact (protocolNativeTargetCutOutput_positive_trace front prior V P lam C tape _ history decode ρ hρ).1 o

/-- Each literal retained-pad diagonal is a positive sum over the
original discarded clear and ciphertext rows. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_pos {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G : Matrix O ((I → Bool) × S) ℂ) (ψ : (I → Bool) × S → ℂ) (f : I → MBQCOriginalKeyCharacter) :
    (mbqcOriginalTerminalSelectedCoherentAt e τ p aux G G ψ ψ f f).PosSemidef := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,mbqcOriginalTerminalSelectedGauged]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

variable {P : Prover} {p : List MBQCCopyPlan} {A O S : Type*}
  [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The original selected resource diagonal at every admitted private
graph reply and selected terminal pad. -/
def selectedDiagonal (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) : Den P :=
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  let v := r.out u d
  let G := r.matrix hCols v
  mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux G G
    (v.clear ∘ E.symm) (v.clear ∘ E.symm) (F v.charge) (F v.charge)

/-- The complete original accepted output of a positive graph arm at
one literal raw record, with its selected observer on each fresh pad. -/
def selectedPositiveOutput (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
      observe a (r.selectedDiagonal hCols u selected aux d a)

/-- The exact admitted private graph replies and fresh selected pads
give a nonnegative real accepted output on each positive arm. -/
theorem selectedPositiveOutput_positive {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {decode : Str → Option O} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) (o : O) :
    let out := r.selectedPositiveOutput hCols u selected aux observe
    out o = ((out o).re : ℂ) ∧ 0 ≤ (out o).re := by
  intro out
  let U := NativeFramedOutcomes r.width r.accepts 0 r.count
  let W := A → ZMod 2 × ZMod 2
  let val (d : U) (a : W) := observe a (r.selectedDiagonal hCols u selected aux d a) o
  let c := (Fintype.card W : ℝ)⁻¹
  let z := ∑ d : U, c * ∑ a : W, (val d a).re
  have hCell (d : U) (a : W) : val d a = ((val d a).re : ℂ) ∧ 0 ≤ (val d a).re :=
    hObserve.positive a _ (mbqcOriginalTerminalSelectedCoherentAt_pos _ _ _ _ _ _ _) o
  have hz : 0 ≤ z := Finset.sum_nonneg fun d _ => mul_nonneg (by unfold c; positivity)
    (Finset.sum_nonneg fun a _ => (hCell d a).2)
  have hOut : out o = (z : ℂ) := by
    simp only [out,selectedPositiveOutput,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ d : U, ((Fintype.card W : ℂ)⁻¹ * ∑ a : W, val d a)) = (z : ℂ)
    simp only [z,c,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun d _ => congrArg (fun x => (Fintype.card W : ℂ)⁻¹ * x) ?_
    exact Finset.sum_congr rfl fun a _ => (hCell d a).1
  rw [hOut,Complex.ofReal_re]
  exact ⟨rfl,hz⟩

private theorem acceptedL1_sum_le {I O' : Type*} [Fintype I] [Fintype O'] (val : I → O' → ℂ) :
    acceptedL1 (∑ i, val i) ≤ ∑ i, acceptedL1 (val i) := by
  simp only [acceptedL1,Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun o _ => norm_sum_le _ _

private theorem acceptedL1_nonnegScale {O' : Type*} [Fintype O'] (x : O' → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    acceptedL1 ((c : ℂ) • x) = c * acceptedL1 x := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

/-- The actual positive continuation can only lower the selected
terminal trace at the fixed raw original graph record. -/
theorem selectedPositiveOutput_le {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {decode : Str → Option O} (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) :
    acceptedL1 (r.selectedPositiveOutput hCols u selected aux observe) ≤ r.selectedTrace hCols u selected aux := by
  let c := (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let val (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :=
    r.selectedDiagonal hCols u selected aux d a
  have hCell (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (a : A → ZMod 2 × ZMod 2) :
      acceptedL1 (observe a (val d a)) ≤ (val d a).trace.re :=
    hObserve.trace_le a _ (mbqcOriginalTerminalSelectedCoherentAt_pos _ _ _ _ _ _ _)
  change acceptedL1 (∑ d, (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a, observe a (val d a)) ≤
    ∑ d, c * ∑ a, (val d a).trace.re
  rw [show (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ = (c : ℂ) by
    simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
  refine (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [acceptedL1_nonnegScale _ c hc]
  exact mul_le_mul_of_nonneg_left
    ((acceptedL1_sum_le _).trans (Finset.sum_le_sum fun a _ => hCell d a)) hc

end

end QSampVerif.MBQCOriginalRankedGraphRecord
