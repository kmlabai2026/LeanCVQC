import Theorems.Lem_QSampVerif_ProtocolNativeWeightedTargetCuts
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The original raw histories through the two guarded prefix cuts. -/
abbrev ProtocolNativeTargetCutPath (front prior : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ) :=
  let x := commonInput lam C
  Path P start (front.rounds x-start) × Path P (front.rounds x) (prior.rounds x-front.rounds x)

/-- The exact accepted input density at the original target boundary.
Both earlier checks are imposed on the same original path history. -/
noncomputable def protocolNativeTargetCutTransfer
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (path : ProtocolNativeTargetCutPath front prior P lam C start) :
    Transcript × Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let firstCount := front.rounds x-start
  let secondCount := prior.rounds x-front.rounds x
  let first := adaptiveResourceHistory P next start firstCount path.1 history
  let last := adaptiveResourceHistory P next (front.rounds x) secondCount path.2 first
  let A := adaptivePathKraus P next start firstCount path.1 history
  let B := adaptivePathKraus P next (front.rounds x) secondCount path.2 first
  (last, if (front.output (front.view x tape first)).isSome && (prior.output (prior.view x tape last)).isSome
    then B * (A * ρ * Aᴴ) * Bᴴ else 0)

private theorem adaptiveCut_trace_sum (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (∑ a : Path P start count, ((adaptivePathKraus P next start count a history) * ρ *
        (adaptivePathKraus P next start count a history)ᴴ).trace.re) = ρ.trace.re := by
  let A (a : Path P start count) := adaptivePathKraus P next start count a history
  calc
    _ = ∑ a : Path P start count, ((A a)ᴴ * A a * ρ).trace.re :=
      Finset.sum_congr rfl fun a _ => congrArg Complex.re ((Matrix.trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc]))
    _ = _ := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
      change ((∑ a : Path P start count, (A a)ᴴ * A a) * ρ).trace.re = _
      rw [show (∑ a : Path P start count, (A a)ᴴ * A a) = 1 from adaptivePathKraus_gram P next start count history,
        Matrix.one_mul]

theorem protocolNativeTargetCutTransfer_pos
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hρ : ρ.PosSemidef) (path : ProtocolNativeTargetCutPath front prior P lam C start) :
    (protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path).2.PosSemidef := by
  unfold protocolNativeTargetCutTransfer
  dsimp only
  split
  · exact (hρ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _
  · exact Matrix.PosSemidef.zero

/-- Summing the original accepted front and resource histories spends
at most the entering trace, with the adaptive prover kept fixed. -/
theorem protocolNativeTargetCutTransfer_total_le
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hρ : ρ.PosSemidef) :
    (∑ path : ProtocolNativeTargetCutPath front prior P lam C start,
      (protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path).2.trace.re) ≤ ρ.trace.re := by
  let x := commonInput lam C
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let firstCount := front.rounds x-start
  let secondCount := prior.rounds x-front.rounds x
  let A (a : Path P start firstCount) := adaptivePathKraus P next start firstCount a history
  let first (a : Path P start firstCount) := adaptiveResourceHistory P next start firstCount a history
  let B (a : Path P start firstCount) (b : Path P (front.rounds x) secondCount) :=
    adaptivePathKraus P next (front.rounds x) secondCount b (first a)
  let enter (a : Path P start firstCount) := A a * ρ * (A a)ᴴ
  have hEntry (a : Path P start firstCount) : (enter a).PosSemidef := hρ.mul_mul_conjTranspose_same _
  change (∑ path : Path P start firstCount × Path P (front.rounds x) secondCount, _) ≤ _
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : Path P start firstCount, ∑ b : Path P (front.rounds x) secondCount,
      (B a b * enter a * (B a b)ᴴ).trace.re := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      unfold protocolNativeTargetCutTransfer
      dsimp only
      split
      · exact le_rfl
      · rw [Matrix.trace_zero,Complex.zero_re]
        exact (Complex.nonneg_iff.mp ((hEntry a).mul_mul_conjTranspose_same (B a b)).trace_nonneg).1
    _ = ∑ a : Path P start firstCount, (enter a).trace.re :=
      Finset.sum_congr rfl fun a _ => adaptiveCut_trace_sum P next (front.rounds x) secondCount (first a) (enter a)
    _ = _ := adaptiveCut_trace_sum P next start firstCount history ρ

/-- The actual weighted source continuation can be read from one
common table of target-boundary densities, including signed entries. -/
theorem protocolNativeTargetCutTransfer_weighted {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (decode : Str → Option O) (weight : O → ℝ) :
    let x := commonInput lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace =
      ∑ path : ProtocolNativeTargetCutPath front prior P lam C start,
        let row := protocolNativeTargetCutTransfer front prior V P lam C tape start history ρ path
        ∑ o, (weight o : ℂ) * nativeAcceptedOutput P next output (prior.rounds x) (targetReadRounds lam C).length row.1 row.2 o := by
  intro x next output
  rw [protocolNativeWeightedTargetCuts_trace]
  let aCount := front.rounds x-start
  let bCount := prior.rounds x-front.rounds x
  conv_rhs =>
    change ∑ path : Path P start aCount × Path P (front.rounds x) bCount, _
    rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let first := adaptiveResourceHistory P next start aCount a history
  let A := adaptivePathKraus P next start aCount a history
  let last (b : Path P (front.rounds x) bCount) := adaptiveResourceHistory P next (front.rounds x) bCount b first
  let B (b : Path P (front.rounds x) bCount) := adaptivePathKraus P next (front.rounds x) bCount b first
  let admitFront := (front.output (front.view x tape first)).isSome
  let admitPrior (b : Path P (front.rounds x) bCount) := (prior.output (prior.view x tape (last b))).isSome
  let state (b : Path P (front.rounds x) bCount) := B b * (A * ρ * Aᴴ) * (B b)ᴴ
  let cut := prior.rounds x
  let count := (targetReadRounds lam C).length
  let E (b : Path P (front.rounds x) bCount) :=
    nativeAcceptedWeightedEffect P next output cut count (last b) weight
  let F (b : Path P (front.rounds x) bCount) := nativeAcceptedOutput P next output cut count (last b)
  change (if admitFront then ∑ b, if admitPrior b then (E b * state b).trace else 0 else 0) =
    ∑ b, ∑ o, (weight o : ℂ) * F b (if admitFront && admitPrior b then state b else 0) o
  cases admitFront
  · simp only [Bool.false_eq_true,if_false,Bool.false_and,map_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  · simp only [if_true,Bool.true_and]
    apply Finset.sum_congr rfl
    intro b _
    cases admitPrior b
    · simp only [Bool.false_eq_true,if_false,map_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    · simp only [if_true]
      exact nativeAcceptedWeightedEffect_trace P next output cut count (last b) weight (state b)

end QSampVerif.HNTest.NativeMeasurement
