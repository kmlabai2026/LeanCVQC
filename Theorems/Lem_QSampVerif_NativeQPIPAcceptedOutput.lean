import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance

set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- The physical remaining verifier and prover rounds pulled back to the
prefix density, keeping each accepted output in its own component. -/
def nativeAcceptedOutput {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ o := (adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history * ρ).trace
  map_add' ρ τ := by
    funext o
    simp only [Matrix.mul_add, Matrix.trace_add, Pi.add_apply]
  map_smul' z ρ := by
    funext o
    simp only [Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The accepted classical output at an individual symbol is the actual
literal suffix mass for an incoming pure state. -/
theorem nativeAcceptedOutput_dyad {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) (o : O) :
    (nativeAcceptedOutput P next output start rounds history (Matrix.vecMulVec ψ (star ψ)) o).re =
      runFrom (party next (fun h => decide (output h = some o))) P (some [true]) start rounds history ψ := by
  rw [runFrom_eq_adaptiveEffect]
  change ((adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history *
    Matrix.vecMulVec ψ (star ψ)).trace).re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

private theorem runFrom_verifier_output_eq_predicate (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start rounds history ψ =
      runFrom (party (fun h => (V.next (V.view input seed h)).take (V.msgBound input))
        (fun h => decide (V.output (V.view input seed h) = some symbol))) P (some [true]) start rounds history ψ := by
  induction rounds generalizing start history ψ with
  | zero =>
    by_cases h : V.output (V.view input seed history) = some symbol <;>
      simp [runFrom, ClassicalVerifier.party, NativeFixedTranscript.party, h]
  | succ rounds ih =>
    simp only [runFrom, ClassicalVerifier.party, NativeFixedTranscript.party, pow_zero, inv_one, one_mul]
    apply Finset.sum_congr rfl
    intro r _
    cases h : P.steps[start]? with
    | none => exact ih _ _ _
    | some s => exact Finset.sum_congr rfl (fun _ _ => ih _ _ _)

/-- The Section 13 accepted suffix on the literal fixed verifier tape and
clipped transcript. The stored outcome remains its actual output string. -/
def verifierAcceptedSuffix (V : ClassicalVerifier) (P : Prover) (input seed : Str)
    (start rounds : ℕ) (history : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Str → ℂ) :=
  nativeAcceptedOutput P (fun tr => (V.next (V.view input seed tr)).take (V.msgBound input))
    (fun tr => V.output (V.view input seed tr)) start rounds history

theorem verifierAcceptedSuffix_dyad (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) :
    (verifierAcceptedSuffix V P input seed start rounds history (Matrix.vecMulVec ψ (star ψ)) symbol).re =
      runFrom (V.party input seed) P (some symbol) start rounds history ψ := by
  rw [runFrom_verifier_output_eq_predicate]
  exact nativeAcceptedOutput_dyad P _ _ start rounds history ψ symbol

/-- Outcome-resolved probabilities stay nonnegative on every positive
incoming density even when the original prover state is mixed. -/
theorem nativeAcceptedOutput_nonneg {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) (o : O) :
    0 ≤ (nativeAcceptedOutput P next output start rounds history ρ o).re := by
  have hE := (adaptiveEffect_bounded P next (fun h => decide (output h = some o)) start rounds history).1
  simpa only [nativeAcceptedOutput, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    using physicalCrossTerm_self_nonneg _ ρ hE hρ (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)

/-- A positive incoming density produces a real output, before taking any
real-part projection used by the classical-string interpretation. -/
theorem nativeAcceptedOutput_positive_real {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) (o : O) :
    nativeAcceptedOutput P next output start rounds history ρ o =
      ((nativeAcceptedOutput P next output start rounds history ρ o).re : ℂ) := by
  let E := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history
  have hE : E.PosSemidef := (adaptiveEffect_bounded P next _ start rounds history).1
  change (E * ρ).trace = ((E * ρ).trace.re : ℂ)
  have hTrace : star ((E * ρ).trace) = (E * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.1.eq, hρ.1.eq, Matrix.trace_mul_comm]
  have hImag := congrArg Complex.im hTrace
  simp only [Complex.star_def, Complex.conj_im] at hImag
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    linarith only [hImag]

private theorem runFrom_fixed_prefix_splice (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (messages : ℕ → Str) (cutoff : ℕ)
    (hMessage : ∀ tr : Transcript, tr.length < cutoff →
      (V.next (V.view input seed tr)).take (V.msgBound input) = messages tr.length)
    (start frontRounds suffix : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hCut : start + frontRounds ≤ cutoff) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start (frontRounds + suffix) history ψ =
      ∑ path : Path P start frontRounds,
        runFrom (V.party input seed) P (some symbol) (start + frontRounds) suffix
          (history ++ pathTranscript P messages start frontRounds path) (pathState P messages start frontRounds path ψ) := by
  induction frontRounds generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (V.party input seed) P (some symbol) start suffix (history ++ []) ψ
    simp
  | succ frontRounds ih =>
    have hMsg : (V.next (V.view input seed history)).take (V.msgBound input) = messages start :=
      (hMessage history (by omega)).trans (congrArg messages hHistory)
    let cont (a : Str) (φ : QState P.n) :=
      runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix) (history ++ [(messages start, a)]) φ
    rw [Nat.succ_add]
    change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match P.steps[start]? with
      | none => runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix)
          (history ++ [((V.next (V.view input seed history)).take (V.msgBound input), [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix)
            (history ++ [((V.next (V.view input seed history)).take (V.msgBound input), List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW
              (padEnc ((V.next (V.view input seed history)).take (V.msgBound input))) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique, hMsg]
    trans (∑ a : Outcome P.steps[start]?, cont (reply P.steps[start]? a) (response P.steps[start]? (messages start) ψ a))
    · generalize h : P.steps[start]? = stepped
      cases stepped with
      | none => change cont [] ψ = ∑ _ : Unit, cont [] ψ; simp
      | some s => rfl
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start + 1) frontRounds,
      runFrom (V.party input seed) P (some symbol) (start + (frontRounds + 1)) suffix
        (history ++ ((messages start, reply P.steps[start]? a.1) :: pathTranscript P messages (start+1) frontRounds a.2))
        (pathState P messages (start + 1) frontRounds a.2 (response P.steps[start]? (messages start) ψ a.1))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hHist : (history ++ [(messages start, reply P.steps[start]? a)]).length = start + 1 := by simp [hHistory]
    have hBody := ih _ _ hHist (by omega) (response P.steps[start]? (messages start) ψ a)
    simpa only [cont, List.append_assoc, List.singleton_append, show start + 1 + frontRounds = start + (frontRounds + 1) by omega] using hBody

/-- The actual source prefix and the subsequent adaptive QPIP judgment
use the same raw transcript on each branch. The complex-linear backend
therefore applies directly to a signed representation of that prefix. -/
theorem verifierAcceptedSuffix_after_fixed_prefix (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (messages : ℕ → Str) (cutoff : ℕ)
    (hMessage : ∀ tr : Transcript, tr.length < cutoff →
      (V.next (V.view input seed tr)).take (V.msgBound input) = messages tr.length)
    (start frontRounds suffix : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hCut : start + frontRounds ≤ cutoff) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start (frontRounds + suffix) history ψ =
      (∑ path : Path P start frontRounds,
        let τ := history ++ pathTranscript P messages start frontRounds path
        let φ := pathState P messages start frontRounds path ψ
        verifierAcceptedSuffix V P input seed (start + frontRounds) suffix τ (Matrix.vecMulVec φ (star φ)) symbol).re := by
  rw [runFrom_fixed_prefix_splice V P input seed symbol messages cutoff hMessage start frontRounds suffix history hHistory hCut,
    Complex.re_sum]
  exact Finset.sum_congr rfl (fun path _ => (verifierAcceptedSuffix_dyad V P input seed symbol (start+frontRounds) suffix
    (history ++ pathTranscript P messages start frontRounds path) (pathState P messages start frontRounds path ψ)).symm)

/-- The literal benchmark distribution is the uniform hidden-tape average
of the accepted source-prefix dyads sent through the native QPIP suffix.
The operator sum is exact on every original output string. -/
theorem outDist_eq_nativeAcceptedSuffix (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (frontRounds : ℕ) (hRounds : frontRounds ≤ V.rounds (commonInput lam C))
    (messages : Str → ℕ → Str)
    (hMessage : ∀ seed : Qubits (V.coinLen (commonInput lam C)), ∀ tr : Transcript, tr.length < frontRounds →
      let x := commonInput lam C
      (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x) = messages (List.ofFn seed) tr.length)
    (symbol : Str) :
    let x := commonInput lam C
    let suffix := V.rounds x - frontRounds
    let w : ℝ := ((2 : ℝ) ^ V.coinLen x)⁻¹
    let Y : Str → ℂ := (w : ℂ) • ∑ seed : Qubits (V.coinLen x), ∑ path : Path P 0 frontRounds,
      let msg := messages (List.ofFn seed)
      let τ := pathTranscript P msg 0 frontRounds path
      let φ := pathState P msg 0 frontRounds path (zeroState P.n)
      verifierAcceptedSuffix V P x (List.ofFn seed) frontRounds suffix τ (Matrix.vecMulVec φ (star φ))
    outDist V P lam C (some symbol) = (Y symbol).re := by
  dsimp only
  let x := commonInput lam C
  let suffix := V.rounds x - frontRounds
  simp only [outDist, runParty, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_apply, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro seed _
  have hCount : V.rounds x = frontRounds + suffix := by
    change frontRounds ≤ V.rounds x at hRounds
    unfold suffix
    omega
  rw [show V.rounds (commonInput lam C) = frontRounds + suffix from hCount]
  have hSplice := verifierAcceptedSuffix_after_fixed_prefix V P x (List.ofFn seed) symbol (messages (List.ofFn seed))
    frontRounds (hMessage seed) 0 frontRounds suffix [] rfl (by simp) (zeroState P.n)
  simpa only [zero_add, List.nil_append, Complex.re_sum, Nat.add_sub_cancel_left] using hSplice

private theorem adaptiveEffect_output_sum {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    (∑ o, adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history) =
      adaptiveEffect P next (fun h => (output h).isSome) start rounds history := by
  induction rounds generalizing start history with
  | zero =>
    cases h : output history with
    | none => simp [adaptiveEffect, h]
    | some a =>
      simp only [adaptiveEffect, h, Option.isSome_some, if_true, Option.some.injEq, decide_eq_true_eq]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro o _ ho
        rw [if_neg ho.symm]
      · simp
  | succ rounds ih =>
    simp only [adaptiveEffect]
    cases h : P.steps[start]? with
    | none => exact ih _ _
    | some s =>
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [ih]

/-- Forgetting the accepted output symbol yields the effect of the actual
non-rejecting transcript event. -/
theorem nativeAcceptedOutput_sum {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (∑ o, nativeAcceptedOutput P next output start rounds history ρ o) =
      (adaptiveEffect P next (fun h => (output h).isSome) start rounds history * ρ).trace := by
  change (∑ o, (adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history * ρ).trace) = _
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, adaptiveEffect_output_sum P next output]

/-- The remaining adaptive verifier checks cannot increase the trace of
an already subnormalized retained state. -/
theorem nativeAcceptedOutput_total_le {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) :
    (∑ o, (nativeAcceptedOutput P next output start rounds history ρ o).re) ≤ ρ.trace.re := by
  rw [← Complex.re_sum, nativeAcceptedOutput_sum]
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let E := adaptiveEffect P next (fun h => (output h).isSome) start rounds history
  have hE := (adaptiveEffect_bounded P next (fun h => (output h).isSome) start rounds history).2
  have h := physicalCrossTerm_self_nonneg (1 - E) ρ hE hρ (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

/-- The same suffix reads a terminal symbol or any additional public or
private test on its transcript. The effect of a union of disjoint trace
classes is the sum of the separate effects. -/
theorem adaptiveEffect_partition {C : Type*} [Fintype C] [DecidableEq C]
    (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool) (kind : Transcript → C)
    (start rounds : ℕ) (history : Transcript) :
    adaptiveEffect P next accept start rounds history =
      ∑ c, adaptiveEffect P next (fun h => accept h && decide (kind h = c)) start rounds history := by
  induction rounds generalizing start history with
  | zero =>
    by_cases h : accept history = true
    · simp only [adaptiveEffect, h, Bool.true_and, decide_eq_true_eq, if_true]
      symm
      rw [Finset.sum_eq_single (kind history)]
      · rw [if_pos rfl]
      · intro c _ hc
        rw [if_neg hc.symm]
      · simp
    · have h' : accept history = false := Bool.eq_false_of_not_eq_true h
      simp [adaptiveEffect, h']
  | succ rounds ih =>
    simp only [adaptiveEffect]
    cases h : P.steps[start]? with
    | none => exact ih _ _
    | some s =>
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [← ih]

/-- Classify native accepted transcripts by their first preparation failure,
first authentication failure, or successful decoded continuation. Their
physical output weights add without changing the prefix state. -/
theorem nativeAcceptedOutput_partition {O C : Type*} [DecidableEq O] [Fintype C] [DecidableEq C]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → C)
    (start rounds : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeAcceptedOutput P next output start rounds history ρ =
      ∑ c, nativeAcceptedOutput P next (fun h => if kind h = c then output h else none) start rounds history ρ := by
  funext o
  let accept := fun h => decide (output h = some o)
  have hPred (c : C) : (fun h => decide ((if kind h = c then output h else none) = some o)) =
      fun h => accept h && decide (kind h = c) := by
    funext h
    by_cases hc : kind h = c <;> simp [hc, accept]
  change (adaptiveEffect P next accept start rounds history * ρ).trace = _
  rw [adaptiveEffect_partition P next accept kind, Matrix.sum_mul, Matrix.trace_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  change _ = (adaptiveEffect P next (fun h => decide ((if kind h = c then output h else none) = some o)) _ _ _ * ρ).trace
  rw [hPred]

/-- The literal real output of the accepted QPIP backend is centered by
its own acceptance mass. Prefix-dependent measured exceptional histories
are bounded using their own reference mass, with no renormalization of
accepted branches. -/
theorem nativeAcceptedOutput_positive_bound {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → Fin 3)
    (start rounds : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef)
    (J M distance : ℕ) (h μ q : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hGood : ∀ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 0 then output tr else none)
      start rounds history ρ o).re = q * target o)
    (hPrep : (∑ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 1 then output tr else none)
      start rounds history ρ o).re) ≤ (2 * J * Real.exp (-h / 16)) * μ)
    (hAuth : (∑ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 2 then output tr else none)
      start rounds history ρ o).re) ≤ (M * (2 / 3 : ℝ)^distance) * μ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOutput P next output start rounds history ρ)) ≤ 2 * nativeFactorizableError J M distance h * μ := by
  let a (i : Fin 3) (o : O) := (nativeAcceptedOutput P next (fun tr => if kind tr = i then output tr else none)
    start rounds history ρ o).re
  have hSum (o : O) : (nativeAcceptedOutput P next output start rounds history ρ o).re = a 0 o + a 1 o + a 2 o := by
    have hSpl := congrArg (fun mass : O → ℂ => (mass o).re)
      (nativeAcceptedOutput_partition P next output kind start rounds history ρ)
    simpa only [Finset.sum_apply, Fin.sum_univ_three, Complex.add_re, a] using hSpl
  have hReal : nativeAcceptedOutput P next output start rounds history ρ =
      fun o => ((nativeAcceptedOutput P next output start rounds history ρ o).re : ℂ) :=
    funext (nativeAcceptedOutput_positive_real P next output start rounds history ρ hρ)
  rw [hReal]
  simp only [hSum]
  exact factorizableNative_positive_bound J M distance h μ q target (a 0) (a 1) (a 2) hTarget hNorm hGood
    (fun o => nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o)
    (fun o => nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o) hPrep hAuth

end

end QSampVerif.NativeFixedTranscript
