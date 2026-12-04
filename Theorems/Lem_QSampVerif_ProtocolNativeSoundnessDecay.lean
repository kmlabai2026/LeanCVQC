import Theorems.Lem_QSampVerif_ProtocolPreparationDecay
import Theorems.Lem_QSampVerif_ProtocolFourDistillationBase
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance
import Theorems.Lem_QSampVerif_NativeQPIPFiniteReadout

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript

attribute [local irreducible] protocolScale

noncomputable section

/-- The padded compiled suffix has at most this many checked physical
bits, including distillation, authentication and terminal readout. -/
def protocolNativeCheckedBitCap (lam : ℕ) (C : TargetCircuit) : ℕ :=
  protocolThroughTargetRounds lam C * protocolFourReportSlots lam C

private theorem preparationJobs_le_code_length (jobs : List PreparationTreeKind) :
    jobs.length ≤ (preparationJobsCode jobs).length := by
  induction jobs with
  | nil => exact Nat.zero_le _
  | cons job jobs ih =>
    change jobs.length+1 ≤ (selfDelim job.code ++ preparationJobsCode jobs).length
    rw [List.length_append,selfDelim_length]
    omega

/-- Bound the actual grid size, actual preparation jobs, and a common
measurement cap by one exponential linear in the protocol scale. -/
theorem protocolNativeCounts_le_exp {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      1 ≤ K ∧ (K : ℝ) ≤ Real.exp (B*μ) ∧ (2*J+M : ℝ) ≤ Real.exp (B*μ) := by
  obtain ⟨p,hp⟩ := hV.2.2.2.2.2
  obtain ⟨jobs,hJobs,hCode⟩ := protocolPreparationJobs_polytime
  obtain ⟨q,hq⟩ := hJobs.output_length_polynomial
  let size : Polynomial ℕ := 2*(Polynomial.X+1)
  let budget := (2*q+p*p+p).comp size
  obtain ⟨B,hB,hBudget⟩ := polynomial_eval_le_exp_protocolScale budget
  refine ⟨B,hB,?_⟩
  intro lam C μ pub K J M
  let x := commonInput lam C
  have hInput : x.length = 2*(lam+C.encode.length+1) := by
    simp only [x,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hEval : budget.eval (lam+C.encode.length) = 2*q.eval x.length+p.eval x.length*p.eval x.length+p.eval x.length := by
    simp only [budget,Polynomial.eval_comp,size,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_one,← hInput]
  obtain ⟨hDefect,hGrid,hAttempts⟩ := protocol_preparation_counts hFront lam C
  have hPositive : 1 ≤ K := by
    change 1 ≤ pub.side*pub.side
    have hModes : pub.modes.length = pub.side*pub.side := (protocolPreparationPublicSetup_valid lam C).2.2.2.2
    have hMu : 1 ≤ μ := by unfold μ; delta protocolScale; omega
    change 8*μ ≤ pub.modes.length at hDefect
    omega
  have hRounds : V.rounds x ≤ p.eval x.length := by
    have h := hp x
    omega
  have hCap : V.msgBound x ≤ p.eval x.length := by
    have h := hp x
    omega
  have hCoreClock : V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C := hClock lam C
  have hK : K ≤ p.eval x.length := hGrid.trans (hAttempts.trans ((show front.rounds x ≤ V.rounds x by omega).trans hRounds))
  have hJ : J ≤ q.eval x.length := by
    have h := hq x
    rw [hCode lam C] at h
    exact (preparationJobs_le_code_length _).trans h
  have hM : M ≤ p.eval x.length*p.eval x.length := by
    apply Nat.mul_le_mul
    · exact (show protocolThroughTargetRounds lam C ≤ V.rounds x by omega).trans hRounds
    · exact (hFit lam C).2.2.trans hCap
  have hK' : K ≤ budget.eval (lam+C.encode.length) := by rw [hEval]; omega
  have hJM : 2*J+M ≤ budget.eval (lam+C.encode.length) := by rw [hEval]; omega
  refine ⟨hPositive,?_,?_⟩
  · exact (by exact_mod_cast hK' : (K : ℝ) ≤ ((budget.eval (lam+C.encode.length) : ℕ) : ℝ)).trans
      (hBudget lam C.encode.length)
  · exact (by exact_mod_cast hJM : (2*J+M : ℝ) ≤ ((budget.eval (lam+C.encode.length) : ℕ) : ℝ)).trans
      (hBudget lam C.encode.length)

/-- The original counts, cutoff and code distance make the weighted native
error at most `4 exp(-μ)` above a fixed security threshold. -/
theorem protocolNativeWeightedError_eventually_le {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) ≤ 4*Real.exp (-(μ : ℝ)) := by
  obtain ⟨B,hB,hCounts⟩ := protocolNativeCounts_le_exp hFront hV hFit hClock
  obtain ⟨threshold,hThreshold⟩ := exists_nat_ge (16*(2570+9*B))
  refine ⟨threshold,?_⟩
  intro lam C hLam μ pub K J M d t
  obtain ⟨hK,hKExp,hCountExp⟩ := hCounts lam C
  have hMu : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hLamMu : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hDistance : μ^3 ≤ 3^Nat.clog 3 (μ^3) := Nat.le_pow_clog (by decide) _
  have hExp := factorizableNative_weighted_parameter_bound μ K (μ^3) (3^Nat.clog 3 (μ^3)) J M B
    hMu hK hB hKExp hCountExp le_rfl hDistance
  refine hExp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hR : (1 : ℝ) ≤ μ := by exact_mod_cast hMu
  have hMuThreshold : (threshold : ℝ) ≤ μ := by exact_mod_cast hLam.trans hLamMu
  have hGap : 0 ≤ (μ : ℝ)/16-(2570+9*B) := by linarith
  nlinarith only [mul_nonneg (sq_nonneg (μ : ℝ)) hGap,
    mul_nonneg (show (0 : ℝ) ≤ μ by positivity) (sub_nonneg.mpr hR)]

/-- The signed output comparison for the original verifier, including the
acceptance test and its centered native error on the compiled alphabet. -/
def ProtocolNativeSignedOutputBound (V : ClassicalVerifier) (A : ℝ) : Prop :=
  ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
  ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
  ∀ D : QDistinguisher, D.size ≤ q.eval (lam+C.encode.length) →
  let μ := protocolScale lam C.encode.length
  let p := protocolPreparationPublicSetup lam C
  let K := p.side*p.side
  let J := (protocolPreparationJobs lam C).length
  let M := protocolNativeCheckedBitCap lam C
  let d := 8*μ
  let t := 256*d
  let compiled := compiledTargetCircuit lam C
  let actual := outDist V P lam C
  let εsrc := A*Real.exp (-(μ : ℝ))
  ∃ Y : Qubits compiled.outW.length → ℂ,
    let value := finiteNativeOutput (nativeOutputBits compiled.outW.length) (fun o => (Y o).re)
    |acceptedExpectation D (fun s => actual (some s)-value s)| ≤ εsrc ∧
    |acceptedExpectation acceptedFlagDistinguisher (fun s => actual (some s)-value s)| ≤ εsrc ∧
    acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)

/-- A single stopped signed output comparison controls both the weighted
test and the verifier's acceptance mass. Its native centered error uses
the actual grid, chronological rounds and compiled terminal alphabet. -/
theorem protocolNativeSoundness_of_signedOutput {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (A : ℝ)
    (hSigned : ProtocolNativeSignedOutputBound V A) :
    ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam+C.encode.length) →
      let actual := outDist V P lam C
      advantage D actual (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (actual none)) ≤
        (2*A+4)*Real.exp (-(protocolScale lam C.encode.length : ℝ)) := by
  obtain ⟨nativeThreshold,hNative⟩ := protocolNativeWeightedError_eventually_le hFront hV hFit hClock
  intro q
  obtain ⟨sourceThreshold,hSource⟩ := hSigned q
  refine ⟨max sourceThreshold nativeThreshold,?_⟩
  intro lam C hLam hC P hP D hD actual
  obtain ⟨Y,hDirect,hFlag,hL1⟩ := hSource lam C ((le_max_left _ _).trans hLam) hC P hP D hD
  let μ := protocolScale lam C.encode.length
  let compiled := compiledTargetCircuit lam C
  have hDecay := hNative lam C ((le_max_right _ _).trans hLam)
  have hAdv := advantage_le_of_finite_native_output (nativeOutputBits compiled.outW.length) D actual
    (outDist_hasSum V P lam C) compiled.outputDist compiled.outputDist_nonneg compiled.sum_outputDist Y
    (A*Real.exp (-(μ : ℝ))) (4*Real.exp (-(μ : ℝ))) hDirect hFlag (hL1.trans hDecay)
  rw [compiledTarget_finiteNativeOutput lam C] at hAdv
  exact hAdv.trans (by ring_nf; exact le_rfl)

end

end QSampVerif.HNTest.NativeMeasurement
