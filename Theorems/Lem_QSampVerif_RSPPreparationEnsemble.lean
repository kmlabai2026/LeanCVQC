import Theorems.Lem_QSampVerif_IndependentEnsembleHybrid
import Theorems.Lem_QSampVerif_HNSourceBankPreparationTest
import Theorems.Lem_QSampVerif_RSPHonestTagCompleteness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem trace_rank_one_rows {I X : Type*} [Fintype I] [Fintype X] (φ : I → X → ℂ)
    (M : Matrix X X ℂ) :
    Matrix.trace (M * (Matrix.of fun u v => ∑ i, φ i u * star (φ i v))) = ∑ i, quad M (φ i) := by
  have hExpand (i : I) : quad M (φ i) = ∑ u : X, ∑ v : X, star (φ i u) * M u v * φ i v := by
    simp only [quad, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, hExpand]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem trace_reference_rows {n : ℕ} (ref : Fin 11 ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits 9) (Qubits 9) ℂ) :
    referenceScore (referenceMarginal ref (Matrix.vecMulVec ψ (star ψ))) (liftBankMatrix M) =
      (∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
        quad M (fun x => ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (x, i.1), i.2)))).re := by
  rw [referenceScore_traceSourceAux]
  unfold referenceScore
  apply congrArg Complex.re
  have hD : traceSourceAux (referenceMarginal ref (Matrix.vecMulVec ψ (star ψ))) =
      Matrix.of (fun u v => ∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
        ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, i.1), i.2)) *
        star (ψ ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (v, i.1), i.2)))) := by
    ext u v
    simp only [traceSourceAux, referenceMarginal, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    rfl
  rw [hD, trace_rank_one_rows]

private def coinWeight (g e : ℕ) : ℝ := ((2 : ℝ) ^ g)⁻¹ * ((2 : ℝ) ^ e)⁻¹

private def coinAmplitude (g e : ℕ) : ℂ := (Real.sqrt (coinWeight g e) : ℂ)

private theorem coinAmplitude_sq (g e : ℕ) :
    star (coinAmplitude g e) * coinAmplitude g e = (coinWeight g e : ℂ) := by
  have hp : 0 ≤ coinWeight g e := mul_nonneg (by positivity) (by positivity)
  unfold coinAmplitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp]

/-- The preparation ensemble takes the exact first response, decodes its
ciphertext, and retains all nine source coordinates. Traced-out qubits are
represented by their basis slices. -/
abbrev PreparationBranchAtLength {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (plaintextLength : ℕ) : Type :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ plaintextLength) ×
    Qubits first.outW.length × (Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool))

abbrev PreparationBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (x : Str) : Type := PreparationBranchAtLength S κ L first ref x.length

def sourcePreparationEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : Ensemble (Qubits 9) Str (PreparationBranch S κ L first ref x) :=
  let sk (b : PreparationBranch S κ L first ref x) := (S.gen κ L (List.ofFn b.1)).1
  let packet (b : PreparationBranch S κ L first ref x) :=
    tup [(S.gen κ L (List.ofFn b.1)).2, S.enc κ (sk b) x (List.ofFn b.2.1)]
  let state (b : PreparationBranch S κ L first ref x) :=
    project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc (packet b)) (zeroState n)))
  ⟨fun b => decodeFirstReply S (sk b) code (packet b) (List.ofFn b.2.2.1), fun b =>
    coinAmplitude (S.genCoins κ L) (S.encCoins κ x.length) •
      (fun y => state b ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (y, b.2.2.2.1), b.2.2.2.2)))⟩

/-- Every bounded test of the first preparation has exactly its physical
expectation on the finite classical-quantum ensemble. -/
theorem sourcePreparationEnsemble_evaluate {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    (sourcePreparationEnsemble S κ L first ref code x).evaluate test =
      firstPreparationEffectTest S κ L first ref code x (fun lab => liftBankMatrix (test lab)) := by
  let g := S.genCoins κ L
  let e := S.encCoins κ x.length
  let decode (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    let key := S.gen κ L (List.ofFn a)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b)]
    decodeFirstReply S key.1 code packet (List.ofFn c)
  let state (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    let key := S.gen κ L (List.ofFn a)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b)]
    project first.outW c (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
  let E := wireSubsetBasisEquiv ref
  let branch (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :=
    ∑ i : Qubits 2 × ({j : Fin n // j ∉ Set.range ref} → Bool),
      quad (test (decode a b c)) (fun y => state a b c (E.symm (sourceAuxSplit.symm (y, i.1), i.2)))
  have hTrace (a : Qubits g) (b : Qubits e) (c : Qubits first.outW.length) :
      referenceScore (referenceMarginal ref (Matrix.vecMulVec (state a b c) (star (state a b c))))
        (liftBankMatrix (test (decode a b c))) = (branch a b c).re :=
    trace_reference_rows ref (state a b c) (test (decode a b c))
  have hLeft : (sourcePreparationEnsemble S κ L first ref code x).evaluate test =
      ((coinWeight g e : ℂ) * ∑ a : Qubits g, ∑ b : Qubits e, ∑ c : Qubits first.outW.length,
        branch a b c).re := by
    unfold Ensemble.evaluate sourcePreparationEnsemble
    apply congrArg Complex.re
    simp_rw [Fintype.sum_prod_type, quad_smul, coinAmplitude_sq, Finset.mul_sum]
    simp only [branch, Finset.mul_sum, Fintype.sum_prod_type, decode, state, E, g, e]
  rw [hLeft]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, coinWeight]
  change _ = ((2 : ℝ) ^ g)⁻¹ * ∑ a : Qubits g, ((2 : ℝ) ^ e)⁻¹ * ∑ b : Qubits e,
    ∑ c : Qubits first.outW.length,
      referenceScore (referenceMarginal ref (Matrix.vecMulVec (state a b c) (star (state a b c))))
        (liftBankMatrix (test (decode a b c)))
  simp_rw [hTrace, Finset.mul_sum, mul_assoc]

/-- Uniform labeled samples from the ideal nine-qubit source. -/
def idealPreparationEnsemble (w : Fin 9 → Axis) : Ensemble (Qubits 9) Str (Qubits 9) :=
  ⟨List.ofFn, fun a => coinAmplitude 9 0 • sourceBankAmplitude w a⟩

theorem idealPreparationEnsemble_vec (w : Fin 9 → Axis) (a : Qubits 9) :
    (idealPreparationEnsemble w).vec a = (Real.sqrt (((2 : ℝ) ^ 9)⁻¹) : ℂ) • sourceBankAmplitude w a := by
  simp [idealPreparationEnsemble, coinAmplitude, coinWeight]

theorem idealPreparationEnsemble_evaluate (w : Fin 9 → Axis) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    (idealPreparationEnsemble w).evaluate test = idealSourceBankExpectation w test := by
  unfold Ensemble.evaluate idealPreparationEnsemble
  simp only [quad_smul, coinAmplitude_sq, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hProb : (coinWeight 9 0 : ℂ) = (2 : ℂ)⁻¹ ^ 9 := by norm_num [coinWeight]
  rw [hProb, ← sourceBankAmplitude_density, referenceScore]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

theorem idealPreparationEnsemble_mass (w : Fin 9 → Axis) : (idealPreparationEnsemble w).mass = 1 := by
  rw [← (idealPreparationEnsemble w).mass_real]
  apply Complex.ofReal_injective.eq_iff.mpr
  rw [← (idealPreparationEnsemble w).evaluate_one, idealPreparationEnsemble_evaluate]
  unfold idealSourceBankExpectation
  simp only [referenceScore, Matrix.one_mul, Matrix.trace_smul, sourceBankState_trace, smul_eq_mul, mul_one]
  norm_num [Qubits, Fintype.card_fun]

private theorem referenceScore_one {n : ℕ} (ref : Fin 11 ↪ Fin n) (φ : QState n) :
    referenceScore (referenceMarginal ref (Matrix.vecMulVec φ (star φ))) 1 = bornWeight φ := by
  let e := wireSubsetBasisEquiv ref
  simp only [referenceScore, Matrix.one_mul, Matrix.trace, Matrix.diag, referenceMarginal, Matrix.of_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
  have hNorm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  simp only [hNorm]
  unfold bornWeight
  exact (Fintype.sum_prod_type (fun p => ‖φ (e.symm p)‖ ^ 2)).symm.trans
    (e.symm.sum_comp (fun x : Qubits n => ‖φ x‖ ^ 2))

private theorem preparation_effect_one {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : firstPreparationEffectTest S κ L first ref code x (fun _ => 1) = 1 := by
  let g := S.genCoins κ L
  let e := S.encCoins κ x.length
  let input (a : Qubits g) (b : Qubits e) :=
    let key := S.gen κ L (List.ofFn a)
    tup [key.2, S.enc κ key.1 x (List.ofFn b)]
  let ψ (a : Qubits g) (b : Qubits e) := runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))
  change ((2 : ℝ) ^ g)⁻¹ * ∑ a : Qubits g, ((2 : ℝ) ^ e)⁻¹ * ∑ b : Qubits e,
    ∑ c : Qubits first.outW.length, referenceScore
      (referenceMarginal ref (Matrix.vecMulVec (project first.outW c (ψ a b)) (star (project first.outW c (ψ a b))))) 1 = 1
  have hSum (a : Qubits g) (b : Qubits e) :
      (∑ c : Qubits first.outW.length, bornWeight (project first.outW c (ψ a b))) = 1 := by
    rw [bornWeight_sum_project]
    change bornWeight (runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))) = 1
    have hPreserve : bornWeight (runLayered first.circ (loadX first.inW (padEnc (input a b)) (zeroState n))) =
        bornWeight (loadX first.inW (padEnc (input a b)) (zeroState n)) := runLayered_preserves_born_weight ..
    rw [hPreserve, bornWeight_loadX, bornWeight_zeroState]
  have hNorm (k : ℕ) : ((2 : ℝ) ^ k)⁻¹ * ∑ _ : Qubits k, (1 : ℝ) = 1 := by simp [Fintype.card_fin]
  simp only [referenceScore_one, hSum, hNorm]

private def identityNine : Matrix (Qubits 9) (Qubits 9) ℂ :=
  (@Matrix.one (Qubits 9) ℂ (Classical.decEq _) _ _).one

private theorem identityNine_eq : identityNine = 1 := by
  have hChoose : Classical.decEq (Qubits 9) = (inferInstance : DecidableEq (Qubits 9)) := Subsingleton.elim _ _
  exact congrArg (fun d => (@Matrix.one (Qubits 9) ℂ d _ _).one) hChoose

theorem sourcePreparationEnsemble_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (code x : Str) : (sourcePreparationEnsemble S κ L first ref code x).mass = 1 := by
  let e := sourcePreparationEnsemble S κ L first ref code x
  have hOne : liftBankMatrix (1 : Matrix (Qubits 9) (Qubits 9) ℂ) = 1 := by
    rw [liftBankMatrix, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hEval : e.evaluate (fun _ => identityNine) = 1 := by
    change (sourcePreparationEnsemble S κ L first ref code x).evaluate (fun _ => identityNine) = 1
    rw [sourcePreparationEnsemble_evaluate]
    simp only [identityNine_eq, hOne, preparation_effect_one]
  have hValue : e.evaluate (fun _ => identityNine) = e.mass.re := e.evaluate_one
  change e.mass = 1
  calc
    e.mass = (e.mass.re : ℂ) := e.mass_real.symm
    _ = (e.evaluate (fun _ => identityNine) : ℂ) := congrArg Complex.ofReal hValue.symm
    _ = 1 := by rw [hEval, Complex.ofReal_one]

/-- The physical source is within the QFHE source-preparation error for every
bounded test of the kept label and state. -/
theorem sourcePreparationEnsemble_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (w : Fin 9 → Axis) (test : Str → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hTest : ∀ a, IndependentEnsembleHybrid.IsEffect (test a)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := sourcePreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) sourceCircuit.code ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9))
    (idealPreparationEnsemble w).evaluate test - ε ≤ real.evaluate test ∧
      real.evaluate test ≤ (idealPreparationEnsemble w).evaluate test + 2 * ε := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let first := attachedFirst A d questionCap
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  let x := (preparationQuestion 9 w).fixedCode (Question.frameWidth 9)
  let real := sourcePreparationEnsemble S κ L first ref sourceCircuit.code x
  change (idealPreparationEnsemble w).evaluate test - ε ≤ real.evaluate test ∧
    real.evaluate test ≤ (idealPreparationEnsemble w).evaluate test + 2 * ε
  rw [show real.evaluate test = _ from sourcePreparationEnsemble_evaluate S κ L first ref sourceCircuit.code x test,
    idealPreparationEnsemble_evaluate]
  refine sourcePhysicalBankTest_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε hCorrect
    hDepth hSize w test (fun lab => ⟨(hTest lab).1, ?_⟩)
  have hPos : (identityNine - test lab).PosSemidef := (hTest lab).2
  rw [identityNine_eq] at hPos
  exact hPos

def prepCode (w : Fin 9 → Axis) : Str :=
  (preparationQuestion 9 w).fixedCode (Question.frameWidth 9)

theorem prepCode_length (w : Fin 9 → Axis) : (prepCode w).length = Question.frameWidth 9 :=
  (preparationQuestion 9 w).fixedCode_length _ ((preparationQuestion 9 w).code_fits_of_jointSize (by
    change 0 ≤ 3; decide))

/-- Use common branch coordinates for every requested axis pattern. -/
def framedPreparationEnsemble {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (ref : Fin 11 ↪ Fin n) (w : Fin 9 → Axis) :
    Ensemble (Qubits 9) Str (PreparationBranchAtLength S κ L first ref (Question.frameWidth 9)) :=
  (sourcePreparationEnsemble S κ L first ref sourceCircuit.code (prepCode w)).reindex
    (Equiv.cast (congrArg (PreparationBranchAtLength S κ L first ref) (prepCode_length w).symm))

/-- The exact native first response, labeled by its contextual decryption
and restricted to one environment basis slice. -/
def sourcePreparationBranchData {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str)
    (b : PreparationBranchAtLength S κ L first ref width) : Str × QState 9 :=
  let key := S.gen κ L (List.ofFn b.1)
  let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
  let state := project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
  (decodeFirstReply S key.1 sourceCircuit.code packet (List.ofFn b.2.2.1),
    coinAmplitude (S.genCoins κ L) (S.encCoins κ width) •
      (fun u => state ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, b.2.2.2.1), b.2.2.2.2))))

/-- Reindexing the question width preserves the literal packet and branch data. -/
theorem sourcePreparationEnsemble_reindex_data {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str) (h : x.length = width)
    (b : PreparationBranchAtLength S κ L first ref width) :
    let E := (sourcePreparationEnsemble S κ L first ref sourceCircuit.code x).reindex
      (Equiv.cast (congrArg (PreparationBranchAtLength S κ L first ref) h.symm))
    (E.label b, E.vec b) = sourcePreparationBranchData S κ L first ref x b := by
  subst width
  rfl

theorem sourcePreparationBranchData_amp {n width : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (ref : Fin 11 ↪ Fin n) (x : Str)
    (b : PreparationBranchAtLength S κ L first ref width) :
    let key := S.gen κ L (List.ofFn b.1)
    let packet := tup [key.2, S.enc κ key.1 x (List.ofFn b.2.1)]
    let state := project first.outW b.2.2.1 (runLayered first.circ (loadX first.inW (padEnc packet) (zeroState n)))
    (sourcePreparationBranchData S κ L first ref x b).2 =
      (Real.sqrt (((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹) : ℂ) •
        (fun u => state ((wireSubsetBasisEquiv ref).symm (sourceAuxSplit.symm (u, b.2.2.2.1), b.2.2.2.2))) := rfl

/-- Under any bounded collective test of the decoded preparation labels and
retained qubits, the physical preparations lose at most one QFHE error each. -/
theorem sourcePreparationSequence_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (N : ℕ) (axes : Fin N → Fin 9 → Axis) (test : Power Str N → Matrix (Power (Qubits 9) N) (Power (Qubits 9) N) ℂ)
    (hTest : ∀ a, IndependentEnsembleHybrid.IsEffect (test a)) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := Ensemble.sequence N (fun i => framedPreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) (axes i))
    let ideal := Ensemble.sequence N (fun i => idealPreparationEnsemble (axes i))
    ideal.evaluate test - N * ε ≤ real.evaluate test := by
  let A := M.toTM2ComputableAux
  let d := (sourcePublic packetSize data gates reports hFit).bounds M
  let first := attachedFirst A d questionCap
  let ref : Fin 11 ↪ Fin (scheduleWidth A d questionCap) := attachedReference A d questionCap
  change (Ensemble.sequence N (fun i => idealPreparationEnsemble (axes i))).evaluate test - N * ε ≤
    (Ensemble.sequence N (fun i => framedPreparationEnsemble S κ L first ref (axes i))).evaluate test
  have hErr : (∑ _ : Fin N, ε) = N * ε := by simp [nsmul_eq_mul]
  rw [← hErr]
  apply sequence_replace_lower N _ _ (fun _ => ε) (fun i => idealPreparationEnsemble_mass (axes i))
  · intro i
    unfold framedPreparationEnsemble
    rw [Ensemble.reindex_mass, sourcePreparationEnsemble_mass]
  · intro i F hF
    have h := sourcePreparationEnsemble_correct M κ L packetSize data gates reports hFit hPackets hCompiler σ ε
      hCorrect hDepth hSize (axes i) F hF
    unfold framedPreparationEnsemble
    rw [Ensemble.reindex_evaluate]
    exact h.1
  · exact hTest

end

end QSampVerif.HNTest.NativeMeasurement
