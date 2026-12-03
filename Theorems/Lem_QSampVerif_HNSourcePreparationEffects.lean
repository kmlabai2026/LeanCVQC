import Theorems.Lem_QSampVerif_HNSourcePreparationMarginal
import Theorems.Lem_QSampVerif_HNSourceCompiledCompleteness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeProgramEncoding
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The probability of a reference effect on an unnormalized density. -/
def referenceScore {k : ℕ} (D M : Matrix (Qubits k) (Qubits k) ℂ) : ℝ :=
  (Matrix.trace (M * D)).re

private theorem trace_slices {I R : Type*} [Fintype I] [Fintype R] (φ : I × R → ℂ)
    (M : Matrix R R ℂ) :
    Matrix.trace (M * (Matrix.of fun u v => ∑ s : I, φ (s, u) * star (φ (s, v)))) =
      ∑ s : I, ∑ u : R, ∑ v : R, star (φ (s, u)) * M u v * φ (s, v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem referenceScore_evalMarginal {n k : ℕ} (ψ : JVec n k) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    referenceScore (evalReferenceMarginal ψ) M = expR ψ M := by
  exact congrArg Complex.re (trace_slices ψ M)

private theorem referenceScore_quadratic {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let e := wireSubsetBasisEquiv w
    referenceScore (referenceMarginal w (Matrix.vecMulVec ψ (star ψ))) M =
      ∑ s, (star (fun u => ψ (e.symm (u, s))) ⬝ᵥ (M *ᵥ fun u => ψ (e.symm (u, s)))).re := by
  let e := wireSubsetBasisEquiv w
  let φ (p : ({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k) := ψ (e.symm (p.2, p.1))
  unfold referenceScore referenceMarginal
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  change (Matrix.trace (M * (Matrix.of fun u v => ∑ s, φ (s, u) * star (φ (s, v))))).re = _
  rw [trace_slices φ M]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc, Complex.re_sum]
  rfl

private theorem referenceScore_mass {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n) :
    referenceScore (referenceMarginal w (Matrix.vecMulVec ψ (star ψ))) 1 = bornWeight ψ := by
  let e := wireSubsetBasisEquiv w
  rw [referenceScore_quadratic]
  simp_rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  have hTerm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  simp only [hTerm]
  unfold bornWeight
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p => ‖ψ (e.symm p)‖ ^ 2)).symm.trans
    (e.symm.sum_comp (fun x => ‖ψ x‖ ^ 2))

theorem referenceScore_bounds {n k : ℕ} (w : Fin k ↪ Fin n) (ψ : QState n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (hM : M.PosSemidef ∧ (1 - M).PosSemidef) :
    let D := referenceMarginal w (Matrix.vecMulVec ψ (star ψ))
    0 ≤ referenceScore D M ∧ referenceScore D M ≤ bornWeight ψ := by
  let D := referenceMarginal w (Matrix.vecMulVec ψ (star ψ))
  have hNonnegative (P : Matrix (Qubits k) (Qubits k) ℂ) (hP : P.PosSemidef) : 0 ≤ referenceScore D P := by
    rw [show referenceScore D P = _ from referenceScore_quadratic w ψ P]
    exact Finset.sum_nonneg fun _ _ => Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg _) |>.1
  refine ⟨hNonnegative M hM.1, ?_⟩
  have hb := hNonnegative (1 - M) hM.2
  have he : referenceScore D (1 - M) = referenceScore D 1 - referenceScore D M := by
    simp only [referenceScore, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [he, show referenceScore D 1 = bornWeight ψ from referenceScore_mass w ψ] at hb
  exact sub_nonneg.mp hb

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Execute only the first exchange and evaluate a bounded test on the
decoded label and retained reference register. -/
def sourcePreparationPacketTest (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (decode : Str → Str) (M : Str → Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ) : ℝ :=
  ∑ a : Qubits (attachedFirst A d capacity).outW.length,
    let ψ := afterFirstReport A d capacity packet a
    referenceScore (referenceMarginal (attachedReference A d capacity) (Matrix.vecMulVec ψ (star ψ)))
      (M (decode (List.ofFn a)))

theorem sourcePreparationPacketTest_bounds (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (decode : Str → Str) (M : Str → Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ)
    (hM : ∀ y, (M y).PosSemidef ∧ (1 - M y).PosSemidef) :
    0 ≤ sourcePreparationPacketTest A d capacity packet decode M ∧
      sourcePreparationPacketTest A d capacity packet decode M ≤ 1 := by
  let P := attachedFirst A d capacity
  let v := runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (scheduleWidth A d capacity)))
  unfold sourcePreparationPacketTest
  constructor
  · exact Finset.sum_nonneg fun a _ => (referenceScore_bounds _ _ _ (hM _)).1
  · calc
      _ ≤ ∑ a : Qubits P.outW.length, bornWeight (project P.outW a v) :=
        Finset.sum_le_sum fun a _ => (referenceScore_bounds _ _ _ (hM _)).2
      _ = _ := by
        rw [bornWeight_sum_project, show bornWeight v = _ from runLayered_preserves_born_weight ..]
        change bornWeight (loadX P.inW (padEnc packet) (zeroState (scheduleWidth A d capacity))) = 1
        rw [bornWeight_loadX, bornWeight_zeroState]


/-- On every sufficiently wide Eval result, the bounded test on the actual
retained physical reference computes the original CQ correctness test. -/
theorem sourcePreparationPacket_eq {f : Str → Str} (compiler : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (compiler.tm.Γ k)]
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (sk ek ct : Str) (M : Str → Matrix (Qubits 11) (Qubits 11) ℂ)
    (hPacket : (tup [ek, ct]).length ≤ packetSize)
    (hData : (S.eval ek sourceCircuit.code ct).N ≤ data)
    (hAux : 11 ≤ (S.eval ek sourceCircuit.code ct).N)
    (hGates : (S.eval ek sourceCircuit.code ct).circ.flatten.length ≤ gates)
    (hReports : (S.eval ek sourceCircuit.code ct).outW.length ≤ reports)
    (hRaw : f (compilerInput data gates reports sourceCircuit ek ct) =
      rawEvalProgram data gates reports (S.eval ek sourceCircuit.code ct) hData) :
    let A := compiler.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds compiler
    let packet := tup [ek, ct]
    sourcePreparationPacketTest A d questionCap packet (decodeFirstReply S sk sourceCircuit.code packet) M =
      evalTest S (S.eval ek sourceCircuit.code ct) 11 (sourceEPR 11) sk M := by
  let A := compiler.toTM2ComputableAux
  let D := sourcePublic packetSize data gates reports hFit
  let d := D.bounds compiler
  let packet := tup [ek, ct]
  let E := S.eval ek sourceCircuit.code ct
  let φ := liftRun E.circ (initEval E 11 (sourceEPR 11))
  let decode (a : Str) := S.dec sk (a.take E.outW.length)
  have hRuntime := D.compiler_fits compiler packet hPacket
  have hCompiled : f (d.headerCode ++ packet) = rawEvalProgram data gates reports E hData := hRaw
  obtain ⟨base, hFirst⟩ := firstStep_eval_factor compiler d packet hPacket hRuntime.1 hRuntime.2
    E hData hAux hGates hCompiled
  let term (a : Qubits (attachedFirst A d questionCap).outW.length) :=
    let ψ := afterFirstReport A d questionCap packet a
    referenceScore (referenceMarginal (attachedReference A d questionCap) (Matrix.vecMulVec ψ (star ψ)))
      (M (decodeFirstReply S sk sourceCircuit.code packet (List.ofFn a)))
  let test (a : Qubits reports) := expR (paddedProject E hReports a φ) (M (decode (List.ofFn a)))
  have hTerm (a : Qubits (attachedFirst A d questionCap).outW.length) :
      term a = test (firstReportEquiv A d questionCap a) := by
    have hCipher : decodeFirstReply S sk sourceCircuit.code packet (List.ofFn a) =
        decode (List.ofFn (firstReportEquiv A d questionCap a)) := by
      rw [show packet = tup [ek, ct] from rfl, decodeFirstReply_tup, firstReportEquiv_list]
      rfl
    unfold term test
    rw [hCipher]
    let H : Matrix (Qubits d.source.k) (Qubits d.source.k) ℂ :=
      M (decode (List.ofFn (firstReportEquiv A d questionCap a)))
    have hm := afterFirstReport_referenceMarginal A d questionCap packet E hData hReports base φ hFirst a
    exact (congrArg (fun D => referenceScore D H) hm).trans (referenceScore_evalMarginal _ H)
  change ∑ a, term a = _
  simp_rw [hTerm]
  rw [(firstReportEquiv A d questionCap).sum_comp test]
  exact padded_evalTest S E hReports (sourceEPR 11) sk M

end

end QSampVerif.HNTest.NativeMeasurement
