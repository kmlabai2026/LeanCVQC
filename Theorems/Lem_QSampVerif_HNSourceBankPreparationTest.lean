import Theorems.Lem_QSampVerif_HNSourcePreparationCorrectness
import Theorems.Lem_QSampVerif_HNPreparedSourceDensity

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem liftBankMatrix_complement (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    liftBankMatrix (1 - P) = 1 - liftBankMatrix P := by
  ext x y
  unfold liftBankMatrix
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h : sourceAuxSplit x = sourceAuxSplit y ↔ x = y := sourceAuxSplit.injective.eq_iff
  by_cases hr : (sourceAuxSplit x).1 = (sourceAuxSplit y).1 <;>
    by_cases hs : (sourceAuxSplit x).2 = (sourceAuxSplit y).2
  · have he : x = y := h.mp (Prod.ext hr hs)
    simp [he]
  · have he : x ≠ y := fun he => hs (congrArg (fun z => (sourceAuxSplit z).2) he)
    simp [hr, hs, he]
  · have he : x ≠ y := fun he => hr (congrArg (fun z => (sourceAuxSplit z).1) he)
    simp [hr, hs, he]
  · have he : x ≠ y := fun he => hr (congrArg (fun z => (sourceAuxSplit z).1) he)
    simp [hr, hs, he]

theorem liftBankMatrix_effect (P : Matrix (Qubits 9) (Qubits 9) ℂ)
    (h : P.PosSemidef ∧ (1 - P).PosSemidef) :
    (liftBankMatrix P).PosSemidef ∧ (1 - liftBankMatrix P).PosSemidef := by
  have hOne : (1 : Matrix (Qubits 2) (Qubits 2) ℂ).PosSemidef := Matrix.PosSemidef.one
  rw [← liftBankMatrix_complement]
  exact ⟨(h.1.kronecker hOne).submatrix _, (h.2.kronecker hOne).submatrix _⟩

/-- A test on the nine source wires is the lifted effect with identity on the
two unused reference halves. -/
theorem referenceScore_traceSourceAux (D : Matrix (Qubits 11) (Qubits 11) ℂ)
    (P : Matrix (Qubits 9) (Qubits 9) ℂ) :
    referenceScore D (liftBankMatrix P) = referenceScore (traceSourceAux D) P := by
  let e := sourceAuxSplit
  let f (u v : Qubits 11) := liftBankMatrix P u v * D v u
  unfold referenceScore
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  change (∑ u, ∑ v, f u v) = ∑ u : Qubits 9, ∑ v : Qubits 9, P u v * traceSourceAux D v u
  rw [← e.symm.sum_comp (fun u => ∑ v, f u v), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have hReindex (a : Qubits 2) : (∑ v : Qubits 11, f (e.symm (u, a)) v) =
      ∑ v : Qubits 9 × Qubits 2, f (e.symm (u, a)) (e.symm v) :=
    (e.symm.sum_comp (fun v => f (e.symm (u, a)) v)).symm
  simp_rw [hReindex]
  simp only [Fintype.sum_prod_type]
  have hEntry (a b : Qubits 2) (v : Qubits 9) :
      f (e.symm (u, a)) (e.symm (v, b)) =
        if a = b then P u v * D (e.symm (v, b)) (e.symm (u, a)) else 0 := by
    have hAux (p : Qubits 9 × Qubits 2) : sourceAuxSplit (e.symm p) = p := e.apply_symm_apply p
    simp only [f, liftBankMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hAux, Matrix.one_apply]
    split <;> simp
  simp_rw [hEntry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hSingle (a : Qubits 2) :
      (∑ b : Qubits 2, if a = b then P u v * D (e.symm (v, b)) (e.symm (u, a)) else 0) =
        P u v * D (e.symm (v, a)) (e.symm (u, a)) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · simp
  simp only [hSingle, traceSourceAux, Matrix.of_apply, Finset.mul_sum]
  rfl

private theorem aliceIdealReport (cap frame : ℕ) (hf : frame ≤ questionWires cap)
    (q : Question 9) (a : Qubits (aliceCircuit cap frame hf).outW.length) :
    let C := aliceCircuit cap frame hf
    let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR C.k))
    evalReferenceMarginal (jproject C.outW a φ) = aliceReportDensity cap frame hf q (List.ofFn a) := by
  let C := aliceCircuit cap frame hf
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR C.k))
  apply Matrix.ext
  intro u v
  change (∑ x : Qubits C.N, jproject C.outW a φ (x, u) * star (jproject C.outW a φ (x, v))) =
    ∑ x : Qubits C.N, if (List.ofFn fun i => x (C.outW.get i)) = List.ofFn a then
      φ (x, u) * star (φ (x, v)) else 0
  apply Finset.sum_congr rfl
  intro x _
  have h : (List.ofFn fun i => x (C.outW.get i)) = List.ofFn a ↔ ∀ i, x (C.outW.get i) = a i := by
    constructor
    · intro h i
      exact congrFun (List.ofFn_injective h) i
    · intro h
      exact congrArg List.ofFn (funext h)
  unfold jproject
  rw [if_congr h rfl rfl]
  by_cases hx : ∀ i, x (C.outW.get i) = a i
  · rw [if_pos hx, if_pos hx, if_pos hx]
  · rw [if_neg hx, zero_mul, if_neg hx]

private theorem sourceIdealReport (q : Question 9) (a : Qubits sourceCircuit.outW.length) :
    let φ := liftRun sourceCircuit.circ (initIdeal sourceCircuit (q.fixedCode (Question.frameWidth 9))
      (sourceEPR sourceCircuit.k))
    evalReferenceMarginal (jproject sourceCircuit.outW a φ) = sourceReportDensity q (List.ofFn a) :=
  aliceIdealReport questionCap (Question.frameWidth 9) _ q a

/-- The direct source preparation test evaluates the exact uniform ensemble of
nine-qubit source bank states. -/
abbrev idealSourceBankExpectation (w : Fin 9 → Axis)
    (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ) : ℝ :=
  ∑ a : Qubits 9, referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a) (T (List.ofFn a))

theorem sourceIdealBankTest_eq (w : Fin 9 → Axis)
    (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ) :
    idealTest sourceCircuit ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9))
      (sourceEPR sourceCircuit.k) (fun lab => liftBankMatrix (T lab)) =
        idealSourceBankExpectation w T := by
  let q := preparationQuestion 9 w
  let C := sourceCircuit
  let φ := liftRun C.circ (initIdeal C (q.fixedCode (Question.frameWidth 9)) (sourceEPR C.k))
  change (∑ a : Qubits C.outW.length, expR (jproject C.outW a φ) (liftBankMatrix (T (List.ofFn a)))) = _
  have hTerm (a : Qubits C.outW.length) :
      expR (jproject C.outW a φ) (liftBankMatrix (T (List.ofFn a))) =
        referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState w a) (T (List.ofFn a)) := by
    calc
      _ = referenceScore (evalReferenceMarginal (jproject C.outW a φ)) (liftBankMatrix (T (List.ofFn a))) :=
        (referenceScore_evalMarginal _ _).symm
      _ = referenceScore (traceSourceAux (sourceReportDensity q (List.ofFn a))) (T (List.ofFn a)) := by
        exact (congrArg (fun D => referenceScore D (liftBankMatrix (T (List.ofFn a)))) (sourceIdealReport q a)).trans
          (referenceScore_traceSourceAux _ _)
      _ = _ := congrArg (fun D => referenceScore D (T (List.ofFn a))) (sourcePreparation_density w a)
  exact Finset.sum_congr rfl (fun a _ => hTerm a)


/-- The honest preparation guarantee holds for any test of the private label
and the nine retained source wires, with the two idle halves traced out. -/
theorem sourcePhysicalBankTest_correct {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (w : Fin 9 → Axis) (T : Str → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hT : ∀ lab, (T lab).PosSemidef ∧ (1 - T lab).PosSemidef) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let ideal := idealSourceBankExpectation w T
    let physical := firstPreparationEffectTest S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) sourceCircuit.code
      ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9)) (fun lab => liftBankMatrix (T lab))
    ideal - ε ≤ physical ∧ physical ≤ ideal + 2 * ε := by
  let q := preparationQuestion 9 w
  let x := q.fixedCode (Question.frameWidth 9)
  have hFitCode : 2 * q.code.length + 1 ≤ Question.frameWidth 9 := q.code_fits_of_jointSize (by change 0 ≤ 3; decide)
  have hx : x.length = Question.frameWidth 9 := q.fixedCode_length _ hFitCode
  have h := sourcePreparationTest_correct M κ L packetSize data gates reports hFit hPackets hCompiler
    σ ε hCorrect hDepth hSize x hx (fun lab => liftBankMatrix (T lab)) (fun lab => liftBankMatrix_effect _ (hT lab))
  dsimp only at h
  have hIdeal := sourceIdealBankTest_eq w T
  change idealTest sourceCircuit x (sourceEPR sourceCircuit.k) (fun lab => liftBankMatrix (T lab)) = _ at hIdeal
  rw [hIdeal] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement
