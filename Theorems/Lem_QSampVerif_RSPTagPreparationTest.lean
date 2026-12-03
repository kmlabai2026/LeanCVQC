import Theorems.Lem_QSampVerif_RSPTagReferenceEffect
import Theorems.Lem_QSampVerif_RSPPreparationEnsemble

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open BoundedStackExecution Turing
open scoped Matrix Classical ComplexOrder

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Identify the iterated tensor-product coordinates with an ordered array. -/
def rspPowerTuple (X : Type) : (n : ℕ) → Power X n ≃ (Fin n → X)
  | 0 => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; funext i; exact Fin.elim0 i }
  | n + 1 => ((Equiv.refl X).prodCongr (rspPowerTuple X n)).trans (Fin.consEquiv (fun _ => X))

private theorem rspPowerTuple_zero (X : Type) (n : ℕ) (x : Power X (n + 1)) :
    rspPowerTuple X (n + 1) x 0 = x.1 := by
  change Fin.cons (α := fun _ => X) x.1 (rspPowerTuple X n x.2) 0 = x.1
  rw [Fin.cons_zero]

private theorem rspPowerTuple_succ (X : Type) (n : ℕ) (x : Power X (n + 1)) (i : Fin n) :
    rspPowerTuple X (n + 1) x i.succ = rspPowerTuple X n x.2 i := by
  change Fin.cons (α := fun _ => X) x.1 (rspPowerTuple X n x.2) i.succ = _
  rw [Fin.cons_succ]

private theorem sequence_label_at {X A I : Type} (n : ℕ) (e : Fin n → Ensemble X A I)
    (a : Power I n) (i : Fin n) :
    rspPowerTuple A n ((Ensemble.sequence n e).label a) i = (e i).label (rspPowerTuple I n a i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rspPowerTuple_zero, rspPowerTuple_zero]
      rfl
    · rw [rspPowerTuple_succ, rspPowerTuple_succ]
      change rspPowerTuple A n ((Ensemble.sequence n (e ∘ Fin.succ)).label a.2) j =
        (e j.succ).label (rspPowerTuple I n a.2 j)
      exact ih (e ∘ Fin.succ) a.2 j

private theorem sequence_vec_prod {X A I : Type} (n : ℕ) (e : Fin n → Ensemble X A I)
    (a : Power I n) (x : Power X n) :
    (Ensemble.sequence n e).vec a x = ∏ i, (e i).vec (rspPowerTuple I n a i) (rspPowerTuple X n x i) := by
  induction n with
  | zero => simp [Ensemble.sequence]
  | succ n ih =>
    simp only [Fin.prod_univ_succ, rspPowerTuple_zero, rspPowerTuple_succ]
    change (e 0).vec a.1 x.1 * (Ensemble.sequence n (e ∘ Fin.succ)).vec a.2 x.2 =
      (e 0).vec a.1 x.1 * ∏ i : Fin n, (e i.succ).vec (rspPowerTuple I n a.2 i) (rspPowerTuple X n x.2 i)
    exact congrArg (fun u => (e 0).vec a.1 x.1 * u) (ih (e ∘ Fin.succ) a.2 x.2)

variable {r : ℕ} [NeZero r]

/-- View the ordered product of nine-qubit banks as one native reference register. -/
def rspTagPowerBasis (r : ℕ) :
    Power (Qubits 9) (r * r) ≃ Qubits (r * r * 9) :=
  (rspPowerTuple (Qubits 9) (r * r)).trans ((Equiv.curry _ _ _).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)))

theorem rspTagPowerBasis_at (x : Power (Qubits 9) (r * r)) (v : RSPTagVertex r) (i : Fin 9) :
    rspTagPowerBasis r x (rspTagReferenceOrder r (v, i)) =
      rspPowerTuple (Qubits 9) (r * r) x (rspTagVertexOrder r v) i := by
  change rspPowerTuple (Qubits 9) (r * r) x
    (finProdFinEquiv.symm (finProdFinEquiv (rspTagVertexOrder r v, i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (rspTagVertexOrder r v, i))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The chronological tag predicate uses only axes and decoded labels
at the kept vertices. This copies those entries into its exact log format. -/
def rspTagLabelLog (r : ℕ) (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str) : RSPAttemptLog :=
  ⟨r * r, 0, 0, ((List.finRange (r * r)).map fun i =>
    ⟨i.val, axes i, fun j => (labels i).getD j.val false⟩).reverse⟩

omit [NeZero r] in
theorem tagLabelLog_keep (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str) :
    r * r ≤ (rspTagLabelLog r axes labels).retained.length := by
  simp [rspTagLabelLog]

theorem tagLabelLog_entry (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (v : RSPTagVertex r) :
    keptAtTagVertex r (rspTagLabelLog r axes labels) (tagLabelLog_keep axes labels) v =
      ⟨(rspTagVertexOrder r v).val, axes (rspTagVertexOrder r v),
        fun i => (labels (rspTagVertexOrder r v)).getD i.val false⟩ := by
  unfold keptAtTagVertex rspTagLabelLog
  simp only [List.get_eq_getElem, List.reverse_reverse, List.getElem_map, List.getElem_finRange]
  rfl

private theorem reindexTag_quad {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : Matrix Y Y ℂ) (f : X → ℂ) :
    quad (P.submatrix e e) f = quad P (f ∘ e.symm) := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply]
  symm
  refine (e.sum_comp fun y => star (f (e.symm y)) * ∑ v, P y v * f (e.symm v)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.symm_apply_apply]
  congr 1
  simpa only [Equiv.symm_apply_apply] using (e.sum_comp fun v => P (e x) v * f (e.symm v)).symm

/-- Test the prepared reference banks in their chronological axis-and-label order. -/
def rspRetainedTest (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ :=
  (effect (rspTagLabelLog r axes (rspPowerTuple Str (r * r) a))).submatrix (rspTagPowerBasis r) (rspTagPowerBasis r)

theorem rspRetainedTest_bounded (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log))
    (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    IndependentEnsembleHybrid.IsEffect (rspRetainedTest effect axes a) := by
  let _ : DecidableEq (Qubits (r * r * 9)) := Classical.decEq _
  let _ : DecidableEq (Power (Qubits 9) (r * r)) := Classical.decEq _
  let P := effect (rspTagLabelLog r axes (rspPowerTuple Str (r * r) a))
  let e := rspTagPowerBasis r
  have h : IndependentEnsembleHybrid.IsEffect P := hEffect _
  change IndependentEnsembleHybrid.IsEffect (P.submatrix e e)
  constructor
  · exact (Matrix.posSemidef_submatrix_equiv e).mpr h.1
  · have hOne : (1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ).submatrix e e = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    have hDiff : ((1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ) - P).submatrix e e =
        (1 : Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ).submatrix e e - P.submatrix e e := by
      ext i j
      rfl
    rw [← hOne, ← hDiff]
    exact (Matrix.posSemidef_submatrix_equiv e).mpr h.2

/-- The native Bell check on the retained chronological axis and label table. -/
def rspTagPreparationTest (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ :=
  rspRetainedTest (rspRetainedTagEffect r) axes a

theorem rspTagPreparationTest_bounded (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r)) :
    IndependentEnsembleHybrid.IsEffect (rspTagPreparationTest axes a) :=
  rspRetainedTest_bounded (rspRetainedTagEffect r) (rspRetainedTagEffect_bounded r) axes a

/-- The native retained effect depends only on the chronological bases and
decoded labels. These assignments can be copied from the original log. -/
theorem rspRetainedTagEffect_eq_labelLog (axes : Fin (r * r) → Fin 9 → Axis) (labels : Fin (r * r) → Str)
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hAxes : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v))
    (hLabel : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (labels (rspTagVertexOrder r v)).getD j.val false) :
    rspRetainedTagEffect r (rspTagLabelLog r axes labels) = rspRetainedTagEffect r log := by
  have hPrivate (p : RSPTagVertex r × Fin 8) :
      rspTagPrivateLabel r (rspTagLabelLog r axes labels) p = rspTagPrivateLabel r log p := by
    rw [rspTagPrivateLabel_kept r _ (tagLabelLog_keep axes labels), rspTagPrivateLabel_kept r _ hKeep,
      tagLabelLog_entry]
    rw [hAxes, hLabel]
  have hAccept : rspTagReplyAccepted r (rspTagLabelLog r axes labels) = rspTagReplyAccepted r log := by
    funext raw
    unfold rspTagReplyAccepted
    simp only [hPrivate]
  unfold rspRetainedTagEffect
  rw [hAccept]

/-- The abstract effect uses exactly the original replayed private labels. -/
theorem rspTagPreparationTest_eq (axes : Fin (r * r) → Fin 9 → Axis) (a : Power Str (r * r))
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hAxes : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).axes = axes (rspTagVertexOrder r v))
    (hLabel : ∀ v : RSPTagVertex r, (keptAtTagVertex r log hKeep v).label = fun j =>
      (rspPowerTuple Str (r * r) a (rspTagVertexOrder r v)).getD j.val false) :
    rspTagPreparationTest axes a = (rspRetainedTagEffect r log).submatrix (rspTagPowerBasis r) (rspTagPowerBasis r) := by
  unfold rspTagPreparationTest rspRetainedTest
  rw [rspRetainedTagEffect_eq_labelLog axes _ log hKeep hAxes hLabel]

/-- Expand a reference-bank test as a direct finite sum on the native tag basis. -/
theorem rspRetainedTest_evaluate {I : Type} [Fintype I]
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (axes : Fin (r * r) → Fin 9 → Axis) (e : Fin (r * r) → Ensemble (Qubits 9) Str I) :
    (Ensemble.sequence (r * r) e).evaluate (rspRetainedTest effect axes) =
      ∑ b : Fin (r * r) → I,
        let log := rspTagLabelLog r axes (fun i => (e i).label (b i))
        let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
          (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v))
            (fun j => u (rspTagReferenceOrder r (v, j)))
        (quad (effect log) ψ).re := by
  let E := Ensemble.sequence (r * r) e
  let bE := rspPowerTuple I (r * r)
  let qE := rspTagPowerBasis r
  let expr (a : Power I (r * r)) :=
    (quad (rspRetainedTest effect axes (E.label a)) (E.vec a)).re
  unfold Ensemble.evaluate
  rw [Complex.re_sum]
  change (∑ a, expr a) = _
  rw [← bE.symm.sum_comp expr]
  apply Finset.sum_congr rfl
  intro b _
  let a := bE.symm b
  have hBits : rspPowerTuple Str (r * r) (E.label a) = fun i => (e i).label (b i) := by
    funext i
    rw [sequence_label_at]
    exact congrArg (fun v : Fin (r * r) → I => (e i).label (v i)) (bE.apply_symm_apply b)
  have hVec (u : Qubits (r * r * 9)) :
      (E.vec a ∘ qE.symm) u = ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v, j))) := by
    change E.vec a (qE.symm u) = _
    rw [sequence_vec_prod]
    symm
    refine Eq.trans ?_ ((rspTagVertexOrder r).prod_comp (fun i =>
      (e i).vec (rspPowerTuple I (r * r) a i) (rspPowerTuple (Qubits 9) (r * r) (qE.symm u) i)))
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    · exact congrFun (bE.apply_symm_apply b).symm (rspTagVertexOrder r v)
    · funext i
      rw [← rspTagPowerBasis_at]
      exact congrFun (qE.apply_symm_apply u).symm (rspTagReferenceOrder r (v, i))
  change expr a = _
  unfold expr rspRetainedTest
  rw [reindexTag_quad, hBits, funext hVec]

theorem rspTagPreparationTest_evaluate {I : Type} [Fintype I]
    (axes : Fin (r * r) → Fin 9 → Axis) (e : Fin (r * r) → Ensemble (Qubits 9) Str I) :
    (Ensemble.sequence (r * r) e).evaluate (rspTagPreparationTest axes) =
      ∑ b : Fin (r * r) → I,
        let log := rspTagLabelLog r axes (fun i => (e i).label (b i))
        let ψ (u : Qubits (r * r * 9)) := ∏ v : RSPTagVertex r,
          (e (rspTagVertexOrder r v)).vec (b (rspTagVertexOrder r v))
            (fun j => u (rspTagReferenceOrder r (v, j)))
        (quad (rspRetainedTagEffect r log) ψ).re :=
  rspRetainedTest_evaluate (rspRetainedTagEffect r) axes e

/-- The actual joint tag test accepts the full ideal product ensemble. -/
theorem rspTagPreparationTest_ideal (axes : Fin (r * r) → Fin 9 → Axis) :
    (Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))).evaluate
      (rspTagPreparationTest axes) = 1 := by
  let E := Ensemble.sequence (r * r) (fun i => idealPreparationEnsemble (axes i))
  let test := rspTagPreparationTest axes
  have hTotal : E.mass = 1 := sequence_mass _ _ (fun i => idealPreparationEnsemble_mass (axes i))
  have hCompare (a : Power (Qubits 9) (r * r)) :
      (quad (test (E.label a)) (E.vec a)).re = (quad 1 (E.vec a)).re := by
    let e := rspTagPowerBasis r
    let bitsAt := rspPowerTuple (Qubits 9) (r * r) a
    let labels := rspPowerTuple Str (r * r) (E.label a)
    let log := rspTagLabelLog r axes labels
    let bank : (Fin log.attempts × Fin 9) ↪ Fin (r * r * 9) := finProdFinEquiv.toEmbedding
    have hLabels (i : Fin (r * r)) : labels i = List.ofFn (bitsAt i) := by
      exact sequence_label_at (r * r) (fun i => idealPreparationEnsemble (axes i)) a i
    have hKeep : r * r ≤ log.retained.length := tagLabelLog_keep axes labels
    have hb : ∀ p ∈ log.retained, p.attempt < log.attempts := by
      simp only [log, rspTagLabelLog, List.mem_reverse, List.mem_map]
      rintro p ⟨i, _, rfl⟩
      exact i.isLt
    have hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
      simp only [log, rspTagLabelLog, List.map_reverse, List.nodup_reverse, List.map_map]
      exact (List.nodup_finRange _).map Fin.val_injective
    let keep := rspTagChosenAttempts r log hKeep hb hn
    have hKeepIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
      apply Fin.ext
      change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
      rw [tagLabelLog_entry]
    have hPorts : rspTagIncidenceWire r bank keep = rspTagReferencePorts r := by
      apply Function.Embedding.ext
      intro p
      change bank (keep (rspTagPort r p).1, (rspTagPort r p).2.succ) =
        finProdFinEquiv (rspTagVertexOrder r (rspTagPort r p).1, (rspTagPort r p).2.succ)
      rw [hKeepIndex]
      rfl
    let scale : ℂ := (Real.sqrt (((2 : ℝ) ^ 9)⁻¹) : ℂ) ^ (r * r)
    let input := chronologicalBankInput r log hKeep hb hn bank (fun _ => scale)
    have hSame : E.vec a ∘ e.symm = input := by
      funext x
      have hAt (v : RSPTagVertex r) (j : Fin 9) :
          rspPowerTuple (Qubits 9) (r * r) (e.symm x) (rspTagVertexOrder r v) j = x (bank (keep v, j)) := by
        rw [hKeepIndex, ← rspTagPowerBasis_at]
        exact congrFun (e.apply_symm_apply x) (rspTagReferenceOrder r (v, j))
      unfold input chronologicalBankInput
      have hVec : E.vec a (e.symm x) = ∏ i : Fin (r * r), (idealPreparationEnsemble (axes i)).vec
          (bitsAt i) (rspPowerTuple (Qubits 9) (r * r) (e.symm x) i) :=
        sequence_vec_prod (r * r) (fun i => idealPreparationEnsemble (axes i)) a (e.symm x)
      change E.vec a (e.symm x) = _
      rw [hVec]
      simp only [idealPreparationEnsemble_vec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, scale]
      rw [mul_comm]
      congr 1
      symm
      refine Eq.trans ?_ (Equiv.prod_comp (rspTagVertexOrder r)
        (fun i => sourceBankAmplitude (axes i) (bitsAt i) (rspPowerTuple (Qubits 9) (r * r) (e.symm x) i)))
      apply Finset.prod_congr rfl
      intro v _
      rw [tagLabelLog_entry]
      congr 1
      · funext j
        change (labels (rspTagVertexOrder r v)).getD j.val false = _
        rw [hLabels, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
      · exact funext fun j => (hAt v j).symm
    have hPass : (quad (rspRetainedTagEffect r log) input).re = bornWeight input := by
      have hh := rspStaticTagEffect_honest log hKeep hb hn bank (fun _ => scale) (fun _ _ _ _ => rfl)
      dsimp only at hh
      unfold rspStaticTagEffect at hh
      change (quad (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r bank keep)) []
        (rspTagReplyAccepted r log)) input).re = bornWeight input at hh
      rw [hPorts] at hh
      exact hh
    change (quad ((rspRetainedTagEffect r log).submatrix e e) (E.vec a)).re = _
    rw [reindexTag_quad, hSame, hPass, ← hSame]
    have hOne : (quad (1 : Matrix (Power (Qubits 9) (r * r)) (Power (Qubits 9) (r * r)) ℂ) (E.vec a)).re =
        bornWeight (E.vec a) := by
      simp only [quad, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, bornWeight,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    rw [hOne]
    exact e.symm.sum_comp (fun y => ‖E.vec a y‖ ^ 2)
  change E.evaluate test = 1
  rw [← show E.evaluate (fun _ => 1) = 1 by rw [Ensemble.evaluate_one, hTotal, Complex.one_re]]
  simp only [Ensemble.evaluate, Complex.re_sum, hCompare]

/-- A bank of actual QFHE preparations passes the exact joint Bell test,
losing at most the sum of its individual QFHE correctness errors. -/
theorem rspTagPreparationTest_real {S : QFHEScheme} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (κ L packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (σ ε : ℝ) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (axes : Fin (r * r) → Fin 9 → Axis) :
    let A := M.toTM2ComputableAux
    let d := (sourcePublic packetSize data gates reports hFit).bounds M
    let real := Ensemble.sequence (r * r) (fun i => framedPreparationEnsemble S κ L (attachedFirst A d questionCap)
      (attachedReference A d questionCap) (axes i))
    1 - (r * r : ℕ) * ε ≤ real.evaluate (rspTagPreparationTest axes) := by
  have h := sourcePreparationSequence_correct M κ L packetSize data gates reports hFit hPackets hCompiler
    σ ε hCorrect hDepth hSize (r * r) axes (rspTagPreparationTest axes) (rspTagPreparationTest_bounded axes)
  dsimp only at h
  rw [rspTagPreparationTest_ideal] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement
