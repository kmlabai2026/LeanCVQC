import Theorems.Lem_QSampVerif_RSPRetainedDataMarginal
import Theorems.Lem_QSampVerif_RSPHonestTagCompleteness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

variable {r n : ℕ} [NeZero r]

/-- The ordered computation factor of the ideal retained source bank. -/
def rspIdealRoutedComputation (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    QState (r * r) :=
  fun u => ∏ v : RSPTagVertex r,
    sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0)
      (u (rspTagVertexOrder r v))

/-- After every literal Bell answer, the ideal chronological source leaves
its product of computation qubits on the public output addresses. All
report-dependent amplitudes live on the complementary coordinates. -/
theorem rspIdealRoutedReply_factor (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw : Str) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let step := rspTagRoutedStep bank keep output hOutput
    let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    ∃ rest : QState n, (∀ x v b, rest (Function.update x (output v) b) = rest x) ∧
      (fun x => if step.outW.map x = raw then runLayered step.circ input x else 0) =
        fun x => rspIdealRoutedComputation log hKeep (x ∘ e) * rest x := by
  let keep := rspTagChosenAttempts r log hKeep hb hn
  let step := rspTagRoutedStep bank keep output hOutput
  let ports := rspTagIncidenceWire r bank keep
  let tag := rspTagNativeStep r ports
  let source := rspRetainedComputationPorts bank keep
  let perm := retainedRoutePerm source output (rspChronologicalVertices r)
  let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let factor (x : Qubits n) :=
    ∏ v : RSPTagVertex r,
      sourceTagAmplitude ((keptAtTagVertex r log hKeep v).axes 0, (keptAtTagVertex r log hKeep v).label 0) (x (source v))
  let rest₀ (x : Qubits n) := factor x * unused x
  let label (p : RSPTagEdge r × Bool) := rspTagPrivateLabel r log (rspTagPort r p)
  let evaluated (x : Qubits n) := ∏ edge : RSPTagEdge r,
    tagBellAmplitude (label (edge, false)) (label (edge, true)) (x (ports (edge, false))) (x (ports (edge, true)))
  let rest (x : Qubits n) := if step.outW.map x = raw then evaluated (x ∘ perm) * unused (x ∘ perm) else 0
  have hOff (v : RSPTagVertex r) (p : RSPTagEdge r × Bool) : source v ≠ ports p := by
    let q := rspTagPort r p
    intro he
    have h := congrArg Prod.snd (bank.injective he)
    exact (Fin.succ_ne_zero q.2) h.symm
  obtain ⟨hRest, hInput⟩ := chronologicalBankInput_factor r log hKeep hb hn bank unused hUnused
  have hCircuit := rspTagRoutedStep_run bank keep output hOutput input
  have hMove : ∀ v, perm (source v) = output v := hCircuit.2.1
  refine ⟨rest, ?_, ?_⟩
  · intro x v b
    have hRead : step.outW.map (Function.update x (output v) b) = step.outW.map x := by
      apply List.map_congr_left
      intro pos hp
      change pos ∈ List.ofFn (ports ∘ (rspTagReportOrder r).symm) at hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      let q := rspTagPort r ((rspTagReportOrder r).symm j)
      exact Function.update_of_ne (hOutput (keep q.1, q.2.succ) v) b x
    have hUpdate : Function.update x (output v) b ∘ perm = Function.update (x ∘ perm) (source v) b := by
      funext j
      change Function.update x (output v) b (perm j) = _
      by_cases hj : j = source v
      · subst j
        rw [hMove, Function.update_self, Function.update_self]
      · have hj' : perm j ≠ output v := fun h => hj (perm.injective (h.trans (hMove v).symm))
        rw [Function.update_of_ne hj', Function.update_of_ne hj]
        rfl
    have hEvaluated : evaluated (Function.update (x ∘ perm) (source v) b) = evaluated (x ∘ perm) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Function.update_of_ne (hOff v (j, false)).symm, Function.update_of_ne (hOff v (j, true)).symm]
    unfold rest
    rw [hRead, hUpdate, hEvaluated]
    change (if step.outW.map x = raw then evaluated (x ∘ perm) *
        unused (Function.update (x ∘ perm) (bank (keep v, 0)) b) else 0) = _
    rw [hUnused]
  · funext x
    have hFactor : factor (x ∘ perm) = rspIdealRoutedComputation log hKeep (x ∘ e) := by
      apply Finset.prod_congr rfl
      intro v _
      have he : e (rspTagVertexOrder r v) = output v := by simp [e]
      change sourceTagAmplitude _ (x (perm (source v))) = sourceTagAmplitude _ (x (e (rspTagVertexOrder r v)))
      rw [he, hMove]
    have hRun : runLayered step.circ input x = evaluated (x ∘ perm) * rest₀ (x ∘ perm) := by
      have h := congrFun hCircuit.1 x
      change runLayered step.circ input x = runLayered tag.circ input (x ∘ perm) at h
      have hi : input = honestTagInput r ports label rest₀ := hInput
      rw [h, hi]
      exact rspTagNativeStep_run_product r ports label rest₀ hRest (x ∘ perm)
    change (if step.outW.map x = raw then runLayered step.circ input x else 0) =
      rspIdealRoutedComputation log hKeep (x ∘ e) * rest x
    rw [hRun]
    unfold rest rest₀
    rw [hFactor]
    split <;> ring

private theorem invariant_replace_of_update {m k : ℕ} (e : Fin k ↪ Fin m) (F : QState m)
    (hF : ∀ x i b, F (Function.update x (e i) b) = F x) (x : Qubits m) (u : Qubits k) :
    F (Steane.replaceBits e x u) = F x := by
  let write (l : List (Fin k)) := l.foldr (fun i y => Function.update y (e i) (u i)) x
  have hInvariant (l : List (Fin k)) : F (write l) = F x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change F (Function.update (write l) (e i) (u i)) = F x
      rw [hF, ih]
  have hInside (l : List (Fin k)) (i : Fin k) : write l (e i) = if i ∈ l then u i else x (e i) := by
    induction l with
    | nil => simp [write]
    | cons j l ih =>
      change Function.update (write l) (e j) (u j) (e i) = _
      by_cases hi : i = j
      · subst j
        simp
      · rw [Function.update_of_ne (fun he => hi (e.injective he)), ih]
        simp only [List.mem_cons, hi, false_or]
  have hOutside (l : List (Fin k)) (j : Fin m) (hj : j ∉ Set.range e) : write l j = x j := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change Function.update (write l) (e i) (u i) j = _
      rw [Function.update_of_ne (fun he => hj ⟨i, he.symm⟩), ih]
  have hWrite : write (List.finRange k) = Steane.replaceBits e x u := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hInside, if_pos (List.mem_finRange i), Steane.replaceBits_inside]
    · rw [hOutside _ _ hj]
      exact (Steane.replaceBits_outside _ _ _ _ hj).symm
  rw [← hWrite, hInvariant]

theorem referenceMarginal_of_product {m k : ℕ} (e : Fin k ↪ Fin m) (base : QState k) (rest ψ : QState m)
    (hψ : ∀ x, ψ x = base (x ∘ e) * rest x)
    (hRest : ∀ x i b, rest (Function.update x (e i) b) = rest x) (hNorm : bornWeight base = 1) :
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec base (star base) := by
  let q := wireSubsetBasisEquiv e
  let Spectators := {j : Fin m // j ∉ Set.range e} → Bool
  let other (s : Spectators) := rest (q.symm ((fun _ => false), s))
  have hState (u : Qubits k) (s : Spectators) : ψ (q.symm (u, s)) = base u * other s := by
    let x := q.symm ((fun _ => false), s)
    have hReplace : Steane.replaceBits e x u = q.symm (u, s) := by
      apply q.injective
      rw [q.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact Steane.replaceBits_inside _ _ _ _
      · funext j
        exact (Steane.replaceBits_outside _ _ _ _ j.property).trans
          (congrFun (congrArg Prod.snd (q.apply_symm_apply ((fun _ => false), s))) j)
    have he : q.symm (u, s) ∘ e = u := congrArg Prod.fst (q.apply_symm_apply (u, s))
    have hOther : rest (q.symm (u, s)) = other s := by
      rw [← hReplace]
      exact invariant_replace_of_update e rest hRest x u
    rw [hψ, he, hOther]
  have hMass : bornWeight ψ = bornWeight other := by
    unfold bornWeight
    rw [← q.symm.sum_comp (fun x => ‖ψ x‖ ^ 2), Fintype.sum_prod_type]
    simp_rw [hState, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    change bornWeight base * bornWeight other = bornWeight other
    rw [hNorm, one_mul]
  ext u v
  change (∑ s : Spectators, ψ (q.symm (u, s)) * star (ψ (q.symm (v, s)))) =
    (bornWeight ψ : ℂ) * (base u * star (base v))
  rw [hMass]
  unfold bornWeight
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have hSq : other s * star (other s) = (↑(‖other s‖ ^ 2) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [hState, hState, star_mul, ← hSq]
  ring

theorem sourceTagAmplitude_bornWeight (w : Axis) (label : Bool) :
    bornWeight (sourceTagAmplitude (w, label)) = 1 := by
  have hEntry := sourceTagAmplitude_density (w, label)
  have hTrace := sourceTagState_trace w label
  let amp := sourceTagAmplitude (w, label)
  have he (b : Bool) : ((‖amp b‖ ^ 2 : ℝ) : ℂ) = sourceTagState (w, label) b b := by
    rw [← hEntry, Matrix.vecMulVec_apply, Pi.star_apply]
    change ((‖amp b‖ ^ 2 : ℝ) : ℂ) = amp b * star (amp b)
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  exact_mod_cast (by rw [Complex.ofReal_sum]; simp only [he]; exact hTrace :
    ((∑ b : Bool, ‖amp b‖ ^ 2 : ℝ) : ℂ) = 1)

theorem bornWeight_qubit_product {k : ℕ} (amp : Fin k → Bool → ℂ)
    (hNorm : ∀ i, bornWeight (amp i) = 1) :
    bornWeight (fun u : Qubits k => ∏ i, amp i (u i)) = 1 := by
  unfold bornWeight
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i b => ‖amp i b‖ ^ 2)]
  change (∏ i, bornWeight (amp i)) = 1
  simp only [hNorm, Finset.prod_const_one]

theorem rspIdealRoutedComputation_norm (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    bornWeight (rspIdealRoutedComputation log hKeep) = 1 := by
  let entry (i : Fin (r * r)) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
  let amp (i : Fin (r * r)) := sourceTagAmplitude ((entry i).axes 0, (entry i).label 0)
  have hVec (u : Qubits (r * r)) : rspIdealRoutedComputation log hKeep u = ∏ i, amp i (u i) := by
    have h := (rspTagVertexOrder r).prod_comp (fun i => amp i (u i))
    simpa only [rspIdealRoutedComputation, amp, entry, Equiv.symm_apply_apply] using h
  rw [funext hVec]
  exact bornWeight_qubit_product amp (fun i => sourceTagAmplitude_bornWeight _ _)

/-- A raw Bell report scales the normalized ideal computation product
by exactly that branch's Born weight. -/
theorem rspIdealRoutedReply_marginal (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw : Str) :
    let keep := rspTagChosenAttempts r log hKeep hb hn
    let step := rspTagRoutedStep bank keep output hOutput
    let e := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if step.outW.map x = raw then runLayered step.circ input x else 0
    let base := rspIdealRoutedComputation log hKeep
    referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec base (star base) := by
  obtain ⟨rest, hRest, hψ⟩ := rspIdealRoutedReply_factor log hKeep hb hn bank output hOutput unused hUnused raw
  dsimp only
  exact referenceMarginal_of_product _ _ rest _ (congrFun hψ)
    (fun x i b => hRest x ((rspTagVertexOrder r).symm i) b) (rspIdealRoutedComputation_norm log hKeep)

end

end QSampVerif.HNTest.NativeMeasurement
