import Theorems.Lem_QSampVerif_RSPRetainedHandoff
import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput
import Theorems.Lem_QSampVerif_RSPOrientedPreparationInput

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Read the verifier's initial keys and the original chronological
preparation descriptions into the product used by the later MBQC rounds. -/
def rspMBQCPaddedInput (log : RSPAttemptLog) (m : ℕ) (tape : Str) : QState m :=
  fun x => ∏ i : Fin m,
    let u := (log.retained.reverse.map rspComputationLabel).getD i.val (.computational false)
    let key := (rspMBQCKeyList log m tape).getD i.val (0, 0)
    (padXT key.1 key.2 *ᵥ u.unpadded) (x i)

/-- The first computation vertices in the public MBQC order, before the
private label is rewritten as an initial X/T key. -/
def rspIdealRoutedComputationPrefix (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) : QState m :=
  fun x => ∏ i : Fin m,
    let record := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
    sourceTagAmplitude (record.axes 0, record.label 0) (x i)

theorem rspIdealRoutedComputation_eq_prefix (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length) :
    rspIdealRoutedComputation log hKeep = rspIdealRoutedComputationPrefix log hKeep (Nat.le_refl _) := by
  funext x
  have h := (rspTagVertexOrder r).prod_comp (fun i : Fin (r * r) =>
    let p := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
    sourceTagAmplitude (p.axes 0, p.label 0) (x i))
  simpa only [rspIdealRoutedComputation, rspIdealRoutedComputationPrefix, Equiv.symm_apply_apply,
    Fin.castLE_refl] using h

/-- The actual private key replay represents each retained computation
wire by exactly its original state, including both computational and
equatorial preparations and with no unresolved relative phase. -/
theorem rspIdealRoutedComputationPrefix_keyed (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) (tape : Str) :
    let ψ := rspIdealRoutedComputationPrefix log hKeep hM
    let expected := rspMBQCPaddedInput log m tape
    Matrix.vecMulVec ψ (star ψ) = Matrix.vecMulVec expected (star expected) := by
  let record (i : Fin m) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
  let labels := log.retained.reverse.map rspComputationLabel
  let keys := rspMBQCKeyList log m tape
  let label (i : Fin m) := labels.getD i.val (.computational false)
  let key (i : Fin m) := keys.getD i.val (0, 0)
  let seed (i : Fin m) := rspInitialPadSeedAt tape i.val
  have hLabel (i : Fin m) : label i = rspComputationLabel (record i) := by
    have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
    unfold label labels record keptAtTagVertex
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_reverse, List.length_map] using hi), List.getElem_map]
    simp only [Equiv.apply_symm_apply, Fin.val_castLE]
    rfl
  have hKey (i : Fin m) : key i = rspInitialPadKeyOfCoins (label i) (seed i) := by
    unfold key keys rspMBQCKeyList
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_range, List.length_map] using i.isLt),
      List.getElem_map, List.getElem_range]
  have hSite (i : Fin m) :
      Matrix.vecMulVec (sourceTagAmplitude ((record i).axes 0, (record i).label 0))
          (star (sourceTagAmplitude ((record i).axes 0, (record i).label 0))) =
        Matrix.vecMulVec (padXT (key i).1 (key i).2 *ᵥ (label i).unpadded)
          (star (padXT (key i).1 (key i).2 *ᵥ (label i).unpadded)) := by
    rw [sourceTagAmplitude_density, hKey, hLabel]
    have h := sourceTagState_initialPad ((record i).axes 0) ((record i).label 0) ((seed i) 0)
      (ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail (seed i))))
    dsimp only at h
    rw [computationSiteLabel_record (record i)] at h
    exact h
  ext x y
  simp only [rspIdealRoutedComputationPrefix, rspMBQCPaddedInput, Matrix.vecMulVec_apply, Pi.star_apply,
    star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => congrFun (congrFun (hSite i) (x i)) (y i)

/-- Unused square-grid vertices can be traced out. The active prefix has
exactly the initial density specified by the verifier's real key list. -/
theorem rspIdealRoutedComputation_active (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    {m : ℕ} (hM : m ≤ r * r) (tape : Str) :
    let ψ := rspIdealRoutedComputation log hKeep
    let expected := rspMBQCPaddedInput log m tape
    referenceMarginal (Fin.castLEEmb hM) (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec expected (star expected) := by
  let e := Fin.castLEEmb hM
  let ψ := rspIdealRoutedComputation log hKeep
  let base := rspIdealRoutedComputationPrefix log hKeep hM
  let entry (i : Fin (r * r)) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm i)
  let amp (i : Fin (r * r)) := sourceTagAmplitude ((entry i).axes 0, (entry i).label 0)
  let rest (x : Qubits (r * r)) :=
    ∏ i ∈ (Finset.univ : Finset (Fin (r * r))).filter (fun i => i ∉ Set.range e), amp i (x i)
  have hFinset : (Finset.univ : Finset (Fin m)).map e = Finset.univ.filter (fun i => i ∈ Set.range e) := by
    ext j
    simp [Set.mem_range]
  have hFactor (x : Qubits (r * r)) : ψ x = base (x ∘ e) * rest x := by
    have hFull : ψ x = ∏ i, amp i (x i) := by
      rw [show ψ = rspIdealRoutedComputationPrefix log hKeep (Nat.le_refl _) from
        rspIdealRoutedComputation_eq_prefix log hKeep]
      simp only [rspIdealRoutedComputationPrefix, Fin.castLE_refl, amp, entry]
    have hFirst : base (x ∘ e) =
        ∏ i ∈ (Finset.univ : Finset (Fin (r * r))).filter (fun i => i ∈ Set.range e), amp i (x i) := by
      rw [← hFinset, Finset.prod_map]
      rfl
    rw [hFull, hFirst]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ Set.range e)
      (fun i => amp i (x i))).symm
  have hRest (x : Qubits (r * r)) (j : Fin m) (bit : Bool) :
      rest (Function.update x (e j) bit) = rest x := by
    apply Finset.prod_congr rfl
    intro i hi
    have h : i ≠ e j := fun he => (Finset.mem_filter.mp hi).2 ⟨j, he.symm⟩
    rw [Function.update_of_ne h]
  have hNorm : bornWeight base = 1 :=
    bornWeight_qubit_product (fun i => amp (e i)) (fun i => sourceTagAmplitude_bornWeight _ _)
  change referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = _
  rw [referenceMarginal_of_product e base rest ψ hFactor hRest hNorm,
    show bornWeight ψ = 1 from rspIdealRoutedComputation_norm log hKeep, Complex.ofReal_one, one_smul]
  exact rspIdealRoutedComputationPrefix_keyed log hKeep hM tape

/-- The actual report projection of the ideal routed branch hands the
active MBQC vertices the literal privately keyed state with that branch
weight. The retained padding and all Bell coordinates are spectators. -/
theorem rspIdealRoutedReply_activeMBQC {n m : ℕ} (log : RSPAttemptLog)
    (hKeep : r * r ≤ log.retained.length) (hM : m ≤ r * r)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw tape : Str) :
    let step := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
    let out := (rspTagVertexOrder r).symm.toEmbedding.trans output
    let active := (Fin.castLEEmb hM).trans out
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if step.outW.map x = raw then runLayered step.circ input x else 0
    let expected := rspMBQCPaddedInput log m tape
    referenceMarginal active (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec expected (star expected) := by
  have h := rspIdealRoutedReply_marginal log hKeep hb hn bank output hOutput unused hUnused raw
  dsimp only at h ⊢
  rw [← referenceMarginal_trans, h]
  have hScale {X Y : ℕ} (e : Fin X ↪ Fin Y) (a : ℂ)
      (ρ : Matrix (Qubits Y) (Qubits Y) ℂ) :
      referenceMarginal e (a • ρ) = a • referenceMarginal e ρ := by
    ext u v
    simp only [referenceMarginal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hScale, rspIdealRoutedComputation_active log hKeep hM tape]

end

end QSampVerif.HNTest.NativeMeasurement
