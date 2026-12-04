import Theorems.Lem_QSampVerif_NativeSourceCheckedTagTape
import Theorems.Lem_QSampVerif_NativeSourceFixedTagHistory
import Theorems.Lem_QSampVerif_RSPCheckedTagLog

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

variable {r : ℕ} [NeZero r] {S : Finset (RSPTagVertex r)}

private abbrev Tape (r k : ℕ) := NativeSourceUnreadBank (r*r) k → Qubits 9
private abbrev Live (n k : ℕ) := Qubits (nativeSourceWidth n k)
private abbrev Chart (n r k : ℕ) := Live n k × Tape r k
private abbrev PairLabels (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fin (NativeSourceCheckedCount r S) → RSPTagPairLabel

/-- One fixed original source history with copied orientation flags. The
retained ideal calls keep their original raw records. The defect operations
act on their actual incoming workspace including all earlier banks. -/
structure NativeSourceOrientationHistory (H : QFHEScheme) (κ L n r : ℕ) [NeZero r]
    (I : Fin (r*r) → Type*) where
  calls : ∀ i : Fin (r*r), NativeSourceFixedIdealCall H κ L (nativeSourceWidth n i.val)
  defect : ∀ i : Fin (r*r), I i → Matrix (Live n (i.val+1)) (Live n i.val) ℂ
  copied : Fin (r*r) → Bool
  log : RSPAttemptLog
  report : Str
  kept : r*r ≤ log.retained.length
  input : Matrix (Live n 0) (Live n 0) ℂ
  input_nonneg : 0 ≤ input
  finish : Matrix (Chart n r (r*r)) (Chart n r (r*r)) ℂ →ₗ[ℝ] ℝ
  finish_monotone : Monotone finish

namespace NativeSourceOrientationHistory

variable {H : QFHEScheme} {κ L n : ℕ} {I : Fin (r*r) → Type*}

private def defectOrdinals (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) : Finset (Fin (r*r)) :=
  S.map (rspTagVertexOrder r).toEmbedding

private theorem defectOrdinals_mem (i : Fin (r*r)) :
    i ∈ defectOrdinals r S ↔ (rspTagVertexOrder r).symm i ∈ S := by
  rw [defectOrdinals, Finset.mem_map]
  constructor
  · rintro ⟨v,hv,hi⟩
    change rspTagVertexOrder r v = i at hi
    rw [← hi, Equiv.symm_apply_apply]
    exact hv
  · intro hi
    exact ⟨_,hi,(rspTagVertexOrder r).apply_symm_apply i⟩

/-- Flags at designated defects are immaterial. Only the flags physically
copied at the pristine calls enter the graph bound. -/
def orientation (x : NativeSourceOrientationHistory H κ L n r I) (S : Finset (RSPTagVertex r))
    (v : RSPTagVertex r) : Bool := if v ∈ S then false else x.copied (rspTagVertexOrder r v)

noncomputable def labels (x : NativeSourceOrientationHistory H κ L n r I) (S : Finset (RSPTagVertex r))
    (a : PairLabels r S) (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
  let record := keptAtTagVertex r x.log x.kept v
  if v ∈ S then fun _ => (Z,false)
  else Fin.cons (record.axes 0, record.label 0) (fun j => rspTagPrivateLabel r (x.log.withCheckedTags r S a) (v,j))

private theorem labels_checked (x : NativeSourceOrientationHistory H κ L n r I)
    (a : PairLabels r S) (p : RSPTagVertex r × Fin 8) (hp : p ∈ Set.range (rspCheckedTagPort r S)) :
    x.labels S a p.1 p.2.succ = rspTagPrivateLabel r (x.log.withCheckedTags r S a) p := by
  have hv : p.1 ∉ S := by
    obtain ⟨⟨i,b⟩,rfl⟩ := hp
    let e := rspCheckedTagEdgeOrder r S i
    cases b
    · change (rspTagPort r (e.val,false)).1 ∉ S
      rw [rspTagPort_left]
      exact e.property.1
    · change (rspTagPort r (e.val,true)).1 ∉ S
      rw [rspTagPort_right]
      exact e.property.2
  simp only [labels, if_neg hv, Fin.cons_succ, Prod.eta]

private noncomputable def uncheckedState (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (p : NativeSourceUncheckedPort r S) : Matrix Bool Bool ℂ :=
  orientedSourceTagState (x.orientation S p.val.1)
    (if p.val.1 ∈ S then (Z,false) else rspTagPrivateLabel r x.log p.val)

private noncomputable def computationState (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (v : RSPTagVertex r) : Matrix Bool Bool ℂ :=
  let record := keptAtTagVertex r x.log x.kept v
  orientedSourceTagState (x.orientation S v) (if v ∈ S then (Z,false) else (record.axes 0,record.label 0))

private theorem uncheckedState_eq (x : NativeSourceOrientationHistory H κ L n r I)
    (a : PairLabels r S) (p : NativeSourceUncheckedPort r S) :
    x.uncheckedState S p = orientedSourceTagState (x.orientation S p.val.1) (x.labels S a p.val.1 p.val.2.succ) := by
  by_cases hp : p.val.1 ∈ S
  · simp only [uncheckedState, labels, if_pos hp]
  · simp only [uncheckedState, labels, if_neg hp, Fin.cons_succ, Prod.eta,
      RSPAttemptLog.withCheckedTags_tag_unchecked r S x.log a x.kept p.val p.property]

private theorem computationState_eq (x : NativeSourceOrientationHistory H κ L n r I)
    (a : PairLabels r S) (v : RSPTagVertex r) :
    x.computationState S v = orientedSourceTagState (x.orientation S v) (x.labels S a v 0) := by
  by_cases hv : v ∈ S <;> simp only [computationState, labels, hv, if_true, if_false, Fin.cons_zero]

private noncomputable def dummyBank : Matrix (Qubits 9) (Qubits 9) ℂ :=
  sourceBankState (fun _ => Z) (fun _ => false)

/-- Each pristine call's supplied bank is its actual oriented source
input. A defect receives an inert trace-one register discarded by
the physical Kraus operation there. -/
noncomputable def physicalBank (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (a : PairLabels r S) (i : Fin (r*r)) : Matrix (Qubits 9) (Qubits 9) ℂ :=
  if i ∈ defectOrdinals r S then dummyBank
  else ((x.calls i).withLabels (x.labels S a ((rspTagVertexOrder r).symm i))).bank (x.copied i)

theorem physicalBank_apply (x : NativeSourceOrientationHistory H κ L n r I)
    (a : PairLabels r S) (v : RSPTagVertex r) (p q : Qubits 9) :
    x.physicalBank S a (rspTagVertexOrder r v) p q =
      ∏ j, orientedSourceTagState (x.orientation S v) (x.labels S a v j) (p j) (q j) := by
  have hIndex := defectOrdinals_mem (S := S) (rspTagVertexOrder r v)
  rw [Equiv.symm_apply_apply] at hIndex
  by_cases hv : v ∈ S
  · rw [physicalBank, if_pos (hIndex.mpr hv)]
    simp only [dummyBank, orientation, labels, if_pos hv, orientedSourceTagState, Bool.false_eq_true,
      if_false, sourceBankState, Matrix.of_apply]
  · rw [physicalBank, if_neg (fun h => hv (hIndex.mp h)), NativeSourceFixedIdealCall.bank_apply]
    simp only [NativeSourceFixedIdealCall.withLabels, orientation, if_neg hv, Equiv.symm_apply_apply, Prod.eta]

private theorem physicalBank_chart (x : NativeSourceOrientationHistory H κ L n r I)
    (a : PairLabels r S) (i : Fin (r*r)) :
    nativeSourceCheckedTagBanks r S (x.orientation S) (rspTagPrivateLabel r (x.log.withCheckedTags r S a))
      (x.uncheckedState S) (x.computationState S) i =
      nativeSourceCheckedTagBankWeight r S ((rspTagVertexOrder r).symm i) • x.physicalBank S a i := by
  obtain ⟨v,rfl⟩ := (rspTagVertexOrder r).surjective i
  simp only [Equiv.symm_apply_apply]
  rw [funext (x.uncheckedState_eq a), funext (x.computationState_eq a)]
  rw [nativeSourceCheckedTagBanks_eq_smul r S _ _ (x.labels S a) (fun p hp => x.labels_checked a p hp) v]
  congr 1
  ext p q
  rw [x.physicalBank_apply a v p q]
  cases x.orientation S v <;> simp only [Bool.false_eq_true, if_true, if_false, Matrix.map_apply,
    sourceBankState, orientedSourceTagState, Matrix.of_apply, star_prod, Prod.eta]

private theorem sourceUnreadBankInput_weight {k B : ℕ}
    (weight : Fin k → ℝ) (bank : Fin k → Matrix (Qubits B) (Qubits B) ℂ) :
    nativeSourceUnreadBankInput (fun i => weight i • bank i) 0 =
      (∏ i : NativeSourceUnreadBank k 0, weight i.val) • nativeSourceUnreadBankInput bank 0 := by
  ext p q
  simp only [nativeSourceUnreadBankInput, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul]
  change (∏ i : NativeSourceUnreadBank k 0, (weight i.val : ℂ) * bank i.val (p i) (q i)) =
    ((∏ i : NativeSourceUnreadBank k 0, weight i.val : ℝ) : ℂ) * ∏ i, bank i.val (p i) (q i)
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- The product of the uniform probabilities of the checked coordinates
depends only on which source positions are designated defects. -/
noncomputable def checkedWeight (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) : ℝ :=
  ∏ i : NativeSourceUnreadBank (r*r) 0, nativeSourceCheckedTagBankWeight r S ((rspTagVertexOrder r).symm i.val)

theorem checkedWeight_pos (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) : 0 < checkedWeight r S := by
  unfold checkedWeight nativeSourceCheckedTagBankWeight
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  refine Fin.cases (by norm_num) (fun q => ?_) j
  simp only [Fin.cases_succ]
  split <;> norm_num

/-- Each original fixed response on the appropriate supplied state and
all unopened original source banks. -/
noncomputable def response (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) :=
  nativeSourceFixedTagHistoryKraus x.calls (defectOrdinals r S) I x.defect x.copied

variable [∀ i, Fintype (I i)]

/-- The checked tags of a fixed physical native source history are a
literal input to one original continuation with every remaining register. -/
noncomputable def checkedHistory (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) :
    RSPTagPhysicalHistory r S (NativeSourceCheckedReference r S (Live n 0)) :=
  nativeSourceCheckedTagHistory (A := Live n) r S (x.response S) x.finish x.finish_monotone
    (x.orientation S) x.report (x.log.withCheckedTags r S) (x.log.withCheckedTags_labels_at r S · x.kept)
    (x.uncheckedState S) (x.computationState S) x.input
    (fun _ => orientedSourceTagState_nonneg _ _) (fun _ => orientedSourceTagState_nonneg _ _) x.input_nonneg

/-- Replay the fixed original native responses at their variable widths
with the same private labels and copied orientations at the ideal calls. -/
noncomputable def physicalMass (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (a : PairLabels r S) : ℝ :=
  x.finish (dependentChronologicalApply (fun k => Matrix (Chart n r k) (Chart n r k) ℂ)
    (x.input ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank S a) 0) (r*r)
    (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit _ i) (x.response S i)))

/-- Before copying orientation flags this is the original ideal/defect
source response on the same fixed raw history and continuation. -/
noncomputable def originalMass (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (a : PairLabels r S) : ℝ :=
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels S a ((rspTagVertexOrder r).symm i))
  x.finish (dependentChronologicalApply (fun k => Matrix (Live n k) (Live n k) ℂ)
    x.input (r*r) (nativeSourceFixedHistoryOriginalStep J (defectOrdinals r S) I x.defect) ⊗ₖ
    nativeSourceUnreadBankInput (fun _ : Fin (r*r) => dummyBank) (r*r))

theorem originalMass_copiedOrientations (x : NativeSourceOrientationHistory H κ L n r I) (a : PairLabels r S) :
    x.originalMass S a = ∑ s : Fin (r*r) → Bool,
      nativeSourceFixedOrientationWeight (defectOrdinals r S) * ({ x with copied := s } :
        NativeSourceOrientationHistory H κ L n r I).physicalMass S a := by
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels S a ((rspTagVertexOrder r).symm i))
  have h := nativeSourceFixedTagHistory_copiedOrientations J (defectOrdinals r S) I x.defect dummyBank
    (sourceBankState_trace _ _) x.input
  have hm := congrArg x.finish h
  rw [map_sum] at hm
  simp only [map_smul, smul_eq_mul] at hm
  rw [show nativeSourceFixedTagHistoryKraus J (defectOrdinals r S) I x.defect =
      nativeSourceFixedTagHistoryKraus x.calls (defectOrdinals r S) I x.defect from rfl] at hm
  exact hm

/-- This relative mass is computed on the physical original-source
responses, with exactly the independent uniform checked-label factors. -/
theorem checkedHistory_eval_physical (x : NativeSourceOrientationHistory H κ L n r I) (a : PairLabels r S) :
    (x.checkedHistory S).test ((x.checkedHistory S).input a ⊗ₖ (x.checkedHistory S).reference) =
      checkedWeight r S * x.physicalMass S a := by
  let Hx := x.checkedHistory S
  have h := nativeSourceCheckedTagHistory_eval (A := Live n) r S (x.response S) x.finish x.finish_monotone
    (x.orientation S) x.report (x.log.withCheckedTags r S) (x.log.withCheckedTags_labels_at r S · x.kept)
    (x.uncheckedState S) (x.computationState S) x.input
    (fun _ => orientedSourceTagState_nonneg _ _) (fun _ => orientedSourceTagState_nonneg _ _) x.input_nonneg a
  change Hx.test (Hx.input a ⊗ₖ Hx.reference) = _ at h
  rw [h, funext (x.physicalBank_chart a), sourceUnreadBankInput_weight, Matrix.kronecker_smul]
  let Run := nativeSourceTagTapeTest (A := Live n) (Q := Tape r) (r*r) (fun _ => Qubits 9) _
    (nativeSourceTagTapeSplit (Qubits 9)) (x.response S) (Equiv.refl _) x.finish
  have hRun (ρ : Matrix (Chart n r 0) (Chart n r 0) ℂ) :
      Run ρ = x.finish (dependentChronologicalApply (fun k => Matrix (Chart n r k) (Chart n r k) ℂ) ρ (r*r)
        (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit _ i) (x.response S i))) :=
    nativeSourceTagTapeTest_apply (A := Live n) (Q := Tape r) (r*r) (fun _ => Qubits 9) _
      (nativeSourceTagTapeSplit (Qubits 9)) (x.response S) (Equiv.refl _) x.finish ρ
  rw [← hRun, map_smul, hRun]
  rfl

/-- The measured tag check on the original full report bounds the
accepted physical mass at each fixed record and copied orientation. -/
theorem checkedHistory_accepted_le (x : NativeSourceOrientationHistory H κ L n r I) :
    (x.checkedHistory S).accepted ≤
      (24 / 25 : ℝ) ^ (mggGraph r).disagreements S (x.orientation S) * (x.checkedHistory S).total :=
  (x.checkedHistory S).accepted_le

theorem checkedHistory_accepted_eq (x : NativeSourceOrientationHistory H κ L n r I) :
    (x.checkedHistory S).accepted = ∑ a : PairLabels r S,
      if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then
        checkedWeight r S * x.physicalMass S a else 0 := by
  unfold RSPTagPhysicalHistory.accepted
  apply Finset.sum_congr rfl
  intro a _
  rw [x.checkedHistory_eval_physical a]
  rfl

theorem checkedHistory_total_eq (x : NativeSourceOrientationHistory H κ L n r I) :
    (x.checkedHistory S).total = ∑ a : PairLabels r S, checkedWeight r S * x.physicalMass S a := by
  unfold RSPTagPhysicalHistory.total
  simp only [x.checkedHistory_eval_physical]

/-- Sum the original complete histories in any fixed later event, with
the original nonnegative defect weight on each history. -/
theorem checkedHistory_weighted {X : Type*} (x : X → NativeSourceOrientationHistory H κ L n r I)
    (t : ℝ) (history : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let α := (8-5*Real.sqrt 2)/2
    (∑ y ∈ history.filter (fun y => t ≤ tagMinority S ((x y).orientation S)), w y * ((x y).checkedHistory S).accepted) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ y ∈ history, w y * ((x y).checkedHistory S).total := by
  intro α
  have hα : 0 ≤ α := by
    have h : Real.sqrt 2 ≤ 8 / 5 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    dsimp only [α]
    linarith
  exact rspTagPhysicalHistory_weighted r S (fun y => (x y).checkedHistory S) α t hα
    (rspTagGraph_expands r) (fun v => (rspTagGraph_degree r v).le) history w hw

/-- On a fixed original raw history, the high-minority accepted
mass is bounded relative to the original unfiltered response, with
the copied flags summed out again. -/
theorem originalMass_highMinority_le (x : NativeSourceOrientationHistory H κ L n r I) (t : ℝ) :
    let α := (8-5*Real.sqrt 2)/2
    let X (s : Fin (r*r) → Bool) := { x with copied := s }
    let w := nativeSourceFixedOrientationWeight (defectOrdinals r S)
    (∑ s ∈ Finset.univ.filter (fun s => t ≤ tagMinority S ((X s).orientation S)),
      w * ∑ a : PairLabels r S,
        if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then
          checkedWeight r S * (X s).physicalMass S a else 0) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ a : PairLabels r S, checkedWeight r S * x.originalMass S a := by
  intro α X w
  have hw : 0 ≤ w := by
    unfold w nativeSourceFixedOrientationWeight
    apply Finset.prod_nonneg
    intro i _
    split <;> norm_num
  have h := checkedHistory_weighted (S := S) X t Finset.univ (fun _ => w) (fun _ => hw)
  have hSum : (∑ s, w * ∑ a : PairLabels r S, checkedWeight r S * (X s).physicalMass S a) =
      ∑ a : PairLabels r S, checkedWeight r S * x.originalMass S a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [originalMass_copiedOrientations x a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change w * (checkedWeight r S * (X s).physicalMass S a) =
      checkedWeight r S * (w * (X s).physicalMass S a)
    ring
  calc
    _ = ∑ s ∈ Finset.univ.filter (fun s => t ≤ tagMinority S ((X s).orientation S)),
        w * ((X s).checkedHistory S).accepted := by
      apply Finset.sum_congr rfl
      intro s _
      rw [checkedHistory_accepted_eq (S := S) (X s)]
    _ ≤ (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ s, w * ((X s).checkedHistory S).total := h
    _ = _ := by
      congr 1
      rw [← hSum]
      apply Finset.sum_congr rfl
      intro s _
      rw [checkedHistory_total_eq (S := S) (X s)]

/-- When the checked labels have a common finite-law weight, the same
relative bound applies to their original sum with the common factor
left to the surrounding experiment. -/
theorem originalMass_highMinority_label_sum_le (x : NativeSourceOrientationHistory H κ L n r I) (t : ℝ) :
    let α := (8-5*Real.sqrt 2)/2
    let X (s : Fin (r*r) → Bool) := { x with copied := s }
    let w := nativeSourceFixedOrientationWeight (defectOrdinals r S)
    (∑ s ∈ Finset.univ.filter (fun s => t ≤ tagMinority S ((X s).orientation S)),
      w * ∑ a : PairLabels r S,
        if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then (X s).physicalMass S a else 0) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ a : PairLabels r S, x.originalMass S a := by
  intro α X w
  let c := checkedWeight r S
  have h (a : PairLabels r S) (s : Fin (r*r) → Bool) :
      (if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then c * (X s).physicalMass S a else 0) =
      c * (if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then (X s).physicalMass S a else 0) := by
    split <;> simp only [mul_zero]
  have hBound := originalMass_highMinority_le (S := S) x t
  change (∑ s ∈ Finset.univ.filter (fun s => t ≤ tagMinority S ((X s).orientation S)),
    w * ∑ a : PairLabels r S,
      if rspTagReplyAccepted r (x.log.withCheckedTags r S a) x.report then
        c * (X s).physicalMass S a else 0) ≤
    (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ a : PairLabels r S, c * x.originalMass S a at hBound
  simp only [h, ← Finset.mul_sum, mul_left_comm w c] at hBound
  rw [← mul_left_comm c ((24 / 25 : ℝ) ^ (α * t - 8 * S.card))] at hBound
  apply (mul_le_mul_iff_of_pos_left (checkedWeight_pos r S)).mp
  simpa only [← Finset.mul_sum] using hBound

end NativeSourceOrientationHistory

end QSampVerif.HNTest.NativeLabel
