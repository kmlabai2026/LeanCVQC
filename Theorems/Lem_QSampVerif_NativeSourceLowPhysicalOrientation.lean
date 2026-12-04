import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches
import Theorems.Lem_QSampVerif_NativeSourceOrientationFinish

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

variable {r : ℕ} [NeZero r] {n : ℕ}

/-- At pristine sites the actual split private label table replays
the original native retained bank, including its computation label. -/
theorem NativeSourceOrientationHistory.labels_original {S : QFHEScheme} {κ L : ℕ}
    {I : Fin (r*r) → Type*}
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (v : RSPTagVertex r) (hv : v ∉ marks) (j : Fin 9) :
    let a := (rspCheckedTagAssignments r marks (rspTagPrivateLabel r x.log)).1
    let p := keptAtTagVertex r x.log x.kept v
    x.labels marks a v j = (p.axes j,p.label j) := by
  intro a p
  unfold NativeSourceOrientationHistory.labels
  rw [if_neg hv]
  refine Fin.cases rfl (fun i => ?_) j
  rw [Fin.cons_succ]
  rw [RSPAttemptLog.withCheckedTags_original r marks x.log]
  exact rspTagPrivateLabel_kept r x.log x.kept (v,i)

/-- Equip an original complete low-order native raw history with its
physical final test and its original checked Bell record. -/
noncomputable def nativeSourceLowPhysicalOrientationHistory (S : QFHEScheme) (κ L : ℕ)
    (first : ∀ i : Fin (r*r), RoundStep (nativeSourceWidth n i.val))
    (branch : ∀ i : Fin (r*r), NativeSourceLowKeptBranch S κ L (first i))
    (orientation : Fin (r*r) → Bool) (log : RSPAttemptLog) (report : Str) (kept : r*r ≤ log.retained.length)
    (input : Matrix (Qubits n) (Qubits n) ℂ) (hInput : 0 ≤ input)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (history : List NativeSourcePublicRecord) (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : (effect history).PosSemidef) :
    NativeSourceOrientationHistory S κ L n r (fun i => NativeSourceMarkedSideKrausIndex S κ L (first i)) where
  calls := fun i => (branch i).ideal
  defect := fun i => (branch i).marked
  copied := orientation
  log := log
  report := report
  kept := kept
  input := input
  input_nonneg := hInput
  finish := nativeSourceOrientationFinish n (r*r) effect history trailing
  finish_monotone := nativeSourceOrientationFinish_monotone n (r*r) effect history hEffect trailing

private theorem fixedIdealCall_label_self {S : QFHEScheme} {κ L n : ℕ}
    (J : NativeSourceFixedIdealCall S κ L n) (label : Fin 9 → Axis × Bool)
    (h : ∀ j, label j = (J.choice.axes j,J.label j)) : J.withLabels label = J := by
  have hfun : label = fun j => (J.choice.axes j,J.label j) := funext h
  rw [hfun]
  cases J
  rfl

/-- At the checked labels of a complete original raw history, the
orientation comparison observes exactly the original marked/ideal
chronology and the specified original trailing responses. -/
theorem nativeSourceLowPhysicalOrientationHistory_original {S : QFHEScheme} {κ L : ℕ}
    (first : ∀ i : Fin (r*r), RoundStep (nativeSourceWidth n i.val))
    (branch : ∀ i : Fin (r*r), NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin (r*r) → Option SourceDefectFamily) (active : ∀ i, (branch i).active = true)
    (marks : Finset (RSPTagVertex r))
    (hMarks : ∀ i, (family i).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks)
    (orientation : Fin (r*r) → Bool) (log : RSPAttemptLog) (report : Str) (kept : r*r ≤ log.retained.length)
    (input : Matrix (Qubits n) (Qubits n) ℂ) (hInput : 0 ≤ input)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (history : List NativeSourcePublicRecord) (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : (effect history).PosSemidef)
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hLabels :
      let x := nativeSourceLowPhysicalOrientationHistory S κ L first branch orientation log report kept
        input hInput trailing history effect hEffect
      ∀ i : Fin (r*r), (family i).isSome = false → ∀ j,
        x.labels marks a ((rspTagVertexOrder r).symm i) j = ((branch i).ideal.choice.axes j,(branch i).ideal.label j)) :
    let x := nativeSourceLowPhysicalOrientationHistory S κ L first branch orientation log report kept
      input hInput trailing history effect hEffect
    let V (k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ
    let ρ := dependentChronologicalApply V input (r*r) (fun i => (branch i).densityLinear (family i))
    x.originalMass marks a =
      nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * ρ * trailingᴴ)) := by
  intro x V ρ
  have hActive := nativeSourceLowKeptChronology_active first branch family input active
  let D := Finset.univ.filter (fun i => (family i).isSome)
  have hD : D = marks.map (rspTagVertexOrder r).toEmbedding := by
    ext i
    rw [Finset.mem_map]
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and,hMarks]
    constructor
    · intro h
      exact ⟨_,h,(rspTagVertexOrder r).apply_symm_apply i⟩
    · rintro ⟨v,hv,he⟩
      change rspTagVertexOrder r v = i at he
      rw [← he,Equiv.symm_apply_apply]
      exact hv
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i)
  have hLocal : nativeSourceFixedHistoryOriginalStep J D I x.defect =
      nativeSourceFixedHistoryOriginalStep (fun i => (branch i).ideal) D I (fun i => (branch i).marked) := by
    funext i
    by_cases hd : i ∈ D
    · simp only [nativeSourceFixedHistoryOriginalStep,hd,if_true,x,nativeSourceLowPhysicalOrientationHistory]
    · have hLow : (family i).isSome = false := Bool.eq_false_of_not_eq_true fun he =>
        hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      have hJ : J i = (branch i).ideal := fixedIdealCall_label_self _ _ (hLabels i hLow)
      simp only [nativeSourceFixedHistoryOriginalStep,hd,if_false,hJ]
  unfold NativeSourceOrientationHistory.originalMass
  change nativeSourceOrientationFinish n (r*r) effect history trailing
    (dependentChronologicalApply V input (r*r)
      (nativeSourceFixedHistoryOriginalStep J (marks.map (rspTagVertexOrder r).toEmbedding) I x.defect) ⊗ₖ _) = _
  rw [← hD,hLocal,← hActive,nativeSourceOrientationFinish_eval]

end QSampVerif.HNTest.NativeLabel
