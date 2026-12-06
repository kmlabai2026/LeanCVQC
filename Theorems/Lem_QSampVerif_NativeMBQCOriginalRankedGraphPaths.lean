import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphReference
import Theorems.Lem_QSampVerif_NativePacketOriginalPathRows
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMaskTape

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev W := NativeMeasuredWord

private def cipherHistoryFibers (R : ℕ → Type) (m : ℕ → ℕ) : (k count : ℕ) →
    (MBQCOriginalCopyChoices R k count × FutureUseMasks m k count) ≃ mbqcOriginalCoherentCipherHistory R m k count
  | _,0 => Equiv.prodUnique Unit Unit
  | k,count+1 =>
    ((Equiv.prodProdProdComm (R k) (MBQCOriginalCopyChoices R (k+1) count) (W (m k) × W (m k))
      (FutureUseMasks m (k+1) count)).trans ((Equiv.refl _).prodCongr (cipherHistoryFibers R m (k+1) count)))

private theorem cipherHistoryFibers_masks {R : ℕ → Type} {m : ℕ → ℕ}
    (k count : ℕ) (raw : MBQCOriginalCopyChoices R k count) (q : FutureUseMasks m k count) :
    ((cipherHistoryFibers R m k count) (raw,q)).masks m k count = q := by
  induction count generalizing k with
  | zero => cases q; rfl
  | succ count ih =>
    obtain ⟨a,raw⟩ := raw
    obtain ⟨b,q⟩ := q
    change (b,((cipherHistoryFibers R m (k+1) count) (raw,q)).masks m (k+1) count) = _
    exact congrArg (b,·) (ih (k+1) raw q)

private abbrev rawTable := @HNTest.RSPMBQCSharedReplay.mbqcOriginalCoherentCipherHistory.rawTable

private theorem cipherHistoryFibers_rawTable {R : ℕ → Type} {m : ℕ → ℕ} (fallback : ∀ j, R j)
    (k count : ℕ) (raw : MBQCOriginalCopyChoices R k count) (q : FutureUseMasks m k count) :
    rawTable m fallback k count ((cipherHistoryFibers R m k count) (raw,q)) =
      MBQCOriginalCopyChoices.table fallback k count raw := by
  induction count generalizing k with
  | zero => rfl
  | succ count ih =>
    obtain ⟨a,raw⟩ := raw
    obtain ⟨b,q⟩ := q
    funext j
    change (if he : k = j then he ▸ a else rawTable m fallback (k+1) count
      ((cipherHistoryFibers R m (k+1) count) (raw,q)) j) =
        (if he : k = j then he ▸ a else MBQCOriginalCopyChoices.table fallback (k+1) count raw j)
    rw [ih (k+1) raw q]

private theorem copyChoiceTable_ofFunction {D : ℕ → Type} (fallback data : ∀ j, D j) (k h : ℕ) :
    MBQCOriginalCopyChoices.table fallback k h (MBQCOriginalCopyChoices.ofFunction data k h) =
      fun j => if k ≤ j ∧ j < k+h then data j else fallback j := by
  induction h generalizing k with
  | zero =>
    funext j
    exact (if_neg (by omega)).symm
  | succ h ih =>
    funext j
    by_cases he : k = j
    · subst j
      simp only [MBQCOriginalCopyChoices.ofFunction,MBQCOriginalCopyChoices.table]
      exact (if_pos (by omega)).symm
    · simp only [MBQCOriginalCopyChoices.ofFunction,MBQCOriginalCopyChoices.table,dif_neg he,ih]
      exact if_congr (by omega) rfl rfl

namespace MBQCOriginalRankedGraphRecord

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

private def pathReplyArray (P : Prover) (start count : ℕ) :
    ((j : Fin count) → Raw P start j.val) ≃ ((j : Fin count) → Raw P start (0+j.val)) :=
  Equiv.piCongrRight fun i => Equiv.cast (congrArg (Raw P start) (Nat.zero_add i.val).symm)

private def pathReplyChoices (P : Prover) (start count : ℕ) :
    Path P start count ≃ MBQCOriginalCopyChoices (Raw P start) 0 count :=
  (nativePacketProverPathArray P start count).trans
    ((pathReplyArray P start count).trans (MBQCOriginalCopyChoices.ofArray (Raw P start) 0 count))

private theorem castDependentValue {D : ℕ → Type} (f : ∀ j, D j) {a b : ℕ} (h : a = b) :
    cast (congrArg D h) (f a) = f b := by
  subst b
  rfl

/-- Use the exact original raw prover path and every measured Pauli
word as the one chronological graph reference refinement. -/
def literalHistoryEquiv (r : MBQCOriginalRankedGraphRecord P p S cap start) :
    (Path P start r.count × FutureUseMasks r.width 0 r.count) ≃ r.Hist :=
  ((pathReplyChoices P start r.count).prodCongr (Equiv.refl _)).trans (cipherHistoryFibers (Raw P start) r.width 0 r.count)

/-- The record attached to a literal original path and measured
Pauli history uses the same original edge and terminal raw replies. -/
def onPath (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (a : Path P start r.count) (q : FutureUseMasks r.width 0 r.count) (t : r.Tail) :
    MBQCOriginalRankedGraphRecord P p S cap start :=
  r.onHistory (r.literalHistoryEquiv (a,q)) t

theorem onPath_raw (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (a : Path P start r.count) (q : FutureUseMasks r.width 0 r.count) (t : r.Tail) :
    (r.onPath a q t).raw = nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start r.count a []) := by
  let literal := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start r.count a [])
  let A := MBQCOriginalCopyChoices.ofArray (Raw P start) 0 r.count
  have hLiteral : pathReplyChoices P start r.count a =
      MBQCOriginalCopyChoices.ofFunction literal 0 r.count := by
    rw [← MBQCOriginalCopyChoices.ofArray_ofFunction literal]
    change A ((pathReplyArray P start r.count) (nativePacketProverPathArray P start r.count a)) =
      A (fun j => literal (0+j.val))
    apply congrArg A
    funext j
    have hj : literal j.val = nativePacketProverPathArray P start r.count a j :=
      nativePacketLiteralRaw_eq_proverPathArray P (fun _ => []) start r.count [] a j
    exact (congrArg (cast (congrArg (Raw P start) (Nat.zero_add j.val).symm)) hj.symm).trans
      (castDependentValue literal (Nat.zero_add j.val).symm)
  let fallback : ∀ j, Raw P start j := fun _ _ => false
  change rawTable r.width fallback 0 r.count ((cipherHistoryFibers (Raw P start) r.width 0 r.count)
    (pathReplyChoices P start r.count a,q)) = literal
  rw [cipherHistoryFibers_rawTable,hLiteral,copyChoiceTable_ofFunction]
  funext j
  by_cases hj : j < r.count
  · rw [if_pos ⟨Nat.zero_le j,by simpa only [Nat.zero_add] using hj⟩]
  · rw [if_neg (by omega : ¬ (0 ≤ j ∧ j < 0+r.count))]
    exact (nativePacketLiteralRaw_eq_zero_of_ge P (fun _ => []) start r.count [] a j (Nat.le_of_not_gt hj)).symm

theorem onPath_pauli (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (a : Path P start r.count) (q : FutureUseMasks r.width 0 r.count) (t : r.Tail) :
    (r.onPath a q t).masks = q := by
  unfold onPath
  rw [onHistory_masks]
  exact cipherHistoryFibers_masks 0 r.count (pathReplyChoices P start r.count a) q

/-- Reindex the complete graph reference sum as the original prover
path sum followed by the exact measured Pauli tape and terminal
path from the original selected Fourier readout. -/
theorem onHistory_sum_paths (r : MBQCOriginalRankedGraphRecord P p S cap start)
    {Y : Type*} [AddCommMonoid Y] (val : MBQCOriginalRankedGraphRecord P p S cap start → Y) :
    (∑ f : r.Hist, ∑ t : r.Tail, val (r.onHistory f t)) =
      ∑ a : Path P start r.count, ∑ q : FutureUseMasks r.width 0 r.count, ∑ t : r.Tail, val (r.onPath a q t) := by
  rw [← r.literalHistoryEquiv.sum_comp (fun f => ∑ t : r.Tail, val (r.onHistory f t)),Fintype.sum_prod_type]
  rfl

end MBQCOriginalRankedGraphRecord

end

end QSampVerif
