import Theorems.Lem_QSampVerif_NativeSourcePristineComputationCells
import Theorems.Lem_QSampVerif_NativeSourceLowComputationReplies

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- The original canonical low-source fold and the graph replay refill
the same pristine first answers on a common physical raw cell. The
private checked and unchecked tag coordinates remain the original ones. -/
theorem nativeSourcePristineComputationCell_refill {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (leftRequest rightRequest : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (left right : NativeSourcePristineSite r marks → Bool) (answer : Fin windows.before.length → Bool),
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor leftRequest
      family hMarked raw tail outside unchecked checked left
    let q := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor rightRequest
      family hMarked raw tail outside unchecked checked right
    (∀ v : NativeSourcePristineSite r marks, answer (order v.val) = right v) →
    p.withFreshLabels q.request (p.computationReplies answer) = q := by
  intro windows first next e order family hMarked raw tail outside unchecked checked left right answer p q hAnswer
  let chart := nativeSourcePristineLabelEquiv r marks
  let fill := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked
  let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  let privateChoice (w : NativeSourcePristineSite r marks → Bool) := chart.symm ((checked,unchecked),w)
  let fresh (w : NativeSourcePristineSite r marks → Bool) := fill.symm (fun v => (privateChoice w v).2)
  have hP : split p.raw = (raw,fresh left) := split.apply_symm_apply _
  have hOld (v : NativeSourcePristineSite r marks) (hNone : family (order v.val) = none) :
      nativeSourceLowActiveKeptLabel (family (order v.val)) (p.raw (order v.val)).2 = (privateChoice left v).2 := by
    have hId : p.withFreshLabels p.request (fresh left) = p := by
      unfold NativeSourceLowFixedPath.withFreshLabels
      change {p with raw := split.symm ((split p.raw).1,fresh left)} = p
      rw [hP]
      rfl
    have hRead := p.withFreshLabels_raw_label p.request (fresh left) (order v.val) hNone
    rw [hId] at hRead
    exact hRead.trans (nativeSourceLowFreshLabelsPristineOfOrder_fill marks order family hMarked
      (fun z => (privateChoice left z).2) v hNone)
  have hFresh : p.computationReplies answer = fresh right := by
    apply fill.injective
    rw [show fresh right = fill.symm (fun v => (privateChoice right v).2) from rfl,fill.apply_symm_apply]
    funext v
    have hNone : family (order v.val) = none := by
      have hNo : ¬ (family (order v.val)).isSome = true := fun h => v.property (by
        simpa only [Equiv.symm_apply_apply] using (hMarked (order v.val)).mp h)
      cases hf : family (order v.val) with
      | none => rfl
      | some f => exact False.elim (hNo (by rw [hf]; rfl))
    rw [show fill = nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked from rfl,
      nativeSourceLowFreshLabelsPristineOfOrder_read marks order family hMarked _ v hNone]
    simp only [NativeSourceLowFixedPath.computationReplies,dif_pos hNone,cast_cast,cast_eq,hOld v hNone,hAnswer v]
    have hAgree := nativeSourcePristineLabelEquiv_comp_resample r marks checked unchecked left right
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (hAgree.2.2.2 v).symm
    · exact hAgree.2.1 v k
  unfold NativeSourceLowFixedPath.withFreshLabels
  change {p with request := q.request, raw := split.symm ((split p.raw).1,p.computationReplies answer)} = q
  rw [hP,hFresh]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
