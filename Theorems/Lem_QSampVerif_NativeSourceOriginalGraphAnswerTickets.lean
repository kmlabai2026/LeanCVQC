import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalPristineAssignment

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open NativeMeasurement
open scoped Classical

/-- Reconstruct the untouched first replies beyond the graph prefix
from the original free spectator word. The marked replies are already
fixed by the raw source record. -/
noncomputable def nativeSourceGraphUnusedReply {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    ({j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool) → RSPTagVertex r → Bool :=
  fun unused v =>
    let addr := nativeSourceGraphPrefixAddresses hFit
    match addr.symm v with
    | .inl _ => false
    | .inr j => if h : addr (.inr j) ∉ marks then unused ⟨j,h⟩ else false

/-- The first-reply word of the physical ticket refill agrees with
the exact canonical pristine assignment at every unmarked source site. -/
theorem nativeSourceOriginalGraphAnswerTickets_pristine {r m N : ℕ} [NeZero r]
    (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let order := nativeSourcePristineRetainedOrder pick hFull
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    ∀ (word : ↥marked → Bool) (comp : NativeSourcePristineSite r marks → Bool),
    let active (j : {i : Fin m // i ∉ marked}) :=
      (E comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let answer (i : Fin (rspSourceKeepWindows pick (r*r) N).before.length) :=
      if hi : i.val < m then nativeSourceComputationMarkedAnswers marked word active ⟨i.val,hi⟩
        else nativeSourceGraphUnusedReply hFit marks (E comp).2 (order.symm i)
    ∀ v : NativeSourcePristineSite r marks, answer (order v.val) = comp v := by
  intro addr order marked E word comp active answer v
  obtain ⟨j,hj⟩ := addr.surjective v.val
  cases j with
  | inl j =>
    have hMiss : j ∉ marked := by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and,hj] using v.property
    have hPos : (order v.val).val = j.val := by
      change (rspTagVertexOrder r v.val).val = j.val
      rw [← hj,nativeSourceGraphPrefixAddresses_active]
      rfl
    have hLt : (order v.val).val < m := hPos.symm ▸ j.isLt
    unfold answer
    rw [dif_pos hLt]
    have hJ : (⟨(order v.val).val,hLt⟩ : Fin m) = j := Fin.ext hPos
    rw [hJ]
    unfold nativeSourceComputationMarkedAnswers
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg hMiss]
    change (E comp).1 _ = comp v
    exact (nativeSourceOriginalGraphPristineAnswerEquiv_active hFit marks comp _).trans (congrArg comp (Subtype.ext hj))
  | inr j =>
    have hPos : (order v.val).val = m+j.val := by
      change (rspTagVertexOrder r v.val).val = m+j.val
      rw [← hj]
      change (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hFit) _))).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hNo : ¬ (order v.val).val < m := by rw [hPos]; omega
    have hMiss : addr (.inr j) ∉ marks := hj.symm ▸ v.property
    unfold answer nativeSourceGraphUnusedReply
    rw [dif_neg hNo,order.symm_apply_apply,← hj]
    change (match addr.symm (addr (.inr j)) with
      | .inl _ => false
      | .inr k => if h : addr (.inr k) ∉ marks then (E comp).2 ⟨k,h⟩ else false) = _
    rw [addr.symm_apply_apply]
    simp only [dif_pos hMiss]
    exact (nativeSourceOriginalGraphPristineAnswerEquiv_unused hFit marks comp ⟨j,hMiss⟩).trans
      (congrArg comp (Subtype.ext hj))

/-- The fixed active marked word read from the original shared raw
cell supplies exactly the compatibility checks of graph reticketing.
The unmarked entries reproduce the canonical pristine first word. -/
theorem nativeSourceOriginalGraphAnswerTickets_raw {S : QFHEScheme} {κ L r m N : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex r))
    (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (hSlot : m ≤ (rspSourceKeepWindows pick (r*r) N).before.length) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hFit := hSlot.trans hFull.le
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S κ L windows family)
      (comp : NativeSourcePristineSite r marks → Bool),
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot)) (path.raw (j.val.castLE hSlot)).2 0
    let active (j : {i : Fin m // i ∉ marked}) :=
      (E comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let reply := nativeSourceComputationMarkedAnswers marked word active
    let unused (i : Fin windows.before.length) := nativeSourceGraphUnusedReply hFit marks (E comp).2 (order.symm i)
    let answer (i : Fin windows.before.length) := if hi : i.val < m then reply ⟨i.val,hi⟩ else unused i
    (∀ v : NativeSourcePristineSite r marks, answer (order v.val) = comp v) ∧
      (∀ j : Fin m, let i := j.castLE hSlot; (family i).isSome = true →
        nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0 = reply j) := by
  intro windows order hFit addr marked E family hMarked path comp word active reply unused answer
  refine ⟨nativeSourceOriginalGraphAnswerTickets_pristine pick hFull hFit marks word comp, ?_⟩
  intro j i hj
  have hAddr : order.symm i = addr (.inl j) := by
    apply order.injective
    rw [order.apply_symm_apply]
    apply Fin.ext
    change j.val = (rspTagVertexOrder r (addr (.inl j))).val
    rw [show addr = nativeSourceGraphPrefixAddresses hFit from rfl,nativeSourceGraphPrefixAddresses_active]
    rfl
  have hMem : j ∈ marked := by
    have h := (hMarked i).mp hj
    rw [hAddr] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  unfold reply nativeSourceComputationMarkedAnswers
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos hMem]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
