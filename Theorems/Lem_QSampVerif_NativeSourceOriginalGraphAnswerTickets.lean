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

/-- The physical unused first-reply table completes exactly the
pristine unused bits with the original marked unused replies. -/
theorem nativeSourceOriginalGraphUnusedAnswers_complete {S : QFHEScheme} {κ L r m N : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex r))
    (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) (hFit : m ≤ r*r) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hFull
    let addr := nativeSourceGraphPrefixAddresses hFit
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S κ L windows family),
    let index (j : Fin (r*r-m)) := order (addr (.inr j))
    let word (j : ↥unused) := nativeSourceLowActiveKeptLabel (family (index j.val)) (path.raw (index j.val)).2 0
    ∀ (active : Fin m → Bool) (free : {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool),
    let answer (i : Fin windows.before.length) := if hi : i.val < m then active ⟨i.val,hi⟩
      else nativeSourceGraphUnusedReply hFit marks free (order.symm i)
    let free' (j : {i : Fin (r*r-m) // i ∉ unused}) :=
      free ⟨j.val,by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    (fun j : Fin (r*r-m) => if family (index j) = none then answer (index j)
      else nativeSourceLowActiveKeptLabel (family (index j)) (path.raw (index j)).2 0) =
      nativeSourceComputationMarkedAnswers unused word free' := by
  intro windows order addr unused family hMarked path index word active free answer free'
  funext j
  have hIndex : m ≤ (index j).val := by
    change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hFit) (finSumFinEquiv (.inr j))))).val
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
    change m ≤ m+j.val
    omega
  have hm : (family (index j)).isSome = true ↔ addr (.inr j) ∈ marks := by
    rw [hMarked]
    exact Equiv.symm_apply_apply order (addr (.inr j)) ▸ Iff.rfl
  unfold nativeSourceComputationMarkedAnswers
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  by_cases hj : addr (.inr j) ∈ marks
  · have hMember : j ∈ unused := by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    have hSome := hm.mpr hj
    have hn : family (index j) ≠ none := by
      intro h
      rw [h] at hSome
      exact Bool.false_ne_true hSome
    rw [if_neg hn,dif_pos hMember]
  · have hMember : j ∉ unused := by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    have hn : family (index j) = none := by
      cases he : family (index j) with
      | none => rfl
      | some a => exact (hj (hm.mp (by simp only [he,Option.isSome_some]))).elim
    rw [if_pos hn,dif_neg hMember]
    change answer (index j) = free ⟨j,hj⟩
    unfold answer nativeSourceGraphUnusedReply
    rw [dif_neg (Nat.not_lt_of_ge hIndex)]
    change (match addr.symm (order.symm (order (addr (.inr j)))) with
      | .inl _ => false
      | .inr k => if h : addr (.inr k) ∉ marks then free ⟨k,h⟩ else false) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact dif_pos hj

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
