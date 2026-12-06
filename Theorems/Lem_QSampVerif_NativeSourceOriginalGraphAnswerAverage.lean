import Theorems.Lem_QSampVerif_NativeSourcePristineLabelSum
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationPadRegroup

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

/-- The original graph uses the first source addresses in chronological
order. The free first replies split at the end of this prefix, keeping
marked replies in the separate original raw record. -/
def nativeSourceOriginalGraphPristineAnswerEquiv {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    (NativeSourcePristineSite r marks → Bool) ≃
      ({i : Fin m // addr (.inl i) ∉ marks} → Bool) × ({j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool) := by
  intro addr
  let source := addr.subtypeEquivOfSubtype (p := fun v => v ∉ marks)
  let split := source.symm.trans (Equiv.subtypeSum (p := fun v => addr v ∉ marks))
  exact (Equiv.arrowCongr split (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem nativeSourceOriginalGraphPristineAnswerEquiv_active {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin m // nativeSourceGraphPrefixAddresses hFit (.inl i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).1 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inl i.val),i.property⟩ := rfl

theorem nativeSourceOriginalGraphPristineAnswerEquiv_unused {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin (r*r-m) // nativeSourceGraphPrefixAddresses hFit (.inr i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).2 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inr i.val),i.property⟩ := rfl

/-- Each raw source cell averages its active pristine answers and the
unused pristine answers using independent original uniform words. -/
theorem nativeSourceOriginalGraphPristineAnswer_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r))
    (read : (NativeSourcePristineSite r marks → Bool) → Y) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let A := {i : Fin m // addr (.inl i) ∉ marks} → Bool
    let U := {i : Fin (r*r-m) // addr (.inr i) ∉ marks} → Bool
    (Fintype.card (NativeSourcePristineSite r marks → Bool) : ℂ)⁻¹ • ∑ word, read word =
      (Fintype.card A : ℂ)⁻¹ • ∑ active : A,
        (Fintype.card U : ℂ)⁻¹ • ∑ unused : U, read (E.symm (active,unused)) := by
  intro addr E A U
  exact nativeMBQCUniform_reindex_split E read (fun a u => read (E.symm (a,u))) (fun _ _ => rfl)

/-- The marked replies inside and beyond the original graph prefix
partition the specified source defects. -/
theorem nativeSourceOriginalGraphMarkedReplies_card {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    active.card + unused.card = marks.card := by
  intro addr active unused
  let E := addr.subtypeEquivOfSubtype (p := fun v => v ∈ marks)
  let F := Equiv.subtypeSum (p := fun v => addr v ∈ marks)
  let L : ↥active ≃ {i : Fin m // addr (.inl i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  let R : ↥unused ≃ {i : Fin (r*r-m) // addr (.inr i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]
  have h := Fintype.card_congr ((L.sumCongr R).trans (F.symm.trans E))
  simpa only [Fintype.card_sum,Fintype.card_coe] using h

/-- Jointly average the original graph first axes, complete pristine
first word, and original graph pad tape. The marked first replies impose
their exact indicator on the uniform graph key table. The unused
pristine word remains independent of the graph keys. -/
theorem nativeSourceOriginalGraphComputation_seedAverage {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (mode : Fin m → Bool) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let C := NativeSourcePristineSite r marks → Bool
    let U := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    ∀ (word : ↥marked → Bool) (read : (Fin m → Key) → U → Y),
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let active (c : C) (j : {j : Fin m // j ∉ marked}) := (F c).1 ⟨j.val,by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let tickets (axis : Fin m → Qubits 2) (comp : C) (pads : Fin m → Qubits 4) :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pads j)
    (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹ • ∑ axis : Fin m → Qubits 2,
      (Fintype.card C : ℂ)⁻¹ • ∑ comp : C,
        (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹ • ∑ pads : Fin m → Qubits 4,
          read (G (tickets axis comp pads)).1 (F comp).2 =
    (2 : ℂ)^marked.card • ((Fintype.card U : ℂ)⁻¹ • ∑ unused : U,
      (Fintype.card (Fin m → Key) : ℂ)⁻¹ • ∑ key : Fin m → Key,
        if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then
          read key unused else 0) := by
  intro addr marked C U word read F G active tickets
  let A := {j : Fin m // j ∉ marked} → Bool
  let Ax := Fin m → Qubits 2
  let Pad := Fin m → Qubits 4
  let A₀ := {j : Fin m // addr (.inl j) ∉ marks} → Bool
  let EP : {j : Fin m // j ∉ marked} ≃ {j : Fin m // addr (.inl j) ∉ marks} :=
    Equiv.subtypeEquivRight fun j => by simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
  let EA : A₀ ≃ A := Equiv.arrowCongr EP.symm (Equiv.refl Bool)
  let mean (axis : Ax) (a : A) (unused : U) := (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
    read (G (fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word a j),pad j))).1 unused
  have hRead (axis : Ax) (x : A₀) (y : U) :
      ((Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
        read (G (tickets axis (F.symm (x,y)) pad)).1 (F (F.symm (x,y))).2) = mean axis (EA x) y := by
    have hActive : active (F.symm (x,y)) = EA x := by
      funext j
      change (F (F.symm (x,y))).1 (EP j) = x (EP j)
      rw [F.apply_symm_apply]
    simp only [tickets,mean,F.apply_symm_apply,hActive]
  have hReindex (axis : Ax) :
      (Fintype.card C : ℂ)⁻¹ • ∑ comp : C, (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
        read (G (tickets axis comp pad)).1 (F comp).2 =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card U : ℂ)⁻¹ • ∑ unused : U, mean axis a unused := by
    have h := nativeSourceOriginalGraphPristineAnswer_average hFit marks (fun c : C =>
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, read (G (tickets axis c pad)).1 (F c).2)
    refine h.trans ?_
    change (Fintype.card A₀ : ℂ)⁻¹ • ∑ x : A₀, (Fintype.card U : ℂ)⁻¹ • ∑ y : U,
      ((Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, read (G (tickets axis (F.symm (x,y)) pad)).1 (F (F.symm (x,y))).2) = _
    simp only [hRead,Fintype.card_congr EA]
    exact congrArg (((Fintype.card A : ℂ)⁻¹) • ·) (EA.sum_comp (fun a => (Fintype.card U : ℂ)⁻¹ • ∑ y, mean axis a y))
  let wA := (Fintype.card Ax : ℂ)⁻¹
  let wB := (Fintype.card A : ℂ)⁻¹
  let wU := (Fintype.card U : ℂ)⁻¹
  have hSwap : wA • (∑ axis : Ax, wB • ∑ a : A, wU • ∑ u : U, mean axis a u) =
      wU • ∑ u : U, wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [show wA*(wB*wU) = wU*(wA*wB) by ring]
    apply congrArg ((wU*(wA*wB)) • ·)
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset U))]
    exact Finset.sum_comm
  let keys (u : U) := (Fintype.card (Fin m → Key) : ℂ)⁻¹ • ∑ key : Fin m → Key,
    if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then read key u else 0
  have hKeys (u : U) : (wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u) = (2 : ℂ)^marked.card • keys u := by
    have h := nativeSourceComputationKeyTableRegroup_markedKeyAverage mode marked word (fun key => read key u)
    dsimp only at h
    simpa only [wA,wB,mean,keys,Ax,A,Pad,G] using h
  calc
    _ = wA • ∑ axis : Ax, wB • ∑ a : A, wU • ∑ u : U, mean axis a u :=
      congrArg (wA • ·) (Finset.sum_congr rfl (fun axis _ => hReindex axis))
    _ = wU • ∑ u : U, wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u := hSwap
    _ = wU • ∑ u : U, (2 : ℂ)^marked.card • keys u :=
      congrArg (wU • ·) (Finset.sum_congr rfl (fun u _ => hKeys u))
    _ = _ := by rw [← Finset.smul_sum,smul_comm wU]

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
