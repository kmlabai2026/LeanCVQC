import Theorems.Lem_QSampVerif_ProtocolNativeDecodedOrderFields
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedTrapLayout
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev height (lam : ℕ) (C : TargetCircuit) := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
private abbrev copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (depth lam C)
private abbrev Slots (lam : ℕ) (C : TargetCircuit) := protocolPreparationCoinSlots lam C
private abbrev Private (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (Slots lam C) × PreparationPermutations (Slots lam C)

private abbrev Fiber (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :=
  Equiv.Perm (Fin (copies lam C j)) × Qubits (copies lam C j)

/-- Everything held fixed while changing one original preparation
job's rank and color table, including all physical order bits and
the shared code permutation. -/
abbrev OriginalRankedJobBackground (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :=
  (Qubits 0 × Qubits 0) × ((Jobs lam C → Bool) ×
    (Equiv.Perm (Fin (3*7^height lam C)) ×
      ((i : {i : Jobs lam C // i ≠ j}) → Equiv.Perm (Fin (copies lam C i.val))) ×
      ((i : {i : Jobs lam C // i ≠ j}) → Qubits (copies lam C i.val))))

/-- Separate exactly one physical job's fresh ranks and colors from
the original decoded private roster. The order bit remains fixed. -/
def originalRankedJobFiber (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) :
    Private lam C ≃ (OriginalRankedJobBackground lam C j × Fiber lam C j) := by
  let E := protocolPreparationExactCoinFields lam C
  let R := protocolPreparationPermutationFields lam C
  let color := Equiv.piSplitAt j (fun i => Qubits (copies lam C i))
  let rank := Equiv.piSplitAt j (fun i => Equiv.Perm (Fin (copies lam C i)))
  let split := (E.trans ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr color))).prodCongr
    (R.trans ((Equiv.refl _).prodCongr rank))
  exact split.trans
    { toFun := fun ⟨⟨extra,order,c,cs⟩,π,k,ks⟩ => ( (extra,order,π,ks,cs),(k,c))
      invFun := fun ⟨⟨extra,order,π,ks,cs⟩,k,c⟩ => ((extra,order,c,cs),π,k,ks)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The complete decoded roster average is the literal common
background average followed by this job's independent rank and
color average. -/
theorem originalRankedJobFiber_average (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C)
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (read : Private lam C → Y) :
    let E := originalRankedJobFiber lam C j
    (Fintype.card (Private lam C) : ℂ)⁻¹ • (∑ x : Private lam C, read x) =
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℂ)⁻¹ •
        ∑ y : OriginalRankedJobBackground lam C j,
          ((copies lam C j).factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin (copies lam C j)),
            ((2 : ℂ)^(copies lam C j))⁻¹ • ∑ c : Qubits (copies lam C j), read (E.symm (y,k,c)) := by
  intro E
  have h := nativeMBQCUniform_reindex_split E read (fun x b => read (E.symm (x,b))) (fun _ _ => rfl)
  refine h.trans ?_
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro y _
  let J := Equiv.Perm (Fin (copies lam C j))
  let K := Qubits (copies lam C j)
  change (Fintype.card (J × K) : ℂ)⁻¹ • ∑ w : J × K, read (E.symm (y,w)) = _
  have hLocal := nativeMBQCUniform_reindex_split (Equiv.refl (J × K)) (fun w => read (E.symm (y,w)))
    (fun k c => read (E.symm (y,k,c))) (fun _ _ => rfl)
  have hJ : Fintype.card J = (copies lam C j).factorial := by
    change Fintype.card (Equiv.Perm (Fin (copies lam C j))) = _
    rw [Fintype.card_perm,Fintype.card_fin]
  have hK : Fintype.card K = 2^(copies lam C j) := by
    change Fintype.card (Fin (copies lam C j) → Bool) = _
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  simpa only [hJ,hK,Nat.cast_pow,Nat.cast_ofNat] using hLocal

private theorem encodeSlot_cast {s t : PreparationCoinSlot} (h : s = t) (bits : ℕ) (e : s.Exact) (k : s.Order) :
    (congrArg (fun u => u.width bits) h ▸ s.encode bits e k : Qubits (t.width bits)) =
      t.encode bits (Equiv.cast (congrArg PreparationCoinSlot.Exact h) e) (Equiv.cast (congrArg PreparationCoinSlot.Order h) k) := by
  subst t
  rfl

/-- The original controller reads each job's encoded order, color and
rank fields at its literal roster slot. -/
theorem protocolPreparationRunTapes_encodedField (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (x : Private lam C) (j : Jobs lam C) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let seed := encodePreparationCoins (Slots lam C) bits x.1 x.2
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    let slot : PreparationCoinSlot := ⟨1,copies lam C j,copies lam C j⟩
    (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn (slot.encode bits ((fun _ => e.2.1 j),e.2.2 j) (a.2 j))) := by
  intro bits seed e a slot
  let s := Slots lam C
  let i : Fin s.length := ⟨j.val+1,by
    simp only [s,protocolPreparationCoinSlots,List.length_cons,List.length_map]
    exact Nat.succ_lt_succ j.isLt⟩
  have hSlot : s[i] = slot := by
    change (⟨0,3*7^height lam C,0⟩ :: (protocolPreparationJobs lam C).map
      (fun k => (⟨1,k.copies (depth lam C),k.copies (depth lam C)⟩ : PreparationCoinSlot)))[j.val+1] = slot
    rw [List.getElem_cons_succ,List.getElem_map]
    rfl
  let w : Qubits (slot.width bits) := congrArg (fun u => u.width bits) hSlot ▸ preparationSlotWords s bits seed i
  have hw : (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn w) := (protocolPreparationCoinSlots_runWord lam C earlier seed j).1
  have hEnc : preparationSlotWords s bits seed i = s[i].encode bits (x.1 i) (x.2 i) := by
    unfold seed encodePreparationCoins
    change (preparationSlotWords s bits) ((preparationSlotWords s bits).symm
      (fun i => s[i].encode bits (x.1 i) (x.2 i))) i = _
    rw [Equiv.apply_symm_apply]
  have hE : Equiv.cast (congrArg PreparationCoinSlot.Exact hSlot) (x.1 i) = ((fun _ => e.2.1 j),e.2.2 j) := by
    apply Prod.ext
    · funext t
      have ht : t = 0 := Subsingleton.elim _ _
      subst t
      rfl
    · rfl
  have hA : Equiv.cast (congrArg PreparationCoinSlot.Order hSlot) (x.2 i) = a.2 j := rfl
  have hW : w = slot.encode bits ((fun _ => e.2.1 j),e.2.2 j) (a.2 j) := by
    unfold w
    rw [hEnc,encodeSlot_cast hSlot bits,hE,hA]
  exact hw.trans (congrArg (some ∘ List.ofFn) hW)

private theorem originalRankedJobFiber_apply (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C)
    (x : Private lam C) :
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    originalRankedJobFiber lam C j x =
      ((e.1,e.2.1,a.1,(fun i : {i : Jobs lam C // i ≠ j} => a.2 i.val),(fun i : {i : Jobs lam C // i ≠ j} => e.2.2 i.val)),
        a.2 j,e.2.2 j) := rfl

/-- Installing the isolated job fiber leaves every other decoded rank
and color, the order table and the shared code permutation unchanged. -/
theorem originalRankedJobFiber_fields (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C)
    (background : OriginalRankedJobBackground lam C j)
    (k : Equiv.Perm (Fin (copies lam C j))) (c : Qubits (copies lam C j)) :
    let x := (originalRankedJobFiber lam C j).symm (background,k,c)
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    e.2.1 = background.2.1 ∧ a.1 = background.2.2.1 ∧ e.2.2 j = c ∧ a.2 j = k ∧
      (∀ i : {i : Jobs lam C // i ≠ j}, e.2.2 i.val = background.2.2.2.2 i ∧ a.2 i.val = background.2.2.2.1 i) := by
  intro x e a
  have h := (originalRankedJobFiber_apply lam C j x).symm.trans
    ((originalRankedJobFiber lam C j).apply_symm_apply (background,k,c))
  refine ⟨congrArg (fun u => u.1.2.1) h,congrArg (fun u => u.1.2.2.1) h,
    congrArg (fun u => u.2.2) h,congrArg (fun u => u.2.1) h,?_⟩
  intro i
  exact ⟨congrArg (fun u => u.1.2.2.2.2 i) h,congrArg (fun u => u.1.2.2.2.1 i) h⟩

/-- While the chosen original job's rank and colors vary, its compiled
physical copy block is the exact ranked run between the same earlier
and later original copy plans. -/
theorem originalRankedJobFiber_plans (lam : ℕ) (C : TargetCircuit) (earlier : Str) (j : Jobs lam C)
    (background : OriginalRankedJobBackground lam C j)
    (baseRank : Equiv.Perm (Fin (copies lam C j))) (baseColor : Qubits (copies lam C j)) :
    let jobs := protocolPreparationJobs lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let v := height lam C
    let d := depth lam C
    let π := background.2.2.1
    let tape (k : Equiv.Perm (Fin (copies lam C j))) (c : Qubits (copies lam C j)) :=
      let x := (originalRankedJobFiber lam C j).symm (background,k,c)
      earlier++List.ofFn (encodePreparationCoins (Slots lam C) bits x.1 x.2)
    let t := protocolPreparationRunTapes lam C earlier.length (tape baseRank baseColor)
    let before := preparationRosterPlans v d bits π (jobs.take j.val) (t.take j.val)
    let after := preparationRosterPlans v d bits π (jobs.drop (j.val+1)) (t.drop (j.val+1))
    ∀ (k : Equiv.Perm (Fin (copies lam C j))) (c : Qubits (copies lam C j)),
    protocolRosterPlansFromTape lam C earlier.length (tape k c) =
      originalRankedPreparationPlans jobs[j] v d bits π before after (background.2.1 j) k c := by
  intro jobs bits v d π tape t before after k c
  let E := originalRankedJobFiber lam C j
  let x := E.symm (background,k,c)
  let base := E.symm (background,baseRank,baseColor)
  let this := protocolPreparationRunTapes lam C earlier.length (tape k c)
  let s : PreparationCoinSlot := ⟨1,copies lam C j,copies lam C j⟩
  let word := List.ofFn (s.encode bits ((fun _ => background.2.1 j),c) k)
  obtain ⟨hOrder,hPerm,hColor,hRank,hAway⟩ := originalRankedJobFiber_fields lam C j background k c
  obtain ⟨hOldOrder,_,_,_,hOldAway⟩ := originalRankedJobFiber_fields lam C j background baseRank baseColor
  have hT : t.length = jobs.length := protocolPreparationRunTapes_length lam C earlier.length (tape baseRank baseColor)
  have hThis : this.length = jobs.length := protocolPreparationRunTapes_length lam C earlier.length (tape k c)
  have hAt : this[j.val]? = some word := by
    have h := protocolPreparationRunTapes_encodedField lam C earlier x j
    dsimp only at h
    rw [hOrder,hColor,hRank] at h
    exact h
  have hOutside (i : Jobs lam C) (hi : i ≠ j) : this[i.val]? = t[i.val]? := by
    have hNew := protocolPreparationRunTapes_encodedField lam C earlier x i
    have hOld := protocolPreparationRunTapes_encodedField lam C earlier base i
    dsimp only at hNew hOld
    rw [hOrder,(hAway ⟨i,hi⟩).1,(hAway ⟨i,hi⟩).2] at hNew
    rw [hOldOrder,(hOldAway ⟨i,hi⟩).1,(hOldAway ⟨i,hi⟩).2] at hOld
    exact hNew.trans hOld.symm
  have hSet : this = t.set j.val word := by
    apply List.ext_getElem?
    intro i
    by_cases hj : i = j.val
    · subst i
      rw [hAt,List.getElem?_set_self (hT.symm ▸ j.isLt)]
    · rw [List.getElem?_set_ne (Ne.symm hj)]
      by_cases hi : i < jobs.length
      · exact hOutside ⟨i,hi⟩ (fun h => hj (congrArg Fin.val h))
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have hJobs : jobs = jobs.take j.val ++ jobs[j] :: jobs.drop (j.val+1) := by
    have hDrop : jobs.drop j.val = jobs[j] :: jobs.drop (j.val+1) :=
      List.drop_eq_getElem_cons j.isLt
    exact (List.take_append_drop j.val jobs).symm.trans (congrArg (jobs.take j.val ++ ·) hDrop)
  have hTapes : this = t.take j.val ++ word :: t.drop (j.val+1) := by
    rw [hSet,List.set_eq_take_append_cons_drop,if_pos (hT.symm ▸ j.isLt)]
  have hCode : protocolPrivatePermutation lam C earlier.length (tape k c) = π :=
    (protocolPreparationPermutationFields_encoded lam C earlier x.1 x.2).trans hPerm
  have hBefore : (jobs.take j.val).length = (t.take j.val).length := by
    simp only [List.length_take,hT]
  have hRoster : protocolRosterPlansFromTape lam C earlier.length (tape k c) =
      preparationRosterPlans v d bits π jobs this := by
    change preparationRosterPlans v d bits (protocolPrivatePermutation lam C earlier.length (tape k c)) jobs this = _
    rw [hCode]
  refine hRoster.trans ?_
  have hOne := preparationRosterPlans_oneRun jobs[j] v d bits π (jobs.take j.val) (jobs.drop (j.val+1))
    (t.take j.val) (t.drop (j.val+1)) hBefore (background.2.1 j) k c
  exact (congrArg₂ (preparationRosterPlans v d bits π) hJobs hTapes).trans hOne

end

end QSampVerif.HNTest.NativeMeasurement
