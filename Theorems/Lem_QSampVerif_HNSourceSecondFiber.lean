import Theorems.Lem_QSampVerif_HNSourceScheduleFirst

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev sourceReferenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- Physical suffix positions reserved by the layout for shared references
remain unused. The references themselves live in the first bank. -/
def secondUnusedSuffix (d : RoundBounds) (capacity : ℕ) (x : Qubits (scheduleWidth A d capacity)) : Prop :=
  ∀ i : Fin (secondCoreWidth capacity), sourceReferenceSlot capacity i → x (Fin.natAdd (d.width A) i) = false

def secondReferenceWire (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) :
    Fin d.source.k ↪ Fin (secondCoreWidth capacity) :=
  (Fin.castLEEmb (show d.source.k ≤ secondBodyWidth by change d.source.k ≤ 22; omega)).trans
    (bodyWire secondBodyWidth (questionWires capacity))

theorem secondBank_full_reference (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) (i : Fin d.source.k) :
    secondBank A d capacity hK.ge (secondReferenceWire d capacity hK i) =
      firstBank A d capacity (d.reference A i) := by
  let j : Fin 11 := Fin.cast hK i
  have h := secondBank_reference A d capacity hK.ge j
  have hL : secondReferenceWire d capacity hK i =
      bodyWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb (by decide : 11 ≤ secondBodyWidth) j) :=
    Fin.ext rfl
  have hR : referenceBank A d capacity hK.ge j = firstBank A d capacity (d.reference A i) := Fin.ext rfl
  rwa [← hL, hR] at h

theorem secondBank_external (d : RoundBounds) (capacity : ℕ) (hK : 11 ≤ d.source.k)
    (i : Fin (secondCoreWidth capacity)) (hi : ¬sourceReferenceSlot capacity i) :
    secondBank A d capacity hK i = Fin.natAdd (d.width A) i := dif_neg hi

theorem secondReferenceSlot_index (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
    ∃ r, secondReferenceWire d capacity hK r = i := by
  let j : Fin d.source.k := ⟨i.val - questionWires capacity, by have h := hi.2; omega⟩
  refine ⟨j, Fin.ext ?_⟩
  change questionWires capacity + (i.val - questionWires capacity) = i.val
  have h := hi.1
  omega

theorem secondBank_firstFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) (y : Qubits (secondCoreWidth capacity)) :
    Steane.replaceBits (secondBank A d capacity hK.ge) x y ∘ firstBank A d capacity =
      Steane.replaceBits (d.reference A) (x ∘ firstBank A d capacity) (y ∘ secondReferenceWire d capacity hK) := by
  let l := firstBank A d capacity
  let r := secondBank A d capacity hK.ge
  let p := secondReferenceWire d capacity hK
  funext i
  change Steane.replaceBits r x y (l i) =
    Steane.replaceBits (d.reference A) (x ∘ l) (y ∘ p) i
  by_cases hi : ∃ j, d.reference A j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [← secondBank_full_reference A d capacity hK j, Steane.replaceBits_inside, Steane.replaceBits_inside]
    rfl
  · rw [Steane.replaceBits_outside _ _ _ _ hi]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    by_cases hRef : sourceReferenceSlot capacity j
    · obtain ⟨k, rfl⟩ := secondReferenceSlot_index d capacity hK j hRef
      change secondBank A d capacity hK.ge (p k) = l i at hj
      rw [secondBank_full_reference A d capacity hK] at hj
      exact hi ⟨k, l.injective hj⟩
    · have hv := congrArg Fin.val ((secondBank_external A d capacity hK.ge j hRef).symm.trans hj)
      change d.width A + j.val = i.val at hv
      have hi := i.isLt
      omega

theorem secondBank_off_unusedSuffix (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
    ¬∃ j, secondBank A d capacity hK.ge j = Fin.natAdd (d.width A) i := by
  rintro ⟨j, hj⟩
  by_cases hRef : sourceReferenceSlot capacity j
  · obtain ⟨k, rfl⟩ := secondReferenceSlot_index d capacity hK j hRef
    rw [secondBank_full_reference A d capacity hK] at hj
    have hv := congrArg Fin.val hj
    change (d.reference A k).val = d.width A + i.val at hv
    have h := (d.reference A k).isLt
    omega
  · have hv := (Fin.natAddEmb (d.width A)).injective
      ((secondBank_external A d capacity hK.ge j hRef).symm.trans hj)
    exact hRef (hv.symm ▸ hi)

theorem secondBank_suffixFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) (y : Qubits (secondCoreWidth capacity)) :
    freshSuffix A d capacity (Steane.replaceBits (secondBank A d capacity hK.ge) x y) ↔
      secondUnusedSuffix A d capacity x ∧
        (∀ i, ¬sourceReferenceSlot capacity i → y i = false) := by
  let r := secondBank A d capacity hK.ge
  have hReserved (i : Fin (secondCoreWidth capacity)) (hi : sourceReferenceSlot capacity i) :
      Steane.replaceBits r x y (Fin.natAdd (d.width A) i) = x (Fin.natAdd (d.width A) i) :=
    Steane.replaceBits_outside _ _ _ _ (secondBank_off_unusedSuffix A d capacity hK i hi)
  have hFresh (i : Fin (secondCoreWidth capacity)) (hi : ¬sourceReferenceSlot capacity i) :
      Steane.replaceBits r x y (Fin.natAdd (d.width A) i) = y i := by
    rw [← secondBank_external A d capacity hK.ge i hi, Steane.replaceBits_inside]
  constructor
  · exact fun h => ⟨fun i hi => (hReserved i hi).symm.trans (h i),
      fun i hi => (hFresh i hi).symm.trans (h i)⟩
  · rintro ⟨h₁, h₂⟩ i
    by_cases hi : sourceReferenceSlot capacity i
    · exact (hReserved i hi).trans (h₁ i hi)
    · exact (hFresh i hi).trans (h₂ i hi)

theorem secondCore_zero_off_reference (capacity : ℕ) (y : Qubits (secondCoreWidth capacity)) :
    (∀ i, ¬sourceReferenceSlot capacity i → y i = false) ↔
      (y ∘ selectorWire secondBodyWidth (questionWires capacity) = fun _ => false) ∧
      (∀ i, y (cleanWire secondBodyWidth (questionWires capacity) i) = false) ∧
      (∀ i : Fin secondBodyWidth, 11 ≤ i.val → y (bodyWire secondBodyWidth (questionWires capacity) i) = false) := by
  have hSel (i : Fin (questionWires capacity)) :
      ¬sourceReferenceSlot capacity (selectorWire secondBodyWidth (questionWires capacity) i) := by
    intro hi
    exact (Nat.not_le_of_lt i.isLt) hi.1
  have hClean (i : Fin (questionWires capacity)) :
      ¬sourceReferenceSlot capacity (cleanWire secondBodyWidth (questionWires capacity) i) := by
    intro hi
    have hv := hi.2
    change questionWires capacity + secondBodyWidth + i.val < questionWires capacity + 11 at hv
    change questionWires capacity + 22 + i.val < questionWires capacity + 11 at hv
    omega
  have hBody (i : Fin secondBodyWidth) :
      ¬sourceReferenceSlot capacity (bodyWire secondBodyWidth (questionWires capacity) i) ↔ 11 ≤ i.val := by
    change ¬ (questionWires capacity ≤ questionWires capacity + i.val ∧
      questionWires capacity + i.val < questionWires capacity + 11) ↔ _
    omega
  constructor
  · intro h
    exact ⟨funext fun i => h _ (hSel i), fun i => h _ (hClean i), fun i hi => h _ ((hBody i).mpr hi)⟩
  · rintro ⟨hs, hc, hb⟩ i hi
    rcases selector_body_clean_cover secondBodyWidth (questionWires capacity) i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun hs j
    · exact hb j ((hBody j).mp hi)
    · exact hc j

end

end QSampVerif.HNTest.NativeMeasurement
