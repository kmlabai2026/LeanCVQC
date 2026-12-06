import Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw
import Theorems.Lem_QSampVerif_ProtocolTargetOrderTape

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout HNTest.NativeMeasurement
open scoped Classical

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev jobCoinSlot (depth : ℕ) (k : PreparationTreeKind) : PreparationCoinSlot :=
  ⟨1,k.copies depth,k.copies depth⟩

private def preparationSlotTableHead (first : PreparationCoinSlot) (xs : List PreparationCoinSlot)
    (F : PreparationCoinSlot → Type) :
    ((i : Fin (first::xs).length) → F ((first::xs)[i])) ≃ (F first × ((i : Fin xs.length) → F (xs[i]))) where
  toFun f := (f 0,fun i => f i.succ)
  invFun y := Fin.cons (α := fun i : Fin (xs.length+1) => F ((first::xs)[i])) y.1 y.2
  left_inv f := by
    funext i
    cases i using Fin.cases <;> rfl
  right_inv y := rfl

private def preparationMappedSlotFields {A : Type} (make : A → PreparationCoinSlot) (xs : List A)
    (F : PreparationCoinSlot → Type) :
    ((j : Fin (xs.map make).length) → F (xs.map make)[j]) ≃ ((j : Fin xs.length) → F (make xs[j])) where
  toFun f j := Equiv.cast (congrArg F (List.getElem_map ..))
    (f ⟨j.val,by simpa only [List.length_map] using j.isLt⟩)
  invFun f j := (Equiv.cast (congrArg F (List.getElem_map ..))).symm
    (f ⟨j.val,by simpa only [List.length_map] using j.isLt⟩)
  left_inv f := by
    funext j
    exact Equiv.symm_apply_apply (Equiv.cast (congrArg F (List.getElem_map ..))) _
  right_inv f := by
    funext j
    exact Equiv.apply_symm_apply (Equiv.cast (congrArg F (List.getElem_map ..))) _

private def preparationRankFields (lam : ℕ) (C : TargetCircuit) (F : PreparationCoinSlot → Type) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first : PreparationCoinSlot := ⟨0,3*7^Nat.clog 3 (μ^3),0⟩
    let slots := protocolPreparationCoinSlots lam C
    ((i : Fin slots.length) → F slots[i]) ≃
      (F first × ((j : Fin (protocolPreparationJobs lam C).length) →
        F (jobCoinSlot depth (protocolPreparationJobs lam C)[j]))) := by
  intro μ depth first slots
  let js := protocolPreparationJobs lam C
  let tail := js.map (jobCoinSlot depth)
  let tails : ((j : Fin tail.length) → F tail[j]) ≃ ((j : Fin js.length) → F (jobCoinSlot depth js[j])) :=
    preparationMappedSlotFields (jobCoinSlot depth) js F
  exact (preparationSlotTableHead first tail F).trans ((Equiv.refl _).prodCongr tails)

/-- The literal exact slot coins consist of one order bit per
original job, independent of the corresponding color words. -/
def protocolPreparationExactCoinFields (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let jobs := protocolPreparationJobs lam C
    PreparationExactCoins (protocolPreparationCoinSlots lam C) ≃
      ((Qubits 0 × Qubits 0) × ((Fin jobs.length → Bool) ×
        ((j : Fin jobs.length) → Qubits (jobs[j].copies depth)))) := by
  intro μ depth jobs
  let split (j : Fin jobs.length) : (jobCoinSlot depth jobs[j]).Exact ≃ Bool × Qubits (jobs[j].copies depth) :=
    (Equiv.funUnique (Fin 1) Bool).prodCongr (Equiv.refl _)
  let independent : ((j : Fin jobs.length) → Bool × Qubits (jobs[j].copies depth)) ≃
      ((Fin jobs.length → Bool) × ((j : Fin jobs.length) → Qubits (jobs[j].copies depth))) :=
    ⟨fun a => (fun j => (a j).1,fun j => (a j).2),fun a j => (a.1 j,a.2 j),
      by intro a; funext j; exact Prod.eta _,fun a => Prod.eta _⟩
  exact (preparationRankFields lam C PreparationCoinSlot.Exact).trans
    ((Equiv.refl _).prodCongr ((Equiv.piCongrRight split).trans independent))

/-- The shared code permutation and each original run's independent
priority permutation are the separate decoded rank coordinates. -/
def protocolPreparationPermutationFields (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let v := Nat.clog 3 (μ^3)
    let jobs := protocolPreparationJobs lam C
    PreparationPermutations (protocolPreparationCoinSlots lam C) ≃
      (Equiv.Perm (Fin (3*7^v)) × ((j : Fin jobs.length) → Equiv.Perm (Fin (jobs[j].copies depth)))) :=
  preparationRankFields lam C PreparationCoinSlot.Order

/-- The verifier's one shared code permutation is the first independent
permutation coordinate of the encoded exact rank experiment. -/
theorem protocolPreparationPermutationFields_encoded (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots),
      protocolPrivatePermutation lam C earlier.length (earlier++List.ofFn (encodePreparationCoins slots bits exactBits π)) =
        (protocolPreparationPermutationFields lam C π).1 := by
  intro slots bits exactBits π
  have h := protocolPreparationCoinSlots_permutation lam C earlier (encodePreparationCoins slots bits exactBits π)
  rw [decodePreparationCoins_encode] at h
  exact h

private abbrev OtherJobs (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (protocolPreparationJobs lam C).length // j ∉ Set.range (targetCCZOrderJob lam C)}

/-- The target CCZ order bits are an independent subarray of the
decoded job bits. Its complement retains the exact order bits on
all other preparation jobs. -/
noncomputable def protocolTargetDecodedOrderFields (lam : ℕ) (C : TargetCircuit) :
    (Fin (protocolPreparationJobs lam C).length → Bool) ≃
      (((TargetCCZIndex lam C × Fin 3) → Bool) × (OtherJobs lam C → Bool)) :=
  let e := targetCCZOrderJob lam C
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  (Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem protocolTargetDecodedOrderFields_read (lam : ℕ) (C : TargetCircuit)
    (order : Fin (protocolPreparationJobs lam C).length → Bool) (i : TargetCCZIndex lam C) (g : Fin 3) :
    (protocolTargetDecodedOrderFields lam C order).1 (i,g) = order (targetCCZOrderJob lam C (i,g)) := rfl

private theorem exact_cast_first {s t : PreparationCoinSlot} (h : s = t) (g : s.Exact × s.Order) :
    (h ▸ g : t.Exact × t.Order).1 = Equiv.cast (congrArg PreparationCoinSlot.Exact h) g.1 := by
  cases h
  rfl

/-- On the original contiguous word the verifier's order table reads
exactly the order component of each decoded job's private bits. -/
theorem protocolPreparationExactCoinFields_order (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let jobs := protocolPreparationJobs lam C
    ∀ (seed : Qubits (slots.map (fun s => s.width bits)).sum) (j : Fin jobs.length),
      (protocolDistillationOrderTable lam C earlier.length (earlier++List.ofFn seed)).getD j.val false =
        (protocolPreparationExactCoinFields lam C (decodePreparationCoins slots bits seed).1).2.1 j := by
  intro slots bits jobs seed j
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let k := jobs[j]
  let site : Fin slots.length := ⟨j.val+1,by
    simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
    exact Nat.succ_lt_succ j.isLt⟩
  let s := jobCoinSlot depth k
  have hSlot : slots[site] = s := by
    change (⟨0,3*7^Nat.clog 3 (μ^3),0⟩ :: jobs.map (jobCoinSlot depth))[j.val+1] = s
    rw [List.getElem_cons_succ,List.getElem_map]
    rfl
  let first : Fin s.before := ⟨0,by exact Nat.zero_lt_one⟩
  let word : Qubits (s.width bits) := congrArg (fun S : PreparationCoinSlot => S.width bits) hSlot ▸
    preparationSlotWords slots bits seed site
  obtain ⟨hWord,hDecode⟩ := protocolPreparationCoinSlots_runWord lam C earlier seed j
  have hWord' : (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn word) := hWord
  have hFirst : (List.ofFn word).getD 0 false = (s.decode bits word).1.1 first :=
    (preparationRunTapeFromWord_decoded k depth bits word).1
  unfold protocolDistillationOrderTable
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,hWord',Option.map_some,Option.getD_some,hFirst]
  have hStored : (s.decode bits word).1 = Equiv.cast (congrArg PreparationCoinSlot.Exact hSlot)
      ((decodePreparationCoins slots bits seed).1 site) :=
    (congrArg Prod.fst hDecode).trans (exact_cast_first hSlot _)
  exact (congrArg (fun u : s.Exact => u.1 first) hStored).trans (by rfl)

/-- Target CCZ requests read the genuine independent order coordinates
of the exact decoded rank experiment. -/
theorem protocolTargetDecodedOrderFields_encoded_read (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots)
      (i : TargetCCZIndex lam C) (g : Fin 3),
      let tape := earlier++List.ofFn (encodePreparationCoins slots bits exactBits π)
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C earlier.length tape) g =
      (protocolTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C exactBits).2.1).1 (i,g) := by
  intro slots bits exactBits π i g tape
  let j := targetCCZOrderJob lam C (i,g)
  unfold targetCCZSecretOrder
  change (protocolDistillationOrderTable lam C earlier.length tape).getD j.val false = _
  rw [protocolTargetDecodedOrderFields_read]
  have h := protocolPreparationExactCoinFields_order lam C earlier (encodePreparationCoins slots bits exactBits π) j
  rw [decodePreparationCoins_encode] at h
  exact h

end QSampVerif
