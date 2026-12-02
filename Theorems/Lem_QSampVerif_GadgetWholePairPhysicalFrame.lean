import Theorems.Lem_QSampVerif_GadgetWholePairNormalization

set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v

private abbrev HSlot (m : ℕ) (targetH : Bool) :=
  { k : GadgetSlot m // gadgetSlotIsH targetH k = true }

private abbrev PhysicalX {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (targetH : Bool) :=
  { j : Fin w // gadgetPublicPattern layout targetH j = true }

private theorem physicalX_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (j : PhysicalX layout targetH) :
    (layout.symm j.1).1.2 = 1 ∧ gadgetSlotIsH targetH (layout.symm j.1).1.1 = true := by
  simpa [gadgetPublicPattern, gadgetEndpointUsesX] using j.2

private theorem activeSlot_coordinate_true {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (h : HSlot m targetH) (q : Fin (Block v)) :
    gadgetPublicPattern layout targetH (layout ((h.1,1),q)) = true := by
  simp [gadgetPublicPattern, gadgetEndpointUsesX, h.2]

private def activeCoordinates {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) : PhysicalX layout targetH ≃ HSlot m targetH × Fin (Block v) where
  toFun j := (⟨(layout.symm j.1).1.1, (physicalX_endpoint layout targetH j).2⟩, (layout.symm j.1).2)
  invFun p := ⟨layout ((p.1.1, 1), p.2), activeSlot_coordinate_true layout targetH p.1 p.2⟩
  left_inv j := by
    apply Subtype.ext
    change layout (((layout.symm j.1).1.1, 1), (layout.symm j.1).2) = j.1
    rw [← (physicalX_endpoint layout targetH j).1]
    exact layout.apply_symm_apply _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (layout.symm (layout ((p.1.1, 1), p.2))).1.1 = p.1.1
      rw [Equiv.symm_apply_apply]
    · change (layout.symm (layout ((p.1.1, 1), p.2))).2 = p.2
      rw [Equiv.symm_apply_apply]

private noncomputable def activeWords {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) : Word (Fintype.card (PhysicalX layout targetH)) ≃ (HSlot m targetH → Word (Block v)) :=
  let e := (Fintype.equivFin (PhysicalX layout targetH)).symm.trans (activeCoordinates layout targetH)
  (Equiv.arrowCongr e (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (HSlot m targetH) (Fin (Block v)) (ZMod 2))

private theorem activeWord_projection {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (x : Word w) (s : HSlot m targetH) (j : Fin (Block v)) :
    activeWords layout targetH ((publicFrameSplit (gadgetPublicPattern layout targetH) x).2) s j =
      x (layout ((s.1,1),j)) := by
  let e := Fintype.equivFin (PhysicalX layout targetH)
  let t : PhysicalX layout targetH := (activeCoordinates layout targetH).symm (s, j)
  change x (e.symm (e t)).1 = x (layout ((s.1,1),j))
  rw [Equiv.symm_apply_apply]
  rfl

private theorem replace_unmarked {w : ℕ} (pattern : Fin w → Bool) (x : Word w)
    (u : Word (Fintype.card { j // pattern j = true })) (j : Fin w) (h : pattern j = false) :
    (publicFrameSplit pattern).symm ((publicFrameSplit pattern x).1, u) j = x j := by
  simp [publicFrameSplit, h]

private theorem replace_active {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (x : Word w) (u : Word (Fintype.card (PhysicalX layout targetH)))
    (s : HSlot m targetH) (j : Fin (Block v)) :
    (publicFrameSplit (gadgetPublicPattern layout targetH)).symm
      ((publicFrameSplit (gadgetPublicPattern layout targetH) x).1, u) (layout ((s.1,1),j)) =
        activeWords layout targetH u s j := by
  have h := activeSlot_coordinate_true layout targetH s j
  have he : (activeCoordinates layout targetH).symm (s, j) =
      ⟨layout ((s.1, 1), j), h⟩ := rfl
  change _ = u ((Fintype.equivFin (PhysicalX layout targetH)) ((activeCoordinates layout targetH).symm (s,j)))
  rw [he]
  simp [publicFrameSplit, h]

private theorem slotCoordinate_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (slot : GadgetSlot m) (side : Fin 2) (j : Fin (Block v)) :
    gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side, j)) =
      layout (gadgetEndpointLayout secret (slot, side),j) := by
  let e : Fin 2 × Fin (Block v) ≃ Fin (2 * Block v) := finProdFinEquiv
  change layout (gadgetEndpointLayout secret (slot, (e.symm (e (side,j))).1), (e.symm (e (side,j))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem slotRead_endpoint {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret : Bool) (x : Word w) (slot : GadgetSlot m) (side : Fin 2) (j : Fin (Block v)) :
    pairBlock (gadgetSlotRead layout secret slot x) side j =
      x (layout (gadgetEndpointLayout secret (slot, side),j)) := by
  change x (gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side, j))) = _
  rw [slotCoordinate_endpoint]

private theorem endpoint_second_fixed {m : ℕ} (secret : Bool) (slot : GadgetSlot m) :
    gadgetEndpointLayout secret (slot, 1) = (slot, 1) := by
  rcases slot with ⟨b, layer, track, i⟩
  rfl

private theorem unmarked_slot_replace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (x : Word w) (u : Word (Fintype.card (PhysicalX layout targetH)))
    (slot : GadgetSlot m) (h : ¬ gadgetSlotIsH targetH slot = true) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    gadgetSlotRead layout secret slot (e.symm ((e x).1,u)) = gadgetSlotRead layout secret slot x := by
  dsimp only
  funext i
  obtain ⟨⟨side,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).surjective i
  have hFalse : gadgetEndpointUsesX targetH (slot,side) = false := by
    simp [gadgetEndpointUsesX, h]
  change _ = x (gadgetSlotCoordinates layout secret (slot, finProdFinEquiv (side,j)))
  exact replace_unmarked _ x u _ ((gadgetPublicPattern_slot_coordinate layout secret targetH slot side j).trans hFalse)

private theorem marked_slot_replace {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (x : Word w) (u : Word (Fintype.card (PhysicalX layout targetH)))
    (slot : HSlot m targetH) :
    let e := publicFrameSplit (gadgetPublicPattern layout targetH)
    gadgetSlotRead layout secret slot.1 (e.symm ((e x).1,u)) =
      pairJoin ![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, activeWords layout targetH u slot] := by
  dsimp only
  funext i
  obtain ⟨⟨side,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).surjective i
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  change e.symm ((e x).1,u) (gadgetSlotCoordinates layout secret (slot.1, finProdFinEquiv (side,j))) = _
  have hRight : pairJoin ![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, activeWords layout targetH u slot]
      (finProdFinEquiv (side,j)) =
      (![pairBlock (gadgetSlotRead layout secret slot.1 x) 0, activeWords layout targetH u slot] : Fin 2 → Word (Block v))
        side j := by
    exact congrFun (pairBlock_pairJoin _ side) j
  rw [hRight]
  fin_cases side
  · have hFalse : gadgetEndpointUsesX targetH (slot.1,0) = false := rfl
    exact replace_unmarked _ x u _ ((gadgetPublicPattern_slot_coordinate layout secret targetH _ _ _).trans hFalse)
  · rw [slotCoordinate_endpoint]
    change e.symm ((e x).1, u) (layout (gadgetEndpointLayout secret (slot.1, (1 : Fin 2)),j)) =
      activeWords layout targetH u slot j
    rw [endpoint_second_fixed]
    exact replace_active layout targetH x u slot j

/-- Physical gadget-pair input before changing the basis on its public
Hadamard second endpoints. -/
noncomputable def gadgetWholePairPhysicalAmplitudes {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w) (secret targetH : Bool) (x : Word w) : ℂ :=
  ∏ s : GadgetSlot m,
    if gadgetSlotIsH targetH s then trapHadamardAmplitudes v (gadgetSlotRead layout secret s x)
    else trapPairAmplitudes v false (gadgetSlotRead layout secret s x)

private abbrev BellSlot (m : ℕ) (targetH : Bool) :=
  { k : GadgetSlot m // ¬ gadgetSlotIsH targetH k = true }

private theorem product_split_slots {m : ℕ} (targetH : Bool) (f : GadgetSlot m → ℂ) :
    (∏ j, f j) = (∏ j : HSlot m targetH, f j.1) * ∏ j : BellSlot m targetH, f j.1 := by
  rw [← Equiv.prod_comp (Equiv.sumCompl (fun j : GadgetSlot m => gadgetSlotIsH targetH j = true)) f,
    Fintype.prod_sum_type]
  rfl

private theorem sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) :
    PauliBinary.sign (∑ j, f j) = ∏ j, PauliBinary.sign (f j) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, PauliBinary.sign_add, ih]

private theorem activeDotProduct {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (targetH : Bool) (x u : Word (Fintype.card (PhysicalX layout targetH))) :
    x ⬝ᵥ u = ∑ s : HSlot m targetH, activeWords layout targetH x s ⬝ᵥ activeWords layout targetH u s := by
  let e := (Fintype.equivFin (PhysicalX layout targetH)).symm.trans (activeCoordinates layout targetH)
  unfold dotProduct
  rw [← Equiv.sum_comp e.symm (fun j => x j * u j), Fintype.sum_prod_type]
  rfl

/-- Applying the public partial Hadamard to the actual tensor of privately
paired Bell and Hadamard slots yields the exact common-frame CSS amplitudes. -/
theorem gadgetWholePairPhysical_to_common {v m w : ℕ} (layout : GadgetEndpoint m × Fin (Block v) ≃ Fin w)
    (secret targetH : Bool) (x : Word w) :
    mixedSingleWalsh (publicFrameSplit (gadgetPublicPattern layout targetH))
      (gadgetWholePairPhysicalAmplitudes layout secret targetH) x =
        gadgetWholePairAmplitudes layout secret targetH x := by
  classical
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  let U := activeWords layout targetH
  let A := HSlot m targetH
  let slots := fun s => gadgetSlotRead layout secret s x
  let c := ∏ j : BellSlot m targetH, trapPairAmplitudes v false (slots j.1)
  let f := fun (j : HSlot m targetH) (u : Word (Block v)) =>
    PauliBinary.sign (pairBlock (slots j.1) 1 ⬝ᵥ u) *
      trapHadamardAmplitudes v (pairJoin ![pairBlock (slots j.1) 0, u])
  have hWords (j : HSlot m targetH) : U (e x).2 j = pairBlock (slots j.1) 1 := by
    funext k
    change activeWords layout targetH ((publicFrameSplit (gadgetPublicPattern layout targetH) x).2) j k =
      pairBlock (gadgetSlotRead layout secret j.1 x) 1 k
    rw [activeWord_projection, slotRead_endpoint, endpoint_second_fixed]
  have hTerm (u : Word (Fintype.card (PhysicalX layout targetH))) :
      PauliBinary.sign ((e x).2 ⬝ᵥ u) *
        gadgetWholePairPhysicalAmplitudes layout secret targetH (e.symm ((e x).1, u)) =
      (∏ j : HSlot m targetH, f j (U u j)) * c := by
    have hDot := activeDotProduct layout targetH (e x).2 u
    change (e x).2 ⬝ᵥ u = ∑ j : HSlot m targetH, U (e x).2 j ⬝ᵥ U u j at hDot
    rw [hDot, sign_sum_slots]
    simp only [hWords]
    unfold gadgetWholePairPhysicalAmplitudes
    rw [product_split_slots targetH]
    have hA (j : HSlot m targetH) :
        (if gadgetSlotIsH targetH j.1 then
          trapHadamardAmplitudes v (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))
         else trapPairAmplitudes v false (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))) =
        trapHadamardAmplitudes v (pairJoin ![pairBlock (slots j.1) 0, U u j]) := by
      rw [if_pos j.2]
      exact congrArg (trapHadamardAmplitudes v) (marked_slot_replace layout secret targetH x u j)
    have hB (j : BellSlot m targetH) :
        (if gadgetSlotIsH targetH j.1 then
          trapHadamardAmplitudes v (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))
         else trapPairAmplitudes v false (gadgetSlotRead layout secret j.1 (e.symm ((e x).1, u)))) =
        trapPairAmplitudes v false (slots j.1) := by
      rw [if_neg j.2]
      exact congrArg (trapPairAmplitudes v false) (unmarked_slot_replace layout secret targetH x u j.1 j.2)
    simp only [hA, hB, c, f, Finset.prod_mul_distrib, mul_assoc]
  have hGoal : gadgetWholePairAmplitudes layout secret targetH x =
      (∏ j : HSlot m targetH, plusTrapAmplitude (Block v) * ∑ u : Word (Block v), f j u) * c := by
    unfold gadgetWholePairAmplitudes
    rw [product_split_slots targetH]
    have hA (j : HSlot m targetH) :
        gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH j.1) (slots j.1) =
          plusTrapAmplitude (Block v) * ∑ u : Word (Block v), f j u := by
      rw [j.2]
      rfl
    have hB (j : BellSlot m targetH) :
        gadgetSlotFrameAmplitudes v (gadgetSlotIsH targetH j.1) (slots j.1) =
          trapPairAmplitudes v false (slots j.1) := by
      unfold gadgetSlotFrameAmplitudes
      rw [if_neg j.2]
    simp only [hA, hB, c, slots]
  have hCard : Fintype.card (PhysicalX layout targetH) = Block v * Fintype.card (HSlot m targetH) := by
    rw [Fintype.card_congr (activeCoordinates layout targetH), Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hScale : plusTrapAmplitude (Fintype.card (PhysicalX layout targetH)) =
      ∏ _ : HSlot m targetH, plusTrapAmplitude (Block v) := by
    rw [Finset.prod_const, Finset.card_univ]
    simp only [plusTrapAmplitude, hCard, pow_mul]
  change plusTrapAmplitude (Fintype.card (PhysicalX layout targetH)) *
    (∑ u : Word (Fintype.card (PhysicalX layout targetH)),
      PauliBinary.sign ((e x).2 ⬝ᵥ u) *
        gadgetWholePairPhysicalAmplitudes layout secret targetH (e.symm ((e x).1,u))) = _
  simp only [hTerm, ← Finset.sum_mul]
  rw [Equiv.sum_comp U (fun u => ∏ j : HSlot m targetH, f j (u j)), ← Fintype.prod_sum f, hScale,
    ← mul_assoc, ← Finset.prod_mul_distrib, hGoal]

end QSampVerif.Distillation
