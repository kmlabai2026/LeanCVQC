import Theorems.Lem_QSampVerif_NativeSourceTicketSchedule

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

def MarkFamilySlot.fairWires {bits n : ℕ} (L : MarkFamilySlot bits n) : (Fin bits ⊕ Fin bits) ↪ Fin n where
  toFun := Sum.elim (markTicketWires bits L.mark) L.family.ticketWires
  inj' := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl ((markTicketWires bits L.mark).injective h)
    · exact (L.familyOffMark 0 _ _ h.symm).elim
    · exact (L.familyOffMark 0 _ _ h).elim
    · exact congrArg Sum.inr (L.family.ticketWires.injective h)

theorem MarkFamilySlot.tickets_eq_fairWires {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) :
    L.tickets x = (ticketEquiv bits (fun j => x (L.fairWires (.inl j))),
      ticketEquiv bits (fun j => x (L.fairWires (.inr j)))) := by
  have h (w : Fin (3*(bits+1)+3) ↪ Fin n) :
      readTicket bits w x = ticketEquiv bits (fun j => x (w ⟨j.val,by omega⟩)) := by
    have hBits : (fun j : Fin bits => restrictBasis w x j.val) =
        fun j => x (w ⟨j.val,by omega⟩) := by
      funext j
      have hj : j.val < 3*(bits+1)+3 := by omega
      simp only [restrictBasis,dif_pos hj]
    exact congrArg (ticketOfBits bits) hBits
  exact congrArg₂ Prod.mk (h L.mark) (h (L.family.comp 0))

theorem MarkFamilySlot.fairWires_read_eq {bits n : ℕ} (L : MarkFamilySlot bits n)
    {x y : Qubits n} (h : L.tickets x = L.tickets y) : x ∘ L.fairWires = y ∘ L.fairWires := by
  rw [L.tickets_eq_fairWires x,L.tickets_eq_fairWires y] at h
  have hm := (ticketEquiv bits).injective (congrArg Prod.fst h)
  have hf := (ticketEquiv bits).injective (congrArg Prod.snd h)
  funext j
  cases j with
  | inl j => exact congrFun hm j
  | inr j => exact congrFun hf j

private theorem MarkFamilySlot.markScratch_off {bits n : ℕ} (L : MarkFamilySlot bits n)
    (j : Fin (3*(bits+1)+3)) (hj : bits ≤ j.val) : L.mark j ∉ Set.range L.fairWires := by
  rintro ⟨i,hi⟩
  cases i with
  | inl i => exact markTicket_aux_off bits L.mark j hj ⟨i,hi⟩
  | inr i => exact L.familyOffMark 0 _ j hi

private theorem MarkFamilySlot.familyScratch_off {bits n : ℕ} (L : MarkFamilySlot bits n)
    (i : Fin 121) (j : Fin (3*(bits+1)+3)) (hj : bits ≤ j.val) :
    L.family.comp i j ∉ Set.range L.fairWires := by
  rintro ⟨a,ha⟩
  cases a with
  | inl a => exact L.familyOffMark i j _ ha.symm
  | inr a => exact L.family.ticketWires_off_comparatorScratch i j hj ⟨a,ha⟩

/-- Every comparator workspace used to load the same pair of fair
tickets starts blank when the other allocated coordinates are zero. -/
theorem MarkFamilySlot.ready_of_blank {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n)
    (hBlank : ∀ j, j ∉ Set.range L.fairWires → x j = false) : L.ready x := by
  have hMarkZero : L.zero ∉ Set.range L.fairWires := by
    rintro ⟨a,ha⟩
    cases a with
    | inl a => exact L.zeroOff _ ha
    | inr a => exact L.markZeroOffFamily 0 _ ha
  have hFamilyZero : L.family.zero ∉ Set.range L.fairWires := by
    rintro ⟨a,ha⟩
    cases a with
    | inl a => exact L.familyZeroOffMark _ ha
    | inr a => exact L.family.zeroOff 0 _ ha
  have hMark (j : ℕ) (hj : bits ≤ j) : restrictBasis L.mark x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (L.markScratch_off _ hj)
    · rfl
  have hFamily (i : Fin 121) (j : ℕ) (hj : bits ≤ j) : restrictBasis (L.family.comp i) x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (L.familyScratch_off i _ hj)
    · rfl
  exact ⟨hBlank _ hMarkZero,hBlank _ hFamilyZero,hMark bits le_rfl,fun j hj _ => hMark j (by omega),
    fun i => hFamily i bits le_rfl,fun i j hj _ => hFamily i j (by omega)⟩

private theorem markedTicket_fair_in_slot {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) (j : Fin bits ⊕ Fin bits) :
    (markedTicketSlot bank i).fairWires j ∈ Set.range (markedTicketSlotPlace bank i) := by
  cases j with
  | inl j => exact MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _
  | inr j => exact MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) 0 _

/-- The fair selector input consists of two nonoverlapping bit arrays
for each retained slot of the coherent source experiment. -/
def markedTicketFairWire {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (Fin K × (Fin bits ⊕ Fin bits)) ↪ Fin n where
  toFun q := (markedTicketSlot bank q.1).fairWires q.2
  inj' := by
    intro p q h
    have hpq : p.1 = q.1 := by
      by_contra hne
      obtain ⟨a,ha⟩ := markedTicket_fair_in_slot bank p.1 p.2
      obtain ⟨b,hb⟩ := markedTicket_fair_in_slot bank q.1 q.2
      exact hne (congrArg (fun u : Fin K × Fin (MarkFamilySlot.width bits) => u.1)
        (bank.injective (ha.trans (h.trans hb.symm))))
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    change i = j at hpq
    subst j
    exact congrArg (Prod.mk i) ((markedTicketSlot bank i).fairWires.injective h)

/-- The allocation for the entire fair ticket word, in retained rank
order with each mark ticket preceding its family ticket. -/
def markedTicketFairArray {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin (K*(bits+bits)) ↪ Fin n :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)).toEmbedding.trans
    (markedTicketFairWire bank)

private theorem markedTicket_block_only_own_fair {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (i : Fin K) (j : Fin n)
    (hj : j ∈ Set.range (markedTicketSlotPlace bank i)) (h : j ∈ Set.range (markedTicketFairArray bank)) :
    j ∈ Set.range (markedTicketSlot bank i).fairWires := by
  obtain ⟨u,hu⟩ := hj
  obtain ⟨v,hv⟩ := h
  let q : Fin K × (Fin bits ⊕ Fin bits) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)) v
  change (markedTicketSlot bank q.1).fairWires q.2 = j at hv
  obtain ⟨w,hw⟩ := markedTicket_fair_in_slot bank q.1 q.2
  have hq : q.1 = i := congrArg Prod.fst (bank.injective (hw.trans (hv.trans hu.symm)))
  exact ⟨q.2,(congrArg (fun k => (markedTicketSlot bank k).fairWires q.2) hq).symm.trans hv⟩

/-- The coherent fair initialization leaves all comparator work
coordinates blank in each occupied private ticket basis branch. -/
theorem markedTicketFairArray_ready {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (a : Qubits (K*(bits+bits))) (i : Fin K) :
    (markedTicketSlot bank i).ready (Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a) := by
  let x := Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a
  let L := markedTicketSlot bank i
  have hBlank (j : Fin n) (hj : j ∈ Set.range (markedTicketSlotPlace bank i))
      (hOff : j ∉ Set.range L.fairWires) : x j = false :=
    Steane.replaceBits_outside _ _ _ _ (fun h => hOff (markedTicket_block_only_own_fair bank i j hj h))
  have hz : x L.zero = false := hBlank _ (MarkFamilySlot.placed_zero_mem (markedTicketSlotPlace bank i)) (by
    rintro ⟨j,hj⟩
    cases j
    · exact L.zeroOff _ hj
    · exact L.markZeroOffFamily 0 _ hj)
  have hfz : x L.family.zero = false := hBlank _ (MarkFamilySlot.placed_familyZero_mem (markedTicketSlotPlace bank i)) (by
    rintro ⟨j,hj⟩
    cases j
    · exact L.familyZeroOffMark _ hj
    · exact L.family.zeroOff 0 _ hj)
  have hm (j : ℕ) (hj : bits ≤ j) : restrictBasis L.mark x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _) (L.markScratch_off _ hj)
    · rfl
  have hf (k : Fin 121) (j : ℕ) (hj : bits ≤ j) : restrictBasis (L.family.comp k) x j = false := by
    unfold restrictBasis
    split
    · exact hBlank _ (MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) k _) (L.familyScratch_off k _ hj)
    · rfl
  exact ⟨hz,hfz,hm bits le_rfl,fun j hj _ => hm j (by omega),fun k => hf k bits le_rfl,
    fun k j hj _ => hf k j (by omega)⟩

end QSampVerif.SourceMarkNativeTicket
