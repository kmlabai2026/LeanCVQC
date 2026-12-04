import Theorems.Lem_QSampVerif_NativeSourceTicketSlot
import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticTape

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate HNTest

def MarkFamilySlot.ready {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) : Prop :=
  x L.zero = false ∧ x L.family.zero = false ∧
    restrictBasis L.mark x bits = false ∧
    (∀ j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis L.mark x j = false) ∧
    (∀ i, restrictBasis (L.family.comp i) x bits = false) ∧
    ∀ i j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis (L.family.comp i) x j = false

def MarkFamilySlot.tickets {bits n : ℕ} (L : MarkFamilySlot bits n) (x : Qubits n) : Fin (2^bits) × Fin (2^bits) :=
  (readTicket bits L.mark x,readTicket bits (L.family.comp 0) x)

theorem placedSlot_input_congr {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (x y : Qubits n) (h : ∀ j ∈ Set.range e, x j = y j) :
    let L := MarkFamilySlot.placed bits e
    (L.ready x ↔ L.ready y) ∧ L.tickets x = L.tickets y := by
  intro L
  have hBasis {k : ℕ} (w : Fin k ↪ Fin n) (hw : ∀ j, w j ∈ Set.range e) :
      restrictBasis w x = restrictBasis w y := by
    funext j
    unfold restrictBasis
    split
    · exact h _ (hw _)
    · rfl
  have hm : restrictBasis L.mark x = restrictBasis L.mark y :=
    hBasis _ (MarkFamilySlot.placed_mark_mem e)
  have hf (i : Fin 121) : restrictBasis (L.family.comp i) x = restrictBasis (L.family.comp i) y :=
    hBasis _ (MarkFamilySlot.placed_family_mem e i)
  have hz : x L.zero = y L.zero := h _ (MarkFamilySlot.placed_zero_mem e)
  have hzf : x L.family.zero = y L.family.zero := h _ (MarkFamilySlot.placed_familyZero_mem e)
  refine ⟨?_,?_⟩
  · simp only [MarkFamilySlot.ready,hz,hzf,hm,hf]
  · unfold MarkFamilySlot.tickets readTicket
    rw [hm,hf]

/-- The power-of-two ticket banks of distinct retained slots are
addressed separately in the marked experiment's private tape. -/
def markedTicketSlotPlace {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) : Fin (MarkFamilySlot.width bits) ↪ Fin n :=
  ⟨fun j => bank (i,j),fun _ _ h => congrArg Prod.snd (bank.injective h)⟩

def markedTicketSlot {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin K) : MarkFamilySlot bits n :=
  MarkFamilySlot.placed bits (markedTicketSlotPlace bank i)

private theorem markedTicketSlots_disjoint {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i j : Fin K) (hij : i ≠ j) :
    Disjoint (Set.range (markedTicketSlotPlace bank i)) (Set.range (markedTicketSlotPlace bank j)) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a,ha⟩ ⟨b,hb⟩
  exact hij (congrArg Prod.fst (bank.injective (ha.trans hb.symm)))

def markedTicketTapeCircuit {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (d : ℕ) : Layered n :=
  (List.finRange K).flatMap fun i => (markedTicketSlot bank i).circuit K d

/-- All the original mark/family comparators together write the product
ticket tape while preserving the original private source setup and
every coordinate outside those allocated private blocks. -/
theorem markedTicketTapeCircuit_basis {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (d : ℕ) (hd : d ≤ K) (x : Qubits n) (hReady : ∀ i, (markedTicketSlot bank i).ready x) :
    let slot := markedTicketSlot bank
    let draw (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((slot i).tickets x)
    ∃ y, runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i, y ((slot i).markRead) = (draw i).1) ∧
      (∀ i j, y ((slot i).familyRead j) = decide (sourceDefectFamilyIndex (draw i).2 = j)) ∧
      (∀ i, (slot i).tickets y = (slot i).tickets x) ∧
      ∀ j, j ∉ Set.range bank → y j = x j := by
  intro slot draw
  let block := markedTicketSlotPlace bank
  let Body (order : List (Fin K)) := order.flatMap fun i => (slot i).circuit K d
  let read (x : Qubits n) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((slot i).tickets x)
  have hRun (order : List (Fin K)) (hOrder : order.Nodup) (u : Qubits n)
      (hLocal : ∀ i ∈ order, (slot i).ready u) :
      ∃ y, runLayered (Body order) (basisAmplitudes u) = basisAmplitudes y ∧
        (∀ i ∈ order, y ((slot i).markRead) = (read u i).1) ∧
        (∀ i ∈ order, ∀ j, y ((slot i).familyRead j) = decide (sourceDefectFamilyIndex (read u i).2 = j)) ∧
        (∀ i, (slot i).tickets y = (slot i).tickets u) ∧
        (∀ j, (∀ i ∈ order, j ∉ Set.range (block i)) → y j = u j) := by
    induction order generalizing u with
    | nil => exact ⟨u,rfl,by simp,by simp,fun _ => rfl,fun _ _ => rfl⟩
    | cons i rest ih =>
      obtain ⟨hz,hfz,hm,hm',hf,hf'⟩ := hLocal i (List.mem_cons_self ..)
      obtain ⟨z,hzCircuit,hzMark,hzFamily,hzM,hzF,hzOff⟩ :=
        (slot i).circuit_basis K d hd u hz hfz hm hm' hf hf'
      have hzBlock (j : Fin n) (hj : j ∉ Set.range (block i)) : z j = u j :=
        hzOff j (fun k h => hj (h ▸ MarkFamilySlot.placed_mark_mem (block i) k))
          (fun f k h => hj (h ▸ MarkFamilySlot.placed_family_mem (block i) f k))
      have hzOther (j : Fin K) (hj : j ≠ i) :
          ((slot j).ready z ↔ (slot j).ready u) ∧ (slot j).tickets z = (slot j).tickets u :=
        placedSlot_input_congr (block j) z u (fun w hw =>
          hzBlock w (fun he => Set.disjoint_left.mp (markedTicketSlots_disjoint bank j i hj) hw he))
      have hzTickets (j : Fin K) : (slot j).tickets z = (slot j).tickets u := by
        by_cases hji : j = i
        · subst j
          have hRead (e : Fin (3*(bits+1)+3) ↪ Fin n)
              (he : ∀ t : Fin bits, z (e ⟨t.val,by omega⟩) = u (e ⟨t.val,by omega⟩)) :
              readTicket bits e z = readTicket bits e u := by
            apply congrArg (ticketOfBits bits)
            funext t
            have hp : t.val < 3*(bits+1)+3 := by omega
            simp only [restrictBasis,dif_pos hp]
            exact he t
          exact Prod.ext (hRead _ (congrFun hzM)) (hRead _ (congrFun hzF))
        · exact (hzOther j hji).2
      obtain ⟨y,hy,hMark,hFamily,hTickets,hOff⟩ := ih (List.nodup_cons.mp hOrder).2 z
        (fun j hj => (hzOther j (fun he => (List.nodup_cons.mp hOrder).1 (he ▸ hj))).1.mpr
          (hLocal j (List.mem_cons_of_mem _ hj)))
      have hyBlock (j : Fin n) (hj : j ∈ Set.range (block i)) : y j = z j := by
        apply hOff j
        intro k hk
        have hne : i ≠ k := fun he => (List.nodup_cons.mp hOrder).1 (he.symm ▸ hk)
        exact fun h => Set.disjoint_left.mp (markedTicketSlots_disjoint bank i k hne) hj h
      refine ⟨y,?_,?_,?_,fun j => (hTickets j).trans (hzTickets j),?_⟩
      · change runLayered ((slot i).circuit K d ++ Body rest) (basisAmplitudes u) = _
        rw [show ∀ (c e : Layered n) ψ, runLayered (c++e) ψ = runLayered e (runLayered c ψ) from fun _ _ _ => List.foldl_append ..,
          hzCircuit,hy]
      · intro j hj
        rcases List.mem_cons.mp hj with he | hj
        · subst j
          exact (hyBlock _ (MarkFamilySlot.placed_mark_mem (block i) _)).trans hzMark
        · have hs : (read z j).1 = (read u j).1 :=
            congrArg (fun q => (nativeSourceTicketDraw K d (2^bits) q).1) (hzTickets j)
          exact (hMark j hj).trans hs
      · intro j hj f
        rcases List.mem_cons.mp hj with he | hj
        · subst j
          exact (hyBlock _ (MarkFamilySlot.placed_family_mem (block i) f _)).trans (hzFamily f)
        · have hs : decide (sourceDefectFamilyIndex (read z j).2 = f) =
              decide (sourceDefectFamilyIndex (read u j).2 = f) :=
            congrArg (fun q => decide (sourceDefectFamilyIndex (nativeSourceTicketDraw K d (2^bits) q).2 = f))
              (hzTickets j)
          exact (hFamily j hj f).trans hs
      · intro j hj
        exact (hOff j (fun k hk => hj k (List.mem_cons_of_mem _ hk))).trans (hzBlock j (hj i (List.mem_cons_self ..)))
  obtain ⟨y,hy,hMark,hFamily,hTickets,hOff⟩ :=
    hRun (List.finRange K) (List.nodup_finRange K) x (fun i _ => hReady i)
  refine ⟨y,hy,fun i => hMark i (List.mem_finRange i),fun i => hFamily i (List.mem_finRange i),hTickets,?_⟩
  intro j hj
  exact hOff j (fun i _ h => hj (by obtain ⟨k,hk⟩ := h; exact ⟨(i,k),hk⟩))

/-- Expose the sampled mark and family outputs to the exact original
message, diagnosis, continuation and counter programs. -/
def markedTicketMarkBank {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin K ↪ Fin n where
  toFun i := (markedTicketSlot bank i).markRead
  inj' := by
    intro i j h
    obtain ⟨a,ha⟩ := MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank i) _
    obtain ⟨b,hb⟩ := MarkFamilySlot.placed_mark_mem (markedTicketSlotPlace bank j) _
    exact congrArg Prod.fst (bank.injective (ha.trans (h.trans hb.symm)))

def markedTicketFamilyBank {bits K n : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    Fin K × Fin 121 ↪ Fin n where
  toFun p := (markedTicketSlot bank p.1).familyRead p.2
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨r,hr⟩ := MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank i) a _
    obtain ⟨s,hs⟩ := MarkFamilySlot.placed_family_mem (markedTicketSlotPlace bank j) b _
    have hi : i = j := congrArg Prod.fst (bank.injective (hr.trans (h.trans hs.symm)))
    subst j
    exact congrArg (Prod.mk i) ((markedTicketSlot bank i).familyRead.injective h)

def markedTicketTapeLayout {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (original : Fin size ↪ Fin n) : NativeMarkedTapeLayout size K n where
  original := original
  mark i := (markedTicketSlot bank i).markRead
  family i j := (markedTicketSlot bank i).familyRead j

theorem markedTicketTapeCircuit_reads {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (original : Fin size ↪ Fin n) (hOff : ∀ j, original j ∉ Set.range bank)
    (d : ℕ) (hd : d ≤ K) (x : Qubits n) (hReady : ∀ i, (markedTicketSlot bank i).ready x) :
    let layout := markedTicketTapeLayout bank original
    let draw (i : Fin K) := nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets x)
    let tape : RSPMarkedTape K := ⟨fun i => (draw i).1,fun i => (draw i).2⟩
    ∃ y, runLayered (markedTicketTapeCircuit bank d) (basisAmplitudes x) = basisAmplitudes y ∧
      y ∘ original = x ∘ original ∧ layout.read y = tape ∧
      (∀ i j, y (layout.family i j) = decide (sourceDefectFamilyIndex (tape.families i) = j)) ∧
      (∀ i, (markedTicketSlot bank i).tickets y = (markedTicketSlot bank i).tickets x) := by
  intro layout draw tape
  obtain ⟨y,hy,hMark,hFamily,hTickets,hOutside⟩ := markedTicketTapeCircuit_basis bank d hd x hReady
  exact ⟨y,hy,funext (fun j => hOutside _ (hOff j)),layout.read_eq y tape hMark hFamily,hFamily,hTickets⟩

end QSampVerif.SourceMarkNativeTicket
