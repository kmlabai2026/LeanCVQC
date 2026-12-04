import Theorems.Lem_QSampVerif_NativeSourceMarkTape
import Theorems.Lem_QSampVerif_SourceMarkFamilyBank
import Theorems.Lem_QSampVerif_NativeSourceJointTicketLaw

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- One retained slot supplies separate original mark and family
tickets and preserves both of them in the coherent private tape. -/
structure MarkFamilySlot (bits n : ℕ) where
  mark : Fin (3*(bits+1)+3) ↪ Fin n
  zero : Fin n
  spare : Fin n
  zeroOff : ∀ j, mark j ≠ zero
  spareOff : ∀ j, mark j ≠ spare
  zeroNeSpare : zero ≠ spare
  family : FamilyBank bits n
  familyOffMark : ∀ f j k, family.comp f j ≠ mark k
  familyZeroOffMark : ∀ k, mark k ≠ family.zero
  markZeroOffFamily : ∀ i j, family.comp i j ≠ zero

private def placedFamilyBank {bits k n : ℕ} (e : Fin k ↪ Fin n) (B : FamilyBank bits k) : FamilyBank bits n where
  comp i := (B.comp i).trans e
  zero := e B.zero
  spare := e B.spare
  zeroOff i j h := B.zeroOff i j (e.injective h)
  spareOff i j h := B.spareOff i j (e.injective h)
  zeroNeSpare h := B.zeroNeSpare (e.injective h)
  shared i j k h := congrArg e (B.shared i j k h)
  fresh i j hj k hk t h := B.fresh i j hj k hk t (e.injective h)

def MarkFamilySlot.width (bits : ℕ) : ℕ := (3*(bits+1)+5) + FamilyBank.width bits

/-- Allocate one mark block and one family block inside a reserved
injective portion of the original marked comparison arena. -/
def MarkFamilySlot.placed (bits : ℕ) {n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    MarkFamilySlot bits n := by
  let m := 3*(bits+1)+5
  let f := FamilyBank.width bits
  let whole : (Fin m ⊕ Fin f) ↪ Fin n := finSumFinEquiv.toEmbedding.trans e
  let left : Fin m ↪ Fin n := ⟨fun i => whole (.inl i),fun _ _ h => Sum.inl.inj (whole.injective h)⟩
  let right : Fin f ↪ Fin n := ⟨fun i => whole (.inr i),fun _ _ h => Sum.inr.inj (whole.injective h)⟩
  let mark : Fin (3*(bits+1)+3) ↪ Fin n := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)).trans left
  let zero : Fin m := ⟨3*(bits+1)+3,by dsimp only [m]; omega⟩
  let spare : Fin m := ⟨3*(bits+1)+4,by dsimp only [m]; omega⟩
  refine ⟨mark,left zero,left spare,?_,?_,?_,placedFamilyBank right (FamilyBank.canonical bits),?_,?_,?_⟩
  · intro j h
    have hv := congrArg Fin.val (left.injective h)
    change j.val = 3*(bits+1)+3 at hv
    omega
  · intro j h
    have hv := congrArg Fin.val (left.injective h)
    change j.val = 3*(bits+1)+4 at hv
    omega
  · intro h
    have hv := congrArg Fin.val (left.injective h)
    change 3*(bits+1)+3 = 3*(bits+1)+4 at hv
    omega
  · intro i j k h
    let B := FamilyBank.canonical bits
    let r : Fin f := B.comp i j
    let l := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)) k
    have he : whole (.inr r) = whole (.inl l) := h
    exact Sum.inr_ne_inl (whole.injective he)
  · intro j h
    let B := FamilyBank.canonical bits
    let l := (Fin.castLEEmb (show 3*(bits+1)+3 ≤ m by omega)) j
    have he : whole (.inl l) = whole (.inr B.zero) := h
    exact Sum.inl_ne_inr (whole.injective he)
  · intro i j h
    let B := FamilyBank.canonical bits
    let r : Fin f := B.comp i j
    have he : whole (.inr r) = whole (.inl zero) := h
    exact Sum.inr_ne_inl (whole.injective he)

def MarkFamilySlot.circuit {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ) : Layered n :=
  markCircuit bits K d L.mark L.zero L.spare ++ L.family.circuit

theorem MarkFamilySlot.circuit_numInstr_le {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ) :
    numInstr (L.circuit K d) ≤ 122 * (1050*(8*(bits+1)+3)) := by
  have hMark := markCircuit_numInstr_le bits K d L.mark L.zero L.spare
  have hFamily := L.family.circuit_numInstr_le
  simp only [MarkFamilySlot.circuit,numInstr,List.map_append,List.sum_append]
  change numInstr (markCircuit bits K d L.mark L.zero L.spare) + numInstr L.family.circuit ≤ _
  omega

def MarkFamilySlot.markRead {bits n : ℕ} (L : MarkFamilySlot bits n) : Fin n := flagWire bits L.mark

def MarkFamilySlot.familyRead {bits n : ℕ} (L : MarkFamilySlot bits n) : Fin 121 ↪ Fin n where
  toFun i := flagWire bits (L.family.comp i)
  inj' := by
    intro i j h
    by_contra hne
    let k : Fin (3*(bits+1)+3) := ⟨3*(bits+1)+2,by omega⟩
    have hk : bits < k.val := by change bits < 3*(bits+1)+2; omega
    exact L.family.fresh i j hne k hk k h.symm

/-- The protected wires in the marked prepass carry the exact output of
the two native comparators, with the reserve wires and the other source
setup coins preserved. -/
theorem MarkFamilySlot.circuit_basis {bits n : ℕ} (L : MarkFamilySlot bits n) (K d : ℕ)
    (hd : d ≤ K) (x : Qubits n)
    (hZero : x L.zero = false) (hFamZero : x L.family.zero = false)
    (hMarkHigh : restrictBasis L.mark x bits = false)
    (hMarkBlank : ∀ j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis L.mark x j = false)
    (hFamilyHigh : ∀ i, restrictBasis (L.family.comp i) x bits = false)
    (hFamilyBlank : ∀ i j, bits+1 ≤ j → j ≤ 3*(bits+1)+2 → restrictBasis (L.family.comp i) x j = false) :
    let a := (readTicket bits L.mark x,readTicket bits (L.family.comp 0) x)
    let bank := nativeSourceTicketDraw K d (2^bits) a
    ∃ y, runLayered (L.circuit K d) (basisAmplitudes x) = basisAmplitudes y ∧
      y L.markRead = bank.1 ∧
      (∀ j, y (L.familyRead j) = decide (sourceDefectFamilyIndex bank.2 = j)) ∧
      y ∘ markTicketWires bits L.mark = x ∘ markTicketWires bits L.mark ∧
      y ∘ L.family.ticketWires = x ∘ L.family.ticketWires ∧
      (∀ j, (∀ k, L.mark k ≠ j) → (∀ i k, L.family.comp i k ≠ j) → y j = x j) := by
  intro a bank
  obtain ⟨u,hU,hMark,hMarkKeep,hMarkOff⟩ := markCircuit_basis bits K d L.mark L.zero L.spare x
    L.zeroOff L.spareOff L.zeroNeSpare hZero hd hMarkHigh hMarkBlank
  have hRead (i : Fin 121) (j : ℕ) : restrictBasis (L.family.comp i) u j =
      restrictBasis (L.family.comp i) x j := by
    unfold restrictBasis
    split
    · exact hMarkOff _ (fun k => (L.familyOffMark i _ k).symm)
    · rfl
  have hTicket (i : Fin 121) : readTicket bits (L.family.comp i) u = readTicket bits (L.family.comp i) x :=
    congrArg (ticketOfBits bits) (funext fun j => hRead i j.val)
  obtain ⟨y,hY,hFamily,hFamilyKeep,hFamilyOff⟩ := L.family.circuit_basis u
    ((hMarkOff _ L.familyZeroOffMark).trans hFamZero)
    (fun i => (hRead i _).trans (hFamilyHigh i))
    (fun i j hj hj' => (hRead i j).trans (hFamilyBlank i j hj hj'))
  refine ⟨y,?_,?_,?_,?_,?_,fun j hm hf => (hFamilyOff j hf).trans (hMarkOff j hm)⟩
  · change runLayered (markCircuit bits K d L.mark L.zero L.spare ++ L.family.circuit) _ = _
    rw [show ∀ (U V : Layered n) ψ, runLayered (U++V) ψ = runLayered V (runLayered U ψ) from fun _ _ _ => List.foldl_append ..,
      hU,hY]
  · have hm := hFamilyOff L.markRead (fun i j => L.familyOffMark i j _)
    exact hm.trans (by simpa only [MarkFamilySlot.markRead,bank,a,nativeSourceTicketDraw,sourceMarkTicketCount_true] using hMark)
  · intro j
    change y (flagWire bits (L.family.comp j)) = _
    rw [hFamily j,hTicket j,L.family.commonTicket x j 0]
    simp only [bank,a,nativeSourceTicketDraw,Equiv.apply_symm_apply]
  · funext i
    have h := hFamilyOff (L.mark ⟨i.val,by omega⟩) (fun j k => L.familyOffMark j k _)
    exact h.trans (hMarkKeep ⟨i.val,by omega⟩)
  · funext i
    change y (L.family.comp 0 ⟨i.val,by omega⟩) = x (L.family.comp 0 ⟨i.val,by omega⟩)
    exact (hFamilyKeep 0 _ i.isLt.le).trans (hMarkOff _ (fun k => (L.familyOffMark 0 _ k).symm))

theorem MarkFamilySlot.placed_mark_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (k : Fin (3*(bits+1)+3)) : (MarkFamilySlot.placed bits e).mark k ∈ Set.range e :=
  ⟨finSumFinEquiv (.inl (Fin.castLE (by omega) k)),rfl⟩

theorem MarkFamilySlot.placed_family_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (i : Fin 121) (k : Fin (3*(bits+1)+3)) : (MarkFamilySlot.placed bits e).family.comp i k ∈ Set.range e :=
  ⟨finSumFinEquiv (.inr ((FamilyBank.canonical bits).comp i k)),rfl⟩

theorem MarkFamilySlot.placed_zero_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (MarkFamilySlot.placed bits e).zero ∈ Set.range e :=
  ⟨finSumFinEquiv (.inl ⟨3*(bits+1)+3,by omega⟩),rfl⟩

theorem MarkFamilySlot.placed_familyZero_mem {bits n : ℕ} (e : Fin (MarkFamilySlot.width bits) ↪ Fin n) :
    (MarkFamilySlot.placed bits e).family.zero ∈ Set.range e :=
  ⟨finSumFinEquiv (.inr (FamilyBank.canonical bits).zero),rfl⟩

end QSampVerif.SourceMarkNativeTicket
