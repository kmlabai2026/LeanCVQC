import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler
import Theorems.Lem_QSampVerif_NativeFairTape

set_option autoImplicit false
set_option maxRecDepth 2048

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- Every family comparator reads the same ticket and owns its scratch
and output bits. The two auxiliary synthesis wires may be reused. -/
structure FamilyBank (bits n : ℕ) where
  comp : Fin 121 → Fin (3 * (bits + 1) + 3) ↪ Fin n
  zero : Fin n
  spare : Fin n
  zeroOff : ∀ i j, comp i j ≠ zero
  spareOff : ∀ i j, comp i j ≠ spare
  zeroNeSpare : zero ≠ spare
  shared : ∀ i k (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → comp i j = comp k j
  fresh : ∀ i k, i ≠ k → ∀ (j : Fin (3 * (bits + 1) + 3)), bits < j.val → ∀ t, comp k t ≠ comp i j

def FamilyBank.schedule {bits n : ℕ} (L : FamilyBank bits n) (choices : List (Fin 121)) : Layered n :=
  choices.flatMap (fun i => familyCircuit bits i (L.comp i) L.zero L.spare)

def FamilyBank.circuit {bits n : ℕ} (L : FamilyBank bits n) : Layered n :=
  L.schedule (List.finRange 121)

private theorem familyRun_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem FamilyBank.schedule_basis {bits n : ℕ} (L : FamilyBank bits n)
    (choices : List (Fin 121)) (hChoices : choices.Nodup) (x : Qubits n)
    (hZero : x L.zero = false)
    (hHigh : ∀ i ∈ choices, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i ∈ choices, ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered (L.schedule choices) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i ∈ choices, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp i) x)).1 = i)) ∧
      (∀ (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → y (L.comp i j) = x (L.comp i j)) ∧
      (∀ j, (∀ i ∈ choices, ∀ k, L.comp i k ≠ j) → y j = x j) := by
  induction choices generalizing x with
  | nil => exact ⟨x, rfl, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i choices ih =>
    obtain ⟨hi, hTail⟩ := List.nodup_cons.mp hChoices
    obtain ⟨q, hQ, hFlag, hPres, hOther⟩ :=
      familyCircuit_basis bits i (L.comp i) L.zero L.spare x
        (L.zeroOff i) (L.spareOff i) L.zeroNeSpare hZero
        (hHigh i (List.mem_cons_self)) (hClean i (List.mem_cons_self))
    have hShared (k : Fin 121) (j : Fin (3 * (bits + 1) + 3)) (h : j.val ≤ bits) :
        q (L.comp k j) = x (L.comp k j) := by
      rw [L.shared k i j h]
      exact hPres ⟨j.val, by omega⟩
    have hTailHigh (k : Fin 121) (hk : k ∈ choices) : restrictBasis (L.comp k) q bits = false := by
      have hBit : bits < 3 * (bits + 1) + 3 := by omega
      change (if h : bits < 3 * (bits + 1) + 3 then q (L.comp k ⟨bits, h⟩) else false) = false
      rw [dif_pos hBit, hShared k _ le_rfl]
      simpa only [restrictBasis, dif_pos hBit] using hHigh k (List.mem_cons_of_mem _ hk)
    have hTailClean (k : Fin 121) (hk : k ∈ choices) (j : ℕ) (h₁ : bits + 1 ≤ j)
        (h₂ : j ≤ 3 * (bits + 1) + 2) : restrictBasis (L.comp k) q j = false := by
      have hBit : j < 3 * (bits + 1) + 3 := by omega
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      simp only [restrictBasis, dif_pos hBit]
      rw [hOther _ (L.fresh k i hki ⟨j, hBit⟩ (show bits < j by omega))]
      simpa only [restrictBasis, dif_pos hBit] using hClean k (List.mem_cons_of_mem _ hk) j h₁ h₂
    obtain ⟨y, hY, hFlags, hTicket, hOff⟩ :=
      ih hTail q ((hOther _ (L.zeroOff i)).trans hZero) hTailHigh hTailClean
    refine ⟨y, ?_, ?_, fun k j hj => (hTicket k j hj).trans (hShared k j hj), ?_⟩
    · rw [FamilyBank.schedule, List.flatMap_cons, familyRun_append, hQ]
      exact hY
    · intro k hk
      rcases List.mem_cons.mp hk with hki | hk
      · subst k
        have hNever (k : Fin 121) (hk : k ∈ choices) (j : Fin (3 * (bits + 1) + 3)) :
            L.comp k j ≠ flagWire bits (L.comp i) := by
          unfold flagWire
          exact L.fresh i k (fun e => hi (e ▸ hk)) ⟨3 * (bits + 1) + 2, by omega⟩
            (show bits < 3 * (bits + 1) + 2 by omega) j
        rw [hOff _ hNever]
        exact hFlag
      · rw [hFlags k hk]
        have hRead : readTicket bits (L.comp k) q = readTicket bits (L.comp k) x := by
          unfold readTicket
          congr 1
          funext j
          have hLt : j.val < 3 * (bits + 1) + 3 := by omega
          simp only [restrictBasis, dif_pos hLt]
          exact hShared k _ (Nat.le_of_lt j.isLt)
        rw [hRead]
    · intro j hj
      rw [hOff j (fun k hk => hj k (List.mem_cons_of_mem _ hk)), hOther j (hj i (List.mem_cons_self))]

/-- The complete family bank produces exactly one family flag, with the
fair-ticket law proved by `sourceDefectFamilyTicket_mass`. -/
theorem FamilyBank.circuit_basis {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n)
    (hZero : x L.zero = false) (hHigh : ∀ i, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered L.circuit (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ i, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp i) x)).1 = i)) ∧
      (∀ (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)), j.val ≤ bits → y (L.comp i j) = x (L.comp i j)) ∧
      (∀ j, (∀ i k, L.comp i k ≠ j) → y j = x j) := by
  obtain ⟨y, hY, hFlags, hTicket, hOff⟩ :=
    L.schedule_basis (List.finRange 121) (List.nodup_finRange 121) x hZero
      (fun i _ => hHigh i) (fun i _ => hClean i)
  exact ⟨y, hY, fun i => hFlags i (List.mem_finRange _), hTicket, fun j hj => hOff j (fun i _ => hj i)⟩

theorem FamilyBank.commonTicket {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n) (i k : Fin 121) :
    readTicket bits (L.comp i) x = readTicket bits (L.comp k) x := by
  unfold readTicket
  congr 1
  funext j
  have hLt : j.val < 3 * (bits + 1) + 3 := by omega
  simp only [restrictBasis, dif_pos hLt]
  exact congrArg x (L.shared i k ⟨j.val, hLt⟩ (Nat.le_of_lt j.isLt))

/-- Reading every family output returns the one-hot encoding of a single
selected family on the shared input ticket. -/
theorem FamilyBank.circuit_oneHot {bits n : ℕ} (L : FamilyBank bits n) (x : Qubits n)
    (hZero : x L.zero = false) (hHigh : ∀ i, restrictBasis (L.comp i) x bits = false)
    (hClean : ∀ i j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis (L.comp i) x j = false) :
    ∃ y, runLayered L.circuit (basisAmplitudes x) = basisAmplitudes y ∧
      ∀ i, y (flagWire bits (L.comp i)) =
        decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits (L.comp 0) x)).1 = i) := by
  obtain ⟨y, hY, hFlags, _, _⟩ := L.circuit_basis x hZero hHigh hClean
  refine ⟨y, hY, fun i => ?_⟩
  rw [hFlags i, L.commonTicket x i 0]

private theorem familyBank_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem FamilyBank.schedule_numInstr_le {bits n : ℕ} (L : FamilyBank bits n) (choices : List (Fin 121)) :
    numInstr (L.schedule choices) ≤ choices.length * (1050 * (8 * (bits + 1) + 3)) := by
  induction choices with
  | nil => simp [FamilyBank.schedule, numInstr]
  | cons i choices ih =>
    let cost := 1050 * (8 * (bits + 1) + 3)
    change numInstr (familyCircuit bits i (L.comp i) L.zero L.spare ++ L.schedule choices) ≤
      (choices.length + 1) * cost
    rw [familyBank_numInstr_append, Nat.add_mul, Nat.one_mul, Nat.add_comm (choices.length * cost) cost]
    have hCase : numInstr (familyCircuit bits i (L.comp i) L.zero L.spare) ≤ cost :=
      familyCircuit_numInstr_le bits i (L.comp i) L.zero L.spare
    exact Nat.add_le_add hCase ih

theorem FamilyBank.circuit_numInstr_le {bits n : ℕ} (L : FamilyBank bits n) :
    numInstr L.circuit ≤ 121 * (1050 * (8 * (bits + 1) + 3)) := by
  calc
    _ ≤ (List.finRange 121).length * (1050 * (8 * (bits + 1) + 3)) := L.schedule_numInstr_le _
    _ = _ := congrArg (fun k => k * (1050 * (8 * (bits + 1) + 3))) (List.length_finRange (n := 121))

theorem FamilyBank.circuit_valid {bits n : ℕ} (L : FamilyBank bits n) : ∀ l ∈ L.circuit, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  exact familyCircuit_valid bits i (L.comp i) L.zero L.spare l hi


/-- Width for the concrete shared-ticket layout, including one comparison
box per family and two native synthesis auxiliaries. -/
def FamilyBank.width (bits : ℕ) : ℕ :=
  (bits + 1) + 121 * (2 * (bits + 1) + 3) + 2

private def splitComparison (bits : ℕ) :
    Fin (3 * (bits + 1) + 3) ≃ Fin (bits + 1) ⊕ Fin (2 * (bits + 1) + 3) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

private abbrev BankAddress (bits : ℕ) :=
  (Fin (bits + 1) ⊕ (Fin 121 × Fin (2 * (bits + 1) + 3))) ⊕ Fin 2

private def bankAddress (bits : ℕ) : BankAddress bits ≃ Fin (FamilyBank.width bits) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

private def located (bits : ℕ) (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)) : BankAddress bits :=
  .inl ((splitComparison bits j).map id (fun k => (i, k)))

private theorem comparedTicket (bits : ℕ) (j : Fin (3 * (bits + 1) + 3)) (k : Fin (bits + 1))
    (h : splitComparison bits j = Sum.inl k) : j.val = k.val := by
  have hx := (splitComparison bits).symm_apply_apply j
  rw [h] at hx
  have he := congrArg Fin.val hx
  change k.val = j.val at he
  exact he.symm

private theorem comparedScratch (bits : ℕ) (j : Fin (3 * (bits + 1) + 3))
    (k : Fin (2 * (bits + 1) + 3)) (h : splitComparison bits j = Sum.inr k) :
    j.val = bits + 1 + k.val := by
  have hx := (splitComparison bits).symm_apply_apply j
  rw [h] at hx
  have he := congrArg Fin.val hx
  change bits + 1 + k.val = j.val at he
  exact he.symm

/-- The comparisons share ticket bits, and their workspaces occupy disjoint
contiguous banks in family order. -/
def FamilyBank.canonical (bits : ℕ) : FamilyBank bits (FamilyBank.width bits) where
  comp i :=
    { toFun := fun j => bankAddress bits (located bits i j)
      inj' := by
        intro a b h
        have he := Sum.inl.inj ((bankAddress bits).injective h)
        apply (splitComparison bits).injective
        cases ha : splitComparison bits a <;> cases hb : splitComparison bits b <;>
          simp_all only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
            Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq, true_and] }
  zero := bankAddress bits (.inr 0)
  spare := bankAddress bits (.inr 1)
  zeroOff _ _ h := Sum.inl_ne_inr ((bankAddress bits).injective h)
  spareOff _ _ h := Sum.inl_ne_inr ((bankAddress bits).injective h)
  zeroNeSpare h := (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj ((bankAddress bits).injective h))
  shared i k j hj := by
    change bankAddress bits (located bits i j) = bankAddress bits (located bits k j)
    cases h : splitComparison bits j with
    | inl q => simp [located, h]
    | inr q =>
      have hPos := comparedScratch bits j q h
      omega
  fresh i k hik j hj t h := by
    have hLoc : located bits k t = located bits i j := (bankAddress bits).injective h
    unfold located at hLoc
    cases hJ : splitComparison bits j with
    | inl q =>
      have hPos := comparedTicket bits j q hJ
      have hLt := q.isLt
      omega
    | inr q =>
      cases hT : splitComparison bits t
      · simp [hJ, hT] at hLoc
      · exact hik ((Prod.mk.inj (Sum.inr.inj (Sum.inl.inj
          (by simpa only [hJ, hT, Sum.map_inr] using hLoc)))).1.symm)

/-- The low input wires of the common ticket, excluding the clean high bit. -/
def FamilyBank.ticketWires {bits n : ℕ} (L : FamilyBank bits n) : Fin bits ↪ Fin n where
  toFun i := L.comp 0 ⟨i.val, by omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have he := (L.comp 0).injective h
    exact congrArg (fun z : Fin (3 * (bits + 1) + 3) => z.val) he

private theorem FamilyBank.ticketWires_off_comparatorScratch {bits n : ℕ} (L : FamilyBank bits n)
    (i : Fin 121) (j : Fin (3 * (bits + 1) + 3)) (hj : bits ≤ j.val) :
    L.comp i j ∉ Set.range L.ticketWires := by
  rintro ⟨k, hk⟩
  change L.comp 0 ⟨k.val, _⟩ = L.comp i j at hk
  rw [L.shared 0 i _ (Nat.le_of_lt k.isLt)] at hk
  have he := congrArg Fin.val ((L.comp i).injective hk)
  change k.val = j.val at he
  have hLt := k.isLt
  omega

/-- Preparing the shared ticket with Hadamards and measuring a family flag
has exactly the rounded family probability. -/
theorem FamilyBank.fair_flag_probability {bits n : ℕ} (L : FamilyBank bits n) (f : Option SourceDefectFamily) :
    let ψ := runLayered L.circuit (runLayered (NativeTapeTemplate.fairTapeCircuit L.ticketWires) (zeroState n))
    (∑ x : Qubits n, if x (flagWire bits (L.comp (sourceDefectFamilyIndex f))) then ‖ψ x‖ ^ 2 else 0) =
      (FiniteDyadicRounding.tickets (2 ^ bits) sourceDefectFamilyLaw none f : ℝ) / ((2 ^ bits : ℕ) : ℝ) := by
  classical
  let i := sourceDefectFamilyIndex f
  let event (x : Qubits n) := x (flagWire bits (L.comp i))
  let seed (a : Qubits bits) := Steane.replaceBits L.ticketWires (fun _ => false) a
  let chosen (t : Fin (2 ^ bits)) := sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket (2 ^ bits) t).1 = f
  have hInit (a : Qubits bits) (k : Fin 121) (j : ℕ) (hj : bits ≤ j) :
      restrictBasis (L.comp k) (seed a) j = false := by
    unfold restrictBasis
    split
    next h =>
      exact Steane.replaceBits_outside _ _ _ _
        (L.ticketWires_off_comparatorScratch k ⟨j, h⟩ hj)
    next => rfl
  have hRead (a : Qubits bits) : readTicket bits (L.comp 0) (seed a) = ticketEquiv bits a := by
    unfold readTicket
    change ticketOfBits bits (fun j => _) = ticketOfBits bits a
    congr 1
    funext j
    have hLt : j.val < 3 * (bits + 1) + 3 := by omega
    simp only [restrictBasis, dif_pos hLt]
    exact Steane.replaceBits_inside _ _ _ j
  have hOut (a : Qubits bits) :
      ∃ y, runLayered L.circuit (basisAmplitudes (seed a)) = basisAmplitudes y ∧
        y ∘ L.ticketWires = a ∧ (event y = true ↔ chosen (ticketEquiv bits a)) := by
    have hZeroOff : L.zero ∉ Set.range L.ticketWires := by
      rintro ⟨j, h⟩
      exact L.zeroOff 0 ⟨j.val, by omega⟩ h
    obtain ⟨y, hY, hFlags, hPres, _⟩ :=
      L.circuit_basis (seed a) (Steane.replaceBits_outside _ _ _ _ hZeroOff)
        (fun k => hInit a k _ le_rfl) (fun k j hj _ => hInit a k j (by omega))
    refine ⟨y, hY, ?_, ?_⟩
    · funext j
      change y (L.comp 0 ⟨j.val, _⟩) = a j
      rw [hPres 0 _ (Nat.le_of_lt j.isLt)]
      exact Steane.replaceBits_inside _ _ _ j
    · change y (flagWire bits (L.comp i)) = true ↔ _
      rw [hFlags i, L.commonTicket (seed a) i 0, hRead]
      simp only [decide_eq_true_eq, chosen]
      constructor
      · intro h
        exact (congrArg sourceDefectFamilyIndex.symm h).trans (Equiv.symm_apply_apply _ _)
      · intro h
        simpa only [Equiv.apply_symm_apply] using congrArg sourceDefectFamilyIndex h
  have hBranches (a : Qubits bits) :
      (∑ x : Qubits n, if event x then
        ‖runLayered L.circuit (basisAmplitudes (seed a)) x‖ ^ 2 else 0) =
        if chosen (ticketEquiv bits a) then (1 : ℝ) else 0 := by
    obtain ⟨y, hY, _, hEvent⟩ := hOut a
    rw [hY, Finset.sum_eq_single y]
    · simp [basisAmplitudes, hEvent]
    · intro x _ hx
      simp [basisAmplitudes, hx]
    · simp
  have hOrthogonal (a : Qubits bits) (x : Qubits n)
      (h : runLayered L.circuit (basisAmplitudes (seed a)) x ≠ 0) : x ∘ L.ticketWires = a := by
    obtain ⟨y, hY, hTicket, _⟩ := hOut a
    have hxy : x = y := by
      by_contra hne
      exact h (by simp [hY, basisAmplitudes, hne])
    rw [hxy, hTicket]
  dsimp only
  change (∑ x : Qubits n, if event x then _ else 0) = _
  rw [NativeTapeTemplate.fairTapeCircuit_event L.ticketWires L.circuit
    (fun x => x ∘ L.ticketWires) event hOrthogonal]
  change (2 ^ bits : ℝ)⁻¹ * (∑ a : Qubits bits, ∑ x : Qubits n, if event x then
    ‖runLayered L.circuit (basisAmplitudes (seed a)) x‖ ^ 2 else 0) = _
  simp_rw [hBranches]
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_one]
  have hSum := Equiv.sum_comp (ticketEquiv bits) (fun t => if chosen t then ((2 : ℝ) ^ bits)⁻¹ else 0)
  rw [hSum]
  have hMass := sourceDefectFamilyTicket_mass (2 ^ bits) f
  simpa only [chosen, one_div, Nat.cast_pow, Nat.cast_ofNat] using hMass

end QSampVerif.SourceMarkNativeTicket
