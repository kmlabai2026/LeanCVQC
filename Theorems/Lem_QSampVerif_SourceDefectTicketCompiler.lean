import Theorems.Lem_QSampVerif_SourceMarkDyadic
import Theorems.Lem_QSampVerif_SourceTwirl
import Theorems.Lem_QSampVerif_FiniteTicketIntervals
import Theorems.Lem_QSampVerif_RSPRationalCoinMachine
import Theorems.Lem_QSampVerif_NativeTicketInterval

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open FiniteDyadicRounding

/-- The paper's family law has exactly rational weights, with the residual
empty-family mass zero before rounding. -/
noncomputable def sourceDefectFamilyLaw : Option SourceDefectFamily → ℝ
  | none => 0
  | some f => |sourceDefectCoefficient f| / 63

theorem sourceDefectFamilyLaw_nonneg : ∀ f, 0 ≤ sourceDefectFamilyLaw f := by
  intro f
  cases f
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (by norm_num)

theorem sourceDefectFamilyLaw_sum : ∑ f, sourceDefectFamilyLaw f = 1 := by
  rw [Fintype.sum_option]
  simp only [sourceDefectFamilyLaw, ← Finset.sum_div, sourceDefectCoefficient_sum_abs, zero_add]
  norm_num

/-- The compiled family sampler can use only integer division by 63 and 126.
The empty-family outcome receives the leftover whole tickets. -/
def sourceDefectFamilyTicketCount (m : ℕ) : Option SourceDefectFamily → ℕ
  | none => m - ∑ f : SourceDefectFamily, m / (if f.1.1.isSome then 126 else 63)
  | some f => m / (if f.1.1.isSome then 126 else 63)

private theorem sourceDefectFamily_floor (m : ℕ) (f : SourceDefectFamily) :
    ⌊(m : ℝ) * sourceDefectFamilyLaw (some f)⌋₊ = m / (if f.1.1.isSome then 126 else 63) := by
  have hFloor (d : ℕ) : ⌊(m : ℝ) / (d : ℝ)⌋₊ = m / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rcases f with ⟨⟨a, b⟩, tag⟩
  cases a <;> cases b
  all_goals
    simp only [sourceDefectFamilyLaw, sourceDefectCoefficient, Option.isSome_none, Option.isSome_some,
      if_true, if_false, Bool.false_eq_true, one_mul, neg_one_mul, abs_neg, abs_one]
  · simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 63
  · simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 63
  · have h : |(1 / 2 : ℝ)| / 63 = 1 / 126 := by norm_num
    rw [h]
    simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 126
  · have h : |(1 / 2 : ℝ)| / 63 = 1 / 126 := by norm_num
    rw [h]
    simpa only [mul_one_div, Nat.cast_ofNat] using hFloor 126

theorem sourceDefectFamilyTicketCount_eq (m : ℕ) (f : Option SourceDefectFamily) :
    sourceDefectFamilyTicketCount m f = tickets m sourceDefectFamilyLaw none f := by
  have hTotal := tickets_sum m sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum
  have hSome (a : SourceDefectFamily) :
      tickets m sourceDefectFamilyLaw none (some a) = m / (if a.1.1.isSome then 126 else 63) := by
    rw [tickets, if_neg (Option.some_ne_none _), sourceDefectFamily_floor]
  cases f with
  | some a => exact (hSome a).symm
  | none =>
    rw [Fintype.sum_option] at hTotal
    simp only [hSome] at hTotal
    change m - (∑ f : SourceDefectFamily, m / (if f.1.1.isSome then 126 else 63)) =
      tickets m sourceDefectFamilyLaw none none
    omega

theorem sourceDefectFamilyTicketCount_sum (m : ℕ) : ∑ f, sourceDefectFamilyTicketCount m f = m := by
  simp_rw [sourceDefectFamilyTicketCount_eq]
  exact tickets_sum m sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum

/-- The runtime mark comparison uses the paper numerator and denominator
with the exact integer threshold from the dyadic rounding proof. -/
theorem sourceMarkTicketCount_true (m K d : ℕ) :
    tickets m (sourceMarkCoin ((d : ℝ) / (2 * K))) false true = m * d / (2 * K) := by
  simp only [tickets, Bool.true_eq_false, if_false, sourceMarkCoin, if_true]
  rw [← mul_div_assoc, ← Nat.cast_mul]
  have h : (2 : ℝ) * ↑K = ((2 * K : ℕ) : ℝ) := by norm_num
  rw [h, Nat.floor_div_natCast, Nat.floor_natCast]

/-- The sampled true mark probability is at most the paper's exact
probability because the rounding remainder belongs to the false mark. -/
theorem sourceMarkTicketMass_le (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m ≤ r := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  change (↑(tickets m (sourceMarkCoin r) false true) : ℝ) / (m : ℝ) ≤ r
  apply (div_le_iff₀ hm').2
  simp only [tickets, Bool.true_eq_false, if_false, sourceMarkCoin, if_true]
  exact (Nat.floor_le (mul_nonneg hm'.le hr)).trans_eq (mul_comm ..)

/-- The physical mark law can be used in a certificate scaled by the
exact paper mark rate, by shrinking all active-setting weights uniformly. -/
theorem sourceMarkTicketMass_scale (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 ≤ r) :
    ∃ scale : ℝ, scale ∈ Set.Icc 0 1 ∧
      ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m = r * scale := by
  let p := ((tickets m (sourceMarkCoin r) false true : ℕ) : ℝ) / m
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ r := sourceMarkTicketMass_le m hm r hr
  by_cases h : r = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
      change p = r * 0
      rw [mul_zero]
      exact le_antisymm (hp'.trans_eq h) hp⟩
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    exact ⟨p / r, ⟨div_nonneg hp hr, (div_le_iff₀ hr').mpr (by simpa using hp')⟩,
      by change p = r * (p / r); rw [mul_comm, div_mul_cancel₀ _ h]⟩


theorem sourceMarkSample_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (K d bits : ℕ) (_hK : 0 < K) (_hdK : d ≤ K) (coins : Qubits bits),
        f (encNat (2 * K) ++ (encNat d ++ List.ofFn coins)) =
          [decide (bitsToNat coins < tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true)] := by
  obtain ⟨f, hf, h⟩ := RationalCoinMachine.compare_polytime
  refine ⟨f, hf, ?_⟩
  intro K d bits hK hdK coins
  have hd : d < 2 * K := by omega
  rw [h _ _ _ hd, RationalCoinMachine.compare_ofFn, rationalCoinCompare_correct _ _ _ _ hd,
    sourceMarkTicketCount_true]


/-- Fixed, computable ordering of the 120 families and the empty outcome. -/
def sourceDefectFamilyIndex : Option SourceDefectFamily ≃ Fin 121 :=
  ((Equiv.prodCongr
    (((finSuccEquiv' (0 : Fin 20)).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)
    (Equiv.refl (Fin 3))).trans finProdFinEquiv).optionCongr.trans
      (finSuccEquiv' (0 : Fin 121)).symm

/-- The integer interval widths for the source defect selector. -/
def sourceDefectFamilyTicketWidths (m : ℕ) (i : Fin 121) : ℕ :=
  sourceDefectFamilyTicketCount m (sourceDefectFamilyIndex.symm i)

theorem sourceDefectFamilyTicketWidths_sum (m : ℕ) : ∑ i, sourceDefectFamilyTicketWidths m i = m := by
  unfold sourceDefectFamilyTicketWidths
  rw [Equiv.sum_comp, sourceDefectFamilyTicketCount_sum]

private theorem intervalEnd_le (n : ℕ) (weight : Fin n → ℕ) (i : Fin n) :
    intervalStart n weight i + weight i ≤ ∑ k, weight k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases (motive := fun i => intervalStart (n + 1) weight i + weight i ≤
      weight 0 + ∑ k : Fin n, weight k.succ) ?_ ?_ i
    · change 0 + weight 0 ≤ _
      omega
    · intro j
      change (weight 0 + intervalStart n (fun k => weight k.succ) j) + weight j.succ ≤ _
      have h := ih (fun k => weight k.succ) j
      omega

/-- Exact integer selector, with a proof-relevant position in the selected bin. -/
def sourceDefectFamilyTicket (m : ℕ) :
    Fin m ≃ Σ i : Fin 121, Fin (sourceDefectFamilyTicketWidths m i) :=
  (finCongr (sourceDefectFamilyTicketWidths_sum m).symm).trans
    (intervalTicket 121 (sourceDefectFamilyTicketWidths m))

theorem sourceDefectFamilyTicket_select_iff (m : ℕ) (x : Fin m) (i : Fin 121) :
    (sourceDefectFamilyTicket m x).1 = i ↔
      intervalStart 121 (sourceDefectFamilyTicketWidths m) i ≤ x.val ∧
      x.val < intervalStart 121 (sourceDefectFamilyTicketWidths m) i + sourceDefectFamilyTicketWidths m i := by
  simp only [sourceDefectFamilyTicket, Equiv.trans_apply, intervalTicket_select_iff, finCongr_apply, Fin.val_cast]

theorem sourceDefectFamilyTicket_end_le (m : ℕ) (i : Fin 121) :
    intervalStart 121 (sourceDefectFamilyTicketWidths m) i + sourceDefectFamilyTicketWidths m i ≤ m :=
  (intervalEnd_le 121 (sourceDefectFamilyTicketWidths m) i).trans_eq
    (sourceDefectFamilyTicketWidths_sum m)

/-- Uniform tickets realize each rounded family weight exactly. -/
theorem sourceDefectFamilyTicket_mass (m : ℕ) (f : Option SourceDefectFamily) :
    (∑ x : Fin m, if sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m x).1 = f then
      (1 : ℝ) / m else 0) = (tickets m sourceDefectFamilyLaw none f : ℝ) / m := by
  classical
  let e := sourceDefectFamilyTicket m
  calc
    _ = ∑ q, if sourceDefectFamilyIndex.symm q.1 = f then (1 : ℝ) / m else 0 :=
      Equiv.sum_comp e _
    _ = ∑ i : Fin 121, ∑ _j : Fin (sourceDefectFamilyTicketWidths m i),
        if sourceDefectFamilyIndex.symm i = f then (1 : ℝ) / m else 0 := by
      rw [Fintype.sum_sigma]
    _ = (sourceDefectFamilyTicketCount m f : ℝ) / m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hEq (i : Fin 121) : sourceDefectFamilyIndex.symm i = f ↔ i = sourceDefectFamilyIndex f := by
        constructor
        · intro h
          simpa only [Equiv.apply_symm_apply] using congrArg sourceDefectFamilyIndex h
        · rintro rfl
          exact Equiv.symm_apply_apply _ _
      simp only [hEq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        sourceDefectFamilyTicketWidths, Equiv.symm_apply_apply, mul_one_div]
    _ = _ := by rw [sourceDefectFamilyTicketCount_eq]

namespace SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate

/-- The ticket supplies the low bits of a comparator with a clean high bit. -/
def readTicket {n : ℕ} (bits : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (x : Qubits n) : Fin (2 ^ bits) :=
  ticketOfBits bits (fun i => restrictBasis w x i)

def flagWire {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) : Fin n :=
  w ⟨3 * (bits + 1) + 2, by omega⟩

/-- This circuit uses one comparison box to record the rounded mark. -/
def markCircuit {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  nativeTicketInterval bits 0 (2 ^ bits * d / (2 * K)) w zero spare

theorem markCircuit_basis {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (hd : d ≤ K) (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (markCircuit bits K d w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (flagWire bits w) =
        decide ((readTicket bits w x).val <
          FiniteDyadicRounding.tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  have hUpper : 2 ^ bits * d / (2 * K) ≤ 2 ^ bits := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2 * K)]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨y, hY, hFlag, hPres, hOther⟩ :=
    nativeTicketInterval_basis bits 0 (2 ^ bits * d / (2 * K)) w zero spare x hz ha hza hZero
      (Nat.zero_le _) hUpper hHigh hClean
  refine ⟨y, hY, ?_, hPres, hOther⟩
  rw [flagWire, hFlag, readTicket, ticketOfBits_restrict, sourceMarkTicketCount_true]
  simp

/-- Each family is selected by a single half-open interval, including the
empty family holding the rounding deficit. -/
def familyCircuit {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) : Layered n :=
  let sizes := sourceDefectFamilyTicketWidths (2 ^ bits)
  let low := FiniteDyadicRounding.intervalStart 121 sizes i
  nativeTicketInterval bits low (low + sizes i) w zero spare

theorem familyCircuit_basis {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) (x : Qubits n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hZero : x zero = false)
    (hHigh : restrictBasis w x bits = false)
    (hClean : ∀ j, bits + 1 ≤ j → j ≤ 3 * (bits + 1) + 2 → restrictBasis w x j = false) :
    ∃ y, runLayered (familyCircuit bits i w zero spare) (basisAmplitudes x) = basisAmplitudes y ∧
      y (flagWire bits w) = decide ((sourceDefectFamilyTicket (2 ^ bits) (readTicket bits w x)).1 = i) ∧
      (∀ j : Fin (bits + 1), y (w ⟨j.val, by omega⟩) = x (w ⟨j.val, by omega⟩)) ∧
      (∀ j : Fin n, (∀ k, w k ≠ j) → y j = x j) := by
  let sizes := sourceDefectFamilyTicketWidths (2 ^ bits)
  let lo := FiniteDyadicRounding.intervalStart 121 sizes i
  have hHi : lo + sizes i ≤ 2 ^ bits := sourceDefectFamilyTicket_end_le _ i
  have hLo : lo ≤ 2 ^ bits := (Nat.le_add_right lo (sizes i)).trans hHi
  obtain ⟨y, hY, hFlag, hPres, hOther⟩ :=
    nativeTicketInterval_basis bits lo (lo + sizes i) w zero spare x hz ha hza hZero hLo hHi hHigh hClean
  refine ⟨y, hY, ?_, hPres, hOther⟩
  rw [flagWire, hFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h := (sourceDefectFamilyTicket_select_iff (2 ^ bits) (readTicket bits w x) i).symm
  rw [readTicket, ticketOfBits_restrict] at h
  exact h

theorem familyCircuit_numInstr_le {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (familyCircuit bits i w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) :=
  nativeTicketInterval_numInstr_le _ _ _ _ _ _

theorem markCircuit_numInstr_le {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    numInstr (markCircuit bits K d w zero spare) ≤ 1050 * (8 * (bits + 1) + 3) :=
  nativeTicketInterval_numInstr_le _ _ _ _ _ _

theorem familyCircuit_valid {n : ℕ} (bits : ℕ) (i : Fin 121)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ familyCircuit bits i w zero spare, LayerOk l :=
  nativeTicketInterval_valid _ _ _ _ _ _

theorem markCircuit_valid {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n) :
    ∀ l ∈ markCircuit bits K d w zero spare, LayerOk l :=
  nativeTicketInterval_valid _ _ _ _ _ _

end SourceMarkNativeTicket

end QSampVerif
