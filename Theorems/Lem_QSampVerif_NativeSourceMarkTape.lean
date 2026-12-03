import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler
import Theorems.Lem_QSampVerif_NativeFairTape

set_option autoImplicit false

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity ReversibleBitGate NativeTapeTemplate

/-- A deterministic reversible computation after fair coin preparation
has the physical uniform probability of its exact classical predicate. -/
private theorem fairTape_deterministic_event {n k : ℕ} (w : Fin k ↪ Fin n) (c : Layered n)
    (event : Qubits n → Bool) (p : Qubits k → Bool)
    (hBasis : ∀ a, ∃ y, runLayered c (basisAmplitudes (Steane.replaceBits w (fun _ => false) a)) = basisAmplitudes y ∧
      y ∘ w = a ∧ event y = p a) :
    (∑ x : Qubits n, if event x then ‖runLayered c (runLayered (fairTapeCircuit w) (zeroState n)) x‖ ^ 2 else 0) =
      (2 ^ k : ℝ)⁻¹ * ∑ a : Qubits k, if p a then 1 else 0 := by
  have hOrth (a : Qubits k) (x : Qubits n)
      (hx : runLayered c (basisAmplitudes (Steane.replaceBits w (fun _ => false) a)) x ≠ 0) :
      x ∘ w = a := by
    obtain ⟨y, hy, hRead, _⟩ := hBasis a
    rw [hy] at hx
    by_cases he : x = y
    · simpa only [he] using hRead
    · simp [basisAmplitudes, he] at hx
  rw [fairTapeCircuit_event w c (fun x => x ∘ w) event hOrth]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨y, hy, _, hp⟩ := hBasis a
  rw [hy, Finset.sum_eq_single y]
  · simp [basisAmplitudes, hp]
  · intro z _ hz
    simp [basisAmplitudes, hz]
  · simp

/-- The fair mark ticket uses the comparator's low wires. -/
def markTicketWires {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) : Fin bits ↪ Fin n where
  toFun i := w ⟨i.val, by omega⟩
  inj' := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun j : Fin (3 * (bits + 1) + 3) => j.val) (w.injective h)

private theorem markTicket_aux_off {n : ℕ} (bits : ℕ) (w : Fin (3 * (bits + 1) + 3) ↪ Fin n)
    (j : Fin (3 * (bits + 1) + 3)) (h : bits ≤ j.val) :
    w j ∉ Set.range (markTicketWires bits w) := by
  rintro ⟨i, hi⟩
  have he := congrArg (fun t : Fin (3 * (bits + 1) + 3) => t.val) (w.injective hi)
  change i.val = j.val at he
  have ht := i.isLt
  omega

private theorem uniform_prefix_mass (m threshold : ℕ) (hThreshold : threshold ≤ m) :
    (∑ i : Fin m, if i.val < threshold then (1 : ℝ) else 0) = threshold := by
  have hCard : ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < threshold)).card = threshold := by
    rw [← Fintype.card_subtype]
    let e : {i : Fin m // i.val < threshold} ≃ Fin threshold :=
      { toFun := fun i => ⟨i.1.val, i.2⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hThreshold⟩, i.isLt⟩
        left_inv := fun i => Subtype.ext (Fin.ext rfl)
        right_inv := fun i => Fin.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, hCard, nsmul_eq_mul, mul_one]

/-- Measuring the actual native mark comparator after fair Hadamards
has the exact dyadic rounded mark probability. -/
theorem markCircuit_fair_probability {n : ℕ} (bits K d : ℕ)
    (w : Fin (3 * (bits + 1) + 3) ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ j, w j ≠ zero) (ha : ∀ j, w j ≠ spare) (hza : zero ≠ spare) (hd : d ≤ K) :
    let c := markCircuit bits K d w zero spare
    let ψ := runLayered c (runLayered (fairTapeCircuit (markTicketWires bits w)) (zeroState n))
    (∑ x : Qubits n, if x (flagWire bits w) then ‖ψ x‖ ^ 2 else 0) =
      (FiniteDyadicRounding.tickets (2 ^ bits) (sourceMarkCoin ((d : ℝ) / (2 * K))) false true : ℝ) / ((2 ^ bits : ℕ) : ℝ) := by
  let e := markTicketWires bits w
  let threshold := 2 ^ bits * d / (2 * K)
  have hThreshold : threshold ≤ 2 ^ bits := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2 * K)]
    exact Nat.mul_le_mul_left _ (by omega)
  let p (a : Qubits bits) := decide ((ticketEquiv bits a).val < threshold)
  have hBasis (a : Qubits bits) :
      ∃ y, runLayered (markCircuit bits K d w zero spare)
        (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) = basisAmplitudes y ∧
        y ∘ e = a ∧ y (flagWire bits w) = p a := by
    let x := Steane.replaceBits e (fun _ => false) a
    have hZero : x zero = false := Steane.replaceBits_outside _ _ _ _ (by
      rintro ⟨j, h⟩
      exact hz ⟨j.val, by omega⟩ h)
    have hClean (j : ℕ) (hj : bits ≤ j) : restrictBasis w x j = false := by
      unfold restrictBasis
      split
      next hp => exact Steane.replaceBits_outside _ _ _ _ (markTicket_aux_off bits w ⟨j, hp⟩ hj)
      next => rfl
    obtain ⟨y, hY, hFlag, hPres, _⟩ := markCircuit_basis bits K d w zero spare x hz ha hza hZero hd
      (hClean bits le_rfl) (fun j hj _ => hClean j (by omega))
    have hTicket : readTicket bits w x = ticketEquiv bits a := by
      unfold readTicket
      change ticketOfBits bits (fun j => _) = ticketOfBits bits a
      congr 1
      funext j
      have hj : j.val < 3 * (bits + 1) + 3 := by omega
      simp only [restrictBasis, dif_pos hj]
      exact Steane.replaceBits_inside _ _ _ j
    refine ⟨y, hY, ?_, ?_⟩
    · funext j
      exact (hPres ⟨j.val, by omega⟩).trans (Steane.replaceBits_inside _ _ _ j)
    · rw [hFlag, hTicket, sourceMarkTicketCount_true]
  dsimp only
  rw [fairTape_deterministic_event e (markCircuit bits K d w zero spare) (fun x => x (flagWire bits w)) p hBasis]
  have hCount := Equiv.sum_comp (ticketEquiv bits) (fun i => if i.val < threshold then (1 : ℝ) else 0)
  change (2 ^ bits : ℝ)⁻¹ * (∑ a : Qubits bits, if decide ((ticketEquiv bits a).val < threshold) then 1 else 0) = _
  simp only [decide_eq_true_eq]
  rw [hCount, uniform_prefix_mass (2 ^ bits) threshold hThreshold, sourceMarkTicketCount_true]
  norm_cast
  ring

end QSampVerif.SourceMarkNativeTicket
