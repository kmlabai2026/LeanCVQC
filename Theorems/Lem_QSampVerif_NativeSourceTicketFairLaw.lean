import Theorems.Lem_QSampVerif_NativeSourceTicketFairWires

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate HNTest
open scoped Classical

private def markedTicketFairIndex (bits K : ℕ) :
    Fin (K*(bits+bits)) ≃ Fin K × (Fin bits ⊕ Fin bits) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm)

private def emptySeed (n : ℕ) : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun i => Fin.elim0 i⟩

private def markedTicketFairEquiv (bits K : ℕ) :
    Qubits (K*(bits+bits)) ≃ (Fin K → Fin (2^bits) × Fin (2^bits)) :=
  ((Equiv.arrowCongr (markedTicketFairIndex bits K) (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ =>
      (Equiv.sumArrowEquivProdArrow _ _ Bool).trans (Equiv.prodCongr (ticketEquiv bits) (ticketEquiv bits)))

private theorem markedTicketFairEquiv_apply {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (a : Qubits (K*(bits+bits))) (i : Fin K) :
    (markedTicketSlot bank i).tickets (Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a) =
      markedTicketFairEquiv bits K a i := by
  let e := markedTicketFairIndex bits K
  let L := markedTicketSlot bank i
  let x := Steane.replaceBits (markedTicketFairArray bank) (fun _ => false) a
  have h (q : Fin bits ⊕ Fin bits) : x (L.fairWires q) = a (e.symm (i,q)) := by
    have he : markedTicketFairArray bank (e.symm (i,q)) = L.fairWires q := by
      change (markedTicketFairWire bank) (e (e.symm (i,q))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← he]
    exact Steane.replaceBits_inside _ _ _ _
  rw [L.tickets_eq_fairWires x]
  change (ticketEquiv bits (fun j => x (L.fairWires (.inl j))),ticketEquiv bits (fun j => x (L.fairWires (.inr j)))) =
    (ticketEquiv bits (fun j => a (e.symm (i,.inl j))),ticketEquiv bits (fun j => a (e.symm (i,.inr j))))
  exact congrArg₂ Prod.mk (congrArg (ticketEquiv bits) (funext fun j => h (.inl j)))
    (congrArg (ticketEquiv bits) (funext fun j => h (.inr j)))

private theorem markedTicketFair_eq_of_tickets {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) {x y : Qubits n}
    (h : ∀ i, (markedTicketSlot bank i).tickets x = (markedTicketSlot bank i).tickets y) :
    x ∘ markedTicketFairArray bank = y ∘ markedTicketFairArray bank := by
  funext j
  let e := markedTicketFairIndex bits K
  exact congrFun ((markedTicketSlot bank (e j).1).fairWires_read_eq (h (e j).1)) (e j).2

/-- The actual native mark/family sampler on its coherent fair input
has the exact independent dyadic law for every complete retained tape. -/
theorem markedTicketTapeCircuit_fair_mass {bits K n : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (d : ℕ) (hd : d ≤ K)
    (target : Fin K → Bool × Option SourceDefectFamily) :
    let layout := markedTicketTapeLayout bank (emptySeed n)
    let event (y : Qubits n) := decide (∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i)
    let ψ := runLayered (markedTicketTapeCircuit bank d)
      (runLayered (fairTapeCircuit (markedTicketFairArray bank)) (zeroState n))
    (∑ y : Qubits n, if event y then ‖ψ y‖^2 else 0) =
      ∏ i, FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro layout event ψ
  let e := markedTicketFairArray bank
  let width := K*(bits+bits)
  let x (a : Qubits width) := Steane.replaceBits e (fun _ => false) a
  let body := markedTicketTapeCircuit bank d
  let draw (a : Qubits width) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) (markedTicketFairEquiv bits K a i)
  have hBasis (a : Qubits width) :
      ∃ y, runLayered body (basisAmplitudes (x a)) = basisAmplitudes y ∧ y ∘ e = a ∧
        event y = decide (∀ i, draw a i = target i) := by
    obtain ⟨y,hy,_,hRead,_,hTickets⟩ := markedTicketTapeCircuit_reads bank (emptySeed n) (fun i => Fin.elim0 i) d hd (x a)
      (markedTicketFairArray_ready bank a)
    have hInitial : x a ∘ e = a := by
      funext j
      change Steane.replaceBits e (fun _ => false) a (e j) = a j
      exact Steane.replaceBits_inside e (fun _ => false) a j
    have hSeed : y ∘ e = a := (markedTicketFair_eq_of_tickets bank hTickets).trans hInitial
    refine ⟨y,hy,hSeed,?_⟩
    change decide (∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i) = _
    change layout.read y = _ at hRead
    rw [hRead]
    have hDraw (i : Fin K) :
        nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = draw a i :=
      congrArg (nativeSourceTicketDraw K d (2^bits)) (markedTicketFairEquiv_apply bank a i)
    simp only [hDraw]
  have hOrth (a : Qubits width) (y : Qubits n)
      (h : runLayered body (basisAmplitudes (x a)) y ≠ 0) : y ∘ e = a := by
    obtain ⟨z,hz,hRead,_⟩ := hBasis a
    have he : y = z := by
      by_contra hne
      rw [hz] at h
      exact h (by simp [basisAmplitudes,hne])
    exact he.symm ▸ hRead
  change (∑ y : Qubits n, if event y then ‖runLayered body (runLayered (fairTapeCircuit e) (zeroState n)) y‖^2 else 0) = _
  rw [fairTapeCircuit_event e body (fun y => y ∘ e) event hOrth]
  have hSum (a : Qubits width) : (∑ y : Qubits n,
      if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else 0) =
        if ∀ i, draw a i = target i then 1 else 0 := by
    obtain ⟨z,hz,_,hEvent⟩ := hBasis a
    rw [hz,Finset.sum_eq_single z]
    · simp [basisAmplitudes,hEvent]
    · intro y _ hy
      simp [basisAmplitudes,hy]
    · simp
  have hSumAll : (∑ a : Qubits width, ∑ y : Qubits n,
      if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else (0 : ℝ)) =
        ∑ a : Qubits width, if ∀ i, draw a i = target i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl (fun a _ => hSum a)
  change ((2 : ℝ)^width)⁻¹ * (∑ a : Qubits width, ∑ y : Qubits n,
    if event y then ‖runLayered body (basisAmplitudes (x a)) y‖^2 else 0) = _
  rw [hSumAll]
  let payoff (a : Fin K → Fin (2^bits) × Fin (2^bits)) : ℝ :=
    if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then 1 else 0
  have hReindex : (∑ a : Qubits width, if ∀ i, draw a i = target i then (1 : ℝ) else 0) =
      ∑ a, payoff a := Equiv.sum_comp (markedTicketFairEquiv bits K) payoff
  rw [hReindex,Finset.mul_sum]
  have hWeight : ((2 : ℝ)^width)⁻¹ = ((1 : ℝ)/(2^bits : ℕ))^(2*K) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,one_div,← inv_pow,← pow_mul]
    congr 1
    unfold width
    ring
  simp only [payoff,mul_ite,mul_one,mul_zero,hWeight]
  exact nativeSourceTicketTape_mass (2^bits) K d (pow_pos (by decide) _) hd target

end QSampVerif.SourceMarkNativeTicket
