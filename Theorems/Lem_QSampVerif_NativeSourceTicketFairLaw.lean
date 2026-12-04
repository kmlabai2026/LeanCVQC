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
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (x : Qubits n) (a : Qubits (K*(bits+bits)))
    (hArray : x ∘ markedTicketFairArray bank = a) (i : Fin K) :
    (markedTicketSlot bank i).tickets x = markedTicketFairEquiv bits K a i := by
  let e := markedTicketFairIndex bits K
  let L := markedTicketSlot bank i
  have h (q : Fin bits ⊕ Fin bits) : x (L.fairWires q) = a (e.symm (i,q)) := by
    have he : markedTicketFairArray bank (e.symm (i,q)) = L.fairWires q := by
      change (markedTicketFairWire bank) (e (e.symm (i,q))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← he]
    exact congrFun hArray _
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
      congrArg (nativeSourceTicketDraw K d (2^bits)) (markedTicketFairEquiv_apply bank (x a) a hInitial i)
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

/-- The coherent fair array carries both the original and auxiliary
source coins and the independent pair of tickets for every retained rank. -/
def markedSourceFairArray {bits K n size : ℕ} (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n)
    (seed : Fin size ↪ Fin n) (hOff : ∀ j, seed j ∉ Set.range bank) : Fin (size+K*(bits+bits)) ↪ Fin n :=
  finSumFinEquiv.symm.toEmbedding.trans
    { toFun := Sum.elim seed (markedTicketFairArray bank)
      inj' := by
        have hTicket (i : Fin (K*(bits+bits))) : markedTicketFairArray bank i ∈ Set.range bank := by
          let q := markedTicketFairIndex bits K i
          obtain ⟨j,hj⟩ := markedTicket_fair_in_slot bank q.1 q.2
          exact ⟨(q.1,j),hj⟩
        intro i j h
        rcases i with i | i <;> rcases j with j | j
        · exact congrArg Sum.inl (seed.injective h)
        · change seed i = markedTicketFairArray bank j at h
          exact (hOff i (h.symm ▸ hTicket j)).elim
        · change markedTicketFairArray bank i = seed j at h
          exact (hOff j (h ▸ hTicket i)).elim
        · exact congrArg Sum.inr ((markedTicketFairArray bank).injective h) }

/-- Every joint original seed and completed ticket tape has exactly
its uniform seed mass times the independent rounded ticket mass. -/
theorem markedSourceFairArray_mass {bits K n size : ℕ}
    (bank : Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin n) (seed : Fin size ↪ Fin n)
    (hOff : ∀ j, seed j ∉ Set.range bank) (d : ℕ) (hd : d ≤ K)
    (seedValue : Qubits size) (target : Fin K → Bool × Option SourceDefectFamily) :
    let layout := markedTicketTapeLayout bank seed
    let e := markedSourceFairArray bank seed hOff
    let event (y : Qubits n) := decide (y ∘ seed = seedValue ∧
      ∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i)
    let ψ := runLayered (markedTicketTapeCircuit bank d) (runLayered (fairTapeCircuit e) (zeroState n))
    (∑ y : Qubits n, if event y then ‖ψ y‖^2 else 0) =
      (2^size : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  intro layout e event ψ
  let len := K*(bits+bits)
  let ticket := markedTicketFairArray bank
  let u : Qubits (size+len) ≃ Qubits size × Qubits len :=
    ((Equiv.arrowCongr (finSumFinEquiv.symm : Fin (size+len) ≃ Fin size ⊕ Fin len) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))
  let x (a : Qubits (size+len)) := Steane.replaceBits e (fun _ => false) a
  let v (a : Qubits (size+len)) := Steane.replaceBits ticket (fun _ => false) (u a).2
  let word := markedTicketTapeCircuit bank d
  let draws (t : Qubits len) (i : Fin K) := nativeSourceTicketDraw K d (2^bits) (markedTicketFairEquiv bits K t i)
  have hLeft (j : Fin size) : e (finSumFinEquiv (.inl j)) = seed j := by
    change Sum.elim seed ticket (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hRight (j : Fin len) : e (finSumFinEquiv (.inr j)) = ticket j := by
    change Sum.elim seed ticket (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hSplit (y : Qubits n) : u (y ∘ e) = (y ∘ seed,y ∘ ticket) := by
    exact congrArg₂ Prod.mk (funext fun j => congrArg y (hLeft j)) (funext fun j => congrArg y (hRight j))
  have hInputs (a : Qubits (size+len)) : u a = (x a ∘ seed,x a ∘ ticket) := by
    have ha : x a ∘ e = a := funext (Steane.replaceBits_inside e (fun _ => false) a)
    exact (congrArg u ha).symm.trans (hSplit (x a))
  have hReady (a : Qubits (size+len)) (i : Fin K) : (markedTicketSlot bank i).ready (x a) := by
    apply ((placedSlot_input_congr (markedTicketSlotPlace bank i) (x a) (v a) ?_).1).mpr
      (markedTicketFairArray_ready bank (u a).2 i)
    intro j hj
    by_cases ht : j ∈ Set.range ticket
    · obtain ⟨q,rfl⟩ := ht
      exact (congrFun (congrArg Prod.snd (hInputs a)) q).symm.trans
        (Steane.replaceBits_inside ticket _ _ q).symm
    · have hd : j ∉ Set.range e := by
        rintro ⟨q,hq⟩
        rcases h : finSumFinEquiv.symm q with l | r
        · have he : q = finSumFinEquiv (.inl l) := by rw [← h,Equiv.apply_symm_apply]
          rw [he,hLeft] at hq
          obtain ⟨b,hb⟩ := hj
          exact hOff l ⟨(i,b),hb.trans hq.symm⟩
        · have he : q = finSumFinEquiv (.inr r) := by rw [← h,Equiv.apply_symm_apply]
          rw [he,hRight] at hq
          exact ht ⟨r,hq⟩
      exact (Steane.replaceBits_outside e (fun _ => false) a j hd).trans
        (Steane.replaceBits_outside ticket (fun _ => false) (u a).2 j ht).symm
  have hBasis (a : Qubits (size+len)) : ∃ y, runLayered word (basisAmplitudes (x a)) = basisAmplitudes y ∧
      y ∘ e = a ∧ event y = decide ((u a).1 = seedValue ∧ ∀ i, draws (u a).2 i = target i) := by
    obtain ⟨y,hy,hSeed,hRead,_,hTickets⟩ := markedTicketTapeCircuit_reads bank seed hOff d hd (x a) (hReady a)
    have hT := markedTicketFair_eq_of_tickets bank hTickets
    refine ⟨y,hy,u.injective ((hSplit y).trans ((congrArg₂ Prod.mk hSeed hT).trans (hInputs a).symm)),?_⟩
    have hDraw (i : Fin K) :
        nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = draws (u a).2 i :=
      congrArg (nativeSourceTicketDraw K d (2^bits))
        (markedTicketFairEquiv_apply bank (x a) (u a).2 (congrArg Prod.snd (hInputs a)).symm i)
    have hS : y ∘ seed = (u a).1 := hSeed.trans (congrArg Prod.fst (hInputs a)).symm
    change decide (y ∘ seed = seedValue ∧ ∀ i, ((layout.read y).marks i,(layout.read y).families i) = target i) = _
    rw [hRead,hS]
    change decide ((u a).1 = seedValue ∧ ∀ i,
      nativeSourceTicketDraw K d (2^bits) ((markedTicketSlot bank i).tickets (x a)) = target i) = _
    simp only [hDraw]
  have hOrth (a : Qubits (size+len)) (y : Qubits n)
      (h : runLayered word (basisAmplitudes (x a)) y ≠ 0) : y ∘ e = a := by
    obtain ⟨z,hz,hRead,_⟩ := hBasis a
    have he : y = z := by
      by_contra hne
      rw [hz] at h
      exact h (by simp [basisAmplitudes,hne])
    exact he.symm ▸ hRead
  change (∑ y : Qubits n, if event y then ‖runLayered word (runLayered (fairTapeCircuit e) (zeroState n)) y‖^2 else 0) = _
  rw [fairTapeCircuit_event e word (fun y => y ∘ e) event hOrth]
  let payoff (a : Qubits size × Qubits len) : ℝ :=
    if a.1 = seedValue ∧ ∀ i, draws a.2 i = target i then 1 else 0
  have hSum (a : Qubits (size+len)) : (∑ y : Qubits n,
      if event y then ‖runLayered word (basisAmplitudes (x a)) y‖^2 else 0) = payoff (u a) := by
    obtain ⟨z,hz,_,hEvent⟩ := hBasis a
    rw [hz,Finset.sum_eq_single z]
    · simp [basisAmplitudes,hEvent,payoff]
    · intro y _ hy
      simp [basisAmplitudes,hy]
    · simp
  rw [show (∑ a, ∑ y : Qubits n, if event y then ‖runLayered word (basisAmplitudes (x a)) y‖^2 else 0) =
      ∑ a, payoff (u a) from Finset.sum_congr rfl (fun a _ => hSum a),Equiv.sum_comp u payoff]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single seedValue]
  · have hSeedSum : (∑ t : Qubits len, payoff (seedValue,t)) =
        ∑ a : Fin K → Fin (2^bits) × Fin (2^bits),
          if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then (1 : ℝ) else 0 := by
      simp only [payoff,true_and]
      exact Equiv.sum_comp (markedTicketFairEquiv bits K) (fun a =>
        if ∀ i, nativeSourceTicketDraw K d (2^bits) (a i) = target i then (1 : ℝ) else 0)
    rw [hSeedSum,pow_add,mul_inv,mul_assoc]
    apply congrArg (fun p : ℝ => (2^size : ℝ)⁻¹ * p)
    rw [Finset.mul_sum]
    have hWeight : ((2 : ℝ)^(K*(bits+bits)))⁻¹ = ((1 : ℝ)/(2^bits : ℕ))^(2*K) := by
      simp only [Nat.cast_pow,Nat.cast_ofNat,one_div,← inv_pow,← pow_mul]
      congr 1
      ring
    simp only [mul_ite,mul_one,mul_zero,hWeight]
    exact nativeSourceTicketTape_mass (2^bits) K d (pow_pos (by decide) _) hd target
  · intro a _ ha
    simp [payoff,ha]
  · simp

end QSampVerif.SourceMarkNativeTicket
