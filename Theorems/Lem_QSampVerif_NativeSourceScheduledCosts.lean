import Theorems.Lem_QSampVerif_NativeSourceScheduledFormat
import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent
import Theorems.Lem_QSampVerif_NativeBoundedStackBudget

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout SourceMarkNativeTicket

private theorem numInstr_flatMap_le {A : Type*} {m : ℕ} (xs : List A) (C : A → Layered m) (budget : ℕ)
    (h : ∀ i, numInstr (C i) ≤ budget) : numInstr (xs.flatMap C) ≤ xs.length * budget := by
  have hAdd (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  induction xs with
  | nil => simp [numInstr]
  | cons i xs ih =>
    rw [List.flatMap_cons,hAdd,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h i) ih).trans_eq (Nat.add_comm _ _)

namespace MarkedRuntimeAttempt

theorem prefixCircuit_numInstr_le {n N extra : ℕ} (A : Fin N → MarkedRuntimeAttempt n N extra)
    (prepass : Layered (arenaWidth n N extra)) (t budget : ℕ) (h : ∀ i, numInstr ((A i).circuit i) ≤ budget) :
    numInstr (prefixCircuit A prepass t) ≤ numInstr prepass + min t N * budget := by
  have hAdd (u v : Layered (arenaWidth n N extra)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  rw [prefixCircuit,singletonLayers_numInstr,hAdd]
  apply Nat.add_le_add_left
  simpa only [List.length_take,List.length_finRange] using
    numInstr_flatMap_le ((List.finRange N).take t) (fun i => (A i).circuit i) budget h

end MarkedRuntimeAttempt

namespace MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem ticketCircuit_numInstr_le (original rounds K bits d : ℕ) :
    numInstr (circuit original rounds K bits d) ≤ protectedWidth original rounds bits + K*(bits+bits) +
      K*(122*(1050*(8*(bits+1)+3))) := by
  have hAdd (u v : Layered (width original rounds K bits)) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  unfold circuit
  rw [hAdd,fairTapeCircuit_numInstr]
  apply Nat.add_le_add_left
  unfold markedTicketTapeCircuit
  simpa only [List.length_finRange] using numInstr_flatMap_le (List.finRange K)
    (fun i => (markedTicketSlot (ticketBank original rounds K bits) i).circuit K d)
    (122*(1050*(8*(bits+1)+3))) (fun i => (markedTicketSlot (ticketBank original rounds K bits) i).circuit_numInstr_le K d)

/-- Counting the literal scheduled first-message loader adds exactly the
bounded cost of its two precompiled message slots per attempt. -/
theorem scheduledCircuit_numInstr_le {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    numInstr (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth) ≤
      numInstr (circuit original rounds modes.length bits d) +
        (2*rounds) * (4*cap + numInstr (Padded.circuit M.toTM2ComputableAux cap time)) := by
  let base := baseWidth original rounds modes.length bits diagnosis continuation policy
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let init := placedCircuit P.n original rounds modes.length bits diagnosis continuation policy reserved d
  let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  change numInstr (init ++ programListCircuit M cap time layout words) ≤ _
  have hInit : numInstr init = numInstr (circuit original rounds modes.length bits d) :=
    NativeRoutedLookup.embedCircuit_numInstr _ _
  have hAdd (u v : Layered (arenaWidth P.n rounds (base+reserved))) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  rw [hAdd,hInit]
  exact Nat.add_le_add_left (programListCircuit_numInstr_le M cap time layout words) _

/-- The three bounded programs, the prior-abort copy, and both record
gathers account for every gate of the physical formatter. -/
theorem placedFormat_numInstr_le {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)) reserved)) :
    numInstr (placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit ≤
      1 + ((4*cap₀ + numInstr (Padded.circuit D.toTM2ComputableAux cap₀ t₀) +
          (4*cap₁ + numInstr (Padded.circuit C.toTM2ComputableAux cap₁ t₁)) + 90) +
        (4*cap₂ + numInstr (Padded.circuit P.toTM2ComputableAux cap₂ t₂) + 3)) := by
  have hAbort (extra : ℕ) : numInstr (priorAbortLoad n rounds extra i) ≤ 1 := by
    unfold priorAbortLoad
    split <;> simp [numInstr]
  have hAdd {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [placedFormat,PlacedMarkedFormat.append,PlacedMarkedFormat.abort,PlacedMarkedFormat.diagnosis,
    MarkedFormatterPorts.programCircuit,MarkedFormatterPorts.circuit,PlacedMarkedFormat.controls,markedPolicyProgramCircuit,hAdd]
  apply Nat.add_le_add (hAbort _)
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add (programCircuit_numInstr_le D cap₀ t₀ _ _) (programCircuit_numInstr_le C cap₁ t₁ _ _)
    · exact NativeWireGather.circuit_numInstr_le _
  · exact Nat.add_le_add (programCircuit_numInstr_le P cap₂ t₂ _ _) (NativeWireGather.circuit_numInstr_le _)

private theorem sourceClock_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- One fixed classical machine has one polynomial gate and wire bound
when its clock and capacity are chosen from the maximum source word
length and the minimum capacity required by its physical output ports. -/
theorem scheduledMachineClock_resources {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] :
    ∃ resource : Polynomial ℕ, ∀ (ell minimum : ℕ),
      let t := M.time.eval ell
      let cap := minimum + ell + t * pushMax M.tm.m
      minimum ≤ cap ∧
      (∀ l ≤ ell, M.time.eval l ≤ t ∧ l + t * pushMax M.tm.m ≤ cap) ∧
      cap + t + Padded.width M.toTM2ComputableAux cap t + numInstr (Padded.circuit M.toTM2ComputableAux cap t) ≤
        resource.eval (ell+minimum) := by
  obtain ⟨work,gates,hPadded⟩ := Padded.boundedCircuit_polynomials M
  let clock := 2*Polynomial.X + M.time * Polynomial.C (pushMax M.tm.m+1)
  let resource := clock + clock + work.comp clock + gates.comp clock
  refine ⟨resource,fun ell minimum => ?_⟩
  dsimp only
  let t := M.time.eval ell
  let cap := minimum+ell+t*pushMax M.tm.m
  let H := clock.eval (ell+minimum)
  have hClock : H = 2*(ell+minimum)+M.time.eval (ell+minimum)*(pushMax M.tm.m+1) := by
    simp only [H,clock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_C]
  have hTime : t ≤ M.time.eval (ell+minimum) := sourceClock_eval_monotone M.time (Nat.le_add_right ..)
  have hProduct : M.time.eval (ell+minimum)*(pushMax M.tm.m+1) =
      M.time.eval (ell+minimum)*pushMax M.tm.m+M.time.eval (ell+minimum) := Nat.mul_succ _ _
  have hCap : cap ≤ H := by
    rw [hClock,hProduct]
    unfold cap
    have hb := Nat.mul_le_mul_right (pushMax M.tm.m) hTime
    omega
  have hT : t ≤ H := by
    rw [hClock,hProduct]
    omega
  obtain ⟨hWidth,hGates⟩ := hPadded H cap t hCap hT
  refine ⟨by omega,fun l hl => ⟨sourceClock_eval_monotone M.time hl,by omega⟩,?_⟩
  simp only [resource,Polynomial.eval_add,Polynomial.eval_comp]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hCap hT) hWidth) hGates

end MarkedSourcePrepass

end QSampVerif.HNTest.NativeLabel
