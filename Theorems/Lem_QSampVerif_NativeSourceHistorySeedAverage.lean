import Theorems.Lem_QSampVerif_NativeSourceScheduledSeedLaw
import Theorems.Lem_QSampVerif_NativeSourceScheduledFairPrefix
import Theorems.Lem_QSampVerif_NativeSourceProtectedCoinBlocks

set_option autoImplicit false
set_option maxRecDepth 9800
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts SourceMarkNativeTicket
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem basisFamily_readout {I : Type*} [Fintype I] {m : ℕ}
    (ready : I → Qubits m) (h : Function.Injective ready) (a : ℂ) (event : Qubits m → Prop) :
    let ψ := ∑ i, a • basisAmplitudes (ready i)
    (∑ y, if event y then ‖ψ y‖^2 else 0) = ‖a‖^2 * ∑ i, if event (ready i) then 1 else 0 := by
  intro ψ
  have hPoint (y : Qubits m) : ‖ψ y‖^2 = ∑ i, if y = ready i then ‖a‖^2 else 0 := by
    by_cases he : ∃ i, y = ready i
    · obtain ⟨i,rfl⟩ := he
      have hZero (j : I) (_ : j ∈ (Finset.univ : Finset I)) (hj : j ≠ i) : ready i ≠ ready j :=
        fun e => hj (h e.symm)
      rw [Finset.sum_eq_single i]
      · have hValue : ψ (ready i) = a := by
          dsimp only [ψ]
          rw [Finset.sum_apply,Finset.sum_eq_single i]
          · simp [basisAmplitudes]
          · intro j hj hi
            simp [basisAmplitudes,hZero j hj hi]
          · simp
        rw [hValue,if_pos rfl]
      · intro j hj hi
        exact if_neg (hZero j hj hi)
      · simp
    · have hOff (i : I) : y ≠ ready i := fun h => he ⟨i,h⟩
      simp [ψ,Finset.sum_apply,basisAmplitudes,hOff]
  simp_rw [hPoint,Finset.mul_sum]
  have hSingle (y : Qubits m) : (if event y then ∑ i, (if y = ready i then ‖a‖^2 else 0) else 0) =
      ∑ i, if y = ready i then (if event (ready i) then ‖a‖^2 else 0) else 0 := by
    by_cases hy : event y
    · rw [if_pos hy]
      exact Finset.sum_congr rfl (fun i _ => by by_cases hi : y = ready i <;> simp_all)
    · apply Eq.symm
      rw [if_neg hy]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : y = ready i <;> simp_all
  simp_rw [hSingle]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

private theorem sum_by_seed {I J : Type*} [Fintype I] [Fintype J] (read : I → J) (w : ℝ) (f : J → ℝ) :
    w * ∑ i, f (read i) = ∑ j, (w * ∑ i, if read i = j then 1 else 0) * f j := by
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  rw [Finset.sum_comm]
  simp

def sourceTapeEntries {K : ℕ} (tape : RSPMarkedTape K) (i : Fin K) : Bool × Option SourceDefectFamily :=
  (tape.marks i,tape.families i)

def sourceTapeOfEntries {K : ℕ} (z : Fin K → Bool × Option SourceDefectFamily) : RSPMarkedTape K :=
  ⟨fun i => (z i).1,fun i => (z i).2⟩

noncomputable def sourceTapeEntryWeight (K bits d : ℕ) (z : Bool × Option SourceDefectFamily) : ℝ :=
  FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false z.1 *
    ((sourceDefectFamilyTicketCount (2^bits) z.2 : ℝ)/(2^bits : ℕ))

/-- Every function of the original private seed and the logical tape
can be averaged using independent rounded draws at the retained ranks. -/
theorem scheduledFairInputs_average {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length) :
    let K := modes.length
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (baseWidth original rounds K bits diagnosis continuation policy+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let fair := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    let N := protectedWidth original rounds bits+K*(bits+bits)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ (ready : Qubits N → Qubits area), (∀ a, ready a ∘ fair = a) →
      (runLayered prepass (zeroState area) = ∑ a, (uniformFactor^N) • basisAmplitudes (ready a)) →
      ∀ F : NativeSourceHistoryInputs rounds K bits → ℝ,
    ‖uniformFactor^N‖^2 * (∑ a, F (nativeSourceHistoryInputs (original := original) (ready a ∘ place))) =
      rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ i, sourceTapeEntryWeight K bits d (z i)) *
          F (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
            (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2) := by
  intro K reserved area place fair N prepass ready hFair hPrepass F
  let key (y : Qubits area) :=
    ((y ∘ place) ∘ protectedCoins original rounds K bits,sourceTapeEntries ((tapeLayout original rounds K bits).read (y ∘ place)))
  let score (x : Qubits (protectedWidth original rounds bits) × (Fin K → Bool × Option SourceDefectFamily)) :=
    let b := sourceProtectedCoinBlocks original rounds bits x.1
    F (NativeSourceHistoryInputs.ofBlocks (List.ofFn b.1) (sourceTapeOfEntries x.2) b.2)
  let a := uniformFactor^N
  have hKey (y : Qubits area) : score (key y) = F (nativeSourceHistoryInputs (original := original) (y ∘ place)) := by
    rw [nativeSourceHistoryInputs_eq_protected]
    rfl
  have hInjective : Function.Injective ready := fun x y h => (hFair x).symm.trans ((congrArg (· ∘ fair) h).trans (hFair y))
  have hMass (s : Qubits (protectedWidth original rounds bits)) (z : Fin K → Bool × Option SourceDefectFamily) :
      ‖a‖^2 * (∑ i, @ite ℝ (key (ready i) = (s,z)) (Classical.propDecidable _) 1 0) =
        ((2 : ℝ)^(protectedWidth original rounds bits))⁻¹ * ∏ i, sourceTapeEntryWeight K bits d (z i) := by
    have hRead := basisFamily_readout ready hInjective a (fun y => key y = (s,z))
    dsimp only at hRead
    refine hRead.symm.trans ?_
    have hPrep : (∑ i, a • basisAmplitudes (ready i)) = runLayered prepass (zeroState area) := hPrepass.symm
    rw [hPrep]
    have hSeed := scheduledCircuit_seedTape_mass (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth hd s z
    dsimp only at hSeed
    refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_)) hSeed
    refine @ite_cond_congr ℝ _ _ (Classical.propDecidable _) _ _ _ (propext ?_)
    simp only [decide_eq_true_eq,key,Prod.mk.injEq,funext_iff,sourceTapeEntries]
    rfl
  simp_rw [← hKey]
  change ‖a‖^2 * (∑ i, score ((key ∘ ready) i)) = _
  rw [sum_by_seed (key ∘ ready) (‖a‖^2) score,Fintype.sum_prod_type]
  unfold rspFairAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change (‖a‖^2 * (∑ i, @ite ℝ (key (ready i) = (s,z)) (Classical.propDecidable _) 1 0)) * score (s,z) = _
  rw [hMass s z,mul_assoc]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
