import Theorems.Lem_QSampVerif_NativeSharedPipelineEvaluation
import Theorems.Lem_QSampVerif_NativeDisclosureRound
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence
import Theorems.Lem_QSampVerif_RSPFreshPrefixPaths

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HNTest.NativeMeasurement NativeEvalProgram
open scoped Classical

noncomputable section

/-- The original adaptive prefix branches carry the same transcript
and unnormalized core state when later native workspaces are appended. -/
theorem runFrom_adaptivePrefix_appendZero (P : Prover) (scratch : ℕ)
    (steps : List (RoundStep (P.n+scratch))) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (start count remaining : ℕ)
    (hProgram : ∀ j, start ≤ j → j < start+count →
      steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)))
    (history : Transcript) (ψ : QState P.n) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    runFrom (adaptiveParty next decision) Q z start (count+remaining) history (appendZeroState ψ scratch) =
      ∑ a : Path P start count,
        let leaf := adaptivePath P next start count a history ψ
        runFrom (adaptiveParty next decision) Q z (start+count) remaining leaf.1 (appendZeroState leaf.2 scratch) := by
  intro Q
  let hWidth := Nat.le_add_right P.n scratch
  let e := Fin.castLEEmb hWidth
  have hLift (s : RoundStep P.n) (msg : Str) (a : Qubits s.outW.length) (u : QState P.n) :
      response (some (widenPipelinePrefixStep hWidth s)) msg (appendZeroState u scratch) (outcomeRemap e s a) =
      appendZeroState (response (some s) msg u a) scratch := by
    let raw := List.ofFn (outcomeRemap e s a)
    have hW := rawResponse_reply (some (widenPipelinePrefixStep hWidth s)) msg (outcomeRemap e s a) (appendZeroState u scratch)
    have hP := rawResponse_reply (some (remapStep e s)) msg (outcomeRemap e s a) (appendZeroState u scratch)
    calc
      _ = rawResponse (some (widenPipelinePrefixStep hWidth s)) msg raw (appendZeroState u scratch) := hW.symm
      _ = rawResponse (some (remapStep e s)) msg raw (appendZeroState u scratch) := rawResponse_widenPipelinePrefixStep ..
      _ = response (some (remapStep e s)) msg (appendZeroState u scratch) (outcomeRemap e s a) := hP
      _ = _ := remapStep_reply_appendZero scratch s msg a u
  induction count generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (adaptiveParty next decision) Q z start remaining history (appendZeroState ψ scratch)
    simp
  | succ k ih =>
    have hProg : Q.steps[start]? = P.steps[start]?.map (widenPipelinePrefixStep hWidth) := hProgram start le_rfl (by omega)
    let cont (raw : Str) (u : QState Q.n) := runFrom (adaptiveParty next decision) Q z (start+1) (k+remaining)
      (history++[(next history,raw)]) u
    have hStep : runFrom (adaptiveParty next decision) Q z start ((k+1)+remaining) history (appendZeroState ψ scratch) =
        ∑ a : Outcome P.steps[start]?,
          cont (reply P.steps[start]? a) (appendZeroState (response P.steps[start]? (next history) ψ a) scratch) := by
      rw [Nat.succ_add]
      change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[start]? with
        | none => cont [] (appendZeroState ψ scratch)
        | some s => ∑ a : Qubits s.outW.length, cont (List.ofFn a)
            (response (some s) (next history) (appendZeroState ψ scratch) a)) = _
      simp only [pow_zero,inv_one,one_mul,Fintype.sum_unique,hProg]
      generalize hs : P.steps[start]? = s
      cases s with
      | none =>
        change cont [] (appendZeroState ψ scratch) = ∑ _ : Unit, cont [] (appendZeroState ψ scratch)
        simp
      | some s =>
        let map : Qubits s.outW.length ≃ Qubits (widenPipelinePrefixStep hWidth s).outW.length := outcomeRemap e s
        let term (a : Qubits (widenPipelinePrefixStep hWidth s).outW.length) :=
          cont (List.ofFn a) (response (some (widenPipelinePrefixStep hWidth s)) (next history) (appendZeroState ψ scratch) a)
        change (∑ a, term a) = _
        rw [← map.sum_comp term]
        apply Finset.sum_congr rfl
        intro a _
        change cont (List.ofFn (map a))
          (response (some (widenPipelinePrefixStep hWidth s)) (next history) (appendZeroState ψ scratch) (map a)) = _
        rw [show List.ofFn (map a) = List.ofFn a from outcomeRemap_word e s a]
        exact congrArg (cont (List.ofFn a)) (hLift s (next history) a ψ)
    rw [hStep]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have h := ih (start+1) (fun j hj hk => hProgram j (by omega) (by omega))
      (history++[(next history,reply P.steps[start]? a)]) (response P.steps[start]? (next history) ψ a)
    simpa only [cont,adaptivePath,show start+1+k = start+(k+1) by omega] using h

/-- The widened prover and the original prover have the same outcome
law at the end of their common adaptive prefix. -/
theorem runParty_adaptivePrefix_appendZero (P : Prover) (scratch : ℕ) (steps : List (RoundStep (P.n+scratch)))
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) (count : ℕ)
    (hProgram : ∀ j < count, steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch))) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    runParty (adaptiveParty next decision) Q count z = runParty (adaptiveParty next decision) P count z := by
  intro Q
  unfold runParty
  have h := runFrom_adaptivePrefix_appendZero P scratch steps next decision z 0 count 0
    (fun j _ hj => hProgram j (by simpa only [Nat.zero_add] using hj)) [] (zeroState P.n)
  simp only [Nat.add_zero,Nat.zero_add,appendZeroState_zeroState] at h
  rw [h,runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next 0 count a [] (zeroState P.n)
  change bornWeight (appendZeroState leaf.2 scratch) * (if decision leaf.1 = z then 1 else 0) =
    if decision leaf.1 = z then bornWeight leaf.2 else 0
  rw [appendZeroState_bornWeight]
  by_cases hf : decision leaf.1 = z <;> simp [hf]

end

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem appendSharedPipeline_prefix_step (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds i : ℕ) (hi : i < P.steps.length) :
    let scratch := rounds*(d.width A-d.data)
    (appendSharedPipeline A P d hData rounds).steps[i]? =
      P.steps[i]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) := by
  intro scratch
  let old := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch))
  let newer : List (RoundStep (P.n+scratch)) := List.ofFn fun j : Fin rounds => (sharedPipelineAt A P d hData rounds j).step A
  have hOld : i < old.length := by simpa only [old,List.length_map] using hi
  change (old++newer)[i]? = P.steps[i]?.map _
  rw [List.getElem?_append_left hOld]
  exact List.getElem?_map

/-- The concrete shared Eval prover receives each original preparation
branch in its original core, with all newly allocated intervals clear. -/
theorem runFrom_appendSharedPipeline_preparationPrefix (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds count remaining : ℕ) (hCount : count ≤ P.steps.length)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) :
    let Q := appendSharedPipeline A P d hData rounds
    let scratch := rounds*(d.width A-d.data)
    runParty (adaptiveParty next decision) Q (count+remaining) z =
      ∑ a : Path P 0 count,
        let leaf := adaptivePath P next 0 count a [] (zeroState P.n)
        runFrom (adaptiveParty next decision) Q z count remaining leaf.1 (appendZeroState leaf.2 scratch) := by
  intro Q scratch
  have h := runFrom_adaptivePrefix_appendZero P scratch Q.steps next decision z 0 count remaining
    (fun j _ hj => appendSharedPipeline_prefix_step A P d hData rounds j ((by simpa only [Nat.zero_add] using hj : j < count).trans_le hCount))
    [] (zeroState P.n)
  simp only [appendZeroState_zeroState,Nat.zero_add] at h
  exact h

/-- Evaluating only the original preparation decision gives the same
probability before and after the shared Eval prover is appended. -/
theorem runParty_appendSharedPipeline_preparation (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds count : ℕ) (hCount : count ≤ P.steps.length)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) :
    runParty (adaptiveParty next decision) (appendSharedPipeline A P d hData rounds) count z =
      runParty (adaptiveParty next decision) P count z := by
  exact runParty_adaptivePrefix_appendZero P _ (appendSharedPipeline A P d hData rounds).steps next decision z count
    (fun j hj => appendSharedPipeline_prefix_step A P d hData rounds j (hj.trans_le hCount))

/-- The accepted front of the final shared interpreter is the original
honest preparation experiment, on the same private tape. -/
theorem runParty_appendSharedPipeline_originalFront (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (front V : ClassicalVerifier) (x tape : Str) (hRounds : front.rounds x = P.steps.length)
    (hCap : V.msgBound x = front.msgBound x)
    (hNext : ∀ tr : Transcript, tr.length < front.rounds x →
      V.next (V.view x tape tr) = front.next (front.view x tape tr)) (z : Option Str) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let finish := fun tr => front.output (front.view x tape tr)
    runParty (adaptiveParty next finish) Q (front.rounds x) z = runParty (front.party x tape) P (front.rounds x) z := by
  intro Q next finish
  let scratch := rounds*(d.width A-d.data)
  have hPrefix (j : ℕ) (hj : j < front.rounds x) :
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) := by
    have hJ : j < P.steps.length := hRounds ▸ hj
    have hOld : j < P.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds j hOld
    change Q.steps[j]? = P.appendDisclosure.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) at h
    have he : P.appendDisclosure.steps[j]? = P.steps[j]? := List.getElem?_append_left hJ
    rw [he] at h
    exact h
  have hCore := runParty_adaptivePrefix_appendZero P scratch Q.steps next finish z (front.rounds x) hPrefix
  have hParty : runParty (adaptiveParty next finish) P (front.rounds x) z = runParty (front.party x tape) P (front.rounds x) z := by
    unfold runParty
    apply runFrom_congr_prefix P next (fun tr => (front.next (front.view x tape tr)).take (front.msgBound x)) finish finish
    · intro tail ht
      change tail.length < front.rounds x at ht
      simp only [List.nil_append]
      change (V.next (V.view x tape tail)).take (V.msgBound x) = _
      rw [hNext tail ht,hCap]
    · intros
      rfl
  exact hCore.trans hParty

end

end QSampVerif.NativeEvalProgram
