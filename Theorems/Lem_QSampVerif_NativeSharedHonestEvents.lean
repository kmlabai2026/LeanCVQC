import Theorems.Lem_QSampVerif_NativeSharedReplyWords
import Theorems.Lem_QSampVerif_ProtocolHonestOutput

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

private def acceptedEvent (output : Option Str) (event : Finset Str) : Bool :=
  (output.map (fun s => decide (s ∈ event))).getD false

private def eventVerifier (V : ClassicalVerifier) (event : Finset Str) : ClassicalVerifier :=
  { V with output := fun view => if acceptedEvent (V.output view) event then some [true] else none }

private theorem outDist_eventVerifier (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (event : Finset Str) :
    outDist (eventVerifier V event) P lam C (some [true]) = ∑ s ∈ event, outDist V P lam C (some s) := by
  let x := commonInput lam C
  let count := V.rounds x
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let V' := eventVerifier V event
  change w*(∑ tape : Qubits (V.coinLen x), runParty (V'.party x (List.ofFn tape)) P count (some [true])) =
    ∑ s ∈ event, w*(∑ tape : Qubits (V.coinLen x), runParty (V.party x (List.ofFn tape)) P count (some s))
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tape _
  let next := fun tr => (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
  let output := fun tr => V.output (V.view x (List.ofFn tape) tr)
  let test := fun tr => acceptedEvent (output tr) event
  have hEvent := runFrom_event_eq_sum P next output 0 count [] (zeroState P.n) event
  refine Eq.trans ?_ hEvent
  change runFrom (adaptiveParty next (fun tr => if test tr then some [true] else none)) P (some [true]) 0 count [] (zeroState P.n) =
    runFrom (adaptiveParty next (fun tr => some [test tr])) P (some [true]) 0 count [] (zeroState P.n)
  simp only [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro path _
  cases test (adaptivePath P next 0 count path [] (zeroState P.n)).1 <;> simp

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- The finite physical path formula for an accepted event on the
original core, indexed by the original complete padded replies. -/
def SharedEvalEventPathLaw (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i))) ∧
      (∑ s ∈ event, outDist V (Q M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0

/-- The finite event law retains a certificate for each original physical
command evaluated in the accepted report sum. -/
def SharedEvalEventPathLawWith (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        ∀ r ∈ records tape a raw, certified (List.ofFn tape) (terminal tape a raw) (P.steps.length+r.1.val) r.2.toCommand) ∧
      (∑ s ∈ event, outDist V (Q M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0

theorem outDist_event_eq_sharedEvalCoreReplyWords_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    SharedEvalEventPathLawWith M P gates reports rounds V lam C event certified := by
  unfold SharedEvalEventPathLawWith
  intro x next accept init path rows terminal
  let W := eventVerifier V event
  have hAccept (tape : Qubits (V.coinLen x)) (tr : Transcript) :
      W.output (W.view x (List.ofFn tape) tr) = some [true] ↔ accept tape tr = true := by
    change (if accept tape tr then some [true] else none) = some [true] ↔ _
    cases accept tape tr <;> simp
  have hCommands : ProtocolEvalCommandSpecWith W lam C P.steps.length P.n gates reports certified := by
    intro tape tr k _ hLen hStart hStop hEvent
    apply hSpec tape tr k hLen hStart hStop
    change (if acceptedEvent (V.output (V.view x tape tr)) event then some [true] else none).isSome = true at hEvent
    cases h : V.output (V.view x tape tr) with
    | none => simp [acceptedEvent,h] at hEvent
    | some s => rfl
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCoreReplyWords_with M P gates reports rounds W lam C [true]
    hRounds certified hCommands hDecoder
  refine ⟨records,fun tape a raw h => hRecords tape a raw ((hAccept tape (terminal tape a raw)).mpr h),?_⟩
  rw [← outDist_eventVerifier, hMass]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  change Qubits (V.coinLen x) at tape
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro raw _
  let mass := bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2)
  change (if W.output (W.view x (List.ofFn tape) (terminal tape a raw)) = some [true] then mass else 0) =
    if accept tape (terminal tape a raw) = true then mass else 0
  exact if_congr (hAccept tape (terminal tape a raw)) rfl rfl

/-- The actual honest mass of an accepted event is a finite array sum
of its physical continuations on the original prover core. -/
theorem outDist_event_eq_sharedEvalCoreReplyWords (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    SharedEvalEventPathLaw M P gates reports rounds V lam C event := by
  unfold SharedEvalEventPathLaw
  intro x next accept init path rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_event_eq_sharedEvalCoreReplyWords_with M P gates reports rounds
    V lam C event hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a raw h => ⟨(hRecords tape a raw h).1,(hRecords tape a raw h).2.1⟩,hMass⟩

end

end QSampVerif.NativeEvalProgram
