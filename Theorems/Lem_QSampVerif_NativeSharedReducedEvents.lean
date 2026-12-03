import Theorems.Lem_QSampVerif_NativeSharedHonestEvents
import Theorems.Lem_QSampVerif_NativeSharedCoreEventEffect

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private theorem compactRecords_of_placed {n core gates reports : ℕ} (e : Fin n ↪ Fin core)
    (large : List (SharedEvalRecord core gates reports)) (hPlaced : ∀ r ∈ large, r.toCommand.PlacedOn e) :
    ∃ small : List (SharedEvalRecord n gates reports), List.Forall₂ (SharedEvalRecord.Placed e) small large := by
  induction large with
  | nil => exact ⟨[],List.Forall₂.nil⟩
  | cons r rs ih =>
    obtain ⟨small,hSmall⟩ := r.placed_of_command e (hPlaced r List.mem_cons_self)
    obtain ⟨rest,hRest⟩ := ih (fun s hs => hPlaced s (List.mem_cons_of_mem _ hs))
    exact ⟨small::rest,List.Forall₂.cons hSmall hRest⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- Evaluate an actual honest output event on the reduced input density
of the private tape's active computation wires. Every local branch uses
the literal chronological padded reports and the original acceptance. -/
def SharedEvalReducedEventPathLaw (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (event : Finset Str) (width : Str → ℕ) (e : ∀ tape, Fin (width tape) ↪ Fin P.n) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (fullProver M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ (large : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
          List (Fin rounds × SharedEvalRecord P.n gates reports))
      (small : ∀ tape : Qubits (V.coinLen x), Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
          List (SharedEvalRecord (width (List.ofFn tape)) gates reports)),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (large tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (large tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        List.Forall₂ (SharedEvalRecord.Placed (e (List.ofFn tape))) (small tape a raw) ((large tape a raw).map Prod.snd)) ∧
      (∑ s ∈ event, outDist V (fullProver M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            let input := (init tape a).2
            ((sharedEvalPathEffect (small tape a raw)) *
              referenceMarginal (e (List.ofFn tape)) (Matrix.vecMulVec input (star input))).trace.re else 0

theorem outDist_event_eq_sharedEvalReducedPaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (event : Finset Str) (width : Str → ℕ) (e : ∀ tape, Fin (width tape) ↪ Fin P.n)
    (hEvent : SharedEvalEventPathLawWith M P gates reports rounds V lam C event (fun tape _ _ cmd => cmd.PlacedOn (e tape))) :
    SharedEvalReducedEventPathLaw M P gates reports rounds V lam C event width e := by
  unfold SharedEvalReducedEventPathLaw
  intro x next accept init path rows terminal
  obtain ⟨large,hLarge,hMass⟩ := hEvent
  have hSmall (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) (raw : Fin rounds → Qubits reports) :
      ∃ small : List (SharedEvalRecord (width (List.ofFn tape)) gates reports),
        accept tape (terminal tape a raw) = true →
        List.Forall₂ (SharedEvalRecord.Placed (e (List.ofFn tape))) small ((large tape a raw).map Prod.snd) := by
    by_cases h : accept tape (terminal tape a raw) = true
    · obtain ⟨small,hPlaced⟩ := compactRecords_of_placed (e (List.ofFn tape)) ((large tape a raw).map Prod.snd) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (hLarge tape a raw h).2.2 s hs)
      exact ⟨small,fun _ => hPlaced⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose small hPlaced using hSmall
  refine ⟨large,small,fun tape a raw h => ⟨(hLarge tape a raw h).1,(hLarge tape a raw h).2.1,hPlaced tape a raw h⟩,?_⟩
  rw [hMass]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro raw _
  change (if accept tape (terminal tape a raw) then
      bornWeight ((large tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0) =
    (if accept tape (terminal tape a raw) then
      ((sharedEvalPathEffect (small tape a raw)) * referenceMarginal (e (List.ofFn tape))
        (Matrix.vecMulVec (init tape a).2 (star (init tape a).2))).trace.re else 0)
  by_cases h : accept tape (terminal tape a raw) = true
  · simp only [if_pos h,← List.foldl_map]
    exact sharedEvalCoreFold_placed_marginal (e (List.ofFn tape)) _ _ (hPlaced tape a raw h) (init tape a).2
  · simp only [if_neg h]

end

end QSampVerif.NativeEvalProgram
