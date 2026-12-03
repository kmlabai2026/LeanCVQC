import Theorems.Lem_QSampVerif_NativeAdaptiveRawViewTemplate
import Theorems.Lem_QSampVerif_NativeReportOnlyTail

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate

/-- Keep the full live data register while numbering a continuation's
original prover steps from zero. -/
def relativeProver (P : Prover) (start : ℕ) : Prover := ⟨P.n,P.steps.drop start⟩

/-- The absolute clock and the zero-based native suffix execute the same
ordered operations, with the same messages and reply projections. -/
theorem runFrom_relativeProver (A : ClassicalParty) (P : Prover) (z : Option Str) (start i k : ℕ)
    (history : Transcript) (ψ : QState P.n) :
    runFrom A (relativeProver P start) z i k history ψ = runFrom A P z (start+i) k history ψ := by
  induction k generalizing i history ψ with
  | zero => rfl
  | succ k ih =>
    have hs : (relativeProver P start).steps[i]? = P.steps[start+i]? := List.getElem?_drop
    simp only [runFrom,hs]
    congr 1
    apply Finset.sum_congr rfl
    intro coins _
    cases h : P.steps[start+i]? with
    | none => exact ih (i+1) _ _
    | some s =>
      apply Finset.sum_congr rfl
      intro reply _
      exact ih (i+1) _ _

namespace AdaptiveRawTape

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- Every completed adaptive round appends exactly one chronological
reply pair, including steps with zero report bits. -/
theorem replay_length (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (a : Qubits tape) : (D.replay next initial i a).length = (initial a).length+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [replay,List.length_append,List.length_singleton,ih]; omega

/-- Once the private initial records are removed, the reply-only
transcript is exactly the ordered list of copied reports. -/
theorem replay_onlyRaw (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i : ℕ) (a : Qubits tape) :
    replayTail true ((D.replay next initial i a).drop (initial a).length) =
      (List.range i).map (fun j => ([],D.raw j a)) := by
  induction i with
  | zero => simp only [replay,List.drop_length,replayTail,List.map_nil,List.range_zero]; rfl
  | succ i ih =>
    rw [replay,List.drop_append_of_le_length (by rw [D.replay_length]; omega),replayTail_append,ih,List.range_succ,List.map_append]
    rfl

/-- Serialize the clipped chronological report banks as the ordinary
framed transcript with blank outgoing fields. -/
def clippedReplyTailTemplate (i cap : ℕ) : Template tape :=
  tuple ((List.range i).flatMap fun j => [[],D.clippedTemplate j cap])

theorem instantiate_clippedReplyTailTemplate (next : Transcript → Str) (initial : Qubits tape → Transcript)
    (i cap : ℕ) (a : Qubits tape) :
    instantiate a (D.clippedReplyTailTemplate i cap) =
      tup ((replayTail true ((D.replay next initial i a).drop (initial a).length)).flatMap
        fun row => [row.1.take cap,row.2.take cap]) := by
  rw [D.replay_onlyRaw next initial i a]
  simp only [clippedReplyTailTemplate,instantiate_tuple,List.map_flatMap,List.flatMap_map,
    List.map_cons,List.map_nil,List.take_nil,D.instantiate_clippedTemplate]
  rfl

end AdaptiveRawTape
end QSampVerif.NativeFixedTranscript
