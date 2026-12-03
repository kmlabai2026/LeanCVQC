import Theorems.Lem_QSampVerif_RSPMarkedStaticRequest
import Theorems.Lem_QSampVerif_RSPIndependentMarkedArena

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate Turing HonestSourceEval UnaryTupleArithmetic

/-- All source requests are determined by the original private tape,
the presampled marked choices, and the independent auxiliary axes. -/
def independentMarkedStaticMessage (S : QFHEScheme) (κ L bits C₀ d round : ℕ)
    (modes : List RSPComputationMode) (original : Str) (reference : Question 9)
    (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)) : Str :=
  let i := round / 2
  let coins := fun j => rspAttemptCoinsAt S κ L bits j original
  let A := rspIndexedRequest C₀ d modes coins i
  let policy := aux.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i)
  if round % 2 = 0 then independentMarkedFirstPacket A reference policy (sampleRSPTagAxes bits fresh) (coins i)
    else A.secondMessage

def independentMarkedStaticInput (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (original : Str) (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedMarkedStaticInput C₀ d κ L bits round modes original aux,List.ofFn fresh]

/-- Select the same mark and family as the runtime verifier, then keep the
new auxiliary axes as a separate input field for both downstream machines. -/
theorem independentMarkedStaticPacking_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let i := round / 2
        let k := rspIndexedMarkedKept C₀ modes.length d (fun j => rspAttemptCoinsAt S κ L bits j original) i
        let prior := if k < modes.length then SourceCounters.tapeCount aux.marks k else d
        f (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh) =
          tup [unary (round % 2), independentMarkedRuntimeInput C₀ d κ L bits i prior modes original
            (SourceCounters.nextTapeMark aux.marks k) (aux.familyAt k) fresh] := by
  obtain ⟨pack,hPack,hPacked⟩ := rspIndexedMarkedStaticPacking_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let selected := pack ∘ field 0
  let phase := field 0 ∘ selected
  let args := field 1 ∘ selected
  let indexed := field 0 ∘ args
  let policy := field 1 ∘ args
  let assemble (w : Str) := tup [phase w,tup [indexed w,policy w,field 1 w]]
  have hSelected := hPack.comp (hField 0)
  have hArgs := (hField 1).comp hSelected
  have hInner : PolyTimeComputable (fun w => tup [indexed w,policy w,field 1 w]) := by
    apply tuple_polytime [indexed,policy,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact (hField 0).comp hArgs
    · exact (hField 1).comp hArgs
    · exact hField 1
  refine ⟨assemble,((hField 0).comp hSelected).tup2 hInner,?_⟩
  intro C₀ d κ L bits round modes original aux fresh hC hd hK i k prior
  let mark := SourceCounters.nextTapeMark aux.marks k
  let fam := aux.familyAt k
  let old := rspIndexedMarkedStaticInput C₀ d κ L bits round modes original aux
  let w := independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh
  let arg := rspMarkedRuntimeInput C₀ d κ L bits i prior modes original mark fam
  have hOld : field 0 w = old := hF 0 ![old,List.ofFn fresh]
  have hFresh : field 1 w = List.ofFn fresh := hF 1 ![old,List.ofFn fresh]
  have hSel : selected w = tup [unary (round%2),arg] := by
    change pack (field 0 w) = _
    rw [hOld]
    exact hPacked C₀ d κ L bits round modes original aux hC hd hK
  have hPhase : phase w = unary (round%2) := by
    show field 0 (selected w) = _
    rw [hSel]
    exact hF 0 ![unary (round%2),arg]
  have hArg : args w = arg := by
    show field 1 (selected w) = _
    rw [hSel]
    exact hF 1 ![unary (round%2),arg]
  have hIndexed : indexed w = rspIndexedRequestInput C₀ d κ L bits i modes original := by
    show field 0 (args w) = _
    rw [hArg]
    exact hF 0 ![rspIndexedRequestInput C₀ d κ L bits i modes original,rspMarkedPolicyWord prior d mark fam]
  have hPolicy : policy w = rspMarkedPolicyWord prior d mark fam := by
    show field 1 (args w) = _
    rw [hArg]
    exact hF 1 ![rspIndexedRequestInput C₀ d κ L bits i modes original,rspMarkedPolicyWord prior d mark fam]
  change assemble w = _
  simp only [assemble,hPhase,hIndexed,hPolicy,hFresh,independentMarkedRuntimeInput,i,mark,fam]

/-- The corrected source experiment's entire original message schedule
can be generated before its first native prover response. This schedule
preserves the opaque QFHE question sent on each literal first reply. -/
theorem independentMarkedStaticMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (original : Str)
        (aux : RSPMarkedTape modes.length) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh) =
          independentMarkedStaticMessage S κ L bits C₀ d round modes original reference aux fresh := by
  obtain ⟨pack,hPack,hPacked⟩ := independentMarkedStaticPacking_polytime hS
  obtain ⟨emit,hEmit,hEmitEq⟩ := independentMarkedRuntimeMessage_polytime hS reference
  refine ⟨emit ∘ pack,hEmit.comp hPack,?_⟩
  intro C₀ d κ L bits round modes original aux fresh hC hd hK
  change emit (pack (independentMarkedStaticInput C₀ d κ L bits round modes original aux fresh)) = _
  rw [hPacked C₀ d κ L bits round modes original aux fresh hC hd hK,hEmitEq _ _ _ _ _ _ _ _ _ _ _ _ hC hd hK]
  simp only [independentMarkedRuntimeMessage,independentMarkedStaticMessage,aux.substitution_eq_static]

end QSampVerif.HNTest
