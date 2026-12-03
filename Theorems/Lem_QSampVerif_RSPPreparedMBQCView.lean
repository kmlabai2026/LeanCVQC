import Theorems.Lem_QSampVerif_RSPInitialKeySequence
import Theorems.Lem_QSampVerif_RSPPublicSetup
import Theorems.Lem_QSampVerif_VerifierPrefixView

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private theorem runtimeCounterInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup),
      f (rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        (V.view x tape tr)) =
      rspVerifierCounterInput p.calibration p.defect p.security p.depth p.bits (tr.length/2) p.modes tape p.evalCode
        (V.view x tape tr) := by
  obtain ⟨count,hCount,hc⟩ := verifierTranscriptLength_polytime
  obtain ⟨half,hHalf,hH⟩ := UnaryVariableDivision.div (argument (0 : Fin 1)) (constant 2)
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let counts := count ∘ field 4
  let attempt (w : Str) := half (selfDelim (counts w))
  have hAttempt : PolyTimeComputable attempt := hHalf.comp
    (StringTransducers.selfDelim_polytime.comp (hCount.comp (hField 4)))
  let header (w : Str) := tup [field 0 w,field 2 w,field 3 w,field 4 w]
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime [field 0,field 2,field 3,field 4]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> apply hField
  refine ⟨fun w => tup [header w,attempt w],hHeader.tup2 hAttempt,?_⟩
  intro V x tape tr p
  let H := rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape
  let view := V.view x tape tr
  let a : Fin 5 → Str := ![H,unary p.side,rspModeWord p.modes,p.evalCode,view]
  let w := tup (List.ofFn a)
  have hF' (i : Fin 5) : field i w = a i := hF i a
  have hHeaderEq : header w = tup [H,rspModeWord p.modes,p.evalCode,view] := by
    change tup [field 0 w,field 2 w,field 3 w,field 4 w] = _
    rw [hF' 0,hF' 2,hF' 3,hF' 4]
    rfl
  have hAttemptEq : attempt w = unary (tr.length/2) := by
    change half (selfDelim (count (field 4 w))) = _
    rw [show field 4 w = view from hF' 4,hc V x tape tr]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      hH (fun _ : Fin 1 => tr.length)
  change tup [header w,attempt w] = _
  rw [hHeaderEq,hAttemptEq]
  rfl

/-- Recover the MBQC keys from the original verifier view after slicing
its literal source transcript. The verifier's common input stays fixed
through both stages and the private tape can include later-stage coins. -/
theorem rspMBQCKeysFromView_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape : Str) (tr : List (Str × Str)) (sourceRounds m : ℕ)
        (p : RSPPublicSetup),
        let past := tr.take sourceRounds
        let sourceView := V.view x tape past
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        setup sourceView = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        f (tup [unary sourceRounds,unary m,keyTape,V.view x tape tr]) =
          rspInitialPadKeysWord (log.retained.reverse.map rspComputationLabel) m keyTape := by
  obtain ⟨cut,hCut,hc⟩ := verifierPrefixView_polytime
  obtain ⟨attach,hAttach,ha⟩ := RSPPublicSetup.runtimeInputFromSetup_polytime hSetup
  obtain ⟨counter,hCounter,ht⟩ := runtimeCounterInput_polytime
  obtain ⟨keys,hKeys,hk⟩ := rspVerifierInitialPads_polytime hS
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let original (w : Str) := cut (tup [field 0 w,field 3 w])
  have hOriginal : PolyTimeComputable original := hCut.comp ((hField 0).tup2 (hField 3))
  let context := counter ∘ attach ∘ original
  have hContext : PolyTimeComputable context := hCounter.comp (hAttach.comp hOriginal)
  let pack (w : Str) := tup [context w,field 2 w,field 1 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [context,field 2,field 1]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hContext
    · exact hField 2
    · exact hField 1
  refine ⟨keys ∘ pack,hKeys.comp hPack,?_⟩
  intro V x tape keyTape tr sourceRounds m p past sourceView log hp hValid hm hKept
  let a : Fin 4 → Str := ![unary sourceRounds,unary m,keyTape,V.view x tape tr]
  let w := tup (List.ofFn a)
  have hF' (i : Fin 4) : field i w = a i := hF i a
  have hOriginalEq : original w = sourceView := by
    change cut (tup [field 0 w,field 3 w]) = _
    rw [hF' 0,hF' 3]
    exact hc V x tape tr sourceRounds
  have hCtx : context w = rspVerifierCounterInput p.calibration p.defect p.security p.depth p.bits (past.length/2)
      p.modes tape p.evalCode sourceView := by
    change counter (attach (original w)) = _
    rw [hOriginalEq,ha V p x tape past hp,ht V x tape past p]
  change keys (tup [context w,field 2 w,field 1 w]) = _
  rw [hCtx,hF' 2,hF' 1]
  exact hk V x past p.calibration p.defect p.security p.depth p.bits p.modes tape p.evalCode m keyTape
    hValid.1 hValid.2.1 hValid.2.2.1 hm hKept

end QSampVerif.HNTest
