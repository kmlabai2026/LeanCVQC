import Theorems.Lem_QSampVerif_NativeSourceTapeAttemptLayout
import Theorems.Lem_QSampVerif_NativeSourceTapeFormattedAttempt

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The private formatter reads the two original raw rows on the
canonical attempt block. Its classical output is independent of the
incoming quantum state and neither raw reply row changes. -/
theorem nativeSourceTapeCanonicalFormatted_run {S : QFHEScheme} {κ level bits cap t size : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (request : RSPAttemptRequest)
    (coins : RSPAttemptCoins S κ level bits)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (w : Template ((nativeOriginalSourceStep P k i false).outW.length+
      (nativeOriginalSourceStep P k i true).outW.length))
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : size ≤ cap) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let stage : NativeSourceRecordedStage (nativeSourceWidth P.n k) _ := nativeSourceProgramStage M L w hTime hCap
    let C := nativeSourceFixedAttempt P k i request coins F B ++ stage.circuit
    ∀ output : Qubits r → Qubits s → Qubits size,
      (∀ u v, f (instantiate (nativeSourceAttemptRawPair work u v ∘ L.source) w) = List.ofFn (output u v)) →
      ∃ record : Qubits r → Qubits s → Qubits (nativeSourceAttemptTapeWidth r s work),
        (∀ u v, record u v ∘ F = u ∧ record u v ∘ B = v ∧
          record u v ∘ markedProgramRecordPorts M L hFit = output u v) ∧
        (∀ u v j, j ∉ Set.range L.work → record u v j = nativeSourceAttemptRawPair work u v j) ∧
        ∀ ψ : QState (nativeSourceWidth P.n k),
          runLayered C (withPacket ψ a) = ∑ u : Qubits r, ∑ v : Qubits s,
            withPacket (response (some next) request.secondMessage
              (response (some first) (rspAttemptFirstPacket request coins) ψ u) v) (record u v) := by
  intro first next r s work L F B a stage C output hOutput
  let widths := nativeSourceAttemptSlices r s work
  let record (u : Qubits r) (v : Qubits s) := stage.next (nativeSourceAttemptRawPair work u v) ()
  have hZero (u : Qubits r) (v : Qubits s) (j : Fin work) :
      nativeSourceAttemptRawPair work u v (L.work j) = false :=
    (nativeSourceAttemptRawPair_outside work u v 5 (by decide) (by decide) j).trans
      (nativeSourceAttemptSeed_blank r s work 5 (by decide) j)
  refine ⟨record,?_,?_,?_⟩
  · intro u v
    have hRecord := nativeSourceProgramStage_record (n := nativeSourceWidth P.n k) M L w hTime hCap
      (nativeSourceAttemptRawPair work u v) (hZero u v) hFit (output u v) (hOutput u v)
    refine ⟨?_,?_,hRecord.1⟩
    · funext j
      exact (hRecord.2 (F j) (nativeSourceTapeSlice_off widths (by decide : (0 : Fin 6) ≠ 5) j)).trans
        (congrFun (nativeSourceAttemptRawPair_first work u v) j)
    · funext j
      exact (hRecord.2 (B j) (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 5) j)).trans
        (congrFun (nativeSourceAttemptRawPair_second work u v) j)
  · intro u v
    exact (nativeSourceProgramStage_record (n := nativeSourceWidth P.n k) M L w hTime hCap
      (nativeSourceAttemptRawPair work u v) (hZero u v) hFit (output u v) (hOutput u v)).2
  · intro ψ
    exact nativeSourceTapeFormattedAttempt_run P k i request coins M L w F B a
      (nativeSourceAttemptSeed_blank r s work 0 (by decide))
      (nativeSourceAttemptSeed_blank r s work 1 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0))
      (nativeSourceAttemptSeed_blank r s work 5 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 0))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 1)) hTime hCap ψ

/-- The original source test template uses the two canonical raw
rows and only fixed nonchallenged verifier advice. -/
def nativeSourceCanonicalVoteTemplate {S : QFHEScheme} {κ level bits : ℕ}
    (r s : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str) : Template (r+s) :=
  let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
  let secret := (S.gen κ level (List.ofFn coins.keygen)).1
  let message := rspAttemptFirstPacket (.test trial) coins
  nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message
    (nativeSourceAttemptFirstTemplate r s) (nativeSourceAttemptSecondTemplate r s)

/-- The fixed test stage stores the actual original vote for both
raw replies, including on first-round or second-round omitted steps. -/
theorem nativeSourceTapeCanonicalVote_run {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hf : ∀ {q : ℕ} (u v : Template q) (z : Qubits q),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate z (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate z u)) (instantiate z v)]) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
    let request := RSPAttemptRequest.test trial
    let w := nativeSourceCanonicalVoteTemplate r s coins code
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    ∀ (_hTime : M.time.eval w.length ≤ t) (_hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : 1 ≤ cap),
      let vote := markedProgramRecordPorts M L hFit 0
      let C := nativeSourceFixedAttempt P k i request coins F B ++
        Steane.embedCircuit (packetWire (nativeSourceWidth P.n k) _) (programCircuit M cap t L w)
      ∃ record : Qubits r → Qubits s → Qubits (nativeSourceAttemptTapeWidth r s work),
        (∀ u v, record u v ∘ F = u ∧ record u v ∘ B = v ∧
          record u v vote = trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)) ∧
        (∀ u v j, record u v (nativeSourceAttemptAnswer r s work j) = false) ∧
        ∀ ψ : QState (nativeSourceWidth P.n k),
          runLayered C (withPacket ψ a) = ∑ u : Qubits r, ∑ v : Qubits s,
            withPacket (response (some next) request.secondMessage
              (response (some first) (rspAttemptFirstPacket request coins) ψ u) v) (record u v) := by
  intro first next r s trial request w work L F B a hTime hCap hFit vote C
  let output (u : Qubits r) (v : Qubits s) : Qubits 1 := fun _ => trial.acceptsReport
    (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)
  have hOutput (u : Qubits r) (v : Qubits s) :
      f (instantiate (nativeSourceAttemptRawPair work u v ∘ L.source) w) = List.ofFn (output u v) := by
    let z := nativeSourceAttemptRawPair work u v
    have hRaw₁ : instantiate (z ∘ L.source) (nativeSourceAttemptFirstTemplate r s) = List.ofFn u := by
      rw [nativeSourceAttemptFirstTemplate_value, nativeSourceAttemptRawPair_first]
    have hRaw₂ : instantiate (z ∘ L.source) (nativeSourceAttemptSecondTemplate r s) = List.ofFn v := by
      rw [nativeSourceAttemptSecondTemplate_value, nativeSourceAttemptRawPair_second]
    have hActual := hf (nativeSourceAttemptFirstTemplate r s) (nativeSourceAttemptSecondTemplate r s) (z ∘ L.source)
    rw [hRaw₁,hRaw₂] at hActual
    change f (instantiate (z ∘ L.source) w) = _ at hActual
    simpa only [List.ofFn_succ,List.ofFn_zero,output] using hActual
  obtain ⟨record,hRead,hKeeps,hRun⟩ := nativeSourceTapeCanonicalFormatted_run P k i request coins M w hTime hCap hFit output hOutput
  refine ⟨record,fun u v => ⟨(hRead u v).1,(hRead u v).2.1,congrFun (hRead u v).2.2 0⟩,?_,hRun⟩
  intro u v j
  exact (hKeeps u v (nativeSourceAttemptAnswer r s work j)
    (nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (2 : Fin 6) ≠ 5) j)).trans
    ((nativeSourceAttemptRawPair_outside work u v 2 (by decide) (by decide) j).trans
      (nativeSourceAttemptSeed_blank r s work 2 (by decide) j))

end QSampVerif.HNTest.NativeLabel
