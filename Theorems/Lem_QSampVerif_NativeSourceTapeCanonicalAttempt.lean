import Theorems.Lem_QSampVerif_NativeSourceTapeAttemptLayout
import Theorems.Lem_QSampVerif_NativeSourceTapeFormattedAttempt

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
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
  refine ⟨record,?_,?_⟩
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
  · intro ψ
    exact nativeSourceTapeFormattedAttempt_run P k i request coins M L w F B a
      (nativeSourceAttemptSeed_blank r s work 0 (by decide))
      (nativeSourceAttemptSeed_blank r s work 1 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0))
      (nativeSourceAttemptSeed_blank r s work 5 (by decide))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 0))
      (nativeSourceTapeSlice_off widths (by decide : (5 : Fin 6) ≠ 1)) hTime hCap ψ

end QSampVerif.HNTest.NativeLabel
