import Theorems.Lem_QSampVerif_NativeSourceTapeStages

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Read the two original replies of a fixed test or preparation, then
write its decoded vote or retained label into the actual formatter's
protected output ports. Both original raw records remain available. -/
theorem nativeSourceTapeFormattedAttempt_run {S : QFHEScheme} {κ L bits tape width cap t : ℕ} {f : Str → Str}
    (P : Prover) (k i : ℕ) (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (F : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (firstRaw : Fin (nativeOriginalSourceStep P k i false).outW.length ↪ Fin tape)
    (secondRaw : Fin (nativeOriginalSourceStep P k i true).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hDisjoint : ∀ j, secondRaw j ∉ Set.range firstRaw)
    (hWork : ∀ j, a (F.work j) = false)
    (hWorkFirst : ∀ j, F.work j ∉ Set.range firstRaw)
    (hWorkSecond : ∀ j, F.work j ∉ Set.range secondRaw)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (ψ : QState (nativeSourceWidth P.n k)) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let packet := rspAttemptFirstPacket request coins
    let stage : NativeSourceRecordedStage (nativeSourceWidth P.n k) tape := nativeSourceProgramStage M F w hTime hCap
    let C := nativeSourceFixedAttempt P k i request coins firstRaw secondRaw ++ stage.circuit
    runLayered C (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let live := response (some next) request.secondMessage (response (some first) packet ψ u) v
        let tape₁ := Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v
        withPacket live (stage.next tape₁ ()) := by
  intro first next packet stage C
  let W := nativeSourceFixedAttempt P k i request coins firstRaw secondRaw
  let placed (u : Qubits first.outW.length) (v : Qubits next.outW.length) :=
    withPacket (response (some next) request.secondMessage (response (some first) packet ψ u) v)
      (Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v)
  have hRun : runLayered W (withPacket ψ a) = ∑ u, ∑ v, placed u v :=
    nativeSourceFixedAttempt_run P k i request coins firstRaw secondRaw a hFirst hSecond hDisjoint ψ
  have hSum : runLayered stage.circuit (∑ u, ∑ v, placed u v) =
      ∑ u, ∑ v, runLayered stage.circuit (placed u v) := by
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [map_sum,nativeCircuitLinear_apply]
  change runLayered (W++stage.circuit) (withPacket ψ a) = _
  rw [show runLayered (W++stage.circuit) (withPacket ψ a) =
    runLayered stage.circuit (runLayered W (withPacket ψ a)) from List.foldl_append ..,hRun,hSum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let b := Steane.replaceBits secondRaw (Steane.replaceBits firstRaw a u) v
  have hb (j : Fin (Padded.width M.toTM2ComputableAux cap t)) : b (F.work j) = false := by
    exact (Steane.replaceBits_outside secondRaw _ v _ (hWorkSecond j)).trans
      ((Steane.replaceBits_outside firstRaw a u _ (hWorkFirst j)).trans (hWork j))
  have hStage := nativeSourceProgramStage_replays (n := nativeSourceWidth P.n k) M F w hTime hCap b hb [] trivial
  let live := response (some next) request.secondMessage (response (some first) packet ψ u) v
  have hExact := hStage.1 live
  change runLayered stage.circuit (withPacket live b) = ∑ _ : Unit, withPacket live (stage.next b ()) at hExact
  simpa only [Fintype.sum_unique] using hExact

end QSampVerif.HNTest.NativeLabel
