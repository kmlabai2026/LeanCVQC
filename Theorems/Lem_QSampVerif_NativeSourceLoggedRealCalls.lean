import Theorems.Lem_QSampVerif_NativeSourceTapeRealLabel
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedPaths
import Theorems.Lem_QSampVerif_NativeSourceFormatterBudget
import Theorems.Lem_QSampVerif_NativeSourceSelectedWordDyad

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem nativeSourceRealPacket_message {n κ L bits : ℕ} {S : QFHEScheme} (first : RoundStep n)
    (axes : SourceAxisRequest) (setup : RSPAttemptSetupCoins bits) (a : RSPAttemptCipherCoins S κ L)
    (u : Qubits first.outW.length) :
    rspAttemptFirstPacket (.prepare axes) (rspAttemptCoinsFromSections setup a) =
      (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (a.1,a.2,u)).1 :=
  nativeSourceSelectedMessage_eq_original S κ L first (preparationQuestion 9 axes) a u

/-- Compile the original real retained reply and original label
formatter with the same finite workspace across all fixed ciphers. -/
theorem nativeSourceLoggedReal_calls {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (k i : ℕ) (code : Str) (axes : SourceAxisRequest) (setup : RSPAttemptSetupCoins bits)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code message u)) =
        markedDefectPayload (axes,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins
          (instantiate a u))))
    (budget : ℕ) :
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let c := rspAttemptCoinsFromSections setup
    let template (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceFixedDiagnosisTemplate axes (S.gen κ L (List.ofFn (c a).keygen)).1 code
        (rspAttemptFirstPacket (.prepare axes) (c a)) (nativeSourceAttemptFirstTemplate r s)
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let tape := nativeSourceAttemptTapeWidth r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let layout := nativeSourceAttemptProgramLayout r s work
    (∀ a, (template a).length ≤ budget) →
    ∃ T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall n (regularTagWidth n) tape,
      (∀ a, (T a).call.input = regularTagInputWire n) ∧
      (∀ a, (T a).call.seed = nativeSourceAttemptSeed r s work) ∧
      (∀ a, (T a).tests = []) ∧
      (∀ a, (T a).call.circuit = Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire n) tape)
        (nativeSourceFixedAttempt P k i (.prepare axes) (c a) F B ++
          Steane.embedCircuit (packetWire n tape) (programCircuit M cap time layout (template a)))) ∧
      ∃ e : ∀ a, (Qubits r × Qubits s) ≃ (T a).call.Report,
        (∀ a u v, (T a).label ((T a).call.record (e a (u,v))) =
          preparationBits (oldSourceLabel S κ L first axes (sourceFirstDecoder code) (a.1,a.2,u))) ∧
        (∀ a u v ψ, let msg := (nativeSourceOriginalPacket S κ L first (preparationQuestion 9 axes) (a.1,a.2,u)).1
          (T a).call.ket (e a (u,v)) ψ = Steane.onRegister (regularTagInputWire n)
            (nativeSourceFixedAttemptKet first next msg [] (u,v) ψ)) := by
  intro n first next r s c template time cap work tape F B layout hTemplate
  have hFit : 36 ≤ cap := by unfold cap nativeSourceFormatterCapacity; omega
  let ports := nativeSourceDecodedLabelPorts.trans (markedProgramRecordPorts M layout hFit)
  have hCompile (a : RSPAttemptCipherCoins S κ L) :=
    let hGuard := nativeSourceFormatterCapacity_guard M (template a) (hTemplate a)
    nativeSourceTapeRealLabelCall (cap := cap) (t := time) P k i axes (c a) code M (hDecode (c a)) hGuard.1
      hGuard.2.1 hFit
  choose call e hCircuit hInput hSeed hGuard hLabel hKet using hCompile
  let T (a : RSPAttemptCipherCoins S κ L) := NativeSourceLoggedCall.unguarded (call a) ports (hGuard a)
  refine ⟨T,hInput,hSeed,fun _ => rfl,hCircuit,e,?_,?_⟩
  · intro a u v
    exact (hLabel a u v).2.2
  · intro a u v ψ
    exact (hKet a u v ψ).trans (congrArg (fun msg => Steane.onRegister (regularTagInputWire n)
      (nativeSourceFixedAttemptKet first next msg [] (u,v) ψ)) (nativeSourceRealPacket_message first axes setup a u))

end QSampVerif.HNTest.NativeLabel
