import Theorems.Lem_QSampVerif_NativeSourceTapeLocalAttempt
import Theorems.Lem_QSampVerif_NativeSourceTapeCanonicalDiagnosis

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket HonestSourceEval
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def nativeSourceDecodedLabelPorts : Fin 9 ↪ Fin 36 :=
  ⟨fun j => markedDefectPayloadIndex (.inr j),fun _ _ h => Sum.inr.inj (markedDefectPayloadIndex.injective h)⟩

/-- On a fixed real retained attempt, the verifier computes the true
decoded label in private work cells while both original raw replies
and the live prover state stay at their original locations. -/
theorem nativeSourceTapeRealLabel_run {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (axes : SourceAxisRequest)
    (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {width : ℕ} (raw : Template width) (a : Qubits width),
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let packet := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code packet raw)) =
        markedDefectPayload (axes,markedDefectLabels
          (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw)))) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let request := RSPAttemptRequest.prepare axes
    let secret := (S.gen κ level (List.ofFn coins.keygen)).1
    let packet := rspAttemptFirstPacket request coins
    let w := nativeSourceFixedDiagnosisTemplate axes secret code packet (nativeSourceAttemptFirstTemplate r s)
    ∀ (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : 36 ≤ cap),
      let ports := nativeSourceDecodedLabelPorts.trans (markedProgramRecordPorts M L hFit)
      let program := nativeSourceProgramStage (n := nativeSourceWidth P.n k) M L w hTime hCap
      let C := nativeSourceFixedAttempt P k i request coins F B ++ program.circuit
      ∃ record : Qubits r → Qubits s → Qubits (nativeSourceAttemptTapeWidth r s work),
        (∀ u v, record u v ∘ F = u ∧ record u v ∘ B = v ∧ record u v ∘ ports =
          preparationBits (oldSourceLabel S κ level first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,u))) ∧
        ∀ ψ : QState (nativeSourceWidth P.n k),
          runLayered C (withPacket ψ a) = ∑ u : Qubits r, ∑ v : Qubits s,
            withPacket (nativeSourceFixedAttemptKet first next packet [] (u,v) ψ) (record u v) := by
  intro first next r s work L F B a request secret packet w hTime hCap hFit ports program C
  let row (u : Qubits r) := (axes,preparationBits (oldSourceLabel S κ level first axes (sourceFirstDecoder code)
    (coins.keygen,coins.encrypt,u)))
  let output (u : Qubits r) (_v : Qubits s) : Qubits 36 := markedDefectPayloadBits (row u)
  have hOutput (u : Qubits r) (v : Qubits s) :
      f (instantiate (nativeSourceAttemptRawPair work u v ∘ L.source) w) = List.ofFn (output u v) := by
    let z := nativeSourceAttemptRawPair work u v
    have hRaw : instantiate (z ∘ L.source) (nativeSourceAttemptFirstTemplate r s) = List.ofFn u := by
      rw [nativeSourceAttemptFirstTemplate_value,nativeSourceAttemptRawPair_first]
    have h := hDecode (nativeSourceAttemptFirstTemplate r s) (z ∘ L.source)
    simp only [hRaw,nativeSourceFixedDiagnosis_labels first axes coins code u] at h
    exact h.trans (markedDefectPayload_eq_ofFn (row u))
  obtain ⟨record,hRead,_,hRun⟩ := nativeSourceTapeCanonicalFormatted_run P k i request coins M w hTime hCap hFit output hOutput
  refine ⟨record,?_,hRun⟩
  intro u v
  obtain ⟨hF,hB,hP⟩ := hRead u v
  refine ⟨hF,hB,?_⟩
  funext j
  have h := congrFun hP (markedDefectPayloadIndex (.inr j))
  simp only [output,markedDefectPayloadBits,Equiv.symm_apply_apply] at h
  exact h

/-- The original real retained attempt records the two real replies
and the decoded label before exposing the grown live chart. -/
theorem nativeSourceTapeRealLabelCall {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (axes : SourceAxisRequest)
    (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {width : ℕ} (raw : Template width) (a : Qubits width),
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let packet := rspAttemptFirstPacket (.prepare axes) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate axes secret code packet raw)) =
        markedDefectPayload (axes,markedDefectLabels
          (rspAttemptDecode (sourceFirstDecoder code) (.prepare axes) coins (instantiate a raw)))) :
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let request := RSPAttemptRequest.prepare axes
    let secret := (S.gen κ level (List.ofFn coins.keygen)).1
    let packet := rspAttemptFirstPacket request coins
    let w := nativeSourceFixedDiagnosisTemplate axes secret code packet (nativeSourceAttemptFirstTemplate r s)
    ∀ (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) (hFit : 36 ≤ cap),
      let ports := nativeSourceDecodedLabelPorts.trans (markedProgramRecordPorts M L hFit)
      let program := nativeSourceProgramStage (n := n) M L w hTime hCap
      let C := nativeSourceFixedAttempt P k i request coins F B ++ program.circuit
      let grow := regularTagInputWire n
      ∃ (T : NativeSourceLocalCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work))
        (e : (Qubits r × Qubits s) ≃ T.Report),
        T.circuit = Steane.embedCircuit (sourceTapeChartPlacement grow _) C ∧ T.input = grow ∧ T.seed = a ∧
          (∀ b, T.guard b = true) ∧
          (∀ u v, T.record (e (u,v)) ∘ F = u ∧ T.record (e (u,v)) ∘ B = v ∧
            T.record (e (u,v)) ∘ ports = preparationBits
              (oldSourceLabel S κ level first axes (sourceFirstDecoder code) (coins.keygen,coins.encrypt,u))) ∧
          ∀ u v ψ, T.ket (e (u,v)) ψ = Steane.onRegister grow (nativeSourceFixedAttemptKet first next packet [] (u,v) ψ) := by
  intro n first next r s work L F B a request secret packet w hTime hCap hFit ports program C grow
  obtain ⟨record,hRead,hRun⟩ := nativeSourceTapeRealLabel_run P k i axes coins code M hDecode hTime hCap hFit
  let write (p : Qubits r × Qubits s) := record p.1 p.2
  have hInjective : Function.Injective write := by
    intro u v h
    exact Prod.ext (((hRead u.1 u.2).1).symm.trans ((congrArg (fun p => p ∘ F) h).trans (hRead v.1 v.2).1))
      (((hRead u.1 u.2).2.1).symm.trans ((congrArg (fun p => p ∘ B) h).trans (hRead v.1 v.2).2.1))
  let T := (nativeSourceFixedAttemptLocalCall first next packet [] C a write hInjective hRun).grow grow
  exact ⟨T,Equiv.refl _,rfl,rfl,rfl,fun _ => rfl,hRead,fun _ _ _ => rfl⟩

end QSampVerif.HNTest.NativeLabel
