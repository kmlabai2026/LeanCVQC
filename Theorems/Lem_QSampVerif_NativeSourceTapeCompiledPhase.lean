import Theorems.Lem_QSampVerif_NativeSourceTapePhaseBlock

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeMarkedSecondLinear nativeSourcePhaseBranchKet inverseNativeCircuit nativeMarkedExtraction
  nativeSourceReconstructedPhaseKet nativeSourceReconstructedPhaseLog

/-- A phase's actual gates, tape tests and normalized conditional
ket on the canonical raw report indexing. -/
def NativeSourcePhaseCallReplay {before after tape : ℕ} {R : Type}
    (T : NativeSourceLocalCall before after (tape+2)) (e : R ≃ T.Report)
    (input : Fin before ↪ Fin after) (C : Layered (after+tape+2)) (a : Qubits tape) (c : ℂ)
    (record : R → Qubits tape) (ket : R → QState before → QState after) : Prop :=
  T.circuit = C ∧ T.input = input ∧ T.seed = nativeSourcePhaseBlock a (fun _ => false) ∧
    (∀ b, T.guard b = decide (b ∘ packetWire tape 2 = nativeSourceAcceptedPhaseBits)) ∧
    (∀ u, T.record (e u) = nativeSourcePhaseBlock (record u) nativeSourceAcceptedPhaseBits) ∧
    ∀ u ψ, T.ket (e u) ψ = c⁻¹ • ket u ψ

/-- The decoder's exact accepting replay gives a physical chronological
stage with the original two raw replies and reconstructed answer. -/
theorem nativeSourceGuardedReconstructedCall_exists {n tape r : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (C : Layered (regularTagWidth n+tape+2)) (a : Qubits tape) (c : ℂ) (hc : c ≠ 0)
    (firstRaw : Fin r ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (hFA : ∀ j, firstRaw j ∉ Set.range answer) (hFB : ∀ j, firstRaw j ∉ Set.range secondRaw)
    (hAB : ∀ j, answer j ∉ Set.range secondRaw)
    (ket : QState n → Qubits r → Qubits 9 → Qubits next.outW.length → QState (regularTagWidth n))
    (record : Qubits r → Qubits tape) (hFirst : ∀ u, record u ∘ firstRaw = u)
    (hRun : ∀ ψ : QState n,
      c • markedHistoryFiber (fun x => x ∘ packetWire (regularTagWidth n+tape) 2) nativeSourceAcceptedPhaseBits
        (runLayered C (withPacket (n := regularTagWidth n+tape) (packet := 2)
          (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false))) =
        ∑ u : Qubits r, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
          withPacket (n := regularTagWidth n+tape) (packet := 2)
            (withPacket (ket ψ u v raw) (nativeSourceReconstructedPhaseLog next anchor answer secondRaw (record u) v raw))
            nativeSourceAcceptedPhaseBits) :
    ∃ (T : NativeSourceLocalCall n (regularTagWidth n) (tape+2))
      (e : (Qubits r × Qubits 9 × Qubits next.outW.length) ≃ T.Report),
      NativeSourcePhaseCallReplay T e (regularTagInputWire n) C a c
        (fun u => nativeSourceReconstructedPhaseLog next anchor answer secondRaw (record u.1) u.2.1 u.2.2)
        (fun u ψ => ket ψ u.1 u.2.1 u.2.2) := by
  let R := Qubits r × Qubits 9 × Qubits next.outW.length
  let read (u : R) := nativeSourceReconstructedPhaseLog next anchor answer secondRaw (record u.1) u.2.1 u.2.2
  let path (u : R) (ψ : QState n) := ket ψ u.1 u.2.1 u.2.2
  have hRead : Function.Injective read :=
    nativeSourceReconstructedPhaseLog_injective next anchor firstRaw answer secondRaw record hFirst hFA hFB hAB
  let T := nativeSourceGuardedPhaseCall (regularTagInputWire n) C a c hc read path hRead hRun
  exact ⟨T,Equiv.refl _,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

/-- A saved-label phase keeps the decoded label in its deterministic
private workspace. Its only newly measured records are the two
original raw replies. -/
theorem nativeSourceGuardedSavedCall_exists {n tape r : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (C : Layered (regularTagWidth n+tape+2)) (a : Qubits tape) (c : ℂ) (hc : c ≠ 0)
    (firstRaw : Fin r ↪ Fin tape) (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (hFB : ∀ j, firstRaw j ∉ Set.range secondRaw)
    (ket : QState n → Qubits r → Qubits next.outW.length → QState (regularTagWidth n))
    (record : Qubits r → Qubits tape) (hFirst : ∀ u, record u ∘ firstRaw = u)
    (hRun : ∀ ψ : QState n,
      c • markedHistoryFiber (fun x => x ∘ packetWire (regularTagWidth n+tape) 2) nativeSourceAcceptedPhaseBits
        (runLayered C (withPacket (n := regularTagWidth n+tape) (packet := 2)
          (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false))) =
        ∑ u : Qubits r, ∑ raw : Qubits next.outW.length,
          withPacket (n := regularTagWidth n+tape) (packet := 2)
            (withPacket (ket ψ u raw) (Steane.replaceBits secondRaw (record u) (reentryResponseReport next anchor [] raw)))
            nativeSourceAcceptedPhaseBits) :
    ∃ (T : NativeSourceLocalCall n (regularTagWidth n) (tape+2))
      (e : (Qubits r × Unit × Qubits next.outW.length) ≃ T.Report),
      NativeSourcePhaseCallReplay T e (regularTagInputWire n) C a c
        (fun u => Steane.replaceBits secondRaw (record u.1) (reentryResponseReport next anchor [] u.2.2))
        (fun u ψ => ket ψ u.1 u.2.2) := by
  let R := Qubits r × Unit × Qubits next.outW.length
  let read (u : R) := Steane.replaceBits secondRaw (record u.1) (reentryResponseReport next anchor [] u.2.2)
  let path (u : R) (ψ : QState n) := ket ψ u.1 u.2.2
  have hReadF (u : R) : read u ∘ firstRaw = u.1 := by
    funext j
    exact (Steane.replaceBits_outside secondRaw _ _ _ (hFB j)).trans (congrFun (hFirst u.1) j)
  have hReadB (u : R) : read u ∘ secondRaw = reentryResponseReport next anchor [] u.2.2 :=
    funext (Steane.replaceBits_inside secondRaw _ _)
  have hRead : Function.Injective read := by
    intro u v he
    refine Prod.ext ((hReadF u).symm.trans ((congrArg (fun b => b ∘ firstRaw) he).trans (hReadF v))) ?_
    exact Prod.ext (Subsingleton.elim _ _)
      ((reentryResponseReport next anchor []).injective ((hReadB u).symm.trans ((congrArg (fun b => b ∘ secondRaw) he).trans (hReadB v))))
  let T := nativeSourceGuardedPhaseCall (regularTagInputWire n) C a c hc read path hRead (fun ψ => by
    simpa only [read,path,Fintype.sum_unique] using hRun ψ)
  exact ⟨T,Equiv.refl _,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

/-- The native reconstructed phase compiler uses the original packet,
the bounded decoder, both physical guard flags and both actual replies. -/
theorem nativeSourceTapeCompiledReconstructedPhase {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j)
    {S : QFHEScheme} {κ level bits : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ level bits)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false)
    (hAnswerWork : ∀ j, answer j ∉ Set.range L.work)
    (hSecondWork : ∀ j, secondRaw j ∉ Set.range L.work)
    (hSecondAnswer : ∀ j, secondRaw j ∉ Set.range answer)
    (hFW : ∀ j, firstRaw j ∉ Set.range L.work)
    (hFA : ∀ j, firstRaw j ∉ Set.range answer) (hFB : ∀ j, firstRaw j ∉ Set.range secondRaw)
    (hAB : ∀ j, answer j ∉ Set.range secondRaw)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let m := regularTagWidth n+tape
    let d := nativeSourceTapeDiagnosisLayout n M L hFit active scratch hActive hScratch hApart
    let A := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
    let B := (nativeSourceTapeReentryLayout n tape answer).moveLabel ++
      nativeSourceFixedReply (reentryResponseStep next anchor []) [] secondRaw
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let circuit := nativeSourceTapeFirstPhase first packet firstRaw A ++ Steane.embedCircuit (coreWire m 2) B
    let b (u : Qubits first.outW.length) := Steane.replaceBits firstRaw a u
    let row (u : Qubits first.outW.length) := (axes,preparationBits
      (oldSourceLabel S κ level first axes decode (coins.keygen,coins.encrypt,u)))
    (∀ u, (∀ j, b u (L.work j) = false) ∧ b u active = true ∧ (∀ j, b u (scratch j) = false) ∧
      (∀ j, b u (answer j) = false) ∧ (∀ j, b u (secondRaw j) = false) ∧
      f (instantiate (b u ∘ L.source) w) = markedDefectPayload (row u)) →
    ∃ (base : Qubits first.outW.length → Qubits tape)
      (T : NativeSourceLocalCall n (regularTagWidth n) (tape+2))
      (e : (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ T.Report),
      (∀ u j, j ∉ Set.range L.work → base u j = b u j) ∧
      NativeSourcePhaseCallReplay T e (regularTagInputWire n) circuit a
        (Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹))
        (fun u => nativeSourceReconstructedPhaseLog next anchor answer secondRaw (base u.1) u.2.1 u.2.2)
        (fun u ψ => nativeSourceReconstructedPhaseKet first next anchor axes decode coins pair z tail ψ u.1 u.2.1 u.2.2) := by
  intro m d A B packet circuit b row hReady
  obtain ⟨base,hKeep,hRun⟩ := nativeSourceTapeCompleteReconstructedPhase_run M L w hFit active scratch hActive hScratch hApart
    first next anchor axes decode coins pair z tail firstRaw answer secondRaw a hFirst hAnswerWork hSecondWork hSecondAnswer hTime hCap hReady
  have hReadF (u : Qubits first.outW.length) : base u ∘ firstRaw = u := by
    funext j
    exact (hKeep u (firstRaw j) (hFW j)).trans (Steane.replaceBits_inside firstRaw a u j)
  let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
  have hc : c ≠ 0 := nativeSourceCipherWeight_nonzero S κ level
  have hReplay := nativeSourceGuardedReconstructedCall_exists next anchor circuit a c hc firstRaw answer secondRaw hFA hFB hAB
    (nativeSourceReconstructedPhaseKet first next anchor axes decode coins pair z tail) base hReadF
    (fun ψ => by simpa only [nativeSourceReconstructedPhaseKet,nativeSourceReconstructedPhaseLog] using hRun ψ)
  obtain ⟨T,e,hT⟩ := hReplay
  exact ⟨base,T,e,hKeep,hT⟩

noncomputable def nativeSourceSavedPhaseKet {n κ level bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ level bits) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (u : Qubits first.outW.length) (raw : Qubits next.outW.length) (ψ : QState n) : QState (regularTagWidth n) :=
  nativeMarkedSecondLinear next anchor [] raw (runLayered tail
    (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
      retainedLayoutBasis n))

/-- Replay the saved-label phase with the decoded label still in the
actual formatter ports. The phase never reconstructs that label. -/
theorem nativeSourceTapeCompiledSavedPhase {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j)
    {S : QFHEScheme} {κ level bits : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ level bits)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false)
    (hFW : ∀ j, firstRaw j ∉ Set.range L.work) (hFB : ∀ j, firstRaw j ∉ Set.range secondRaw)
    (hSecondWork : ∀ j, secondRaw j ∉ Set.range L.work)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let m := regularTagWidth n+tape
    let d := nativeSourceTapeDiagnosisLayout n M L hFit active scratch hActive hScratch hApart
    let A := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
    let B := nativeSourceFixedReply (reentryResponseStep next anchor []) [] secondRaw
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let circuit := nativeSourceTapeFirstPhase first packet firstRaw A ++ Steane.embedCircuit (coreWire m 2) B
    let b (u : Qubits first.outW.length) := Steane.replaceBits firstRaw a u
    let row (u : Qubits first.outW.length) := (axes,preparationBits
      (oldSourceLabel S κ level first axes decode (coins.keygen,coins.encrypt,u)))
    let ket := nativeSourceSavedPhaseKet first next anchor axes decode coins pair z tail
    (∀ u, (∀ j, b u (L.work j) = false) ∧ b u active = true ∧ (∀ j, b u (scratch j) = false) ∧
      (∀ j, b u (secondRaw j) = false) ∧
      f (instantiate (b u ∘ L.source) w) = markedDefectPayload (row u)) →
    ∃ (record : Qubits first.outW.length → Qubits tape)
      (T : NativeSourceLocalCall n (regularTagWidth n) (tape+2))
      (e : (Qubits first.outW.length × Unit × Qubits next.outW.length) ≃ T.Report),
      (∀ u j, j ∉ Set.range L.work → record u j = b u j) ∧
      (∀ u, record u ∘ markedProgramRecordPorts M L hFit = markedDefectPayloadBits (row u)) ∧
      NativeSourcePhaseCallReplay T e (regularTagInputWire n) circuit a
        (Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹))
        (fun u => Steane.replaceBits secondRaw (record u.1) (reentryResponseReport next anchor [] u.2.2))
        (fun u ψ => ket u.1 u.2.2 ψ) := by
  intro m d A B packet circuit b row ket hReady
  obtain ⟨record,hKeep,hPayload,hRun⟩ := nativeSourceTapeCompleteSavedPhase_run M L w hFit active scratch hActive hScratch hApart
    first next anchor axes decode coins pair z tail firstRaw secondRaw a hFirst hSecondWork hTime hCap hReady
  have hReadF (u : Qubits first.outW.length) : record u ∘ firstRaw = u := by
    funext j
    exact (hKeep u (firstRaw j) (hFW j)).trans (Steane.replaceBits_inside firstRaw a u j)
  let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
  have hc : c ≠ 0 := nativeSourceCipherWeight_nonzero S κ level
  obtain ⟨T,e,hT⟩ := nativeSourceGuardedSavedCall_exists next anchor circuit a c hc firstRaw secondRaw hFB
    (fun ψ u raw => ket u raw ψ) record hReadF
    (fun ψ => by simpa only [ket,nativeSourceSavedPhaseKet] using hRun ψ)
  exact ⟨record,T,e,hKeep,hPayload,hT⟩

end QSampVerif.HNTest.NativeLabel
