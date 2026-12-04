import Theorems.Lem_QSampVerif_NativeSourceTapePhaseReply
import Theorems.Lem_QSampVerif_NativeSourceTapePhaseContinuation

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeMarkedExtraction inverseNativeCircuit nativeSourcePhaseBranchKet

/-- The true reconstructed phase ket on the chart used by the
original reserved reply. -/
noncomputable def nativeSourceReconstructedBeforeKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) (r : SourceRecord S κ L first)
    (v : Qubits 9) (ψ : QState n) : QState (regularTagWidth n) :=
  let θ := runLayered tail
    (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
  retainedRecordedKet v θ ∘ retainedLayoutBasis n

noncomputable def nativeSourceReconstructedPhaseKet {n κ level bits : ℕ} {S : QFHEScheme}
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (coins : RSPAttemptCoins S κ level bits) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (ψ : QState n) (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) : QState (regularTagWidth n) :=
  let θ := runLayered tail
    (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
      retainedLayoutBasis n)
  nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n)

noncomputable def nativeSourceReconstructedPhaseLog {n tape : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (answer : Fin 9 ↪ Fin tape) (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (record : Qubits tape) (v : Qubits 9) (raw : Qubits next.outW.length) : Qubits tape :=
  Steane.replaceBits secondRaw (Steane.replaceBits answer record v) (reentryResponseReport next anchor [] raw)

/-- The measured first reply, the reconstructed label, and the reserved
reply can all be recovered after inserting the diagnosis fields. -/
theorem nativeSourceReconstructedPhaseLog_injective {n tape r : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (firstRaw : Fin r ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) (base : Qubits r → Qubits tape)
    (hFirst : ∀ u, base u ∘ firstRaw = u) (hFA : ∀ j, firstRaw j ∉ Set.range answer)
    (hFB : ∀ j, firstRaw j ∉ Set.range secondRaw) (hAB : ∀ j, answer j ∉ Set.range secondRaw) :
    Function.Injective (fun p : Qubits r × Qubits 9 × Qubits next.outW.length =>
      nativeSourceReconstructedPhaseLog next anchor answer secondRaw (base p.1) p.2.1 p.2.2) := by
  intro p q h
  let log (a : Qubits r × Qubits 9 × Qubits next.outW.length) :=
    nativeSourceReconstructedPhaseLog next anchor answer secondRaw (base a.1) a.2.1 a.2.2
  have hReadF (a : Qubits r × Qubits 9 × Qubits next.outW.length) : log a ∘ firstRaw = a.1 := by
    funext j
    exact (Steane.replaceBits_outside secondRaw _ _ _ (hFB j)).trans
      ((Steane.replaceBits_outside answer _ _ _ (hFA j)).trans (congrFun (hFirst a.1) j))
  have hReadA (a : Qubits r × Qubits 9 × Qubits next.outW.length) : log a ∘ answer = a.2.1 := by
    funext j
    exact (Steane.replaceBits_outside secondRaw _ _ _ (hAB j)).trans (Steane.replaceBits_inside answer _ _ j)
  have hReadB (a : Qubits r × Qubits 9 × Qubits next.outW.length) : log a ∘ secondRaw =
      reentryResponseReport next anchor [] a.2.2 := funext (Steane.replaceBits_inside secondRaw _ _)
  exact Prod.ext ((hReadF p).symm.trans ((congrArg (fun b => b ∘ firstRaw) h).trans (hReadF q)))
    (Prod.ext ((hReadA p).symm.trans ((congrArg (fun b => b ∘ answer) h).trans (hReadA q)))
      ((reentryResponseReport next anchor []).injective ((hReadB p).symm.trans ((congrArg (fun b => b ∘ secondRaw) h).trans (hReadB q)))))

/-- One common native retained phase circuit includes the true first
response, its diagnosis, the physical guard, the chosen label route,
and the original reserved second response. -/
theorem nativeSourceTapeCompleteReconstructedPhase_run {n tape width cap t : ℕ} {f : Str → Str}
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
    ∃ record : Qubits first.outW.length → Qubits tape,
      (∀ u j, j ∉ Set.range L.work → record u j = b u j) ∧
      ∀ ψ : QState n,
      let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
      c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
        (runLayered circuit (withPacket (n := m) (packet := 2)
          (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false))) =
        ∑ u : Qubits first.outW.length, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
          let θ := runLayered tail
            (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
              retainedLayoutBasis n)
          let live := nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v θ ∘ retainedLayoutBasis n)
          let log := Steane.replaceBits secondRaw (Steane.replaceBits answer (record u) v)
            (reentryResponseReport next anchor [] raw)
          withPacket (n := m) (packet := 2) (withPacket live log) nativeSourceAcceptedPhaseBits := by
  intro m d A B packet circuit b row hReady
  have hFirstPhase (u : Qubits first.outW.length) :=
    nativeSourceTapeDiagnosisPhase_fixedSeed M L w hFit active scratch hActive hScratch hApart
      first next anchor axes decode coins u pair z tail (b u)
      (hReady u).1 (hReady u).2.1 (hReady u).2.2.1 (hReady u).2.2.2.2.2 hTime hCap
  let record (u : Qubits first.outW.length) := (hFirstPhase u).choose
  refine ⟨record,fun u j hj => (hFirstPhase u).choose_spec.1 j hj,?_⟩
  intro ψ c
  let φ (u : Qubits first.outW.length) : QState (m+2) :=
    runLayered A (withPacket (n := m) (packet := 2)
      (withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) packet ψ u)) (b u)) (fun _ => false))
  let B' := Steane.embedCircuit (coreWire m 2) B
  let guard (x : Qubits (m+2)) := x ∘ packetWire m 2
  let input := withPacket (n := m) (packet := 2) (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false)
  have hRunFirst : runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input = ∑ u, φ u :=
    nativeSourceTapeFirstPhase_run first packet firstRaw A a ψ hFirst
  have hRun : runLayered circuit input = ∑ u, runLayered B' (φ u) := by
    change runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input = _
    rw [show runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input =
      runLayered B' (runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input) from List.foldl_append ..,
      hRunFirst,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
  rw [hRun]
  have hLinear : c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (∑ u, runLayered B' (φ u)) =
      ∑ u, c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (runLayered B' (φ u)) := by
    funext x
    simp only [markedHistoryFiber,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [Finset.mul_sum]
  rw [hLinear]
  apply Finset.sum_congr rfl
  intro u _
  let θ := runLayered tail
    (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
      retainedLayoutBasis n)
  have hPreserve (j : Fin tape) (hj : j ∉ Set.range L.work) : record u j = b u j :=
    (hFirstPhase u).choose_spec.1 j hj
  have hAnswer (j : Fin 9) : record u (answer j) = false :=
    (hPreserve _ (hAnswerWork j)).trans ((hReady u).2.2.2.1 j)
  have hSecond (j : Fin (reentryResponseStep next anchor []).outW.length) : record u (secondRaw j) = false :=
    (hPreserve _ (hSecondWork j)).trans ((hReady u).2.2.2.2.1 j)
  have hLocal := (hFirstPhase u).choose_spec.2.2 ψ
  have hSupport (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ record u →
      φ u x = 0 := hLocal.1 x
  have hAmplitude (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = record u →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * φ u x = θ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape) := hLocal.2 x
  have hResult := nativeSourcePhaseGuard_reconstructedSecond next anchor answer secondRaw (record u) θ (φ u) c
    hAnswer hSecond hSecondAnswer hSupport hAmplitude
  exact hResult

/-- The physical first reply and diagnosis give the exact guarded
phase ket for every raw branch, followed by any native continuation
placed on the live chart and its private tape. -/
theorem nativeSourceTapeCompletePhase_continuation {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j)
    {S : QFHEScheme} {κ level bits : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ level bits)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (B : Layered (regularTagWidth n+tape))
    (a : Qubits tape) (hFirst : ∀ j, a (firstRaw j) = false)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length+t*pushMax M.tm.m ≤ cap) :
    let m := regularTagWidth n+tape
    let d := nativeSourceTapeDiagnosisLayout n M L hFit active scratch hActive hScratch hApart
    let A := nativeSourceTapeDiagnosisCircuit M L w d next anchor pair z tail
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let circuit := nativeSourceTapeFirstPhase first packet firstRaw A ++ Steane.embedCircuit (coreWire m 2) B
    let b (u : Qubits first.outW.length) := Steane.replaceBits firstRaw a u
    let row (u : Qubits first.outW.length) := (axes,preparationBits
      (oldSourceLabel S κ level first axes decode (coins.keygen,coins.encrypt,u)))
    (∀ u, (∀ j, b u (L.work j) = false) ∧ b u active = true ∧ (∀ j, b u (scratch j) = false) ∧
      f (instantiate (b u ∘ L.source) w) = markedDefectPayload (row u)) →
    ∃ record : Qubits first.outW.length → Qubits tape,
      (∀ u j, j ∉ Set.range L.work → record u j = b u j) ∧
      ∀ ψ : QState n,
      let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
      c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
        (runLayered circuit (withPacket (n := m) (packet := 2)
          (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false))) =
        ∑ u : Qubits first.outW.length,
          let θ := runLayered tail
            (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
              retainedLayoutBasis n)
          withPacket (n := m) (packet := 2) (runLayered B (withPacket θ (record u))) nativeSourceAcceptedPhaseBits := by
  intro m d A packet circuit b row hReady
  have hFirstPhase (u : Qubits first.outW.length) :=
    nativeSourceTapeDiagnosisPhase_fixedSeed M L w hFit active scratch hActive hScratch hApart
      first next anchor axes decode coins u pair z tail (b u)
      (hReady u).1 (hReady u).2.1 (hReady u).2.2.1 (hReady u).2.2.2 hTime hCap
  let record (u : Qubits first.outW.length) := (hFirstPhase u).choose
  refine ⟨record,fun u j hj => (hFirstPhase u).choose_spec.1 j hj,?_⟩
  intro ψ c
  let φ (u : Qubits first.outW.length) : QState (m+2) :=
    runLayered A (withPacket (n := m) (packet := 2)
      (withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) packet ψ u)) (b u)) (fun _ => false))
  let B' := Steane.embedCircuit (coreWire m 2) B
  let guard (x : Qubits (m+2)) := x ∘ packetWire m 2
  let input := withPacket (n := m) (packet := 2) (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false)
  have hRunFirst : runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input = ∑ u, φ u :=
    nativeSourceTapeFirstPhase_run first packet firstRaw A a ψ hFirst
  have hRun : runLayered circuit input = ∑ u, runLayered B' (φ u) := by
    change runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input = _
    rw [show runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input =
      runLayered B' (runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input) from List.foldl_append ..,
      hRunFirst,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
  rw [hRun]
  have hLinear : c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (∑ u, runLayered B' (φ u)) =
      ∑ u, c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (runLayered B' (φ u)) := by
    funext x
    simp only [markedHistoryFiber,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [Finset.mul_sum]
  rw [hLinear]
  apply Finset.sum_congr rfl
  intro u _
  let θ := runLayered tail
    (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
      retainedLayoutBasis n)
  have hLocal := (hFirstPhase u).choose_spec.2.2 ψ
  have hSupport (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ record u →
      φ u x = 0 := hLocal.1 x
  have hAmplitude (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = record u →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * φ u x = θ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape) := hLocal.2 x
  have hR := nativeSourcePhaseGuard_project (record u) θ (φ u) c hSupport hAmplitude
  change c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
      (runLayered (Steane.embedCircuit (coreWire m 2) B) (φ u)) = _
  rw [nativeSourcePhaseGuard_embed_commute,← Steane.runLayered_smul,hR,withPacket_embed]

/-- For an old-label phase the actual diagnosis record already holds
the retained answer. The same original second reply runs on that
guarded chart and records every raw branch. -/
theorem nativeSourceTapeCompleteSavedPhase_run {n tape width cap t : ℕ} {f : Str → Str}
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
    (∀ u, (∀ j, b u (L.work j) = false) ∧ b u active = true ∧ (∀ j, b u (scratch j) = false) ∧
      (∀ j, b u (secondRaw j) = false) ∧
      f (instantiate (b u ∘ L.source) w) = markedDefectPayload (row u)) →
    ∃ record : Qubits first.outW.length → Qubits tape,
      (∀ u j, j ∉ Set.range L.work → record u j = b u j) ∧
      (∀ u, record u ∘ markedProgramRecordPorts M L hFit = markedDefectPayloadBits (row u)) ∧
      ∀ ψ : QState n,
      let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
      c • markedHistoryFiber (fun x => x ∘ packetWire m 2) nativeSourceAcceptedPhaseBits
        (runLayered circuit (withPacket (n := m) (packet := 2)
          (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false))) =
        ∑ u : Qubits first.outW.length, ∑ raw : Qubits next.outW.length,
          let θ := runLayered tail
            (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
              retainedLayoutBasis n)
          let live := nativeMarkedSecondLinear next anchor [] raw θ
          let log := Steane.replaceBits secondRaw (record u)
            (reentryResponseReport next anchor [] raw)
          withPacket (n := m) (packet := 2) (withPacket live log) nativeSourceAcceptedPhaseBits := by
  intro m d A B packet circuit b row hReady
  have hFirstPhase (u : Qubits first.outW.length) :=
    nativeSourceTapeDiagnosisPhase_fixedSeed M L w hFit active scratch hActive hScratch hApart
      first next anchor axes decode coins u pair z tail (b u)
      (hReady u).1 (hReady u).2.1 (hReady u).2.2.1 (hReady u).2.2.2.2 hTime hCap
  let record (u : Qubits first.outW.length) := (hFirstPhase u).choose
  refine ⟨record,fun u j hj => (hFirstPhase u).choose_spec.1 j hj,
    fun u => (hFirstPhase u).choose_spec.2.1,?_⟩
  intro ψ c
  let φ (u : Qubits first.outW.length) : QState (m+2) :=
    runLayered A (withPacket (n := m) (packet := 2)
      (withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) packet ψ u)) (b u)) (fun _ => false))
  let B' := Steane.embedCircuit (coreWire m 2) B
  let guard (x : Qubits (m+2)) := x ∘ packetWire m 2
  let input := withPacket (n := m) (packet := 2) (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) (fun _ => false)
  have hRunFirst : runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input = ∑ u, φ u :=
    nativeSourceTapeFirstPhase_run first packet firstRaw A a ψ hFirst
  have hRun : runLayered circuit input = ∑ u, runLayered B' (φ u) := by
    change runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input = _
    rw [show runLayered (nativeSourceTapeFirstPhase first packet firstRaw A ++ B') input =
      runLayered B' (runLayered (nativeSourceTapeFirstPhase first packet firstRaw A) input) from List.foldl_append ..,
      hRunFirst,← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
  rw [hRun]
  have hLinear : c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (∑ u, runLayered B' (φ u)) =
      ∑ u, c • markedHistoryFiber guard nativeSourceAcceptedPhaseBits (runLayered B' (φ u)) := by
    funext x
    simp only [markedHistoryFiber,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp [Finset.mul_sum]
  rw [hLinear]
  apply Finset.sum_congr rfl
  intro u _
  let θ := runLayered tail
    (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z (coins.keygen,coins.encrypt,u) ψ ∘
      retainedLayoutBasis n)
  have hPreserve (j : Fin tape) (hj : j ∉ Set.range L.work) : record u j = b u j :=
    (hFirstPhase u).choose_spec.1 j hj
  have hSecond (j : Fin (reentryResponseStep next anchor []).outW.length) : record u (secondRaw j) = false :=
    (hPreserve _ (hSecondWork j)).trans ((hReady u).2.2.2.1 j)
  have hLocal := (hFirstPhase u).choose_spec.2.2 ψ
  have hSupport (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape ≠ record u →
      φ u x = 0 := hLocal.1 x
  have hAmplitude (x : Qubits (m+2)) : (x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape = record u →
      x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
      c * φ u x = θ ((x ∘ coreWire m 2) ∘ coreWire (regularTagWidth n) tape) := hLocal.2 x
  have hResult := nativeSourcePhaseGuard_savedSecond next anchor secondRaw (record u) θ (φ u) c
    hSecond hSupport hAmplitude
  exact hResult

end QSampVerif.HNTest.NativeLabel
