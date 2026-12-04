import Theorems.Lem_QSampVerif_NativeSourceTapeRetainedWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- This retained circuit sends the verifier's fixed nonchallenged
packet to the original first response before applying its native word
and reserved reentry response. Each raw result has its own tape row. -/
def nativeSourceTapeFixedRetainedWord {n tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    Layered (regularTagWidth n+tape) :=
  Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire n) tape)
    (nativeSourceFixedReply first message firstRaw) ++ nativeSourceTapeRetainedWord next anchor word answer secondRaw

/-- The raw first response followed by the chosen retained word,
before the same original reserved response. -/
noncomputable def nativeSourceRetainedWordPreparedKet {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (ψ : QState n)
    (u : Qubits first.outW.length) (v : Qubits 9) : QState (regularTagWidth n) :=
  let φ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) message ψ u)
  retainedRecordedKet v (runLayered word φ) ∘ retainedLayoutBasis n

noncomputable def nativeSourceRetainedWordKet {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (ψ : QState n)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) : QState (regularTagWidth n) :=
  let φ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) message ψ u)
  nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v (runLayered word φ) ∘ retainedLayoutBasis n)

noncomputable def nativeSourceRetainedWordLog {n tape : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) (a : Qubits tape)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) : Qubits tape :=
  Steane.replaceBits secondRaw (Steane.replaceBits answer (Steane.replaceBits firstRaw a u) v)
    (reentryResponseReport next anchor [] raw)

/-- An ideal retained preparation with fixed independent choices has
one physical circuit for all incoming histories and raw replies. The
recorded states use the exact native ideal word before the second
prover response. -/
theorem nativeSourceTapeFixedRetainedWord_run {n tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState n)
    (hFirst : ∀ j, a (firstRaw j) = false)
    (hAnswer : ∀ j, a (answer j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hAnswerFirst : ∀ j, answer j ∉ Set.range firstRaw)
    (hSecondFirst : ∀ j, secondRaw j ∉ Set.range firstRaw)
    (hSecondAnswer : ∀ j, secondRaw j ∉ Set.range answer) :
    runLayered (nativeSourceTapeFixedRetainedWord first next message anchor word firstRaw answer secondRaw)
      (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
        withPacket (nativeSourceRetainedWordKet first next message anchor word ψ u v raw)
          (nativeSourceRetainedWordLog first next anchor firstRaw answer secondRaw a u v raw) := by
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  let U := nativeSourceFixedReply first message firstRaw
  let W := nativeSourceTapeRetainedWord next anchor word answer secondRaw
  let branch (u : Qubits first.outW.length) :=
    withPacket (response (some first) message ψ u) (Steane.replaceBits firstRaw a u)
  let placed (u : Qubits first.outW.length) :=
    withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) message ψ u))
      (Steane.replaceBits firstRaw a u)
  let initial := withPacket (Steane.onRegister (regularTagInputWire n) ψ) a
  have hFirst₀ : runLayered U (withPacket ψ a) = ∑ u, branch u :=
    nativeSourceFixedReply_run first message firstRaw a hFirst ψ
  have hLift : Steane.onRegister e (∑ u, branch u) = ∑ u, Steane.onRegister e (branch u) := by
    funext x
    simp only [Steane.onRegister,Finset.sum_apply]
    split <;> simp_all
  have hInput : initial = Steane.onRegister e (withPacket ψ a) :=
    (sourceTapeChartPlacement_withPacket (regularTagInputWire n) ψ a).symm
  have hFirstPlaced : runLayered (Steane.embedCircuit e U) initial = ∑ u, placed u := by
    rw [hInput,Steane.run_onRegister,hFirst₀,hLift]
    exact Finset.sum_congr rfl (fun u _ => sourceTapeChartPlacement_withPacket (regularTagInputWire n)
      (response (some first) message ψ u) (Steane.replaceBits firstRaw a u))
  have hSum : runLayered W (∑ u, placed u) = ∑ u, runLayered W (placed u) := by
    simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear W) placed Finset.univ
  change runLayered (Steane.embedCircuit e U ++ W) initial = _
  rw [show runLayered (Steane.embedCircuit e U ++ W) initial =
      runLayered W (runLayered (Steane.embedCircuit e U) initial) from List.foldl_append ..,hFirstPlaced,hSum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [nativeSourceRetainedWordKet,nativeSourceRetainedWordLog]
  exact nativeSourceTapeRetainedWord_run next anchor word answer secondRaw (Steane.replaceBits firstRaw a u)
    (fun j => (Steane.replaceBits_outside firstRaw a u _ (hAnswerFirst j)).trans (hAnswer j))
    (fun j => (Steane.replaceBits_outside firstRaw a u _ (hSecondFirst j)).trans (hSecond j)) hSecondAnswer
    (response (some first) message ψ u)

end QSampVerif.HNTest.NativeLabel
