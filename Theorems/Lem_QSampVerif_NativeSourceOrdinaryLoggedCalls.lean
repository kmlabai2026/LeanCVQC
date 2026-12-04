import Theorems.Lem_QSampVerif_NativeSourceLoggedCall
import Theorems.Lem_QSampVerif_NativeSourceTapeLocalRetained
import Theorems.Lem_QSampVerif_NativeSourceTapeLocalAttempt
import Theorems.Lem_QSampVerif_NativeSourceRetainedSlice
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original unretained test records one vote and leaves its other
eight verifier label wires in their initialized zero state. -/
theorem nativeSourceFixedTestLoggedCall {S : QFHEScheme} {κ level bits cap t : ℕ}
    {f : Str → Str} (P : Prover) (k i : ℕ) (coins : RSPAttemptCoins S κ level bits) (code : Str)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hf : ∀ {q : ℕ} (u v : Template q) (z : Qubits q),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ level (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate z (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate z u)) (instantiate z v)]) :
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    let r := first.outW.length
    let s := next.outW.length
    let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
    let request := RSPAttemptRequest.test trial
    let msg := rspAttemptFirstPacket request coins
    let w := nativeSourceCanonicalVoteTemplate r s coins code
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let width := nativeSourceAttemptTapeWidth r s work
    let C := nativeSourceFixedAttempt P k i request coins F B ++ Steane.embedCircuit (packetWire n width) (programCircuit M cap t L w)
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap → 1 ≤ cap →
      ∃ (T : NativeSourceLoggedCall n n width) (report : (Qubits r × Qubits s) ≃ T.call.Report),
        T.call.circuit = C ∧ T.call.seed = a ∧ T.call.input = Function.Embedding.refl _ ∧
        T.tests = [] ∧
        (∀ u v, T.label (T.call.record (report (u,v))) = fun j => decide (j.val = 0) &&
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)) ∧
        ∀ u v ψ, T.call.ket (report (u,v)) ψ = nativeSourceFixedAttemptKet first next msg request.secondMessage (u,v) ψ := by
  intro n first next r s trial request msg w work L F B a width C hTime hCap hFit
  obtain ⟨T,report,hC,hSeed,hInput,hGuard,hRead,hBlank,hKet⟩ := nativeSourceFixedTestLocalCall P k i coins code M hf hTime hCap hFit
  let ports (j : Fin 9) := if j.val = 0 then markedProgramRecordPorts M L hFit 0 else nativeSourceAttemptAnswer r s work j
  refine ⟨NativeSourceLoggedCall.unguarded T ports hGuard,report,hC,hSeed,hInput,rfl,?_,hKet⟩
  intro u v
  funext j
  change T.record (report (u,v)) (ports j) = _
  by_cases hj : j.val = 0
  · simp only [ports,hj,if_true,decide_true,Bool.true_and]
    exact (hRead u v).2.2
  · simp only [ports,hj,if_false,decide_false,Bool.false_and]
    exact hBlank u v j

/-- A surplus preparation retains no label. Its two actual raw
responses still act on the prover's live state. -/
noncomputable def nativeSourceSurplusLoggedCall {S : QFHEScheme} {κ level bits : ℕ} (P : Prover) (k i : ℕ)
    (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ level bits) (work : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    NativeSourceLoggedCall (nativeSourceWidth P.n k) (nativeSourceWidth P.n k)
      (nativeSourceAttemptTapeWidth first.outW.length next.outW.length work) :=
  NativeSourceLoggedCall.unguarded (nativeSourceFixedUnformattedCall P k i (.prepare axes) coins work)
    (nativeSourceAttemptAnswer _ _ _) (fun _ => rfl)

/-- The common selected and ideal retained word places its exact
reconstructed label on the answer wires read by the verifier. -/
noncomputable def nativeSourceRetainedWordLoggedCall {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    NativeSourceLoggedCall n (regularTagWidth n) (nativeSourceAttemptTapeWidth r s work) :=
  NativeSourceLoggedCall.unguarded (nativeSourceCanonicalRetainedCall first next message anchor word work)
    (nativeSourceAttemptAnswer _ _ _) (fun _ => rfl)

/-- The selected ciphertext changes the original first response
gates. The physical addresses, initial tape, and final checks are
fixed across both challenge messages. -/
theorem nativeSourceRetainedWordLoggedCall_static {n : ℕ} (first next : RoundStep n)
    (left right : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ) :
    let L := nativeSourceRetainedWordLoggedCall first next left anchor word work
    let R := nativeSourceRetainedWordLoggedCall first next right anchor word work
    L.call.seed = R.call.seed ∧ L.call.input = R.call.input ∧ L.ports = R.ports ∧ L.tests = R.tests :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The selected challenge stage in the actual ordered schedule is
the literal physical comparator circuit at the same allocated slice. -/
theorem nativeSourceRetainedWordLoggedCall_placed {n m tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (chart : Fin (regularTagWidth n) ↪ Fin m) :
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    ∀ slot : Fin (nativeSourceAttemptTapeWidth r s work) ↪ Fin tape,
      ((nativeSourceRetainedWordLoggedCall first next message anchor word work).call.placed chart slot).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement chart tape) (nativeSourceTapeFixedRetainedWord first next message anchor word
          ((nativeSourceAttemptFirstRaw r s work).trans slot) ((nativeSourceAttemptAnswer r s work).trans slot)
          ((nativeSourceAttemptSecondRaw r s work).trans slot)) := by
  intro r s slot
  let size := nativeSourceAttemptTapeWidth r s work
  let T := nativeSourceCanonicalRetainedCall first next message anchor word work
  let F := nativeSourceAttemptFirstRaw r s work
  let A := nativeSourceAttemptAnswer r s work
  let B := nativeSourceAttemptSecondRaw r s work
  change Steane.embedCircuit (nativeSourceTapeSlicePlacement m slot)
    (Steane.embedCircuit (sourceTapeChartPlacement chart size) T.circuit) = _
  rw [nativeSourceCanonicalRetainedCall_circuit,native_embedCircuit_trans,← nativeSourceTapeSlicePlacement_comp_chart,
    ← native_embedCircuit_trans,nativeSourceTapeFixedRetainedWord_embedSlice]

theorem nativeSourceRetainedWordLoggedCall_label {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (u : Qubits first.outW.length) (v : Qubits 9) (b : Qubits next.outW.length) :
    let T := nativeSourceRetainedWordLoggedCall first next message anchor word work
    T.label (T.call.record (show T.call.Report from (u,v,b))) = v := by
  intro T
  let r := first.outW.length
  let s := (reentryResponseStep next anchor []).outW.length
  let F := nativeSourceAttemptFirstRaw r s work
  let A := nativeSourceAttemptAnswer r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let a := nativeSourceAttemptSeed r s work
  have h := (nativeSourceCanonicalRetainedCall_report first next message anchor word work u v b (zeroState n)).2
  change (nativeSourceCanonicalRetainedCall first next message anchor word work).record (u,v,b) =
    nativeSourceRetainedWordLog first next anchor F A B a u v b at h
  change (nativeSourceCanonicalRetainedCall first next message anchor word work).record (u,v,b) ∘ A = v
  rw [h]
  funext j
  have hAB : A j ∉ Set.range B := nativeSourceTapeSlice_off (nativeSourceAttemptSlices r s work) (by decide : (2 : Fin 6) ≠ 1) j
  exact (Steane.replaceBits_outside B _ _ _ hAB).trans (Steane.replaceBits_inside A _ _ j)

/-- The complete native retained word evaluates directly on the
literal triple of raw first reply, written label, and reserved reply. -/
theorem nativeSourceRetainedWordLoggedCall_density {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (work : ℕ)
    (labels : List (Qubits 9)) (ψ : QState n) :
    let T := nativeSourceRetainedWordLoggedCall first next message anchor word work
    T.call.publicDensityStep (fun prev raw => prev++[T.label (T.call.record raw)])
      (Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))) =
      ∑ p : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length,
        let φ := nativeSourceRetainedWordKet first next message anchor word ψ p.1 p.2.1 p.2.2
        Finsupp.single (labels++[p.2.1]) (Matrix.vecMulVec φ (star φ)) := by
  intro T
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let e : R ≃ T.call.Report := Equiv.refl _
  rw [T.call.publicDensityStep_single e]
  apply Finset.sum_congr rfl
  intro p _
  let C := nativeSourceCanonicalRetainedCall first next message anchor word work
  have hLabel := nativeSourceRetainedWordLoggedCall_label first next message anchor word work p.1 p.2.1 p.2.2
  have hKet := (nativeSourceCanonicalRetainedCall_report first next message anchor word work p.1 p.2.1 p.2.2 ψ).1
  change Finsupp.single (labels++[T.label (C.record (p.1,p.2.1,p.2.2))])
    (Matrix.vecMulVec (C.ket (p.1,p.2.1,p.2.2) ψ) (star (C.ket (p.1,p.2.1,p.2.2) ψ))) = _
  rw [hKet]
  exact congrArg (fun v => Finsupp.single (labels++[v]) _) hLabel

end QSampVerif.HNTest.NativeLabel
