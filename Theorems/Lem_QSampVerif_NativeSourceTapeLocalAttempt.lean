import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceTapeCanonicalAttempt

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript HonestSourceEval
open Turing NativeTapeTemplate BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem nativeSourceAttempt_onRegister_refl {n : ℕ} (ψ : QState n) :
    Steane.onRegister (Function.Embedding.refl (Fin n)) ψ = ψ := by
  funext x
  have h : Steane.outsideZero (Function.Embedding.refl (Fin n)) x := fun j hj => (hj ⟨j,rfl⟩).elim
  rw [Steane.onRegister,if_pos h]
  rfl

/-- The original pair of replies in an unretained call stays on the
current live chart regardless of the recorded test result. -/
noncomputable def nativeSourceFixedAttemptKet {n : ℕ} (first next : RoundStep n) (msg second : Str)
    (raw : Qubits first.outW.length × Qubits next.outW.length) (ψ : QState n) : QState n :=
  response (some next) second (response (some first) msg ψ raw.1) raw.2

/-- Install an original two-reply attempt in the ordered circuit. The
record may include the bounded original formatter's actual output. -/
noncomputable def nativeSourceFixedAttemptLocalCall {n tape : ℕ} (first next : RoundStep n) (msg second : Str)
    (C : Layered (n+tape)) (a : Qubits tape)
    (record : Qubits first.outW.length × Qubits next.outW.length → Qubits tape)
    (hRecord : Function.Injective record)
    (hRun : ∀ ψ : QState n, runLayered C (withPacket ψ a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        withPacket (nativeSourceFixedAttemptKet first next msg second (u,v) ψ) (record (u,v))) :
    NativeSourceLocalCall n n tape where
  Report := Qubits first.outW.length × Qubits next.outW.length
  finiteReport := inferInstance
  input := Function.Embedding.refl _
  circuit := C
  seed := a
  guard := fun _ => true
  record := record
  ket := nativeSourceFixedAttemptKet first next msg second
  distinct := hRecord
  replay ψ := by
    change runLayered C (withPacket (Steane.onRegister (Function.Embedding.refl (Fin n)) ψ) a) = _
    rw [nativeSourceAttempt_onRegister_refl,hRun,Fintype.sum_prod_type]

/-- When no source label is kept, the actual original response pair
can be fed directly to the ordered tape without any extra generator.
In particular this is the surplus preparation after all keeps. -/
noncomputable def nativeSourceFixedUnformattedCall {S : QFHEScheme} {κ L bits : ℕ} (P : Prover)
    (k i : ℕ) (A : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits) (work : ℕ) :
    let first := nativeOriginalSourceStep P k i false
    let next := nativeOriginalSourceStep P k i true
    NativeSourceLocalCall (nativeSourceWidth P.n k) (nativeSourceWidth P.n k)
      (nativeSourceAttemptTapeWidth first.outW.length next.outW.length work) := by
  intro first next
  let n := nativeSourceWidth P.n k
  let r := first.outW.length
  let s := next.outW.length
  let widths := nativeSourceAttemptSlices r s work
  let F := nativeSourceAttemptFirstRaw r s work
  let B := nativeSourceAttemptSecondRaw r s work
  let a := nativeSourceAttemptSeed r s work
  let C := nativeSourceFixedAttempt P k i A coins F B
  let record (p : Qubits r × Qubits s) := nativeSourceAttemptRawPair work p.1 p.2
  have hInjective : Function.Injective record := by
    intro u v h
    exact Prod.ext ((nativeSourceAttemptRawPair_first work u.1 u.2).symm.trans
      ((congrArg (fun b => b ∘ F) h).trans (nativeSourceAttemptRawPair_first work v.1 v.2)))
      ((nativeSourceAttemptRawPair_second work u.1 u.2).symm.trans
        ((congrArg (fun b => b ∘ B) h).trans (nativeSourceAttemptRawPair_second work v.1 v.2)))
  refine nativeSourceFixedAttemptLocalCall first next (rspAttemptFirstPacket A coins) A.secondMessage C a record hInjective ?_
  intro ψ
  have hRun := nativeSourceFixedAttempt_run P k i A coins F B a
    (nativeSourceAttemptSeed_blank r s work 0 (by decide)) (nativeSourceAttemptSeed_blank r s work 1 (by decide))
    (nativeSourceTapeSlice_off widths (by decide : (1 : Fin 6) ≠ 0)) ψ
  exact hRun

/-- The actual native source test fits into the stationary chart and
keeps both original replies and the verifier's decoded vote. -/
theorem nativeSourceFixedTestLocalCall {S : QFHEScheme} {κ level bits cap t : ℕ}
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
    let w := nativeSourceCanonicalVoteTemplate r s coins code
    let work := Padded.width M.toTM2ComputableAux cap t
    let L := nativeSourceAttemptProgramLayout r s work
    let F := nativeSourceAttemptFirstRaw r s work
    let B := nativeSourceAttemptSecondRaw r s work
    let a := nativeSourceAttemptSeed r s work
    let width := nativeSourceAttemptTapeWidth r s work
    let C := nativeSourceFixedAttempt P k i request coins F B ++ Steane.embedCircuit (packetWire n width) (programCircuit M cap t L w)
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap → ∀ hFit : 1 ≤ cap,
      ∃ T : NativeSourceLocalCall n n width, ∃ report : (Qubits r × Qubits s) ≃ T.Report,
        T.circuit = C ∧ T.seed = a ∧ T.input = Function.Embedding.refl _ ∧ (∀ b, T.guard b = true) ∧
        (∀ u v, T.record (report (u,v)) ∘ F = u ∧ T.record (report (u,v)) ∘ B = v ∧
          T.record (report (u,v)) (markedProgramRecordPorts M L hFit 0) = trial.acceptsReport
            (rspAttemptDecode (sourceFirstDecoder code) request coins (List.ofFn u)) (List.ofFn v)) ∧
        (∀ u v j, T.record (report (u,v)) (nativeSourceAttemptAnswer r s work j) = false) ∧
        ∀ u v ψ, T.ket (report (u,v)) ψ = nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket request coins)
          request.secondMessage (u,v) ψ := by
  intro n first next r s trial request w work L F B a width C hTime hCap hFit
  obtain ⟨row,hRead,hBlank,hRun⟩ := nativeSourceTapeCanonicalVote_run P k i coins code M hf hTime hCap hFit
  let record (p : Qubits r × Qubits s) := row p.1 p.2
  have hInjective : Function.Injective record := by
    intro u v h
    exact Prod.ext (((hRead u.1 u.2).1).symm.trans ((congrArg (fun b => b ∘ F) h).trans (hRead v.1 v.2).1))
      (((hRead u.1 u.2).2.1).symm.trans ((congrArg (fun b => b ∘ B) h).trans (hRead v.1 v.2).2.1))
  let T := nativeSourceFixedAttemptLocalCall first next (rspAttemptFirstPacket request coins) request.secondMessage
    C a record hInjective hRun
  exact ⟨T,Equiv.refl _,rfl,rfl,rfl,fun _ => rfl,hRead,hBlank,fun _ _ _ => rfl⟩

end QSampVerif.HNTest.NativeLabel
