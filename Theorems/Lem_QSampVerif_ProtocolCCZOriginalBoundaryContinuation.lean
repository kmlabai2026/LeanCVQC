import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalContinuationReadout

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 10300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity TrapCode NativeFixedTranscript
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

def next (t : Transcript) : Str := (V.next (V.view x w.tape t)).take (V.msgBound x)

theorem next_on_suffix (P : Prover) (count : ℕ) (a : Path P (start+past*Rounds) count)
    (k : ℕ) (hk : k < count) (fit : past*Rounds+k < w.run.horizon) :
    let τ := adaptiveResourceHistory P w.next (start+past*Rounds) count a w.prior
    let q := τ.take (start+past*Rounds+k)
    w.next q =
      (((w.run.stateAt split tracks start (V.msgBound x) q).map
        (w.run.command split tracks (past*Rounds+k) gates reports fit)).getD []).take (V.msgBound x) := by
  intro τ q
  have hLen : τ.length = start+past*Rounds+count :=
    (adaptiveResourceHistory_length P w.next _ count a w.prior).trans (congrArg (·+count) w.length)
  have hTake : τ.take w.prior.length = w.prior := List.take_append_length
  have hPrefix : w.prior <+: q := by
    rw [← hTake]
    have hle : w.prior.length ≤ start+past*Rounds+k := w.length.le.trans (Nat.le_add_right _ _)
    exact List.take_prefix_take_left hle
  have hClock : q.length-start = past*Rounds+k := by
    change (τ.take (start+past*Rounds+k)).length-start = _
    rw [List.length_take_of_le (by omega)]
    omega
  have hFit : q.length-start < w.run.horizon := hClock.symm ▸ fit
  have hSend := w.sender q hPrefix hFit
  have hCommand {i j : ℕ} (h : i = j) (hi : i < w.run.horizon) (hj : j < w.run.horizon) :
      w.run.command split tracks i gates reports hi = w.run.command split tracks j gates reports hj := by
    cases h
    rfl
  exact (congrArg (List.take (V.msgBound x)) hSend).trans
    (congrArg (fun f => (((w.run.stateAt split tracks start (V.msgBound x) q).map f).getD []).take (V.msgBound x))
      (hCommand hClock hFit fit))

/-- Admitted original pad witnesses with the same effective live
boundary have the identical actual native continuation. Their sender
equalities come directly from their own original verifier transcripts. -/
theorem nativeContinuation_eq {O : Type*} [DecidableEq O]
    (t : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)
    (h : w.run.SuffixGeometryOn t.run (past*Rounds))
    (P : Prover) (output answer : Transcript → Option O) (count remain : ℕ) :
    let clock := start+past*Rounds
    let scope := w.run.boundaryPadSlots past (fun j : Roots w.run =>
      cczStateMembers (j.val*cczDistillationNodes depth) w.seed.verifierState)
    let A := w.run.stateAt split tracks start (V.msgBound x)
    let B := t.run.stateAt split tracks start (V.msgBound x)
    past*Rounds+count ≤ w.run.horizon →
    w.run.OriginalBoundaryAgreement t.run past scope w.seed t.seed →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P w.next clock count a w.prior
      A τ = none → ∀ q, τ <+: q → output q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P t.next clock count a t.prior
      B τ = none → ∀ q, τ <+: q → answer q = none) →
    (∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P w.next clock count a w.prior
      let σ := adaptiveResourceHistory P t.next clock count a t.prior
      ∀ a' b', A τ = some a' → B σ = some b' → w.run.OriginalBoundaryAgreement t.run past scope a' b' →
      nativeAcceptedOutputLinear P w.next output (clock+count) remain τ =
        nativeAcceptedOutputLinear P t.next answer (clock+count) remain σ) →
    nativeAcceptedOutputLinear P w.next output clock (count+remain) w.prior =
      nativeAcceptedOutputLinear P t.next answer clock (count+remain) t.prior := by
  intro clock scope A B hLength hAgree hReject hReject' hTerminal
  exact h.nativeAcceptedOutput_eq_of_boundary P w.next t.next output answer split tracks count remain (V.msgBound x)
    start gates reports w.prior t.prior w.seed t.seed w.length t.length hLength w.state t.state hAgree
    (w.next_on_suffix P count) (t.next_on_suffix P count) hReject hReject' hTerminal

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization
