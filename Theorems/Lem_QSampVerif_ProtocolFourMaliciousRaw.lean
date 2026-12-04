import Theorems.Lem_QSampVerif_ProtocolFourRawCheck
import Theorems.Lem_QSampVerif_ProtocolFourResourceCSS
import Theorems.Lem_QSampVerif_NativeFourLiveKraus

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode Distillation PauliBinary
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- The original verifier observes this clipped projection of a complete
native prover reply. The physical response matrix still keeps all bits. -/
def fourClippedWord {width : ℕ} (n cap : ℕ) (raw : Qubits width) : Word (3*n) :=
  (bitsEquiv (3*n)).symm (fun i => ((List.ofFn raw).take cap).getD i.val false)

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The original Four controller tests exactly the consumed pad shift
and CSS conditions. The prover may send short or extra reports. -/
theorem check_originalRaw_css {front V : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hCallbacks : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (x tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (hAt : front.rounds x+1+r.val < tr.length)
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys)
    {width : ℕ} (raw : Qubits width)
    (hReply : (tr[front.rounds x+1+r.val]'hAt).2 = List.ofFn raw)
    (code : AddSubgroup (Word (jobs[job r].resourceRows v)))
    (hCSS : ∀ d : Reports (jobs[job r].resourceRows v), R.decodedCheck r d ↔
      d 0 ∈ code ∧ d 1 ∈ cssPhaseStabilizers code ∧ d 2 ∈ code) :
    let n := jobs[job r].resourceRows v
    let q := (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2
    let d := trapBlock (fourClippedWord n (V.msgBound x) raw+q.1)
    fourCheck (tup [V.view x tape tr,unary r.val]) = [true] ↔
      3*n ≤ min (V.msgBound x) width ∧ d 0 ∈ code ∧ d 1 ∈ cssPhaseStabilizers code ∧ d 2 ∈ code := by
  intro n q d
  have hRaw := R.check_originalRaw hCallbacks x tape tr r hAt hContext
  dsimp only at hRaw
  rw [hRaw]
  rw [hReply,List.length_take,List.length_ofFn]
  have hDecoded : R.ValidReport r ((distillationRawEquiv n).symm
      (fun i => ((List.ofFn raw).take (V.msgBound x)).getD i.val false)) ↔
      d 0 ∈ code ∧ d 1 ∈ cssPhaseStabilizers code ∧ d 2 ∈ code := by
    change R.decodedCheck r (decodeGadgetReport q ((distillationRawEquiv n).symm _)) ↔ _
    rw [distillationRaw_decodeWord]
    exact hCSS d
  exact and_congr_right' hDecoded

/-- The public mixed frame for an actual original Four roster job has a
nonzero canonical CSS scale and exactly the original strict verdict.
The shared physical frame has no dependence on the secret order. -/
theorem exists_originalCSS (r : Fin (rounds jobs depth)) :
    let n := jobs[job r].resourceRows v
    let p := jobs[job r].distillationOrientation v
    let physical := jobs[job r].plainResourceColumn v (secret R.rows r) π
    ∃ (code : AddSubgroup (Word n)) (s : ℂ), s ≠ 0 ∧
      mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes code s ∧
      ∀ d : Reports n, R.decodedCheck r d ↔ d 0 ∈ code ∧ d 1 ∈ cssPhaseStabilizers code ∧ d 2 ∈ code := by
  intro n p physical
  let kind := jobs[job r]
  let perm := PreparationTreeKind.reportPerm v π
  obtain ⟨code,s,hΦ,hTests⟩ := exists_preparationDistillationCSS kind (kind_four r) v perm (secret R.rows r)
  have hPerm : flatTrapPermutation perm = π := flatTrapPermutation_reportPerm v π
  rw [hPerm] at hΦ
  refine ⟨code,s,?_,hΦ,hTests⟩
  have hW : vectorWeight (mixedSingleWalsh (publicFrameSplit p) physical) = 1 :=
    (mixedSingleWalsh_weight _ _).trans (kind.plainResourceColumn_weight v (secret R.rows r) π)
  intro h
  have hd : cssAmplitudes code s = 0 := by
    funext i
    simp [cssAmplitudes,h]
  rw [hΦ,hd] at hW
  simp [vectorWeight] at hW

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
