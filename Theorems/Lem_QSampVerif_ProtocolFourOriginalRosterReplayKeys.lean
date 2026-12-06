import Theorems.Lem_QSampVerif_NativeFourOriginalRosterKeyReplay
import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterChart

set_option autoImplicit false
set_option maxRecDepth 9900
set_option maxHeartbeats 2800000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode PauliBinary NativeFixedTranscript
open FourOriginalClearFrontier
open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev pattern (j : FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
private abbrev N := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original verifier reads just the measured prefix of the clipped
reply. Every physical reply bit remains in the prover transcript. -/
def originalRosterReplyWord (n : ℕ) (reply : Str) : Word (3*n) :=
  (bitsEquiv (3*n)).symm (fun i => reply.getD i.val false)

private theorem replyWord_cast {m n : ℕ} (e : m = n) (reply : Str) :
    cast (congrArg (fun u => Word (3*u)) e) (originalRosterReplyWord m reply) =
      originalRosterReplyWord n reply := by
  subst n
  rfl

private theorem rosterWord_cast_add {a b : ℕ} (e : a = b) (x y : Word (3*a)) :
    cast (congrArg (fun u => Word (3*u)) e) (x+y) =
      cast (congrArg (fun u => Word (3*u)) e) x + cast (congrArg (fun u => Word (3*u)) e) y := by
  subst b
  rfl

private theorem rosterKey_cast_fst {a b : ℕ} (e : a = b) (p : Key (3*a)) :
    (cast (congrArg (fun u => Key (3*u)) e) p).1 = cast (congrArg (fun u => Word (3*u)) e) p.1 := by
  subst b
  rfl

/-- The measured key removed from the independent Four tape is exactly
the original verifier's key for this job, node and physical width. -/
theorem originalRosterMeasuredRow_eq (r : Fin (rounds jobs d)) (hr : r.val < N (jobs := jobs) (d := d)) :
    cast (congrArg (fun u => Key (3*u)) (originalRosterWidth_eq v r hr))
      (fourOriginalRosterMeasuredRow (originalRosterWidth jobs v) R.originalRosterKeyTape.2 r.val) =
      (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2 := by
  let j := fourOriginalRosterJob hr
  let i : Fin (fourTreeNodeOrder d).length := ⟨r.val%(fourTreeNodeOrder d).length,fourOriginalRosterNodeRange hr⟩
  have hJob : originalRosterJobIndex jobs j = job r := originalRosterJob_eq r hr
  have hNode : i = nodeIndex r := Fin.ext (originalRosterNodeIndex_eq r).symm
  have hNative (a b : Fin jobs.length) (e : a = b) (s t : Fin (fourTreeNodeOrder d).length) (h : s = t) :
      cast (congrArg (fun j : Fin jobs.length => Key (3*jobs[j].resourceRows v)) e)
        (distillationMixedKeySplit (jobs[a].distillationOrientation v)
          ((fourTreeNodeOrder d)[s].replayedKeys (jobs[a].distillationOrientation v) (R.originalLeafPads a))).2 =
        (distillationMixedKeySplit (jobs[b].distillationOrientation v)
          ((fourTreeNodeOrder d)[t].replayedKeys (jobs[b].distillationOrientation v) (R.originalLeafPads b))).2 := by
    subst b
    subst t
    rfl
  have hExact := hNative _ _ hJob _ _ hNode
  have hWidth : fourOriginalRosterWidth d (originalRosterWidth jobs v) r.val = originalRosterWidth jobs v j :=
    dif_pos hr
  rw [fourOriginalRosterMeasuredRow,dif_pos hr]
  change cast (congrArg (fun u => Key (3*u)) (originalRosterWidth_eq v r hr))
    (cast (congrArg (fun u => Key (3*u)) hWidth.symm) (R.originalRosterKeyTape.2 j i)) = _
  rw [cast_cast, R.originalRosterKeyTape_consumed j i]
  exact hExact

/-- Pulling back the complete original tape with its kept root keys
gives the actual pad on every selected original source leaf. -/
theorem originalRosterKeySuffix_eq :
    let N := N (jobs := jobs) (d := d)
    let W := originalRosterWidth jobs v
    let p := pattern (jobs := jobs) (v := v)
    fourOriginalRosterKeySuffix p (fun _ j _ => R.originalRosterKeyTape.1 j) 0 N
      (fourOriginalRosterMeasuredEquiv W R.originalRosterKeyTape.2) =
      fun j i => R.originalRosterLeafPads j i.val := by
  intro N W p
  rw [fourOriginalRosterMeasuredEquiv_apply]
  exact (fourOriginalRosterKeySuffix_replay W p R.originalRosterLeafPads 0 N (Nat.zero_add N)).trans
    (fourOriginalRosterReplayKeys_zero W p R.originalRosterLeafPads)

/-- A clipped reply passes the actual private Four verifier exactly
when its measured ciphertext word shifts into the analytic CSS fiber. -/
theorem originalRosterReply_iff
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let a := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (r : Fin (rounds jobs d)) (hr : r.val < N (jobs := jobs) (d := d)) (reply : Str) :
    let W := originalRosterWidth jobs v
    let m := fourOriginalRosterWidth d W r.val
    let n := jobs[job r].resourceRows v
    let pad := fourOriginalRosterMeasuredRow W R.originalRosterKeyTape.2 r.val
    let ready : ℕ → Bool := fun _ => decide (3*m ≤ reply.length)
    (3*n ≤ reply.length ∧ R.ValidReport r ((distillationRawEquiv n).symm (fun i => reply.getD i.val false))) ↔
      originalRosterReplyWord m reply + pad.1 ∈ fourOriginalRosterAccept V ready r.val := by
  intro W m n pad ready
  let j := fourOriginalRosterJob hr
  have hJob : originalRosterJobIndex jobs j = job r := originalRosterJob_eq r hr
  have hWidth : m = W j := dif_pos hr
  have hWidthActual : m = n := originalRosterWidth_eq v r hr
  have hSize : (3*n ≤ reply.length) ↔ (3*m ≤ reply.length) := by rw [hWidthActual]
  have hCheck {a b : Fin jobs.length} (e : a = b) (y : Word (3*jobs[a].resourceRows v)) :
      preparationDistillationDecodedChecks jobs[b] (R.originalJobSecret b) (PreparationTreeKind.reportPerm v π)
        (trapBlock (cast (congrArg (fun j : Fin jobs.length => Word (3*jobs[j].resourceRows v)) e) y)) ↔
        preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π)
          (trapBlock y) := by
    subst b
    rfl
  let shifted := originalRosterReplyWord m reply + pad.1
  have hDecoded : R.ValidReport r ((distillationRawEquiv n).symm (fun i => reply.getD i.val false)) ↔
      supportedCSSReport (V j) (trapBlock (cast (congrArg (fun u => Word (3*u)) hWidth) shifted)) := by
    unfold ValidReport decodedCheck
    rw [distillationRaw_decodeWord]
    have hSecret : secret R.rows r = R.originalJobSecret (job r) := rfl
    rw [hSecret]
    have hShift : cast (congrArg (fun a : Fin jobs.length => Word (3*jobs[a].resourceRows v)) hJob)
        (cast (congrArg (fun u => Word (3*u)) hWidth) shifted) =
        originalRosterReplyWord n reply +
          (distillationMixedKeySplit (jobs[job r].distillationOrientation v) (R.replayKeys r)).2.1 := by
      rw [cast_cast]
      change cast (congrArg (fun u => Word (3*u)) hWidthActual) (originalRosterReplyWord m reply + pad.1) = _
      refine (rosterWord_cast_add hWidthActual _ _).trans (congrArg₂ (· + ·) (replyWord_cast hWidthActual reply) ?_)
      exact (rosterKey_cast_fst hWidthActual pad).symm.trans (congrArg Prod.fst (R.originalRosterMeasuredRow_eq r hr))
    have h := hCheck hJob (cast (congrArg (fun u => Word (3*u)) hWidth) shifted)
    rw [hShift] at h
    exact h.trans (hCSS j _)
  change (_ ∧ _) ↔ shifted ∈ fourOriginalRosterAccept V ready r.val
  rw [fourOriginalRosterAccept,dif_pos hr]
  by_cases hw : 3*m ≤ reply.length
  · have hReady : ready r.val = true := decide_eq_true hw
    simp only [hReady,if_true,Finset.mem_filter,Finset.mem_univ,true_and,hSize.mpr hw]
    exact hDecoded
  · have hReady : ready r.val = false := decide_eq_false hw
    simp only [hReady,Bool.false_eq_true,if_false,Finset.notMem_empty,hSize.not.mpr hw,false_and]

/-- On the original transcript, the actual literal Four verdict has the
same guard and accepted-word fiber used by the native density replay. -/
theorem literalVerdicts_iff_originalRosterAccept {front Vfy : ClassicalVerifier}
    (V : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let a := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[a] (R.originalJobSecret a) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (V j) y)
    (x : Str) (tr : Transcript) (r : Fin (rounds jobs d))
    (hAt : front.rounds x+1+r.val < tr.length) (hr : r.val < N (jobs := jobs) (d := d)) :
    let reply := (tr[front.rounds x+1+r.val]'hAt).2.take (Vfy.msgBound x)
    let W := originalRosterWidth jobs v
    let m := fourOriginalRosterWidth d W r.val
    let pad := fourOriginalRosterMeasuredRow W R.originalRosterKeyTape.2 r.val
    let ready : ℕ → Bool := fun _ => decide (3*m ≤ reply.length)
    R.literalVerdicts (front := front) (V := Vfy) x tr r.val = true ↔
      originalRosterReplyWord m reply + pad.1 ∈ fourOriginalRosterAccept V ready r.val := by
  intro reply W m pad ready
  rw [literalVerdicts,dif_pos ⟨r.isLt,hAt⟩,decide_eq_true_eq]
  exact R.originalRosterReply_iff V hCSS r hr reply

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
