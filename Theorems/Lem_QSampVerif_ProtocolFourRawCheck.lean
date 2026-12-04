import Theorems.Lem_QSampVerif_ProtocolFourRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode Distillation PauliBinary
open scoped Classical

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private theorem distillationRawReport_take_decode {n : ℕ} (raw : Str) (h : 3*n ≤ raw.length) :
    let r := (distillationRawEquiv n).symm (fun i => raw.getD i.val false)
    distillationRawReport r = raw.take (3*n) := by
  intro r
  unfold distillationRawReport
  rw [← distillationRawEquiv_apply,(distillationRawEquiv n).apply_symm_apply]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left h]
  · intro i hi hj
    have hFull := (show i < 3*n from by simpa only [List.length_ofFn] using hi).trans_le h
    rw [List.getElem_ofFn,List.getElem_take,List.getD_eq_getElem _ _ hFull]

/-- The decoded model word is the original clipped string viewed
as a binary word and shifted by the actual consumed physical pad. -/
theorem distillationRaw_decodeWord {n : ℕ} (raw : Qubits (3*n))
    (q : (Fin (3*n) → ZMod 2) × (Fin (3*n) → ZMod 2)) :
    decodeGadgetReport q ((distillationRawEquiv n).symm raw) = trapBlock ((bitsEquiv (3*n)).symm raw+q.1) := by
  let w := (bitsEquiv (3*n)).symm raw
  have hRaw : (distillationRawEquiv n).symm raw = trapBlock w := by
    apply (distillationRawEquiv n).injective
    rw [Equiv.apply_symm_apply]
    funext i
    rw [distillationRawEquiv_apply]
    let j := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm i
    have h := congrFun ((bitsEquiv (3*n)).apply_symm_apply raw) i
    change raw i = bitsEquiv n (trapBlock w j.1) j.2
    change bitsEquiv (3*n) w i = raw i at h
    rw [← h]
    have hIndex : finProdFinEquiv (j.1,j.2) = i :=
      (congrArg (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)) (Prod.eta j)).trans
        ((finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).apply_symm_apply i)
    exact congrArg (fun a : ZMod 2 => decide (a = 1)) (congrArg w hIndex.symm)
  rw [hRaw]
  rfl

/-- On an arbitrary original prover reply, the Four verifier rejects
short clipped reports and decodes exactly its original measured prefix.
The full prover reply remains in the recorded ciphertext history. -/
theorem check_originalRaw_bit {front V : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hCallbacks : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (x tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (hAt : front.rounds x+1+r.val < tr.length)
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys) :
    let clipped := (tr[front.rounds x+1+r.val]'hAt).2.take (V.msgBound x)
    let n := jobs[job r].resourceRows v
    let raw := (distillationRawEquiv n).symm (fun i => clipped.getD i.val false)
    fourCheck (tup [V.view x tape tr,unary r.val]) = [decide (3*n ≤ clipped.length ∧ R.ValidReport r raw)] := by
  intro clipped n raw
  obtain ⟨command,reply,verdict,_,hVerdict,hReply,_,hCheck⟩ := hCallbacks
  let roster' := roster v depth bits base sourceRounds π jobs tapes keys
  let perm := PreparationTreeKind.reportPerm v π
  let secrets' := secrets tapes
  let secretBit := secret R.rows r
  have hRoster : roster'.length = jobs.length := by
    simp only [roster',roster,preparationSelectedRosterBank,List.length_map,List.length_range]
  have hSecret : secrets'[(job r).val]? = some secretBit := List.getElem?_eq_getElem _
  have hCtx : context (V.view x tape tr) = tup [preparationJobsCode jobs,unary (4^depth),unary (7^v),tup roster',
      wireList (List.ofFn (flatTrapPermutation perm)),tup (secrets'.map fun bit => [bit])] := by
    rw [show flatTrapPermutation perm = π from flatTrapPermutation_reportPerm v π]
    exact hContext
  rw [hCheck V x tape tr r.val hAt,hCtx]
  change reply (tup [_,unary r.val,clipped]) = _
  rw [hReply jobs depth v r.val roster' _ secrets' clipped (job r) r.isLt (congrArg Prod.fst (address r))]
  change (if 3*n ≤ clipped.length then verdict (tup [preparationJobsCode jobs,unary (4^depth),unary r.val,
    tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation perm)),clipped.take (3*n)],
    tup [tup roster',tup (secrets'.map fun bit => [bit])]]) else [false]) =
      [decide (3*n ≤ clipped.length ∧ R.ValidReport r raw)]
  by_cases hWidth : 3*n ≤ clipped.length
  · have hWire : clipped.take (3*n) = List.ofFn (distillationRawBits raw) :=
      (distillationRawReport_take_decode clipped hWidth).symm
    rw [if_pos hWidth,hWire]
    simp only [hWidth,true_and]
    have hRecord := preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys
      R.rows R.fits R.keyCount (job r)
    have hKeys := preparationRosterLeafPlacement_keyWidth v depth bits base ambient sourceRounds π jobs tapes keys
      R.rows R.fits R.keyCount (job r)
    rw [hVerdict jobs roster' secrets' depth v base ambient sourceRounds r.val _ keys (job r) (R.leaves r)
      (nodeIndex r) (R.leaves_length r) perm (distillationRawBits raw) secretBit r.isLt (address r)
      hRoster hRecord hSecret hKeys R.keyWidth]
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact preparationDistillationVerdict_decode jobs[job r] secretBit perm (R.replayKeys r) raw
  · simp [hWidth]

/-- The original clipped Four report passes precisely the native width
test and the specified decoded checks. -/
theorem check_originalRaw {front V : ClassicalVerifier} {context bounds fourSend fourCheck : Str → Str}
    (hCallbacks : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (x tape : Str) (tr : Transcript) (r : Fin (rounds jobs depth))
    (hAt : front.rounds x+1+r.val < tr.length)
    (hContext : context (V.view x tape tr) = contextWord v depth bits base sourceRounds π jobs tapes keys) :
    let clipped := (tr[front.rounds x+1+r.val]'hAt).2.take (V.msgBound x)
    let n := jobs[job r].resourceRows v
    let raw := (distillationRawEquiv n).symm (fun i => clipped.getD i.val false)
    fourCheck (tup [V.view x tape tr,unary r.val]) = [true] ↔ 3*n ≤ clipped.length ∧ R.ValidReport r raw := by
  intro clipped n raw
  rw [R.check_originalRaw_bit hCallbacks x tape tr r hAt hContext]
  simp only [List.cons.injEq,and_true,decide_eq_true_eq]
  rfl

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
