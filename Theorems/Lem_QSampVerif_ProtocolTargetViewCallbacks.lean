import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands
import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState
import Theorems.Lem_QSampVerif_VerifierClippedReply

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1850000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Interpret an authenticated verifier response as a string option. The
first bit is the decision; the remaining bits are the actual payload. -/
def targetVerifierOption (w : Str) : Option Str :=
  if w.head?.getD false then some (w.drop 1) else none

@[simp] theorem targetVerifierOption_encOpt (s : Option Str) : targetVerifierOption (encOpt s) = s := by
  cases s <;> rfl

/-- Normalize an arbitrary byte-output callback to the canonical option
encoding used by the verifier interface. -/
theorem targetVerifierOption_polytime : PolyTimeComputable (fun w : Str => encOpt (targetVerifierOption w)) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let read (w : Str) := unary (w.head?.getD false).toNat
  let keep (s : Option Bool) (b : Bool) := s.or (some b)
  have hRead : PolyTimeComputable read := by
    have hFold (w : Str) (s : Option Bool) : w.foldl keep s = s.or w.head? := by
      induction w generalizing s with
      | nil => cases s <;> rfl
      | cons b ws ih => rw [List.foldl_cons,ih]; cases s <;> rfl
    have e : (fun w : Str => unary ((w.foldl keep none).getD false).toNat) = read := by
      funext w
      rw [hFold]
      rfl
    exact e ▸ FiniteStateReadout.polytime keep (fun s => unary (s.getD false).toNat) none
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  have he : (fun w => lookup (tup [read w,tup [reject w,identity w]])) = fun w => encOpt (targetVerifierOption w) := by
    funext w
    have hR : reject w = [false] := by simp [reject,StringTransducers.rewriteBits]
    have hI : identity w = w := by simp [identity,StringTransducers.rewriteBits,List.flatMap_singleton']
    change lookup (tup [read w,tup [reject w,identity w]]) = _
    rw [hR,hI]
    cases w with
    | nil =>
      change lookup (tup [unary 0,tup [[false],[]]]) = [false]
      rw [hl _ 0 (by simp)]
      rfl
    | cons b tail =>
      cases b with
      | false =>
        change lookup (tup [unary 0,tup [[false],false::tail]]) = [false]
        rw [hl _ 0 (by simp)]
        rfl
      | true =>
        change lookup (tup [unary 1,tup [[false],true::tail]]) = true::tail
        rw [hl _ 1 (by simp)]
        rfl
  exact he ▸ hLookup.comp (hRead.tup2 (hReject.tup2 hIdentity))

/-- Select and dispatch the literal target command from the original
clipped view. The supplied clock is the actual accepted prefix's round
count. Reading a rejected live state emits no further command. -/
theorem targetNextFromView_polytime {start : Str → ℕ}
    (hStart : PolyTimeComputable (fun x => unary (start x))) {live : Str → Option Str}
    (hLive : PolyTimeComputable (fun view => encOpt (live view))) {hadamard ccz z : Str → Str}
    (hH : PolyTimeComputable hadamard) (hC : PolyTimeComputable ccz) (hZ : PolyTimeComputable z) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : Fin (targetReadRounds lam C).length),
        i.val = tr.length-start (commonInput lam C) →
        f (V.view (commonInput lam C) tape tr) =
          ((live (V.view (commonInput lam C) tape tr)).map fun state =>
            TargetReadRound.dispatch hadamard ccz z (targetReadRounds lam C)[i]
              (tup [V.view (commonInput lam C) tape tr,state])).getD [] := by
  obtain ⟨round,hRound,hr⟩ := targetReadRoundAt_polytime
  obtain ⟨dispatch,hDispatch,hd⟩ := TargetReadRound.dispatch_polytime hH hC hZ
  obtain ⟨length,hLength,hl⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let index (w : Str) := subtract (tup [length w,unary (start (common w))])
  have hIndex : PolyTimeComputable index := hSubtract.comp (hLength.tup2 (hStart.comp hCommon))
  let selected (w : Str) := round (tup [common (pair 0 w),index (pair 0 w)])
  have hSelected : PolyTimeComputable selected := hRound.comp (((hCommon.comp (hPair 0))).tup2 (hIndex.comp (hPair 0)))
  let step (w : Str) := true :: dispatch (tup [selected w,w])
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  have hStep : PolyTimeComputable step := (StringTransducers.prepend_polytime [true]).comp
    (hDispatch.comp (hSelected.tup2 hIdentity))
  obtain ⟨run,hRun,he⟩ := nativeVerifierStateBind_polytime hStep
  refine ⟨fun w => tail (run (tup [w,encOpt (live w)])),hTail.comp (hRun.comp (hIdentity.tup2 hLive)),?_⟩
  intro V lam C tape tr i hIndexAt
  let x := commonInput lam C
  let view := V.view x tape tr
  let clipped := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have hX : common view = x := hc ![x,tape,clipped]
  have hI : index view = unary i.val := by
    change subtract (tup [length view,unary (start (common view))]) = _
    rw [hX,show length view = unary tr.length from hl V x tape tr,hIndexAt]
    exact hs ![tr.length,start x]
  change tail (run (tup [view,encOpt (live view)])) = _
  rw [he]
  cases live view with
  | none => exact ht false []
  | some state =>
    let w := tup [view,state]
    have hHead : pair 0 w = view := hP 0 ![view,state]
    have hChosen : selected w = (targetReadRounds lam C)[i].code := by
      change round (tup [common (pair 0 w),index (pair 0 w)]) = _
      rw [hHead,hX,hI]
      exact hr lam C i
    change tail (true :: dispatch (tup [selected w,w])) = _
    rw [ht,hChosen,hd]
    rfl

/-- Bind terminal output to the same authenticated live state used by
the commands, including rejection before terminal decoding. -/
theorem targetFinishFromView_polytime {live : Str → Option Str} {output : Str → Str → Option Str}
    (hLive : PolyTimeComputable (fun view => encOpt (live view)))
    (hOutput : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ view state,
      f (tup [view,state]) = encOpt (output view state)) :
    PolyTimeComputable (fun view => encOpt ((live view).bind (output view))) := by
  obtain ⟨out,hOut,ho⟩ := hOutput
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hOut
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  have he : (fun w => bind (tup [w,encOpt (live w)])) = fun w => encOpt ((live w).bind (output w)) := by
    funext w
    rw [hb]
    cases live w with
    | none => rfl
    | some s => exact ho w s
  exact he ▸ hBind.comp (hIdentity.tup2 hLive)

end QSampVerif
