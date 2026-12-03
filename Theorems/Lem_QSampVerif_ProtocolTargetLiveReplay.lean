import Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands
import Theorems.Lem_QSampVerif_FiniteStateReadout

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- A complete logical gate consumes the previous live table. Once a
read check rejects, subsequent instructions keep the rejected state. -/
def targetLiveAdvance (advance : Bool → Str → Str → Option Str) (state : Option Str)
    (instruction : Bool × Str) : Option Str :=
  state.bind (advance instruction.1 instruction.2)

/-- Replay records carry the operation code, its literal feedback payload,
and storage for the next live table. Code zero installs the initial table. -/
def targetLiveReplayRecord (capacity operation : ℕ) (payload : Str) : Str :=
  tup [unary operation,payload,unary capacity]

def targetLiveReplayRecords (capacity : ℕ) (seed : Str) (instructions : List (Bool × Str)) : List Str :=
  targetLiveReplayRecord capacity 0 seed :: instructions.map fun ⟨ccz,payload⟩ =>
    targetLiveReplayRecord capacity (if ccz then 2 else 1) payload

private theorem targetLiveReplayRecord_capacity (cap operation : ℕ) (payload : Str) :
    cap ≤ (targetLiveReplayRecord cap operation payload).length := by
  simp only [targetLiveReplayRecord,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,selfDelim_length,unary,List.length_replicate]
  omega

private theorem liveReplayStep_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      (∀ cap seed old, f (tup [targetLiveReplayRecord cap 0 seed,old]) = encOpt (some seed)) ∧
      (∀ cap (tag : Bool) payload state,
        f (tup [targetLiveReplayRecord cap (if tag then 2 else 1) payload,encOpt state]) =
          encOpt (targetLiveAdvance advance state (tag,payload))) := by
  choose step hPPT hS using hStep
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨tail,hTail,ht⟩ := dropLeadingBit_polytime
  let mark (w : Str) := unary (w.head?.getD false).toNat
  let markOne (st : Option Bool) (b : Bool) := st.or (some b)
  have hMark : PolyTimeComputable mark := by
    have hh (w : Str) (acc : Option Bool) : w.foldl markOne acc = acc.or w.head? := by
      induction w generalizing acc with
      | nil => cases acc <;> rfl
      | cons b w ih => rw [List.foldl_cons,ih]; cases acc <;> rfl
    have hEq : (fun w : Str => unary ((w.foldl markOne none).getD false).toNat) = mark := by
      funext w
      rw [hh]
      rfl
    exact hEq ▸ FiniteStateReadout.polytime markOne (fun v => unary (v.getD false).toNat) none
  let op := field 0 ∘ pair 0
  let payload := field 1 ∘ pair 0
  have hOp : PolyTimeComputable op := (hField 0).comp (hPair 0)
  have hPayload : PolyTimeComputable payload := (hField 1).comp (hPair 0)
  let seed (w : Str) := true :: payload w
  have hSeed : PolyTimeComputable seed := (StringTransducers.prepend_polytime [true]).comp hPayload
  let reject := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hReject : PolyTimeComputable reject := StringTransducers.rewriteBits_polytime ..
  let accept (tag : Bool) (w : Str) := step tag (tup [payload w,tail (pair 1 w)])
  have hAccept (tag : Bool) : PolyTimeComputable (accept tag) :=
    (hPPT tag).comp (hPayload.tup2 (hTail.comp (hPair 1)))
  let guarded (tag : Bool) (w : Str) := lookup (tup [mark (pair 1 w),tup [reject w,accept tag w]])
  have hGuarded (tag : Bool) : PolyTimeComputable (guarded tag) := hLookup.comp
    ((hMark.comp (hPair 1)).tup2 (hReject.tup2 (hAccept tag)))
  let cases := [seed,guarded false,guarded true]
  have hCases : PolyTimeComputable (fun w => tup (cases.map fun f => f w)) := by
    apply tuple_polytime cases
    intro f hf
    simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSeed
    · exact hGuarded false
    · exact hGuarded true
  refine ⟨fun w => lookup (tup [op w,tup (cases.map fun f => f w)]),hLookup.comp (hOp.tup2 hCases),?_,?_⟩
  · intro cap s old
    let r := targetLiveReplayRecord cap 0 s
    let w := tup [r,old]
    have hOp' : op w = unary 0 := (congrArg (field 0) (hP 0 ![r,old])).trans (hF 0 ![unary 0,s,unary cap])
    have hSeed' : seed w = encOpt (some s) := congrArg (fun p => true::p)
      ((congrArg (field 1) (hP 0 ![r,old])).trans (hF 1 ![unary 0,s,unary cap]))
    change lookup (tup [op w,tup [seed w,guarded false w,guarded true w]]) = _
    rw [hOp',hl _ 0 (by simp)]
    exact hSeed'
  · intro cap tag p state
    let k := if tag then 2 else 1
    let r := targetLiveReplayRecord cap k p
    let w := tup [r,encOpt state]
    have hOp' : op w = unary k :=
      (congrArg (field 0) (hP 0 ![r,encOpt state])).trans (hF 0 ![unary k,p,unary cap])
    have hPayload' : payload w = p :=
      (congrArg (field 1) (hP 0 ![r,encOpt state])).trans (hF 1 ![unary k,p,unary cap])
    have hState : pair 1 w = encOpt state := hP 1 ![r,encOpt state]
    have hGuard : guarded tag w = encOpt (targetLiveAdvance advance state (tag,p)) := by
      change lookup (tup [mark (pair 1 w),tup [reject w,accept tag w]]) = _
      rw [hState]
      cases state with
      | none =>
        change lookup (tup [unary 0,tup [reject w,accept tag w]]) = [false]
        rw [hl _ 0 (by simp)]
        simp [reject,StringTransducers.rewriteBits]
      | some s =>
        change lookup (tup [unary 1,tup [reject w,accept tag w]]) = _
        rw [hl _ 1 (by simp)]
        change step tag (tup [payload w,tail (pair 1 w)]) = _
        rw [hState,hPayload',encOpt,ht]
        exact hS tag p s
    change lookup (tup [op w,tup [seed w,guarded false w,guarded true w]]) = _
    rw [hOp']
    cases tag with
    | false =>
      change lookup (tup [unary 1,tup [seed w,guarded false w,guarded true w]]) = _
      rw [hl _ 1 (by simp)]
      exact hGuard
    | true =>
      change lookup (tup [unary 2,tup [seed w,guarded false w,guarded true w]]) = _
      rw [hl _ 2 (by simp)]
      exact hGuard

/-- Replay the actual accepted live packet table through a chronological
sequence of checked H and CCZ gate responses. The supplied width covers
initialization and every successful intermediate live table. -/
theorem targetLiveReplay_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (cap : ℕ) (seed : Str) (instructions : List (Bool × Str)),
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ cap) →
        f (tup (targetLiveReplayRecords cap seed instructions)) =
          encOpt (instructions.foldl (targetLiveAdvance advance) (some seed)) := by
  obtain ⟨step,hStep',hSeed,hChange⟩ := liveReplayStep_polytime hStep
  let run (state record : Str) := step (tup [record,state])
  let appendRecord (cap : ℕ) (i : Bool × Str) := targetLiveReplayRecord cap (if i.1 then 2 else 1) i.2
  have hRest (cap : ℕ) (rest : List (Bool × Str)) (state : Option Str) :
      (rest.map (appendRecord cap)).foldl run (encOpt state) =
        encOpt (rest.foldl (targetLiveAdvance advance) state) := by
    induction rest generalizing state with
    | nil => rfl
    | cons i tail ih =>
      have hOne : run (encOpt state) (appendRecord cap i) = encOpt (targetLiveAdvance advance state i) :=
        hChange cap i.1 i.2 state
      simp only [List.map_cons,List.foldl_cons,hOne,ih]
  have hAll (cap : ℕ) (seed : Str) (rest : List (Bool × Str)) :
      (targetLiveReplayRecords cap seed rest).foldl run [] =
        encOpt (rest.foldl (targetLiveAdvance advance) (some seed)) := by
    change (rest.map (appendRecord cap)).foldl run (step (tup [targetLiveReplayRecord cap 0 seed,[]])) = _
    rw [hSeed]
    exact hRest cap rest (some seed)
  let D := {d : ℕ × Str × List (Bool × Str) //
    ∀ pre : List (Bool × Str), pre <+: d.2.2 →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some d.2.1))).length ≤ d.1}
  let records (d : D) := targetLiveReplayRecords d.val.1 d.val.2.1 d.val.2.2
  have hSpace (d : D) (i : ℕ) (_ : i ≤ (records d).length) :
      (((records d).take i).foldl run []).length ≤
        (Polynomial.X : Polynomial ℕ).eval (tup (records d)).length := by
    rw [Polynomial.eval_X]
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨⟨cap,seed,rest⟩,hCap⟩ := d
      change (((targetLiveReplayRecord cap 0 seed :: rest.map (appendRecord cap)).take (i+1)).foldl run []).length ≤ _
      rw [List.take_succ_cons,← List.map_take]
      change ((targetLiveReplayRecords cap seed (rest.take i)).foldl run []).length ≤ _
      rw [hAll]
      have hInput : cap ≤ (tup (targetLiveReplayRecords cap seed rest)).length := by
        have hCap' := targetLiveReplayRecord_capacity cap 0 seed
        change cap ≤ (selfDelim (targetLiveReplayRecord cap 0 seed) ++ tup (rest.map (appendRecord cap))).length
        rw [List.length_append,selfDelim_length]
        omega
      exact (hCap (rest.take i) ⟨rest.drop i,List.take_append_drop i rest⟩).trans hInput
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.boundedFoldl_polytime hStep' records
    (Polynomial.X : Polynomial ℕ) hSpace
  refine ⟨f,hf,?_⟩
  intro cap seed instructions hCap
  exact (h ⟨(cap,seed,instructions),hCap⟩).trans (hAll cap seed instructions)

end QSampVerif
