import Theorems.Lem_QSampVerif_ProtocolCCZGlobalReply
import Theorems.Lem_QSampVerif_ProtocolCCZTypedStateValidity
import Theorems.Lem_QSampVerif_ProtocolCCZClockRuntime

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode HonestSourceEval UnaryTupleArithmetic

theorem CCZGlobalPreparationLayout.roundAdvance_valid {v depth ambient nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v))
    (orders : List Bool) (hDigits : ∀ k ∈ P.keys,k.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str)
    {s q : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (hq : q ∈ P.roundAdvance split tracks node first π orders hDigits k raw s) : q.Valid ambient nodes := by
  unfold CCZGlobalPreparationLayout.roundAdvance at hq
  split at hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact nativeCCZUseAdvance_valid split tracks _ _ π h raw _ _ _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq
  · exact NativeCCZPlacedUse.applyPatch_valid _ h _ hq

/-- All original preparation records needed by the CCZ suffix. At each
root ordinal, its typed node bank occupies the original gate block of
this common roster and uses its original terminal Pauli records. -/
structure NativeCCZRun (v depth ambient : ℕ) where
  jobs : List PreparationTreeKind
  roster : List Str
  π : Equiv.Perm (Positions v)
  orders : List Bool
  orderLength : orders.length = roster.length
  rootLayout : ∀ j : Fin (cczRootJobIndices jobs).length,
    ∃ (before after : List PreparationTreeKind) (P : CCZGlobalPreparationLayout v depth ambient before after),
      jobs = cczGlobalJobs depth before after ∧ before.length = (cczRootJobIndices jobs)[j] ∧ P.roster = roster ∧
        ∀ d ∈ P.keys,d.length ≤ 2

namespace NativeCCZRun

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

def nodes : ℕ := (cczRootJobIndices R.jobs).length*cczDistillationNodes depth

def horizon : ℕ := R.nodes*cczDistillationNodeRounds

def context : Str := cczClockReplayContext depth v R.jobs R.roster (wireList (List.ofFn (flatTrapPermutation R.π)))
  (tup (R.orders.map fun b => [b]))

structure Root (j : Fin (cczRootJobIndices R.jobs).length) where
  before : List PreparationTreeKind
  after : List PreparationTreeKind
  layout : CCZGlobalPreparationLayout v depth ambient before after
  jobsEq : R.jobs = cczGlobalJobs depth before after
  prefixLength : before.length = (cczRootJobIndices R.jobs)[j]
  rosterEq : layout.roster = R.roster
  keyDigits : ∀ d ∈ layout.keys,d.length ≤ 2

noncomputable def rootAt (j : Fin (cczRootJobIndices R.jobs).length) : R.Root j :=
  Classical.choice (by
    obtain ⟨before,after,P,hJobs,hLength,hRoster,hDigits⟩ := R.rootLayout j
    exact ⟨⟨before,after,P,hJobs,hLength,hRoster,hDigits⟩⟩)

theorem address_bounds (round : ℕ) (h : round < R.horizon) :
    let a := cczDistillationRoundAddress depth round
    a.1 < (cczRootJobIndices R.jobs).length ∧ a.2.1 < cczDistillationNodes depth ∧ a.2.2 < cczDistillationNodeRounds := by
  let n := cczDistillationNodes depth
  have hn : 0 < n := by
    by_contra hh
    have hz : n = 0 := by omega
    simp [horizon,nodes,show cczDistillationNodes depth = 0 from hz] at h
  have hr : 0 < cczDistillationNodeRounds := by decide
  have hNode : round/cczDistillationNodeRounds < (cczRootJobIndices R.jobs).length*n := (Nat.div_lt_iff_lt_mul hr).2 h
  change (round/cczDistillationNodeRounds)/n < (cczRootJobIndices R.jobs).length ∧
    (round/cczDistillationNodeRounds)%n < n ∧ round%cczDistillationNodeRounds < cczDistillationNodeRounds
  exact ⟨(Nat.div_lt_iff_lt_mul hn).2 hNode,Nat.mod_lt _ hn,Nat.mod_lt _ hr⟩

noncomputable def nodeAt (round : ℕ) (h : round < R.horizon) : CCZTreeNode depth :=
  (cczTreeNodeOrder depth)[(cczDistillationRoundAddress depth round).2.1]'(by
    rw [cczTreeNodeOrder_length]
    exact (R.address_bounds round h).2.1)

theorem nodeAt_ordinal (round : ℕ) (h : round < R.horizon) :
    (cczTreeNodeOrdinal (R.nodeAt round h)).val = (cczDistillationRoundAddress depth round).2.1 := by
  unfold nodeAt cczTreeNodeOrdinal
  exact (cczTreeNodeOrder_nodup depth).idxOf_getElem _ _

def localRound (round : ℕ) (h : round < R.horizon) : Fin cczDistillationNodeRounds :=
  ⟨(cczDistillationRoundAddress depth round).2.2,(R.address_bounds round h).2.2⟩

theorem rootCapacity (round : ℕ) (h : round < R.horizon) (s : NativeCCZKeyState v) (hValid : s.Valid ambient R.nodes) :
    42*((cczDistillationRoundAddress depth round).1+1)*cczDistillationNodes depth ≤ s.controls.length := by
  have hRoot := (R.address_bounds round h).1
  rw [hValid.2.1,NativeCCZRun.nodes,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 42 (Nat.mul_le_mul_right _ hRoot)

noncomputable def advance (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) : Option (NativeCCZKeyState v) :=
  if h : r < R.horizon then
    let a := cczDistillationRoundAddress depth r
    let root := R.rootAt ⟨a.1,(R.address_bounds r h).1⟩
    root.layout.roundAdvance split tracks (R.nodeAt r h) (a.1*cczDistillationNodes depth)
      R.π R.orders root.keyDigits (R.localRound r h) raw s
  else none

theorem advance_valid (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (raw : Str) {s q : NativeCCZKeyState v} (h : s.Valid ambient R.nodes)
    (hq : q ∈ R.advance split tracks r raw s) : q.Valid ambient R.nodes := by
  unfold advance at hq
  split at hq
  · exact CCZGlobalPreparationLayout.roundAdvance_valid _ split tracks _ _ _ _ _ _ _ h hq
  · cases hq

theorem rootJob_matches {j : Fin (cczRootJobIndices R.jobs).length} (p : R.Root j)
    (hj : j.val < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length) :
    (cczRootJobIndices (cczGlobalJobs depth p.before p.after))[j.val]'hj = p.before.length := by
  have h := p.prefixLength.symm
  have hAt : (cczRootJobIndices R.jobs)[j.val]? = some p.before.length := by
    rw [List.getElem?_eq_getElem j.isLt]
    exact congrArg some h
  have hJobs := congrArg (fun jobs : List PreparationTreeKind => (cczRootJobIndices jobs)[j.val]?) p.jobsEq
  have hActual := hJobs.symm.trans hAt
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at hActual
  exact hActual

end NativeCCZRun

/-- On every original CCZ suffix round the compiled feedback check updates
the exact typed key state represented by its current transcript bytes. -/
theorem nativeCCZRunReplyOnRecord_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (r : ℕ) (raw : Str) (s : NativeCCZKeyState v),
        r < R.horizon → s.Valid ambient R.nodes →
        f (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) =
          encOpt ((R.advance split tracks r raw s).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨reply,hReply,hr⟩ := nativeCCZGlobalClockReply_polytime split tracks
  obtain ⟨f,hf,hf'⟩ := nativeCCZClockReplyOnRecord_polytime hReply
  refine ⟨f,hf,?_⟩
  intro v depth ambient R r raw s hRound hValid
  let a := cczDistillationRoundAddress depth r
  let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r hRound).1⟩
  let p := R.rootAt j
  let P := p.layout
  let node := R.nodeAt r hRound
  let k := R.localRound r hRound
  have hj : a.1 < (cczRootJobIndices (cczGlobalJobs depth p.before p.after)).length := by
    rw [← p.jobsEq]
    exact j.isLt
  have hOrders : R.orders.length = P.roster.length := by rw [show P.roster = R.roster from p.rosterEq,R.orderLength]
  have hExact := hr P node R.π R.orders p.keyDigits r raw s hj k (R.rootJob_matches p hj)
    (R.nodeAt_ordinal r hRound).symm rfl hValid.1 (R.rootCapacity r hRound s hValid) hValid.2.2 hOrders
  have hCompile := hf' depth R.jobs R.roster R.π R.orders r raw s.verifierState
  change f (tup [verifierReplayRecord R.context r raw,s.verifierState.code]) = _ at hCompile
  rw [hCompile,p.jobsEq,← p.rosterEq,hExact]
  unfold NativeCCZRun.advance
  rw [dif_pos hRound]

end QSampVerif.TriorthogonalCCZ
