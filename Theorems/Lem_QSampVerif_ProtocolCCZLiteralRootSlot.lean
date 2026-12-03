import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding

private theorem evalProgram_eq_of_circuit_eq (ambient gates reports : ℕ) {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) :
    evalProgram ambient gates reports E hE = evalProgram ambient gates reports F hF := by
  subst F
  rfl

/-- The verifier clock at a root, bottom-up node and local operation
reports exactly that address in the original global scheduler. -/
theorem literalNodeSlot {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
    let ordinal := j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal node).val
    let round := ordinal*cczDistillationNodeRounds+k.val
    ∃ h : round < R.horizon, cczDistillationRoundAddress depth round = (j.val,(cczTreeNodeOrdinal node).val,k.val) ∧
      R.nodeAt round h = node ∧ R.localRound round h = k := by
  intro ordinal round
  let width := cczDistillationNodes depth
  let inner := cczTreeNodeOrdinal node
  have hInner : inner.val < width := inner.isLt
  have hN : 0 < width := Nat.zero_lt_of_lt hInner
  have hW : 0 < cczDistillationNodeRounds := by decide
  have hOrdinal : ordinal < R.nodes := by
    calc
      ordinal < j.val*width+width := Nat.add_lt_add_left inner.isLt _
      _ = (j.val+1)*width := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ R.nodes := Nat.mul_le_mul_right _ j.isLt
  have hRound : round < R.horizon := by
    calc
      round < ordinal*cczDistillationNodeRounds+cczDistillationNodeRounds := Nat.add_lt_add_left k.isLt _
      _ = (ordinal+1)*cczDistillationNodeRounds := by
        simpa only [Nat.one_mul] using (Nat.add_mul ordinal 1 cczDistillationNodeRounds).symm
      _ ≤ R.horizon := Nat.mul_le_mul_right _ hOrdinal
  have hRoundSum : round = k.val+cczDistillationNodeRounds*ordinal := by unfold round; ac_rfl
  have hOrdinalSum : ordinal = inner.val+width*j.val := by unfold ordinal width inner; ac_rfl
  have hAddress : cczDistillationRoundAddress depth round = (j.val,inner.val,k.val) := by
    unfold cczDistillationRoundAddress
    change (round/cczDistillationNodeRounds/width,round/cczDistillationNodeRounds%width,round%cczDistillationNodeRounds) = _
    rw [hRoundSum]
    simp only [Nat.add_mul_div_left _ _ hW,Nat.div_eq_of_lt k.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt,Nat.zero_add]
    rw [hOrdinalSum]
    simp only [Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hInner,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hInner,Nat.zero_add]
  refine ⟨hRound,hAddress,?_,?_⟩
  · apply cczTreeNodeOrdinal_injective depth
    apply Fin.ext
    rw [R.nodeAt_ordinal,hAddress]
  · apply Fin.ext
    exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hAddress

/-- Evaluate a literal original CCZ round on the canonical layout at
its absolute root slot. The emitted command and reply update both use
that same realization of the authenticated bank. -/
theorem literalRootSlot {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (hr : r < R.horizon) (raw : Str) (s : NativeCCZKeyState v)
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (hJobs : R.jobs = cczGlobalJobs depth before after) (hRoster : P.roster = R.roster)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    let a := cczDistillationRoundAddress depth r
    let node := R.nodeAt r hr
    let k := R.localRound r hr
    before.length = (cczRootJobIndices R.jobs)[a.1]'(R.address_bounds r hr).1 →
    R.advance split tracks r raw s = P.roundAdvance split tracks node (a.1*cczDistillationNodes depth)
      R.π R.orders hDigits k raw s ∧
    ∀ gates reports, let member := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
      R.command split tracks r gates reports hr s = evalProgram ambient gates reports
        (P.roundEval split tracks node member k) (P.roundEval_wires split tracks node member k).le := by
  intro a node k hPosition
  let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r hr).1⟩
  let root := R.rootAt j
  have hJobs' := hJobs.symm.trans root.jobsEq
  have hPosition' : before.length = root.before.length := hPosition.trans root.prefixLength.symm
  obtain ⟨hBefore,hAfter⟩ := cczGlobalJobs_split_eq hJobs' hPosition'
  subst before after
  have hSameRoster : root.layout.roster = P.roster := root.rosterEq.trans hRoster.symm
  refine ⟨?_,?_⟩
  · unfold NativeCCZRun.advance
    rw [dif_pos hr]
    exact root.layout.roundAdvance_eq_of_roster P hSameRoster split tracks node _ R.π R.orders root.keyDigits hDigits k raw s
  · intro gates reports member
    unfold NativeCCZRun.command
    change evalProgram ambient gates reports (root.layout.roundEval split tracks node member k) _ = _
    have hEval := root.layout.roundEval_eq_of_place P (root.layout.place_eq_of_roster P hSameRoster) split tracks node member k
    exact evalProgram_eq_of_circuit_eq ambient gates reports hEval _ _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
