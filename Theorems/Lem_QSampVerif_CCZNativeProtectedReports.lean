import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer
import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection HNTest

private theorem cczUseReadWord_count (s : Fin 10) : (cczUseReadWord s).length = cczUseMeasuredCount s := by
  fin_cases s <;> rfl

private theorem finRange_get_val (n : ℕ) (r : Fin (List.finRange n).length) :
    ((List.finRange n).get r).val = r.val := by
  simp only [List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]

private theorem cczUseReadWord_role (s : Fin 10) (r : Fin (cczUseReadWord s).length) :
    (cczUseReadWord s).get r = cczUseMeasuredRole s (r.cast (cczUseReadWord_count s)) := by
  fin_cases s
  · change Fin 2 at r
    fin_cases r <;> rfl
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact Fin.ext (finRange_get_val 2 r)
  · exact Fin.ext (finRange_get_val 16 r)
  · exact Fin.ext (finRange_get_val 2 r)
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact Fin.ext (finRange_get_val 16 r)
  · change Fin 1 at r
    fin_cases r
    rfl
  · exact Fin.ext (finRange_get_val 16 r)
  · exact Fin.ext (finRange_get_val 2 r)

/-- The original readout list consists of the command's measured roles in
their literal grouped order. -/
theorem cczUseReadWord_measuredRole (s : Fin 10) (r : Fin (cczUseReadWord s).length) :
    (cczUseReadWord s).get r = cczUseMeasuredRole s (r.cast (cczUseReadWord_count s)) :=
  cczUseReadWord_role s r

namespace CCZTreeNode

private theorem readRole_not_outer {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) (a : Fin 3) :
    resolveUsePacket (member node) (cczUseReadRole split tracks i s r) ≠ .inr (CCZNodeAuxPacket.outer a i) := by
  apply cczUseReadRole_cases split tracks (member node) i
    (fun p => p ≠ .inr (CCZNodeAuxPacket.outer a i))
  · intro _ h
    cases h
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h

/-- An earlier measured row and the operands of any later command occupy
different physical packets throughout the same original invocation. -/
theorem earlierReportPacket_ne_readRole {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (past now : Fin 10) (h : past.val < now.val)
    (a : Fin (cczUseReadWord past).length) (r : Fin (cczUseReadRoleCount now)) :
    node.readRole member split tracks i past ((cczUseReadWord past).get a) ≠ node.readRole member split tracks i now r := by
  let old := resolveUsePacket (member node) (cczUseReadRole split tracks i past ((cczUseReadWord past).get a))
  let next := resolveUsePacket (member node) (cczUseReadRole split tracks i now r)
  have hTime : cczUsePacketReadTime old = some past := by
    unfold old
    rw [cczUseReadWord_role]
    exact cczUseMeasuredRole_time split tracks (member node) i past _
  have hNe : old ≠ next := fun he =>
    cczUseReadRole_preserves_prior split tracks (member node) i past now h r
      ((congrArg cczUsePacketReadTime he).symm.trans hTime)
  let roles (b : Bool) := if b then old else next
  have hRoles : Function.Injective roles := by
    intro b b' hb
    cases b <;> cases b' <;> first | rfl | exact (hNe hb).elim | exact (hNe hb.symm).elim
  have hFresh (b : Bool) (t : Fin 3) : roles b ≠ .inr (CCZNodeAuxPacket.outer t i) := by
    cases b
    · exact node.readRole_not_outer member split tracks i now r t
    · exact node.readRole_not_outer member split tracks i past ((cczUseReadWord past).get a) t
  intro he
  exact Bool.noConfusion (node.resolveUseAddress_injective member i roles hRoles hFresh he : true = false)

end CCZTreeNode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The original packet reports at a physical basis assignment. -/
noncomputable def useActualReports (s : Fin 10) (x : Qubits ambient) : Fin (cczUseReadWord s).length → Report v :=
  let q := P.useReadPlace node member split tracks i s
  fun a => (ambientPacketBasis q x).1 ((cczUseReadWord s).get a)

theorem useActualReports_eval (s : Fin 10) (x : Qubits ambient) (r : Fin (cczUseReadWord s).length) :
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r =
      P.useActualReports node member split tracks i s x r :=
  packetCliffordEval_rawPacket (P.useReadPlace node member split tracks i s) (cczUseReadGateWord s) (cczUseReadWord s) x r

/-- Previously reported raw words can be retained as exact conditioning
factors through every subsequent original gate in the invocation. -/
theorem useEval_preserves_priorFiber (past now : Fin 10) (h : past.val < now.val)
    (r : Fin (cczUseReadWord past).length → Report v) (ψ : QState ambient) :
    let q := P.useReadPlace node member split tracks i now
    let E := packetCliffordEval (cczUseReadGateWord now) (cczUseReadWord now) q
    let A := P.useActualReports node member split tracks i past
    markedHistoryFiber A r (runLayered E.circ ψ) = runLayered E.circ (markedHistoryFiber A r ψ) := by
  intro q E A
  let C : Layered ambient := E.circ
  change markedHistoryFiber A r (@runLayered ambient C ψ) = @runLayered ambient C (markedHistoryFiber A r ψ)
  apply runLayered_historyFiber A r C _ ψ
  intro l hl g hg j hj x b
  have hSup : j ∈ g.support := by cases g <;> simp_all [historyMixingWire,Instr.support]
  have hg' : g ∈ C.flatten := List.mem_flatten.mpr ⟨l,hl,hg⟩
  rw [show C = (packetCliffordEval (cczUseReadGateWord now) (cczUseReadWord now) q).circ from rfl,
    packetCliffordEval_circuit] at hg'
  obtain ⟨L,hL,hGate⟩ := List.mem_flatten.mp hg'
  obtain ⟨op,_,hOp⟩ := List.mem_flatMap.mp hL
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hOp
  rcases List.mem_singleton.mp hGate with rfl
  have he : (Steane.embedInstr (op.operands.trans (placedPacketColumn q k)) op.instruction).support =
      op.instruction.support.map (op.operands.trans (placedPacketColumn q k)) := by
    cases op.instruction <;> simp [Steane.embedInstr,Instr.support]
  rw [he] at hSup
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hSup
  funext a p
  change (ambientPacketBasis (P.useReadPlace node member split tracks i past)
      (Function.update x (q (op.operands t,k)) b)).1 ((cczUseReadWord past).get a) p =
        (ambientPacketBasis (P.useReadPlace node member split tracks i past) x).1 ((cczUseReadWord past).get a) p
  rw [ambientPacketBasis_used,ambientPacketBasis_used,Function.update_of_ne]
  intro hSame
  have hPacket := congrArg Prod.fst (P.place.injective hSame)
  exact node.earlierReportPacket_ne_readRole member split tracks i past now h a (op.operands t) hPacket

/-- The complete projected current command commutes with the protected
projector for an earlier original raw report. -/
theorem useProjectedCommand_preserves_priorFiber (raw : UseBankReports v) (past now : Fin 10) (h : past.val < now.val)
    (ψ : QState ambient) :
    let A := P.useActualReports node member split tracks i past
    markedHistoryFiber A (raw past) (P.useProjectedCommand node member split tracks i raw now ψ) =
      P.useProjectedCommand node member split tracks i raw now (markedHistoryFiber A (raw past) ψ) := by
  intro A
  funext x
  have hRun := congrFun (P.useEval_preserves_priorFiber node member split tracks i past now h (raw past) ψ) x
  let q := P.useReadPlace node member split tracks i now
  let E := packetCliffordEval (cczUseReadGateWord now) (cczUseReadWord now) q
  let here := fun r => nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord now).length*(3*7^v)) x) r
  let C : Layered ambient := E.circ
  change (if A x = raw past then (if ∀ r, here r = raw now r then @runLayered ambient C ψ x else 0) else 0) =
    (if ∀ r, here r = raw now r then @runLayered ambient C (markedHistoryFiber A (raw past) ψ) x else 0)
  change markedHistoryFiber A (raw past) (@runLayered ambient C ψ) x =
    @runLayered ambient C (markedHistoryFiber A (raw past) ψ) x at hRun
  rw [← hRun]
  by_cases hHere : ∀ r, here r = raw now r
  · simp only [if_pos hHere]
    rfl
  · simp only [if_neg hHere]
    split <;> rfl

/-- The actual evaluator gates for a native group, with its report left
in the original physical basis. -/
noncomputable def runUseGroup (s : Fin 10) (ψ : QState ambient) : QState ambient :=
  let q := P.useReadPlace node member split tracks i s
  runLayered (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q).circ ψ

private theorem useProjectedCommand_eq_history (raw : UseBankReports v) (s : Fin 10) (ψ : QState ambient) :
    P.useProjectedCommand node member split tracks i raw s ψ =
      markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s)
        (P.runUseGroup node member split tracks i s ψ) := by
  funext x
  let q := P.useReadPlace node member split tracks i s
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
  have hr (a : Fin (cczUseReadWord s).length) :
      nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) a =
        P.useActualReports node member split tracks i s x a :=
    packetCliffordEval_rawPacket q (cczUseReadGateWord s) (cczUseReadWord s) x a
  change (if ∀ a, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) a = raw s a
    then @runLayered ambient E.circ ψ x else 0) =
      (if P.useActualReports node member split tracks i s x = raw s then @runLayered ambient E.circ ψ x else 0)
  simp only [hr,funext_iff]

theorem useProjectedCommand_history (raw : UseBankReports v) (s : Fin 10) (ψ : QState ambient) :
    P.useProjectedCommand node member split tracks i raw s ψ =
      markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s)
        (P.runUseGroup node member split tracks i s ψ) :=
  P.useProjectedCommand_eq_history node member split tracks i raw s ψ

theorem useProjectedCommand_smul (raw : UseBankReports v) (s : Fin 10) (c : ℂ) (ψ : QState ambient) :
    P.useProjectedCommand node member split tracks i raw s (c • ψ) = c • P.useProjectedCommand node member split tracks i raw s ψ := by
  rw [P.useProjectedCommand_history node member split tracks i raw s (c • ψ),
    P.useProjectedCommand_history node member split tracks i raw s ψ]
  let G := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let C : Layered ambient := G.circ
  let A := P.useActualReports node member split tracks i s
  change markedHistoryFiber A (raw s) (@runLayered ambient C (c • ψ)) =
    c • markedHistoryFiber A (raw s) (@runLayered ambient C ψ)
  rw [← nativeCircuitLinear_apply C (c • ψ),map_smul,nativeCircuitLinear_apply]
  funext x
  unfold markedHistoryFiber
  by_cases h : A x = raw s <;> simp [h]

/-- Project all original raw outcomes of a prefix on the still-present
physical report coordinates. -/
noncomputable def useHistoryPrefix (raw : UseBankReports v) (n : Fin 11) (ψ : QState ambient) : QState ambient :=
  Fin.induction ψ (fun s φ => markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s) φ) n

theorem useProjectedCommand_historyPrefix (raw : UseBankReports v) (s : Fin 10) (n : Fin 11) (h : n.val ≤ s.val)
    (ψ : QState ambient) :
    P.useProjectedCommand node member split tracks i raw s (P.useHistoryPrefix node member split tracks i raw n ψ) =
      P.useHistoryPrefix node member split tracks i raw n (P.useProjectedCommand node member split tracks i raw s ψ) := by
  induction n using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have ht : t.val < s.val := h
    let A := P.useActualReports node member split tracks i t
    let old := P.useHistoryPrefix node member split tracks i raw t.castSucc
    let current := P.useProjectedCommand node member split tracks i raw s
    change current (markedHistoryFiber A (raw t) (old ψ)) = markedHistoryFiber A (raw t) (old (current ψ))
    have hOne : markedHistoryFiber A (raw t) (current (old ψ)) = current (markedHistoryFiber A (raw t) (old ψ)) :=
      P.useProjectedCommand_preserves_priorFiber node member split tracks i raw t s ht (old ψ)
    exact hOne.symm.trans (congrArg (markedHistoryFiber A (raw t)) (ih (Nat.le_of_lt ht)))

private theorem useHistoryPrefix_commute {T : Type*} [DecidableEq T]
    (raw : UseBankReports v) (n : Fin 11) (A : Qubits ambient → T) (a : T) (ψ : QState ambient) :
    P.useHistoryPrefix node member split tracks i raw n (markedHistoryFiber A a ψ) =
      markedHistoryFiber A a (P.useHistoryPrefix node member split tracks i raw n ψ) := by
  induction n using Fin.induction with
  | zero => rfl
  | succ t ih =>
    let B := P.useActualReports node member split tracks i t
    let old := P.useHistoryPrefix node member split tracks i raw t.castSucc
    change markedHistoryFiber B (raw t) (old (markedHistoryFiber A a ψ)) =
      markedHistoryFiber A a (markedHistoryFiber B (raw t) (old ψ))
    rw [show old (markedHistoryFiber A a ψ) = markedHistoryFiber A a (old ψ) from ih]
    funext x
    unfold markedHistoryFiber
    by_cases hA : A x = a <;> by_cases hB : B x = raw t <;> simp only [hA,hB,if_true,if_false]

/-- Carry an exact scalar and its actual raw report projectors through one
more literal injection group. The per-group law need only hold on its own
fixed native report fiber. -/
theorem useProjectedPrefix_factor_next (raw : UseBankReports v) (s : Fin 10)
    (ψ priorState nextState : QState ambient) (previous current : ℂ)
    (hPrefix : P.useProjectedPrefix node member split tracks i raw ψ s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous • priorState))
    (hStep : ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s priorState x = current * nextState x) :
    P.useProjectedPrefix node member split tracks i raw ψ s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ ((previous*current) • nextState) := by
  change P.useProjectedCommand node member split tracks i raw s
    (P.useProjectedPrefix node member split tracks i raw ψ s.castSucc) = _
  rw [hPrefix,P.useProjectedCommand_historyPrefix node member split tracks i raw s s.castSucc le_rfl,
    P.useProjectedCommand_smul node member split tracks i raw s previous priorState,
    P.useProjectedCommand_history node member split tracks i raw s priorState]
  let A := P.useActualReports node member split tracks i s
  have hScale : previous • markedHistoryFiber A (raw s) (P.runUseGroup node member split tracks i s priorState) =
      markedHistoryFiber A (raw s) ((previous*current) • nextState) := by
    funext x
    by_cases hx : A x = raw s
    · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,if_pos hx,hStep x hx,mul_assoc]
    · simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul,if_neg hx,mul_zero]
  rw [hScale]
  change _ = markedHistoryFiber A (raw s) (P.useHistoryPrefix node member split tracks i raw s.castSucc ((previous*current) • nextState))
  exact P.useHistoryPrefix_commute node member split tracks i raw s.castSucc A (raw s) ((previous*current) • nextState)

private theorem runUseGroup_historyPrefix (raw : UseBankReports v) (s : Fin 10) (n : Fin 11) (h : n.val ≤ s.val)
    (ψ : QState ambient) :
    P.useHistoryPrefix node member split tracks i raw n (P.runUseGroup node member split tracks i s ψ) =
      P.runUseGroup node member split tracks i s (P.useHistoryPrefix node member split tracks i raw n ψ) := by
  induction n using Fin.induction with
  | zero => rfl
  | succ t ih =>
    have h' : t.val < s.val := h
    simp only [useHistoryPrefix,Fin.induction_succ]
    change markedHistoryFiber (P.useActualReports node member split tracks i t) (raw t)
      (P.useHistoryPrefix node member split tracks i raw t.castSucc (P.runUseGroup node member split tracks i s ψ)) =
        P.runUseGroup node member split tracks i s (markedHistoryFiber (P.useActualReports node member split tracks i t) (raw t)
          (P.useHistoryPrefix node member split tracks i raw t.castSucc ψ))
    rw [ih (Nat.le_of_lt h')]
    exact P.useEval_preserves_priorFiber node member split tracks i t s h' (raw t) _

/-- The fixed chronological branch equals the complete physical circuit
followed by the joint projection on every original retained raw word. -/
theorem useProjectedPrefix_eq_history (raw : UseBankReports v) (ψ : QState ambient) (n : Fin 11) :
    P.useProjectedPrefix node member split tracks i raw ψ n =
      P.useHistoryPrefix node member split tracks i raw n
        (Fin.induction ψ (fun s φ => P.runUseGroup node member split tracks i s φ) n) := by
  induction n using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih,P.useProjectedCommand_eq_history]
    simp only [useHistoryPrefix,Fin.induction_succ]
    change markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s)
      (P.runUseGroup node member split tracks i s (P.useHistoryPrefix node member split tracks i raw s.castSucc _)) =
        markedHistoryFiber (P.useActualReports node member split tracks i s) (raw s)
          (P.useHistoryPrefix node member split tracks i raw s.castSucc (P.runUseGroup node member split tracks i s _))
    rw [P.runUseGroup_historyPrefix node member split tracks i raw s s.castSucc le_rfl]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
