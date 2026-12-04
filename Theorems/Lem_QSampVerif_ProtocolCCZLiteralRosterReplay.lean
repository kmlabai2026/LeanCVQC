import Theorems.Lem_QSampVerif_ProtocolCCZCompactCommands
import Theorems.Lem_QSampVerif_NativeDistillationKeyColumn

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ

private theorem NativeRosterKeyOrigin.heq_of_fields {v : ℕ} {a b : List Str}
    (x : NativeRosterKeyOrigin v a) (y : NativeRosterKeyOrigin v b) (hBank : a = b)
    (hKind : x.kind = y.kind) (hFirst : x.first = y.first) (hHeight : x.height = y.height)
    (hJob : x.job.val = y.job.val) (hRow : x.row.val = y.row.val) : HEq x y := by
  subst b
  have hJ : x.job = y.job := Fin.ext hJob
  have hB : x.bank = y.bank := distillationKeyRecords_injective
    (x.jobRecord.symm.trans ((congrArg (fun j : Fin a.length => a[j]) hJ).trans y.jobRecord))
  cases x
  cases y
  dsimp only at hKind hFirst hHeight hJ hRow hB
  subst_vars
  have hR : _ := Fin.ext hRow
  cases hR
  rfl

private theorem NativeRosterKeyOrigin.heq_of_code {v : ℕ} {a b : List Str}
    (x : NativeRosterKeyOrigin v a) (y : NativeRosterKeyOrigin v b) (hBank : a = b) (hCode : x.code = y.code) :
    HEq x y := by
  have h := HNTest.tup_inj hCode
  change [x.kind.code,unary x.first,unary (4^x.height),unary x.job.val,unary x.row.val] =
    [y.kind.code,unary y.first,unary (4^y.height),unary y.job.val,unary y.row.val] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hKind,hFirst,hHeight,hJob,hRow⟩ := h
  have hKindInj : Function.Injective PreparationTreeKind.code := by
    intro k l
    cases k <;> cases l <;> decide
  have hUnary : Function.Injective unary := by
    intro m n hm
    simpa only [unary,List.length_replicate] using congrArg List.length hm
  exact x.heq_of_fields y hBank (hKindInj hKind) (hUnary hFirst)
    (Nat.pow_right_injective (show 2 ≤ 4 by decide) (hUnary hHeight)) (hUnary hJob) (hUnary hRow)

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- Equal serialized banks give the same original key at each tree
packet address, with only the dependent roster index transported. -/
theorem originalPacketKey_heq (hRoster : P.roster = Q.roster) (p : CCZTreePacket depth)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2) :
    HEq (P.originalPacketKey p hP) (Q.originalPacketKey p hQ) :=
  NativeRosterKeyOrigin.heq_of_code _ _ hRoster ((P.originalPacketKey_code p hP).trans (Q.originalPacketKey_code p hQ).symm)

private theorem chart_heq_of_fields {reads writes : ℕ} {a b : List Str}
    (x : NativeCCZPlacedUse v reads writes ambient a) (y : NativeCCZPlacedUse v reads writes ambient b)
    (hRoster : a = b) (hRead : x.read = y.read) (hWrite : x.write = y.write)
    (hr : ∀ r, HEq (x.readOrigin r) (y.readOrigin r)) (hw : ∀ r, HEq (x.writeOrigin r) (y.writeOrigin r)) : HEq x y := by
  subst b
  have hR : x.readOrigin = y.readOrigin := funext fun r => eq_of_heq (hr r)
  have hW : x.writeOrigin = y.writeOrigin := funext fun r => eq_of_heq (hw r)
  cases x
  cases y
  dsimp only at hRead hWrite hR hW
  subst_vars
  rfl

private theorem typedPacketContext_heq {reads writes : ℕ} (hRoster : P.roster = Q.roster)
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2) :
    HEq (P.typedPacketContext read write hP) (Q.typedPacketContext read write hQ) := by
  have hPlace := P.place_eq_of_roster Q hRoster
  exact chart_heq_of_fields _ _ hRoster (congrArg (CCZTreeNode.placePackets read) hPlace)
    (congrArg (CCZTreeNode.placePackets write) hPlace)
    (fun r => P.originalPacketKey_heq Q hRoster (read r) hP hQ)
    (fun r => P.originalPacketKey_heq Q hRoster (write r) hP hQ)

private theorem chart_eval_congr {reads writes : ℕ} {a b : List Str}
    (x : NativeCCZPlacedUse v reads writes ambient a) (y : NativeCCZPlacedUse v reads writes ambient b)
    (hRoster : a = b) (h : HEq x y)
    (eval : ∀ {roster}, NativeCCZPlacedUse v reads writes ambient roster → Option (NativeCCZKeyState v)) :
    eval x = eval y := by
  subst b
  exact congrArg (@eval a) (eq_of_heq h)

/-- Literal replies replay identically on every physical realization of
the serialized preparation roster for a given root. -/
theorem roundAdvance_eq_of_roster (hRoster : P.roster = Q.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2)
    (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    P.roundAdvance split tracks node first π orders hP k raw s =
    Q.roundAdvance split tracks node first π orders hQ k raw s := by
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold CCZGlobalPreparationLayout.roundAdvance
  cases cczDistillationRoundAt k with
  | outerEncoder =>
    exact chart_eval_congr _ _ hRoster (P.typedPacketContext_heq Q hRoster (cczEncoderPacket node) (cczEncoderPacket node) hP hQ)
      (fun chart => chart.applyPatch s (some (runThreeBlockCnotKeys outerEncoderGates (chart.readKeys s))))
  | use i stage =>
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have hCharts := P.typedPacketContext_heq Q hRoster (node.readRole member split tracks i stage)
      ((finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans (node.updateRole member tracks i stage)) hP hQ
    exact chart_eval_congr _ _ hRoster hCharts
      (fun chart => nativeCCZUseAdvance split tracks π s raw bit order cell stage chart)
  | syndrome =>
    exact chart_eval_congr _ _ hRoster (P.typedPacketContext_heq Q hRoster
      (node.syndromePacket member) (node.decoderInputPacket member) hP hQ)
      (fun chart => chart.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (chart.readKeys s) raw))
  | outerDecoder =>
    exact chart_eval_congr _ _ hRoster (P.typedPacketContext_heq Q hRoster
      (node.decoderInputPacket member) (node.decoderInputPacket member) hP hQ)
      (fun chart => chart.applyPatch s (some (runThreeBlockCnotKeys outerDecoderGates (chart.readKeys s))))
  | decoderH j =>
    exact chart_eval_congr _ _ hRoster (P.typedPacketContext_heq Q hRoster
      (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hP hQ)
      (fun chart => chart.applyPatch s (nativeCCZAuthenticatedHKeys π (chart.readKeys s) 0 1 (chart.readKeys s 2) raw))

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif
