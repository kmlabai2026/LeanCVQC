import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixPadSlots

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeProgramEncoding NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ}

/-- The two continuations use the same original public resource placement and the same order bits read by Section 10.
The original key records may vary on spent packets independently of this geometry. -/
structure SuffixGeometryEq (R T : NativeCCZRun v depth ambient) : Prop where
  jobs : R.jobs = T.jobs
  perm : R.π = T.π
  orders : ∀ (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3),
    R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false =
      T.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
  place : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place

/-- Two admitted original boundaries can use different already consumed
order coins. Only orders read by remaining node rounds are compared. -/
structure SuffixGeometryOn (R T : NativeCCZRun v depth ambient) (start : ℕ) : Prop where
  jobs : R.jobs = T.jobs
  perm : R.π = T.π
  orders : ∀ k (hk : k < R.horizon), start ≤ k → ∀ (i : Fin 14) (g : Fin 3),
    let j := R.roundRoot k hk
    let n := R.nodeAt k hk
    R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false =
      T.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
  place : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place

namespace SuffixGeometryEq

/-- Agreement of the full order table is sufficient for agreement on the original node control cells. -/
theorem of_fullOrder {R T : NativeCCZRun v depth ambient} (hJobs : R.jobs = T.jobs) (hPerm : R.π = T.π)
    (hOrder : R.orders = T.orders)
    (hPlace : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
      (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place) : R.SuffixGeometryEq T :=
  ⟨hJobs,hPerm,fun _ _ _ _ => congrArg (fun l : List Bool => l.getD _ false) hOrder,hPlace⟩

theorem on {R T : NativeCCZRun v depth ambient} (h : R.SuffixGeometryEq T) (start : ℕ) :
    R.SuffixGeometryOn T start :=
  ⟨h.jobs,h.perm,fun k hk _ i g => h.orders (R.roundRoot k hk) (R.nodeAt k hk) i g,h.place⟩

end SuffixGeometryEq

namespace SuffixGeometryOn

variable {R T : NativeCCZRun v depth ambient} {start : ℕ} (h : R.SuffixGeometryOn T start)

include h in
theorem mono {later : ℕ} (hle : start ≤ later) : R.SuffixGeometryOn T later :=
  ⟨h.jobs,h.perm,fun k hk hf => h.orders k hk (hle.trans hf),h.place⟩

include h in
theorem horizon : R.horizon = T.horizon := by
  unfold NativeCCZRun.horizon nodes
  rw [h.jobs]

include h in
private theorem sameRootBefore (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length) :
    (R.rootAt ⟨i,hi⟩).before.length = (T.rootAt ⟨i,hj⟩).before.length := by
  rw [(R.rootAt ⟨i,hi⟩).prefixLength,(T.rootAt ⟨i,hj⟩).prefixLength]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) h.jobs).trans (List.getElem?_eq_getElem hj)))

private theorem roundAgreement {before after before' after' : List PreparationTreeKind}
    {slots : Set ℕ} {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after') (hPos : before.length = before'.length)
    (hPlace : P.place = Q.place) (hP : ∀ d ∈ P.keys,d.length ≤ 2) (hQ : ∀ d ∈ Q.keys,d.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool) (k : Fin cczDistillationNodeRounds)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots fallbackL fallbackR s t) :
    let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
    (∀ a ∈ node.honestNodePackets member, P.packetPadSlot a ∈ slots) →
    (∀ a ∈ node.honestNodePackets member, P.originalPacketPad a hP = fallbackL (P.packetPadSlot a)) →
    (∀ a ∈ node.honestNodePackets member, Q.originalPacketPad a hQ = fallbackR (P.packetPadSlot a)) →
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (P.roundAdvance split tracks node first π orders hP k raw s) (Q.roundAdvance split tracks node first π orders hQ k raw t) := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
  exact P.roundAdvance_effectiveAgreement Q hPlace hP hQ split tracks node first π orders k raw s t hp

include h in
/-- Both actual continuations make the same acceptance decision, and every surviving
original operation preserves the live and future effective pad agreement. -/
theorem advance_on_scope {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hSlots : R.coversRoundPadSlots slots k s) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) := by
  by_cases hr : k < R.horizon
  · have ht : k < T.horizon := h.horizon ▸ hr
    let a := cczDistillationRoundAddress depth k
    let i := R.roundRoot k hr
    let j := T.roundRoot k ht
    let P := R.rootAt i
    let Q := T.rootAt j
    let node := R.nodeAt k hr
    let first := i.val*cczDistillationNodes depth
    have hPlace : P.layout.place = Q.layout.place := h.place a.1 i.isLt j.isLt
    have hAddress (p : CCZTreePacket depth) : P.layout.packetPadSlot p = Q.layout.packetPadSlot p :=
      congrArg (fun e : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (e (p,⟨0,by positivity⟩)).val) hPlace
    unfold NativeCCZRun.advance
    rw [dif_pos hr,dif_pos ht]
    change Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (P.layout.roundAdvance split tracks node first R.π R.orders P.keyDigits (R.localRound k hr) raw s)
      (Q.layout.roundAdvance split tracks node first T.π T.orders Q.keyDigits (R.localRound k hr) raw t)
    have hBefore : P.before.length = Q.before.length := h.sameRootBefore a.1 i.isLt j.isLt
    have hOrder (c : Fin 14) (g : Fin 3) :
        T.orders.getD (cczUseControlJob (firstNodeJob Q.before node) c g) false =
          R.orders.getD (cczUseControlJob (firstNodeJob Q.before node) c g) false := by
      have he := (h.orders k hr hk c g).symm
      unfold firstNodeJob at he ⊢
      exact (congrArg (fun q => T.orders.getD (cczUseControlJob (cczNodeRosterBase (q+cczEvaluationJobs.length)
        (cczTreeNodeOrdinal node).val) c g) false) hBefore.symm).trans
        (he.trans (congrArg (fun q => R.orders.getD (cczUseControlJob (cczNodeRosterBase (q+cczEvaluationJobs.length)
          (cczTreeNodeOrdinal node).val) c g) false) hBefore))
    rw [Q.layout.roundAdvance_eq_of_controlOrders split tracks node first T.π T.orders R.orders Q.keyDigits
      (R.localRound k hr) raw t hOrder,← h.perm]
    exact roundAgreement P.layout Q.layout (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq))
      hBefore hPlace P.keyDigits Q.keyDigits split tracks node first R.π R.orders
      (R.localRound k hr) raw s t hp
      (fun p hIn => hSlots hr p hIn)
      (fun p _ => (R.ledgerFallback_packet i p).symm)
      (fun p _ => ((T.ledgerFallback_packet j p).symm).trans
        (congrArg T.ledgerFallback (hAddress p).symm))
  · have ht : ¬k < T.horizon := h.horizon ▸ hr
    simp only [NativeCCZRun.advance,dif_neg hr,dif_neg ht]
    exact Option.Rel.none

include h in
/-- The remaining original round slots support a common continuation. -/
theorem advance {slots : Set ℕ} (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  h.advance_on_scope split tracks k hk raw s t hp (R.suffixPadSlots_coversRound slots start k hk hSlots s)

include h in
/-- The actual command for each continuing round is independent of the fallback pads and
spent quantum storage once the public placement and original selected control cells agree. -/
theorem command {slots : Set ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (clock gates reports : ℕ) (hr : clock < R.horizon) (ht : clock < T.horizon)
    (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    R.command split tracks clock gates reports hr s = T.command split tracks clock gates reports ht t := by
  let addr := cczDistillationRoundAddress depth clock
  let i := R.roundRoot clock hr
  let j := T.roundRoot clock ht
  let P := R.rootAt i
  let Q := T.rootAt j
  let first := addr.1*cczDistillationNodes depth
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let node := R.nodeAt clock hr
  let k := R.localRound clock hr
  let E := P.layout.roundEval split tracks node member k
  let F := Q.layout.roundEval split tracks node (cczStateMembers first t.verifierState) k
  have compare {before after before' after' : List PreparationTreeKind}
      (L : CCZGlobalPreparationLayout v depth ambient before after) (M : CCZGlobalPreparationLayout v depth ambient before' after')
      (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after')
      (hPos : before.length = before'.length) (hPlace : L.place = M.place) :
      L.roundEval split tracks node member k = M.roundEval split tracks node member k := by
    obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
    exact L.roundEval_eq_of_place M hPlace split tracks node member k
  have hE : E = Q.layout.roundEval split tracks node member k := compare P.layout Q.layout
    (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq)) (h.sameRootBefore addr.1 i.isLt j.isLt) (h.place addr.1 i.isLt j.isLt)
  have hF : E = F := hE.trans (congrArg (fun m => Q.layout.roundEval split tracks node m k) (hp.members depth first))
  have hEncode {G H : EvalCircuit} (he : G = H) (ha : G.N ≤ ambient) (hb : H.N ≤ ambient) :
      evalProgram ambient gates reports G ha = evalProgram ambient gates reports H hb := by cases he; rfl
  exact hEncode hF _ _

end SuffixGeometryOn

namespace SuffixGeometryEq

variable {R T : NativeCCZRun v depth ambient} (h : R.SuffixGeometryEq T)

include h in
theorem horizon : R.horizon = T.horizon := (h.on 0).horizon

include h in
theorem advance_on_scope {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (hSlots : R.coversRoundPadSlots slots k s) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  (h.on 0).advance_on_scope split tracks k (Nat.zero_le k) raw s t hp hSlots

include h in
theorem advance {slots : Set ℕ} (start : ℕ) (hSlots : R.suffixPadSlots start ⊆ slots)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : start ≤ k)
    (raw : Str) (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    Option.Rel (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback)
      (R.advance split tracks k raw s) (T.advance split tracks k raw t) :=
  (h.on start).advance hSlots split tracks k hk raw s t hp

include h in
theorem command {slots : Set ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (clock gates reports : ℕ) (hr : clock < R.horizon) (ht : clock < T.horizon)
    (s t : NativeCCZKeyState v) (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t) :
    R.command split tracks clock gates reports hr s = T.command split tracks clock gates reports ht t :=
  (h.on 0).command split tracks clock gates reports hr ht s t hp

end SuffixGeometryEq
end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun
