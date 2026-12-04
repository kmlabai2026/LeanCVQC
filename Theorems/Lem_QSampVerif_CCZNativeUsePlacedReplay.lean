import Theorems.Lem_QSampVerif_CCZNativeUseRelativeGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestReplay
import Theorems.Lem_QSampVerif_ProtocolCCZRun

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 4600000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection NativeCCZKeyState
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

def relativeSlot {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (p : Fin 6 ⊕ TargetCCZAuxPacket) : ℕ :=
  (G.place (p,⟨0,by positivity⟩)).val

private theorem relativeSlot_injective {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) : Function.Injective (relativeSlot G) := by
  intro a b h
  exact congrArg Prod.fst (G.place.injective (Fin.ext h))

private def relativeFallback {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster) :
    ℕ → Pad (Positions v) :=
  fun j => if h : ∃ p, relativeSlot G p = j then nativeCCZFallbackPad (Sum.elim origin R.keyOrigin h.choose)
    else nativeCCZFallbackPad (origin 0)

private theorem relativeFallback_at {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (p : Fin 6 ⊕ TargetCCZAuxPacket) :
    relativeFallback G origin (relativeSlot G p) = nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) := by
  have hp : ∃ w, relativeSlot G w = relativeSlot G p := ⟨p,rfl⟩
  rw [relativeFallback,dif_pos hp,relativeSlot_injective G hp.choose_spec]

private theorem resolveUseAddress_of_inputs (node : CCZTreeNode depth) (actual fixed : CCZPublicMembers depth)
    (i : Fin 14) (hInputs : ∀ r, node.useInputPacket actual i r = node.useInputPacket fixed i r)
    (p : CCZResolvedUsePacket) :
    node.resolveUseAddress actual i p = node.resolveUseAddress fixed i p := by
  rcases p with r | a
  · exact hInputs r
  · rfl

private theorem typedUseContext_readRole (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10)
    (r : Fin (cczUseReadRoleCount s)) :
    node.readRole member split tracks i s r =
      node.resolveUseAddress member i (nodeUseRelativeRole i (targetCCZReadAddress split tracks (member node i) s r)) := by
  rw [nodeUseRelativeRole_read]
  exact congrArg (node.resolveUseAddress member i)
    (cczUseReadRole_agrees split tracks (member node) (fun _ => member node i) i s (fun _ _ => rfl) r)

private theorem typedUseContext_writeRole (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10)
    (r : Fin (cczUseWriteRoleCount s)) :
    node.updateRole member tracks i s (Fin.cast (cczUseWriteRoleCount_eq tracks i s).symm r) =
      node.resolveUseAddress member i (nodeUseRelativeRole i
        (targetCCZWriteAddress tracks (member node i) s (Fin.cast (cczUseWriteRoleCount_eq tracks 0 s).symm r))) := by
  rw [nodeUseRelativeRole_write]
  exact congrArg (node.resolveUseAddress member i)
    (cczUseUpdateRole_agrees tracks (member node) (fun _ => member node i) i s (fun _ _ => rfl) _)

/-- In an original Section 10 node the ten private transitions use the
same read and patch rows as the relative one-invocation verifier. -/
theorem relativeUsePlacement {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed actual : CCZPublicMembers depth) (i : Fin 14)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hInputs : ∀ r, node.useInputPacket actual i r = node.useInputPacket fixed i r)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    let a := P.typedUseContext split tracks node actual i s hDigits
    let b := targetCCZPlacedUse G origin split tracks (actual node i) s
    a.read = b.read ∧ a.write = b.write := by
  intro a b
  constructor
  · apply Function.Embedding.ext
    rintro ⟨r,j⟩
    change P.place (node.readRole actual split tracks i s r,j) = G.place (targetCCZReadAddress split tracks (actual node i) s r,j)
    rw [hG,P.relativeUseGeometryPlace_apply,typedUseContext_readRole,resolveUseAddress_of_inputs node actual fixed i hInputs]
  · apply Function.Embedding.ext
    rintro ⟨r,j⟩
    let w := targetCCZWriteAddress tracks (actual node i) s (Fin.cast (cczUseWriteRoleCount_eq tracks 0 s).symm r)
    change P.place (node.updateRole actual tracks i s (Fin.cast (cczUseWriteRoleCount_eq tracks i s).symm r),j) = G.place (w,j)
    rw [hG,P.relativeUseGeometryPlace_apply,typedUseContext_writeRole,resolveUseAddress_of_inputs node actual fixed i hInputs]

/-- The charts for the original and relative verifier agree on effective
pads in every native bank slot. This admits unwritten original slots. -/
def RelativeNativeUsePads {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (s t : NativeCCZKeyState v) : Prop :=
  padAgreeOn (Set.range (relativeSlot G)) (relativeFallback G origin) s t

theorem relativeNativeUsePads_iff {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hOriginal : ∀ p : Fin 6 ⊕ TargetCCZAuxPacket, nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
      P.originalPacketPad (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) hDigits)
    (s t : NativeCCZKeyState v) :
    RelativeNativeUsePads G origin s t ↔ ∀ p : Fin 6 ⊕ TargetCCZAuxPacket,
      P.liveTreePad hDigits s (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) =
        targetCCZBankKey G origin t p := by
  have hAt (p : Fin 6 ⊕ TargetCCZAuxPacket) :
      P.liveTreePad hDigits s (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) =
      (s.pads[relativeSlot G p]?.getD none).getD (relativeFallback G origin (relativeSlot G p)) := by
    rw [relativeFallback_at,hOriginal,relativeSlot,hG,P.relativeUseGeometryPlace_apply]
    rfl
  have hRel (p : Fin 6 ⊕ TargetCCZAuxPacket) :
      targetCCZBankKey G origin t p =
      (t.pads[relativeSlot G p]?.getD none).getD (relativeFallback G origin (relativeSlot G p)) := by
    rw [relativeFallback_at]
    rfl
  constructor
  · intro h p
    rw [hAt,hRel]
    exact h _ ⟨p,rfl⟩
  · rintro h _ ⟨p,rfl⟩
    rw [← hAt,← hRel]
    exact h p

/-- A single passing step of the shared ten-cut verifier is also a
passing step of the original node controller. Only the active control
cell and pads in the original invocation bank may change. -/
theorem roundAdvance_use_of_relative {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hOriginal : ∀ p : Fin 6 ⊕ TargetCCZAuxPacket, nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
      P.originalPacketPad (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) hDigits)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (stage : Fin 10) (raw : Str) (s t after : NativeCCZKeyState v)
    (hAgree : RelativeNativeUsePads G origin s t) (hSize : s.pads.length = ambient) (hSize' : t.pads.length = ambient)
    (hInputs : ∀ r, node.useInputPacket (cczStateMembers first s.verifierState) i r = node.useInputPacket fixed i r)
    (hCells : ∀ g : Fin 3, s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      t.controls[g.val]?)
    (hCapacity : ∀ g : Fin 3, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g < s.controls.length)
    (hCapacity' : 3 ≤ t.controls.length)
    (hStep : targetCCZNativeAdvance G origin split tracks π order stage.val raw t = some after) :
    ∃ next, P.roundAdvance split tracks node first π orders hDigits (useNodeRound i stage) raw s = some next ∧
      RelativeNativeUsePads G origin next after ∧
      (∀ g : Fin 3, next.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
        after.controls[g.val]?) ∧
      (∀ j ∉ Set.range (relativeSlot G), j < ambient → next.pads[j]? = s.pads[j]?) ∧
      (∀ j, (∀ g : Fin 3, j ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
        next.controls[j]? = s.controls[j]?) := by
  let absolute := first+(cczTreeNodeOrdinal node).val
  let g := cczUseControlGroup stage
  let cell (g : Fin 3) := NativeCCZVerifierState.controlIndex absolute i g
  let actual : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let a := P.typedUseContext split tracks node actual i stage hDigits
  let b := targetCCZPlacedUse G origin split tracks (t.verifierState.member 0 0) stage
  have hIdx (j : Fin 3) : NativeCCZVerifierState.controlIndex 0 0 j = j.val := by fin_cases j <;> rfl
  have hMember (j : Fin 3) : actual node i j = t.verifierState.member 0 0 j := by
    change s.verifierState.member absolute i j = _
    rw [NativeCCZVerifierState.member,NativeCCZVerifierState.member,hIdx]
    change ((s.controls[cell j]?).getD []).getD 1 false = ((t.controls[j.val]?).getD []).getD 1 false
    rw [hCells j]
  have hDecoded : s.verifierState.privateControl absolute i g = t.verifierState.privateControl 0 0 g := by
    rw [NativeCCZVerifierState.privateControl,NativeCCZVerifierState.privateControl,hIdx]
    change ((s.controls[cell g]?).getD []).getD 0 false = ((t.controls[g.val]?).getD []).getD 0 false
    rw [hCells g]
  have ht : nativeCCZUseAdvance split tracks π t raw (t.verifierState.privateControl 0 0 g) (order g) g.val stage b = some after := by
    unfold targetCCZNativeAdvance at hStep
    rw [dif_pos stage.isLt] at hStep
    exact hStep
  have hPlace := P.relativeUsePlacement G origin node fixed actual i hG hInputs split tracks stage hDigits
  have hMemberEq : actual node i = t.verifierState.member 0 0 := funext hMember
  have hCharts : a.read = b.read ∧ a.write = b.write := by simpa only [hMemberEq] using hPlace
  let rr := targetCCZReadAddress split tracks (t.verifierState.member 0 0) stage
  let ww (r : Fin (cczUseWriteRoleCount stage)) := targetCCZWriteAddress tracks (t.verifierState.member 0 0) stage
    (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r)
  have hr (r : Fin (cczUseReadRoleCount stage)) : packetKeyAddress b.read (by positivity) r = relativeSlot G (rr r) := rfl
  have hw (r : Fin (cczUseWriteRoleCount stage)) : packetKeyAddress b.write (by positivity) r = relativeSlot G (ww r) := rfl
  have orBRead (r : Fin (cczUseReadRoleCount stage)) :
      nativeCCZFallbackPad (b.readOrigin r) = relativeFallback G origin (packetKeyAddress b.read (by positivity) r) := by
    rw [hr,relativeFallback_at]
    exact congrArg nativeCCZFallbackPad (targetCCZOrigin_resolved R origin _ _)
  have orBWrite (r : Fin (cczUseWriteRoleCount stage)) :
      nativeCCZFallbackPad (b.writeOrigin r) = relativeFallback G origin (packetKeyAddress b.write (by positivity) r) := by
    rw [hw,relativeFallback_at]
    exact congrArg nativeCCZFallbackPad (targetCCZOrigin_resolved R origin _ _)
  have orARead (r : Fin (cczUseReadRoleCount stage)) :
      nativeCCZFallbackPad (a.readOrigin r) = relativeFallback G origin (packetKeyAddress a.read (by positivity) r) := by
    rw [hCharts.1,hr,relativeFallback_at,hOriginal]
    change P.originalPacketPad (node.readRole actual split tracks i stage r) hDigits = _
    rw [typedUseContext_readRole,resolveUseAddress_of_inputs node actual fixed i hInputs,hMemberEq]
  have orAWrite (r : Fin (cczUseWriteRoleCount stage)) :
      nativeCCZFallbackPad (a.writeOrigin r) = relativeFallback G origin (packetKeyAddress a.write (by positivity) r) := by
    rw [hCharts.2,hw,relativeFallback_at,hOriginal]
    change P.originalPacketPad (node.updateRole actual tracks i stage (Fin.cast (cczUseWriteRoleCount_eq tracks i stage).symm r)) hDigits = _
    rw [typedUseContext_writeRole,resolveUseAddress_of_inputs node actual fixed i hInputs,hMemberEq]
  obtain ⟨next,hNext,hPads,hCell⟩ := nativeCCZUseAdvance_transfer split tracks π stage b a t s after raw
    (t.verifierState.privateControl 0 0 g) (order g) g.val (cell g) (fun j hj => (hAgree j hj).symm)
    (hSize'.trans hSize.symm) hCharts.1.symm hCharts.2.symm (fun r => ⟨rr r,(hr r).symm⟩)
    (fun r => ⟨ww r,(hw r).symm⟩) orBRead orARead orBWrite orAWrite (hCells g).symm
    (g.isLt.trans_le hCapacity') (hCapacity g) ht
  refine ⟨next,?_,fun j hj => (hPads j hj).symm,?_,?_,?_⟩
  · unfold roundAdvance
    rw [show cczDistillationRoundAt (useNodeRound i stage) = .use i stage from cczDistillationRoundAt_use i stage]
    change nativeCCZUseAdvance split tracks π s raw (s.verifierState.privateControl absolute i g)
      (orders.getD (cczUseControlJob (firstNodeJob before node) i g) false) (cell g) stage a = some next
    rw [hOrder,hDecoded]
    exact hNext
  · intro j
    by_cases hj : j = g
    · subst j
      exact hCell.symm
    · have hNe : cell g ≠ cell j := by
        intro h
        have he : ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (i,g)).val = (finProdFinEquiv (i,j) : Fin 42).val :=
          Nat.add_left_cancel h
        exact hj (congrArg Prod.snd ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).injective (Fin.ext he))).symm
      have hLeft := nativeCCZUseAdvance_control_at split tracks π stage a s next raw
        (t.verifierState.privateControl 0 0 g) (order g) (cell g) (cell j) (fun _ => hNe) hNext
      have hRight := nativeCCZUseAdvance_control_at split tracks π stage b t after raw
        (t.verifierState.privateControl 0 0 g) (order g) g.val j.val
        (fun _ h => hj (Fin.ext h.symm)) ht
      exact hLeft.trans ((hCells j).trans hRight.symm)
  · intro j hj hFit
    apply nativeCCZUseAdvance_pad_away split tracks π stage a s next raw
      (t.verifierState.privateControl 0 0 g) (order g) (cell g) j hSize hFit _ _ hNext
    · intro r he
      rw [hCharts.1,hr] at he
      exact hj ⟨rr r,he⟩
    · intro r he
      rw [hCharts.2,hw] at he
      exact hj ⟨ww r,he⟩
  · intro j hj
    exact nativeCCZUseAdvance_control_at split tracks π stage a s next raw
      (t.verifierState.privateControl 0 0 g) (order g) (cell g) j (fun _ => (hj g).symm) hNext

private theorem nativeControlIndex_injective :
    Function.Injective (fun p : ℕ × Fin 14 × Fin 3 =>
      NativeCCZVerifierState.controlIndex p.1 p.2.1 p.2.2) := by
  rintro ⟨a,i,g⟩ ⟨b,j,k⟩ he
  let E : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
  change 42*a+(E (i,g)).val = 42*b+(E (j,k)).val at he
  have hab : a = b := by
    have hi := (E (i,g)).isLt
    have hj := (E (j,k)).isLt
    omega
  subst b
  exact congrArg (Prod.mk a) (E.injective (Fin.ext (Nat.add_left_cancel he)))

/-- Transfer an entire passing sequence of the shared ten-cut verifier
to the actual original node, retaining all unrelated keys and controls
at their original physical and chronological addresses. -/
theorem literalUseReplay_of_relative {base height nodes : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hOriginal : ∀ p : Fin 6 ⊕ TargetCCZAuxPacket, nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
      P.originalPacketPad (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) hDigits)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (reply : Fin 10 → Str) (seed : NativeCCZKeyState v) (hValid : seed.Valid ambient nodes)
    (T : Fin 11 → NativeCCZKeyState v) (hTValid : ∀ j, (T j).Valid ambient 1)
    (hSeed : RelativeNativeUsePads G origin seed (T 0))
    (hCells : ∀ g : Fin 3, seed.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      (T 0).controls[g.val]?)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first seed.verifierState u = fixed u)
    (hSteps : ∀ s : Fin 10, targetCCZNativeAdvance G origin split tracks π order s.val (reply s) (T s.castSucc) = some (T s.succ)) :
    let cell (g : Fin 3) := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g
    let step (q : NativeCCZKeyState v) (s : Fin 10) := P.roundAdvance split tracks node first π orders hDigits
      (useNodeRound i s) (reply s) q
    ∃ S : Fin 11 → NativeCCZKeyState v,
      S 0 = seed ∧ (∀ s : Fin 10, step (S s.castSucc) s = some (S s.succ)) ∧
      (∀ j, (S j).Valid ambient nodes) ∧
      (∀ j, RelativeNativeUsePads G origin (S j) (T j)) ∧
      (∀ j g, (S j).controls[cell g]? = (T j).controls[g.val]?) ∧
      (∀ j a, a ∉ Set.range (relativeSlot G) → a < ambient → (S j).pads[a]? = seed.pads[a]?) ∧
      (∀ j a, (∀ g, a ≠ cell g) → (S j).controls[a]? = seed.controls[a]?) := by
  intro cell step
  let Good (j : Fin 11) (q : NativeCCZKeyState v) :=
    q.Valid ambient nodes ∧ RelativeNativeUsePads G origin q (T j) ∧
      (∀ g, q.controls[cell g]? = (T j).controls[g.val]?) ∧
      (∀ a ∉ Set.range (relativeSlot G), a < ambient → q.pads[a]? = seed.pads[a]?) ∧
      (∀ a, (∀ g, a ≠ cell g) → q.controls[a]? = seed.controls[a]?)
  let S (j : Fin 11) : Option (NativeCCZKeyState v) :=
    Fin.induction (some seed) (fun s q => q.bind (fun q => step q s)) j
  have hS (j : Fin 11) : ∃ q, S j = some q ∧ Good j q := by
    induction j using Fin.induction with
    | zero => exact ⟨seed,rfl,hValid,hSeed,hCells,fun _ _ _ => rfl,fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨s,hs,hSValid,hSPad,hSCells,hSOutside,hSOther⟩ := ih
      have hSEarlier (u : CCZTreeNode depth) (hu : (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val) :
          cczStateMembers first s.verifierState u = fixed u := by
        rw [← hEarlier u hu]
        funext k g
        let a := NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal u).val) k g
        have hn (b : Fin 3) : a ≠ cell b := by
          intro he
          have h := congrArg Prod.fst (nativeControlIndex_injective (a₁ := (first+(cczTreeNodeOrdinal u).val,k,g)) (a₂ := (first+(cczTreeNodeOrdinal node).val,i,b)) he)
          change first+(cczTreeNodeOrdinal u).val = first+(cczTreeNodeOrdinal node).val at h
          omega
        change ((s.controls[a]?).getD []).getD 1 false = ((seed.controls[a]?).getD []).getD 1 false
        rw [hSOther a hn]
      have hIn := node.useInputPacket_agrees (cczStateMembers first s.verifierState) fixed i hSEarlier
      have hSize : 3 ≤ (T j.castSucc).controls.length := by rw [(hTValid j.castSucc).2.1]; decide
      have hCap (g : Fin 3) : cell g < s.controls.length := by
        rw [hSValid.2.1]
        exact NativeCCZVerifierState.controlIndex_lt hNode i g
      obtain ⟨q,hq,hPad,hControl,hOutside,hOther⟩ := P.roundAdvance_use_of_relative G origin node fixed i first hG
        hDigits hOriginal split tracks π orders order hOrder j (reply j) s (T j.castSucc) (T j.succ)
        hSPad hSValid.1 (hTValid j.castSucc).1 (DFunLike.congr_fun hIn) hSCells hCap hSize (hSteps j)
      have hQValid : q.Valid ambient nodes :=
        P.roundAdvance_valid split tracks node first π orders hDigits _ _ hSValid (by simpa only [hq,Option.mem_some])
      refine ⟨q,?_,hQValid,hPad,hControl,fun a hA hFit => (hOutside a hA hFit).trans (hSOutside a hA hFit),
        fun a hA => (hOther a hA).trans (hSOther a hA)⟩
      simp only [S,Fin.induction_succ,show Fin.induction (some seed) (fun s q => q.bind (fun q => step q s)) j.castSucc = some s from hs,
        Option.bind_some]
      exact hq
  let Q (j : Fin 11) := (hS j).choose
  have hEq (j : Fin 11) : S j = some (Q j) := (hS j).choose_spec.1
  have good (j : Fin 11) : Good j (Q j) := (hS j).choose_spec.2
  refine ⟨Q,(Option.some.inj (hEq 0)).symm,?_,fun j => (good j).1,fun j => (good j).2.1,
    fun j => (good j).2.2.1,fun j => (good j).2.2.2.1,fun j => (good j).2.2.2.2⟩
  intro j
  have hj := hEq j.succ
  change (S j.castSucc).bind (fun q => step q j) = some (Q j.succ) at hj
  rwa [hEq j.castSucc] at hj

/-- A passing original use transition gives a passing shared native
transition with the same complete clipped reply. The retained key
agreement includes every original packet in the addressed bank. -/
theorem roundAdvance_use_to_relative {base height : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (origin : Fin 6 → NativeRosterKeyOrigin v roster)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (i : Fin 14) (first : ℕ)
    (hG : G.place = P.relativeUseGeometryPlace node fixed i)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hOriginal : ∀ p : Fin 6 ⊕ TargetCCZAuxPacket, nativeCCZFallbackPad (Sum.elim origin R.keyOrigin p) =
      P.originalPacketPad (node.resolveUseAddress fixed i (nodeUseRelativeRole i p)) hDigits)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (order : Fin 3 → Bool)
    (hOrder : ∀ g, orders.getD (cczUseControlJob (firstNodeJob before node) i g) false = order g)
    (stage : Fin 10) (raw : Str) (s t after : NativeCCZKeyState v)
    (hAgree : RelativeNativeUsePads G origin s t) (hSize : s.pads.length = t.pads.length)
    (hAmbient : s.pads.length = ambient)
    (hInputs : ∀ r, node.useInputPacket (cczStateMembers first s.verifierState) i r = node.useInputPacket fixed i r)
    (hCells : ∀ g : Fin 3, s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
      t.controls[g.val]?)
    (hCapacity : ∀ g : Fin 3, NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g < s.controls.length)
    (hCapacity' : 3 ≤ t.controls.length)
    (hStep : P.roundAdvance split tracks node first π orders hDigits (useNodeRound i stage) raw s = some after) :
    ∃ next, targetCCZNativeAdvance G origin split tracks π order stage.val raw t = some next ∧
      RelativeNativeUsePads G origin after next ∧
      (∀ g : Fin 3, after.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? =
        next.controls[g.val]?) ∧
      (∀ j < ambient, j ∉ Set.range (relativeSlot G) → after.pads[j]? = s.pads[j]?) ∧
      ∀ j, (∀ g, j ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
        after.controls[j]? = s.controls[j]? := by
  let absolute := first+(cczTreeNodeOrdinal node).val
  let g := cczUseControlGroup stage
  let cell (j : Fin 3) := NativeCCZVerifierState.controlIndex absolute i j
  let actual : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let a := P.typedUseContext split tracks node actual i stage hDigits
  let b := targetCCZPlacedUse G origin split tracks (t.verifierState.member 0 0) stage
  have hIdx (j : Fin 3) : NativeCCZVerifierState.controlIndex 0 0 j = j.val := by fin_cases j <;> rfl
  have hMember : actual node i = t.verifierState.member 0 0 := by
    funext j
    change s.verifierState.member absolute i j = _
    rw [NativeCCZVerifierState.member,NativeCCZVerifierState.member,hIdx]
    change ((s.controls[cell j]?).getD []).getD 1 false = ((t.controls[j.val]?).getD []).getD 1 false
    rw [hCells j]
  have hDecoded : s.verifierState.privateControl absolute i g = t.verifierState.privateControl 0 0 g := by
    rw [NativeCCZVerifierState.privateControl,NativeCCZVerifierState.privateControl,hIdx]
    change ((s.controls[cell g]?).getD []).getD 0 false = ((t.controls[g.val]?).getD []).getD 0 false
    rw [hCells g]
  have hCharts : a.read = b.read ∧ a.write = b.write := by
    simpa only [hMember] using P.relativeUsePlacement G origin node fixed actual i hG hInputs split tracks stage hDigits
  let rr := targetCCZReadAddress split tracks (t.verifierState.member 0 0) stage
  let ww (r : Fin (cczUseWriteRoleCount stage)) := targetCCZWriteAddress tracks (t.verifierState.member 0 0) stage
    (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r)
  have hr (r : Fin (cczUseReadRoleCount stage)) : packetKeyAddress a.read (by positivity) r = relativeSlot G (rr r) := by
    rw [hCharts.1]
    rfl
  have hw (r : Fin (cczUseWriteRoleCount stage)) : packetKeyAddress a.write (by positivity) r = relativeSlot G (ww r) := by
    rw [hCharts.2]
    rfl
  have orARead (r : Fin (cczUseReadRoleCount stage)) :
      nativeCCZFallbackPad (a.readOrigin r) = relativeFallback G origin (packetKeyAddress a.read (by positivity) r) := by
    rw [hr,relativeFallback_at,hOriginal]
    change P.originalPacketPad (node.readRole actual split tracks i stage r) hDigits = _
    rw [typedUseContext_readRole,resolveUseAddress_of_inputs node actual fixed i hInputs,hMember]
  have orAWrite (r : Fin (cczUseWriteRoleCount stage)) :
      nativeCCZFallbackPad (a.writeOrigin r) = relativeFallback G origin (packetKeyAddress a.write (by positivity) r) := by
    rw [hw,relativeFallback_at,hOriginal]
    change P.originalPacketPad (node.updateRole actual tracks i stage (Fin.cast (cczUseWriteRoleCount_eq tracks i stage).symm r)) hDigits = _
    rw [typedUseContext_writeRole,resolveUseAddress_of_inputs node actual fixed i hInputs,hMember]
  have orBRead (r : Fin (cczUseReadRoleCount stage)) :
      nativeCCZFallbackPad (b.readOrigin r) = relativeFallback G origin (packetKeyAddress b.read (by positivity) r) := by
    rw [← hCharts.1,hr,relativeFallback_at]
    exact congrArg nativeCCZFallbackPad (targetCCZOrigin_resolved R origin _ _)
  have orBWrite (r : Fin (cczUseWriteRoleCount stage)) :
      nativeCCZFallbackPad (b.writeOrigin r) = relativeFallback G origin (packetKeyAddress b.write (by positivity) r) := by
    rw [← hCharts.2,hw,relativeFallback_at]
    exact congrArg nativeCCZFallbackPad (targetCCZOrigin_resolved R origin _ _)
  have hs : nativeCCZUseAdvance split tracks π s raw (t.verifierState.privateControl 0 0 g)
      (order g) (cell g) stage a = some after := by
    unfold roundAdvance at hStep
    rw [show cczDistillationRoundAt (useNodeRound i stage) = .use i stage from cczDistillationRoundAt_use i stage] at hStep
    change nativeCCZUseAdvance split tracks π s raw (s.verifierState.privateControl absolute i g)
      (orders.getD (cczUseControlJob (firstNodeJob before node) i g) false) (cell g) stage a = some after at hStep
    rwa [hOrder,hDecoded] at hStep
  obtain ⟨next,hNext,hPads,hCell⟩ := nativeCCZUseAdvance_transfer split tracks π stage a b s t after raw
    (t.verifierState.privateControl 0 0 g) (order g) (cell g) g.val hAgree hSize hCharts.1 hCharts.2
    (fun r => ⟨rr r,(hr r).symm⟩) (fun r => ⟨ww r,(hw r).symm⟩) orARead orBRead orAWrite orBWrite
    (hCells g) (hCapacity g) (g.isLt.trans_le hCapacity') hs
  refine ⟨next,?_,hPads,?_,?_,?_⟩
  · unfold targetCCZNativeAdvance
    rw [dif_pos stage.isLt]
    exact hNext
  · intro j
    by_cases hj : j = g
    · subst j
      exact hCell
    · have hNe : cell g ≠ cell j := by
        intro he
        have hp : (absolute,i,g) = (absolute,i,j) := nativeControlIndex_injective he
        exact hj (congrArg (fun x : ℕ × Fin 14 × Fin 3 => x.2.2) hp).symm
      have hA := nativeCCZUseAdvance_control_at split tracks π stage a s after raw
        (t.verifierState.privateControl 0 0 g) (order g) (cell g) (cell j) (fun _ => hNe) hs
      have hB := nativeCCZUseAdvance_control_at split tracks π stage b t next raw
        (t.verifierState.privateControl 0 0 g) (order g) g.val j.val
        (fun _ h => hj (Fin.ext h.symm)) hNext
      exact hA.trans ((hCells j).trans hB.symm)
  · intro j hFit hAway
    apply nativeCCZUseAdvance_pad_away split tracks π stage a s after raw
      (t.verifierState.privateControl 0 0 g) (order g) (cell g) j hAmbient hFit _ _ hs
    · intro r he
      rw [hr] at he
      exact hAway ⟨rr r,he⟩
    · intro r he
      rw [hw] at he
      exact hAway ⟨ww r,he⟩
  · intro j hAway
    exact nativeCCZUseAdvance_control_at split tracks π stage a s after raw
      (t.verifierState.privateControl 0 0 g) (order g) (cell g) j (fun _ => (hAway g).symm) hs

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
