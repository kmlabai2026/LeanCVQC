import Theorems.Lem_QSampVerif_CCZNativeUseOutputRows

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity

private theorem update_controlled_length (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3) :
    (cczUseUpdateChoices tracks i (cczUseCorrectionCut g)).length = 5 := by
  fin_cases g <;> simp [cczUseUpdateChoices,cczUseCorrectionCut]

private def controlledUpdate (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3) (j : Fin 5) :
    CCZUsePacketChoice := (cczUseUpdateChoices tracks i (cczUseCorrectionCut g))[j.val]'(
      j.isLt.trans_eq (update_controlled_length tracks i g).symm)

private theorem controlledUpdate_output (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3) (r : Fin 4) :
    controlledUpdate tracks i g r.castSucc = cczUseControlledOutputAddress tracks i g r := by
  have h : cczUseUpdateChoices tracks i (cczUseCorrectionCut g) =
      List.ofFn (cczUseControlledOutputAddress tracks i g) ++ [cczUseCorrectionAddress i g] := by
    fin_cases g <;> rfl
  unfold controlledUpdate
  apply (List.getElem_eq_iff _).mpr
  rw [h,List.getElem?_append_left (by simpa only [List.length_ofFn,Fin.val_castSucc] using r.isLt),
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn,Fin.val_castSucc] using r.isLt),List.getElem_ofFn]
  rfl

private theorem controlledUpdate_correction (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (g : Fin 3) :
    controlledUpdate tracks i g (Fin.last 4) = cczUseCorrectionAddress i g := by
  fin_cases g <;> rfl

private theorem correction_resolved (m : Fin 14 → Fin 3 → Bool) (i : Fin 14) (g : Fin 3) :
    resolveUsePacket m (cczUseCorrectionAddress i g) = ![.inl 2,.inr (CCZNodeAuxPacket.useH i 2 1),
      .inr (CCZNodeAuxPacket.upper i 1 (m i 1) 0)] g := by
  fin_cases g
  · rfl
  · change Sum.inr (if m 0 0 then _ else _) = _
    split <;> rfl
  · change Sum.inr (if m i 1 then _ else _) = _
    cases m i 1 <;> rfl

/-- The first four entries of a controlled patch are the actual selected
upper and lower output endpoints in track order. -/
theorem cczUseControlledUpdate_output (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (g : Fin 3) (r : Fin 4) :
    let h : 5 = (cczUseUpdateChoices tracks i (cczUseControlCut g)).length :=
      (update_controlled_length tracks i g).symm
    resolveUsePacket m (cczUseUpdateChoices tracks i (cczUseControlCut g))[Fin.cast h r.castSucc] =
      .inr (CCZNodeAuxPacket.gadget i g ((m i g,false,tracks r),1)) := by
  intro h
  change resolveUsePacket m (controlledUpdate tracks i g r.castSucc) = _
  rw [controlledUpdate_output,cczUseControlledOutputAddress_selected]

/-- The fifth controlled patch entry is the disjoint original working
packet receiving the designated virtual Pauli correction. -/
theorem cczUseControlledUpdate_correction (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (g : Fin 3) :
    let h : 5 = (cczUseUpdateChoices tracks i (cczUseControlCut g)).length :=
      (update_controlled_length tracks i g).symm
    resolveUsePacket m (cczUseUpdateChoices tracks i (cczUseControlCut g))[Fin.cast h (Fin.last 4)] =
      ![.inl 2,.inr (CCZNodeAuxPacket.useH i 2 1),.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 0)] g := by
  intro h
  change resolveUsePacket m (controlledUpdate tracks i g (Fin.last 4)) = _
  rw [controlledUpdate_correction,correction_resolved]

private theorem correction_ne_output (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (g : Fin 3) (r : Fin 4) :
    resolveUsePacket m (cczUseCorrectionAddress i g) ≠ resolveUsePacket m (cczUseControlledOutputAddress tracks i g r) := by
  rw [correction_resolved,cczUseControlledOutputAddress_selected]
  intro h
  fin_cases g
  · cases h
  · cases h
  · have he : (1 : Fin 3) = 2 := by
      exact congrArg (fun x : Fin 14 × Fin 3 × Distillation.GadgetEndpoint 2 => x.2.1)
        (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))))
    exact (by decide : (1 : Fin 3) ≠ 2) he

private theorem controlledUpdate_fresh_distinct (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (g : Fin 3) :
    let rows := fun r : Fin 5 => resolveUsePacket m (controlledUpdate tracks i g r)
    Function.Injective rows ∧ ∀ a r, rows a ≠ .inr (CCZNodeAuxPacket.outer r i) := by
  let rows := fun r : Fin 5 => resolveUsePacket m (controlledUpdate tracks i g r)
  have casesAt (a : Fin 5) : a = Fin.last 4 ∨ ∃ r : Fin 4, a = r.castSucc := by
    by_cases ha : a.val < 4
    · exact Or.inr ⟨⟨a.val,ha⟩,Fin.ext rfl⟩
    · left
      apply Fin.ext
      have := a.isLt
      change a.val = 4
      omega
  have hLast : rows (Fin.last 4) = resolveUsePacket m (cczUseCorrectionAddress i g) :=
    congrArg (resolveUsePacket m) (controlledUpdate_correction tracks i g)
  have hOutput (a : Fin 4) : rows a.castSucc =
      .inr (CCZNodeAuxPacket.gadget i g ((m i g,false,tracks a),1)) := by
    dsimp only [rows]
    rw [controlledUpdate_output,cczUseControlledOutputAddress_selected]
  refine ⟨?_,?_⟩
  · intro a b h
    change rows a = rows b at h
    rcases casesAt a with rfl | ⟨a,rfl⟩ <;> rcases casesAt b with rfl | ⟨b,rfl⟩
    · rfl
    · rw [hLast,hOutput,← cczUseControlledOutputAddress_selected] at h
      exact (correction_ne_output tracks m i g b h).elim
    · rw [hLast,hOutput,← cczUseControlledOutputAddress_selected] at h
      exact (correction_ne_output tracks m i g a h.symm).elim
    · rw [hOutput,hOutput] at h
      simp only [CCZNodeAuxPacket.gadget,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,true_and,and_true] at h
      exact congrArg Fin.castSucc (tracks.injective h)
  · intro a r h
    change rows a = .inr (CCZNodeAuxPacket.outer r i) at h
    rcases casesAt a with rfl | ⟨a,rfl⟩
    · rw [hLast,correction_resolved] at h
      fin_cases g <;> cases h
    · rw [hOutput] at h
      cases h

private theorem updateChoices_fresh_distinct (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (s : Fin 10) :
    let plan := cczUseUpdateChoices tracks i s
    let rows := fun r : Fin plan.length => resolveUsePacket m plan[r]
    Function.Injective rows ∧ ∀ a r, rows a ≠ .inr (CCZNodeAuxPacket.outer r i) := by
  have hControl (g : Fin 3) :
      let plan := cczUseUpdateChoices tracks i (cczUseCorrectionCut g)
      let rows := fun r : Fin plan.length => resolveUsePacket m plan[r]
      Function.Injective rows ∧ ∀ a r, rows a ≠ .inr (CCZNodeAuxPacket.outer r i) := by
    let e := finCongr (update_controlled_length tracks i g).symm
    have h := controlledUpdate_fresh_distinct tracks m i g
    refine ⟨?_,?_⟩
    · intro a b hAt
      obtain ⟨u,rfl⟩ := e.surjective a
      obtain ⟨w,rfl⟩ := e.surjective b
      exact congrArg e (h.1 hAt)
    · intro a r he
      obtain ⟨u,rfl⟩ := e.surjective a
      exact h.2 u r he
  have hH (g : Fin 4) :
      let rows := fun r : Fin [cczUseHadamardOutputAddress i g].length =>
        resolveUsePacket m [cczUseHadamardOutputAddress i g][r]
      Function.Injective rows ∧ ∀ a r, rows a ≠ .inr (CCZNodeAuxPacket.outer r i) := by
    refine ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b,?_⟩
    intro a r h
    have h0 : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    subst a
    change Sum.inr (if m 0 0 then _ else _) = _ at h
    split at h <;> cases h
  have hEmpty :
      let rows := fun r : Fin ([] : List CCZUsePacketChoice).length => resolveUsePacket m ([] : List CCZUsePacketChoice)[r]
      Function.Injective rows ∧ ∀ a r, rows a ≠ .inr (CCZNodeAuxPacket.outer r i) :=
    ⟨fun a => a.elim0,fun a => a.elim0⟩
  fin_cases s
  · exact hH 0
  · exact hEmpty
  · exact hH 1
  · exact hControl 0
  · exact hH 2
  · exact hEmpty
  · exact hControl 1
  · exact hEmpty
  · exact hControl 2
  · exact hH 3

/-- The packet pads written at this cut use only its already announced
public member selections. -/
theorem cczUseUpdateRole_agrees (tracks : Fin 4 ≃ Bool × Fin 2) (m m' : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (s : Fin 10) (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m i g = m' i g)
    (r : Fin (cczUseUpdateChoices tracks i s).length) :
    let q := (cczUseUpdateChoices tracks i s)[r]
    resolveUsePacket m q = resolveUsePacket m' q := by
  have hControl (g : Fin 3) (h : ∀ t, (cczUseControlCut t).val ≤ (cczUseControlCut g).val → m i t = m' i t)
      (j : Fin (cczUseUpdateChoices tracks i (cczUseCorrectionCut g)).length) :
      let q := (cczUseUpdateChoices tracks i (cczUseCorrectionCut g))[j]
      resolveUsePacket m q = resolveUsePacket m' q := by
    let e := finCongr (update_controlled_length tracks i g).symm
    obtain ⟨a,rfl⟩ := e.surjective j
    change resolveUsePacket m (controlledUpdate tracks i g a) = resolveUsePacket m' (controlledUpdate tracks i g a)
    by_cases ha : a.val < 4
    · let j : Fin 4 := ⟨a.val,ha⟩
      have he : a = j.castSucc := Fin.ext rfl
      rw [he,controlledUpdate_output,cczUseControlledOutputAddress_selected,cczUseControlledOutputAddress_selected,h g le_rfl]
    · have he : a = Fin.last 4 := Fin.ext (by have := a.isLt; change a.val = 4; omega)
      rw [he,controlledUpdate_correction,correction_resolved,correction_resolved]
      fin_cases g <;> try rfl
      change Sum.inr (CCZNodeAuxPacket.upper i 1 (m i 1) 0) = Sum.inr (CCZNodeAuxPacket.upper i 1 (m' i 1) 0)
      rw [h 1 (by decide)]
  have hH (g : Fin 4) : resolveUsePacket m (cczUseHadamardOutputAddress i g) =
      resolveUsePacket m' (cczUseHadamardOutputAddress i g) := by
    change Sum.inr (if m 0 0 then _ else _) = Sum.inr (if m' 0 0 then _ else _)
    split <;> split <;> rfl
  fin_cases s
  · change Fin 1 at r
    fin_cases r
    exact hH 0
  · exact (r : Fin 0).elim0
  · change Fin 1 at r
    fin_cases r
    exact hH 1
  · exact hControl 0 hKnown r
  · change Fin 1 at r
    fin_cases r
    exact hH 2
  · exact (r : Fin 0).elim0
  · exact hControl 1 hKnown r
  · exact (r : Fin 0).elim0
  · exact hControl 2 hKnown r
  · change Fin 1 at r
    fin_cases r
    exact hH 3

/-- Exact global packet roles for the pairwise distinct output and
correction rows at one native injection cut. -/
def CCZTreeNode.updateRole {depth : ℕ} (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseUpdateChoices tracks i s).length ↪ CCZTreePacket depth :=
  let plan := cczUseUpdateChoices tracks i s
  let rows := fun r : Fin plan.length => resolveUsePacket (member node) plan[r]
  let h := updateChoices_fresh_distinct tracks (member node) i s
  ⟨node.resolveUseAddress member i ∘ rows,node.resolveUseAddress_injective member i rows h.1 h.2⟩

/-- The verifier updates pairwise distinct physical packets at every
cut, in the same order as the emitted output and correction row list. -/
noncomputable def CCZGlobalPreparationLayout.useUpdatePlace {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    Fin (cczUseUpdateChoices tracks i s).length × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.updateRole member tracks i s) P.place

/-- The exact serialized patch address table, ready for the physical
store's wire-ordered key update. -/
theorem cczGlobalUseUpdateRows_polytime (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth),
      f (tup [tup [unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
        cczPublicMemberWord (member node),tup P.roster],packetRows (P.useInput node member i)]) =
      packetRows (P.useUpdatePlace node member tracks i s) := by
  obtain ⟨f,hf,hF⟩ := cczUseUpdateRows_polytime tracks i s
  refine ⟨f,hf,?_⟩
  intro v depth ambient before after P node member
  change f (tup [tup [unary (CCZGlobalPreparationLayout.firstNodeJob before node),unary (3*7^v),
    cczPublicMemberWord (member node),tup P.roster],
    tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => P.useInput node member i (r,j)))]) = _
  rw [hF (P.nodeRoster node) (member node) (P.useInput node member i)]
  unfold packetRows
  apply congrArg tup
  let plan := cczUseUpdateChoices tracks i s
  rw [← List.ofFn_getElem_eq_map plan (fun q => wireList (List.ofFn
    (cczUsePacketWire (P.nodeRoster node) (member node) (P.useInput node member i) q)))]
  apply congrArg List.ofFn
  funext r
  apply congrArg wireList
  apply congrArg List.ofFn
  funext j
  exact P.usePacketWire_eq node member i plan[r] j

/-- One authenticated patch writes pairwise distinct packets. -/
theorem cczUseUpdateRole_injective (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (s : Fin 10) :
    Function.Injective (fun r : Fin (cczUseUpdateChoices tracks i s).length =>
      resolveUsePacket m (cczUseUpdateChoices tracks i s)[r]) :=
  (updateChoices_fresh_distinct tracks m i s).1

/-- Every resolved patch recipient is either an incoming packet or a
fresh argument of the same original injection. -/
theorem cczUseUpdateRole_cases (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (P : CCZResolvedUsePacket → Prop)
    (hIncoming : ∀ r, P (.inl r))
    (hHadamard : ∀ g e, P (.inr (CCZNodeAuxPacket.useH i g e)))
    (hGadget : ∀ g e, P (.inr (CCZNodeAuxPacket.gadget i g e)))
    (s : Fin 10) (r : Fin (cczUseUpdateChoices tracks i s).length) :
    P (resolveUsePacket m (cczUseUpdateChoices tracks i s)[r]) := by
  have hControl (g : Fin 3) (j : Fin (cczUseUpdateChoices tracks i (cczUseCorrectionCut g)).length) :
      P (resolveUsePacket m (cczUseUpdateChoices tracks i (cczUseCorrectionCut g))[j]) := by
    let e := finCongr (update_controlled_length tracks i g).symm
    obtain ⟨a,rfl⟩ := e.surjective j
    change P (resolveUsePacket m (controlledUpdate tracks i g a))
    by_cases ha : a.val < 4
    · let b : Fin 4 := ⟨a.val,ha⟩
      have he : a = b.castSucc := Fin.ext rfl
      rw [he,controlledUpdate_output,cczUseControlledOutputAddress_selected]
      exact hGadget _ _
    · have he : a = Fin.last 4 := Fin.ext (by have := a.isLt; change a.val = 4; omega)
      rw [he,controlledUpdate_correction,correction_resolved]
      fin_cases g <;> first | exact hIncoming _ | exact hHadamard _ _ | exact hGadget _ _
  have hH (g : Fin 4) : P (resolveUsePacket m (cczUseHadamardOutputAddress i g)) := by
    change P (.inr (if m 0 0 then _ else _))
    split <;> exact hHadamard _ _
  fin_cases s
  · change Fin 1 at r
    fin_cases r
    exact hH 0
  · exact (r : Fin 0).elim0
  · change Fin 1 at r
    fin_cases r
    exact hH 1
  · exact hControl 0 r
  · change Fin 1 at r
    fin_cases r
    exact hH 2
  · exact (r : Fin 0).elim0
  · exact hControl 1 r
  · exact (r : Fin 0).elim0
  · exact hControl 2 r
  · change Fin 1 at r
    fin_cases r
    exact hH 3

/-- Native feedback only modifies pads on incoming packets and on resource
packets already opened by this physical cut. -/
theorem cczUseUpdateRole_opened (tracks : Fin 4 ≃ Bool × Fin 2) (m : Fin 14 → Fin 3 → Bool)
    (i : Fin 14) (s : Fin 10) (r : Fin (cczUseUpdateChoices tracks i s).length) :
    CCZUseOpened i s (resolveUsePacket m (cczUseUpdateChoices tracks i s)[r]) := by
  have hControl (g : Fin 3) (j : Fin (cczUseUpdateChoices tracks i (cczUseCorrectionCut g)).length) :
      CCZUseOpened i (cczUseCorrectionCut g)
        (resolveUsePacket m (cczUseUpdateChoices tracks i (cczUseCorrectionCut g))[j]) := by
    let e := finCongr (update_controlled_length tracks i g).symm
    obtain ⟨a,rfl⟩ := e.surjective j
    change CCZUseOpened i (cczUseCorrectionCut g) (resolveUsePacket m (controlledUpdate tracks i g a))
    by_cases ha : a.val < 4
    · let b : Fin 4 := ⟨a.val,ha⟩
      have he : a = b.castSucc := Fin.ext rfl
      rw [he,controlledUpdate_output,cczUseControlledOutputAddress_selected]
      exact .gadget g _ le_rfl
    · have he : a = Fin.last 4 := Fin.ext (by have := a.isLt; change a.val = 4; omega)
      rw [he,controlledUpdate_correction,correction_resolved]
      fin_cases g
      · exact .incoming 2
      · exact .hadamard 2 1 (by decide)
      · exact .gadget 1 ((m i 1,false,false,0),1) (by decide)
  have hH (g : Fin 4) : CCZUseOpened i (cczUseOpenHadamard g)
      (resolveUsePacket m (cczUseHadamardOutputAddress i g)) := by
    change CCZUseOpened i (cczUseOpenHadamard g) (.inr (if m 0 0 then _ else _))
    split <;> exact .hadamard g 1 le_rfl
  fin_cases s
  · change Fin 1 at r
    fin_cases r
    exact hH 0
  · exact (r : Fin 0).elim0
  · change Fin 1 at r
    fin_cases r
    exact hH 1
  · exact hControl 0 r
  · change Fin 1 at r
    fin_cases r
    exact hH 2
  · exact (r : Fin 0).elim0
  · exact hControl 1 r
  · exact (r : Fin 0).elim0
  · exact hControl 2 r
  · change Fin 1 at r
    fin_cases r
    exact hH 3

end QSampVerif.TriorthogonalCCZ
