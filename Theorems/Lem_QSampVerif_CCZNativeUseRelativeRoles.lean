import Theorems.Lem_QSampVerif_CCZNativeUseRelativeRoster
import Theorems.Lem_QSampVerif_ProtocolCCZTypedPlacedContext
import Theorems.Lem_QSampVerif_CCZNativeUseUpdatePlacement

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity Distillation TrapCode CCZInjection HonestSourceEval GardenHose

/-- Address a relative auxiliary role in any one of the fourteen native
invocation subbanks. The live six-packet input keeps its own chart. -/
def nodeUseRelativeRole (i : Fin 14) : (Fin 6 ⊕ TargetCCZAuxPacket) → CCZResolvedUsePacket :=
  Sum.map id (nodeUseAuxAddress i)

private theorem nodeUseRelativeRole_hadamard (i : Fin 14) (g : Fin 4) (e : Fin 2) :
    nodeUseRelativeRole i (.inr (.hadamard g e)) = .inr (CCZNodeAuxPacket.useH i g e) := rfl

private theorem nodeUseRelativeRole_hadamard_zero (i : Fin 14) (g : Fin 4) (e : Fin 2) :
    nodeUseRelativeRole i (.inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useH 0 g e))) =
      .inr (CCZNodeAuxPacket.useH i g e) := by
  rw [show TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useH 0 g e) = .hadamard g e from
    TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g e)]
  rfl

private def rebaseRelativeChoice (i : Fin 14) : CCZUsePacketChoice → CCZUsePacketChoice
  | .inl r => .inl r
  | .inr q =>
    let p := TargetCCZAuxPacket.fromUseAddress q.ifFalse
    let node := match p with | .gadget .. => i | _ => 0
    .inr ⟨(node,q.selector.2),nodeUseAuxAddress i p,nodeUseAuxAddress i (TargetCCZAuxPacket.fromUseAddress q.ifTrue)⟩

private theorem resolve_rebaseRelativeChoice (i : Fin 14) (m : Fin 3 → Bool) (q : CCZUsePacketChoice) :
    nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => m) q)) =
      resolveUsePacket (fun _ => m) (rebaseRelativeChoice i q) := by
  rcases q with r | q
  · rfl
  · cases hm : m q.selector.2 <;> simp [resolveUsePacket,CCZPacketChoice.selected,rebaseRelativeChoice,nodeUseRelativeRole,hm]

private theorem rebaseRelativeChoice_active (i : Fin 14) (s : Fin 10) (r : Fin 6) :
    rebaseRelativeChoice i (useActiveAddress 0 s r) = useActiveAddress i s r := by
  fin_cases s <;> fin_cases r <;> rfl

private theorem nodeUseRelativeRole_active (i : Fin 14) (m : Fin 3 → Bool) (s : Fin 10) (r : Fin 6) :
    nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (useActiveAddress 0 s r))) =
        resolveUsePacket (fun _ => m) (useActiveAddress i s r) := by
  rw [resolve_rebaseRelativeChoice,rebaseRelativeChoice_active]

theorem nodeUseRelativeRole_read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (m : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    nodeUseRelativeRole i (targetCCZReadAddress split tracks m s r) =
      resolveUsePacket (fun _ => m) (cczUseReadRole split tracks i s r) := by
  have hc (g : Fin 3) (p : Fin 8 × Bool) :
      nodeUseRelativeRole i (targetCCZReadAddress split tracks m (cczUseControlCut g) (cczUseControlledRoleIndex g p)) =
        resolveUsePacket (fun _ => m) (cczUseReadRole split tracks i (cczUseControlCut g) (cczUseControlledRoleIndex g p)) := by
    unfold targetCCZReadAddress
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (cczUseReadRole split tracks 0 _ _))) = _
    rw [cczUseReadRole_controlled,cczUseReadRole_controlled]
    rcases h : controlledEndpointEquiv split tracks (Sum.inl p) with r | e
    · exact nodeUseRelativeRole_active i m _ _
    rcases e with e | r
    · change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
        (resolveUsePacket (fun _ => m) (useGadget 0 g e))) = resolveUsePacket (fun _ => m) (useGadget i g e)
      rw [resolve_rebaseRelativeChoice]
      rfl
    · change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
        (resolveUsePacket (fun _ => m) (.inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower 0 g r))))) =
          resolveUsePacket (fun _ => m) (.inr (CCZPacketChoice.fixed (CCZNodeAuxPacket.lower i g r)))
      rw [resolve_rebaseRelativeChoice]
      rfl
  have hControlled (g : Fin 3) (r : Fin (cczUseReadRoleCount (cczUseControlCut g))) :
      nodeUseRelativeRole i (targetCCZReadAddress split tracks m (cczUseControlCut g) r) =
        resolveUsePacket (fun _ => m) (cczUseReadRole split tracks i (cczUseControlCut g) r) := by
    obtain ⟨p,rfl⟩ := (cczUseControlledRoleIndex g).surjective r
    exact hc g p
  fin_cases s
  · fin_cases r <;> first | rfl | (change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => m) (useHadamard 0 0 0))) = _; rw [resolve_rebaseRelativeChoice]; rfl)
  · fin_cases r <;> first | rfl | exact nodeUseRelativeRole_active i m 1 5
  · fin_cases r
    · exact nodeUseRelativeRole_active i m 2 1
    · change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
        (resolveUsePacket (fun _ => m) (useHadamard 0 1 0))) =
          resolveUsePacket (fun _ => m) (useHadamard i 1 0)
      rw [resolve_rebaseRelativeChoice]
      rfl
  · exact hControlled 0 r
  · fin_cases r
    · exact nodeUseRelativeRole_active i m 4 1
    · change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
        (resolveUsePacket (fun _ => m) (useHadamard 0 2 0))) =
          resolveUsePacket (fun _ => m) (useHadamard i 2 0)
      rw [resolve_rebaseRelativeChoice]
      rfl
  · fin_cases r
    exact nodeUseRelativeRole_active i m 5 4
  · exact hControlled 1 r
  · fin_cases r
    exact nodeUseRelativeRole_active i m 7 3
  · exact hControlled 2 r
  · fin_cases r
    · exact nodeUseRelativeRole_active i m 9 2
    · change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
        (resolveUsePacket (fun _ => m) (useHadamard 0 3 0))) =
          resolveUsePacket (fun _ => m) (useHadamard i 3 0)
      rw [resolve_rebaseRelativeChoice]
      rfl

theorem nodeUseRelativeRole_write (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (m : Fin 3 → Bool) (s : Fin 10) (r : Fin (cczUseWriteRoleCount s)) :
    nodeUseRelativeRole i (targetCCZWriteAddress tracks m s (Fin.cast (cczUseWriteRoleCount_eq tracks 0 s).symm r)) =
      resolveUsePacket (fun _ => m) (cczUseUpdateChoices tracks i s)[Fin.cast (cczUseWriteRoleCount_eq tracks i s).symm r] := by
  have hControlled (g : Fin 3) (r : Fin (cczUseWriteRoleCount (cczUseControlCut g))) :
      nodeUseRelativeRole i (targetCCZWriteAddress tracks m (cczUseControlCut g)
        (Fin.cast (cczUseWriteRoleCount_eq tracks 0 _).symm r)) =
      resolveUsePacket (fun _ => m) (cczUseUpdateChoices tracks i (cczUseControlCut g))[Fin.cast (cczUseWriteRoleCount_eq tracks i _).symm r] := by
    have hN : 5 = cczUseWriteRoleCount (cczUseControlCut g) := by fin_cases g <;> rfl
    obtain ⟨j,rfl⟩ := (finCongr hN).surjective r
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (cczUseUpdateChoices tracks 0 (cczUseControlCut g))[_])) = _
    by_cases hj : j.val < 4
    · let k : Fin 4 := ⟨j.val,hj⟩
      have he : j = k.castSucc := Fin.ext rfl
      rw [he]
      change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => m)
        (cczUseUpdateChoices tracks 0 (cczUseControlCut g))[Fin.cast
          (hN.trans (cczUseWriteRoleCount_eq tracks 0 (cczUseControlCut g)).symm) k.castSucc])) =
        resolveUsePacket (fun _ => m) (cczUseUpdateChoices tracks i (cczUseControlCut g))[Fin.cast
          (hN.trans (cczUseWriteRoleCount_eq tracks i (cczUseControlCut g)).symm) k.castSucc]
      rw [cczUseControlledUpdate_output,cczUseControlledUpdate_output]
      rfl
    · have he : j = Fin.last 4 := Fin.ext (by have := j.isLt; change j.val = 4; omega)
      rw [he]
      change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => m)
        (cczUseUpdateChoices tracks 0 (cczUseControlCut g))[Fin.cast
          (hN.trans (cczUseWriteRoleCount_eq tracks 0 (cczUseControlCut g)).symm) (Fin.last 4)])) =
        resolveUsePacket (fun _ => m) (cczUseUpdateChoices tracks i (cczUseControlCut g))[Fin.cast
          (hN.trans (cczUseWriteRoleCount_eq tracks i (cczUseControlCut g)).symm) (Fin.last 4)]
      rw [cczUseControlledUpdate_correction,cczUseControlledUpdate_correction]
      fin_cases g
      · rfl
      · exact nodeUseRelativeRole_hadamard_zero i 2 1
      · rfl
  fin_cases s
  · fin_cases r
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (useHadamard 0 0 1))) =
        resolveUsePacket (fun _ => m) (useHadamard i 0 1)
    rw [resolve_rebaseRelativeChoice]
    rfl
  · exact r.elim0
  · fin_cases r
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (useHadamard 0 1 1))) =
        resolveUsePacket (fun _ => m) (useHadamard i 1 1)
    rw [resolve_rebaseRelativeChoice]
    rfl
  · exact hControlled 0 r
  · fin_cases r
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (useHadamard 0 2 1))) =
        resolveUsePacket (fun _ => m) (useHadamard i 2 1)
    rw [resolve_rebaseRelativeChoice]
    rfl
  · exact r.elim0
  · exact hControlled 1 r
  · exact r.elim0
  · exact hControlled 2 r
  · fin_cases r
    change nodeUseRelativeRole i (Sum.map id TargetCCZAuxPacket.fromUseAddress
      (resolveUsePacket (fun _ => m) (useHadamard 0 3 1))) =
        resolveUsePacket (fun _ => m) (useHadamard i 3 1)
    rw [resolve_rebaseRelativeChoice]
    rfl

end QSampVerif.TriorthogonalCCZ
