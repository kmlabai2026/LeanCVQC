import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode

private def targetCCZSurvivorAux (member : Fin 3 → Bool) : Fin 3 ↪ TargetCCZAuxPacket :=
  ⟨fun r => TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r),fun _ _ h =>
    (targetCCZSurvivorAddress member).injective (congrArg Sum.inr h)⟩

/-- Each of the successful CCZ's three survivors is the same original
prepared endpoint as the one named by the final native pad update. -/
def targetCCZSurvivorRoster {v depth : ℕ} {before after : List PreparationTreeKind} (member : Fin 3 → Bool) :
    Fin 3 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after) :=
  ((targetCCZSurvivorAux member).prodMap (Function.Embedding.refl _)).trans
    ⟨fun x => targetCCZFreshPreparedAddress v depth before after x.1 x.2,targetCCZFreshPreparedAddress_injective v depth before after⟩

theorem targetCCZSurvivorRoster_earlier {v depth : ℕ} {before after : List PreparationTreeKind} (member : Fin 3 → Bool)
    (p : Fin 3 × Fin (3*7^v)) :
    before.length ≤ (targetCCZSurvivorRoster (depth := depth) (before := before) (after := after) member p).1.val ∧
      (targetCCZSurvivorRoster (depth := depth) (before := before) (after := after) member p).1.val < before.length+cczEvaluationJobs.length := by
  let job := (targetCCZSurvivorAux member p.1).jobOffset
  have hJob : job < cczEvaluationJobs.length :=
    (List.getElem?_eq_some_iff.mp (targetCCZSurvivorAux member p.1).rosterKind).choose
  change before.length ≤ before.length+job ∧ before.length+job < before.length+cczEvaluationJobs.length
  omega

/-- The next chart moves exactly the three named logical slots to their
selected original CCZ output packets and keeps every other coordinate. -/
theorem targetCCZSurvivorLiveChart {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (R : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (member : Fin 3 → Bool) (cut : ℕ) (hCut : before.length+cczEvaluationJobs.length ≤ cut) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let place := targetCCZSurvivorPlacement G member
    ∃ next : LivePreparedRoster v depth logical cut (cczGlobalJobs depth before after),
      (∀ r j, global (next.place (operands r,j)) = place (r,j)) ∧
      (∀ u ∉ Set.range operands, ∀ j, next.place (u,j) = L.place (u,j)) ∧
      ∀ old (keys : RegisterKeys v 3),
        targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) (L.rows global old) =
        next.rows global (LivePreparedRoster.replaceKeys operands old keys) := by
  intro global place
  let fresh := targetCCZSurvivorRoster (v := v) (depth := depth) (before := before) (after := after) member
  have hTime : before.length ≤ cut := (Nat.le_add_right ..).trans hCut
  have hWithin (q : Fin 3 × Fin (3*7^v)) : before.length ≤ (fresh q).1.val ∧ (fresh q).1.val < cut :=
    let h := targetCCZSurvivorRoster_earlier (depth := depth) (before := before) (after := after) member q
    ⟨h.1,h.2.trans_le hCut⟩
  have hAt (r : Fin 3) (j : Fin (3*7^v)) : place (r,j) = global (fresh (r,j)) := by
    change G.place (.inr (targetCCZSurvivorAux member r),j) = _
    rw [hFresh]
    rfl
  refine ⟨L.replace operands fresh hTime hWithin,?_,?_,?_⟩
  · intro r j
    exact (congrArg global (L.replace_written operands fresh hTime hWithin r j)).trans (hAt r j).symm
  · intro u hu j
    exact L.replace_kept operands fresh hTime hWithin u j (fun r he => hu ⟨r,he⟩)
  intro old keys
  have hRecords : (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) =
      fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r) := by
    funext r
    exact congrArg (fun f => targetLivePacket f (keys r)) (funext (hAt r))
  rw [hRecords]
  exact L.rows_replace_ccz global operands fresh hTime hWithin old keys

/-- Move the three updated native CCZ records into the chronological
live chart, with the actual final typed Pauli key on each survivor. -/
theorem targetCCZSurvivorLiveUpdate {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (R : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (state : NativeCCZKeyState v) (fallback : Fin 6 → NativeRosterKeyOrigin v P.roster)
    (old : Fin logical → Pad (Positions v)) (cut : ℕ) (hCut : before.length+cczEvaluationJobs.length ≤ cut) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let member := state.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    let keys := state.live place origin
    ∃ next : LivePreparedRoster v depth logical cut (cczGlobalJobs depth before after),
      targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) (L.rows global old) =
        next.rows global (LivePreparedRoster.replaceKeys operands old keys) := by
  intro global member place origin keys
  obtain ⟨next,_,_,hRows⟩ := targetCCZSurvivorLiveChart P L operands R incoming G hFresh member cut hCut
  exact ⟨next,hRows old keys⟩

end QSampVerif
