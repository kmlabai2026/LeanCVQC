import Theorems.Lem_QSampVerif_CCZNativeHonestReplayTrace

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : UseBankReports v) (b : UseDecodedRecord) (ψ : Qubits 6 → Unit → ℂ) (η : QState ambient)

noncomputable def literalReplayControlPhase (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (g : Fin 3) : ℂ :=
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.controlled g)
  let c := useDecodedBit b.2.2 g
  let post := useControlledCNOTKeys split tr π g (![0,0,1] g) (![1,2,2] g) c (b.2.1 g) pre
  if g = 1 then PauliBinary.sign ((post (useWire 1)).z ⬝ᵥ logicalPhysicalMask π c)
  else if g = 2 then PauliBinary.sign ((post (useWire 0)).z ⬝ᵥ logicalPhysicalMask π c)
  else 1

/-- The original working state immediately after the controlled Bell word,
before applying the next decoded virtual X if one is due. -/
noncomputable def literalReplayPostControlledState (g : Fin 3) : QState ambient :=
  let s := cczUseControlCut g
  let aux := literalUseReplayAux split tr π p b
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.controlled g)
  let c := useDecodedBit b.2.2 g
  let post := useControlledCNOTKeys split tr π g (![0,0,1] g) (![1,2,2] g) c (b.2.1 g) pre
  let φ := nativeUseGroupedLogicalTrajectory b ψ s.castSucc
  let φ' := fun a => (if c then logicalCNOTAt (nativeUseControlledWorkingSite g) φ else φ)
    (a ∘ nativeUseControlledNext g)
  P.honestLiteralUseBoundary node member split tr i π aux s.succ
    (post ∘ useWire ∘ nativeUseKeyAddress s.succ) φ' (fun _ => ())
      (literalControlledUseGain node member split tr i π aux raw b.2.1) η

/-- Advance through the actual controlled report before any virtual patch. -/
private theorem literalUseReplay_controlled_beforeFrame (g : Fin 3) (previous : ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : member node i g = useDecodedBit b.2.2 g)
    (hη : P.PreservesUseMultiplier node member split tr i (cczUseControlCut g) η)
    (h : P.LiteralUseReplayAt node member split tr i π p raw b ψ η (cczUseControlCut g).castSucc previous) :
    let s := cczUseControlCut g
    P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) s.succ =
      P.useHistoryPrefix node member split tr i raw s.succ (previous •
        P.literalReplayPostControlledState node member split tr i π p raw b ψ η g) := by
  let s := cczUseControlCut g
  let aux := literalUseReplayAux split tr π p b
  let k := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc
  let φ := nativeUseGroupedLogicalTrajectory b ψ s.castSucc
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  let e := nativeUseControlledNext g
  let site := nativeUseControlledWorkingSite g
  let c := useDecodedBit b.2.2 g
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.controlled g)
  let post := useControlledCNOTKeys split tr π g (![0,0,1] g) (![1,2,2] g) c (b.2.1 g) pre
  let φ' := fun a => (if c then logicalCNOTAt site φ else φ) (a ∘ e)
  have result := P.honestLiteralUseBoundary_controlled node member split tr i π aux g raw input η previous b.2.1 k φ
    (literalUseReplayAux_data split tr π p b g) (literalUseReplayAux_acceptControl split tr π p raw b hDecode g) hη h
  rw [hMember] at result
  change P.useProjectedPrefix node member split tr i raw input s.succ =
    P.useHistoryPrefix node member split tr i raw s.succ (previous •
      P.honestLiteralUseBoundary node member split tr i π aux s.succ
        (controlledRegisterKeys site split tr π k (aux.output g) c (b.2.1 g) ∘ e.symm) φ' (fun _ => ()) gain η) at result
  have hk := literalUseReplay_postControlled split tr π p b g
  dsimp only at hk
  rw [show controlledRegisterKeys site split tr π k (aux.output g) c (b.2.1 g) ∘ e.symm =
    post ∘ useWire ∘ nativeUseKeyAddress s.succ from hk] at result
  exact result

private theorem literalReplayPostControlledState_noFrame :
    P.literalReplayPostControlledState node member split tr i π p raw b ψ η 0 =
      P.literalUseReplayState node member split tr i π p raw b ψ η 4 := by
  unfold literalReplayPostControlledState literalUseReplayState
  have hKey := nativeUseBoundaryKeys_after_report split tr π b (originalNativeUseKeys p) (3 : Fin 10)
  change nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) 4 = _ at hKey
  have hLogical := nativeUseGroupedLogicalTrajectory_succ b ψ (3 : Fin 10)
  change nativeUseGroupedLogicalTrajectory b ψ 4 = _ at hLogical
  rw [nativeUseBoundaryWorkingKeys_eq_restrict,hKey,hLogical]
  rfl


private theorem literalUseReplayAt_controlled_middleFrame (previous : ℂ)
    (h : P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) 7 =
      P.useHistoryPrefix node member split tr i raw 7 (previous •
        P.literalReplayPostControlledState node member split tr i π p raw b ψ η 1)) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η 7
      (previous * literalReplayControlPhase split tr π p b 1) := by
  let s : Fin 11 := 7
  let aux := literalUseReplayAux split tr π p b
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.controlled 1)
  let c := useDecodedBit b.2.2 1
  let post := useControlledCNOTKeys split tr π 1 0 2 c (b.2.1 1) pre
  let φ := nativeUseGroupedLogicalTrajectory b ψ 6
  let logical := if c then logicalCNOTAt (nativeUseControlledWorkingSite 1) φ else φ
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  let f := nativeUseKeyAddress s
  let j : Fin (nativeUseWorkingCount s) := (1 : Fin 4)
  let k := post ∘ useWire ∘ f
  let nextKey := nativeUseBoundaryWorkingKeys split tr π p b s
  have hBefore : P.literalReplayPostControlledState node member split tr i π p raw b ψ η 1 =
      P.honestLiteralUseBoundary node member split tr i π aux s k logical (fun _ => ()) gain η := rfl
  have hKey : Function.update k j (absorbLogicalFrame π (k j) c false) = nextKey := by
    calc
      _ = usePauliKeys π (f j) c false post ∘ useWire ∘ f :=
        registerFrameKeys_useWire f j π c false post
      _ = _ := by
        have hAfter := nativeUseBoundaryKeys_after_report split tr π b (originalNativeUseKeys p) (6 : Fin 10)
        change nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s = _ at hAfter
        unfold nextKey
        rw [nativeUseBoundaryWorkingKeys_eq_restrict,hAfter]
        rfl
  have hLogical : logicalFrameAt j c false logical = nativeUseGroupedLogicalTrajectory b ψ s :=
    (nativeUseGroupedLogicalTrajectory_succ b ψ (6 : Fin 10)).symm
  have hRaw := P.honestLiteralUseBoundary_frame node member split tr i π aux s raw input η previous gain
    k logical (fun _ => ()) j c false (by simp) (by rw [← hBefore]; exact h)
  change _ = P.useHistoryPrefix node member split tr i raw s
    ((previous * PauliBinary.sign ((k j).z ⬝ᵥ logicalPhysicalMask π c)) •
      P.honestLiteralUseBoundary node member split tr i π aux s (Function.update k j (absorbLogicalFrame π (k j) c false))
        (logicalFrameAt j c false logical) (fun _ => ()) gain η) at hRaw
  rw [hKey,hLogical] at hRaw
  exact hRaw


private theorem literalUseReplayAt_controlled_lastFrame (previous : ℂ)
    (h : P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) 9 =
      P.useHistoryPrefix node member split tr i raw 9 (previous •
        P.literalReplayPostControlledState node member split tr i π p raw b ψ η 2)) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η 9
      (previous * literalReplayControlPhase split tr π p b 2) := by
  let s : Fin 11 := 9
  let aux := literalUseReplayAux split tr π p b
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.controlled 2)
  let c := useDecodedBit b.2.2 2
  let post := useControlledCNOTKeys split tr π 2 1 2 c (b.2.1 2) pre
  let φ := nativeUseGroupedLogicalTrajectory b ψ 8
  let logical := if c then logicalCNOTAt (nativeUseControlledWorkingSite 2) φ else φ
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  let f := nativeUseKeyAddress s
  let j : Fin (nativeUseWorkingCount s) := (0 : Fin 3)
  let k := post ∘ useWire ∘ f
  let nextKey := nativeUseBoundaryWorkingKeys split tr π p b s
  have hBefore : P.literalReplayPostControlledState node member split tr i π p raw b ψ η 2 =
      P.honestLiteralUseBoundary node member split tr i π aux s k logical (fun _ => ()) gain η := rfl
  have hKey : Function.update k j (absorbLogicalFrame π (k j) c false) = nextKey := by
    calc
      _ = usePauliKeys π (f j) c false post ∘ useWire ∘ f :=
        registerFrameKeys_useWire f j π c false post
      _ = _ := by
        have hAfter := nativeUseBoundaryKeys_after_report split tr π b (originalNativeUseKeys p) (8 : Fin 10)
        change nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s = _ at hAfter
        unfold nextKey
        rw [nativeUseBoundaryWorkingKeys_eq_restrict,hAfter]
        rfl
  have hLogical : logicalFrameAt j c false logical = nativeUseGroupedLogicalTrajectory b ψ s :=
    (nativeUseGroupedLogicalTrajectory_succ b ψ (8 : Fin 10)).symm
  have hRaw := P.honestLiteralUseBoundary_frame node member split tr i π aux s raw input η previous gain
    k logical (fun _ => ()) j c false (by simp) (by rw [← hBefore]; exact h)
  change _ = P.useHistoryPrefix node member split tr i raw s
    ((previous * PauliBinary.sign ((k j).z ⬝ᵥ logicalPhysicalMask π c)) •
      P.honestLiteralUseBoundary node member split tr i π aux s (Function.update k j (absorbLogicalFrame π (k j) c false))
        (logicalFrameAt j c false logical) (fun _ => ()) gain η) at hRaw
  rw [hKey,hLogical] at hRaw
  exact hRaw


/-- An original controlled group advances the literal prefix and applies
the prescribed virtual X to the remaining authenticated working state. -/
theorem literalUseReplayAt_controlled (g : Fin 3) (previous : ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hMember : member node i g = useDecodedBit b.2.2 g)
    (hη : P.PreservesUseMultiplier node member split tr i (cczUseControlCut g) η)
    (h : P.LiteralUseReplayAt node member split tr i π p raw b ψ η (cczUseControlCut g).castSucc previous) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η (cczUseControlCut g).succ
      (previous * literalReplayControlPhase split tr π p b g) := by
  have res := P.literalUseReplay_controlled_beforeFrame node member split tr i π p raw b ψ η g previous hDecode hMember hη h
  fin_cases g
  · have hState := P.literalReplayPostControlledState_noFrame node member split tr i π p raw b ψ η
    change P.LiteralUseReplayAt node member split tr i π p raw b ψ η 4 (previous * 1)
    rw [mul_one]
    change _ = P.useHistoryPrefix node member split tr i raw 4
      (previous • P.literalReplayPostControlledState node member split tr i π p raw b ψ η 0) at res
    rw [hState] at res
    exact res
  · exact P.literalUseReplayAt_controlled_middleFrame node member split tr i π p raw b ψ η previous res
  · exact P.literalUseReplayAt_controlled_lastFrame node member split tr i π p raw b ψ η previous res

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
