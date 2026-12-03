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

/-- The loaded boundary just after the original H report and before any
additional virtual frame patch. -/
noncomputable def literalReplayPostHState (g : Fin 3) : QState ambient :=
  let s := nativeUseLaterHCut g
  let aux := literalUseReplayAux split tr π p b
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.hadamard g.succ)
  let post := useHKeys π (![5,1,1,2] g.succ) g.succ (b.1 g.succ) pre
  let φ := nativeUseGroupedLogicalTrajectory b ψ s.castSucc
  let φ' := fun a => logicalHadamardAt (nativeUseLaterHSite g) φ (a ∘ nativeUseLaterHNext g)
  P.honestLiteralUseBoundary node member split tr i π aux s.succ
    (post ∘ useWire ∘ nativeUseKeyAddress s.succ) φ' (fun _ => ())
    (literalControlledUseGain node member split tr i π aux raw b.2.1) η

/-- Advance an earlier accepted prefix through the next actual H read. -/
private theorem literalUseReplay_laterH_beforeFrame (g : Fin 3) (previous : ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hη : P.PreservesUseMultiplier node member split tr i (nativeUseLaterHCut g) η)
    (h : P.LiteralUseReplayAt node member split tr i π p raw b ψ η (nativeUseLaterHCut g).castSucc previous) :
    let s := nativeUseLaterHCut g
    P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) s.succ =
      P.useHistoryPrefix node member split tr i raw s.succ ((previous * literalReplayLaterHGain split tr π p raw b g) •
        P.literalReplayPostHState node member split tr i π p raw b ψ η g) := by
  let s := nativeUseLaterHCut g
  let aux := literalUseReplayAux split tr π p b
  let k := nativeUseBoundaryWorkingKeys split tr π p b s.castSucc
  let φ := nativeUseGroupedLogicalTrajectory b ψ s.castSucc
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  let H := P.laterUseHPlacement node member i g
  let e := nativeUseLaterHNext g
  let phase := literalReplayLaterHGain split tr π p raw b g
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.hadamard g.succ)
  let post := useHKeys π (![5,1,1,2] g.succ) g.succ (b.1 g.succ) pre
  let φ' := fun a => logicalHadamardAt H.site φ (a ∘ e)
  have result := P.honestLiteralUseBoundary_laterH node member split tr i π aux g raw input η previous gain k φ
    (b.1 g.succ) (literalUseReplayAux_acceptH split tr π p raw b hDecode g) hη h
  change P.useProjectedPrefix node member split tr i raw input s.succ =
    P.useHistoryPrefix node member split tr i raw s.succ ((previous*phase) •
      P.honestLiteralUseBoundary node member split tr i π aux s.succ
        (Function.update k (nativeUseLaterHSite g) (absorbLogicalFrame π (aux.hadamard g.succ 1) (b.1 g.succ).1 (b.1 g.succ).2)
          ∘ (nativeUseLaterHNext g).symm) φ' (fun _ => ()) gain η) at result
  have hk := literalUseReplay_postH split tr π p b g
  dsimp only at hk
  rw [show (Function.update k (nativeUseLaterHSite g)
      (absorbLogicalFrame π (aux.hadamard g.succ 1) (b.1 g.succ).1 (b.1 g.succ).2)) ∘ (nativeUseLaterHNext g).symm =
      post ∘ useWire ∘ nativeUseKeyAddress s.succ from hk] at result
  exact result

private theorem literalReplayPostHState_noFrame (g : Fin 3) (hg : g ≠ 1) :
    P.literalReplayPostHState node member split tr i π p raw b ψ η g =
      P.literalUseReplayState node member split tr i π p raw b ψ η (nativeUseLaterHCut g).succ := by
  unfold literalReplayPostHState literalUseReplayState
  rw [nativeUseBoundaryWorkingKeys_eq_restrict,nativeUseBoundaryKeys_after_report,nativeUseLayerGroup_laterHadamard,
    nativeUseGroupedLogicalTrajectory_succ]
  fin_cases g
  · rfl
  · exact (hg rfl).elim
  · rfl

private theorem literalUseReplayAt_laterH_frame
    (previous : ℂ)
    (h : P.useProjectedPrefix node member split tr i raw (P.literalUseReplayState node member split tr i π p raw b ψ η 0) 5 =
      P.useHistoryPrefix node member split tr i raw 5 (previous •
        P.literalReplayPostHState node member split tr i π p raw b ψ η 1)) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η 5 previous := by
  let s : Fin 11 := 5
  let aux := literalUseReplayAux split tr π p b
  let key := originalNativeUseKeys p
  let pre := nativeUsePreGroupKeys split tr π b key (.hadamard 2)
  let post := useHKeys π 1 2 (b.1 2) pre
  let logical := fun a : Qubits 5 => logicalHadamardAt (1 : Fin 5) (nativeUseGroupedLogicalTrajectory b ψ 4) a
  let input := P.literalUseReplayState node member split tr i π p raw b ψ η 0
  let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
  let z := useDecodedBit b.2.2 0
  let f := nativeUseKeyAddress s
  let j : Fin (nativeUseWorkingCount s) := (2 : Fin 5)
  let k := post ∘ useWire ∘ f
  let nextKey := nativeUseBoundaryWorkingKeys split tr π p b s
  have hBefore : P.literalReplayPostHState node member split tr i π p raw b ψ η 1 =
      P.honestLiteralUseBoundary node member split tr i π aux s k logical (fun _ => ()) gain η := rfl
  have hKey : Function.update k j (absorbLogicalFrame π (k j) false z) = nextKey := by
    calc
      _ = usePauliKeys π (f j) false z post ∘ useWire ∘ f :=
        registerFrameKeys_useWire f j π false z post
      _ = _ := by
        have hAfter := nativeUseBoundaryKeys_after_report split tr π b (originalNativeUseKeys p) (4 : Fin 10)
        change nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s = _ at hAfter
        unfold nextKey
        rw [nativeUseBoundaryWorkingKeys_eq_restrict,hAfter]
        rfl
  have hLogical : logicalFrameAt j false z logical = nativeUseGroupedLogicalTrajectory b ψ s := by
    have ht := nativeUseGroupedLogicalTrajectory_succ b ψ (4 : Fin 10)
    exact ht.symm
  have hPhase : PauliBinary.sign ((k j).z ⬝ᵥ logicalPhysicalMask π false) = 1 := by
    have hz : logicalPhysicalMask π false = 0 := by
      funext j
      simp [logicalPhysicalMask,dataMask,Function.comp_apply]
    rw [hz,dotProduct_zero,PauliBinary.sign_zero]
  have hRaw := P.honestLiteralUseBoundary_frame node member split tr i π aux s raw input η previous gain
    k logical (fun _ => ()) j false z rfl (by rw [← hBefore]; exact h)
  change _ = P.useHistoryPrefix node member split tr i raw s
    ((previous * PauliBinary.sign ((k j).z ⬝ᵥ logicalPhysicalMask π false)) •
      P.honestLiteralUseBoundary node member split tr i π aux s (Function.update k j (absorbLogicalFrame π (k j) false z))
        (logicalFrameAt j false z logical) (fun _ => ()) gain η) at hRaw
  rw [hPhase,mul_one,hKey,hLogical] at hRaw
  exact hRaw

/-- A later H continues the literal honest trace, including the
immediately following virtual Z at its prescribed cut. -/
theorem literalUseReplayAt_laterH (g : Fin 3) (previous : ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hη : P.PreservesUseMultiplier node member split tr i (nativeUseLaterHCut g) η)
    (h : P.LiteralUseReplayAt node member split tr i π p raw b ψ η (nativeUseLaterHCut g).castSucc previous) :
    P.LiteralUseReplayAt node member split tr i π p raw b ψ η (nativeUseLaterHCut g).succ
      (previous * literalReplayLaterHGain split tr π p raw b g) := by
  have res := P.literalUseReplay_laterH_beforeFrame node member split tr i π p raw b ψ η g previous hDecode hη h
  by_cases hg : g = 1
  · subst g
    exact P.literalUseReplayAt_laterH_frame node member split tr i π p raw b ψ η _ res
  · rw [P.literalReplayPostHState_noFrame node member split tr i π p raw b ψ η g hg] at res
    exact res

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
