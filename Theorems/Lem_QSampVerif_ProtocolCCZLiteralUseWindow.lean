import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralLayer

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection

private abbrev Cuts := 14*10

namespace NativeCCZRun

private theorem localRound_useWindow {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (node : ℕ) (k : Fin Cuts) (hk : node*cczDistillationNodeRounds+1+k.val < R.horizon) :
    cczDistillationVerifiedWidth v (R.localRound (node*cczDistillationNodeRounds+1+k.val) hk) =
      nativeUseLayerGroupWidth v k := by
  have hFit : 1+k.val < cczDistillationNodeRounds := by
    have := k.isLt
    unfold Cuts cczDistillationNodeRounds at *
    omega
  have he : R.localRound (node*cczDistillationNodeRounds+1+k.val) hk = ⟨1+k.val,hFit⟩ := by
    apply Fin.ext
    change (node*cczDistillationNodeRounds+1+k.val)%cczDistillationNodeRounds = 1+k.val
    rw [show node*cczDistillationNodeRounds+1+k.val = 1+k.val+node*cczDistillationNodeRounds by ac_rfl,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hFit]
  rw [he]
  exact cczDistillationVerifiedWidth_useLayer v k

/-- Every accepted original CCZ prefix determines the complete
authenticated widths on the actual arbitrary prover path through a
whole node's fourteen-use window. The first use follows that node's
original encoder and the last completes before its syndrome read. -/
theorem accepted_useWindow_width {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap count node : ℕ) (tr : Transcript)
    (hTime : start+count ≤ tr.length) (hCount : count ≤ R.horizon)
    (hWindow : node*cczDistillationNodeRounds+1+Cuts ≤ count)
    (last : NativeCCZKeyState v)
    (hLast : R.stateAt split tracks start cap (tr.take (start+count)) = some last)
    (P : Prover) (next : Transcript → Str) (past : Transcript)
    (hPast : past.length = start+node*cczDistillationNodeRounds+1)
    (a : Path P (start+node*cczDistillationNodeRounds+1) Cuts)
    (hTranscript : past ++ (adaptiveRecords P next (start+node*cczDistillationNodeRounds+1) Cuts a past).map Prod.snd =
      tr.take (start+node*cczDistillationNodeRounds+1+Cuts)) :
    let F := NativePacketPathFields.adaptive P next (start+node*cczDistillationNodeRounds+1) Cuts a past
    ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length := by
  intro F k
  obtain ⟨trace,_,_,_,hSteps⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap count tr
    hTime hCount last hLast
  let j := node*cczDistillationNodeRounds+1+k.val
  have hj : j < count := by have := k.isLt; dsimp [j]; omega
  have hChecked := (hSteps j hj).2
  have hWidth : cczDistillationVerifiedWidth v (R.localRound j (hj.trans_le hCount)) =
      nativeUseLayerGroupWidth v k := R.localRound_useWindow node k _
  rw [hWidth] at hChecked
  have hRaw := NativePacketPathFields.adaptive_raw_at P next (start+node*cczDistillationNodeRounds+1) Cuts a past k k.isLt
  dsimp only at hRaw
  rw [hTranscript,hPast,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega : start+node*cczDistillationNodeRounds+1+k.val <
      start+node*cczDistillationNodeRounds+1+Cuts)] at hRaw
  change List.ofFn (F.raw k) = _ at hRaw
  rw [hRaw]
  have hWord : (tr[start+node*cczDistillationNodeRounds+1+k.val]?.getD ([],[])).2 =
      ((tr[start+j]?).map Prod.snd).getD [] := by
    have he : start+node*cczDistillationNodeRounds+1+k.val = start+j := by dsimp [j]; omega
    rw [he]
    cases tr[start+j]? <;> rfl
  rwa [hWord]

end NativeCCZRun

end QSampVerif.TriorthogonalCCZ
