import Theorems.Lem_QSampVerif_ProtocolTargetCCZBareTrajectory
import Theorems.Lem_QSampVerif_NativePacketAbsoluteWords

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev W (v j : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v j)
private abbrev Word (v : ℕ) (s : Fin 10) := W v s

private theorem cczBareBranchMatrix_along {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (word : ∀ j, W v j) (flow : ∀ j, NativeUseBareTime v j R → ℂ)
    (k h : ℕ) (hk : k+h ≤ 10)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h) (y : NativeUseBareBranchWords v π b k h)
    (hTape : terminalReadShifted (fun _ => 0) (nativeUseBareAccept v π b) k h q y =
      terminalReadWordsEquiv (W v) k h (fun i => word (k+i.val)))
    (hStep : ∀ j : Fin 10, k ≤ j.val → j.val < k+h →
      nativeUseBareCorrectionAt v split tracks b j *ᵥ (measuredWordSlice (word j) *ᵥ
        (nativeUseBarePrepareAt v split tracks π b j *ᵥ flow j)) = flow (j.val+1))
    (mask : ∀ j, W v j) (hQ : q = futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h
      (fun i => (mask (k+i.val),0))) :
    nativeUseBareBranchMatrix v split tracks π b mask k h hk y *ᵥ flow k =
      flow (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero =>
    change (1 : Matrix (NativeUseBareTime v k R) _ ℂ) *ᵥ flow k = flow k
    rw [Matrix.one_mulVec]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let e (j : Fin h) : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
    let rest (j : Fin h) := Equiv.cast (congrArg (W v) (e j)) (word (k+j.succ.val))
    change ((y.1 : W v k)+q.1.1,terminalReadShifted (fun _ => 0) (nativeUseBareAccept v π b) (k+1) h q.2 y.2) =
      (word k,terminalReadWordsEquiv (W v) (k+1) h rest) at hTape
    have hHead : (y.1 : W v k)+mask k = word k := by
      have hp : q.1.1 = mask k := by rw [hQ]; rfl
      exact hp ▸ (Prod.mk.inj hTape).1
    have hTail := (Prod.mk.inj hTape).2
    have hRest : rest = fun j : Fin h => word (k+1+j.val) := by
      funext j
      have applyCast {a c : ℕ} (he : a = c) : Equiv.cast (congrArg (W v) he) (word a) = word c := by
        cases he
        rfl
      exact applyCast (e j)
    rw [hRest] at hTail
    have hQtail :
        q.2 = futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h (fun j => (mask (k+1+j.val),0)) := by
      rw [hQ]
      change futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h (fun j =>
        Equiv.cast (congrArg (fun t => W v t × W v t) (e j)) (mask (k+j.succ.val),0)) = _
      congr 1
      funext j
      have labelCast {a c : ℕ} (he : a = c) :
          Equiv.cast (congrArg (fun t => W v t × W v t) he) (mask a,0) = (mask c,0) := by
        cases he
        rfl
      exact labelCast (e j)
    rw [nativeUseBareBranchMatrix,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
    have hs : s.val < k+(h+1) := by change k < k+(h+1); omega
    rw [hHead,hStep s le_rfl hs]
    exact ih (k+1) (by omega) q.2 y.2 hTail (fun j ha hb => hStep j (by omega) (by omega)) hQtail

/-- The reduced clock trajectory is the exact strict chronological
branch matrix on the original shifted label and outcome table. -/
theorem targetCCZBareTrajectory_branchMatrix {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ j, W v j)
    (y : NativeUseBareBranchWords v π b 0 10) (ψ : NativeUseBareRegister v 0 R → ℂ) :
    let table := (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π b) 0 10).symm y
    let Y := nativePacketAbsoluteWords (D := W v) (fun j : Fin 10 => (table j).val)
    let word (s : Fin 10) := Y s+mask s
    targetCCZBareTrajectory v split tracks π b word ψ 10 =
      nativeUseBareBranchMatrix v split tracks π b mask 0 10 (by decide) y *ᵥ ψ := by
  intro table Y word
  let shifted (j : ℕ) := Y j+mask j
  let flow (k : ℕ) : NativeUseBareTime v k R → ℂ :=
    targetCCZBareTrajectory v split tracks π b word ψ (nativeUseBareStage k)
  let q := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 10 (fun j => (mask (0+j.val),0))
  have hTape : terminalReadShifted (fun _ => 0) (nativeUseBareAccept v π b) 0 10 q y =
      terminalReadWordsEquiv (W v) 0 10 (fun i => shifted (0+i.val)) := by
    have h := terminalReadShifted_table (fun _ => 0) (nativeUseBareAccept v π b) 0 10
      (fun j => (mask (0+j.val),0)) table
    change terminalReadShifted (fun _ => 0) (nativeUseBareAccept v π b) 0 10 q
      (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π b) 0 10 table) = _ at h
    rw [show terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π b) 0 10 table = y from
      (terminalReadOutcomesEquiv (fun _ => 0) (nativeUseBareAccept v π b) 0 10).apply_symm_apply y] at h
    have hWords : (fun j : Fin 10 => (table j).val+mask (0+j.val)) = fun j : Fin 10 => shifted (0+j.val) := by
      funext j
      change (table j).val+mask (0+j.val) = Y (0+j.val)+mask (0+j.val)
      rw [show Y (0+j.val) = (table j).val from nativePacketAbsoluteWords_fin _ j]
    exact h.trans (congrArg (terminalReadWordsEquiv (W v) 0 10) hWords)
  have hStep (j : Fin 10) :
      nativeUseBareCorrectionAt v split tracks b j *ᵥ (measuredWordSlice (shifted j) *ᵥ
        (nativeUseBarePrepareAt v split tracks π b j *ᵥ flow j)) = flow (j.val+1) := by
    let before : nativeUseBareStage j = j.castSucc := Fin.ext (min_eq_left j.isLt.le)
    let after : nativeUseBareStage (j.val+1) = j.succ := Fin.ext (min_eq_left j.isLt)
    let E := Equiv.cast (congrArg (fun s => NativeUseBareRegister v s R) before)
    let F := Equiv.cast (congrArg (fun s => NativeUseBareRegister v s R) after)
    let traj := targetCCZBareTrajectory v split tracks π b word ψ
    have hCast {a c : Fin 11} (he : a = c) (x : NativeUseBareRegister v a R) :
        traj c ((Equiv.cast (congrArg (fun s => NativeUseBareRegister v s R) he)) x) = traj a x := by
      cases he
      rfl
    have hInput : flow j ∘ E.symm = traj j.castSucc := funext (hCast before.symm)
    funext x
    have h := nativeUseBareStepAt_reindexed v split tracks π b j (shifted j) (flow j) x
    change _ = ((nativeUseBareFrame v split tracks b j)ᴴ *ᵥ (measuredWordSlice (word j) *ᵥ
      (nativeUseBarePrepare v split tracks π b j *ᵥ (flow j ∘ E.symm)))) (F x) at h
    rw [hInput] at h
    refine h.trans ?_
    change _ = traj (nativeUseBareStage (j.val+1)) x
    rw [← hCast after x]
    change _ = targetCCZBareTrajectory v split tracks π b word ψ j.succ (F x)
    unfold targetCCZBareTrajectory
    rw [Fin.induction_succ]
    rfl
  exact (cczBareBranchMatrix_along v split tracks π b shifted flow 0 10 (by decide)
    q y hTape (fun j _ _ => hStep j) mask rfl).symm

end QSampVerif
