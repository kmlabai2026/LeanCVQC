import Theorems.Lem_QSampVerif_ProtocolTargetGatePadState

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- Carry the chronological retired-pad tape into the original growing
reference, where the preceding packet block is always the first field. -/
def targetGatePastAppend (v lam : ℕ) (C : TargetCircuit) :
    ∀ i h, targetGatePastKeys v lam C i → TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h →
      targetGatePastKeys v lam C (physicalReadPathEnd i h)
  | _,0,past,_ => past
  | i,h+1,past,p => targetGatePastAppend v lam C (i+1) h (p.1,past) p.2

private noncomputable def targetGatePastAfterSpent {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i h : ℕ) (past : targetGatePastKeys v lam C i)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i h)
    (hEnd : physicalReadPathEnd i h = Last lam C) : targetGatePastKeys v lam C (Last lam C) :=
  cast (congrArg (targetGatePastKeys v lam C) hEnd)
    (targetGatePastAppend v lam C i h past (targetCompiledSpentRetired π split tracks b i h spent))

private theorem targetGatePastAfterSpent_cast {v lam : ℕ} {C : TargetCircuit} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i a d : ℕ) (past : targetGatePastKeys v lam C i)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i a)
    (ha : physicalReadPathEnd i a = Last lam C) (hd : physicalReadPathEnd i d = Last lam C) (e : a = d) :
    targetGatePastAfterSpent π split tracks b i a past spent ha =
      targetGatePastAfterSpent π split tracks b i d past
        (cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i) e) spent) hd := by
  cases e
  rfl

private theorem targetGatePastEnd_sub {lam : ℕ} {C : TargetCircuit} (i : ℕ) (hi : i ≤ Last lam C) :
    physicalReadPathEnd i (Last lam C-i) = Last lam C :=
  (physicalReadPathEnd_eq_add ..).trans (Nat.add_sub_of_le hi)

def targetGatePastOfRetired (v lam : ℕ) (C : TargetCircuit)
    (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (Last lam C)) :
    targetGatePastKeys v lam C (Last lam C) :=
  cast (congrArg (targetGatePastKeys v lam C) (targetGatePastEnd_sub 0 (Nat.zero_le (Last lam C))))
    (targetGatePastAppend v lam C 0 (Last lam C) () p)

private def targetGatePastAppendEquiv (v lam : ℕ) (C : TargetCircuit) :
    ∀ i h, (targetGatePastKeys v lam C i × TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h) ≃
      targetGatePastKeys v lam C (physicalReadPathEnd i h)
  | _,0 => Equiv.prodPUnit _
  | i,h+1 =>
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans
      (targetGatePastAppendEquiv v lam C (i+1) h)

private theorem targetGatePastAppendEquiv_apply (v lam : ℕ) (C : TargetCircuit)
    (i h : ℕ) (past : targetGatePastKeys v lam C i) (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) i h) :
    targetGatePastAppendEquiv v lam C i h (past,p) = targetGatePastAppend v lam C i h past p := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => exact ih (i+1) (p.1,past) p.2

/-- Forward and accumulated representations of the retained original
pad tape have the same independent product law. -/
def targetGatePastOfRetiredEquiv (v lam : ℕ) (C : TargetCircuit) :
    TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (Last lam C) ≃ targetGatePastKeys v lam C (Last lam C) :=
  (Equiv.punitProd _).symm.trans
    ((targetGatePastAppendEquiv v lam C 0 (Last lam C)).trans
      (Equiv.cast (congrArg (targetGatePastKeys v lam C) (targetGatePastEnd_sub 0 (Nat.zero_le (Last lam C))))))

theorem targetGatePastOfRetiredEquiv_apply (v lam : ℕ) (C : TargetCircuit)
    (p : TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 (Last lam C)) :
    targetGatePastOfRetiredEquiv v lam C p = targetGatePastOfRetired v lam C p := by
  unfold targetGatePastOfRetiredEquiv targetGatePastOfRetired
  dsimp only [Equiv.trans_apply,Equiv.punitProd_symm_apply,Equiv.cast_apply]
  change cast _ (targetGatePastAppendEquiv v lam C 0 (Last lam C) ((),p)) = _
  rw [targetGatePastAppendEquiv_apply]

private noncomputable def TargetGatePadState.remainingPast {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C} {i : ℕ}
    (s : TargetGatePadState π split tracks b i) (hi : i ≤ Last lam C) : targetGatePastKeys v lam C (Last lam C) :=
  targetGatePastAfterSpent π split tracks b i _ s.past s.remaining.2 (targetGatePastEnd_sub i hi)

private theorem TargetGatePadState.remainingPast_advance {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (i : Fin (Last lam C)) (s : TargetGatePadState π split tracks b i) :
    s.remainingPast i.isLt.le = (s.advance i).remainingPast i.isLt := by
  let hLen := targetGateRemaining_succ i
  let st := s.advance i
  have hEnd : physicalReadPathEnd i ((Last lam C-(i.val+1))+1) = Last lam C :=
    targetGatePastEnd_sub (i.val+1) i.isLt
  have hClock := targetGatePastAfterSpent_cast π split tracks b i _ _ s.past s.remaining.2
    (targetGatePastEnd_sub i i.isLt.le) hEnd hLen
  unfold TargetGatePadState.remainingPast
  rw [hClock]
  have hSpent := congrArg Prod.snd (s.remaining_advance i)
  change cast (congrArg (targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) i.val) hLen) s.remaining.2 =
    ((s.cut i).2,st.remaining.2) at hSpent
  rw [hSpent]
  rfl

private theorem TargetGatePadState.remainingPast_final {v lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Positions v)} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (s : TargetGatePadState π split tracks b (Last lam C)) :
    s.remainingPast le_rfl = s.past := by
  exact targetGatePastAfterSpent_cast π split tracks b (Last lam C) _ 0 s.past s.remaining.2 _ rfl (Nat.sub_self _)

/-- The final original retired reference is fully determined by the
retired coordinates of the very same uniform measured-mask equivalence. -/
theorem targetGatePadStateAt_final_past {v lam : ℕ} {C : TargetCircuit} {π : Equiv.Perm (Positions v)}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {b : TargetPadRefinement lam C}
    (p : (Fin (Width lam C) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (Last lam C)) :
    let cut := targetCompiledGatePadCut π split tracks b
    let last := Last lam C
    let retired := (targetCompiledSpentPadReadEquiv π split tracks b (targetOriginalPadTapeEquiv cut 0 last p).2).2
    (targetGatePadStateAt π split tracks b p last le_rfl).past = targetGatePastOfRetired v lam C retired := by
  intro cut last retired
  have hMove (i : ℕ) (hi : i ≤ last) :
      (targetGatePadStateAt π split tracks b p i hi).remainingPast hi =
        (targetGatePadStateAt π split tracks b p 0 (Nat.zero_le last)).remainingPast (Nat.zero_le last) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let j : Fin last := ⟨i,hi⟩
      let s := targetGatePadStateAt π split tracks b p i j.isLt.le
      change (s.advance j).remainingPast j.isLt = _
      rw [← s.remainingPast_advance j]
      exact ih j.isLt.le
  rw [← TargetGatePadState.remainingPast_final, hMove last le_rfl]
  unfold TargetGatePadState.remainingPast targetGatePastAfterSpent targetGatePastOfRetired
  change cast _ (targetGatePastAppend v lam C 0 last ()
      (targetCompiledSpentRetired π split tracks b 0 last (targetOriginalPadTapeEquiv cut 0 last p).2)) = _
  unfold retired
  rw [targetCompiledSpentPadReadEquiv_retired]

end QSampVerif
