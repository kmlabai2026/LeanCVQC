import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPads

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)

theorem targetTerminalChronologicalEquivAt_add {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) :
    targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (Start lam C+j) (Nat.le_add_right ..) =
      targetChronologicalTerminalEquiv R hOut split tracks j := by
  unfold targetTerminalChronologicalEquivAt
  let B := targetChronologicalBasis v lam C R hOut split tracks
  let D := TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C hOut R)
  have h (q : ℕ) (hq : Start lam C+q = Start lam C+j) (e : q = j) :
      (Equiv.cast (congrArg B hq.symm)).trans
        ((targetChronologicalTerminalEquiv R hOut split tracks q).trans (Equiv.cast (congrArg D hq))) =
        targetChronologicalTerminalEquiv R hOut split tracks j := by
    subst q
    rfl
  exact h _ (Nat.add_sub_of_le (Nat.le_add_right ..)) (Nat.add_sub_cancel_left _ _)

/-- The terminal basis after the last compiled gate has the exact
delete chart at each original terminal read and on its survivor. -/
noncomputable def targetChronologicalTerminalReadChart {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length) :
    targetChronologicalBasis v lam C R hOut split tracks j ≃
      NativeMeasuredWord (targetReadPadWidth v lam C j) × targetChronologicalBasis v lam C R hOut split tracks (j+1) :=
  let E := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks j hj
  let F := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (j+1) (hj.trans (Nat.le_succ _))
  let D := targetTerminalDeleteChart v lam C (TargetTerminalGateReference v lam C hOut R) π j hj hj'
  E.trans (D.trans ((Equiv.refl _).prodCongr F.symm))

/-- On the actual chronological terminal basis the de-framed clear
matrix is literally the original permuted terminal basis change. -/
theorem targetChronologicalTerminalPrepare_apply {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin (Last lam C) → Fin 3 → Bool) (b : TargetPadRefinement lam C)
    (j : ℕ) (hj : Start lam C ≤ j) (hj' : j < Start lam C+C.outW.length)
    (φ : targetChronologicalBasis v lam C R hOut split tracks j → ℂ) :
    targetChronologicalPrepare R hOut split tracks selected (some (π,b)) j *ᵥ φ =
      φ ∘ (targetChronologicalTerminalReadChart R hOut π split tracks j hj hj').symm := by
  let a : Fin C.outW.length := ⟨j-Start lam C,by omega⟩
  have hAt : Start lam C+a.val = j := Nat.add_sub_of_le hj
  let B := targetChronologicalBasis v lam C R hOut split tracks
  have hRead (k : ℕ) (hEq : Start lam C+a.val = k) (hk : Start lam C ≤ k)
      (hk' : k < Start lam C+C.outW.length) (ψ : B k → ℂ) :
      targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k *ᵥ ψ =
        ψ ∘ (targetChronologicalTerminalReadChart R hOut π split tracks k hk hk').symm := by
    subst k
    let i := Fin.cast (targetTerminalWires_length lam C).symm a
    let r := TargetChronologicalRead.terminal (lam := lam) (C := C) i
    let Ref := TargetTerminalGateReference v lam C hOut R
    let k := Start lam C+a.val
    let E := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks k hk
    let F := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (k+1) (hk.trans (Nat.le_succ _))
    let M := targetTerminalDeleteMatrix v lam C Ref π k hk hk'
    let T := TargetTerminalDeleteBasis v lam C Ref
    have hE (n : ℕ) (hn : Start lam C ≤ n) (q : ℕ) (he : Start lam C+q = n) :
        targetTerminalChronologicalEquivAt (v := v) R hOut split tracks n hn =
          (Equiv.cast (congrArg B he.symm)).trans
          ((targetChronologicalTerminalEquiv R hOut split tracks q).trans (Equiv.cast (congrArg T he))) := by
      cases he
      exact targetTerminalChronologicalEquivAt_add R hOut split tracks q
    have hM : targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k =
        targetWindowMatrixMove rfl E F M := by
      rw [show targetChronologicalPrepare R hOut split tracks selected (some (π,b)) k =
        r.prepare R hOut split tracks selected (some (π,b)) from
        targetChronologicalPrepare_on R hOut split tracks selected (some (π,b)) r]
      change targetWindowMatrixMove rfl _ _ (targetTerminalDeleteMatrixAt v lam C Ref π k) = _
      rw [targetTerminalDeleteMatrixAt,dif_pos hk,dif_pos hk']
      unfold E F
      rw [targetTerminalChronologicalEquivAt_add, hE (k+1) (hk.trans (Nat.le_succ _)) (a.val+1) (Nat.add_assoc ..).symm]
      simp only [Equiv.trans_assoc,i,Fin.val_cast,M]
    rw [hM]
    change M.submatrix ((Equiv.refl _).prodCongr F) E *ᵥ ψ = _
    rw [Matrix.submatrix_mulVec_equiv,targetTerminalDeleteMatrix_apply]
    rfl
  exact hRead j hAt hj hj' φ

theorem targetChronologicalPad_terminalAt {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) (j : ℕ) (hj : Start lam C ≤ j) :
    targetChronologicalPad hOut π split tracks b T p j =
      targetTerminalChronologicalPad hOut T (targetGatePadStateAt π split tracks b p (Last lam C) le_rfl) j hj := by
  rcases hj.eq_or_lt with rfl | hAfter
  · let state := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
    let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl)
    let delete := targetTerminalGateBasis v lam C hOut R
    rw [targetChronologicalPad_gate hOut π split tracks b T p (Last lam C) le_rfl]
    unfold targetTerminalChronologicalPad
    have hAt := targetTerminalChronologicalEquivAt_add (v := v) (lam := lam) R hOut split tracks 0
    change targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (Start lam C) le_rfl =
      targetChronologicalTerminalEquiv R hOut split tracks 0 at hAt
    rw [hAt]
    let keys := padComponents (Positions v) ∘ state.live
    let outside := packetBankPadMatrix π (targetTerminalWorkKeys lam C hOut keys) ⊗ₖ
      targetGatePastPad π T (Last lam C) state.past
    let DeletePad := targetTerminalDeletePad (lam := lam) π (keys ∘ targetOutputSelection lam C hOut) outside (Start lam C)
    have hPad : (state.matrix T).submatrix delete.symm delete.symm = DeletePad :=
      targetTerminalGateBoundaryPad hOut π split tracks b T state.live state.future state.past
    change (state.matrix T).submatrix chart chart = DeletePad.submatrix (chart.trans delete) (chart.trans delete)
    rw [← hPad]
    ext x y
    change state.matrix T (chart x) (chart y) = state.matrix T (delete.symm (delete (chart x))) (delete.symm (delete (chart y)))
    rw [delete.symm_apply_apply,delete.symm_apply_apply]
  · exact targetChronologicalPad_terminal hOut π split tracks b T p j hAfter

/-- The chronological pad transport through the original final read
word consumes exactly the measured output masks of the final live pad. -/
theorem targetChronologicalTerminal_transport {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (T : Matrix R R ℂ) (p : OriginalTargetPadTape π split tracks b) :
    let state := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
    let P := targetChronologicalPad hOut π split tracks b T p
    let W := targetChronologicalPrepare (v := v) R hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    loadedPadTransportAlong (targetReadPadWidth v lam C) (targetChronologicalBasis v lam C R hOut split tracks) W U P P
      (Start lam C) C.outW.length (targetTerminalPadReadEquiv v lam C hOut state.live).1 := by
  intro state P W U
  rw [targetTerminalPadReadEquiv_table]
  apply loadedPadTransportAlong_table_dep
  intro i
  let k := Start lam C+i.val
  let Ref := TargetTerminalGateReference v lam C hOut R
  let keys := padComponents (Positions v) ∘ state.live
  let outside : Matrix Ref Ref ℂ := packetBankPadMatrix π (targetTerminalWorkKeys lam C hOut keys) ⊗ₖ
    targetGatePastPad π T (Last lam C) state.past
  let pp := targetTerminalDeletePad (lam := lam) π (keys ∘ targetOutputSelection lam C hOut) outside
  have hk : Start lam C ≤ k := Nat.le_add_right ..
  have hk' : k < Start lam C+C.outW.length := Nat.add_lt_add_left i.isLt _
  let E₀ := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks k hk
  let E₁ := targetTerminalChronologicalEquivAt (v := v) R hOut split tracks (k+1) (hk.trans (Nat.le_succ _))
  let ww := targetTerminalDeleteMatrix v lam C Ref (Equiv.refl _) k hk hk'
  let uu := targetTerminalDeleteMatrix v lam C Ref π k hk hk'
  let j := Fin.cast (targetTerminalWires_length lam C).symm i
  let r := TargetChronologicalRead.terminal (lam := lam) (C := C) j
  have hP₀ : P k = (pp k).submatrix E₀ E₀ := targetChronologicalPad_terminalAt hOut π split tracks b T p k hk
  have hP₁ : P (k+1) = (pp (k+1)).submatrix E₁ E₁ :=
    targetChronologicalPad_terminalAt hOut π split tracks b T p (k+1) (hk.trans (Nat.le_succ _))
  let AK := targetChronologicalBasis v lam C R hOut split tracks
  let DK := TargetTerminalDeleteBasis v lam C Ref
  have hE (n : ℕ) (hn : Start lam C ≤ n) (q : ℕ) (h : Start lam C+q = n) :
      targetTerminalChronologicalEquivAt (v := v) R hOut split tracks n hn =
        (Equiv.cast (congrArg AK h.symm)).trans
          ((targetChronologicalTerminalEquiv R hOut split tracks q).trans (Equiv.cast (congrArg DK h))) := by
    cases h
    exact targetTerminalChronologicalEquivAt_add R hOut split tracks q
  have hW : W k = targetWindowMatrixMove rfl E₀ E₁ ww := by
    rw [show W k = r.prepare R hOut split tracks (targetRefinedCCZMember b) none from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) none r]
    change targetWindowMatrixMove rfl _ _ (targetTerminalDeleteMatrixAt v lam C Ref (Equiv.refl _) k) = _
    rw [targetTerminalDeleteMatrixAt,dif_pos hk,dif_pos hk']
    unfold E₀ E₁
    rw [targetTerminalChronologicalEquivAt_add, hE (k+1) (hk.trans (Nat.le_succ _)) (i.val+1) (Nat.add_assoc ..).symm]
    simp only [Equiv.trans_assoc,j,Fin.val_cast,ww]
  have hU : U k = targetWindowMatrixMove rfl E₀ E₁ uu := by
    rw [show U k = r.prepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) from
      targetChronologicalPrepare_on R hOut split tracks (targetRefinedCCZMember b) (some (π,b)) r]
    change targetWindowMatrixMove rfl _ _ (targetTerminalDeleteMatrixAt v lam C Ref π k) = _
    rw [targetTerminalDeleteMatrixAt,dif_pos hk,dif_pos hk']
    unfold E₀ E₁
    rw [targetTerminalChronologicalEquivAt_add, hE (k+1) (hk.trans (Nat.le_succ _)) (i.val+1) (Nat.add_assoc ..).symm]
    simp only [Equiv.trans_assoc,j,Fin.val_cast,uu]
  let mask := targetTerminalDeleteMask v lam C (keys ∘ targetOutputSelection lam C hOut) k hk hk'
  have hCore : ww * pp k = (wordPadMatrix mask ⊗ₖ pp (k+1)) * uu :=
    targetTerminalDeletePad_transport π (keys ∘ targetOutputSelection lam C hOut) outside k hk hk'
  refine ⟨0,?_⟩
  rw [hW,hU,hP₀,hP₁]
  let width : 3*7^v = targetReadPadWidth v lam C k :=
    congrArg (targetRoundPadWidth v) (targetReadRound_terminal lam C j).symm
  let q := Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) width)
    ((useReportWord v).prodCongr (useReportWord v) (state.live (targetOutputSelection lam C hOut i)))
  have hMask : mask = q :=
    targetTerminalDeleteMask_at (lam := lam) (keys ∘ targetOutputSelection lam C hOut) i hk hk'
  have hCore' : ww * pp k = PauliBinary.sign 0 • ((wordPadMatrix mask ⊗ₖ pp (k+1)) * uu) := by
    simpa only [PauliBinary.sign_zero,one_smul] using hCore
  have hMoved := targetWindowMatrixMove_transport rfl E₀ E₁ ww uu (pp k) (pp (k+1)) mask 0 hCore'
  change targetWindowMatrixMove rfl E₀ E₁ ww * (pp k).submatrix E₀ E₀ =
    PauliBinary.sign 0 • ((wordPadMatrix q ⊗ₖ (pp (k+1)).submatrix E₁ E₁) * targetWindowMatrixMove rfl E₀ E₁ uu)
  rw [← hMask]
  exact hMoved

end QSampVerif
