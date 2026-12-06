import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformChart

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := NativeMeasuredWord 1
private abbrev Copy (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

private theorem undo_reference_from_chart {L B : Type*} [Fintype B]
    (enum : Fintype L) (E : L ≃ B) (V ρ : Matrix B B ℂ) (hV : V*ρ*Vᴴ = ρ)
    (U ρ₀ : Matrix L L ℂ) (hU : U = V.submatrix E E) (hρ : ρ₀ = ρ.submatrix E E) :
    let _ : Fintype L := enum
    U*ρ₀*Uᴴ = ρ₀ := by
  intro _
  rw [hU,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact congrArg (fun M : Matrix B B ℂ => M.submatrix E E) hV

private theorem horizontalPlacedUndo_live {rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (δ : ZMod 8) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalHorizontalPlacedUndo h S δ
    U * liveReference (Copy rows cols k) Ω * Uᴴ = liveReference (Copy rows cols k) Ω := by
  intro U
  let Rest := {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) //
    v ≠ mbqcOriginalHorizontalRight h} → Bool
  let live : Copy rows cols k ≃ W × Copy rows cols (k+1) := mbqcOriginalHorizontalSplitLive h
  let split : Copy rows cols (k+1) ≃ Bool × Rest := Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Bool
  let e : Copy rows cols k ≃ (Bool × Bool) × Rest := (live.trans ((Equiv.refl W).prodCongr split)).trans
    ((Equiv.prodAssoc W Bool Rest).symm.trans (nativeMBQCMeasuredPair.prodCongr (Equiv.refl Rest)))
  let E : MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × (Rest × S) :=
    ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc (Bool × Bool) Rest S))
  have hE : (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S)) = E := by
    unfold mbqcOriginalHorizontalInputChart
    rw [mbqcOriginalHorizontalSplitLive_chart h S]
    ext p : 1
    rfl
  let A := mbqcHorizontalKnownUndo δ
  let ρ := liveReference (Bool × Bool) (liveReference Rest Ω)
  let V : Matrix ((Bool × Bool) × (Rest × S)) ((Bool × Bool) × (Rest × S)) ℂ :=
    A ⊗ₖ (1 : Matrix (Rest × S) (Rest × S) ℂ)
  have hU : U = V.submatrix E E := by
    unfold U mbqcOriginalHorizontalPlacedUndo
    rw [hE]
    ext p q
    by_cases he : (E p).2 = (E q).2 <;>
      simp only [Matrix.submatrix_apply,V,A,Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false]
  have hρ : liveReference (Copy rows cols k) Ω = ρ.submatrix E E :=
    (mbqcLiveReference_regroup e Ω).symm
  have hV : V*ρ*Vᴴ = ρ := liveReference_unitary A (mbqcHorizontalKnownUndo_rightGram δ) (liveReference Rest Ω)
  exact undo_reference_from_chart (inferInstance : Fintype (MBQCOriginalCopyBasis rows cols S k))
    E V ρ hV U (liveReference (Copy rows cols k) Ω) hU hρ

private theorem verticalPlacedUndo_live {rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalVerticalPlacedUndo h S
    U * liveReference (Copy rows cols k) Ω * Uᴴ = liveReference (Copy rows cols k) Ω := by
  intro U
  let Vertex := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
  let top := mbqcOriginalVerticalEndpoints h 0
  have hNe : mbqcOriginalVerticalEndpoints h 1 ≠ top := by
    intro same
    have hRow := congrArg (fun a : Vertex => a.val.1.val) same
    change r+1 = r+0 at hRow
    omega
  let bottom : {u : Vertex // u ≠ top} := ⟨mbqcOriginalVerticalEndpoints h 1,hNe⟩
  let Rest := {v : {u : Vertex // u ≠ top} // v ≠ bottom} → Bool
  let e : Copy rows cols k ≃ (Bool × Bool) × Rest :=
    ((Equiv.prodUnique (Copy rows cols k) Unit).symm.trans (mbqcOriginalVerticalChart h Unit)).trans
      ((Equiv.refl (Bool × Bool)).prodCongr (Equiv.prodUnique Rest Unit))
  let E : MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × (Rest × S) :=
    ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc (Bool × Bool) Rest S))
  have hE : mbqcOriginalVerticalChart h S = E := by
    ext p : 1
    rfl
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ := controlled pauliZ
  have hA : A * Aᴴ = 1 := by
    apply mul_eq_one_comm.mp
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [A,controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]
  let ρ := liveReference (Bool × Bool) (liveReference Rest Ω)
  let V : Matrix ((Bool × Bool) × (Rest × S)) ((Bool × Bool) × (Rest × S)) ℂ :=
    A ⊗ₖ (1 : Matrix (Rest × S) (Rest × S) ℂ)
  have hU : U = V.submatrix E E := by
    unfold U mbqcOriginalVerticalPlacedUndo
    rw [hE]
    ext p q
    by_cases he : (E p).2 = (E q).2 <;>
      simp only [Matrix.submatrix_apply,V,A,Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false]
  have hρ : liveReference (Copy rows cols k) Ω = ρ.submatrix E E :=
    (mbqcLiveReference_regroup e Ω).symm
  have hV : V*ρ*Vᴴ = ρ := liveReference_unitary A hA (liveReference Rest Ω)
  exact undo_reference_from_chart (inferInstance : Fintype (MBQCOriginalCopyBasis rows cols S k))
    E V ρ hV U (liveReference (Copy rows cols k) Ω) hU hρ

/-- Every original graph inverse acts only on the live coordinates
and hence preserves their canonical reference beside arbitrary ancillae. -/
theorem mbqcOriginalCopyPlacedUndo_live {rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length) (angle : ℕ → ZMod 8)
    (correction : Fin rows → ZMod 4) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalCopyPlacedUndo rows cols S angle correction k
    U * liveReference (Copy rows cols k) Ω * Uᴴ = liveReference (Copy rows cols k) Ω := by
  intro U
  unfold U mbqcOriginalCopyPlacedUndo
  split
  · exact horizontalPlacedUndo_live _ _ Ω
  · exact verticalPlacedUndo_live _ Ω
  · rename_i h
    exact (Nat.not_le_of_gt hk (List.getElem?_eq_none_iff.mp h)).elim

end

end QSampVerif
