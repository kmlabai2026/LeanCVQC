import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private abbrev Others (k : Fin (14*10)) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}

/-- Every spectator invocation carries its existing boundary pad,
independently of the currently addressed invocation and private workspace. -/
noncomputable def nativeUseLayerSpectatorPadMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    Matrix (NativeUseLayerSpectators v split tr k Ref) (NativeUseLayerSpectators v split tr k Ref) ℂ :=
  let Q := fun i => nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage k i)
    (1 : Matrix Unit Unit ℂ)
  (Matrix.of fun x y => ∏ j : Others k, Q j.1 (x j) (y j)) ⊗ₖ (1 : Matrix Ref Ref ℂ)

private theorem nativeUseBoundaryPadMatrix_cast {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) {s t : Fin 11} (h : s = t)
    (a c : NativeUseRegister v split tr s Unit) :
    let E := Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) h)
    nativeUseBoundaryPadMatrix v split tr π p b s (1 : Matrix Unit Unit ℂ) a c =
      nativeUseBoundaryPadMatrix v split tr π p b t (1 : Matrix Unit Unit ℂ) (E a) (E c) := by
  subst t
  rfl

private theorem nativeUseLayerOriginalPadMatrix_focus {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (n : ℕ) (s : Fin 11)
    (hs : nativeUseLayerStage n (nativeUseLayerAddress k).1 = s)
    (ho : ∀ j : Others k, nativeUseLayerStage n j.1 = nativeUseLayerStage k j.1)
    (E : NativeUseLayerRegister v split tr n Ref ≃
      NativeUseRegister v split tr s (NativeUseLayerSpectators v split tr k Ref))
    (he : ∀ a, let i := (nativeUseLayerAddress k).1
      let focus := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (a.1 i)
      let spectators := fun j : Others k =>
        (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (a.1 j.1)
      E a = (focus.1,focus.2.1,focus.2.2.1,spectators,a.2)) :
    let i := (nativeUseLayerAddress k).1
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b n =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
  ext a c
  let qa (j : Fin 14) := nativeUseBoundaryPadMatrix v split tr π (p j) (b j) (nativeUseLayerStage n j)
    (1 : Matrix Unit Unit ℂ) (a.1 j) (c.1 j)
  let sa := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (a.1 i)
  let sc := (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) hs)) (c.1 i)
  let ra := fun j : Others k => (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (a.1 j.1)
  let rc := fun j : Others k => (Equiv.cast (congrArg (fun x => NativeUseRegister v split tr x Unit) (ho j))) (c.1 j.1)
  change (∏ j, qa j) * (1 : Matrix Ref Ref ℂ) a.2 c.2 =
    nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T (E a) (E c)
  have ha : E a = (sa.1,sa.2.1,sa.2.2.1,ra,a.2) := he a
  have hc : E c = (sc.1,sc.2.1,sc.2.2.1,rc,c.2) := he c
  rw [ha,hc]
  have hProd : (∏ j, qa j) = qa i * ∏ j : Others k, qa j.1 := by
    rw [← Finset.mul_prod_erase Finset.univ qa (Finset.mem_univ i)]
    rw [Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (fun _ => by simp [i]) qa]
  rw [hProd]
  have hA : qa i = nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s (1 : Matrix Unit Unit ℂ) sa sc :=
    nativeUseBoundaryPadMatrix_cast split tr π (p i) (b i) hs (a.1 i) (c.1 i)
  have hR (j : Others k) : qa j.1 = nativeUseBoundaryPadMatrix v split tr π (p j.1) (b j.1)
      (nativeUseLayerStage k j.1) (1 : Matrix Unit Unit ℂ) (ra j) (rc j) :=
    nativeUseBoundaryPadMatrix_cast split tr π (p j.1) (b j.1) (ho j) (a.1 j.1) (c.1 j.1)
  rw [hA]
  simp only [T, nativeUseLayerSpectatorPadMatrix, nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply,
    Matrix.of_apply]
  simp_rw [hR]
  have hUnit : sa.2.2.2 = sc.2.2.2 := Subsingleton.elim _ _
  simp only [nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, mul_one]
  ring

/-- At the input of a global cut, all original pads factor through the actual
addressed invocation and the thirteen unchanged spectator registers. -/
theorem nativeUseLayerOriginalPadMatrix_focus_before {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2.castSucc
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    let E := nativeUseLayerInputEquiv v split tr Ref k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E :=
  nativeUseLayerOriginalPadMatrix_focus v split tr π p b k k _ (nativeUseLayerStage_before k)
    (fun _ => rfl) (nativeUseLayerInputEquiv v split tr Ref k) (fun _ => rfl)

/-- At the output of a global cut, only the addressed pad table advances.
The same thirteen spectator pad factors remain in the same placed basis. -/
theorem nativeUseLayerOriginalPadMatrix_focus_after {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2.succ
    let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1) =
      (nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s T).submatrix E E :=
  nativeUseLayerOriginalPadMatrix_focus v split tr π p b k (k.val+1) _ (nativeUseLayerStage_after k)
    (fun j => nativeUseLayerStage_other k j.1 j.2) (nativeUseLayerOutputEquiv v split tr Ref k) (fun _ => rfl)

end QSampVerif.CCZInjection
