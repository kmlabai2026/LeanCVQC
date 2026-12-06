import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedWordPads

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation PauliBinary
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Letter := ZMod 2 × ZMod 2

/-- Product of carried row-word columns on an equivalent physical row order. -/
def mbqcOriginalTerminalLeafProduct {J A S : Type*} [Fintype J] (width : J → ℕ)
    (rows : (Σ j, Fin (width j)) → A) (columns : ∀ j, Word (width j) → ℂ)
    (η : S → ℂ) (z : (A → Bool) × S) : ℂ :=
  (∏ j, columns j ((bitsEquiv _).symm (fun r => z.1 (rows ⟨j,r⟩)))) * η z.2

/-- Collect the physical terminal row pads on each leaf word. -/
def mbqcOriginalTerminalPaddedColumns {J A : Type*} (width : J → ℕ)
    (rows : (Σ j, Fin (width j)) → A) (p : A → Letter) (columns : ∀ j, Word (width j) → ℂ) :
    ∀ j, Word (width j) → ℂ :=
  fun j => wordPadMatrix ((fun r => (p (rows ⟨j,r⟩)).1), (fun r => (p (rows ⟨j,r⟩)).2)) *ᵥ columns j

/-- Apply the physical row pads to each carried word column. -/
theorem mbqcOriginalTerminalLeafProduct_pad {J A S : Type*} [Fintype J] [Fintype A] [Fintype S] [DecidableEq S]
    [Fintype (A → Bool)]
    (width : J → ℕ) (rows : (Σ j, Fin (width j)) ≃ A)
    (p : A → Letter) (aux : Matrix S S ℂ) (columns : ∀ j, Word (width j) → ℂ) (η : S → ℂ) :
    let padded := mbqcOriginalTerminalPaddedColumns width rows p columns
    mbqcOriginalTerminalBankPauli p aux *ᵥ mbqcOriginalTerminalLeafProduct width rows columns η =
      mbqcOriginalTerminalLeafProduct width rows padded (aux *ᵥ η) := by
  intro padded
  let B := Σ j, Fin (width j)
  let E := (Equiv.arrowCongr rows (Equiv.refl Bool)).prodCongr (Equiv.refl S)
  let D := mbqcOriginalTerminalBankPauli p aux
  have hD : D.submatrix E E = mbqcOriginalTerminalBankPauli (p ∘ rows) aux := by
    ext ⟨a,s⟩ ⟨b,t⟩
    simp only [D,mbqcOriginalTerminalBankPauli,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,rowTensor,Matrix.of_apply]
    let value (r : A) := (pauliX ^ (p r).1.val * pauliZ ^ (p r).2.val) (a (rows.symm r)) (b (rows.symm r))
    change (∏ r, value r) * aux s t =
      (∏ r : B, (pauliX ^ (p (rows r)).1.val * pauliZ ^ (p (rows r)).2.val) (a r) (b r)) * aux s t
    rw [← rows.prod_comp value]
    simp only [value,Equiv.symm_apply_apply]
    rfl
  let φ := mbqcOriginalTerminalLeafProduct width rows columns η
  let θ := mbqcOriginalTerminalLeafProduct width rows padded (aux *ᵥ η)
  have hPullback (F : ∀ j, Word (width j) → ℂ) (ξ : S → ℂ) :
      mbqcOriginalTerminalLeafProduct width rows F ξ ∘ E = mbqcOriginalTerminalLeafProduct width id F ξ := by
    funext z
    have hBit (r : B) : (E z).1 (rows r) = z.1 r := congrArg z.1 (rows.symm_apply_apply r)
    change (∏ j, F j ((bitsEquiv _).symm (fun r => (E z).1 (rows ⟨j,r⟩)))) * ξ (E z).2 =
      (∏ j, F j ((bitsEquiv _).symm (fun r => id z.1 ⟨j,r⟩))) * ξ z.2
    simp only [hBit,id_eq]
    rfl
  have hMul := Matrix.submatrix_mulVec_equiv D (φ ∘ E) E E
  have hComp : (φ ∘ E) ∘ E.symm = φ := funext fun y => congrArg φ (E.apply_symm_apply y)
  rw [hD,hComp] at hMul
  have hInput : φ ∘ E = mbqcOriginalTerminalLeafProduct width id columns η := hPullback columns η
  have hResult : θ ∘ E = mbqcOriginalTerminalLeafProduct width id padded (aux *ᵥ η) := hPullback padded (aux *ᵥ η)
  rw [hInput] at hMul
  funext z
  obtain ⟨x,rfl⟩ := E.surjective z
  have hLeaf : (mbqcOriginalTerminalBankPauli (p ∘ rows) aux *ᵥ
      mbqcOriginalTerminalLeafProduct width id columns η) x =
      mbqcOriginalTerminalLeafProduct width id padded (aux *ᵥ η) x :=
    mbqcOriginalTerminalBankPauli_leafColumns width (p ∘ rows) aux columns η x
  exact (congrFun hMul x).symm.trans (hLeaf.trans (congrFun hResult x).symm)

/-- The leaf chart in its native dependent-sum row order. -/
theorem mbqcOriginalTerminalLeafProduct_pad_id {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
    (width : J → ℕ) [Fintype ((Σ j, Fin (width j)) → Bool)]
    (p : (Σ j, Fin (width j)) → Letter) (aux : Matrix S S ℂ)
    (columns : ∀ j, Word (width j) → ℂ) (η : S → ℂ) :
    mbqcOriginalTerminalBankPauli p aux *ᵥ mbqcOriginalTerminalLeafProduct width id columns η =
      mbqcOriginalTerminalLeafProduct width id (mbqcOriginalTerminalPaddedColumns width id p columns) (aux *ᵥ η) := by
  simpa only [Equiv.coe_refl] using mbqcOriginalTerminalLeafProduct_pad width (Equiv.refl _) p aux columns η

end

end QSampVerif
