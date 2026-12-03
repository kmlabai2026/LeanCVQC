import Theorems.Lem_QSampVerif_CCZNativeLayerPadFocus
import Theorems.Lem_QSampVerif_CCZNativeClearFrames

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev GlobalWord (v : ℕ) (k : Fin (14*10)) := Word v (nativeUseLayerGroup k)
private abbrev LocalWord (v : ℕ) (k : Fin (14*10)) := Word v (nativeUseLayerGroup (nativeUseLayerAddress k).2)

private theorem cast_wordPadMatrix {v : ℕ} {g h : NativeUseGroup} (e : g = h)
    (p : Word v g × Word v g) :
    let Q := Equiv.cast (congrArg (Word v) e)
    (wordPadMatrix (Q p.1,Q p.2)).submatrix Q Q = wordPadMatrix p := by
  cases e
  rfl

/-- Scalar phases and pad mask coordinates are preserved by the dependent word
relabeling from the selected invocation's local cut to the global cut. -/
theorem nativeUseLayerWordPadMatrix_relabel (v : ℕ) (k : Fin (14*10))
    (p : GlobalWord v k × GlobalWord v k) :
    let Q := nativeUseLayerWordEquiv v k
    (wordPadMatrix (Q p.1,Q p.2)).submatrix Q Q = wordPadMatrix p :=
  cast_wordPadMatrix (nativeUseLayerGroup_eq_local k) p

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- A literal local pad transport equality lifts to the full layer with its
other thirteen invocation states and the original unmodified raw word. -/
theorem nativeUseLayerPadTransport_of_local {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (g : GlobalWord v k × GlobalWord v k)
    (hLocal : let i := (nativeUseLayerAddress k).1
      let s := (nativeUseLayerAddress k).2
      let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
      let Q := nativeUseLayerWordEquiv v k
      let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
      let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
      let W := nativeUsePlacedPrepare v split tr s
      let U := nativeUsePlacedDecodedPrepare v split tr π s (b i)
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U)) :
    let P₀ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k
    let P₁ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1)
    let W := nativeUseLayerPrepare (Ref := Ref) v split tr k
    let U := nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π k b
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ P₁) * U) := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let T := nativeUseLayerSpectatorPadMatrix (Ref := Ref) v split tr π p b k
  let Q := nativeUseLayerWordEquiv v k
  let P₀ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.castSucc T
  let P₁ := nativeUseBoundaryPadMatrix v split tr π (p i) (b i) s.succ T
  let W := nativeUsePlacedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr s
  let U := nativeUsePlacedDecodedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref) v split tr π s (b i)
  let src := nativeUseLayerInputEquiv v split tr Ref k
  let dst := nativeUseLayerOutputEquiv v split tr Ref k
  let row := Q.prodCongr dst
  let Pg₀ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b k
  let Pg₁ := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (k.val+1)
  obtain ⟨phase,h⟩ := hLocal
  refine ⟨phase,?_⟩
  have h₀ : Pg₀ = P₀.submatrix src src := nativeUseLayerOriginalPadMatrix_focus_before v split tr π p b k
  have h₁ : Pg₁ = P₁.submatrix dst dst := nativeUseLayerOriginalPadMatrix_focus_after v split tr π p b k
  have hp : (wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁).submatrix row row =
      wordPadMatrix g ⊗ₖ Pg₁ := by
    have hh := nativeUseLayerWordPadMatrix_relabel v k g
    change (wordPadMatrix (Q g.1,Q g.2)).submatrix Q Q = wordPadMatrix g at hh
    rw [h₁, ← hh]
    rfl
  change W.submatrix row src * Pg₀ =
    PauliBinary.sign phase • ((wordPadMatrix g ⊗ₖ Pg₁) * U.submatrix row src)
  calc
    _ = (W * P₀).submatrix row src := by
      rw [h₀]
      exact Matrix.submatrix_mul_equiv W P₀ row src src
    _ = PauliBinary.sign phase • (((wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) * U).submatrix row src) := by
      rw [h]
      rfl
    _ = _ := by
      rw [← Matrix.submatrix_mul_equiv (wordPadMatrix (Q g.1,Q g.2) ⊗ₖ P₁) U row row src, hp]

end QSampVerif.CCZInjection
