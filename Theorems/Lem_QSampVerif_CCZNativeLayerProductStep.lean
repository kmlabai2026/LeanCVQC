import Theorems.Lem_QSampVerif_CCZNativeDecodedReference
import Theorems.Lem_QSampVerif_CCZNativeLayerEntangledStep
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptFiber

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- Arbitrary per-invocation live amplitudes at a chronological cut,
including unrestricted components on a flagged bad invocation. -/
abbrev NativeUseLayerLocalAmplitudes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :=
  ∀ i : Fin 14, NativeUseRegister v split tr (nativeUseLayerStage k i) Unit → ℂ

/-- Product of the local invocation amplitudes with the retained reference.
Coherent sums of these products give arbitrary entangled logical inputs. -/
noncomputable def nativeUseLayerProductState {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ)
    (x : NativeUseLayerRegister v split tr k Ref) : ℂ :=
  (∏ i, z i (x.1 i)) * aux x.2

private theorem prod_at (i : Fin 14) (g : Fin 14 → ℂ) :
    (∏ j, g j) = g i * ∏ j : {j : Fin 14 // j ≠ i}, g j.1 := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (g i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) g)

private noncomputable def currentInput {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tr : Fin 4 ≃ Bool × Fin 2} {k : Fin (14*10)} (z : NativeUseLayerLocalAmplitudes v split tr k) :
    P v split tr (nativeUseLayerAddress k).2.castSucc → ℂ :=
  z (nativeUseLayerAddress k).1 ∘ cast
    (congrArg (P v split tr) (nativeUseLayerStage_before k).symm)

/-- At one physical cut the selected invocation follows its actual
decoded row. Each other invocation is only reindexed in the same state. -/
noncomputable def nativeUseLayerProductAdvance (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : W v k) :
    NativeUseLayerLocalAmplitudes v split tr (k.val+1) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let F := measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ currentInput z)
  fun j x =>
    if hj : j = i then
      F (cast (congrArg (P v split tr) ((congrArg (nativeUseLayerStage (k.val+1)) hj).trans
        (nativeUseLayerStage_after k))) x)
    else z j (cast (congrArg (P v split tr) (nativeUseLayerStage_other k j hj)) x)

private theorem productInput_focus {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let f (r : NativeUseLayerSpectators v split tr k Ref) := (∏ j : {j : Fin 14 // j ≠ i}, z j.1 (r.1 j)) * aux r.2
    nativeUseLayerProductState v split tr k z aux ∘ D.symm =
      fun y => f y.2.2.2 * currentInput z (nativeUseMapRef v split tr s.castSucc (fun _ => ()) y) := by
  dsimp only
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let i := (nativeUseLayerAddress k).1
  funext y
  obtain ⟨x,rfl⟩ := D.surjective y
  change nativeUseLayerProductState v split tr k z aux (D.symm (D x)) = _
  rw [Equiv.symm_apply_apply]
  have h := nativeUseLayerInputEquiv_focus_apply v split tr k x
  dsimp only at h
  rw [h]
  let rt := cast (congrArg (P v split tr) (nativeUseLayerStage_before k)) (x.1 i)
  have hUndo : cast (congrArg (P v split tr) (nativeUseLayerStage_before k).symm) rt = x.1 i :=
    (Equiv.cast (congrArg (P v split tr) (nativeUseLayerStage_before k))).symm_apply_apply _
  have hCurrent : currentInput z (rt.1,rt.2.1,rt.2.2.1,()) = z i (x.1 i) := by
    have hEta : (rt.1,rt.2.1,rt.2.2.1,()) = rt := by
      rcases rt with ⟨a,b,c,⟨⟩⟩
      rfl
    exact (congrArg (currentInput z) hEta).trans (congrArg (z i) hUndo)
  change (∏ j, z j (x.1 j)) * aux x.2 =
    ((∏ j : {j : Fin 14 // j ≠ i}, z j.1 (x.1 j.1)) * aux x.2) *
      currentInput z (rt.1,rt.2.1,rt.2.2.1,())
  rw [hCurrent,prod_at i]
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

set_option maxHeartbeats 1600000 in
/-- One actual decoded native row is the exact tensor product of its
selected invocation's arbitrary row and unchanged spectator amplitudes. -/
theorem nativeUseLayerDecodedRead_product {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) (w : W v k) :
    measuredWordSlice w *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseLayerProductState v split tr k z aux) =
      nativeUseLayerProductState v split tr (k.val+1) (nativeUseLayerProductAdvance v split tr π b k z w) aux := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let G := NativeUseLayerSpectators v split tr k Ref
  let f (r : G) := (∏ j : {j : Fin 14 // j ≠ i}, z j.1 (r.1 j)) * aux r.2
  let F := measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ currentInput z)
  let next := nativeUseLayerProductAdvance v split tr π b k z w
  funext x
  rw [nativeUseLayerDecodedPrepare_slice_apply,productInput_focus]
  have h := nativeUsePlacedDecodedRead_mulRef v split tr π (b i) s (fun _ : G => ()) f (currentInput z)
    (nativeUseLayerWordEquiv v k w) (E x)
  dsimp only at h
  refine h.trans ?_
  have hOut := nativeUseLayerOutputEquiv_focus_apply v split tr k x
  dsimp only at hOut
  change f (E x).2.2.2 * F (nativeUseMapRef v split tr s.succ (fun _ : G => ()) (E x)) =
    (∏ j, next j (x.1 j)) * aux x.2
  rw [hOut,prod_at i]
  let back (j : {j : Fin 14 // j ≠ i}) :=
    cast (congrArg (P v split tr) (nativeUseLayerStage_other k j.1 j.2)) (x.1 j.1)
  let here := cast (congrArg (P v split tr) (nativeUseLayerStage_after k)) (x.1 i)
  have hNow : next i (x.1 i) = F here := by
    unfold next nativeUseLayerProductAdvance
    rw [dif_pos (show i = (nativeUseLayerAddress k).1 from rfl)]
  have hOther (j : {j : Fin 14 // j ≠ i}) : next j.1 (x.1 j.1) = z j.1 (back j) := by
    unfold next nativeUseLayerProductAdvance
    rw [dif_neg j.2]
  have hHere : nativeUseMapRef v split tr s.succ (fun _ : G => ())
      (here.1,here.2.1,here.2.2.1,(back,x.2)) = here := by
    rcases here with ⟨u,w,q,⟨⟩⟩
    rfl
  change ((∏ j : {j : Fin 14 // j ≠ i}, z j.1 (back j)) * aux x.2) *
      F (nativeUseMapRef v split tr s.succ (fun _ : G => ()) (here.1,here.2.1,here.2.2.1,back,x.2)) =
    (next i (x.1 i) * ∏ j : {j : Fin 14 // j ≠ i}, next j.1 (x.1 j.1)) * aux x.2
  rw [hHere,hNow]
  simp only [hOther]
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

end QSampVerif.CCZInjection
