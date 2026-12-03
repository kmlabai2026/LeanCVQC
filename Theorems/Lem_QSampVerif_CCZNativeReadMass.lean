import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget
import Theorems.Lem_QSampVerif_CCZNativeUseIsometry
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptFiber

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Orienting the measured word by the secret permutation preserves
both unitary identities of the actual literal placed gadget circuit. -/
theorem nativeUsePlacedClearPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
    Cᴴ * C = 1 ∧ C * Cᴴ = 1 := by
  exact nativeUseUnitary_submatrix (nativeUsePlacedPrepare v split tr s)
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _))
    (Equiv.refl _) (nativeUsePlacedPrepare_unitary v split tr s (Ref := Ref))

/-- The actual decoder's placed survivor correction, including the
retired lower packet frame and the copied reference, is unitary. -/
theorem nativeUseOutputFrameMatrix_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    F * Fᴴ = 1 := by
  dsimp only [nativeUseOutputFrameMatrix]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, packetBankPadMatrix_mul_conjTranspose, Matrix.one_kronecker_one]

/-- Conditional correction based on the decoded read preserves the mass
of each shifted physical row for arbitrary loaded ciphertext. -/
theorem nativeUsePlacedDecoded_rowMass {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (y : W v s)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    nativePlainMass (measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ)) =
      nativePlainMass (measuredWordSlice y *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ)) := by
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let P := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let Q := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  have hSlice : T*Q = Fᴴ * (T*P) := nativeUsePlacedDecodedPrepare_slice v split tr π s b y
  change nativePlainMass (T *ᵥ (Q *ᵥ ψ)) = nativePlainMass (T *ᵥ (P *ᵥ ψ))
  rw [Matrix.mulVec_mulVec, hSlice, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hF : (Fᴴ)ᴴ * Fᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact nativeUseOutputFrameMatrix_unitary v split tr b s
  exact nativePlainMass_isometry Fᴴ hF _

/-- For any causal rule interpreting the saved word as a decoded record,
including strict rejection, one exact placed cut is trace-nonincreasing
for arbitrary recovered flip masks and arbitrary joint incoming state. -/
theorem nativeUsePlacedDecoded_rowsMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (q : W v s)
    (decode : W v s → Option UseDecodedRecord)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    (∑ w : W v s, (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ)))) ≤
      nativePlainMass ψ := by
  let U := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  have hU : Uᴴ * U = 1 := (nativeUsePlacedClearPrepare_unitary v split tr π s (Ref := Ref)).1
  rw [← nativePlainMass_isometry U hU ψ, ← nativePlainMass_rows U ψ q]
  apply Finset.sum_le_sum
  intro w _
  cases decode w with
  | none =>
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  | some b =>
    exact (nativeUsePlacedDecoded_rowMass v split tr π b s (w+q) ψ).le

private theorem nativePlainMass_reindex {A B : Type*} [Fintype A] [Fintype B]
    (E : A ≃ B) (ψ : B → ℂ) : nativePlainMass (ψ ∘ E) = nativePlainMass ψ := by
  exact Equiv.sum_comp E (fun x => ‖ψ x‖ ^ 2)

private noncomputable instance {Ref : Type*} [Fintype Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- The scalar bound from the actual placed cut holds unchanged on the
original fourteen-invocation layout, with all other active invocations
and the external workspace coherently retained. -/
theorem nativeUseLayerDecoded_rowsMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10))
    (q : Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
    (decode : (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) → Option (Fin 14 → UseDecodedRecord))
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ) :
    (∑ w, (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ)))) ≤
      nativePlainMass ψ := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerOutputEquiv v split tr Ref k
  let E := nativeUseLayerWordEquiv v k
  let χ := ψ ∘ D.symm
  let dec (w : W v s) := (decode (E.symm w)).map (fun x => x i)
  let K (w : W v s) := (dec w).elim 0 (fun b => nativePlainMass
    (measuredWordSlice (w+E q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ χ)))
  have hEntry (w : Fin (nativeUseLayerGroupWidth v k) → ZMod 2) :
      (decode w).elim 0
      (fun b => nativePlainMass (measuredWordSlice (w+q) *ᵥ
        (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ))) = K (E w) := by
    unfold K dec
    rw [Equiv.symm_apply_apply]
    cases decode w with
    | none => rfl
    | some b =>
      have he : measuredWordSlice (w+q) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ) =
          (measuredWordSlice (E w + E q) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ χ)) ∘ C := by
        funext x
        have hh := nativeUseLayerDecodedPrepare_slice_apply v split tr π k b ψ (w+q) x
        dsimp only at hh
        rw [nativeUseLayerWordEquiv_shift] at hh
        exact hh
      change nativePlainMass (measuredWordSlice (w+q) *ᵥ
        (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ)) = _
      rw [he, nativePlainMass_reindex]
      rfl
  simp only [hEntry]
  exact (Equiv.sum_comp E K).trans_le
    ((nativeUsePlacedDecoded_rowsMass_le v split tr π s (E q) dec χ).trans_eq (nativePlainMass_reindex D.symm ψ))

end QSampVerif.CCZInjection
