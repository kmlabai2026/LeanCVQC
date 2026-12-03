import Theorems.Lem_QSampVerif_CCZNativeAllRefinementMass
import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The accepted words for a fixed complete refinement of one native
invocation. The word is the actual unshifted word of the private decoder. -/
noncomputable def nativeUseBareAccept (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (k : ℕ) (_ : W v k) : Finset (W v k) :=
  Finset.univ.filter (fun w => nativeUseDecodeWord v π (nativeUseLayerGroup k) w =
    some (nativeUseLabel b (nativeUseLayerGroup k)))

/-- Chronological compatible words of one invocation, with each native
read retaining its own width and exact strict decoder fiber. -/
abbrev NativeUseBareBranchWords (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (k h : ℕ) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (fun _ => 0) (nativeUseBareAccept v π b) k h

/-- The matrix of one fixed accepted native invocation trajectory,
retaining all working, retired and arbitrary reference coordinates. -/
noncomputable def nativeUseBareBranchMatrix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, W v k) :
    (k h : ℕ) → k+h ≤ 10 → NativeUseBareBranchWords v π b k h →
    Matrix (NativeUseBareTime v (physicalReadPathEnd k h) Ref) (NativeUseBareTime v k Ref) ℂ
  | k, 0, _, _ => (1 : Matrix (NativeUseBareTime v k Ref) (NativeUseBareTime v k Ref) ℂ)
  | k, h+1, hk, y =>
    let j : Fin 10 := ⟨k,by omega⟩
    let P := nativeUseBarePrepareAt (Ref := Ref) v split tr π b j
    let F := nativeUseBareCorrectionAt (Ref := Ref) v split tr b j
    let R := measuredWordSlice (A := NativeUseBareTime v (k+1) Ref) ((y.1 : W v k)+mask k)
    nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 * (F * (R * P))

/-- The explicit matrix rows reproduce the exact adaptive under-pad
instrument, with no extra normalization of any accepted branch. -/
theorem nativeUseBareBranchMatrix_sum_effect {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, W v k)
    (effect : ∀ k, (NativeUseBareTime v k Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h ≤ 10) (ψ : NativeUseBareTime v k Ref → ℂ) :
    (∑ y : NativeUseBareBranchWords v π b k h,
      effect (physicalReadPathEnd k h) (nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ ψ)) =
      nativeUseBareFixedMass v split tr π b mask effect k h hK ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect k ((1 : Matrix (NativeUseBareTime v k Ref) _ ℂ) *ᵥ ψ)) = effect k ψ
    simp
  | succ h ih =>
    let j : Fin 10 := ⟨k,by omega⟩
    let Y := ↥(nativeUseBareAccept v π b k 0)
    let Z := NativeUseBareBranchWords v π b (k+1) h
    let ψ' (w : W v k) := nativeUseBareCorrectionAt v split tr b j *ᵥ
      (measuredWordSlice (w+mask k) *ᵥ (nativeUseBarePrepareAt v split tr π b j *ᵥ ψ))
    let value (p : Y × Z) := effect (physicalReadPathEnd (k+1) h)
      (nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) p.2 *ᵥ ψ' p.1)
    have hApply (p : Y × Z) :
        effect (physicalReadPathEnd k (h+1))
          (nativeUseBareBranchMatrix v split tr π b mask k (h+1) hK p *ᵥ ψ) = value p := by
      unfold nativeUseBareBranchMatrix value ψ'
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      rfl
    change (∑ p : Y × Z, effect (physicalReadPathEnd k (h+1))
      (nativeUseBareBranchMatrix v split tr π b mask k (h+1) hK p *ᵥ ψ)) = _
    simp only [hApply]
    rw [Fintype.sum_prod_type]
    have hTail (w : Y) : (∑ y : Z, value (w,y)) =
        nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega) (ψ' w) :=
      ih (k+1) (by omega) (ψ' w)
    simp only [hTail]
    let term (w : W v k) := nativeUseBareFixedMass v split tr π b mask effect (k+1) h (by omega) (ψ' w)
    change (∑ w : ↥(nativeUseBareAccept v π b k 0), term w.val) = _
    rw [Finset.sum_coe_sort (nativeUseBareAccept v π b k 0) term]
    unfold nativeUseBareAccept
    rw [Finset.sum_filter, nativeUseBareFixedMass]

/-- Sum of actual accepted branch weights at fixed physical flip masks.
The flagged input and any original reference are completely arbitrary. -/
theorem nativeUseBareBranchMatrix_total_mass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ k, W v k) (ψ : NativeUseBareTime v 0 Ref → ℂ) :
    (∑ b : UseDecodedRecord, ∑ y : NativeUseBareBranchWords v π b 0 10,
      nativePlainMass (nativeUseBareBranchMatrix v split tr π b mask 0 10 (by decide) y *ᵥ ψ)) ≤
      nativePlainMass ψ := by
  simp only [nativeUseBareBranchMatrix_sum_effect (effect := fun _ => nativePlainMass)]
  exact nativeUseBareFixedMass_total_le v split tr π mask (fun _ => nativePlainMass) (fun _ _ => le_rfl) ψ

private theorem nativePlainMass_dotProduct {A : Type*} [Fintype A] (x : A → ℂ) :
    star x ⬝ᵥ x = (nativePlainMass x : ℂ) := by
  rw [nativePlainMass,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (x i) * x i = _
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem finiteKraus_le_of_mass {A B J : Type*} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A]
    (K : J → Matrix B A ℂ) (h : ∀ x, (∑ j, nativePlainMass (K j *ᵥ x)) ≤ nativePlainMass x) :
    (∑ j, (K j)ᴴ * K j) ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - ∑ j, (K j)ᴴ * K j)ᴴ = _
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · intro x
    have hj (j : J) : star x ⬝ᵥ (((K j)ᴴ * K j) *ᵥ x) = (nativePlainMass (K j *ᵥ x) : ℂ) := by
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,nativePlainMass_dotProduct]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Matrix.sum_mulVec,dotProduct_sum,
      nativePlainMass_dotProduct]
    simp only [hj,← Complex.ofReal_sum,← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (h x))

/-- The complete family of the exact accepted matrices is a
trace-nonincreasing instrument for every fixed physical shift table. -/
theorem nativeUseBareBranchMatrix_kraus {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (mask : ∀ k, W v k) :
    let J := (b : UseDecodedRecord) × NativeUseBareBranchWords v π b 0 10
    let K (z : J) := nativeUseBareBranchMatrix (Ref := Ref) v split tr π z.1 mask 0 10 (by decide) z.2
    (∑ j : J, (K j)ᴴ * K j) ≤ 1 := by
  dsimp only
  apply finiteKraus_le_of_mass
  intro x
  rw [Fintype.sum_sigma]
  exact nativeUseBareBranchMatrix_total_mass_le v split tr π mask x

end QSampVerif.CCZInjection
