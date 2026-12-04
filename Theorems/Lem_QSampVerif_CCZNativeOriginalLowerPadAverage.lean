import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeInputPads
import Theorems.Lem_QSampVerif_ProtocolTargetPacketBankAverage

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Raw (v : ℕ) := Fin 14 → CCZGlobalPreparationLayout.UseBankReports v

/-- The 84 original retained lower packet keys, with the two original
controlled-output endpoints at their exact addresses. -/
def originalUseRetiredKeyEquiv (v : ℕ) : Lower v ≃ (Fin 14 × Fin 6 → Pad (Positions v)) :=
  let E : Fin 14 × (Fin 3 × Fin 2) ≃ Fin 14 × Fin 6 :=
    (Equiv.refl (Fin 14)).prodCongr finProdFinEquiv
  let a : Lower v ≃ (Fin 14 × (Fin 3 × Fin 2) → Report v × Report v) :=
    (Equiv.piCongrRight fun _ : Fin 14 => (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm
  a.trans (Equiv.arrowCongr E (padComponents (Positions v)))

theorem originalUseRetiredKeyEquiv_apply {v : ℕ} (p : Lower v) :
    originalUseRetiredKeyEquiv v p = nativeUseRetiredPacketPad v p := rfl

private theorem discardBankDensity_fibers {A L R : Type*} [Fintype L] [DecidableEq L]
    (E : A ≃ L × R) (ξ : A → ℂ) :
    let χ (i j : L) (x : A) := if (E x).1 = i then ξ (E.symm (j,(E x).2)) else 0
    (liveReference L (traceExtracted ((amplitudeDensity ξ).submatrix E.symm E.symm))).submatrix E E =
      (Fintype.card L : ℂ)⁻¹ • ∑ i : L, ∑ j : L, amplitudeDensity (χ i j) := by
  intro χ
  ext x y
  simp only [liveReference,traceExtracted,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.one_apply,smul_eq_mul]
  let a := (E x).1
  let b := (E y).1
  let f (j : L) := ξ (E.symm (j,(E x).2)) * star (ξ (E.symm (j,(E y).2)))
  let c := (Fintype.card L : ℂ)⁻¹
  change c * (if a = b then 1 else 0) * (∑ j, f j) = c * ∑ i, ∑ j,
    (if a = i then ξ (E.symm (j,(E x).2)) else 0) * star (if b = i then ξ (E.symm (j,(E y).2)) else 0)
  let t (i : L) := ∑ j, (if a = i then ξ (E.symm (j,(E x).2)) else 0) *
    star (if b = i then ξ (E.symm (j,(E y).2)) else 0)
  have ht : (∑ i, t i) = t a := by
    apply Finset.sum_eq_single
    · intro i _ hi
      simp only [t,Ne.symm hi,if_false,zero_mul,Finset.sum_const_zero]
    · simp
  change _ = c * ∑ i, t i
  rw [ht]
  by_cases h : a = b
  · simp only [h,t,if_true,mul_one,f]
  · simp only [h,t,Ne.symm h,if_false,if_true,star_zero,mul_zero,zero_mul,Finset.sum_const_zero]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Joint :=
  RegisterBasis v 78 × (P.OriginalNodeSyndromeSpectators node member × Raw v)

/-- Separate the original retired lower bank from the retained original
syndrome packets, untouched spectators and previously read raw words. -/
noncomputable def originalNodeSyndromeLowerBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ SyndromeRetiredBank v × P.Joint node member :=
  let E := ambientPacketBasis (P.syndromePlace node member)
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let s : RegisterBasis v 78 × P.OriginalNodeSyndromeResidual node member ≃ SyndromeRetiredBank v × P.Joint node member :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr R).trans s)

private theorem originalNodeSyndromeLowerPad_matrix
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : Lower v) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    P.originalNodeCompressedAmbientLowerPad node member split tr π p =
      (packetBankPadMatrix π (originalUseRetiredKeyEquiv v p) ⊗ₖ
        (1 : Matrix (P.Joint node member) (P.Joint node member) ℂ)).submatrix E E := by
  intro E
  let S := ambientPacketBasis (P.syndromePlace node member)
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  ext x y
  rw [originalUseRetiredKeyEquiv_apply]
  unfold originalNodeCompressedAmbientLowerPad originalNodeCompressedLowerPad
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  have hE (z : Qubits ambient) : E z = ((R (S z).2).1,(S z).1,(R (S z).2).2) := rfl
  rw [hE x,hE y]
  simp only [Matrix.one_apply,Prod.mk.injEq]
  by_cases hData : (S x).1 = (S y).1 <;> by_cases hRef : (R (S x).2).2 = (R (S y).2).2 <;>
    simp [S,R] at hData hRef <;> simp [S,R,hData,hRef]

/-- Averaging precisely the 84 independent original retained lower keys
depolarizes their own physical bank and preserves the entire carried
syndrome-and-reference marginal. -/
theorem originalNodeSyndromeLowerPad_average
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (ρ : Matrix (Qubits ambient) (Qubits ambient) ℂ) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π
    (Fintype.card (Lower v) : ℂ)⁻¹ • (∑ p : Lower v, L p * ρ * (L p)ᴴ) =
      (liveReference (SyndromeRetiredBank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
  intro E L
  simp only [L,P.originalNodeSyndromeLowerPad_matrix]
  exact packetBankPadMatrix_indexed_average_on π E (originalUseRetiredKeyEquiv v) ρ

/-- The exact original lower-pad average separates a fixed physical
lower basis label from the coherent plaintext fiber, with the original
syndrome packets, raw words and arbitrary joint reference carried. -/
theorem originalNodeSyndromeLowerPad_fibers
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π
    let χ (i j : SyndromeRetiredBank v) (x : Qubits ambient) :=
      if (E x).1 = i then ξ (E.symm (j,(E x).2)) else 0
    (Fintype.card (Lower v) : ℂ)⁻¹ • (∑ p : Lower v, L p * amplitudeDensity ξ * (L p)ᴴ) =
      (Fintype.card (SyndromeRetiredBank v) : ℂ)⁻¹ • ∑ i : SyndromeRetiredBank v,
        ∑ j : SyndromeRetiredBank v, amplitudeDensity (χ i j) := by
  intro E L χ
  rw [P.originalNodeSyndromeLowerPad_average]
  exact discardBankDensity_fibers E ξ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
