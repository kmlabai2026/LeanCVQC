import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromePads
import Theorems.Lem_QSampVerif_TriorthogonalSyndromePacketPads

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private theorem identityTensor_syndromeFiber {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R]
    (F : Matrix R R ℂ) (ξ : B × R → ℂ) (b : B) (r : R) :
    (((1 : Matrix B B ℂ) ⊗ₖ F) *ᵥ ξ) (b,r) = (F *ᵥ (fun s => ξ (b,s))) r := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single b]
  · simp only [if_true,one_mul]
  · intro j _ hj
    simp only [Ne.symm hj,if_false,zero_mul,Finset.sum_const_zero]
  · simp

private theorem middleIdentityTensor_mulVec {A B R : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (M : Matrix A A ℂ) (F : Matrix R R ℂ) (ξ : B → ℂ) (D : A → R → ℂ)
    (a : A) (b : B) (r : R) :
    (((M ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F) *ᵥ (fun x => ξ x.1.2 * D x.1.1 x.2)) ((a,b),r) =
      (F *ᵥ (fun s => ξ b * (M *ᵥ fun u => D u s) a)) r := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun s u => F r s * (ξ b * (M a u * D u s)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single b]
  · simp only [if_true,mul_one]
    apply Finset.sum_congr rfl
    intro s _
    ac_rfl
  · intro t _ ht
    simp only [Ne.symm ht,if_false,mul_zero,zero_mul,Finset.sum_const_zero]
  · simp

private theorem tensorSyndromeData_multiply {v : ℕ} {B R : Type*}
    [Fintype B] [DecidableEq B] [Fintype R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (F : Matrix R R ℂ)
    (A : B → ℂ) (D : RegisterBasis v 42 → R → ℂ) (a : RegisterBasis v 42) (b : B) (r : R) :
    (((packetBankPadMatrix π k ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F) *ᵥ
      (fun x => A x.1.2 * D x.1.1 x.2)) ((a,b),r) =
    (F *ᵥ (fun s => A b * applyRegisterPads π k D a s)) r := by
  refine (middleIdentityTensor_mulVec (packetBankPadMatrix π k) F A D a b r).trans ?_
  congr 1
  funext s
  exact congrArg (A b * ·) (packetBankPadMatrix_mulVec π k (fun x => D x s) a)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- The syndrome packets already supplied at the original native use
boundary have their own original trap order and pad keys. -/
noncomputable def originalSyndromePaddedAux {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : AuxKey v) (A : Aux v) : Aux v :=
  (fun j c => encrypt π (k.1 j c) (A.1 j c),fun j c => encrypt π (k.2 j c) (A.2 j c))

/-- The ambient operator for precisely the lower use pads, leaving all
original syndrome packet coordinates unchanged. -/
noncomputable def originalNodeCompressedAmbientLowerPad
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (d : Lower v) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let C := ambientPacketBasis (P.syndromePlace node member)
  ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      P.originalNodeCompressedLowerPad node member split tr π d).submatrix C C

/-- Move the original use terminal frame to the true syndrome input.
The independent syndrome auxiliary pads join the live data pads, and
the retired lower pads remain a single fixed physical reference operator. -/
theorem originalNodeCompressedTerminalPad_mulVec
    [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : Live v) (d : Lower v) (k : AuxKey v)
    (D : RegisterBasis v 42 → P.Ref node member → ℂ) (A : Aux v) :
    let place := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let T := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π l d
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π d
    let p := interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v l) k
    let ξ := ambientPacketState place (syndromeReadProduct D (originalSyndromePaddedAux π k A))
    let η := ambientPacketState place (applyRegisterPads π p (syndromeReadProduct D A))
    ((T ⊗ₖ (1 : Matrix (Raw v) (Raw v) ℂ)).submatrix E E) *ᵥ ξ = L *ᵥ η := by
  intro place E T L p ξ η
  let S := ambientPacketBasis place
  let B := syndromeRegisterBasis (Report v)
  let C := S.trans (B.prodCongr (Equiv.refl (P.Ref node member)))
  let R := P.originalNodeCompressedLowerPad node member split tr π d
  let M := (packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ (1 : Matrix (Check v) (Check v) ℂ)) ⊗ₖ R
  let N := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ R
  let A' := originalSyndromePaddedAux π k A
  let α (b : Check v) := (∏ j : Fin 3, ∏ c : Fin 9, A'.1 j c (b.2 j c) ()) *
    ∏ j : Fin 3, ∏ c : Fin 3, A'.2 j c (b.1 j c) ()
  have hξ : ξ ∘ C.symm = fun x => α x.1.2 * D x.1.1 x.2 := by
    funext x
    change α (C (C.symm x)).1.2 * D (C (C.symm x)).1.1 (C (C.symm x)).2 = _
    rw [Equiv.apply_symm_apply]
  have hη : η ∘ S.symm = fun x => α (B x.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B x.1).1 x.2 := by
    funext x
    change applyRegisterPads π p (syndromeReadProduct D A) (S (S.symm x)).1 (S (S.symm x)).2 = _
    rw [Equiv.apply_symm_apply,applyRegisterPads_syndromeReadProduct]
    have hData : syndromeDataKeys p = nativeUseLayerSyndromeKeys v l := by
      unfold p interleaveSyndromeKeys syndromeDataKeys
      rw [Equiv.apply_symm_apply]
    have hAux : syndromeReportKeys p = k := by
      unfold p interleaveSyndromeKeys syndromeReportKeys
      rw [Equiv.apply_symm_apply]
    rw [hData,hAux]
    rfl
  rw [P.originalNodeCompressedTerminalPad_syndrome]
  change M.submatrix C C *ᵥ ξ = N.submatrix S S *ᵥ η
  rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv,hξ,hη]
  funext x
  change (M *ᵥ (fun y => α y.1.2 * D y.1.1 y.2)) (C x) =
    (N *ᵥ (fun y => α (B y.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B y.1).1 y.2)) (S x)
  let z := B (S x).1
  let r := (S x).2
  change (M *ᵥ (fun y => α y.1.2 * D y.1.1 y.2)) ((z.1,z.2),r) =
    (N *ᵥ (fun y => α (B y.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B y.1).1 y.2)) ((S x).1,r)
  unfold M N
  rw [tensorSyndromeData_multiply,identityTensor_syndromeFiber]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
