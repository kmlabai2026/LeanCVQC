import Theorems.Lem_QSampVerif_CCZNativeDecoderResourceSeparation
import Theorems.Lem_QSampVerif_CCZNativeLoadedRounds
import Theorems.Lem_QSampVerif_CCZNativeLoadedBudget
import Theorems.Lem_QSampVerif_NativePacketMeasuredPauli

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

/-- Packets still unread after the indicated number of original decoder
Bell callbacks. -/
abbrev OriginalDecoderRemaining (k : ℕ) := {g : Fin 11 // k ≤ g.val}

abbrev OriginalDecoderBasis (v : ℕ) (Ref : Type*) (k : ℕ) :=
  (OriginalDecoderRemaining k → BellRecord v) × Ref

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- The physical union of the original eleven disjoint decoder Bell
measurements in their chronological packet order. -/
noncomputable def originalDecoderMeasuredPlace (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Fin (11*2) × Fin (3*7^v) ↪ Fin ambient where
  toFun x := let a := (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin (11*2)).symm x.1
    P.decoderBellPlace node member a.1 (a.2,x.2)
  inj' := by
    intro a b h
    let E : Fin 11 × Fin 2 ≃ Fin (11*2) := finProdFinEquiv
    let l := E.symm a.1
    let r := E.symm b.1
    have he : P.decoderBellPlace node member l.1 (l.2,a.2) = P.decoderBellPlace node member r.1 (r.2,b.2) := h
    have hNode : l.1 = r.1 := by
      by_contra hNe
      exact Set.disjoint_left.mp (P.decoderBellPlace_disjoint node member hNe)
        ⟨(l.2,a.2),rfl⟩ ⟨(r.2,b.2),he.symm⟩
    have hl : (l.2,a.2) = (r.2,b.2) := (P.decoderBellPlace node member l.1).injective
      (he.trans (congrArg (fun j => P.decoderBellPlace node member j (r.2,b.2)) hNode.symm))
    have hFirst : a.1 = b.1 := E.symm.injective (Prod.ext hNode (congrArg Prod.fst hl))
    have hSecond : a.2 = b.2 := congrArg (fun p : Fin 2 × Fin (3*7^v) => p.2) hl
    exact Prod.ext hFirst hSecond

theorem originalDecoderMeasuredPlace_at (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (g : Fin 11) (r : Fin 2) (j : Fin (3*7^v)) :
    P.originalDecoderMeasuredPlace node member (finProdFinEquiv (g,r),j) = P.decoderBellPlace node member g (r,j) := by
  change (let a := (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin (11*2)).symm (finProdFinEquiv (g,r));
    P.decoderBellPlace node member a.1 (a.2,j)) = _
  rw [Equiv.symm_apply_apply]

private def decoderPacketPairChart (v : ℕ) : RegisterBasis v (11*2) ≃ (OriginalDecoderRemaining 0 → BellRecord v) :=
  let E : Fin 11 × Fin 2 ≃ Fin (11*2) := finProdFinEquiv
  let U : OriginalDecoderRemaining 0 ≃ Fin 11 := ⟨Subtype.val,fun g => ⟨g,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  (((Equiv.arrowCongr E.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight (fun _ => finTwoArrowEquiv (Report v)))).trans (Equiv.arrowCongr U.symm (Equiv.refl _))

/-- The original complete incoming reference chart keeps every decoder
packet as a separate pair and every outside physical wire in place. -/
noncomputable def originalDecoderInitialBasis (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) : Qubits ambient ≃
      OriginalDecoderBasis v (AmbientPacketReference (P.originalDecoderMeasuredPlace node member)) 0 :=
  (ambientPacketBasis (P.originalDecoderMeasuredPlace node member)).trans ((decoderPacketPairChart v).prodCongr (Equiv.refl _))

theorem originalDecoderInitialBasis_pair (P : CCZGlobalPreparationLayout v depth ambient before after)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (x : Qubits ambient) (g : Fin 11) :
    (P.originalDecoderInitialBasis node member x).1 ⟨g,Nat.zero_le _⟩ = P.decoderBasisBellReport node member g x := by
  let E := ambientPacketBasis (P.originalDecoderMeasuredPlace node member)
  let B := ambientPacketBasis (P.decoderBellPlace node member g)
  change ((E x).1 (finProdFinEquiv (g,0)),(E x).1 (finProdFinEquiv (g,1))) = ((B x).1 0,(B x).1 1)
  have h (r : Fin 2) (p : Positions v) : (E x).1 (finProdFinEquiv (g,r)) p = (B x).1 r p := by
    rw [show (E x).1 (finProdFinEquiv (g,r)) p = _ from
        ambientPacketBasis_used (P.originalDecoderMeasuredPlace node member) x (finProdFinEquiv (g,r)) p,
      show (B x).1 r p = _ from ambientPacketBasis_used (P.decoderBellPlace node member g) x r p,
      P.originalDecoderMeasuredPlace_at]
  exact Prod.ext (funext (h 0)) (funext (h 1))

end CCZGlobalPreparationLayout

/-- Carry the same original packet into the preceding boundary. -/
def decoderRemainingTail (k : ℕ) : OriginalDecoderRemaining (k+1) → OriginalDecoderRemaining k :=
  fun g => ⟨g.1,(Nat.le_succ k).trans g.2⟩

/-- Expose one original chronological Bell pair and keep the exact
unread tail and outside reference. -/
def originalDecoderBasisSplit (v : ℕ) (Ref : Type*) (k : ℕ) (hk : k < 11) :
    OriginalDecoderBasis v Ref k ≃ (Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1) where
  toFun x := (fun _ => x.1 ⟨⟨k,hk⟩,le_rfl⟩,x.1 ∘ decoderRemainingTail k,x.2)
  invFun y := (fun g => if h : g.1.val = k then y.1 0 else y.2.1 ⟨g.1,by have := g.2; omega⟩,y.2.2)
  left_inv x := by
    apply Prod.ext
    · funext g
      by_cases h : g.1.val = k
      · change (if hh : g.1.val = k then x.1 ⟨⟨k,hk⟩,le_rfl⟩ else
          x.1 (decoderRemainingTail k ⟨g.1,by have := g.2; omega⟩)) = x.1 g
        rw [dif_pos h]
        exact congrArg x.1 (Subtype.ext (Fin.ext h.symm))
      · change (if hh : g.1.val = k then x.1 ⟨⟨k,hk⟩,le_rfl⟩ else
          x.1 (decoderRemainingTail k ⟨g.1,by have := g.2; omega⟩)) = x.1 g
        rw [dif_neg h]
        rfl
    · rfl
  right_inv y := by
    apply Prod.ext
    · funext j
      have h : j = 0 := Subsingleton.elim ..
      subst j
      exact dif_pos rfl
    · apply Prod.ext
      · funext g
        have h : (decoderRemainingTail k g).1.val ≠ k := by
          change g.1.val ≠ k
          have hg := g.2
          omega
        exact dif_neg h
      · rfl

/-- No measured Bell pair survives the last original read. -/
def originalDecoderFinalBasis (v : ℕ) (Ref : Type*) : OriginalDecoderBasis v Ref 11 ≃ Ref where
  toFun := Prod.snd
  invFun r := (fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim,r)
  left_inv _ := Prod.ext (funext fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim) rfl
  right_inv _ := rfl

/-- The literal two-packet split, leaving all other Bell pairs and the
same outside register as the next native boundary. -/
noncomputable def originalDecoderSplitMatrix (v : ℕ) (Ref : Type*) [Fintype Ref]
    (k : ℕ) (hk : k < 11) :
    Matrix ((Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1)) (OriginalDecoderBasis v Ref k) ℂ :=
  (1 : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ).submatrix
    (originalDecoderBasisSplit v Ref k hk).symm id

theorem originalDecoderSplitMatrix_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (k : ℕ) (hk : k < 11) (ξ : OriginalDecoderBasis v Ref k → ℂ)
    (u : (Fin 1 → BellRecord v) × OriginalDecoderBasis v Ref (k+1)) :
    (originalDecoderSplitMatrix v Ref k hk *ᵥ ξ) u = ξ ((originalDecoderBasisSplit v Ref k hk).symm u) := by
  change ((1 : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ) *ᵥ ξ)
    ((originalDecoderBasisSplit v Ref k hk).symm u) = _
  rw [Matrix.one_mulVec]

theorem originalDecoderSplitMatrix_unitary (v : ℕ) (Ref : Type*) [Fintype Ref] (k : ℕ) (hk : k < 11) :
    let P := originalDecoderSplitMatrix v Ref k hk
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
  intro P
  let E := originalDecoderBasisSplit v Ref k hk
  let O : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ := 1
  change (O.submatrix E.symm (Equiv.refl _))ᴴ * O.submatrix E.symm (Equiv.refl _) = 1 ∧
    O.submatrix E.symm (Equiv.refl _) * (O.submatrix E.symm (Equiv.refl _))ᴴ = 1
  constructor
  · rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
    rfl
  · rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
    ext x y
    simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

/-- The original one-Bell measurement transform, with its X/Z row
order and the untouched future physical packets carried as reference. -/
noncomputable def originalDecoderPrepareAt (v : ℕ) (Ref : Type*) [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : ℕ) :
    Matrix (NativeMeasuredWord (1*(3*7^v+3*7^v)) × OriginalDecoderBasis v Ref (k+1)) (OriginalDecoderBasis v Ref k) ℂ :=
  if h : k < 11 then preparePhysicalBellRead v 1 π (originalDecoderSplitMatrix v Ref k h) else 0

theorem originalDecoderPrepareAt_isometry (v : ℕ) (Ref : Type*) [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : ℕ) (hk : k < 11) :
    let W := originalDecoderPrepareAt v Ref π k
    Wᴴ * W = 1 := by
  intro W
  change (originalDecoderPrepareAt v Ref π k)ᴴ * originalDecoderPrepareAt v Ref π k = 1
  rw [originalDecoderPrepareAt,dif_pos hk]
  let R := originalDecoderSplitMatrix v Ref k hk
  have hR := originalDecoderSplitMatrix_unitary v Ref k hk
  have hW := (preparePhysicalBellRead_unitary v 1 π R (by
    constructor
    · ext x y
      have he := congrArg (fun M => M x y) hR.1
      by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he
    · ext x y
      have he := congrArg (fun M => M x y) hR.2
      by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he)).1
  ext x y
  have he := congrArg (fun M => M x y) hW
  by_cases h : x = y <;> simpa only [Matrix.one_apply,h,if_true,if_false] using he

end QSampVerif.TriorthogonalCCZ
