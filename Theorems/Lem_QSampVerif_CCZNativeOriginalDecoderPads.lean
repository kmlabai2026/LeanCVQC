import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderChart
import Theorems.Lem_QSampVerif_CCZNativeReadPadMatrices
import Theorems.Lem_QSampVerif_CCZPhysicalBellTwirl
import Theorems.Lem_QSampVerif_ProtocolTargetReadPadTape

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection PauliBinary Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private def decoderRemainingSplit (k : ℕ) (hk : k < 11) : Unit ⊕ OriginalDecoderRemaining (k+1) ≃ OriginalDecoderRemaining k where
  toFun := Sum.elim (fun _ => ⟨⟨k,hk⟩,le_rfl⟩) (decoderRemainingTail k)
  invFun g := if h : g.1.val = k then .inl () else .inr ⟨g.1,by have := g.2; omega⟩
  left_inv w := by
    rcases w with ⟨⟩ | g
    · exact dif_pos rfl
    · have hg : g.1.val ≠ k := by have hh := g.2; omega
      exact dif_neg hg
  right_inv g := by
    by_cases h : g.1.val = k
    · dsimp only
      rw [dif_pos h]
      exact Subtype.ext (Fin.ext h.symm)
    · dsimp only
      rw [dif_neg h]
      rfl

private theorem decoderRemaining_prod (k : ℕ) (hk : k < 11) (f : OriginalDecoderRemaining k → ℂ) :
    (∏ g, f g) = f ⟨⟨k,hk⟩,le_rfl⟩ * ∏ g, f (decoderRemainingTail k g) := by
  rw [← (decoderRemainingSplit k hk).prod_comp f,Fintype.prod_sum_type]
  simp only [decoderRemainingSplit,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique]

private def pairPhase {v : ℕ} (p : PairPad v) (raw : BellRecord v) : ℂ :=
  sign (p.1.z ⬝ᵥ (raw.1+p.1.x) + p.2.z ⬝ᵥ (raw.2+p.2.x))

private def pairPullback {v : ℕ} (π : Equiv.Perm (Positions v)) (p : PairPad v) (raw : BellRecord v) : BellRecord v :=
  (rawZIndex π p.1 raw.1,rawZIndex π p.2 raw.2)

/-- The original packet pads of the still-unread decoder Bell pairs,
tensored with the fixed operator on all outside physical wires. -/
noncomputable def originalDecoderPadMatrix {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  Matrix.of fun x y => if y.1 = fun g => pairPullback π (p g.1) (x.1 g) then
    (∏ g, pairPhase (p g.1) (x.1 g)) * T x.2 y.2 else 0

private theorem originalDecoderPadMatrix_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (ξ : OriginalDecoderBasis v Ref k → ℂ) (a : OriginalDecoderBasis v Ref k) :
    (originalDecoderPadMatrix π p T k *ᵥ ξ) a = (∏ g, pairPhase (p g.1) (a.1 g)) *
      (T *ᵥ fun r => ξ ((fun g => pairPullback π (p g.1) (a.1 g)),r)) a.2 := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [originalDecoderPadMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single (fun g => pairPullback π (p g.1) (a.1 g))]
  · simp only [if_true,mul_assoc,← Finset.mul_sum]
  · intro x _ h
    simp only [h,if_false,zero_mul,Finset.sum_const_zero]
  · simp

theorem originalDecoderPad_route {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (hk : k < 11) (ξ : OriginalDecoderBasis v Ref k → ℂ) (w : Fin 1 → BellRecord v)
    (a : OriginalDecoderBasis v Ref (k+1)) :
    let P := originalDecoderSplitMatrix v Ref k hk
    let Q := originalDecoderPadMatrix π p T
    (P *ᵥ (Q k *ᵥ ξ)) (w,a) = encryptBellPackets v 1 π (fun _ => (p ⟨k,hk⟩).1) (fun _ => (p ⟨k,hk⟩).2)
      (fun x => Q (k+1) *ᵥ (fun y => (P *ᵥ ξ) (x,y))) w a := by
  intro P Q
  let E := originalDecoderBasisSplit v Ref k hk
  let x := E.symm (w,a)
  have hAt : E x = (w,a) := E.apply_symm_apply _
  have hHead : x.1 ⟨⟨k,hk⟩,le_rfl⟩ = w 0 := congrArg (fun u => u.1 0) hAt
  have hTail (g : OriginalDecoderRemaining (k+1)) : x.1 (decoderRemainingTail k g) = a.1 g :=
    congrArg (fun u => u.2.1 g) hAt
  have hRef : x.2 = a.2 := congrArg (fun u => u.2.2) hAt
  have hKeys (r : Ref) :
      ((fun g => pairPullback π (p g.1) (x.1 g)),r) = E.symm
        ((fun i => pairPullback π (p ⟨k,hk⟩) (w i)),((fun g => pairPullback π (p g.1) (a.1 g)),r)) := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      change pairPullback π (p ⟨k,hk⟩) (x.1 ⟨⟨k,hk⟩,le_rfl⟩) = pairPullback π (p ⟨k,hk⟩) (w i)
      rw [hHead,Subsingleton.elim i 0]
    · apply Prod.ext
      · funext g
        change pairPullback π (p g.1) (x.1 (decoderRemainingTail k g)) = pairPullback π (p g.1) (a.1 g)
        rw [hTail]
      · rfl
  rw [originalDecoderSplitMatrix_apply,originalDecoderPadMatrix_apply,encryptBellPackets,Fin.prod_univ_one]
  change _ = pairPhase (p ⟨k,hk⟩) (w 0) *
    ((originalDecoderPadMatrix π p T (k+1)) *ᵥ (fun y => (P *ᵥ ξ) ((fun i => pairPullback π (p ⟨k,hk⟩) (w i)),y))) a
  rw [originalDecoderPadMatrix_apply]
  let shifted := fun i => pairPullback π (p ⟨k,hk⟩) (w i)
  let rest := fun g : OriginalDecoderRemaining (k+1) => pairPullback π (p g.1) (a.1 g)
  change _ = pairPhase (p ⟨k,hk⟩) (w 0) * ((∏ g, pairPhase (p g.1) (a.1 g)) *
    (T *ᵥ fun r => (P *ᵥ ξ) (shifted,(rest,r))) a.2)
  have hSplit : (fun r : Ref => (P *ᵥ ξ) (shifted,(rest,r))) = fun r => ξ (E.symm (shifted,(rest,r))) :=
    funext fun r => originalDecoderSplitMatrix_apply k hk ξ (shifted,(rest,r))
  rw [hSplit]
  change (∏ g, pairPhase (p g.1) (x.1 g)) *
      (T *ᵥ fun r => ξ ((fun g => pairPullback π (p g.1) (x.1 g)),r)) x.2 = _
  rw [decoderRemaining_prod k hk,hHead,hRef]
  simp only [hTail,hKeys,← mul_assoc]
  rfl

/-- The original independent Bell pads become the native measured word
mask at each actual decoder cut, leaving the same outside operator. -/
theorem originalDecoderPrepareAt_padTransport {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (hk : k < 11) :
    let pair := p ⟨k,hk⟩
    let z := physicalBellWordPad v 1 (fun _ => pair.1) (fun _ => pair.2)
    let after := (cnotPadUpdate pair.1 pair.2).1
    let Q := originalDecoderPadMatrix π p T
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _) k
    let U := originalDecoderPrepareAt v Ref π k
    W * Q k = sign (after.x ⬝ᵥ after.z) • ((wordPadMatrix z ⊗ₖ Q (k+1)) * U) := by
  intro pair z after Q W U
  change originalDecoderPrepareAt v Ref (Equiv.refl _) k * Q k =
    sign (after.x ⬝ᵥ after.z) • ((wordPadMatrix z ⊗ₖ Q (k+1)) * originalDecoderPrepareAt v Ref π k)
  rw [originalDecoderPrepareAt,dif_pos hk,originalDecoderPrepareAt,dif_pos hk]
  have h := nativeBell_clearPadMatrix_transport v 1 π (fun _ => pair.1) (fun _ => pair.2)
    (originalDecoderSplitMatrix v Ref k hk) (Q k) (Q (k+1)) (originalDecoderPad_route π p T k hk)
  simpa only [Fin.sum_univ_one] using h

private def originalDecoderSinglePadEquiv (v : ℕ) : PairPad v ≃ Word v × Word v :=
  (((Equiv.funUnique (Fin 1) (Pad (Positions v))).symm).prodCongr
    ((Equiv.funUnique (Fin 1) (Pad (Positions v))).symm)).trans (physicalBellPadEquiv v 1)

private theorem originalDecoderSinglePadEquiv_apply {v : ℕ} (p : PairPad v) :
    originalDecoderSinglePadEquiv v p = physicalBellWordPad v 1 (fun _ => p.1) (fun _ => p.2) := by
  unfold originalDecoderSinglePadEquiv
  exact physicalBellPadEquiv_apply v 1 (fun _ => p.1) (fun _ => p.2)

/-- Uniform independent original Bell pair pads in the exact decoder
chronology, with no extra randomization of the remaining reference. -/
def originalDecoderPadTape (v : ℕ) : (Fin 11 → PairPad v) ≃ FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11 :=
  (Equiv.piCongrRight fun _ : Fin 11 => originalDecoderSinglePadEquiv v).trans
    (futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11)

theorem originalDecoderPadTape_table {v : ℕ} (p : Fin 11 → PairPad v) :
    originalDecoderPadTape v p = futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11
      (fun k => physicalBellWordPad v 1 (fun _ => (p k).1) (fun _ => (p k).2)) := by
  unfold originalDecoderPadTape
  rw [Equiv.trans_apply]
  apply congrArg (futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11)
  funext k
  exact originalDecoderSinglePadEquiv_apply (p k)

/-- Exact original pad transport across all eleven decoder Bell cuts. -/
theorem originalDecoder_completePadTransport {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let B := OriginalDecoderBasis v Ref
    let Q := originalDecoderPadMatrix π p T
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
    let U := originalDecoderPrepareAt v Ref π
    loadedPadTransportAlong m B W U Q Q 0 11 (originalDecoderPadTape v p) := by
  intro m B Q W U
  rw [originalDecoderPadTape_table]
  apply loadedPadTransportAlong_table_dep m W U Q
  intro k
  let phase := (cnotPadUpdate (p k).1 (p k).2).1.x ⬝ᵥ (cnotPadUpdate (p k).1 (p k).2).1.z
  let z := physicalBellWordPad v 1 (fun _ => (p k).1) (fun _ => (p k).2)
  let cut (clock : ℕ) := W clock * Q clock = sign phase • ((wordPadMatrix z ⊗ₖ Q (clock+1)) * U clock)
  refine ⟨phase,?_⟩
  change cut (0+k.val)
  rw [Nat.zero_add]
  exact originalDecoderPrepareAt_padTransport π p T k.val k.isLt

theorem originalDecoderPadMatrix_terminal {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ) :
    originalDecoderPadMatrix π p T 11 = T.submatrix (originalDecoderFinalBasis v Ref) (originalDecoderFinalBasis v Ref) := by
  let _ : IsEmpty (OriginalDecoderRemaining 11) := ⟨fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim⟩
  ext a b
  have h : b.1 = fun g => pairPullback π (p g.1) (a.1 g) := Subsingleton.elim ..
  simp only [originalDecoderPadMatrix,Matrix.of_apply,h,if_true,Fintype.prod_empty,one_mul,Matrix.submatrix_apply]
  rfl

end QSampVerif.TriorthogonalCCZ
