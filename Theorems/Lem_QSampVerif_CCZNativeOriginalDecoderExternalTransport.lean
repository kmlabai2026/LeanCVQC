import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowerReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalCiphertextSpectator

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6900
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev In := RegisterBasis v 42 × P.Ref node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Out := OriginalDecoderBasis v (P.Ret node member) 0
private abbrev Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem threeIndicator_eq_two (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] (h : (a ∧ b ∧ c) ↔ (d ∧ e)) (z : ℂ) :
    (if a then 1 else 0) * ((if b then 1 else 0) * ((if c then 1 else 0) * z)) =
      (if d then 1 else 0) * ((if e then 1 else 0) * z) := by
  by_cases h0 : a ∧ b ∧ c
  · obtain ⟨hd,he⟩ := h.mp h0
    simp only [h0.1,h0.2.1,h0.2.2,hd,he,if_true,one_mul]
  · have h1 := fun k : d ∧ e => h0 (h.mpr k)
    have hleft : (if a then 1 else 0) * ((if b then 1 else 0) * ((if c then 1 else 0) * z)) = 0 := by
      by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all
    have hright : (if d then 1 else 0) * ((if e then 1 else 0) * z) = 0 := by
      by_cases hd : d <;> by_cases he : e <;> simp_all
    exact hleft.trans hright.symm

private theorem originalDecoderFullInputBasis_mask_eq (a b : P.In node member) :
    let E := P.originalDecoderFullInputBasis node member
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let x := E a
    let y := E b
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) ↔
      a.1 = b.1 ∧ (J a.2).1 = (J b.2).1 := by
  intro E J x y
  let D := selectedRegister originalDecoderDataSlots (Report v)
  have hx (j : OriginalDecoderRemaining 0) :
      x.1 j = ((D a.1).1 j.val,(J a.2).1.1 j.val) := rfl
  have hy (j : OriginalDecoderRemaining 0) :
      y.1 j = ((D b.1).1 j.val,(J b.2).1.1 j.val) := rfl
  have hOld : (x.2.1 = y.2.1) = ((D a.1).2 = (D b.1).2) := rfl
  have hFresh : (x.2.2.1 = y.2.2.1) = ((J a.2).1.2 = (J b.2).1.2) := rfl
  constructor
  · rintro ⟨first,old,fresh⟩
    rw [hOld] at old
    rw [hFresh] at fresh
    have hFirst (j : Fin 11) : ((D a.1).1 j,(J a.2).1.1 j) = ((D b.1).1 j,(J b.2).1.1 j) := by
      let s : OriginalDecoderRemaining 0 := ⟨j,Nat.zero_le _⟩
      have hs := congrFun first s
      rw [hx,hy] at hs
      exact hs
    exact ⟨D.injective (Prod.ext (funext fun j => congrArg Prod.fst (hFirst j)) old),
      Prod.ext (funext fun j => congrArg Prod.snd (hFirst j)) fresh⟩
  · rintro ⟨hab,hj⟩
    refine ⟨funext fun j => (hx j).trans ((Prod.ext (congrArg (fun r => (D r).1 j.val) hab)
      (congrArg (fun r : RegisterBasis v 11 × RegisterBasis v 11 => r.1 j.val) hj)).trans (hy j).symm),?_,?_⟩
    · rw [hOld,hab]
    · rw [hFresh]
      exact congrArg Prod.snd hj

/-- The original inverse CNOT carries an arbitrary operator on the
untouched external wire chart identically through its physical input. -/
theorem originalDecoderFullSyndromePrepare_externalReference
    (Ω : Matrix (P.Ext node member) (P.Ext node member) ℂ) :
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let T := ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J
    let U : Matrix (P.Ret node member) _ ℂ :=
      (1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    let U' : Matrix (P.Out node member) (P.Out node member) ℂ := (1 : Matrix (Bank v) _ ℂ) ⊗ₖ U
    let W := P.originalDecoderFullSyndromePrepare node member
    Wᴴ * U' * W = (1 : Matrix (RegisterBasis v 42) _ ℂ) ⊗ₖ T := by
  intro J T U U' W
  refine (P.originalDecoderFullSyndromePrepare_reference node member U').trans ?_
  ext a b
  let D := originalDecoderDataPullback v
  let a' : P.In node member := (D.symm a.1,a.2)
  let b' : P.In node member := (D.symm b.1,b.2)
  let x := P.originalDecoderFullInputBasis node member a'
  let y := P.originalDecoderFullInputBasis node member b'
  simp only [Matrix.submatrix_apply,P.originalDecoderFullInputPull_symm]
  change (_ : Matrix (P.Out node member) _ ℂ) x y = _
  have hEx : x.2.2.2 = (J a.2).2 := rfl
  have hEy : y.2.2.2 = (J b.2).2 := rfl
  have h := P.originalDecoderFullInputBasis_mask_eq node member a' b'
  dsimp only at h
  change (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) ↔
    D.symm a.1 = D.symm b.1 ∧ (J a.2).1 = (J b.2).1 at h
  rw [D.symm.injective.eq_iff] at h
  simp only [U',U,T,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Matrix.one_apply,hEx,hEy]
  exact threeIndicator_eq_two _ _ _ _ _ h _

private theorem originalDecoderFullSyndromePrepare_coisometry :
    let W := P.originalDecoderFullSyndromePrepare node member
    W * Wᴴ = (1 : Matrix (P.Out node member) (P.Out node member) ℂ) := by
  intro W
  let E := P.originalDecoderFullInputPull node member
  have hW : W = (1 : Matrix (P.In node member) (P.In node member) ℂ).submatrix E (Equiv.refl _) :=
    P.originalDecoderFullSyndromePrepare_eq_submatrix node member
  rw [hW,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,Matrix.submatrix_mul_equiv,
    Matrix.one_mul,Matrix.submatrix_one_equiv]

/-- Moving a carried external matrix to the entrance of the actual
original syndrome and decoder continuation changes only its final
original unmeasured reference. All complete native replies are fixed. -/
theorem originalNodeCiphertextTail_rightExternal {n : ℕ}
    (Ω : Matrix (P.Ext node member) (P.Ext node member) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : Word v × Word v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let place := P.syndromePlace node member
    let E := ambientPacketBasis place
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let T := ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J
    let V := ((1 : Matrix (RegisterBasis v 78) _ ℂ) ⊗ₖ T).submatrix E E
    let U : Matrix (P.Ret node member) (P.Ret node member) ℂ :=
      (1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K (H : Matrix (Qubits n) (Qubits ambient) ℂ) :=
      nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
        (H * (nativeOriginalSyndromePrepare place)ᴴ) (F.raw 141) s
    originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B * K (G*V)) * Wᴴ) =
      originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B * K G) * Wᴴ) * U := by
  intro place E J T V U W B K
  let A : Matrix (P.Out node member) (P.Out node member) ℂ := (1 : Matrix (Bank v) _ ℂ) ⊗ₖ U
  let N : Matrix (P.In node member) (P.In node member) ℂ := (1 : Matrix (RegisterBasis v 42) _ ℂ) ⊗ₖ T
  have hN : Wᴴ * A * W = N := P.originalDecoderFullSyndromePrepare_externalReference node member Ω
  have hCo : W * Wᴴ = 1 := P.originalDecoderFullSyndromePrepare_coisometry node member
  have hM : N * Wᴴ = Wᴴ * A := by
    rw [← hN,Matrix.mul_assoc (Wᴴ * A),hCo,Matrix.mul_one]
  have hK : K (G*V) = K G * N :=
    originalSyndromeResponsePauli_rightReference place T cap (F.step 141) (F.msg 141) (F.raw 141) s G
  have hIn : (B * K (G*V)) * Wᴴ = ((B * K G) * Wᴴ) * A := by
    rw [hK,← Matrix.mul_assoc B,Matrix.mul_assoc (B * K G),hM,← Matrix.mul_assoc]
  rw [hIn]
  exact originalDecoderDirectOuter_rightReference cap (originalNodeFieldSuffix F 143) π decoded d ((B * K G) * Wᴴ) U

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
