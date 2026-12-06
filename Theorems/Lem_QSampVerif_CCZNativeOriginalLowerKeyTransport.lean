import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeLowerTransport
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderExternalTransport
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActiveExternal

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev RefW := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev In := RegisterBasis v 42 × P.Ref node member
private abbrev Out := OriginalDecoderBasis v (P.Ret node member) 0
private abbrev Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem originalUseSyndromeReferenceBasis_eq_of_outsideLower
    (r s : P.Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2)
    (p : P.RefW node member) (hp : p ∉ Set.range (P.originalUseLowerPlace node member)) :
    r p = s p := congrFun h ⟨p,hp⟩

private noncomputable def originalSyndromeLowerFreshBasis :
    P.Ref node member ≃ SyndromeRetiredBank v × ((RegisterBasis v 11 × RegisterBasis v 11) × P.Rest node member) :=
  let E := P.originalNodeSyndromeDecoderExternalBasis node member
  let D := P.originalDecoderLowerBasis node member
  let swap : ((RegisterBasis v 11 × RegisterBasis v 11) × (SyndromeRetiredBank v × P.Rest node member)) ≃
      SyndromeRetiredBank v × ((RegisterBasis v 11 × RegisterBasis v 11) × P.Rest node member) :=
    ⟨fun a => (a.2.1,a.1,a.2.2),fun a => (a.2.1,a.1,a.2.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr D).trans swap)

private theorem originalSyndromeLowerFreshBasis_second
    (x y : P.Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member x).2 = (P.originalUseSyndromeReferenceBasis node member y).2) :
    (P.originalSyndromeLowerFreshBasis node member x).2 = (P.originalSyndromeLowerFreshBasis node member y).2 := by
  let chart (r : P.Ref node member) := P.originalNodeSyndromeDecoderExternalBasis node member r
  let L := P.originalDecoderLowerBasis node member
  let D₁ := P.originalDecoderFirstFreshPlace node member
  let D₂ := P.originalDecoderSecondFreshPlace node member
  let readEq := P.originalUseSyndromeReferenceBasis_eq_of_outsideLower node member x y h
  change ((chart x).1,(L (chart x).2).2) = ((chart y).1,(L (chart y).2).2)
  apply Prod.ext
  · apply Prod.ext
    · funext j p
      change packetBit (x (D₁ (j,finProdFinEquiv p))) = packetBit (y (D₁ (j,finProdFinEquiv p)))
      apply congrArg packetBit
      refine readEq _ ?_
      rintro ⟨a,ha⟩
      exact P.originalUseLowerWire_ne_decoderFresh node member a j 0 _ (congrArg Subtype.val ha)
    · funext j p
      change packetBit (x (D₂ (j,finProdFinEquiv p)).val) = packetBit (y (D₂ (j,finProdFinEquiv p)).val)
      apply congrArg packetBit
      refine readEq _ ?_
      rintro ⟨a,ha⟩
      exact P.originalUseLowerWire_ne_decoderFresh node member a j 1 _ (congrArg Subtype.val ha)
  · funext j
    change x j.val.val.val = y j.val.val.val
    refine readEq _ ?_
    rintro ⟨p,hp⟩
    exact j.2 ⟨p,Subtype.ext (Subtype.ext hp)⟩

/-- The complete complement of the original lower bank consists of
the original decoder H endpoints and the remaining external reference. -/
theorem originalSyndromeLowerFreshComplement_eq_iff (a b : P.Ref node member) :
    let E := P.originalUseSyndromeReferenceBasis node member
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    (E a).2 = (E b).2 ↔ (J a).1 = (J b).1 ∧ (L (J a).2).2 = (L (J b).2).2 := by
  intro E J L
  let F := P.originalSyndromeLowerFreshBasis node member
  have h₁ (r : P.Ref node member) : (E r).1 = (F r).1 :=
    (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  exact (productCharts_second_eq_iff E F h₁ (P.originalSyndromeLowerFreshBasis_second node member) a b).trans
    Prod.ext_iff

/-- The original lower pad is a Pauli on the original carried lower
bank inside the decoder's external register. -/
noncomputable def originalDecoderExternalLowerPad
    (π : Equiv.Perm (Positions v)) (k : Lower v) : Matrix (P.Ext node member) (P.Ext node member) ℂ :=
  let E := P.originalDecoderLowerBasis node member
  (packetBankPadMatrix π (originalUseRetiredKeyEquiv v k) ⊗ₖ
    (1 : Matrix (P.Rest node member) (P.Rest node member) ℂ)).submatrix E E

/-- The lower key matrix entering the actual syndrome circuit is the
same operator on the external decoder wires, with both original
decoder supplies unchanged. -/
theorem originalNodeCompressedLowerPad_external
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Lower v) :
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalDecoderExternalLowerPad node member π k
    P.originalNodeCompressedLowerPad node member split tr π k =
      ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J := by
  intro J Ω
  let E := P.originalUseSyndromeReferenceBasis node member
  have hl (a : P.Ref node member) : (P.originalDecoderLowerBasis node member (J a).2).1 =
      (P.originalUseSyndromeReferenceBasis node member a).1 := P.originalDecoderLowerBasis_syndrome node member 0 a
  have hComplement (a b : P.Ref node member) :
      (P.originalUseSyndromeReferenceBasis node member a).2 = (P.originalUseSyndromeReferenceBasis node member b).2 ↔
        (J a).1 = (J b).1 ∧
        (P.originalDecoderLowerBasis node member (J a).2).2 = (P.originalDecoderLowerBasis node member (J b).2).2 :=
    P.originalSyndromeLowerFreshComplement_eq_iff node member a b
  rw [P.originalNodeCompressedLowerPad_physical]
  ext a b
  simp only [Ω,originalDecoderExternalLowerPad,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,hl,hComplement]
  by_cases hj : (J a).1 = (J b).1 <;>
    by_cases hr : (P.originalDecoderLowerBasis node member (J a).2).2 = (P.originalDecoderLowerBasis node member (J b).2).2 <;>
    simp only [hj,hr,and_true,and_false,if_true,if_false,one_mul,mul_one,mul_zero,zero_mul]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
