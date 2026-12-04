import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeSyndromeBasis

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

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
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member

/-- The original 84 terminal lower pads on the true syndrome
reference. The same physical raw words and untouched resources remain
available in its spectator factor. -/
noncomputable def originalNodeCompressedLowerPad
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (d : Lower v) : Matrix (P.Ref node member) (P.Ref node member) ℂ :=
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  (packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ
    (1 : Matrix (P.Spectator node member × Raw v) (P.Spectator node member × Raw v) ℂ)).submatrix R R

/-- The original terminal pad of the compressed native uses acts on the
same 42 data packets of the original syndrome command. It carries the
fresh syndrome-check packets unchanged and preserves the raw use record. -/
theorem originalNodeCompressedTerminalPad_syndrome
    [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : Live v) (d : Lower v) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let C := (ambientPacketBasis (P.syndromePlace node member)).trans
      ((syndromeRegisterBasis (Report v)).prodCongr (Equiv.refl (P.Ref node member)))
    let T := nativeUseLayerTerminalPadMatrix (Ref := P.Load node member) v split tr π l d
    (T ⊗ₖ (1 : Matrix (Raw v) (Raw v) ℂ)).submatrix E E =
      ((packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ (1 : Matrix (Check v) (Check v) ℂ)) ⊗ₖ
        P.originalNodeCompressedLowerPad node member split tr π d).submatrix C C := by
  intro E C T
  let B := nativeUseLayerSyndromeBankEquiv (Ref := P.Load node member) v split tr
  let D := packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l)
  let L := packetBankPadMatrix π (nativeUseRetiredPacketPad v d)
  let S := P.originalNodeLoadedSyndromeSplit node member
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let F := P.originalNodeCompressedSyndromeBasis node member split tr
  have hT : T.submatrix B.symm B.symm = D ⊗ₖ (L ⊗ₖ (1 : Matrix (P.Load node member) (P.Load node member) ℂ)) :=
    nativeUseLayerTerminalPadMatrix_syndromeBank v split tr π l d
  ext x y
  let a := B (E x).1
  let b := B (E y).1
  have hXY : (T (E x).1 (E y).1) = D a.1 b.1 *
      (L a.2.1 b.2.1 * (1 : Matrix (P.Load node member) (P.Load node member) ℂ) a.2.2 b.2.2) := by
    have h := congrFun (congrFun hT a) b
    change T (B.symm (B (E x).1)) (B.symm (B (E y).1)) = _ at h
    simpa only [Equiv.symm_apply_apply,Matrix.kroneckerMap_apply] using h
  change T (E x).1 (E y).1 * (1 : Matrix (Raw v) (Raw v) ℂ) (E x).2 (E y).2 =
    (D (C x).1.1 (C y).1.1 * (1 : Matrix (Check v) (Check v) ℂ) (C x).1.2 (C y).1.2) *
      (L (R (C x).2).1 (R (C y).2).1 *
        (1 : Matrix (P.Spectator node member × Raw v) (P.Spectator node member × Raw v) ℂ)
          (R (C x).2).2 (R (C y).2).2)
  rw [hXY]
  have hx : F x = ((C x).1,R (C x).2) := P.originalNodeCompressedSyndromeBasis_physical node member split tr x
  have hy : F y = ((C y).1,R (C y).2) := P.originalNodeCompressedSyndromeBasis_physical node member split tr y
  have hxr := congrArg Prod.snd hx
  have hyr := congrArg Prod.snd hy
  change (F x).2 = R (C x).2 at hxr
  change (F y).2 = R (C y).2 at hyr
  rw [← congrArg Prod.fst hx,← congrArg Prod.fst hy,← hxr,← hyr]
  change D a.1 b.1 *
      (L a.2.1 b.2.1 * (1 : Matrix (P.Load node member) (P.Load node member) ℂ) a.2.2 b.2.2) *
        (1 : Matrix (Raw v) (Raw v) ℂ) (E x).2 (E y).2 =
      (D a.1 b.1 * (1 : Matrix (Check v) (Check v) ℂ) (S a.2.2).1 (S b.2.2).1) *
        (L a.2.1 b.2.1 *
         (1 : Matrix (P.Spectator node member × Raw v) (P.Spectator node member × Raw v) ℂ)
          ((S a.2.2).2,(E x).2) ((S b.2.2).2,(E y).2))
  have hLoad : a.2.2 = b.2.2 ↔ (S a.2.2).1 = (S b.2.2).1 ∧ (S a.2.2).2 = (S b.2.2).2 := by
    rw [← Prod.ext_iff]
    exact S.injective.eq_iff.symm
  simp only [Matrix.one_apply,hLoad,Prod.mk.injEq]
  by_cases hCheck : (S a.2.2).1 = (S b.2.2).1 <;>
    by_cases hSpectator : (S a.2.2).2 = (S b.2.2).2 <;>
    by_cases hRaw : (E x).2 = (E y).2 <;>
    simp only [hCheck,hSpectator,hRaw,and_true,and_false,if_true,if_false,
      mul_one,mul_zero,zero_mul]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
