import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev LowerPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private abbrev External := P.OriginalUseSyndromeExternal node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)

/-- Exactly the selected native lower pads act on the syndrome reference.
All other original physical wires in that reference remain carried. -/
noncomputable def originalUseSyndromeReferencePad (π : Equiv.Perm (Positions v)) (d : LowerPads v) :
    Matrix (P.Ref node member) (P.Ref node member) ℂ :=
  let E := P.originalUseSyndromeReferenceBasis node member
  (packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ
    (1 : Matrix (P.External node member) (P.External node member) ℂ)).submatrix E E

/-- Transfer the exact original terminal pad through the 140-use-to-syndrome
boundary, retaining the independently sampled live and lower pad tables. -/
theorem originalUseSyndromeBoundary_pad (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : LivePads v) (d : LowerPads v) :
    let E := P.originalUseSyndromeBoundary node member split tr
    (nativeUseLayerTerminalPadMatrix v split tr π l d).submatrix E.symm E.symm =
      packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ P.originalUseSyndromeReferencePad node member π d := by
  intro E
  let S := P.originalUseSyndromeReferenceBasis node member
  let B := nativeUseLayerSyndromeBankEquiv (Ref := P.External node member) v split tr
  let T := nativeUseLayerTerminalPadMatrix (Ref := P.External node member) v split tr π l d
  let A := packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l)
  let R := packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ
    (1 : Matrix (P.External node member) (P.External node member) ℂ)
  have h₁ : T.submatrix B.symm B.symm = A ⊗ₖ R :=
    nativeUseLayerTerminalPadMatrix_syndromeBank v split tr π l d
  let C := (Equiv.refl (RegisterBasis v 42)).prodCongr S
  have h₂ : (B.symm : _ → _) ∘ (C : _ → _) = E.symm := rfl
  change T.submatrix E.symm E.symm = A ⊗ₖ R.submatrix S S
  rw [← h₂,← Matrix.submatrix_submatrix,h₁]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
