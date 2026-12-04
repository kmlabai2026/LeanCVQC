import Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeGoodInput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Lower (v : ℕ) := Fin 14 → RegisterBasis v 6

/-- The normalized logical plus input of the original three outer
blocks with the physical decoder H bank left unopened. -/
noncomputable def originalNodePlusDecoderInput
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (η : P.Passive node member → ℂ) (_ : Blocks Logical) (s : P.Spectator node member) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 *
    (P.originalNodeLoadedDecoderAuxiliary node member π keys s * η (s.1,s.2.2))

/-- An arbitrary coherent coefficient on the actual retired use words
feeds the same phased original decoder input. Both original fresh H
endpoints and the passive spectators remain exactly in place. -/
theorem originalNodeSyndromePhase_decoderInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (η : P.Passive node member → ℂ)
    (c : Lower v → ℂ) (a : Blocks Logical) (r : P.Ref node member) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let h := P.originalNodeLoadedSpectators node member ((E y).1).2
    let ψ := P.originalNodePlusDecoderInput node member π keys η
    let f (t : P.OriginalDecoderExternalReference node member) :=
      c (P.originalUseDecoderLowerBank node member t) *
        η (P.originalNodeDecoderPassiveSpectators node member split tr t)
    c (P.originalUseSyndromeLowerBank node member r) * (PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ψ a h) =
      originalDecoderSyndromeLogicalPhase (P.originalDecoderSyndromeFreshInput node member π keys f) a r := by
  intro E y h ψ f
  let D := P.originalDecoderFullInputBasis node member (0,r)
  let H := ∏ g : Fin 11, encryptedHadamardResource v π (keys g).1 (keys g).2
    (D.1 ⟨g,Nat.zero_le _⟩).2 (D.2.2.1 g)
  have hA : P.originalNodeLoadedDecoderAuxiliary node member π keys h = H :=
    P.originalNodeLoadedDecoderAuxiliary_syndrome node member split tr π keys r
  have hS : (h.1,h.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2 :=
    P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  have hL : P.originalUseDecoderLowerBank node member D.2.2.2 = P.originalUseSyndromeLowerBank node member r :=
    P.originalUseDecoderLowerBank_syndrome node member 0 r
  let b := PauliBinary.sign (parity a.1 a.2.1 a.2.2)
  let z := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6
  change c (P.originalUseSyndromeLowerBank node member r) *
      (b * (z * (P.originalNodeLoadedDecoderAuxiliary node member π keys h * η (h.1,h.2.2)))) =
    b * z * ((c (P.originalUseDecoderLowerBank node member D.2.2.2) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2)) * H)
  rw [hA,hS,hL]
  ac_rfl

/-- The original all-good loaded terminal logical row becomes the exact
physical inverse-CNOT decoder input with the original lower gain. -/
theorem originalNodeGoodSyndromeLogicalInput_decoder
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (η : P.Passive node member → ℂ) :
    let ψ := P.originalNodePlusDecoderInput node member π keys η
    let f (t : P.OriginalDecoderExternalReference node member) :=
      (∏ i, nativeUseClearLower v tr 3 (P.originalUseDecoderLowerBank node member t i)) *
        η (P.originalNodeDecoderPassiveSpectators node member split tr t)
    P.originalNodeSyndromeLogicalInput node member split tr ψ =
      originalDecoderSyndromeLogicalPhase (P.originalDecoderSyndromeFreshInput node member π keys f) := by
  intro ψ f
  funext a r
  exact P.originalNodeSyndromePhase_decoderInput node member split tr π keys η
    (fun l => ∏ i, nativeUseClearLower v tr 3 (l i)) a r

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
