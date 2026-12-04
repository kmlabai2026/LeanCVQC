import Theorems.Lem_QSampVerif_CCZNativeOriginalUseDecoderReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActualDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOneBadOutcome

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix


namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev External := P.OriginalDecoderExternalReference node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

/-- The original inverse CNOT output with the reconstructed data error
is the same physically placed padded Bell bank with one exact original
data-register fault. The coherent lower-packet coefficients lie in η,
outside the eleven fresh pairs. -/
theorem originalDecoderFullSyndromePrepare_reconstructedPacked (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (bad : Fin 14)
    (syn : SyndromeRegisters (Pad (Positions v))) (η : P.External node member → ℂ) :
    let R := reconstructedTriple bad (unpermuteSyndromeFlips π syn)
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase
      (P.originalDecoderSyndromeFreshInput node member π keys η))
    let ξ (a : P.Input node member) := applyRegisterPads π k (syndromeLivePauli bad R D) a.1 a.2
    let W := P.originalDecoderFullSyndromePrepare node member
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let s := decoderPadCommutationPhase bad syn k
    let φ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : P.External node member) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k' (decodedPhaseInput η)) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2
    W *ᵥ ξ = s • originalDecoderPackedInput φ := by
  intro R D ξ W Q k' s φ
  let E := P.originalDecoderFullInputBasis node member
  funext x
  obtain ⟨⟨a,r⟩,rfl⟩ := E.surjective x
  let x := E (a,r)
  let b : Fin 11 → BellRecord v := fun j => ((x.1 ⟨j,Nat.zero_le _⟩).2,x.2.2.1 j)
  change (P.originalDecoderFullSyndromePrepare node member *ᵥ ξ) (E (a,r)) = _
  rw [P.originalDecoderFullSyndromePrepare_apply,originalDecoderCnotAfterSyndrome_reconstructed]
  have hJoin : (selectedRegister originalDecoderDataSlots (Report v)).symm
      (fun j => (x.1 ⟨j,Nat.zero_le _⟩).1,x.2.1) = a :=
    (selectedRegister originalDecoderDataSlots (Report v)).symm_apply_apply a
  change s * applyRegisterPads (Equiv.refl _) Q
      (encodeRegister v 42 π k' (decodedPhaseInput (P.originalDecoderSyndromeFreshInput node member π keys η))) a r =
    s * φ ((selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (x.1 ⟨j,Nat.zero_le _⟩).1,x.2.1)) b x.2.2.2
  rw [hJoin]
  apply congrArg (s * ·)
  let c (t : AmbientPacketReference (P.syndromePlace node member)) :=
    ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
      ((E (0,t)).1 ⟨j,Nat.zero_le _⟩).2 ((E (0,t)).2.2.1 j)
  have hFresh : P.originalDecoderSyndromeFreshInput node member π keys η =
      fun t => η ((E (0,t)).2.2.2) * c t := rfl
  unfold φ
  rw [hFresh]
  simp only [registerPads_explicit,encodeRegister,decodedPhaseInput_factorReference,Finset.sum_mul,mul_assoc]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
