import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhysicalInput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The original H pairs and all external coordinates on the post-syndrome
register are untouched by the original inverse CNOTs. -/
noncomputable def originalDecoderSyndromeFreshInput (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (η : P.OriginalDecoderExternalReference node member → ℂ)
    (r : AmbientPacketReference (P.syndromePlace node member)) : ℂ :=
  let x := P.originalDecoderFullInputBasis node member (0,r)
  η x.2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π (keys j).1 (keys j).2
    (x.1 ⟨j,Nat.zero_le _⟩).2 (x.2.2.1 j)

private theorem decoderEncodedPhaseInput_factors {R A : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (ext : A → R) (η : R → ℂ) (f : A → ℂ)
    (a : RegisterBasis v 42) (r : A) :
    encodeRegister v 42 π k (decodedPhaseInput (fun t => η (ext t)*f t)) a r =
      encodeRegister v 42 π k (decodedPhaseInput η) a (ext r)*f r := by
  unfold encodeRegister
  simp only [decodedPhaseInput_factorReference,Finset.sum_mul,mul_assoc]

/-- Through the actual inverse CNOTs, clean original syndrome data
and its original fresh H pairs become the exact complete padded
Bell bank on the decoder's physical input chart. -/
theorem originalDecoderFullSyndromePrepare_cleanInput (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (η : P.OriginalDecoderExternalReference node member → ℂ) :
    let pair := originalDecoderSplitInputPads v (k,keys)
    let pad := originalDecoderRetainedPad π pair.2 (1 : Matrix (P.OriginalDecoderExternalReference node member)
      (P.OriginalDecoderExternalReference node member) ℂ)
    let ξ (a : RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)) :=
      applyRegisterPads π k (sourceClearSyndromeData v
        (originalDecoderSyndromeLogicalPhase (P.originalDecoderSyndromeFreshInput node member π keys η))) a.1 a.2
    let W := P.originalDecoderFullSyndromePrepare node member
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    W *ᵥ ξ = originalDecoderPadMatrix π pair.1 pad 0 *ᵥ (fun a => φ (fun j => a.1 ⟨j,Nat.zero_le _⟩) a.2) := by
  intro pair pad ξ W ψ φ
  let E := P.originalDecoderFullInputBasis node member
  let k' := runThreeBlockCnotKeys outerDecoderGates k
  have hKeys : originalDecoderRestoreDataKeys pair.2 pair.1 = k' := by
    unfold pair
    rw [originalDecoderSplitInputPads_apply]
    exact (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm_apply_apply k'
  have hFreshKeys : originalDecoderRestoreFreshKeys pair.2 pair.1 = keys := by
    unfold pair
    rw [originalDecoderSplitInputPads_apply]
    funext j
    exact Prod.eta (keys j)
  funext x
  obtain ⟨⟨a,r⟩,rfl⟩ := E.surjective x
  let x := E (a,r)
  let w (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  have hDirect : (W *ᵥ ξ) x = originalDecoderCleanPhysicalInput π pair.2 pair.1 η w x.2 := by
    change (P.originalDecoderFullSyndromePrepare node member *ᵥ ξ) (E (a,r)) = _
    rw [P.originalDecoderFullSyndromePrepare_apply]
    rw [originalDecoderCnotAfterSyndrome_clean]
    let e := selectedRegister originalDecoderDataSlots (Report v)
    have hJoin : e.symm (fun j => (w j).1,x.2.1) = a := e.symm_apply_apply a
    have hExt : (E (0,r)).2.2.2 = x.2.2.2 := rfl
    unfold originalDecoderCleanPhysicalInput
    dsimp only
    rw [hJoin,hKeys,hFreshKeys]
    unfold originalDecoderSyndromeFreshInput
    rw [decoderEncodedPhaseInput_factors]
    change _ = _
    rw [hExt]; rfl
  rw [hDirect]
  have hPad := originalDecoderCleanPhysicalInput_pad π pair.2 pair.1 η
  dsimp only at hPad
  have hf := congrFun (congrFun hPad w) x.2
  rw [hf]
  have hx : (w ∘ Subtype.val,x.2) = x := by
    apply Prod.ext _ rfl
    funext j
    exact congrArg x.1 (Subtype.ext rfl)
  have hp := originalDecoderPadMatrix_input π pair.1 pad φ w x.2
  dsimp only at hp
  rw [hx] at hp
  refine Eq.trans ?_ hp.symm
  let R := P.OriginalDecoderRetainedBasis node member
  let f := encryptBellPackets v 11 π (fun j => (pair.1 j).1) (fun j => (pair.1 j).2) φ w
  exact congrArg (fun I : Fintype R => @Matrix.mulVec R R ℂ _ I pad f x.2) (Subsingleton.elim _ _)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
