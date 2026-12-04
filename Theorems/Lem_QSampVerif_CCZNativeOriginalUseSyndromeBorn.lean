import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeJoint
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseGoodSyndrome

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Tape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

private noncomputable def syndromeAuxAmplitude {v : ℕ} (A : SyndromeRegisters (Report v → Unit → ℂ))
    (a : SyndromeRegisters (Report v)) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (a.1 j c) ()) * (∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (a.2 j c) ())

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev External := P.OriginalUseSyndromeExternal node member
private abbrev Joint := P.OriginalUseSyndromeJointRef node member

/-- The all-good original native use terminal amplitude is the exact
unmeasured physical input of syndrome extraction, including its fresh
unopened ancillary preparation and all fourteen lower registers. -/
theorem originalUseGoodTerminal_syndromeInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : Blocks Logical → P.External node member → ℂ)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let R := P.originalUseSyndromeReferenceBasis node member
    let L := P.originalUseSyndromeLowerBank node member
    let ψ' (j : Blocks Logical) (r : P.Joint node member) := syndromeAuxAmplitude A r.1 * ψ j r.2
    let ideal (d : NativeUseLayerData) (r : P.Joint node member) :=
      encodeThree ψ' (transversalBasis (transversalQuestions.symm d)) r
    let φ (j : Blocks Logical) (r : P.Ref node member) :=
      (∏ i, nativeUseClearLower v tr 3 (L r i)) * (PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j (R r).2)
    nativeUseClearLayerEncode v split tr b Cuts (fun a => nativeUseLayerIdealCCZ ideal (nativeUseLayerFinalBits a)) =
      ambientPacketState (P.syndromePlace node member) (syndromeReadProduct (sourceClearSyndromeData v φ) A) ∘ E := by
  intro E R L ψ' ideal φ
  rw [P.originalUseSyndromeJointBoundary_input]
  funext x
  have h := originalUseGoodTerminal_syndrome split tr b ψ' x
  dsimp only at h
  rw [h]
  let a := nativeUseLayerSyndromeData v split tr x
  let l := (nativeUseLayerTerminalEquiv v split tr _ x).1.2
  let r := R.symm (fun z => l z.1 z.2,x.2.2)
  let ξ (j : Blocks Logical) (t : P.External node member) := PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j t
  let f (t : P.Ref node member) := ∏ i, nativeUseClearLower v tr 3 (L t i)
  have hLeft : (fun j (t : P.Joint node member) => PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ' j t) =
      fun j t => syndromeAuxAmplitude A t.1 * ξ j t.2 := by
    funext j t
    exact mul_left_comm _ _ _
  have hR : R r = (fun z => l z.1 z.2,x.2.2) := R.apply_symm_apply _
  have hL : L r = l := by
    funext i j
    change (R r).1 (i,j) = l i j
    rw [hR]
  change (∏ i, nativeUseClearLower v tr 3 (l i)) *
      sourceClearSyndromeData v _ a x.2 = syndromeAuxAmplitude A x.2.1 * sourceClearSyndromeData v φ a r
  rw [hLeft,sourceClearSyndromeData_mulRef]
  change _ = syndromeAuxAmplitude A x.2.1 * sourceClearSyndromeData v (fun j t => f t * ξ j (R t).2) a r
  rw [sourceClearSyndromeData_mulRef]
  unfold f
  rw [hL,hR]
  exact mul_left_comm _ _ _

/-- The one-bad original native use row gives the exact initially
opened syndrome amplitude. Its error operator reads only the same
original lower coordinate inside the reference, while the unopened
syndrome packets feed their prescribed fresh ancilla factor. -/
theorem originalUseOneBadTerminal_syndromeInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Tape v)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 Cuts q)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (ψ : Blocks Logical → P.External node member → ℂ)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalUseSyndromeJointBoundary node member split tr
    let R := P.originalUseSyndromeReferenceBasis node member
    let L := P.originalUseSyndromeLowerBank node member
    let ψ' (j : Blocks Logical) (r : P.Joint node member) := syndromeAuxAmplitude A r.1 * ψ j r.2
    let K (r : P.Ref node member) := nativeUseBadWorkingKraus v split tr π magic
      (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (L r bad) * nativeUseBadIdealCCZ v
    let φ (j : Blocks Logical) (r : P.Ref node member) :=
      (nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (L r)) *
        (PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j (R r).2)
    let D (a : RegisterBasis v 42) (r : P.Ref node member) :=
      syndromeLiveOperator bad (K r) (sourceClearSyndromeData v φ) a r
    nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y (nativeUseOneBadBareInput v bad magic
      (fun a d r => encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad ψ' l d t) a r)) =
      ambientPacketState (P.syndromePlace node member) (syndromeReadProduct D A) ∘ E := by
  intro E R L ψ' K φ D
  rw [P.originalUseSyndromeJointBoundary_input]
  funext x
  have h := nativeUseOneBadOuter_postUse_syndrome v split tr π raw b bad q hLow y aux magic ψ' x
  dsimp only at h
  rw [h]
  let a := nativeUseLayerSyndromeData v split tr x
  let l := (nativeUseLayerTerminalEquiv v split tr _ x).1.2
  let r := R.symm (fun z => l z.1 z.2,x.2.2)
  let ξ (j : Blocks Logical) (t : P.External node member) := PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j t
  let f (t : P.Ref node member) := nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (L t)
  have hLeft : (fun j (t : P.Joint node member) => PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ' j t) =
      fun j t => syndromeAuxAmplitude A t.1 * ξ j t.2 := by
    funext j t
    exact mul_left_comm _ _ _
  have hR : R r = (fun z => l z.1 z.2,x.2.2) := R.apply_symm_apply _
  have hL : L r = l := by
    funext i j
    change (R r).1 (i,j) = l i j
    rw [hR]
  let J := nativeUseBadWorkingKraus v split tr π magic
      (nativeUseOneBadLocalMask v bad q) (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y)
      (l bad) * nativeUseBadIdealCCZ v
  change _ * syndromeLiveOperator bad J (sourceClearSyndromeData v _) a x.2 =
      syndromeAuxAmplitude A x.2.1 * D a r
  rw [hLeft,syndromeLiveOperator_mulRef]
  change _ = syndromeAuxAmplitude A x.2.1 *
    syndromeLiveOperator bad (K r) (sourceClearSyndromeData v (fun j t => f t * ξ j (R t).2)) a r
  rw [syndromeLiveOperator_mulRef]
  unfold f K
  rw [hL,hR]
  exact mul_left_comm _ _ _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
