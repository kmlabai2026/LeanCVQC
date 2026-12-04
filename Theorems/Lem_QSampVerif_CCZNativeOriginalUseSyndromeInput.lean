import Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Tape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

private theorem sourceClearSyndromeData_mulRef {R S : Type*} (v : ℕ)
    (f : R → ℂ) (e : R → S) (ψ : Blocks Logical → S → ℂ) (a : RegisterBasis v 42) (r : R) :
    sourceClearSyndromeData v (fun w u => f u * ψ w (e u)) a r =
      f r * sourceClearSyndromeData v ψ a (e r) := by
  unfold sourceClearSyndromeData encodeRegister encodeThree
  simp only [Finset.mul_sum, mul_ite, mul_zero, mul_left_comm]

private theorem syndromeLiveOperator_mulRef {R S : Type*} {v : ℕ} (i : Fin 14)
    (M : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (f : R → ℂ) (e : R → S) (ψ : Blocks Logical → S → ℂ) (a : RegisterBasis v 42) (r : R) :
    syndromeLiveOperator i M (sourceClearSyndromeData v (fun w u => f u * ψ w (e u))) a r =
      f r * syndromeLiveOperator i M (sourceClearSyndromeData v ψ) a (e r) := by
  unfold syndromeLiveOperator Matrix.mulVec dotProduct
  simp only [sourceClearSyndromeData_mulRef,Finset.mul_sum,mul_left_comm]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev External := P.OriginalUseSyndromeExternal node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)

/-- Read the original lower outputs, keeping their invocation grouping
in the actual post-injection syndrome reference. -/
noncomputable def originalUseSyndromeLowerBank (r : P.Ref node member) : Fin 14 → RegisterBasis v 6 :=
  fun i j => (P.originalUseSyndromeReferenceBasis node member r).1 (i,j)

theorem originalUseSyndromeBoundary_lowerBank (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr Cuts (P.External node member)) :
    P.originalUseSyndromeLowerBank node member (P.originalUseSyndromeBoundary node member split tr x).2 =
      (nativeUseLayerTerminalEquiv v split tr _ x).1.2 := by
  funext i j
  let e : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  obtain ⟨⟨g,r⟩,rfl⟩ := e.surjective j
  exact P.originalUseSyndromeBoundary_lower node member split tr x i g r

/-- The exact one-bad clear loaded injection branch on the physical
syndrome chart. Its local operator reads the bad invocation's original
lower register coherently, and the other thirteen unchanged lower
registers remain in the same external pure amplitude. -/
theorem originalUseOneBadLoadedBranch_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Tape v)
    (hLow : ∀ i : NativeUseOtherInvocations bad, nativeUseLayerLocallyLow v i 0 Cuts q)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (ψ : Blocks Logical → P.External node member → ℂ)
    (x : NativeUseLayerRegister v split tr Cuts (P.External node member)) :
    let a := P.originalUseSyndromeBoundary node member split tr x
    let R := P.originalUseSyndromeReferenceBasis node member
    let lower := P.originalUseSyndromeLowerBank node member
    let K (r : P.Ref node member) := nativeUseBadWorkingKraus v split tr π magic (nativeUseOneBadLocalMask v bad q)
      (b bad) (nativeUseOneBadLocalWords v split tr π raw b bad y) (lower r bad) * nativeUseBadIdealCCZ v
    let φ (j : Blocks Logical) (r : P.Ref node member) :=
      (nativeUseOtherBranchGain v split tr π raw b bad q y * oneBadGoodLower v tr bad (lower r)) *
        (sign (parity j.1 j.2.1 j.2.2) * ψ j (R r).2)
    nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y (nativeUseOneBadBareInput v bad magic
      (fun a d r => encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad ψ l d t) a r)) x =
        syndromeLiveOperator bad (K a.2) (sourceClearSyndromeData v φ) a.1 a.2 := by
  intro a R lower K φ
  let e (r : P.Ref node member) := (R r).2
  let f (r : P.Ref node member) := nativeUseOtherBranchGain v split tr π raw b bad q y *
    oneBadGoodLower v tr bad (lower r)
  let ξ (j : Blocks Logical) (r : P.External node member) := sign (parity j.1 j.2.1 j.2.2) * ψ j r
  change _ = syndromeLiveOperator bad (K a.2) (sourceClearSyndromeData v (fun j r => f r * ξ j (e r))) a.1 a.2
  rw [syndromeLiveOperator_mulRef]
  have hLower : lower a.2 = (nativeUseLayerTerminalEquiv v split tr _ x).1.2 :=
    P.originalUseSyndromeBoundary_lowerBank node member split tr x
  have hRef : e a.2 = x.2 := by
    let B := nativeUseLayerSyndromeBankEquiv v split tr x
    change (R (R.symm B.2)).2 = x.2
    rw [Equiv.apply_symm_apply]
    rfl
  have hData : a.1 = nativeUseLayerSyndromeData v split tr x :=
    P.originalUseSyndromeBoundary_data node member split tr x
  have h := nativeUseOneBadOuter_postUse_syndrome v split tr π raw b bad q hLow y aux magic ψ x
  dsimp only at h
  unfold K f
  rw [hLower,hRef,hData]
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
