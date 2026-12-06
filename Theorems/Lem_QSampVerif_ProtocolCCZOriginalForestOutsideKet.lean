import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureKet
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalOutsideGroupSplit
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestExterior

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10900
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

private abbrev LiveAt (member : R.Members) (j i : R.Roots) (node : CCZTreeNode depth) :=
  {a : MagicSource depth // a ∈ cczLiveSources (R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val i) ∧
    ∀ r : Fin 3, (.inl (i,a.packet (member i) r) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node}
private abbrev SupplyAt (member : R.Members) (j i : R.Roots) (node : CCZTreeNode depth) :=
  {n : CCZTreeNode depth // n ∈ R.originalCCZTreeRest (R.literalForestNodeEquiv (j,node)).val i ∧
      ∀ p : CCZNodeAuxPacket,
        (.inl (i,.inr (n,p)) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node}

private theorem outsideSupplies_nodup (j i : R.Roots) (node : CCZTreeNode depth) :
    (R.originalCCZOutsideSupplies j node i).Nodup := by
  by_cases h : i = j
  · simp only [originalCCZOutsideSupplies,if_pos h]
    exact (cczTreeNodeOrder_nodup _).drop
  · simp only [originalCCZOutsideSupplies,if_neg h,originalCCZTreeRest]
    exact (cczTreeNodeOrder_nodup _).drop

/-- The exact original exterior product uses all the untouched live
groups, separated from the fixed retired reports and spectator. -/
theorem originalCCZForestTreeOutsideKet_eq_groupProduct
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient) (x : Qubits ambient) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear pad j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear pad order fresh retired blank j
    P.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done tail node (retired j) ext x =
      (∏ a, R.originalCCZForestOutsideCipherGroup B hJobs member j node gates reports hSlots clear order fresh pad x a) *
        ((∏ i : R.Roots, retired i x) * blank x) := by
  intro k P column done tail ext
  let source (i : R.Roots) (a : MagicSource depth) :=
    (R.originalCCZReplayBlock B hJobs i).originalArbitrarySourceColumn (member i)
      (R.originalCCZForestPaddedColumns member clear pad i) a x
  let aux (i : R.Roots) (n : CCZTreeNode depth) (u : CCZPreparedAuxJob) :=
    (R.originalCCZReplayBlock B hJobs i).auxRootColumn gates reports B.keyDigits hSlots n u x
  let freshKet := R.originalCCZForestFreshKet order fresh pad x
  let live (i : R.Roots) := R.originalCCZOutsideSources j node i
  let supplied (i : R.Roots) := R.originalCCZOutsideSupplies j node i
  let value (i : R.Roots) := (∏ a ∈ live i, source i a) *
    (supplied i |>.map (fun n => ∏ u : CCZPreparedAuxJob, aux i n u)).prod
  have hProd :
      (∏ a, R.originalCCZForestOutsideCipherGroup B hJobs member j node gates reports hSlots clear order fresh pad x a) =
        (∏ i, value i) * freshKet := by
    let G := R.OriginalCCZForestOutsideGroup (lam := lam) (C := C) member j node
    let L := Σ i : R.Roots, R.LiveAt (lam := lam) (C := C) member j i node
    let W := Σ i : R.Roots, R.SupplyAt (lam := lam) (C := C) member j i node × CCZPreparedAuxJob
    let f := R.originalCCZForestOutsideCipherGroup B hJobs member j node gates reports hSlots clear order fresh pad x
    let original : Fintype G := inferInstance
    change @Finset.prod G ℂ _ (@Finset.univ G original) f = _
    letI enumL : Fintype L := Fintype.ofFinite _
    letI enumW : Fintype W := Fintype.ofFinite _
    letI : Fintype (L ⊕ W) := instFintypeSum _ _
    let enum : Fintype G := instFintypeSum (L ⊕ W) (OriginalTargetFreshGroup lam C)
    rw [show original = enum from Subsingleton.elim _ _]
    change @Finset.prod ((L ⊕ W) ⊕ OriginalTargetFreshGroup lam C) ℂ _ (@Finset.univ _ enum) f =
      (∏ i, value i) * freshKet
    have hL : (∏ a : L, f (.inl (.inl a))) = ∏ i : R.Roots, ∏ a ∈ live i, source i a := by
      letI (i : R.Roots) : Fintype (R.LiveAt (lam := lam) (C := C) member j i node) := Fintype.ofFinite _
      change @Finset.prod L ℂ _ (@Finset.univ L enumL) (fun a => f (.inl (.inl a))) = _
      have hEnum : enumL = Sigma.instFintype := Subsingleton.elim _ _
      rw [hEnum,Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      exact (Finset.prod_subtype (live i) (R.originalCCZOutsideSources_mem (lam := lam) (C := C) member j node i) (source i)).symm
    have hW : (∏ a : W, f (.inl (.inr a))) =
        ∏ i : R.Roots, (supplied i |>.map (fun n => ∏ u : CCZPreparedAuxJob, aux i n u)).prod := by
      letI (i : R.Roots) : Fintype (R.SupplyAt (lam := lam) (C := C) member j i node) := Fintype.ofFinite _
      change @Finset.prod W ℂ _ (@Finset.univ W enumW) (fun a => f (.inl (.inr a))) = _
      have hEnum : enumW = Sigma.instFintype := Subsingleton.elim _ _
      rw [hEnum,Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.prod_prod_type,← List.prod_toFinset _ (R.outsideSupplies_nodup j i node)]
      exact (Finset.prod_subtype (supplied i).toFinset
        (fun a => List.mem_toFinset.trans (R.originalCCZOutsideSupplies_mem (lam := lam) (C := C) member j node i a))
        (fun n => ∏ u : CCZPreparedAuxJob, aux i n u)).symm
    rw [show @Finset.prod G ℂ _ (@Finset.univ G enum) f = ((∏ a : L, f (.inl (.inl a))) *
      (∏ a : W, f (.inl (.inr a)))) * freshKet by
      letI : Fintype G := enum
      rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
      rfl,hL,hW,← Finset.prod_mul_distrib]
  rw [hProd,Fintype.prod_eq_mul_prod_compl j,Fintype.prod_eq_mul_prod_compl j]
  unfold originalArbitraryFrontierOutside
  have hHere : value j = (∏ a ∈ cczLiveSources done \ node.childSources, source j a) *
      (tail.map (fun n => ∏ u : CCZPreparedAuxJob, aux j n u)).prod := by
    simp only [value,live,supplied,originalCCZOutsideSources,originalCCZOutsideSupplies,if_true,done,tail,k]
  have hOther : (∏ i ∈ ({j}ᶜ : Finset R.Roots),
      R.originalCCZForestTreeKet B hJobs k member gates reports hSlots clear pad i x * retired i x) =
    (∏ i ∈ ({j}ᶜ : Finset R.Roots), value i) * ∏ i ∈ ({j}ᶜ : Finset R.Roots), retired i x := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ j := by simpa using hi
    apply congrArg (· * retired i x)
    simp only [originalCCZForestTreeKet,originalArbitraryFrontier,value,live,supplied,originalCCZOutsideSources,
      originalCCZOutsideSupplies,if_neg hne,Pi.one_apply,mul_one]
    rfl
  simp only [ext,originalCCZForestTreeExternalKet,hOther,hHere]
  change (∏ a ∈ cczLiveSources done \ node.childSources, source j a) *
      ((tail.map (fun n => ∏ u : CCZPreparedAuxJob, aux j n u)).prod * _) = _
  dsimp only [freshKet]
  ac_rfl

/-- The exact exterior of a node is a normalized live product on its
independent original pad table times the fixed carried spectator.
This is the input appearing in the physical first-high bound. -/
theorem originalCCZForestTreeOutsideKet_eq_padded
    (hPerm : B.perm = flatTrapPermutation R.π)
    (member : R.Members) (j : R.Roots) (node : CCZTreeNode depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Clear) (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C)
    (hFresh : ∀ i : R.Roots, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (retired : R.Roots → QState ambient) (blank : QState ambient)
    (leaf : R.Roots → Fin (14^depth) → Bool) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let q := R.originalCCZForestPlaceOn geom J
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k member)
    let E := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
    let keys r := pad (R.originalCCZForestOutsideGroupSlot (E.symm r))
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B hJobs member j node gates reports hSlots clear order)
    let column := R.originalCCZForestPaddedColumns member clear pad j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear pad order fresh retired blank j
    let ξ := R.originalCCZForestExterior all retired blank
    R.OriginalCCZForestClearInvariant leaf k clear →
    (∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix k i) (retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    (∀ (i : R.Roots) n, n ∈ R.originalCCZTreeRest k i → ∀ p : CCZNodeAuxPacket, pad (.inl (i,.inr (n,p))) =
      (R.originalCCZReplayBlock B hJobs i).originalPacketPad (.inr (n,p)) B.keyDigits) →
    nativePlainMass φ = 1 ∧
      ∀ x : Qubits ambient,
        P.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done tail node (retired j) ext x =
          (packetBankPadMatrix R.π keys *ᵥ φ) (ambientPacketBasis q x).1 * ξ (ambientPacketBasis all x).2 := by
  intro k P geom J q all E keys φ column done tail ext ξ hClear hRetired hBlank hAux
  refine ⟨R.originalCCZForestPreparedOutsideProduct_weight B hJobs member j node gates reports hSlots clear order leaf hClear,?_⟩
  intro x
  have hOut := R.originalCCZForestTreeOutsideKet_eq_groupProduct B hJobs member j node gates reports hSlots clear pad order fresh retired blank x
  have hPad := R.originalCCZForestPreparedOutsideProduct_cipher B hJobs hRoster hPerm member j node gates reports hSlots
    clear order fresh hFresh pad hAux x
  have hEnv := R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh k
    (R.literalForestNodeEquiv (j,node)).isLt.le member retired blank hRetired hBlank x
  exact hOut.trans (congrArg₂ (· * ·) hPad.symm hEnv.symm)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
