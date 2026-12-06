import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryLeafInput

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12800

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → Word (jobs[j].resourceRows v) → ℂ

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem originalNodeLoadedOutside_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    ((nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)).2).2.2 =
      (P.fullNodeBankBasis node member x).2 := by
  unfold originalNodeLoadedInputBasis
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

/-- The clear child product and one joint outside amplitude in the
original node's passive carrier. -/
def originalNodeChildrenClearInput (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient) :
    (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ :=
  fun u r =>
    (∏ i : Fin 14, clear i (u i)) *
    external ((P.fullNodeBankBasis node member).symm (0,r.2))

/-- The arbitrary input of the first original node uses the fourteen
clear selected leaf columns and the same untouched outside factor.
All original child pads remain in the physical packet encryption. -/
def originalBottomNodeClearInput (hBottom : node.1.val+1 = depth)
    (clear : Columns v depth (cczGlobalJobs depth before after)) (external : QState ambient) :
    (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ :=
  P.originalNodeChildrenClearInput node member
    (fun i => P.originalCCZLeafClearColumn clear (node.childLeaf i hBottom)) external

private theorem originalBottomNodeOutside_at (x : Qubits ambient)
    (a : {w : Fin ambient // w ∉ Set.range (P.fullBankPlace node member)}) :
    (P.fullNodeBankBasis node member x).2 a = x a.1 := rfl

/-- The canonical fill of the current full bank leaves any outside
amplitude on the same original coordinates. -/
theorem originalNodeFullBankOutside_read (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) (x : Qubits ambient) :
    external ((P.fullNodeBankBasis node member).symm (0,(P.fullNodeBankBasis node member x).2)) = external x := by
  let B := P.fullNodeBankBasis node member
  let y := B.symm (0,(B x).2)
  have hOut := congrArg Prod.snd (B.apply_symm_apply (0,(B x).2))
  change (B y).2 = (B x).2 at hOut
  apply hAway
  intro w hw
  let a : {w : Fin ambient // w ∉ Set.range (P.fullBankPlace node member)} := ⟨w,hw⟩
  have hY := P.originalBottomNodeOutside_at node member y a
  have hX := P.originalBottomNodeOutside_at node member x a
  exact hY.symm.trans ((congrFun hOut a).trans hX)

/-- The original packet pads on a clear CCZ leaf or retained column. -/
def originalPaddedChildColumn (π : Equiv.Perm (Positions v))
    (K : RegisterKeys v 3) (clear : RegisterBasis v 3 → ℂ) (a : RegisterBasis v 3) : ℂ :=
  (∏ r : Fin 3, sign ((K r).z ⬝ᵥ (a r+(K r).x))) * clear (fun r => rawZIndex π (K r) (a r))

/-- At any original node, the physical enciphered child product and
the prepared Four auxiliaries carry the same outside factor into the
encoder. Child columns may come from either the graph or earlier
original decoder outputs. -/
theorem originalNodeChildrenCipherColumn_ofPad
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let η := P.originalNodeChildrenClearInput node member clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (clear i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          P.originalNodePostFourProduct node π K order x) * external x := by
  intro η ξ hMember x
  let E := nativeUseLayerInitialEquiv v split tr (P.OriginalNodeLoadedReference node member)
  let chart := E (P.originalNodeLoadedInputBasis node member split tr x)
  let kid (i : Fin 14) (r : Fin 3) := P.decoderPacketReport x (node.childPacket member i r)
  let phase (i : Fin 14) := ∏ r : Fin 3, sign ((child i r).z ⬝ᵥ (kid i r + (child i r).x))
  let u (i : Fin 14) (r : Fin 3) := rawZIndex π (child i r) (kid i r)
  have hη : η u (chart.2.1,chart.2.2.2) = (∏ i, clear i (u i)) * external x := by
    have hOutside := P.originalNodeLoadedOutside_eq node member split tr x
    change chart.2.2.2 = _ at hOutside
    change ((∏ i, clear i (u i)) * external ((P.fullNodeBankBasis node member).symm (0,chart.2.2.2))) = _
    rw [hOutside,P.originalNodeFullBankOutside_read node member external hAway x]
  have hInput := P.originalNodePostFour_arbitraryCipherColumn node member π K order split tr child b η hMember x
  change P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
    ((∏ i, phase i) * η u (chart.2.1,chart.2.2.2)) *
      P.originalNodePostFourProduct node π K order x at hInput
  change _ = ((∏ i : Fin 14, phase i * clear i (u i)) *
    P.originalNodePostFourProduct node π K order x) * external x
  rw [hInput,hη,Finset.prod_mul_distrib]
  ac_rfl

/-- On the original recorded keys the prepared auxiliary factor is
exactly the physical product of this node's selected Four roots. -/
theorem originalNodeChildrenCipherColumn_eq
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (child : Fin 14 → RegisterKeys v 3)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    let η := P.originalNodeChildrenClearInput node member clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (clear i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x := by
  intro K π order η ξ hMember x
  rw [P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x]
  exact P.originalNodeChildrenCipherColumn_ofPad node member π K order split tr b child clear external hAway hMember x

/-- The first original encoder consumes exactly the arbitrary padded
graph leaves on its fourteen original child addresses, with all
prescribed Four supplies and the unchanged outside amplitude. -/
theorem originalBottomNodeCipherColumn_eq
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (hBottom : node.1.val+1 = depth)
    (columns clear : Columns v depth (cczGlobalJobs depth before after)) (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let leaf (i : Fin 14) := node.childLeaf i hBottom
    let row (i : Fin 14) := originalCCZRosterLeaf (before := before) (after := after) (leaf i)
    let child (i : Fin 14) (r : Fin 3) := P.originalPacketPad (node.childPacket member i r) hDigits
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    let η := P.originalBottomNodeClearInput node member hBottom clear external
    let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    (∀ i, columns (row i).1 (row i).2 =
      wordPadMatrix (F.originalLeafPads (row i).1 (row i).2.val) *ᵥ clear (row i).1 (row i).2) →
    ∀ x : Qubits ambient,
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        ((∏ i : Fin 14, originalCCZLeafPacketColumn columns (leaf i)
          (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
          ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x := by
  intro F leaf row child K π order η ξ hMember hColumns x
  let kid (i : Fin 14) (r : Fin 3) := P.decoderPacketReport x (node.childPacket member i r)
  let φ (i : Fin 14) := P.originalCCZLeafClearColumn clear (leaf i)
  have hLeaf (i : Fin 14) : originalCCZLeafPacketColumn columns (leaf i) (kid i) =
      originalPaddedChildColumn π (child i) (φ i) (kid i) := by
    have hKey (r : Fin 3) : child i r = P.originalPacketPad (.inl (leaf i,r)) hDigits :=
      congrArg (fun p => P.originalPacketPad p hDigits) (node.childPacket_leaf member i r hBottom)
    have h := P.originalCCZLeafPacketColumn_padded gates reports hDigits hSlots columns clear
      (leaf i) (kid i) (hColumns i)
    dsimp only at h
    simpa only [originalPaddedChildColumn,φ,π,hKey] using h
  have hInput := P.originalNodeChildrenCipherColumn_eq node member gates reports hDigits hSlots
    split tr b child φ external hAway hMember x
  change P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
    ((∏ i : Fin 14, originalPaddedChildColumn π (child i) (φ i) (kid i)) *
      ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x at hInput
  change _ = ((∏ i : Fin 14, originalCCZLeafPacketColumn columns (leaf i) (kid i)) *
    ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node j x) * external x
  simpa only [hLeaf] using hInput

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
