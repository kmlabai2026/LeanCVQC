import Theorems.Lem_QSampVerif_CCZNativeTreeRosterPads

set_option autoImplicit false
set_option maxRecDepth 5750
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (K : CCZNodeAuxPacket → Pad (Positions v))
variable (child : Fin 14 → RegisterKeys v 3)

def originalNodeOuterKeys : RegisterKeys v 42 := fun j =>
  let q := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
  K (CCZNodeAuxPacket.outer q.1 q.2)

def originalNodeCheckKeys : SyndromeRegisters (Pad (Positions v)) :=
  (fun j c => K (CCZNodeAuxPacket.checkZ j c),fun j c => K (CCZNodeAuxPacket.checkX j c))

def originalNodeDecoderKeys : DecoderPairKeys v :=
  fun j => (K (CCZNodeAuxPacket.decoderH j 0),K (CCZNodeAuxPacket.decoderH j 1))

noncomputable def originalNodeUseInput (i : Fin 14) : RegisterKeys v 6 :=
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  fun j => match e.symm j with
  | .inl r => child i r
  | .inr r => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r)

private theorem originalNodeUseInput_magic (i : Fin 14) (r : Fin 3) :
    originalNodeUseInput K child i (r.castAdd 3) = child i r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match e.symm (e (.inl r)) with
    | .inl t => child i t
    | .inr t => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i t)) = _
  rw [Equiv.symm_apply_apply]

private theorem originalNodeUseInput_data (i : Fin 14) (r : Fin 3) :
    originalNodeUseInput K child i (r.natAdd 3) =
      runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r) := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (match e.symm (e (.inr r)) with
    | .inl t => child i t
    | .inr t => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i t)) = _
  rw [Equiv.symm_apply_apply]

noncomputable def originalNodeUsePads (i : Fin 14) : OriginalUsePads v :=
  nodeUseOriginalPads tr (member node i) i K (originalNodeUseInput K child i)

private theorem originalNodeBoundary_zero (decoded : Fin 14 → UseDecodedRecord) (i : Fin 14) (j : Fin 6) :
    nativeUseBoundaryWorkingKeys split tr π (originalNodeUsePads node member tr K child i) (decoded i) 0 j =
      originalNodeUseInput K child i j := by
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_zero,show Fin.ofNat 6 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  exact nodeUseOriginalPads_input tr (member node i) i K (originalNodeUseInput K child i) j

noncomputable def originalNodeSyndromeKeys (decoded : Fin 14 → UseDecodedRecord) : RegisterKeys v 78 :=
  interleaveSyndromeKeys (fun j =>
    let q := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    nativeUseBoundaryWorkingKeys split tr π (originalNodeUsePads node member tr K child q.2) (decoded q.2) 10 q.1)
    (originalNodeCheckKeys K)

private theorem originalNodeSyndrome_data (decoded : Fin 14 → UseDecodedRecord) (i : Fin 14) (j : Fin 3) :
    syndromeDataKeys (originalNodeSyndromeKeys node member split tr π K child decoded) (transversalAddress i j) =
      nativeUseBoundaryWorkingKeys split tr π (originalNodeUsePads node member tr K child i) (decoded i) 10 j := by
  unfold originalNodeSyndromeKeys interleaveSyndromeKeys syndromeDataKeys transversalAddress
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

noncomputable def originalNodeInactive (order : Fin 14 → Fin 3 → Bool) (i : Fin 14)
    (a : Fin 3 → GadgetMemberEndpoint 2 → Report v) : ℂ :=
  ∏ g : Fin 3,
    let m := !(member node i g)
    indexedCipherColumn π (fun e : GadgetMemberEndpoint 2 => K (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2)))
      (decoratedRoutedMember (xor m (order i g)) 0 1) (a g)

variable (decoded : Fin 14 → UseDecodedRecord) (order : Fin 14 → Fin 3 → Bool)
variable (useRaw : Fin 14 → UseBankReports v) (syndromeRaw : SyndromeRegisters (Report v))
variable (decoderRaw : Fin 11 → BellRecord v)
variable (final : RegisterKeys v 42) (c : ℂ)

/-- The honest replay certificate with every unconsumed packet key
obtained from its original independently prepared root. The only semantic
premises are the actual strict decoded records and member decisions. -/
noncomputable def originalNodeReplay
    (hUse : ∀ i, let p := originalNodeUsePads node member tr K child i
      decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (useRaw i)) =
        some (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (hDecode : decoderFramePrefix π (originalNodeDecoderKeys K) decoderRaw
      (runThreeBlockCnotKeys outerDecoderGates
        (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11 =
      some (final,c)) :
    HonestPlacedNodeReplay (v:=v) node member split tr π where
  initialKeys := originalNodeOuterKeys K
  syndromeKeys := originalNodeSyndromeKeys node member split tr π K child decoded
  decoderKeys := originalNodeDecoderKeys K
  pads := originalNodeUsePads node member tr K child
  decoded := decoded
  useRaw := useRaw
  syndromeRaw := syndromeRaw
  decoderRaw := decoderRaw
  order := order
  inactive := originalNodeInactive node member π K order
  final := final
  decoderScalar := c
  decode_eq := hUse
  member_eq := hMember
  input_eq i j := (originalNodeBoundary_zero node member split tr π K child decoded i (j.natAdd 3)).trans
    (originalNodeUseInput_data K child i j)
  output_eq i j := (originalNodeSyndrome_data node member split tr π K child decoded i j).symm
  accepted_eq := hDecode

variable (hUse : ∀ i, let p := originalNodeUsePads node member tr K child i
  decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (useRaw i)) =
    some (decoded i))
variable (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
variable (hDecode : decoderFramePrefix π (originalNodeDecoderKeys K) decoderRaw
  (runThreeBlockCnotKeys outerDecoderGates
    (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11 =
  some (final,c))

theorem originalNodeReplay_child (i : Fin 14) :
    childInitialKeys node member split tr π
      (originalNodeReplay node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode) i =
    child i := by
  funext j
  exact (originalNodeBoundary_zero node member split tr π K child decoded i (j.castAdd 3)).trans
    (originalNodeUseInput_magic K child i j)

theorem originalNodeReplay_postFourBasic :
    PostFourBasicPads node member split tr π
      (originalNodeReplay node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode) K := by
  constructor
  · intro j
    rfl
  · intro j k
    change (syndromeReportKeys (originalNodeSyndromeKeys node member split tr π K child decoded)).2 j k = _
    unfold originalNodeSyndromeKeys interleaveSyndromeKeys syndromeReportKeys
    rw [Equiv.apply_symm_apply]
    rfl
  · intro j k
    change (syndromeReportKeys (originalNodeSyndromeKeys node member split tr π K child decoded)).1 j k = _
    unfold originalNodeSyndromeKeys interleaveSyndromeKeys syndromeReportKeys
    rw [Equiv.apply_symm_apply]
    rfl
  · intro g
    rfl
  · intro i g s
    exact nodeUseOriginalPads_hadamard split tr π (member node i) i K (originalNodeUseInput K child i) (decoded i) g s

theorem originalNodeReplay_controlled :
    nativeControlledRootPadChart node member split tr π
      (originalNodeReplay node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode) K := by
  intro i g
  exact nodeUseOriginalPads_controlled split tr π node member i K (originalNodeUseInput K child i) (decoded i) g

/-- Once the original four-ary roots are prepared, their authenticated
tensor is exactly the fresh state used by the native CCZ replay. -/
theorem originalNodeReplay_fresh (x : Qubits ambient) :
    let R := originalNodeReplay node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode
    P.honestPlacedNodeFresh node member split tr π R x =
      P.postFourOuter node π K x * P.postFourSyndrome node π K x * P.postFourHadamards node π K x *
      ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, P.placedDecoratedMember node π K i g m (order i g) x) *
        P.placedLowerZeroPackets node π K i g x := by
  intro R
  exact P.preparedNodeFresh_all_original_jobs node member split tr π R K
    (originalNodeReplay_postFourBasic node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode)
    (originalNodeReplay_controlled node member split tr π K child decoded order useRaw syndromeRaw decoderRaw final c hUse hMember hDecode)
    (fun i x => rfl) x

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
