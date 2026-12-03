import Theorems.Lem_QSampVerif_NativeDistillationDecodedReport
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT
import Theorems.Lem_QSampVerif_GadgetPhysicalCorrelated
import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_ProtocolPreparationCNOTSeed
import Theorems.Lem_QSampVerif_GadgetMaskedMember

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode CSS PreparationTreeKind PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Block (v : ℕ) := 3*7^v
private abbrev Rows (v : ℕ) := PreparationTreeKind.cnotPair.resourceRows v
private abbrev Word (n : ℕ) := Fin n → ZMod 2

private theorem gadgetSlotRead_plainPair {v : ℕ} (π : Equiv.Perm (Positions v)) (secret : Bool)
    (r : Fin 3 → Word (Rows v)) (i : Fin 3) (slot : GadgetSlot 2) :
    let L := gadgetPermuteEndpoints (gadgetTerminalLayout v) (flatTrapPermutation π)
    pairJoin (fun q => distillationPlainBlock π r i (cnotGadgetEndpoints (gadgetEndpointLayout secret (slot,q)))) =
      gadgetSlotRead L secret slot (r i) := by
  intro L
  funext j
  obtain ⟨⟨q,k⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ Fin (2*Block v)).surjective j
  have hBlock := congrFun (pairBlock_pairJoin
    (fun q => distillationPlainBlock π r i (cnotGadgetEndpoints (gadgetEndpointLayout secret (slot,q)))) q) k
  change pairJoin _ (finProdFinEquiv (q,k)) = _ at hBlock
  rw [hBlock]
  let e : Fin 2 × Fin (Block v) ≃ Fin (2*Block v) := finProdFinEquiv
  change _ = r i (L (gadgetEndpointLayout secret (slot,(e.symm (e (q,k))).1),(e.symm (e (q,k))).2))
  rw [Equiv.symm_apply_apply]
  rfl

private theorem gadgetSlot_index (i : Fin 16) :
    (cnotGadgetEndpoints.symm (finProdFinEquiv (i,(0 : Fin 2)))).1 = cnotGadgetSlotOrder i := by
  have h : cnotGadgetEndpoints (cnotGadgetSlotOrder i,0) = finProdFinEquiv (i,(0 : Fin 2)) := by
    unfold cnotGadgetEndpoints cnotGadgetSlotOrder
    change finProdFinEquiv (_, (0 : Fin 2)) = _
    congr 1
    apply Prod.ext
    · exact Equiv.apply_symm_apply _ _
    · rfl
  rw [← h,Equiv.symm_apply_apply]

/-- The native CNOT bundle checks precisely all its privately routed
original Bell slots in the common CSS frame of the bare gadget. -/
theorem preparationDistillationDecodedChecks_cnotCSS {v : ℕ}
    (π : Equiv.Perm (Positions v)) (secret : Bool) (r : Fin 3 → Word (Rows v)) :
    let L := gadgetPermuteEndpoints (gadgetTerminalLayout v) (flatTrapPermutation π)
    let V := gadgetWholePairSpace L secret false
    preparationDistillationDecodedChecks .cnotPair secret π r ↔
      r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  intro L V
  have hSlot (i : Fin 16) :
      distillationDecodedCheck (.cnotPair : PreparationTreeKind).distillationBlockOrientation π r
        (.inr fun q => cnotGadgetEndpoints (gadgetEndpointLayout secret (cnotGadgetSlotOrder i,q))) ↔
        ∀ j, trapPairAccept v false (decide (j = (1 : Fin 3)))
          (gadgetSlotRead L secret (cnotGadgetSlotOrder i) (r j)) := by
    let pair (q : Fin 2) := cnotGadgetEndpoints (gadgetEndpointLayout secret (cnotGadgetSlotOrder i,q))
    let o := (.cnotPair : PreparationTreeKind).distillationBlockOrientation
    change acceptPairDistillation (fun j q => distillationDecodedBlock o π r j (pair q)) ↔ _
    rw [distillationDecodedPair_plain o π r pair (by rfl)]
    apply forall_congr'
    intro j
    rw [gadgetSlotRead_plainPair]
    rfl
  have hTests : preparationDistillationDecodedChecks .cnotPair secret π r ↔
      ∀ i : Fin 16, ∀ j, trapPairAccept v false (decide (j = (1 : Fin 3)))
        (gadgetSlotRead L secret (cnotGadgetSlotOrder i) (r j)) := by
    unfold preparationDistillationDecodedChecks distillationChecks
    simp only [List.mem_ofFn,gadgetSlot_index]
    constructor
    · intro h i
      exact (hSlot i).mp (h _ ⟨i,rfl⟩)
    · intro h t ht
      obtain ⟨i,rfl⟩ := ht
      exact (hSlot i).mpr (h i)
  have hEach : (∀ i : Fin 16, ∀ j, trapPairAccept v false (decide (j = (1 : Fin 3)))
      (gadgetSlotRead L secret (cnotGadgetSlotOrder i) (r j))) ↔
      ∀ j : Fin 3, ∀ slot : GadgetSlot 2,
        trapPairAccept v (gadgetSlotIsH false slot) (decide (j = 1)) (gadgetSlotRead L secret slot (r j)) := by
    constructor
    · intro h j slot
      obtain ⟨i,rfl⟩ := cnotGadgetSlotOrder.surjective slot
      exact h i j
    · intro h i j
      exact h j (cnotGadgetSlotOrder i)
  rw [hTests,hEach]
  constructor
  · intro h
    exact ⟨(gadgetWholePairChecks_iff L secret false false (r 0)).mp (h 0),
      (gadgetWholePairChecks_iff L secret false true (r 1)).mp (h 1),
      (gadgetWholePairChecks_iff L secret false false (r 2)).mp (h 2)⟩
  · intro h j
    fin_cases j
    · exact (gadgetWholePairChecks_iff L secret false false (r 0)).mpr h.1
    · exact (gadgetWholePairChecks_iff L secret false true (r 1)).mpr h.2.1
    · exact (gadgetWholePairChecks_iff L secret false false (r 2)).mpr h.2.2

/-- The actual original bare gadget preparation uses the measurement
pattern and physical plaintext of the checked native CNOT CSS node. -/
theorem preparationDistillation_cnotFrame {v : ℕ} (π : Equiv.Perm (Positions v)) (secret : Bool) :
    let L := gadgetPermuteEndpoints (gadgetTerminalLayout v) (flatTrapPermutation π)
    let physical := gadgetWholePairPhysicalAmplitudes L secret false
    let V := gadgetWholePairSpace L secret false
    let a := ∏ slot : GadgetSlot 2, gadgetSlotFrameScale v (gadgetSlotIsH false slot)
    mixedSingleWalsh (publicFrameSplit ((.cnotPair : PreparationTreeKind).distillationOrientation v)) physical =
      cssAmplitudes V a ∧ vectorWeight physical = 1 := by
  intro L physical V a
  constructor
  · unfold V a
    rw [← gadgetWholePairAmplitudes_css]
    have hPattern : (.cnotPair : PreparationTreeKind).distillationOrientation v = gadgetPublicPattern L false := by
      funext i
      simp [distillationOrientation,distillationBlockOrientation,gadgetPublicPattern,gadgetEndpointUsesX,gadgetSlotIsH]
    rw [hPattern]
    exact funext (gadgetWholePairPhysical_to_common L secret false)
  · exact gadgetWholePairPhysical_normalized L secret false

/-- The MBQC gadget leaf's unpadded amplitudes are the bare ordered
Bell bundle used by the four-ary circuit and its terminal decoration. -/
theorem plainResourceColumn_cnotPair (v : ℕ) (secret : Bool) (π : Equiv.Perm (Fin (Block v))) :
    let L := gadgetPermuteEndpoints (gadgetTerminalLayout v) π
    PreparationTreeKind.cnotPair.plainResourceColumn v secret π = gadgetWholePairPhysicalAmplitudes L secret false := by
  intro L
  funext x
  rw [plainResourceColumn_zeroPads,terminalResourceState_cnotPair,terminalRegisterPads_zero,
    gadgetWholePairPhysical_memberFactors]
  apply Finset.prod_congr rfl
  intro m _
  rw [indexedCipherColumn_bareRoutedMember]
  let a (e : GadgetMemberEndpoint 2) :=
    PreparationTreeKind.cnotPair.resourceReportEquiv v (bitsEquiv _ x) (cnotGadgetEndpoints ((m,e.1),e.2))
  have hReport : nativeGadgetMemberBasis (reportPerm v π) a = splitGadgetMembers L x m := by
    funext ⟨e,j⟩
    change a e (reportPerm v π (finProdFinEquiv.symm j)) = _
    unfold a
    rw [resourceReportEquiv_bits]
    change x (finProdFinEquiv (cnotGadgetEndpoints ((m,e.1),e.2),
      finProdFinEquiv (reportPerm v π (finProdFinEquiv.symm j)))) = _
    simp only [reportPerm,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  change wordGadgetMemberPad 0 0
    (gadgetMemberPhysicalAmplitudes (m ^^ secret) false) (nativeGadgetMemberBasis (reportPerm v π) a) = _
  simp [wordGadgetMemberPad,hReport]

end

end QSampVerif.Distillation
