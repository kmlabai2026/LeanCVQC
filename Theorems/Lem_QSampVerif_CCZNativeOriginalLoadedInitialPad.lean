import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeLoaded
import Theorems.Lem_QSampVerif_CCZNativeTreeInputFactor
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- The original six working pad keys before any use reply. -/
def nativeUseOriginalWorkingPads {v : ℕ} (p : OriginalUsePads v) : RegisterKeys v 6 :=
  fun j => originalNativeUseKeys p (useWire j)

theorem nativeUseBoundaryWorkingKeys_initial {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) :
    nativeUseBoundaryWorkingKeys split tr π p b 0 = nativeUseOriginalWorkingPads p := by
  funext j
  unfold nativeUseBoundaryWorkingKeys nativeUseOriginalWorkingPads
  rw [nativeUseBoundaryKeys_zero,show Fin.ofNat 6 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]

private theorem nativeUseBoundaryPadMatrix_initial_entry {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (s : Fin 11) (hs : s = 0) (a c : NativeUseRegister v split tr s Unit) :
    let E := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit) hs)
    nativeUseBoundaryPadMatrix v split tr π p b s (1 : Matrix Unit Unit ℂ) a c =
      packetBankPadMatrix π (nativeUseOriginalWorkingPads p) (E a).1 (E c).1 *
        nativeUseResourceTailPadMatrix v split tr π p 0 10 (E a).2.1 (E c).2.1 := by
  subst s
  have hRetired : a.2.2.1 = c.2.2.1 := by
    funext j
    exact j.elim0
  have hRef : a.2.2.2 = c.2.2.2 := Subsingleton.elim _ _
  have hEmpty : packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 = 1 := by
    have h : c.2.2.1 = fun j => rawZIndex π (nativeUseBoundaryLowerKeys split tr π p b 0 j) (a.2.2.1 j) := by
      funext j
      exact j.elim0
    simp only [packetBankPadMatrix,Matrix.of_apply,h,if_true]
    exact Finset.prod_eq_one (fun j _ => j.elim0)
  simp only [nativeUseBoundaryPadMatrix,Matrix.kroneckerMap_apply,Matrix.one_apply,hRef,if_true,mul_one,
    hEmpty,nativeUseBoundaryWorkingKeys_initial]
  rfl

/-- The joint original input frame factors into the six working keys
and complete prepared resource bank of each of the fourteen uses.
No hidden decoder outcome enters this initial physical frame. -/
theorem nativeUseLayerOriginalPadMatrix_initial {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let Q (i : Fin 14) := packetBankPadMatrix π (nativeUseOriginalWorkingPads (p i)) ⊗ₖ
      nativeUseResourceTailPadMatrix v split tr π (p i) 0 10
    let M : Matrix (Fin 14 → RegisterBasis v 6 × Tail v split tr)
        (Fin 14 → RegisterBasis v 6 × Tail v split tr) ℂ :=
      Matrix.of fun x y => ∏ i, Q i (x i) (y i)
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 =
      (M ⊗ₖ (1 : Matrix Ref Ref ℂ)).submatrix E E := by
  intro E Q M
  ext x y
  have entry (i : Fin 14) :
      nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage 0 i)
          (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i) =
        Q i ((E x).1 i) ((E y).1 i) :=
    nativeUseBoundaryPadMatrix_initial_entry split tr π (b i) (p i) (nativeUseLayerStage 0 i)
      (nativeUseLayerStage_initial i) (x.1 i) (y.1 i)
  change (∏ i, nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage 0 i)
        (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i)) * (1 : Matrix Ref Ref ℂ) x.2 y.2 =
      (∏ i, Q i ((E x).1 i) ((E y).1 i)) * (1 : Matrix Ref Ref ℂ) x.2 y.2
  simp only [entry]

end QSampVerif.CCZInjection

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The first three working rows of each loaded native use are exactly
the original child leaf or previous node's retained physical triple. -/
theorem originalNodeLoadedInputBasis_child
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (i : Fin 14) (r : Fin 3) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    ((nativeUseLayerInitialEquiv v split tr _ a).1 i).1 (r.castAdd 3) =
      P.decoderPacketReport x (node.childPacket member i r) := by
  intro a
  funext u
  rw [P.originalNodeLoadedInputBasis_working,node.useInputPacket_magic]
  rfl

/-- The other three working rows are the exact original post-encoder
transversal data packets, with no change of physical placement. -/
theorem originalNodeLoadedInputBasis_encoder
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (i : Fin 14) (r : Fin 3) :
    let a := P.originalNodeLoadedInputBasis node member split tr x
    ((nativeUseLayerInitialEquiv v split tr _ a).1 i).1 (r.natAdd 3) =
      (ambientPacketBasis (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) x).1 (transversalAddress i r) := by
  intro a
  funext u
  rw [P.originalNodeLoadedInputBasis_working,ambientPacketBasis_used]
  have h := node.parallelUseInput_encoded member i r
  change node.useInputPacket member i (r.natAdd 3) = cczEncoderPacket node (transversalAddress i r) at h
  rw [h]
  rfl

/-- Both original working banks take their keys from the original
retained child ledger and the actual completed outer encoder. -/
theorem originalNodeLoadedWorkingPads
    (tr : Fin 4 ≃ Bool × Fin 2) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (i : Fin 14) :
    nativeUseOriginalWorkingPads (originalNodeUsePads node member tr K child i) = originalNodeUseInput K child i := by
  funext j
  exact nodeUseOriginalPads_input tr (member node i) i K (originalNodeUseInput K child i) j

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
