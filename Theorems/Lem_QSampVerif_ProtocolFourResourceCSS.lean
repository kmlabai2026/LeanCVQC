import Theorems.Lem_QSampVerif_ProtocolFourHadamardCSS
import Theorems.Lem_QSampVerif_ProtocolFourSingleCSS
import Theorems.Lem_QSampVerif_ProtocolFourGadgetCSS
import Theorems.Lem_QSampVerif_NativeFourTreeRootDensity

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.NativeMeasurement TrapCode CSS PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- Each original four-ary preparation has the exact CSS amplitudes
and strict decoded checks used by its own physical orientation. -/
theorem exists_preparationDistillationCSS (kind : PreparationTreeKind) (hk : kind ≠ .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (secret : Bool) :
    let n := kind.resourceRows v
    let p := kind.distillationOrientation v
    let physical := kind.plainResourceColumn v secret (flatTrapPermutation π)
    ∃ (V : AddSubgroup (Word n)) (a : ℂ),
      mixedSingleWalsh (publicFrameSplit p) physical = cssAmplitudes V a ∧
      ∀ r : Reports n, preparationDistillationDecodedChecks kind secret π r ↔
        r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V := by
  cases kind with
  | zero =>
    exact ⟨_,_,preparationDistillation_zeroFrame v π secret,preparationDistillationDecodedChecks_zeroCSS v π secret⟩
  | plus =>
    exact ⟨_,_,preparationDistillation_plusFrame v π secret,preparationDistillationDecodedChecks_plusCSS v π secret⟩
  | hadamard =>
    exact ⟨_,_,preparationDistillation_hadamardFrame v π secret,
      preparationDistillationDecodedChecks_hadamardCSS v π secret⟩
  | cnotPair =>
    refine ⟨_,(∏ slot : GadgetSlot 2, gadgetSlotFrameScale v (gadgetSlotIsH false slot)),
      ?_,preparationDistillationDecodedChecks_cnotCSS π secret⟩
    rw [plainResourceColumn_cnotPair v secret (flatTrapPermutation π)]
    exact (preparationDistillation_cnotFrame π secret).1
  | ccz => exact (hk rfl).elim

/-- Every complete native Section 7 or Section 8 resource tree branch
retains exactly the intended keyed original MBQC resource on its first
selected leaf. This includes the unmodified leaf at depth zero. -/
theorem nativePreparationFourTree_rootDensity {depth ambient : ℕ}
    (kind : PreparationTreeKind) (hk : kind ≠ .ccz) (v : ℕ)
    (leaves : Fin (4^depth) × Fin (kind.resourceRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (secret : Bool) (keys : ℕ → Key (kind.resourceRows v))
    (report : FourTreeNode depth → Reports (kind.resourceRows v)) (send : FourTreeNode depth → Str)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ) :
    let e := firstFourLeafPlacement leaves
    let p := kind.distillationOrientation v
    let check := preparationDistillationDecodedChecks kind secret π
    let physical := kind.plainResourceColumn v secret (flatTrapPermutation π)
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let output := (fourTreeNodeOrder depth).foldl (fun ψ node =>
      nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys) (report node) (send node) ψ)
      (fourLeafBankState leaves initial ref)
    let root := (wordPadMatrix (distillationReplayKey p keys 0 depth) *ᵥ physical) ∘ (bitsEquiv _).symm
    referenceMarginal e (Matrix.vecMulVec output (star output)) =
      (bornWeight output : ℂ) • Matrix.vecMulVec root (star root) := by
  obtain ⟨V,a,hFrame,hCheck⟩ := exists_preparationDistillationCSS kind hk v π secret
  exact nativeFourTree_honestRootDensity leaves _ _ keys report send V a _ hFrame hCheck
    (kind.plainResourceColumn_weight v secret _) ref

/-- For each actual original resource kind and node, the strict padded
branch sum preserves all incoming honest mass on every preceding native
four-ary trajectory, including histories of zero weight. -/
theorem nativePreparationFourTree_nodeMass {depth ambient : ℕ}
    (kind : PreparationTreeKind) (hk : kind ≠ .ccz) (v : ℕ)
    (leaves : Fin (4^depth) × Fin (kind.resourceRows v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (secret : Bool) (keys : ℕ → Key (kind.resourceRows v))
    (report : FourTreeNode depth → Reports (kind.resourceRows v)) (send : Str)
    (ref : ({i : Fin ambient // i ∉ Set.range leaves} → Bool) → ℂ)
    {done future : List (FourTreeNode depth)} {node : FourTreeNode depth}
    (hOrder : fourTreeNodeOrder depth = done ++ node::future) :
    let n := kind.resourceRows v
    let p := kind.distillationOrientation v
    let check := preparationDistillationDecodedChecks kind secret π
    let physical := kind.plainResourceColumn v secret (flatTrapPermutation π)
    let initial (l : Fin (4^depth)) := wordPadMatrix (keys l.val) *ᵥ physical
    let ψ := fourLeafBankState leaves (fourTreeColumns p check keys report done initial) ref
    (∑ r : Qubits (3*n), bornWeight
      (nativeDistillationAccepted p (node.placement leaves) check (node.replayedKeys p keys)
        ((distillationRawEquiv n).symm r) send ψ)) = bornWeight ψ := by
  obtain ⟨V,a,hFrame,hCheck⟩ := exists_preparationDistillationCSS kind hk v π secret
  exact nativeFourTree_nodePreservesMass leaves _ _ keys report send V a _ hFrame hCheck
    (kind.plainResourceColumn_weight v secret _) ref hOrder

end

end QSampVerif.Distillation
