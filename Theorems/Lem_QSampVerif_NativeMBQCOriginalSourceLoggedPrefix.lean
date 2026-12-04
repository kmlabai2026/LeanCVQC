import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefixPads
import Theorems.Lem_QSampVerif_NativeSourceCoherentGraphBank

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- The complete original source log after the checked-tag averaging
still gives precisely the retained first-slot key at each active
graph address, using the original four fresh seed bits. -/
theorem NativeSourceOrientationHistory.graphLabels_originalKey
    {S : QFHEScheme} {κ L n r m : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hSize : m ≤ r*r) (tape : Str) (i : Fin m) :
    let v := nativeSourceGraphPrefixAddresses hSize (.inl i)
    let p := x.graphLabels marks a v 0
    (rspMBQCKeyList (x.log.withCheckedTags r marks a) m tape).getD i.val (0,0) =
      rspInitialPadKeyOfCoins (computationSiteLabel p.1 p.2) (rspInitialPadSeedAt tape i.val) := by
  intro v p
  rw [rspMBQCKeyList_eq_of_computationLabels _ x.log m tape (RSPAttemptLog.withCheckedTags_computation r marks x.log a)]
  unfold rspMBQCKeyList
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using i.isLt),
    List.getElem_map,List.getElem_range]
  have hIndex : i.val < x.log.retained.reverse.length := by
    rw [List.length_reverse]
    exact ((i.isLt.trans_le hSize).trans_le x.kept)
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hIndex),List.getElem_map]
  have hAt : x.log.retained.reverse[i.val]'hIndex = keptAtTagVertex r x.log x.kept v := by
    unfold keptAtTagVertex
    congr 1
    exact (congrArg Fin.val (nativeSourceGraphPrefixAddresses_active hSize i)).symm
  rw [hAt,← computationSiteLabel_record]
  rfl

/-- In the original majority sector the graph input pad conjugation
uses the exact verifier key book at its physical MBQC entry. -/
theorem NativeSourceOrientationHistory.graphOriginalMajority_prefix
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMajority : nativeSourceMajority r marks (X.orientation marks) = false)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref] (ρ : Matrix Ref Ref ℂ)
    (tape mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × Ref
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize Ref
    let C := mbqcOriginalRosterInputEquiv plans R
    let keys := rspMBQCKeyList (X.log.withCheckedTags r marks a) m tape
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let label (v : RSPTagVertex r) := X.graphLabels marks a v 0
    let majority := nativeSourceMajorityComputation r marks (X.orientation marks) label
    let ψ (u : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct majority ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C keys B label majority ψ reference clear pad
  let seed (v : RSPTagVertex r) := rspInitialPadSeedAt tape (rspTagVertexOrder r v).val
  let t (v : RSPTagVertex r) := ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail (seed v)))
  apply mbqcOriginalSourcePrefixBasis_majority plans hSize ρ marks (X.orientation marks) label
    (fun v => seed v 0) t keys mask V x tr
  intro i
  let v := addr (.inl i)
  have hOrient : (if v ∈ marks then X.orientation marks v else nativeSourceMajority r marks (X.orientation marks)) = false := by
    by_cases h : v ∈ marks
    · simp only [if_pos h,NativeSourceOrientationHistory.orientation]
    · simp only [if_neg h,hMajority]
  have hSlot := congrArg Fin.val (nativeSourceGraphPrefixAddresses_active hSize i)
  change (rspTagVertexOrder r v).val = i.val at hSlot
  change rspInitialPadKey (if (if v ∈ marks then X.orientation marks v else nativeSourceMajority r marks (X.orientation marks))
    then (computationSiteLabel (label v).1 (label v).2).conjugate else computationSiteLabel (label v).1 (label v).2)
    (seed v 0) (t v) = keys.getD i.val (0,0)
  rw [hOrient,if_neg Bool.false_ne_true]
  have hKey := X.graphLabels_originalKey marks a hSize tape i
  change keys.getD i.val (0,0) =
    rspInitialPadKeyOfCoins (computationSiteLabel (label v).1 (label v).2) (rspInitialPadSeedAt tape i.val) at hKey
  rw [hKey]
  unfold t seed rspInitialPadKeyOfCoins
  rw [hSlot]

end

end QSampVerif.HNTest.NativeLabel
