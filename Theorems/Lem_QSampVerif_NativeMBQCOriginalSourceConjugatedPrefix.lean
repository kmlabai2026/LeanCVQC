import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceLoggedPrefix

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 11900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}

private theorem graphBankOrientation_count (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (b c : Bool) :
    (Finset.univ.filter fun v => v ∉ marks ∧ X.graphBankOrientation marks b v = c) =
      (Finset.univ.filter fun v => v ∉ marks ∧ X.orientation marks v = c) := by
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : v ∈ marks
  · simp only [h,not_true_eq_false,false_and]
  · simp only [NativeSourceOrientationHistory.graphBankOrientation,if_neg h]

theorem NativeSourceOrientationHistory.graphBankOrientation_minority (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (b : Bool) :
    tagMinority marks (X.graphBankOrientation marks b) = tagMinority marks (X.orientation marks) := by
  simp only [tagMinority,graphBankOrientation_count]

theorem NativeSourceOrientationHistory.graphBankOrientation_majority (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (b : Bool) :
    nativeSourceMajority r marks (X.graphBankOrientation marks b) = nativeSourceMajority r marks (X.orientation marks) := by
  simp only [nativeSourceMajority,graphBankOrientation_count]

private theorem sourceOrientationProduct_mapStar {A : Type*} [Fintype A] (u : A → Matrix Bool Bool ℂ) :
    (orientationProduct u).map star = orientationProduct (fun i => (u i).map star) := by
  ext p q
  simp only [orientationProduct,Matrix.of_apply,Matrix.map_apply,star_prod]

/-- In the conjugated majority sector, the conjugate of the supplied
source graph state uses the same literal original key book. The extra
source sites and full source tag/workspace reference are conjugated
and retained together. -/
theorem NativeSourceOrientationHistory.graphConjugatedMajority_prefix
    (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMajority : nativeSourceMajority r marks (X.orientation marks) = true)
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
    let majority := nativeSourceMajorityComputation r marks (X.graphBankOrientation marks true) label
    let ψ (u : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded (u i)
    let reference := (orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i)))).map star ⊗ₖ ρ.map star
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    ((orientationProduct majority).map star ⊗ₖ ρ.map star).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C keys B label majority ψ reference clear pad
  let comp (v : RSPTagVertex r) := (majority v).map star
  have hBank (v : RSPTagVertex r) : comp v = sourceTagState (label v) := by
    have h' := (X.graphBankOrientation_majority marks true).trans hMajority
    have h : majority v = (sourceTagState (label v)).map star := by
      unfold majority nativeSourceMajorityComputation
      by_cases hv : v ∈ marks
      · simp only [if_pos hv,NativeSourceOrientationHistory.graphBankOrientation,orientedSourceTagState,if_true]
      · simp only [if_neg hv,h',orientedSourceTagState,if_true]
    ext i j
    change star (majority v i j) = _
    rw [h,Matrix.map_apply,star_star]
  have hRef : reference = orientationProduct (fun i : Fin (r*r-m) => comp (addr (.inr i))) ⊗ₖ ρ.map star := by
    unfold reference
    rw [sourceOrientationProduct_mapStar]
  have hInput : ((orientationProduct majority).map star ⊗ₖ ρ.map star).submatrix E E =
      (orientationProduct comp ⊗ₖ ρ.map star).submatrix E E := by
    rw [sourceOrientationProduct_mapStar]
  rw [hInput]
  change _ = pad * (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C * padᴴ
  rw [hRef]
  apply mbqcOriginalSourcePrefixBasis_paddedDensity plans hSize (ρ.map star) comp
    (fun i => (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded) keys mask V x tr
  intro i
  let v := addr (.inl i)
  let seed := rspInitialPadSeedAt tape i.val
  have hKey : keys.getD i.val (0,0) = rspInitialPadKeyOfCoins (computationSiteLabel (label v).1 (label v).2) seed :=
    X.graphLabels_originalKey marks a hSize tape i
  dsimp only
  rw [hBank,hKey]
  exact sourceTagState_initialPad (label v).1 (label v).2 (seed 0) (ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail seed)))

end

end QSampVerif.HNTest.NativeLabel
