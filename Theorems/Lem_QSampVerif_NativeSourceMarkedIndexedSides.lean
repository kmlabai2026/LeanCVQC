import Theorems.Lem_QSampVerif_NativeSourceMarkedPairChronology
import Theorems.Lem_QSampVerif_RSPMarkedQuantumPrefix
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

def markedSidePolicyMode : SourceSubstitution SourceDefectFamily → Option (Bool ⊕ SourceDefectFamily)
  | .ideal => some (.inl true)
  | .real => some (.inl false)
  | .paired f => some (.inr f)
  | .abort => none

private noncomputable def markedSidePolicy {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (P : Prover) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (i : ℕ) (request : RSPAttemptRequest) (coins : RSPAttemptCoins S κ L bits)
    (_slot : Bool × Option SourceDefectFamily) (policy : SourceSubstitution SourceDefectFamily)
    (state : Σ k, NativeSourceKetHistory P.n k) : Σ k, NativeSourceKetHistory P.n k := by
  classical
  exact if rspChoosePreparation C₀ K d coins.keep && decide (state.1 < K) then
    ⟨state.1+1,match markedSidePolicyMode policy with
      | none => 0
      | some m => nativeSourceMarkedSideRetained P S κ L anchor choose right state.1 i m state.2⟩
  else ⟨state.1,nativeSourceMarkedSideOrdinary P S κ L decode (fun _ _ => request) right state.1 i state.2⟩

/-- The selected physical side follows the actual mark policy online,
in the original attempt clock. Disallowed branches have no surviving
side mass, while the retained-position count follows the physical keep. -/
noncomputable def nativeSourceIndexedMarkedSide {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) : ℕ → Σ k, NativeSourceKetHistory P.n k :=
  rspRunMarkedPrefix C₀ d modes coins tape (markedSidePolicy C₀ modes.length d P anchor decode choose right)
    ⟨0,Finsupp.single ([],ψ) 1⟩

private theorem retainedLength_mono (choose : ℕ → Bool) (K : ℕ) :
    Monotone (fun i => (rspKeptIndices choose K i).length) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [rspKeptIndices_succ]
  split <;> simp

/-- The marked chronology and the exact online retained-rank policy
produce the same surviving positive side, including shortage cases. -/
theorem nativeSourceIndexedMarkedSide_eq_windows {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d attempts : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length attempts
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    ∀ mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily,
      (∀ k : Fin windows.before.length, markedSidePolicyMode (tape.substitution d k.val) = some (mode k)) →
      nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right attempts =
        (⟨windows.before.length,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right⟩ :
          Σ k, NativeSourceKetHistory P.n k) := by
  classical
  intro pick windows request mode hMode
  let K := modes.length
  let m := windows.before.length
  let count (i : ℕ) := (rspKeptIndices pick K i).length
  let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
    (if h : k < m then mode ⟨k,h⟩ else .inl false)
  let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  let tag (i : ℕ) : ℕ × Bool := (i,decide (i ∈ rspKeptIndices pick K attempts))
  let X := nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right
  have hLength : m = count attempts := by
    have h := (rspSourceKeepWindows_spec pick K attempts).1
    simpa only [List.length_map,count,m] using congrArg List.length h
  have hRun (j : ℕ) (hj : j ≤ attempts) :
      ((List.range j).map tag).foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩ = X j ∧ (X j).1 = count j := by
    induction j with
    | zero =>
      refine ⟨rfl,?_⟩
      change 0 = count 0
      simp only [count,rspKeptIndices,List.range_zero,List.filter_nil,List.take_nil,List.length_nil]
    | succ i ih =>
      have hOld := ih (Nat.le_of_succ_le hj)
      have hAt := rspKeptIndices_mem_at pick K (show i < attempts from hj)
      rw [List.range_succ,List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil,hOld.1]
      change dependentSourceTaggedStep U R (X i) (tag i) = X (i+1) ∧ (X (i+1)).1 = count (i+1)
      have hRec : X (i+1) = markedSidePolicy (S := S) (κ := κ) (L := L) (bits := bits) C₀ K d P anchor decode choose right i
          (rspIndexedRequest C₀ d modes coins i) (coins i)
          (rspIndexedMarkedSlot C₀ d modes coins tape i) (rspIndexedMarkedPolicy C₀ d modes coins tape i) (X i) := by
        simp only [X,nativeSourceIndexedMarkedSide,rspRunMarkedPrefix,K]
      rw [hRec]
      by_cases hKeep : pick i = true ∧ count i < K
      · have hFlag : (tag i).2 = true := decide_eq_true (hAt.mpr hKeep)
        have hControl : (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = true := by
          rw [hOld.2]
          exact Bool.and_eq_true_iff.mpr ⟨hKeep.1,decide_eq_true hKeep.2⟩
        have hKept : count (i+1) = count i + 1 := by
          unfold count
          rw [rspKeptIndices_succ,if_pos (Bool.and_eq_true_iff.mpr ⟨hKeep.1,decide_eq_true hKeep.2⟩)]
          simp only [List.length_append,List.length_singleton]
        have hRank : count i < m := by
          rw [hLength]
          exact (Nat.lt_of_succ_le hKept.ge).trans_le (retainedLength_mono pick K hj)
        have hPolicy : markedSidePolicyMode (rspIndexedMarkedPolicy C₀ d modes coins tape i) =
            some (mode ⟨count i,hRank⟩) := by
          rw [rspIndexedMarkedPolicy,if_pos hKeep.1]
          exact hMode ⟨count i,hRank⟩
        have hActualRank : (X i).1 < m := hOld.2.symm ▸ hRank
        have hModeEq : mode ⟨(X i).1,hActualRank⟩ = mode ⟨count i,hRank⟩ :=
          congrArg mode (Fin.ext hOld.2)
        simp only [dependentSourceTaggedStep,markedSidePolicy]
        rw [if_pos hFlag,if_pos hControl]
        simp only [hPolicy,hKept,R,dif_pos hActualRank,hModeEq,tag]
        exact ⟨trivial,congrArg (·+1) hOld.2⟩
      · have hFlag : (tag i).2 = false := decide_eq_false (fun h => hKeep (hAt.mp h))
        have hControl : (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = false := by
          rw [hOld.2]
          apply Bool.eq_false_of_not_eq_true
          intro h
          obtain ⟨hp,hk⟩ := Bool.and_eq_true_iff.mp h
          exact hKeep ⟨hp,of_decide_eq_true hk⟩
        have hLocal : (pick i && decide (count i < K)) ≠ true := by
          intro h
          obtain ⟨hp,hk⟩ := Bool.and_eq_true_iff.mp h
          exact hKeep ⟨hp,of_decide_eq_true hk⟩
        have hSame : count (i+1) = count i := by
          unfold count
          rw [rspKeptIndices_succ,if_neg hLocal]
        have hNoFlag : ¬ (tag i).2 = true := by rw [hFlag]; decide
        have hNoCtrl : ¬ (rspChoosePreparation C₀ K d (coins i).keep && decide ((X i).1 < K)) = true := by
          rw [hControl]
          decide
        simp only [dependentSourceTaggedStep,markedSidePolicy]
        rw [if_neg hNoFlag,if_neg hNoCtrl]
        exact ⟨rfl,hOld.2.trans hSame.symm⟩
  have hTagged : windows.tagged = (List.range attempts).map tag :=
    rspSourceKeepWindows_tagged pick K attempts
  exact (hRun attempts le_rfl).1.symm.trans
    ((congrArg (fun tags => tags.foldl (dependentSourceTaggedStep U R) ⟨0,initial⟩) hTagged.symm).trans
      (nativeSourceMarkedSideWindows_tagged P S κ L windows anchor decode request choose ψ mode right))

end QSampVerif.HNTest.NativeLabel
