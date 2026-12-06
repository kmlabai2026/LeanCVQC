import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecordMass

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 12800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem cast_word_accept {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    {D C : MBQCOriginalRosterCut plans S k s} (h : D = C) (d : W D) :
    (Equiv.cast (congrArg W h)) d ∈ C.accept ↔ d ∈ D.accept := by
  subst C
  rfl

/-- Every original single-cut update of a copy's independent recorded
clear factor contracts its summed admitted mass. An idle copy contributes
one singleton record with exactly its old clear norm. -/
theorem mbqcOriginalRecordedFactorAdvance_mass_le {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (i : Fin plans.length) (u : MBQCOriginalCopyFactor plans k i) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
    (∑ d : MBQCOriginalAddressedWord owner m k i,
      if mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k i d then
        bornWeight (next k i u d).clear else 0) ≤ bornWeight u.clear := by
  intro D m owner next
  let j := mbqcOriginalEdgeCopy plans hk
  by_cases hi : i = j
  · subst i
    let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
    let hCut : D k = C := mbqcOriginalRosterCuts_eq_cutAt (S := S) plans hk cap mode step
    let hOwner : owner k = some j := mbqcOriginalGraphRecordOwner_of_lt plans hk
    let H := MBQCOriginalAddressedWord owner m k j
    let E : H ≃ W (D k) := Equiv.cast (show H = W (D k) from if_pos hOwner)
    let F : W (D k) ≃ W C := Equiv.cast (congrArg W hCut)
    let a : C.Angle := (congrArg MBQCOriginalRosterCut.Angle hCut).mp (angle k)
    let q : W C × W C := (F (pauli k).1,F (pauli k).2)
    let b := bit k
    let mass (d : W C) := bornWeight (mbqcOriginalRosterActiveFactor (S := S) plans hk cap mode (step k) (raw k) a q d b u).clear
    let g (d : W C) := if d ∈ C.accept then mass d else 0
    have hNext (d : H) : bornWeight (next k j u d).clear = mass (F (E d)) := by
      unfold next mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_pos (show j = mbqcOriginalEdgeCopy plans hk from rfl)]
    have hPass (d : H) : mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k j d ↔ F (E d) ∈ C.accept := by
      rw [mbqcOriginalAddressedWordPass,dif_pos hOwner]
      exact (cast_word_accept hCut (E d)).symm
    have hTerm (d : H) :
        (if mbqcOriginalAddressedWordPass owner m (fun j => (D j).accept) k j d then
          bornWeight (next k j u d).clear else 0) = g (F (E d)) := by
      rw [hNext]
      by_cases h : F (E d) ∈ C.accept
      · simp only [if_pos ((hPass d).mpr h),g,if_pos h]
      · simp only [if_neg (fun ha => h ((hPass d).mp ha)),g,if_neg h]
    simp only [hTerm]
    change (∑ d : H, g ((E.trans F) d)) ≤ _
    have hFilter : (Finset.univ.filter (fun d : W C => d ∈ C.accept)) = C.accept := by
      ext d
      simp
    have hSum : (∑ d : W C, g d) = ∑ d ∈ C.accept, mass d := by
      unfold g
      rw [← Finset.sum_filter,hFilter]
    rw [Equiv.sum_comp,hSum]
    exact mbqcOriginalRosterActiveFactor_mass_le (S := S) plans hk cap mode (step k) (raw k) a q b u
  · have hOwner : ¬ owner k = some i := by
      rw [show owner k = some j from mbqcOriginalGraphRecordOwner_of_lt plans hk]
      exact fun he => hi (Option.some.inj he.symm)
    let H := MBQCOriginalAddressedWord owner m k i
    have hF : Fintype.card H = 1 := (Fintype.card_congr (Equiv.cast (show H = Unit from if_neg hOwner))).trans Fintype.card_unit
    have hNext (d : H) : bornWeight (next k i u d).clear = bornWeight u.clear := by
      unfold next mbqcOriginalRecordedFactorAdvance
      simp only [dif_pos hk]
      rw [dif_neg (show i ≠ mbqcOriginalEdgeCopy plans hk from hi)]
      exact mbqcOriginalRosterIdleFactor_mass plans hk i hi u
    simp only [hNext,mbqcOriginalAddressedWordPass,dif_neg hOwner,if_true,Finset.sum_const,Finset.card_univ]
    change Fintype.card H • bornWeight u.clear ≤ _
    rw [hF,one_nsmul]

/-- Every actual clear copy record has at most its original incoming
mass, including all independent original decoded reports. -/
theorem mbqcOriginalRosterRecordedCopy_mass_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (i : Fin plans.length) (v : MBQCOriginalCopyFactor plans k i) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
    let branch (d : MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h) :=
      (mbqcOriginalAddressedRecordRun owner m next i k h d v).clear
    bornWeight (decodedCopyVector (fun d => decide (mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d))
      branch) ≤ bornWeight v.clear := by
  intro D m owner next branch
  refine mbqcOriginalAddressedRecord_mass_le (X := MBQCOriginalCopyFactor plans) (A := MBQCOriginalRosterCopyWords plans)
    owner m (fun j => (D j).accept) i next (fun _ _ v => v.clear) k h ?_ v
  intro j _ hj u
  exact mbqcOriginalRecordedFactorAdvance_mass_le plans (hj.trans_le hTime) cap mode step raw angle pauli bit i u

end

end QSampVerif
