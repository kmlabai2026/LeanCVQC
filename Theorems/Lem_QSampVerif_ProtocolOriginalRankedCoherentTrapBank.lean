import Theorems.Lem_QSampVerif_ProtocolOriginalRankedTrapLayout
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Tape (width : ℕ → ℕ) := ∀ j, NativeMeasuredWord (width j) × NativeMeasuredWord (width j)
private abbrev Site (plans : List MBQCCopyPlan) (i : Fin plans.length) :=
  Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- The detectable original Pauli support in a physical job, excluding
copies touched by actual marked source slots. -/
def originalRankedPreparationDetectedSupport {K m : ℕ} (plans : List MBQCCopyPlan)
    (address : Fin m ↪ Fin plans.length) (marks : Finset (Fin K)) (q : Tape (mbqcOriginalRosterGraphWidth plans)) : Finset (Fin m) :=
  Finset.univ.filter fun i => address i ∉ mbqcTouchedCopies plans marks ∧
    ∃ a : Site plans (address i), mbqcOriginalRosterSiteFlip plans q (address i) a = true

/-- The local job support counts the same detectable copies as the
original selected-leaf threshold on the full physical roster. -/
theorem originalRankedPreparationDetectedSupport_card {K m : ℕ} (plans : List MBQCCopyPlan)
    (address : Fin m ↪ Fin plans.length) (marks : Finset (Fin K)) (q : Tape (mbqcOriginalRosterGraphWidth plans)) :
    (originalRankedPreparationDetectedSupport plans address marks q).card =
      (mbqcOriginalRosterDetectableSupport plans (Finset.univ.map address) (mbqcTouchedCopies plans marks) q).card := by
  rw [← Finset.card_map address]
  apply congrArg Finset.card
  ext j
  simp only [originalRankedPreparationDetectedSupport,mbqcOriginalRosterDetectableSupport,Finset.mem_filter,
    Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩

/-- For a literal encoded job in the original roster, the coherent
accepted mass contracts under its own independent ranks and trap colors.
The public chronological Pauli word, raw prover replies, source marks,
and nonnegative reference multiplier are held fixed through that average. -/
theorem originalRankedPreparationCoherentTrapBank_le {n K : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (referenceRank : Equiv.Perm (Fin (k.copies ell))) (referenceColors : Fin (k.copies ell) → Bool)
    (marks : Finset (Fin K)) (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (η : S → ℂ) (hη : bornWeight η = 1) (reference : ℝ) (hReference : 0 ≤ reference) :
    let m := k.copies ell
    let plans := originalRankedPreparationPlans k v ell bits π before after order
    let address := originalRankedPreparationCopy k v ell bits π before after order
    let base := plans referenceRank referenceColors
    let index := address referenceRank referenceColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry k v ell bits π before after order referenceRank r referenceColors c
    ∀ (q : Tape (mbqcOriginalRosterGraphWidth base)),
    let word r c : Tape (mbqcOriginalRosterGraphWidth (plans r c)) :=
      mbqcOriginalRosterGeometryPauli (geom r c) q
    let mode r c (i : Fin (plans r c).length) := (plans r c)[i].choice.mode
    let D r c := mbqcOriginalRosterCuts (plans r c) S cap (mode r c) step
    let support := originalRankedPreparationDetectedSupport base index marks q
    ∀ (w : ∀ r c, MBQCOriginalRosterCoherentSide n (plans r c) S 0)
      (angle : ∀ r c j, (D r c j).Angle)
      (chain : ∀ r c, MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds (plans r c))),
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let mass (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      let p := plans r c
      let width j := (D r c j).width
      let accept j := (D r c j).accept
      let e := mbqcPlanEdgeRounds p
      let labels := mbqcOriginalRosterPublicPauliLift (S := S) p cap (mode r c) step (word r c)
      let tape := MBQCOriginalCopyChoices.padTape labels 0 e
      let advance := mbqcOriginalRosterCoherentAdvance p cap (mode r c) step raw (angle r c)
      reference * ∑ d : NativeFramedOutcomes width accept 0 e,
        bornWeight (nativeOriginalCoherentSidePath width accept advance 0 e tape d (chain r c) (w r c)).clear
    (m.factorial : ℝ)⁻¹ * (∑ r : Equiv.Perm (Fin m), ((2 : ℝ)^m)⁻¹ * ∑ c : Fin m → Bool, mass r c) ≤
      reference * (3/4 : ℝ)^support.card := by
  intro m plans address base index geom q word mode D support w angle chain hClear hCharge mass
  let passes (i : Fin m) := nativePreparationPauliPass (mbqcTouchedCopies base marks)
    (fun j => base[j].shape.rows) (fun j => base[j].shape.columns) (mbqcOriginalRosterSiteFlip base q) (index i)
  have hReject (i : Fin m) (hi : i ∈ support) : ∃ color, passes i color = false := by
    obtain ⟨hs,v,hFlip⟩ := (Finset.mem_filter.mp hi).2
    let color := TrapCopy.brickColor v
    have hNo : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (mbqcOriginalRosterSiteFlip base q (index i)) color := by
      intro h
      exact Bool.noConfusion (hFlip.symm.trans (h v (Finset.mem_univ v) rfl))
    exact ⟨color,by simp [passes,nativePreparationPauliPass,hs,hNo]⟩
  apply originalPreparationRun_rankColorTrapBound k ell bits order support passes hReject reference hReference mass
  intro rank colors
  let p := plans rank colors
  let E := address rank colors
  let bank := (Finset.univ : Finset (Fin m)).map E
  let run := originalRankedPreparationRun k ell bits order rank colors
  let traps := originalRunSelectionFinset run.trapMask
  let real := (Finset.univ \ traps).map E
  let color (j : Fin p.length) := Function.extend E colors (fun _ => false) j
  have hColors : run.colors = colors := originalRankedPreparationRun_colors k ell bits order rank colors
  have hColor (i : Fin m) : color (E i) = colors i := E.injective.extend_apply colors _ i
  have hTrapIndex (j : Fin p.length) (hj : j ∈ bank \ real) : ∃ i ∈ traps, E i = j := by
    obtain ⟨hBank,hReal⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hBank
    refine ⟨i,?_,rfl⟩
    by_contra hi
    exact hReal (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩)
  have hTrapMode (j : Fin p.length) (hj : j ∈ bank \ real) (_ : j ∉ mbqcTouchedCopies p marks) :
      mode rank colors j = (MBQCCopyChoice.trap (color j)).mode := by
    obtain ⟨i,hi,rfl⟩ := hTrapIndex j hj
    have hTrap := (originalRankedPreparationPlans_trap k v ell bits π before after order rank colors i hi).2
    change p[E i].choice = _ at hTrap
    change p[E i].choice.mode = _
    rw [hTrap,hColor]
  have hTrapInput (j : Fin p.length) (hj : j ∈ bank \ real) (_ : j ∉ mbqcTouchedCopies p marks) :
      mbqcOriginalGraphModeInput p j = fun u => mbqcOriginalTrapLiveProduct p[j].shape.rows p[j].shape.columns
        (mbqcOriginalCopyProgress p 0 j) (color j) 1 (u,()) := by
    obtain ⟨i,hi,rfl⟩ := hTrapIndex j hj
    have hTrap := (originalRankedPreparationPlans_trap k v ell bits π before after order rank colors i hi).1
    rw [hColor]
    exact funext (mbqcOriginalGraphModeInput_trap p (E i) (colors i) hTrap)
  let labels := mbqcOriginalRosterPublicPauliLift (S := S) p cap (mode rank colors) step (word rank colors)
  let actualPass := nativePreparationPauliPass (mbqcTouchedCopies p marks) (fun j => p[j].shape.rows)
    (fun j => p[j].shape.columns) (mbqcOriginalRosterSiteFlip p (word rank colors))
  have hPass (i : Fin m) : actualPass (E i) (color (E i)) = passes i (run.colors i) := by
    have hIndex : mbqcOriginalRosterGeometryCopies (geom rank colors) (index i) = E i := Fin.ext rfl
    rw [hColor,hColors,← hIndex]
    exact mbqcOriginalRosterTrapPass_geometry (geom rank colors) marks q (index i) (colors i)
  have hClearNorm : bornWeight (w rank colors).clear = 1 := by
    rw [hClear,mbqcOriginalGraphModeInput_rosterWeight,hη]
  have hPhysical := mbqcOriginalRosterCoherentSidePath_trapMass_le p cap (mode rank colors) step raw (angle rank colors)
    bank real (mbqcTouchedCopies p marks) color (w rank colors) (mbqcOriginalGraphModeInput p) η (hClear rank colors)
    (fun j _ h => hCharge rank colors j h) hTrapMode hTrapInput labels (chain rank colors)
  have hFlip := mbqcOriginalRosterPublicPauliLift_flip (S := S) p cap (mode rank colors) step (word rank colors)
  dsimp only at hPhysical hFlip
  rw [hClearNorm,one_mul,hFlip] at hPhysical
  have hBound : mass rank colors ≤ reference * (if ∀ j ∈ bank \ real, actualPass j (color j) = true then 1 else 0) :=
    mul_le_mul_of_nonneg_left hPhysical hReference
  refine hBound.trans ?_
  change reference * (if ∀ j ∈ bank \ real, actualPass j (color j) = true then 1 else 0) ≤
    reference * (if ∀ i ∈ traps, passes i (run.colors i) = true then 1 else 0)
  by_cases h : ∀ i ∈ traps, passes i (run.colors i) = true
  · rw [if_pos h]
    split <;> simp [hReference]
  · have hFalse : ¬ ∀ j ∈ bank \ real, actualPass j (color j) = true := by
      intro ht
      apply h
      intro i hi
      have hBank : E i ∈ bank := Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
      have hReal : E i ∉ real := by
        intro hm
        obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hm
        obtain rfl := E.injective hij
        exact (Finset.mem_sdiff.mp hj).2 hi
      exact (hPass i).symm ▸ ht (E i) (Finset.mem_sdiff.mpr ⟨hBank,hReal⟩)
    rw [if_neg hFalse,if_neg h]

end

end QSampVerif.HNTest.NativeMeasurement
