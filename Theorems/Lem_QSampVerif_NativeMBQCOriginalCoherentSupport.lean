import Theorems.Lem_QSampVerif_NativeMBQCOriginalUnchargedCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterMeasuredSites

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

private abbrev V (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)

/-- Every original live equatorial frequency remains attached to its
initial physical vertex until that vertex is measured. Both genuine
readout and CZ leave the static frequency on surviving vertices. -/
theorem mbqcOriginalCopyCoherentAdvance_charge_address {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length)
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (freq : Fin rows × Fin cols → ZMod 8)
    (hFreq : ∀ z, (u.charge z).1 = freq z.val)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (b : Bool) (z : V rows cols (k+1)) :
    ((mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).charge z).1 = freq z.val := by
  have he := List.getElem?_eq_getElem hk
  cases hEdge : (brickworkEdges rows cols)[k] with
  | horizontal r c =>
    have h := he.trans (congrArg some hEdge)
    rw [mbqcOriginalCopyCoherentAdvance_horizontal h]
    change (mbqcOriginalHorizontalCharacters h u.charge z).1 = _
    rw [mbqcOriginalHorizontalCharacters_equator,hFreq,mbqcOriginalHorizontalSurvivors_address h]
  | vertical r c =>
    have h := he.trans (congrArg some hEdge)
    rw [mbqcOriginalCopyCoherentAdvance_vertical h]
    change (mbqcOriginalVerticalCharacters h u.charge (mbqcOriginalVerticalRetain h z)).1 = _
    rw [mbqcOriginalVerticalCharacters_equator,hFreq,mbqcOriginalVerticalRetain_address h]

/-- A physically absent coherent branch has clear vector zero and
stays zero under every subsequent original copy update. -/
theorem mbqcOriginalCopyCoherentAdvance_clear_zero {n rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (hu : u.clear = 0)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) (b : Bool) :
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d b).clear = 0 := by
  unfold mbqcOriginalCopyCoherentAdvance
  split
  · rename_i r c h
    unfold MBQCOriginalCopyCoherentSide.horizontal
    simp only [mbqcOriginalHorizontalCharacterClear,hu,Pi.zero_comp,Matrix.mulVec_zero]
    funext z
    cases mode r c <;>
      simp [mbqcMeasuredRowClear,teleportCopyBranch,TrapCopy.trapDecodedPauliBranch,Function.comp_apply]
  · cases b <;> simp only [MBQCOriginalCopyCoherentSide.vertical,hu,Bool.false_eq_true,if_false,if_true,
      Matrix.mulVec_zero,Pi.zero_comp]
  · rfl

/-- At a horizontal original readout, the extra odd coherent branch
vanishes when the statically assigned frequency of the measured
original source site is zero. -/
theorem mbqcOriginalCopyCoherentAdvance_horizontal_zeroOdd {n rows cols k r c : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (u : MBQCOriginalCopyCoherentSide n rows cols S k) (freq : Fin rows × Fin cols → ZMod 8)
    (hFreq : ∀ z, (u.charge z).1 = freq z.val)
    (hZero : freq (mbqcOriginalHorizontalLeft h).val = 0)
    (cap : ℕ) (s : RoundStep n) (raw : Qubits s.outW.length)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j)
    (q : W rows cols k × W rows cols k) (d : W rows cols k) :
    (mbqcOriginalCopyCoherentAdvance u cap s raw mode angles q d true).clear = 0 := by
  have hz : (u.charge (mbqcOriginalHorizontalLeft h)).1 = 0 := (hFreq _).trans hZero
  rw [mbqcOriginalCopyCoherentAdvance_horizontal h]
  simp only [MBQCOriginalCopyCoherentSide.horizontal,mbqcOriginalHorizontalCharacterClear_zeroOdd _ _ _ _ _ _ hz,Pi.zero_comp]

/-- Chronological Fourier choices can vary only at the original
measured sites that have a nonzero source equatorial frequency. -/
def MBQCOriginalFourierChoice {J : Type*} (active : J → Bool) :=
  {b : J → Bool // ∀ j, b j = true → active j = true}

instance {J : Type*} [Fintype J] (active : J → Bool) : Fintype (MBQCOriginalFourierChoice active) := by
  unfold MBQCOriginalFourierChoice
  exact Fintype.ofFinite _

/-- A finite set of active original source sites gives exactly one
binary Fourier choice per site. All other choices are forced false. -/
def mbqcOriginalFourierChoiceEquiv {J : Type*} (active : J → Bool) :
    MBQCOriginalFourierChoice active ≃ ({j : J // active j = true} → Bool) :=
  { toFun := fun b j => b.val j.val
    invFun := fun b => ⟨fun j => if hj : active j = true then b ⟨j,hj⟩ else false,by
      intro j hj
      by_contra hn
      simp only [dif_neg hn,Bool.false_eq_true] at hj⟩
    left_inv := by
      intro b
      apply Subtype.ext
      funext j
      by_cases h : active j = true
      · simp only [dif_pos h]
      · have hb : b.val j = false := by
          cases hb : b.val j
          · rfl
          · exact (h (b.property j hb)).elim
        simp only [dif_neg h,hb]
    right_inv := by
      intro b
      funext j
      simp only [dif_pos j.property] }

/-- Exact count of the coherent terms after deleting all forced odd
zeros from one side of the original measured Fourier schedule. -/
theorem mbqcOriginalFourierChoice_card {J : Type*} [Fintype J] (active : J → Bool) :
    Fintype.card (MBQCOriginalFourierChoice active) =
      2 ^ (Finset.univ.filter (fun j => active j = true)).card := by
  rw [Fintype.card_congr (mbqcOriginalFourierChoiceEquiv active),Fintype.card_fun,Fintype.card_bool,
    Fintype.card_subtype]

end

end QSampVerif
