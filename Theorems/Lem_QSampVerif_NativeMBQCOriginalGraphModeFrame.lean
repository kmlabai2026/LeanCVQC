import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphActiveCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCipherMode
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The public angle alphabet has the same type for all real/test
choices on the original graph geometry. -/
theorem mbqcOriginalRosterModeAngleType {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (l r : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) (j : ℕ) :
    (mbqcOriginalRosterCuts plans S cap l step j).Angle = (mbqcOriginalRosterCuts plans S cap r step j).Angle := by
  by_cases hj : j < mbqcPlanEdgeRounds plans
  · simp only [mbqcOriginalRosterCuts,dif_pos hj]
    rfl
  · simp only [mbqcOriginalRosterCuts,dif_neg hj]

/-- The original Pauli and decoded alphabets are common across real
and trap mode lists on the same graph geometry. -/
theorem mbqcOriginalRosterModeMeasuredType {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (l r : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) (j : ℕ) :
    W (mbqcOriginalRosterCuts plans S cap l step j) = W (mbqcOriginalRosterCuts plans S cap r step j) :=
  congrArg NativeMeasuredWord ((mbqcOriginalRosterCuts_public_width plans S cap l step j).trans
    (mbqcOriginalRosterCuts_public_width plans S cap r step j).symm)

universe u

private theorem castLetters_trans {A B C : Type u} (e : A = B) (f : B = C) (g : A = C) (a : A) :
    Equiv.cast f (Equiv.cast e a) = Equiv.cast g a := by
  subst B C
  rfl

private theorem castAngle_trans {A B C : Type u} (e : A = B) (f : B = C) (g : A = C) (a : A) :
    Equiv.cast f (e.mp a) = Equiv.cast g a := by
  subst B C
  rfl

private theorem originalRosterCoherentAdvance_modeFrame {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (l r : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap l step j).Angle)
    (u v : MBQCOriginalRosterCoherentSide n plans S k) (hC : u.cipher = v.cipher) (hF : u.charge = v.charge)
    (q : W (mbqcOriginalRosterCuts plans S cap l step k) × W (mbqcOriginalRosterCuts plans S cap l step k))
    (d : W (mbqcOriginalRosterCuts plans S cap l step k)) (d' : W (mbqcOriginalRosterCuts plans S cap r step k)) (b : Bool) :
    let angle' j := (mbqcOriginalRosterModeAngleType plans cap l r step j).mp (angle j)
    let t := Equiv.cast (mbqcOriginalRosterModeMeasuredType plans cap l r step k)
    let L := mbqcOriginalRosterCoherentAdvance plans cap l step raw angle k u q d b
    let R := mbqcOriginalRosterCoherentAdvance plans cap r step raw angle' k v (t q.1,t q.2) d' b
    L.cipher = R.cipher ∧ L.charge = R.charge := by
  intro angle' t L R
  let X := mbqcOriginalRosterCuts plans S cap l step k
  let Y := mbqcOriginalRosterCuts plans S cap r step k
  let C := mbqcOriginalRosterCutAt plans S hk cap l (step k)
  let D := mbqcOriginalRosterCutAt plans S hk cap r (step k)
  have hX : X = C := by unfold X C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  have hY : Y = D := by unfold Y D; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let i := mbqcOriginalEdgeCopy plans hk
  let localRound := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let A := mbqcOriginalCopyPublicAngle plans[i].shape.rows plans[i].shape.columns localRound
  let Q := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns localRound)
  let aX : X.Angle = A := congrArg MBQCOriginalRosterCut.Angle hX
  let aY : Y.Angle = A := congrArg MBQCOriginalRosterCut.Angle hY
  let pX : W X = Q := congrArg W hX
  let pY : W Y = Q := congrArg W hY
  let fX := Equiv.cast aX
  let fY := Equiv.cast aY
  let wX := Equiv.cast pX
  let wY := Equiv.cast pY
  have hAngles : fY (angle' k) = fX (angle k) :=
    castAngle_trans (A := X.Angle) (B := Y.Angle) (C := A)
      (mbqcOriginalRosterModeAngleType plans cap l r step k) aY aX (angle k)
  have hPauli (z : W X) : wY (t z) = wX z := by
    exact castLetters_trans (A := W X) (B := W Y) (C := Q)
      (mbqcOriginalRosterModeMeasuredType plans cap l r step k) pY pX z
  have left : L = mbqcOriginalRosterCutAt_coherentAdvance plans hk cap l (step k) (raw k)
      (fX (angle k)) u (wX q.1,wX q.2) (wX d) b :=
    mbqcOriginalRosterCoherentAdvance_activeCut plans hk cap l step raw angle u q d b
  have right : R = mbqcOriginalRosterCutAt_coherentAdvance plans hk cap r (step k) (raw k)
      (fX (angle k)) v (wX q.1,wX q.2) (wY d') b := by
    have right₀ : R = mbqcOriginalRosterCutAt_coherentAdvance plans hk cap r (step k) (raw k)
        (fY (angle' k)) v (wY (t q.1),wY (t q.2)) (wY d') b :=
      mbqcOriginalRosterCoherentAdvance_activeCut plans hk cap r step raw angle' v (t q.1,t q.2) d' b
    exact right₀.trans (by rw [hAngles,hPauli,hPauli])
  have agree := mbqcOriginalRosterCutAt_coherentCipherMode plans hk cap l r (step k) (raw k)
    (fX (angle k)) u v hC hF (wX q.1,wX q.2) (wX d) (wY d') b
  exact ⟨(congrArg MBQCOriginalRosterCoherentSide.cipher left).trans
    (agree.1.trans (congrArg MBQCOriginalRosterCoherentSide.cipher right).symm),
    (congrArg MBQCOriginalRosterCoherentSide.charge left).trans
      (agree.2.trans (congrArg MBQCOriginalRosterCoherentSide.charge right).symm)⟩

/-- Once the original public graph clock, angles, measured Pauli and
Fourier tapes are fixed, changing the hidden real/test instructions and
their private decoded records affects only the clear part of the branch. -/
theorem mbqcOriginalRosterDecodedWords_modeFrame {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (l r : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap l step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap l step j) × W (mbqcOriginalRosterCuts plans S cap l step j))
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u v : MBQCOriginalRosterCoherentSide n plans S k) (hC : u.cipher = v.cipher) (hF : u.charge = v.charge) :
    let Left := mbqcOriginalRosterCuts plans S cap l step
    let Right := mbqcOriginalRosterCuts plans S cap r step
    let m j := (Left j).width
    let m' j := (Right j).width
    let angle' j := (mbqcOriginalRosterModeAngleType plans cap l r step j).mp (angle j)
    let q j := let e := Equiv.cast (mbqcOriginalRosterModeMeasuredType plans cap l r step j); (e (pauli j).1,e (pauli j).2)
    ∀ (d : MBQCOriginalDecodedWords m k h) (d' : MBQCOriginalDecodedWords m' k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
      let L := mbqcOriginalDecodedWordsRun m (mbqcOriginalRosterCoherentAdvance plans cap l step raw angle) k h
        (MBQCOriginalCopyChoices.padTape pauli k h) d b u
      let R := mbqcOriginalDecodedWordsRun m' (mbqcOriginalRosterCoherentAdvance plans cap r step raw angle') k h
        (MBQCOriginalCopyChoices.padTape q k h) d' b v
      L.cipher = R.cipher ∧ L.charge = R.charge := by
  induction h generalizing k with
  | zero => intro Left Right m m' angle' q d d' b L R; exact ⟨hC,hF⟩
  | succ h ih =>
    intro Left Right m m' angle' q d d' b L R
    obtain ⟨d,ds⟩ := d
    obtain ⟨d',ds'⟩ := d'
    obtain ⟨b,bs⟩ := b
    let nextL := mbqcOriginalRosterCoherentAdvance plans cap l step raw angle k u (pauli k) d b
    let nextR := mbqcOriginalRosterCoherentAdvance plans cap r step raw angle' k v (q k) d' b
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    obtain ⟨hc,hf⟩ := originalRosterCoherentAdvance_modeFrame plans hk cap l r step raw angle u v hC hF (pauli k) d d' b
    exact ih (k+1) (by omega) nextL nextR hc hf ds ds' bs

end

end QSampVerif
