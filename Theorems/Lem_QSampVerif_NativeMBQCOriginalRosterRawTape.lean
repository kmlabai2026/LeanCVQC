import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

/-- Enumerate the exact initial joint roster pad book. -/
noncomputable instance mbqcOriginalRosterKeys_fintype (plans : List MBQCCopyPlan) (k : ℕ) :
    Fintype (MBQCOriginalRosterKeys plans k) := Fintype.ofFinite _

/-- Uniform finite coins at each original graph cut. -/
noncomputable instance mbqcOriginalRosterAngle_fintype {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) : Fintype D.Angle := D.angleFinite

noncomputable instance mbqcOriginalRosterMask_fintype {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) : Fintype D.Mask := D.maskFinite

/-- Project a finite complete public angle history onto its actual
native clock. The extension supplies values outside the used cut. -/
noncomputable def mbqcOriginalRosterAngles {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (init : ∀ j, (D j).Angle) :
    (k h : ℕ) → MBQCOriginalCopyChoices (fun j => (D j).Angle) k h → ∀ j, (D j).Angle
  | _,0,_,j => init j
  | k,h+1,(a,t),j => if he : k = j then he ▸ a else mbqcOriginalRosterAngles D init (k+1) h t j

/-- The fixed real raw roster path induces a bijection of the entire
original pad and fresh-mask ensemble with its final joint keys, public
instructions and independent consumed pad tape. -/
noncomputable def mbqcOriginalRosterFixedRawKeyTape {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (raw : ∀ j, Qubits (step j).outW.length) (ed : ℕ) : (k h : ℕ) → k+h = ed →
    (MBQCOriginalRosterKeys plans k × MBQCOriginalCopyChoices (fun j => (D j).Mask) k h) ≃
      MBQCOriginalRosterKeys plans ed × MBQCOriginalCopyChoices (fun j => (D j).Angle) k h × FutureUseMasks (fun j => (D j).width) k h
  | k,0,hk =>
    let _ : Unique (Unit × Unit) := uniqueOfSubsingleton ((),())
    (Equiv.cast (congrArg (MBQCOriginalRosterKeys plans) (show k = ed from hk))).prodCongr (Equiv.ofUnique Unit (Unit × Unit))
  | k,h+1,hk => nativeMBQCKeyTapeCons ((D k).keys (raw k))
      (mbqcOriginalRosterFixedRawKeyTape D raw ed (k+1) h (by omega))

private theorem deferredRosterKeys_eqAngles {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (raw : ∀ j, Qubits (step j).outW.length)
    (a b : ∀ j, (D j).Angle) (finish : ∀ j, MBQCOriginalRosterKeys plans j) (k h : ℕ)
    (hab : ∀ j, k ≤ j → j < k+h → a j = b j) (t : FutureUseMasks (fun j => (D j).width) k h) :
    mbqcOriginalRosterDeferredKeys D raw a finish k h t = mbqcOriginalRosterDeferredKeys D raw b finish k h t := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨p,t⟩ := t
    rw [mbqcOriginalRosterDeferredKeys,mbqcOriginalRosterDeferredKeys,hab k (by omega) (by omega)]
    rw [ih (k+1) (fun j hj hJ => hab j (by omega) (by omega)) t]

/-- The reindexed full roster reconstructs the exact same initial key
table as successive native backward replay of every graph cut. -/
theorem mbqcOriginalRosterFixedRawKeyTape_inverse {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (raw : ∀ j, Qubits (step j).outW.length)
    (ed k h : ℕ) (hk : k+h = ed) (default : ∀ j, (D j).Angle) (finish : ∀ j, MBQCOriginalRosterKeys plans j)
    (ang : MBQCOriginalCopyChoices (fun j => (D j).Angle) k h) (pad : FutureUseMasks (fun j => (D j).width) k h) :
    ((mbqcOriginalRosterFixedRawKeyTape D raw ed k h hk).symm (finish ed,ang,pad)).1 =
      mbqcOriginalRosterDeferredKeys D raw (mbqcOriginalRosterAngles D default k h ang) finish k h pad := by
  induction h generalizing k with
  | zero =>
    have hk' : k = ed := hk
    subst ed
    rfl
  | succ h ih =>
    obtain ⟨a,ang⟩ := ang
    obtain ⟨p,pad⟩ := pad
    let r := mbqcOriginalRosterFixedRawKeyTape D raw ed (k+1) h (by omega)
    let angles := mbqcOriginalRosterAngles D default k (h+1) (a,ang)
    change (((D k).keys (raw k)).symm ((r.symm (finish ed,ang,pad)).1,a,p)).1 = _
    rw [ih (k+1) (by omega) ang pad]
    have hTail : mbqcOriginalRosterDeferredKeys D raw (mbqcOriginalRosterAngles D default (k+1) h ang) finish (k+1) h pad =
        mbqcOriginalRosterDeferredKeys D raw angles finish (k+1) h pad := by
      apply deferredRosterKeys_eqAngles
      intro j hJ _
      simp only [angles,mbqcOriginalRosterAngles,dif_neg (show k ≠ j by omega)]
    rw [hTail]
    have hA : angles k = a := by simp only [angles,mbqcOriginalRosterAngles,dif_pos (show k = k from rfl)]
    change _ = (((D k).keys (raw k)).symm
      (mbqcOriginalRosterDeferredKeys D raw angles finish (k+1) h pad,angles k,p)).1
    rw [hA]

end QSampVerif
