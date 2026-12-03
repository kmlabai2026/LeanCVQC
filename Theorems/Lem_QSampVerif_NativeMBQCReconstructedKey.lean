import Theorems.Lem_QSampVerif_NativeMBQCClippedReplay
import Theorems.Lem_QSampVerif_MeasurementFeedback

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

private abbrev W := Fin 1 → ZMod 2

/-- Original private opening for one horizontal response, with the
consumed input keys separate from the mask and clipped raw bit. -/
structure MBQCHorizontalOpening where
  left : Key
  right : Key
  mask : Bool
  raw : Bool

/-- Recover the original keys at a fixed public angle and surviving pad.
The decoded measurement is kept as a private record and is not exposed
to the prover. -/
def mbqcOriginalHorizontalOpening (mode : MBQCHorizontalMode) (δ : ZMod 8) (new : Key)
    (p : W × W) (d : W) : MBQCHorizontalOpening :=
  let real := match mode with | .real _ => true | .trap _ => false
  let o := (mbqcMeasuredKeyEquiv mode.angle real).symm
    (p.1 0,p.2 0,new.1,new.2,δ,d 0)
  ⟨(o.1.1.1,o.1.1.2.1),(o.1.1.2.2.1,o.1.1.2.2.2),decide (o.1.2 = 1),o.2⟩

private theorem cast_decide_bit (r : ZMod 2) : ((decide (r = 1)).toNat : ZMod 2) = r := by
  revert r
  decide

private theorem decode_plus_mask (b : Bool) (r : ZMod 2) :
    (b.toNat : ZMod 2) = decodedTeleportBit b r + r := by
  revert b r
  decide

private theorem const_bit_word (p : W) : (fun _ => p 0) = p := by
  funext j
  rw [Fin.eq_zero j]

/-- The reconstructed opening sends exactly the fixed command, recovers
the original raw bit, and recreates the measured pad labels. Its
successor key and private check agree with the exact edge replay. -/
theorem mbqcOriginalHorizontalOpening_data (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : W × W) (d : W) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let after := mbqcCZKeys o.left o.right
    mbqcHorizontalInstruction mode o.left o.right o.mask = δ ∧
    ((fun _ => (o.mask.toNat : ZMod 2)),(fun _ => after.1.1)) = p ∧
    (o.raw.toNat : ZMod 2) = (d+p.1) 0 ∧
    mbqcHorizontalResult mode o.left o.right o.mask o.raw =
      (new,match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)) := by
  intro o after
  let real := match mode with | .real _ => true | .trap _ => false
  let e := mbqcMeasuredKeyEquiv mode.angle real
  let w := (p.1 0,p.2 0,new.1,new.2,δ,d 0)
  let a := e.symm w
  have hApply : e a = w := e.apply_symm_apply w
  have hOpen : o = ⟨(a.1.1.1,a.1.1.2.1),(a.1.1.2.2.1,a.1.1.2.2.2),decide (a.1.2 = 1),a.2⟩ := rfl
  have hMask : (o.mask.toNat : ZMod 2) = p.1 0 := by
    rw [hOpen]
    change ((decide (a.1.2 = 1)).toNat : ZMod 2) = p.1 0
    rw [cast_decide_bit]
    exact congrArg Prod.fst hApply
  have hLeft : after.1.1 = p.2 0 := congrArg (fun z => z.2.1) hApply
  have hDec : decodedTeleportBit o.raw (o.mask.toNat : ZMod 2) = d 0 := by
    rw [hOpen]
    change decodedTeleportBit a.2 ((decide (a.1.2 = 1)).toNat : ZMod 2) = d 0
    rw [cast_decide_bit]
    exact congrArg (fun z => z.2.2.2.2.2) hApply
  refine ⟨?_,?_,?_,?_⟩
  · unfold mbqcHorizontalInstruction
    rw [hOpen]
    change teleportInstruction mode.angle _ _ ((decide (a.1.2 = 1)).toNat : ZMod 2) = δ
    rw [cast_decide_bit]
    exact congrArg (fun z => z.2.2.2.2.1) hApply
  · apply Prod.ext
    · simp only [hMask,const_bit_word]
    · simp only [hLeft,const_bit_word]
  · rw [decode_plus_mask,hDec,hMask]
    rfl
  · have hNew : (if real then teleportOutputKeyEquiv (d 0) after.2 else after.2) = new := by
      rw [← hDec,hOpen]
      change (if real then teleportOutputKeyEquiv (decodedTeleportBit a.2
        ((decide (a.1.2 = 1)).toNat : ZMod 2)) _ else _) = new
      rw [cast_decide_bit]
      exact congrArg (fun z => (z.2.2.1,z.2.2.2.1)) hApply
    have hCheck : (o.raw == o.mask) = decide (d 0 = 0) := by
      rw [← hDec]
      exact (by decide : ∀ b m : Bool, (b == m) = decide (decodedTeleportBit b (m.toNat : ZMod 2) = 0)) _ _
    change mbqcHorizontalResult mode o.left o.right o.mask o.raw = _
    cases hMode : mode with
    | real γ =>
      simpa only [mbqcHorizontalResult,hDec,real,hMode,if_true] using congrArg (fun k => (k,true)) hNew
    | trap checked =>
      simpa only [mbqcHorizontalResult,real,hMode,Bool.false_eq_true,if_false,hCheck] using
        congrArg (fun k => (k,!checked || decide (d 0 = 0))) hNew

/-- The pre-feedback surviving pad in the original opening is the
precise pad used by the measured Pauli branch, including its phase. -/
theorem mbqcOriginalHorizontalOpening_survivingPad (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : W × W) (d : W) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let k := (mbqcCZKeys o.left o.right).2
    padXT k.1 k.2 = match mode with
      | .real _ => survivingPadBeforeFeedback new.1 (d 0) new.2
      | .trap _ => padXT new.1 new.2 := by
  intro o k
  have h := mbqcOriginalHorizontalOpening_data mode δ new p d
  rcases h with ⟨_,hPads,hRaw,hResult⟩
  have hMask : (o.mask.toNat : ZMod 2) = p.1 0 := congrFun (congrArg Prod.fst hPads) 0
  have hDec : decodedTeleportBit o.raw (o.mask.toNat : ZMod 2) = d 0 := by
    have h := decode_plus_mask o.raw (o.mask.toNat : ZMod 2)
    rw [hRaw,hMask] at h
    rw [hMask]
    exact add_right_cancel (show decodedTeleportBit o.raw (p.1 0) + p.1 0 = d 0 + p.1 0 from h.symm)
  have hK : (mbqcHorizontalResult mode o.left o.right o.mask o.raw).1 = new := congrArg Prod.fst hResult
  cases hMode : mode with
  | real γ =>
    simp only [hMode,mbqcHorizontalResult] at hK
    change padXT k.1 k.2 = survivingPadBeforeFeedback new.1 (d 0) new.2
    change teleportOutputKeyEquiv (decodedTeleportBit o.raw (o.mask.toNat : ZMod 2)) k = new at hK
    rw [hDec] at hK
    rw [← hK,survivingPadBeforeFeedback_eq]
    simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  | trap checked =>
    simp only [hMode,mbqcHorizontalResult] at hK
    change k = new at hK
    rw [hK]

private def originalOpeningTupleEquiv :
    (((ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8) × ZMod 2) × Bool) ≃ MBQCHorizontalOpening where
  toFun a := ⟨(a.1.1.1,a.1.1.2.1),(a.1.1.2.2.1,a.1.1.2.2.2),decide (a.1.2 = 1),a.2⟩
  invFun a := (((a.left.1,a.left.2,a.right.1,a.right.2),(a.mask.toNat : ZMod 2)),a.raw)
  left_inv := by
    rintro ⟨⟨⟨x,t,y,u⟩,r⟩,b⟩
    simp only [cast_decide_bit]
  right_inv := by
    rintro ⟨left,right,r,b⟩
    cases r <;> rfl

private def reindexedOpeningTupleEquiv :
    (ZMod 8 × Key × (W × W) × W) ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 × ZMod 2) where
  toFun a := (a.2.2.1.1 0,a.2.2.1.2 0,a.2.1.1,a.2.1.2,a.1,a.2.2.2 0)
  invFun a := (a.2.2.2.2.1,(a.2.2.1,a.2.2.2.1),
    (fun _ => a.1,fun _ => a.2.1),fun _ => a.2.2.2.2.2)
  left_inv := by
    rintro ⟨δ,⟨x,t⟩,⟨r,y⟩,d⟩
    simp only [const_bit_word]
  right_inv := by rintro ⟨r,y,x,t,δ,d⟩; rfl

/-- Original private key openings are in bijection with the full public
angle, surviving key, measured-pad and decoded-report coordinates. -/
def mbqcOriginalHorizontalOpeningEquiv (mode : MBQCHorizontalMode) :
    (ZMod 8 × Key × (W × W) × W) ≃ MBQCHorizontalOpening :=
  let real := match mode with | .real _ => true | .trap _ => false
  reindexedOpeningTupleEquiv.trans ((mbqcMeasuredKeyEquiv mode.angle real).symm.trans originalOpeningTupleEquiv)

noncomputable instance : Fintype MBQCHorizontalOpening :=
  Fintype.ofEquiv _ originalOpeningTupleEquiv

/-- Every original pad and mask is summed exactly once, and the raw
branch remains part of the same quantum sum. The identity is valid for
arbitrary continuation values associated with each private opening. -/
theorem mbqcOriginalHorizontalOpening_sum {B : Type*} [AddCommMonoid B] (mode : MBQCHorizontalMode)
    (f : MBQCHorizontalOpening → B) :
    (∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool, f ⟨left,right,mask,raw⟩) =
      ∑ δ : ZMod 8, ∑ key : Key, ∑ p : W × W, ∑ d : W, f (mbqcOriginalHorizontalOpening mode δ key p d) := by
  let e : Key × Key × Bool × Bool ≃ MBQCHorizontalOpening := {
    toFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
    invFun := fun o => (o.left,o.right,o.mask,o.raw)
    left_inv := by rintro ⟨l,r,m,b⟩; rfl
    right_inv := by rintro ⟨l,r,m,b⟩; rfl }
  calc
    _ = ∑ o : Key × Key × Bool × Bool, f (e o) := by
      simp only [Fintype.sum_prod_type]
      rfl
    _ = ∑ o : MBQCHorizontalOpening, f o := e.sum_comp f
    _ = ∑ o : ZMod 8 × Key × (W × W) × W, f (mbqcOriginalHorizontalOpeningEquiv mode o) :=
      ((mbqcOriginalHorizontalOpeningEquiv mode).sum_comp f).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl


end QSampVerif.NativeFixedTranscript
