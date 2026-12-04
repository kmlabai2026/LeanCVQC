import Theorems.Lem_QSampVerif_NativeMBQCReconstructedKey
import Theorems.Lem_QSampVerif_NativeMBQCCharacterCross

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- Original equatorial and binary Fourier coordinates on one live
source pad. The binary coordinate includes signs transferred by CZ. -/
abbrev MBQCOriginalKeyCharacter := ZMod 8 × ZMod 2

/-- Evaluate a carried source character on the exact original long pad. -/
def mbqcOriginalKeyCharacter (χ : MBQCOriginalKeyCharacter) (key : Key) : ℂ :=
  equatorCharacter χ.1 (equatorPadExponent key.1 key.2) * PauliBinary.sign (χ.2 * key.1)

/-- CZ carries the equatorial characters to the two original updated
long pads and adds their parity to the neighboring binary coordinates. -/
def mbqcOriginalCZCharacter (left right : MBQCOriginalKeyCharacter) :
    MBQCOriginalKeyCharacter × MBQCOriginalKeyCharacter :=
  ((left.1,left.2+equatorParity right.1),(right.1,right.2+equatorParity left.1))

theorem mbqcOriginalKeyCharacter_CZ (χ τ : MBQCOriginalKeyCharacter) (a b : Key) :
    let keys := mbqcCZKeys a b
    let chars := mbqcOriginalCZCharacter χ τ
    mbqcOriginalKeyCharacter χ a * mbqcOriginalKeyCharacter τ b =
      mbqcOriginalKeyCharacter chars.1 keys.1 * mbqcOriginalKeyCharacter chars.2 keys.2 := by
  obtain ⟨x,t⟩ := a
  obtain ⟨y,u⟩ := b
  obtain ⟨ν,ξ⟩ := χ
  obtain ⟨μ,ζ⟩ := τ
  change _ = mbqcOriginalKeyCharacter (ν,ξ+equatorParity μ) (x,t+4*(y.val : ZMod 8)) *
    mbqcOriginalKeyCharacter (μ,ζ+equatorParity ν) (y,u+4*(x.val : ZMod 8))
  unfold mbqcOriginalKeyCharacter
  simp only [add_mul,PauliBinary.sign_add]
  nth_rw 1 [equatorCharacter_CZ_update ν t x y,equatorCharacter_CZ_update μ u y x]
  ring

private theorem teleportCharacter_feedback (χ : MBQCOriginalKeyCharacter) (k : Key) (d : ZMod 2) :
    mbqcOriginalKeyCharacter χ k =
      mbqcOriginalKeyCharacter χ (teleportOutputKeyEquiv d k) * PauliBinary.sign (χ.2*d) := by
  obtain ⟨x,t⟩ := k
  let next := teleportOutputKeyEquiv d (x,t)
  have hExp : equatorPadExponent next.1 next.2 = equatorPadExponent x t :=
    teleportOutputKeyEquiv_preserves_equatorExponent d x t
  have hx : x = next.1+d := by
    change x = (x+d)+d
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold mbqcOriginalKeyCharacter
  rw [hExp]
  have hSign : PauliBinary.sign (χ.2*x) = PauliBinary.sign (χ.2*next.1) * PauliBinary.sign (χ.2*d) := by
    rw [hx,mul_add,PauliBinary.sign_add]
  rw [hSign,mul_assoc]

private def usesFeedback : MBQCHorizontalMode → Bool
  | .real _ => true
  | .trap _ => false

/-- The private scalar from transporting the binary character through
actual real teleportation feedback, or through a trap without feedback. -/
def mbqcOriginalCharacterFeedback (mode : MBQCHorizontalMode) (χ : MBQCOriginalKeyCharacter) (d : W) : ℂ :=
  if usesFeedback mode then PauliBinary.sign (χ.2 * d 0) else 1

/-- At the original horizontal read, the removed key contributes one
public character and two bounded angle components. The fixed measured
Pauli bits and copied strict decoder bit are retained explicitly while
the surviving character uses exactly the original next long key. -/
theorem mbqcOriginalHorizontalOpening_character (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : W × W) (d : W) (χ τ : MBQCOriginalKeyCharacter) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let chars := mbqcOriginalCZCharacter χ τ
    let outer := equatorCharacter χ.1 (-δ)
    let branch (b : Bool) := angleComponent χ.1 mode.angle b *
      PauliBinary.sign ((chars.1.2 + if b then 1 else 0) * p.2 0)
    mbqcOriginalKeyCharacter χ o.left * mbqcOriginalKeyCharacter τ o.right =
      mbqcOriginalKeyCharacter chars.2 new * (outer * PauliBinary.sign (equatorParity χ.1 * p.1 0)) *
        mbqcOriginalCharacterFeedback mode chars.2 d * ∑ b : Bool, branch b := by
  intro o chars outer branch
  let keys := mbqcCZKeys o.left o.right
  let mask : ZMod 2 := o.mask.toNat
  obtain ⟨hSend,hPads,hRaw,hResult⟩ := mbqcOriginalHorizontalOpening_data mode δ new p d
  have hX : keys.1.1 = p.2 0 := congrFun (congrArg Prod.snd hPads) 0
  have hm : mask = p.1 0 := congrFun (congrArg Prod.fst hPads) 0
  have hδ : teleportInstruction mode.angle keys.1.1 keys.1.2 mask = δ := hSend
  have hDecode : decodedTeleportBit o.raw mask = d 0 := by
    have hUnmask : ∀ (a : Bool) (k : ZMod 2), decodedTeleportBit a k = (a.toNat : ZMod 2)+k := by decide
    rw [hUnmask,hRaw,hm,Pi.add_apply]
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hNext : (if usesFeedback mode then teleportOutputKeyEquiv (d 0) keys.2 else keys.2) = new := by
    have h := congrArg Prod.fst hResult
    cases mode with
    | real γ =>
      change teleportOutputKeyEquiv (decodedTeleportBit o.raw mask) keys.2 = new at h
      rw [hDecode] at h
      exact h
    | trap checked => exact h
  have hRight : mbqcOriginalKeyCharacter chars.2 keys.2 =
      mbqcOriginalKeyCharacter chars.2 new * mbqcOriginalCharacterFeedback mode chars.2 d := by
    unfold mbqcOriginalCharacterFeedback
    cases hMode : mode with
    | real γ =>
      have hEq : teleportOutputKeyEquiv (d 0) keys.2 = new := by
        simpa only [hMode,usesFeedback,if_true] using hNext
      rw [teleportCharacter_feedback chars.2 keys.2 (d 0),hEq]
      rfl
    | trap checked =>
      have hEq : keys.2 = new := by
        simpa only [hMode,usesFeedback,Bool.false_eq_true,if_false] using hNext
      rw [hEq]
      simp only [usesFeedback,Bool.false_eq_true,if_false,mul_one]
  have hLeft : mbqcOriginalKeyCharacter chars.1 keys.1 =
      (outer * PauliBinary.sign (equatorParity χ.1 * p.1 0)) * ∑ b : Bool, branch b := by
    unfold mbqcOriginalKeyCharacter
    change equatorCharacter χ.1 (equatorPadExponent keys.1.1 keys.1.2) * PauliBinary.sign (chars.1.2 * keys.1.1) = _
    rw [equatorCharacter_measurement χ.1 mode.angle keys.1.2 keys.1.1 mask,hδ,hm,hX]
    unfold branch outer
    simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,add_mul,zero_mul,one_mul,PauliBinary.sign_add,PauliBinary.sign_zero,mul_one]
    ring
  rw [mbqcOriginalKeyCharacter_CZ χ τ o.left o.right]
  change mbqcOriginalKeyCharacter chars.1 keys.1 * mbqcOriginalKeyCharacter chars.2 keys.2 = _
  rw [hLeft,hRight]
  ring

/-- The surviving original terminal coordinate has only a public
correction character and a binary character of its actual terminal pad. -/
theorem mbqcOriginalKeyCharacter_terminal (χ : MBQCOriginalKeyCharacter) (x : ZMod 2) (t : ZMod 8) :
    mbqcOriginalKeyCharacter χ (x,t) = equatorCharacter χ.1 (-(downgradeCommand x t).val) *
      PauliBinary.sign (χ.2*x + equatorParity χ.1 * downgradePhase x t) := by
  unfold mbqcOriginalKeyCharacter
  rw [equatorCharacter_downgrade,PauliBinary.sign_add]
  ring

end

end QSampVerif
