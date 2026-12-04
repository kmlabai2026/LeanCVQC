import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterKeys
import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev W := Fin 1 → ZMod 2
private abbrev Character := MBQCOriginalKeyCharacter

/-- The character product over the actual still-live original graph
keys of one copy, including every surviving coordinate. -/
def mbqcOriginalLiveCharacters {I : Type*} [Fintype I] (f : I → Character) (keys : I → Key) : ℂ :=
  ∏ i : I, mbqcOriginalKeyCharacter (f i) (keys i)

/-- An original measured vertex is deleted and only its physical
successor's binary character receives the horizontal CZ sign. -/
def mbqcOriginalHorizontalCharacters {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (f : Live rows cols k → Character) : Live rows cols (k+1) → Character :=
  let l := mbqcOriginalHorizontalLeft h
  let j := mbqcOriginalHorizontalRight h
  let A := mbqcOriginalHorizontalSurvivors h
  let t := (mbqcOriginalCZCharacter (f l) (f (A j).val)).2
  Function.update (fun i => f (A i).val) j t

/-- One summand of the eliminated original equatorial character. Every
argument is fixed by the public angle, fixed Pauli history and copied
private decoded bit, or fixed by the preexisting Fourier coordinate. -/
def mbqcOriginalHorizontalCharacterTerm (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (p : W × W) (d : W) (left right : Character) (b : Bool) : ℂ :=
  let chars := mbqcOriginalCZCharacter left right
  (equatorCharacter left.1 (-δ) * PauliBinary.sign (equatorParity left.1 * p.1 0)) *
    mbqcOriginalCharacterFeedback mode chars.2 d *
    (angleComponent left.1 mode.angle b * PauliBinary.sign ((chars.1.2 + if b then 1 else 0) * p.2 0))

/-- The original raw-key inverse at a horizontal clock transports an
entire incoming live character product, preserving every unused pad and
amounting to the exact two local private contributions. -/
theorem mbqcOriginalHorizontalKeyCut_characters {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (f : Live rows cols k → Character) (keys : Live rows cols (k+1) → Key)
    (δ : ZMod 8) (q : W × W) (d : W) :
    let old := ((mbqcOriginalHorizontalKeyCut h mode).symm (keys,δ,q,d)).1
    let A := mbqcOriginalHorizontalSurvivors h
    let left := f (mbqcOriginalHorizontalLeft h)
    let right := f (A (mbqcOriginalHorizontalRight h)).val
    mbqcOriginalLiveCharacters f old = mbqcOriginalLiveCharacters (mbqcOriginalHorizontalCharacters h f) keys *
      ∑ b : Bool, mbqcOriginalHorizontalCharacterTerm mode δ q d left right b := by
  intro old A left right
  let l := mbqcOriginalHorizontalLeft h
  let j := mbqcOriginalHorizontalRight h
  let χ := mbqcOriginalHorizontalCharacters h f
  let g (v : Live rows cols k) := mbqcOriginalKeyCharacter (f v) (old v)
  let term := mbqcOriginalHorizontalCharacterTerm mode δ q d left right
  let other (v : {v : Live rows cols (k+1) // v ≠ j}) := mbqcOriginalKeyCharacter (f (A v.val).val) (keys v.val)
  let T := A.trans (Equiv.subtypeEquivRight (fun v => not_congr Subtype.val_injective.eq_iff))
  let oldg (v : {v : Live rows cols k // v ≠ l}) := g v.val
  obtain ⟨hL,hR,_,hAway⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode keys δ q d
  have hOpened := mbqcOriginalHorizontalOpening_character mode δ (keys j) q d left right
  have hStep : g l * g (A j).val = mbqcOriginalKeyCharacter (χ j) (keys j) * ∑ b : Bool, term b := by
    let op := mbqcOriginalHorizontalOpening mode δ (keys j) q d
    have hL' : old l = op.left := hL
    have hR' : old (A j).val = op.right := hR
    have hχ : χ j = (mbqcOriginalCZCharacter left right).2 := by
      change Function.update (fun v => f (A v).val) j (mbqcOriginalCZCharacter left right).2 j = _
      exact Function.update_self _ _ _
    have hSum : (∑ b : Bool, term b) =
        (equatorCharacter left.1 (-δ) * PauliBinary.sign (equatorParity left.1 * q.1 0)) *
          mbqcOriginalCharacterFeedback mode (mbqcOriginalCZCharacter left right).2 d *
          ∑ b : Bool, angleComponent left.1 mode.angle b *
            PauliBinary.sign (((mbqcOriginalCZCharacter left right).1.2 + if b then 1 else 0) * q.2 0) := by
      rw [Finset.mul_sum]
      rfl
    calc
      _ = mbqcOriginalKeyCharacter left op.left * mbqcOriginalKeyCharacter right op.right :=
        congrArg₂ (fun a b : Key => mbqcOriginalKeyCharacter left a * mbqcOriginalKeyCharacter right b) hL' hR'
      _ = _ := by
        rw [hχ,hSum]
        convert hOpened using 1
        dsimp only
        ring
  have hOld : mbqcOriginalLiveCharacters f old = g l * (g (A j).val * ∏ v, other v) := by
    change (∏ v : Live rows cols k, g v) = _
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ l]
    congr 1
    have hChange : (∏ v : {v : Live rows cols k // v ≠ l}, g v.val) =
        ∏ v : Live rows cols (k+1), g (A v).val := (T.prod_comp oldg).symm
    rw [hChange,Fintype.prod_eq_mul_prod_subtype_ne _ j]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have hKey : old (A v.val).val = keys v.val := hAway v
    change mbqcOriginalKeyCharacter (f (A v.val).val) (old (A v.val).val) = _
    rw [hKey]
  have hNew : mbqcOriginalLiveCharacters χ keys = mbqcOriginalKeyCharacter (χ j) (keys j) * ∏ v, other v := by
    unfold mbqcOriginalLiveCharacters
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have hv : χ v.val = f (A v.val).val := by
      change Function.update (fun u => f (A u).val) j (mbqcOriginalCZCharacter left right).2 v.val = _
      exact Function.update_of_ne v.property _ _
    rw [hv]
  change mbqcOriginalLiveCharacters f old = mbqcOriginalLiveCharacters χ keys * ∑ b : Bool, term b
  rw [hOld,hNew,← mul_assoc,hStep]
  ring

private theorem verticalEndpoints_ne {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalVerticalEndpoints h 1 ≠ mbqcOriginalVerticalEndpoints h 0 := by
  intro he
  have hRow := congrArg (fun v : Live rows cols k => v.val.1.val) he
  change r+1 = r+0 at hRow
  omega

/-- Carry the whole character table across the original vertical CZ,
with both binary updates on their original unchanged row coordinates. -/
def mbqcOriginalVerticalCharacters {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (f : Live rows cols k → Character) : Live rows cols k → Character :=
  let a := mbqcOriginalVerticalEndpoints h 0
  let b := mbqcOriginalVerticalEndpoints h 1
  let z := mbqcOriginalCZCharacter (f a) (f b)
  Function.update (Function.update f a z.1) b z.2

private theorem prod_replace_two {I M : Type*} [Fintype I] [DecidableEq I] [CommMonoid M]
    (f g : I → M) (a b : I) (hab : b ≠ a) (hMain : f a * f b = g a * g b)
    (hAway : ∀ i, i ≠ a → i ≠ b → f i = g i) : (∏ i, f i) = ∏ i, g i := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a,Fintype.prod_eq_mul_prod_subtype_ne _ a]
  let b' : {i : I // i ≠ a} := ⟨b,hab⟩
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ b',Fintype.prod_eq_mul_prod_subtype_ne _ b']
  simp only [← mul_assoc]
  change f a * f b * _ = g a * g b * _
  rw [hMain]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact hAway i.val.val i.val.property (fun he => i.property (Subtype.ext he))

/-- Vertical CZ is exactly the forward live-table character update on
original physical addresses and keeps every unrelated key. -/
theorem mbqcOriginalVerticalKeyCut_characters {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (f : Live rows cols k → Character) (keys : Live rows cols k → Key) :
    mbqcOriginalLiveCharacters f keys = mbqcOriginalLiveCharacters
      (mbqcOriginalVerticalCharacters h f ∘ mbqcOriginalVerticalRetain h) (mbqcOriginalVerticalKeyCut h keys) := by
  let a := mbqcOriginalVerticalEndpoints h 0
  let b := mbqcOriginalVerticalEndpoints h 1
  let chars := mbqcOriginalVerticalCharacters h f
  let update := mbqcOriginalVerticalUpdatedKeys h keys
  let E := mbqcOriginalVerticalRetain h
  have hEq (v : Live rows cols (k+1)) : (mbqcOriginalVerticalKeyCut h keys) v = update (E v) := rfl
  unfold mbqcOriginalLiveCharacters
  simp only [hEq,Function.comp_apply]
  rw [Equiv.prod_comp E (fun v => mbqcOriginalKeyCharacter (chars v) (update v))]
  have hBA : b ≠ a := verticalEndpoints_ne h
  have hAt : (update a,update b) = mbqcCZKeys (keys a) (keys b) := mbqcOriginalVerticalUpdatedKeys_pair h keys
  let z := mbqcOriginalCZCharacter (f a) (f b)
  let p := mbqcCZKeys (keys a) (keys b)
  have hC (i : Live rows cols k) : chars i = Function.update (Function.update f a z.1) b z.2 i := rfl
  have hU (i : Live rows cols k) : update i = Function.update (Function.update keys a p.1) b p.2 i := rfl
  have ha : chars a = z.1 := by rw [hC,Function.update_of_ne hBA.symm,Function.update_self]
  have hb : chars b = z.2 := by rw [hC,Function.update_self]
  have hkA : update a = p.1 := congrArg Prod.fst hAt
  have hkB : update b = p.2 := congrArg Prod.snd hAt
  refine prod_replace_two _ _ a b hBA ?_ ?_
  · rw [hkA,hkB,ha,hb]
    exact mbqcOriginalKeyCharacter_CZ (f a) (f b) (keys a) (keys b)
  · intro i ha hb
    rw [hC,hU,Function.update_of_ne hb,Function.update_of_ne hb,Function.update_of_ne ha,Function.update_of_ne ha]

end

end QSampVerif
