import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterCuts
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterStep

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev Ch := MBQCOriginalKeyCharacter

private abbrev V (plans : List MBQCCopyPlan) (i : Fin plans.length) (s : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take s)

/-- Source Fourier charges on the actual live vertices of the original
roster, at one absolute preparation graph clock. -/
abbrev MBQCOriginalRosterCharacters (plans : List MBQCCopyPlan) (k : ℕ) :=
  ∀ j : Fin plans.length, MBQCOriginalRosterVertex plans k j → Ch

/-- Evaluate the original roster character on every retained private
long key at that same absolute native graph clock. -/
def mbqcOriginalRosterCharactersValue {plans : List MBQCCopyPlan} {k : ℕ}
    (f : MBQCOriginalRosterCharacters plans k) (key : MBQCOriginalRosterKeys plans k) : ℂ :=
  ∏ j, mbqcOriginalLiveCharacters (f j) (key j)

private def focusTables {J A : Type} [DecidableEq J] (L : J → ℕ → Type)
    (i : J) {t q : J → ℕ} {r : ℕ} (hi : t i = r) (hRest : ∀ j : {j // j ≠ i}, t j.val = q j.val) :
    (∀ j, L j (t j) → A) ≃ (L i r → A) × (∀ j : {j // j ≠ i}, L j.val (q j.val) → A) :=
  (Equiv.piSplitAt i _).trans
    ((Equiv.arrowCongr (Equiv.cast (congrArg (L i) hi)) (Equiv.refl A)).prodCongr
      (Equiv.piCongrRight (fun j => Equiv.arrowCongr
        (Equiv.cast (congrArg (L j.val) (hRest j))) (Equiv.refl A))))

/-- Focus the same original physical copy for character tables as for
private long keys, keeping the idle roster on its shared prior chart. -/
def mbqcOriginalRosterFocusCharacters (plans : List MBQCCopyPlan) {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val) :
    MBQCOriginalRosterCharacters plans k ≃ (V plans i offset → Ch) ×
      (∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterVertex plans ref j.val → Ch) :=
  focusTables (V plans) i h hRest

/-- Both components of the focus are the same original character
coordinates transported along their physical vertex equivalences. -/
theorem mbqcOriginalRosterFocusCharacters_apply {plans : List MBQCCopyPlan} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (f : MBQCOriginalRosterCharacters plans k) :
    let out := mbqcOriginalRosterFocusCharacters plans i h hRest f
    out.1 = f i ∘ (Equiv.cast (congrArg (V plans i) h)).symm ∧
      ∀ j : {j : Fin plans.length // j ≠ i},
        out.2 j = f j.val ∘ (Equiv.cast (congrArg (V plans j.val) (hRest j))).symm := by
  exact ⟨rfl,fun _ => rfl⟩

private theorem liveCharacters_cast (L : ℕ → Type) [∀ t, Fintype (L t)] {a b : ℕ} (h : a = b)
    (f : L a → Ch) (key : L a → Key) :
    let e := Equiv.cast (congrArg L h)
    mbqcOriginalLiveCharacters f key = mbqcOriginalLiveCharacters
      ((Equiv.arrowCongr e (Equiv.refl Ch)) f) ((Equiv.arrowCongr e (Equiv.refl Key)) key) := by
  subst b
  rfl

private theorem characters_focus {J : Type} [Fintype J] [DecidableEq J] (L : J → ℕ → Type)
    [∀ j t, Fintype (L j t)] (i : J) {t q : J → ℕ} {r : ℕ} (hi : t i = r)
    (hRest : ∀ j : {j // j ≠ i}, t j.val = q j.val)
    (f : ∀ j, L j (t j) → Ch) (key : ∀ j, L j (t j) → Key) :
    let e : (∀ j, L j (t j) → Ch) ≃ _ := focusTables L i hi hRest
    let g : (∀ j, L j (t j) → Key) ≃ _ := focusTables L i hi hRest
    (∏ j, mbqcOriginalLiveCharacters (f j) (key j)) = mbqcOriginalLiveCharacters (e f).1 (g key).1 *
      ∏ j, mbqcOriginalLiveCharacters ((e f).2 j) ((g key).2 j) := by
  intro e g
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  congr 1
  · exact liveCharacters_cast (L i) hi (f i) (key i)
  · apply Finset.prod_congr rfl
    intro j _
    exact liveCharacters_cast (L j.val) (hRest j) (f j.val) (key j.val)

/-- The signed source character factors over the original active copy
and the idle copies on the same exact simultaneous key charts. -/
theorem mbqcOriginalRosterFocusCharacters_value {plans : List MBQCCopyPlan} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (f : MBQCOriginalRosterCharacters plans k) (key : MBQCOriginalRosterKeys plans k) :
    let g := mbqcOriginalRosterFocusCharacters plans i h hRest f
    let p := mbqcOriginalRosterFocusKeys plans i h hRest key
    mbqcOriginalRosterCharactersValue f key = mbqcOriginalLiveCharacters g.1 p.1 *
      ∏ j, mbqcOriginalLiveCharacters (g.2 j) (p.2 j) :=
  characters_focus (V plans) i h hRest f key

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The input character chart for an actual global retained-copy graph
cut, with the original local clock of the active copy. -/
def mbqcOriginalRosterEdgeCharactersBefore (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusCharacters plans (k := k) (ref := k) (offset := offset plans k)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl)

/-- The output character chart uses the identical idle physical copy
coordinates as the input chart and advances the addressed copy. -/
def mbqcOriginalRosterEdgeCharactersAfter (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :=
  mbqcOriginalRosterFocusCharacters plans (k := k+1) (ref := k) (offset := offset plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property)

theorem mbqcOriginalRosterEdgeCharactersBefore_value {plans : List MBQCCopyPlan} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (f : MBQCOriginalRosterCharacters plans k) (key : MBQCOriginalRosterKeys plans k) :
    let g := mbqcOriginalRosterEdgeCharactersBefore plans hk f
    let p := mbqcOriginalRosterEdgeKeysBefore plans hk key
    mbqcOriginalRosterCharactersValue f key = mbqcOriginalLiveCharacters g.1 p.1 *
      ∏ j, mbqcOriginalLiveCharacters (g.2 j) (p.2 j) :=
  mbqcOriginalRosterFocusCharacters_value (plans := plans) (k := k) (ref := k) (offset := offset plans k)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) f key

theorem mbqcOriginalRosterEdgeCharactersAfter_value {plans : List MBQCCopyPlan} {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (f : MBQCOriginalRosterCharacters plans (k+1)) (key : MBQCOriginalRosterKeys plans (k+1)) :
    let g := mbqcOriginalRosterEdgeCharactersAfter plans hk f
    let p := mbqcOriginalRosterEdgeKeysAfter plans hk key
    mbqcOriginalRosterCharactersValue f key = mbqcOriginalLiveCharacters g.1 p.1 *
      ∏ j, mbqcOriginalLiveCharacters (g.2 j) (p.2 j) :=
  mbqcOriginalRosterFocusCharacters_value (plans := plans) (k := k+1) (ref := k) (offset := offset plans k+1)
    (mbqcOriginalEdgeCopy plans hk) (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) f key

end

end QSampVerif
