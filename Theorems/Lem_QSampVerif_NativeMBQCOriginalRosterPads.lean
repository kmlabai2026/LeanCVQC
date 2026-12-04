import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPadBank

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

/-- The original copy's actual live graph vertices at a global cut. -/
abbrev MBQCOriginalRosterVertex (plans : List MBQCCopyPlan) (k : ℕ) (j : Fin plans.length) :=
  MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
    ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (mbqcOriginalCopyProgress plans k j))

/-- All the retained native copy keys, on exactly the original joint
live chart that still includes earlier and later copies. -/
abbrev MBQCOriginalRosterKeys (plans : List MBQCCopyPlan) (k : ℕ) :=
  ∀ j : Fin plans.length, MBQCOriginalRosterVertex plans k j → Key

private noncomputable def rosterPad {J S : Type*} [Fintype J] (V : J → Type*) [∀ j, Fintype (V j)]
    (key : ∀ j, V j → Key) (aux : Matrix S S ℂ) :
    Matrix ((∀ j, V j → Bool) × S) ((∀ j, V j → Bool) × S) ℂ :=
  Matrix.of fun u v => (∏ j, ∏ z : V j, padXT (key j z).1 (key j z).2 (u.1 j z) (v.1 j z)) * aux u.2 v.2

/-- The real encrypted graph pad matrix on the whole original roster. -/
noncomputable def mbqcOriginalRosterPadBank {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ :=
  rosterPad (MBQCOriginalRosterVertex plans k) key aux

/-- The original physical pad on the unaddressed copies and reference. -/
noncomputable def mbqcOriginalRosterRestPad {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (i : Fin plans.length) (key : ∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterVertex plans k j.val → Key)
    (aux : Matrix S S ℂ) : Matrix (MBQCOriginalRosterRest plans S k i) (MBQCOriginalRosterRest plans S k i) ℂ :=
  rosterPad (fun j : {j : Fin plans.length // j ≠ i} => MBQCOriginalRosterVertex plans k j.val) key aux

/-- Focusing the addressed original copy preserves all other pad
coordinates and composes with an arbitrary auxiliary pad matrix. -/
theorem mbqcOriginalRosterPadBank_focus {plans : List MBQCCopyPlan} {k : ℕ} {S : Type*}
    (i : Fin plans.length) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := mbqcOriginalRosterFocus plans S k i
    mbqcOriginalRosterPadBank key aux =
      (mbqcOriginalPadBank (key i) (mbqcOriginalRosterRestPad i (fun j => key j.val) aux)).submatrix E E := by
  intro E
  ext ⟨x,s⟩ ⟨y,t⟩
  change (∏ j, ∏ z : MBQCOriginalRosterVertex plans k j, padXT (key j z).1 (key j z).2 (x j z) (y j z)) * aux s t =
    (∏ z : MBQCOriginalRosterVertex plans k i, padXT (key i z).1 (key i z).2 (x i z) (y i z)) *
      ((∏ j : {j : Fin plans.length // j ≠ i}, ∏ z : MBQCOriginalRosterVertex plans k j.val,
        padXT (key j.val z).1 (key j.val z).2 (x j.val z) (y j.val z)) * aux s t)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,mul_assoc]

end QSampVerif
