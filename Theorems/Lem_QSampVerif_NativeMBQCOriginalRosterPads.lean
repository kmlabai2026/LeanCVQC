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

private theorem focusedPad_progress {J S : Type*} [Fintype J]
    (V : ℕ → Type) [∀ t, Fintype (V t)] (R : J → ℕ → Type) [∀ j t, Fintype (R j t)]
    {a b : ℕ} {p q : J → ℕ} (ha : a = b) (hp : ∀ j, p j = q j)
    (key : V a → Key) (rest : ∀ j, R j (p j) → Key) (aux : Matrix S S ℂ) :
    let E := (Equiv.cast (congrArg (fun t => V t → Bool) ha)).prodCongr
      ((Equiv.piCongrRight (fun j => Equiv.cast (congrArg (fun t => R j t → Bool) (hp j)))).prodCongr (Equiv.refl S))
    let nextKey := fun i => key ((Equiv.cast (congrArg V ha)).symm i)
    let nextRest := fun j i => rest j ((Equiv.cast (congrArg (R j) (hp j))).symm i)
    mbqcOriginalPadBank key (rosterPad (fun j => R j (p j)) rest aux) =
      (mbqcOriginalPadBank nextKey (rosterPad (fun j => R j (q j)) nextRest aux)).submatrix E E := by
  subst b
  have h := funext hp
  subst q
  rfl

private abbrev CopyVertex (plans : List MBQCCopyPlan) (i : Fin plans.length) (s : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take s)

/-- Focus any actual active-copy chart while identifying idle physical
vertices with their already fixed reference clock. -/
noncomputable def mbqcOriginalRosterFocusAtProgress (plans : List MBQCCopyPlan) (S : Type*)
    {k ref offset : ℕ} (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val) :
    MBQCOriginalRosterBasis plans S k ≃
      MBQCOriginalCopyBasis plans[i].shape.rows plans[i].shape.columns (MBQCOriginalRosterRest plans S ref i) offset :=
  (mbqcOriginalRosterFocus plans S k i).trans
    ((Equiv.cast (congrArg (fun t => CopyVertex plans i t → Bool) h)).prodCongr
      ((Equiv.piCongrRight (fun j => Equiv.cast (congrArg (fun t => CopyVertex plans j.val t → Bool) (hRest j)))).prodCongr
        (Equiv.refl S)))

/-- The same physical active-copy focus transports its verifier key
coordinates and the unchanged idle roster keys. -/
noncomputable def mbqcOriginalRosterFocusKeys (plans : List MBQCCopyPlan) {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val) :
    MBQCOriginalRosterKeys plans k ≃ (CopyVertex plans i offset → Key) ×
      (∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterVertex plans ref j.val → Key) :=
  (Equiv.piSplitAt i _).trans
    ((Equiv.arrowCongr (Equiv.cast (congrArg (CopyVertex plans i) h)) (Equiv.refl Key)).prodCongr
      (Equiv.piCongrRight (fun j => Equiv.arrowCongr
        (Equiv.cast (congrArg (CopyVertex plans j.val) (hRest j))) (Equiv.refl Key))))

/-- The physical pads transported through the active-copy chart are
exactly its active pads tensor the original idle-copy and reference pads. -/
theorem mbqcOriginalRosterPadBank_focus_progress {plans : List MBQCCopyPlan} {S : Type*} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := mbqcOriginalRosterFocusAtProgress plans S i h hRest
    let focused := mbqcOriginalRosterFocusKeys plans i h hRest key
    mbqcOriginalRosterPadBank key aux =
      (mbqcOriginalPadBank focused.1 (mbqcOriginalRosterRestPad i focused.2 aux)).submatrix E E := by
  intro E focused
  rw [mbqcOriginalRosterPadBank_focus i key aux]
  have hp := focusedPad_progress (CopyVertex plans i) (fun j : {j : Fin plans.length // j ≠ i} => CopyVertex plans j.val)
    h hRest (key i) (fun j => key j.val) aux
  change mbqcOriginalPadBank (key i) (mbqcOriginalRosterRestPad i (fun j => key j.val) aux) = _ at hp
  rw [hp,Matrix.submatrix_submatrix]
  rfl

private theorem rosterPad_reindex_sigma {J S : Type*} [Fintype J] (V W : J → Type*)
    [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
    (row : ∀ j, V j ≃ W j) (key : ∀ j, V j → Key) (aux : Matrix S S ℂ) :
    let E := (((Equiv.piCongrRight (fun j => Equiv.arrowCongr (row j) (Equiv.refl Bool))).trans
      (Equiv.piCurry (fun j (_ : W j) => Bool)).symm).prodCongr (Equiv.refl S))
    let p := fun w : Σ j, W j => key w.1 ((row w.1).symm w.2)
    rosterPad V key aux = (mbqcOriginalPadBank p aux).submatrix E E := by
  intro E p
  ext ⟨x,s⟩ ⟨y,t⟩
  let term (j : J) (z : V j) := padXT (key j z).1 (key j z).2 (x j z) (y j z)
  change ((∏ j, ∏ z : V j, term j z) * aux s t) = (∏ w : Σ j, W j, term w.1 ((row w.1).symm w.2)) * aux s t
  rw [Fintype.prod_sigma]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  exact ((row j).symm.prod_comp (term j)).symm

/-- Reindex each original graph copy by its own row equivalence, then
read all rows of the same joint pad bank on their disjoint union. -/
theorem mbqcOriginalRosterPadBank_reindex {plans : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (W : Fin plans.length → Type*) [∀ j, Fintype (W j)]
    (row : ∀ j, MBQCOriginalRosterVertex plans k j ≃ W j) (key : MBQCOriginalRosterKeys plans k) (aux : Matrix S S ℂ) :
    let E := (((Equiv.piCongrRight (fun j => Equiv.arrowCongr (row j) (Equiv.refl Bool))).trans
      (Equiv.piCurry (fun j (_ : W j) => Bool)).symm).prodCongr (Equiv.refl S))
    let p := fun w : Σ j, W j => key w.1 ((row w.1).symm w.2)
    mbqcOriginalRosterPadBank key aux = (mbqcOriginalPadBank p aux).submatrix E E :=
  rosterPad_reindex_sigma (MBQCOriginalRosterVertex plans k) W row key aux

end QSampVerif
