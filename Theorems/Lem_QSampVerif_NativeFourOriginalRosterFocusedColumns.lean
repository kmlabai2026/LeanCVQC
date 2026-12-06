import Theorems.Lem_QSampVerif_NativeFourOriginalRosterKeys

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif.Distillation

open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev Order (d : ℕ) := fourTreeNodeOrder d
private abbrev Cut (d n : ℕ) (pattern : Fin n → Bool) (V : AddSubgroup (Word n)) (s : ℂ) (k : ℕ) :=
  FourOriginalClearFrontier pattern V s ((Order d).take k)

/-! The original Four roster moves only the currently addressed job.
All its other words remain beside the original prover reference. -/

abbrev FourOriginalRosterOtherWords {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*(Order d).length) :=
  ∀ i : {i : Fin jobs // i ≠ fourOriginalRosterJob h},
    FourOriginalTreeWords d (width i.val) (fourOriginalRosterProgress d k i.val)

noncomputable def fourOriginalRosterFocusBefore {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (h : k < jobs*(Order d).length) :
    FourOriginalRosterWords d width k ≃
      FourOriginalTreeWords d (width (fourOriginalRosterJob h)) (k%(Order d).length) × FourOriginalRosterOtherWords width h :=
  let j := fourOriginalRosterJob h
  let split := Equiv.piSplitAt j (fun i => FourOriginalTreeWords d (width i) (fourOriginalRosterProgress d k i))
  split.trans ((Equiv.cast (congrArg (FourOriginalTreeWords d (width j))
    (fourOriginalRosterProgress_current h))).prodCongr (Equiv.refl _))

noncomputable def fourOriginalRosterFocusAfter {jobs d k : ℕ} (width : Fin jobs → ℕ)
    (h : k < jobs*(Order d).length) :
    FourOriginalRosterWords d width (k+1) ≃
      FourOriginalTreeWords d (width (fourOriginalRosterJob h)) (k%(Order d).length+1) × FourOriginalRosterOtherWords width h :=
  let j := fourOriginalRosterJob h
  let split := Equiv.piSplitAt j (fun i => FourOriginalTreeWords d (width i) (fourOriginalRosterProgress d (k+1) i))
  let active := Equiv.cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_next h))
  let rest := Equiv.piCongrRight (fun i : {i : Fin jobs // i ≠ j} => Equiv.cast
    (congrArg (FourOriginalTreeWords d (width i.val)) (fourOriginalRosterProgress_away h i.val i.property)))
  split.trans (active.prodCongr rest)

namespace FourOriginalRosterClear

variable {jobs d k : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
  {V : ∀ j, AddSubgroup (Word (width j))} {s : Fin jobs → ℂ}

noncomputable def active (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length) :
    let j := fourOriginalRosterJob h
    Cut d (width j) (pattern j) (V j) (s j) (k%(Order d).length) :=
  cast (congrArg (Cut d _ _ _ _) (fourOriginalRosterProgress_current h)) (F (fourOriginalRosterJob h))

noncomputable def spectator (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) : FourOriginalRosterOtherWords width h × S → ℂ :=
  fun x => (∏ i : {i : Fin jobs // i ≠ fourOriginalRosterJob h},
    (F i.val).padded (key i.val) (fun _ : Unit => 1) (x.1 i,())) * aux x.2

private theorem padded_cast {n : ℕ} {p : Fin n → Bool} {W : AddSubgroup (Word n)} {c : ℂ}
    {a b : ℕ} (h : a = b) (F : Cut d n p W c a) (key : FourOriginalTreeKeys d n a)
    (x : FourOriginalTreeWords d n a) :
    (cast (congrArg (Cut d n p W c) h) F).padded (cast (congrArg (FourOriginalTreeKeys d n) h) key)
      (fun _ : Unit => 1) (cast (congrArg (FourOriginalTreeWords d n) h) x,()) = F.padded key (fun _ : Unit => 1) (x,()) := by
  subst b
  rfl

/-- Reindex the actual entering vector as the local job's padded
factor with the unchanged other jobs and reference as its spectator. -/
theorem padded_focus_before (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) (x : FourOriginalRosterWords d width k × S) :
    let j := fourOriginalRosterJob h
    let e := fourOriginalRosterFocusBefore width h
    let localKey := cast (congrArg (FourOriginalTreeKeys d (width j)) (fourOriginalRosterProgress_current h)) (key j)
    F.padded key aux x = (F.active h).padded localKey (F.spectator h key aux) ((e x.1).1,((e x.1).2,x.2)) := by
  intro j e localKey
  let z := x.1 j
  let activeWord := cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_current h)) z
  let otherWords : FourOriginalRosterOtherWords width h := fun i => x.1 i.val
  have hShape : e x.1 = (activeWord,otherWords) := rfl
  have hLocal : (F.active h).padded localKey (fun _ : Unit => 1) (activeWord,()) =
      (F j).padded (key j) (fun _ : Unit => 1) (z,()) := padded_cast (fourOriginalRosterProgress_current h) (F j) (key j) z
  rw [hShape]
  unfold padded
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ← hLocal]
  simp only [FourOriginalClearFrontier.padded, spectator, otherWords, mul_one, mul_assoc]
  rfl

theorem advance_active (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (q : Key (3*width (fourOriginalRosterJob h))) (y : Word (3*width (fourOriginalRosterJob h))) :
    let j := fourOriginalRosterJob h
    cast (congrArg (Cut d (width j) (pattern j) (V j) (s j)) (fourOriginalRosterProgress_next h)) (F.advance h q y j) =
      fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(Order d).length) (F.active h) q y := by
  simp only [advance, active, dif_pos rfl, cast_cast, cast_eq]

theorem advance_away (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (q : Key (3*width (fourOriginalRosterJob h))) (y : Word (3*width (fourOriginalRosterJob h)))
    (i : Fin jobs) (hi : i ≠ fourOriginalRosterJob h) :
    F.advance h q y i =
      cast (congrArg (Cut d (width i) (pattern i) (V i) (s i)) (fourOriginalRosterProgress_away h i hi).symm) (F i) := by
  simp only [advance,dif_neg hi]

/-- After the accepted clear refinement, the local job changes and
the other physical words retain precisely the entering spectator. -/
theorem padded_focus_after (F : FourOriginalRosterClear d width pattern V s k) (h : k < jobs*(Order d).length)
    (q : Key (3*width (fourOriginalRosterJob h))) (y : Word (3*width (fourOriginalRosterJob h)))
    (key : FourOriginalRosterKeys d width k) {S : Type*} (aux : S → ℂ) (x : FourOriginalRosterWords d width (k+1) × S) :
    let j := fourOriginalRosterJob h
    let e := fourOriginalRosterFocusAfter width h
    let live := (fourOriginalRosterKeyAtCut width pattern h key).1
    let localKey := cast (congrArg (FourOriginalTreeKeys d (width j)) (fourOriginalRosterProgress_next h)) (live j)
    let Z := fourOriginalClearAdvance (pattern j) (V j) (s j) (k%(Order d).length) (F.active h) q y
    (F.advance h q y).padded live aux x = Z.padded localKey (F.spectator h key aux) ((e x.1).1,((e x.1).2,x.2)) := by
  intro j e live localKey Z
  let activeWord := cast (congrArg (FourOriginalTreeWords d (width j)) (fourOriginalRosterProgress_next h)) (x.1 j)
  let otherWords : FourOriginalRosterOtherWords width h :=
    fun i => cast (congrArg (FourOriginalTreeWords d (width i.val)) (fourOriginalRosterProgress_away h i.val i.property))
      (x.1 i.val)
  have hShape : e x.1 = (activeWord,otherWords) := rfl
  have hLocal := padded_cast (fourOriginalRosterProgress_next h) (F.advance h q y j) (live j) (x.1 j)
  rw [F.advance_active h q y] at hLocal
  change Z.padded localKey (fun _ : Unit => 1) (activeWord,()) =
    (F.advance h q y j).padded (live j) (fun _ : Unit => 1) (x.1 j,()) at hLocal
  have hOther (i : {i : Fin jobs // i ≠ j}) :
      (F.advance h q y i.val).padded (live i.val) (fun _ : Unit => 1) (x.1 i.val,()) =
      (F i.val).padded (key i.val) (fun _ : Unit => 1) (otherWords i,()) := by
    let he := fourOriginalRosterProgress_away h i.val i.property
    let state := Cut d (width i.val) (pattern i.val) (V i.val) (s i.val)
    let book := FourOriginalTreeKeys d (width i.val)
    have hClear : cast (congrArg state he) (F.advance h q y i.val) = F i.val := by
      rw [F.advance_away h q y i.val i.property]
      exact (Equiv.cast (congrArg state he)).apply_symm_apply (F i.val)
    have hKey : cast (congrArg book he) (live i.val) = key i.val := by
      change cast (congrArg book he) ((fourOriginalRosterKeyAtCut width pattern h key).1 i.val) = key i.val
      rw [fourOriginalRosterKeyAtCut_away width pattern h key i.val i.property]
      exact (Equiv.cast (congrArg book he)).apply_symm_apply (key i.val)
    have hP := padded_cast he (F.advance h q y i.val) (live i.val) (x.1 i.val)
    change (cast (congrArg state he) (F.advance h q y i.val)).padded (cast (congrArg book he) (live i.val))
      (fun _ : Unit => 1) (otherWords i,()) = _ at hP
    rw [hClear,hKey] at hP
    exact hP.symm
  rw [hShape]
  unfold padded
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ← hLocal]
  have hProduct : (∏ i : {i : Fin jobs // i ≠ j},
      (F.advance h q y i.val).padded (live i.val) (fun _ : Unit => 1) (x.1 i.val,())) =
      ∏ i : {i : Fin jobs // i ≠ j}, (F i.val).padded (key i.val) (fun _ : Unit => 1) (otherWords i,()) :=
    Finset.prod_congr rfl (fun i _ => hOther i)
  rw [hProduct]
  simp only [FourOriginalClearFrontier.padded, spectator, mul_one, mul_assoc]
  rfl

end FourOriginalRosterClear

end QSampVerif.Distillation
