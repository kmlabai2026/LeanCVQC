import Theorems.Lem_QSampVerif_NativeSourceTagTape

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms
open scoped Matrix Kronecker Classical

/-- The unopened source banks remain indexed by their original retained ordinal. -/
abbrev NativeSourceUnreadBank (K k : ℕ) := {i : Fin K // k ≤ i.val}

private def nativeSourceFirstBank {K : ℕ} (i : Fin K) : NativeSourceUnreadBank K i.val := ⟨i,le_rfl⟩
private def nativeSourceLaterBank {K : ℕ} (i : Fin K) (j : NativeSourceUnreadBank K (i.val+1)) :
    NativeSourceUnreadBank K i.val := ⟨j.val,(Nat.le_succ _).trans j.property⟩

/-- A fixed source chronology opens exactly the fresh bank for this
retained call and preserves all later original positions. -/
def nativeSourceTagTapeSplit (B : Type*) {K : ℕ} (i : Fin K) :
    (B × (NativeSourceUnreadBank K (i.val+1) → B)) ≃ (NativeSourceUnreadBank K i.val → B) := by
  let first := nativeSourceFirstBank i
  let later := nativeSourceLaterBank i
  refine {
    toFun := fun u j => if h : j.val = i then u.1 else u.2 ⟨j.val,by
      have hj := j.property
      have he : j.val.val ≠ i.val := fun h' => h (Fin.ext h')
      omega⟩
    invFun := fun v => (v first,v ∘ later)
    left_inv := ?_
    right_inv := ?_ }
  · intro u
    apply Prod.ext
    · exact dif_pos (show first.val = i from rfl)
    · funext j
      have hj : j.val ≠ i := by
        intro h
        have hj := j.property
        rw [h] at hj
        omega
      change dite (j.val = i) (fun _ => u.1) (fun _ => u.2 j) = u.2 j
      exact dif_neg hj
  · intro v
    funext j
    change (if h : j.val = i then v first else v (later ⟨j.val,_⟩)) = v j
    split
    · next h => exact congrArg v (Subtype.ext h.symm)
    · rfl

/-- Product state of the unopened fresh banks in their original source order. -/
noncomputable def nativeSourceUnreadBankInput {K : ℕ} {B : Type*}
    (α : Fin K → Matrix B B ℂ) (k : ℕ) :
    Matrix (NativeSourceUnreadBank K k → B) (NativeSourceUnreadBank K k → B) ℂ :=
  Matrix.of fun x y => ∏ i, α i.val (x i) (y i)

/-- The exact density split used to feed the next retained source call. -/
theorem nativeSourceUnreadBankInput_split {K : ℕ} {B : Type*} (α : Fin K → Matrix B B ℂ) (i : Fin K) :
    let e := nativeSourceTagTapeSplit B i
    (nativeSourceUnreadBankInput α i.val).submatrix e e = α i ⊗ₖ nativeSourceUnreadBankInput α (i.val+1) := by
  intro e
  ext ⟨u,x⟩ ⟨v,y⟩
  let f (j : NativeSourceUnreadBank K i.val) := α j.val (e (u,x) j) (e (v,y) j)
  change (∏ j, f j) = α i u v * ∏ j : NativeSourceUnreadBank K (i.val+1), α j.val (x j) (y j)
  let first := nativeSourceFirstBank i
  have hOne (j : NativeSourceUnreadBank K i.val) : j.val = i ↔ j = first :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hLeft : (∏ j : {j : NativeSourceUnreadBank K i.val // j.val = i}, f j.val) = α i u v := by
    let : Unique {j : NativeSourceUnreadBank K i.val // j.val = i} :=
      ⟨⟨first,rfl⟩,fun j => Subtype.ext ((hOne j.val).mp j.property)⟩
    rw [Fintype.prod_unique]
    change α i (e (u,x) first) (e (v,y) first) = _
    rw [show e (u,x) first = u from dif_pos (show first.val = i from rfl),
      show e (v,y) first = v from dif_pos (show first.val = i from rfl)]
  let later : NativeSourceUnreadBank K (i.val+1) ≃ {j : NativeSourceUnreadBank K i.val // j.val ≠ i} := {
    toFun := fun j => ⟨nativeSourceLaterBank i j, by
      intro h
      have hj := j.property
      change j.val = i at h
      rw [h] at hj
      omega⟩
    invFun := fun j => ⟨j.val.val,by
      have hj := j.val.property
      have hn := fun he : j.val.val.val = i.val => j.property (Fin.ext he)
      omega⟩
    left_inv := fun j => Subtype.ext rfl
    right_inv := fun j => Subtype.ext (Subtype.ext rfl) }
  have hRight : (∏ j : {j : NativeSourceUnreadBank K i.val // j.val ≠ i}, f j.val) =
      ∏ j : NativeSourceUnreadBank K (i.val+1), α j.val (x j) (y j) := by
    rw [← Equiv.prod_comp later (fun j => f j.val)]
    apply Finset.prod_congr rfl
    intro j _
    have hj : (nativeSourceLaterBank i j).val ≠ i := (later j).property
    simp only [f, later, e, nativeSourceTagTapeSplit, Equiv.coe_fn_mk, dif_neg hj]
    rfl
  exact (Fintype.prod_subtype_mul_prod_subtype (fun j : NativeSourceUnreadBank K i.val => j.val = i) f).symm.trans
    (congrArg₂ (· * ·) hLeft hRight)

theorem nativeSourceUnreadBankInput_done {K : ℕ} {B : Type*}
    (α : Fin K → Matrix B B ℂ) (x y : NativeSourceUnreadBank K K → B) :
    nativeSourceUnreadBankInput α K x y = 1 := by
  let : IsEmpty (NativeSourceUnreadBank K K) := ⟨fun i => (Nat.not_le_of_gt i.val.isLt) i.property⟩
  simp [nativeSourceUnreadBankInput]

/-- With one unopened bank per original retained position, the preloaded
tape and the chronological insertion of each independent bank coincide. -/
theorem nativeSourceScheduledTagTape_chronological {A : ℕ → Type*} {B : Type*}
    [∀ i, Fintype (A i)] [Fintype B] [DecidableEq B]
    (K : ℕ) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (α : Fin K → Matrix B B ℂ) (ρ : Matrix (A 0) (A 0) ℂ)
    (M : ∀ i : Fin K, I i → Matrix (A (i.val+1)) (A i.val × B) ℂ)
    (L : ∀ i : Fin K, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hL : ∀ i x, L i x = krausApply (M i) (x ⊗ₖ α i)) :
    dependentChronologicalApply (fun i =>
      Matrix (A i × (NativeSourceUnreadBank K i → B)) (A i × (NativeSourceUnreadBank K i → B)) ℂ)
      (ρ ⊗ₖ nativeSourceUnreadBankInput α 0) K
      (fun i => nativeSourceTagTapeStage (nativeSourceTagTapeSplit B i) (M i)) =
      dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ K L ⊗ₖ nativeSourceUnreadBankInput α K :=
  nativeSourceTagTape_chronological (A := A) (Q := fun k => NativeSourceUnreadBank K k → B)
    K (fun _ => B) I (nativeSourceTagTapeSplit B) M
    (nativeSourceUnreadBankInput α) α ρ L (nativeSourceUnreadBankInput_split α) hL

end QSampVerif.HNTest.NativeLabel
