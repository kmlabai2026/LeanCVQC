import Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalChart

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Key := MBQCPadWord.Key

noncomputable instance (rows cols : ℕ) (done : List BrickworkEdge) :
    Fintype (MBQCOriginalLiveVertex rows cols done) := Fintype.ofFinite _

/-- The original pads at each surviving graph coordinate tensor with
the unrestricted ciphertext operator on the carried spectator basis. -/
noncomputable def mbqcOriginalPadBank {I S : Type*} [Fintype I] (key : I → Key) (M : Matrix S S ℂ) :
    Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ :=
  fun x y => (∏ j, padXT (key j).1 (key j).2 (x.1 j) (y.1 j)) * M x.2 y.2

/-- Split a finite coordinate product at the currently addressed wire. -/
theorem mbqcCoordinateProd_focus {I M : Type*} [Fintype I] [CommMonoid M] (j : I) (f : I → M) :
    (∏ i : I, f i) = f j * ∏ i : {a : I // a ≠ j}, f i.val := by
  calc
    _ = (∏ i ∈ ({j} : Finset I), f i) * ∏ i ∈ ({j} : Finset I)ᶜ, f i :=
      (Finset.prod_mul_prod_compl {j} f).symm
    _ = _ := by
      rw [Finset.prod_singleton,Finset.prod_subtype (p := fun i => i ≠ j) _ (fun i => by simp)]

/-- Focus a single literal native wire, retaining the original pad
coordinates on every other physical graph vertex. -/
theorem mbqcOriginalPadBank_focus {I S : Type*} [Fintype I] (j : I) (key : I → Key) (M : Matrix S S ℂ) :
    let e := ((Equiv.funSplitAt j Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)
    mbqcOriginalPadBank key M =
      (padXT (key j).1 (key j).2 ⊗ₖ mbqcOriginalPadBank (fun i : {a : I // a ≠ j} => key i.val) M).submatrix e e := by
  intro e
  ext ⟨x,s⟩ ⟨y,t⟩
  change (∏ i : I, padXT (key i).1 (key i).2 (x i) (y i)) * M s t =
    padXT (key j).1 (key j).2 (x j) (y j) *
      ((∏ i : {a : I // a ≠ j}, padXT (key i.val).1 (key i.val).2 (x i.val) (y i.val)) * M s t)
  rw [mbqcCoordinateProd_focus j,mul_assoc]

/-- Both active physical pads in the original vertical chart are the
literal original endpoint pads. Every other matrix factor remains in
the same spectator. -/
theorem mbqcOriginalPadBank_vertical {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (key : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Key)
    (M : Matrix S S ℂ) :
    let e := mbqcOriginalVerticalChart h S
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let R := MBQCOriginalVerticalRest h S
    let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun j => key j.val.val) M
    mbqcOriginalPadBank key M =
      ((padXT (key top).1 (key top).2 ⊗ₖ padXT (key bottom).1 (key bottom).2) ⊗ₖ rest).submatrix e e := by
  intro e top bottom R rest
  let I := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
  let J := {v : I // v ≠ top}
  have hJ : bottom ≠ top := by
    intro hj
    have hE := congrArg (fun v : I => v.val.1.val) hj
    change r+1 = r+0 at hE
    omega
  let second : J := ⟨bottom,hJ⟩
  ext ⟨x,s⟩ ⟨y,t⟩
  let a (i : I) := padXT (key i).1 (key i).2 (x i) (y i)
  change (∏ i : I, a i) * M s t =
    (a top * a bottom) * ((∏ j : {i : J // i ≠ second}, a j.val.val) * M s t)
  rw [mbqcCoordinateProd_focus top,mbqcCoordinateProd_focus second]
  change a top * (a bottom * _) * _ = _
  simp only [mul_assoc]
  apply congrArg (fun v : ℂ => a top * (a bottom * (v * M s t)))
  apply Finset.prod_congr
  · ext i
    simp only [Finset.mem_univ]
  · intro i _
    rfl

end QSampVerif
