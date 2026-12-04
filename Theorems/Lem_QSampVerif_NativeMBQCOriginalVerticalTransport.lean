import Theorems.Lem_QSampVerif_NativeMBQCOriginalPadBank

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Key := MBQCPadWord.Key
private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

private theorem originalVerticalPair_ne {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalVerticalEndpoints h 1 ≠ mbqcOriginalVerticalEndpoints h 0 := by
  intro hEq
  have he := congrArg (fun i : At rows cols k => i.val.1.val) hEq
  change r+1 = r+0 at he
  omega

/-- The original logical CZ updates only the two original live graph
pad addresses. No private coordinate of the carried register is read. -/
noncomputable def mbqcOriginalVerticalUpdatedKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : At rows cols k → Key) :
    At rows cols k → Key :=
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom := mbqcOriginalVerticalEndpoints h 1
  let K := mbqcCZKeys (key top) (key bottom)
  Function.update (Function.update key top K.1) bottom K.2

private theorem originalPadBank_verticalUpdated {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : At rows cols k → Key) (M : Matrix S S ℂ) :
    let e := mbqcOriginalVerticalChart h S
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let K := mbqcCZKeys (key top) (key bottom)
    let rest : Matrix (MBQCOriginalVerticalRest h S) (MBQCOriginalVerticalRest h S) ℂ :=
      mbqcOriginalPadBank (fun j => key j.val.val) M
    mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) M =
      ((padXT K.1.1 K.1.2 ⊗ₖ padXT K.2.1 K.2.2) ⊗ₖ rest).submatrix e e := by
  intro e top bottom K rest
  let q := mbqcOriginalVerticalUpdatedKeys h key
  have hNe : bottom ≠ top := originalVerticalPair_ne h
  have hTop : q top = K.1 := by
    simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_of_ne hNe.symm,Function.update_self,top,bottom,K]
  have hBottom : q bottom = K.2 := by
    simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_self,bottom,K,top]
  rw [mbqcOriginalPadBank_vertical h q M]
  change (((padXT (q top).1 (q top).2 ⊗ₖ padXT (q bottom).1 (q bottom).2) ⊗ₖ
    mbqcOriginalPadBank (fun j => q j.val.val) M)).submatrix e e = _
  rw [hTop,hBottom]
  congr 3
  funext j
  have hTop' : j.val.val ≠ top := j.val.property
  have hBottom' : j.val.val ≠ bottom := fun e => j.property (Subtype.ext e)
  simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_of_ne hTop',Function.update_of_ne hBottom',top,bottom]

/-- Reindex the carried operator and its coordinate-local pad together. -/
theorem mbqcPad_mul_reindex {D E O : Type*} [Fintype D] [Fintype E] (e : D ≃ E)
    (G : Matrix O D ℂ) (A : Matrix E E ℂ) :
    (G * A.submatrix e e).submatrix id e.symm = G.submatrix id e.symm * A := by
  rw [← Matrix.submatrix_mul_equiv G (A.submatrix e e) id e.symm e.symm]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

/-- Cross terms commute with relabeling the entire original live basis. -/
theorem mbqcCross_reindex {D E O : Type*} [Fintype D] [Fintype E] (e : D ≃ E)
    (G H : Matrix O D ℂ) (ρ : Matrix D D ℂ) :
    (G.submatrix id e.symm) * (ρ.submatrix e.symm e.symm) * (H.submatrix id e.symm)ᴴ =
      G * ρ * Hᴴ := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

/-- In the actual original live chart, the physical vertical response
keeps its full outer operator while its prescribed CZ is moved to the
plaintext and both endpoint pads are updated. This holds for arbitrary
distinct cross-side attacks and arbitrary carried entanglement. -/
theorem nativeMBQCOriginalVertical_replay_cross {rows cols k r c : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (key : At rows cols k → Key) (rest : Matrix S S ℂ)
    (G H : Matrix O (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ρ : Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
    let A := mbqcOriginalVerticalPlacedUndo h S
    let old := mbqcOriginalPadBank key rest
    let new := mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) rest
    (G * old) * ρ * (H * old)ᴴ = (G * A * new * A) * ρ * (H * A * new * A)ᴴ := by
  intro A old new
  let E := mbqcOriginalVerticalChart h S
  let R := MBQCOriginalVerticalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let oldRef : Matrix R R ℂ := mbqcOriginalPadBank (fun j => key j.val.val) rest
  let top := key (mbqcOriginalVerticalEndpoints h 0)
  let bottom := key (mbqcOriginalVerticalEndpoints h 1)
  let updated := mbqcCZKeys top bottom
  let U := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
  let O := (padXT top.1 top.2 ⊗ₖ padXT bottom.1 bottom.2) ⊗ₖ oldRef
  let N := (padXT updated.1.1 updated.1.2 ⊗ₖ padXT updated.2.1 updated.2.2) ⊗ₖ oldRef
  have hOld : old = O.submatrix E E := mbqcOriginalPadBank_vertical h key rest
  have hNew : new = N.submatrix E E := originalPadBank_verticalUpdated h key rest
  have hU : A = U.submatrix E E := by
    ext i j
    by_cases hEq : (E i).2 = (E j).2 <;>
      simp only [A,mbqcOriginalVerticalPlacedUndo,U,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
        Matrix.one_apply,show mbqcOriginalVerticalChart h S = E from rfl,hEq,if_true,if_false]
  rw [hOld,hNew,hU,← mbqcCross_reindex E (G * O.submatrix E E),
    ← mbqcCross_reindex E (G * U.submatrix E E * N.submatrix E E * U.submatrix E E)]
  simp only [mbqcPad_mul_reindex]
  exact nativeMBQCCZ_replay_cross (G.submatrix id E.symm) (H.submatrix id E.symm)
    (ρ.submatrix E.symm E.symm) top bottom oldRef

end QSampVerif
