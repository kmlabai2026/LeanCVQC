import Theorems.Lem_QSampVerif_NativeMBQCOriginalLiveVertex
import Theorems.Lem_QSampVerif_NativeMBQCInterleavedReplay

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

private theorem originalVerticalOnPrefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    BrickworkEdge.vertical r c ∈ brickworkEdges rows (c+1) := by
  have hm := List.mem_iff_getElem?.mpr ⟨k,h⟩
  obtain ⟨col,hCol,he⟩ := List.mem_flatMap.mp hm
  rw [brickworkColumnEdges,List.mem_append] at he
  rcases he with hv | hh
  · obtain ⟨j,hj,heq⟩ := List.mem_map.mp hv
    injection heq with hr hc
    subst j
    subst col
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨r,hj,rfl⟩
  · split at hh
    · obtain ⟨row,_,eq⟩ := List.mem_map.mp hh
      cases eq
    · cases hh

/-- Both ends of a literal vertical edge are still live because the
original controller sends all vertical commands before measuring that column. -/
theorem mbqcOriginalVertical_live {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (a : ℕ) (ha : a < rows) :
    BrickworkEdge.horizontal a c ∉ (brickworkEdges rows cols).take k := by
  intro hm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by
    rw [List.length_take]
    exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  have hc : c+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨j,hj⟩)).2.2.2
  have hHoriz : j = brickworkHorizontalRound rows a c := by
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1 (brickworkEdges_nodup _ _)).mp
      (hj.trans (brickworkHorizontalRound_getElem? ha hc).symm)
  obtain ⟨later,hSplit⟩ := brickworkEdges_split_horizontal rows cols c hc
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp (originalVerticalOnPrefix h)
  have hp' := (List.getElem?_eq_some_iff.mp hp).1
  have hVert : (brickworkEdges rows cols)[p]? = some (.vertical r c) := by
    rw [hSplit,List.append_assoc,List.getElem?_append_left hp']
    exact hp
  have hK : k = p := (List.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 (brickworkEdges_nodup _ _)).mp
    (h.trans hVert.symm)
  unfold brickworkHorizontalRound at hHoriz
  omega

/-- The literal native positions of the upper and lower vertical endpoints. -/
def mbqcOriginalVerticalEndpoints {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : Fin 2 → At rows cols k := by
  have hGrid := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  intro i
  have hRow : r+i.val < rows := by
    have hDown := hGrid.2.2.1
    change r+1 < rows at hDown
    have hi := i.isLt
    omega
  exact ⟨(⟨r+i.val,hRow⟩,⟨c,hGrid.2.1⟩),mbqcOriginalVertical_live h _ hRow⟩

private theorem verticalEndpoints_ne {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalVerticalEndpoints h 1 ≠ mbqcOriginalVerticalEndpoints h 0 := by
  intro same
  have hRow := congrArg (fun a : At rows cols k => a.val.1.val) same
  change r+1 = r+0 at hRow
  omega

/-- All original live words other than the vertical pair stay in their
exact positions beside the carried reference. -/
abbrev MBQCOriginalVerticalRest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :=
  ({v : {u : At rows cols k // u ≠ mbqcOriginalVerticalEndpoints h 0} //
    v ≠ ⟨mbqcOriginalVerticalEndpoints h 1,verticalEndpoints_ne h⟩} → Bool) × S

/-- The two physical endpoints and the joint spectator chart for the
original vertical round. -/
noncomputable def mbqcOriginalVerticalChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × MBQCOriginalVerticalRest h S :=
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom : {u : At rows cols k // u ≠ top} := ⟨mbqcOriginalVerticalEndpoints h 1,verticalEndpoints_ne h⟩
  let two := (Equiv.funSplitAt top Bool).trans ((Equiv.refl Bool).prodCongr (Equiv.funSplitAt bottom Bool))
  ((two.trans (Equiv.prodAssoc _ _ _).symm).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

/-- The inverse public CZ in the actual original vertical cut. -/
noncomputable def mbqcOriginalVerticalPlacedUndo {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) [DecidableEq S] :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  let e := mbqcOriginalVerticalChart h S
  (controlled pauliZ ⊗ₖ (1 : Matrix (MBQCOriginalVerticalRest h S) (MBQCOriginalVerticalRest h S) ℂ)).submatrix e e

/-- The physical inverse vertical gate has unit Gram on the whole
original joint chart. -/
theorem mbqcOriginalVerticalPlacedUndo_isometry {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) [Fintype S] [DecidableEq S] :
    (mbqcOriginalVerticalPlacedUndo h S)ᴴ * mbqcOriginalVerticalPlacedUndo h S = 1 := by
  let R := MBQCOriginalVerticalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let e := mbqcOriginalVerticalChart h S
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ := controlled pauliZ
  let M : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ := A ⊗ₖ (1 : Matrix R R ℂ)
  have hA : Aᴴ * A = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [A,controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]
  change (M.submatrix e e)ᴴ * M.submatrix e e = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hM : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hA,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hM,Matrix.submatrix_one_equiv]

end QSampVerif
