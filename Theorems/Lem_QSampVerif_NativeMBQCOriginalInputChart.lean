import Theorems.Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original input vertex indices in copy, physical row and
physical column order, before any graph measurement. -/
abbrev MBQCOriginalInputVertex (plans : List MBQCCopyPlan) :=
  Σ j : Fin plans.length, Fin plans[j].shape.rows × Fin plans[j].shape.columns

private def originalInputAddress (plans : List MBQCCopyPlan) (v : MBQCOriginalInputVertex plans) :
    Fin (mbqcPlanVertices plans) :=
  mbqcCopySourceSlot plans le_rfl v.1 v.2.1 v.2.2

private theorem originalInputAddress_injective (plans : List MBQCCopyPlan) :
    Function.Injective (originalInputAddress plans) := by
  rintro ⟨i,ri,ci⟩ ⟨j,rj,cj⟩ he
  have hi := mbqcSourceCopyOwner_copy plans i ri.val ci.val ri.isLt ci.isLt
  have hj := mbqcSourceCopyOwner_copy plans j rj.val cj.val rj.isLt cj.isLt
  have hOwners := congrArg (fun v : Fin (mbqcPlanVertices plans) => mbqcSourceCopyOwner plans v.val) he
  change mbqcSourceCopyOwner plans (mbqcPlanVertices (plans.take i.val)+ci.val*plans[i].shape.rows+ri.val) =
    mbqcSourceCopyOwner plans (mbqcPlanVertices (plans.take j.val)+cj.val*plans[j].shape.rows+rj.val) at hOwners
  rw [hi,hj] at hOwners
  have hI : i = j := Fin.ext hOwners
  subst j
  let rows := plans[i].shape.rows
  have hVal := congrArg Fin.val he
  change mbqcPlanVertices (plans.take i.val)+ci.val*rows+ri.val =
    mbqcPlanVertices (plans.take i.val)+cj.val*rows+rj.val at hVal
  have hNotLt (a b x y : ℕ) (hx : x < rows) (hOrd : a < b) : a*rows+x < b*rows+y := by
    have hStep := Nat.mul_le_mul_right rows (Nat.succ_le_of_lt hOrd)
    rw [Nat.succ_mul] at hStep
    omega
  have hC : ci.val = cj.val := by
    rcases lt_trichotomy ci.val cj.val with hlt | heq | hgt
    · have h := hNotLt ci.val cj.val ri.val rj.val ri.isLt hlt
      omega
    · exact heq
    · have h := hNotLt cj.val ci.val rj.val ri.val rj.isLt hgt
      omega
  have hR : ri.val = rj.val := by rw [hC] at hVal; omega
  exact congrArg (Sigma.mk i) (Prod.ext (Fin.ext hR) (Fin.ext hC))

private theorem originalInputAddress_surjective (plans : List MBQCCopyPlan) :
    Function.Surjective (originalInputAddress plans) := by
  intro v
  let sizes := (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices
  have hV : v.val < sizes.sum := v.isLt
  obtain ⟨j,hj,hLocal⟩ := mbqcCopyAtRound_within hV
  let i : Fin plans.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
  let s := (mbqcCopyAtRound sizes v.val).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  have hSize : sizes[j] = cols*rows := by
    change sizes[j.val] = cols*rows
    simp only [sizes,List.getElem_map,MBQCDimensions.vertices,MBQCCopyPlan.dimensions]
    rfl
  change s < sizes[j] at hLocal
  rw [hSize] at hLocal
  have hRows : 0 < rows := by
    by_contra! hNo
    rw [Nat.eq_zero_of_le_zero hNo,Nat.mul_zero] at hLocal
    omega
  let row : Fin rows := ⟨s%rows,Nat.mod_lt _ hRows⟩
  let col : Fin cols := ⟨s/rows,(Nat.div_lt_iff_lt_mul hRows).2 hLocal⟩
  refine ⟨⟨i,(row,col)⟩,Fin.ext ?_⟩
  have hOff := mbqcCopyAtRound_offset sizes v.val
  have hStart := mbqcCopyAtRound_prefix_le sizes v.val
  rw [hj] at hOff hStart
  change s = v.val-(sizes.take j.val).sum at hOff
  have hPrefix : mbqcPlanVertices (plans.take i.val) = (sizes.take j.val).sum := by
    simp only [i,sizes,mbqcPlanVertices,List.map_take]
  have hLoc := Nat.mod_add_div s rows
  rw [Nat.mul_comm rows] at hLoc
  change mbqcPlanVertices (plans.take i.val)+s/rows*rows+s%rows = v.val
  rw [hPrefix]
  omega

/-- The graph input basis is the complete contiguous original retained
source prefix; a vertex keeps its original physical source position. -/
noncomputable def mbqcOriginalInputAddress (plans : List MBQCCopyPlan) :
    MBQCOriginalInputVertex plans ≃ Fin (mbqcPlanVertices plans) :=
  Equiv.ofBijective (originalInputAddress plans)
    ⟨originalInputAddress_injective plans,originalInputAddress_surjective plans⟩

theorem mbqcOriginalInputAddress_copy (plans : List MBQCCopyPlan) (j : Fin plans.length)
    (row : Fin plans[j].shape.rows) (col : Fin plans[j].shape.columns) :
    mbqcOriginalInputAddress plans ⟨j,(row,col)⟩ = mbqcCopySourceSlot plans le_rfl j row col := rfl

private noncomputable def originalCopyInitialVertex (plans : List MBQCCopyPlan) (j : Fin plans.length) :
    MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
      ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (mbqcOriginalCopyProgress plans 0 j)) ≃
    Fin plans[j].shape.rows × Fin plans[j].shape.columns := by
  have h : mbqcOriginalCopyProgress plans 0 j = 0 := by simp [mbqcOriginalCopyProgress]
  rw [h,List.take_zero]
  exact Equiv.subtypeUnivEquiv (fun _ => List.not_mem_nil)

/-- Tensor every original graph input with the unchanged quantum
reference on the exact original source-to-MBQC register. -/
noncomputable def mbqcOriginalRosterInputEquiv (plans : List MBQCCopyPlan) (S : Type*) :
    MBQCOriginalRosterBasis plans S 0 ≃ Qubits (mbqcPlanVertices plans) × S :=
  let byCopy := Equiv.piCongrRight (fun j : Fin plans.length =>
    Equiv.arrowCongr (originalCopyInitialVertex plans j) (Equiv.refl Bool))
  let together := (Equiv.piCurry (fun (j : Fin plans.length)
    (_ : Fin plans[j].shape.rows × Fin plans[j].shape.columns) => Bool)).symm
  ((byCopy.trans together).trans (Equiv.arrowCongr (mbqcOriginalInputAddress plans) (Equiv.refl Bool))).prodCongr
    (Equiv.refl S)

/-- At the actual original retained source slot, the input chart returns
that physical original graph vertex's amplitude coordinate. -/
theorem mbqcOriginalRosterInputEquiv_vertex (plans : List MBQCCopyPlan) {S : Type*}
    (x : MBQCOriginalRosterBasis plans S 0) (v : MBQCOriginalInputVertex plans) :
    (mbqcOriginalRosterInputEquiv plans S x).1 (mbqcOriginalInputAddress plans v) =
      x.1 v.1 ((originalCopyInitialVertex plans v.1).symm v.2) := by
  change (fun z : MBQCOriginalInputVertex plans =>
    x.1 z.1 ((originalCopyInitialVertex plans z.1).symm z.2))
      ((mbqcOriginalInputAddress plans).symm (mbqcOriginalInputAddress plans v)) = _
  rw [Equiv.symm_apply_apply]

/-- The product of original retained source amplitudes is the product
over the original copy inputs on precisely the same joint register. -/
theorem mbqcOriginalRosterInputEquiv_product (plans : List MBQCCopyPlan) {S : Type*}
    (amp : Fin (mbqcPlanVertices plans) → Bool → ℂ) (aux : S → ℂ)
    (x : MBQCOriginalRosterBasis plans S 0) :
    (∏ j : Fin (mbqcPlanVertices plans), amp j ((mbqcOriginalRosterInputEquiv plans S x).1 j)) *
      aux (mbqcOriginalRosterInputEquiv plans S x).2 =
    (∏ j : Fin plans.length, ∏ v : Fin plans[j].shape.rows × Fin plans[j].shape.columns,
      amp (mbqcCopySourceSlot plans le_rfl j v.1 v.2) (x.1 j ((originalCopyInitialVertex plans j).symm v))) * aux x.2 := by
  have hProd := (mbqcOriginalInputAddress plans).prod_comp
    (fun j => amp j ((mbqcOriginalRosterInputEquiv plans S x).1 j))
  rw [Fintype.prod_sigma] at hProd
  simp only [mbqcOriginalRosterInputEquiv_vertex] at hProd
  exact congrArg (fun z => z * aux x.2) hProd.symm

end QSampVerif
