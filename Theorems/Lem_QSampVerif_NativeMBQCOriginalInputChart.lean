import Theorems.Lem_QSampVerif_ProtocolOriginalPreparationTerminalChart
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterControllerKeys

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical Matrix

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

private theorem initialVertex_address {rows cols : ℕ} {done : List BrickworkEdge} (h : done = [])
    (v : Fin rows × Fin cols) :
    let E : MBQCOriginalLiveVertex rows cols done ≃ Fin rows × Fin cols := by
      rw [h]
      exact Equiv.subtypeUnivEquiv (fun _ => List.not_mem_nil)
    (E.symm v).val = v := by
  subst done
  rfl

private theorem originalCopyInitialVertex_address (plans : List MBQCCopyPlan) (i : Fin plans.length)
    (v : Fin plans[i].shape.rows × Fin plans[i].shape.columns) :
    ((originalCopyInitialVertex plans i).symm v).val = v := by
  have h : mbqcOriginalCopyProgress plans 0 i = 0 := by simp [mbqcOriginalCopyProgress]
  have hList : (brickworkEdges plans[i].shape.rows plans[i].shape.columns).take (mbqcOriginalCopyProgress plans 0 i) = [] := by
    rw [h,List.take_zero]
  exact initialVertex_address hList v

/-- At the first graph cut, each live physical vertex has its original
contiguous source address. -/
noncomputable def mbqcOriginalRosterVertexOrder (plans : List MBQCCopyPlan) :
    (Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i) ≃ Fin (mbqcPlanVertices plans) :=
  (Equiv.sigmaCongrRight (originalCopyInitialVertex plans)).trans (mbqcOriginalInputAddress plans)

theorem mbqcOriginalRosterVertexOrder_slot {K : ℕ} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (i : Fin plans.length) (v : MBQCOriginalRosterVertex plans 0 i) :
    (mbqcOriginalRosterVertexOrder plans ⟨i,v⟩).castLE hFit =
      mbqcCopySourceSlot plans hFit i v.val.1 v.val.2 := by
  let F := originalCopyInitialVertex plans i
  have hLoc : F v = v.val := by
    calc
      F v = (F.symm (F v)).val := (originalCopyInitialVertex_address plans i (F v)).symm
      _ = v.val := congrArg Subtype.val (F.symm_apply_apply v)
  change (mbqcOriginalInputAddress plans ⟨i,F v⟩).castLE hFit = _
  rw [hLoc, mbqcOriginalInputAddress_copy]
  rfl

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

/-- The initial input chart at the original flattened retained position
reads the same live physical vertex. -/
theorem mbqcOriginalRosterInputEquiv_live_vertex (plans : List MBQCCopyPlan) {S : Type*}
    (x : MBQCOriginalRosterBasis plans S 0) (i : Fin plans.length) (v : MBQCOriginalRosterVertex plans 0 i) :
    (mbqcOriginalRosterInputEquiv plans S x).1 (mbqcOriginalRosterVertexOrder plans ⟨i,v⟩) = x.1 i v := by
  let F := originalCopyInitialVertex plans i
  have h := mbqcOriginalRosterInputEquiv_vertex plans x ⟨i,F v⟩
  change (mbqcOriginalRosterInputEquiv plans S x).1 (mbqcOriginalInputAddress plans ⟨i,F v⟩) = x.1 i v
  simpa only [F,Equiv.symm_apply_apply] using h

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

/-- Express the same original retained product directly in the live
vertex chart of each scheduled copy. -/
theorem mbqcOriginalRosterInputEquiv_product_live (plans : List MBQCCopyPlan) {S : Type*}
    (amp : Fin (mbqcPlanVertices plans) → Bool → ℂ) (aux : S → ℂ)
    (x : MBQCOriginalRosterBasis plans S 0) :
    (∏ j : Fin (mbqcPlanVertices plans), amp j ((mbqcOriginalRosterInputEquiv plans S x).1 j)) *
      aux (mbqcOriginalRosterInputEquiv plans S x).2 =
    (∏ j : Fin plans.length, ∏ v : MBQCOriginalRosterVertex plans 0 j,
      amp (mbqcCopySourceSlot plans le_rfl j v.val.1 v.val.2) (x.1 j v)) * aux x.2 := by
  rw [mbqcOriginalRosterInputEquiv_product]
  apply congrArg (fun z => z * aux x.2)
  refine Finset.prod_congr rfl (fun j _ => ?_)
  let f (v : MBQCOriginalRosterVertex plans 0 j) :=
    amp (mbqcCopySourceSlot plans le_rfl j v.val.1 v.val.2) (x.1 j v)
  have h := (originalCopyInitialVertex plans j).symm.prod_comp f
  simpa only [f,originalCopyInitialVertex_address] using h

private theorem initialReplayKey_at_progress {rows cols p : ℕ} (h : p = 0) (B : MBQCCopyReplay)
    (v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take p)) :
    mbqcOriginalCopyReplayKeys rows cols p B v = B.initial v.val.1.val v.val.2.val := by
  subst p
  exact mbqcOriginalCopyReplayKeys_initial rows cols B v

/-- The input graph pad book uses the original source key at exactly
the same physical slot as the retained source amplitude. -/
theorem mbqcOriginalRosterReplayKeys_input (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (v : MBQCOriginalInputVertex plans) :
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    (mbqcOriginalRosterReplayKeys plans 0 B) v.1 ((originalCopyInitialVertex plans v.1).symm v.2) =
      keys.getD (mbqcOriginalInputAddress plans v).val (0,0) := by
  intro B
  let i := v.1
  let j : Fin (HNTest.RSPMBQCSharedReplay.dimensions plans).length :=
    ⟨i.val,by simpa only [HNTest.RSPMBQCSharedReplay.dimensions,List.length_map] using i.isLt⟩
  let u := (originalCopyInitialVertex plans i).symm v.2
  have hProgress : mbqcOriginalCopyProgress plans 0 i = 0 := by simp [mbqcOriginalCopyProgress]
  have hKey := initialReplayKey_at_progress hProgress (B i) u
  change mbqcOriginalCopyReplayKeys plans[i].shape.rows plans[i].shape.columns _ (B i) u = _
  rw [hKey,originalCopyInitialVertex_address]
  let L := (HNTest.RSPMBQCSharedReplay.copy plans 0 j).layout
  change keys.getD (MBQCCopyLayout.vertexIndex L.rows v.2.1.val v.2.2.val L.firstVertex) (0,0) = _
  change keys.getD (MBQCCopyLayout.vertexIndex (HNTest.RSPMBQCSharedReplay.copy plans 0 j).layout.rows v.2.1.val v.2.2.val
    (HNTest.RSPMBQCSharedReplay.copy plans 0 j).layout.firstVertex) (0,0) = _
  rw [HNTest.RSPMBQCSharedReplay.copy_info]
  rfl

/-- The initial original source pad matrix is the actual compiler's
joint MBQC long-key matrix in the physical retained-prefix chart. -/
theorem mbqcOriginalRosterReplayKeys_input_bank (plans : List MBQCCopyPlan) {S : Type*} (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (aux : Matrix S S ℂ) :
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let E := mbqcOriginalRosterInputEquiv plans S
    mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) aux =
      (mbqcOriginalPadBank (fun i : Fin (mbqcPlanVertices plans) => keys.getD i.val (0,0)) aux).submatrix E E := by
  intro B E
  ext u v
  let key := mbqcOriginalRosterReplayKeys plans 0 B
  let sourceKey (i : Fin (mbqcPlanVertices plans)) := keys.getD i.val (0,0)
  let g (i : Fin (mbqcPlanVertices plans)) (b : Bool) := padXT (sourceKey i).1 (sourceKey i).2 b ((E v).1 i)
  have hProd := mbqcOriginalRosterInputEquiv_product plans g (fun t => aux t v.2) u
  change (∏ j, ∏ z : MBQCOriginalRosterVertex plans 0 j, padXT (key j z).1 (key j z).2 (u.1 j z) (v.1 j z)) * aux u.2 v.2 =
    (∏ i, g i ((E u).1 i)) * aux (E u).2 v.2
  rw [hProd]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  let f (z : MBQCOriginalRosterVertex plans 0 j) :=
    padXT (key j z).1 (key j z).2 (u.1 j z) (v.1 j z)
  calc
    _ = ∏ w : Fin plans[j].shape.rows × Fin plans[j].shape.columns, f ((originalCopyInitialVertex plans j).symm w) :=
      ((originalCopyInitialVertex plans j).symm.prod_comp f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro w _
      let z : MBQCOriginalInputVertex plans := ⟨j,w⟩
      have hKey := mbqcOriginalRosterReplayKeys_input plans keys mask V x tr z
      change key j ((originalCopyInitialVertex plans j).symm w) = sourceKey (mbqcOriginalInputAddress plans z) at hKey
      have hV := mbqcOriginalRosterInputEquiv_vertex plans v z
      change (E v).1 (mbqcOriginalInputAddress plans z) = v.1 j ((originalCopyInitialVertex plans j).symm w) at hV
      change f ((originalCopyInitialVertex plans j).symm w) =
        g (mbqcOriginalInputAddress plans z) (u.1 j ((originalCopyInitialVertex plans j).symm w))
      unfold f g
      rw [hKey,hV]

/-- The checked source-vertex chart identifies the original initial
long-key table with the full original contiguous source-slot table. -/
noncomputable def mbqcOriginalRosterInputKeysEquiv (plans : List MBQCCopyPlan) :
    MBQCOriginalRosterKeys plans 0 ≃ (Fin (mbqcPlanVertices plans) → Key) where
  toFun K i :=
    let v := (mbqcOriginalInputAddress plans).symm i
    K v.1 ((originalCopyInitialVertex plans v.1).symm v.2)
  invFun K j v := K (mbqcOriginalInputAddress plans ⟨j,originalCopyInitialVertex plans j v⟩)
  left_inv K := by
    funext j v
    let w : MBQCOriginalInputVertex plans := ⟨j,originalCopyInitialVertex plans j v⟩
    let e := mbqcOriginalInputAddress plans
    change K (e.symm (e w)).1 ((originalCopyInitialVertex plans (e.symm (e w)).1).symm (e.symm (e w)).2) = _
    rw [e.symm_apply_apply]
    exact congrArg (K j) ((originalCopyInitialVertex plans j).symm_apply_apply v)
  right_inv K := by
    funext i
    simp only [Equiv.apply_symm_apply,Sigma.eta]

/-- Compiling the actual ordered long-key list into the initial graph
book uses that exact equivalence, for any original replay trace. -/
theorem mbqcOriginalRosterInputKeysEquiv_replay (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    (mbqcOriginalRosterInputKeysEquiv plans) (mbqcOriginalRosterReplayKeys plans 0 B) =
      fun i : Fin (mbqcPlanVertices plans) => keys.getD i.val (0,0) := by
  intro B
  funext i
  obtain ⟨v,rfl⟩ := (mbqcOriginalInputAddress plans).surjective i
  change (mbqcOriginalRosterReplayKeys plans 0 B)
    ((mbqcOriginalInputAddress plans).symm (mbqcOriginalInputAddress plans v)).1
    ((originalCopyInitialVertex plans ((mbqcOriginalInputAddress plans).symm (mbqcOriginalInputAddress plans v)).1).symm
      ((mbqcOriginalInputAddress plans).symm (mbqcOriginalInputAddress plans v)).2) = _
  rw [Equiv.symm_apply_apply]
  exact mbqcOriginalRosterReplayKeys_input plans keys mask V x tr v

end QSampVerif
