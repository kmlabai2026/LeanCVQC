import Theorems.Lem_QSampVerif_NativeDistillationReportAssembly

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary

private abbrev Block (v : ℕ) := 3*7^v

/-- A logical block has one public direction for every physical coordinate. -/
def distillationBlockPattern {blocks v : ℕ} (orientation : Fin blocks → Bool) :
    Fin (blocks*Block v) → Bool :=
  fun i => orientation ((finProdFinEquiv : Fin blocks × Fin (Block v) ≃ _).symm i).1

def distillationBlockBasis {blocks : ℕ} (orientation : Fin blocks → Bool) (child : Fin 3)
    (block : Fin blocks) : MeasurementBasis :=
  if (if child = 1 then !orientation block else orientation block) then .x else .z

/-- Physical measurement order induces precisely the requested basis on
every coordinate of this block. -/
theorem distillationBlock_measuredPattern {blocks v : ℕ} (orientation : Fin blocks → Bool) (child : Fin 3)
    (block : Fin blocks) (r : Fin (Block v)) :
    measuredPattern (distillationBlockPattern orientation)
      (finProdFinEquiv (child,finProdFinEquiv (block,r))) =
        (if child = 1 then !orientation block else orientation block) := by
  simp only [measuredPattern,distillationBlockPattern,Equiv.symm_apply_apply]

/-- The exact physical (still encrypted) result and updated masks of a
consumed block, with the trap-code coordinates inherited from its wire
order in the original native report. -/
def nativeDistillationBlockReport {blocks v : ℕ} (orientation : Fin blocks → Bool)
    (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
    (child : Fin 3) (block : Fin blocks) : DistillationReportInput v where
  basis := distillationBlockBasis orientation child block
  pad := ⟨fun q => x child.succ (finProdFinEquiv (block,finProdFinEquiv q)),
    fun q => z child.succ (finProdFinEquiv (block,finProdFinEquiv q))⟩
  raw := fun q => (raw (finProdFinEquiv (child,finProdFinEquiv (block,finProdFinEquiv q)))).toNat

/-- Output columns of the verifier's Clifford pad update in physical
coordinate order. -/
def distillationUpdatedColumns {n : ℕ} (x z : Fin 4 → Fin n → ZMod 2) : List Str :=
  List.ofFn fun j => wordStr (fun i => x i j) ++ wordStr (fun i => z i j)

private theorem list_ofFn_window {α : Type} {n count : ℕ} (f : Fin n → α) (start : ℕ)
    (hFit : start+count ≤ n) :
    ((List.ofFn f).drop start).take count = List.ofFn fun j : Fin count =>
      f ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le hFit⟩ := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,List.length_drop]
    exact Nat.min_eq_left (by omega)
  · intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]

private theorem blockStart_fits {blocks v : ℕ} (block : Fin blocks) :
    block.val*Block v+Block v ≤ blocks*Block v := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ block.isLt

private theorem reportStart_fits {blocks v : ℕ} (child : Fin 3) (block : Fin blocks) :
    (child.val*(blocks*Block v)+block.val*Block v)+Block v ≤ 3*(blocks*Block v) := by
  have h1 := blockStart_fits (v := v) block
  have h2 := Nat.mul_le_mul_right (blocks*Block v) child.isLt
  rw [Nat.succ_mul] at h2
  omega

private theorem blockAddress_val {blocks v : ℕ} (block : Fin blocks) (r : Fin (Block v)) :
    (finProdFinEquiv (block,r)).val = block.val*Block v+r.val := by
  change r.val+Block v*block.val = _
  ac_rfl

private theorem rawAddress_val {blocks v : ℕ} (child : Fin 3) (block : Fin blocks) (r : Fin (Block v)) :
    (finProdFinEquiv (child,finProdFinEquiv (block,r))).val =
      child.val*(blocks*Block v)+block.val*Block v+r.val := by
  change (finProdFinEquiv (block,r)).val+(blocks*Block v)*child.val = _
  rw [blockAddress_val]
  ac_rfl

private theorem wordStr_physicalRaw {blocks v : ℕ} (orientation : Fin blocks → Bool)
    (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
    (child : Fin 3) (block : Fin blocks) :
    wordStr (flatTrapReport (nativeDistillationBlockReport orientation raw x z child block).raw) =
      ((List.ofFn raw).drop (child.val*(blocks*Block v)+block.val*Block v)).take (Block v) := by
  rw [list_ofFn_window raw _ (reportStart_fits child block)]
  apply congrArg List.ofFn
  funext r
  have hBit (b : Bool) : decide ((b.toNat : ZMod 2) = 1) = b := by decide +revert
  change decide ((raw (finProdFinEquiv (child,finProdFinEquiv (block,
    finProdFinEquiv ((finProdFinEquiv : Positions v ≃ Fin (Block v)).symm r))))).toNat = (1 : ZMod 2)) = _
  rw [Equiv.apply_symm_apply,hBit]
  apply congrArg raw
  exact Fin.ext (rawAddress_val child block r)

private theorem wordStr_physicalMask {blocks v : ℕ}
    (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2) (child : Fin 3) (block : Fin blocks) (axis : Bool) :
    let part := (if axis then z else x) child.succ
    let columns := distillationUpdatedColumns x z
    wordStr (fun r : Fin (Block v) => part (finProdFinEquiv (block,r))) =
      (((columns.drop (block.val*Block v)).take (Block v)).map fun c => c.getD ((if axis then 5 else 1)+child.val) false) := by
  intro part columns
  rw [show columns = List.ofFn (fun i : Fin (blocks*Block v) =>
    wordStr (fun j : Fin 4 => x j i) ++ wordStr (fun j : Fin 4 => z j i)) from rfl,
    list_ofFn_window _ _ (blockStart_fits block),List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  let i := finProdFinEquiv (block,r)
  have hi : (⟨block.val*Block v+r.val,
    (Nat.add_lt_add_left r.isLt _).trans_le (blockStart_fits block)⟩ : Fin (blocks*Block v)) = i :=
    Fin.ext (blockAddress_val block r).symm
  change decide (part i = 1) =
    (wordStr (fun j : Fin 4 => x j ⟨block.val*Block v+r.val,_⟩) ++
      wordStr (fun j : Fin 4 => z j ⟨block.val*Block v+r.val,_⟩)).getD
        ((if axis then 5 else 1)+child.val) false
  rw [hi]
  cases axis <;> fin_cases child <;> rfl

/-- For the literal physical report and the literal updated pad columns,
the verifier assembles exactly the native strict trap request at the
correct basis and private permutation. -/
theorem nativeDistillationBlockReportRequest_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {blocks v : ℕ} (π : Equiv.Perm (Positions v)) (orientation : Fin blocks → Bool)
      (raw : Qubits (3*(blocks*Block v))) (x z : Fin 4 → Fin (blocks*Block v) → ZMod 2)
      (child : Fin 3) (block : Fin blocks),
      let r := nativeDistillationBlockReport orientation raw x z child block
      let basis := match r.basis with | .z => 0 | .x => 1
      f (tup [unary (7^v),unary (child.val*(blocks*Block v)+block.val*Block v),
        unary (block.val*Block v),unary child.val,unary basis,wireList (List.ofFn (flatTrapPermutation π)),
        List.ofFn raw,tup (distillationUpdatedColumns x z)]) =
        nativeTrapReadoutRequest v r.basis π r.pad r.raw := by
  obtain ⟨f,hf,h⟩ := nativeDistillationReportRequest_polytime
  refine ⟨f,hf,?_⟩
  intro blocks v π orientation raw x z child block r basis
  have hR : child.val*(blocks*Block v)+block.val*Block v+Block v ≤ (List.ofFn raw).length := by
    rw [List.length_ofFn]
    exact reportStart_fits child block
  have hK : block.val*Block v+Block v ≤ (distillationUpdatedColumns x z).length := by
    rw [show (distillationUpdatedColumns x z).length = blocks*Block v from List.length_ofFn]
    exact blockStart_fits block
  have hL : ∀ col ∈ distillationUpdatedColumns x z, col.length = 8 := by
    intro col hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    simp [wordStr]
  have hX := wordStr_physicalMask x z child block false
  have hZ := wordStr_physicalMask x z child block true
  dsimp only at hX hZ
  simp only [Bool.false_eq_true,if_false,if_true] at hX hZ
  rw [h v _ _ child basis _ _ _ hR hK hL,← wordStr_physicalRaw orientation raw x z child block,← hX,← hZ]
  have hx : flatTrapReport r.pad.x = fun q : Fin (Block v) => x child.succ (finProdFinEquiv (block,q)) := by
    funext q
    exact congrArg (fun a => x child.succ (finProdFinEquiv (block,a))) (Equiv.apply_symm_apply _ _)
  have hz : flatTrapReport r.pad.z = fun q : Fin (Block v) => z child.succ (finProdFinEquiv (block,q)) := by
    funext q
    exact congrArg (fun a => z child.succ (finProdFinEquiv (block,a))) (Equiv.apply_symm_apply _ _)
  unfold nativeTrapReadoutRequest
  rw [hx,hz]
  change tup [unary (7^v),unary (match r.basis with | .z => 0 | .x => 1),_,_,_] = _
  cases r.basis <;> rfl

end QSampVerif.Distillation
