import Theorems.Lem_QSampVerif_MBQCTrapBrickwork
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace HorizontalSweep

variable {rows cols n : ℕ}

def successor (column : Fin cols) (hNext : column.val + 1 < cols) : Fin cols :=
  ⟨column.val+1,hNext⟩

def ports (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (hNext : column.val+1 < cols)
    (row : Fin rows) : MBQCHorizontalPorts n :=
  L.horizontalPorts row column (successor column hNext) (fun h => by
    have he := congrArg Fin.val h
    change column.val = column.val + 1 at he
    omega)

def message (B : MBQCCopyReplay) (column : Fin cols) (row : Fin rows) : Str :=
  List.ofFn (phaseBits (B.horizontalMessage row.val column.val))

def accepted (B : MBQCCopyReplay) (column : Fin cols) (row : Fin rows) : Bool :=
  (mbqcHorizontalResult (B.choice.mode row.val column.val) (B.horizontalKey row.val column.val)
    (B.initial row.val (column.val+1)) (B.mask row.val column.val) (B.report row.val column.val)).2

def outputKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.enteringKey row.val (column.val+1)) (checkedVertex color (row,successor column hNext))

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (row : Fin rows) : Fin n → Bool → ℂ :=
  let P := ports L column hNext row
  Function.update (Function.update (loadKets P.step.inW (message B column row) ket) P.right
    (outputKet B color column hNext row)) P.left (Pi.single (B.report row.val column.val) (1 : ℂ))

def response (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (ψ : QState n) (row : Fin rows) : QState n :=
  let P := ports L column hNext row
  project P.step.outW (fun _ => B.report row.val column.val)
    (runLayered P.step.circ (loadX P.step.inW (padEnc (message B column row)) ψ))

theorem response_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (c : ℂ) (ψ : QState n) (row : Fin rows) :
    response L B column hNext (c • ψ) row = c • response L B column hNext ψ row := by
  have hLoad : loadX (ports L column hNext row).step.inW (padEnc (message B column row)) (c • ψ) =
      c • loadX (ports L column hNext row).step.inW (padEnc (message B column row)) ψ := rfl
  dsimp only [response]
  rw [hLoad, ← nativeCircuitLinear_apply, map_smul, nativeCircuitLinear_apply]
  funext x
  simp only [project, Pi.smul_apply, smul_eq_mul]
  split <;> simp

private theorem nextKets_outside (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    (row : Fin rows) (q : Fin n) (hLeft : q ≠ (ports L column hNext row).left)
    (hRight : q ≠ (ports L column hNext row).right) (hMessage : q ∉ (ports L column hNext row).step.inW) :
    nextKets L B color column hNext ket row q = ket q := by
  simp only [nextKets, Function.update_of_ne hLeft, Function.update_of_ne hRight]
  exact loadKets_outside _ _ _ hMessage

private theorem nextKets_data_otherRow (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column c : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) :
    nextKets L B color column hNext ket row (L.data (r,c)) = ket (L.data (r,c)) := by
  apply nextKets_outside
  · intro h
    exact hRow (congrArg Prod.fst (L.data.injective h))
  · intro h
    exact hRow (congrArg Prod.fst (L.data.injective h))
  · change L.data (r,c) ∉ List.ofFn _
    rw [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact L.separate _ _ h.symm

private theorem nextKets_work_otherRow (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) (j : Fin 7) :
    nextKets L B color column hNext ket row (L.work ((r,column),j)) = ket (L.work ((r,column),j)) := by
  apply nextKets_outside
  · exact (L.separate _ _).symm
  · exact (L.separate _ _).symm
  · change L.work ((r,column),j) ∉ List.ofFn _
    rw [List.mem_ofFn]
    rintro ⟨i,h⟩
    exact hRow ((congrArg (fun p => p.1.1) (L.work.injective h)).symm)

def ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (row : Fin rows) : Prop :=
  ket (L.data (row,column)) = encryptedVertex (B.horizontalKey row.val column.val) (checkedVertex color (row,column)) ∧
  ket (L.data (row,successor column hNext)) =
    encryptedVertex (B.initial row.val (column.val+1)) (checkedVertex color (row,successor column hNext)) ∧
  ∀ j : Fin 7, ket (L.work ((row,column),j)) = Pi.single false (1 : ℂ)

private theorem ready_nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) (hReady : ready L B color column hNext ket r) :
    ready L B color column hNext (nextKets L B color column hNext ket row) r := by
  obtain ⟨hLeft,hRight,hWorkspace⟩ := hReady
  exact ⟨(nextKets_data_otherRow L B color column column hNext ket hRow).trans hLeft,
    (nextKets_data_otherRow L B color column (successor column hNext) hNext ket hRow).trans hRight,
    fun j => (nextKets_work_otherRow L B color column hNext ket hRow j).trans (hWorkspace j)⟩

private theorem nextKets_output (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    (row : Fin rows) : nextKets L B color column hNext ket row (L.data (row,successor column hNext)) =
      outputKet B color column hNext row := by
  let P := ports L column hNext row
  change Function.update (Function.update _ P.right _) P.left _ P.right = _
  rw [Function.update_of_ne P.leftRight.symm, Function.update_self]

/-- Exact fixed-report trajectory for a native horizontal trap sweep.
Each row uses its literal verifier command. Every rejected checked
report sets the common branch factor to zero. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (hChoice : B.choice = .trap color) (column : Fin cols) (hNext : column.val+1 < cols)
    (rs : List (Fin rows)) (hRows : rs.Nodup) (ket : Fin n → Bool → ℂ)
    (hReady : ∀ row ∈ rs, ready L B color column hNext ket row) :
    let final := rs.foldl (nextKets L B color column hNext) ket
    ∃ c : ℂ, (∀ row ∈ rs, accepted B column row = false → c = 0) ∧
      rs.foldl (response L B column hNext) (wireProduct ket) = c • wireProduct final ∧
      (∀ row ∈ rs, final (L.data (row,successor column hNext)) = outputKet B color column hNext row) ∧
      ∀ q : Fin n, (∀ row ∈ rs, q ≠ (ports L column hNext row).left ∧
        q ≠ (ports L column hNext row).right ∧ q ∉ (ports L column hNext row).step.inW) → final q = ket q := by
  induction rs generalizing ket with
  | nil => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | cons row rs ih =>
    let next := nextKets L B color column hNext ket row
    have hRow : ∀ j ∈ rs, j ≠ row := fun j hj he => (List.nodup_cons.mp hRows).1 (he ▸ hj)
    obtain ⟨hLeft,hRight,hWork⟩ := hReady row List.mem_cons_self
    obtain ⟨c,hC,hState⟩ := brickworkHorizontalProduct L B color hChoice row.isLt hNext ket hLeft hRight hWork
    have hState' : response L B column hNext (wireProduct ket) row = c • wireProduct next := hState
    have hC' : accepted B column row = false → c = 0 := hC
    obtain ⟨d,hD,hTail,hOut,hOutside⟩ := ih (List.nodup_cons.mp hRows).2 next
      fun j hj => ready_nextKets L B color column hNext ket (hRow j hj) (hReady j (List.mem_cons_of_mem _ hj))
    refine ⟨c*d,?_,?_,?_,?_⟩
    · intro j hj hReject
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hC' hReject, zero_mul]
      · rw [hD j hj hReject, mul_zero]
    · simp only [List.foldl_cons, hState']
      have hScale (rs : List (Fin rows)) (φ : QState n) :
          rs.foldl (response L B column hNext) (c • φ) = c • rs.foldl (response L B column hNext) φ := by
        induction rs generalizing φ with
        | nil => rfl
        | cons j rs hs => simp only [List.foldl_cons, response_smul, hs]
      rw [hScale, hTail, smul_smul]
    · intro j hj
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hOutside]
        · exact nextKets_output L B color column hNext ket j
        · intro i hi
          refine ⟨?_,?_,?_⟩
          · intro he
            exact hRow i hi ((congrArg Prod.fst (L.data.injective he)).symm)
          · intro he
            exact hRow i hi ((congrArg Prod.fst (L.data.injective he)).symm)
          · change L.data (j,successor column hNext) ∉ List.ofFn _
            rw [List.mem_ofFn]
            rintro ⟨k,h⟩
            exact L.separate _ _ h.symm
      · exact hOut j hj
    · intro q hq
      rw [List.foldl_cons, hOutside q (fun j hj => hq j (List.mem_cons_of_mem _ hj))]
      obtain ⟨hl,hr,hm⟩ := hq row List.mem_cons_self
      exact nextKets_outside L B color column hNext ket row q hl hr hm

end HorizontalSweep

end

end QSampVerif.TrapCopy
