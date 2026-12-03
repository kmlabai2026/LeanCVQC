import Theorems.Lem_QSampVerif_MBQCRealMovingRegister
import Theorems.Lem_QSampVerif_MBQCTrapHorizontalSweep

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

namespace MBQCRealHorizontal

open TrapCopy.HorizontalSweep (ports successor message response)

variable {rows cols n : ℕ}

def site (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8) (column : Fin cols) (r : Fin rows) : RealTeleportSite where
  angle := angle r.val column.val
  mask := (B.mask r.val column.val).toNat
  leftBit := (B.horizontalKey r.val column.val).1
  leftPhase := (B.horizontalKey r.val column.val).2
  rightBit := (B.initial r.val (column.val+1)).1
  rightPhase := (B.initial r.val (column.val+1)).2
  report := B.report r.val column.val

def address (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) : Fin rows ↪ Fin n where
  toFun r := L.data (r,if r ∈ done then successor column h else column)
  inj' := fun _ _ he => congrArg Prod.fst (L.data.injective he)

private theorem address_work_outside (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (w : (Fin rows × Fin cols) × Fin 7) :
    L.work w ∈ MBQCRegister.outside (address L column h done) := by
  rw [MBQCRegister.mem_outside]
  rintro ⟨r,he⟩
  exact L.separate _ _ he

private theorem address_successor_outside (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (r : Fin rows) (hr : r ∉ done) :
    L.data (r,successor column h) ∈ MBQCRegister.outside (address L column h done) := by
  rw [MBQCRegister.mem_outside]
  rintro ⟨q,he⟩
  have he' := L.data.injective he
  have hq := congrArg Prod.fst he'
  change q = r at hq
  subst q
  have hc := congrArg (fun x => x.2.val) he'
  change (if r ∈ done then successor column h else column).val = column.val+1 at hc
  rw [if_neg hr] at hc
  omega

private theorem address_move (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (r : Fin rows) (hr : r ∉ done) :
    MBQCRegister.move (address L column h done) r (L.data (r,successor column h))
      (address_successor_outside L column h done r hr) = address L column h (insert r done) := by
  apply Function.Embedding.ext
  intro i
  change Function.update (fun j => L.data (j,if j ∈ done then successor column h else column)) r
    (L.data (r,successor column h)) i = L.data (i, if i ∈ insert r done then successor column h else column)
  by_cases he : i = r
  · subst i
    simp
  · simp [Finset.mem_insert, he]

def updateKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  let P := ports L column h r
  Function.update (TrapCopy.loadKets P.step.inW (message B column r) ket) P.left
    (Pi.single (B.report r.val column.val) (1 : ℂ))

theorem updateKets_untouched (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) (q : Fin n)
    (hq : q ≠ (ports L column h r).left) (hw : q ∉ (ports L column h r).step.inW) :
    updateKets L B column h ket r q = ket q := by
  simp only [updateKets, Function.update_of_ne hq]
  exact TrapCopy.loadKets_outside _ _ _ hw

def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (column : Fin cols) (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Prop :=
  ket (L.data (r,successor column h)) = (site B angle column r).freshCiphertext ∧
  ∀ j : Fin 7, ket (L.work ((r,column),j)) = Pi.single false (1 : ℂ)

private theorem ready_update (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (column : Fin cols) (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) {r q : Fin rows} (he : q ≠ r)
    (hReady : Ready L B angle column h ket q) : Ready L B angle column h (updateKets L B column h ket r) q := by
  refine ⟨(updateKets_untouched L B column h ket r _ ?_ ?_).trans hReady.1,fun j => ?_⟩
  · intro hEq
    exact he (congrArg Prod.fst (L.data.injective hEq))
  · change L.data (q,successor column h) ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => L.separate _ _ he.symm
  · refine (updateKets_untouched L B column h ket r _ (L.separate _ _).symm ?_).trans (hReady.2 j)
    change L.work ((q,column),j) ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨i,hEq⟩ => he ((congrArg (fun a => a.1.1) (L.work.injective hEq)).symm)

theorem response_move (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols) (done : Finset (Fin rows))
    (r : Fin rows) (hr : r ∉ done) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hReady : Ready L B angle column h ket r) :
    response L B column h (MBQCRegister.state (address L column h done) u ket) r =
      MBQCRegister.state (address L column h (insert r done)) (apply1 (site B angle column r).ciphertextBranch r u)
        (updateKets L B column h ket r) := by
  let P := ports L column h r
  let addr := address L column h done
  let a := site B angle column r
  have hLeft : addr r = P.left := by
    change L.data (r, if r ∈ done then successor column h else column) = L.data (r,column)
    rw [if_neg hr]
  have hRight : P.right ∈ MBQCRegister.outside addr := address_successor_outside L column h done r hr
  have hRun := MBQCRegister.horizontal_move P a (B.mask r.val column.val) rfl addr r hLeft hRight u ket
    (address_work_outside L column h done ((r,column),6)) (hReady.2 6)
    (fun j => address_work_outside L column h done ((r,column),Fin.castLE (by decide : 6 ≤ 7) j))
    (fun j => hReady.2 (Fin.castLE (by decide : 6 ≤ 7) j)) hReady.1
  have hCmd : B.horizontalMessage r.val column.val =
      mbqcHorizontalInstruction (.real a.angle) (a.leftBit,a.leftPhase) (a.rightBit,a.rightPhase)
        (B.mask r.val column.val) := by
    unfold MBQCCopyReplay.horizontalMessage
    rw [hChoice]
    rfl
  simp only [response, updateKets, message, hCmd]
  rw [← address_move L column h done r hr]
  exact hRun

/-- A whole horizontal row schedule acts on the entangled live column
by its ciphertext branch matrices, in order, and keeps the full raw
report and workspace fibers. -/
theorem run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (rs : List (Fin rows)) (hn : rs.Nodup) (done : Finset (Fin rows))
    (hDone : ∀ r ∈ rs, r ∉ done) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hReady : ∀ r ∈ rs, Ready L B angle column h ket r) :
    rs.foldl (response L B column h) (MBQCRegister.state (address L column h done) u ket) =
      MBQCRegister.state (address L column h (done ∪ rs.toFinset))
        (rs.foldl (fun φ r => apply1 (site B angle column r).ciphertextBranch r φ) u)
        (rs.foldl (updateKets L B column h) ket) := by
  induction rs generalizing done u ket with
  | nil => simp
  | cons r rs ih =>
    have hr : r ∉ done := hDone r List.mem_cons_self
    have hDifferent (j : Fin rows) (hj : j ∈ rs) : j ≠ r :=
      fun he => (List.nodup_cons.mp hn).1 (he ▸ hj)
    have hDst : insert r done ∪ rs.toFinset = done ∪ (r::rs).toFinset := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    simp only [List.foldl_cons]
    rw [response_move L B angle hChoice column h done r hr u ket (hReady r List.mem_cons_self),
      ih (List.nodup_cons.mp hn).2 (insert r done) (fun j hj => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hDifferent j hj,hDone j (List.mem_cons_of_mem _ hj)⟩) _ _
        (fun j hj => ready_update L B angle column h ket (hDifferent j hj) (hReady j (List.mem_cons_of_mem _ hj))),
      hDst]

end MBQCRealHorizontal

end

end QSampVerif
