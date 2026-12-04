import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceChronologyIntervals

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- A tagged program carries the exact live rank after each of its
literal steps, including the steps that leave the rank unchanged. -/
theorem dependentChronologicalApply_tagged {D : Type*} {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] (tags : List D) (rank : ℕ → ℕ)
    (x : V (rank 0)) (K : ∀ i : Fin tags.length, V (rank i.val) →ₗ[ℝ] V (rank (i.val+1)))
    (emit : Sigma V → D → Sigma V)
    (hEmit : ∀ (i : Fin tags.length) (u : V (rank i.val)), emit ⟨rank i.val,u⟩ (tags.get i) =
      ⟨rank (i.val+1),K i u⟩) :
    (⟨rank tags.length,dependentChronologicalApply (fun k => V (rank k)) x tags.length K⟩ : Sigma V) =
      tags.foldl emit ⟨rank 0,x⟩ := by
  let F (j : ℕ) (hj : j ≤ tags.length) := dependentChronologicalApply (fun k => V (rank k)) x j
    (fun i => K (Fin.castLE hj i))
  have hTake (j : ℕ) (hj : j ≤ tags.length) :
      (⟨rank j,F j hj⟩ : Sigma V) = (tags.take j).foldl emit ⟨rank 0,x⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hi : j < tags.length := hj
      let i : Fin tags.length := ⟨j,hi⟩
      rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil,← ih hi.le]
      exact (hEmit i (F j hi.le)).symm
  simpa only [F,Fin.castLE_refl,List.take_length] using hTake tags.length le_rfl

/-- Following a literal list on its growing chart gives the same
state as carrying the current register width in the fold. -/
theorem dependentChronologicalApply_listOrder {D : Type*} {V : ℕ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)] (x : V 0) (ls : List D)
    (op : ∀ k, D → V k →ₗ[ℝ] V (k+1)) :
    (⟨ls.length,dependentChronologicalApply V x ls.length (fun i => op i.val (ls.get i))⟩ : Sigma V) =
      ls.foldl (fun out d => ⟨out.1+1,op out.1 d out.2⟩) ⟨0,x⟩ := by
  cases ls with
  | nil => rfl
  | cons default more =>
    have hDefault (items : List D) :
        (⟨items.length,dependentChronologicalApply V x items.length (fun i => op i.val (items.getD i.val default))⟩ : Sigma V) =
          items.foldl (fun out d => ⟨out.1+1,op out.1 d out.2⟩) ⟨0,x⟩ := by
      induction items using List.reverseRecOn with
      | nil => rfl
      | append_singleton items d ih =>
        let atLength (k : ℕ) : Sigma V := ⟨k,dependentChronologicalApply V x k
          (fun i => op i.val ((items++[d]).getD i.val default))⟩
        change atLength (items++[d]).length = _
        rw [List.length_append,List.length_singleton]
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,atLength]
        rw [dependentChronologicalApply_succ,← ih]
        have hPrefix : (fun i : Fin items.length => op i.val ((items++[d]).getD i.val default)) =
            fun i : Fin items.length => op i.val (items.getD i.val default) := by
          funext i
          rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ i.isLt,
            List.getElem_append_left i.isLt]
        have hLast : (items++[d]).getD items.length default = d := by
          rw [List.getD_eq_getElem _ _ (by simp),List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self,List.getElem_cons_zero]
        simp only [Fin.val_last,Fin.val_castSucc,hLast]
        rw [hPrefix]
    rw [← hDefault (default::more)]
    congr 1
    apply congrArg (dependentChronologicalApply V x (default::more).length)
    funext i
    rw [List.getD_eq_getElem _ _ i.isLt]
    rfl

/-- All before and after windows are ordinary source attempts, with
exactly one chart growth at each original retained occurrence. -/
theorem nativeSourceGrowingWindowOrder {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (windows : RSPKeepWindows) (init : V 0)
    (unretained : ∀ k, ℕ → V k →ₗ[ℝ] V k) (retained : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1)) :
    let N := windows.before.length
    let emit (s : Sigma V) (tag : ℕ × Bool) : Sigma V :=
      if tag.2 then ⟨s.1+1,retained s.1 tag.1 s.2⟩ else ⟨s.1,unretained s.1 tag.1 s.2⟩
    (⟨N,nativeAttemptWindow (unretained N) windows.after
      (dependentChronologicalApply V init N (fun i => (retained i.val (windows.before.get i).2).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1)))⟩ : Sigma V) =
      windows.tagged.foldl emit ⟨0,init⟩ := by
  intro N emit
  let row (k : ℕ) (w : List ℕ × ℕ) := (retained k w.2).comp (nativeAttemptWindow (unretained k) w.1)
  let K := dependentChronologicalApply V init N (fun i => row i.val (windows.before.get i))
  let step (s : Sigma V) (r : List ℕ × ℕ) : Sigma V := ⟨s.1+1,row s.1 r s.2⟩
  let tagRow (r : List ℕ × ℕ) := r.1.map (fun i => (i,false)) ++ [(r.2,true)]
  have hPlain (s : Sigma V) (js : List ℕ) :
      (js.map fun i => (i,false)).foldl emit s = ⟨s.1,nativeAttemptWindow (unretained s.1) js s.2⟩ := by
    induction js generalizing s with
    | nil => rfl
    | cons i js ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      rfl
  have hRow (s : Sigma V) (r : List ℕ × ℕ) : (tagRow r).foldl emit s = step s r := by
    change (r.1.map (fun i => (i,false)) ++ [(r.2,true)]).foldl emit s = step s r
    rw [List.foldl_append,hPlain]
    rfl
  have hBefore : (⟨N,K⟩ : Sigma V) = windows.before.foldl step ⟨0,init⟩ :=
    dependentChronologicalApply_listOrder init windows.before row
  change (⟨N,nativeAttemptWindow (unretained N) windows.after K⟩ : Sigma V) =
    ((windows.before.flatMap tagRow) ++ (windows.after.map fun i => (i,false))).foldl emit ⟨0,init⟩
  rw [List.foldl_append,List.foldl_flatMap]
  simp only [hRow,← hBefore,hPlain]

/-- The original physical word paths can be evaluated in one literal
attempt order. The original reserved second reply is evaluated within
the same retained round before the chart grows again. -/
theorem nativeSourceWindowKetPaths_growingOrder (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (ψ : QState P.n)
    (kept : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1)) :
    let H := NativeSourceKetHistory P.n
    let N := windows.before.length
    let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
      (nativeOriginalSourceStep P k j true) decode (request j)
    let retained (k i : ℕ) : H k →ₗ[ℝ] H (k+1) := if hk : k < N then
      (nativeSourceSecondKetStep k (nativeOriginalSourceStep P k i true) (anchor k)).comp (kept ⟨k,hk⟩)
      else 0
    let emit (s : Sigma H) (tag : ℕ × Bool) : Sigma H :=
      if tag.2 then ⟨s.1+1,retained s.1 tag.1 s.2⟩ else ⟨s.1,unretained s.1 tag.1 s.2⟩
    (⟨N,nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ kept⟩ : Sigma H) =
      windows.tagged.foldl emit ⟨0,Finsupp.single ([],ψ) 1⟩ := by
  intro H N unretained retained emit
  let init : H 0 := Finsupp.single ([],ψ) 1
  have hOrder := nativeSourceGrowingWindowOrder windows init unretained retained
  have hKept (i : Fin N) : retained i.val (windows.before.get i).2 =
      (nativeSourceSecondKetStep i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp (kept i) := by
    simp only [retained,dif_pos i.isLt,nativeOriginalRetainedStep]
    rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  dsimp only at hOrder
  simp only [hKept] at hOrder
  exact hOrder

end QSampVerif.HNTest.NativeLabel
