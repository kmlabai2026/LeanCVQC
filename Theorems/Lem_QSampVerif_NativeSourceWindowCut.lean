import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

section OrderedComposition

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

/-- An entire typed continuation is linear in the incoming source
operator, with the original chronological width change at every slot. -/
noncomputable def chronologicalLinear (start : ℕ) :
    ∀ k, (∀ i : Fin k, V (start+i.val) →ₗ[ℝ] V (start+i.val+1)) → V start →ₗ[ℝ] V (start+k)
  | 0, _ => LinearMap.id
  | k+1, K => (K (Fin.last k)).comp (chronologicalLinear start k (fun i => K i.castSucc))

theorem chronologicalLinear_apply (start k : ℕ) (K : ∀ i : Fin k, V (start+i.val) →ₗ[ℝ] V (start+i.val+1))
    (x : V start) :
    chronologicalLinear V start k K x = dependentChronologicalApply (fun i => V (start+i)) x k K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dependentChronologicalApply_succ]
    change K (Fin.last k) (chronologicalLinear V start k (fun i => K i.castSucc) x) = _
    rw [ih]

/-- Cut a finite chronological composition at any chosen source slot. -/
theorem dependentChronologicalApply_cut (x : V 0) (pre post : ℕ)
    (K : ∀ i : Fin (pre+post), V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x (pre+post) K = chronologicalLinear V pre post
      (fun i => K ⟨pre+i.val,by omega⟩)
      (dependentChronologicalApply V x pre (fun i => K ⟨i.val,by omega⟩)) := by
  induction post with
  | zero => rfl
  | succ post ih =>
    change dependentChronologicalApply V x (pre+post+1) K = _
    rw [dependentChronologicalApply_succ]
    change K (Fin.last (pre+post)) (dependentChronologicalApply V x (pre+post) (fun i => K i.castSucc)) =
      K (Fin.last (pre+post)) (chronologicalLinear V pre post (fun i => K ⟨pre+i.val,by omega⟩)
        (dependentChronologicalApply V x pre (fun i => K ⟨i.val,by omega⟩)))
    exact congrArg (K (Fin.last (pre+post))) (ih (fun i => K i.castSucc))

private theorem dependentChronologicalApply_cast (x : V 0) {a b : ℕ} (h : a = b)
    (K : ∀ i : Fin b, V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x b K =
      (h ▸ (LinearMap.id : V a →ₗ[ℝ] V a) : V a →ₗ[ℝ] V b)
        (dependentChronologicalApply V x a (fun i => K (Fin.cast h i))) := by
  cases h
  rfl

/-- The selected map appears exactly once, between the preceding
state and the remaining linear chronological continuation. -/
theorem dependentChronologicalApply_selected (x : V 0) {N : ℕ}
    (K : ∀ i : Fin N, V i.val →ₗ[ℝ] V (i.val+1)) (j : Fin N) :
    ∃ before : V j.val, ∃ after : V (j.val+1) →ₗ[ℝ] V N,
      ∀ op : V j.val →ₗ[ℝ] V (j.val+1),
        dependentChronologicalApply V x N (Function.update K j op) = after (op before) := by
  let pre := j.val
  let post := N-(pre+1)
  have hN : pre+1+post = N := by have h := j.isLt; omega
  let before : V pre := dependentChronologicalApply V x pre (fun i => K ⟨i.val,by have h := i.isLt; have h' := j.isLt; omega⟩)
  let after := chronologicalLinear V (pre+1) post (fun i => K ⟨pre+1+i.val,by omega⟩)
  let cast : V (pre+1+post) →ₗ[ℝ] V N := hN ▸ LinearMap.id
  refine ⟨before,cast.comp after,?_⟩
  intro op
  let changed := Function.update K j op
  let ops (i : Fin (pre+1+post)) : V i.val →ₗ[ℝ] V (i.val+1) := changed (Fin.cast hN i)
  let prefixOps (i : Fin (pre+1)) : V i.val →ₗ[ℝ] V (i.val+1) := ops ⟨i.val,by omega⟩
  let suffixOps (i : Fin post) : V (pre+1+i.val) →ₗ[ℝ] V (pre+1+i.val+1) := ops ⟨pre+1+i.val,by omega⟩
  have hPrior : dependentChronologicalApply V x pre (fun i => prefixOps i.castSucc) = before := by
    apply congrArg (dependentChronologicalApply V x pre)
    funext i
    have hi : (⟨i.val,by have h := i.isLt; have h' := j.isLt; omega⟩ : Fin N) ≠ j := by
      intro he
      exact (ne_of_lt i.isLt) (congrArg Fin.val he)
    exact Function.update_of_ne hi op K
  have hLast : prefixOps (Fin.last pre) = op := Function.update_self j op K
  have hPrefixEval : dependentChronologicalApply V x (pre+1) prefixOps = op before := by
    rw [dependentChronologicalApply_succ,hLast,hPrior]
  have hSuffixEq : chronologicalLinear V (pre+1) post suffixOps = after := by
    apply congrArg (chronologicalLinear V (pre+1) post)
    funext i
    have hi : (⟨pre+1+i.val,by omega⟩ : Fin N) ≠ j := by
      intro he
      have he := congrArg Fin.val he
      change pre+1+i.val = pre at he
      omega
    exact Function.update_of_ne hi op K
  change dependentChronologicalApply V x N changed = cast (after (op before))
  calc
    _ = cast (dependentChronologicalApply V x (pre+1+post) ops) := dependentChronologicalApply_cast V x hN changed
    _ = cast (chronologicalLinear V (pre+1) post suffixOps (dependentChronologicalApply V x (pre+1) prefixOps)) :=
      congrArg cast (dependentChronologicalApply_cut V x (pre+1) post ops)
    _ = _ := congrArg cast (congrArg₂ (fun (f : V (pre+1) →ₗ[ℝ] V (pre+1+post)) y => f y) hSuffixEq hPrefixEval)

end OrderedComposition

/-- The exact selected retained call is the only variable operation at
its cut of the original chronological source experiment. Its input
contains every preceding test, and its output still passes through its
original second response, all later tests and the native suffix. -/
theorem nativeSourceOriginalWindows_selected_cut
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (j : Fin windows.before.length) :
    ∃ input : NativeSourcePublicState P.n j.val,
      ∃ output : NativeSourcePublicState P.n (j.val+1) →ₗ[ℝ] NativeSourcePublicState P.n windows.before.length,
        ∀ op : NativeSourcePublicState P.n j.val →ₗ[ℝ] NativeSourcePublicState P.n (j.val+1),
          nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j op) = output (op input) := by
  let V k := NativeSourcePublicState P.n k
  let N := windows.before.length
  let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let before (i : Fin N) := nativeAttemptWindow (fixed i.val) (windows.before.get i).1
  let after (i : Fin N) := nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)
  let original (i : Fin N) := ((after i).comp (retained i)).comp (before i)
  let start : V 0 := Finsupp.single [] ρ
  let last := nativeAttemptWindow (fixed N) windows.after
  obtain ⟨x,tail,hCut⟩ := dependentChronologicalApply_selected V start original j
  refine ⟨before j x,last.comp (tail.comp (after j)),?_⟩
  intro op
  rw [nativeSourceOriginalWindows_apply]
  let K (i : Fin N) := ((after i).comp (Function.update retained j op i)).comp (before i)
  let chosen := ((after j).comp op).comp (before j)
  have hMore : K = Function.update original j chosen := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [K,Function.update_self,chosen]
    · simp only [K,original,Function.update_of_ne h]
  change last (dependentChronologicalApply V start N K) = last (tail (after j (op (before j x))))
  exact congrArg last ((congrArg (dependentChronologicalApply V start N) hMore).trans (hCut chosen))

end QSampVerif.HNTest.NativeLabel
