import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private theorem nativeChronology_constant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (N : ℕ) (x : V) (K : Fin N → V →ₗ[ℝ] V) :
    dependentChronologicalApply (fun _ => V) x N K = (List.finRange N).foldl (fun y i => K i y) x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [dependentChronologicalApply_succ,List.finRange_succ_last,List.foldl_append,List.foldl_map,ih]
    rfl

/-- The choice for each original intervening attempt is independent.
Its finite average can be evaluated after the entire window, with all
raw response branches remaining within each physical execution. -/
theorem nativeAttemptWindow_independentAdvice {V : Type*} [AddCommGroup V] [Module ℝ V]
    (window : List ℕ) (x : V) (D : ℕ → V →ₗ[ℝ] V)
    (X : Fin window.length → Type*) [∀ i, Fintype (X i)]
    (weight : ∀ i, X i → ℝ) (call : ∀ i, X i → V →ₗ[ℝ] V)
    (hCall : ∀ i, D (window.get i) = ∑ a, weight i a • call i a) :
    nativeAttemptWindow D window x = ∑ advice : ∀ i, X i, (∏ i, weight i (advice i)) •
      (List.finRange window.length).foldl (fun y i => call i (advice i) y) x := by
  have hList := congrArg (List.foldl (fun y i => D i y) x) (List.map_get_finRange window)
  rw [List.foldl_map] at hList
  rw [nativeAttemptWindow_apply,← hList,← nativeChronology_constant,funext hCall,
    dependentChronologicalApply_independentChoices]
  simp only [nativeChronology_constant]

/-- Average all fixed source-window executions after the signed
observable has been evaluated. A window contains its original tests,
the chosen retained preparation, and the actual reserved reply. -/
theorem nativeSourceWindowKetPaths_independentAdvice
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (ψ : QState P.n)
    (kept : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (A : Fin windows.before.length → Type*) [∀ i, Fintype (A i)] {B : Type*} [Fintype B]
    (weight : ∀ i, A i → ℝ) (tailWeight : B → ℝ)
    (call : ∀ i, A i → NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (tail : B → NativeSourceKetHistory P.n windows.before.length →ₗ[ℝ] NativeSourceKetHistory P.n windows.before.length) :
    let N := windows.before.length
    let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false) (nativeOriginalSourceStep P k j true)
      decode (request j)
    let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
    (∀ i : Fin N, ((nativeSourceSecondKetStep i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
      (kept i)).comp (nativeAttemptWindow (unretained i.val) (windows.before.get i).1) = ∑ a, weight i a • call i a) →
    nativeAttemptWindow (unretained N) windows.after = ∑ b, tailWeight b • tail b →
    nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ kept =
      ∑ advice : ∀ i, A i, ∑ b : B, ((∏ i, weight i (advice i))*tailWeight b) •
        tail b (dependentChronologicalApply (NativeSourceKetHistory P.n) initial N (fun i => call i (advice i))) := by
  intro N unretained initial hCall hTail
  let K (i : Fin N) := ((nativeSourceSecondKetStep i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
    (kept i)).comp (nativeAttemptWindow (unretained i.val) (windows.before.get i).1)
  change nativeAttemptWindow (unretained N) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) initial N K) = _
  rw [show K = _ from funext hCall,dependentChronologicalApply_independentChoices,map_sum]
  apply Finset.sum_congr rfl
  intro advice _
  rw [map_smul,hTail,LinearMap.sum_apply,Finset.smul_sum]
  simp only [LinearMap.smul_apply,smul_smul]
  rfl

end QSampVerif.HNTest.NativeLabel
