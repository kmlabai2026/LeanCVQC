import Theorems.Lem_QSampVerif_NativeSourceComplexHistory
import Theorems.Lem_QSampVerif_NativeSourceLocalPhaseBudget
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

section ComplexChronology

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, Module ℂ (V i)]

/-- Carry complex phase coefficients through the same chronological
live register widths. The final real trace is taken after composition. -/
noncomputable def sourceComplexChronologicalApply (initial : V 0) :
    (k : ℕ) → MultilinearMap ℂ (fun i : Fin k => V i.val →ₗ[ℂ] V (i.val+1)) (V k)
  | 0 => MultilinearMap.constOfIsEmpty ℂ _ initial
  | k+1 => (LinearMap.applyₗ.compMultilinearMap (sourceComplexChronologicalApply initial k)).uncurryRight

omit [∀ i, Module ℝ (V i)] in
private theorem sourceComplexChronologicalApply_succ (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin (k+1), V i.val →ₗ[ℂ] V (i.val+1)) :
    sourceComplexChronologicalApply V initial (k+1) K =
      K (Fin.last k) (sourceComplexChronologicalApply V initial k (fun i => K i.castSucc)) := rfl

/-- Using complex-linear maps leaves every originally defined native
source operator evaluation unchanged. -/
theorem sourceComplexChronologicalApply_eq_real (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin k, V i.val →ₗ[ℂ] V (i.val+1)) (L : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1))
    (h : ∀ i, ∀ x, K i x = L i x) :
    sourceComplexChronologicalApply V initial k K = dependentChronologicalApply V initial k L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sourceComplexChronologicalApply_succ,dependentChronologicalApply_succ,ih _ _ (fun i => h i.castSucc)]
    exact h (Fin.last k) _

end ComplexChronology

private noncomputable def complexAttemptWindow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (step : ℕ → V →ₗ[ℂ] V) (window : List ℕ) : V →ₗ[ℂ] V :=
  window.foldr (fun i rest => rest.comp (step i)) LinearMap.id

private theorem complexAttemptWindow_eq_real {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    (step : ℕ → V →ₗ[ℂ] V) (realStep : ℕ → V →ₗ[ℝ] V) (window : List ℕ)
    (h : ∀ i, ∀ x, step i x = realStep i x) (x : V) :
    complexAttemptWindow step window x = nativeAttemptWindow realStep window x := by
  induction window generalizing x with
  | nil => rfl
  | cons i window ih =>
    change complexAttemptWindow step window (step i x) = nativeAttemptWindow realStep window (realStep i x)
    rw [h i x,ih]

private def composeSourceWindow {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    (before : A →ₗ[ℂ] A) (after : B →ₗ[ℂ] B) : (A →ₗ[ℂ] B) →ₗ[ℂ] (A →ₗ[ℂ] B) where
  toFun T := (after.comp T).comp before
  map_add' T K := by ext x; simp
  map_smul' c T := by ext x; simp

/-- The complex chronological map runs each fixed test and surplus call,
retained map, and original second response at exactly the original step. -/
noncomputable def nativeSourceOriginalWindowsComplex (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) :
    MultilinearMap ℂ (fun i : Fin windows.before.length => NativeSourcePublicState P.n i.val →ₗ[ℂ]
      NativeSourcePublicState P.n (i.val+1)) (NativeSourcePublicState P.n windows.before.length) :=
  let fixed k i := nativeUnretainedPublicTransformComplex k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let after k := nativeRetainedSecondTransformComplex k (nativeOriginalRetainedStep P windows true k) (anchor k)
  (complexAttemptWindow (fixed windows.before.length) windows.after).compMultilinearMap
    ((sourceComplexChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] ρ) windows.before.length).compLinearMap
      (fun i => composeSourceWindow (complexAttemptWindow (fixed i.val) (windows.before.get i).1) (after i.val)))

set_option maxHeartbeats 6400000 in
theorem nativeSourceOriginalWindowsComplex_eq_real (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows) (anchor : ℕ → Fin 9)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (T : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℂ] NativeSourcePublicState P.n (i.val+1)) :
    nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T =
      nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ) := by
  let V := NativeSourcePublicState P.n
  let N := windows.before.length
  let start : V 0 := Finsupp.single [] ρ
  let fixed k i := nativeUnretainedPublicTransformComplex k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let fixedR k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let second k := nativeRetainedSecondTransformComplex k (nativeOriginalRetainedStep P windows true k) (anchor k)
  let secondR k := nativeRetainedSecondTransform k (nativeOriginalRetainedStep P windows true k) (anchor k)
  let cs (i : Fin N) := ((second i.val).comp (T i)).comp (complexAttemptWindow (fixed i.val) (windows.before.get i).1)
  let rs (i : Fin N) := ((secondR i.val).comp ((T i).restrictScalars ℝ)).comp (nativeAttemptWindow (fixedR i.val) (windows.before.get i).1)
  let B := complexAttemptWindow (fixed N) windows.after
  let BR := nativeAttemptWindow (fixedR N) windows.after
  have hFixed (k i : ℕ) (x : V k) : fixed k i x = fixedR k i x := rfl
  have hStep (i : Fin N) (x : V i.val) : cs i x = rs i x := by
    have hWindow := complexAttemptWindow_eq_real (fixed i.val) (fixedR i.val) (windows.before.get i).1 (hFixed i.val) x
    change second i.val (T i (complexAttemptWindow (fixed i.val) (windows.before.get i).1 x)) =
      second i.val (T i (nativeAttemptWindow (fixedR i.val) (windows.before.get i).1 x))
    exact congrArg (fun y => second i.val (T i y)) hWindow
  have hCore := sourceComplexChronologicalApply_eq_real V start N cs rs hStep
  have hLhs : nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request T = B (sourceComplexChronologicalApply V start N cs) := by
    simp only [nativeSourceOriginalWindowsComplex,LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
      composeSourceWindow,LinearMap.coe_mk,AddHom.coe_mk,B,cs,V,N,start,fixed,second]
  have hRhs : nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ) =
      BR (dependentChronologicalApply V start N rs) :=
    nativeSourceOriginalWindows_apply P S κ L ρ windows anchor decode request (fun i => (T i).restrictScalars ℝ)
  calc
    _ = B (sourceComplexChronologicalApply V start N cs) := hLhs
    _ = B (dependentChronologicalApply V start N rs) := congrArg B hCore
    _ = BR (dependentChronologicalApply V start N rs) := complexAttemptWindow_eq_real (fixed N) (fixedR N) windows.after (hFixed N) _
    _ = _ := hRhs.symm

/-- Evaluate the original history-dependent effect in complex form,
tracing away all auxiliary registers from the ordered live core. -/
noncomputable def nativeSourceHistoryObservableComplex (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) : NativeSourcePublicState n k →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun history =>
    { toFun := fun ρ => (effect history * referenceMarginal (nativeSourceLiveCore n k) ρ).trace
      map_add' := by
        intro a b
        have h : referenceMarginal (nativeSourceLiveCore n k) (a+b) = referenceMarginal (nativeSourceLiveCore n k) a +
            referenceMarginal (nativeSourceLiveCore n k) b := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib]
        rw [h,Matrix.mul_add,Matrix.trace_add]
      map_smul' := by
        intro z a
        have h : referenceMarginal (nativeSourceLiveCore n k) (z • a) = z • referenceMarginal (nativeSourceLiveCore n k) a := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,Finset.smul_sum]
        simp only [h,Matrix.mul_smul,Matrix.trace_smul,RingHom.id_apply] }

theorem nativeSourceHistoryObservableComplex_re (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) (x : NativeSourcePublicState n k) :
    (nativeSourceHistoryObservableComplex n k effect x).re = nativeSourceHistoryObservable n k effect x := by
  simp only [nativeSourceHistoryObservableComplex,nativeSourceHistoryObservable,Finsupp.lsum_apply,Finsupp.sum,
    Complex.re_sum,LinearMap.coe_mk,AddHom.coe_mk]

/-- The selected original source comparison can use local phase
circuits at each other signed site. All intervening ordinary source
calls, raw record groups, and the final original observable are fixed. -/
theorem nativeSourceOriginalWindows_localPhases_re_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (U : Finset (Fin windows.before.length)) (family : Fin windows.before.length → SourceDefectFamily)
    (outside : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℂ] NativeSourcePublicState P.n (i.val+1))
    (η : ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let F := (nativeSourceHistoryObservableComplex P.n windows.before.length effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let experiment (z : ↥U → Fin 4) := F (fun i => if hi : i ∈ U then
      nativeSourcePolarizedTransformComplex S κ L first next choose i.val (family i) (z ⟨i,hi⟩) else outside i)
    (∀ z : ↥U → Fin 4, experiment z = ((experiment z).re : ℂ)) →
    (∀ z : ↥U → Fin 4, |(experiment z).re| ≤ η) →
    |nativeSourceHistoryObservable P.n windows.before.length effect
      (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (fun i => if i ∈ U then
        nativeSourceFamilyTransform S κ L first next choose i.val (family i) else (outside i).restrictScalars ℝ))| ≤
      (4 : ℝ)^U.card*η := by
  intro first next F experiment hReal hBound
  let phase (i : Fin windows.before.length) (z : Fin 4) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val (family i) z
  let K (i : Fin windows.before.length) := if i ∈ U then nativeSourceFamilyTransformComplex S κ L first next choose i.val (family i) else outside i
  have hLocal := sourceSelected_localPhases_abs_le F U outside phase η hReal hBound
  have hPhase : (fun i => if i ∈ U then ∑ z : Fin 4, zPhase z • phase i z else outside i) = K := by
    funext i
    unfold K
    by_cases hi : i ∈ U
    · simp only [if_pos hi,phase]
      exact (nativeSourceFamilyTransform_localPhases (n := P.n) S κ L first next choose i.val (family i)).symm
    · simp only [if_neg hi]
  rw [hPhase] at hLocal
  have hK : (fun i => (K i).restrictScalars ℝ) = fun i => if i ∈ U then
      nativeSourceFamilyTransform S κ L first next choose i.val (family i) else (outside i).restrictScalars ℝ := by
    funext i
    by_cases hi : i ∈ U
    · rw [if_pos hi,show K i = nativeSourceFamilyTransformComplex S κ L first next choose i.val (family i) from if_pos hi]
      rfl
    · rw [if_neg hi,show K i = outside i from if_neg hi]
  have hEffect := nativeSourceOriginalWindowsComplex_eq_real P S κ L ρ windows anchor decode request K
  rw [hK] at hEffect
  change |(nativeSourceHistoryObservableComplex P.n windows.before.length effect
    (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request K)).re| ≤ _ at hLocal
  rw [nativeSourceHistoryObservableComplex_re,hEffect] at hLocal
  exact hLocal

end QSampVerif.HNTest.NativeLabel
