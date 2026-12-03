import Theorems.Lem_QSampVerif_HNNativeLabelMeasurement
import Theorems.Lem_QSampVerif_NativeLiteralMatch

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag NativeMeasurement
open scoped Matrix

/-- The clean match flag and its scratch are disjoint from the rotated sites.
The orientation bit remains a control through the entire instrument. -/
structure DefectLayout (m : ℕ) where
  rotation : RotationLayout m
  matcher : NativeLiteralMatch.Layout m
  flagOffData : ∀ i, matcher.target ≠ rotation.data i
  flagOffControl : matcher.target ≠ rotation.control
  flagOffScratch : matcher.target ≠ rotation.scratch
  zeroOffData : ∀ i, matcher.zero ≠ rotation.data i
  flagsOffData : ∀ a i, matcher.flags a ≠ rotation.data i

private theorem run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private def rotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: is => rotateSites R axes is ++ siteRotation R i (axes i)

private def unrotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) :
    List (Fin 9) → Layered m
  | [] => []
  | i :: is => inverseNativeCircuit (siteRotation R i (axes i)) ++ unrotateSites R axes is

private theorem siteMix_zero_track {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (wire : Fin m) (hWire : wire ≠ R.data i)
    (ψ : QState m) (hClean : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → siteMix R i U ψ x = 0 := by
  intro x hx
  unfold siteMix apply1
  apply Finset.sum_eq_zero
  intro b _
  rw [hClean _ ((Function.update_of_ne hWire b x).trans hx), mul_zero]

private theorem rotateSites_scratch_clean {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0) :
    ∀ x, x R.scratch = true → runLayered (rotateSites R axes sites) ψ x = 0 := by
  induction sites with
  | nil => exact hScratch
  | cons i sites ih =>
    simpa only [rotateSites, run_append] using siteRotation_scratch_clean R i (axes i) _ ih

private theorem rotateSites_zero_track {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (wire : Fin m) (hWire : ∀ i, wire ≠ R.data i)
    (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0)
    (hWireZero : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → runLayered (rotateSites R axes sites) ψ x = 0 := by
  induction sites with
  | nil => exact hWireZero
  | cons i sites ih =>
    have hs := rotateSites_scratch_clean R axes sites ψ hScratch
    simp only [rotateSites, run_append, siteRotation_eq_mix R i (axes i) _ hs]
    exact siteMix_zero_track R i _ wire (hWire i) _ ih

private theorem unrotateSites_rotateSites {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ : QState m) :
    runLayered (unrotateSites R axes sites) (runLayered (rotateSites R axes sites) ψ) = ψ := by
  induction sites with
  | nil => rfl
  | cons i sites ih =>
    simp only [rotateSites, unrotateSites, run_append, inverseNativeCircuit_run, ih]

private noncomputable def setTrack {m : ℕ} (wire : Fin m) (b : Bool) (ψ : QState m) : QState m :=
  fun x => ψ (Function.update x wire b)

private theorem siteMix_setTrack {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (wire : Fin m) (hData : wire ≠ R.data i) (hControl : wire ≠ R.control)
    (b : Bool) (ψ : QState m) :
    siteMix R i U (setTrack wire b ψ) = setTrack wire b (siteMix R i U ψ) := by
  funext x
  simp only [siteMix, apply1, setTrack, Function.update_of_ne hControl.symm, Function.update_of_ne hData.symm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Function.update_comm hData.symm]

private theorem unrotateSites_setTrack {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (wire : Fin m) (hData : ∀ i, wire ≠ R.data i)
    (hControl : wire ≠ R.control) (hScratchOff : wire ≠ R.scratch)
    (b : Bool) (ψ : QState m) (hScratch : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (unrotateSites R axes sites) (setTrack wire b ψ) =
      setTrack wire b (runLayered (unrotateSites R axes sites) ψ) := by
  induction sites generalizing ψ with
  | nil => rfl
  | cons i sites ih =>
    have hSet : ∀ x, x R.scratch = true → setTrack wire b ψ x = 0 := by
      intro x hx
      exact hScratch _ ((Function.update_of_ne hScratchOff.symm b x).trans hx)
    simp only [unrotateSites, run_append, siteRotation_inverse R i (axes i) _ hSet,
      siteRotation_inverse R i (axes i) ψ hScratch, siteMix_setTrack R i _ wire (hData i) hControl]
    exact ih _ (siteMix_zero_track R i _ _ (R.scratchOffData i) _ hScratch)

/-- Rotate, compute a single binary flag, and restore the requested basis.
In particular the rejected branch need not resolve any individual site. -/
def defectCircuit {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) : Layered m :=
  (rotateSites L.rotation axes (List.finRange 9) ++ NativeLiteralMatch.circuit L.matcher) ++
    unrotateSites L.rotation axes (List.finRange 9)

private noncomputable def keepMatching {m : ℕ} (L : NativeLiteralMatch.Layout m)
    (b : Bool) (ψ : QState m) : QState m :=
  fun x => if NativeLiteralMatch.patternMatches L x = b then ψ x else 0

/-- The rotated-basis projection onto either binary outcome, transported
back to the original quantum memory. -/
noncomputable def defectBranch {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (b : Bool) (ψ : QState m) : QState m :=
  let sites := List.finRange 9
  runLayered (unrotateSites L.rotation axes sites)
    (keepMatching L.matcher b (runLayered (rotateSites L.rotation axes sites) ψ))

private theorem pattern_setTrack {m : ℕ} (L : NativeLiteralMatch.Layout m) (x : Qubits m) (b : Bool) :
    NativeLiteralMatch.patternMatches L (Function.update x L.target b) =
      NativeLiteralMatch.patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (L.pattern_ne_target t ht)] using h t ht

private theorem flagSlice_afterMatch {m : ℕ} (L : NativeLiteralMatch.Layout m) (ψ : QState m)
    (hClean : ∀ x, NativeLiteralMatch.dirty L x → ψ x = 0)
    (hFlag : ∀ x, x L.target = true → ψ x = 0) (b : Bool) :
    setTrack L.target b (runLayered (NativeLiteralMatch.circuit L) ψ) =
      setTrack L.target false (keepMatching L b ψ) := by
  funext x
  simp only [setTrack, NativeLiteralMatch.run_circuit L ψ hClean, Function.update_self, pattern_setTrack,
    Function.update_idem, keepMatching]
  cases hm : NativeLiteralMatch.patternMatches L x <;> cases b
  all_goals simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  all_goals exact hFlag _ (Function.update_self _ _ _)

/-- On initialized scratch, reading the single new flag gives the full
binary projector branch and no finer measurement of its rejection space. -/
theorem defectCircuit_slice {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatchScratch : ∀ x, NativeLiteralMatch.dirty L.matcher x → ψ x = 0)
    (hFlag : ∀ x, x L.matcher.target = true → ψ x = 0) (b : Bool) (x : Qubits m) :
    runLayered (defectCircuit L axes) ψ (Function.update x L.matcher.target b) =
      defectBranch L axes b ψ (Function.update x L.matcher.target false) := by
  let is := List.finRange 9
  let rot := L.rotation
  let matchLayout := L.matcher
  let φ := runLayered (rotateSites rot axes is) ψ
  have hφMatch : ∀ x, NativeLiteralMatch.dirty matchLayout x → φ x = 0 := by
    intro y hy
    rcases hy with hz | ⟨j, hj⟩
    · exact rotateSites_zero_track rot axes is _ L.zeroOffData ψ hScratch (fun x h => hMatchScratch x (Or.inl h)) y hz
    · exact rotateSites_zero_track rot axes is _ (L.flagsOffData j) ψ hScratch
        (fun x h => hMatchScratch x (Or.inr ⟨j, h⟩)) y hj
  have hφFlag := rotateSites_zero_track rot axes is matchLayout.target L.flagOffData ψ hScratch hFlag
  have hφScratch := rotateSites_scratch_clean rot axes is ψ hScratch
  let φMatched := runLayered (NativeLiteralMatch.circuit matchLayout) φ
  have hφMatched : ∀ x, x rot.scratch = true → φMatched x = 0 := by
    intro y hy
    change runLayered (NativeLiteralMatch.circuit matchLayout) φ y = 0
    rw [NativeLiteralMatch.run_circuit matchLayout φ hφMatch]
    exact hφScratch _ ((Function.update_of_ne L.flagOffScratch.symm _ y).trans hy)
  have hψKeep : ∀ x, x rot.scratch = true → keepMatching matchLayout b φ x = 0 := by
    intro y hy
    have hz : φ y = 0 := hφScratch y hy
    simp only [keepMatching, hz, ite_self]
  have h := unrotateSites_setTrack rot axes is matchLayout.target L.flagOffData L.flagOffControl
    L.flagOffScratch b φMatched hφMatched
  have h' := unrotateSites_setTrack rot axes is matchLayout.target L.flagOffData L.flagOffControl
    L.flagOffScratch false (keepMatching matchLayout b φ) hψKeep
  have he : setTrack matchLayout.target b (runLayered (unrotateSites rot axes is) φMatched) =
      setTrack matchLayout.target false (runLayered (unrotateSites rot axes is) (keepMatching matchLayout b φ)) := by
    rw [← h, ← h', flagSlice_afterMatch matchLayout φ hφMatch hφFlag]
  simp only [defectCircuit, run_append, defectBranch]
  exact congrFun he x

private theorem siteMix_add {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U : Bool → Matrix Bool Bool ℂ) (ψ φ : QState m) :
    siteMix R i U (ψ + φ) = siteMix R i U ψ + siteMix R i U φ := by
  funext x
  simp only [siteMix, apply1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem unrotateSites_add {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (sites : List (Fin 9)) (ψ φ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) (hφ : ∀ x, x R.scratch = true → φ x = 0) :
    runLayered (unrotateSites R axes sites) (ψ + φ) =
      runLayered (unrotateSites R axes sites) ψ + runLayered (unrotateSites R axes sites) φ := by
  induction sites generalizing ψ φ with
  | nil => rfl
  | cons i sites ih =>
    have hBoth (x : Qubits m) (hx : x R.scratch = true) : (ψ + φ) x = 0 := by
      simp only [Pi.add_apply, hψ x hx, hφ x hx, add_zero]
    simp only [unrotateSites, run_append, siteRotation_inverse R i (axes i) _ hBoth,
      siteRotation_inverse R i (axes i) _ hψ, siteRotation_inverse R i (axes i) _ hφ, siteMix_add]
    exact ih _ _ (siteMix_zero_track R i _ _ (R.scratchOffData i) ψ hψ)
      (siteMix_zero_track R i _ _ (R.scratchOffData i) φ hφ)

/-- The two branch operators add to the identity. In particular the failure
branch is the coherent complementary projector. -/
theorem defectBranch_false_add_true {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) (ψ : QState m)
    (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0) :
    defectBranch L axes false ψ + defectBranch L axes true ψ = ψ := by
  let is := List.finRange 9
  let R := L.rotation
  let φ := runLayered (rotateSites R axes is) ψ
  have hφ : ∀ x, x R.scratch = true → φ x = 0 := rotateSites_scratch_clean R axes is ψ hScratch
  have hKeep (b : Bool) (x : Qubits m) (hx : x R.scratch = true) : keepMatching L.matcher b φ x = 0 := by
    simp only [keepMatching, hφ x hx, ite_self]
  have hSum : keepMatching L.matcher false φ + keepMatching L.matcher true φ = φ := by
    funext x
    cases b : NativeLiteralMatch.patternMatches L.matcher x <;> simp [keepMatching, b]
  change runLayered (unrotateSites R axes is) (keepMatching L.matcher false φ) +
    runLayered (unrotateSites R axes is) (keepMatching L.matcher true φ) = ψ
  rw [← unrotateSites_add R axes is _ _ (hKeep false) (hKeep true), hSum]
  exact unrotateSites_rotateSites R axes is ψ

private noncomputable def keepAssigned {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (sites : List (Fin 9)) (ψ : QState m) : QState m :=
  fun x => if sites.all (fun i => x (R.data i) == v i) then ψ x else 0

private theorem keepAssigned_clean {m : ℕ} (R : RotationLayout m) (v : Qubits 9) (sites : List (Fin 9))
    (ψ : QState m) (h : ∀ x, x R.scratch = true → ψ x = 0) :
    ∀ x, x R.scratch = true → keepAssigned R v sites ψ x = 0 := by
  intro x hx
  simp only [keepAssigned, h x hx, ite_self]

private theorem keepAssigned_cons {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (sites : List (Fin 9)) (ψ : QState m) :
    keepAssigned R v (i :: sites) ψ = keepAssigned R v [i] (keepAssigned R v sites ψ) := by
  funext x
  simp only [keepAssigned, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  by_cases h : (x (R.data i) == v i) = true <;> simp [h]

private theorem keepAssigned_siteMix {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (sites : List (Fin 9)) (hi : i ∉ sites) (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    keepAssigned R v sites (siteMix R i U ψ) = siteMix R i U (keepAssigned R v sites ψ) := by
  funext x
  have hRead (a : Bool) :
      (sites.all fun j => Function.update x (R.data i) a (R.data j) == v j) =
      (sites.all fun j => x (R.data j) == v j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h j hj
      have hNe : R.data j ≠ R.data i := fun he => hi (R.data.injective he ▸ hj)
      simpa only [Function.update_of_ne hNe] using h j hj
    · intro h j hj
      have hNe : R.data j ≠ R.data i := fun he => hi (R.data.injective he ▸ hj)
      simpa only [Function.update_of_ne hNe] using h j hj
  simp only [keepAssigned, siteMix, apply1, hRead]
  by_cases h : sites.all (fun j => x (R.data j) == v j) <;> simp [h]

private theorem siteMix_mul {m : ℕ} (R : RotationLayout m) (i : Fin 9)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix R i U (siteMix R i V ψ) = siteMix R i (fun b => U b * V b) ψ := by
  funext x
  simp only [siteMix, apply1, Function.update_of_ne (R.controlOffData i), Function.update_self,
    Function.update_idem, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem siteMix_comm {m : ℕ} (R : RotationLayout m) (i j : Fin 9) (hij : i ≠ j)
    (U V : Bool → Matrix Bool Bool ℂ) (ψ : QState m) :
    siteMix R i U (siteMix R j V ψ) = siteMix R j V (siteMix R i U ψ) := by
  funext x
  have h := fun he => hij (R.data.injective he)
  simp only [siteMix, apply1, Function.update_of_ne (R.controlOffData i), Function.update_of_ne (R.controlOffData j),
    Function.update_of_ne h, Function.update_of_ne (Ne.symm h), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.update_comm h]
  ring

private theorem unrotateSites_siteMix {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (i : Fin 9) (sites : List (Fin 9)) (hi : i ∉ sites) (U : Bool → Matrix Bool Bool ℂ) (ψ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (unrotateSites R axes sites) (siteMix R i U ψ) =
      siteMix R i U (runLayered (unrotateSites R axes sites) ψ) := by
  induction sites generalizing ψ with
  | nil => rfl
  | cons j sites ih =>
    have hj : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hRest : i ∉ sites := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have hSite := siteMix_zero_track R i U _ (R.scratchOffData i) ψ hψ
    simp only [unrotateSites, run_append, siteRotation_inverse R j (axes j) _ hSite,
      siteRotation_inverse R j (axes j) ψ hψ, siteMix_comm R j i hj.symm]
    exact ih hRest _ (siteMix_zero_track R j _ _ (R.scratchOffData j) ψ hψ)

private noncomputable def basisFilter (v : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b = v then 1 else 0

private theorem keepAssigned_single {m : ℕ} (R : RotationLayout m) (v : Qubits 9)
    (i : Fin 9) (ψ : QState m) :
    keepAssigned R v [i] ψ = siteMix R i (fun _ => basisFilter (v i)) ψ := by
  funext x
  rw [show siteMix R i (fun _ => basisFilter (v i)) ψ x =
      (∑ z : Bool, basisFilter (v i) (x (R.data i)) z * ψ (Function.update x (R.data i) z)) from rfl]
  rw [Finset.sum_eq_single (x (R.data i))]
  · simp only [keepAssigned, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq,
      basisFilter, Matrix.diagonal_apply_eq, Function.update_eq_self, ite_mul, zero_mul, one_mul]
  · intro z _ hz
    simp [basisFilter, Matrix.diagonal_apply_ne _ (Ne.symm hz)]
  · simp

private theorem basisFilter_conjugate (w : Axis) (u v : Bool) :
    (siteBasisMatrix w u)ᴴ * (basisFilter v * siteBasisMatrix w u) = siteEffect w u v := by
  rw [← siteBasisMatrix_dyad]
  ext a b
  cases v <;> cases a <;> cases b <;>
    simp [basisFilter, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

private theorem unrotate_keepAssigned_rotate {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (sites : List (Fin 9)) (hs : sites.Nodup) (ψ : QState m)
    (hψ : ∀ x, x R.scratch = true → ψ x = 0) :
    runLayered (unrotateSites R axes sites) (keepAssigned R v sites (runLayered (rotateSites R axes sites) ψ)) =
      applySiteEffects R axes v ψ sites := by
  induction sites with
  | nil =>
    change keepAssigned R v [] ψ = ψ
    funext x
    simp [keepAssigned]
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    let φ := runLayered (rotateSites R axes is) ψ
    have hφ : ∀ x, x R.scratch = true → φ x = 0 := rotateSites_scratch_clean R axes is ψ hψ
    let U := siteBasisMatrix (axes i)
    let χ := keepAssigned R v is φ
    have hχ : ∀ x, x R.scratch = true → χ x = 0 := keepAssigned_clean R v is φ hφ
    have hFiltered : keepAssigned R v (i :: is) (runLayered (siteRotation R i (axes i)) φ) =
        keepAssigned R v [i] (siteMix R i U χ) := by
      calc
        _ = keepAssigned R v (i :: is) (siteMix R i U φ) :=
          congrArg (keepAssigned R v (i :: is)) (siteRotation_eq_mix R i (axes i) φ hφ)
        _ = keepAssigned R v [i] (keepAssigned R v is (siteMix R i U φ)) := keepAssigned_cons R v i is _
        _ = _ := congrArg (keepAssigned R v [i]) (keepAssigned_siteMix R v i is hi U φ)
    rw [rotateSites, run_append, applySiteEffects, hFiltered, keepAssigned_single]
    have hClean : ∀ x, x R.scratch = true → siteMix R i (fun _ => basisFilter (v i)) (siteMix R i U χ) x = 0 :=
      siteMix_zero_track R i _ _ (R.scratchOffData i) _
        (siteMix_zero_track R i U _ (R.scratchOffData i) χ hχ)
    simp only [unrotateSites, run_append]
    rw [siteRotation_inverse R i (axes i) _ hClean, siteMix_mul R i (fun _ => basisFilter (v i)) U χ,
      siteMix_mul]
    have hOperator : (fun b => (siteBasisMatrix (axes i) b)ᴴ * (basisFilter (v i) * U b)) =
        (fun b => siteEffect (axes i) b (v i)) := funext fun b => basisFilter_conjugate (axes i) b (v i)
    rw [hOperator, unrotateSites_siteMix R axes i is hi _ χ hχ, ih hs]

/-- The matching branch implements the product of the nine
orientation-dependent site projectors in the source state definition. -/
theorem defectBranch_true_eq_siteEffects {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatch : ∀ x : Qubits m, NativeLiteralMatch.patternMatches L.matcher x =
      decide (x ∘ L.rotation.data = v)) :
    defectBranch L axes true ψ = applySiteEffects L.rotation axes v ψ (List.finRange 9) := by
  have hFilter (φ : QState m) :
      keepMatching L.matcher true φ = keepAssigned L.rotation v (List.finRange 9) φ := by
    funext x
    have h : ((List.finRange 9).all (fun i => x (L.rotation.data i) == v i)) = true ↔
        x ∘ L.rotation.data = v := by
      simp only [List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq]
      exact ⟨funext, fun h => congrFun h⟩
    simp only [keepMatching, keepAssigned, hMatch, decide_eq_true_eq, h]
  rw [defectBranch, hFilter]
  exact unrotate_keepAssigned_rotate L.rotation axes v _ (List.nodup_finRange 9) ψ hScratch

/-- The unsuccessful branch is the complementary source projector. -/
theorem defectBranch_false_eq_siteEffects {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (ψ : QState m) (hScratch : ∀ x, x L.rotation.scratch = true → ψ x = 0)
    (hMatch : ∀ x : Qubits m, NativeLiteralMatch.patternMatches L.matcher x =
      decide (x ∘ L.rotation.data = v)) :
    defectBranch L axes false ψ = ψ - applySiteEffects L.rotation axes v ψ (List.finRange 9) := by
  rw [eq_sub_iff_add_eq, ← defectBranch_true_eq_siteEffects L axes v ψ hScratch hMatch]
  exact defectBranch_false_add_true L axes ψ hScratch

theorem applySiteEffects_zero_track {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (v : Qubits 9)
    (sites : List (Fin 9)) (wire : Fin m) (hWire : ∀ i, wire ≠ R.data i)
    (ψ : QState m) (hZero : ∀ x, x wire = true → ψ x = 0) :
    ∀ x, x wire = true → applySiteEffects R axes v ψ sites x = 0 := by
  induction sites with
  | nil => exact hZero
  | cons i sites ih =>
    exact siteMix_zero_track R i _ wire (hWire i) _ ih

private theorem numInstr_append {m : ℕ} (a b : Layered m) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem siteRotation_numInstr_le {m : ℕ} (R : RotationLayout m) (i : Fin 9) (w : Axis) :
    numInstr (siteRotation R i w) ≤ 677 := by
  have hLen : ∀ j : Fin 9, ∀ a : Axis, (bobAxisWord j a).length + (aliceAxisWord j a).length ≤ 9 := by decide
  have hb := R.circuit_numInstr_le (bobAxisWord i w)
  have ha := R.circuit_numInstr_le (aliceAxisWord i w)
  have hw := hLen i w
  have hFlip : numInstr (bitFlipWord R.control) = 1 := rfl
  simp only [siteRotation, conditionalRotation, numInstr_append, hFlip]
  omega

private theorem rotateSites_numInstr_le {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    numInstr (rotateSites R axes sites) ≤ 677 * sites.length := by
  induction sites with
  | nil => simp [rotateSites, numInstr]
  | cons i sites ih =>
    simp only [rotateSites, numInstr_append, List.length_cons]
    have hi := siteRotation_numInstr_le R i (axes i)
    omega

private theorem unrotateSites_numInstr_le {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    numInstr (unrotateSites R axes sites) ≤ (7 * 677) * sites.length := by
  induction sites with
  | nil => simp [unrotateSites, numInstr]
  | cons i sites ih =>
    simp only [unrotateSites, numInstr_append, List.length_cons]
    have hi := (inverseNativeCircuit_numInstr_le (siteRotation R i (axes i))).trans
      (Nat.mul_le_mul_left 7 (siteRotation_numInstr_le R i (axes i)))
    omega

/-- Gate count of the single-flag circuit. The rotated register is always the
nine physical data sites, independently of the size of the retained memory. -/
theorem defectCircuit_numInstr_le {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) :
    numInstr (defectCircuit L axes) ≤ 48744 + (2 + 35 * (126 * (L.matcher.pattern.length + 1) + 92)) := by
  have hr := rotateSites_numInstr_le L.rotation axes (List.finRange 9)
  have hi := unrotateSites_numInstr_le L.rotation axes (List.finRange 9)
  have hm := NativeLiteralMatch.circuit_numInstr_le L.matcher
  simp only [List.length_finRange] at hr hi
  simp only [defectCircuit, numInstr_append]
  omega

private theorem rotateSites_valid {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    ∀ l ∈ rotateSites R axes sites, LayerOk l := by
  induction sites with
  | nil => simp [rotateSites]
  | cons i sites ih =>
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact ih _ h
    · exact siteRotation_valid R i (axes i) _ h

private theorem unrotateSites_valid {m : ℕ} (R : RotationLayout m) (axes : Fin 9 → Axis) (sites : List (Fin 9)) :
    ∀ l ∈ unrotateSites R axes sites, LayerOk l := by
  induction sites with
  | nil => simp [unrotateSites]
  | cons i sites ih =>
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact inverseNativeCircuit_layerOk _ _ h
    · exact ih _ h

theorem defectCircuit_valid {m : ℕ} (L : DefectLayout m) (axes : Fin 9 → Axis) :
    ∀ l ∈ defectCircuit L axes, LayerOk l := by
  intro l hl
  simp only [defectCircuit, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact rotateSites_valid L.rotation axes _ _ hl
  · exact NativeLiteralMatch.circuit_valid L.matcher _ hl
  · exact unrotateSites_valid L.rotation axes _ _ hl

end QSampVerif.HNTest.NativeLabel
