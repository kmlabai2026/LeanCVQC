import Theorems.Lem_QSampVerif_NativeSourcePhasePaths

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The real and ideal preparations retain the same public record.
Their native branch operators give each raw ket at its original live
width before the reserved second response. -/
noncomputable def nativeSourcePreparationKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k))
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : Qubits 9 × NativePreparationRecord S κ L first,
    let Q := (nativeCompleteSourceCall S κ L first next (choose p.1)).op r
    Finsupp.single (p.1++[nativeSourcePublicRecord S κ L first (choose p.1) r],Q *ᵥ p.2) 1

theorem nativeSourceKetDensity_preparation {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourcePreparationKetStep k S κ L (first k) (next k) (choose k) x) =
      nativeSourcePublicTransform S κ L first next choose k (nativeSourceKetDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourcePreparationKetStep,nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    apply congrArg (fun ρ : NativeSourcePublicState n (k+1) => c • ρ)
    rw [nativeSourcePublicTransform_single]
    simp only [map_sum,Finsupp.linearCombination_single,one_smul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      ← Matrix.star_mulVec]

/-- The original reserved second prover response extends each first
ket with its own protected raw reply and unchanged first report. -/
noncomputable def nativeSourceSecondKetStep {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) :
    NativeSourceKetHistory n (k+1) →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ raw : Qubits B.outW.length,
    Finsupp.single (recordRetainedSecond p.1 (List.ofFn raw), nativeMarkedSecondLinear B anchor [] raw p.2) 1

theorem nativeSourceKetDensity_second {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (x : NativeSourceKetHistory n (k+1)) :
    nativeSourceKetDensity n (k+1) (nativeSourceSecondKetStep k B anchor x) =
      nativeRetainedSecondTransform k B anchor (nativeSourceKetDensity n (k+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceSecondKetStep,nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    apply congrArg (fun ρ : NativeSourcePublicState n (k+1) => c • ρ)
    rw [nativeRetainedSecondTransform,Finsupp.lsum_single]
    simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Finsupp.linearCombination_single,
      one_smul]
    apply Finset.sum_congr rfl
    intro raw _
    let T := nativeMarkedSecondLinear B anchor [] raw
    have hVec : T.toMatrix' *ᵥ p.2 = T p.2 := by
      rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    change Finsupp.single _ (Matrix.vecMulVec (T p.2) (star (T p.2))) =
      Finsupp.single _ (T.toMatrix' * Matrix.vecMulVec p.2 (star p.2) * (T.toMatrix')ᴴ)
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hVec]

/-- Keep the literal intervening windows and reserved replies around
each physical retained preparation. Each input of this chronology can
be a real, ideal, polarized, or selected encrypted word preparation. -/
noncomputable def nativeSourceWindowKetPaths (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (ψ : QState P.n)
    (kept : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1)) :
    NativeSourceKetHistory P.n windows.before.length :=
  let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let N := windows.before.length
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow (unretained N) windows.after
    (dependentChronologicalApply (NativeSourceKetHistory P.n) initial N fun i =>
      ((nativeSourceSecondKetStep i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp (kept i)).comp
        (nativeAttemptWindow (unretained i.val) (windows.before.get i).1))

/-- The complete ket chronology has precisely the original
unnormalized public density, with the actual reserved second replies
and test records inserted around every physical retained call. -/
theorem nativeSourceWindowKetPaths_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (ψ : QState P.n)
    (kept : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (D : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (hKept : ∀ i x, nativeSourceKetDensity P.n (i.val+1) (kept i x) = D i (nativeSourceKetDensity P.n i.val x)) :
    nativeSourceKetDensity P.n windows.before.length
      (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ kept) =
      nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request D := by
  let N := windows.before.length
  let second := nativeOriginalRetainedStep P windows true
  let unretainedK k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let unretainedD k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let K (i : Fin N) := ((nativeSourceSecondKetStep i.val (second i.val) (anchor i.val)).comp (kept i)).comp
    (nativeAttemptWindow (unretainedK i.val) (windows.before.get i).1)
  let R (i : Fin N) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp (D i)).comp
    (nativeAttemptWindow (unretainedD i.val) (windows.before.get i).1)
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  have hInit : nativeSourceKetDensity P.n 0 initial = Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
    simp only [nativeSourceKetDensity,initial,Finsupp.linearCombination_single,one_smul]
  change nativeSourceKetDensity P.n N
      (nativeAttemptWindow (unretainedK N) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) initial N K)) = _
  rw [nativeSourceKetDensity_window,nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (unretainedD N) windows.after
      (nativeSourceKetDensity P.n N (dependentChronologicalApply (NativeSourceKetHistory P.n) initial N K)) =
    nativeAttemptWindow (unretainedD N) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N R)
  apply congrArg (nativeAttemptWindow (unretainedD N) windows.after)
  rw [← hInit]
  apply dependentChronologicalApply_map (nativeSourceKetDensity P.n)
  intro i x
  simp only [K,R,LinearMap.comp_apply]
  let prior := nativeAttemptWindow (unretainedK i.val) (windows.before.get i).1 x
  rw [nativeSourceKetDensity_second (n := P.n) i.val (second i.val) (anchor i.val) (kept i prior),hKept i prior]
  have hPrior : nativeSourceKetDensity P.n i.val prior =
      nativeAttemptWindow (unretainedD i.val) (windows.before.get i).1 (nativeSourceKetDensity P.n i.val x) :=
    nativeSourceKetDensity_window i.val S κ L (fun j => nativeOriginalSourceStep P i.val j false)
      (fun j => nativeOriginalSourceStep P i.val j true) decode request (windows.before.get i).1 x
  rw [hPrior]

end QSampVerif.HNTest.NativeLabel
