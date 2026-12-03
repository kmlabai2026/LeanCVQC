import Theorems.Lem_QSampVerif_NativeSourcePublicFamilies
import Theorems.Lem_QSampVerif_RSPNativeUnretainedAttempt
import Theorems.Lem_QSampVerif_RSPFixedKeepWindows

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- A fixed intervening attempt keeps its original encrypted packet and
both raw reports. The first label bit stores the private test verdict
at test positions; the other bits are unused. Position in the fixed
keep pattern identifies the meaning of each history entry. -/
def nativeUnretainedPublicRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (A : RSPAttemptRequest)
    (r : NativeUnretainedAttemptRecord S κ L first second) : NativeSourcePublicRecord :=
  let packet := nativeSourceOriginalPacket S κ L first A.first r.1
  let secondRaw := List.ofFn r.2
  let win := match A with
    | .test trial => trial.acceptsReport
      (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) r.1 (A.first.fixedCode (Question.frameWidth 9)) decode)
      secondRaw
    | .prepare _ => false
  (packet.1,tup [packet.2,secondRaw],fun j => decide (j.val = 0) && win)

/-- Apply a finite native channel and update the classical record on each branch. -/
noncomputable def nativePublicRecordedChannel {n : ℕ} {R : Type*} [Fintype R]
    (op : R → Matrix (Qubits n) (Qubits n) ℂ)
    (join : R → List NativeSourcePublicRecord) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] (List NativeSourcePublicRecord →₀ Matrix (Qubits n) (Qubits n) ℂ) where
  toFun ρ := ∑ r, Finsupp.single (join r) (op r * ρ * (op r)ᴴ)
  map_add' ρ σ := by simp only [Matrix.mul_add,Matrix.add_mul,Finsupp.single_add,Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact map_smul (Finsupp.lsingle (R := ℝ) (join r)) c (op r * ρ * (op r)ᴴ)

/-- A test or surplus attempt acts at its original time. Its verdict and
measured transcript update the incoming record jointly with the native
quantum state on which all subsequent operations act. -/
noncomputable def nativeUnretainedPublicTransform {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.lsum ℝ fun history =>
    nativePublicRecordedChannel (nativeUnretainedAttempt S κ L first second (request history)).op
      (fun r => history ++ [nativeUnretainedPublicRecord S κ L first second decode (request history) r])

/-- This transition on a single known history keeps each physical
projected branch at its real, unnormalized density. -/
theorem nativeUnretainedPublicTransform_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeUnretainedPublicTransform k S κ L first second decode request (Finsupp.single history ρ) =
      ∑ r : NativeUnretainedAttemptRecord S κ L first second,
        let op := (nativeUnretainedAttempt S κ L first second (request history)).op r
        let record := nativeUnretainedPublicRecord S κ L first second decode (request history) r
        Finsupp.single (history ++ [record]) (op * ρ * opᴴ) := by
  rw [nativeUnretainedPublicTransform,Finsupp.lsum_single]
  rfl

/-- Compose the actual native interval before a retained position or
between the final retained position and the end of the fixed attempt list. -/
noncomputable def nativeAttemptWindow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (step : ℕ → V →ₗ[ℝ] V) (window : List ℕ) : V →ₗ[ℝ] V :=
  window.foldr (fun i rest => rest.comp (step i)) LinearMap.id

theorem nativeAttemptWindow_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (step : ℕ → V →ₗ[ℝ] V) (window : List ℕ) (ρ : V) :
    nativeAttemptWindow step window ρ = window.foldl (fun σ i => step i σ) ρ := by
  induction window generalizing ρ with
  | nil => rfl
  | cons i window ih => exact ih (step i ρ)

private def precomposeWindow {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (M : V →ₗ[ℝ] V) : (V →ₗ[ℝ] V') →ₗ[ℝ] (V →ₗ[ℝ] V') where
  toFun F := F.comp M
  map_add' F G := by ext ρ; rfl
  map_smul' c F := by ext ρ; rfl

/-- Retained calls are multilinear even with all original tests and
surplus preparations inserted. They also keep their full classical
records for every future verifier decision. -/
noncomputable def nativeSourceWithWindows (n : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (windows : RSPKeepWindows) (fixed : (k : ℕ) → ℕ → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k) :
    MultilinearMap ℝ (fun i : Fin windows.before.length => NativeSourcePublicState n i.val →ₗ[ℝ]
      NativeSourcePublicState n (i.val+1)) (NativeSourcePublicState n windows.before.length) :=
  (nativeAttemptWindow (fixed windows.before.length) windows.after).compMultilinearMap
    ((nativeSourcePublicChronologicalApply n ρ _).compLinearMap fun i =>
      precomposeWindow (nativeAttemptWindow (fixed i.val) (windows.before.get i).1))

theorem nativeSourceWithWindows_apply (n : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (windows : RSPKeepWindows) (fixed : (k : ℕ) → ℕ → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k)
    (retained : (i : Fin windows.before.length) → NativeSourcePublicState n i.val →ₗ[ℝ] NativeSourcePublicState n (i.val+1)) :
    nativeSourceWithWindows n ρ windows fixed retained =
      windows.after.foldl (fun state j => fixed windows.before.length j state)
        (nativeSourcePublicChronologicalApply n ρ _ (fun i =>
          (retained i).comp (nativeAttemptWindow (fixed i.val) (windows.before.get i).1))) := by
  unfold nativeSourceWithWindows
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,precomposeWindow,
    LinearMap.coe_mk,AddHom.coe_mk,nativeAttemptWindow_apply]

/-- The stopped expansion includes all intervening native attempts.
Below the cutoff an untouched retained call is ideal. After the
cutoff the original real retained instrument is kept. -/
theorem nativeSourceWithWindows_low_add_high {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (n : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (windows : RSPKeepWindows)
    (fixed : (k : ℕ) → ℕ → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k)
    (finish : NativeSourcePublicState n windows.before.length →ₗ[ℝ] Y) (d : ℕ)
    (R I : (i : Fin windows.before.length) → NativeSourcePublicState n i.val →ₗ[ℝ] NativeSourcePublicState n (i.val+1)) :
    let P := finish.compMultilinearMap (nativeSourceWithWindows n ρ windows fixed)
    let Δ (i : Fin windows.before.length) := R i - I i
    P R =
      (∑ A ∈ Finset.univ.powerset.filter (fun A => A.card < d), P (A.piecewise Δ I)) +
        ∑ A ∈ Finset.univ.powersetCard d, P (stoppedDefectInput Finset.univ A d R I Δ) := by
  intro P Δ
  have h := multilinear_low_add_stopped_high P Finset.univ d R I Δ (fun i _ => by dsimp only [Δ]; abel)
  simpa only [Finset.piecewise_univ] using h

end QSampVerif.HNTest.NativeLabel
