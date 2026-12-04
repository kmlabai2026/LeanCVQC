import Theorems.Lem_QSampVerif_NativeSourceLocalBranchLinearity
import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

variable {before after tape : ℕ}

/-- The original raw ket's matrix can be recovered on every incoming
state by linearity of the native circuit and its protected projection. -/
noncomputable def NativeSourceLocalCall.ketLinear (T : NativeSourceLocalCall before after tape)
    (r : T.Report) : QState before →ₗ[ℂ] QState after where
  toFun := T.ket r
  map_smul' c ψ := T.ket_smul r c ψ
  map_add' ψ φ := by
    have hInput : withPacket (Steane.onRegister T.input (ψ+φ)) T.seed =
        withPacket (Steane.onRegister T.input ψ) T.seed + withPacket (Steane.onRegister T.input φ) T.seed := by
      funext x
      by_cases h : x ∘ packetWire after tape = T.seed
      · by_cases hClean : Steane.outsideZero T.input (x ∘ coreWire after tape) <;>
          simp [withPacket,Steane.onRegister,h,hClean]
      · simp [withPacket,h]
    funext x
    change T.ket r (ψ+φ) x = T.ket r ψ x + T.ket r φ x
    rw [T.ket_apply,T.ket_apply,T.ket_apply,hInput,← nativeCircuitLinear_apply,map_add]
    simp only [nativeCircuitLinear_apply,markedHistoryFiber,Pi.add_apply]
    split <;> simp

/-- The same actual outcome can be read as a ket transition or a
density transition, using the raw tape to supply its public record. -/
noncomputable def NativeSourceLocalCall.publicKetStep {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log) :
    ((Log × QState before) →₀ ℝ) →ₗ[ℝ] ((Log × QState after) →₀ ℝ) :=
  letI := T.finiteReport
  Finsupp.linearCombination ℝ fun p => ∑ r : T.Report, Finsupp.single (write p.1 r,T.ket r p.2) 1

noncomputable def NativeSourceLocalCall.publicDensityStep {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log) :
    (Log →₀ Matrix (Qubits before) (Qubits before) ℂ) →ₗ[ℝ]
      (Log →₀ Matrix (Qubits after) (Qubits after) ℂ) :=
  letI := T.finiteReport
  Finsupp.lsum ℝ fun history =>
    ∑ r : T.Report,
      let M := (T.ketLinear r).toMatrix'
      (Finsupp.lsingle (R := ℝ) (write history r)).comp
        ((mulRightLinearMap (Qubits after) ℝ Mᴴ).comp (mulLeftLinearMap (Qubits before) ℝ M))

/-- Unnormalized pure branches can be summed before or after passing
to any one public-record density block. -/
noncomputable def nativeRecordedKetDensity {Log : Type*} (n : ℕ) :
    ((Log × QState n) →₀ ℝ) →ₗ[ℝ] (Log →₀ Matrix (Qubits n) (Qubits n) ℂ) :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single p.1 (Matrix.vecMulVec p.2 (star p.2))

theorem NativeSourceLocalCall.publicDensityStep_ketDensity {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log)
    (x : (Log × QState before) →₀ ℝ) :
    nativeRecordedKetDensity after (T.publicKetStep write x) =
      T.publicDensityStep write (nativeRecordedKetDensity before x) := by
  let _ := T.finiteReport
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [NativeSourceLocalCall.publicKetStep,NativeSourceLocalCall.publicDensityStep,nativeRecordedKetDensity,
      Finsupp.linearCombination_single,Finsupp.lsum_single,map_smul,map_sum,one_smul,
      LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply]
    apply congrArg (fun y : Log →₀ Matrix (Qubits after) (Qubits after) ℂ => c • y)
    apply Finset.sum_congr rfl
    intro r _
    let M := (T.ketLinear r).toMatrix'
    have hKet : M *ᵥ p.2 = T.ket r p.2 := by rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']; rfl
    change Finsupp.single (write p.1 r) (Matrix.vecMulVec (T.ket r p.2) (star (T.ket r p.2))) =
      Finsupp.single (write p.1 r) (M * Matrix.vecMulVec p.2 (star p.2) * Mᴴ)
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hKet]

/-- Resolve a recorded density on exact raw reports using the
original outcomes' indexing at that call. -/
theorem NativeSourceLocalCall.publicDensityStep_single {Log R : Type*} [Fintype R]
    (T : NativeSourceLocalCall before after tape) (e : R ≃ T.Report)
    (write : Log → T.Report → Log) (history : Log) (ψ : QState before) :
    T.publicDensityStep write (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ r : R, let φ := T.ket (e r) ψ
        Finsupp.single (write history (e r)) (Matrix.vecMulVec φ (star φ)) := by
  let _ := T.finiteReport
  have h := T.publicDensityStep_ketDensity write (Finsupp.single (history,ψ) 1)
  simp only [nativeRecordedKetDensity,NativeSourceLocalCall.publicKetStep,Finsupp.linearCombination_single,
    one_smul,map_sum] at h
  rw [← h]
  exact (Equiv.sum_comp e (fun r => Finsupp.single (write history r)
    (Matrix.vecMulVec (T.ket r ψ) (star (T.ket r ψ))))).symm

/-- Move a fixed private coin weight outside the original complete
raw sum whenever its exact report and dyad match the physical call. -/
theorem NativeSourceLocalCall.publicDensityStep_weighted {Log R : Type*} [Fintype R]
    (T : NativeSourceLocalCall before after tape) (e : R ≃ T.Report)
    (write : Log → T.Report → Log) (history : Log) (ψ : QState before)
    (weight : ℝ) (key : R → Log) (ket : R → QState after)
    (hKey : ∀ r, key r = write history (e r))
    (hKet : ∀ r, Matrix.vecMulVec (ket r) (star (ket r)) =
      weight • Matrix.vecMulVec (T.ket (e r) ψ) (star (T.ket (e r) ψ))) :
    (∑ r, Finsupp.single (key r) (Matrix.vecMulVec (ket r) (star (ket r)))) =
      weight • T.publicDensityStep write (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) := by
  rw [T.publicDensityStep_single e write history ψ,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hKey r,hKet r]
  exact map_smul (Finsupp.lsingle (R := ℝ) (write history (e r))) _ _

end QSampVerif.HNTest.NativeLabel
