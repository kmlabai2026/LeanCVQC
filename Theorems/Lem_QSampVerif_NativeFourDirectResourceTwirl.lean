import Theorems.Lem_QSampVerif_NativeFourDirectResourceNode

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

private theorem resourceAmplitudeDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit,Matrix.vecMulVec_eq Unit,← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol,Matrix.replicateCol_mulVec,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def nativeFourClearWordEquiv (n : ℕ) : Reports n ≃ Word (3*n) where
  toFun := trapJoin
  invFun := trapBlock
  left_inv r := funext (trapBlock_trapJoin r)
  right_inv x := by
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]

private noncomputable def nativeFourCSSWords {n : ℕ} (V : AddSubgroup (Word n)) : Finset (Word (3*n)) :=
  Finset.univ.filter fun y => (trapBlock y) 0 ∈ V ∧ (trapBlock y) 1 ∈ cssPhaseStabilizers V ∧ (trapBlock y) 2 ∈ V

/-- For a fixed full raw reply of any prover, averaging the actual
consumed pad gives precisely the accepted CSS rows with their original
ciphertext coefficients. The survivor pad is still present and its
Pauli frame is absorbed into the same raw coefficient. -/
theorem nativeFourDirectNode_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S]
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length) (K : Matrix (Qubits ambient) (Word (3*n) × (Word n × S)) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n) :
    let W := Word (3*n)
    let input := preparedPaddedCSSNode children aux p
    let valid (r : Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if valid (trapBlock (select raw+pad.1)) then
        amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) =
    ∑ q : W × W, ∑ r : Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad p (fun x : Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2))
      else 0 := by
  intro W input valid
  let accepted := nativeFourCSSWords V
  have hMem (y : W) : y ∈ accepted ↔ valid (trapBlock y) := by
    simp only [accepted,nativeFourCSSWords,Finset.mem_filter,Finset.mem_univ,true_and,valid]
  have hTwirl := nativePacketResponse_originalPad_twirl step select msg K raw accepted (amplitudeDensity input)
  simp only [← resourceAmplitudeDensity_mulVec] at hTwirl
  have hLHS : (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) =
      (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accepted then amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) := by simp only [hMem]
  refine hLHS.trans (hTwirl.trans ?_)
  apply Finset.sum_congr rfl
  intro q _
  let A := nativePacketResponsePauli step select msg K raw q
  let value (y : W) := amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ input)
  let e := nativeFourClearWordEquiv n
  change (∑ y ∈ accepted, value y) = _
  have hFilter : (∑ y ∈ accepted, value y) = ∑ y : W, if y ∈ accepted then value y else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  rw [hFilter,← Equiv.sum_comp e (fun y => if y ∈ accepted then value y else 0)]
  apply Finset.sum_congr rfl
  intro r _
  have hGuard : e r ∈ accepted ↔ valid r := by
    rw [hMem]
    simp only [e,nativeFourClearWordEquiv,Equiv.coe_fn_mk,trapBlock_trapJoin,valid]
  by_cases hr : valid r
  · rw [if_pos (hGuard.mpr hr),if_pos hr]
    have hCoeff : retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) (e r) q =
        retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q := rfl
    change amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) (e r) q *ᵥ input) = _
    rw [hCoeff]
    exact nativeFourDirectRow_framed V s hs bad children hClean aux p q A r hr
  · rw [if_neg ((not_congr hGuard).mpr hr),if_neg hr]

end QSampVerif.Distillation
