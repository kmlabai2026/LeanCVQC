import Theorems.Lem_QSampVerif_NativeFourOriginalMixedResource
import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

private theorem nativeFourBasisRotate_adjoint {w a b : ℕ} (e : Word w ≃+ Word a × Word b) :
    (basisRotate e)ᴴ = basisRotate e := by
  rw [basisRotate,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,wordHadamard_adjoint]

private theorem nativeFourBasisRotate_unitary {w a b : ℕ} (e : Word w ≃+ Word a × Word b) :
    basisRotate e * (basisRotate e)ᴴ = 1 := by
  rw [nativeFourBasisRotate_adjoint,basisRotate_sq]

/-- The survivor is returned to its original physical frame on the same wire. -/
noncomputable def nativeFourOutputRotate {n : ℕ} (pattern : Fin n → Bool)
    (S : Type*) [DecidableEq S] : Matrix (Word n × S) (Word n × S) ℂ :=
  basisRotate (publicFrameSplit pattern) ⊗ₖ (1 : Matrix S S ℂ)

private theorem nativeFourOutputRotate_apply {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Word n × S → ℂ) (x : Word n) (a : S) :
    (nativeFourOutputRotate pattern S *ᵥ ρ) (x,a) =
      mixedSingleWalsh (publicFrameSplit pattern) (fun y => ρ (y,a)) x := by
  let M := basisRotate (publicFrameSplit pattern)
  change (∑ y : Word n × S, M x y.1 * (1 : Matrix S S ℂ) a y.2 * ρ y) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]
  exact productSplit_word (publicFrameSplit pattern) (fun y => ρ (y,a)) x

private theorem nativeFourOutputRotate_pad {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (p : Key n) (ψ : Word n → ℂ) (aux : S → ℂ) :
    nativeFourOutputRotate pattern S *ᵥ rootPad p
      (fun x : Word n × S => mixedSingleWalsh (publicFrameSplit pattern) ψ x.1 * aux x.2) =
    framePadSign pattern p • rootPad (measurementPadEquiv pattern p)
      (fun x : Word n × S => ψ x.1 * aux x.2) := by
  funext ⟨x,a⟩
  rw [nativeFourOutputRotate_apply]
  let rotated := mixedSingleWalsh (publicFrameSplit pattern) ψ
  have h : (fun y => rootPad p (fun t : Word n × S => rotated t.1 * aux t.2) (y,a)) =
      aux a • (wordPadMatrix p *ᵥ rotated) := by
    funext y
    simp only [rootPad,wordPadMatrix_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change mixedSingleWalsh (publicFrameSplit pattern)
    (fun y => rootPad p (fun t : Word n × S => rotated t.1 * aux t.2) (y,a)) x = _
  rw [h,mixedSingleWalsh_smul,mixedSingleWalsh_wordPad,publicFrameMaskSwap_eq_measurementPadEquiv,
    mixedSingleWalsh_involutive]
  simp only [Pi.smul_apply,smul_eq_mul,wordPadMatrix_apply,rootPad]
  ring

/-- The clear physical survivor of one original mixed-basis Four node. -/
noncomputable def nativeFourMixedClearBody {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (bad : Fin 4 → Bool) (children : Fin 4 → Word n → ℂ)
    (q : Key (3*n)) (r : Reports n) : Word n → ℂ :=
  mixedSingleWalsh (publicFrameSplit pattern)
    (framedNode V s (measuredPaulisOfReport q) bad
      (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r)

/-- The accepted plaintext refinements contract the joint child mass. -/
theorem nativeFourMixedClearBody_weight_le {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool) (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c)
    (q : Key (3*n)) :
    (∑ r : Reports n, vectorWeight (nativeFourMixedClearBody pattern V s bad children q r)) ≤
      ∏ j : Fin 4, vectorWeight (children j) := by
  simp only [nativeFourMixedClearBody,mixedSingleWalsh_weight]
  simpa only [mixedSingleWalsh_weight] using framedNode_weight_le V s hs (measuredPaulisOfReport q) bad _ hClean

/-- The corrected clear survivor has its prescribed physical direction
whenever the support recursion marks the parent as clean. -/
theorem nativeFourMixedClearBody_clean {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (Word n)) (s : ℂ) (bad : Fin 4 → Bool) (children : Fin 4 → Word n → ℂ)
    (hBad : parentBad bad = false) (q : Key (3*n)) (r : Reports n) :
    ∃ c : ℂ, nativeFourMixedClearBody pattern V s bad children q r =
      fun x => mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) x * c := by
  let c := acceptedNodeScalar V s (measuredPaulisOfReport q) bad
    (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r
  refine ⟨c,?_⟩
  have h : (fun x => cssAmplitudes V s x * c) = c • cssAmplitudes V s := by
    funext x
    exact mul_comm _ _
  simp only [nativeFourMixedClearBody,framedNode,hBad,Bool.false_eq_true,↓reduceIte]
  rw [h,mixedSingleWalsh_smul]
  funext x
  exact mul_comm _ _

/-- The arbitrary native response coefficient after absorbing the byproduct
and returning the live output to the literal original physical frame. -/
noncomputable def nativeFourMixedResidual {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n))
    (msg : Str) (G : Matrix (Qubits ambient) (Copies n × S) ℂ) (bad : Fin 4 → Bool)
    (raw : Qubits step.outW.length) (q : Key (3*n)) : Matrix (Qubits ambient) (Word n × S) ℂ :=
  nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg
    (G * nativeFourMixedInputRotate pattern S * (commonNodeTransport n S)ᴴ) raw q) *
    nativeFourOutputRotate pattern S

/-- Exact accepted original Four Kraus expansion with the original live
survivor key and raw reply. The public frame correction resides in the
rectangular native residual on the unchanged prover workspace. -/
theorem nativeFourOriginalMixedResponse_physical_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (Copies n × S) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (p : Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let seed (pad : Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
    let valid (r : Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n, if valid r then
      amplitudeDensity (nativeFourMixedResidual pattern step select msg G bad raw q *ᵥ
        rootPad p (fun x : Word n × S => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2))
      else 0 := by
  intro seed valid
  refine (nativeFourOriginalMixedResponse_framed_twirl pattern step select msg raw G V s hs bad children aux p
    hClean).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  split
  · let ψ := framedNode V s (measuredPaulisOfReport q) bad
      (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r
    let N := nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg
      (G * nativeFourMixedInputRotate pattern S * (commonNodeTransport n S)ᴴ) raw q)
    let old := rootPad (measurementPadEquiv pattern p) (fun x : Word n × S => ψ x.1 * aux x.2)
    let physical := rootPad p (fun x : Word n × S => mixedSingleWalsh (publicFrameSplit pattern) ψ x.1 * aux x.2)
    change amplitudeDensity (N *ᵥ old) = amplitudeDensity ((N * nativeFourOutputRotate pattern S) *ᵥ physical)
    rw [← Matrix.mulVec_mulVec,nativeFourOutputRotate_pad pattern p ψ aux,Matrix.mulVec_smul,
      framePadSign,amplitudeDensity_sign]
  · rfl

/-- All original raw and Pauli suffixes preserve the incoming outer reference
mass after the final survivor is returned to its original physical frame. -/
theorem nativeFourOriginalMixedResponse_reference {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n))
    (msg : Str) (G : Matrix (Qubits ambient) (Copies n × S) ℂ) (bad : Fin 4 → Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*n),
      refMass (liveReference (Word n) Ω) (nativeFourMixedResidual pattern step select msg G bad raw q)) =
      refMass (liveReference (Copies n) Ω) G := by
  let U := basisRotate (publicFrameSplit pattern)
  let B := measurementBank (fun _ : Fin 4 => U)
  let R := nativeFourMixedInputRotate pattern S
  let W := commonNodeTransport n S
  have hU : U * Uᴴ = 1 := nativeFourBasisRotate_unitary (publicFrameSplit pattern)
  have hB : B * Bᴴ = 1 := by
    change measurementBank (fun _ : Fin 4 => U) * (measurementBank (fun _ : Fin 4 => U))ᴴ = 1
    rw [measurementBank_adjoint,measurementBank_mul]
    have hOne : (fun _ : Fin 4 => U * Uᴴ) = fun _ : Fin 4 => (1 : Matrix (Word n) (Word n) ℂ) := by
      funext j
      exact hU
    rw [hOne,measurementBank_id]
  have hIn : refMass (liveReference (Copies n) Ω) (G * R) = refMass (liveReference (Copies n) Ω) G :=
    corrected_reference_mass Ω G B hB
  let K (raw : Qubits step.outW.length) (q : Key (3*n)) :=
    nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg (G * R * Wᴴ) raw q)
  have hOut (raw : Qubits step.outW.length) (q : Key (3*n)) :
      refMass (liveReference (Word n) Ω) (nativeFourMixedResidual pattern step select msg G bad raw q) =
        refMass (liveReference (Word n) Ω) (K raw q) :=
    corrected_reference_mass Ω (K raw q) U hU
  simp only [hOut]
  exact (nativeFourOriginalResponse_reference step select msg bad (G * R) Ω).trans hIn

end QSampVerif.Distillation
