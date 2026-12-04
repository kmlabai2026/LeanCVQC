import Theorems.Lem_QSampVerif_NativeFourDirectResourceTwirl
import Theorems.Lem_QSampVerif_DistillationHonestNodeTransport

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7600

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- An actual arbitrary native reply to a Four node, starting with
the original four independent pads. No prover workspace is assumed
to have the size of the honest resource register. -/
theorem nativeFourOriginalResponse_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (Copies n × S) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n) :
    let W := commonNodeTransport n S
    let K := G * Wᴴ
    let input (pad : Key (3*n)) := commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p,pad))
    let valid (r : Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ input pad))
      else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad p (fun x : Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2))
      else 0 := by
  intro W K input valid
  let clear := preparedPaddedCSSNode children aux p
  let A := answerOperator step msg raw
  have hPrep (pad : Key (3*n)) : W *ᵥ input pad =
      measuredPauliFrameSign pad • (nativePacketInputPad pad *ᵥ clear) := by
    rw [commonNodeTransport_splitPad children aux p pad,nativePacketInputPad_mulVec]
    rfl
  have hState (pad : Key (3*n)) :
      amplitudeDensity (A *ᵥ (G *ᵥ input pad)) = amplitudeDensity ((A * K * nativePacketInputPad pad) *ᵥ clear) := by
    have hAdj := congrArg (Wᴴ *ᵥ ·) (hPrep pad)
    rw [Matrix.mulVec_mulVec, commonNodeTransport_isometry n S,Matrix.one_mulVec,Matrix.mulVec_smul] at hAdj
    have hRaw : A *ᵥ (G *ᵥ input pad) =
        measuredPauliFrameSign pad • ((A * K * nativePacketInputPad pad) *ᵥ clear) := by
      conv_lhs => rw [hAdj]
      rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
      simp only [K,Matrix.mulVec_mulVec]
      let P := nativePacketInputPad (C := Word n × S) pad
      have hMat : A * (G * (Wᴴ * P)) = A * (G * Wᴴ) * P :=
        (congrArg (A * ·) (Matrix.mul_assoc G Wᴴ P).symm).trans (Matrix.mul_assoc A (G * Wᴴ) P).symm
      exact congrArg (fun M => measuredPauliFrameSign pad • (M *ᵥ clear)) hMat
    rw [hRaw,measuredPauliFrameSign,amplitudeDensity_sign]
  have he := nativeFourDirectNode_framed_twirl step select msg raw K V s hs bad children hClean aux p
  refine Eq.trans ?_ he
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro pad _
  split
  · exact hState pad
  · rfl

private def commonFourResourceSplit (n : ℕ) : Copies n ≃ Word (3*n) × Word n where
  toFun x := (trapJoin (Fin.tail x),x 0)
  invFun a := Fin.cons a.2 (trapBlock a.1)
  left_inv x := by
    have h : trapBlock (trapJoin (Fin.tail x)) = Fin.tail x := funext (trapBlock_trapJoin (Fin.tail x))
    change Fin.cons (x 0) (trapBlock (trapJoin (Fin.tail x))) = x
    rw [h,Fin.cons_self_tail]
  right_inv a := by
    apply Prod.ext
    · change trapJoin (trapBlock a.1) = a.1
      funext i
      change a.1 (finProdFinEquiv (finProdFinEquiv.symm i)) = a.1 i
      rw [Equiv.apply_symm_apply]
    · rfl

/-- The analytic common-frame transport is unitary on the four original
live words and leaves the entire rest of the prover reference intact. -/
theorem commonNodeTransport_nativeReference (n : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (Ω : Matrix S S ℂ) :
    nativePreparedPacketReference (commonNodeTransport n S) (liveReference (Word n) Ω) =
      liveReference (Copies n) Ω := by
  let W := commonNodeTransport n S
  let e := commonFourResourceSplit n
  have hBasis : liveBasisSplit (S := S) e = commonNodeCoordinates n S := by
    ext ⟨y,u,a⟩ <;> rfl
  have hW : W = liveTransport (S := S) e (commonNodeBank n) := by
    unfold liveTransport W commonNodeTransport
    rw [hBasis]
    exact (PEquiv.toMatrix_toPEquiv_mul (commonNodeCoordinates n S) _).symm
  have hRef : W * liveReference (Copies n) Ω * Wᴴ = extendMeasuredReference (3*n) (liveReference (Word n) Ω) := by
    rw [hW]
    exact liveTransport_reference e (commonNodeBank n) (mul_eq_one_comm.mp (commonNodeBank_isometry n)) Ω
  have hIso : Wᴴ * W = 1 := commonNodeTransport_isometry n S
  change Wᴴ * extendMeasuredReference (3*n) (liveReference (Word n) Ω) * W = _
  rw [← hRef]
  calc
    _ = (Wᴴ * W) * liveReference (Copies n) Ω * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hIso,Matrix.one_mul,Matrix.mul_one]

/-- For the original independent Four input pads, the complete exact
raw and Pauli response family spends precisely its incoming reference,
even after the survivor byproduct has been absorbed. -/
theorem nativeFourOriginalResponse_reference {n ambient : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (step : RoundStep ambient)
    (select : Qubits step.outW.length → Word (3*n)) (msg : Str) (bad : Fin 4 → Bool)
    (G : Matrix (Qubits ambient) (Copies n × S) ℂ) (Ω : Matrix S S ℂ) :
    let W := commonNodeTransport n S
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*n),
      refMass (liveReference (Word n) Ω)
        (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg (G * Wᴴ) raw q))) =
      refMass (liveReference (Copies n) Ω) G := by
  intro W
  rw [nativeFourDirectNode_reference]
  have h := commonNodeTransport_nativeReference n Ω
  change Wᴴ * extendMeasuredReference (3*n) (liveReference (Word n) Ω) * W =
    liveReference (Copies n) Ω at h
  unfold refMass
  rw [← h]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

end QSampVerif.Distillation
