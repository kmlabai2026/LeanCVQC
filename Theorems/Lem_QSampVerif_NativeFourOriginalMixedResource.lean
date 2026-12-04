import Theorems.Lem_QSampVerif_NativeFourOriginalResourceNode
import Theorems.Lem_QSampVerif_NativeFourOriginalMixedKey

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- The public physical frame change on the four exact original
children. The entire reference register passes through unchanged. -/
noncomputable def nativeFourMixedInputRotate {n : ℕ} (pattern : Fin n → Bool)
    (S : Type*) [DecidableEq S] : Matrix (Copies n × S) (Copies n × S) ℂ :=
  measurementBank (fun _ => basisRotate (publicFrameSplit pattern)) ⊗ₖ (1 : Matrix S S ℂ)

private theorem nativeFourMeasurementBank_id (n : ℕ) :
    measurementBank (fun _ : Fin 4 => (1 : Matrix (Word n) (Word n) ℂ)) = 1 := by
  ext x y
  change (∏ j : Fin 4, (1 : Matrix (Word n) (Word n) ℂ) (x j) (y j)) = (1 : Matrix (Copies n) (Copies n) ℂ) x y
  simp only [Matrix.one_apply,Finset.prod_ite_zero,Finset.prod_const_one,Finset.mem_univ]
  exact if_congr (show (∀ j, True → x j = y j) ↔ x = y from
    ⟨fun h => funext fun j => h j trivial,fun h j _ => congrFun h j⟩) rfl rfl

theorem nativeFourMixedInputRotate_sq {n : ℕ} (pattern : Fin n → Bool) (S : Type*) [Fintype S] [DecidableEq S] :
    nativeFourMixedInputRotate pattern S * nativeFourMixedInputRotate pattern S = 1 := by
  unfold nativeFourMixedInputRotate
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,measurementBank_mul]
  simp only [basisRotate_sq,nativeFourMeasurementBank_id,Matrix.one_kronecker_one]

private theorem nativeFourMixedInputRotate_apply {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Copies n × S → ℂ) (x : Copies n) (s : S) :
    (nativeFourMixedInputRotate pattern S *ᵥ ρ) (x,s) =
      mixedFourWalsh (publicFrameSplit pattern) (fun y => ρ (y,s)) x := by
  let M := measurementBank (fun _ => basisRotate (publicFrameSplit pattern))
  change (∑ y : Copies n × S, M x y.1 * (1 : Matrix S S ℂ) s y.2 * ρ y) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact congrFun (measurementBank_basisRotate (publicFrameSplit pattern) (fun y => ρ (y,s))) x

private theorem nativeFourDyad_unit {A : Type*} (c : ℂ) (hc : ‖c‖ = 1) (ψ : A → ℂ) :
    amplitudeDensity (c • ψ) = amplitudeDensity ψ := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  calc
    _ = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = _ := by rw [hNorm,one_mul]

/-- Applying the public common frame preserves the original pads with
their actual mixed-basis measured bits and one unit phase. The native
raw response operator can therefore use either input chart. -/
theorem nativeFourMixedInputRotate_padded {n : ℕ} (pattern : Fin n → Bool) {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (k : Fin 4 → Key n) :
    let R := nativeFourMixedInputRotate pattern S
    let p := distillationMixedKeySplit pattern k
    let rotated := fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)
    let kCommon := (commonNodeKeySplit n).symm (measurementPadEquiv pattern p.1,p.2)
    let phase := ∏ j : Fin 4, framePadSign pattern (k j)
    R *ᵥ commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2)) =
      phase • commonNodePhysicalSeed rotated aux kCommon := by
  intro R p rotated kCommon phase
  let keys := fun j => measurementPadEquiv pattern (k j)
  have hKey : kCommon = ((fun j => (keys j).1),(fun j => (keys j).2)) :=
    (congrArg (commonNodeKeySplit n).symm (nativeFourOriginalMixedKey_split pattern k)).symm.trans
      ((commonNodeKeySplit n).symm_apply_apply _)
  rw [hKey]
  funext ⟨x,a⟩
  rw [nativeFourMixedInputRotate_apply]
  let label := fun y : Copies n => ∏ j, children j (y j)
  let masked := pauliCopies (fun j => (k j).1) (fun j => (k j).2) label
  have hScale : mixedFourWalsh (publicFrameSplit pattern) (fun y => masked y * aux a) x =
      mixedFourWalsh (publicFrameSplit pattern) masked x * aux a := by
    have h := congrFun (Matrix.mulVec_smul (measurementBank fun _ : Fin 4 => basisRotate (publicFrameSplit pattern))
      (aux a) masked) x
    rw [measurementBank_basisRotate] at h
    simp only [measurementBank_basisRotate,Pi.smul_apply,smul_eq_mul] at h
    change mixedFourWalsh (publicFrameSplit pattern) (fun y => aux a * masked y) x =
      aux a * mixedFourWalsh (publicFrameSplit pattern) masked x at h
    simpa only [mul_comm] using h
  change mixedFourWalsh (publicFrameSplit pattern) (fun y => masked y * aux a) x = _
  rw [hScale]
  have h := congrFun (mixedFourWalsh_wordPad pattern (fun j => (k j).1) (fun j => (k j).2) label) x
  change mixedFourWalsh (publicFrameSplit pattern) masked x =
    phase * pauliCopies (fun j => (publicFrameMaskSwap pattern (k j).1 (k j).2).1)
      (fun j => (publicFrameMaskSwap pattern (k j).1 (k j).2).2)
      (mixedFourWalsh (publicFrameSplit pattern) label) x at h
  simp_rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h
  have hProduct : mixedFourWalsh (publicFrameSplit pattern) label = fun y => ∏ j, rotated j (y j) := by
    funext y
    exact mixedFourWalsh_product _ children y
  rw [hProduct] at h
  rw [h]
  change (phase * pauliCopies (fun j => (keys j).1) (fun j => (keys j).2) (fun y => ∏ j, rotated j (y j)) x) * aux a = _
  simp only [commonNodePhysicalSeed,Pi.smul_apply,smul_eq_mul, mul_assoc,keys]

/-- The exact actual native Four response with original mixed physical
keys reduces to the common CSS plaintext branch and a single physical
rectangular coefficient on the same measured raw reply. -/
theorem nativeFourOriginalMixedResponse_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (Copies n × S) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ) (aux : S → ℂ) (p : Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let R := nativeFourMixedInputRotate pattern S
    let K := G * R * (commonNodeTransport n S)ᴴ
    let rotated := fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)
    let livePad := measurementPadEquiv pattern p
    let seed (pad : Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
    let valid (r : Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad livePad (fun x : Word n × S => framedNode V s (measuredPaulisOfReport q) bad rotated r x.1 * aux x.2))
      else 0 := by
  intro R K rotated livePad seed valid
  let A := answerOperator step msg raw
  let clear (pad : Key (3*n)) := commonNodePhysicalSeed rotated aux ((commonNodeKeySplit n).symm (livePad,pad))
  have hRow (pad : Key (3*n)) :
      amplitudeDensity (A *ᵥ (G *ᵥ seed pad)) = amplitudeDensity (A *ᵥ ((G * R) *ᵥ clear pad)) := by
    let k := (distillationMixedKeySplit pattern).symm (p,pad)
    let phase := ∏ j : Fin 4, framePadSign pattern (k j)
    have hNorm : ‖phase‖ = 1 := by simp only [phase,norm_prod,framePadSign_norm,Finset.prod_const_one]
    have hK : distillationMixedKeySplit pattern k = (p,pad) := (distillationMixedKeySplit pattern).apply_symm_apply (p,pad)
    have h := nativeFourMixedInputRotate_padded pattern children aux k
    dsimp only at h
    rw [hK] at h
    have hR : R *ᵥ seed pad = phase • clear pad := h
    have hInv := congrArg (R *ᵥ ·) hR
    rw [Matrix.mulVec_mulVec,nativeFourMixedInputRotate_sq pattern S,Matrix.one_mulVec,Matrix.mulVec_smul] at hInv
    have hΨ : A *ᵥ (G *ᵥ seed pad) = phase • (A *ᵥ ((G * R) *ᵥ clear pad)) := by
      conv_lhs => rw [hInv]
      rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
      simp only [Matrix.mulVec_mulVec]
    rw [hΨ,nativeFourDyad_unit phase hNorm]
  refine Eq.trans ?_ (nativeFourOriginalResponse_framed_twirl step select msg raw (G * R) V s hs bad rotated hClean aux livePad)
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro pad _
  split
  · exact hRow pad
  · rfl

end QSampVerif.Distillation
