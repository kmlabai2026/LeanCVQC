import Theorems.Lem_QSampVerif_NativeSourceWindowChoiceAverage
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

/-- The complete guarded comparison averages each physical tape
only after evaluating its unnormalized public density. The independent
coins need no longer occur inside the raw reply amplitudes. -/
theorem nativeSourceOriginalWindows_independentAdvice
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (kept : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (A : Fin windows.before.length → Type*) [∀ i, Fintype (A i)] {B : Type*} [Fintype B]
    (weight : ∀ i, A i → ℝ) (tailWeight : B → ℝ)
    (call : ∀ i, A i → NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (tail : B → NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] NativeSourcePublicState P.n windows.before.length) :
    let N := windows.before.length
    let fixed k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
      (nativeOriginalSourceStep P k j true) decode (request j)
    let initial : NativeSourcePublicState P.n 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
    (∀ i : Fin N, ((nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
      (kept i)).comp (nativeAttemptWindow (fixed i.val) (windows.before.get i).1) = ∑ a, weight i a • call i a) →
    nativeAttemptWindow (fixed N) windows.after = ∑ b, tailWeight b • tail b →
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request kept =
      ∑ advice : ∀ i, A i, ∑ b : B, ((∏ i, weight i (advice i))*tailWeight b) •
        tail b (dependentChronologicalApply (NativeSourcePublicState P.n) initial N (fun i => call i (advice i))) := by
  intro N fixed initial hCall hTail
  let K (i : Fin N) := ((nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)).comp
    (kept i)).comp (nativeAttemptWindow (fixed i.val) (windows.before.get i).1)
  rw [nativeSourceOriginalWindows_apply]
  change nativeAttemptWindow (fixed N) windows.after (dependentChronologicalApply (NativeSourcePublicState P.n) initial N K) = _
  rw [show K = _ from funext hCall,dependentChronologicalApply_independentChoices,map_sum]
  apply Finset.sum_congr rfl
  intro advice _
  rw [map_smul,hTail,LinearMap.sum_apply,Finset.smul_sum]
  simp only [LinearMap.smul_apply,smul_smul]
  rfl

/-- Condition an intervening original test or surplus attempt on its
fixed ciphertext coins. Both raw replies remain inside the channel. -/
noncomputable def nativeSourceFixedUnretainedDensity {S : QFHEScheme} {n κ L bits : ℕ} (k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (cipher : RSPAttemptCipherCoins S κ L) : NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.lsum ℝ fun history =>
    let A := request history
    let msg := rspAttemptFirstPacket A (rspAttemptCoinsFromSections setup cipher)
    let op (raw : Qubits first.outW.length × Qubits next.outW.length) :=
      answerOperator next A.secondMessage raw.2 * answerOperator first msg raw.1
    let key (raw : Qubits first.outW.length × Qubits next.outW.length) :=
      history ++ [nativeUnretainedPublicRecord S κ L first next decode A ((cipher.1,cipher.2,raw.1),raw.2)]
    nativePublicRecordedChannel op key

theorem nativeSourceFixedUnretainedDensity_single {S : QFHEScheme} {n κ L bits : ℕ} (k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits)
    (cipher : RSPAttemptCipherCoins S κ L) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let A := request history
    nativeSourceFixedUnretainedDensity k first next decode request setup cipher (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits next.outW.length,
        let φ := nativeSourceFixedAttemptKet first next (rspAttemptFirstPacket A (rspAttemptCoinsFromSections setup cipher))
          A.secondMessage (u,v) ψ
        Finsupp.single (history ++ [nativeUnretainedPublicRecord S κ L first next decode A ((cipher.1,cipher.2,u),v)])
          (Matrix.vecMulVec φ (star φ)) := by
  intro A
  rw [nativeSourceFixedUnretainedDensity,Finsupp.lsum_single]
  simp only [nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,← Matrix.mulVec_mulVec,answerOperator_apply]
  rfl

theorem nativeSourceUnretained_density_fixedAdvice {n bits : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (setup : RSPAttemptSetupCoins bits) (ψ : QState (nativeSourceWidth n k)) :
    let x := Finsupp.single history (Matrix.vecMulVec ψ (star ψ))
    nativeUnretainedPublicTransform k S κ L first next decode request x =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
        nativeSourceFixedUnretainedDensity k first next decode request setup cipher x := by
  intro x
  simp only [x,nativeSourceFixedUnretainedDensity_single]
  exact nativeSourceRealWindow_unretained_fixedCipher k S κ L first next decode request history setup ψ

theorem nativeSourceCipherWeight_sandwich {I J : Type*} [Fintype J] (w : ℝ) (hw : 0 ≤ w)
    (M : Matrix I J ℂ) (ρ : Matrix J J ℂ) :
    ((Real.sqrt w : ℂ) • M) * ρ * ((Real.sqrt w : ℂ) • M)ᴴ = w • (M * ρ * Mᴴ) := by
  have hc : (Real.sqrt w : ℂ) * star (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [show star (Real.sqrt w : ℂ) = (Real.sqrt w : ℂ) by simp,
      ← Complex.ofReal_mul,Real.mul_self_sqrt hw]
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

/-- The exact coin separation for the original unretained channel is
linear on the full incoming density, with either tests or surplus
preparations selected by the original request. -/
theorem nativeSourceUnretained_fixedAdvice {n bits : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (setup : RSPAttemptSetupCoins bits) :
    nativeUnretainedPublicTransform k S κ L first next decode request =
      ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L •
        nativeSourceFixedUnretainedDensity k first next decode request setup cipher := by
  apply Finsupp.lhom_ext
  intro history ρ
  rw [nativeUnretainedPublicTransform_single]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,nativeSourceFixedUnretainedDensity,Finsupp.lsum_single,
    nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk]
  let A := request history
  let R := RSPAttemptCipherCoins S κ L × (Qubits first.outW.length × Qubits next.outW.length)
  let e : R ≃ NativeUnretainedAttemptRecord S κ L first next := {
    toFun := fun z => ((z.1.1,z.1.2,z.2.1),z.2.2)
    invFun := fun z => ((z.1.1,z.1.2.1),(z.1.2.2,z.2))
    left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_,_⟩,_⟩; rfl }
  rw [← e.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cipher _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let r := e (cipher,raw)
  let msg := rspAttemptFirstPacket A (rspAttemptCoinsFromSections setup cipher)
  let K := answerOperator next A.secondMessage raw.2 * answerOperator first msg raw.1
  let M := (nativeUnretainedAttempt S κ L first next A).op r
  let key := history ++ [nativeUnretainedPublicRecord S κ L first next decode A r]
  let c := nativeSourceCipherWeight S κ L
  have hM : M = (Real.sqrt c : ℂ) • K := by
    apply Matrix.mulVec_injective
    funext ψ
    rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,answerOperator_apply,answerOperator_apply]
    change _ = (Real.sqrt c : ℂ) • nativeSourceFixedAttemptKet first next msg A.secondMessage (raw.1,raw.2) ψ
    rw [nativeUnretainedAttempt_mulVec]
    exact nativeSourceCompiledAttempt_fixedCipher S κ L first next A.first A.secondMessage r.1 raw.2 ψ
  change Finsupp.single key (M * ρ * Mᴴ) = c • Finsupp.single key (K * ρ * Kᴴ)
  rw [hM,nativeSourceCipherWeight_sandwich c (by unfold c nativeSourceCipherWeight; positivity)]
  exact map_smul (Finsupp.lsingle (R := ℝ) key) c (K * ρ * Kᴴ)

end QSampVerif.HNTest.NativeLabel
