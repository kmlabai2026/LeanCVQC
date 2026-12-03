import Theorems.Lem_QSampVerif_NativePacketPauliTwirl
import Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices
import Theorems.Lem_QSampVerif_CCZNativeLoadedTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTranscript
import Theorems.Lem_QSampVerif_CCZNativeLoadedBudget
import Theorems.Lem_QSampVerif_CCZNativePlacedPadTransport

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open scoped Matrix Kronecker Classical
attribute [local irreducible] protocolScale

private abbrev TargetBellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev TargetBellWord (v : ℕ) := NativeMeasuredWord (TargetBellWidth v)

/-- The actual ordinary H callback reads the two original clipped packet
words. The Pauli chart flattens precisely that same Bell record. -/
def targetHadamardNativeSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : TargetBellWord v :=
  let bits := (List.ofFn raw).take cap
  packBellWords v 1 (fun _ => nativeBellRawPair (pairs := 1) (fun j => bits.getD j.val false) 0)

theorem targetHadamardNativeSelector_accept {reports : ℕ} (v cap : ℕ) (raw : Qubits reports)
    (π : Equiv.Perm (Positions v)) (input first : Pad (Positions v)) (b : BellLabel) :
    targetHadamardNativeSelector v cap raw + (physicalBellWordPad v 1 (fun _ => input) (fun _ => first)).1 ∈
      strictBellWords v 1 π (fun _ => b) ↔
    decodeBell v π input first
      (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0) = some b := by
  unfold targetHadamardNativeSelector
  rw [physicalBellWordPad_accept,decodeBellPairs_eq_some]
  exact ⟨fun h => h 0,fun h _ => h⟩

/-- The actual arbitrary prover step at an ordinary H cut has an exact
Pauli diagonal after the two original consumed pads are reindexed. The
acceptance test is the literal strict H decoder on the original bytes. -/
theorem targetHadamardNativeRaw_twirl {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (v cap : ℕ) (s : RoundStep n) (msg : Str) (raw : Qubits s.outW.length)
    (hWidth : 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length)
    (chart : TargetBellWord v × A ≃ Qubits n)
    (K : Matrix (TargetBellWord v × A) (TargetBellWord v × C) ℂ)
    (π : Equiv.Perm (Positions v)) (b : BellLabel) (τ : Matrix (TargetBellWord v × C) (TargetBellWord v × C) ℂ) :
    let W := TargetBellWord v
    let original := (physicalBellPadEquiv v 1).symm
    let report := nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0
    let accept := strictBellWords v 1 π (fun _ => b)
    let M := nativePacketRawRound s (targetHadamardNativeSelector v cap) msg chart raw * K
    let outer := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      if (if 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
          decodeBell v π ((original p).1 0) ((original p).2 0) report else none) = some b then
        let B : Matrix (Qubits n) (W × C) ℂ := outer * nativePacketInputPad p
        B * τ * Bᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W original report accept M outer
  have hc (p : W × W) :
      targetHadamardNativeSelector v cap raw + p.1 ∈ accept ↔
        decodeBell v π ((original p).1 0) ((original p).2 0) report = some b := by
    have h := targetHadamardNativeSelector_accept v cap raw π ((original p).1 0) ((original p).2 0) b
    have hp : physicalBellWordPad v 1 (fun _ => (original p).1 0) (fun _ => (original p).2 0) = p := by
      have ha : (fun _ : Fin 1 => (original p).1 0) = (original p).1 :=
        funext fun i => congrArg (original p).1 (Subsingleton.elim 0 i)
      have hb : (fun _ : Fin 1 => (original p).2 0) = (original p).2 :=
        funext fun i => congrArg (original p).2 (Subsingleton.elim 0 i)
      rw [ha,hb,← physicalBellPadEquiv_apply,Prod.eta]
      exact (physicalBellPadEquiv v 1).apply_symm_apply p
    rw [hp] at h
    exact h
  simp only [if_pos hWidth,← hc]
  exact nativePacketRawRound_originalPad_twirl s (targetHadamardNativeSelector v cap) msg chart K raw accept τ

/-- The unpadded input at the actual Bell cut, with the authenticated H
resource on the original measured endpoint and surviving endpoint. -/
noncomputable def targetHadamardPauliPlainInput {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ) :
    TargetBellWord v × (RegisterBasis v n × R) → ℂ :=
  let zero : Pad (Positions v) := ⟨0,0⟩
  preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ
    fun s : LoadedHadamardBasis v n R =>
      encodeRegister v n (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2

/-- Every low-weight accepted native H diagonal acts by the ideal logical
Hadamard in its decoded frame, with a scalar depending only on the strict
refinement. The ciphertext operation is arbitrary and acts on the full
surviving reference. -/
theorem targetHadamardNativePauli_lowWeight {R B : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ)
    (e f : Pad (Positions v)) (b : BellLabel)
    (q : TargetBellWord v × TargetBellWord v)
    (hFlip : q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f))
    (y : TargetBellWord v) (hY : y ∈ strictBellWords v 1 π (fun _ => b))
    (he : (MeasurementBasis.x.flipSupport e).card < 3^v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3^v)
    (F : (TargetBellWord v × TargetBellWord v) → Matrix B (RegisterBasis v n × R) ℂ) :
    let zero : Pad (Positions v) := ⟨0,0⟩
    let raw := (packBellWords v 1).symm (y+q.1) 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let k := Function.update (fun _ => zero) i (absorbLogicalFrame (Equiv.refl _) zero b.1 b.2)
    let φ (p : RegisterBasis v n × R) :=
      encodeRegister v n (Equiv.refl _) k (logicalHadamardAt i ψ) p.1 p.2
    retainedDecodedPauliBranch F y q *ᵥ targetHadamardPauliPlainInput v n π i ψ =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        (PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) * authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b) •
          (F q *ᵥ φ)
      else 0 := by
  intro zero raw rd k φ
  rw [nativePacketDecodedPauliBranch_apply]
  let ok := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  let α := authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b
  have hPlain :
      (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = if ok then α • φ else 0 := by
    funext c
    have hh := loadedHadamard_nativeSlice_lowWeight v n π i ψ y b e f hY he hf c.1 c.2
    by_cases hp : ok
    · rw [if_pos hp]
      change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = α * φ c
      rw [hFlip]
      have hp' : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f := hp
      simpa only [hFlip,if_pos hp',α,φ,rd,raw,k,zero] using hh
    · rw [if_neg hp,Pi.zero_apply]
      change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
      rw [hFlip]
      have hp' : ¬ (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) := hp
      simpa only [if_neg hp'] using hh
  rw [hPlain]
  by_cases hp : ok
  · have hp' : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f := hp
    simp only [if_pos hp,if_pos hp',Matrix.mulVec_smul,smul_smul,α]
  · have hp' : ¬ (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) := hp
    simp only [if_neg hp,if_neg hp',Matrix.mulVec_zero,smul_zero]

/-- The ordinary H Bell read transports the original data and resource
pads to its measured mask and exact updated live frame. This is the
same virtual frame written by the literal native H callback. -/
theorem targetHadamardNativeOriginalPad_transport {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (first second : Pad (Positions v)) (keys : RegisterKeys v n) (b : BellLabel) (T : Matrix R R ℂ) :
    let P := loadedHadamardPreparation v n i R
    let W : Matrix (TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 (Equiv.refl _) P
    let U : Matrix (TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      preparePhysicalBellRead v 1 π P
    let liveKey := Function.update keys i (absorbLogicalFrame π second b.1 b.2)
    let frame := Function.update (fun _ : Fin n => (false,false)) i b
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
    let P₀ := packetPairPadMatrix v π first second ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ T)
    let P₁ := packetBankPadMatrix π liveKey ⊗ₖ T
    let head := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => first)
    let U' : Matrix (TargetBellWord v × (RegisterBasis v n × R)) (LoadedHadamardBasis v n R) ℂ :=
      ((1 : Matrix (TargetBellWord v) (TargetBellWord v) ℂ) ⊗ₖ Fᴴ) * U
    ∃ phase : ZMod 2, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix head ⊗ₖ P₁) * U') := by
  intro P W U liveKey frame F P₀ P₁ head U'
  let rawKey := Function.update keys i second
  let Praw := packetBankPadMatrix π rawKey ⊗ₖ T
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) first).1; k.x ⬝ᵥ k.z
  let correction := ∑ j, (rawKey j).z ⬝ᵥ logicalPhysicalMask π (frame j).1
  have hNative : W * P₀ = PauliBinary.sign phase • ((wordPadMatrix head ⊗ₖ Praw) * U) :=
    nativeLoadedHadamard_clearPadMatrix_transport v n π i first second keys T
  have hKeys : (fun j => absorbLogicalFrame π (rawKey j) (frame j).1 (frame j).2) = liveKey := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [rawKey,liveKey,frame,Function.update_self]
    · simp only [rawKey,liveKey,frame,Function.update_of_ne h]
      have hz : logicalPhysicalMask π false = 0 := by
        funext a
        simp [logicalPhysicalMask,dataMask]
      simp only [absorbLogicalFrame,hz,add_zero]
  have hAbsorb := packetBankPadMatrix_absorbLogicalFrame π rawKey frame
  rw [hKeys] at hAbsorb
  have hF : Praw = PauliBinary.sign correction • (P₁ * Fᴴ) := by
    unfold Praw
    rw [hAbsorb,Matrix.smul_kronecker]
    congr 1
    unfold P₁ F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  exact ⟨phase+correction,nativePadTransport_absorbOutput W U P₀ Praw P₁ F head phase correction hNative hF⟩

/-- A high-weight ordinary H label hitting a checked trap vanishes on the
accepted raw diagonal, for any outer ciphertext continuation. -/
theorem targetHadamardNativePauli_trapZero {R B : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ)
    (e f : Pad (Positions v)) (b : BellLabel)
    (q : TargetBellWord v × TargetBellWord v)
    (hFlip : q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f))
    (y : TargetBellWord v) (hY : y ∈ strictBellWords v 1 π (fun _ => b))
    (hTrap : ¬ ((MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∧
      (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked))
    (F : (TargetBellWord v × TargetBellWord v) → Matrix B (RegisterBasis v n × R) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetHadamardPauliPlainInput v n π i ψ = 0 := by
  rw [nativePacketDecodedPauliBranch_apply]
  have hZero : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = 0 := by
    funext c
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
    rw [hFlip]
    exact hadamardLoaded_trap_zero v n π i ψ y b e f hY hTrap c
  rw [hZero,Matrix.mulVec_zero,smul_zero]

end QSampVerif
