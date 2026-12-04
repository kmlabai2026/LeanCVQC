import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReference
import Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (v : ℕ) := 36*(3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

private theorem runCnotWord_mulVec_external {v n : ℕ} {R : Type*} [Fintype R]
    (gs : List (Fin 2 ↪ Fin n)) (Ω : Matrix R R ℂ) (φ : RegisterBasis v n → R → ℂ) :
    runAddressedCnotCipher id gs (fun a => Ω *ᵥ φ a) = fun a => Ω *ᵥ runAddressedCnotCipher id gs φ a := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g (fun a => Ω *ᵥ φ a)) =
      fun a => Ω *ᵥ runAddressedCnotCipher id gs (physicalCNOTAt g φ) a
    exact ih (physicalCNOTAt g φ)

private theorem physicalSyndromeRead_mulVec_external {v : ℕ} {R : Type*} [Fintype R]
    (Ω : Matrix R R ℂ) (φ : RegisterBasis v 78 → R → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) :
    physicalSyndromeRead (fun t => Ω *ᵥ φ t) raw a = Ω *ᵥ physicalSyndromeRead φ raw a := by
  funext r
  unfold physicalSyndromeRead Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

/-- The entire original syndrome Clifford and Fourier read acts
independently of every external original wire kept through the command. -/
theorem originalSyndromeRead_mulVec_external {v : ℕ} {R : Type*} [Fintype R]
    (Ω : Matrix R R ℂ) (φ : RegisterBasis v 78 → R → ℂ)
    (raw : SyndromeRegisters (Report v)) (a : RegisterBasis v 42) :
    physicalSyndromeRead (runSyndromeCipher (fun t => Ω *ᵥ φ t)) raw a =
      Ω *ᵥ physicalSyndromeRead (runSyndromeCipher φ) raw a := by
  rw [runSyndromeCipher_eq_word,runSyndromeCipher_eq_word,runCnotWord_mulVec_external,
    physicalSyndromeRead_mulVec_external]

/-- The original syndrome preparation intertwines every joint
external operator under its exact placed chart, preserving the
unmeasured lower packets even for a coherent reference. -/
theorem originalSyndromePrepare_intertwinesExternal {v ambient : ℕ} (place : Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ) :
    let E := ambientPacketBasis place
    let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
    let U := (1 : Matrix (Word v) (Word v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω)
    let W := nativeOriginalSyndromePrepare place
    U * W = W * V.submatrix E E := by
  intro E V U W
  apply Matrix.mulVec_injective
  funext ξ ⟨z,a,r⟩
  let B (u : RegisterBasis v 78) (s : AmbientPacketReference place) := ξ (E.symm (u,s))
  let c := nativeSyndromeRawEquiv v (bitsEquiv (Width v) z)
  have hξ : ambientPacketState place B = ξ := ambientPacketState_complete place ξ
  have hV : (V.submatrix E E) *ᵥ ξ = ambientPacketState place (fun j => Ω *ᵥ B j) := by
    have h := Matrix.submatrix_mulVec_equiv V ξ E E
    change (V.submatrix E E) *ᵥ ξ = (V *ᵥ (ξ ∘ E.symm)) ∘ E at h
    rw [h]
    funext t
    change (V *ᵥ (ξ ∘ E.symm)) (E t) = (Ω *ᵥ B (E t).1) (E t).2
    unfold V
    rw [identity_kronecker_mulVec_fiber]
    rfl
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hV]
  have hL : (U *ᵥ (W *ᵥ ξ)) (z,a,r) = (Ω *ᵥ fun s => (W *ᵥ ξ) (z,a,s)) r := by
    unfold U
    rw [identity_kronecker_mulVec_fiber,identity_kronecker_mulVec_fiber]
  rw [hL,nativeOriginalSyndromePrepare_apply]
  have hW (s : AmbientPacketReference place) :
      (W *ᵥ ξ) (z,a,s) = physicalSyndromeRead (runSyndromeCipher B) c a s := by
    rw [← hξ]
    exact nativeOriginalSyndromePrepare_apply place B (z,a,s)
  simp only [hW]
  exact (congrFun (originalSyndromeRead_mulVec_external Ω B c a) r).symm

/-- The original syndrome command spends exactly the maximally mixed
78-packet reference, carrying an arbitrary outside density on the
same 42 live packets after its Fourier read. -/
theorem originalSyndromePrepared_reference {v ambient : ℕ} (place : Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ) :
    let E := ambientPacketBasis place
    let W := nativeOriginalSyndromePrepare place
    Wᴴ * extendMeasuredReference (Width v) (liveReference (RegisterBasis v 42) Ω) * W =
      (liveReference (RegisterBasis v 78) Ω).submatrix E E := by
  intro E W
  let p : ℂ := (Fintype.card (Word v) : ℂ)⁻¹
  let q : ℂ := (Fintype.card (RegisterBasis v 42) : ℂ)⁻¹
  let U := (1 : Matrix (Word v) (Word v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω)
  let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
  have hW : Wᴴ * W = 1 := nativeOriginalSyndromePrepare_isometry place
  have hU : U * W = W * V.submatrix E E := originalSyndromePrepare_intertwinesExternal place Ω
  have hCard : (Fintype.card (RegisterBasis v 78) : ℂ)⁻¹ = p * q := by
    unfold p q
    rw [nativeOriginalSyndromeChart_card,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hScale : extendMeasuredReference (Width v) (liveReference (RegisterBasis v 42) Ω) = (p*q) • U := by
    change (p • (1 : Matrix (Word v) (Word v) ℂ)) ⊗ₖ
      ((q • (1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ)) ⊗ₖ Ω) = _
    rw [Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul,smul_smul]
  have hFull : (liveReference (RegisterBasis v 78) Ω).submatrix E E = (p*q) • V.submatrix E E := by
    change (((Fintype.card (RegisterBasis v 78) : ℂ)⁻¹ • (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ))
      ⊗ₖ Ω).submatrix E E = _
    rw [Matrix.smul_kronecker,hCard]
    rfl
  rw [hScale,hFull,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hU,← Matrix.mul_assoc,hW,Matrix.one_mul]

end QSampVerif.TriorthogonalCCZ
