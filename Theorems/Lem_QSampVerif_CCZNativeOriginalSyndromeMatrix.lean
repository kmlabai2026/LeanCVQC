import Theorems.Lem_QSampVerif_CCZNativeOriginalStaticReadout
import Theorems.Lem_QSampVerif_TriorthogonalNativeSyndromeFourier
import Theorems.Lem_QSampVerif_NativePacketDirectResponse

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 36*(3*7^v)
private abbrev Wires (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

private def nativeOriginalSyndromeReadLabels (v : ℕ) (R : Type*) :
    (RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v))) × R ≃
      NativeMeasuredWord (Width v) × (RegisterBasis v 42 × R) where
  toFun x := ((bitsEquiv _).symm ((nativeSyndromeRawEquiv v).symm (x.1.2.2,x.1.2.1)),x.1.1,x.2)
  invFun x := let q := nativeSyndromeRawEquiv v (bitsEquiv _ x.1); ((x.2.1,q.2,q.1),x.2.2)
  left_inv x := by rcases x with ⟨⟨a,b,c⟩,d⟩; simp only [Equiv.apply_symm_apply]
  right_inv x := by rcases x with ⟨a,b,c⟩; simp only [Prod.eta,Equiv.symm_apply_apply]

/-- The 36 authenticated measured packets, the 42 retained data
packets and all outside physical ports of the original syndrome cut. -/
noncomputable def nativeOriginalSyndromeChart {v ambient : ℕ} (place : Wires v ambient) :
    Qubits ambient ≃ NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place) :=
  (ambientPacketBasis place).trans
    (((syndromeRegisterBasis (Report v)).prodCongr (Equiv.refl _)).trans
      (nativeOriginalSyndromeReadLabels v (AmbientPacketReference place)))

/-- The complete original syndrome register consists of the 36
measured packet words and the 42 carried data packets. -/
theorem nativeOriginalSyndromeChart_card (v : ℕ) :
    Fintype.card (RegisterBasis v 78) =
      Fintype.card (NativeMeasuredWord (Width v)) * Fintype.card (RegisterBasis v 42) := by
  let E := ((syndromeRegisterBasis (Report v)).prodCongr (Equiv.refl Unit)).trans
    (nativeOriginalSyndromeReadLabels v Unit)
  have h := Fintype.card_congr E
  simpa only [Fintype.card_prod,Fintype.card_unit,mul_one] using h

/-- The measured coordinates are exactly the scheduled original native
syndrome response, including its X-then-Z wire order. -/
theorem nativeOriginalSyndromeChart_reply {v ambient : ℕ} (place : Wires v ambient) (x : Qubits ambient) :
    bitsEquiv (Width v) (nativeOriginalSyndromeChart place x).1 =
      evalReport (nativeSyndromeEval place) (Width v) x := by
  let a := (syndromeRegisterBasis (Report v)) (ambientPacketBasis place x).1
  change bitsEquiv (Width v) ((bitsEquiv (Width v)).symm ((nativeSyndromeRawEquiv v).symm (a.2.2,a.2.1))) = _
  rw [Equiv.apply_symm_apply]
  apply (nativeSyndromeRawEquiv v).injective
  rw [Equiv.apply_symm_apply]
  exact (nativeSyndromeEval_rawPackets place x).symm

private def syndromePreparationStep {v ambient : ℕ} (place : Wires v ambient) : RoundStep ambient :=
  ⟨[],(nativeSyndromeEval place).circ,[]⟩

/-- The literal syndrome Clifford followed by the original ordered read
chart. It is defined independently of an adversarial workspace width. -/
noncomputable def nativeOriginalSyndromePrepare {v ambient : ℕ} (place : Wires v ambient) :
    Matrix (NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place)) (Qubits ambient) ℂ :=
  ((syndromePreparationStep place).responseMatrix []).submatrix (nativeOriginalSyndromeChart place).symm id

theorem nativeOriginalSyndromePrepare_isometry {v ambient : ℕ} (place : Wires v ambient) :
    (nativeOriginalSyndromePrepare place)ᴴ * nativeOriginalSyndromePrepare place = 1 := by
  let M := (syndromePreparationStep place).responseMatrix []
  let e := nativeOriginalSyndromeChart place
  change (M.submatrix e.symm (Equiv.refl _))ᴴ * M.submatrix e.symm (Equiv.refl _) = _
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  exact (syndromePreparationStep place).responseMatrix_unitary []

/-- The common physical matrix at the original syndrome cut applies
the exact native CNOT and X/Z measurement amplitude to arbitrary
entanglement in the data and outside ports. -/
theorem nativeOriginalSyndromePrepare_apply {v ambient : ℕ} (place : Wires v ambient)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ)
    (x : NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place)) :
    (nativeOriginalSyndromePrepare place *ᵥ ambientPacketState place φ) x =
      physicalSyndromeRead (runSyndromeCipher φ) (nativeSyndromeRawEquiv v (bitsEquiv (Width v) x.1)) x.2.1 x.2.2 := by
  let M := (syndromePreparationStep place).responseMatrix []
  let E := nativeOriginalSyndromeChart place
  let y := E.symm x
  change (M *ᵥ ambientPacketState place φ) y = _
  rw [RoundStep.responseMatrix_mulVec]
  change runLayered (nativeSyndromeEval place).circ (loadX [] (padEnc []) (ambientPacketState place φ)) y = _
  have hLoad : loadX [] (padEnc []) (ambientPacketState place φ) = ambientPacketState place φ := by
    unfold loadX
    have hMask (j : Fin ambient) : xmask [] (padEnc []) j = false := rfl
    simp only [hMask,Bool.xor_false]
  refine (congrArg (fun ψ : QState ambient => runLayered (nativeSyndromeEval place).circ ψ y) hLoad).trans ?_
  refine (nativeSyndromeEval_run place φ y).trans ?_
  have hCoord := E.apply_symm_apply x
  let a := (syndromeRegisterBasis (Report v)) (ambientPacketBasis place y).1
  change ((bitsEquiv (Width v)).symm ((nativeSyndromeRawEquiv v).symm (a.2.2,a.2.1)),a.1,(ambientPacketBasis place y).2) =
    x at hCoord
  have hData := congrArg (fun z : NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place) => z.2.1) hCoord
  have hRef := congrArg (fun z : NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place) => z.2.2) hCoord
  have hWord := congrArg (fun z : NativeMeasuredWord (Width v) × (RegisterBasis v 42 × AmbientPacketReference place) =>
    nativeSyndromeRawEquiv v (bitsEquiv (Width v) z.1)) hCoord
  simp only [Equiv.apply_symm_apply] at hWord
  change physicalSyndromeRead (runSyndromeCipher φ) (a.2.2,a.2.1) a.1 (ambientPacketBasis place y).2 = _
  rw [hWord,hData,hRef]

/-- The arbitrary prover's complete literal syndrome reply has the
same ciphertext operator after the original public Clifford is moved
to the measured-data chart. -/
theorem nativeOriginalSyndromeResponse_factor {v ambient n : ℕ} (place : Wires v ambient)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (ψ : QState ambient) :
    let W := nativeOriginalSyndromePrepare place
    let K := answerOperator step msg raw
    K *ᵥ (G *ᵥ ψ) = (K * G * Wᴴ) *ᵥ (W *ᵥ ψ) := by
  intro W K
  have hW : Wᴴ * W = 1 := nativeOriginalSyndromePrepare_isometry place
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,show K*G*Wᴴ*W = K*G by
    rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]]

end QSampVerif.TriorthogonalCCZ
