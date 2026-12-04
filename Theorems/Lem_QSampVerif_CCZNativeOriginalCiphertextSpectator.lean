import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderJointReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCompleteDensity
import Theorems.Lem_QSampVerif_NativePacketSpectatorOperator

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderPrepareAt

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient
private abbrev Bank (v k : ℕ) := OriginalDecoderRemaining k → BellRecord v

/-- An original syndrome spectator operator passes to the same carried
register through every literal native raw and Pauli response. -/
theorem originalSyndromeResponsePauli_rightReference {v ambient n : ℕ} (place : Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ)
    (cap : ℕ) (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (q : Word v × Word v) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let E := ambientPacketBasis place
    let W := nativeOriginalSyndromePrepare place
    let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
    let T := (1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω
    nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg
        (G * V.submatrix E E * Wᴴ) raw q =
      nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg (G * Wᴴ) raw q * T := by
  intro E W V T
  have h := originalSyndromePrepare_intertwinesExternal place Ωᴴ
  dsimp only at h
  have hMove : V.submatrix E E * Wᴴ =
      Wᴴ * ((1 : Matrix (Word v) (Word v) ℂ) ⊗ₖ T) := by
    have hAdj := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using hAdj.symm
  rw [Matrix.mul_assoc G,hMove,← Matrix.mul_assoc,nativePacketResponsePauli_rightReference]

/-- The arbitrary carried operator is unaffected by every original
decoder Bell response and appears on the exact original retained chart. -/
theorem originalDecoderDirectOuter_rightReference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (F : NativePacketPathFields n) (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ)
    (Ω : Matrix Ref Ref ℂ) :
    originalDecoderDirectOuter cap F π decoded q (G * ((1 : Matrix (Bank v 0) (Bank v 0) ℂ) ⊗ₖ Ω)) =
      originalDecoderDirectOuter cap F π decoded q G * Ω := by
  let R := originalDecoderLiteralReadPath cap F π decoded
  let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
  let T (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
    (1 : Matrix (Bank v k) (Bank v k) ℂ) ⊗ₖ Ω
  let E := originalDecoderFinalBasis v Ref
  have hMove (j : ℕ) (hj : j < 11) : T j * (W j)ᴴ =
      (W j)ᴴ * ((1 : Matrix (NativeMeasuredWord (1*(3*7^v+3*7^v))) (NativeMeasuredWord (1*(3*7^v+3*7^v))) ℂ)
        ⊗ₖ T (j+1)) := by
    have h := originalDecoderPrepareAt_intertwinesReference (Equiv.refl (Positions v)) Ωᴴ j hj
    change ((1 : Matrix _ _ ℂ) ⊗ₖ ((1 : Matrix (Bank v (j+1)) (Bank v (j+1)) ℂ) ⊗ₖ Ωᴴ)) * W j =
      W j * ((1 : Matrix (Bank v j) (Bank v j) ℂ) ⊗ₖ Ωᴴ) at h
    have hAdj := congrArg Matrix.conjTranspose h
    simpa only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using hAdj.symm
  have hStep := R.fixedDirectPauliOperator_rightReference W T 0 11
    (fun j _ hj => hMove j hj) q G
  have hEnd : (T 11).submatrix E.symm E.symm = Ω := by
    ext a b
    let _ : IsEmpty (OriginalDecoderRemaining 11) :=
      ⟨fun j => (Nat.not_le_of_lt j.val.isLt j.2).elim⟩
    have hEq : (E.symm a).1 = (E.symm b).1 := Subsingleton.elim _ _
    change (1 : Matrix (Bank v 11) (Bank v 11) ℂ) (E.symm a).1 (E.symm b).1 * Ω a b = _
    rw [Matrix.one_apply,if_pos hEq,one_mul]
  change (R.fixedDirectPauliOperator W 0 11 q (G * T 0)).submatrix id E.symm =
    (R.fixedDirectPauliOperator W 0 11 q G).submatrix id E.symm * Ω
  rw [hStep,← hEnd]
  let H : Matrix (Qubits n) (OriginalDecoderBasis v Ref 11) ℂ := R.fixedDirectPauliOperator W 0 11 q G
  change (H * T 11).submatrix id E.symm = H.submatrix id E.symm * (T 11).submatrix E.symm E.symm
  exact (Matrix.submatrix_mul_equiv H (T 11) id E.symm E.symm).symm

end QSampVerif.TriorthogonalCCZ
