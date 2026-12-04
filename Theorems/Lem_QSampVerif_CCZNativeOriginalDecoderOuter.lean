import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCompleteDensity

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private theorem fixedDirectReadPath_guard_irrel {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    {m : ℕ → ℕ} (F : NativePacketPathFields n)
    (select : ∀ k, Qubits (F.step k).outW.length → NativeMeasuredWord (m k))
    (lhs rhs : ∀ k, Finset (NativeMeasuredWord (m k)))
    (W : ∀ k, Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) (G : Matrix (Qubits n) (C k) ℂ) :
    (F.readPath select lhs).fixedDirectPauliOperator W k h q G =
      (F.readPath select rhs).fixedDirectPauliOperator W k h q G := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [NativePacketReadPath.fixedDirectPauliOperator,NativePacketReadPath.fixedDirectPauliOperator]
    exact ih (k+1) q.2 _

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)

private abbrev OriginalDecoderTerminal (v : ℕ) (Ref : Type*) :=
  OriginalDecoderBasis v Ref (physicalReadPathEnd 0 11)

private theorem originalDecoderFixedPauliOperator_independent {v ambient : ℕ} {Ref : Type*} [Fintype Ref]
    (cap : ℕ) (F : NativePacketPathFields ambient) (π₁ π₂ : Equiv.Perm (Positions v))
    (b₁ b₂ : Fin 11 → BellLabel) (q : OriginalDecoderPauliTape v)
    (W : ∀ k, Matrix (NativeMeasuredWord (Width v) × OriginalDecoderBasis v Ref (k+1)) (OriginalDecoderBasis v Ref k) ℂ)
    (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ) :
    (originalDecoderLiteralReadPath cap F π₁ b₁).fixedDirectPauliOperator W 0 11 q G =
      (originalDecoderLiteralReadPath cap F π₂ b₂).fixedDirectPauliOperator W 0 11 q G := by
  unfold originalDecoderLiteralReadPath
  exact fixedDirectReadPath_guard_irrel (m := fun _ => Width v) F
    (fun _ => originalDecoderBellSelector v cap) _ _ W 0 11 q G

/-- The complete original ciphertext residual depends only on the fixed
native replies and commands, never on the private permutation or the
eleven strict decoded refinements. -/
theorem originalDecoderDirectOuter_independent {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (F : NativePacketPathFields ambient) (π₁ π₂ : Equiv.Perm (Positions v))
    (b₁ b₂ : Fin 11 → BellLabel) (q : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ) :
    originalDecoderDirectOuter cap F π₁ b₁ q G = originalDecoderDirectOuter cap F π₂ b₂ q G := by
  let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
  let E : OriginalDecoderTerminal v Ref ≃ Ref := originalDecoderFinalBasis v Ref
  have h := originalDecoderFixedPauliOperator_independent cap F π₁ π₂ b₁ b₂ q W G
  exact congrArg (fun A : Matrix (Qubits ambient) (OriginalDecoderTerminal v Ref) ℂ => A.submatrix id E.symm) h

end QSampVerif.TriorthogonalCCZ
