import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCleanOutcome

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)

abbrev OriginalDecoderPauliTape (v : ℕ) := FutureUseMasks (fun _ => Width v) 0 11

private abbrev DecoderEnd (v : ℕ) (Ref : Type*) := OriginalDecoderBasis v Ref (physicalReadPathEnd 0 11)

private def decoderEndEquiv (v : ℕ) (Ref : Type*) : DecoderEnd v Ref ≃ Ref :=
  originalDecoderFinalBasis v Ref

/-- The Pauli history read as its precise original chronological table. -/
noncomputable def originalDecoderAbsolutePauliTape {v : ℕ} (q : OriginalDecoderPauliTape v) :
    ℕ → Word v × Word v :=
  nativePacketAbsoluteWords ((futureUseMasksEquiv (fun _ => Width v) 0 11).symm q)

private theorem originalDecoderAbsolutePauliTape_roundtrip {v : ℕ} (q : OriginalDecoderPauliTape v) :
    futureUseMasksEquiv (fun _ => Width v) 0 11 (fun i => originalDecoderAbsolutePauliTape q i.val) = q := by
  have h : (fun i : Fin 11 => originalDecoderAbsolutePauliTape q i.val) =
      fun i => originalDecoderAbsolutePauliTape q (0+i.val) := by
    funext i
    rw [Nat.zero_add]
  rw [h]
  exact nativePacketAbsoluteLabels_roundtrip (fun _ => Width v) 11 q

/-- The original complete ciphertext residual on the exact unmeasured
decoder reference, after fixing its eleven native Pauli outcomes. -/
noncomputable def originalDecoderDirectOuter {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (F : NativePacketPathFields ambient) (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ) :
    Matrix (Qubits ambient) Ref ℂ :=
  let path := originalDecoderLiteralReadPath cap F π decoded
  let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
  (path.fixedDirectPauliOperator W 0 11 q G).submatrix id (decoderEndEquiv v Ref).symm

private theorem originalDecoderTerminalPad_reduce {v : ℕ} {Ref Out : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → PairPad v) (T : Matrix Ref Ref ℂ)
    (G : Matrix Out (DecoderEnd v Ref) ℂ) (ψ : DecoderEnd v Ref → ℂ) :
    G *ᵥ (originalDecoderPadMatrix π p T (physicalReadPathEnd 0 11) *ᵥ ψ) =
      (G.submatrix id (decoderEndEquiv v Ref).symm * T) *ᵥ (ψ ∘ (decoderEndEquiv v Ref).symm) := by
  let E := decoderEndEquiv v Ref
  have hp : originalDecoderPadMatrix π p T (physicalReadPathEnd 0 11) = T.submatrix E E :=
    originalDecoderPadMatrix_terminal π p T
  rw [hp,← Matrix.mulVec_mulVec]
  have h₁ := Matrix.submatrix_mulVec_equiv T ψ E E
  rw [h₁]
  have h₂ := Matrix.submatrix_mulVec_equiv G (T *ᵥ (ψ ∘ E.symm)) (Equiv.refl Out) E.symm
  change G.submatrix id E.symm *ᵥ (T *ᵥ (ψ ∘ E.symm)) =
    (G *ᵥ ((T *ᵥ (ψ ∘ E.symm)) ∘ E)) ∘ id at h₂
  rw [Function.comp_id] at h₂
  exact h₂.symm

/-- The complete physical original decoder density, averaged over
only its consumed keys, is the sum of the native clear outcome
densities with exact complete-reply outer operators and fixed original
outside pad. -/
theorem originalDecoderLiteralLayer_completeDensity {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (T : Matrix Ref Ref ℂ)
    (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let E := originalDecoderPadTape v
    let P (p : Fin 11 → PairPad v) := originalDecoderPadMatrix π p T
    let ψ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    (Fintype.card (FutureUseMasks m 0 11) : ℂ)⁻¹ • (∑ q : FutureUseMasks m 0 11,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (G *ᵥ (P (E.symm q) 0 *ᵥ ψ)))) =
      ∑ q : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape q) φ
          (originalDecoderDirectOuter cap F π decoded q G*T) := by
  intro m path E P ψ
  let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
  let U := originalDecoderPrepareAt v Ref π
  let terminal := P (fun _ => (⟨0,0⟩,⟨0,0⟩))
  have hLiteral := originalDecoderLiteralLayer_density π cap F decoded T G ψ
  dsimp only at hLiteral
  rw [hLiteral]
  have hExpand := path.directTwirledSuffix_complete_histories W U terminal 0 11 G ψ
  dsimp only at hExpand
  rw [hExpand]
  apply Finset.sum_congr rfl
  intro q _
  let raw (j : ℕ) := path.select j (path.raw j)
  let accept (j : ℕ) (_ : Word v) := path.accept j
  let Plain (t : OriginalDecoderPauliTape v) (y : FutureUseOutcomes m raw accept 0 11) :=
    loadedSuffixPlain m (OriginalDecoderBasis v Ref) U raw accept 0 11 t y ψ
  change (∑ y : FutureUseOutcomes m raw accept 0 11,
    amplitudeDensity (path.fixedDirectPauliOperator W 0 11 q G *ᵥ
      (terminal (physicalReadPathEnd 0 11) *ᵥ Plain q y))) =
    ∑ y : FutureUseOutcomes m raw accept 0 11,
      amplitudeDensity ((originalDecoderDirectOuter cap F π decoded q G*T) *ᵥ
        (Plain (futureUseMasksEquiv m 0 11 (fun j => originalDecoderAbsolutePauliTape q j.val)) y ∘
          (decoderEndEquiv v Ref).symm))
  rw [originalDecoderAbsolutePauliTape_roundtrip]
  apply Finset.sum_congr rfl
  intro y _
  have h := originalDecoderTerminalPad_reduce π (fun _ => (⟨0,0⟩,⟨0,0⟩)) T
    (path.fixedDirectPauliOperator W 0 11 q G)
    (Plain q y)
  exact congrArg amplitudeDensity h

end QSampVerif.TriorthogonalCCZ
