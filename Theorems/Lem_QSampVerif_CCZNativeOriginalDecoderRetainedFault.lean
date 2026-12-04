import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhysicalInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOneBadRows

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

private theorem encryptBellPackets_refl_zero {v n : ℕ} {R : Type*} (ψ : (Fin n → BellRecord v) → R → ℂ) :
    encryptBellPackets v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ = ψ := by
  funext a r
  simp only [encryptBellPackets,zero_dotProduct,add_zero,sign_zero,Finset.prod_const_one,one_mul,
    rawZIndex,Equiv.coe_refl,Function.comp_id,Prod.eta]

private theorem encryptBellPackets_refl_dataFault {v n : ℕ} {R : Type*}
    (d : Fin n → Pad (Positions v)) (ψ : (Fin n → BellRecord v) → R → ℂ) :
    encryptBellPackets v n (Equiv.refl _) d (fun _ => ⟨0,0⟩) ψ = bellPairBankDataFault v n d ψ := by
  funext a r
  simp only [encryptBellPackets,bellPairBankDataFault,zero_dotProduct,add_zero,rawZIndex,Equiv.coe_refl,Function.comp_id]

/-- A fixed data Pauli in the original 42-register input becomes one
measured data-control fault and one separate retained fault. The
fresh original H packets and all external amplitudes are preserved. -/
theorem originalDecoderPackedInput_dataFault {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (d : RegisterKeys v 42)
    (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → Ref → ℂ)
    (ψ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v Ref → ℂ)
    (hInput : originalDecoderPackedInput φ = fun x => ψ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) :
    let R := originalDecoderRetainedPad (Equiv.refl _) (fun j => d j.val,fun _ => ⟨0,0⟩) (1 : Matrix Ref Ref ℂ)
    let dFirst j := d (CCZGlobalPreparationLayout.decoderHData j)
    originalDecoderPackedInput (fun a b r => applyRegisterPads (Equiv.refl _) d (fun a' => φ a' b) a r) =
      fun x => (R *ᵥ bellPairBankDataFault v 11 dFirst ψ (fun j => x.1 ⟨j,Nat.zero_le _⟩)) x.2 := by
  intro R dFirst
  have h := originalDecoderPackedInput_applyPads (Equiv.refl _) d (fun _ => (⟨0,0⟩,⟨0,0⟩)) (1 : Matrix Ref Ref ℂ) φ
  dsimp only at h
  simp only [Matrix.one_mulVec,encryptBellPackets_refl_zero,hInput] at h
  rw [h]
  funext x
  let w (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  have hX : (w ∘ Subtype.val,x.2) = x := by
    apply Prod.ext _ rfl
    funext j
    exact congrArg x.1 (Subtype.ext rfl)
  rw [← hX]
  rw [originalDecoderPadMatrix_input]
  change (R *ᵥ encryptBellPackets v 11 (Equiv.refl _) dFirst (fun _ => ⟨0,0⟩) ψ w) x.2 = _
  rw [encryptBellPackets_refl_dataFault]
  rfl

/-- A fixed joint matrix on the unmeasured decoder coordinates
commutes through every native clear Bell row and can be carried
inside the common complete-reply ciphertext residual operator. -/
theorem originalDecoderLiteralClearDensity_refMatrix {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (T : Matrix Ref Ref ℂ)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) (G : Matrix Out Ref ℂ) :
    originalDecoderLiteralClearDensity π cap F decoded q (fun w => T *ᵥ φ w) G =
      originalDecoderLiteralClearDensity π cap F decoded q φ (G*T) := by
  let m : ℕ → ℕ := fun _ => Width v
  let C := OriginalDecoderBasis v Ref
  let U := originalDecoderPrepareAt v Ref π
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  let read (a : (Fin 11 → BellRecord v) → Ref → ℂ) (y : FutureUseOutcomes m w accept 0 11) :=
    (loadedSuffixPlain m C U w accept 0 11 (futureUseMasksEquiv m 0 11 (fun j => q j)) y
      (fun x => a (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) ∘ (originalDecoderFinalBasis v Ref).symm
  change (∑ y : FutureUseOutcomes m w accept 0 11, amplitudeDensity (G *ᵥ read (fun w => T *ᵥ φ w) y)) =
    ∑ y : FutureUseOutcomes m w accept 0 11, amplitudeDensity ((G*T) *ᵥ read φ y)
  apply Finset.sum_congr rfl
  intro y _
  let report (j : Fin 11) := originalDecoderClearBell π (nativePacketAbsoluteOutcomes w accept 11 y j+(q j).1)
  have hRead (a : (Fin 11 → BellRecord v) → Ref → ℂ) :
      read a y = measureRawPairs v 11 a report := by
    funext r
    exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w accept q y
      (fun x => a (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) ((originalDecoderFinalBasis v Ref).symm r)
  rw [hRead (fun u => T *ᵥ φ u),hRead φ,← Matrix.mulVec_mulVec,
    funext (measureRawPairs_mulVec_spectator v 11 T φ report)]

end QSampVerif.TriorthogonalCCZ
