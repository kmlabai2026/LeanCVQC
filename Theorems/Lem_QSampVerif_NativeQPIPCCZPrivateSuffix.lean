import Theorems.Lem_QSampVerif_NativeQPIPCCZReferenceSuffix
import Theorems.Lem_QSampVerif_CCZNativeLayerPrivateReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5400
set_option maxHeartbeats 1500000

namespace QSampVerif.CCZInjection

open TrapCode Distillation QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix MatrixOrder ComplexOrder Classical

private abbrev T := 14*10
private abbrev LayerWord (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Dead (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Decoded := Fin 14 → UseDecodedRecord

/-- The real adaptive verifier can still use the decoded CCZ records and
its live and retired original pad keys after the fourteen-use layer. The
first-high acceptance mass is bounded by the original incoming reference
across all those histories, before those private keys are forgotten. -/
theorem nativeUseLayerInteractive_firstHigh_adaptivePrivate_le {J : ℕ} {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O] [DecidableEq O]
    (P : Prover) (start rounds : ℕ)
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hη : ∑ a, ‖η a‖ ^ 2 ≤ 1) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, LayerWord v i) → Matrix
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < T → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (prep : NativeUseLayerCompleteOuter v → Option (Fin J))
    (next : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Decoded → Live v → Dead v → Transcript → Str)
    (output : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Decoded → Live v → Dead v → Transcript → Option O)
    (history : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Decoded → Live v → Dead v → Transcript)
    (place : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Decoded → Live v → Dead v →
      Matrix (Qubits P.n) (NativeUseLayerRegister v split tr T Ref) ℂ)
    (hPlace : ∀ h π b l d, (place h π b l d)ᴴ * place h π b l d = 1) :
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let G h := physicalRawOuterOperator (nativeUseLayerGroupWidth v) V
      (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial T h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q h)) (prep h)
    let obs h π b l d ρ := ∑ o, (nativeAcceptedOutput P (next h π b l d) (output h π b l d)
      start rounds (history h π b l d) (place h π b l d * ρ * (place h π b l d)ᴴ) o).re
    (∑ j : Fin (14*59), ∑ h : NativeUseLayerCompleteOuter v,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        if bucket h = some (.inr j) then nativeUseLayerAcceptedPrivateEffect v split tr π (raw h) (q h) η aux (G h) (obs h π) else 0) ≤
    (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  intro V G q raw bucket obs
  apply nativeUseLayerInteractive_firstHigh_privateEffect_le v split tr η hη aux M hM initial prep obs
  intro h π b l d ρ hρ
  let place' := place h π b l d
  let X := place' * ρ * (place')ᴴ
  have hX : X.PosSemidef := hρ.mul_mul_conjTranspose_same place'
  refine (nativeAcceptedOutput_total_le P (next h π b l d) (output h π b l d)
    start rounds (history h π b l d) X hX).trans_eq ?_
  dsimp only [X,place']
  rw [Matrix.trace_mul_cycle, hPlace, Matrix.one_mul]

/-- At each accepted output symbol, the complete CCZ-history average is
exactly the original physical run followed by the literal adaptive verifier.
The policy used here reads raw and private verifier data only. The internal
Pauli history appears solely in the expansion of the incoming density. -/
theorem nativeUseLayerLiteralAccepted_adaptivePrivate_eq {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [DecidableEq O]
    (P : Prover) (start rounds : ℕ)
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, LayerWord v i) → Matrix
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (π : Equiv.Perm (Positions v))
    (next : (Fin 14 → UseRawRecord v) → Decoded → Live v → Dead v → Transcript → Str)
    (output : (Fin 14 → UseRawRecord v) → Decoded → Live v → Dead v → Transcript → Option O)
    (history : (Fin 14 → UseRawRecord v) → Decoded → Live v → Dead v → Transcript)
    (place : (Fin 14 → UseRawRecord v) → Decoded → Live v → Dead v →
      Matrix (Qubits P.n) (NativeUseLayerRegister v split tr T Ref) ℂ) (o : O) :
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let G h := physicalRawOuterOperator (nativeUseLayerGroupWidth v) V
      (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial T h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let obs a b l d := placedNativeAcceptedOutput P (next a b l d) (output a b l d) start rounds (history a b l d) (place a b l d) o
    (∑ a : Fin 14 → UseRawRecord v, ∑ b : Decoded,
      (nativeUseLayerLiteralAcceptedPrivateAt v split tr π a b (nativeUseLayerLoadMagic (fun a r => aux r * η a))
        M initial (obs a b)).re) =
      ∑ h : NativeUseLayerCompleteOuter v, nativeUseLayerAcceptedPrivateEffect v split tr π (raw h) (q h)
        η aux (G h) (fun b l d ρ => (nativeAcceptedOutput P (next (raw h) b l d) (output (raw h) b l d)
          start rounds (history (raw h) b l d) (place (raw h) b l d * ρ * (place (raw h) b l d)ᴴ) o).re) := by
  intro V G q raw obs
  exact nativeUseLayerLiteralAcceptedPrivate_sum_eq v split tr π η aux M initial obs

end QSampVerif.CCZInjection
