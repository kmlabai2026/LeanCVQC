import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOneBadRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhysicalInput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev PadTable (v : ℕ) := Fin 11 → Pad (Positions v) × Pad (Positions v)

/-- The exact original scalar weight of the clean decoder at a fixed
literal reply and strict decoded label, summed over its consumed keys. -/
noncomputable def originalDecoderCleanWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (raw : Fin 11 → BellRecord v) : ℝ :=
  ∑ p : PadTable v,
    if decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some b then
      acceptedTraceWeight (decoderFramePrefix π (originalDecoderRestoreFreshKeys o p) raw (originalDecoderRestoreDataKeys o p) 11)
    else 0

/-- Factor the actual accepted zero-history decoder clear outcome sum
into the authentic original retained magic output, before the same
arbitrary ciphertext continuation. -/
theorem originalDecoderLiteralClearDensity_magic {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (η : Ref → ℂ)
    (G : Matrix Out (OriginalDecoderPadReference v Ref) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let P := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
        (fun _ => (0,0)) φ (G * P) =
      (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) • amplitudeDensity (G *ᵥ originalDecoderMagicColumn π o decoded η) := by
  intro raw P ψ φ
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : Word v) := path.accept k
  let q (_ : ℕ) : Word v × Word v := (0,0)
  let A := OriginalDecoderPadReference v Ref
  let body (p : PadTable v) :=
    if decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some decoded then
      amplitudeDensity (G *ᵥ measureRawPairs v 11 (originalDecoderCleanPhysicalInput π o p η) raw) else 0
  have hOutcome := originalDecoderOutcomeSum_eq_bellDensity π w accept q raw φ (G*P) (fun j => rfl)
  dsimp only at hOutcome
  refine hOutcome.symm.trans ?_
  refine Eq.trans ?_ (originalDecoderCleanPhysicalDensity_factor π o decoded raw η G)
  change _ = ∑ p : PadTable v, body p
  apply Finset.sum_congr rfl
  intro p _
  have hPass : (∀ j : Fin 11, w (0+j.val)+(physicalBellWordPad v 1 (fun _ => (p j).1) (fun _ => (p j).2)).1 ∈
        path.accept (0+j.val)) ↔ decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some decoded := by
    change (∀ j : Fin 11, path.select (0+j.val) (path.raw (0+j.val))+
      (physicalBellWordPad v 1 (fun _ => (p j).1) (fun _ => (p j).2)).1 ∈ path.accept (0+j.val)) ↔ _
    rw [← NativePacketReadPath.passes_table path 0 11,← originalDecoderPadTape_table]
    unfold path
    rw [originalDecoderLiteralReadPath_passes]
    rw [decodeBellPairs_eq_some]
    simp only [hWidth,true_and]
    rfl
  unfold body
  rw [if_congr hPass rfl rfl]
  split_ifs
  · have hZero (j : Fin 11) : originalDecoderHistoryPads q j = (⟨0,0⟩,⟨0,0⟩) := rfl
    simp only [hZero]
    let phys := encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2) φ
    have hClean : attackedPhysicalBellPackets v 11 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) phys raw =
        measureRawPairs v 11 phys raw := funext fun r => bellReadMatrix_clean v 11 phys raw r
    rw [hClean,← Matrix.mulVec_mulVec]
    have hRead : measureRawPairs v 11 (originalDecoderCleanPhysicalInput π o p η) raw = P *ᵥ measureRawPairs v 11 phys raw := by
      have hPad := originalDecoderCleanPhysicalInput_pad π o p η
      have hScalar := funext (@measureRawPairs_mulVec_spectator (OriginalDecoderPadReference v Ref) _
        v 11 P phys raw)
      have hCompatible : originalDecoderCleanPhysicalInput π o p η = fun w => P *ᵥ phys w := by
        unfold P phys φ ψ
        exact hPad
      exact (congrArg (fun f => measureRawPairs v 11 f raw) hCompatible).trans hScalar
    rw [hRead]
  · rfl

/-- Channel the exact low-weight original decoder output into the same
placed authentic magic state and original scalar weight. -/
theorem originalDecoderLiteralClearDensity_lowWeight_magic {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (o : OriginalDecoderOutsidePads v) (η : Ref → ℂ)
    (G : Matrix Out (OriginalDecoderPadReference v Ref) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (originalDecoderHistoryPads q j).1).card < 3^v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (originalDecoderHistoryPads q j).2).card < 3^v) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let P := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded q φ (G * P) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) • amplitudeDensity (G *ᵥ originalDecoderMagicColumn π o decoded η)
      else 0 := by
  intro raw e f P ψ φ
  have hLow := originalDecoderLiteralClearDensity_lowWeight π cap F decoded q ψ (G*P) hWidth he hf
  dsimp only at hLow
  rw [hLow,smul_ite,smul_zero]
  have h := originalDecoderLiteralClearDensity_magic π cap F decoded o η G hWidth
  exact if_congr Iff.rfl h rfl

end QSampVerif.TriorthogonalCCZ
