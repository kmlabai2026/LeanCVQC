import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderCleanOutcome
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedFault

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)

private theorem originalDecoderLiteralClearDensity_outerPhase {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (φ : (Fin 11 → BellRecord v) → Ref → ℂ)
    (G : Matrix Out Ref ℂ) (s : ℂ) (hs : s*star s=1) :
    originalDecoderLiteralClearDensity π cap F decoded q φ (s • G) =
      originalDecoderLiteralClearDensity π cap F decoded q φ G := by
  unfold originalDecoderLiteralClearDensity
  apply Finset.sum_congr rfl
  intro y _
  dsimp only
  rw [Matrix.smul_mulVec,← Matrix.mulVec_smul,originalDecoderBell_conjugatePhase _ _ _ hs]

/-- The unmeasured part of the reconstructed physical one-bad fault,
on the original old data positions left after the eleven Bell reads. -/
def originalDecoderReconstructedOutsidePauli {v : ℕ} (bad : Fin 14)
    (syn : SyndromeRegisters (Pad (Positions v))) (i : OriginalDecoderOutsideData) : Pad (Positions v) :=
  decoderPhysicalPadTable (decoderReconstructedPadTable bad syn) i.val

/-- The original one-bad decoder with no high effective read contributes
the same ideal placed magic column and the same clean scalar weight.
The remaining fixed physical Pauli is included in the common outer
operator independently of the original retained key. -/
theorem originalDecoderLiteralClearDensity_oneBad_lowWeight_magic {v ambient : ℕ} {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → Word v × Word v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (o : OriginalDecoderOutsidePads v) (η : Ref → ℂ) (G : Matrix Out (OriginalDecoderPadReference v Ref) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads q)) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let d := originalDecoderReconstructedOutsidePauli bad syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) (originalDecoderHistoryPads q) j).2
    let P := originalDecoderRetainedPad π o (1 : Matrix Ref Ref ℂ)
    let R := originalDecoderRetainedPauli (Ref := Ref) d
    let C := originalDecoderRetainedPauli (Ref := Ref) (fun i => ⟨(d i).x ∘ π,(d i).z ∘ π⟩)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    let rows := bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ
    (Fintype.card (Fin 11 → Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded q
        (fun w => C *ᵥ rows w) (G*P) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) • amplitudeDensity ((G*R) *ᵥ originalDecoderMagicColumn π o decoded η)
      else 0 := by
  intro raw d e f P R C ψ φ rows
  have hComm := originalDecoderRetainedPad_commutePauli π o (1 : Matrix Ref Ref ℂ) d
  let s := ∏ i, sign ((d i).z ⬝ᵥ (o.1 i).x+(o.1 i).z ⬝ᵥ (d i).x)
  have hs : s*star s = 1 := by
    rw [show s = ∏ i, sign ((d i).z ⬝ᵥ (o.1 i).x+(o.1 i).z ⬝ᵥ (d i).x) * PauliBinary.sign 0 by
      simp only [s,PauliBinary.sign_zero,mul_one]]
    exact originalDecoderBell_pairPhase _ _
  change P*C = s • (R*P) at hComm
  rw [originalDecoderLiteralClearDensity_refMatrix,Matrix.mul_assoc G P C,hComm,Matrix.mul_smul,
    ← Matrix.mul_assoc G R P,originalDecoderLiteralClearDensity_outerPhase _ _ _ _ _ _ _ _ hs]
  have h := originalDecoderLiteralClearDensity_oneBad_lowWeight π cap F decoded q bad syn ψ ((G*R)*P) hWidth hLow
  dsimp only at h
  rw [show rows = bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ from rfl,h,smul_ite,smul_zero]
  exact if_congr Iff.rfl (originalDecoderLiteralClearDensity_magic π cap F decoded o η (G*R) hWidth) rfl

end QSampVerif.TriorthogonalCCZ
