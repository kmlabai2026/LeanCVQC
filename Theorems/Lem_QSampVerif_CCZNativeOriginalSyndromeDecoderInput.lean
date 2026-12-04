import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput
import Theorems.Lem_QSampVerif_CCZRegisterPadTransport
import Theorems.Lem_QSampVerif_TriorthogonalDecoderPacketPauli
import Theorems.Lem_QSampVerif_TriorthogonalHonestFinalH

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection PauliBinary
open scoped Classical Matrix

/-- Logical input of the original clean syndrome-live bank after the
fourteen transversal CCZ gates, including an arbitrary joint reference. -/
noncomputable def originalDecoderSyndromeLogicalPhase {Ref : Type*} (η : Ref → ℂ)
    (a : Blocks Logical) (r : Ref) : ℂ :=
  sign (parity a.1 a.2.1 a.2.2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r

/-- Acting the literal inverse CNOTs on the phased original syndrome
data gives exactly the authenticated input of the eleven decoder H
commands, for the original propagated key book and arbitrary reference. -/
theorem originalDecoderCnotAfterSyndrome_clean {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π k
      (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η))) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) := by
  let ψ (a : Qubits 42) (r : Ref) :=
    let b := transversalBasis a
    encodeThree (originalDecoderSyndromeLogicalPhase η) b r
  have hPad : applyRegisterPads π k (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)) =
      encodeRegister v 42 π k ψ := by
    funext a r
    exact applyRegisterPads_encodeRegister π k ψ a r
  rw [hPad]
  have hψ : ψ = fun a r =>
      let b := transversalBasis a
      sign (parity b.1 b.2.1 b.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) b r := by
    funext a r
    let b := transversalBasis a
    have h := transversal_ccz_encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) b r
    have ho : originalDecoderSyndromeLogicalPhase η =
        fun l t => sign (parity l.1 l.2.1 l.2.2) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) := by
      funext l t
      exact mul_assoc _ _ _
    change encodeThree (originalDecoderSyndromeLogicalPhase η) b r = _
    rw [ho]
    exact h.symm
  rw [hψ]
  exact decodeThreeBlockPhaseCipher_decodedPhaseInput π k η

private theorem decoderInverseCnot_scale {v : ℕ} {Ref : Type*} (s : ℂ)
    (φ : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (s • φ) = s • runThreeBlockCnot outerDecoderGates φ := by
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word]
  induction threeBlockCNOTWord outerDecoderGates generalizing φ with
  | nil => rfl
  | cons j L ih =>
    change runAddressedCnotCipher id L (s • physicalCNOTAt j φ) =
      s • runAddressedCnotCipher id L (physicalCNOTAt j φ)
    exact ih _

/-- The accepted one-bad reconstruction passes through the literal
original inverse CNOTs as a fixed physical data Pauli. The original
data keys only contribute their exact cancelling scalar phase. -/
theorem originalDecoderCnotAfterSyndrome_reconstructed {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (bad : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (η : Ref → ℂ) :
    let R := reconstructedTriple bad (unpermuteSyndromeFlips π q)
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let phase := decoderPadCommutationPhase bad q k
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad q)
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π k (syndromeLivePauli bad R D)) =
      phase • applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k' (decodedPhaseInput η)) := by
  intro R D phase k' Q
  rw [syndromeLivePauli_reconstructed_outsidePads,decoderInverseCnot_scale,
    runThreeBlockCnot_decoder_physicalPauli,originalDecoderCnotAfterSyndrome_clean π k η]

end QSampVerif.TriorthogonalCCZ
