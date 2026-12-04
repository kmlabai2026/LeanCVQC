import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderWorkingRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFinalKeys

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

/-- At the original terminal decoder boundary, rejoin the eleven
fresh receivers with the 31 other original working data packets. -/
noncomputable def originalDecoderWorkingOutput {v : ℕ} {Ref : Type*} (r : OriginalDecoderPadReference v Ref) :
    RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm (r.2.1,r.1)

/-- The zero-history original physical Bell contraction is the
authenticated decoded pair of magic triples. Its exact amplitude
scalar and final key book are those of the original accepted replay. -/
theorem originalDecoderCleanBellRows_magic {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (h : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    let φ (pairs : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v Ref) :=
      let a := (selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (pairs j).1,r.1)
      encodeRegister v 42 π k (decodedPhaseInput η) a r.2.2 *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (pairs j).2 (r.2.1 j)
    measureRawPairs v 11 φ raw = fun r =>
      c * encodeRegister v 42 π final
        (decodedColumns (fun q => (magicState (q 0,q 1,q 2) : ℂ)) (fun q => (magicState (q 0,q 1,q 2) : ℂ)) η)
        (originalDecoderWorkingOutput r) r.2.2 := by
  intro φ
  funext r
  let a := originalDecoderWorkingOutput r
  have ho (j : OriginalDecoderOutsideData) : a j.val = r.1 j :=
    selectedRegister_symm_unused originalDecoderDataSlots _ _ j
  have hFresh (j : Fin 11) : a (decoderHData j) = r.2.1 j :=
    selectedRegister_symm_used originalDecoderDataSlots _ _ j
  have hRow := originalDecoderWorkingPrefix_measureRawPairs π keys raw
    (encodeRegister v 42 π k (decodedPhaseInput η)) a r.2.2
  simp only [ho,hFresh] at hRow
  change decoderWorkingPrefix π keys raw (encodeRegister v 42 π k (decodedPhaseInput η)) 11 a r.2.2 =
    measureRawPairs v 11 (fun b (_ : Unit) => φ b r) raw () at hRow
  have hMemory : measureRawPairs v 11 (fun b (_ : Unit) => φ b r) raw () =
      measureRawPairs v 11 φ raw r := rfl
  rw [← hMemory,← hRow,decoderWorkingPrefix_factor, h,Option.elim_some,decoderLogicalPrefix_complete]

/-- The original accepted decoder leaves an ideal keyed CCZ triple on
the exact live coordinates, with a normalized discarded register and
the same unnormalized branch scalar. -/
theorem originalDecoderCleanBellRows_retainedMagic {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (h : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    let φ (pairs : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v Ref) :=
      let a := (selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (pairs j).1,r.1)
      encodeRegister v 42 π k (decodedPhaseInput η) a r.2.2 *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (pairs j).2 (r.2.1 j)
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ x, ‖outside x‖^2) = 1 ∧ ∀ r,
        let a := originalDecoderWorkingOutput r
        let live := selectedRegister firstCandidateAddress (Report v) a
        measureRawPairs v 11 φ raw r = c *
          ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) live.1 * η r.2.2) * outside live.2) := by
  intro φ
  obtain ⟨outside,hNorm,hFactor⟩ := decodedCipher_selected_factor π final η
  refine ⟨outside,hNorm,?_⟩
  intro r a live
  have hRow := originalDecoderCleanBellRows_magic π keys raw k final c η h
  change measureRawPairs v 11 φ raw = _ at hRow
  rw [hRow]
  apply congrArg (fun z : ℂ => c*z)
  have hOpt := hFactor live.1 live.2 r.2.2
  rw [show (selectedRegister firstCandidateAddress (Report v)).symm (live.1,live.2) = a from
    (congrArg (selectedRegister firstCandidateAddress (Report v)).symm (Prod.eta (p := live))).trans
      ((selectedRegister firstCandidateAddress (Report v)).symm_apply_apply a)] at hOpt
  exact hOpt

end QSampVerif.TriorthogonalCCZ
