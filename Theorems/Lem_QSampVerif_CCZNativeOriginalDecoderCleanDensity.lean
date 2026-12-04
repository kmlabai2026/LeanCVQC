import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowBell
import Theorems.Lem_QSampVerif_CCZRegisterPadTransport

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev PadTable (v : ℕ) := Fin 11 → PairPad v

noncomputable def originalDecoderRestoreDataKeys {v : ℕ} (o : OriginalDecoderOutsidePads v) (p : PadTable v) :
    RegisterKeys v 42 :=
  (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm ((fun j => (p j).1),o.1)

def originalDecoderRestoreFreshKeys {v : ℕ} (o : OriginalDecoderOutsidePads v) (p : PadTable v) : DecoderPairKeys v :=
  fun j => ((p j).2,o.2 j)

/-- The full clean output under the exact final original pad book.
The other 39 data packets and the original external state are retained. -/
noncomputable def originalDecoderMagicColumn {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (η : Ref → ℂ)
    (r : OriginalDecoderPadReference v Ref) : ℂ :=
  encodeRegister v 42 π (originalDecoderFinalKeys π o b)
    (decodedColumns (fun q => (magicState (q 0,q 1,q 2) : ℂ)) (fun q => (magicState (q 0,q 1,q 2) : ℂ)) η)
    (originalDecoderWorkingOutput r) r.2.2

noncomputable def originalDecoderCleanPhysicalInput {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (p : PadTable v) (η : Ref → ℂ)
    (pairs : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v Ref) : ℂ :=
  let a := (selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (pairs j).1,r.1)
  let k := originalDecoderRestoreDataKeys o p
  let h := originalDecoderRestoreFreshKeys o p
  encodeRegister v 42 π k (decodedPhaseInput η) a r.2.2 *
    ∏ j, encryptedHadamardResource v π (h j).1 (h j).2 (pairs j).2 (r.2.1 j)

theorem originalDecoderRestoreDataKeys_selected {v : ℕ} (o : OriginalDecoderOutsidePads v)
    (p : PadTable v) (j : Fin 11) : originalDecoderRestoreDataKeys o p (decoderHData j) = (p j).1 :=
  selectedRegister_symm_used originalDecoderDataSlots _ _ j

theorem originalDecoderRestoreDataKeys_retained {v : ℕ} (o : OriginalDecoderOutsidePads v)
    (p : PadTable v) (j : OriginalDecoderOutsideData) : originalDecoderRestoreDataKeys o p j.val = o.1 j :=
  selectedRegister_symm_unused originalDecoderDataSlots _ _ j

private theorem originalDecoderCleanPhysicalInput_rows {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (p : PadTable v) (b : Fin 11 → BellLabel) (raw : Fin 11 → BellRecord v)
    (η : Ref → ℂ) (h : decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some b) :
    ∃ c : ℂ, decoderFramePrefix π (originalDecoderRestoreFreshKeys o p) raw (originalDecoderRestoreDataKeys o p) 11 =
        some (originalDecoderFinalKeys π o b,c) ∧
      measureRawPairs v 11 (originalDecoderCleanPhysicalInput π o p η) raw =
        c • originalDecoderMagicColumn π o b η := by
  let k := originalDecoderRestoreDataKeys o p
  let hpad := originalDecoderRestoreFreshKeys o p
  have hStrict : decodeBellPairs v 11 π (fun j => k (decoderHData j)) (fun j => (hpad j).1) raw = some b := by
    simpa only [k,hpad,originalDecoderRestoreDataKeys_selected,originalDecoderRestoreFreshKeys] using h
  have hKeys : ((fun i => k i.val),(fun j => (hpad j).2)) = o := by
    exact Prod.ext (funext (originalDecoderRestoreDataKeys_retained o p)) rfl
  obtain ⟨c,hc⟩ := decoderFramePrefix_originalDecoderFinalKeys π k hpad raw b hStrict
  rw [hKeys] at hc
  exact ⟨c,hc,originalDecoderCleanBellRows_magic π hpad raw k (originalDecoderFinalKeys π o b) c η hc⟩

private theorem originalDecoderScalarDensity {R A : Type*} [Fintype A] (G : Matrix R A ℂ) (c : ℂ) (φ : A → ℂ) :
    amplitudeDensity (G *ᵥ (c • φ)) = (↑(‖c‖^2) : ℂ) • amplitudeDensity (G *ᵥ φ) := by
  rw [Matrix.mulVec_smul]
  have hc : c * star c = (↑(‖c‖^2) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  ext x y
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,star_mul,← hc]
  ring

/-- Summing the exact original zero-history Bell outputs over all
consumed original keys leaves the same placed magic output. The only
remaining key-dependent factor is the accepted scalar weight. -/
theorem originalDecoderCleanPhysicalDensity_factor {v : ℕ} {Ref Out : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v)
    (b : Fin 11 → BellLabel) (raw : Fin 11 → BellRecord v) (η : Ref → ℂ)
    (G : Matrix Out (OriginalDecoderPadReference v Ref) ℂ) :
    let valid (p : PadTable v) := decodeBellPairs v 11 π (fun j => (p j).1) (fun j => (p j).2) raw = some b
    let weight (p : PadTable v) :=
      if valid p then acceptedTraceWeight (decoderFramePrefix π (originalDecoderRestoreFreshKeys o p) raw
        (originalDecoderRestoreDataKeys o p) 11) else 0
    let output (p : PadTable v) :=
      if valid p then amplitudeDensity (G *ᵥ measureRawPairs v 11 (originalDecoderCleanPhysicalInput π o p η) raw) else 0
    (∑ p : PadTable v, output p) = (↑(∑ p : PadTable v, weight p) : ℂ) •
      amplitudeDensity (G *ᵥ originalDecoderMagicColumn π o b η) := by
  intro valid weight output
  rw [Complex.ofReal_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro p _
  unfold output weight
  split_ifs with h
  · obtain ⟨c, hc,hRows⟩ := originalDecoderCleanPhysicalInput_rows π o p b raw η h
    rw [hc,hRows,originalDecoderScalarDensity]
    rfl
  · simp

end QSampVerif.TriorthogonalCCZ
