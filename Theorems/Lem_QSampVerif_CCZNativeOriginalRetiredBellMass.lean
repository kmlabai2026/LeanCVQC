import Theorems.Lem_QSampVerif_CCZNativeOriginalTailWeightedCell
import Theorems.Lem_QSampVerif_CCZNativeOriginalLowerClearBudget

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (BellWidth v)
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private theorem trace_smul_realCast {A : Type*} [Fintype A] (r : ℝ) (M : Matrix A A ℂ) :
    (((r : ℂ) • M).trace).re = r * M.trace.re := by
  simp only [Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

/-- Averaging the original final active key together with the retired
inactive key gives the unchanged full retained Bell pad average. -/
theorem originalDecoderInactiveWeighted_averageActive_trace {v n : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O] (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      (originalDecoderInactiveWeighted π cap F decoded d k φ G).trace.re =
    (Fintype.card (Fin 11 → Word v) : ℝ) * ((Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      ∑ o : OriginalDecoderOutsidePads v, originalDecoderRetainedTrace π cap F decoded d φ G o) := by
  let E := originalDecoderFinalActivePadTape π decoded
  let value := originalDecoderRetainedTrace π cap F decoded d φ G
  let h := (Fintype.card (Fin 11 → Word v) : ℝ)
  let a := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  let b := (Fintype.card (InactiveKeys v) : ℝ)⁻¹
  have hCard : a*b = (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ := by
    rw [Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  have hTrace (k : RegisterKeys v 3) :
      (originalDecoderInactiveWeighted π cap F decoded d k φ G).trace.re =
        b * ∑ i : InactiveKeys v, h * value (E.symm (i,k)) := by
    unfold originalDecoderInactiveWeighted
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,trace_smul_realCast,
      Matrix.trace_sum,Complex.re_sum]
    rfl
  simp only [hTrace]
  change a * (∑ k : RegisterKeys v 3, b * ∑ i : InactiveKeys v, h * value (E.symm (i,k))) = _
  calc
    _ = h * ((a*b) * ∑ k : RegisterKeys v 3, ∑ i : InactiveKeys v, value (E.symm (i,k))) := by
      simp only [← Finset.mul_sum]
      ring
    _ = h * ((a*b) * ∑ o : OriginalDecoderOutsidePads v, value o) := by
      rw [Finset.sum_comm,← Fintype.sum_prod_type (fun x => value (E.symm x)),E.symm.sum_comp]
    _ = _ := by rw [hCard]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member

/-- One fixed-syndrome and fixed-Bell-Fourier contribution to the
original arbitrary node density, on the two physical retired charts. -/
noncomputable def originalNodeRetiredBellCell {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → P.Ret node member → ℂ) (G : Matrix (Qubits n) (P.Ret node member) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let A := originalDecoderActiveBasis v (P.Ext node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let H (i : InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
  let H' (i : InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
  ∑ y : OriginalDecoderLabelOutcomes π cap F decoded,
    let a := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ y
    let σ := P.originalDecoderNativeActiveRow node member π decoded k a
    let τ := traceExtracted (σ.submatrix L.symm L.symm)
    ∑ i : InactiveReports v, ∑ l : SyndromeRetiredBank v, H' i l * τ * (H' i l)ᴴ

/-- After averaging its original active parent key, the exact physical
retired cell pays the full uniform lower and retained Bell charge. -/
theorem originalNodeRetiredBellCell_averageActive_trace {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → P.Ret node member → ℂ) (G : Matrix (Qubits n) (P.Ret node member) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      (P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re =
    (Fintype.card (Lower v) : ℝ)⁻¹ * ∑ l : Lower v,
      (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * ∑ o : OriginalDecoderOutsidePads v,
        originalDecoderRetainedTrace π cap F decoded d φ
          (originalDecoderWithExternalReference G (P.originalDecoderExternalLowerPad node member π l)) o := by
  let a := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  let b := (Fintype.card (Lower v) : ℝ)⁻¹
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let h := (Fintype.card (Fin 11 → Word v) : ℝ)
  let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
  let W (l : Lower v) := originalDecoderWithExternalReference G (U l)
  let term (k : RegisterKeys v 3) (l : Lower v) := (originalDecoderInactiveWeighted π cap F decoded d k φ (W l)).trace.re
  let cell (k : RegisterKeys v 3) := (P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re
  let val (l : Lower v) (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedTrace π cap F decoded d φ (W l) o
  have hWeighted (k : RegisterKeys v 3) : b * (∑ l : Lower v, term k l) = h * cell k := by
    have e := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re)
      (P.originalNodeRetiredDecoderCell_weightedAverage node member π cap F decoded d k φ G)
    dsimp only at e
    change ((Fintype.card (Lower v) : ℂ)⁻¹ • (∑ l, originalDecoderInactiveWeighted π cap F decoded d k φ (W l))).trace.re =
      ((Fintype.card (Fin 11 → Word v) : ℂ) • P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re at e
    simpa only [← Complex.ofReal_natCast,← Complex.ofReal_inv,trace_smul_realCast,Matrix.trace_sum,Complex.re_sum]
      using e
  have hVal (l : Lower v) : a * (∑ k : RegisterKeys v 3, term k l) =
      h * (c * ∑ o : OriginalDecoderOutsidePads v, val l o) :=
    originalDecoderInactiveWeighted_averageActive_trace π cap F decoded d φ (W l)
  have hPos : 0 < h := Nat.cast_pos.mpr Fintype.card_pos
  change a * (∑ k, cell k) = b * ∑ l, c * ∑ o, val l o
  apply (mul_left_cancel₀ hPos.ne')
  calc
    _ = a * ∑ k : RegisterKeys v 3, h * cell k := by rw [← Finset.mul_sum,mul_left_comm h a]
    _ = b * ∑ l : Lower v, a * ∑ k : RegisterKeys v 3, term k l := by
      simp only [← hWeighted,← Finset.mul_sum]
      rw [Finset.sum_comm,mul_left_comm a b]
    _ = _ := by simp only [hVal,← Finset.mul_sum,mul_left_comm h b]

/-- The kernel of the arbitrary original accepted tail is the sum of
its exact Bell cells, indexed by the same syndrome and Bell Fourier
labels as the first-high classifier. -/
theorem originalNodeArbitraryTailRetiredDensity_bellCells {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.Ext node member → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let BF := originalNodeFieldSuffix F 143
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G * Sᴴ) (F.raw 141)
    P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded k D G =
      if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
        ∑ s : NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v)),
          ∑ z ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
            let Q := originalDecoderDirectOuter cap BF π decoded d ((J * K s) * Wᴴ)
            P.originalNodeRetiredBellCell node member π cap BF decoded d k φ Q
      else 0 := by
  intros
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
