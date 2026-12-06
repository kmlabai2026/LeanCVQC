import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame
import Theorems.Lem_QSampVerif_NativeMBQCOriginalStrictRecordEquiv
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorRecords

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 14500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem terminalProduct_bornWeight {X U S : Type*} [Fintype X] [Fintype U] [Fintype S]
    (E : X ≃ U × S) (w : X → ℂ) (φ : U → ℂ) (η : S → ℂ)
    (h : (w ∘ E.symm) = fun x => φ x.1 * η x.2) (hη : bornWeight η = 1) : bornWeight φ = bornWeight w := by
  rw [← mbqcBornWeight_reindex E.symm w,h]
  have ht : bornWeight (fun x : U × S => φ x.1 * η x.2) = bornWeight φ * bornWeight η := by
    simp only [bornWeight,Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [ht,hη,mul_one]

/-- The exact original selected-resource trace at one charged graph
raw/Pauli history has a private-record independent ciphertext weight.
Summing all admitted secret decoded rows leaves exactly the clear
mass tested by the original copied graph checks. -/
theorem mbqcOriginalRosterSelectedRecord_meanTrace {n k h : ℕ} {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j) × W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (a : ∀ i, MBQCOriginalCopyFactor plans k i) (η : S → ℂ) (hη : bornWeight η = 1)
    (hU : u.clear = mbqcOriginalRosterClearProduct (fun i => (a i).clear) η)
    (hCharge : u.charge = fun i => (a i).charge)
    (selected : A ↪ Rows plans) (τ : Rows plans → ZMod 4) (aux : Matrix S S ℂ)
    (response : Matrix (Qubits n) (Qubits n) ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let B := MBQCOriginalCopyChoices.ofFunction b k h
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let end₀ := mbqcOriginalDecodedWordsRun m advance k h q
      (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : NativeMeasuredWord (m j))) k h) B u
    let K (out : MBQCOriginalRosterCoherentSide n plans S (physicalReadPathEnd k h)) :=
      (response * out.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let out := fun d => nativeOriginalCoherentSidePath m accept advance k h q d B u
    (∑ d : NativeFramedOutcomes m accept k h, (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ *
      ∑ p : A → ZMod 2 × ZMod 2,
        (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K (out d)) (K (out d))
          ((out d).clear ∘ E.symm) ((out d).clear ∘ E.symm) (F (out d).charge) (F (out d).charge)).trace.re) =
      (∑ d : NativeFramedOutcomes m accept k h, bornWeight (out d).clear) *
        refMass (liveReference (Rows plans → Bool) (amplitudeDensity (aux *ᵥ η))) (K end₀) := by
  intro D m accept E F q B advance end₀ K out
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  let t := (mbqcOriginalStrictRecordEquiv m accept k h d).val
  let endpoint := mbqcOriginalDecodedWordsRun m advance k h q t B u
  have he : out d = endpoint := nativeOriginalCoherentSidePath_eq_decodedWordsRun m accept advance k h q d B u
  let owner := mbqcOriginalGraphRecordOwner plans
  let valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, owner j = some i :=
    ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
  let split := mbqcOriginalAddressedRecords owner m k h valid t
  let r i := mbqcOriginalAddressedRecordRun owner m
    (mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b) i k h (split i) (a i)
  have hPieces := mbqcOriginalRosterDecodedWords_recordedFactors plans cap mode step raw angle pauli b k h hTime
    u a η hU hCharge t
  have hPlain : endpoint.clear = mbqcOriginalRosterClearProduct (fun i => (r i).clear) η := hPieces.1
  let φ (x : Rows plans → Bool) := ∏ i, (r i).clear
    ((fun row => x ⟨i,row⟩) ∘ mbqcOriginalRosterTerminalVertex plans hEnd i (hCols i))
  have hSplit : (out d).clear ∘ E.symm = fun x => φ x.1 * η x.2 := by
    rw [he,hPlain]
    rfl
  have hNorm := terminalProduct_bornWeight E (out d).clear φ η hSplit hη
  have hK : K (out d) = K end₀ := by
    have hFrame := (mbqcOriginalRosterDecodedWords_cipherFrame plans cap mode step raw angle k h hTime u u rfl rfl q t
      (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : NativeMeasuredWord (m j))) k h) B).1
    change endpoint.cipher = end₀.cipher at hFrame
    unfold K
    rw [he,hFrame]
  have hMean := mbqcOriginalTerminalSelectedCoherentAt_meanTrace selected τ aux (K (out d)) (F (out d).charge) φ η
  simp only [hSplit]
  exact hMean.trans (by rw [hNorm,hK])

end

end QSampVerif
