import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterSelectedMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphModeFrame
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTapeTables

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 13300
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical Kronecker MatrixOrder ComplexOrder

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev W := NativeMeasuredWord

private theorem castPublicLetter {A B C : Type} (g : A = B) (h : A = C) (k : B = C) (x : C) :
    Equiv.cast g ((Equiv.cast h).symm x) = (Equiv.cast k).symm x := by
  subst B C
  rfl

private theorem publicPauliLift_mode {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (l r : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j))
    (j : ℕ) :
    let t := Equiv.cast (mbqcOriginalRosterModeMeasuredType (S := S) plans cap l r step j)
    let Q := fun mode => mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    (t (Q l j).1,t (Q l j).2) = Q r j := by
  intro t Q
  let A := W (mbqcOriginalRosterCuts plans S cap l step j).width
  let B := W (mbqcOriginalRosterCuts plans S cap r step j).width
  let C := W (mbqcOriginalRosterGraphWidth plans j)
  let h : A = C := congrArg W (mbqcOriginalRosterCuts_public_width plans S cap l step j)
  let k : B = C := congrArg W (mbqcOriginalRosterCuts_public_width plans S cap r step j)
  let g : A = B := mbqcOriginalRosterModeMeasuredType plans cap l r step j
  exact congrArg₂ Prod.mk (castPublicLetter g h k (q j).1) (castPublicLetter g h k (q j).2)

private theorem originalRows_refMass_nonneg {L S O : Type*} [Fintype L] [Fintype S] [Fintype O]
    [DecidableEq L] (u : S → ℂ) (G : Matrix O (L × S) ℂ) :
    0 ≤ refMass (liveReference L (amplitudeDensity u)) G := by
  let Ω := amplitudeDensity u
  let c := (Fintype.card L : ℝ)⁻¹
  have hPos : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
  have hScale : (Fintype.card L : ℂ)⁻¹ • (1 : Matrix L L ℂ) = c • (1 : Matrix L L ℂ) := by
    ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,c,Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul]
  have hRef : (liveReference L Ω).PosSemidef := by
    rw [liveReference,hScale]
    exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ c)).kronecker hPos
  exact (RCLike.nonneg_iff.mp (hRef.mul_mul_conjTranspose_same G).trace_nonneg).1

/-- For a single original bank, the exact selected-resource trace on a
fixed physical raw history, measured Pauli and Fourier choices obeys
the original cut-and-choose bound. Every private real subset and color
uses its actual strict decoded graph checks and retained leaf embedding. -/
theorem mbqcOriginalRosterSelectedRecord_bankTrace_le {n : ℕ} {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (bank changed : Finset (I plans)) (size : ℕ) (hBank : bank.card = 2*size)
    (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (mode : Finset (I plans) → (I plans → Bool) → I plans → ℕ → ℕ → MBQCHorizontalMode)
    (baseMode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (aBase : ∀ j, (mbqcOriginalRosterCuts plans S cap baseMode step j).Angle)
    (uBase : MBQCOriginalRosterCoherentSide n plans S 0)
    (w : Finset (I plans) → (I plans → Bool) → MBQCOriginalRosterCoherentSide n plans S 0)
    (a : Finset (I plans) → (I plans → Bool) → ∀ i, MBQCOriginalCopyFactor plans 0 i)
    (η : S → ℂ) (hη : bornWeight η = 1)
    (hNorm : ∀ real colors, bornWeight (w real colors).clear ≤ 1)
    (hClear : ∀ real colors, (w real colors).clear = mbqcOriginalRosterClearProduct (fun i => (a real colors i).clear) η)
    (hCharge : ∀ real colors, (w real colors).charge = fun i => (a real colors i).charge)
    (hCipherBase : ∀ real colors, uBase.cipher = (w real colors).cipher)
    (hChargeBase : ∀ real colors, uBase.charge = (w real colors).charge)
    (hTrap : ∀ real colors i, i ∈ bank \ real → i ∉ changed → (w real colors).charge i = 0)
    (hMode : ∀ real colors i, i ∈ bank \ real → i ∉ changed → mode real colors i = (MBQCCopyChoice.trap (colors i)).mode)
    (hInput : ∀ real colors i, i ∈ bank \ real → i ∉ changed → (a real colors i).clear =
      (fun p => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
        (mbqcOriginalCopyProgress plans 0 i) (colors i) 1 (p,())))
    (pauli : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j))
    (bit : ℕ → Bool) (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (selected : Finset (I plans) → (I plans → Bool) → A ↪ Rows plans)
    (τ : Rows plans → ZMod 4) (aux : Matrix S S ℂ) (response : Matrix (Qubits n) (Qubits n) ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let j := physicalReadPathEnd 0 e
    let hEnd : e ≤ j := ((physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)).ge
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let B := MBQCOriginalCopyChoices.ofFunction bit 0 e
    let Q := fun mode => mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step pauli
    let K (v : MBQCOriginalRosterCoherentSide n plans S j) : Matrix (Qubits n) ((Rows plans → Bool) × S) ℂ :=
      let carried : Matrix (Qubits n) ((Rows plans → Bool) × S) ℂ := v.cipher.submatrix id E.symm
      (response * carried) * mbqcOriginalTerminalBankUndo (S := S) τ
    let refCut := mbqcOriginalRosterCuts plans S cap baseMode step
    let refWidth k := (refCut k).width
    let refOut := mbqcOriginalDecodedWordsRun refWidth (mbqcOriginalRosterCoherentAdvance plans cap baseMode step raw aBase)
      0 e (MBQCOriginalCopyChoices.padTape (Q baseMode) 0 e) (MBQCOriginalCopyChoices.ofFunction (fun _ => 0) 0 e) B uBase
    let angle real colors k := (mbqcOriginalRosterModeAngleType plans cap baseMode (mode real colors) step k).mp (aBase k)
    let weight (real : Finset (I plans)) (colors : I plans → Bool) :=
      let D := mbqcOriginalRosterCuts plans S cap (mode real colors) step
      let m k := (D k).width
      let accept k := (D k).accept
      let advance := mbqcOriginalRosterCoherentAdvance plans cap (mode real colors) step raw (angle real colors)
      let out d := nativeOriginalCoherentSidePath m accept advance 0 e (MBQCOriginalCopyChoices.padTape (Q (mode real colors)) 0 e)
        d B (w real colors)
      ∑ d : NativeFramedOutcomes m accept 0 e, (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ *
        ∑ p : A → ZMod 2 × ZMod 2,
          (mbqcOriginalTerminalSelectedCoherentAt (selected real colors) τ p aux (K (out d)) (K (out d))
            ((out d).clear ∘ E.symm) ((out d).clear ∘ E.symm) (F (out d).charge) (F (out d).charge)).trace.re
    let μ := refMass (liveReference (Rows plans → Bool) (amplitudeDensity (aux *ᵥ η))) (K refOut)
    (∑ real ∈ bank.powersetCard size, ((2 : ℝ)^Fintype.card (I plans))⁻¹ * ∑ colors : I plans → Bool, weight real colors) /
      (bank.powersetCard size).card ≤ (3 / 4 : ℝ)^(mbqcOriginalRosterDetectableSupport plans bank changed pauli).card * μ := by
  intro e j hEnd E F B Q K refCut refWidth refOut angle weight μ
  let mass (real : Finset (I plans)) (colors : I plans → Bool) :=
    let D := mbqcOriginalRosterCuts plans S cap (mode real colors) step
    let m k := (D k).width
    let accept k := (D k).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap (mode real colors) step raw (angle real colors)
    let t := MBQCOriginalCopyChoices.padTape (Q (mode real colors)) 0 e
    ∑ d : NativeFramedOutcomes m accept 0 e, bornWeight (nativeOriginalCoherentSidePath m accept advance 0 e t d B (w real colors)).clear
  have hTime : 0 + e ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add,e,le_refl]
  have hWeight (real : Finset (I plans)) (colors : I plans → Bool) : weight real colors = mass real colors * μ := by
    let chosen := mode real colors
    let act := mbqcOriginalRosterCuts plans S cap chosen step
    let m k := (act k).width
    let safeL := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (refWidth j))) 0 e
    let safeR := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (m j))) 0 e
    let out := mbqcOriginalDecodedWordsRun m (mbqcOriginalRosterCoherentAdvance plans cap chosen step raw (angle real colors))
      0 e (MBQCOriginalCopyChoices.padTape (Q chosen) 0 e) safeR B (w real colors)
    have hLabel (j : ℕ) :
        (let t := Equiv.cast (mbqcOriginalRosterModeMeasuredType plans cap baseMode chosen step j)
         (t (Q baseMode j).1,t (Q baseMode j).2)) = Q chosen j :=
      publicPauliLift_mode (S := S) plans cap baseMode chosen step pauli j
    have hZ := mbqcOriginalRosterDecodedWords_modeFrame (S := S) plans cap baseMode chosen step raw aBase (Q baseMode)
      0 e hTime uBase (w real colors) (hCipherBase real colors) (hChargeBase real colors) safeL safeR B
    simp only [hLabel] at hZ
    have hFrame : refOut.cipher = out.cipher := hZ.1
    have hK : K out = K refOut := by unfold K; rw [hFrame]
    have result := mbqcOriginalRosterSelectedRecord_meanTrace plans cap chosen step raw (angle real colors)
      (Q chosen) bit hTime hEnd hCols (w real colors) (a real colors) η hη (hClear real colors) (hCharge real colors)
      (selected real colors) τ aux response
    change weight real colors = mass real colors *
      refMass (liveReference (Rows plans → Bool) (amplitudeDensity (aux *ᵥ η))) (K out) at result
    exact result.trans (by rw [hK])
  have hMass := mbqcOriginalRosterCoherentSidePath_bank_le plans bank changed size hBank cap step raw mode angle w
    (fun real colors i => (a real colors i).clear) η hNorm hClear hTrap hMode hInput pauli B
  have hPos := originalRows_refMass_nonneg (aux *ᵥ η) (K refOut)
  change 0 ≤ μ at hPos
  simp only [hWeight,← Finset.sum_mul]
  have hPull (r : Finset (I plans)) : ((2 : ℝ)^Fintype.card (I plans))⁻¹ *
      ((∑ c : I plans → Bool, mass r c) * μ) = (((2 : ℝ)^Fintype.card (I plans))⁻¹ * ∑ c, mass r c) * μ := by ring
  simp only [hPull,← Finset.sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hMass hPos

end

end QSampVerif
