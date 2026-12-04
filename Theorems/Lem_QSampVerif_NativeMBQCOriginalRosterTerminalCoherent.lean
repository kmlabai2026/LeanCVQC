import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCoherent
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentSeed
import Theorems.Lem_QSampVerif_NativePacketCoherentFinish

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev EClock (plans : List MBQCCopyPlan) := mbqcPlanEdgeRounds plans

/-- At the end of the original global graph, each surviving source
character lives on its original public copy-and-row terminal label. -/
def mbqcOriginalRosterTerminalFlatCharacters (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterCharacters plans k ≃ (Rows plans → MBQCOriginalKeyCharacter) :=
  (Equiv.piCongrRight (fun j : Fin plans.length => Equiv.arrowCongr
    (mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) (Equiv.refl MBQCOriginalKeyCharacter))).trans
      (Equiv.piCurry (fun (j : Fin plans.length) (_ : Fin plans[j].shape.rows) => MBQCOriginalKeyCharacter)).symm

/-- Reindexing both original terminal books to the original physical
rows preserves their complete source character product. -/
theorem mbqcOriginalRosterTerminalFlatCharacters_value {plans : List MBQCCopyPlan} {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (f : MBQCOriginalRosterCharacters plans k) (key : MBQCOriginalRosterKeys plans k) :
    mbqcOriginalRosterCharactersValue f key = mbqcOriginalLiveCharacters
      (mbqcOriginalRosterTerminalFlatCharacters plans hk hCols f) (mbqcOriginalRosterTerminalFlatKeys plans hk hCols key) := by
  let E j := mbqcOriginalRosterTerminalVertex plans hk j (hCols j)
  let char (j : Fin plans.length) (v : MBQCOriginalRosterVertex plans k j) := mbqcOriginalKeyCharacter (f j v) (key j v)
  change (∏ j, ∏ v, char j v) = ∏ v : Rows plans, char v.1 ((E v.1).symm v.2)
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  exact ((E j).symm.prod_comp (char j)).symm

/-- The precise original terminal Kraus reader on the end of the
charged graph. It keeps the original ciphertext read, correction and
binary pad, and it reindexes the whole physical surviving roster. -/
theorem mbqcOriginalRosterTerminalCoherent_average (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+EClock plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle) 0 (EClock plans))
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S (EClock plans)) :
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S le_rfl hCols
    let chart := mbqcOriginalRosterTerminalFlatCharacters plans le_rfl hCols
    let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles
    let K (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S (EClock plans)) :=
      (response τ * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let part (τ : Rows plans → ZMod 4) (p : Rows plans → ZMod 2 × ZMod 2)
        (w : MBQCOriginalRosterCoherentSide P.n plans S (EClock plans)) :=
      mbqcOriginalTerminalCoherentFrame (chart w.charge) τ p aux (K τ w) (w.clear ∘ E.symm)
    (Fintype.card (MBQCOriginalRosterKeys plans (EClock plans)) : ℂ)⁻¹ •
      (∑ key : MBQCOriginalRosterKeys plans (EClock plans),
        mbqcOriginalRosterTerminalRead P plans S cap start hCols mode raw tail key angles
          (Matrix.vecMulVec (u.ket key aux) (star (v.ket key aux)))) =
    (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ •
      (∑ τ : Rows plans → ZMod 4, (Fintype.card (Rows plans → ZMod 2 × ZMod 2) : ℂ)⁻¹ •
        ∑ p : Rows plans → ZMod 2 × ZMod 2, Matrix.vecMulVec (part τ p u) (star (part τ p v))) := by
  intro E chart response K part
  let q := mbqcOriginalRosterTerminalFlatKeys plans (k := EClock plans) le_rfl hCols
  let pad (k : MBQCOriginalRosterKeys plans (EClock plans)) := mbqcOriginalRosterPadBank k aux
  have hPad (key : MBQCOriginalRosterKeys plans (EClock plans)) : pad key = (mbqcOriginalPadBank (q key) aux).submatrix E E :=
    mbqcOriginalRosterTerminalFlat_pad le_rfl hCols key aux
  have h := mbqcOriginalTerminalRead_coherentAverage E q response aux pad hPad
    u.cipher v.cipher u.clear v.clear (chart u.charge) (chart v.charge)
  have hSide (w : MBQCOriginalRosterCoherentSide P.n plans S (EClock plans))
      (key : MBQCOriginalRosterKeys plans (EClock plans)) :
      w.ket key aux = mbqcOriginalLiveCharacters (chart w.charge) (q key) • (w.cipher *ᵥ (pad key *ᵥ w.clear)) := by
    unfold MBQCOriginalRosterCoherentSide.ket
    rw [mbqcOriginalRosterTerminalFlatCharacters_value le_rfl hCols]
  simp only [hSide,mbqcOriginalRosterTerminalRead]
  exact h

end

end QSampVerif
