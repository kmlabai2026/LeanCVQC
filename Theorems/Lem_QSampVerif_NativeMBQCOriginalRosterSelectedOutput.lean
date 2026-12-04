import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalSelected

set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 9950

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The original terminal selected-resource matrix before any
distillation or target round. -/
def mbqcOriginalRosterSelectedFinish {A : Type*} [Fintype A]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans)) (aux : Matrix S S ℂ)
    (u v : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans))
    (selected : A ↪ Rows plans) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S le_rfl hCols
  let chart := mbqcOriginalRosterTerminalFlatCharacters plans le_rfl hCols
  let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles
  let K (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) :=
    (response τ * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
  (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ •
    (∑ τ : Rows plans → ZMod 4, (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K τ u) (K τ v) (u.clear ∘ E.symm) (v.clear ∘ E.symm)
        (chart u.charge) (chart v.charge))

/-- The actual accepted original preparation transcript has its exact
coherent selected-resource expansion. The chosen leaf embedding keeps
the original desired resource order. Each fresh selected binary pad is
independent of the retained clear density and both outer operators. -/
theorem mbqcOriginalRosterSeedCoherentSelectedOutput_average {A : Type*} [Fintype A]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ Rows plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed) =
    (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
      let angle := mbqcOriginalRosterAngles D default 0 e f
      let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
      let endDyad j (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
        if h : j = e then
          let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) h)
          mbqcOriginalRosterSelectedFinish P plans S cap start hCols mode raw b f aux (castSide L) (castSide R) selected
        else 0
      nativeCoherentFramedSuffix m (fun j => (D j).accept) advance advance endDyad 0 e u v := by
  intro e cap mode step raw D m default Public
  refine (mbqcOriginalRosterSeedCoherentOutput_average P plans S V x start hCols a b aux u v).trans ?_
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  apply nativeCoherentFramedSuffix_finishCongr
  rw [Nat.zero_add]
  intro L R
  simp only [dif_pos (show mbqcPlanEdgeRounds plans = e from rfl)]
  change mbqcOriginalRosterTerminalCoherentOutput P plans S cap start hCols mode raw b f aux L R =
    mbqcOriginalRosterSelectedFinish P plans S cap start hCols mode raw b f aux L R selected
  exact mbqcOriginalRosterTerminalCoherentOutput_selected P plans S cap start hCols mode raw b f aux L R selected

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
