import Theorems.Lem_QSampVerif_NativeMBQCOriginalWeightedSourceFourier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalWeightedSelectedRoster

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 13800

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The original public angle and terminal-key replay at a fixed graph
and terminal outcome. Only the chosen binary leaves enter the reader. -/
def mbqcOriginalRosterSeedSelectedReadout {A Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (selected : A ↪ Rows plans) :
    let e := mbqcPlanEdgeRounds plans
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts plans S (V.msgBound x) mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    (Public → (Rows plans → ZMod 4) → (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] Y) →
      Seed plans → Den P.n →ₗ[ℂ] Y := by
  intro e mode step D Public read seed
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let opened := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S (V.msgBound x) mode step seed.2).1)
  let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols opened.1
  exact read opened.2.1 key.2 (key.1 ∘ selected)

/-- The original source-description Fourier expansion and the exact
original selected terminal average use the same paired physical
graph history. The downstream linear readout sees precisely the
published angles and corrections and the surviving binary pads. -/
theorem mbqcOriginalRosterSeedSourceFourier_selectedRead {A Y : Type*}
    [Fintype A] [AddCommMonoid Y] [Module ℂ Y]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (equator₁ : Fin e₁ ↪ Vertices plans) (comp₁ : Fin z₁ ↪ Vertices plans)
    (equator₂ : Fin e₂ ↪ Vertices plans) (comp₂ : Fin z₂ ↪ Vertices plans)
    (K : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ) (selected : A ↪ Rows plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    ∀ (read : Public → (Rows plans → ZMod 4) → (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] Y),
    let observe := mbqcOriginalRosterSeedSelectedReadout (A := A) (Y := Y) P plans S V x start hCols a selected read
    let left (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨K (mbqcOriginalRosterSourceDescriptions equator₁ comp₁ key),ψ,fun _ _ => (0,0)⟩
    let right (seed : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨L (mbqcOriginalRosterSourceDescriptions equator₂ comp₂ key),φ,fun _ _ => (0,0)⟩
    let F := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ K ψ
    let H := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ L φ
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S (k := e) le_rfl hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters plans (k := e) le_rfl hCols
    let operator (f : Public) (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S e) :
        Matrix (Qubits P.n) ((Rows plans → Bool) × S) ℂ :=
      (mbqcOriginalRosterTerminalOperator P plans S cap start mode raw b f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo (S := S) τ
    let finish (f : Public) (u v : MBQCOriginalRosterCoherentSide P.n plans S e) : Y :=
      (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          read f τ p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ u) (operator f τ v)
            (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chars u.charge) (chars v.charge))
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      observe seed (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (left seed) (right seed) seed)) =
    ∑ ν : Label e₁ z₁, ∑ μ : Label e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        let angle := mbqcOriginalRosterAngles D default 0 e f
        let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
        let accept j := (D j).accept
        let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
        let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) hEnd)
        ∑ q : FutureUseMasks m 0 e, ∑ l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e,
          ∑ r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e, ∑ d : NativeFramedOutcomes m accept 0 e,
            finish f (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d l (F ν)))
              (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d r (H μ))) := by
  intro e cap mode step raw D m default Public read observe left right F H E chars operator finish
  have h := mbqcOriginalRosterSeedSourceFourier_weighted P plans V x start a b aux
    equator₁ comp₁ equator₂ comp₂ K L ψ φ observe
  refine h.trans ?_
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  exact mbqcOriginalRosterSeedSelectedOutput_read P plans S V x start hCols a b aux (F ν) (H μ) selected read

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
