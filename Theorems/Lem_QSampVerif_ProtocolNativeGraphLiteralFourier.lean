import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierSelectedRead
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- An original signed raw path may use its common selected-pad observer
throughout the whole seed average. Rejected paths have zero graph density. -/
theorem originalGraphSeedAverage_observe {A O : Type*}
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (selected : A ↪ Rows plans)
    (read : Seed plans → Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] (O → ℂ)) :
    let pad (seed : Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected
    let pass (seed : Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) V x
        (originalGraphSeedHistory P plans V x start a b (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    ∀ (u v : Seed plans → MBQCOriginalRosterCoherentSide P.n plans S 0),
    let state (seed : Seed plans) := mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (u seed) (v seed) seed
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans, read seed (state seed)) =
      (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans, observe (pad seed) (state seed)) := by
  intro pad pass hRead u v state
  apply congrArg ((Fintype.card (Seed plans) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro seed _
  exact originalGraphSeedDensity_observe P plans V x start a b aux (u seed) (v seed) seed
    (observe (pad seed)) (read seed) (hRead seed)

/-- The selected-pad reader matches its exact terminal replay definition
when it only uses the surviving binary pads. -/
theorem originalGraphSeedSelectedReadout_observe {A O : Type*}
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (selected : A ↪ Rows plans)
    (observe : (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] (O → ℂ)) (seed : Seed plans) :
    mbqcOriginalRosterSeedSelectedReadout P plans S V x start hCols a selected (fun _ _ => observe) seed =
      observe (mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected) := rfl

/-- Fourier-expand the actual guarded signed seed average with one
common downstream observer on the selected terminal pad table. -/
theorem originalGraphSeedFourier_observed {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (equator₁ : Fin e₁ ↪ Vertices plans) (comp₁ : Fin z₁ ↪ Vertices plans)
    (equator₂ : Fin e₂ ↪ Vertices plans) (comp₂ : Fin z₂ ↪ Vertices plans)
    (K : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ) (selected : A ↪ Rows plans)
    (read : Seed plans → Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] (O → ℂ)) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let pad (seed : Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected
    let pass (seed : Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) V x
        (originalGraphSeedHistory P plans V x start a b (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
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
    let finish (f : Public) (u v : MBQCOriginalRosterCoherentSide P.n plans S e) : O → ℂ :=
      (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          observe p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ u) (operator f τ v)
            (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chars u.charge) (chars v.charge))
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ seed : Seed plans,
      read seed (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (left seed) (right seed) seed)) =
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
  intro e cap mode step raw D m default Public pad pass hRead left right F H E chars operator finish
  have hAverage := originalGraphSeedAverage_observe P plans S V x start hCols a b aux selected read observe hRead left right
  have hFourier := mbqcOriginalRosterSeedSourceFourier_selectedRead P plans S V x start hCols a b aux
    equator₁ comp₁ equator₂ comp₂ K L ψ φ selected (fun _ _ => observe)
  simp only [originalGraphSeedSelectedReadout_observe] at hFourier
  exact hAverage.trans hFourier

end

end QSampVerif.HNTest.NativeMeasurement
