import Theorems.Lem_QSampVerif_ProtocolNativeGraphLiteralFourier

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] NativeFixedTranscript.Path

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- Average a fixed raw graph and terminal path through the actual
selected-pad observer, with the common original Bell response and the
marked-reply condition applied to each source Fourier kernel. -/
theorem originalGraphSeedFourier_guarded {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (plans : List MBQCCopyPlan) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    (front : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds plans))
    (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix Ref Ref ℂ)
    (bellK : Den P.n) (equator₁ : Fin e₁ ↪ Vertices plans) (comp₁ : Fin z₁ ↪ Vertices plans)
    (equator₂ : Fin e₂ ↪ Vertices plans) (comp₂ : Fin z₂ ↪ Vertices plans)
    (K : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
    (L : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans Ref 0 → ℂ) (selected : A ↪ Rows plans)
    (read : Seed plans → Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] (O → ℂ))
    (allow : Seed plans → Prop) (allowL : Label e₁ z₁ → Prop) (allowR : Label e₂ z₂ → Prop) :
    let book (s : Seed plans) := (mbqcOriginalRosterInputKeysEquiv plans).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    let K' ν := if allowL ν then bellK * K ν else 0
    let L' ν := if allowR ν then bellK * L ν else 0
    let left s : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨bellK * K (labelL s),ψ,fun _ _ => (0,0)⟩
    let right s : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨bellK * L (labelR s),φ,fun _ _ => (0,0)⟩
    let e := mbqcPlanEdgeRounds plans
    let cap := front.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e edge [])
    let D := mbqcOriginalRosterCuts plans Ref cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans Ref cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let pad (seed : Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge seed ∘ selected
    let pass (seed : Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) front x
        (originalGraphSeedHistory P plans front x start edge terminal (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    let F := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ K' ψ
    let H := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ L' φ
    let E := mbqcOriginalRosterTerminalFlatEquiv plans Ref (k := e) le_rfl hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters plans (k := e) le_rfl hCols
    let operator (f : Public) (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans Ref e) :
        Matrix (Qubits P.n) ((Rows plans → Bool) × Ref) ℂ :=
      (mbqcOriginalRosterTerminalOperator P plans Ref cap start mode raw terminal f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo (S := Ref) τ
    let finish (f : Public) (u v : MBQCOriginalRosterCoherentSide P.n plans Ref e) : O → ℂ :=
      (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          observe p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ u) (operator f τ v)
            (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chars u.charge) (chars v.charge))
    (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ s : Seed plans, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left s) (right s) s)
      else 0) =
    ∑ ν : Label e₁ z₁, ∑ μ : Label e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        let angle := mbqcOriginalRosterAngles D default 0 e f
        let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
        let accept j := (D j).accept
        let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
        let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans Ref) hEnd)
        ∑ q : FutureUseMasks m 0 e, ∑ l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e,
          ∑ r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e, ∑ d : NativeFramedOutcomes m accept 0 e,
            finish f (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d l (F ν)))
              (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d r (H μ))) := by
  intro book labelL labelR hAllowL hAllowR K' L' left right e cap mode step raw D m default Public pad pass hRead
    F H E chars operator finish
  let left' (s : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨K' (labelL s),ψ,fun _ _ => (0,0)⟩
  let right' (s : Seed plans) : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨L' (labelR s),φ,fun _ _ => (0,0)⟩
  have hMove : (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ s : Seed plans, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left s) (right s) s)
      else 0) = (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ s : Seed plans,
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left' s) (right' s) s)) := by
    apply congrArg ((Fintype.card (Seed plans) : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hLeft : left' s = {left s with cipher := if allow s then (left s).cipher else 0} := by
      unfold left' K' left
      rw [propext (hAllowL s)]
    have hRight : right' s = {right s with cipher := if allow s then (right s).cipher else 0} := by
      unfold right' L' right
      rw [propext (hAllowR s)]
    rw [hLeft,hRight,mbqcOriginalRosterSeedCoherentDensity_guarded]
    split <;> simp only [map_zero]
  exact hMove.trans (originalGraphSeedFourier_observed P plans Ref front x start hCols edge terminal aux
    equator₁ comp₁ equator₂ comp₂ K' L' ψ φ selected read observe hRead)

end

end QSampVerif.HNTest.NativeMeasurement
