import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart

set_option autoImplicit false
set_option maxHeartbeats 9300000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : I plans, Fin plans[j].shape.rows
private abbrev Live (plans : List MBQCCopyPlan) (k : ℕ) := ∀ j, MBQCOriginalRosterCopyWords plans k j
private abbrev V (plans : List MBQCCopyPlan) := Σ i : I plans, MBQCOriginalRosterVertex plans 0 i
private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Drop {A B : Type*} (e : A ↪ B) := {i : B // i ∉ Set.range e}

/-- Recover the actual complete prover raw replies from a paired
chronological raw-and-Pauli graph history. -/
def mbqcOriginalCoherentCipherHistory.rawTable {R : ℕ → Type} (m : ℕ → ℕ) (default : ∀ j, R j) :
    (k h : ℕ) → mbqcOriginalCoherentCipherHistory R m k h → ∀ j, R j
  | _,0,_,j => default j
  | k,h+1,(p,tail),j => if e : k = j then e ▸ p.1 else rawTable m default (k+1) h tail j

/-- The exact rectangular graph-and-terminal ciphertext coefficient
on the original retained placement, before any task-specific suffix. -/
def mbqcOriginalPreparationSelectedOperator {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (P : Prover) (plans : List MBQCCopyPlan) (cap start : ℕ)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (angles : MBQCOriginalCopyChoices (fun j =>
      (mbqcOriginalRosterCuts plans S cap mode (fun k => nativePacketProverStep P (start+k)) j).Angle)
      0 (mbqcPlanEdgeRounds plans))
    (decoded : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode
      (fun k => nativePacketProverStep P (start+k)) j).width)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans))
    (u : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ Rows plans)
    (τ : Rows plans → ZMod 4) :
    let e := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let m (j : ℕ) := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    mbqcOriginalCoherentCipherHistory R m 0 e →
      Path P (start+e) (mbqcOriginalTerminalSizes plans).sum →
      (Drop selected → Bool) → Matrix (Qubits P.n) ((A → Bool) × S) ℂ := by
  intro e step m R p tail z
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let j := physicalReadPathEnd 0 e
  have hj : e ≤ j := ((physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)).ge
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S hj hCols
  let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle plans S cap mode step) 0 e angles
  let advance (k : ℕ) (w : MBQCOriginalRosterCoherentSide P.n plans S k)
      (r : R k) (q : W m k × W m k) (c : Bool) : MBQCOriginalRosterCoherentSide P.n plans S (k+1) :=
    if hk : k < e then
      (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step r).nextSide (angle k) w q (decoded k) c
    else ⟨0,0,fun _ _ => 0⟩
  let out := p.run m advance 0 e b u
  let raw := mbqcOriginalCoherentCipherHistory.rawTable m (fun _ _ => false) 0 e p
  let H := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles τ
  let G := (H * out.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
  let f := mbqcOriginalRosterTerminalFlatCharacters plans hj hCols out.charge
  exact mbqcOriginalTerminalSelectedOperator selected τ G f z

/-- The exact selected preparation ciphertext preserves its canonical
reference, summing all original graph and terminal raw and Pauli rows
and the actual discarded ciphertext record. The public correction,
angles and Fourier choice are held fixed. -/
theorem mbqcOriginalPreparationSelectedOperator_reference {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S]
    (P : Prover) (plans : List MBQCCopyPlan) (cap start : ℕ)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (angles : MBQCOriginalCopyChoices (fun j =>
      (mbqcOriginalRosterCuts plans S cap mode (fun k => nativePacketProverStep P (start+k)) j).Angle)
      0 (mbqcPlanEdgeRounds plans))
    (decoded : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode
      (fun k => nativePacketProverStep P (start+k)) j).width)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans))
    (u : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ Rows plans)
    (τ : Rows plans → ZMod 4) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let e := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let m (j : ℕ) := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let G := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode angles decoded b u selected τ
    (∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
      ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
        ∑ z : Drop selected → Bool, refMass (liveReference (A → Bool) Ω) (G p tail z)) =
      refMass (liveReference (Live plans 0) Ω) u.cipher := by
  intro _ _ e step m R G
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let j := physicalReadPathEnd 0 e
  have hj : e ≤ j := ((physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)).ge
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S hj hCols
  let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle plans S cap mode step) 0 e angles
  let advance (k : ℕ) (w : MBQCOriginalRosterCoherentSide P.n plans S k)
      (r : R k) (q : W m k × W m k) (c : Bool) : MBQCOriginalRosterCoherentSide P.n plans S (k+1) :=
    if hk : k < e then
      (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step r).nextSide (angle k) w q (decoded k) c
    else ⟨0,0,fun _ _ => 0⟩
  let out (p : mbqcOriginalCoherentCipherHistory R m 0 e) := p.run m advance 0 e b u
  have hTime : 0+e ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add]; exact le_rfl
  have hRef : (liveReference (Rows plans → Bool) Ω).submatrix E E = liveReference (Live plans j) Ω := by
    unfold E mbqcOriginalRosterTerminalFlatEquiv
    apply mbqcLiveReference_reindex
  calc
    _ = ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e, refMass (liveReference (Live plans j) Ω) (out p).cipher := by
      apply Finset.sum_congr rfl
      intro p _
      let r := mbqcOriginalCoherentCipherHistory.rawTable m (fun _ _ => false) 0 e p
      let past := List.ofFn (fun k : Fin e => ((D k.val).message (angle k.val),List.ofFn (r k.val)))
      let send (tr : Transcript) := mbqcOriginalTerminalSend plans τ (tr.length-past.length)
      let f := mbqcOriginalRosterTerminalFlatCharacters plans hj hCols (out p).charge
      let K := (out p).cipher.submatrix id E.symm
      have h := mbqcOriginalTerminalSelectedResponse_reference P send (start+e) (mbqcOriginalTerminalSizes plans).sum
        past selected τ K f Ω
      change _ = refMass (liveReference (Rows plans → Bool) Ω) K at h
      have hK : refMass (liveReference (Rows plans → Bool) Ω) K =
          refMass (liveReference (Live plans j) Ω) (out p).cipher := by
        rw [refMass_reindex_columns,Equiv.symm_symm,hRef]
      exact h.trans hK
    _ = _ := mbqcOriginalRosterCoherentCipherHistory_uniformReference plans cap mode step angle decoded 0 e hTime Ω b u

/-- The original marked-description Fourier transform and complete
charged preparation replay preserve the exact average input reference.
The terminal coefficient is carried on the actual selected leaves. -/
theorem mbqcOriginalPreparationSelectedOperator_sourceReference {A S : Type*}
    [Fintype A] [Fintype S] [DecidableEq S] {x z : ℕ}
    (P : Prover) (plans : List MBQCCopyPlan) (cap start : ℕ)
    (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (angles : MBQCOriginalCopyChoices (fun j =>
      (mbqcOriginalRosterCuts plans S cap mode (fun k => nativePacketProverStep P (start+k)) j).Angle)
      0 (mbqcPlanEdgeRounds plans))
    (decoded : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode
      (fun k => nativePacketProverStep P (start+k)) j).width)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans))
    (equator : Fin x ↪ V plans) (comp : Fin z ↪ V plans)
    (K : ((Fin x → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis plans S 0 → ℂ) (selected : A ↪ Rows plans)
    (τ : Rows plans → ZMod 4) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let e := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let m (j : ℕ) := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let u := mbqcOriginalRosterSourceFourierSide equator comp K ψ
    let G ν := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode angles decoded b (u ν) selected τ
    (∑ ν, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
      ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
        ∑ a : Drop selected → Bool, refMass (liveReference (A → Bool) Ω) (G ν p tail a)) =
      (Fintype.card ((Fin x → ZMod 8) × (Fin z → ZMod 2)) : ℝ)⁻¹ *
        ∑ w, refMass (liveReference (Live plans 0) Ω) (K w) := by
  intro _ _ e step m R u G
  have hEach (ν : (Fin x → ZMod 8) × (Fin z → ZMod 2)) :
      (∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ a : Drop selected → Bool, refMass (liveReference (A → Bool) Ω) (G ν p tail a)) =
        refMass (liveReference (Live plans 0) Ω) (u ν).cipher :=
    mbqcOriginalPreparationSelectedOperator_reference P plans cap start hCols mode angles decoded b (u ν) selected τ Ω
  simp only [hEach]
  exact mbqcOriginalRosterSourceFourierStart_reference equator comp K ψ (liveReference (Live plans 0) Ω)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
