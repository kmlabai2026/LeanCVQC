import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPositiveCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- A shared source Fourier letter supplies the physical diagonal on
an admitted private roster, with the exact supported graph reader at
its transported Bell, edge and terminal paths. -/
theorem originalRankedGraphSourceCell_valid {A O S : Type*} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {P : Prover} {front prior Vfy : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {r m stop cap : ℕ} [NeZero r] {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap (stop+1))
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : Ref r m S → ℂ)
    (K : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial → Source P r S)
    (L : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source P r S)
    (ν : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns) (selected : A ↪ Rows q)
    (active : Bool) (log : RSPAttemptLog) (witness : Seed q → Str × Transcript)
    (a : Outcome P.steps[stop]?)
    (read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
      (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref r m S)
      front prior Vfy P lam C stop r decode q columns witness log selected read)
    (hCoeff : active = true → ∀ key : Fin (mbqcPlanVertices p) → Key,
      K (originalGraphSourceWord p (hp ▸ fit) marks equatorial key) =
        L (originalGraphSourceWord q (hq ▸ fit) marks equatorial (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm))) :
    ∃ letter : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial,
      (∀ key : Fin (mbqcPlanVertices p) → Key,
        originalGraphSourceWord q (hq ▸ fit) marks equatorial (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm) =
          letter (originalGraphSourceWord p (hp ▸ fit) marks equatorial key)) ∧
      let u := originalGraphSourceCommonSide p hp fit marks equatorial H conjugate pauli count bound η K ν
      let v := originalGraphSourceCommonSide q hq fit marks equatorial H conjugate pauli count bound η L (letter ν)
      let observe (f : master.LiteralPhysicalPath) := let t := master.literalPhysicalPathEquiv geom f; read a t.1 t.2.2
      let cell : OriginalRankedGraphPositiveCell master A O q := ⟨geom,v,selected,columns,active,observe⟩
      cell.Valid front prior Vfy lam C decode marks η u := by
  obtain ⟨letter,hLetter,hGeometry⟩ := originalGraphSourceCommonSide_geometry geom hp hq fit marks equatorial
    H conjugate pauli count bound η K L
  refine ⟨letter,hLetter,⟨?_,?_,?_,rfl,?_⟩⟩
  · intro f h
    let t := master.literalPhysicalPathEquiv geom f
    exact (hObserve h).toSelectedGraphObserver a t.1 t.2.2
  · intro h
    exact (hGeometry (hCoeff h) ν).1
  · intro h
    exact (hGeometry (hCoeff h) ν).2
  · intro i hi
    exact originalGraphSourceCommonSide_charge_zero q hq fit marks equatorial H conjugate pauli count bound η L (letter ν) i hi

end

end QSampVerif.HNTest.NativeMeasurement
