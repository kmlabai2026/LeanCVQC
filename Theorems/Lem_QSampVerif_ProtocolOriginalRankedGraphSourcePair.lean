import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPairCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceCell
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceExtend

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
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

/-- Install both authenticated source arms on the same original
ranked chart. At an active roster these are the literal guarded
coefficients and the original selected observer. The two incoming
ciphertext charges also agree on the full rank law. -/
theorem originalRankedGraphSourcePair_valid {A O S : Type*} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {P : Prover} {front prior Vfy : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {r m stop cap : ℕ} [NeZero r] {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap (stop+1))
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Den P) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ) (η : Ref r m S → ℂ)
    (KL KR : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial → Source P r S)
    (LL LR : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source P r S)
    (ν ω : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns) (selected : A ↪ Rows q)
    (active : Bool) (log : RSPAttemptLog) (witness : Seed q → Str × Transcript) (a : Outcome P.steps[stop]?)
    (read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
       Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
       (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : active = true → protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref r m S)
      front prior Vfy P lam C stop r decode q columns witness log selected read) :
    let PKey := originalGraphSourceWord p (hp ▸ fit) marks equatorial
    let QKey (key : Fin (mbqcPlanVertices p) → Key) := originalGraphSourceWord q (hq ▸ fit) marks equatorial
      (key ∘ (finCongr (congrArg mbqcVertexCount geom)).symm)
    (active = true → ∀ key, KL (PKey key) = LL (QKey key) ∧ KR (PKey key) = LR (QKey key)) →
    ∃ (L' R' : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source P r S)
      (EL ER : OriginalGraphSourceLabels p (hp ▸ fit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial),
      (active = true → L' = LL ∧ R' = LR) ∧
      (∀ key, QKey key = EL (PKey key) ∧ QKey key = ER (PKey key)) ∧
      let src (plans : List MBQCCopyPlan) (h : m = mbqcPlanVertices plans) :=
        originalGraphSourceCommonSide plans h fit marks equatorial H conjugate pauli count bound η
      let u := src p hp KL ν
      let v := src p hp KR ω
      let l := src q hq L' (EL ν)
      let b := src q hq R' (ER ω)
      let obs (f : master.LiteralPhysicalPath) := let t := master.literalPhysicalPathEquiv geom f; read a t.1 t.2.2
      let cell : OriginalRankedGraphPairCell master A O q := ⟨geom,l,b,selected,columns,active,obs⟩
      (∀ f, ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (cell.guardedObserver f)) ∧
      (∀ frame, (cell.arm false frame).Valid front prior Vfy lam C decode marks η u ∧
        (cell.arm true frame).Valid front prior Vfy lam C decode marks η v) ∧
      u.cipher = l.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geom (Ref r m S) 0) ∧
      v.cipher = b.cipher.submatrix id (mbqcOriginalRosterGeometryBasis geom (Ref r m S) 0) ∧
      mbqcOriginalRosterGeometryCharacters geom 0 u.charge = l.charge ∧
      mbqcOriginalRosterGeometryCharacters geom 0 v.charge = b.charge := by
  intro PKey QKey hCoeff
  obtain ⟨L',hLeft,EL,hEL,hLC⟩ := originalGraphSourceCommonSide_extend geom hp hq fit marks equatorial H conjugate pauli
    count bound η KL LL (active = true) (fun h key => (hCoeff h key).1)
  obtain ⟨R',hRight,ER,hER,hRC⟩ := originalGraphSourceCommonSide_extend geom hp hq fit marks equatorial H conjugate pauli
    count bound η KR LR (active = true) (fun h key => (hCoeff h key).2)
  refine ⟨L',R',EL,ER,fun h => ⟨hLeft h,hRight h⟩,fun key => ⟨hEL key,hER key⟩,?_⟩
  intro src u v l b obs cell
  have hObs (f : master.LiteralPhysicalPath) (h : active = true) :
      ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (obs f) := by
    let t := master.literalPhysicalPathEquiv geom f
    exact (hObserve h).toSelectedGraphObserver a t.1 t.2.2
  have hGuard (f : master.LiteralPhysicalPath) :
      ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (cell.guardedObserver f) := by
    by_cases h : active = true
    · simpa only [cell,OriginalRankedGraphPairCell.guardedObserver,h,if_true] using hObs f h
    · intro pay
      exact Or.inl (by simp only [cell,OriginalRankedGraphPairCell.guardedObserver,if_neg h,Pi.zero_apply])
  have hOff (F : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source P r S)
      (z : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial) (i : Fin q.length) (hi : i ∉ mbqcTouchedCopies q marks) :
      (src q hq F z).charge i = 0 :=
    originalGraphSourceCommonSide_charge_zero q hq fit marks equatorial H conjugate pauli count bound η F z i hi
  refine ⟨hGuard,?_,(hLC ν).1,(hRC ω).1,(hLC ν).2,(hRC ω).2⟩
  intro frame
  exact ⟨⟨hObs,fun _ => (hLC ν).1,fun _ => (hLC ν).2,rfl,hOff L' (EL ν)⟩,
    ⟨hObs,fun _ => (hRC ω).1,fun _ => (hRC ω).2,rfl,hOff R' (ER ω)⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement
