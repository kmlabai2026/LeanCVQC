import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralUnion
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPathEquiv
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralReference

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- Evaluate the authenticated selected diagonal on a common literal
physical path, transported to the roster on which its source arm lives. -/
def originalRankedGraphPhysicalDiagonal {A O S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {P : Prover} {cap start : ℕ} {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (side : MBQCOriginalRosterCoherentSide P.n q S 0) (selected : A ↪ Rows q) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (f : master.LiteralPhysicalPath) : O → ℂ :=
  let r := (master.onPath f.1 f.2.1 f.2.2).transport geom
  r.selectedPairedOutput columns side side r.frames r.frames selected aux observe

/-- The high accepted mass of a positive original graph arm on a
common physical record, evaluated at one actual ranked job. The raw
summation stays on the common physical edge, terminal and Pauli
records even while the chosen job's original ranks and colors vary. -/
theorem originalRankedGraphPhysicalHigh_fiber {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (kind : PreparationTreeKind) (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies d))) (baseColors : Qubits (kind.copies d))
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (cutoff : ℕ)
    (weight : ℝ) (hWeight : 0 ≤ weight) :
    let m := kind.copies d
    let plans := originalRankedPreparationPlans kind v d bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v d bits π before after order baseRank baseColors
    let geom (k : Equiv.Perm (Fin m)) (c : Qubits m) :=
      originalRankedPreparationPlans_geometry kind v d bits π before after order baseRank k baseColors c
    ∀ (hBase : p.map MBQCCopyPlan.dimensions = base.map MBQCCopyPlan.dimensions)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ k c, MBQCOriginalRosterCoherentSide P.n (plans k c) S 0)
      (selected : ∀ k c, A ↪ Rows (plans k c))
      (columns : ∀ k c, ∀ i : Fin (plans k c).length, 0 < (plans k c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → Qubits m → Prop) [DecidablePred (Function.uncurry active)]
      (observe : master.LiteralPhysicalPath → Equiv.Perm (Fin m) → Qubits m →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    (∀ f k c, active k c → ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (observe f k c)) →
    (∀ k c, active k c → u.cipher = (w k c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom k c) S 0)) →
    (∀ k c, active k c → mbqcOriginalRosterGeometryCharacters (geom k c) 0 u.charge = (w k c).charge) →
    (∀ k c, (w k c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans k c)) η) →
    (∀ k c i, i ∉ mbqcTouchedCopies (plans k c) marks → (w k c).charge i = 0) →
    let support (f : master.LiteralPhysicalPath) :=
      originalRankedPreparationDetectedSupport base address marks
        ((master.onPath f.1 f.2.1 master.terminal).transport hBase).pauli
    let output (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) :=
      if active k c then
        originalRankedGraphPhysicalDiagonal master (hBase.trans (geom k c)) (columns k c)
          (w k c) (selected k c) aux (observe f k c) f else 0
    acceptedL1 (∑ f : master.LiteralPhysicalPath, (m.factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin m),
      ((2 : ℂ)^m)⁻¹ • ∑ c : Qubits m,
        if cutoff+1 ≤ (support f).card then (weight : ℂ) • output f k c else 0) ≤
      weight * ((3/4 : ℝ)^(cutoff+1) * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher) := by
  intro m plans base address geom hBase u w selected columns active inst observe hObserve hCipher hCharge hClear hTouched
    support output
  let R := master.transport hBase
  let E := master.literalPhysicalPathEquiv hBase
  have hPath (f : master.LiteralPhysicalPath) :
      (master.onPath f.1 f.2.1 f.2.2).transport hBase = R.onPath (E f).1 (E f).2.1 (E f).2.2 :=
    master.literalPhysicalPathEquiv_record hBase f
  have hSupport (f : master.LiteralPhysicalPath) : support f =
      originalRankedPreparationDetectedSupport base address marks (R.onPath (E f).1 (E f).2.1 R.terminal).pauli := by
    have h := congrArg (fun s : MBQCOriginalRankedGraphRecord P base S cap start =>
      originalRankedPreparationDetectedSupport base address marks s.pauli) (hPath f)
    exact h
  have hRead (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) :
      output f k c = if active k c then
        let q := (R.onPath (E f).1 (E f).2.1 (E f).2.2).transport (geom k c)
        q.selectedPairedOutput (columns k c) (w k c) (w k c) q.frames q.frames (selected k c) aux (observe f k c)
      else 0 := by
    unfold output originalRankedGraphPhysicalDiagonal
    rw [← hPath f,MBQCOriginalRankedGraphRecord.transport_trans]
  let high (f : master.LiteralPhysicalPath) (_ : Equiv.Perm (Fin m)) (_ : Qubits m) :=
    decide (cutoff+1 ≤ (support f).card)
  have hs (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) :
      high f k c =
        decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport base address marks
          (R.onPath (E f).1 (E f).2.1 R.terminal).pauli).card) :=
    congrArg (fun t : Finset (Fin m) => decide (cutoff+1 ≤ t.card)) (hSupport f)
  have h := originalRankedGraphLiteralHigh_fiber front prior Vfy P lam C decode cap start kind v d bits π before after order
    baseRank baseColors marks η hη aux cutoff weight hWeight output high R E u w selected columns active observe
    hObserve hCipher hCharge hClear hTouched hs hRead
  simpa only [high,decide_eq_true_eq] using h

end

end QSampVerif.HNTest.NativeMeasurement
