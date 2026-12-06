import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalFiber
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphGeometryCompose

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- Condition on one original job's rank and color fiber while keeping
its high reference on the shared original source row. The fiber's
intermediate chart does not condition or reweight that reference. -/
theorem originalRankedGraphPhysicalHigh_masterFiber {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior Vfy : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0)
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
      (w : ∀ k c, MBQCOriginalRosterCoherentSide P.n (plans k c) S 0)
      (selected : ∀ k c, A ↪ Rows (plans k c))
      (columns : ∀ k c, ∀ i : Fin (plans k c).length, 0 < (plans k c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → Qubits m → Prop) [DecidablePred (Function.uncurry active)]
      (observe : master.LiteralPhysicalPath → Equiv.Perm (Fin m) → Qubits m →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    (∀ f k c, active k c → ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (observe f k c)) →
    (∀ k c, active k c → u.cipher = (w k c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (hBase.trans (geom k c)) S 0)) →
    (∀ k c, active k c → mbqcOriginalRosterGeometryCharacters (hBase.trans (geom k c)) 0 u.charge = (w k c).charge) →
    (∀ k c, (w k c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans k c)) η) →
    (∀ k c i, i ∉ mbqcTouchedCopies (plans k c) marks → (w k c).charge i = 0) →
    let support (f : master.LiteralPhysicalPath) :=
      originalRankedPreparationDetectedSupport base address marks ((master.onPath f.1 f.2.1 master.terminal).transport hBase).pauli
    let row (f : master.LiteralPhysicalPath) (k : Equiv.Perm (Fin m)) (c : Qubits m) :=
      if active k c then originalRankedGraphPhysicalDiagonal master (hBase.trans (geom k c)) (columns k c)
        (w k c) (selected k c) aux (observe f k c) f else 0
    acceptedL1 (∑ f : master.LiteralPhysicalPath, (m.factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin m),
      ((2 : ℂ)^m)⁻¹ • ∑ c : Qubits m,
        if cutoff+1 ≤ (support f).card then (weight : ℂ) • row f k c else 0) ≤
      weight * ((3/4 : ℝ)^(cutoff+1) * refMass (liveReference (Live p) (amplitudeDensity (aux *ᵥ η))) u.cipher) := by
  intro m plans base address geom hBase w selected columns active inst observe hObserve hCipher hCharge hClear hTouched
    support row
  let E := mbqcOriginalRosterGeometryBasis hBase S 0
  let u₀ : MBQCOriginalRosterCoherentSide P.n base S 0 :=
    ⟨u.cipher.submatrix id E.symm,0,mbqcOriginalRosterGeometryCharacters hBase 0 u.charge⟩
  have hInput (k : Equiv.Perm (Fin m)) (c : Qubits m) (ok : active k c) :
      u₀.cipher = (w k c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom k c) S 0) := by
    let F := mbqcOriginalRosterGeometryBasis (geom k c) S 0
    let T := mbqcOriginalRosterGeometryBasis (hBase.trans (geom k c)) S 0
    have hT : E.trans F = T := mbqcOriginalRosterGeometryBasis_trans S 0 hBase (geom k c)
    change u.cipher.submatrix id E.symm = _
    rw [hCipher k c ok]
    change ((w k c).cipher.submatrix id T).submatrix id E.symm = (w k c).cipher.submatrix id F
    rw [← hT]
    ext a b
    change (w k c).cipher a (F (E (E.symm b))) = (w k c).cipher a (F b)
    rw [E.apply_symm_apply]
  have hFreq (k : Equiv.Perm (Fin m)) (c : Qubits m) (ok : active k c) :
      mbqcOriginalRosterGeometryCharacters (geom k c) 0 u₀.charge = (w k c).charge := by
    have h := mbqcOriginalRosterGeometryCharacters_trans 0 hBase (geom k c)
    exact (congrFun (congrArg DFunLike.coe h) u.charge).trans (hCharge k c ok)
  have h := originalRankedGraphPhysicalHigh_fiber front prior Vfy P lam C decode cap start master kind v d bits π
    before after order baseRank baseColors marks η hη aux cutoff weight hWeight hBase u₀ w selected columns active observe
    hObserve hInput hFreq hClear hTouched
  let Ω := amplitudeDensity (aux *ᵥ η)
  have hEq : u.cipher = u₀.cipher.submatrix id E := by
    ext a b
    change u.cipher a b = u.cipher a (E.symm (E b))
    rw [E.symm_apply_apply]
  have hRef : refMass (liveReference (Live p) Ω) u.cipher = refMass (liveReference (Live base) Ω) u₀.cipher :=
    (congrArg (refMass (liveReference (Live p) Ω)) hEq).trans
      (originalRankedGraphLiteralReference_geometry hBase Ω u₀.cipher)
  rw [hRef]
  exact h

end

end QSampVerif.HNTest.NativeMeasurement
