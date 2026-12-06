import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalFiber

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The original graph diagonal at one private roster, on the common
physical paths of the master graph record. The profile indicator
restricts the contribution while leaving the original roster law. -/
structure OriginalRankedGraphPositiveCell {P : Prover} {p : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] {cap start : ℕ} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (A O : Type*) (q : List MBQCCopyPlan) where
  geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions
  side : MBQCOriginalRosterCoherentSide P.n q S 0
  selected : A ↪ Rows q
  columns : ∀ i : Fin q.length, 0 < q[i].shape.columns
  active : Bool
  observe : master.LiteralPhysicalPath → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)

namespace OriginalRankedGraphPositiveCell

variable {P : Prover} {p q r : List MBQCCopyPlan} {S A O : Type*} [Fintype S] [DecidableEq S]
    {cap start : ℕ} {master : MBQCOriginalRankedGraphRecord P p S cap start}

/-- Read the exact original selected diagonal when its profile is active. -/
def output [Fintype A] (C : OriginalRankedGraphPositiveCell master A O q) (aux : Matrix S S ℂ)
    (f : master.LiteralPhysicalPath) : O → ℂ :=
  if C.active then originalRankedGraphPhysicalDiagonal master C.geometry C.columns C.side C.selected aux (C.observe f) f
  else 0

/-- Carry the actual source arm and observer through an equality of
full literal plans, as produced by the original rank/color decoder. -/
def replan (h : q = r) (C : OriginalRankedGraphPositiveCell master A O q) : OriginalRankedGraphPositiveCell master A O r :=
  h ▸ C

theorem replan_output [Fintype A] (h : q = r) (C : OriginalRankedGraphPositiveCell master A O q)
    (aux : Matrix S S ℂ) (f : master.LiteralPhysicalPath) :
    (C.replan h).output aux f = C.output aux f := by
  subst r
  rfl

/-- Every actual row in the fiber is compared with the one shared
source diagonal before its original graph path is read. -/
structure Valid [Fintype O] [DecidableEq O] (C : OriginalRankedGraphPositiveCell master A O q)
    (front prior Vfy : ClassicalVerifier) (lam : ℕ) (target : TargetCircuit) (decode : Str → Option O)
    {K : ℕ} (marks : Finset (Fin K)) (η : S → ℂ) (u : MBQCOriginalRosterCoherentSide P.n p S 0) : Prop where
  observer : ∀ f, C.active = true → ProtocolNativeSelectedGraphObserver front prior Vfy P lam target decode (C.observe f)
  cipher : C.active = true → u.cipher = C.side.cipher.submatrix id (mbqcOriginalRosterGeometryBasis C.geometry S 0)
  charge : C.active = true → mbqcOriginalRosterGeometryCharacters C.geometry 0 u.charge = C.side.charge
  clear : C.side.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput q) η
  untouched : ∀ i : Fin q.length, i ∉ mbqcTouchedCopies q marks → C.side.charge i = 0

theorem Valid.replan [Fintype O] [DecidableEq O] {front prior Vfy : ClassicalVerifier} {lam : ℕ} {target : TargetCircuit}
    {decode : Str → Option O} {K : ℕ} {marks : Finset (Fin K)} {η : S → ℂ}
    {u : MBQCOriginalRosterCoherentSide P.n p S 0} {C : OriginalRankedGraphPositiveCell master A O q}
    (H : C.Valid front prior Vfy lam target decode marks η u) (h : q = r) :
    (C.replan h).Valid front prior Vfy lam target decode marks η u := by
  subst r
  exact H

end OriginalRankedGraphPositiveCell

end

end QSampVerif.HNTest.NativeMeasurement
