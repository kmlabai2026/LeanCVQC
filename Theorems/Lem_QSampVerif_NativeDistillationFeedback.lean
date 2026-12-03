import Theorems.Lem_QSampVerif_NativeDistillationAccept
import Theorems.Lem_QSampVerif_NativeTrapReportPermutation

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TrapCode PauliBinary

/-- An authenticated measured register, retaining the physical raw
report, the basis and the shifted key tracked by the verifier. -/
structure DistillationReportInput (v : ℕ) where
  basis : MeasurementBasis
  pad : Pad (Positions v)
  raw : Report v

private def DistillationReportInput.code {v : ℕ} (π : Equiv.Perm (Positions v)) (r : DistillationReportInput v) : Str :=
  nativeTrapReadoutRequest v r.basis π r.pad r.raw

private noncomputable def DistillationReportInput.decode {v : ℕ} (π : Equiv.Perm (Positions v)) (r : DistillationReportInput v) : Option Bool :=
  r.basis.decode v π r.pad r.raw

private theorem reportFixedWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ o : Option Bool, f (encOptBool o) = fixedOptionWord o := by
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 2 (fun w => [w.getD 0 false,w.getD 1 false])
  refine ⟨f,hf,?_⟩
  intro o
  rw [h _ (by cases o <;> simp [encOptBool])]
  cases o <;> rfl

private theorem checkedReports_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (rs : List (DistillationReportInput v)),
      f (tup (rs.map (DistillationReportInput.code π))) =
        (rs.map (DistillationReportInput.decode π)).flatMap fixedOptionWord := by
  obtain ⟨read,hRead,hr⟩ := nativeTrapReportFromPermutation_polytime
  obtain ⟨fixed,hFixed,h⟩ := reportFixedWidth_polytime
  obtain ⟨f,hf,he⟩ := StackMachineComposition.TupleMap.map_polytime (hFixed.comp hRead)
  refine ⟨f,hf,?_⟩
  intro v π rs
  rw [he,List.flatMap_map,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  change fixed (read (nativeTrapReadoutRequest v r.basis π r.pad r.raw)) = _
  rw [hr,h]
  rfl

/-- The original three one-block readouts, with their independent keys
and the public basis label of each discarded copy. -/
def singleDistillationReadRequest {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → DistillationReportInput v) : Str :=
  tup [[false],tup ((List.ofFn r).map (DistillationReportInput.code π))]

/-- The six original reports of a pair are kept in measured-copy order. -/
def pairDistillationReadRequest {v : ℕ} (π : Equiv.Perm (Positions v))
    (r : Fin 3 → Fin 2 → DistillationReportInput v) : Str :=
  tup [[true],tup ((List.ofFn fun i : Fin (3*2) => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).map
    (DistillationReportInput.code π))]

open Classical in
/-- The physical feedback check for one four-to-one node. Every
individual report is unpadded, unpermuted and authenticated before the
logical correction supports are tested. -/
theorem nativeDistillationFeedback_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    (∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → DistillationReportInput v),
      f (singleDistillationReadRequest π r) = [decide (acceptSingleDistillation (fun i => (r i).decode π))]) ∧
    (∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (r : Fin 3 → Fin 2 → DistillationReportInput v),
      f (pairDistillationReadRequest π r) = [decide (acceptPairDistillation (fun i q => (r i q).decode π))]) := by
  obtain ⟨report,hReport,hr⟩ := checkedReports_polytime
  obtain ⟨support,hSupport,hs,hp⟩ := distillationSupport_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  refine ⟨fun w => support (field 0 w ++ report (field 1 w)),hSupport.comp ((hField 0).append (hReport.comp (hField 1))),?_,?_⟩
  · intro v π r
    let records := tup ((List.ofFn r).map (DistillationReportInput.code π))
    let w := tup [[false],records]
    change support (field 0 w ++ report (field 1 w)) = _
    rw [show field 0 w = [false] from hF 0 ![[false],records],show field 1 w = records from hF 1 ![[false],records]]
    change support ([false] ++ report (tup ((List.ofFn r).map (DistillationReportInput.code π)))) = _
    rw [hr,List.map_ofFn]
    exact hs (fun i => (r i).decode π)
  · intro v π r
    let rows := List.ofFn fun i : Fin (3*2) => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    let records := tup (rows.map (DistillationReportInput.code π))
    let w := tup [[true],records]
    change support (field 0 w ++ report (field 1 w)) = _
    rw [show field 0 w = [true] from hF 0 ![[true],records],show field 1 w = records from hF 1 ![[true],records]]
    change support ([true] ++ report (tup (rows.map (DistillationReportInput.code π)))) = _
    rw [hr]
    dsimp only [rows]
    rw [List.map_ofFn]
    exact hp (fun i q => (r i q).decode π)

end QSampVerif.Distillation
