import Theorems.Lem_QSampVerif_RSPTagTableRuntime
import Theorems.Lem_QSampVerif_RSPInitialKeySequence

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The private retained summary carries the attempt address, tag labels,
and computation label for each kept preparation. -/
def rspLoggedRetainedFields (log : RSPAttemptLog) (j : Fin 3) : List Str :=
  ![log.retained.reverse.map (fun row => unary row.attempt),
    rspLoggedTagRows log,
    log.retained.reverse.map (fun row => (rspComputationLabel row).encode)] j

theorem rspLoggedRetainedFields_length (log : RSPAttemptLog) (j : Fin 3) :
    (rspLoggedRetainedFields log j).length = log.retained.length := by
  fin_cases j <;> simp [rspLoggedRetainedFields,rspLoggedTagRows]

/-- A row-oriented encoding of the retained fields, preserving their
chronological order. -/
def rspLoggedRetainedWord (log : RSPAttemptLog) : Str :=
  tup [tup ((List.range log.retained.length).map fun i =>
    tup (List.ofFn fun j => (rspLoggedRetainedFields log j).getD i [])),unary log.retained.length]

/-- Project any of the three actual retained fields in polynomial time.
No source coin parsing or secret key enters this projection. -/
theorem rspLoggedRetainedField_polytime (j : Fin 3) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ log : RSPAttemptLog,
      f (rspLoggedRetainedWord log) = tup (rspLoggedRetainedFields log j) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun k : Fin 2 => tupField_polytime k)
  obtain ⟨project,hProject,hp⟩ := tupField_polytime j
  let one (w : Str) := selfDelim (project (lookup (tup [field 1 w,field 0 w])))
  have hOne : PolyTimeComputable one :=
    StringTransducers.selfDelim_polytime.comp (hProject.comp (hLookup.comp ((hField 1).tup2 (hField 0))))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hOne
  refine ⟨f,hf,?_⟩
  intro log
  let n := log.retained.length
  let row (i : ℕ) := tup (List.ofFn fun k => (rspLoggedRetainedFields log k).getD i [])
  let rows := (List.range n).map row
  have hSingle (i : ℕ) (hi : i < n) :
      one (tup [tup rows,unary i]) = selfDelim ((rspLoggedRetainedFields log j).getD i []) := by
    let w := tup [tup rows,unary i]
    have hRows : field 0 w = tup rows := hF 0 ![tup rows,unary i]
    have hIndex : field 1 w = unary i := hF 1 ![tup rows,unary i]
    have hLen : i < rows.length := by simpa only [rows,List.length_map,List.length_range] using hi
    change selfDelim (project (lookup (tup [field 1 w,field 0 w]))) = _
    rw [hRows,hIndex,hl rows i hLen]
    have hAt : rows[i] = row i := by simp [rows]
    rw [hAt]
    exact congrArg selfDelim (hp (fun k => (rspLoggedRetainedFields log k).getD i []))
  change f (tup [tup rows,unary n]) = _
  rw [hs]
  change (List.range n).flatMap (fun i => one (tup [tup rows,unary i])) = _
  rw [List.flatMap_congr (fun i hi => hSingle i (List.mem_range.mp hi))]
  have he : (List.range n).map (fun i => (rspLoggedRetainedFields log j).getD i []) = rspLoggedRetainedFields log j := by
    apply List.ext_getElem
    · simpa only [List.length_map,List.length_range] using (rspLoggedRetainedFields_length log j).symm
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hj]
  calc
    _ = tup ((List.range n).map (fun i => (rspLoggedRetainedFields log j).getD i [])) := by
      simp only [tup,List.flatMap_map]
    _ = _ := congrArg tup he

/-- The grouped retained addresses produce the same public Bell request
without revealing the private labels from either protected field. -/
theorem rspLoggedTagMessage_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (r : ℕ) (log : RSPAttemptLog),
      f (tup [unary r,rspLoggedRetainedWord log]) = rspVerifierTagMessage r log := by
  obtain ⟨addresses,hAddresses,ha⟩ := rspLoggedRetainedField_polytime 0
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => tup [field 0 w,addresses (field 1 w)],(hField 0).tup2 (hAddresses.comp (hField 1)),?_⟩
  intro r log
  change tup [field 0 (tup [unary r,rspLoggedRetainedWord log]),addresses (field 1 (tup [unary r,rspLoggedRetainedWord log]))] = _
  rw [show field 0 (tup [unary r,rspLoggedRetainedWord log]) = unary r from hF 0 ![unary r,rspLoggedRetainedWord log],
    show field 1 (tup [unary r,rspLoggedRetainedWord log]) = rspLoggedRetainedWord log from hF 1 ![unary r,rspLoggedRetainedWord log],
    ha]
  rfl

end QSampVerif.HNTest
