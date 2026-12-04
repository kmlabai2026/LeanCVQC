import Theorems.Lem_QSampVerif_NativeSourceStoppedSparseMoment
import Theorems.Lem_QSampVerif_NativeSourceSparseProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceRawDensityChronology

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

/-- A marked positive branch selects the physical G/B outcome dictated
by its family. Ordinary draws leave the side filter inactive. -/
def nativeSourceSelectedReport {P : Prover} {i : ℕ} (right : Bool)
    (policy : SourceSubstitution SourceDefectFamily) (p : ScheduledHistoryReport P i) : Bool :=
  match policy with
  | .abort => false
  | .paired family => p.2.1.1 == (if right then (sourceDefectPair family.2).2 else (sourceDefectPair family.2).1)
  | .real | .ideal => true

/-- The positive source mass weights the original chronological raw
branches by their local side guards. Its terminal condition is the same
score and shortage check on the protected original history. -/
theorem nativeSourceSparseAcceptedMass_eq_selectedHistory {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits) :
    let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
    let policy := rspIndexedMarkedPolicy C₀ d modes coins x.tape
    let keep := x.retain S C₀ κ L d modes
    let allow (j : ℕ) (p : ScheduledHistoryReport P j) := nativeSourceSelectedReport right (policy j) p
    let labels := x.protectedLabel (P := P) S reference C₀ d κ L modes code clip
    let request := rspIndexedRequest C₀ d modes coins
    let ψ := nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor keep) (zeroState P.n) rounds
    nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x =
      ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
        if rspAttemptChecks C₀ d modes.length (nativeSourceProtectedLog modes.length rounds request (labels p)) then
          nativeRawHistoryWeight (fun j r => if allow j r then 1 else 0) rounds p * bornWeight (ψ p)
        else 0 := by
  intro coins policy keep allow labels request ψ
  unfold nativeSourceSparseAcceptedMass
  apply Finset.sum_congr rfl
  intro p _
  let c := x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
  let log := nativeSourceProtectedLog modes.length rounds request (labels p)
  let pass := rspAttemptChecks C₀ d modes.length log
  let live := ∀ i : Fin rounds, allow i.val (nativeArenaHistoryGet rounds p i.val i.isLt) = true
  have hLive : c.aborted = false ↔ live := by
    refine (x.live_iff_localSides S right (sourceFirstDecoder code) C₀ d κ L clip modes p).trans ?_
    apply forall_congr'
    intro i
    let r := nativeArenaHistoryGet rounds p i.val i.isLt
    have h (u : SourceSubstitution SourceDefectFamily) :
        (match u with
        | .abort => False
        | .paired family => r.2.1.1 = (if right then (sourceDefectPair family.2).2 else (sourceDefectPair family.2).1)
        | .real | .ideal => True) ↔ nativeSourceSelectedReport right u r = true := by
      cases u <;> simp [nativeSourceSelectedReport]
    exact h (policy i.val)
  have hOriginal : rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted = (!c.aborted && pass) :=
    x.accepted_eq_protectedLog S reference right C₀ d κ L modes code clip p
  have hWeight : nativeRawHistoryWeight (fun j r => if allow j r then 1 else 0) rounds p = if live then 1 else 0 :=
    nativeRawHistoryWeight_indicator allow rounds p
  change (if rspMarkedAccepted C₀ modes.length d c.keeps.val c.tests.val c.wins.val c.aborted then bornWeight (ψ p) else 0) =
    if pass then nativeRawHistoryWeight (fun j r => if allow j r then 1 else 0) rounds p * bornWeight (ψ p) else 0
  rw [hOriginal,hWeight]
  cases hAbort : c.aborted with
  | false =>
    have h : live := hLive.mp hAbort
    cases pass <;> simp [h]
  | true =>
    have h : ¬live := fun h => Bool.noConfusion (hAbort.symm.trans (hLive.mpr h))
    cases pass <;> simp [h]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
