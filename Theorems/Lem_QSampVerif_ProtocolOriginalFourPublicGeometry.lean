import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterPublicPath
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TriorthogonalCCZ

/-- For fixed original disclosure choices, varying the terminal pad records
preserves the physical Four commands and the selected wire placement. -/
theorem originalRosterPublicGeometry_eq {v d bits base ambient sourceRounds gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (hPerm : π = π') (hTapes : tapes = tapes') :
    L.originalWirePlacement = R.originalWirePlacement ∧
    (∀ r : Fin (rounds jobs d), (L.leaves r).selected = (R.leaves r).selected) ∧
    (∀ j : Fin jobs.length, L.originalJobSecret j = R.originalJobSecret j) := by
  subst π'
  subst tapes'
  exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

/-- Varying source and graph pad coins at a fixed preparation-coin suffix
keeps the original disclosure, Four geometry and CCZ order table fixed. -/
theorem originalRosterPublicGeometry_eq_of_tapeSuffix
    {d bits base ambient sourceRounds gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (left right : Str) {keys keys' : List Str}
    (L : FourRosterReplay (Nat.clog 3 ((protocolScale lam C.encode.length)^3)) d bits base ambient sourceRounds gates reports
      (protocolPrivatePermutation lam C boundary left) (protocolPreparationJobs lam C)
      (protocolPreparationRunTapes lam C boundary left) keys)
    (R : FourRosterReplay (Nat.clog 3 ((protocolScale lam C.encode.length)^3)) d bits base ambient sourceRounds gates reports
      (protocolPrivatePermutation lam C boundary right) (protocolPreparationJobs lam C)
      (protocolPreparationRunTapes lam C boundary right) keys')
    (hSuffix : left.drop boundary = right.drop boundary) :
    let jobs := protocolPreparationJobs lam C
    protocolPrivatePermutation lam C boundary left = protocolPrivatePermutation lam C boundary right ∧
    protocolPreparationReveal lam C boundary left = protocolPreparationReveal lam C boundary right ∧
    protocolDistillationOrderTable lam C boundary left = protocolDistillationOrderTable lam C boundary right ∧
    L.originalWirePlacement = R.originalWirePlacement ∧
    (∀ r : Fin (rounds jobs d), (L.leaves r).selected = (R.leaves r).selected) ∧
    ∀ j : Fin jobs.length, L.originalJobSecret j = R.originalJobSecret j := by
  intro jobs
  obtain ⟨hPerm,_,hReveal,hOrder⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary left right le_rfl hSuffix
  have hTapes := (protocolPreparationTapes_eq_of_drop lam C boundary boundary left right le_rfl hSuffix).2
  exact ⟨hPerm,hReveal,hOrder,L.originalRosterPublicGeometry_eq R hPerm hTapes⟩

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
