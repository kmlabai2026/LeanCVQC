import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralCutoff

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes protocolPrivatePermutation

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

/-- The original isolated rank/color cell has the exact graph plans and
original physical job offset read by its literal first-high test. -/
theorem originalRankedGraphLiteralFiberPlans (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j)
    (baseRank : Equiv.Perm (Fin (Copies lam C j))) (baseColors : Qubits (Copies lam C j)) :
    let jobs := protocolPreparationJobs lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let v := TargetOriginalCodeLevel lam C
    let d := Depth lam C
    let π := bg.2.2.1
    let tape (k : Equiv.Perm (Fin (Copies lam C j))) (c : Qubits (Copies lam C j)) :=
      let u : Roster lam C := (originalRankedJobFiber lam C j).symm (bg,k,c)
      earlier++List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C) bits u.1 u.2)
    let t := protocolPreparationRunTapes lam C earlier.length (tape baseRank baseColors)
    let before := preparationRosterPlans v d bits π (jobs.take j.val) (t.take j.val)
    let after := preparationRosterPlans v d bits π (jobs.drop (j.val+1)) (t.drop (j.val+1))
    before.length = ((jobs.take j.val).map fun kind => kind.copies d).sum ∧
    (∀ (k : Equiv.Perm (Fin (Copies lam C j))) (c : Qubits (Copies lam C j)),
      protocolPrivatePermutation lam C earlier.length (tape k c) = π ∧
      protocolRosterPlansFromTape lam C earlier.length (tape k c) =
        originalRankedPreparationPlans jobs[j] v d bits π before after (bg.2.1 j) k c) := by
  intro jobs bits v d π tape t before after
  have hT : t.length = jobs.length :=
    protocolPreparationRunTapes_length lam C earlier.length (tape baseRank baseColors)
  have hLen : (jobs.take j.val).length = (t.take j.val).length := by simp only [List.length_take,hT]
  refine ⟨preparationRosterPlans_copyCount v d bits π (jobs.take j.val) (t.take j.val) hLen,?_⟩
  intro k c
  let u : Roster lam C := (originalRankedJobFiber lam C j).symm (bg,k,c)
  have hCode : (protocolPreparationPermutationFields lam C u.2).1 = π :=
    (originalRankedJobFiber_fields lam C j bg k c).2.1
  refine ⟨(protocolPreparationPermutationFields_encoded lam C earlier u.1 u.2).trans hCode,?_⟩
  exact originalRankedJobFiber_plans lam C earlier j bg baseRank baseColors k c

end

end QSampVerif.HNTest.NativeMeasurement
