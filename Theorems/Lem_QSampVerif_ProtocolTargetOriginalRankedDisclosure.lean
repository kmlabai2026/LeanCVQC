import Theorems.Lem_QSampVerif_ProtocolTargetOriginalRankedSecrets
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobFiber

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest HNTest.NativeMeasurement
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private theorem preparationRunPlans_realMask {k : PreparationTreeKind} {d bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (t : PreparationRunTape k d bits) :
    mbqcRealMask (preparationRunPlans v π t) = List.ofFn (fun i => !t.trapMask.val i) := by
  change (List.ofFn _).map (fun q : MBQCCopyPlan => q.choice.isReal) = _
  rw [List.map_ofFn]
  congr 1
  funext i
  change (mbqcPrivateCopyPlan _ _ _ (t.trapMask.val i) (t.colors i)).choice.isReal = !t.trapMask.val i
  cases t.trapMask.val i <;> rfl

private theorem rankedPreparationRun_reveal_eq {v d bits : ℕ} (k : PreparationTreeKind)
    (π π' : Equiv.Perm (Fin (3*7^v))) (o o' : Bool) (rank : Equiv.Perm (Fin (k.copies d)))
    (colors colors' : Qubits (k.copies d)) :
    let L := preparationRunPlans v π (originalRankedPreparationRun k d bits o rank colors)
    let R := preparationRunPlans v π' (originalRankedPreparationRun k d bits o' rank colors')
    (mbqcRealMask L,mbqcRealPositions L) = (mbqcRealMask R,mbqcRealPositions R) := by
  intro L R
  let slot : PreparationCoinSlot := ⟨1,k.copies d,k.copies d⟩
  have hL := (preparationRunTapeFromWord_decoded k d bits (slot.encode bits ((fun _ => o),colors) rank)).2.2
  have hR := (preparationRunTapeFromWord_decoded k d bits (slot.encode bits ((fun _ => o'),colors') rank)).2.2
  dsimp only at hL hR
  rw [PreparationCoinSlot.decode_encode] at hL hR
  have hMask : mbqcRealMask L = mbqcRealMask R := by
    rw [show L = preparationRunPlans v π (originalRankedPreparationRun k d bits o rank colors) from rfl,
      show R = preparationRunPlans v π' (originalRankedPreparationRun k d bits o' rank colors') from rfl,
      preparationRunPlans_realMask,preparationRunPlans_realMask]
    exact congrArg (fun (t : FixedSelection (k.copies d) (k.realCopies d)) => List.ofFn (fun i => !t.val i))
      (hL.trans hR.symm)
  refine Prod.ext hMask ?_
  unfold mbqcRealPositions
  have hLen : L.length = R.length := (List.length_ofFn).trans List.length_ofFn.symm
  rw [hMask,hLen]

/-- The original public disclosure rows depend only on the rank of each preparation job.
The shared code and other original private bits can vary while every selected copy stays fixed. -/
theorem protocolPreparationRevealRows_ranked_sameRanks (lam : ℕ) (C : TargetCircuit) (earlier later : Str)
    (r s : Roster lam C)
    (hRanks : (protocolPreparationPermutationFields lam C r.2).2 =
      (protocolPreparationPermutationFields lam C s.2).2) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let seed (t : Roster lam C) := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C) bits t.1 t.2)
    protocolPreparationRevealRows lam C earlier.length (earlier++seed r) =
      protocolPreparationRevealRows lam C later.length (later++seed s) := by
  intro bits seed
  let jobs := Jobs lam C
  let L := earlier++seed r
  let R := later++seed s
  let π := protocolPrivatePermutation lam C earlier.length L
  let π' := protocolPrivatePermutation lam C later.length R
  let t := protocolPreparationRunTapes lam C earlier.length L
  let t' := protocolPreparationRunTapes lam C later.length R
  change preparationRosterRevealRows (V lam C) (D lam C) bits π jobs t =
    preparationRosterRevealRows (V lam C) (D lam C) bits π' jobs t'
  apply List.ext_getElem?
  intro i
  by_cases hi : i < jobs.length
  · let j : Fin jobs.length := ⟨i,hi⟩
    have hT := protocolPreparationRunTapes_encodedField lam C earlier r j
    have hT' := protocolPreparationRunTapes_encodedField lam C later s j
    have hr := congrFun hRanks j
    have hZ : (jobs.zip t)[i]? = some (jobs[j],List.ofFn ((⟨1, jobs[j].copies (D lam C),jobs[j].copies (D lam C)⟩ :
        PreparationCoinSlot).encode bits ((fun _ => (protocolPreparationExactCoinFields lam C r.1).2.1 j),
          (protocolPreparationExactCoinFields lam C r.1).2.2 j) ((protocolPreparationPermutationFields lam C r.2).2 j))) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi,hT⟩
    have hZ' : (jobs.zip t')[i]? = some (jobs[j],List.ofFn ((⟨1, jobs[j].copies (D lam C),jobs[j].copies (D lam C)⟩ :
        PreparationCoinSlot).encode bits ((fun _ => (protocolPreparationExactCoinFields lam C s.1).2.1 j),
          (protocolPreparationExactCoinFields lam C s.1).2.2 j) ((protocolPreparationPermutationFields lam C s.2).2 j))) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi,hT'⟩
    simp only [preparationRosterRevealRows,List.getElem?_map,hZ,hZ',Option.map_some]
    rw [← hr]
    apply congrArg some
    exact rankedPreparationRun_reveal_eq jobs[j] π π'
      ((protocolPreparationExactCoinFields lam C r.1).2.1 j) ((protocolPreparationExactCoinFields lam C s.1).2.1 j)
      ((protocolPreparationPermutationFields lam C r.2).2 j)
      ((protocolPreparationExactCoinFields lam C r.1).2.2 j) ((protocolPreparationExactCoinFields lam C s.1).2.2 j)
  · have hL := protocolPreparationRevealRows_length lam C earlier.length L
    have hR := protocolPreparationRevealRows_length lam C later.length R
    change (protocolPreparationRevealRows lam C earlier.length L)[i]? = (protocolPreparationRevealRows lam C later.length R)[i]?
    exact (List.getElem?_eq_none (hL.trans_le (Nat.le_of_not_gt hi))).trans
      (List.getElem?_eq_none (hR.trans_le (Nat.le_of_not_gt hi))).symm

/-- The independent target secrets of the exact ranked experiment do not change the original disclosed real-copy packet. -/
theorem targetOriginalRankedSecretsEquiv_disclosure (lam : ℕ) (C : TargetCircuit) (earlier later : Str)
    (r s : Roster lam C) (pad pad' : TargetPhysicalPadInput (V lam C) lam C)
    (hBack : (targetOriginalRankedSecretsEquiv lam C (r,pad)).1 =
      (targetOriginalRankedSecretsEquiv lam C (s,pad')).1) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let seed (t : Roster lam C) := List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C) bits t.1 t.2)
    protocolPreparationReveal lam C earlier.length (earlier++seed r) =
      protocolPreparationReveal lam C later.length (later++seed s) := by
  intro bits seed
  have hRanks : (protocolPreparationPermutationFields lam C r.2).2 =
      (protocolPreparationPermutationFields lam C s.2).2 :=
    congrArg (fun bg : TargetOriginalRankedBackground lam C => bg.2) hBack
  rw [protocolPreparationReveal_eq,protocolPreparationReveal_eq]
  exact congrArg (fun a : List PreparationRevealRow => tup (a.map preparationRevealRowCode))
    (protocolPreparationRevealRows_ranked_sameRanks lam C earlier later r s hRanks)

end

end QSampVerif
