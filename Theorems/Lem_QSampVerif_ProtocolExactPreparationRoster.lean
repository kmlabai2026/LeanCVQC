import Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw
import Theorems.Lem_QSampVerif_ProtocolSelectedResourceHandoff
import Theorems.Lem_QSampVerif_ProtocolDistillationOrderTable

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

attribute [local irreducible] protocolScale protocolPreparationJobs Fintype.equivFin

noncomputable section

/-- Equal decoded priority choices preserve the real/trap plans, original
reveal and all original gadget orders. The exact representative can
therefore be used at the full verifier boundary. -/
theorem protocolPreparationRoster_of_sameCoins (lam : ℕ) (C : TargetCircuit) (earlier : Str) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    ∀ u w : Qubits (slots.map (fun s => s.width bits)).sum,
      decodePreparationCoins slots bits u = decodePreparationCoins slots bits w →
      let left := earlier++List.ofFn u
      let right := earlier++List.ofFn w
      protocolPrivatePermutation lam C earlier.length left = protocolPrivatePermutation lam C earlier.length right ∧
      protocolRosterPlansFromTape lam C earlier.length left = protocolRosterPlansFromTape lam C earlier.length right ∧
      protocolPreparationRevealRows lam C earlier.length left = protocolPreparationRevealRows lam C earlier.length right ∧
      protocolPreparationReveal lam C earlier.length left = protocolPreparationReveal lam C earlier.length right ∧
      protocolDistillationOrderTable lam C earlier.length left = protocolDistillationOrderTable lam C earlier.length right := by
  intro bits slots u w hDecode left right
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  let start := earlier.length
  let π := protocolPrivatePermutation lam C start left
  let L := protocolPreparationRunTapes lam C start left
  let R := protocolPreparationRunTapes lam C start right
  have hπ : π = protocolPrivatePermutation lam C start right := by
    unfold π left right start
    rw [protocolPreparationCoinSlots_permutation lam C earlier u,protocolPreparationCoinSlots_permutation lam C earlier w,hDecode]
  have hL : L.length = jobs.length := protocolPreparationRunTapes_length ..
  have hR : R.length = jobs.length := protocolPreparationRunTapes_length ..
  have hAt (j : Fin jobs.length) :
      let a := preparationRunTapeFromWord jobs[j] depth bits (L.getD j.val [])
      let b := preparationRunTapeFromWord jobs[j] depth bits (R.getD j.val [])
      a.order = b.order ∧ preparationRunPlans v π a = preparationRunPlans v π b := by
    obtain ⟨hWordL,hDecodeL⟩ := protocolPreparationCoinSlots_runWord lam C earlier u j
    obtain ⟨hWordR,hDecodeR⟩ := protocolPreparationCoinSlots_runWord lam C earlier w j
    let k := jobs[j]
    let site : Fin slots.length := ⟨j.val+1,by
      simp only [slots,protocolPreparationCoinSlots,List.length_cons,List.length_map]
      exact Nat.succ_lt_succ j.isLt⟩
    have hDecoded : slots[site].decode bits (preparationSlotWords slots bits u site) =
        slots[site].decode bits (preparationSlotWords slots bits w site) := by
      apply Prod.ext
      · exact congrFun (congrArg Prod.fst hDecode) site
      · exact congrFun (congrArg Prod.snd hDecode) site
    let s : PreparationCoinSlot := ⟨1,k.copies depth,k.copies depth⟩
    have hs : slots[site] = s := by
      change (⟨0,3*7^v,0⟩ :: jobs.map (fun k => (⟨1,k.copies depth,k.copies depth⟩ : PreparationCoinSlot)))[j.val+1] = s
      rw [List.getElem_cons_succ,List.getElem_map]
      rfl
    let localWord (z : Qubits (slots.map (fun s => s.width bits)).sum) : Qubits (s.width bits) :=
      congrArg (fun S : PreparationCoinSlot => S.width bits) hs ▸ preparationSlotWords slots bits z site
    have hLocal : s.decode bits (localWord u) = s.decode bits (localWord w) :=
      hDecodeL.trans ((congrArg (fun q : slots[site].Exact × slots[site].Order =>
        (hs ▸ q : s.Exact × s.Order)) hDecoded).trans hDecodeR.symm)
    have hEL : L.getD j.val [] = List.ofFn (localWord u) := by
      rw [List.getD_eq_getElem?_getD,show L[j.val]? = some (List.ofFn (localWord u)) from hWordL]
      rfl
    have hER : R.getD j.val [] = List.ofFn (localWord w) := by
      rw [List.getD_eq_getElem?_getD,show R[j.val]? = some (List.ofFn (localWord w)) from hWordR]
      rfl
    dsimp only
    rw [hEL,hER]
    refine ⟨?_,preparationRunPlans_of_sameCoins k v depth bits π (localWord u) (localWord w) hLocal⟩
    exact (preparationRunTapeFromWord_decoded k depth bits (localWord u)).1.trans
      ((congrArg (fun q : s.Exact × s.Order => q.1.1 0) hLocal).trans
        (preparationRunTapeFromWord_decoded k depth bits (localWord w)).1.symm)
  let plans (tape : List Str) := (jobs.zip tape).map fun (k,word) =>
    (k,preparationRunPlans v π (preparationRunTapeFromWord k depth bits word))
  have hPlans : plans L = plans R := by
    apply List.ext_getElem
    · simp [plans,hL,hR]
    · intro i hi hj
      have hJob : i < jobs.length := by simpa [plans,hL] using hi
      have hLi : i < L.length := hL ▸ hJob
      have hRi : i < R.length := hR ▸ hJob
      let render (p : PreparationTreeKind × Str) :=
        (p.1,preparationRunPlans v π (preparationRunTapeFromWord p.1 depth bits p.2))
      change ((jobs.zip L).map render)[i] = ((jobs.zip R).map render)[i]
      rw [List.getElem_map,List.getElem_map,List.getElem_zip,List.getElem_zip]
      have h := (hAt ⟨i,hJob⟩).2
      rw [List.getD_eq_getElem _ _ hLi,List.getD_eq_getElem _ _ hRi] at h
      exact congrArg (jobs[i], ·) h
  refine ⟨hπ,?_,?_,?_,?_⟩
  · change preparationRosterPlans v depth bits π jobs L =
      preparationRosterPlans v depth bits (protocolPrivatePermutation lam C start right) jobs R
    rw [← hπ]
    have h := congrArg (List.flatMap Prod.snd) hPlans
    simpa only [plans,List.flatMap_map,Function.comp_def,preparationRosterPlans] using h
  · change preparationRosterRevealRows v depth bits π jobs L =
      preparationRosterRevealRows v depth bits (protocolPrivatePermutation lam C start right) jobs R
    rw [← hπ]
    have h := congrArg (fun p : List (PreparationTreeKind × List MBQCCopyPlan) =>
      p.map (fun (_,ps) => (mbqcRealMask ps,mbqcRealPositions ps))) hPlans
    simpa only [plans,List.map_map,Function.comp_def,preparationRosterRevealRows] using h
  · change tup (preparationRosterReveals v depth bits π jobs L) =
      tup (preparationRosterReveals v depth bits (protocolPrivatePermutation lam C start right) jobs R)
    rw [← hπ]
    have h := congrArg (fun p : List (PreparationTreeKind × List MBQCCopyPlan) =>
      tup (p.map fun (k,ps) => mbqcRunReveal (k.realCopies depth) ps)) hPlans
    simpa only [plans,List.map_map,Function.comp_def,preparationRosterReveals] using h
  · change L.map (fun w => w.getD 0 false) = R.map (fun w => w.getD 0 false)
    apply List.ext_getElem
    · simp [hL,hR]
    · intro i hi hj
      have hLi : i < L.length := by simpa only [List.length_map] using hi
      have hRi : i < R.length := by simpa only [List.length_map] using hj
      have h := (hAt ⟨i,hL ▸ hLi⟩).1
      rw [List.getD_eq_getElem _ _ hLi,List.getD_eq_getElem _ _ hRi] at h
      rw [List.getElem_map,List.getElem_map]
      exact h

end

end QSampVerif
