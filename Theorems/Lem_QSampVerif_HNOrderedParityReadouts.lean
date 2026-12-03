import Theorems.Lem_QSampVerif_HNHonestParityConsistency

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

abbrev ParityJob := Fin 9 × ParityLabel 9

private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev smallPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev bodyPrefix : Fin 9 ↪ Fin secondBodyWidth := Fin.castLEEmb (by decide)
private abbrev writeBank := secondLayout.report

private def operation (p : ParityJob) : Layered secondBodyWidth :=
  wordMeasurement (secondLayout.slot p.1) (observableWord (parityLabel p.2.1 p.2.2))

/-- Apply the chosen native parity probes in chronological order. -/
def parityReadouts (jobs : List ParityJob) : Layered secondBodyWidth :=
  jobs.flatMap operation

def parityReadoutWires (jobs : List ParityJob) : List (Fin secondBodyWidth) :=
  jobs.map fun p => writeBank p.1

def parityReadoutClean (jobs : List ParityJob) (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → j ∉ parityReadoutWires jobs → x j = false

/-- The recorded data projection is the ordered product corresponding to
the native instructions and their actual outcome bits. -/
def parityReadoutProduct (jobs : List ParityJob) (x : Qubits secondBodyWidth) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  jobs.foldl (fun M p => parityProjector p.2.1 p.2.2 (x (writeBank p.1)) * M) 1

private theorem readoutProduct_same {jobs : List ParityJob} (x y : Qubits secondBodyWidth)
    (h : ∀ j ∈ parityReadoutWires jobs, x j = y j) :
    parityReadoutProduct jobs x = parityReadoutProduct jobs y := by
  unfold parityReadoutProduct
  let R (z : Qubits secondBodyWidth) (M : Matrix (Qubits 11) (Qubits 11) ℂ) (p : ParityJob) :=
    parityProjector p.2.1 p.2.2 (z (writeBank p.1)) * M
  have hFold (M : Matrix (Qubits 11) (Qubits 11) ℂ) : jobs.foldl (R x) M = jobs.foldl (R y) M := by
    induction jobs generalizing M with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons]
      have hP : R x M p = R y M p := by
        unfold R
        rw [h _ (List.mem_cons_self)]
      rw [hP]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  exact hFold 1

private theorem placed_parity_job (p : ParityJob) :
    [(observableWord (parityLabel p.2.1 p.2.2)).map (Steane.embedInstr ((secondLayout.slot p.1).data))] =
      Steane.embedCircuit bodyPrefix [parityWord p.2] := by
  unfold Steane.embedCircuit
  change [(List.map (Steane.embedInstr sourceData) (parityWord p.2)).map (Steane.embedInstr secondLayout.data)] =
    [(parityWord p.2).map (Steane.embedInstr bodyPrefix)]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

private theorem replace_bank_work (x : Qubits secondBodyWidth) (u : Qubits 9)
    (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) : Steane.replaceBits bodyPrefix x u j = x j := by
  apply Steane.replaceBits_outside
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- Distinct target report slots give exactly the ordered product of the
data projectors, with the original zero-workspace constraints. -/
theorem parityReadouts_run (jobs : List ParityJob) (hn : (parityReadoutWires jobs).Nodup)
    (ψ : QState 11) (x : Qubits secondBodyWidth) :
    runLayered (parityReadouts jobs) (auxiliarySeed basisBodyFit ψ) x =
      if parityReadoutClean jobs x then (parityReadoutProduct jobs x *ᵥ ψ) (x ∘ dataPrefix) else 0 := by
  induction jobs using List.reverseRecOn generalizing x with
  | nil =>
    have h : parityReadoutClean [] x ↔ ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false := by
      simp [parityReadoutClean, parityReadoutWires]
    change auxiliarySeed basisBodyFit ψ x = if parityReadoutClean [] x then (1 *ᵥ ψ) (x ∘ dataPrefix) else 0
    rw [Matrix.one_mulVec]
    exact if_congr h.symm rfl rfl
  | append_singleton jobs p ih =>
    let L := secondLayout.slot p.1
    let w := observableWord (parityLabel p.2.1 p.2.2)
    let read := writeBank p.1
    let y := Function.update x read false
    let φ := runLayered (parityReadouts jobs) (auxiliarySeed basisBodyFit ψ)
    have hWritten : parityReadoutWires (jobs ++ [p]) = parityReadoutWires jobs ++ [read] := by simp [parityReadoutWires, read]
    rw [hWritten] at hn
    have hOld := (List.nodup_append.mp hn).1
    have hNot : read ∉ parityReadoutWires jobs :=
      fun hm => (List.nodup_append.mp hn).2.2 read hm read (by simp) rfl
    have hRead : 11 ≤ read.val := by change 11 ≤ 12 + p.1.val; omega
    have hWrittenHigh (j : Fin secondBodyWidth) (hj : j ∈ parityReadoutWires jobs) : 11 ≤ j.val := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hj
      change 11 ≤ 12 + q.1.val
      omega
    have hScratch : 11 ≤ L.scratch.val := by change 11 ≤ 21; decide
    have hScratchOff : L.scratch ∉ parityReadoutWires jobs := by
      rintro h
      obtain ⟨q, _, hq⟩ := List.mem_map.mp h
      exact secondLayout.scratchOffReport q.1 hq.symm
    have hCtrlZero (z : Qubits secondBodyWidth) (hz : z L.control = true) : φ z = 0 := by
      rw [show φ z = _ from ih hOld z, if_neg]
      intro h
      exact Bool.noConfusion ((h read hRead hNot).symm.trans hz)
    have hScratchZero (z : Qubits secondBodyWidth) (hz : z L.scratch = true) : φ z = 0 := by
      rw [show φ z = _ from ih hOld z, if_neg]
      intro h
      exact Bool.noConfusion ((h L.scratch hScratch hScratchOff).symm.trans hz)
    have hSupport : parityReadoutClean jobs y ↔ parityReadoutClean (jobs ++ [p]) x := by
      constructor
      · intro h j hj hOff
        rw [hWritten, List.mem_append, List.mem_singleton, not_or] at hOff
        exact (Function.update_of_ne hOff.2 false x).symm.trans (h j hj hOff.1)
      · intro h j hj hOff
        by_cases hAt : j = read
        · subst j
          exact Function.update_self ..
        · change Function.update x read false j = false
          rw [Function.update_of_ne hAt]
          apply h j hj
          rw [hWritten, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hOff, hAt⟩
    have hPrefix : y ∘ dataPrefix = x ∘ dataPrefix := by
      funext j
      apply Function.update_of_ne
      intro h
      have he := congrArg Fin.val h
      change j.val = read.val at he
      have hJ := j.isLt
      omega
    have hPrev : parityReadoutProduct jobs y = parityReadoutProduct jobs x := by
      apply readoutProduct_same y x
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      exact hNot hj
    have hCircuit : parityReadouts (jobs ++ [p]) = parityReadouts jobs ++ wordMeasurement L w := by
      simp [parityReadouts, operation, L, w]
    have hAppend (a b : Layered secondBodyWidth) (χ : QState secondBodyWidth) :
        runLayered (a ++ b) χ = runLayered b (runLayered a χ) := List.foldl_append ..
    rw [hCircuit, hAppend]
    change runLayered (wordMeasurement L w) φ x = _
    have hProduct : parityReadoutProduct (jobs ++ [p]) x =
        parityProjector p.2.1 p.2.2 (x read) * parityReadoutProduct jobs x := by
      simp only [parityReadoutProduct, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    by_cases hs : x L.scratch = true
    · rw [wordMeasurement_clean L w φ hScratchZero x hs]
      have hOff : L.scratch ∉ parityReadoutWires (jobs ++ [p]) := by
        rw [hWritten, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hScratchOff, secondLayout.scratchOffReport p.1⟩
      have hFalse : ¬parityReadoutClean (jobs ++ [p]) x := by
        intro h
        exact Bool.noConfusion ((h L.scratch hScratch hOff).symm.trans hs)
      rw [if_neg hFalse]
    · have hs₀ := Bool.eq_false_of_not_eq_true hs
      have hProbe := wordMeasurement_run L w φ hCtrlZero x hs₀
      dsimp only at hProbe
      rw [hProbe, ← embedRun_update L.data w L.control L.controlOffData φ x false]
      have hAct : runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if parityReadoutClean jobs y then
            (parityWithAux p.2.1 p.2.2 *ᵥ (parityReadoutProduct jobs y *ᵥ ψ)) (y ∘ dataPrefix)
          else 0 := by
        change runLayered [w.map (Steane.embedInstr L.data)] φ y = _
        rw [placed_parity_job, Steane.runEmbedded_apply]
        let ok := parityReadoutClean jobs y
        have hKeep (u : Qubits 9) : parityReadoutClean jobs (Steane.replaceBits bodyPrefix y u) ↔ ok :=
          ⟨fun h j hj hm => (replace_bank_work y u j hj).symm.trans (h j hj hm),
            fun h j hj hm => (replace_bank_work y u j hj).trans (h j hj hm)⟩
        by_cases hClean : ok
        · rw [if_pos hClean]
          have hF (u : Qubits 9) :
              φ (Steane.replaceBits bodyPrefix y u) = (parityReadoutProduct jobs y *ᵥ ψ)
                (Steane.replaceBits smallPrefix (y ∘ dataPrefix) u) := by
            rw [show φ (Steane.replaceBits bodyPrefix y u) = _ from ih hOld _,
              if_pos ((hKeep u).mpr hClean)]
            have hProd := readoutProduct_same (Steane.replaceBits bodyPrefix y u) y
              (fun j hj => replace_bank_work y u j (hWrittenHigh j hj))
            rw [hProd]
            exact congrArg ((parityReadoutProduct jobs y) *ᵥ ψ)
              (replacePrefix (by decide : 9 ≤ 11) basisBodyFit y u)
          simp_rw [hF]
          have hNative := congrFun (parityWithAux_run p.2.1 p.2.2 (parityReadoutProduct jobs y *ᵥ ψ))
            (y ∘ dataPrefix)
          rw [Steane.runEmbedded_apply] at hNative
          exact hNative
        · rw [if_neg hClean]
          have hF (u : Qubits 9) : φ (Steane.replaceBits bodyPrefix y u) = 0 := by
            rw [show φ (Steane.replaceBits bodyPrefix y u) = _ from ih hOld _,
              if_neg (fun h => hClean ((hKeep u).mp h))]
          simp_rw [hF]
          rw [Steane.runLayered_zero]
      change (φ y + answerSign (x read) * runLayer (w.map (Steane.embedInstr L.data)) φ y) / 2 = _
      rw [hAct, show φ y = _ from ih hOld y, hProduct]
      by_cases hClean : parityReadoutClean jobs y
      · simp only [if_pos hClean, if_pos (hSupport.mp hClean)]
        rw [hPrev, hPrefix]
        rw [Matrix.mulVec_mulVec, parityProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [if_neg hClean, if_neg (fun h => hClean (hSupport.mpr h)), mul_zero, add_zero, zero_div]

/-- The literal joint question uses the two ordered physical probes. -/
theorem jointParity_readouts (p q : ParityLabel 9)
    (h : (Question.joint [parityLabel p.1 p.2, parityLabel q.1 q.2]).answerBits ≤ 9) :
    questionCircuit secondLayout (.joint [parityLabel p.1 p.2, parityLabel q.1 q.2]) h =
      parityReadouts [(0, p), (1, q)] := by
  simp [questionCircuit, jointCircuit, parityReadouts, operation, List.finRange_succ, List.finRange_zero]
  rfl

theorem jointParity_wires (p q : ParityLabel 9) : (parityReadoutWires [(0, p), (1, q)]).Nodup := by
  change [secondLayout.report 0, secondLayout.report 1].Nodup
  decide

theorem jointParity_matrix (p q : ParityLabel 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (parityReadouts [(0, p), (1, q)]) x i =
      if parityReadoutClean [(0, p), (1, q)] x then
        (parityProjector q.1 q.2 (x (secondLayout.report 1)) *
          parityProjector p.1 p.2 (x (secondLayout.report 0))) (x ∘ dataPrefix) i else 0 := by
  rw [nativeSeedMatrix_apply, parityReadouts_run _ (jointParity_wires p q)]
  simp only [parityReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one, Matrix.mulVec_single_one]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
