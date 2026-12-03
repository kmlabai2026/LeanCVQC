import Theorems.Lem_QSampVerif_HNNativeObservablePlacement
import Theorems.Lem_QSampVerif_HNHonestSecondRound

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

abbrev ObservableJob := Fin 9 × Observable 9

private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb (by decide)
private abbrev writeBank := secondLayout.report

/-- The signed report effect associated with a native observable. -/
def observableProjector (q : Observable 9) (s : Bool) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (2 : ℂ)⁻¹ • (1 + answerSign s • observableMatrix q)

private def operation (p : ObservableJob) : Layered secondBodyWidth :=
  wordMeasurement (secondLayout.slot p.1) (observableWord p.2)

/-- Apply the chosen native observable probes in chronological order. -/
def observableReadouts (jobs : List ObservableJob) : Layered secondBodyWidth :=
  jobs.flatMap operation

def observableReadoutWires (jobs : List ObservableJob) : List (Fin secondBodyWidth) :=
  jobs.map fun p => writeBank p.1

def observableReadoutClean (jobs : List ObservableJob) (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → j ∉ observableReadoutWires jobs → x j = false

/-- The recorded data projection is the ordered product corresponding to
the native instructions and their actual outcome bits. -/
def observableReadoutProduct (jobs : List ObservableJob) (x : Qubits secondBodyWidth) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  jobs.foldl (fun M p => observableProjector p.2 (x (writeBank p.1)) * M) 1

private theorem readoutProduct_same {jobs : List ObservableJob} (x y : Qubits secondBodyWidth)
    (h : ∀ j ∈ observableReadoutWires jobs, x j = y j) :
    observableReadoutProduct jobs x = observableReadoutProduct jobs y := by
  unfold observableReadoutProduct
  let R (z : Qubits secondBodyWidth) (M : Matrix (Qubits 11) (Qubits 11) ℂ) (p : ObservableJob) :=
    observableProjector p.2 (z (writeBank p.1)) * M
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

private theorem replace_active_work (x : Qubits secondBodyWidth) (u : Qubits 11)
    (j : Fin secondBodyWidth) (hj : 11 ≤ j.val) : Steane.replaceBits dataPrefix x u j = x j := by
  apply Steane.replaceBits_outside
  rintro ⟨i, he⟩
  have hval := congrArg Fin.val he
  change i.val = j.val at hval
  have hi := i.isLt
  omega

/-- Distinct target report slots give exactly the ordered product of the
data projectors, with the original zero-workspace constraints. -/
theorem observableReadouts_run (jobs : List ObservableJob) (hn : (observableReadoutWires jobs).Nodup)
    (ψ : QState 11) (x : Qubits secondBodyWidth) :
    runLayered (observableReadouts jobs) (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ) x =
      if observableReadoutClean jobs x then (observableReadoutProduct jobs x *ᵥ ψ) (x ∘ dataPrefix) else 0 := by
  induction jobs using List.reverseRecOn generalizing x with
  | nil =>
    have h : observableReadoutClean [] x ↔ ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false := by
      simp [observableReadoutClean, observableReadoutWires]
    change auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ x = if observableReadoutClean [] x then (1 *ᵥ ψ) (x ∘ dataPrefix) else 0
    rw [Matrix.one_mulVec]
    exact if_congr h.symm rfl rfl
  | append_singleton jobs p ih =>
    let L := secondLayout.slot p.1
    let w := observableWord p.2
    let read := writeBank p.1
    let y := Function.update x read false
    let φ := runLayered (observableReadouts jobs) (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) ψ)
    have hWritten : observableReadoutWires (jobs ++ [p]) = observableReadoutWires jobs ++ [read] := by simp [observableReadoutWires, read]
    rw [hWritten] at hn
    have hOld := (List.nodup_append.mp hn).1
    have hNot : read ∉ observableReadoutWires jobs :=
      fun hm => (List.nodup_append.mp hn).2.2 read hm read (by simp) rfl
    have hRead : 11 ≤ read.val := by change 11 ≤ 12 + p.1.val; omega
    have hWrittenHigh (j : Fin secondBodyWidth) (hj : j ∈ observableReadoutWires jobs) : 11 ≤ j.val := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hj
      change 11 ≤ 12 + q.1.val
      omega
    have hScratch : 11 ≤ L.scratch.val := by change 11 ≤ 21; decide
    have hScratchOff : L.scratch ∉ observableReadoutWires jobs := by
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
    have hSupport : observableReadoutClean jobs y ↔ observableReadoutClean (jobs ++ [p]) x := by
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
    have hPrev : observableReadoutProduct jobs y = observableReadoutProduct jobs x := by
      apply readoutProduct_same y x
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      exact hNot hj
    have hCircuit : observableReadouts (jobs ++ [p]) = observableReadouts jobs ++ wordMeasurement L w := by
      simp [observableReadouts, operation, L, w]
    have hAppend (a b : Layered secondBodyWidth) (χ : QState secondBodyWidth) :
        runLayered (a ++ b) χ = runLayered b (runLayered a χ) := List.foldl_append ..
    rw [hCircuit, hAppend]
    change runLayered (wordMeasurement L w) φ x = _
    have hProduct : observableReadoutProduct (jobs ++ [p]) x =
        observableProjector p.2 (x read) * observableReadoutProduct jobs x := by
      simp only [observableReadoutProduct, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    by_cases hs : x L.scratch = true
    · rw [wordMeasurement_clean L w φ hScratchZero x hs]
      have hOff : L.scratch ∉ observableReadoutWires (jobs ++ [p]) := by
        rw [hWritten, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hScratchOff, secondLayout.scratchOffReport p.1⟩
      have hFalse : ¬observableReadoutClean (jobs ++ [p]) x := by
        intro h
        exact Bool.noConfusion ((h L.scratch hScratch hOff).symm.trans hs)
      rw [if_neg hFalse]
    · have hs₀ := Bool.eq_false_of_not_eq_true hs
      have hProbe := wordMeasurement_run L w φ hCtrlZero x hs₀
      dsimp only at hProbe
      rw [hProbe, ← embedRun_update L.data w L.control L.controlOffData φ x false]
      have hAct : runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if observableReadoutClean jobs y then
            (observableMatrix p.2 *ᵥ (observableReadoutProduct jobs y *ᵥ ψ)) (y ∘ dataPrefix)
          else 0 := by
        let work := L.data conjugationScratch
        have hWork : 11 ≤ work.val := by change 11 ≤ 11; decide
        have hWorkOff : work ∉ observableReadoutWires jobs := by
          rintro h
          obtain ⟨r, _, hr⟩ := List.mem_map.mp h
          exact secondLayout.reportOffData r.1 conjugationScratch hr
        have hInner (u : Qubits secondBodyWidth) (hu : u work = true) : φ u = 0 := by
          rw [show φ u = _ from ih hOld u, if_neg]
          intro hu'
          exact Bool.noConfusion ((hu' work hWork hWorkOff).symm.trans hu)
        have hNative := placedObservable_run L.data p.2 φ hInner y
        change runLayer (w.map (Steane.embedInstr L.data)) φ y =
          if y work then 0 else (observableMatrix p.2 *ᵥ (fun a => φ (Steane.replaceBits dataPrefix y a)))
            (y ∘ dataPrefix) at hNative
        rw [hNative]
        have hKeep (u : Qubits 11) : observableReadoutClean jobs (Steane.replaceBits dataPrefix y u) ↔
            observableReadoutClean jobs y :=
          ⟨fun h j hj hm => (replace_active_work y u j hj).symm.trans (h j hj hm),
            fun h j hj hm => (replace_active_work y u j hj).trans (h j hj hm)⟩
        by_cases hClean : observableReadoutClean jobs y
        · have hW : y work = false := hClean work hWork hWorkOff
          have hF (u : Qubits 11) :
              φ (Steane.replaceBits dataPrefix y u) = (observableReadoutProduct jobs y *ᵥ ψ) u := by
            rw [show φ (Steane.replaceBits dataPrefix y u) = _ from ih hOld _,
              if_pos ((hKeep u).mpr hClean)]
            have hProd := readoutProduct_same (Steane.replaceBits dataPrefix y u) y
              (fun j hj => replace_active_work y u j (hWrittenHigh j hj))
            rw [hProd]
            have hData : Steane.replaceBits dataPrefix y u ∘ dataPrefix = u :=
              funext (Steane.replaceBits_inside dataPrefix y u)
            rw [hData]
          simp only [hW, Bool.false_eq_true, if_false, if_pos hClean]
          simp_rw [hF]
        · have hF : (fun u => φ (Steane.replaceBits dataPrefix y u)) = 0 := by
            funext u
            rw [show φ (Steane.replaceBits dataPrefix y u) = _ from ih hOld _,
              if_neg (fun h => hClean ((hKeep u).mp h))]
            rfl
          rw [if_neg hClean, hF, Matrix.mulVec_zero]
          split <;> rfl
      change (φ y + answerSign (x read) * runLayer (w.map (Steane.embedInstr L.data)) φ y) / 2 = _
      rw [hAct, show φ y = _ from ih hOld y, hProduct]
      by_cases hClean : observableReadoutClean jobs y
      · simp only [if_pos hClean, if_pos (hSupport.mp hClean)]
        rw [hPrev, hPrefix]
        rw [Matrix.mulVec_mulVec, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [if_neg hClean, if_neg (fun h => hClean (hSupport.mpr h)), mul_zero, add_zero, zero_div]


/-- The literal joint question orders the native probes exactly as its list. -/
def jointObservableJobs (qs : List (Observable 9)) (h : qs.length ≤ 9) : List ObservableJob :=
  (List.finRange qs.length).map fun i => (Fin.castLEEmb h i, qs.get i)

theorem jointObservable_readouts (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    questionCircuit secondLayout (.joint qs) h = observableReadouts (jointObservableJobs qs h) := by
  simp only [questionCircuit, jointCircuit, observableReadouts, jointObservableJobs, operation, List.flatMap_map]

theorem jointObservable_nodup (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    (observableReadoutWires (jointObservableJobs qs h)).Nodup := by
  simp only [observableReadoutWires, jointObservableJobs, List.map_map, Function.comp_def]
  exact (List.nodup_finRange _).map (((Fin.castLEEmb h).trans writeBank).injective)

theorem jointObservable_matrix (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    let jobs := jointObservableJobs qs h
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint qs) h) x i =
      if observableReadoutClean jobs x then observableReadoutProduct jobs x (x ∘ dataPrefix) i else 0 := by
  dsimp only
  rw [jointObservable_readouts, nativeSeedMatrix_apply, observableReadouts_run _ (jointObservable_nodup qs h),
    Matrix.mulVec_single_one]
  rfl

theorem smallObservable_matrix (q : Observable 9) (h : (Question.small q).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.small q) h) x i =
      if observableReadoutClean [(0, q)] x then
        observableProjector q (x (secondLayout.report 0)) (x ∘ dataPrefix) i else 0 := by
  have hCircuit : questionCircuit secondLayout (.small q) h = observableReadouts [(0, q)] := by
    simp [questionCircuit, jointCircuit, observableReadouts, operation, List.finRange_succ, List.finRange_zero]
  have hW : (observableReadoutWires [(0, q)]).Nodup := List.nodup_singleton _
  rw [hCircuit, nativeSeedMatrix_apply, observableReadouts_run _ hW]
  simp only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one, Matrix.mulVec_single_one]
  rfl

theorem threeObservable_matrix (p q r : Observable 9) (h : (Question.joint [p, q, r]).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint [p, q, r]) h) x i =
      if observableReadoutClean [(0, p), (1, q), (2, r)] x then
        (observableProjector r (x (secondLayout.report 2)) *
          (observableProjector q (x (secondLayout.report 1)) * observableProjector p (x (secondLayout.report 0))))
          (x ∘ dataPrefix) i else 0 := by
  have hJ : jointObservableJobs [p, q, r] h = [(0, p), (1, q), (2, r)] := rfl
  have hP := jointObservable_matrix [p, q, r] h x i
  rw [hJ] at hP
  simpa only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one] using hP

theorem twoObservable_matrix (p q : Observable 9) (h : (Question.joint [p, q]).answerBits ≤ 9)
    (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix (by decide : 11 ≤ secondBodyWidth) (questionCircuit secondLayout (.joint [p, q]) h) x i =
      if observableReadoutClean [(0, p), (1, q)] x then
        (observableProjector q (x (secondLayout.report 1)) * observableProjector p (x (secondLayout.report 0)))
          (x ∘ dataPrefix) i else 0 := by
  have hJ : jointObservableJobs [p, q] h = [(0, p), (1, q)] := rfl
  have hP := jointObservable_matrix [p, q] h x i
  rw [hJ] at hP
  simpa only [observableReadoutProduct, List.foldl_cons, List.foldl_nil, Matrix.mul_one] using hP

end

end QSampVerif.HNTest.NativeMeasurement
