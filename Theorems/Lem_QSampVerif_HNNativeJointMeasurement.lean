import Theorems.Lem_QSampVerif_HNNativeObservables

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

noncomputable section

/-- Action of a coherent plus/minus reporter, including the clean-scratch
side condition on all amplitude sectors. -/
def wordResponse {m n : ℕ} (L : ControlledWordLayout n m) (w : List (Instr n))
    (ψ : QState m) : QState m :=
  fun x =>
    if x L.scratch then 0 else
      let reset := fun z => ψ (Function.update z L.control false)
      (reset x + answerSign (x L.control) * runLayer (w.map (Steane.embedInstr L.data)) reset x) / 2

theorem wordMeasurement_eq_response {m n : ℕ} (L : ControlledWordLayout n m) (w : List (Instr n))
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hReport : ∀ x, x L.control = true → ψ x = 0) :
    runLayered (wordMeasurement L w) ψ = wordResponse L w ψ := by
  funext x
  cases hx : x L.scratch
  · have h := wordMeasurement_run L w ψ hReport x hx
    simpa only [wordResponse, hx, Bool.false_eq_true, if_false] using h
  · have h := wordMeasurement_clean L w ψ hScratch x hx
    simpa only [wordResponse, hx, if_true] using h

structure ReportJob where
  position : Fin 9
  word : List (Instr observableWidth)

def plannedJobs (qs : List (Observable 9)) (h : qs.length ≤ 9) : List ReportJob :=
  List.ofFn (fun i : Fin qs.length => ⟨Fin.castLEEmb h i, observableWord (qs.get i)⟩)

theorem plannedJobs_order (qs : List (Observable 9)) (h : qs.length ≤ 9) :
    (plannedJobs qs h).map ReportJob.position = List.ofFn (Fin.castLEEmb h) := by
  simp [plannedJobs, List.map_ofFn, Function.comp_def]

private def executeJobs {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob) : Layered m :=
  jobs.flatMap (fun j => wordMeasurement (L.slot j.position) j.word)

private theorem executeJobs_run {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob)
    (hPos : (jobs.map ReportJob.position).Nodup) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ j ∈ jobs, ∀ x, x (L.report j.position) = true → ψ x = 0) :
    runLayered (executeJobs L jobs) ψ =
      jobs.foldl (fun v j => wordResponse (L.slot j.position) j.word v) ψ := by
  induction jobs generalizing ψ with
  | nil => rfl
  | cons j jobs ih =>
    let U := wordMeasurement (L.slot j.position) j.word
    let v := runLayered U ψ
    have hApp : runLayered (executeJobs L (j :: jobs)) ψ = runLayered (executeJobs L jobs) v :=
      List.foldl_append ..
    have hPos' := List.nodup_cons.mp hPos
    have hScratch' : ∀ x, x L.scratch = true → v x = 0 :=
      wordMeasurement_clean (L.slot j.position) j.word ψ hScratch
    have hThis : ∀ x, x (L.slot j.position).control = true → ψ x = 0 := hClean j (by simp)
    have hFresh (k : ReportJob) (hk : k ∈ jobs) : ∀ x, x (L.report k.position) = true → v x = 0 := by
      have hDiff : L.report k.position ≠ L.report j.position := by
        intro h
        exact hPos'.1 (List.mem_map.mpr ⟨k, hk, L.report.injective h⟩)
      exact wordMeasurement_clean_other (L.slot j.position) j.word _ hDiff (L.reportOffData k.position)
        ψ hScratch hThis (hClean k (List.mem_cons_of_mem _ hk))
    have hV : v = wordResponse (L.slot j.position) j.word ψ :=
      wordMeasurement_eq_response (L.slot j.position) j.word ψ hScratch hThis
    rw [hApp, ih hPos'.2 v hScratch' hFresh, hV]
    rfl

private theorem executeJobs_clean {m : ℕ} (L : ObservableLayout m) (jobs : List ReportJob)
    (hPos : (jobs.map ReportJob.position).Nodup) (i : Fin 9) (hi : i ∉ jobs.map ReportJob.position) (ψ : QState m)
    (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ j ∈ jobs, ∀ x, x (L.report j.position) = true → ψ x = 0)
    (hUnused : ∀ x, x (L.report i) = true → ψ x = 0) (x : Qubits m) (hx : x (L.report i) = true) :
    runLayered (executeJobs L jobs) ψ x = 0 := by
  induction jobs generalizing ψ with
  | nil => exact hUnused x hx
  | cons j jobs ih =>
    let U := wordMeasurement (L.slot j.position) j.word
    let v := runLayered U ψ
    have hApp : runLayered (executeJobs L (j :: jobs)) ψ = runLayered (executeJobs L jobs) v :=
      List.foldl_append ..
    rw [hApp]
    have hPos' := List.nodup_cons.mp hPos
    have hScratch' : ∀ x, x L.scratch = true → v x = 0 :=
      wordMeasurement_clean (L.slot j.position) j.word ψ hScratch
    have hj (k : Fin 9) (hk : k ≠ j.position) (hZero : ∀ x, x (L.report k) = true → ψ x = 0) :
        ∀ x, x (L.report k) = true → v x = 0 := by
      have hDistinct : L.report k ≠ (L.slot j.position).control := fun h => hk (L.report.injective h)
      exact wordMeasurement_clean_other (L.slot j.position) j.word _ hDistinct
        (L.reportOffData k) ψ hScratch (hClean j (by simp)) hZero
    have hFuture (k : ReportJob) (hk : k ∈ jobs) : ∀ x, x (L.report k.position) = true → v x = 0 := by
      exact hj k.position (fun he => hPos'.1 (List.mem_map.mpr ⟨k, hk, he⟩))
        (hClean k (List.mem_cons_of_mem _ hk))
    refine ih hPos'.2 (fun h => hi (List.mem_cons_of_mem _ h)) v hScratch' hFuture ?_
    exact hj i (fun h => hi (List.mem_cons.mpr (Or.inl h))) hUnused

/-- Joint native measurements compose the exact outcome instruments in
the literal question order on the first report slots. -/
theorem jointCircuit_run {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ x i, x (L.report i) = true → ψ x = 0) :
    runLayered (jointCircuit L qs h) ψ =
      (plannedJobs qs h).foldl (fun v j => wordResponse (L.slot j.position) j.word v) ψ := by
  have hCircuit : jointCircuit L qs h = executeJobs L (plannedJobs qs h) := by
    simp only [jointCircuit, executeJobs, plannedJobs, List.ofFn_eq_map, List.flatMap_map]
  rw [hCircuit]
  exact executeJobs_run L _ (by rw [plannedJobs_order]; exact List.nodup_ofFn_ofInjective (Fin.castLEEmb h).injective)
    ψ hScratch (fun j _ x hx => hClean x j.position hx)

/-- All unused fixed-width report slots remain zero after a joint measurement. -/
theorem jointCircuit_tail_zero {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9)
    (ψ : QState m) (hScratch : ∀ x, x L.scratch = true → ψ x = 0)
    (hClean : ∀ x i, x (L.report i) = true → ψ x = 0) (x : Qubits m)
    (i : Fin 9) (hi : qs.length ≤ i.val) (hx : x (L.report i) = true) :
    runLayered (jointCircuit L qs h) ψ x = 0 := by
  have hCircuit : jointCircuit L qs h = executeJobs L (plannedJobs qs h) := by
    simp only [jointCircuit, executeJobs, plannedJobs, List.ofFn_eq_map, List.flatMap_map]
  rw [hCircuit]
  have hPos : ((plannedJobs qs h).map ReportJob.position).Nodup := by
    rw [plannedJobs_order]
    exact List.nodup_ofFn_ofInjective (Fin.castLEEmb h).injective
  refine executeJobs_clean L _ hPos i ?_ ψ hScratch (fun j _ x hj => hClean x j.position hj)
    (fun x hx => hClean x i hx) x hx
  rw [plannedJobs_order]
  intro hm
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
  have he := congrArg Fin.val hj
  change j.val = i.val at he
  have hJ := j.isLt
  omega

end

end QSampVerif.HNTest.NativeMeasurement
