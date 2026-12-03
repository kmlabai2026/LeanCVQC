import Theorems.Lem_QSampVerif_NativeEvalProgramSupport
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

variable {m n gates reports : ℕ}

abbrev fullEval (c : Layered n) (report : List (Fin n)) : EvalCircuit := ⟨n, c, report⟩

private theorem data_off_report (L : Layout m n gates reports) (i : Fin n) (j : Fin reports) :
    dataWire L i ≠ reportWire L j := by
  intro h
  have hi := congrArg Fin.val (L.readout.injective ((L.dataAgreement i).symm.trans h))
  change i.val = n + j.val at hi
  have hlt := i.isLt
  omega

private theorem report_off_program (L : Layout m n gates reports) (j : Fin reports)
    (i : Fin (NativeProgramCode.width n gates)) : reportWire L j ≠ L.program i := by
  intro h
  obtain ⟨k, _, hk⟩ := L.disjointBanks _ _ h.symm
  have hV := congrArg Fin.val hk
  change n + j.val = k.val at hV
  have hl := k.isLt
  omega

private theorem installed_report_replace (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (u : Qubits reports) :
    installed L word route (Steane.replaceBits (reportWire L) x u) ↔ installed L word route x := by
  apply installed_static
  · intro j _
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => report_off_program L i j he)
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.readout.injective he)
    change n + i.val = j.val at hv
    have hl := i.isLt
    omega

private theorem installed_data_replace (L : Layout m n gates reports) (word : List (Instr n))
    (route : Fin reports → Option (Fin n)) (x : Qubits m) (u : Qubits n) :
    installed L word route (Steane.replaceBits (dataWire L) x u) ↔ installed L word route x := by
  apply installed_static
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.program.injective he)
    change i.val = j.val at hv
    have hl := i.isLt
    omega
  · intro j hj
    apply Steane.replaceBits_outside
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val (L.readout.injective ((L.dataAgreement i).symm.trans he))
    change i.val = j.val at hv
    have hl := i.isLt
    omega

def desiredReport (report : List (Fin n)) (b : Qubits n) : Qubits reports :=
  fun i => ((report[i.val]?).map b).getD false

/-- The public interpreter word consists of the ordered native report and
one zero bit for each unused slot. -/
theorem desiredReport_word (report : List (Fin n)) (b : Qubits n) (hLen : report.length ≤ reports) :
    List.ofFn (desiredReport (reports := reports) report b) =
      report.map b ++ List.replicate (reports-report.length) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_map,List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn,desiredReport]
    by_cases h : i < report.length
    · rw [List.getElem?_eq_getElem h,List.getElem_append_left (by simpa only [List.length_map] using h),List.getElem_map]
      rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt h),List.getElem_append_right (by simpa only [List.length_map] using Nat.le_of_not_gt h),
        List.getElem_replicate]
      rfl

/-- Copy the simulated data's ordered reply into its report bank by XOR. -/
def routeBasis (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) : Qubits m :=
  Steane.replaceBits (reportWire L) x (fun i => xor (x (reportWire L i)) (desiredReport report (x ∘ dataWire L) i))

theorem routeBasis_data (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) :
    routeBasis L report x ∘ dataWire L = x ∘ dataWire L := by
  funext i
  simp only [Function.comp_apply, routeBasis]
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => data_off_report L i j h.symm)

private theorem routeBasis_report (L : Layout m n gates reports) (report : List (Fin n)) (x : Qubits m) (i : Fin reports) :
    routeBasis L report x (reportWire L i) = xor (x (reportWire L i)) (desiredReport report (x ∘ dataWire L) i) :=
  Steane.replaceBits_inside _ _ _ _

private theorem routeBasis_involutive (L : Layout m n gates reports) (report : List (Fin n)) :
    Function.Involutive (routeBasis L report) := by
  intro x
  funext j
  by_cases hj : ∃ i, reportWire L i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [routeBasis_report, routeBasis_data, routeBasis_report]
    cases x (reportWire L i) <;> cases desiredReport (reports := reports) report (x ∘ dataWire L) i <;> rfl
  · unfold routeBasis
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]

/-- On an installed program, the fixed interpreter is exactly the direct
circuit on the same data, followed by copying its resolved report. -/
theorem circuit_eq_routed_native (L : Layout m n gates reports) (c : Layered n) (report : List (Fin n))
    (hG : c.flatten.length ≤ gates) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x ∧
      installed L (evalWord (fullEval c report) (le_refl n)) (evalRoute reports (fullEval c report) (le_refl n)) x) :
    runLayered (circuit L) ζ = fun x => runLayered (Steane.embedCircuit (dataWire L) c) ζ (routeBasis L report x) := by
  let E := fullEval c report
  let word := evalWord E (le_refl n)
  let route := evalRoute reports E (le_refl n)
  let ready := installed L word route
  have hInstalled (x : Qubits m) (hx : ζ x ≠ 0) : ready x := (hζ x hx).2
  have hGate : ∀ x, gateDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hInstalled x hx).1 hd
  have hRead : ∀ x, readoutDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hInstalled x hx).2.1 hd
  have hReport : ∀ x, reportDirty L x → ζ x = 0 := fun x hd => by by_contra hx; exact (hζ x hx).1 hd
  funext x
  let y := routeBasis L report x
  let hReportWord := x ∘ reportWire L = desiredReport report (x ∘ dataWire L)
  let clear := Steane.replaceBits (reportWire L) x (fun _ => false)
  change runLayered (circuit L) ζ x = runLayered (Steane.embedCircuit (dataWire L) c) ζ y
  rw [Steane.runEmbedded_apply, show y ∘ dataWire L = x ∘ dataWire L from routeBasis_data L report x]
  have hReadoutStable (u : Qubits n) (i : Fin reports) :
      Steane.replaceBits (dataWire L) y u (reportWire L i) = y (reportWire L i) :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => data_off_report L j i hj)
  have h0 : runLayered c (0 : QState n) (x ∘ dataWire L) = 0 :=
    congrFun (Steane.runLayered_zero c) (x ∘ dataWire L)
  by_cases hCode : ready x
  · obtain ⟨hCleanG, hCleanR, hg, hr⟩ := hCode
    have hRun := run_eval L E (le_refl n) hG ζ hGate hRead hReport x hCleanG hCleanR hg hr
    let e : Fin n ↪ Fin m := (Fin.castLEEmb (le_refl n)).trans (dataWire L)
    have he : e = dataWire L := by ext i; rfl
    change runLayered (circuit L) ζ x =
      (if x ∘ reportWire L = desiredReport report (x ∘ e) then
        runLayered c (fun u => ζ (Steane.replaceBits e clear u)) (x ∘ e) else 0) at hRun
    rw [he] at hRun
    rw [hRun]
    by_cases h : hReportWord
    · have hY : y = clear := by
        funext j
        by_cases hj : ∃ i, reportWire L i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [show y (reportWire L i) = _ from routeBasis_report L report x i, show clear (reportWire L i) = false from
            Steane.replaceBits_inside _ _ _ _, show x (reportWire L i) = _ from congrFun h i]
          exact Bool.xor_self _
        · exact (Steane.replaceBits_outside _ _ _ _ hj).trans (Steane.replaceBits_outside _ _ _ _ hj).symm
      rw [if_pos h, hY]
    · have hSome : ∃ i : Fin reports, y (reportWire L i) = true := by
        by_contra hZero
        apply h
        funext j
        have hj : y (reportWire L j) = false := Bool.eq_false_of_not_eq_true (fun he => hZero ⟨j, he⟩)
        rw [show y (reportWire L j) = _ from routeBasis_report L report x j] at hj
        change x (reportWire L j) = desiredReport report (x ∘ dataWire L) j
        revert hj
        cases x (reportWire L j) <;> cases desiredReport (reports := reports) report (x ∘ dataWire L) j <;> decide
      obtain ⟨i, hi⟩ := hSome
      have hZero : (fun u => ζ (Steane.replaceBits (dataWire L) y u)) = 0 := by
        funext u
        exact hReport _ ⟨i, (hReadoutStable u i).trans hi⟩
      rw [if_neg h, hZero, h0]
  · have hZero : (fun u => ζ (Steane.replaceBits (dataWire L) y u)) = 0 := by
      funext u
      by_contra hu
      apply hCode
      exact (installed_report_replace L word route x _).mp ((installed_data_replace L word route y u).mp (hInstalled _ hu))
    rw [hZero, h0]
    by_contra hx
    exact hCode (circuit_installed ζ hInstalled x hx)

/-- Write the already selected classical report into the physical report
register. The rest of the basis vector, including all data, is preserved. -/
def reportXorBasis (L : Layout m n gates reports) (a : Qubits reports) (x : Qubits m) : Qubits m :=
  Steane.replaceBits (reportWire L) x (fun i => xor (x (reportWire L i)) (a i))

theorem reportXorBasis_data (L : Layout m n gates reports) (a : Qubits reports) (x : Qubits m) :
    reportXorBasis L a x ∘ dataWire L = x ∘ dataWire L := by
  funext i
  change reportXorBasis L a x (dataWire L i) = x (dataWire L i)
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => data_off_report L i j h.symm)

/-- On a projected report branch, coherent copying is the fixed XOR of
that observed word and a projection on the original data addresses. -/
theorem routeBasis_select_padded_report (L : Layout m n gates reports) (report : List (Fin n))
    (ρ : QState m)
    (hClean : ∀ x, ρ x ≠ 0 → x ∘ reportWire L = fun _ => false)
    (a : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = a then ρ (routeBasis L report x) else 0) =
      if desiredReport report (x ∘ dataWire L) = a then ρ (reportXorBasis L a x) else 0 := by
  let dataReport : Qubits reports := desiredReport report (x ∘ dataWire L)
  change (if _ then _ else _) = if dataReport = a then _ else _
  have hXor (u v : Qubits reports) (h : ∀ i, xor (u i) (v i) = false) : u = v := by
    funext i
    have hi := h i
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hFlip (i : Fin reports) : reportXorBasis L a x (reportWire L i) = xor (x (reportWire L i)) (a i) :=
    Steane.replaceBits_inside _ _ _ _
  by_cases hx : x ∘ reportWire L = a
  · by_cases hData : dataReport = a
    · have hw : routeBasis L report x = reportXorBasis L a x := by
        unfold routeBasis reportXorBasis
        congr 1
        funext i
        rw [← hData]
      simp only [hx, if_true, hData, hw]
    · rw [if_pos hx, if_neg hData]
      by_contra h
      have hZero := hClean _ h
      have hh : x ∘ reportWire L = dataReport := hXor _ _ fun i => by
        have hBit := congrFun hZero i
        change routeBasis L report x (reportWire L i) = false at hBit
        simpa only [routeBasis_report, Function.comp_apply, dataReport] using hBit
      exact hData (hh.symm.trans hx)
  · rw [if_neg hx]
    have hZero : ρ (reportXorBasis L a x) = 0 := by
      by_contra h
      have hZero := hClean _ h
      apply hx
      exact hXor _ _ fun i => by
        have hBit := congrFun hZero i
        change reportXorBasis L a x (reportWire L i) = false at hBit
        simpa only [hFlip, Function.comp_apply] using hBit
    simp only [hZero, ite_self]

/-- On a projected report branch, coherent copying is the fixed XOR of
that observed word and a projection on the original data addresses. -/
theorem routeBasis_select_report (L : Layout m n gates reports) (report : List (Fin n))
    (hR : report.length = reports) (ρ : QState m)
    (hClean : ∀ x, ρ x ≠ 0 → x ∘ reportWire L = fun _ => false)
    (a : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = a then ρ (routeBasis L report x) else 0) =
      if report.map (x ∘ dataWire L) = List.ofFn a then ρ (reportXorBasis L a x) else 0 := by
  let dataReport : Qubits reports := desiredReport report (x ∘ dataWire L)
  have hList := HonestSourceEval.take_report (fullEval ([] : Layered n) report)
    reports hR.le (x ∘ dataWire L)
  rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hList
  change List.ofFn dataReport = report.map (x ∘ dataWire L) at hList
  have hWord : report.map (x ∘ dataWire L) = List.ofFn a ↔ dataReport = a := by
    rw [← hList]
    exact List.ofFn_injective.eq_iff
  rw [routeBasis_select_padded_report L report ρ hClean a x]
  exact if_congr hWord.symm rfl rfl

/-- Native execution on the data register preserves the clean report bank
until the explicit report copy is applied. -/
theorem embedded_report_clean (L : Layout m n gates reports) (c : Layered n) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x)
    (x : Qubits m) (hx : runLayered (Steane.embedCircuit (dataWire L) c) ζ x ≠ 0) :
    x ∘ reportWire L = fun _ => false := by
  funext i
  change x (reportWire L i) = false
  by_contra hi
  have hBit := Bool.eq_true_of_not_eq_false hi
  have hZero (u : Qubits n) : ζ (Steane.replaceBits (dataWire L) x u) = 0 := by
    by_contra hu
    apply hζ _ hu
    exact ⟨i, (Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => data_off_report L j i hj)).trans hBit⟩
  apply hx
  rw [Steane.runEmbedded_apply, show (fun u => ζ (Steane.replaceBits (dataWire L) x u)) = 0 from funext hZero]
  exact congrFun (Steane.runLayered_zero c) (x ∘ dataWire L)

/-- With fresh report bits, the report predicate of the interpreter has the
same probability as the corresponding measurement on the direct circuit. -/
theorem circuit_report_mass (L : Layout m n gates reports) (c : Layered n) (report : List (Fin n))
    (hG : c.flatten.length ≤ gates) (hR : report.length = reports) (ζ : QState m)
    (hζ : ∀ x, ζ x ≠ 0 → ¬reportDirty L x ∧
      installed L (evalWord (fullEval c report) (le_refl n)) (evalRoute reports (fullEval c report) (le_refl n)) x)
    (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (List.ofFn (x ∘ reportWire L)) then ‖runLayered (circuit L) ζ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then
        ‖runLayered (Steane.embedCircuit (dataWire L) c) ζ x‖ ^ 2 else 0 := by
  let ρ := runLayered (Steane.embedCircuit (dataWire L) c) ζ
  let toggle : Qubits m ≃ Qubits m := (routeBasis_involutive L report).toPerm
  have hReady (x : Qubits m) (hx : ρ x ≠ 0) (i : Fin reports) : x (reportWire L i) = false :=
    congrFun (embedded_report_clean L c ζ (fun y h => (hζ y h).1) x hx) i
  rw [circuit_eq_routed_native L c report hG ζ hζ]
  rw [← toggle.sum_comp (fun x : Qubits m => if accept (List.ofFn (x ∘ reportWire L)) then
    ‖ρ (routeBasis L report x)‖ ^ 2 else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have hInv : routeBasis L report (toggle x) = x := routeBasis_involutive L report x
  rw [hInv]
  change (if accept (List.ofFn (toggle x ∘ reportWire L)) then ‖ρ x‖ ^ 2 else 0) =
    (if accept (report.map (x ∘ dataWire L)) then ‖ρ x‖ ^ 2 else 0)
  by_cases hx : ρ x = 0
  · simp [hx]
  · have hTarget : toggle x ∘ reportWire L = desiredReport report (x ∘ dataWire L) := by
      funext i
      change routeBasis L report x (reportWire L i) = _
      rw [routeBasis_report, hReady x hx i, Bool.false_xor]
    have hList := HonestSourceEval.take_report (fullEval c report) reports hR.le (x ∘ dataWire L)
    rw [List.take_of_length_le (by simpa only [List.length_ofFn] using hR.symm.le)] at hList
    change List.ofFn (desiredReport report (x ∘ dataWire L) : Qubits reports) = report.map (x ∘ dataWire L) at hList
    rw [hTarget, hList]

end

end QSampVerif.NativeEvalProgram
