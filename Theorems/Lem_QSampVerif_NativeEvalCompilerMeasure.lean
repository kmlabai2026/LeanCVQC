import Theorems.Lem_QSampVerif_NativeEvalRoutingMeasure
import Theorems.Lem_QSampVerif_NativeEvalPreparation
import Theorems.Lem_QSampVerif_HonestSourceEvalFiber

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeProgramEncoding BoundedStackExecution
open scoped Classical

noncomputable section

variable {m n gates reports cap localWidth : ℕ} {L : Layout m n gates reports}

private theorem data_before (loader : Loader m n gates reports) (x : Qubits m) :
    loader.before x ∘ dataWire loader.eval = x ∘ dataWire loader.eval := by
  let e := dataWire loader.eval
  have hSelf : Steane.replaceBits e x (x ∘ e) = x := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ _
    · exact Steane.replaceBits_outside _ _ _ _ h
  have h := HonestSourceEval.Loader.before_data loader (le_refl n) x (x ∘ e)
  change loader.before (Steane.replaceBits e x (x ∘ e)) = Steane.replaceBits e (loader.before x) (x ∘ e) at h
  rw [hSelf] at h
  funext i
  exact (congrFun h (e i)).trans (Steane.replaceBits_inside _ _ _ _)

private theorem compiler_data_disjoint (W : CompilerWires L localWidth cap) (i : Fin localWidth) (j : Fin n) :
    W.localBank i ≠ dataWire L j := W.offGate i _

private theorem replace_data_compiler (W : CompilerWires L localWidth cap) (x : Qubits m) (v : Qubits n) :
    Steane.replaceBits (dataWire L) x v ∘ W.localBank = x ∘ W.localBank := by
  funext i
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => compiler_data_disjoint W i j h.symm)

private theorem replace_compiler_data (W : CompilerWires L localWidth cap) (x : Qubits m) (v : Qubits localWidth) :
    Steane.replaceBits W.localBank x v ∘ dataWire L = x ∘ dataWire L := by
  funext i
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => compiler_data_disjoint W j i h)

/-- The classical preparation of the interpreter workspace carries each
data-dependent amplitude factor on the same original data coordinate. -/
theorem CompilerWires.preparation_data_mul (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) (f : QState n) (x : Qubits m) :
    runLayered (W.preparation hCap p) (fun y => f (y ∘ dataWire L) * ψ y) x =
      f (x ∘ dataWire L) * runLayered (W.preparation hCap p) ψ x := by
  let z := (W.loader hCap).before x
  let y := Steane.replaceBits W.localBank z a
  have hData : y ∘ dataWire L = x ∘ dataWire L :=
    (replace_compiler_data W z a).trans (data_before (W.loader hCap) x)
  have h := W.preparation_run hCap p a b hp (fun y => f (y ∘ dataWire L) * ψ y)
    (fun y hy => by rw [hψ y hy,mul_zero]) x
  change _ = (if z ∘ W.localBank = b then f (y ∘ dataWire L) * ψ y else 0) at h
  rw [h,W.preparation_run hCap p a b hp ψ hψ,hData]
  change (if z ∘ W.localBank = b then f (x ∘ dataWire L) * ψ y else 0) =
    f (x ∘ dataWire L) * (if z ∘ W.localBank = b then ψ y else 0)
  split <;> simp

theorem CompilerWires.embedded_preserves_local_basis (W : CompilerWires L localWidth cap) (c : Layered n)
    (a : Qubits localWidth) (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    ∀ x, x ∘ W.localBank ≠ a → runLayered (Steane.embedCircuit (dataWire L) c) ψ x = 0 := by
  intro x hx
  rw [Steane.runEmbedded_apply]
  have hZero : (fun v => ψ (Steane.replaceBits (dataWire L) x v)) = 0 := by
    funext v
    exact hψ _ (fun he => hx ((replace_data_compiler W x v).symm.trans he))
  rw [hZero]
  exact congrFun (Steane.runLayered_zero c) _

/-- The classical compiler and installation stages commute with every circuit
on the fixed interpreter's shared data bank, on a fixed classical input. -/
theorem CompilerWires.preparation_commutes_data (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) :
    runLayered (Steane.embedCircuit (dataWire L) c) (runLayered (W.preparation hCap p) ψ) =
      runLayered (W.preparation hCap p) (runLayered (Steane.embedCircuit (dataWire L) c) ψ) := by
  let e := dataWire L
  let loader := W.loader hCap
  let η := runLayered (Steane.embedCircuit e c) ψ
  let ζ := runLayered (W.preparation hCap p) ψ
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  funext x
  let z := loader.before x
  let y := Steane.replaceBits W.localBank z a
  have hBasis : runLayered (W.preparation hCap p) η x = if z ∘ W.localBank = b then η y else 0 :=
    W.preparation_run hCap p a b hp η hη x
  have hData : y ∘ e = x ∘ e := (replace_compiler_data W z a).trans (data_before loader x)
  have hPull (v : Qubits n) : ζ (Steane.replaceBits e x v) =
      if z ∘ W.localBank = b then ψ (Steane.replaceBits e y v) else 0 := by
    have he : loader.before (Steane.replaceBits e x v) = Steane.replaceBits e z v :=
      HonestSourceEval.Loader.before_data loader (le_refl n) x v
    have hPrep := W.preparation_run hCap p a b hp ψ hψ (Steane.replaceBits e x v)
    change ζ (Steane.replaceBits e x v) =
      (if (loader.before (Steane.replaceBits e x v)) ∘ W.localBank = b then
        ψ (Steane.replaceBits W.localBank (loader.before (Steane.replaceBits e x v)) a) else 0) at hPrep
    rw [he, replace_data_compiler W, HonestSourceEval.replaceComm W.localBank e (compiler_data_disjoint W)] at hPrep
    exact hPrep
  change runLayered (Steane.embedCircuit e c) ζ x = _
  rw [hBasis, Steane.runEmbedded_apply]
  have hInputs : (fun v => ζ (Steane.replaceBits e x v)) = fun v =>
      if z ∘ W.localBank = b then ψ (Steane.replaceBits e y v) else 0 := funext hPull
  rw [hInputs]
  by_cases h : z ∘ W.localBank = b
  · simp only [if_pos h]
    change _ = runLayered (Steane.embedCircuit e c) ψ y
    rw [Steane.runEmbedded_apply, hData]
  · simp only [if_neg h]
    exact congrFun (Steane.runLayered_zero c) (x ∘ e)

private def keepData (L : Layout m n gates reports) (P : Qubits n → Bool) (ψ : QState m) : QState m :=
  fun x => if P (x ∘ dataWire L) then ψ x else 0

private theorem preparation_keeps_filter (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (ψ : QState m) (hψ : ∀ x, x ∘ W.localBank ≠ a → ψ x = 0) (P : Qubits n → Bool) :
    keepData L P (runLayered (W.preparation hCap p) ψ) = runLayered (W.preparation hCap p) (keepData L P ψ) := by
  have hSeed (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : keepData L P ψ x = 0 := by
    simp only [keepData, hψ x hx, ite_self]
  funext x
  let loader := W.loader hCap
  let y := Steane.replaceBits W.localBank (loader.before x) a
  have hPsi := W.preparation_run hCap p a b hp ψ hψ x
  have hFilter := W.preparation_run hCap p a b hp _ hSeed x
  change (if P (x ∘ dataWire L) then runLayered (W.preparation hCap p) ψ x else 0) =
    runLayered (W.preparation hCap p) (keepData L P ψ) x
  rw [hPsi, hFilter]
  change (if P (x ∘ dataWire L) then (if (loader.before x) ∘ W.localBank = b then ψ y else 0) else 0) =
    (if (loader.before x) ∘ W.localBank = b then keepData L P ψ y else 0)
  have hData : y ∘ dataWire L = x ∘ dataWire L :=
    (replace_compiler_data W (loader.before x) a).trans (data_before loader x)
  simp only [keepData, hData]
  by_cases h : (loader.before x) ∘ W.localBank = b
  · simp only [h, if_true]
  · simp only [h, if_false, ite_self]

/-- The compiler acts as an independent preparation of classical workspace.
The remaining permutation copies the resolved native report and preserves
the entire shared quantum data register. -/
theorem CompilerWires.circuit_eq_prepared_data (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false)) :
    runLayered (W.circuit hCap p) ψ = fun x =>
      runLayered (W.preparation hCap p) (runLayered (Steane.embedCircuit (dataWire L) c) ψ)
        (routeBasis L report x) := by
  let E := fullEval c report
  let ζ := runLayered (W.preparation hCap p) ψ
  have hSupport (x : Qubits m) (hx : ζ x ≠ 0) : ¬reportDirty L x ∧
      installed L (evalWord E (le_refl n)) (evalRoute reports E (le_refl n)) x := by
    obtain ⟨hg, hr, ho, hgc, hrc⟩ := W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady x hx
    exact ⟨ho, hg, hr, hgc, hrc⟩
  have hψ (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : ψ x = 0 := by
    by_contra hy
    exact hx (hReady x hy).1
  have hRun : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  rw [hRun, circuit_eq_routed_native L c report hG ζ hSupport, W.preparation_commutes_data hCap p a b hp c ψ hψ]

/-- Conditioning on one physical reply keeps the exact native data
projection. The remaining transformations are classical workspace
preparation and writing the fixed reply into its separate report bank. -/
theorem CompilerWires.circuit_selected_padded_state (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (reply : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = reply then runLayered (W.circuit hCap p) ψ x else 0) =
      runLayered (W.preparation hCap p)
        (fun y => if desiredReport report (y ∘ dataWire L) = reply then
          runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0)
        (reportXorBasis L reply x) := by
  let E := fullEval c report
  let ζ := runLayered (W.preparation hCap p) ψ
  let η := runLayered (Steane.embedCircuit (dataWire L) c) ψ
  let ρ := runLayered (W.preparation hCap p) η
  let P (v : Qubits n) := decide (desiredReport report v = reply)
  have hψ (y : Qubits m) (hy : y ∘ W.localBank ≠ a) : ψ y = 0 := by
    by_contra h
    exact hy (hReady y h).1
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  have hζ (y : Qubits m) (hy : ζ y ≠ 0) : ¬reportDirty L y :=
    (W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady y hy).2.2.1
  have hρ (y : Qubits m) (hy : ρ y ≠ 0) : y ∘ reportWire L = fun _ => false := by
    have he : runLayered (Steane.embedCircuit (dataWire L) c) ζ = ρ :=
      W.preparation_commutes_data hCap p a b hp c ψ hψ
    apply embedded_report_clean L c ζ hζ y
    rw [he]
    exact hy
  rw [W.circuit_eq_prepared_data hCap p a b hp c report hG hOutput ψ hReady]
  change (if x ∘ reportWire L = reply then ρ (routeBasis L report x) else 0) = _
  rw [routeBasis_select_padded_report L report ρ hρ reply x]
  have hSelected : keepData L P η = fun y => if desiredReport report (y ∘ dataWire L) = reply then
      runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0 := by
    funext y
    simp only [keepData, P, decide_eq_true_eq, η]
  have hFilter := congrFun (preparation_keeps_filter W hCap p a b hp η hη P) (reportXorBasis L reply x)
  rw [hSelected] at hFilter
  simpa only [keepData, P, decide_eq_true_eq, reportXorBasis_data, ρ] using hFilter

/-- Conditioning on one physical reply keeps the exact native data
projection. The remaining transformations are classical workspace
preparation and writing the fixed reply into its separate report bank. -/
theorem CompilerWires.circuit_selected_state (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates) (hR : report.length = reports)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (reply : Qubits reports) (x : Qubits m) :
    (if x ∘ reportWire L = reply then runLayered (W.circuit hCap p) ψ x else 0) =
      runLayered (W.preparation hCap p)
        (fun y => if report.map (y ∘ dataWire L) = List.ofFn reply then
          runLayered (Steane.embedCircuit (dataWire L) c) ψ y else 0)
        (reportXorBasis L reply x) := by
  rw [W.circuit_selected_padded_state hCap p a b hp c report hG hOutput ψ hReady reply x]
  congr 1
  funext y
  have hReport := desiredReport_word (reports := reports) report (y ∘ dataWire L) hR.le
  rw [hR,Nat.sub_self,List.replicate_zero,List.append_nil] at hReport
  exact if_congr ((List.ofFn_injective.eq_iff).symm.trans (by rw [hReport])) rfl rfl

/-- A runtime program compiler that emits the exact installed records yields
exactly the same accepted Born mass as direct execution of the original
native circuit on the original shared data, for arbitrary input data. -/
theorem CompilerWires.report_mass (W : CompilerWires L localWidth cap)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (p : Layered localWidth) (a b : Qubits localWidth)
    (hp : runLayered p (basisAmplitudes a) = basisAmplitudes b)
    (c : Layered n) (report : List (Fin n)) (hG : c.flatten.length ≤ gates) (hR : report.length = reports)
    (hOutput : b ∘ W.paddedOutput = paddedBank cap (rawEvalProgram n gates reports (fullEval c report) (le_refl n)))
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 → x ∘ W.localBank = a ∧
      ¬gateDirty L x ∧ ¬readoutDirty L x ∧ ¬reportDirty L x ∧
      (∀ j, x (gateProgramWires L j) = false) ∧ (∀ j, x (readoutProgramWires L j) = false))
    (accept : Str → Bool) :
    (∑ x : Qubits m, if accept (List.ofFn (x ∘ reportWire L)) then ‖runLayered (W.circuit hCap p) ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then
        ‖runLayered (Steane.embedCircuit (dataWire L) c) ψ x‖ ^ 2 else 0 := by
  let E := fullEval c report
  let η := runLayered (Steane.embedCircuit (dataWire L) c) ψ
  let ζ := runLayered (W.preparation hCap p) ψ
  let P (v : Qubits n) := accept (report.map v)
  have hSupport (x : Qubits m) (hx : ζ x ≠ 0) : ¬reportDirty L x ∧
      installed L (evalWord E (le_refl n)) (evalRoute reports E (le_refl n)) x := by
    obtain ⟨hg, hr, ho, hgc, hrc⟩ := W.preparation_support hCap E (le_refl n) p a b hp hOutput ψ hReady x hx
    exact ⟨ho, hg, hr, hgc, hrc⟩
  have hψ (x : Qubits m) (hx : x ∘ W.localBank ≠ a) : ψ x = 0 := by
    by_contra hy
    exact hx (hReady x hy).1
  have hη := W.embedded_preserves_local_basis c a ψ hψ
  have hRun : runLayered (W.circuit hCap p) ψ = runLayered (NativeEvalProgram.circuit L) ζ := by
    simp only [CompilerWires.circuit, CompilerWires.preparation, ζ, runLayered, List.foldl_append]
  rw [hRun, circuit_report_mass L c report hG hR ζ hSupport, W.preparation_commutes_data hCap p a b hp c ψ hψ]
  have hBorn (φ : QState m) : bornWeight (keepData L P φ) =
      ∑ x : Qubits m, if accept (report.map (x ∘ dataWire L)) then ‖φ x‖ ^ 2 else 0 := by
    unfold bornWeight
    apply Finset.sum_congr rfl
    intro x _
    change ‖if P (x ∘ dataWire L) then φ x else 0‖ ^ 2 =
      if P (x ∘ dataWire L) then ‖φ x‖ ^ 2 else 0
    split <;> simp
  rw [← hBorn, ← hBorn, preparation_keeps_filter W hCap p a b hp η hη P]
  exact runLayered_preserves_born_weight ..

end

end QSampVerif.NativeEvalProgram
