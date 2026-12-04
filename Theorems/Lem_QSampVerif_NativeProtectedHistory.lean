import Theorems.Lem_QSampVerif_RSPNativeMarkedAcceptance
import Theorems.Lem_QSampVerif_NativeTapeProgramList

set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

/-- A physical gate can change only its mixing wire. Diagonal gates may
read even a protected history wire and a CNOT leaves its control intact. -/
def historyMixingWire {m : ℕ} : Instr m → Option (Fin m)
  | .h i | .x i | .cnot _ i _ => some i
  | .s _ | .t _ => none

private theorem restrict_apply1 {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (U : Matrix Bool Bool ℂ) (i : Fin m)
    (hl : ∀ x b, read (Function.update x i b) = read x) (ψ : QState m) :
    markedHistoryFiber read h (apply1 U i ψ) = apply1 U i (markedHistoryFiber read h ψ) := by
  funext x
  simp only [markedHistoryFiber, apply1, hl]
  split <;> simp_all

private theorem restrict_apply1_diag {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H)
    (h : H) (U : Matrix Bool Bool ℂ) (hU : ∀ a b, b ≠ a → U a b = 0) (i : Fin m) (ψ : QState m) :
    markedHistoryFiber read h (apply1 U i ψ) = apply1 U i (markedHistoryFiber read h ψ) := by
  have hAct (φ : QState m) (x : Qubits m) : apply1 U i φ x = U (x i) (x i) * φ x := by
    unfold apply1
    rw [Finset.sum_eq_single (x i), Function.update_eq_self]
    · intro b _ hb
      rw [hU _ _ hb, zero_mul]
    · simp
  funext x
  simp only [markedHistoryFiber, hAct]
  split <;> simp_all

private theorem instr_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (g : Instr m) (hRead : ∀ j, historyMixingWire g = some j → ∀ x b, read (Function.update x j b) = read x)
    (ψ : QState m) : markedHistoryFiber read h (g.apply ψ) = g.apply (markedHistoryFiber read h ψ) := by
  cases g with
  | h i => exact restrict_apply1 read h _ i (hRead i rfl) ψ
  | x i => exact restrict_apply1 read h _ i (hRead i rfl) ψ
  | cnot i j hij =>
    funext x
    simp only [Instr.apply, cnotState, markedHistoryFiber, hRead j rfl]
  | s i =>
    exact restrict_apply1_diag read h _ (fun a b hb => by simp [sMat, Ne.symm hb]) i ψ
  | t i =>
    exact restrict_apply1_diag read h _ (fun a b hb => by simp [tMat, Ne.symm hb]) i ψ

/-- Conditioning on the previous protected readout commutes with the
whole native stage, even if its instructions use those bits as controls. -/
theorem runLayered_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (c : Layered m) (hRead : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ) := by
  have hLayer (l : List (Instr m)) (hRead : ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (φ : QState m) :
      markedHistoryFiber read h (runLayer l φ) = runLayer l (markedHistoryFiber read h φ) := by
    induction l generalizing φ with
    | nil => rfl
    | cons g l ih =>
      simp only [runLayer, List.foldl_cons]
      change markedHistoryFiber read h (runLayer l (g.apply φ)) = runLayer l (g.apply (markedHistoryFiber read h φ))
      rw [ih (fun a ha => hRead a (List.mem_cons_of_mem _ ha)), instr_historyFiber read h g (hRead g (List.mem_cons_self ..))]
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    simp only [runLayered, List.foldl_cons]
    change markedHistoryFiber read h (runLayered c (runLayer l ψ)) = runLayered c (runLayer l (markedHistoryFiber read h ψ))
    rw [ih (fun a ha => hRead a (List.mem_cons_of_mem _ ha)), hLayer l (hRead l (List.mem_cons_self ..))]

private theorem bornWeight_historyFiber {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H) (ψ : QState m) :
    bornWeight (markedHistoryFiber read h ψ) = ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : read x = h <;> simp [markedHistoryFiber, hx]

/-- Two protected portions of the same history can be conditioned on
together even when they occupy different physical register banks. -/
theorem markedHistoryFiber_pair {m : ℕ} {H J : Type*} [DecidableEq H] [DecidableEq J]
    (left : Qubits m → H) (right : Qubits m → J) (a : H) (b : J) (ψ : QState m) :
    markedHistoryFiber (fun x => (left x,right x)) (a,b) ψ =
      markedHistoryFiber left a (markedHistoryFiber right b ψ) := by
  funext x
  by_cases hl : left x = a <;> by_cases hr : right x = b <;> simp [markedHistoryFiber,hl,hr]

theorem runLayered_historyFiber_pair {m : ℕ} {H J : Type*} [DecidableEq H] [DecidableEq J]
    (c : Layered m) (left : Qubits m → H) (right : Qubits m → J) (a : H) (b : J)
    (hLeft : ∀ ψ, markedHistoryFiber left a (runLayered c ψ) = runLayered c (markedHistoryFiber left a ψ))
    (hRight : ∀ ψ, markedHistoryFiber right b (runLayered c ψ) = runLayered c (markedHistoryFiber right b ψ))
    (ψ : QState m) :
    markedHistoryFiber (fun x => (left x,right x)) (a,b) (runLayered c ψ) =
      runLayered c (markedHistoryFiber (fun x => (left x,right x)) (a,b) ψ) := by
  simp only [markedHistoryFiber_pair,hRight,hLeft]

/-- A circuit preserving each protected field preserves their complete
finite history, including histories whose fields have different types. -/
theorem runLayered_historyFiber_family {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {H : I → Type*} [∀ i, DecidableEq (H i)] (c : Layered m)
    (read : (i : I) → Qubits m → H i) (record : ∀ i, H i)
    (hFields : ∀ i ψ, markedHistoryFiber (read i) (record i) (runLayered c ψ) =
      runLayered c (markedHistoryFiber (read i) (record i) ψ)) (ψ : QState m) :
    markedHistoryFiber (fun x i => read i x) record (runLayered c ψ) =
      runLayered c (markedHistoryFiber (fun x i => read i x) record ψ) := by
  classical
  let project (s : Finset I) (φ : QState m) : QState m :=
    fun x => if ∀ i ∈ s, read i x = record i then φ x else 0
  have hStep (s : Finset I) (φ : QState m) : project s (runLayered c φ) = runLayered c (project s φ) := by
    induction s using Finset.induction_on with
    | empty =>
      have h (φ : QState m) : project ∅ φ = φ := by funext x; simp [project]
      rw [h,h]
    | @insert i s hi ih =>
      have h (φ : QState m) : project (insert i s) φ = markedHistoryFiber (read i) (record i) (project s φ) := by
        funext x
        simp only [project,Finset.forall_mem_insert,markedHistoryFiber]
        by_cases hi : read i x = record i <;> simp [hi]
      rw [h,h,ih,hFields]
  have hEq (φ : QState m) : markedHistoryFiber (fun x i => read i x) record φ = project Finset.univ φ := by
    funext x
    simp only [markedHistoryFiber,project,funext_iff,Finset.mem_univ,true_implies]
  rw [hEq,hEq,hStep]

/-- Decoding a preserved complete history into a counter or a branch
decision preserves the decoded event as well. -/
theorem runLayered_historyFiber_decode {m : ℕ} {H J : Type*} [Fintype H] [DecidableEq H] [DecidableEq J]
    (c : Layered m) (read : Qubits m → H) (decode : H → J) (j : J)
    (hRead : ∀ h φ, markedHistoryFiber read h (runLayered c φ) = runLayered c (markedHistoryFiber read h φ))
    (ψ : QState m) :
    markedHistoryFiber (decode ∘ read) j (runLayered c ψ) = runLayered c (markedHistoryFiber (decode ∘ read) j ψ) := by
  let S := Finset.univ.filter (fun h : H => decode h = j)
  have hFold (φ : QState m) : markedHistoryFiber (decode ∘ read) j φ = ∑ h ∈ S, markedHistoryFiber read h φ := by
    funext x
    rw [Finset.sum_apply,show S = Finset.univ.filter (fun h : H => decode h = j) from rfl,
      Finset.sum_filter,Finset.sum_eq_single (read x)]
    · simp [markedHistoryFiber]
    · intro h _ hh
      simp [markedHistoryFiber,hh.symm]
    · simp
  have hRun : runLayered c (∑ h ∈ S, markedHistoryFiber read h ψ) =
      ∑ h ∈ S, runLayered c (markedHistoryFiber read h ψ) := by
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [nativeCircuitLinear_apply]
  rw [hFold,hFold,hRun]
  apply Finset.sum_congr rfl
  intro h _
  exact hRead h ψ

/-- Any checked commuting history projection also preserves its Born mass. -/
theorem historyMass_eq_of_commutes {m : ℕ} {H : Type*} [DecidableEq H]
    (c : Layered m) (read : Qubits m → H) (h : H) (ψ : QState m)
    (hComm : markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ)) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖^2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖^2 else 0 := by
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← bornWeight_historyFiber, hComm,hMass,bornWeight_historyFiber]

/-- A deterministic relation between protected reads holds on every
occupied output once it held on every occupied input. -/
theorem historySupport_of_commutes {m : ℕ} {H : Type*} [DecidableEq H] (c : Layered m)
    (read : Qubits m → H) (holds : H → Prop) (ψ : QState m)
    (hComm : ∀ h, markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ))
    (hInput : ∀ x, ψ x ≠ 0 → holds (read x)) (y : Qubits m) (hy : runLayered c ψ y ≠ 0) : holds (read y) := by
  by_contra h
  have hZero : markedHistoryFiber read (read y) ψ = 0 := by
    funext x
    by_cases hx : read x = read y
    · have hs : ψ x = 0 := by
        by_contra ha
        exact h (hx ▸ hInput x ha)
      simp only [markedHistoryFiber,if_pos hx,hs,Pi.zero_apply]
    · simp only [markedHistoryFiber,if_neg hx,Pi.zero_apply]
  have he := congrFun (hComm (read y)) y
  have hRun : runLayered c (0 : QState m) = 0 := Steane.runLayered_zero c
  rw [hZero,hRun] at he
  exact hy (by simpa only [markedHistoryFiber,if_pos rfl,ite_true,Pi.zero_apply] using he)

/-- The native stage preserves the Born weight of each previous protected
history, before conditioning on any newly recorded outcomes. -/
theorem runLayered_preserves_history_mass {m : ℕ} {H : Type*} [DecidableEq H] (read : Qubits m → H) (h : H)
    (c : Layered m) (hRead : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, read (Function.update x j b) = read x) (ψ : QState m) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← bornWeight_historyFiber, runLayered_historyFiber read h c hRead, hMass, bornWeight_historyFiber]

/-- Target disjointness suffices for counters decoded from a set of
protected record addresses. An instruction may use any of these bits as
controls. -/
theorem runLayered_preserves_readout_mass {m : ℕ} {W H : Type*} [DecidableEq H]
    (wire : W → Fin m) (decode : (W → Bool) → H) (h : H) (c : Layered m)
    (hOff : ∀ l ∈ c, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ w, wire w ≠ j) (ψ : QState m) :
    (∑ x : Qubits m, if decode (x ∘ wire) = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if decode (x ∘ wire) = h then ‖ψ x‖ ^ 2 else 0 := by
  apply runLayered_preserves_history_mass (fun x => decode (x ∘ wire)) h c _ ψ
  intro l hl g hg j hj x b
  congr 1
  funext w
  exact Function.update_of_ne (hOff l hl g hg j hj w) b x

/-- Deterministic private bookkeeping may temporarily touch the source
bits. A verified basis action that restores them preserves the same
readout mass on arbitrary coherent inputs. -/
theorem runLayered_preserves_history_mass_of_basis {m : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (c : Layered m) (ψ : QState m)
    (hBasis : ∀ x, ψ x ≠ 0 → ∃ y, runLayered c (basisAmplitudes x) = basisAmplitudes y ∧ read y = read x) :
    (∑ x : Qubits m, if read x = h then ‖runLayered c ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read x = h then ‖ψ x‖ ^ 2 else 0 := by
  classical
  have hRun (φ : QState m) (y : Qubits m) :
      runLayered c φ y = ∑ x : Qubits m, φ x * runLayered c (basisAmplitudes x) y := by
    have hExpand : φ = ∑ x : Qubits m, φ x • basisAmplitudes x := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp only [if_true]
      · exact fun x _ hx => if_neg hx.symm
      · simp
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hProject : markedHistoryFiber read h (runLayered c ψ) = runLayered c (markedHistoryFiber read h ψ) := by
    funext y
    change (if read y = h then runLayered c ψ y else 0) = runLayered c (markedHistoryFiber read h ψ) y
    rw [hRun ψ y, hRun (markedHistoryFiber read h ψ) y]
    simp only [markedHistoryFiber, Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · obtain ⟨z, hz, hRead⟩ := hBasis x hx
      rw [hz]
      by_cases hy : y = z
      · subst y
        simp [basisAmplitudes, hRead]
      · simp [basisAmplitudes, hy]
  have hMass : bornWeight (runLayered c (markedHistoryFiber read h ψ)) = bornWeight (markedHistoryFiber read h ψ) :=
    runLayered_preserves_born_weight c (markedHistoryFiber read h ψ)
  rw [← bornWeight_historyFiber, hProject, hMass, bornWeight_historyFiber]

section

open NativeTapeTemplate Turing BoundedStackExecution E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Materializing all private message banks in advance preserves every
marginal of the original fair tape. The prepared work may depend on
future choices, while the source bits and their sector weights are unchanged. -/
theorem programList_preserves_outside_mass {f : Str → Str} {m tape jobs : ℕ} {W H : Type*} [DecidableEq H]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (cap t : ℕ)
    (P : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (program : Fin jobs → Template tape) (wire : W → Fin m) (read : (W → Bool) → H) (h : H) (ψ : QState m)
    (hOff : ∀ j, wire j ∉ Set.range P.workspace)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ i j, x ((P.slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (program i).length ≤ t)
    (hCap : ∀ i, (program i).length + t * pushMax M.tm.m ≤ cap) :
    (∑ x : Qubits m, if read (x ∘ wire) = h then ‖runLayered (programListCircuit M cap t P program) ψ x‖ ^ 2 else 0) =
      ∑ x : Qubits m, if read (x ∘ wire) = h then ‖ψ x‖ ^ 2 else 0 := by
  apply runLayered_preserves_history_mass_of_basis (fun x => read (x ∘ wire)) h _ ψ
  intro x hx
  obtain ⟨y, hBasis, hSame, _⟩ := programListCircuit_basis M cap t P program x (hZero x hx) hTime hCap
  exact ⟨y, hBasis, congrArg read (funext fun j => hSame (wire j) (hOff j))⟩

end

end QSampVerif.HNTest
