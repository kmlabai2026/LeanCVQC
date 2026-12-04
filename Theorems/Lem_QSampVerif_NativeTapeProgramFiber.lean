import Theorems.Lem_QSampVerif_NativeTapeProgram
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem blank_replace_inj {m w : ℕ} (bank : Fin w ↪ Fin m) (old : Qubits m) (state : Qubits w)
    (hBlank : ∀ j, old (bank j) = false) :
    Steane.replaceBits bank (Steane.replaceBits bank old state) (fun _ => false) = old := by
  funext i
  by_cases h : i ∈ Set.range bank
  · obtain ⟨j, rfl⟩ := h
    exact (Steane.replaceBits_inside _ _ _ _).trans (hBlank j).symm
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

private theorem reinstall {m w : ℕ} (bank : Fin w ↪ Fin m) (x : Qubits m) (state : Qubits w)
    (hRead : x ∘ bank = state) : Steane.replaceBits bank (Steane.replaceBits bank x (fun _ => false)) state = x := by
  funext i
  by_cases h : i ∈ Set.range bank
  · obtain ⟨j, rfl⟩ := h
    exact (Steane.replaceBits_inside _ _ _ _).trans (congrFun hRead j).symm
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

/-- In a coherent run the current raw reply may determine the program
word. An occupied output still has one exact occupied predecessor, with
its protected coordinates unchanged and its actual encoded output. -/
theorem programCircuit_occupied {f : Str → Str} {m tape cap t : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) (w : Template tape)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hBlank : ∀ x, ψ x ≠ 0 → ∀ j, x (P.work j) = false)
    (y : Qubits m) (hy : runLayered (programCircuit M cap t P w) ψ y ≠ 0) :
    let x := Steane.replaceBits P.work y (fun _ => false)
    ψ x ≠ 0 ∧ (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ P.work ∘ Padded.outputWire M.toTM2ComputableAux cap t =
        paddedBank cap (f (instantiate (x ∘ P.source) w)) := by
  classical
  intro x
  let body := programCircuit M cap t P w
  have hExpand : ψ = ∑ a : Qubits m, ψ a • basisAmplitudes a := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single z]
    · simp only [if_true]
    · exact fun a _ ha => if_neg ha.symm
    · simp
  have hRun : runLayered body ψ = ∑ a : Qubits m, ψ a • runLayered body (basisAmplitudes a) := by
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply,map_sum]
    simp only [map_smul,nativeCircuitLinear_apply]
  change runLayered body ψ y ≠ 0 at hy
  rw [hRun,Finset.sum_apply] at hy
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  simp only [Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at ha
  obtain ⟨s,hs,hOut⟩ := programCircuit_basis M cap t P w a (hBlank a ha.1) hTime hCap
  have hY : y = Steane.replaceBits P.work a s := by
    by_contra hne
    exact ha.2 (by rw [hs]; simp [basisAmplitudes,hne])
  have hx : x = a := by
    change Steane.replaceBits P.work y (fun _ => false) = a
    rw [hY]
    exact blank_replace_inj P.work a s (hBlank a ha.1)
  refine ⟨hx ▸ ha.1,fun j hj => (Steane.replaceBits_outside P.work y (fun _ => false) j hj).symm,?_⟩
  have hRead : y ∘ P.work = s := funext (fun j => (congrFun hY (P.work j)).trans (Steane.replaceBits_inside _ _ _ _))
  rw [← Function.comp_assoc,hRead,hx]
  exact hOut

/-- On an arbitrary coherent input with a fixed private machine word and
blank program work, the bounded-stack circuit only installs the computed
classical workspace. The entire input amplitude is preserved. -/
theorem programCircuit_amplitudes {f : Str → Str} {m tape cap t : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (word : Str) (hLength : word.length = w.length)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      (∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) :
    ∃ s, s ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f word) ∧
      ∀ y, runLayered (programCircuit M cap t P w) ψ y =
        if y ∘ P.work = s then ψ (Steane.replaceBits P.work y (fun _ => false)) else 0 := by
  classical
  obtain ⟨s, hOut, hBasis⟩ := programCircuit_basis_family M cap t P w word hLength hTime hCap
  refine ⟨s, hOut, ?_⟩
  intro y
  let old := Steane.replaceBits P.work y (fun _ => false)
  have hExpand : ψ = ∑ x : Qubits m, ψ x • basisAmplitudes x := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisAmplitudes, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
    · exact fun x _ hx => if_neg hx.symm
    · simp
  have hProof : runLayered (programCircuit M cap t P w) ψ =
      ∑ a : Qubits m, ψ a • runLayered (programCircuit M cap t P w) (basisAmplitudes a) := by
    conv_lhs => rw [hExpand]
    rw [← nativeCircuitLinear_apply, map_sum]
    simp only [map_smul, nativeCircuitLinear_apply]
  rw [hProof, Finset.sum_apply, Finset.sum_eq_single old]
  · by_cases hOld : ψ old = 0
    · simp [hOld, old]
    · obtain ⟨hBlank, hWord⟩ := hReady old hOld
      rw [hBasis old hBlank hWord]
      change ψ old * (if y = Steane.replaceBits P.work old s then 1 else 0) = _
      have hSame : y = Steane.replaceBits P.work old s ↔ y ∘ P.work = s := by
        constructor
        · intro h
          funext j
          exact (congrFun h (P.work j)).trans (Steane.replaceBits_inside _ _ _ _)
        · intro h
          exact (reinstall P.work y s h).symm
      by_cases hRead : y ∘ P.work = s
      · simp only [if_pos hRead, if_pos (hSame.mpr hRead), mul_one, old]
      · simp only [if_neg hRead, if_neg (fun h => hRead (hSame.mp h)), mul_zero]
  · intro a _ ha
    by_cases hOther : ψ a = 0
    · simp [hOther]
    · obtain ⟨hBlank, hWord⟩ := hReady a hOther
      rw [hBasis a hBlank hWord]
      change ψ a * (if y = Steane.replaceBits P.work a s then 1 else 0) = 0
      have hDifferent : y ≠ Steane.replaceBits P.work a s := by
        intro he
        apply ha
        dsimp only [old]
        rw [he, blank_replace_inj P.work a s hBlank]
      simp only [if_neg hDifferent, mul_zero]
  · simp

/-- Two disjoint formatter banks produce their deterministic workspace
records while preserving every amplitude of the common input fiber. -/
theorem programCircuit_pair_amplitudes {f₀ f₁ : Str → Str} {m tape₀ tape₁ cap₀ time₀ cap₁ time₁ : ℕ}
    (M₀ : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ i, Fintype (M₀.tm.Γ i)]
    (M₁ : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ i, Fintype (M₁.tm.Γ i)]
    (P₀ : ProgramLayout m tape₀ (Padded.width M₀.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout m tape₁ (Padded.width M₁.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : M₀.time.eval w₀.length ≤ time₀) (hTime₁ : M₁.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax M₀.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax M₁.tm.m ≤ cap₁)
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (ψ : QState m) (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁)) :
    ∃ s₀ s₁, s₀ ∘ Padded.outputWire M₀.toTM2ComputableAux cap₀ time₀ = paddedBank cap₀ (f₀ word₀) ∧
      s₁ ∘ Padded.outputWire M₁.toTM2ComputableAux cap₁ time₁ = paddedBank cap₁ (f₁ word₁) ∧
      ∀ y, runLayered (programCircuit M₀ cap₀ time₀ P₀ w₀ ++ programCircuit M₁ cap₁ time₁ P₁ w₁) ψ y =
        if y ∘ P₀.work = s₀ ∧ y ∘ P₁.work = s₁ then
          ψ (Steane.replaceBits P₀.work (Steane.replaceBits P₁.work y (fun _ => false)) (fun _ => false)) else 0 := by
  let first := programCircuit M₀ cap₀ time₀ P₀ w₀
  let second := programCircuit M₁ cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  obtain ⟨s₀, hOut₀, hRun₀⟩ := programCircuit_amplitudes M₀ P₀ w₀ word₀ hLength₀ hTime₀ hCap₀ ψ (fun a ha => (hReady a ha).1)
  have hReady₁ (a : Qubits m) (ha : ψ₀ a ≠ 0) :
      (∀ j, a (P₁.work j) = false) ∧ instantiate (a ∘ P₁.source) w₁ = word₁ := by
    let x := Steane.replaceBits P₀.work a (fun _ => false)
    have hx : ψ x ≠ 0 := by
      change runLayered first ψ a ≠ 0 at ha
      rw [hRun₀] at ha
      split at ha
      · exact ha
      · contradiction
    have h := (hReady x hx).2
    have hSame : x ∘ P₁.source = a ∘ P₁.source := by
      funext j
      change x (P₁.source j) = a (P₁.source j)
      exact Steane.replaceBits_outside P₀.work a (fun _ => false) _ (hSource j)
    exact ⟨fun j => (Steane.replaceBits_outside _ _ _ _ (hWork j)).symm.trans (h.1 j), hSame ▸ h.2⟩
  obtain ⟨s₁, hOut₁, hRun₁⟩ := programCircuit_amplitudes M₁ P₁ w₁ word₁ hLength₁ hTime₁ hCap₁ ψ₀ hReady₁
  refine ⟨s₀, s₁, hOut₀, hOut₁, fun y => ?_⟩
  rw [show runLayered (first ++ second) ψ = runLayered second ψ₀ from List.foldl_append .., hRun₁]
  have hSame : Steane.replaceBits P₁.work y (fun _ => false) ∘ P₀.work = y ∘ P₀.work := by
    funext j
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    exact hWork i ⟨j, hi.symm⟩
  by_cases hRight : y ∘ P₁.work = s₁
  · rw [if_pos hRight]
    change runLayered first ψ _ = _
    rw [hRun₀, hSame]
    simp only [hRight, and_true]
  · simp only [hRight, and_false, if_false]

end QSampVerif.NativeTapeTemplate
