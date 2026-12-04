import Theorems.Lem_QSampVerif_NativeTapeProgramFiber
import Theorems.Lem_QSampVerif_RealGateCompilation
import Theorems.Lem_QSampVerif_NativeBlankRegister

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Classical

/-- Embed the live history in an ambient state whose other coordinates
carry a specified classical assignment. -/
noncomputable def spectatorAmplitude {k m : ℕ} (live : Fin k ↪ Fin m) (spectators : Qubits m) (φ : QState k) : QState m :=
  ∑ v : Qubits k, φ v • basisAmplitudes (replaceBits live spectators v)

private theorem sameSpectators_iff {k m : ℕ} (live : Fin k ↪ Fin m) (x y : Qubits m) :
    (∀ j, j ∉ Set.range live → y j = x j) ↔ y = replaceBits live x (y ∘ live) := by
  constructor
  · intro h
    funext j
    by_cases hj : j ∈ Set.range live
    · obtain ⟨u,rfl⟩ := hj
      exact (replaceBits_inside live x (y ∘ live) u).symm
    · exact (h j hj).trans (replaceBits_outside _ _ _ _ hj).symm
  · intro h j hj
    exact (congrFun h j).trans (replaceBits_outside _ _ _ _ hj)

theorem spectatorAmplitude_apply {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k) (y : Qubits m) :
    spectatorAmplitude live x φ y =
      if ∀ j, j ∉ Set.range live → y j = x j then φ (y ∘ live) else 0 := by
  simp only [spectatorAmplitude,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAmplitudes,mul_ite,mul_one,mul_zero]
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,Finset.sum_eq_single (y ∘ live)]
    · exact if_pos ((sameSpectators_iff live x y).mp h)
    · intro v _ hv
      apply if_neg
      intro he
      apply hv
      funext j
      exact (replaceBits_inside live x v j).symm.trans (congrFun he (live j)).symm
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro v _
    exact if_neg (fun he => h (fun j hj => (congrFun he j).trans (replaceBits_outside _ _ _ _ hj)))

theorem spectatorAmplitude_zero {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) :
    spectatorAmplitude live x (0 : QState k) = 0 := by
  funext y
  rw [spectatorAmplitude_apply]
  simp only [Pi.zero_apply,ite_self]

theorem spectatorAmplitude_support {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k)
    (y : Qubits m) (hy : spectatorAmplitude live x φ y ≠ 0) :
    ∀ j, j ∉ Set.range live → y j = x j := by
  by_contra h
  exact hy ((spectatorAmplitude_apply live x φ y).trans (if_neg h))

/-- A state supported on one spectator assignment is precisely its
unnormalized live amplitude on that assignment. -/
theorem spectatorAmplitude_eq_of_support {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (ψ : QState m)
    (hSupport : ∀ y, ψ y ≠ 0 → ∀ j, j ∉ Set.range live → y j = x j) :
    spectatorAmplitude live x (fun v => ψ (replaceBits live x v)) = ψ := by
  funext y
  rw [spectatorAmplitude_apply]
  by_cases h : ∀ j, j ∉ Set.range live → y j = x j
  · rw [if_pos h,← (sameSpectators_iff live x y).mp h]
  · rw [if_neg h]
    exact (not_ne_iff.mp (fun hn => h (hSupport y hn))).symm

theorem spectatorAmplitude_bornWeight {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k) :
    bornWeight (spectatorAmplitude live x φ) = bornWeight φ := by
  unfold bornWeight
  let e := wireSubsetBasisEquiv live
  let s := (e x).2
  rw [Fintype.sum_equiv e _ (fun p => ‖if p.2 = s then φ p.1 else 0‖^2)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  · intro y
    have h : (∀ j, j ∉ Set.range live → y j = x j) ↔ (e y).2 = s :=
      ⟨fun h => funext fun j => h j.1 j.2,fun h j hj => congrFun h ⟨j,hj⟩⟩
    rw [spectatorAmplitude_apply]
    exact congrArg (fun z : ℂ => ‖z‖^2) (if_congr h rfl rfl)

theorem spectatorAmplitude_weighted {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) (φ : QState k)
    (weight : Qubits m → ℝ) (hWeight : ∀ y, (∀ j, j ∉ Set.range live → y j = x j) → weight y = weight x) :
    (∑ y, weight y * ‖spectatorAmplitude live x φ y‖^2) = weight x * bornWeight φ := by
  rw [← spectatorAmplitude_bornWeight live x φ]
  change _ = weight x * ∑ y, ‖spectatorAmplitude live x φ y‖^2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : spectatorAmplitude live x φ y = 0
  · rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  · rw [hWeight y (spectatorAmplitude_support live x φ y h)]

theorem spectatorAmplitude_basis {k m : ℕ} (live : Fin k ↪ Fin m) (x : Qubits m) :
    spectatorAmplitude live x (basisAmplitudes (x ∘ live)) = basisAmplitudes x := by
  classical
  unfold spectatorAmplitude
  rw [Finset.sum_eq_single (x ∘ live)]
  · simp only [basisAmplitudes]
    rw [replaceBits_restrict]
    simp
  · intro v _ hv
    simp only [basisAmplitudes, if_neg hv, zero_smul]
  · simp

/-- Adding blank live coordinates, or returning them to the spectator
assignment, preserves the exact ambient state. -/
theorem spectatorAmplitude_onRegister {k r m : ℕ} (e : Fin k ↪ Fin r) (wide : Fin r ↪ Fin m)
    (x : Qubits m) (φ : QState k) (hBlank : ∀ j, j ∉ Set.range e → x (wide j) = false) :
    spectatorAmplitude wide x (onRegister e φ) = spectatorAmplitude (e.trans wide) x φ := by
  classical
  funext y
  rw [spectatorAmplitude_apply,spectatorAmplitude_apply]
  have h : (∀ j, j ∉ Set.range (e.trans wide) → y j = x j) ↔
      (∀ j, j ∉ Set.range wide → y j = x j) ∧ outsideZero e (y ∘ wide) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j (fun ⟨u,hu⟩ => hj ⟨e u,hu⟩),fun j hj => ?_⟩
      exact (h (wide j) (fun ⟨u,hu⟩ => hj ⟨u,wide.injective hu⟩)).trans (hBlank j hj)
    · rintro ⟨hOuter,hInner⟩ j hj
      by_cases hw : j ∈ Set.range wide
      · obtain ⟨u,rfl⟩ := hw
        have hu : u ∉ Set.range e := fun ⟨v,hv⟩ => hj ⟨v,congrArg wide hv⟩
        exact (hInner u hu).trans (hBlank u hu).symm
      · exact hOuter j hw
  let same := ∀ j, j ∉ Set.range (e.trans wide) → y j = x j
  let outer := ∀ j, j ∉ Set.range wide → y j = x j
  let inner := outsideZero e (y ∘ wide)
  let val := φ ((y ∘ wide) ∘ e)
  change (if outer then if inner then val else 0 else 0) = if same then val else 0
  by_cases ho : outer
  · rw [if_pos ho]
    exact if_congr ((and_iff_right ho).symm.trans h.symm) rfl rfl
  · rw [if_neg ho,if_neg (fun hs : same => ho (h.mp hs).1)]

/-- Restrict a fixed-history state to the wires of an operation. The
overlap of the operation and the live chart is their shared core. -/
theorem spectatorAmplitude_localFiber {n k r m : ℕ} (live : Fin k ↪ Fin m) (slot : Fin r ↪ Fin m)
    (liveCore : Fin n ↪ Fin k) (slotCore : Fin n ↪ Fin r) (hCore : slotCore.trans slot = liveCore.trans live)
    (hSlot : ∀ j, j ∉ Set.range slotCore → slot j ∉ Set.range live) (x y : Qubits m) (φ : QState k) :
    (fun z => spectatorAmplitude live x φ (replaceBits slot y z)) =
      if ∀ j, j ∉ Set.range live → j ∉ Set.range slot → y j = x j then
        spectatorAmplitude slotCore (x ∘ slot) (fun v => φ (replaceBits liveCore (y ∘ live) v)) else 0 := by
  classical
  have hAt (i : Fin n) : slot (slotCore i) = live (liveCore i) :=
    congrArg (fun e : Fin n ↪ Fin m => e i) hCore
  have hRead (z : Qubits r) : replaceBits slot y z ∘ live = replaceBits liveCore (y ∘ live) (z ∘ slotCore) := by
    funext j
    by_cases hj : j ∈ Set.range liveCore
    · obtain ⟨i,rfl⟩ := hj
      change replaceBits slot y z (live (liveCore i)) = replaceBits liveCore (y ∘ live) (z ∘ slotCore) (liveCore i)
      rw [← hAt,replaceBits_inside,replaceBits_inside]
      rfl
    · have hOff : live j ∉ Set.range slot := by
        rintro ⟨i,hi⟩
        by_cases h : i ∈ Set.range slotCore
        · obtain ⟨u,rfl⟩ := h
          exact hj ⟨u,live.injective ((hAt u).symm.trans hi)⟩
        · exact hSlot i h ⟨j,hi.symm⟩
      exact (replaceBits_outside slot y z _ hOff).trans
        (replaceBits_outside liveCore (y ∘ live) (z ∘ slotCore) j hj).symm
  let outer := ∀ j, j ∉ Set.range live → j ∉ Set.range slot → y j = x j
  have hSame (z : Qubits r) : (∀ j, j ∉ Set.range live → replaceBits slot y z j = x j) ↔
      outer ∧ ∀ j, j ∉ Set.range slotCore → z j = x (slot j) := by
    constructor
    · intro h
      exact ⟨fun j hj hs => (replaceBits_outside slot y z j hs).symm.trans (h j hj),
        fun j hj => (replaceBits_inside slot y z j).symm.trans (h _ (hSlot j hj))⟩
    · rintro ⟨hOuter,hLocal⟩ j hj
      by_cases hs : j ∈ Set.range slot
      · obtain ⟨u,rfl⟩ := hs
        have hu : u ∉ Set.range slotCore := fun ⟨i,hi⟩ => hj ⟨liveCore i,(hAt i).symm.trans (congrArg slot hi)⟩
        exact (replaceBits_inside slot y z u).trans (hLocal u hu)
      · exact (replaceBits_outside slot y z j hs).trans (hOuter j hj hs)
  change _ = if outer then _ else _
  by_cases h : outer
  · rw [if_pos h]
    funext z
    rw [spectatorAmplitude_apply,spectatorAmplitude_apply]
    exact if_congr ((hSame z).trans (and_iff_right h)) (congrArg φ (hRead z)) rfl
  · rw [if_neg h]
    funext z
    exact (spectatorAmplitude_apply live x φ _).trans (if_neg (fun h' => h ((hSame z).mp h').1))

/-- Distinct assignments to a classical record outside the live chart
remain disjoint after summing the branches. -/
theorem spectatorAmplitude_sum_record_apply {k r m : ℕ} (live : Fin k ↪ Fin m) (report : Fin r ↪ Fin m)
    (hOff : ∀ j, report j ∉ Set.range live) (x y : Qubits m) (branch : Qubits r → QState k) :
    (∑ u : Qubits r, spectatorAmplitude live (replaceBits report x u) (branch u)) y =
      spectatorAmplitude live (replaceBits report x (y ∘ report)) (branch (y ∘ report)) y := by
  rw [Finset.sum_apply, Finset.sum_eq_single (y ∘ report)]
  · intro u _ hu
    rw [spectatorAmplitude_apply]
    apply if_neg
    intro h
    exact hu (funext fun j => (replaceBits_inside report x u j).symm.trans (h _ (hOff j)).symm)
  · simp

theorem runLayered_spectatorAmplitude {k m : ℕ} (live : Fin k ↪ Fin m) (x y : Qubits m) (c : Layered m)
    (hBasis : ∀ v, runLayered c (basisAmplitudes (replaceBits live x v)) = basisAmplitudes (replaceBits live y v))
    (φ : QState k) :
    runLayered c (spectatorAmplitude live x φ) = spectatorAmplitude live y φ := by
  rw [spectatorAmplitude,spectatorAmplitude,← nativeCircuitLinear_apply,map_sum]
  simp only [map_smul,nativeCircuitLinear_apply,hBasis]

/-- A classical involution acting off the live chart transports its
spectator assignment with exactly the original amplitudes. -/
theorem runLayered_spectatorAmplitude_involution {k m : ℕ} (live : Fin k ↪ Fin m) (c : Layered m)
    (f : Qubits m → Qubits m) (hInv : Function.Involutive f)
    (hRun : ∀ ψ y, runLayered c ψ y = ψ (f y))
    (hComm : ∀ x v, f (replaceBits live x v) = replaceBits live (f x) v) (x : Qubits m) (φ : QState k) :
    runLayered c (spectatorAmplitude live x φ) = spectatorAmplitude live (f x) φ := by
  apply runLayered_spectatorAmplitude live x (f x) c _ φ
  intro v
  funext y
  rw [hRun]
  have h : f y = replaceBits live x v ↔ y = replaceBits live (f x) v := by
    rw [← hComm]
    exact ⟨fun h => (hInv y).symm.trans (congrArg f h),fun h => (congrArg f h).trans (hInv _)⟩
  simp only [basisAmplitudes,h]

theorem replaceBits_commute_of_disjoint {k w m : ℕ} (live : Fin k ↪ Fin m) (work : Fin w ↪ Fin m)
    (hOff : ∀ j, work j ∉ Set.range live) (x : Qubits m) (v : Qubits k) (z : Qubits w) :
    replaceBits work (replaceBits live x v) z = replaceBits live (replaceBits work x z) v := by
  funext j
  by_cases hj : j ∈ Set.range work
  · obtain ⟨u,rfl⟩ := hj
    rw [replaceBits_inside,replaceBits_outside _ _ _ _ (hOff u),replaceBits_inside]
  · by_cases hk : j ∈ Set.range live
    · obtain ⟨u,rfl⟩ := hk
      rw [replaceBits_outside _ _ _ _ hj,replaceBits_inside,replaceBits_inside]
    · rw [replaceBits_outside _ _ _ _ hj,replaceBits_outside _ _ _ _ hk,
        replaceBits_outside _ _ _ _ hk,replaceBits_outside _ _ _ _ hj]

end QSampVerif.Steane

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A configured bounded-stack program changes only its classical
workspace when its source word is outside the live quantum coordinates. -/
theorem programCircuit_spectatorAmplitude {k m tape cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap time)) (w : Template tape)
    (live : Fin k ↪ Fin m) (x : Qubits m)
    (hSource : ∀ j, P.source j ∉ Set.range live) (hWork : ∀ j, P.work j ∉ Set.range live)
    (hBlank : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval w.length ≤ time) (hCap : w.length + time * pushMax M.tm.m ≤ cap) :
    ∃ z, z ∘ Padded.outputWire M.toTM2ComputableAux cap time = paddedBank cap (f (instantiate (x ∘ P.source) w)) ∧
      ∀ φ, runLayered (programCircuit M cap time P w) (Steane.spectatorAmplitude live x φ) =
        Steane.spectatorAmplitude live (Steane.replaceBits P.work x z) φ := by
  let word := instantiate (x ∘ P.source) w
  have hLen : word.length = w.length := List.length_map ..
  obtain ⟨z,hOut,hBasis⟩ := programCircuit_basis_family M cap time P w word hLen hTime hCap
  refine ⟨z,hOut,fun φ => Steane.runLayered_spectatorAmplitude live x (Steane.replaceBits P.work x z) _ (fun v => ?_) φ⟩
  let input := Steane.replaceBits live x v
  have hSource' : input ∘ P.source = x ∘ P.source := funext (fun j => Steane.replaceBits_outside _ _ _ _ (hSource j))
  have hWork' (j : _) : input (P.work j) = false := (Steane.replaceBits_outside _ _ _ _ (hWork j)).trans (hBlank j)
  have h := hBasis input hWork' (congrArg (fun a => instantiate a w) hSource')
  dsimp only [input] at h
  rw [Steane.replaceBits_commute_of_disjoint live P.work hWork x v z] at h
  exact h

end QSampVerif.NativeTapeTemplate
