import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZUseLogicalProgram

set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

private def tenCases {P : Fin 10 → Sort*}
    (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₇ : P 7) (a₈ : P 8) (a₉ : P 9) (s : Fin 10) : P s := by
  refine Fin.cases a₀ (fun j => ?_) s
  refine Fin.cases a₁ (fun j => ?_) j
  refine Fin.cases a₂ (fun j => ?_) j
  refine Fin.cases a₃ (fun j => ?_) j
  refine Fin.cases a₄ (fun j => ?_) j
  refine Fin.cases a₅ (fun j => ?_) j
  refine Fin.cases a₆ (fun j => ?_) j
  refine Fin.cases a₇ (fun j => ?_) j
  refine Fin.cases a₈ (fun j => ?_) j
  exact Fin.cases a₉ (fun j => j.elim0) j

private def controlPair₀ : Fin 2 ↪ Fin 5 := useAddressPair 0 1 (by decide)
private def controlPair₁ : Fin 2 ↪ Fin 4 := useAddressPair 0 2 (by decide)
private def controlPair₂ : Fin 2 ↪ Fin 3 := useAddressPair 1 2 (by decide)

/-- The ideal action between consecutive physical cut boundaries. Prelude
gates and decoded Pauli updates remain in their literal chronological order. -/
noncomputable def nativeUseGroupedLogicalStep {Ref : Type*} (b : UseDecodedRecord) (s : Fin 10) :
    (Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) →
      (Qubits (nativeUseWorkingCount s.succ) → Ref → ℂ) :=
  tenCases (P := fun s => (Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) →
      (Qubits (nativeUseWorkingCount s.succ) → Ref → ℂ))
    (fun φ => logicalHadamardAt (5 : Fin 6) (nativeUseClearLogicalPrelude 0 φ))
    (fun φ => logicalReadLast .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ))
    (logicalHadamardAt (1 : Fin 5))
    (fun φ => if useDecodedBit b.2.2 0 then logicalCNOTAt controlPair₀ φ else φ)
    (fun φ => logicalFrameAt (2 : Fin 5) false (useDecodedBit b.2.2 0) (logicalHadamardAt (1 : Fin 5) φ))
    (logicalReadLast .z b.2.2.2.1)
    (fun φ => logicalFrameAt (1 : Fin 4) (useDecodedBit b.2.2 1) false
      (if useDecodedBit b.2.2 1 then logicalCNOTAt controlPair₁ φ else φ))
    (logicalReadLast .z b.2.2.2.2)
    (fun φ => logicalFrameAt (0 : Fin 3) (useDecodedBit b.2.2 2) false
      (if useDecodedBit b.2.2 2 then logicalCNOTAt controlPair₂ φ else φ))
    (logicalHadamardAt (2 : Fin 3)) s

/-- Clear logical amplitudes at each original grouped read boundary. -/
noncomputable def nativeUseGroupedLogicalTrajectory {Ref : Type*} (b : UseDecodedRecord)
    (φ : Qubits 6 → Ref → ℂ) : (s : Fin 11) → Qubits (nativeUseWorkingCount s) → Ref → ℂ :=
  Fin.induction (motive := fun s => Qubits (nativeUseWorkingCount s) → Ref → ℂ)
    φ (nativeUseGroupedLogicalStep b)

theorem nativeUseGroupedLogicalTrajectory_succ {Ref : Type*} (b : UseDecodedRecord)
    (φ : Qubits 6 → Ref → ℂ) (s : Fin 10) :
    nativeUseGroupedLogicalTrajectory b φ s.succ =
      nativeUseGroupedLogicalStep b s (nativeUseGroupedLogicalTrajectory b φ s.castSucc) :=
  Fin.induction_succ _ _ _

set_option maxHeartbeats 900000 in
/-- The grouped shape used by the adversarial native replay is the very
same coherent program as the original sixteen Figure 10 instructions. -/
theorem nativeUseGroupedLogicalTrajectory_final {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (b : UseDecodedRecord) (φ : Qubits 6 → Ref → ℂ) :
    nativeUseGroupedLogicalTrajectory b φ 10 = (nativeHonestUseProgram split tr π aux b.2.2).logical φ := by
  rfl

private theorem logicalHadamard_mulRef {A B : Type*} {n : ℕ} (i : Fin n)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalHadamardAt i (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalHadamardAt i φ a (project r) := by
  funext a r
  simp only [logicalHadamardAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem logicalMeasure_mulRef {A B : Type*} {n : ℕ} (basis : MeasurementBasis) (b : Bool)
    (φ : Qubits (n+1) → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalReadLast basis b (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalReadLast basis b φ a (project r) := by
  cases basis with
  | z => rfl
  | x =>
    funext a r
    simp only [logicalReadLast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

private theorem logicalFrame_mulRef {A B : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    logicalFrameAt i x z (fun a r => g r * φ a (project r)) =
      fun a r => g r * logicalFrameAt i x z φ a (project r) := by
  funext a r
  simp only [logicalFrameAt]
  ring

private theorem logicalControlled_mulRef {A B : Type*} {n : ℕ} (select : Fin 2 ↪ Fin n) (c : Bool)
    (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ) :
    (if c then logicalCNOTAt select (fun a r => g r * φ a (project r)) else fun a r => g r * φ a (project r)) =
      fun a r => g r * (if c then logicalCNOTAt select φ else φ) a (project r) := by
  cases c <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary retained resource factor can pass through any ideal
chronological working gate. Its basis may differ from the working private
reference, with `project` keeping the original private coordinate. -/
theorem nativeUseGroupedLogicalStep_mulRef {A B : Type*} (b : UseDecodedRecord) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → B → ℂ) (project : A → B) (g : A → ℂ) :
    nativeUseGroupedLogicalStep b s (fun a r => g r * φ a (project r)) =
      fun a r => g r * nativeUseGroupedLogicalStep b s φ a (project r) := by
  fin_cases s
  · have h : nativeUseClearLogicalPrelude (0 : Fin 10) (fun a r => g r * φ a (project r)) =
        fun a r => g r * nativeUseClearLogicalPrelude 0 φ a (project r) := rfl
    exact (congrArg (logicalHadamardAt (5 : Fin 6)) h).trans
      (logicalHadamard_mulRef (5 : Fin 6) (nativeUseClearLogicalPrelude 0 φ) project g)
  · have h : nativeUseClearLogicalPrelude (1 : Fin 10) (fun a r => g r * φ a (project r)) =
        fun a r => g r * nativeUseClearLogicalPrelude 1 φ a (project r) := rfl
    exact (congrArg (logicalReadLast .x b.2.2.1) h).trans
      (logicalMeasure_mulRef .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ) project g)
  · exact logicalHadamard_mulRef (1 : Fin 5) φ project g
  · exact logicalControlled_mulRef controlPair₀ (useDecodedBit b.2.2 0) φ project g
  · change logicalFrameAt (2 : Fin 5) false (useDecodedBit b.2.2 0)
      (logicalHadamardAt (1 : Fin 5) (fun a r => g r * φ a (project r))) = _
    rw [logicalHadamard_mulRef]
    exact logicalFrame_mulRef (2 : Fin 5) false (useDecodedBit b.2.2 0) _ project g
  · exact logicalMeasure_mulRef .z b.2.2.2.1 φ project g
  · exact (congrArg (logicalFrameAt (1 : Fin 4) (useDecodedBit b.2.2 1) false)
      (logicalControlled_mulRef controlPair₁ (useDecodedBit b.2.2 1) φ project g)).trans
        (logicalFrame_mulRef (1 : Fin 4) (useDecodedBit b.2.2 1) false _ project g)
  · exact logicalMeasure_mulRef .z b.2.2.2.2 φ project g
  · exact (congrArg (logicalFrameAt (0 : Fin 3) (useDecodedBit b.2.2 2) false)
      (logicalControlled_mulRef controlPair₂ (useDecodedBit b.2.2 2) φ project g)).trans
        (logicalFrame_mulRef (0 : Fin 3) (useDecodedBit b.2.2 2) false _ project g)
  · exact logicalHadamard_mulRef (2 : Fin 3) φ project g

end QSampVerif.CCZInjection
