import Theorems.Lem_QSampVerif_CCZNativeGroupedLogical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

private theorem logicalH_add {R : Type*} {n : ℕ} (i : Fin n) (f g : Qubits n → R → ℂ) :
    logicalHadamardAt i (f+g) = logicalHadamardAt i f + logicalHadamardAt i g := by
  funext x r
  simp only [logicalHadamardAt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem logicalRead_add {R : Type*} {n : ℕ} (basis : MeasurementBasis) (b : Bool)
    (f g : Qubits (n+1) → R → ℂ) :
    logicalReadLast basis b (f+g) = logicalReadLast basis b f + logicalReadLast basis b g := by
  cases basis with
  | z => rfl
  | x =>
    funext x r
    simp only [logicalReadLast, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem logicalFrame_add {R : Type*} {n : ℕ} (i : Fin n) (x z : Bool) (f g : Qubits n → R → ℂ) :
    logicalFrameAt i x z (f+g) = logicalFrameAt i x z f + logicalFrameAt i x z g := by
  funext y r
  simp only [logicalFrameAt, Pi.add_apply, mul_add]

private theorem logicalControlled_add {R : Type*} {n : ℕ} (select : Fin 2 ↪ Fin n) (b : Bool)
    (f g : Qubits n → R → ℂ) :
    (if b then logicalCNOTAt select (f+g) else f+g) =
      (if b then logicalCNOTAt select f else f) + (if b then logicalCNOTAt select g else g) := by
  cases b <;> rfl

private def pair₀ : Fin 2 ↪ Fin 5 := useAddressPair 0 1 (by decide)
private def pair₁ : Fin 2 ↪ Fin 4 := useAddressPair 0 2 (by decide)
private def pair₂ : Fin 2 ↪ Fin 3 := useAddressPair 1 2 (by decide)

private theorem nativeUseGroupedLogicalStep_add {Ref : Type*} (b : UseDecodedRecord) (s : Fin 10)
    (f g : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    nativeUseGroupedLogicalStep b s (f+g) =
      nativeUseGroupedLogicalStep b s f + nativeUseGroupedLogicalStep b s g := by
  fin_cases s
  · exact logicalH_add (5 : Fin 6) (nativeUseClearLogicalPrelude 0 f) (nativeUseClearLogicalPrelude 0 g)
  · exact logicalRead_add .x b.2.2.1 (nativeUseClearLogicalPrelude 1 f) (nativeUseClearLogicalPrelude 1 g)
  · exact logicalH_add (1 : Fin 5) f g
  · exact logicalControlled_add pair₀ (useDecodedBit b.2.2 0) f g
  · exact (congrArg (logicalFrameAt (2 : Fin 5) false (useDecodedBit b.2.2 0))
      (logicalH_add (1 : Fin 5) f g)).trans (logicalFrame_add (2 : Fin 5) false (useDecodedBit b.2.2 0) _ _)
  · exact logicalRead_add .z b.2.2.2.1 f g
  · exact (congrArg (logicalFrameAt (1 : Fin 4) (useDecodedBit b.2.2 1) false)
      (logicalControlled_add pair₁ (useDecodedBit b.2.2 1) f g)).trans
        (logicalFrame_add (1 : Fin 4) (useDecodedBit b.2.2 1) false _ _)
  · exact logicalRead_add .z b.2.2.2.2 f g
  · exact (congrArg (logicalFrameAt (0 : Fin 3) (useDecodedBit b.2.2 2) false)
      (logicalControlled_add pair₂ (useDecodedBit b.2.2 2) f g)).trans
        (logicalFrame_add (0 : Fin 3) (useDecodedBit b.2.2 2) false _ _)
  · exact logicalH_add (2 : Fin 3) f g

/-- The exact ideal grouped logical action is linear even with a retained
private reference. -/
noncomputable def nativeUseGroupedLogicalLinearMap {Ref : Type*} (b : UseDecodedRecord) (s : Fin 10) :
    (Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) →ₗ[ℂ]
      (Qubits (nativeUseWorkingCount s.succ) → Ref → ℂ) where
  toFun := nativeUseGroupedLogicalStep b s
  map_add' := nativeUseGroupedLogicalStep_add b s
  map_smul' a f := nativeUseGroupedLogicalStep_mulRef b s f id (fun _ => a)

/-- Coherent linear contraction of a private reference can be performed
before or after the logical action of the addressed native group. -/
theorem nativeUseGroupedLogicalStep_weightedSum {A B T : Type*} [Fintype T]
    (b : UseDecodedRecord) (s : Fin 10) (φ : T → Qubits (nativeUseWorkingCount s.castSucc) → B → ℂ)
    (project : A → B) (g : T → A → ℂ) :
    nativeUseGroupedLogicalStep b s (fun a r => ∑ t, g t r * φ t a (project r)) =
      fun a r => ∑ t, g t r * nativeUseGroupedLogicalStep b s (φ t) a (project r) := by
  let F := nativeUseGroupedLogicalLinearMap (Ref := A) b s
  let P (t : T) (a : Qubits (nativeUseWorkingCount s.castSucc)) (r : A) := g t r * φ t a (project r)
  have h₀ : (∑ t, P t) = fun a r => ∑ t, g t r * φ t a (project r) := by
    funext a r
    simp only [Finset.sum_apply, P]
  rw [← h₀]
  change F (∑ t, P t) = _
  rw [map_sum]
  funext a r
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  exact congrFun (congrFun (nativeUseGroupedLogicalStep_mulRef b s (φ t) project (g t)) a) r

end QSampVerif.CCZInjection
