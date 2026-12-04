import Theorems.Lem_QSampVerif_NativeSourceHistoryReality
import Theorems.Lem_QSampVerif_NativeSourceLocalHermitian

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private theorem history_single_isHermitian {n k : ℕ} (log : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) (hρ : ρ.IsHermitian) :
    ∀ u, ((Finsupp.single log ρ : NativeSourcePublicState n k) u).IsHermitian := by
  intro u
  rw [Finsupp.single_apply]
  split
  · exact hρ
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_zero]

private theorem history_sum_isHermitian {I : Type*} {n k : ℕ} (s : Finset I) (A : I → NativeSourcePublicState n k)
    (h : ∀ i ∈ s, ∀ u, (A i u).IsHermitian) : ∀ u, ((∑ i ∈ s, A i) u).IsHermitian := by
  intro u
  rw [Finsupp.finsetSum_apply]
  exact source_sum_isHermitian _ _ (fun i hi => h i hi u)

private theorem history_map_isHermitian {n k l : ℕ} (T : NativeSourcePublicState n k →+ NativeSourcePublicState n l)
    (h : ∀ log ρ, ρ.IsHermitian → ∀ u, (T (Finsupp.single log ρ) u).IsHermitian)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) : ∀ u, (T x u).IsHermitian := by
  have hX : (∑ log ∈ x.support, Finsupp.single log (x log)) = x := by
    ext log : 1
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hlog : log ∈ x.support
    · simp only [hlog, if_true]
    · simp only [hlog, if_false, Finsupp.notMem_support_iff.mp hlog]
  rw [← hX, map_sum]
  exact history_sum_isHermitian _ _ (fun log _ => h log _ (hx log))

private theorem nativeSourcePublicTransform_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeSourcePublicTransform S κ L first next choose k x) u).IsHermitian := by
  refine history_map_isHermitian (nativeSourcePublicTransform S κ L first next choose k).toAddMonoidHom ?_ x hx
  intro log ρ hρ
  change ∀ u, ((nativeSourcePublicTransform S κ L first next choose k (Finsupp.single log ρ)) u).IsHermitian
  rw [nativeSourcePublicTransform_single]
  exact history_sum_isHermitian _ _ (fun p _ => history_single_isHermitian _ _ (Matrix.isHermitian_mul_mul_conjTranspose _ hρ))

private theorem nativeUnretainedPublicTransform_isHermitian {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeUnretainedPublicTransform k S κ L first next decode request x) u).IsHermitian := by
  refine history_map_isHermitian (nativeUnretainedPublicTransform k S κ L first next decode request).toAddMonoidHom ?_ x hx
  intro log ρ hρ
  change ∀ u, ((nativeUnretainedPublicTransform k S κ L first next decode request (Finsupp.single log ρ)) u).IsHermitian
  rw [nativeUnretainedPublicTransform_single]
  exact history_sum_isHermitian _ _ (fun p _ => history_single_isHermitian _ _ (Matrix.isHermitian_mul_mul_conjTranspose _ hρ))

private theorem nativeRetainedSecondTransform_isHermitian {n : ℕ} (k : ℕ)
    (step : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (x : NativeSourcePublicState n (k+1)) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeRetainedSecondTransform k step anchor x) u).IsHermitian := by
  refine history_map_isHermitian (nativeRetainedSecondTransform k step anchor).toAddMonoidHom ?_ x hx
  intro log ρ hρ
  simp only [LinearMap.toAddMonoidHom_coe, nativeRetainedSecondTransform, Finsupp.lsum_single,
    nativePublicRecordedChannel, LinearMap.coe_mk, AddHom.coe_mk]
  exact history_sum_isHermitian _ _ (fun p _ => history_single_isHermitian _ _ (Matrix.isHermitian_mul_mul_conjTranspose _ hρ))

/-- Real, ideal, and all retained phase branches preserve Hermitian
blocks in the original public chronology. -/
theorem nativeSourcePolarizedTransformComplex_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) (z : Fin 4)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeSourcePolarizedTransformComplex S κ L first next choose k f z x) u).IsHermitian := by
  refine history_map_isHermitian (nativeSourcePolarizedTransformComplex S κ L first next choose k f z).toAddMonoidHom ?_ x hx
  intro log ρ hρ
  change ∀ u, ((nativeSourcePolarizedTransformComplex S κ L first next choose k f z (Finsupp.single log ρ)) u).IsHermitian
  rw [nativeSourcePolarizedTransformComplex_single]
  refine history_sum_isHermitian _ _ (fun r _ => history_single_isHermitian _ _ ?_)
  exact (nativeSourceFilteredPolarizedFamily_isHermitian _ _ _ _ _ _ _ _ _ ρ hρ f z _).submatrix _

/-- The challenged outcome-forgotten difference preserves Hermitian
blocks for every earlier public history, with the original raw reply. -/
theorem nativeSourceResidualTransform_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeSourceResidualTransform S κ L first next choose k x) u).IsHermitian := by
  refine history_map_isHermitian (nativeSourceResidualTransform S κ L first next choose k).toAddMonoidHom ?_ x hx
  intro log ρ hρ
  change ∀ u, ((nativeSourceResidualTransform S κ L first next choose k (Finsupp.single log ρ)) u).IsHermitian
  rw [nativeSourceResidualTransform_single]
  refine history_sum_isHermitian _ _ (fun r _ => history_single_isHermitian _ _ ?_)
  exact (nativeSourceFilteredResidualMap_isHermitian _ _ _ _ _ _ _ _ _ ρ hρ _).submatrix _

private theorem history_window_isHermitian {n k : ℕ} (step : ℕ → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n k)
    (window : List ℕ) (hStep : ∀ i x, (∀ u, (x u).IsHermitian) → ∀ u, ((step i x) u).IsHermitian)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeAttemptWindow step window x) u).IsHermitian := by
  rw [nativeAttemptWindow_apply]
  induction window generalizing x with
  | nil => exact hx
  | cons i window ih => exact ih _ (hStep i x hx)

private theorem history_chronology_isHermitian {n : ℕ} (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : ρ.IsHermitian) (k : ℕ)
    (T : ∀ i : Fin k, NativeSourcePublicState n i.val →ₗ[ℝ] NativeSourcePublicState n (i.val+1))
    (hT : ∀ i x, (∀ u, (x u).IsHermitian) → ∀ u, ((T i x) u).IsHermitian) :
    ∀ u, ((nativeSourcePublicChronologicalApply n ρ k T) u).IsHermitian := by
  induction k with
  | zero => exact history_single_isHermitian (n := n) (k := 0) [] ρ hρ
  | succ k ih =>
    simp only [nativeSourcePublicChronologicalApply, dependentChronologicalApply_succ]
    exact hT (Fin.last k) _ (ih (fun i => T i.castSucc) (fun i => hT i.castSucc))

theorem nativeSourceOriginalWindows_isHermitian (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.IsHermitian) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (T : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (hT : ∀ i x, (∀ u, (x u).IsHermitian) → ∀ u, ((T i x) u).IsHermitian) :
    ∀ u, ((nativeSourceOriginalWindows P S κ L ρ windows anchor decode request T) u).IsHermitian := by
  let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  have hFixed (k) : ∀ i x, (∀ u, (x u).IsHermitian) → ∀ u, ((fixed k i x) u).IsHermitian :=
    fun i => nativeUnretainedPublicTransform_isHermitian k S κ L _ _ decode (request i)
  rw [nativeSourceOriginalWindows_apply]
  refine history_window_isHermitian _ _ (hFixed _) _ (history_chronology_isHermitian ρ hρ _ _ ?_)
  intro i x hx
  simp only [LinearMap.comp_apply]
  exact nativeRetainedSecondTransform_isHermitian i.val _ (anchor i.val) _
    (hT i _ (history_window_isHermitian _ _ (hFixed _) x hx))

theorem nativeSourcePublicTransformComplex_isHermitian {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ)
    (x : NativeSourcePublicState n k) (hx : ∀ u, (x u).IsHermitian) :
    ∀ u, ((nativeSourcePublicTransformComplex S κ L first next choose k x) u).IsHermitian :=
  nativeSourcePublicTransform_isHermitian S κ L first next choose k x hx

end QSampVerif.HNTest.NativeLabel
