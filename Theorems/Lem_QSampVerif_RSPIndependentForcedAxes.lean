import Theorems.Lem_QSampVerif_RSPBasisSampling
import Theorems.Lem_QSampVerif_RSPMarkedPreparationRequest

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Insert the prescribed axis and draw all eight other axes from a
fresh field. The original computation mode and outer reconstruction
axes play no part in this inner question. -/
def independentForcedAxes (i : Fin 19) (fresh : Fin 8 → Axis) : SourceAxisRequest :=
  Fin.insertNth (sourceTwirlCoordinate i).2 (sourceTwirlCoordinate i).1 fresh

theorem independentForcedAxes_coordinate (i : Fin 19) (fresh : Fin 8 → Axis) :
    independentForcedAxes i fresh (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1 := by
  simp [independentForcedAxes]

theorem independentForcedAxes_injective (i : Fin 19) : Function.Injective (independentForcedAxes i) := by
  intro s t h
  have he := congrArg (Fin.removeNth (sourceTwirlCoordinate i).2) h
  simpa only [independentForcedAxes,Fin.removeNth_insertNth] using he

theorem forcedSourceAxes_eq_independent (i : Fin 19) (axes : SourceAxisRequest) :
    forcedSourceAxes i axes = independentForcedAxes i (Fin.removeNth (sourceTwirlCoordinate i).2 axes) := by
  exact (Fin.insertNth_removeNth _ _ _).symm

/-- The exact auxiliary average in the 120-family expansion samples
precisely eight independent axes. The ninth input of the full uniform
axis average is overwritten and sums out. -/
theorem sourceAxisMean_forced_eq_independent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : Fin 19) (F : SourceAxisRequest → E) :
    sourceAxisMean (fun W => F (forcedSourceAxes i W)) =
      ((5 : ℝ)^8)⁻¹ • (∑ a : Fin 8 → Axis, F (independentForcedAxes i a)) := by
  let e := Fin.insertNthEquiv (fun _ : Fin 9 => Axis) (sourceTwirlCoordinate i).2
  let g (a : Fin 8 → Axis) := F (independentForcedAxes i a)
  have hCard : (Fintype.card SourceAxisRequest : ℝ) = 5^9 := by
    norm_num [SourceAxisRequest,Axis]
  have hSum : (∑ W : SourceAxisRequest, F (forcedSourceAxes i W)) =
      (Fintype.card Axis : ℝ) • (∑ a, g a) := by
    rw [← e.sum_comp (fun W => F (forcedSourceAxes i W))]
    rw [Fintype.sum_prod_type]
    have h (a : Axis) (v : Fin 8 → Axis) : F (forcedSourceAxes i (e (a,v))) = g v := by
      rw [forcedSourceAxes_eq_independent]
      have hv : Fin.removeNth (sourceTwirlCoordinate i).2 (e (a,v)) = v :=
        Fin.removeNth_insertNth (α := fun _ : Fin 9 => Axis) _ a v
      rw [hv]
    simp only [h,Finset.sum_const,Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [sourceAxisMean,hCard,hSum,smul_smul]
  have h5 : (Fintype.card Axis : ℝ) = 5 := by simp [Axis]
  rw [h5]
  norm_num [g]

/-- The existing tagged-axis residue sampler can be reused with a
separate fresh field. Its eight-axis distribution, before the injective
insertion of the forced coordinate, has the same dyadic TV bound. -/
theorem independentForcedAxes_tv (i : Fin 19) (bits : ℕ) :
    (1 / 2 : ℝ) * (∑ a : Fin 8 → Axis,
      |(Fintype.card {u : Qubits (tagSampleBits bits) //
        independentForcedAxes i (sampleRSPTagAxes bits u) = independentForcedAxes i a} : ℝ) /
          (2 ^ tagSampleBits bits : ℕ) - 1 / Fintype.card (Fin 8 → Axis)|) ≤ ((2 : ℝ)^bits)⁻¹ := by
  have h (a : Fin 8 → Axis) :
      Fintype.card {u : Qubits (tagSampleBits bits) //
        independentForcedAxes i (sampleRSPTagAxes bits u) = independentForcedAxes i a} =
      Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = a} := by
    exact Fintype.card_congr ((Equiv.refl _).subtypeEquiv
      (fun _ => (independentForcedAxes_injective i).eq_iff))
  simp only [h]
  exact sampleRSPTagAxes_tv bits

/-- On a tag-axis forced family, reusing the original computational
request leaves the computation coordinate deterministically Z. This
witness distinguishes that older routing from the prescribed auxiliary
law before any quantum work occurs. -/
theorem reusedComputationalAxes_forced_tag_at_zero (i : Fin 19) (hi : (sourceTwirlCoordinate i).2 ≠ 0)
    (choice : Fin 4) (tags : Fin 8 → Axis) :
    forcedSourceAxes i (rspPreparationAxes .computational choice tags) 0 = Z := by
  rw [forcedSourceAxes,Function.update_of_ne hi.symm,rspPreparationAxes_computation]
  rfl

/-- For a fixed forced-coordinate index, a uniform classical program
emits any readout of the independently chosen inner axes. -/
theorem independentForcedAxes_readout_polytime (i : Fin 19) (read : SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (fresh : Qubits (tagSampleBits bits)),
      f (List.ofFn fresh) = read (independentForcedAxes i (sampleRSPTagAxes bits fresh)) := by
  obtain ⟨f, hf, h⟩ := rspPreparationReadout_polytime .computational 0
    (fun W => read (independentForcedAxes i (Fin.tail W)))
  exact ⟨f,hf,fun bits fresh => h bits fresh⟩

/-- The experiment's plaintext and the axes used to diagnose the raw
reply share the same fresh inner request. The outer axes remain those
of the original request. -/
def independentMarkedAxes (choice : Fin 21) (W : SourceAxisRequest) (fresh : Fin 8 → Axis) : SourceAxisRequest :=
  Fin.cases W (Fin.cases W (fun i : Fin 19 => independentForcedAxes i fresh)) choice

def independentMarkedQuestion (reference : Question 9) (choice : Fin 21)
    (W : SourceAxisRequest) (fresh : Fin 8 → Axis) : Question 9 :=
  if choice = 1 then reference else preparationQuestion 9 (independentMarkedAxes choice W fresh)

theorem independentMarkedQuestion_paired (reference : Question 9) (W : SourceAxisRequest)
    (fresh : Fin 8 → Axis) (f : SourceDefectFamily) :
    independentMarkedQuestion reference (markedPreparationChoice (.paired f)) W fresh =
      f.1.1.elim (preparationQuestion 9 W) (fun i => preparationQuestion 9 (independentForcedAxes i fresh)) := by
  rcases f with ⟨⟨j,b⟩,p⟩
  cases j <;> rfl

end QSampVerif.HNTest
