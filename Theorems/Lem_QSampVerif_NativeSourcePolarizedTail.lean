import Theorems.Lem_QSampVerif_NativeSourceLocalPolarization

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Reading a fixed reconstructed answer is insensitive to dephasing
the answer bank. The read may be deferred provided that subsequent
operations preserve this classical record. -/
theorem measureRetainedLabel_eq_recorded {n : ℕ} (axes : SourceAxisRequest)
    (ρ : RetainedDensity n) (v : Qubits 9) :
    measureRetainedLabel n axes ρ v =
      retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
  have hSame : retainedReportDensity v (classicalReconstruction axes ρ) =
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (x : Qubits (regularTagWidth n)) :
        Steane.replaceBits (retainedLabelLayout n).report x v ∘ (retainedLabelLayout n).report = v := by
      funext j
      exact Steane.replaceBits_inside _ _ _ j
    simp only [he, if_true]
  change retainedAnswerBlock v (classicalReconstruction axes ρ) = _
  unfold retainedAnswerBlock
  rw [hSame]

/-- The physical twirl choice is followed by the ordinary reconstruction
circuit, with exactly the original answer bank read. -/
def defectRecordedTail (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool)
    (coins : Qubits i.val) : Layered (regularTagWidth n) :=
  nativeTwirlOuterWord n i b coins ++ reconstructionCircuit (retainedLabelLayout n) axes

/-- The forced-family continuation is the fair average of its fixed
native coin words, preserving the particular reconstructed answer. -/
theorem defectOuterMap_recorded (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool)
    (ρ : RetainedDensity n) (v : Qubits 9) :
    defectOuterMap n axes i b ρ v = ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, retainedAnswerBlock v (nativeWordChannel (defectRecordedTail n axes i b coins) ρ) := by
  have h :
      defectOuterMap n axes i b ρ = ((1 / 2 : ℝ)^i.val) •
        ∑ coins : Qubits i.val, measureRetainedLabel n axes (nativeWordChannel (nativeTwirlOuterWord n i b coins) ρ) := by
    simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  calc
    _ = (((1 / 2 : ℝ)^i.val) •
        ∑ coins : Qubits i.val, measureRetainedLabel n axes (nativeWordChannel (nativeTwirlOuterWord n i b coins) ρ)) v :=
      congrFun h v
    _ = _ := by
      simp only [Pi.smul_apply,Finset.sum_apply,measureRetainedLabel_eq_recorded,defectRecordedTail,
        nativeWordChannel_append,LinearMap.comp_apply]

open scoped ComplexOrder

private theorem nativeRecord_positive {n : ℕ} (L : Layered (regularTagWidth n)) (v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : ρ.PosSemidef) :
    (retainedAnswerBlock v (nativeWordChannel L ρ)).PosSemidef :=
  retainedAnswerBlock_posSemidef v _ (hρ.mul_mul_conjTranspose_same _)

/-- Every local phase experiment induces a positive conditional density
on each literal retained label, for arbitrary positive incoming state. -/
theorem nativeSourceFilteredPolarizedFamily_pos {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : ρ.PosSemidef) (f : SourceDefectFamily) (z : Fin 4) (v : Qubits 9) :
    (nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z v).PosSemidef := by
  have hForget (blocks : RetainedLabelBlocks n) (h : ∀ u, (blocks u).PosSemidef) :
      (forgetRetainedLabel n blocks).PosSemidef := by
    change ((∑ u, blocks u).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)).PosSemidef
    exact (Matrix.posSemidef_sum Finset.univ (fun u _ => h u)).submatrix _
  rcases f with ⟨⟨i,b⟩,j⟩
  cases i with
  | none =>
    cases b
    · exact nativeFilteredPolarizedPair_pos S κ L first next anchor axes decode _ j z ρ hρ v
    · simp only [nativeSourceFilteredPolarizedFamily, if_true]
      rw [measureRetainedLabel_eq_recorded]
      exact nativeRecord_positive _ _ _ (hForget _ (fun v' => nativeFilteredPolarizedPair_pos S κ L first next anchor axes decode _ j z ρ hρ v'))
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily]
    rw [defectOuterMap_recorded]
    apply Matrix.PosSemidef.smul _ (by positivity : (0 : ℝ) ≤ (1/2)^i.val)
    apply Matrix.posSemidef_sum
    intro bits _
    apply nativeRecord_positive
    unfold sourceAxisMean
    apply Matrix.PosSemidef.smul _ (by positivity : (0 : ℝ) ≤ (Fintype.card SourceAxisRequest : ℝ)⁻¹)
    exact Matrix.posSemidef_sum Finset.univ (fun W _ => hForget _
      (fun v' => nativeFilteredPolarizedPair_pos S κ L first next anchor (forcedSourceAxes i W) decode _ j z ρ hρ v'))

end QSampVerif.HNTest.NativeLabel
