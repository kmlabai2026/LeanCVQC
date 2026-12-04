import Theorems.Lem_QSampVerif_NativeSourcePolarizedTail

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The accepted local phase amplitude on one literal ciphertext and
raw reply. Both defect arms use this same record. -/
noncomputable def nativeSourcePhaseBranchKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (r : SourceRecord S κ L first) (ψ : QState n) : RetainedBasis n → ℂ :=
  sourcePolarizedBranch
    (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
    (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z *ᵥ ψ

private theorem filteredPolarizedPair_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4) (ψ φ : QState n) (v : Qubits 9) :
    nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z (Matrix.vecMulVec ψ (star φ)) v =
      ∑ r ∈ records, if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        Matrix.vecMulVec (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ)
          (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ)) else 0 := by
  unfold nativeFilteredPolarizedPair nativeSourcePhaseBranchKet
  apply Finset.sum_congr rfl
  intro r _
  split
  · dsimp only
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  · rfl

private theorem forgetFilteredPolarizedPair_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4) (ψ φ : QState n) :
    forgetRetainedLabel n (nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z
      (Matrix.vecMulVec ψ (star φ))) =
      ∑ r ∈ records, Matrix.vecMulVec
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
        (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ ∘ retainedLayoutBasis n)) := by
  ext x y
  simp only [forgetRetainedLabel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.submatrix_apply,Matrix.sum_apply,
    filteredPolarizedPair_dyads,Matrix.vecMulVec_apply,Pi.star_apply,Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hIf (v : Qubits 9) :
      (if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        Matrix.vecMulVec (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ)
          (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ)) else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y) =
      if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ (retainedLayoutBasis n x) *
          star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ (retainedLayoutBasis n y))
      else 0 := by split <;> rfl
  simp only [hIf,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The complete local phase term is a sum of exact native ket dyads
with the same literal record. Forced-axis and twirl choices have their
original normalized weights and the reconstructed answer is copied. -/
theorem nativeSourceFilteredPolarizedFamily_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ψ φ : QState n)
    (f : SourceDefectFamily) (z : Fin 4) (v : Qubits 9) :
    let C := reconstructionCircuit (retainedLabelLayout n) axes
    let phase (W : SourceAxisRequest) (r : SourceRecord S κ L first) :=
      nativeSourcePhaseBranchKet S κ L first next anchor W decode f.2 z r
    let recorded (W : SourceAxisRequest) (tail : Layered (regularTagWidth n)) (r : SourceRecord S κ L first) :=
      Matrix.vecMulVec (retainedRecordedKet v (runLayered tail (phase W r ψ ∘ retainedLayoutBasis n)))
        (star (retainedRecordedKet v (runLayered tail (phase W r φ ∘ retainedLayoutBasis n))))
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (Matrix.vecMulVec ψ (star φ)) f z v =
      match f.1.1 with
      | none => if f.1.2 then ∑ r ∈ select (preparationQuestion 9 axes), recorded axes C r
        else ∑ r ∈ select (preparationQuestion 9 axes),
          if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
            Matrix.vecMulVec (phase axes r ψ) (star (phase axes r φ)) else 0
      | some i => ((1 / 2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
          (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W),
            recorded (forcedSourceAxes i W) (defectRecordedTail n axes i f.1.2 coins) r := by
  intro C phase recorded
  have hRead (T : Layered (regularTagWidth n)) (u w : QState (regularTagWidth n)) :
      measureRetainedLabel n axes (nativeWordChannel T (Matrix.vecMulVec u (star w))) v =
        Matrix.vecMulVec (retainedRecordedKet v (runLayered (T++C) u))
          (star (retainedRecordedKet v (runLayered (T++C) w))) := by
    rw [measureRetainedLabel_eq_recorded,← LinearMap.comp_apply,← nativeWordChannel_append,
      nativeWordChannel_dyad,retainedAnswerBlock_vecMulVec]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b
    · exact filteredPolarizedPair_dyads S κ L first next anchor axes decode _ pair z ψ φ v
    · simp only [nativeSourceFilteredPolarizedFamily,if_true,forgetFilteredPolarizedPair_dyads,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro r _
      rw [measureRetainedLabel_eq_recorded,nativeWordChannel_dyad,retainedAnswerBlock_vecMulVec]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,defectOuterMap,sourceAxisMean,forgetFilteredPolarizedPair_dyads,
      LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,
      hRead,recorded,phase,defectRecordedTail,C]
    let T (W : SourceAxisRequest) (r : SourceRecord S κ L first) (coins : Qubits i.val) :=
      recorded (forcedSourceAxes i W) (defectRecordedTail n axes i b coins) r
    let a := (Fintype.card SourceAxisRequest : ℝ)⁻¹
    let t := (1 / 2 : ℝ)^i.val
    change a • (∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W), t • ∑ coins : Qubits i.val, T W r coins) =
      t • (∑ coins : Qubits i.val, a • ∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W), T W r coins)
    simp only [← Finset.smul_sum]
    rw [smul_comm a t]
    apply congrArg (fun σ : Matrix (RetainedBasis n) (RetainedBasis n) ℂ => t • (a • σ))
    calc
      _ = ∑ W : SourceAxisRequest, ∑ coins : Qubits i.val, ∑ r ∈ select (forcedSourceQuestion i W), T W r coins :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm

end QSampVerif.HNTest.NativeLabel
