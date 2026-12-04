import Theorems.Lem_QSampVerif_NativeSourceSignedTagTape
import Theorems.Lem_QSampVerif_NativeSourceSignedMinorityBound
import Theorems.Lem_QSampVerif_NativeSourceMajorityHistory

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement
open scoped Matrix Kronecker Classical

private theorem sourceCrossSum_left {A B I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (left right : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear (Sum.elim left (fun _ : J => 0)) (Sum.elim right (fun _ : J => 0)) ρ =
      nativeSourceCrossLinear left right ρ := by
  simp only [nativeSourceCrossLinear_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Matrix.zero_mul,Finset.sum_const_zero,add_zero]

private theorem sourceCrossSum_right {A B I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (left right : J → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    nativeSourceCrossLinear (Sum.elim (fun _ : I => 0) left) (Sum.elim (fun _ : I => 0) right) ρ =
      nativeSourceCrossLinear left right ρ := by
  simp only [nativeSourceCrossLinear_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Matrix.zero_mul,Finset.sum_const_zero,zero_add]

/-- Both sides of the signed term start with one shared fresh bank on
the common copied orientation tape. The marked operators and their raw
refinements remain exactly the native physical responses. -/
theorem nativeSourceSignedOrientation_preloaded {S : QFHEScheme} {κ L n K : ℕ}
    (J : ∀ i : Fin K, NativeSourceFixedIdealCall S κ L (nativeSourceWidth n i.val))
    (D : Finset (Fin K)) (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (s : Fin K → Bool) (τ : Matrix (Qubits 9) (Qubits 9) ℂ) (hTrace : τ.trace = 1)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let A (i : ℕ) := Qubits (nativeSourceWidth n i)
    let B (i : ℕ) := NativeSourceUnreadBank K i → Qubits 9
    let F := nativeSourceSignedOrientationStep J D I left right (some s)
    let bank (i : Fin K) := if i ∈ D then τ else (J i).bank (s i)
    dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ K F ⊗ₖ nativeSourceUnreadBankInput bank K =
      dependentChronologicalApply (fun i => Matrix (A i × B i) (A i × B i) ℂ)
        (ρ ⊗ₖ nativeSourceUnreadBankInput bank 0) K
        (fun i => nativeSourceSignedTagTapeStage (nativeSourceTagTapeSplit _ i)
          (nativeSourceFixedTagHistoryKraus J D I left s i) (nativeSourceFixedTagHistoryKraus J D I right s i)) := by
  intro A B F bank
  refine (nativeSourceSignedTagTape_chronological (A := A) K (fun i => Qubits 9 ⊕ (I i × Qubits 9))
    (nativeSourceFixedTagHistoryKraus J D I left s) (nativeSourceFixedTagHistoryKraus J D I right s) bank ρ F ?_).symm
  intro i x
  by_cases hi : i ∈ D
  · simp only [F,bank,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_pos hi,
      sourceCrossSum_right,nativeSourceCrossIgnoreBank_apply,hTrace,one_smul]
  · simp only [F,bank,nativeSourceSignedOrientationStep,nativeSourceFixedTagHistoryKraus,if_neg hi,sourceCrossSum_left]
    rfl

namespace NativeSourceOrientationHistory

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

private abbrev Labels (r : ℕ) [NeZero r] (marks : Finset (RSPTagVertex r)) :=
  Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel

private abbrev SignedOperators (n r : ℕ) (I : Fin (r*r) → Type) :=
  ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ

private noncomputable def sourceSignedCompose {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (K : ℕ) (F : ∀ i : Fin K, V i.val →ₗ[ℝ] V (i.val+1)) : V 0 →ₗ[ℝ] V K :=
  dependentChronologicalApply (fun i => V 0 →ₗ[ℝ] V i) LinearMap.id K
    (fun i => {
      toFun := (F i).comp
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp })

private theorem sourceSignedCompose_apply {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (K : ℕ) (F : ∀ i : Fin K, V i.val →ₗ[ℝ] V (i.val+1)) (x : V 0) :
    sourceSignedCompose K F x = dependentChronologicalApply V x K F := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [sourceSignedCompose,dependentChronologicalApply_succ,dependentChronologicalApply_succ]
    change F (Fin.last k) (sourceSignedCompose k (fun i => F i.castSucc) x) = _
    rw [ih]

private noncomputable def signedTagInput (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Labels r marks) :
    Matrix (RSPTagVertex r × Fin 8 → Bool) (RSPTagVertex r × Fin 8 → Bool) ℂ :=
  orientationProduct fun p => orientedSourceTagState (x.orientation marks p.1) (x.labels marks a p.1 p.2.succ)

/-- The signed physical response is a linear observer on the original
computation register. It keeps the same physical tag input, raw
refinements, both marked sides, and all other native registers. -/
noncomputable def signedComputationTest (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Labels r marks) (right : SignedOperators n r I) :
    Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ →ₗ[ℝ] ℝ :=
  let A (i : ℕ) := Qubits (nativeSourceWidth n i)
  let B (i : ℕ) := NativeSourceUnreadBank (r*r) i → Qubits 9
  let basis := (Equiv.refl (A 0)).prodCongr (nativeSourceGraphTagBasis r)
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let stages (i : Fin (r*r)) :=
    nativeSourceSignedTagTapeStage (nativeSourceTagTapeSplit (Qubits 9) i)
      (nativeSourceFixedTagHistoryKraus x.calls D I x.defect x.copied i)
      (nativeSourceFixedTagHistoryKraus x.calls D I right x.copied i)
  let load : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ →ₗ[ℝ]
      Matrix (A 0 × ((RSPTagVertex r × Fin 8 → Bool) × (RSPTagVertex r → Bool)))
        (A 0 × ((RSPTagVertex r × Fin 8 → Bool) × (RSPTagVertex r → Bool))) ℂ := {
    toFun U := x.input ⊗ₖ (x.signedTagInput marks a ⊗ₖ U)
    map_add' U V := by simp only [Matrix.kronecker_add]
    map_smul' c U := by simp only [Matrix.kronecker_smul,RingHom.id_apply] }
  let reindex := (Matrix.reindexLinearEquiv ℝ ℂ basis.symm basis.symm).toLinearMap
  x.finish.comp ((sourceSignedCompose (V := fun i => Matrix (A i × B i) (A i × B i) ℂ) (r*r) stages).comp (reindex.comp load))

theorem signedPhysicalMass_computationTest (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Labels r marks) (right : SignedOperators n r I) :
    let comp := orientationProduct fun v => orientedSourceTagState (x.orientation marks v) (x.labels marks a v 0)
    x.signedPhysicalMass marks a right = x.signedComputationTest marks a right comp := by
  intro comp
  let graph := nativeSourceGraphTagBasis r
  let basis := (Equiv.refl (Qubits n)).prodCongr graph
  let bank := nativeSourceUnreadBankInput (x.physicalBank marks a) 0
  have hChart : bank.submatrix graph.symm graph.symm = x.signedTagInput marks a ⊗ₖ comp :=
    nativeSourceGraphTagBasis_product r (x.physicalBank marks a)
      (fun v j => orientedSourceTagState (x.orientation marks v) (x.labels marks a v j)) (x.physicalBank_apply a)
  have hLoad : (x.input ⊗ₖ (x.signedTagInput marks a ⊗ₖ comp)).submatrix basis basis = x.input ⊗ₖ bank := by
    ext ⟨u,p⟩ ⟨v,q⟩
    have h := congrFun (congrFun hChart (graph p)) (graph q)
    change bank (graph.symm (graph p)) (graph.symm (graph q)) =
      (x.signedTagInput marks a ⊗ₖ comp) (graph p) (graph q) at h
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    exact congrArg (fun z => x.input u v * z) h.symm
  let τ : Matrix (Qubits 9) (Qubits 9) ℂ := sourceBankState (fun _ => Z) (fun _ => false)
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  have h := nativeSourceSignedOrientation_preloaded J D I x.defect right x.copied τ (sourceBankState_trace _ _) x.input
  have hs := congrArg x.finish h
  rw [nativeSourceFixedTagHistoryKraus_withLabels,nativeSourceFixedTagHistoryKraus_withLabels] at hs
  unfold signedComputationTest
  simp only [LinearMap.comp_apply,sourceSignedCompose_apply,LinearMap.coe_mk,AddHom.coe_mk,
    LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,Matrix.reindex_apply,Equiv.symm_symm]
  rw [hLoad]
  exact hs

/-- The original signed low-minority mass uses the very same
row-major majority input and padded Pauli tape as both positive
sides, through its own exact signed computation test. -/
theorem signedPhysicalMass_majority (x : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Labels r marks) (right : SignedOperators n r I)
    (t : ℕ) (ht : tagMinority marks (x.orientation marks) ≤ t) :
    let U := nativeSourceMinoritySites r marks (x.orientation marks)
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks (x.orientation marks)).trans_le ht
    let A := nativeSourceMajorityComputation r marks (x.orientation marks) (fun v => x.labels marks a v 0)
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    x.signedPhysicalMass marks a right =
      (2 : ℝ)^t * (((4 : ℝ)^t)⁻¹ * ∑ tape : Fin t → Fin 4,
        ((2 : ℝ)^U.card / (2 : ℝ)^t) * (∏ i : U, orientationPauliSignReal (qOf tape i)) *
          x.signedComputationTest marks a right (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
  intro U hU A qOf Q
  rw [signedPhysicalMass_computationTest]
  exact nativeSourceMajorityComputation_eval (x.orientation marks) (fun v => x.labels marks a v 0)
    (x.signedComputationTest marks a right) t ht

end NativeSourceOrientationHistory
end QSampVerif.HNTest.NativeLabel
