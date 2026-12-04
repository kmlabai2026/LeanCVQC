import Theorems.Lem_QSampVerif_NativeSourcePhasePaths
import Theorems.Lem_QSampVerif_NativeSourceTapePhaseBlock
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherAverage

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet retainedRecordedKet nativeMarkedSecondLinear

/-- Ungroup a physical preparation by its literal key, encryption and
raw reply record. A ciphertext collision keeps all its actual branches. -/
theorem nativeSourceQuestionSupport_sum_records {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference question : Question 9)
    (hQuestion : question = reference ∨ ∃ axes, question = preparationQuestion 9 axes)
    (F : NativeSourcePublicRecord → SourceRecord S κ L first → V) :
    (∑ r ∈ nativeSourceQuestionSupport S κ L first reference,
      ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) question, F r s) =
      ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
        let p := nativeSourceOriginalPacket S κ L first question s
        F (p.1,p.2,v) s := by
  let A := SourceRecord S κ L first × Qubits 9
  let key (z : A) : NativeSourcePublicRecord :=
    let p := nativeSourceOriginalPacket S κ L first question z.1
    (p.1,p.2,z.2)
  change _ = ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9, F (key (s,v)) s
  rw [← Fintype.sum_prod_type (fun z : A => F (key z) z.1)]
  have hKey (z : A) (_ : z ∈ Finset.univ) : key z ∈ nativeSourceQuestionSupport S κ L first reference := by
    rcases hQuestion with h | ⟨axes,h⟩
    · refine Finset.mem_image.mpr ⟨((none,z.1),z.2),Finset.mem_univ _,?_⟩
      simp only [key,h,Option.elim_none]
    · refine Finset.mem_image.mpr ⟨((some axes,z.1),z.2),Finset.mem_univ _,?_⟩
      simp only [key,h,Option.elim_some]
  rw [← Finset.sum_fiberwise_of_maps_to hKey (fun z => F (key z) z.1)]
  apply Finset.sum_congr rfl
  intro r _
  let p := (r.1,r.2.1)
  let v := r.2.2
  let packet := nativeSourceOriginalPacket S κ L first question
  have hFiber (z : A) : key z = r ↔ packet z.1 = p ∧ z.2 = v := by
    simp only [key,packet,p,v,Prod.ext_iff]
    tauto
  simp only [nativeSourcePublicSelection,Finset.sum_filter]
  symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ u : Qubits 9, if key (s,u) = r then F (key (s,u)) s else 0) =
    (if packet s = p then F r s else 0)
  by_cases h : packet s = p
  · simp only [hFiber,h,true_and,if_true]
    rw [Finset.sum_eq_single v]
    · have hk : key (s,v) = r := (hFiber (s,v)).mpr ⟨h,rfl⟩
      simp only [if_true,hk]
    · intro u _ hu
      simp only [if_neg hu]
    · simp
  · simp only [hFiber,h,false_and,if_false,Finset.sum_const_zero]

/-- In the saved-label polarized phase, the physical diagnosis labels
choose exactly one record for each original encrypted reply. -/
theorem nativeSourceSavedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (pair : Fin 3) (z : Fin 4) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    let q := preparationQuestion 9 c.axes
    nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ s : SourceRecord S κ L first,
        let p := nativeSourceOriginalPacket S κ L first q s
        let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
        let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
        Finsupp.single (history ++ [(p.1,p.2,v)],φ) 1 := by
  intro w c q
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) : NativeSourceKetHistory n (k+1) :=
    let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
    if r.2.2 = v then Finsupp.single (history ++ [r],φ) 1 else 0
  change (∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
    ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) q, F r s) = _
  rw [nativeSourceQuestionSupport_sum_records S κ L first c.reference q (.inr ⟨c.axes,rfl⟩) F]
  apply Finset.sum_congr rfl
  intro s _
  let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
  rw [Finset.sum_eq_single v]
  · simp only [F,v,if_true]
  · intro r _ hr
    have h : r ≠ preparationBits (oldSourceLabel S κ L first c.axes c.decode s) := hr
    simp only [F,if_neg h]
  · simp

/-- In the reconstructed-label phase, the label readout accompanies
the same exact original encrypted first reply. -/
theorem nativeSourceReconstructedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (pair : Fin 3) (z : Fin 4) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    let q := preparationQuestion 9 c.axes
    let tail := reconstructionCircuit (retainedLabelLayout w) c.axes
    nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
        let p := nativeSourceOriginalPacket S κ L first q s
        let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
        let χ := retainedRecordedKet v (runLayered tail φ) ∘ retainedLayoutBasis w
        Finsupp.single (history ++ [(p.1,p.2,v)],χ) 1 := by
  intro w c q tail
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) : NativeSourceKetHistory n (k+1) :=
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
    let χ := retainedRecordedKet r.2.2 (runLayered tail φ) ∘ retainedLayoutBasis w
    Finsupp.single (history ++ [r],χ) 1
  change (∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
    ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) q, F r s) = _
  exact nativeSourceQuestionSupport_sum_records S κ L first c.reference q (.inr ⟨c.axes,rfl⟩) F

private theorem nativeSourceSumAdvice_comm {R A V : Type*} [Fintype A] [AddCommMonoid V] [Module ℝ V]
    (records : Finset R) (weight : ℝ) (F : R → A → V) :
    (∑ r ∈ records, weight • ∑ a, F r a) = weight • ∑ a, ∑ r ∈ records, F r a := by
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

/-- The forced-axis phase chooses its axes and prefix twirl outside
the actual encrypted raw response. Each remains an independent finite
average when the public ciphertext and label fibers are ungrouped. -/
theorem nativeSourceForcedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z (Finsupp.single (history,ψ) 1) =
      ((1/2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
        (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest,
          ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
            let p := nativeSourceOriginalPacket S κ L first (forcedSourceQuestion i W) s
            let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor (forcedSourceAxes i W) c.decode pair z s ψ ∘
              retainedLayoutBasis w
            let χ := retainedRecordedKet v (runLayered (defectRecordedTail w c.axes i side coins) φ) ∘ retainedLayoutBasis w
            Finsupp.single (history ++ [(p.1,p.2,v)],χ) 1 := by
  intro w c
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (coins : Qubits i.val) (W : SourceAxisRequest) (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) :
      NativeSourceKetHistory n (k+1) :=
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor (forcedSourceAxes i W) c.decode pair z s ψ ∘
      retainedLayoutBasis w
    let χ := retainedRecordedKet r.2.2 (runLayered (defectRecordedTail w c.axes i side coins) φ) ∘ retainedLayoutBasis w
    Finsupp.single (history ++ [r],χ) 1
  let support := nativeSourceQuestionSupport S κ L first c.reference
  let select (W : SourceAxisRequest) (r : NativeSourcePublicRecord) :=
    nativeSourcePublicSelection S κ L first (r.1,r.2.1) (forcedSourceQuestion i W)
  change (∑ r ∈ support, ((1/2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
    (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest, ∑ s ∈ select W r, F coins W r s) = _
  rw [nativeSourceSumAdvice_comm]
  apply congrArg (fun x : NativeSourceKetHistory n (k+1) => ((1/2 : ℝ)^i.val) • x)
  apply Finset.sum_congr rfl
  intro coins _
  rw [nativeSourceSumAdvice_comm]
  apply congrArg (fun x : NativeSourceKetHistory n (k+1) => (Fintype.card SourceAxisRequest : ℝ)⁻¹ • x)
  apply Finset.sum_congr rfl
  intro W _
  exact nativeSourceQuestionSupport_sum_records S κ L first c.reference (forcedSourceQuestion i W)
    (.inr ⟨forcedSourceAxes i W,rfl⟩) (F coins W)

/-- The physical phase executes with fixed ciphertext coins. Its
normalized native ket contributes the same density once that choice's
original probability has been taken outside the whole guarded run. -/
theorem nativeSourcePhaseCipherDyad {d : Type*} (S : QFHEScheme) (κ L : ℕ) (φ : d → ℂ) :
    let w := nativeSourceCipherWeight S κ L
    let c : ℂ := Real.sqrt w
    let physical := c⁻¹ • φ
    Matrix.vecMulVec φ (star φ) = w • Matrix.vecMulVec physical (star physical) := by
  intro w c physical
  have hNonzero : c ≠ 0 := nativeSourceCipherWeight_nonzero S κ L
  have hNonneg : 0 ≤ w := by unfold w nativeSourceCipherWeight; positivity
  have h : c • physical = φ := by
    rw [show c • physical = c • c⁻¹ • φ from rfl,smul_smul,mul_inv_cancel₀ hNonzero,one_smul]
  have hWeight := nativeSourceWeightedDyad w hNonneg physical
  change Matrix.vecMulVec (c • physical) (star (c • physical)) = _ at hWeight
  rw [h] at hWeight
  exact hWeight

end QSampVerif.HNTest.NativeLabel
