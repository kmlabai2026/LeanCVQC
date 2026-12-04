import Theorems.Lem_QSampVerif_NativeSourceMajorityInput
import Theorems.Lem_QSampVerif_NativeSourceOrientationHistory

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceOrientationHistory

open QAlgorithms
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

variable {H : QFHEScheme} {κ L n r : ℕ} [NeZero r] {S : Finset (RSPTagVertex r)}
variable {I : Fin (r*r) → Type*} [∀ i, Fintype (I i)]

private abbrev TagLabelArray (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fin (NativeSourceCheckedCount r S) → RSPTagPairLabel

private abbrev SourceTape (r k : ℕ) := NativeSourceUnreadBank (r*r) k → Qubits 9

private noncomputable def tagInput (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (a : TagLabelArray r S) :
    Matrix (RSPTagVertex r × Fin 8 → Bool) (RSPTagVertex r × Fin 8 → Bool) ℂ :=
  orientationProduct fun p => orientedSourceTagState (x.orientation S p.1) (x.labels S a p.1 p.2.succ)

/-- The fixed history as one physical test on its supplied computation
register. This leaves the measured tag banks and every other input
and operator of the fixed native history intact. -/
noncomputable def computationTest (x : NativeSourceOrientationHistory H κ L n r I)
    (S : Finset (RSPTagVertex r)) (a : TagLabelArray r S) :
    Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ →ₗ[ℝ] ℝ :=
  let A (i : ℕ) := Qubits (nativeSourceWidth n i)
  let e := (Equiv.refl (A 0)).prodCongr (nativeSourceGraphTagBasis r)
  let load : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ →ₗ[ℝ]
      Matrix (A 0 × ((RSPTagVertex r × Fin 8 → Bool) × (RSPTagVertex r → Bool)))
        (A 0 × ((RSPTagVertex r × Fin 8 → Bool) × (RSPTagVertex r → Bool))) ℂ := {
    toFun U := x.input ⊗ₖ (x.tagInput S a ⊗ₖ U)
    map_add' U V := by simp only [Matrix.kronecker_add]
    map_smul' c U := by simp only [Matrix.kronecker_smul,RingHom.id_apply] }
  (nativeSourceTagTapeTest (A := A) (Q := SourceTape r) (r*r) (fun _ => Qubits 9) _
    (nativeSourceTagTapeSplit (Qubits 9)) (x.response S) e x.finish).comp load

private theorem sourceKronecker_sub {α β : Type*} (U : Matrix α α ℂ) (X Y : Matrix β β ℂ) :
    U ⊗ₖ (X - Y) = U ⊗ₖ X - U ⊗ₖ Y :=
  map_sub (Matrix.kroneckerBilinear (R := ℝ) U) X Y

theorem computationTest_monotone (x : NativeSourceOrientationHistory H κ L n r I) (a : TagLabelArray r S) :
    Monotone (x.computationTest S a) := by
  let A (i : ℕ) := Qubits (nativeSourceWidth n i)
  let e := (Equiv.refl (A 0)).prodCongr (nativeSourceGraphTagBasis r)
  have hPSD : (x.tagInput S a).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (tagSiteProduct_nonneg _ fun _ => orientedSourceTagState_nonneg _ _)
  intro y z hyz
  apply nativeSourceTagTapeTest_monotone (A := A) (Q := SourceTape r) (r*r) (fun _ => Qubits 9) _
    (nativeSourceTagTapeSplit (Qubits 9)) (x.response S) e x.finish x.finish_monotone
  change x.input ⊗ₖ (x.tagInput S a ⊗ₖ y) ≤ x.input ⊗ₖ (x.tagInput S a ⊗ₖ z)
  apply Matrix.le_iff.mpr
  rw [← sourceKronecker_sub,← sourceKronecker_sub]
  exact (Matrix.nonneg_iff_posSemidef.mp x.input_nonneg).kronecker (hPSD.kronecker (Matrix.le_iff.mp hyz))

theorem physicalMass_computationTest (x : NativeSourceOrientationHistory H κ L n r I) (a : TagLabelArray r S) :
    let comp := orientationProduct fun v => orientedSourceTagState (x.orientation S v) (x.labels S a v 0)
    x.physicalMass S a = x.computationTest S a comp := by
  intro comp
  let graph := nativeSourceGraphTagBasis r
  let e := (Equiv.refl (Qubits n)).prodCongr graph
  let M := nativeSourceUnreadBankInput (x.physicalBank S a) 0
  have hChart : M.submatrix graph.symm graph.symm = x.tagInput S a ⊗ₖ comp :=
    nativeSourceGraphTagBasis_product r (x.physicalBank S a)
      (fun v j => orientedSourceTagState (x.orientation S v) (x.labels S a v j))
      (x.physicalBank_apply a)
  have hLoad : (x.input ⊗ₖ (x.tagInput S a ⊗ₖ comp)).submatrix e e = x.input ⊗ₖ M := by
    ext ⟨u,p⟩ ⟨v,q⟩
    have h := congrFun (congrFun hChart (graph p)) (graph q)
    change M (graph.symm (graph p)) (graph.symm (graph q)) = (x.tagInput S a ⊗ₖ comp) (graph p) (graph q) at h
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    exact congrArg (fun z => x.input u v * z) h.symm
  unfold computationTest
  simp only [LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,nativeSourceTagTapeTest_apply]
  rw [hLoad]
  rfl

def orientationPauliSignReal (p : Fin 4) : ℝ := if p = 2 then -1 else 1

private theorem orientationPauliSignReal_coe (p : Fin 4) :
    ((orientationPauliSignReal p : ℝ) : ℂ) = orientationPauliSign p := by
  by_cases h : p = 2 <;> simp [orientationPauliSignReal,orientationPauliSign,h]


/-- The same majority Pauli expansion applies to any linear observer
on the computation register, including a shared signed response. -/
theorem nativeSourceMajorityComputation_eval (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Axis × Bool)
    (observe : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ →ₗ[ℝ] ℝ)
    (t : ℕ) (ht : tagMinority S s ≤ t) :
    let U := nativeSourceMinoritySites r S s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r S s).trans_le ht
    let A := nativeSourceMajorityComputation r S s label
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    observe (orientationProduct fun v => orientedSourceTagState (s v) (label v)) =
      (2 : ℝ)^t * (((4 : ℝ)^t)⁻¹ * ∑ tape : Fin t → Fin 4,
        ((2 : ℝ)^U.card / (2 : ℝ)^t) * (∏ i : U, orientationPauliSignReal (qOf tape i)) *
          observe (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
  intro U hU A qOf Q
  have hA := minorityOrientation_tape_conjugation t U hU A
  have hLocal (v : RSPTagVertex r) :
      orientedSourceTagState (s v) (label v) = if v ∈ U then (A v)ᵀ else A v :=
    nativeSourceMajorityComputation_transpose r S s label v
  rw [funext hLocal]
  have hScale (a : ℝ) (M : Matrix (RSPTagVertex r → Bool) (RSPTagVertex r → Bool) ℂ) :
      (a : ℂ) • M = a • M := rfl
  have hReal :
      orientationProduct (fun v => if v ∈ U then (A v)ᵀ else A v) =
        (2 : ℝ)^t • (((4 : ℝ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
          ((2 : ℝ)^U.card / (2 : ℝ)^t) • (∏ i : U, orientationPauliSignReal (qOf tape i)) •
            (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
    rw [hA]
    simp only [← hScale,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_prod,orientationPauliSignReal_coe]
    rfl
  rw [hReal]
  simp only [map_sum,map_smul,smul_eq_mul,mul_assoc]

/-- At a low-minority native history the actual physical mass is the
signed common-tape Pauli expansion of the same majority computation
input through the same original history test. -/
theorem physicalMass_majority (x : NativeSourceOrientationHistory H κ L n r I) (a : TagLabelArray r S)
    (t : ℕ) (ht : tagMinority S (x.orientation S) ≤ t) :
    let U := nativeSourceMinoritySites r S (x.orientation S)
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r S (x.orientation S)).trans_le ht
    let A := nativeSourceMajorityComputation r S (x.orientation S) (fun v => x.labels S a v 0)
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    x.physicalMass S a =
      (2 : ℝ)^t * (((4 : ℝ)^t)⁻¹ * ∑ tape : Fin t → Fin 4,
        ((2 : ℝ)^U.card / (2 : ℝ)^t) * (∏ i : U, orientationPauliSignReal (qOf tape i)) *
          x.computationTest S a (Q tape * orientationProduct A * (Q tape)ᴴ)) := by
  intro U hU A qOf Q
  rw [physicalMass_computationTest]
  exact nativeSourceMajorityComputation_eval (x.orientation S) (fun v => x.labels S a v 0) (x.computationTest S a) t ht

end QSampVerif.HNTest.NativeLabel.NativeSourceOrientationHistory
