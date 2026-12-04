import Theorems.Lem_QSampVerif_NativeSourceMarkedPairChronology
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable
import Theorems.Lem_QSampVerif_PhysicalCrossTerms

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix MatrixOrder ComplexOrder

private noncomputable def observedPair {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (h : List NativeSourcePublicRecord) (u v : QState (nativeSourceWidth n k)) : ℂ :=
  (effect h * referenceMarginal (nativeSourceLiveCore n k) (Matrix.vecMulVec u (star v))).trace

private theorem observedPair_cross_le {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (h : List NativeSourcePublicRecord) (u v : QState (nativeSourceWidth n k)) :
    let E := observedPair (k := k) effect h
    0 ≤ (E u u).re ∧ 0 ≤ (E v v).re ∧
      |(E u v).re| ≤ Real.sqrt ((E u u).re) * Real.sqrt ((E v v).re) := by
  let e := nativeSourceLiveCore n k
  let chart := wireSubsetBasisEquiv e
  let Spect := {i : Fin (nativeSourceWidth n k) // i ∉ Set.range e} → Bool
  let F (w : QState (nativeSourceWidth n k)) : Matrix (Qubits n) Spect ℂ :=
    Matrix.of fun a s => w (chart.symm (a,s))
  have hRef (a b : QState (nativeSourceWidth n k)) :
      referenceMarginal e (Matrix.vecMulVec a (star b)) =
        F a * (1 : Matrix Spect Spect ℂ) * (F b)ᴴ := by
    rw [Matrix.mul_one]
    ext x y
    simp only [referenceMarginal,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Matrix.mul_apply,Matrix.conjTranspose_apply,F,chart]
    rfl
  simp only [observedPair]
  rw [hRef u u,hRef v v,hRef u v]
  have hOne : (1 : Matrix Spect Spect ℂ).PosSemidef := Matrix.PosSemidef.one
  exact ⟨physicalCrossTerm_self_nonneg (effect h) _ (hEffect h) hOne (F u),
    physicalCrossTerm_self_nonneg (effect h) _ (hEffect h) hOne (F v),
    (Complex.abs_re_le_norm _).trans (physicalCrossTerm_norm_le (effect h) _ (hEffect h) hOne (F u) (F v))⟩

/-- The original terminal test on one positive side of the paired
execution. The other side has no effect on this marginal mass. -/
noncomputable def nativeSourcePairedSideMass {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourcePairedHistory n k) (right : Bool) : ℝ :=
  x.sum fun p weight =>
    let u := if right then p.2.2 else p.2.1
    weight * (observedPair (k := k) effect p.1 u u).re

/-- The positive side mass is the ordinary native continuation on the
one retained state per branch after forgetting the other state. -/
theorem nativeSourcePairedSideMass_eq_observable {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourcePairedHistory n k) (right : Bool) :
    nativeSourcePairedSideMass effect x right =
      nativeSourceHistoryObservable n k effect
        (nativeSourceKetDensity n k (nativeSourcePairedSide n k right x)) := by
  let read := nativeSourceHistoryObservable n k effect
  let f (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) : ℝ :=
    let u := if right then p.2.2 else p.2.1
    (observedPair (k := k) effect p.1 u u).re
  have h : Finsupp.linearCombination ℝ f =
      (read.comp (nativeSourceKetDensity n k)).comp (nativeSourcePairedSide n k right) := by
    apply Finsupp.lhom_ext
    rintro ⟨history,u,v⟩ weight
    rw [LinearMap.comp_apply,nativeSourcePairedSide_single,LinearMap.comp_apply]
    simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    change weight * f (history,(u,v)) =
      weight * read (Finsupp.single history (Matrix.vecMulVec (if right then v else u) (star (if right then v else u))))
    unfold read
    rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
    rfl
  exact LinearMap.congr_fun h x

/-- The positive mass used for the stopped remainder evaluates the
original terminal effect on the selected physical source execution. -/
theorem nativeSourceMarkedPairWindows_positiveMass (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ φ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily)
    (right : Bool) (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let k := windows.before.length
    nativeSourcePairedSideMass effect
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ φ mode) right =
    nativeSourceHistoryObservable P.n k effect
      (nativeSourceKetDensity P.n k (nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose
        (if right then φ else ψ) mode right)) := by
  intro k
  rw [nativeSourcePairedSideMass_eq_observable,
    nativeSourceMarkedPairWindows_ensemble P S κ L windows anchor decode request choose ψ φ mode right]

/-- A common terminal test on the signed original history is bounded by
the geometric mean of the accepted positive masses of its two paths. -/
theorem nativeSourcePairedHistory_observable_le {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) :
    let L := nativeSourcePairedSideMass effect x false
    let R := nativeSourcePairedSideMass effect x true
    0 ≤ L ∧ 0 ≤ R ∧
      |nativeSourceHistoryObservable n k effect (nativeSourcePairedDensity n k x)| ≤ Real.sqrt (L*R) := by
  let pL (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) := x p * (observedPair (k := k) effect p.1 p.2.1 p.2.1).re
  let pR (p : List NativeSourcePublicRecord × (QState (nativeSourceWidth n k) ×
      QState (nativeSourceWidth n k))) := x p * (observedPair (k := k) effect p.1 p.2.2 p.2.2).re
  have hL (p) : 0 ≤ pL p := mul_nonneg (hx p) (observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).1
  have hR (p) : 0 ≤ pR p := mul_nonneg (hx p) (observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).2.1
  have hSumL : 0 ≤ ∑ p ∈ x.support, pL p := Finset.sum_nonneg (fun p _ => hL p)
  have hSumR : 0 ≤ ∑ p ∈ x.support, pR p := Finset.sum_nonneg (fun p _ => hR p)
  change 0 ≤ (∑ p ∈ x.support, pL p) ∧ 0 ≤ (∑ p ∈ x.support, pR p) ∧
    _ ≤ Real.sqrt ((∑ p ∈ x.support, pL p) * (∑ p ∈ x.support, pR p))
  refine ⟨hSumL,hSumR,?_⟩
  have hObservable :
      nativeSourceHistoryObservable n k effect (nativeSourcePairedDensity n k x) =
        ∑ p ∈ x.support, x p * (observedPair (k := k) effect p.1 p.2.1 p.2.2).re := by
    unfold nativeSourcePairedDensity
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
    rfl
  rw [hObservable,Real.sqrt_mul hSumL]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
    (Real.sum_sqrt_mul_sqrt_le x.support hL hR))
  rw [abs_mul,abs_of_nonneg (hx p)]
  have hCross := (observedPair_cross_le effect hEffect p.1 p.2.1 p.2.2).2.2
  refine (mul_le_mul_of_nonneg_left hCross (hx p)).trans_eq ?_
  dsimp only [pL,pR]
  rw [Real.sqrt_mul (hx p),Real.sqrt_mul (hx p)]
  calc
    _ = (Real.sqrt (x p) * Real.sqrt (x p)) *
        (Real.sqrt (observedPair (k := k) effect p.1 p.2.1 p.2.1).re *
          Real.sqrt (observedPair (k := k) effect p.1 p.2.2 p.2.2).re) := by rw [Real.mul_self_sqrt (hx p)]
    _ = _ := by ring

/-- Tracing out chart spectators leaves the total Born mass of the ket. -/
theorem referenceMarginal_trace_bornWeight {n m : ℕ} (e : Fin n ↪ Fin m) (u : QState m) :
    (referenceMarginal e (Matrix.vecMulVec u (star u))).trace.re = bornWeight u := by
  have hBorn {k : ℕ} (z : QState k) : (quad (1 : Matrix (Qubits k) (Qubits k) ℂ) z).re = bornWeight z := by
    simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  have h := congrArg Complex.re
    (referenceMarginal_quad_trace e (1 : Matrix (Qubits n) (Qubits n) ℂ) u)
  simp only [Matrix.one_mul,Complex.re_sum,hBorn] at h
  rw [← h]
  unfold bornWeight
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p => ‖u ((wireSubsetBasisEquiv e).symm p)‖^2)]
  exact (wireSubsetBasisEquiv e).symm.sum_comp (fun x => ‖u x‖^2)

/-- For the positive marked side, dropping the terminal test and using
only its source pass condition can only increase the physical mass. -/
theorem nativeSourcePairedSideMass_le_sourcePass {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (pass : List NativeSourcePublicRecord → Bool)
    (hContract : ∀ h, (1-effect h).PosSemidef)
    (hReject : ∀ h, pass h = false → effect h = 0)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) (right : Bool) :
    nativeSourcePairedSideMass effect x right ≤
      x.sum fun p weight => if pass p.1 then weight * bornWeight (if right then p.2.2 else p.2.1) else 0 := by
  unfold nativeSourcePairedSideMass Finsupp.sum
  apply Finset.sum_le_sum
  intro p _
  let u := if right then p.2.2 else p.2.1
  cases hp : pass p.1 with
  | false => simp [hp,observedPair,hReject p.1 hp]
  | true =>
    simp only [hp,if_true]
    apply mul_le_mul_of_nonneg_left _ (hx p)
    have h := (observedPair_cross_le (fun h => 1-effect h) hContract p.1 u u).1
    simp only [observedPair,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,
      referenceMarginal_trace_bornWeight] at h
    exact sub_nonneg.mp h

/-- The physical side mass is bounded by its density read by the bare
source pass test. This forgets all terminal checks after the source. -/
theorem nativeSourcePairedSideMass_le_passObservable {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (pass : List NativeSourcePublicRecord → Bool)
    (hContract : ∀ h, (1-effect h).PosSemidef)
    (hReject : ∀ h, pass h = false → effect h = 0)
    (x : NativeSourcePairedHistory n k) (hx : ∀ p, 0 ≤ x p) (right : Bool) :
    nativeSourcePairedSideMass effect x right ≤
      nativeSourceHistoryObservable n k (fun h => if pass h then 1 else 0)
        (nativeSourceKetDensity n k (nativeSourcePairedSide n k right x)) := by
  let E (h : List NativeSourcePublicRecord) : Matrix (Qubits n) (Qubits n) ℂ := if pass h then 1 else 0
  have hPass : nativeSourcePairedSideMass E x right =
      x.sum fun p w => if pass p.1 then w * bornWeight (if right then p.2.2 else p.2.1) else 0 := by
    unfold nativeSourcePairedSideMass Finsupp.sum
    apply Finset.sum_congr rfl
    intro p _
    cases hp : pass p.1 <;> simp [observedPair,E,hp,referenceMarginal_trace_bornWeight]
  exact (nativeSourcePairedSideMass_le_sourcePass effect pass hContract hReject x hx right).trans_eq
    (hPass.symm.trans (nativeSourcePairedSideMass_eq_observable E x right))

end QSampVerif.HNTest.NativeLabel
