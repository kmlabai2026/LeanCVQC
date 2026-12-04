import Theorems.Lem_QSampVerif_NativeSourceGroupedBellMinority

set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 3400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

/-- Split the original signed payoff into high- and low-minority
orientations at the physical Bell cut, placing the entire native
accepted suffix after the signed input in both terms. -/
theorem NativeSourceOrientationHistory.groupedMinorityMass_partition
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (T : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let X (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L n r I := {x with copied := s}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let G := Finset.univ.filter (fun s => (tagMinority marks ((X s).orientation marks) : ℝ) < t)
    ∀ (E C : A → Matrix (Qubits n) (Qubits n) ℂ),
    (∀ a, C a = ∑ s : Fin (r*r) → Bool, W • (X s).signedCoreDensity marks a right T) →
    (∑ a : A, (E a * C a).trace.re) = x.groupedMinorityMass marks t right T E +
      ∑ s ∈ G, W * ∑ a : A, (E a * (X s).signedCoreDensity marks a right T).trace.re := by
  intro A X W G E C hC
  let payoff (s : Fin (r*r) → Bool) (a : A) := (E a * (X s).signedCoreDensity marks a right T).trace.re
  have hTrace (a : A) : (E a * C a).trace.re = ∑ s : Fin (r*r) → Bool, W * payoff s a := by
    rw [hC,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_smul,Matrix.trace_smul]
    change (W • (E a * (X s).signedCoreDensity marks a right T).trace).re = _
    rw [Complex.real_smul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,payoff]
  simp only [hTrace]
  rw [Finset.sum_comm]
  have hOuter : (∑ s : Fin (r*r) → Bool, ∑ a : A, W * payoff s a) =
      ∑ s : Fin (r*r) → Bool, W * ∑ a : A, payoff s a := by
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  rw [hOuter]
  let pred (s : Fin (r*r) → Bool) := t ≤ (tagMinority marks ((X s).orientation marks) : ℝ)
  let amount (s : Fin (r*r) → Bool) := W * ∑ a : A, payoff s a
  have hPar := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (r*r) → Bool))) pred amount
  have hComp : Finset.univ.filter (fun s => ¬ pred s) = G := by
    ext s
    simp only [G,pred,Finset.mem_filter,Finset.mem_univ,true_and,not_le]
  rw [hComp] at hPar
  exact hPar.symm

end QSampVerif.HNTest.NativeLabel
