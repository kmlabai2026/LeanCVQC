import Theorems.Lem_QSampVerif_NativeSourceRecordedDyadCast

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Sum the two raw reports and the selected marked-side bit. A saved
protected label leaves only the blank reconstruction outcome. -/
theorem nativeSourceMarkedReportSum {n k l a b : ℕ} (e : k = l) (good reconstruct : Bool)
    (D : Qubits a → Qubits 9 → Qubits b → NativeSourcePublicState n k)
    (report : Qubits a → Qubits 9 → NativeSourcePublicState n k)
    (hReport : ∀ u v, (∑ z : Qubits b, D u v z) = report u v)
    (hSave : reconstruct = false → ∀ u v z, v ≠ (fun _ => false) → D u v z = 0) :
    let transport := cast (congrArg (NativeSourcePublicState n) e)
    (∑ u : Qubits a, ∑ vb : Bool × Qubits 9, ∑ z : Qubits b,
      if vb.1 = good then transport (D u vb.2 z) else 0) =
      transport (∑ u : Qubits a, if reconstruct then ∑ v : Qubits 9, report u v else report u (fun _ => false)) := by
  intro transport
  calc
    _ = ∑ u : Qubits a, ∑ v : Qubits 9, ∑ z : Qubits b, transport (D u v z) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single good]
      · simp only [if_true]
      · intro c _ hc
        simp only [if_neg hc,Finset.sum_const_zero]
      · simp
    _ = transport (∑ u : Qubits a, ∑ v : Qubits 9, ∑ z : Qubits b, D u v z) := by
      unfold transport
      simp_rw [nativeSourcePublicState_cast_sum e]
    _ = _ := by
      apply congrArg transport
      apply Finset.sum_congr rfl
      intro u _
      cases reconstruct
      · simp only [Bool.false_eq_true,if_false]
        rw [Finset.sum_eq_single (fun _ => false)]
        · exact hReport u _
        · intro v _ hv
          exact Finset.sum_eq_zero (fun z _ => hSave rfl u v z hv)
        · simp
      · exact Finset.sum_congr rfl (fun v _ => hReport u v)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
