import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix

/-- The original terminal verifier uses the nine vote or retained
label bits from each recorded source attempt. -/
def nativeSourceLabels (history : List NativeSourcePublicRecord) : List (Qubits 9) :=
  history.map fun r => r.2.2

theorem nativeSourceLabels_append (history : List NativeSourcePublicRecord) (packet raw : Str) (v : Qubits 9) :
    nativeSourceLabels (history ++ [(packet,raw,v)]) = nativeSourceLabels history ++ [v] := by
  simp only [nativeSourceLabels,List.map_append,List.map_singleton]

theorem nativeSourceGroupedLog_labels (K : ℕ) (request : ℕ → RSPAttemptRequest) (history : List NativeSourcePublicRecord) :
    nativeSourceGroupedLog K request history =
      nativeSourceProtectedLog K (nativeSourceLabels history).length request
        (fun i => (nativeSourceLabels history).getD i (fun _ => false)) := by
  rw [nativeSourceGroupedLog_eq_protected]
  unfold nativeSourceLabels
  rw [List.length_map]
  congr 1
  funext i
  by_cases hi : i < history.length
  · rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi),
      List.getD_eq_default _ _ (by simpa only [List.length_map] using Nat.le_of_not_gt hi)]

/-- Group the actual public density by the label sectors reaching
the verifier. Different encrypted packets remain in the prover's
state and do not become inputs to the terminal circuit. -/
noncomputable def nativeSourceLabelDensity (n k : ℕ) : NativeSourcePublicState n k →ₗ[ℝ]
    (List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :=
  Finsupp.lsum ℝ fun history => Finsupp.lsingle (R := ℝ) (nativeSourceLabels history)

theorem nativeSourceLabelDensity_single (n k : ℕ) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLabelDensity n k (Finsupp.single history ρ) = Finsupp.single (nativeSourceLabels history) ρ := by
  rw [nativeSourceLabelDensity,Finsupp.lsum_single,Finsupp.lsingle_apply]

noncomputable def nativeSourceLabelObservable (n k : ℕ)
    (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ) :
    (List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun labels =>
    (nativeSourceHistoryObservable n k (fun _ => effect labels)).comp (Finsupp.lsingle (R := ℝ) [])

theorem nativeSourceLabelObservable_single (n k : ℕ)
    (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ)
    (labels : List (Qubits 9)) (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLabelObservable n k effect (Finsupp.single labels ρ) =
      (effect labels * referenceMarginal (nativeSourceLiveCore n k) ρ).trace.re := by
  rw [nativeSourceLabelObservable,Finsupp.lsum_single,LinearMap.comp_apply,Finsupp.lsingle_apply,
    nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

theorem nativeSourceLabelObservable_transport (n k : ℕ)
    (effect : List (Qubits 9) → Matrix (Qubits n) (Qubits n) ℂ) (ρ : NativeSourcePublicState n k) :
    nativeSourceHistoryObservable n k (effect ∘ nativeSourceLabels) ρ =
      nativeSourceLabelObservable n k effect (nativeSourceLabelDensity n k ρ) := by
  have eqMap : nativeSourceHistoryObservable n k (effect ∘ nativeSourceLabels) =
      (nativeSourceLabelObservable n k effect).comp (nativeSourceLabelDensity n k) := by
    apply Finsupp.lhom_ext
    intro history X
    simp only [LinearMap.comp_apply,nativeSourceLabelDensity,nativeSourceLabelObservable,Finsupp.lsum_single,
      Finsupp.lsingle_apply,nativeSourceHistoryObservable]
    rfl
  exact DFunLike.congr_fun eqMap ρ

end QSampVerif.HNTest.NativeLabel
