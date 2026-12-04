import Theorems.Lem_QSampVerif_NativeSourceLabelObservable
import Theorems.Lem_QSampVerif_NativeSourcePhysicalWindowPaths

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical
attribute [local irreducible] nativeMarkedSecondLinear

/-- Combine classical label grouping with the exact ket density in a
single linear step. A coincident label adds the original dyads. -/
noncomputable def nativeSourceLabelKetDensity (n k : ℕ) : NativeSourceKetHistory n k →ₗ[ℝ]
    (List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single (nativeSourceLabels p.1) (Matrix.vecMulVec p.2 (star p.2))

theorem nativeSourceLabelKetDensity_eq (n k : ℕ) (x : NativeSourceKetHistory n k) :
    nativeSourceLabelKetDensity n k x = nativeSourceLabelDensity n k (nativeSourceKetDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceLabelKetDensity,nativeSourceKetDensity,Finsupp.linearCombination_single,
      map_smul,nativeSourceLabelDensity_single]

private theorem nativeSourceLabelAfterSecond_map {n : ℕ} (k : ℕ) {s : ℕ}
    (second : Qubits s → QState (nativeSourceWidth n (k+1)) → QState (nativeSourceWidth n (k+1)))
    (history : List NativeSourcePublicRecord) (packet raw : Str) (label : Qubits 9)
    (φ : QState (nativeSourceWidth n (k+1))) :
    let step : NativeSourceKetHistory n (k+1) →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
      Finsupp.linearCombination ℝ fun p => ∑ b : Qubits s,
        Finsupp.single (recordRetainedSecond p.1 (List.ofFn b),second b p.2) 1
    nativeSourceLabelKetDensity n (k+1) (step (Finsupp.single (history++[(packet,raw,label)],φ) 1)) =
      ∑ b : Qubits s,
        let ψ := second b φ
        Finsupp.single (nativeSourceLabels history ++ [label]) (Matrix.vecMulVec ψ (star ψ)) := by
  intro step
  simp only [step,Finsupp.linearCombination_single,one_smul,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [nativeSourceLabelKetDensity,Finsupp.linearCombination_single,one_smul,
    recordRetainedSecond_append,nativeSourceLabels_append]

/-- The reserved second response extends the same raw history and
keeps its previously recorded verifier label. -/
theorem nativeSourceLabelAfterSecond_single {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (history : List NativeSourcePublicRecord) (packet raw : Str) (label : Qubits 9)
    (φ : QState (nativeSourceWidth n (k+1))) :
    nativeSourceLabelKetDensity n (k+1)
      (nativeSourceSecondKetStep k B anchor (Finsupp.single (history++[(packet,raw,label)],φ) 1)) =
      ∑ b : Qubits B.outW.length,
        let ψ := nativeMarkedSecondLinear B anchor [] b φ
        Finsupp.single (nativeSourceLabels history ++ [label]) (Matrix.vecMulVec ψ (star ψ)) :=
  nativeSourceLabelAfterSecond_map k (fun b ψ => nativeMarkedSecondLinear B anchor [] b ψ) history packet raw label φ

end QSampVerif.HNTest.NativeLabel
