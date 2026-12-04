import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches
import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- An actual marked low-order window has two physical sides at the same
raw choice. A pristine window uses its one original ideal response on
both sides. The input is allowed to be a signed cross density. -/
noncomputable def nativeSourceLowSignedBranchLinear {n : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}
    (left right : NativeSourceLowKeptBranch S κ L first) (family : Option SourceDefectFamily) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  match family with
  | none => nativeSourceCrossLinear left.ideal.original left.ideal.original
  | some _ => nativeSourceCrossLinear left.marked right.marked

/-- Resolve the actual paired low-order raw windows on one shared
orientation tape before observing any Bell or output effect. -/
theorem nativeSourceLowSignedChronology {S : QFHEScheme} {κ L n N : ℕ}
    (first : ∀ i : Fin N, RoundStep (nativeSourceWidth n i.val))
    (left right : ∀ i : Fin N, NativeSourceLowKeptBranch S κ L (first i))
    (family : Fin N → Option SourceDefectFamily) (input : Matrix (Qubits n) (Qubits n) ℂ) :
    let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
    let D := Finset.univ.filter (fun i => (family i).isSome)
    let J (i : Fin N) := (left i).ideal
    let I := fun i => NativeSourceMarkedSideKrausIndex S κ L (first i)
    dependentChronologicalApply V input N (fun i => nativeSourceLowSignedBranchLinear (left i) (right i) (family i)) =
      ∑ s : Fin N → Bool, nativeSourceFixedOrientationWeight D • dependentChronologicalApply V input N
        (nativeSourceSignedOrientationStep J D I (fun i => (left i).marked) (fun i => (right i).marked) (some s)) := by
  intro V D J I
  have hStep (i : Fin N) : nativeSourceLowSignedBranchLinear (left i) (right i) (family i) =
      nativeSourceSignedOrientationStep J D I (fun i => (left i).marked) (fun i => (right i).marked) none i := by
    cases h : family i <;> simp only [nativeSourceLowSignedBranchLinear,nativeSourceSignedOrientationStep,
      J,D,h,Finset.mem_filter,Finset.mem_univ,true_and,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,if_false,if_true]
  rw [funext hStep]
  exact nativeSourceSignedOrientation_chronological J D I (fun i => (left i).marked) (fun i => (right i).marked) input

end QSampVerif.HNTest.NativeLabel
