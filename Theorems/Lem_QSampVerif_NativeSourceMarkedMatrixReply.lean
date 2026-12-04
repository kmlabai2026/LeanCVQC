import Theorems.Lem_QSampVerif_NativeSourceMarkedSavedLabel
import Theorems.Lem_QSampVerif_NativeSourceMarkedSlotDensity

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

attribute [local irreducible] nativeMarkedRoundBranch nativeMarkedSecondLinear resetMarkedReport MarkedKeepLayout.signedBranch

/-- The reserved response on the retained chart in computational-basis
matrix coordinates. -/
noncomputable def nativeMarkedReservedMatrix {n : ℕ} (next : RoundStep n) (anchor : Fin 9) (msg : Str)
    (raw : Qubits next.outW.length) : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  (nativeMarkedSecondLinear next anchor msg raw).toMatrix'

theorem nativeMarkedReservedMatrix_apply {n : ℕ} (next : RoundStep n) (anchor : Fin 9) (msg : Str)
    (raw : Qubits next.outW.length) (ψ : QState (regularTagWidth n)) :
    nativeMarkedReservedMatrix next anchor msg raw *ᵥ ψ = nativeMarkedSecondLinear next anchor msg raw ψ :=
  LinearMap.toMatrix'_mulVec (nativeMarkedSecondLinear next anchor msg raw) ψ

/-- The matrix in the native marked density gives the exact raw
reserved reply ket on every physically measured branch. -/
theorem nativeMarkedSecondMatrix_eq_roundBranch {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (msg : Str)
    (label : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) (before : QState (regularTagWidth n))
    (hBefore : before = resetMarkedReport (n := n) label
      (runLayered (t.word n) (MarkedKeepLayout.signedBranch next anchor decoded active good ψ))) :
    nativeMarkedReservedMatrix next anchor msg raw *ᵥ before =
      nativeMarkedRoundBranch next anchor decoded active good t msg label raw ψ := by
  let L := nativeMarkedSecondLinear next anchor msg raw
  refine (nativeMarkedReservedMatrix_apply next anchor msg raw before).trans ?_
  exact (congrArg (fun u : QState (regularTagWidth n) => L u) hBefore).trans
    (nativeMarkedRoundBranch_eq_second next anchor decoded active good t msg label raw ψ).symm

/-- A labelled original marked round that saves its previous label
has zero ket in every nonblank measured replacement report. -/
theorem nativeMarkedRoundBranch_savedLabel_zero {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (good : Bool) (t : MarkedContinuationSetting) (f : SourceDefectFamily)
    (ht : t.policy = .paired f) (hSaved : markedReconstructsLabel (.paired f) = false)
    (report : Qubits 9) (hReport : report ≠ fun _ => false) (msg : Str) (raw : Qubits next.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch next anchor decoded true good t msg report raw ψ = 0 := by
  have hb := nativeMarkedReset_savedLabel_zero next anchor decoded good t f ht hSaved report hReport ψ
  rw [nativeMarkedRoundBranch_eq_second,hb,map_zero]

end QSampVerif.HNTest.NativeLabel
