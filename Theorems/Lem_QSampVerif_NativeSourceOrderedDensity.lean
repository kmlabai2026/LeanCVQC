import Theorems.Lem_QSampVerif_NativeSourceHistoryDecode
import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

/-- The complete physical raw history has the exact public density
obtained from the actual local call at each original position. -/
theorem nativeSourceOrderedCalls_decodedDensity {m tape : ℕ} {Log : Type*}
    (N : ℕ) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (dst : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart (i.val+1)) = chart i.val)
    (read : ℕ → Qubits tape → Log) (write : ∀ i, Log → (T i).Report → Log)
    (hRead : ∀ i a r, read (i.val+1) (((T i).placed (chart (i.val+1)) (dst i)).next a r) = write i (read i.val a) r)
    (a : Qubits tape) (ψ : QState (live 0)) :
    let stages := List.ofFn fun i => (T i).placed (chart (i.val+1)) (dst i)
    let paths := NativeSourceRecordedStage.ketHistoryFold stages (Finsupp.single (a,Steane.onRegister (chart 0) ψ) 1)
    nativeRecordedKetDensity (live N) (nativeSourceTapeHistoryDecode (read N) (chart N) paths) =
      dependentChronologicalApply (fun k => Log →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
        (Finsupp.single (read 0 a) (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).publicDensityStep (write i)) := by
  intro stages paths
  have hDecode := nativeSourceTapeHistoryDecode_chronological N live width T chart dst hChart read write hRead a ψ
  let x : (Log × QState (live 0)) →₀ ℝ := Finsupp.single (read 0 a,ψ) 1
  let K (i : Fin N) := (T i).publicKetStep (write i)
  let D (i : Fin N) := (T i).publicDensityStep (write i)
  let F (k : ℕ) := nativeRecordedKetDensity (Log := Log) (live k)
  change nativeSourceTapeHistoryDecode (read N) (chart N) paths =
    dependentChronologicalApply (fun k => (Log × QState (live k)) →₀ ℝ) x N K at hDecode
  rw [hDecode,dependentChronologicalApply_map F x N K D fun i => (T i).publicDensityStep_ketDensity (write i)]
  change dependentChronologicalApply (fun k => Log →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
    (nativeRecordedKetDensity (live 0) x) N D = _
  simp only [x,nativeRecordedKetDensity,Finsupp.linearCombination_single,one_smul]
  rfl

end QSampVerif.HNTest.NativeLabel
