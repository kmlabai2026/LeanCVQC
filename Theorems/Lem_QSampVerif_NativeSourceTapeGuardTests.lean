import Theorems.Lem_QSampVerif_NativeSourceTapeGuardedComparison
import Theorems.Lem_QSampVerif_NativeSourceTapePhaseBlock

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Actual physical coordinates of the two successful phase flags. -/
def nativeSourcePhaseTests {m : ℕ} (flags : Fin 2 ↪ Fin m) : List (Fin m × Bool) :=
  (List.finRange 2).map fun j => (flags j,nativeSourceAcceptedPhaseBits j)

theorem nativeSourcePhaseTests_all {m : ℕ} (flags : Fin 2 ↪ Fin m) (x : Qubits m) :
    (nativeSourcePhaseTests flags).all (fun p => x p.1 == p.2) = decide (x ∘ flags = nativeSourceAcceptedPhaseBits) := by
  rw [Bool.eq_iff_iff,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext j
    exact beq_iff_eq.mp (h _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
  · intro h p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact beq_iff_eq.mpr (congrFun h j)

/-- Joining the literal phase checks and the terminal checks gives
exactly the conjunction accepting the entire unnormalized source path. -/
theorem nativeSourceGuardTests_all {m tape : ℕ} (ss : List (NativeSourceRecordedStage m tape))
    (tests : NativeSourceRecordedStage m tape → List (Fin (m+tape) × Bool))
    (terminal : List (Fin (m+tape) × Bool)) (accept : Qubits (m+tape) → Bool)
    (hStage : ∀ s ∈ ss, ∀ x, (tests s).all (fun p => x p.1 == p.2) = s.guard x)
    (hTerminal : ∀ x, terminal.all (fun p => x p.1 == p.2) = accept x) (x : Qubits (m+tape)) :
    ((ss.flatMap tests) ++ terminal).all (fun p => x p.1 == p.2) = (ss.all (fun s => s.guard x) && accept x) := by
  rw [List.all_append,hTerminal,List.all_flatMap]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun s => forall_congr' fun hs => by rw [hStage s hs]

end QSampVerif.HNTest.NativeLabel
