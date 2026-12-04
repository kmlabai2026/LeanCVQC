import Theorems.Lem_QSampVerif_NativeSourceTapePathSum

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceRecordedStage

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private abbrev TapeKetHistory (n tape : ℕ) := (Qubits tape × QState n) →₀ ℝ

variable {n tape : ℕ}

/-- The finite classical history of one physical stage keeps every
raw reply and its exact unnormalized ket. -/
noncomputable def ketHistoryStep (s : NativeSourceRecordedStage n tape) : TapeKetHistory n tape →ₗ[ℝ] TapeKetHistory n tape :=
  letI := s.finiteReport
  Finsupp.linearCombination ℝ fun p => ∑ r : s.Report, Finsupp.single (s.next p.1 r,s.state p.1 r p.2) 1

/-- Read the same chronological branch state as a finite history
operator, to compare it with the original source-window semantics. -/
noncomputable def ketHistoryFold (ss : List (NativeSourceRecordedStage n tape)) :
    TapeKetHistory n tape →ₗ[ℝ] TapeKetHistory n tape :=
  ss.foldr (fun s tail => tail.comp s.ketHistoryStep) LinearMap.id

theorem ketHistoryFold_single (ss : List (NativeSourceRecordedStage n tape)) (a : Qubits tape) (ψ : QState n) :
    ketHistoryFold ss (Finsupp.single (a,ψ) 1) =
       ∑ path : Path ss, Finsupp.single (outputs ss path a ψ) 1 := by
  induction ss generalizing a ψ with
  | nil =>
    change Finsupp.single (a,ψ) 1 = ∑ _ : Unit, Finsupp.single (a,ψ) (1 : ℝ)
    simp
  | cons s ss ih =>
    let _ := s.finiteReport
    change ketHistoryFold ss (ketHistoryStep s (Finsupp.single (a,ψ) 1)) =
      ∑ p : s.Report × Path ss, Finsupp.single (outputs ss p.2 (s.next a p.1) (s.state a p.1 ψ)) 1
    simp only [ketHistoryStep,Finsupp.linearCombination_single,one_smul,map_sum]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun raw _ => ih _ _)

/-- Apply the exact physical terminal test linearly to the complete
history operator. The coherent experiment keeps all raw histories
within one measured probability. -/
theorem circuit_event_eq_ketHistoryFold (ss : List (NativeSourceRecordedStage n tape)) (a : Qubits tape) (ψ : QState n)
    (hReplay : ReplaysState ss a ψ)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    (hDistinct : Function.Injective (fun p => (outputs ss p a ψ).1))
    (W : Layered (n+tape)) (accept : Qubits (n+tape) → Bool)
    (hGuard : ∀ s ∈ ss, ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, s.guard (Function.update x j b) = s.guard x)
    (hKey : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ (x : Qubits (n+tape)) (b : Bool), Function.update x j b ∘ packetWire n tape = x ∘ packetWire n tape) :
    let value (out : Qubits tape × QState n) := ∑ x : Qubits (n+tape), if accept x then
      ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0
    (∑ x : Qubits (n+tape), if ss.all (fun s => s.guard x) && accept x then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket ψ a) x‖^2 else 0) =
      Finsupp.linearCombination ℝ value (ketHistoryFold ss (Finsupp.single (a,ψ) 1)) := by
  intro value
  rw [circuit_event_with_terminal ss a ψ hReplay hProtected id hDistinct W accept hGuard hKey,
    ketHistoryFold_single,map_sum]
  simp only [Finsupp.linearCombination_single,one_smul,value]

end QSampVerif.HNTest.NativeLabel.NativeSourceRecordedStage
