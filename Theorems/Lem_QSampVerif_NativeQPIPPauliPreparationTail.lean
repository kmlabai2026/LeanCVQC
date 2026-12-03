import Theorems.Lem_QSampVerif_NativeQPIPPreparationTail
import Theorems.Lem_QSampVerif_MBQCTrapPauliChronology

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev Sites (rows cols : ℕ) := Fin rows × Fin (cols-1)
private abbrev Cell (rows cols : ℕ) := (Sites rows cols → Bool) × Qubits rows

/-- The Pauli trap certificate considers only copies whose inputs were
untouched by the defective source sites. It is indexed by the original
copy and its private trap color. -/
def nativePreparationPauliPass {I : Type*} [DecidableEq I] (changed : Finset I) (rows cols : I → ℕ)
    (flip : ∀ i, Sites (rows i) (cols i) → Bool) (i : I) (color : Bool) : Bool :=
  if i ∈ changed then true else decide (TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) color)

/-- The actual fixed-Pauli recorded copy factors discharge the physical
trap-zero condition for every unaffected copy. Copies changed by RSP
remain arbitrary subnormalized vectors. -/
theorem nativePreparationPauliFactor_trap_zero {I : Type*} [DecidableEq I]
    (changed : Finset I) (rows cols : I → ℕ) (flip sign : ∀ i, Sites (rows i) (cols i) → Bool)
    (i : I) (color : Bool) (B : MBQCCopyReplay) (hRows : B.rows = rows i) (hTrap : B.choice = .trap color)
    (hReject : nativePreparationPauliPass changed rows cols flip i color = false) :
    TrapCopy.trapPauliCopyVector (rows i) (cols i) color B (flip i) (sign i) = 0 := by
  by_cases hChanged : i ∈ changed
  · simp [nativePreparationPauliPass,hChanged] at hReject
  · apply TrapCopy.trapPauliCopyVector_color_zero B hRows color
    · exact hTrap
    · simpa [nativePreparationPauliPass,hChanged] using hReject

/-- A bank with high fixed-Pauli support outside the RSP fault set has
exponentially small native accepted mass. Its trap-zero premise is
proved from the actual raw-replayed trap-copy vectors in brickwork order. -/
theorem nativeAccepted_pauliPreparationBank_le {I E R B O : Type*} {n : ℕ}
    [Fintype I] [DecidableEq I] [Fintype E] [Fintype R] [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
    (bank changed support : Finset I) (size : ℕ) (hBank : bank.card = 2*size) (hSupport : support ⊆ bank)
    (rows cols : I → ℕ) (flip sign : ∀ i, Sites (rows i) (cols i) → Bool)
    (hDetect : ∀ i ∈ support, i ∉ changed ∧ ∃ v, flip i v = true)
    (P : Prover) (start rounds : ℕ)
    (next : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Str)
    (output : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Option O)
    (history : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript)
    (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (coords : (E × (Fin n → ZMod 2)) ≃ (∀ i, Cell (rows i) (cols i)))
    (u : Finset I → (I → Bool) → ∀ i, EuclideanSpace ℂ (Cell (rows i) (cols i)))
    (hU : ∀ real colors i, ‖u real colors i‖ ≤ 1)
    (hTrap : ∀ real colors i, i ∈ bank \ real → i ∉ changed → ∃ B : MBQCCopyReplay,
      B.rows = rows i ∧ B.choice = .trap (colors i) ∧ u real colors i =
        WithLp.toLp 2 (TrapCopy.trapPauliCopyVector (rows i) (cols i) (colors i) B (flip i) (sign i)))
    (aux : R → ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (real : Finset I) (colors : I → Bool) (x z : W) :=
      place * recordedCiphertextInput (factoredRecordedVector coords (u real colors)) aux K x z * placeᴴ
    let mass (real : Finset I) (colors : I → Bool) := (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next real colors x z) (output real colors x z) start rounds
        (history real colors x z) (ρ real colors x z) o).re
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ refMass Ω K * (3 / 4 : ℝ)^support.card := by
  let passes := nativePreparationPauliPass changed rows cols flip
  have hD : ∀ i ∈ support, ∃ d, passes i d = false := by
    intro i hi
    obtain ⟨hChanged,v,hFlip⟩ := hDetect i hi
    refine ⟨TrapCopy.brickColor v,?_⟩
    have hFail : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) (TrapCopy.brickColor v) := by
      intro h
      exact Bool.noConfusion (hFlip.symm.trans (h v (Finset.mem_univ v) rfl))
    simp [passes,nativePreparationPauliPass,hChanged,hFail]
  have hZero : ∀ real colors i, i ∈ bank \ real → passes i (colors i) = false → u real colors i = 0 := by
    intro real colors i hi hReject
    have hChanged : i ∉ changed := by
      intro h
      simp [passes,nativePreparationPauliPass,h] at hReject
    obtain ⟨B,hRows,hChoice,hLocal⟩ := hTrap real colors i hi hChanged
    rw [hLocal,nativePreparationPauliFactor_trap_zero changed rows cols flip sign i (colors i) B hRows hChoice hReject]
    rfl
  exact nativeAccepted_preparationBank_le bank support size hBank hSupport passes hD P start rounds next output
    history place hPlace coords u hU hZero aux K

end

end QSampVerif.NativeFixedTranscript
