import Theorems.Lem_QSampVerif_NativeMarkedKeepLayout
import Theorems.Lem_QSampVerif_NativeSourceSubstitution

set_option autoImplicit false
set_option maxRecDepth 4500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout
open NativeSourceSubstitution

private def commandIndex : NativeSourceSubstitution.Wire ≃ Fin 6 ⊕ Fin 2 where
  toFun
    | .keep => .inl 0
    | .belowBudget => .inl 1
    | .marked => .inl 2
    | .emptyFamily => .inl 3
    | .eligible => .inl 4
    | .chosen => .inl 5
    | .active => .inr 0
    | .missing => .inr 1
  invFun
    | .inl j => ![Wire.keep, .belowBudget, .marked, .emptyFamily, .eligible, .chosen] j
    | .inr j => ![Wire.active, .missing] j
  left_inv w := by cases w <;> rfl
  right_inv w := by cases w with
    | inl j => fin_cases j <;> rfl
    | inr j => fin_cases j <;> rfl

private def localControl (n : ℕ) : Fin 2 ↪ Fin (width n) :=
  ⟨![outcome n .active, outcome n .missing], by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((outcome n).injective.ne (show NativeMarkedOutcome.Wire.active ≠ .missing from by decide) h).elim
    · exact ((outcome n).injective.ne (show NativeMarkedOutcome.Wire.missing ≠ .active from by decide) h).elim
    · rfl⟩

/-- The physical stopped-substitution controller writes the exact active
and missing bits subsequently read by the marked G/B and abort gates. -/
def placedMarkedControl {n rounds extra : ℕ} (i : Fin rounds) (source : Fin 6 ↪ Fin extra) :
    NativeSourceSubstitution.Layout (arenaWidth n rounds extra) :=
  commandIndex.toEmbedding.trans
    ⟨Sum.elim (fun j => arenaTail n rounds extra (source j)) (fun j => attemptPlacement n rounds extra i (localControl n j)), by
      intro a b h
      cases a <;> cases b
      · exact congrArg Sum.inl (source.injective ((arenaTail n rounds extra).injective h))
      · exact (arenaTail_off_attempt n rounds extra i _ ⟨_, h.symm⟩).elim
      · exact (arenaTail_off_attempt n rounds extra i _ ⟨_, h⟩).elim
      · exact congrArg Sum.inr ((localControl n).injective ((attemptPlacement n rounds extra i).injective h))⟩

theorem placedMarkedControl_active {n rounds extra : ℕ} (i : Fin rounds) (source : Fin 6 ↪ Fin extra) :
    placedMarkedControl (n := n) i source .active = attemptPlacement n rounds extra i ((defect n).record (.inl 0)) := rfl

theorem placedMarkedControl_missing {n rounds extra : ℕ} (i : Fin rounds) (source : Fin 6 ↪ Fin extra) :
    placedMarkedControl (n := n) i source .missing = attemptPlacement n rounds extra i (outcome n .missing) := rfl

/-- Physical cutoff decisions feed both the branch selector and the actual
counter abort gate; the other private record wires are separate. -/
theorem placedMarkedControl_basis {n rounds extra : ℕ} (i : Fin rounds) (source : Fin 6 ↪ Fin extra)
    (x : Qubits (arenaWidth n rounds extra)) (keep below marked emptyFamily : Bool)
    (hKeep : x (arenaTail n rounds extra (source 0)) = keep)
    (hBelow : x (arenaTail n rounds extra (source 1)) = below)
    (hMark : x (arenaTail n rounds extra (source 2)) = marked)
    (hFamily : x (arenaTail n rounds extra (source 3)) = emptyFamily)
    (hEligible : x (arenaTail n rounds extra (source 4)) = false)
    (hChosen : x (arenaTail n rounds extra (source 5)) = false)
    (hActive : x (attemptPlacement n rounds extra i ((defect n).record (.inl 0))) = false)
    (hMissing : x (attemptPlacement n rounds extra i (outcome n .missing)) = false) :
    let L := placedMarkedControl (n := n) i source
    ∃ y, runLayered (NativeSourceSubstitution.circuit L) (basisAmplitudes x) = basisAmplitudes y ∧
      y (attemptPlacement n rounds extra i ((defect n).record (.inl 0))) = (((keep && below) && marked) && !emptyFamily) ∧
      y (attemptPlacement n rounds extra i (outcome n .missing)) = (((keep && below) && marked) && emptyFamily) := by
  let L := placedMarkedControl (n := n) i source
  have h := NativeSourceSubstitution.resultBasis_read L x hEligible hChosen hActive hMissing
  dsimp only at h
  have h₀ : x (L .keep) = keep := hKeep
  have h₁ : x (L .belowBudget) = below := hBelow
  have h₂ : x (L .marked) = marked := hMark
  have h₃ : x (L .emptyFamily) = emptyFamily := hFamily
  rw [h₀, h₁, h₂, h₃] at h
  exact ⟨NativeSourceSubstitution.resultBasis L x, NativeSourceSubstitution.circuit_basis L x, h⟩

end QSampVerif.HNTest.NativeLabel
