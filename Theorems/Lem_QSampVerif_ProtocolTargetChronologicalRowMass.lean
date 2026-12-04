import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalCCZRows
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminal
import Theorems.Lem_QSampVerif_CCZNativeReadMass

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Word := NativeMeasuredWord

private theorem targetWindowMatrixMove_rowMass {a b : ℕ} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (M : Matrix (Word b × J) I ℂ) (w : Word a) (ψ : I' → ℂ) :
    nativePlainMass (fun j => (targetWindowMatrixMove width source result M *ᵥ ψ) (w,j)) =
      nativePlainMass (fun j => (M *ᵥ (ψ ∘ source.symm))
        (Equiv.cast (congrArg Word width) w,j)) := by
  cases width
  have h := targetWindowMatrixMove_row rfl source result M w ψ
  exact (congrArg nativePlainMass h).trans (result.sum_comp (fun j => ‖(M *ᵥ (ψ ∘ source.symm)) (w,j)‖ ^ 2))

private theorem targetWindowMatrixMove_rowsMass_le {a b : ℕ} {I J I' J' D : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (width : a = b) (source : I' ≃ I) (result : J' ≃ J)
    (U : D → Matrix (Word b × J) I ℂ) (M : Matrix (Word b × J) I ℂ)
    (decode : Word a → Option D) (q : Word a) (ψ : I' → ℂ)
    (hFrame : ∀ d w, nativePlainMass (fun j => (U d *ᵥ (ψ ∘ source.symm)) (w,j)) =
      nativePlainMass (fun j => (M *ᵥ (ψ ∘ source.symm)) (w,j)))
    (hNorm : nativePlainMass (M *ᵥ (ψ ∘ source.symm)) = nativePlainMass (ψ ∘ source.symm)) :
    (∑ w : Word a, (decode w).elim 0 (fun d => nativePlainMass
      (fun j => (targetWindowMatrixMove width source result (U d) *ᵥ ψ) (w+q,j)))) ≤ nativePlainMass ψ := by
  let E := (Equiv.addRight q).trans (Equiv.cast (congrArg Word width))
  let u := M *ᵥ (ψ ∘ source.symm)
  let mass (w : Word b) := nativePlainMass (fun j => u (w,j))
  calc
    _ ≤ ∑ w : Word a, mass (E w) := by
      apply Finset.sum_le_sum
      intro w _
      cases hDec : decode w with
      | none => exact Finset.sum_nonneg fun j _ => sq_nonneg _
      | some d =>
        exact ((targetWindowMatrixMove_rowMass width source result (U d) (w+q) ψ).trans (hFrame d (E w))).le
    _ = ∑ w : Word b, mass w := E.sum_comp mass
    _ = nativePlainMass u := (Fintype.sum_prod_type (fun z : Word b × J => ‖u z‖ ^ 2)).symm
    _ = nativePlainMass ψ := hNorm.trans (source.symm.sum_comp (fun j => ‖ψ j‖ ^ 2))

/-- The complete strict row family of a target read has at most the
incoming clear mass. Its refinement can be chosen separately for every
saved word, while its physical selected packet chart stays fixed. -/
theorem targetChronologicalClearRows_total_le {v lam : ℕ} {C : TargetCircuit} {k : ℕ} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
    (r : TargetChronologicalRead lam C k) (decode : Word (targetReadPadWidth v lam C k) → Option (TargetPadRefinement lam C))
    (q : Word (targetReadPadWidth v lam C k)) (ψ : targetChronologicalBasis v lam C R hOut split tracks k → ℂ) :
    (∑ w, (decode w).elim 0 (fun d => nativePlainMass
      (fun j => (r.prepare R hOut split tracks selected (some (π,d)) *ᵥ ψ) (w+q,j)))) ≤ nativePlainMass ψ := by
  cases r with
  | hadamard i wire hGate =>
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (targetReadGateStart lam C i.val+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast (by
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let E := e₀.trans (targetGateHadamardInput R i wire hGate)
    let F := e₁.trans (targetGateHadamardOutput R i wire hGate).symm
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate)
    let n := ambientWidth C.n (targetTicketBits lam C)
    let Ref := TargetGateOutside v lam C R i
    let H := loadedHadamardPreparation v n wire Ref
    let M := preparePhysicalBellRead v 1 π H
    let U (d : TargetPadRefinement lam C) :=
      let frame := Function.update (fun _ : Fin n => (false,false)) wire (d.hadamard i)
      let pad := packetBankPadMatrix (Equiv.refl (Positions v))
        (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
      ((1 : Matrix (Word (1*(3*7^v+3*7^v))) (Word (1*(3*7^v+3*7^v))) ℂ) ⊗ₖ padᴴ) * M
    change (∑ w, (decode w).elim 0 (fun d => nativePlainMass
      (fun j => (targetWindowMatrixMove width E F (U d) *ᵥ ψ) (w+q,j)))) ≤ _
    apply targetWindowMatrixMove_rowsMass_le width E F U M decode q ψ
    · intro d w
      simp only [U,← Matrix.mulVec_mulVec]
      exact targetHadamardDecodedRow_mass_eq v n wire (d.hadamard i) _ w
    · have h := loadedHadamardPreparation_unitary (Ref := Ref) v n wire
      let : DecidableEq (LoadedHadamardBasis v n Ref) := Classical.decEq _
      have hBell := preparePhysicalBellRead_unitary v 1 π H (by
        constructor
        · ext a c
          have hh := congrArg (fun D => D a c) h.1
          by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using hh
        · ext a c
          have hh := congrArg (fun D => D a c) h.2
          by_cases e : a = c <;> simpa only [Matrix.one_apply,e,if_true,if_false] using hh)
      exact nativePlainMass_isometry M hBell.1 _
  | ccz i a d e s hGate =>
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let Ref := TargetCCZGateOutside v lam C R i op
    let : Fintype Ref := targetCCZGateOutsideFintype v R i op
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let clock := targetReadGateStart lam C i.val+s.val
    let hNext : clock+1 = targetReadGateStart lam C i.val+s.succ.val := Nat.add_assoc ..
    let chart := targetCCZChronologicalClearBasis (v := v) R hOut split tracks selected i a d e hGate
    let E : B clock ≃ NativeUseRegister v split tracks s.castSucc Ref := chart s.castSucc
    let F : B (clock+1) ≃ NativeUseRegister v split tracks s.succ Ref :=
      (Equiv.cast (congrArg B hNext)).trans (chart s.succ)
    let width := congrArg (targetRoundPadWidth v) (targetReadRound_ccz lam C i a d e s hGate)
    let M := nativeUsePlacedClearPrepare (Ref := Ref) v split tracks π s
    let U (b : TargetPadRefinement lam C) := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tracks π s (b.ccz i)
    have hChart (b : TargetPadRefinement lam C) :
        (TargetChronologicalRead.ccz i a d e s hGate).prepare R hOut split tracks selected (some (π,b)) =
          targetWindowMatrixMove width E F (U b) := by
      simp only [TargetChronologicalRead.prepare]
      unfold targetCCZPauliClearAt
      rw [dif_pos s.isLt]
      unfold F
      rfl
    simp only [hChart]
    apply targetWindowMatrixMove_rowsMass_le width E F U M decode q ψ
    · intro b w
      let χ := ψ ∘ E.symm
      let : DecidableEq (NativeUseRegister v split tracks s.succ Ref) := instDecidableEqProd
      have hRow := nativeUsePlacedDecoded_rowMass (Ref := Ref) v split tracks π (b.ccz i) s w χ
      have hDecoded : measuredWordSlice w *ᵥ (U b *ᵥ χ) = fun j => (U b *ᵥ χ) (w,j) :=
        funext (nativeMeasuredWordSlice_mulVec w _)
      have hBare : measuredWordSlice w *ᵥ (M *ᵥ χ) = fun j => (M *ᵥ χ) (w,j) :=
        funext (nativeMeasuredWordSlice_mulVec w _)
      change nativePlainMass (measuredWordSlice w *ᵥ (U b *ᵥ χ)) =
        nativePlainMass (measuredWordSlice w *ᵥ (M *ᵥ χ)) at hRow
      rw [hDecoded,hBare] at hRow
      exact hRow
    · apply nativePlainMass_isometry M
      have h := (nativeUsePlacedClearPrepare_unitary (Ref := Ref) v split tracks π s).1
      ext a d
      have he := congrArg (fun X => X a d) h
      by_cases e : a = d <;> simpa only [Matrix.one_apply,e,if_true,if_false] using he
  | terminal i =>
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length+i.val
    have ha : targetReadGateStart lam C (compiledTargetWord lam C).length ≤ k := Nat.le_add_right ..
    have hb : k < targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length := by
      exact Nat.add_lt_add_left (by rw [← targetTerminalWires_length lam C]; exact i.isLt) _
    let E := targetChronologicalTerminalReadChart R hOut π split tracks k ha hb
    let u := ψ ∘ E.symm
    have hRow (b : TargetPadRefinement lam C) :
        (TargetChronologicalRead.terminal i).prepare R hOut split tracks selected (some (π,b)) *ᵥ ψ = u :=
      (congrArg (· *ᵥ ψ) (targetChronologicalPrepare_on R hOut split tracks selected (some (π,b))
        (.terminal i))).symm.trans (targetChronologicalTerminalPrepare_apply R hOut π split tracks selected b k ha hb ψ)
    let mass (w : Word (targetReadPadWidth v lam C k)) := nativePlainMass (fun j => u (w,j))
    simp only [hRow]
    calc
      _ ≤ ∑ w : Word (targetReadPadWidth v lam C k), mass (w+q) := by
        apply Finset.sum_le_sum
        intro w _
        cases decode w with
        | none => exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        | some _ => exact le_rfl
      _ = ∑ w : Word (targetReadPadWidth v lam C k), mass w := Equiv.sum_comp (Equiv.addRight q) mass
      _ = nativePlainMass u := (Fintype.sum_prod_type (fun z => ‖u z‖ ^ 2)).symm
      _ = nativePlainMass ψ := E.symm.sum_comp (fun z => ‖ψ z‖ ^ 2)

end QSampVerif
