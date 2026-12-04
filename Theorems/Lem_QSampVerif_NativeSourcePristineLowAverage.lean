import Theorems.Lem_QSampVerif_NativeSourceOriginalPristineAssignment

set_option autoImplicit false
set_option maxRecDepth 10900
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical BigOperators

/-- Split the complete actual raw source sum at an exact private-tag
setup into original raw backgrounds and the independent checked tag
coordinates. The remaining variables keep the original physical clock. -/
theorem nativeSourcePristineLow_exactAverage {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let tag := nativeSourceExactTagTicketSplit e
    let labels := nativeSourcePristineLabelEquiv r marks
    ∀ (family : Fin count → Option SourceDefectFamily)
      (hMark : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    let R (i : Fin count) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let Background (i : Fin count) := NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let raw := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMark
    ∀ (pay : (Fin N → Fin 8 → Axis) → (∀ i, R i) → ℝ),
    (∑ axes : Fin N → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (axes i)) * ∑ v : ∀ i, R i, pay axes v) =
      ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N *
        ∑ fixed : ∀ i, Background i, ∑ other : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis,
          ∑ comp : NativeSourcePristineSite r marks → Bool,
          ∑ unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool,
          ∑ checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel,
            let z := labels.symm ((checked,unchecked),comp)
            pay (tag.symm ((fun i => (z i).1),other)) (raw.symm (fixed,pristine.symm (fun i => (z i).2))) := by
  intro windows count order first next e tag labels family hMark R Background raw pristine pay
  let value (fixed : ∀ i, Background i) (axes : Fin N → Fin 8 → Axis) (word : NativeSourcePristineSite r marks → Qubits 9) :=
    pay axes (raw.symm (fixed,pristine.symm word))
  let weight (axes : Fin N → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (axes i)
  have hRaw (axes : Fin N → Fin 8 → Axis) : (∑ v : ∀ i, R i, pay axes v) =
      ∑ fixed : ∀ i, Background i, ∑ word : NativeSourcePristineSite r marks → Qubits 9, value fixed axes word := by
    rw [nativeSourceLowWindowLabels_sum P S κ L windows reference family (pay axes)]
    apply Finset.sum_congr rfl
    intro fixed _
    exact (pristine.symm.sum_comp (fun lab => pay axes (raw.symm (fixed,lab)))).symm
  calc
    _ = ∑ axes : Fin N → Fin 8 → Axis, weight axes *
        ∑ fixed : ∀ i, Background i, ∑ word : NativeSourcePristineSite r marks → Qubits 9, value fixed axes word := by
      simp only [hRaw,weight]
    _ = ∑ fixed : ∀ i, Background i, ∑ axes : Fin N → Fin 8 → Axis,
        weight axes * ∑ word : NativeSourcePristineSite r marks → Qubits 9, value fixed axes word := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro fixed _
      exact nativeSourcePristineTagTicket_sum marks e (value fixed)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
