import Theorems.Lem_QSampVerif_HNNativeDefectOperators
import Theorems.Lem_QSampVerif_NativeSourcePolarizedFlags

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

private def defectFlagEmbedding (n : ℕ) : Fin 1 ↪ Fin (regularTagWidth n) :=
  ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩

private theorem defectFlag_update {n : ℕ} (x : Qubits (regularTagWidth n)) (b c : Bool) :
    Steane.replaceBits (defectFlagEmbedding n) (Function.update x (retainedDefectWire n) b) (fun _ => c) =
      Function.update x (retainedDefectWire n) c := by
  funext j
  by_cases h : j = retainedDefectWire n
  · subst j
    exact (Steane.replaceBits_inside (defectFlagEmbedding n) _ _ (0 : Fin 1)).trans (by simp only [Function.update_self])
  · have hj : j ∉ Set.range (defectFlagEmbedding n) := fun ⟨i,he⟩ => h he.symm
    rw [Steane.replaceBits_outside _ _ _ _ hj,Function.update_of_ne h,Function.update_of_ne h]

/-- The literal good/bad source marker implements both arms of the
paired defect on the same accepted output record. The two arms keep
the same encrypted reply and old decoded label before their common
postselected interference. -/
theorem nativeDefectSide_physical_polarized {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first question input r)
    let marker := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    let left := (sourceDefectPair pair).1
    let right := (sourceDefectPair pair).2
    let flag := defectFlagEmbedding n
    let circuit := nativeSourcePolarizationCircuit (marker++sourceAlignAcceptedFlags flag (fun _ => left))
        (marker++sourceAlignAcceptedFlags flag (fun _ => right)) z
    numInstr circuit ≤ 75*(2*numInstr marker+2)+7 ∧
    ∃ φ : QState (regularTagWidth n+1),
      runLayered circuit (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ p : RetainedBasis n,
        let x := (retainedLayoutBasis n).symm p
        x (retainedDefectWire n) = false →
        φ (controlCons false (Function.update x (retainedDefectWire n) true)) =
          (2⁻¹ : ℂ)*((nativeDefectSideOperator S κ L first next anchor axes decode left r *ᵥ input) p+
            zPhase z*(nativeDefectSideOperator S κ L first next anchor axes decode right r *ᵥ input) p) := by
  intro lab question ψ marker left right flag circuit
  obtain ⟨hSize,φ,hRun,hAct⟩ := nativeSourcePolarization_alignedFlags marker marker flag (fun _ => left) (fun _ => right) z ψ
  change numInstr circuit ≤ 75*(numInstr marker+numInstr marker+2*1)+7 at hSize
  refine ⟨by omega,φ,hRun,?_⟩
  intro p x hx
  let a := Function.update x (retainedDefectWire n) true
  have hAct' := hAct a (fun _ => Function.update_self _ _ _)
  change φ (controlCons false a) = (2⁻¹ : ℂ)*(runLayered marker ψ (Steane.replaceBits flag a (fun _ => left))+
    zPhase z*runLayered marker ψ (Steane.replaceBits flag a (fun _ => right))) at hAct'
  have hLeft := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode left r input) p
  have hRight := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode right r input) p
  change (if x (retainedDefectWire n) then 0 else runLayered marker ψ (Function.update x (retainedDefectWire n) left)) = _ at hLeft
  change (if x (retainedDefectWire n) then 0 else runLayered marker ψ (Function.update x (retainedDefectWire n) right)) = _ at hRight
  simp only [hx,Bool.false_eq_true,if_false] at hLeft hRight
  have hReplaceL : Steane.replaceBits flag a (fun _ => left) = Function.update x (retainedDefectWire n) left := defectFlag_update x true left
  have hReplaceR : Steane.replaceBits flag a (fun _ => right) = Function.update x (retainedDefectWire n) right := defectFlag_update x true right
  rw [hReplaceL,hReplaceR,hLeft,hRight] at hAct'
  exact hAct'

end QSampVerif.HNTest.NativeLabel
