import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedCoherentOutput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentOutput

set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev Pads (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- The shared original appended pad acted on the actual retained row
register. Retired ciphertext is carried by the same basis label on
both charged sides, and its clear factor is traced before key sampling. -/
def mbqcOriginalTerminalSelectedCoherentAt {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : Pads A) (aux : Matrix S S ℂ)
    (G H : Matrix O (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) : Matrix O O ℂ :=
  let F := mbqcOriginalTerminalSelectionBasis e S
  let _ : Fintype (Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (Drop e) := Classical.decEq _
  let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
  let Ref := Basis A S
  let _ : DecidableEq Ref := Classical.decEq _
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let V := mbqcOriginalTerminalCharacterGauge (S := S) g
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  let b := ∏ i, equatorCharacter (g i).1 (-(τ i).val)
  let K := (c • (G*U)).submatrix id F.symm
  let L := (b • (H*V)).submatrix id F.symm
  let clear := mbqcOriginalSelectedTrace
    (Matrix.vecMulVec ((U *ᵥ ψ) ∘ F.symm) (star ((V *ᵥ φ) ∘ F.symm)))
  let pad := mbqcOriginalTerminalBankPauli p aux
  ∑ z : Drop e → Bool, discardedResourceResidual K z * (pad * clear * padᴴ) * (discardedResourceResidual L z)ᴴ

/-- The actual selected terminal pads are uniformly fresh and
independent after fixing the public correction and both carried outer
operators. Every unused original row is included in the exact common
basis-label mixture. -/
theorem mbqcOriginalTerminalCoherentFrame_selectedAverage {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (aux : Matrix S S ℂ)
    (G H : Matrix O (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    (Fintype.card (Pads I) : ℂ)⁻¹ • (∑ p : Pads I,
      Matrix.vecMulVec (mbqcOriginalTerminalCoherentFrame f τ p aux G ψ)
        (star (mbqcOriginalTerminalCoherentFrame g τ p aux H φ))) =
    (Fintype.card (Pads A) : ℂ)⁻¹ • ∑ p : Pads A, mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g := by
  let _ : Fintype (Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (Drop e) := Classical.decEq _
  let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
  let cut := mbqcOriginalTerminalSelectionKeys e
  let Q := cut.trans (Equiv.prodComm (Pads (Drop e)) (Pads A))
  let actual (p : Pads I) := Matrix.vecMulVec (mbqcOriginalTerminalCoherentFrame f τ p aux G ψ)
    (star (mbqcOriginalTerminalCoherentFrame g τ p aux H φ))
  let term (p : Pads A) (d : Pads (Drop e)) := actual (cut.symm (d,p))
  have hTerm (p : Pads A) (d : Pads (Drop e)) : actual (Q.symm (p,d)) = term p d := rfl
  change (Fintype.card (Pads I) : ℂ)⁻¹ • (∑ p : Pads I, actual p) = _
  rw [nativeMBQCUniform_reindex_split Q actual term hTerm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact mbqcOriginalTerminalCoherentFrame_selected e τ p aux G H ψ φ f g

/-- The original terminal resource continuation can use exactly the
physical selected leaf embedding, preserving its order and every
original reply. This is the selected-input form of the coherent
preparation endpoint. -/
theorem mbqcOriginalRosterTerminalCoherentOutput_selected {A : Type*} [Fintype A]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans))
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans))
    (selected : A ↪ Rows plans) :
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S le_rfl hCols
    let chart := mbqcOriginalRosterTerminalFlatCharacters plans le_rfl hCols
    let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles
    let K (τ : Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) :=
      (response τ * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    mbqcOriginalRosterTerminalCoherentOutput P plans S cap start hCols mode raw tail angles aux u v =
      (Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ •
        (∑ τ : Rows plans → ZMod 4, (Fintype.card (Pads A) : ℂ)⁻¹ • ∑ p : Pads A,
          mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K τ u) (K τ v) (u.clear ∘ E.symm) (v.clear ∘ E.symm)
            (chart u.charge) (chart v.charge)) := by
  intro E chart response K
  change ((Fintype.card (Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows plans → ZMod 4,
    (Fintype.card (Pads (Rows plans)) : ℂ)⁻¹ • ∑ p : Pads (Rows plans),
      Matrix.vecMulVec (mbqcOriginalTerminalCoherentFrame (chart u.charge) τ p aux (K τ u) (u.clear ∘ E.symm))
        (star (mbqcOriginalTerminalCoherentFrame (chart v.charge) τ p aux (K τ v) (v.clear ∘ E.symm)))) = _
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  exact mbqcOriginalTerminalCoherentFrame_selectedAverage selected τ aux (K τ u) (K τ v)
    (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chart u.charge) (chart v.charge)

end

end QSampVerif
