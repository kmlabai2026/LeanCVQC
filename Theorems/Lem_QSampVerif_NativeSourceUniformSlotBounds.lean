import Theorems.Lem_QSampVerif_NativeSourceCompiledSlotResources
import Theorems.Lem_QSampVerif_NativeSourceFormatterInputBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The same input budget works for the original vote and diagnosis templates
at every clock position, including for every fixed private cipher. -/
theorem nativeSourceOriginalFormatterBudget {S : QFHEScheme} (hS : S.Efficient) :
    ∃ input : Polynomial ℕ, ∀ {κ L bits : ℕ} (P : Prover) (k i B : ℕ) (code : Str),
      κ+L+bits+2*P.size+code.length ≤ B →
      let r := (nativeOriginalSourceStep P k i false).outW.length
      let s := (nativeOriginalSourceStep P k i true).outW.length
      (∀ coins : RSPAttemptCoins S κ L bits, (nativeSourceCanonicalVoteTemplate r s coins code).length ≤ input.eval B) ∧
      ∀ (axes : SourceAxisRequest) (coins : RSPAttemptCoins S κ L bits),
        (nativeSourceCanonicalDiagnosisTemplate r s axes coins code).length ≤ input.eval B := by
  obtain ⟨input,hInput⟩ := nativeSourceFormatterInput_polynomial hS
  refine ⟨input,?_⟩
  intro κ L bits P k i B code hB r s
  have hFirst : r ≤ P.size := (Nat.le_add_left _ _).trans (nativeSourceOriginalRoundCost_le P k i false)
  have hSecond : s ≤ P.size := (Nat.le_add_left _ _).trans (nativeSourceOriginalRoundCost_le P k i true)
  have hSize : κ+L+bits+r+s+code.length ≤ B := by omega
  constructor
  · intro coins
    let axes : SourceAxisRequest := fun _ => default
    exact (hInput r s coins code axes).1.trans (evalNat_monotone input hSize)
  · intro axes coins
    exact (hInput r s coins code axes).2.trans (evalNat_monotone input hSize)

/-- Composing the actual local compiler resource polynomial with the
fixed-input budget bounds the allocated tape and every mode's gates. -/
theorem nativeSourceInputSlotResources_polynomial {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (input : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ (P : Prover) (k i : ℕ) (anchor : Fin 9) (B : ℕ),
      P.size ≤ B → k ≤ B →
      let m := nativeSourceWidth P.n k
      let first := nativeOriginalSourceStep P k i false
      let next := nativeOriginalSourceStep P k i true
      let second := reentryResponseStep next anchor []
      let budget := input.eval B
      let cap := nativeSourceFormatterCapacity M budget
      let time := M.time.eval budget
      let work := Padded.width M.toTM2ComputableAux cap time
      let pad := 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time)
      let ordinary := 2*m+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length+pad
      let ideal := m+numInstr first.circ+first.outW.length+
        (numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth m+numInstr second.circ+second.outW.length)
      let phase := nativeSourceLoggedPhaseCostForGates M cap time first next anchor 48904
      nativeSourceAttemptTapeWidth first.outW.length next.outW.length work+2 ≤ p.eval B ∧
        ordinary ≤ p.eval B ∧ ideal ≤ p.eval B ∧ phase ≤ p.eval B := by
  obtain ⟨poly,hPoly⟩ := nativeSourceCompiledSlotResources_polynomial M
  refine ⟨poly.comp (Polynomial.X+input),?_⟩
  intro P k i anchor B hP hK m first next second budget cap time work pad ordinary ideal phase
  have hb : B+input.eval B = (Polynomial.X+input).eval B := by simp
  have hBounds := hPoly P k i anchor budget (B+input.eval B)
    (hP.trans (Nat.le_add_right _ _)) (hK.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  rw [Polynomial.eval_comp,← hb]
  refine ⟨hBounds.1,?_,?_,?_⟩
  · exact ((Nat.le_add_right ordinary ideal).trans (Nat.le_add_right _ phase)).trans hBounds.2.1
  · exact ((Nat.le_add_left ideal ordinary).trans (Nat.le_add_right _ phase)).trans hBounds.2.1
  · exact (Nat.le_add_left phase (ordinary+ideal)).trans hBounds.2.1

end QSampVerif.HNTest.NativeLabel
