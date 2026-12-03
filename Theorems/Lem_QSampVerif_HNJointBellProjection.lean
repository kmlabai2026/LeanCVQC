import Theorems.Lem_QSampVerif_HNBellProjectionSoundness
import Theorems.Lem_QSampVerif_HNProjectionIntersections

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

abbrev BellCoordinate (shifted : Bool) := Bool × Fin (bellCount 9 shifted)

def bellPairWord (shifted : Bool) (k : BellCoordinate shifted) : ExtendedPauli 9 :=
  if k.1 then zWord (bellPairMask shifted k.2) else xWord (bellPairMask shifted k.2)

private theorem bellPairWord_square (shifted : Bool) (k : BellCoordinate shifted) :
    bellPairWord shifted k * bellPairWord shifted k = 1 := by
  rcases k with ⟨c, i⟩
  cases c
  · change xWord (bellPairMask shifted i) * xWord (bellPairMask shifted i) = 1
    rw [xWord_mul]
    simp only [Bool.xor_self]
    rfl
  · change zWord (bellPairMask shifted i) * zWord (bellPairMask shifted i) = 1
    rw [zWord_mul]
    simp only [Bool.xor_self]
    rfl

private theorem bellPairWord_commute (shifted : Bool) (k l : BellCoordinate shifted) :
    bellPairWord shifted k * bellPairWord shifted l = bellPairWord shifted l * bellPairWord shifted k := by
  let b := bellPairMask shifted
  have hEven (i j : Fin (bellCount 9 shifted)) : dotBits (b i) (b j) = false := by
    unfold b
    cases shifted <;> revert i j <;> decide
  have hCross (i j : Fin (bellCount 9 shifted)) : zWord (b i) * xWord (b j) = xWord (b j) * zWord (b i) := by
    rw [zWord_mul_xWord, overlapCentralPhase, hEven]
    rw [show central 9 ((2 * false.toNat : ℕ) : ZMod 4) = 1 from rfl, one_mul]
  rcases k with ⟨c, i⟩
  rcases l with ⟨d, j⟩
  cases c <;> cases d
  · change xWord (b i) * xWord (b j) = xWord (b j) * xWord (b i)
    simp only [xWord_mul, Bool.xor_comm]
  · exact (hCross j i).symm
  · exact hCross i j
  · change zWord (b i) * zWord (b j) = zWord (b j) * zWord (b i)
    simp only [zWord_mul, Bool.xor_comm]

noncomputable def bellPairEffect {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  controlProjection (minusSectorAction (bellPairWord shifted k)) (bellRecordedBit shifted k.1 k.2 lab)

private theorem bellPairEffect_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) :
    (bellPairEffect (A := A) shifted lab k)ᴴ = bellPairEffect shifted lab k ∧
      bellPairEffect (A := A) shifted lab k * bellPairEffect shifted lab k = bellPairEffect shifted lab k := by
  let g := bellPairWord shifted k
  let T := minusSectorAction (A := A) g
  have hg : g * g = 1 := bellPairWord_square shifted k
  have hAdj : Tᴴ = T := (minusSectorAction_adjoint g).trans (congrArg minusSectorAction (inv_eq_of_mul_eq_one_right hg))
  have hs : T * T = 1 := by
    calc
      _ = minusSectorAction (g * g) := (minusSectorAction_mul g g).symm
      _ = _ := by rw [hg, minusSectorAction_one]
  exact controlProjection_projector T hAdj hs _

private theorem bellPairEffect_commute {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k l : BellCoordinate shifted) :
    bellPairEffect (A := A) shifted lab k * bellPairEffect shifted lab l =
      bellPairEffect (A := A) shifted lab l * bellPairEffect shifted lab k := by
  have h := congrArg (minusSectorAction (A := A)) (bellPairWord_commute shifted k l)
  change minusSectorAction (bellPairWord shifted k * bellPairWord shifted l) =
    minusSectorAction (A := A) (bellPairWord shifted l * bellPairWord shifted k) at h
  rw [minusSectorAction_mul, minusSectorAction_mul] at h
  exact controlProjection_commutes _ _ h _ _

def bellProjectionIndex (shifted : Bool) : Fin 8 ≃ BellCoordinate shifted :=
  (finProdFinEquiv (m := 2) (n := 4)).symm.trans
    (finTwoEquiv.prodCongr (finCongr (by cases shifted <;> rfl)))

/-- The joint Bell projector of the exact signed regular representation,
indexed by the verifier's literal first report. -/
noncomputable def signedBellProjection {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  projectorProduct (bellPairEffect shifted lab) (List.ofFn (bellProjectionIndex shifted))

theorem signedBellProjection_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool) (lab : Str) :
    (signedBellProjection (A := A) shifted lab)ᴴ = signedBellProjection shifted lab ∧
      signedBellProjection (A := A) shifted lab * signedBellProjection shifted lab = signedBellProjection shifted lab :=
  projectorProduct_projector (bellPairEffect shifted lab) (fun k => (bellPairEffect_projector shifted lab k).1)
    (fun k => (bellPairEffect_projector shifted lab k).2) (bellPairEffect_commute shifted lab) _

/-- The state after the literal Bell first question is concentrated in the
joint eigenspace of its complete decoded report. -/
theorem signedBellProjection_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted : Bool) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, bornWeight
      (((1 - signedBellProjection shifted (decodedLabel S κ L ℓ r q decode)) *ₘ V) *ᵥ φ r)) ≤
      24040000000016 * sourceLocalLoss bits ε η + 6008800000000 * η := by
  let ℓ := Question.frameWidth 9
  let q := (Question.bell shifted : Question 9).fixedCode ℓ
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let lab (r : R) := decodedLabel S κ L ℓ r q decode
  let P (r : R) := bellPairEffect (A := Qubits n) shifted (lab r)
  let w (r : R) (k : Fin 8) := bornWeight (((1 - P r (bellProjectionIndex shifted k)) *ₘ V) *ᵥ φ r)
  let bound := 3005000000002 * sourceLocalLoss bits ε η + 751100000000 * η
  have hIndividual (k : Fin 8) : (∑ r : R, w r k) ≤ bound := by
    let t := bellProjectionIndex shifted k
    have he : bellPairWord shifted t = pauliAxisWord (if t.1 then Z else X) (bellPairMask shifted t.2) := by
      rcases t with ⟨c, i⟩
      cases c <;> rfl
    have h := bellCoordinateProjection_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j shifted t.1 t.2
    have hP (r : R) : P r (bellProjectionIndex shifted k) = controlProjection
        (minusSectorAction (pauliAxisWord (if t.1 then Z else X) (bellPairMask shifted t.2)))
        (bellRecordedBit shifted t.1 t.2 (lab r)) := by
      change bellPairEffect shifted (lab r) t = _
      unfold bellPairEffect
      rw [he]
    simpa only [w, hP] using h
  have hCombined (r : R) : bornWeight (((1 - signedBellProjection shifted (lab r)) *ₘ V) *ᵥ φ r) ≤
      ∑ k, w r k :=
    projectorProduct_fin_missing_le_rect (P r) (fun k => (bellPairEffect_projector shifted (lab r) k).1)
      (fun k => (bellPairEffect_projector shifted (lab r) k).2) (bellProjectionIndex shifted) V (φ r)
  change (∑ r : R, bornWeight (((1 - signedBellProjection shifted (lab r)) *ₘ V) *ᵥ φ r)) ≤ _
  calc
    _ ≤ ∑ r : R, ∑ k : Fin 8, w r k := Finset.sum_le_sum fun r _ => hCombined r
    _ = ∑ k : Fin 8, ∑ r : R, w r k := Finset.sum_comm
    _ ≤ ∑ _ : Fin 8, bound := Finset.sum_le_sum fun k _ => hIndividual k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, bound]; ring

end QSampVerif.HNTest
