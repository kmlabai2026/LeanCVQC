import Theorems.Lem_QSampVerif_CCZNativePlacedNodeOutput
import Theorems.Lem_QSampVerif_NativeSyndromeCipherFactor

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 1900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- The honest phased outer-node data column isolated from the independent
syndrome checks and future decoder pairs. -/
noncomputable def phasedOuterCipher {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (a : RegisterBasis v 42) : ℂ :=
  encodeRegister v 42 π keys (placedSyndromePhase (fun _ : Unit => 1)) a ()

private theorem initializedPhasedOuter_eval {v : ℕ} {R : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (η : R → ℂ) (a : RegisterBasis v 78) (r : R) :
    let w := syndromeRegisterBasis (Report v) a
    encodeRegister v 78 π keys (initializedSyndromeState (placedSyndromePhase η)) a r =
      phasedOuterCipher π (syndromeDataKeys keys) w.1 * (syndromeFreshColumn π keys w.2.1 w.2.2 * η r) := by
  intro w
  have h₁ := initializedSyndrome_cipher_apply (v := v) (Ref := R) π keys (placedSyndromePhase η) a r
  have h₂ := encodedPlacedSyndromePhase_value (v := v) π (syndromeDataKeys keys) η w.1 r
  let A := phasedOuterCipher π (syndromeDataKeys keys) w.1
  let B := syndromeFreshColumn π keys w.2.1 w.2.2
  calc
    _ = encodeRegister v 42 π (syndromeDataKeys keys) (placedSyndromePhase η) w.1 r * B := h₁
    _ = (A * η r) * B := congrArg (fun z : ℂ => z * B) h₂
    _ = A * (B * η r) := by ac_rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The independent physical syndrome inputs in the original placed basis. -/
noncomputable def placedSyndromeFreshColumn (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78)
    (x : Qubits ambient) : ℂ :=
  let w := syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1
  syndromeFreshColumn π keys w.2.1 w.2.2

private theorem honestSyndromeDecoderInput_preplaced {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) :
    let q := P.syndromePlace node member
    let a := ambientPacketBasis q x
    let y := P.syndromeFiberBase node member a.2
    let w := syndromeRegisterBasis (Report v) a.1
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) w.1 *
        (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y)) := by
  intro q a y w
  let coefficient (z : R × ℂ) := η z.1 * z.2
  let r := (memory y,P.decoderFutureAmplitude node π decoderKeys 0 y)
  have h := P.honestSyndromeDecoderInput_evalCipher node member memory π keys decoderKeys η x
  exact h.trans (initializedPhasedOuter_eval (v := v) (R := R × ℂ) π keys coefficient a.1 r)

/-- The reference-only ambient word substituted at the syndrome input. -/
noncomputable def syndromeInputFiberBase (x : Qubits ambient) : Qubits ambient :=
  P.syndromeFiberBase node member (ambientPacketBasis (P.syndromePlace node member) x).2

/-- The phased syndrome input reads its live data from the original
working packets that will enter the inverse decoder. -/
theorem honestSyndromeDecoderInput_placedData {R : Type*} (memory : Qubits ambient → R)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : R → ℂ)
    (x : Qubits ambient) :
    let y := P.syndromeInputFiberBase node member x
    P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x =
      phasedOuterCipher π (syndromeDataKeys keys) (P.decoderWorkingReport node member 0 x) *
        (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y)) := by
  intro y
  let S := syndromeRegisterBasis (Report v)
  let a := (ambientPacketBasis (P.syndromePlace node member) x).1
  let d := P.decoderWorkingReport node member 0 x
  let F := fun d : RegisterBasis v 42 => phasedOuterCipher π (syndromeDataKeys keys) d *
    (P.placedSyndromeFreshColumn node member π keys x * (η (memory y) * P.decoderFutureAmplitude node π decoderKeys 0 y))
  have h₁ : P.honestSyndromeDecoderInput node member memory π keys decoderKeys η x = F (S a).1 :=
    P.honestSyndromeDecoderInput_preplaced node member memory π keys decoderKeys η x
  have h₂ : (S a).1 = d := P.syndromeData_eq_decoderWorking node member x
  exact h₁.trans (congrArg F h₂)


end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
