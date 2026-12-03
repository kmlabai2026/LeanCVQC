import Theorems.Lem_QSampVerif_RSPComputationLabelRuntime
import Theorems.Lem_QSampVerif_RSPInitialPadProjectors
import Theorems.Lem_QSampVerif_MBQCPadWord

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval
open scoped Matrix

/-- Original verifier key update after one retained source preparation. -/
def rspInitialPadKey (label : RSPComputationLabel) (x : Bool) (t : ZMod 8) : ZMod 2 × ZMod 8 :=
  match label with
  | .computational b => ((b.toNat : ZMod 2),t)
  | .equatorial u => ((x.toNat : ZMod 2),equatorPadExponent (x.toNat : ZMod 2) u)

noncomputable def RSPComputationLabel.state : RSPComputationLabel → Bool → ℂ
  | .computational b => Pi.single b 1
  | .equatorial u => equatorialState u

noncomputable def RSPComputationLabel.unpadded : RSPComputationLabel → Bool → ℂ
  | .computational _ => Pi.single false 1
  | .equatorial _ => equatorialState 0

/-- The literal X/T keys represent the same prepared computation qubit. -/
theorem rspInitialPadKey_state (label : RSPComputationLabel) (x : Bool) (t : ZMod 8) :
    let key := rspInitialPadKey label x t
    ∃ z : ℂ, ‖z‖ = 1 ∧ padXT key.1 key.2 *ᵥ label.unpadded = z • label.state := by
  cases label with
  | computational b =>
    refine ⟨1,norm_one,?_⟩
    simpa only [rspInitialPadKey, RSPComputationLabel.unpadded,RSPComputationLabel.state,one_smul] using
      rspComputationalPad_state b t
  | equatorial u => exact padXT_apply_equator (x.toNat : ZMod 2) u

/-- A four-bit fixed seed supplies an independent bit and a uniform phase
word. One field is used for each of the two source preparation modes. -/
def rspInitialPadKeyOfCoins (label : RSPComputationLabel) (seed : Qubits 4) : ZMod 2 × ZMod 8 :=
  rspInitialPadKey label (seed 0) (ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail seed)))

private def decodeLabel (raw : Str) : RSPComputationLabel :=
  if raw.getD 0 false then .equatorial (raw.tail.length : ZMod 8) else .computational (raw.getD 1 false)

private theorem decodeLabel_encode (label : RSPComputationLabel) : decodeLabel label.encode = label := by
  cases label with
  | computational b => rfl
  | equatorial u =>
    change RSPComputationLabel.equatorial (((unary u.val).length : ℕ) : ZMod 8) = _
    simp only [unary,List.length_replicate,ZMod.natCast_zmod_val]

private def evaluateKey (w : Str) : Str :=
  let label := decodeLabel (packetEvaluationKey w)
  let seed : Qubits 4 := fun j => (packetCiphertext w).getD j.val false
  MBQCPadWord.word (rspInitialPadKeyOfCoins label seed)

/-- Compute the original X/T key code from the retained source label and
four fresh private coins. The code applies to either preparation mode. -/
theorem rspInitialPadKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (label : RSPComputationLabel) (seed : Qubits 4),
      f (tup [label.encode,List.ofFn seed]) = MBQCPadWord.word (rspInitialPadKeyOfCoins label seed) := by
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 26 evaluateKey
  refine ⟨f,hf,?_⟩
  intro label seed
  have hLen : label.encode.length ≤ 8 := by
    cases label with
    | computational _ =>
      change 2 ≤ 8
      decide
    | equatorial u =>
      have hu : u.val < 8 := ZMod.val_lt u
      simp only [RSPComputationLabel.encode,List.length_cons,unary,List.length_replicate]
      omega
  have hPacked : (tup [label.encode,List.ofFn seed]).length ≤ 26 := by
    simp only [tup,List.flatMap_cons,List.flatMap_nil,List.length_append,selfDelim_length,
      List.length_ofFn,List.length_nil]
    omega
  rw [hs _ hPacked]
  simp only [evaluateKey,packetEvaluationKey_tup,packetCiphertext_tup,decodeLabel_encode]
  have hRead : (fun i : Fin 4 => (List.ofFn seed).getD i.val false) = seed := by
    funext i
    have hi : i.val < (List.ofFn seed).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
  rw [hRead]

end QSampVerif.HNTest
