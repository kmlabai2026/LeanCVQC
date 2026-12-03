import Theorems.Lem_QSampVerif_RSPPublicSetup
import Theorems.Lem_QSampVerif_RSPFinalRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- The source and tag phase is a concrete classical PPT verifier on its
public setup encoding. Its accepted output is the empty acknowledgment. -/
theorem uniformSourceVerifier {S : QFHEScheme} (hS : S.Efficient) :
    ∃ V : ClassicalVerifier, V.IsPPT ∧
      ∀ (p : RSPPublicSetup) [NeZero p.side], p.Valid →
      V.rounds p.encode = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ∧
      V.coinLen p.encode = rspAttemptCount p.calibration p.modes.length p.defect *
        rspAttemptCoinWidth S p.security p.depth p.bits ∧
      V.msgBound p.encode = p.messageCap ∧
      ∀ (tape : Str) (tr : List (Str × Str)),
        let raw := tr.map fun x => x.2.take p.messageCap
        V.next (V.view p.encode tape tr) =
          rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape raw ∧
        (V.output (V.view p.encode tape tr)).isSome =
          rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) tape raw := by
  obtain ⟨attach, hAttach, ha⟩ := RSPPublicSetup.runtimeInput_polytime
  obtain ⟨next, hNext, hn⟩ := rspVerifierNext_polytime hS
  obtain ⟨check, hCheck, hc⟩ := rspVerifierAccepted_polytime hS
  obtain ⟨getNumbers, hGetNumbers, hg⟩ := tupField_polytime (0 : Fin 5)
  obtain ⟨bound, hBound, hm⟩ := tupField_polytime (4 : Fin 5)
  obtain ⟨coins, hCoins, hCoin⟩ := rspSourceCoinLen_program hS
  let roundFields : Fin 3 → (Fin 6 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hFields (i : Fin 3) : HasProgram (roundFields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  obtain ⟨round, hRound, hRoundEq⟩ := reindex rspAttemptRounds_program roundFields hFields
  let count := round ∘ getNumbers
  let seedLength := coins ∘ getNumbers
  have hCount : PolyTimeComputable count := hRound.comp hGetNumbers
  have hSeedLength : PolyTimeComputable seedLength := hCoins.comp hGetNumbers
  let approved (w : Str) : Bool := (check (attach w)).foldl (fun _ _ => true) false
  have hApproved : PolyTimeComputable (fun w => [approved w]) :=
    (FiniteStateReadout.polytime (fun (_ : Bool) _ => true) (fun b => [b]) false).comp
      (hCheck.comp hAttach)
  let V : ClassicalVerifier :=
    { rounds := fun x => (count x).length
      coinLen := fun x => (seedLength x).length
      msgBound := fun x => (bound x).length
      next := next ∘ attach
      output := fun v => if approved v then some [] else none }
  refine ⟨V, ?_, ?_⟩
  · have hOpt : (fun v => encOpt (V.output v)) = fun w => [approved w] := by
      funext w
      change encOpt (if approved w then some [] else none) = _
      cases approved w <;> rfl
    refine ⟨hNext.comp hAttach, hOpt ▸ hApproved, unaryLength_polytime.comp hCount,
      unaryLength_polytime.comp hSeedLength, unaryLength_polytime.comp hBound, ?_⟩
    obtain ⟨rp, hr⟩ := hCount.output_length_polynomial
    obtain ⟨cp, hp⟩ := hSeedLength.output_length_polynomial
    obtain ⟨mp, hmp⟩ := hBound.output_length_polynomial
    refine ⟨rp+cp+mp, fun w => ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add (Nat.add_le_add (hr w) (hp w)) (hmp w)
  · intro p hSide hp
    obtain ⟨hC, hd, hdK, _, hGrid⟩ := hp
    have hGet : getNumbers p.encode = input p.numerals := hg p.fields
    have hRound' : V.rounds p.encode = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 := by
      change (round (getNumbers p.encode)).length = _
      rw [hGet, hRoundEq]
      simp [unary, RSPPublicSetup.numerals, roundFields]
    have hCoin' : V.coinLen p.encode = rspAttemptCount p.calibration p.modes.length p.defect *
        rspAttemptCoinWidth S p.security p.depth p.bits := by
      change (coins (getNumbers p.encode)).length = _
      rw [hGet,hCoin]
      simp [unary, RSPPublicSetup.numerals]
    have hBound' : V.msgBound p.encode = p.messageCap := by
      change (bound p.encode).length = _
      rw [show bound p.encode = unary p.messageCap from hm p.fields]
      simp [unary]
    refine ⟨hRound',hCoin',hBound',?_⟩
    intro tape tr
    let w := V.view p.encode tape tr
    let raw := tr.map fun x => x.2.take p.messageCap
    have hRuntime := ha V p tape tr
    have hReplies : (tr.map fun x => x.2.take (V.msgBound p.encode)) = raw := by rw [hBound']
    have hNext' : V.next w = rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw := by
      change next (attach w) = _
      rw [hRuntime, hn V p.encode tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        hC hd hdK, hReplies]
    refine ⟨hNext', ?_⟩
    let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    have hCheck' : check (attach w) = unary accepted.toNat := by
      rw [hRuntime, hc V p.encode tr p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
        hC hd hdK hGrid, hReplies]
    change (if approved w then some [] else none).isSome = accepted
    unfold approved
    rw [hCheck']
    cases accepted <;> rfl

end QSampVerif.HNTest
