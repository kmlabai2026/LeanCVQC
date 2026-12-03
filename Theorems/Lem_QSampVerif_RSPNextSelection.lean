import Theorems.Lem_QSampVerif_RSPCounterDecision

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic

/-- Indices of the first packet, second question, tag packet, and empty
message in the source verifier's fixed-round dispatcher. -/
def rspNextCase (attempts rounds score : ℕ) : Fin 4 :=
  if rounds < 2*attempts then
    if rounds % 2 = 0 then 0 else 1
  else if 2*attempts < rounds then 3
  else if score = 0 then 3 else 2

theorem rspNextCase_program : HasProgram (fun a : Fin 3 → ℕ => (rspNextCase (a 0) (a 1) (a 2)).val) := by
  let cutoff (a : Fin 3 → ℕ) := 2*a 0
  have hCut : HasProgram cutoff := mul (constant 2) (argument 0)
  have hRound : HasProgram (fun a : Fin 3 → ℕ => a 1) := argument 1
  let left (a : Fin 3 → ℕ) := a 1 - 2*(a 1 / 2)
  have hLeft : HasProgram left := sub hRound (mul (constant 2) (UnaryVariableDivision.div hRound (constant 2)))
  have hCases := ifLt hRound hCut
    (ifLt hLeft (constant 1) (constant 0) (constant 1))
    (ifLt hCut hRound (constant 3) (ifLt (argument 2) (constant 1) (constant 3) (constant 2)))
  convert hCases using 1
  funext a
  have hRem : left a = a 1 % 2 := by
    have he := Nat.mod_add_div (a 1) 2
    unfold left
    omega
  unfold rspNextCase
  rw [hRem]
  simp only [cutoff, Nat.lt_one_iff]
  split_ifs <;> rfl

/-- The four-way dispatch matches the original source verifier exactly. -/
theorem rspVerifierNext_select (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    let K := modes.length
    let N := rspAttemptCount C₀ K d
    let current := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) (raw.length/2)
    let packet := rspAttemptFirstPacket A (rspAttemptCoinsAt S κ L bits (raw.length/2) tape)
    let choices : Fin 4 → Str := ![packet, A.secondMessage, rspVerifierTagMessage r current, []]
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      choices (rspNextCase N raw.length (rspAttemptChecks C₀ d K current).toNat) := by
  dsimp only
  let K := modes.length
  let N := rspAttemptCount C₀ K d
  let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hCount : log.attempts = raw.length / 2 := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) (raw.length/2)
  have hRequest : rspAttemptRequest C₀ d modes log (rspAttemptCoinsAt S κ L bits (raw.length/2) tape) = A := by
    rw [show log = rspIndexedLog decode C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape)
      (fun j => (rspCompletedReplies raw).getD j ([], [])) (raw.length/2) from
      rspVerifierPrefixLog_eq_indexed S κ L bits C₀ d modes decode tape raw]
    simp only [rspAttemptRequest, A, rspIndexedRequest, rspIndexedLog, List.length_reverse, List.length_map]
  have hBefore : log.attempts < N ↔ raw.length < 2*N := by rw [hCount]; omega
  let seed (i : ℕ) := rspAttemptCoinsAt S κ L bits i tape
  change (if log.attempts < N then
    let p := seed log.attempts
    let request := rspAttemptRequest C₀ d modes log p
    if raw.length % 2 = 0 then rspAttemptFirstPacket request p else request.secondMessage
  else if raw.length = 2*N ∧ rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else []) =
    (![rspAttemptFirstPacket A (seed (raw.length/2)), A.secondMessage, rspVerifierTagMessage r log, []] : Fin 4 → Str)
      (rspNextCase N raw.length (rspAttemptChecks C₀ d K log).toNat)
  unfold rspNextCase
  by_cases h : raw.length < 2*N
  · rw [if_pos (hBefore.mpr h), if_pos h, hCount]
    change (if raw.length % 2 = 0 then
      rspAttemptFirstPacket (rspAttemptRequest C₀ d modes log (seed (raw.length/2))) (seed (raw.length/2))
      else (rspAttemptRequest C₀ d modes log (seed (raw.length/2))).secondMessage) = _
    rw [show rspAttemptRequest C₀ d modes log (seed (raw.length/2)) = A from hRequest]
    split_ifs <;> rfl
  · rw [if_neg (fun hEarly => h (hBefore.mp hEarly)), if_neg h]
    by_cases hLate : 2*N < raw.length
    · have hNot : raw.length ≠ 2*N := Nat.ne_of_gt hLate
      simp only [hLate, if_true, hNot, false_and, if_false]
      rfl
    · have he : raw.length = 2*N := by omega
      simp only [he, true_and, lt_irrefl, if_false]
      cases rspAttemptChecks C₀ d K log <;> rfl

end QSampVerif.HNTest
