import Theorems.Lem_QSampVerif_NativeSourceHighSetupCompensator
import Theorems.Lem_QSampVerif_NativeSourceScheduledClipping

set_option autoImplicit false
set_option maxRecDepth 10400
set_option maxHeartbeats 3400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

theorem nativeSourceSetupAttemptCoins_sections {rounds bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) :
    nativeSourceSetupAttemptCoins S κ L setup baseline = rspSourceSectionCoins setup (fun i => (baseline i).1) := by
  let tape : RSPMarkedTape 0 := ⟨fun _ => false,fun _ => none⟩
  exact sourceAdviceCoins_eq_sections S κ L setup tape baseline

theorem rspAttemptSetupCoins_card (rounds bits : ℕ) :
    Fintype.card (Fin rounds → RSPAttemptSetupCoins bits) = 2^(rounds*(bits+(bits+120)+tagSampleBits bits+2)) := by
  simp only [RSPAttemptSetupCoins,Qubits,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    ← pow_add,← pow_mul,Nat.mul_comm]

/-- The actual counterfactual first question fits the same output
cipher cap as the original unmodified first question. -/
theorem nativeSourceMarkedMessage_report_fit {rounds bits : ℕ} {S : QFHEScheme} {κ L packetSize data gates reports clip : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hReports : reports ≤ clip)
    (reference : Question 9) (hReference : (reference.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (x : NativeSourceHistoryInputs rounds modes.length bits) (i : Fin rounds) :
    let msg := x.message S reference C₀ d κ L modes i false
    (S.eval (packetEvaluationKey msg) sourceCircuit.code (packetCiphertext msg)).outW.length ≤ clip := by
  intro msg
  let coins := fun j => rspAttemptCoinsAt S κ L bits j x.original
  let seed := coins i.val
  let policy := x.tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i.val)
  let fresh := sampleRSPTagAxes bits (x.diagnostic i)
  let request := rspIndexedRequest C₀ d modes coins i.val
  let q := independentMarkedFirstQuestion request reference policy fresh
  let plain := q.fixedCode (Question.frameWidth 9)
  have hPlain : plain.length = Question.frameWidth 9 := by
    unfold plain q request rspIndexedRequest rspAttemptRequestAtCount
    by_cases hPrepare : rspChoosePreparation C₀ modes.length d seed.keep = true
    · rw [if_pos hPrepare]
      simp only [independentMarkedFirstQuestion,independentMarkedQuestion]
      split
      · exact hReference
      · exact sourcePrepare_code_length _
    · rw [if_neg hPrepare]
      exact sourceTest_first_code_length (sampleSourceCoins (bits+120) seed.test)
  let key := S.gen κ L (List.ofFn seed.keygen)
  let enc : Qubits (S.encCoins κ plain.length) := seed.encrypt ∘ Fin.cast (congrArg (S.encCoins κ) hPlain)
  have hEnc : List.ofFn enc = List.ofFn seed.encrypt := List.ofFn_congr (congrArg (S.encCoins κ) hPlain) _
  have hMsg : msg = independentMarkedFirstPacket request reference policy fresh seed := by
    unfold msg NativeSourceHistoryInputs.message independentMarkedStaticMessage
    simp only [Bool.toNat_false,Nat.add_zero,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_mod_right,if_true,request,policy,fresh,seed,coins]
  rw [hMsg]
  change (S.eval (packetEvaluationKey (tup [key.2,S.enc κ key.1 plain (List.ofFn seed.encrypt)]))
    sourceCircuit.code (packetCiphertext (tup [key.2,S.enc κ key.1 plain (List.ofFn seed.encrypt)]))).outW.length ≤ clip
  rw [packetEvaluationKey_tup,packetCiphertext_tup,← hEnc]
  exact (hPackets plain hPlain seed.keygen enc).2.2.2.trans hReports

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
