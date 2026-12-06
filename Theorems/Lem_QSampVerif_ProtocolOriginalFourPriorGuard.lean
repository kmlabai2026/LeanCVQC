import Theorems.Lem_QSampVerif_ProtocolCCZNativePair
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSuffix

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- A passing original front and CCZ verdict imply the literal
decoration verdict, including transcripts at an earlier clock. -/
theorem protocolAcceptedPrior_passesDecoration
    {front beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript) :
    let x := commonInput lam C
    let cut := front.rounds x
    let mid := beforeCCZ.rounds x
    let finish := prior.rounds x
    finish = cut+1+protocolThroughCCZRounds lam C →
    (front.output (front.view x tape (tr.take cut))).isSome = true →
    (prior.output (prior.view x tape (tr.take finish))).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (tr.take mid))).isSome = true := by
  intro x cut mid finish hFinish hFront hPrior
  have hMid : mid = cut+1+protocolFourAndGadgetRounds lam C := hCCZ.2.2.2.1 lam C
  have hCutMid : cut ≤ mid := by rw [hMid]; omega
  have hMidFinish : mid ≤ finish := by rw [hMid,hFinish,protocolThroughCCZRounds]; omega
  by_cases hFit : cut ≤ tr.length
  · have hLen : (tr.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hFit]
    obtain ⟨R,_,_,_,hReplay⟩ := hCCZ.2.1 lam C tape (tr.take cut) hLen hFront
    have hCut : (tr.take finish).take cut = tr.take cut := by
      rw [List.take_take,Nat.min_eq_left (hCutMid.trans hMidFinish)]
    have hTake : (tr.take finish).take mid = tr.take mid := by
      rw [List.take_take,Nat.min_eq_left hMidFinish]
    have hVerdict := (hReplay (tr.take finish) hCut).2.2.1
    change prior.output (prior.view x tape (tr.take finish)) =
      (if (beforeCCZ.output (beforeCCZ.view x tape ((tr.take finish).take mid))).isSome then _ else none) at hVerdict
    rw [hTake] at hVerdict
    cases he : (beforeCCZ.output (beforeCCZ.view x tape (tr.take mid))).isSome
    · simp only [he,Bool.false_eq_true,if_false] at hVerdict
      rw [hVerdict] at hPrior
      contradiction
    · rfl
  · have hShort : tr.length ≤ mid := (Nat.le_of_not_ge hFit).trans hCutMid
    have hCompleted : min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C) = 0 := by
      rw [Nat.sub_eq_zero_of_le ((Nat.le_of_not_ge hFit).trans (Nat.le_succ _)),Nat.zero_min]
    have hState := (hFour lam C tape tr (fun _ => true) (by
      intro i hi
      change i < min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C) at hi
      rw [hCompleted] at hi
      omega)).2
    change beforeCCZ.output (beforeCCZ.view x tape tr) =
      (if (front.output (front.view x tape (tr.take cut))).isSome &&
        ((List.range (min (tr.length-(cut+1)) (protocolFourAndGadgetRounds lam C))).map (fun _ => true)).all id
      then some [] else none) at hState
    rw [List.take_of_length_le hShort,hState,hFront,hCompleted]
    rfl

end QSampVerif.HNTest.NativeMeasurement
