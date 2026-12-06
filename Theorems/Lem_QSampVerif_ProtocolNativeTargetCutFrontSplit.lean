import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

/-- The guarded continuation first propagates the exact physical
density to the front boundary, then evaluates the same continuation
starting at that boundary. Both guards still see the complete history. -/
theorem protocolNativeTargetCutOutput_frontSplit {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    let count := front.rounds x-start
    let next tr := (V.next (V.view x tape tr)).take (V.msgBound x)
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o =
      ∑ a : Path P start count,
        let row := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x) row decode (K * ρ * Kᴴ) o := by
  intro x count next
  simp only [protocolNativeTargetCutOutput_apply,ProtocolNativeTargetCutPath]
  change (∑ path : Path P start count × Path P (front.rounds x) (prior.rounds x-front.rounds x), _) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let A := Path P (front.rounds x) (front.rounds x-front.rounds x)
  let B := Path P (front.rounds x) (prior.rounds x-front.rounds x)
  let unit : A ≃ Unit := Equiv.cast (congrArg (Path P (front.rounds x)) (Nat.sub_self (front.rounds x)))
  let _ : Unique A := ⟨⟨unit.symm ()⟩,fun x => unit.injective (Subsingleton.elim _ _)⟩
  let value (initial : Transcript) (ϱ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (s : ℕ)
      (p : ProtocolNativeTargetCutPath front prior P lam C s) :=
    let row := protocolNativeTargetCutTransfer front prior V P lam C tape s initial ϱ p
    nativeAcceptedOutput P next (fun tr => (V.output (V.view x tape tr)).bind decode)
      (prior.rounds x) (targetReadRounds lam C).length row.1 row.2 o
  let first := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  change (∑ q : B, value history ρ start (a,q)) = ∑ q : A × B, value first (K * ρ * Kᴴ) (front.rounds x) q
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_unique (ι := A)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hZero : front.rounds x-front.rounds x = 0 := Nat.sub_self _
  have hPath (s count : ℕ) (h : count = 0) (p : Path P s count) :
      adaptiveResourceHistory P next s count p first = first ∧ adaptivePathKraus P next s count p first = 1 := by
    subst count
    simp only [adaptiveResourceHistory,adaptiveRecords,List.map_nil,List.append_nil,adaptivePathKraus,and_self]
  obtain ⟨hHist,hK⟩ := hPath (front.rounds x) _ hZero (default : A)
  unfold value protocolNativeTargetCutTransfer
  dsimp only
  rw [hHist,hK,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

/-- Rejection at the actual front boundary annihilates every later
literal output for each incoming signed density. -/
theorem protocolNativeTargetCutOutput_frontRejected {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (history : Transcript) (decode : Str → Option O) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (o : O) (hReject : (front.output (front.view (commonInput lam C) tape history)).isSome = false) :
    protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds (commonInput lam C)) history decode ρ o = 0 := by
  let x := commonInput lam C
  let next tr := (V.next (V.view x tape tr)).take (V.msgBound x)
  let start := front.rounds x
  have hEmpty (count : ℕ) (h : count = 0) (a : Path P start count) :
      adaptiveResourceHistory P next start count a history = history := by
    subst count
    simp only [adaptiveResourceHistory,adaptiveRecords,List.map_nil,List.append_nil]
  have he (a : Path P start (start-start)) : adaptiveResourceHistory P next start (start-start) a history = history :=
    hEmpty _ (Nat.sub_self _) a
  let weight (i : O) : ℝ := if i = o then 1 else 0
  change (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace = 0
  have hEffect : protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight = 0 := by
    unfold protocolNativeWeightedTargetCuts
    apply Finset.sum_eq_zero
    intro a _
    change (if (front.output (front.view x tape (adaptiveResourceHistory P next start (start-start) a history))).isSome
      then _ else 0) = 0
    rw [he a,hReject]
    rfl
  rw [hEffect,Matrix.zero_mul,Matrix.trace_zero]

end

end QSampVerif.HNTest.NativeMeasurement
