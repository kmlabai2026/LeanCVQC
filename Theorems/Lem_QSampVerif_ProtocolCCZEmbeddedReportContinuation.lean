import Theorems.Lem_QSampVerif_ProtocolOriginalCCZReportContinuation
import Theorems.Lem_QSampVerif_ProtocolCCZPaddedForestReports

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram RealCompilerLayout TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin

/-- A native strict report family can be supplied in its original raw
format. The shared interpreter sees the uniquely embedded padded words. -/
theorem runFrom_originalCCZThenTarget_byEmbeddedReports {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V beforeCCZ prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    {offset bank retained seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hActor : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript) {A : Type} [Fintype A] :
    let x := commonInput lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let short := protocolFourAndGadgetRounds lam C
    let count := protocolCCZDistillationRounds lam C
    let rounds := protocolThroughTargetRounds lam C
    let P := (Pprep lam C).appendDisclosure
    let bounds := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline M.toTM2ComputableAux P bounds rfl rounds
    let d := bounds.width M.toTM2ComputableAux-P.n
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    (Pprep lam C).steps.length = front.rounds x →
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    past.length = front.rounds x+1+short →
    ∀ (ψ : QState P.n) (carried : Qubits Q.n) (render : A ↪ (Fin count → Qubits reports))
      (valid : A → Prop) (weight : A → ℝ),
    (∀ j : Fin Q.n, j.val < P.n ∨ P.n+short*d ≤ j.val → carried j = false) →
    (∀ a, valid a → ∃ record : Fin count → SharedEvalRecord P.n gates reports,
      let successor := (List.ofFn record).foldl sharedEvalCoreStep ψ
      (∀ j, (record j).reply = render a j) ∧
      (∀ tr, past <+: tr → tr.length = past.length+count →
        (∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (render a j))) →
        (∀ j : Fin count, next (tr.take (past.length+j.val)) = evalProgram P.n gates reports (record j).circuit (record j).dataFits) ∧
        OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr successor) ∧
      bornWeight successor = weight a) →
    (∑ raw, if valid raw then weight raw else 0) = bornWeight ψ →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample
      (P.steps.length+short) (count+(targetReadRounds lam C).length) past
      (appendZeroState ψ (rounds*d) ∘ xorBits carried) = bornWeight ψ * compiledTargetLaw lam C sample := by
  classical
  intro x gates reports short count rounds P bounds Q d next answer hPrep hClock hPast ψ carried render valid weight
    hCarry hBranch hTotal sample
  let good (a : A) (record : Fin count → SharedEvalRecord P.n gates reports) : Prop :=
    let successor := (List.ofFn record).foldl sharedEvalCoreStep ψ
    (∀ j, (record j).reply = render a j) ∧
    (∀ tr, past <+: tr → tr.length = past.length+count →
      (∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (render a j))) →
      (∀ j : Fin count, next (tr.take (past.length+j.val)) = evalProgram P.n gates reports (record j).circuit (record j).dataFits) ∧
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape tr successor) ∧
    bornWeight successor = weight a
  let strict (p : Fin count → Qubits reports) := ∃ a, render a = p ∧ valid a
  let read (p : Fin count → Qubits reports) : Fin count → SharedEvalRecord P.n gates reports :=
    if h : strict p then (hBranch h.choose h.choose_spec.2).choose
    else fun _ => ⟨dummyEval,Nat.zero_le _,Nat.zero_le _,0⟩
  have hRead (p : Fin count → Qubits reports) (hp : strict p) : good hp.choose (read p) := by
    unfold read
    rw [dif_pos hp]
    exact (hBranch hp.choose hp.choose_spec.2).choose_spec
  apply runFrom_originalCCZThenTarget M (front := front) Pprep hActor hDecoder lam C tape past hPrep hClock hPast
    ψ carried strict read hCarry _ _ _ sample
  · intro p hp tr hPrefix hLength hWords j
    have h := hRead p hp
    have hOriginal := h.2.1 tr hPrefix hLength (by rw [hp.choose_spec.1]; exact hWords)
    exact ⟨(h.1 j).trans (congrFun hp.choose_spec.1 j),hOriginal.1 j⟩
  · intro p hp tr hPrefix hLength hWords
    exact ((hRead p hp).2.1 tr hPrefix hLength (by rw [hp.choose_spec.1]; exact hWords)).2
  · let ok (a : A) (_ : Unit) := valid a
    have hPad := nativePaddedUse_sum ok render (fun a _ => weight a)
    refine Eq.trans ?_ (Eq.trans hPad (Eq.trans ?_ hTotal))
    · apply Finset.sum_congr rfl
      intro p _
      by_cases h : strict p
      · let e : ∃ a, render a = p ∧ ∃ s, ok a s := ⟨h.choose,h.choose_spec.1,(),h.choose_spec.2⟩
        rw [if_pos h,dif_pos e]
        exact (hRead p h).2.2.trans (congrArg weight (render.injective (h.choose_spec.1.trans e.choose_spec.1.symm)))
      · have e : ¬ ∃ a, render a = p ∧ ∃ s, ok a s := fun e => h ⟨e.choose,e.choose_spec.1,e.choose_spec.2.choose_spec⟩
        rw [if_neg h,dif_neg e]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : valid a
      · rw [if_pos h,dif_pos (show ∃ s, ok a s from ⟨(),h⟩)]
      · rw [if_neg h,dif_neg (show ¬ ∃ s, ok a s from fun e => h e.choose_spec)]

end QSampVerif.HNTest.NativeMeasurement
