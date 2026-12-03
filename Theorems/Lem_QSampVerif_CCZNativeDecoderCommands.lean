import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private def decoderNativeRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; unfold cczDistillationNodeRounds; omega⟩

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

/-- The exact public decoder command, cast to the ambient wire count. -/
noncomputable def decoderCommandEval (g : Fin 11) : EvalCircuit :=
  let k := decoderNativeRound g
  let E := P.roundEval split tracks node member k
  let payload := EvalCircuit.restrictWires E (P.roundEval_wires split tracks node member k)
  ⟨ambient,payload.1,payload.2⟩

theorem decoderCommandEval_eq (g : Fin 11) : P.decoderCommandEval node member split tracks g =
    nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g) := by
  let k := decoderNativeRound g
  let F := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)
  have hK : cczDistillationRoundAt k = .decoderH g := cczDistillationRoundAt_hadamard g
  have he : P.roundEval split tracks node member k = F := by
    rw [CCZGlobalPreparationLayout.roundEval,hK]
    rfl
  have hChart := EvalCircuit.restrictWires_congr (P.roundEval_wires split tracks node member k) (show F.N = ambient from rfl) he
  unfold decoderCommandEval
  change EvalCircuit.mk ambient (EvalCircuit.restrictWires (P.roundEval split tracks node member k) _).1
    (EvalCircuit.restrictWires (P.roundEval split tracks node member k) _).2 = F
  rw [hChart]
  rfl

/-- Apply the public command and resolve its original raw report, on the
unchanged ambient wire layout used by the verifier. -/
noncomputable def decoderCommandBranch (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) : QState ambient :=
  let E := P.decoderCommandEval node member split tracks g
  fun x =>
    if nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 = raw g then
      runLayered E.circ ψ x else 0

theorem decoderCommandBranch_eq (raw : Fin 11 → BellRecord v) (g : Fin 11) (ψ : QState ambient) :
    P.decoderCommandBranch node member split tracks raw g ψ = P.decoderReadBranch node member raw g ψ := by
  funext x
  let E := P.decoderCommandEval node member split tracks g
  let F := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node member g)
  have he := P.decoderCommandEval_eq node member split tracks g
  have hPayload := EvalCircuit.restrictWires_congr (show E.N = ambient from rfl) (show F.N = ambient from rfl) he
  have hc : (show Layered ambient from E.circ) = (show Layered ambient from F.circ) := congrArg Prod.fst hPayload
  have hw : (show List (Fin ambient) from E.outW) = (show List (Fin ambient) from F.outW) := congrArg Prod.snd hPayload
  have hr : HonestSourceEval.evalReport E (2*(3*7^v)) x = HonestSourceEval.evalReport F (2*(3*7^v)) x := by
    funext j
    let a : List (Fin ambient) := E.outW
    let b : List (Fin ambient) := F.outW
    change (a[j.val]?.map x).getD false = (b[j.val]?.map x).getD false
    have h : a = b := hw
    rw [h]
  have hRaw : nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 =
      P.decoderBasisBellReport node member g x := by
    rw [hr]
    have h := congrFun (nativeBellReadEval_rawPairs (pairs := 1) (P.decoderBellPlace node member g) x) 0
    exact h
  let left : Layered ambient := E.circ
  let right : Layered ambient := F.circ
  have hCirc : left = right := hc
  change (if nativeBellRawPair (pairs := 1) (HonestSourceEval.evalReport E (2*(3*7^v)) x) 0 = raw g then
    runLayered left ψ x else 0) = (if P.decoderBasisBellReport node member g x = raw g then runLayered right ψ x else 0)
  rw [hRaw,hCirc]

/-- The product in the honest retained-output theorem consists exactly of
rounds 143 through 153 and uses their original readout words. -/
noncomputable def decoderCommandPrefix (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) : QState ambient :=
  Fin.induction ψ (fun g z => P.decoderCommandBranch node member split tracks raw g z) endAt

theorem decoderCommandPrefix_eq (raw : Fin 11 → BellRecord v) (ψ : QState ambient) (endAt : Fin 12) :
    P.decoderCommandPrefix node member split tracks raw ψ endAt = P.decoderProjectedPrefix node member raw ψ endAt := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    simp only [decoderCommandPrefix,decoderProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [P.decoderCommandBranch_eq node member split tracks raw g,ih]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
