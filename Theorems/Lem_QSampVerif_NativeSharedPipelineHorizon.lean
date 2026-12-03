import Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix
import Theorems.Lem_QSampVerif_NativeSharedPipelineReplay

set_option autoImplicit false
set_option maxRecDepth 7700
set_option maxHeartbeats 2600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer
open NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical

private theorem embedInstr_embed {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (g : Instr a) :
    Steane.embedInstr f (Steane.embedInstr e g) = Steane.embedInstr (e.trans f) g := by cases g <;> rfl

private theorem embedCircuit_embed {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (C : Layered a) :
    Steane.embedCircuit f (Steane.embedCircuit e C) = Steane.embedCircuit (e.trans f) C := by
  simp only [Steane.embedCircuit,List.map_map]
  apply List.map_congr_left
  intro layer _
  simp only [Function.comp_apply,List.map_map]
  exact List.map_congr_left fun g _ => embedInstr_embed e f g

private theorem flatten_embedCircuit {a b : ℕ} (e : Fin a ↪ Fin b) (C : Layered a) :
    (Steane.embedCircuit e C).flatten = C.flatten.map (Steane.embedInstr e) := by
  induction C with
  | nil => rfl
  | cons layer rest ih =>
    change layer.map (Steane.embedInstr e) ++ (Steane.embedCircuit e rest).flatten = _
    rw [ih,List.flatten_cons,List.map_append]

private theorem embedCircuit_singletonLayers {a b : ℕ} (e : Fin a ↪ Fin b) (C : Layered a) :
    Steane.embedCircuit e (singletonLayers C) = singletonLayers (Steane.embedCircuit e C) := by
  simp only [Steane.embedCircuit,singletonLayers,List.map_map]
  rw [show (List.map (List.map (Steane.embedInstr e)) C).flatten = (Steane.embedCircuit e C).flatten from rfl,
    flatten_embedCircuit,List.map_map]
  rfl

private theorem widenTwice {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (s : RoundStep a) :
    widenPipelinePrefixStep h₂ (widenPipelinePrefixStep h₁ s) = widenPipelinePrefixStep (h₁.trans h₂) s := by
  have he : (Fin.castLEEmb h₁).trans (Fin.castLEEmb h₂) = Fin.castLEEmb (h₁.trans h₂) :=
    Function.Embedding.ext fun _ => rfl
  simp only [widenPipelinePrefixStep,List.map_map,embedCircuit_embed,← Function.Embedding.coe_trans,he]

private theorem widen_remap {a b c : ℕ} (e : Fin a ↪ Fin b) (h : b ≤ c) (s : RoundStep a) :
    widenPipelinePrefixStep h (remapStep e s) = remapStep (e.trans (Fin.castLEEmb h)) s := by
  simp only [widenPipelinePrefixStep,remapStep,List.map_map,embedCircuit_singletonLayers,embedCircuit_embed,
    Function.Embedding.coe_trans]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Extending the public Eval horizon leaves every earlier command's
physical wire addresses and layers the same, up to widening the ambient
register to include the later disjoint workspace intervals. -/
theorem appendSharedPipeline_extend_horizon (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (i : ℕ) (hi : i < P.steps.length+short) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fit : first.n ≤ later.n := Nat.add_le_add_left (Nat.mul_le_mul_right (d.width A-d.data) h) P.n
    later.steps[i]? = first.steps[i]?.map (widenPipelinePrefixStep fit) := by
  intro first later fit
  let widen : RoundStep first.n → RoundStep later.n := widenPipelinePrefixStep fit
  by_cases hPrep : i < P.steps.length
  · let firstFit : P.n ≤ first.n := Nat.le_add_right ..
    let laterFit : P.n ≤ later.n := Nat.le_add_right ..
    have hLater : later.steps[i]? = P.steps[i]?.map (widenPipelinePrefixStep laterFit) :=
      appendSharedPipeline_prefix_step A P d hData long i hPrep
    have hFirst : first.steps[i]? = P.steps[i]?.map (widenPipelinePrefixStep firstFit) :=
      appendSharedPipeline_prefix_step A P d hData short i hPrep
    calc
      _ = P.steps[i]?.map (widenPipelinePrefixStep laterFit) := hLater
      _ = (P.steps[i]?.map (widenPipelinePrefixStep firstFit)).map widen := by
        cases P.steps[i]? with
        | none => rfl
        | some s => exact congrArg some (widenTwice firstFit fit s).symm
      _ = _ := congrArg (Option.map widen) hFirst.symm
  · let j : Fin short := ⟨i-P.steps.length,by omega⟩
    let k : Fin long := ⟨j.val,j.isLt.trans_le h⟩
    have hIndex : i = P.steps.length+j.val := by dsimp only [j]; omega
    have hNew : later.steps[i]? = some ((sharedPipelineAt A P d hData long k).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData long k
    have hOld : first.steps[i]? = some ((sharedPipelineAt A P d hData short j).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData short j
    let oldWires : Fin (d.width A) ↪ Fin first.n := (sharedPipelineAt A P d hData short j).wires A
    let newWires : Fin (d.width A) ↪ Fin later.n := (sharedPipelineAt A P d hData long k).wires A
    have hw : oldWires.trans (Fin.castLEEmb fit) = newWires := Function.Embedding.ext fun _ => rfl
    have hs : remapStep newWires (d.roundStep A) = widen (remapStep oldWires (d.roundStep A)) :=
      (congrArg (fun wires => remapStep wires (d.roundStep A)) hw.symm).trans (widen_remap oldWires fit _).symm
    exact hNew.trans ((congrArg some hs).trans (congrArg (Option.map widen) hOld.symm))

private theorem runFrom_ambientPrefix (P Q : Prover) (scratch : ℕ) (hWidth : Q.n = P.n+scratch)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) (start count remaining : ℕ)
    (hProgram : ∀ j, start ≤ j → j < start+count →
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep ((Nat.le_add_right P.n scratch).trans_eq hWidth.symm)))
    (history : Transcript) (ψ : QState P.n) :
    let lift (u : QState P.n) : QState Q.n := hWidth.symm ▸ appendZeroState u scratch
    runFrom (adaptiveParty next decision) Q z start (count+remaining) history (lift ψ) =
      ∑ a : Path P start count,
        let leaf := adaptivePath P next start count a history ψ
        runFrom (adaptiveParty next decision) Q z (start+count) remaining leaf.1 (lift leaf.2) := by
  rcases Q with ⟨n,steps⟩
  change n = P.n+scratch at hWidth
  subst n
  exact runFrom_adaptivePrefix_appendZero P scratch steps next decision z start count remaining hProgram history ψ

/-- A longer shared evaluator has the same literal earlier paths as the
shorter evaluator, extended by zero states on all later private work.
The remaining verifier can inspect each original chronological history. -/
theorem runFrom_appendSharedPipeline_horizon (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (start count remaining : ℕ) (hCount : start+count ≤ P.steps.length+short)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str)
    (history : Transcript) (ψ : QState (appendSharedPipeline A P d hData short).n) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fresh := (long-short)*(d.width A-d.data)
    let width : later.n = first.n+fresh := by
      change P.n+long*(d.width A-d.data) = P.n+short*(d.width A-d.data)+(long-short)*(d.width A-d.data)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel h]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u fresh
    runFrom (adaptiveParty next decision) later z start (count+remaining) history (lift ψ) =
      ∑ a : Path first start count,
        let leaf := adaptivePath first next start count a history ψ
        runFrom (adaptiveParty next decision) later z (start+count) remaining leaf.1 (lift leaf.2) := by
  intro first later fresh width lift
  exact runFrom_ambientPrefix first later fresh width next decision z start count remaining
    (fun i _ hi => appendSharedPipeline_extend_horizon A P d hData h i (hi.trans_le hCount)) history ψ

/-- Two consecutive allocations of clean trailing workspace equal one
clean allocation on the full physical prefix, with the same wire indices. -/
theorem appendZeroState_appendZeroState {n : ℕ} (ψ : QState n) (p q : ℕ) (h : n+p+q = n+(p+q)) :
    appendZeroState (appendZeroState ψ p) q = fun x =>
      appendZeroState ψ (p+q) (x ∘ (finCongr h.symm)) := by
  funext x
  let y : Qubits (n+(p+q)) := x ∘ (finCongr h.symm)
  let pre : Qubits (n+p) := x ∘ Fin.castAdd q
  have hData : pre ∘ Fin.castAdd p = y ∘ Fin.castAdd (p+q) := by
    funext i
    exact congrArg x (Fin.ext rfl)
  have hSplit : y ∘ Fin.natAdd n = (fun _ => false) ↔
      pre ∘ Fin.natAdd n = (fun _ => false) ∧ x ∘ Fin.natAdd (n+p) = (fun _ => false) := by
    have hLeft (i : Fin p) : y (Fin.natAdd n (Fin.castAdd q i)) = pre (Fin.natAdd n i) :=
      congrArg x (Fin.ext rfl)
    have hRight (i : Fin q) : y (Fin.natAdd n (Fin.natAdd p i)) = x (Fin.natAdd (n+p) i) :=
      congrArg x (Fin.ext (Nat.add_assoc n p i.val).symm)
    constructor
    · intro hz
      exact ⟨funext (fun i => (hLeft i).symm.trans (congrFun hz (Fin.castAdd q i))),
        funext (fun i => (hRight i).symm.trans (congrFun hz (Fin.natAdd p i)))⟩
    · rintro ⟨hp,hq⟩
      funext i
      exact Fin.addCases (motive := fun i => y (Fin.natAdd n i) = false)
        (fun a => (hLeft a).trans (congrFun hp a)) (fun a => (hRight a).trans (congrFun hq a)) i
  change ψ (pre ∘ Fin.castAdd p) * zeroState p (pre ∘ Fin.natAdd n) * zeroState q (x ∘ Fin.natAdd (n+p)) =
    ψ (y ∘ Fin.castAdd (p+q)) * zeroState (p+q) (y ∘ Fin.natAdd n)
  rw [hData]
  unfold zeroState
  by_cases hp : pre ∘ Fin.natAdd n = (fun _ => false)
  · by_cases hq : x ∘ Fin.natAdd (n+p) = (fun _ => false)
    · rw [if_pos hp,if_pos hq,if_pos (hSplit.2 ⟨hp,hq⟩),mul_one,mul_one]
    · rw [if_pos hp,if_neg hq,if_neg (fun he => hq (hSplit.1 he).2),mul_zero,mul_zero]
  · simp only [if_neg hp,if_neg (fun he => hp (hSplit.1 he).1),mul_zero,zero_mul]

/-- Retained workspace XORs extend by false on all as-yet unallocated
physical Eval scratch for the next protocol stage. -/
theorem appendZeroState_xorBits {n : ℕ} (ψ : QState n) (mask : Qubits n) (scratch : ℕ) :
    let enlarged : Qubits (n+scratch) := Fin.addCases mask (fun _ => false)
    appendZeroState (ψ ∘ xorBits mask) scratch = appendZeroState ψ scratch ∘ xorBits enlarged := by
  intro enlarged
  funext x
  have hData : xorBits mask (x ∘ Fin.castAdd scratch) = xorBits enlarged x ∘ Fin.castAdd scratch := by
    funext i
    change xor (x (Fin.castAdd scratch i)) (mask i) = xor (x (Fin.castAdd scratch i)) (enlarged (Fin.castAdd scratch i))
    rw [show enlarged (Fin.castAdd scratch i) = mask i from Fin.addCases_left i]
  have hScratch : xorBits enlarged x ∘ Fin.natAdd n = x ∘ Fin.natAdd n := by
    funext i
    change xor (x (Fin.natAdd n i)) (enlarged (Fin.natAdd n i)) = x (Fin.natAdd n i)
    rw [show enlarged (Fin.natAdd n i) = false from Fin.addCases_right i,Bool.xor_false]
  change ψ (xorBits mask (x ∘ Fin.castAdd scratch)) * zeroState scratch (x ∘ Fin.natAdd n) =
    ψ (xorBits enlarged x ∘ Fin.castAdd scratch) * zeroState scratch (xorBits enlarged x ∘ Fin.natAdd n)
  rw [hData,hScratch]

end QSampVerif.NativeEvalProgram
