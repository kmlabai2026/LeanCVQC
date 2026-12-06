import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports past : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports past split tracks)

private theorem recordedNode_cast_rank (P : Prover) (next : Transcript → Str) (start p q : ℕ) (h : p = q)
    (a : Path P (start+p*Rounds) Rounds) (prior : Transcript) :
    adaptiveRecords P next (start+q*Rounds) Rounds (h ▸ a) prior =
      adaptiveRecords P next (start+p*Rounds) Rounds a prior := by
  cases h
  rfl

/-- Advance the actual native accepted output through one original
node and partition its original raw reply by the one disclosed physical
selection. The supplied linear observer agrees on every admitted branch. -/
theorem nativeAcceptedOutput_node {O : Type*} [DecidableEq O]
    (P : Prover) (out : Transcript → Option O) (remain : ℕ) (ψ : QState P.n)
    (j : Roots w.run) (node : CCZTreeNode depth)
    (hPast : (w.run.literalForestNodeEquiv (j,node)).val = past)
    (member : Pick → Roots w.run → CCZPublicMembers depth)
    (hMembers : ∀ a i n, (w.run.literalForestNodeEquiv (i,n)).val < past → w.member i n = member a i n)
    (hSelected : ∀ a, member a j node = a)
    (read : Path P (start+past*Rounds) Rounds → Pick → RegisterKeys v 3 →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let clock := start+past*Rounds
    let next (t : Transcript) := (V.next (V.view x w.tape t)).take (V.msgBound x)
    let first := j.val*cczDistillationNodes depth
    let L := w.run.originalCCZReplayBlock w.layout w.jobs j
    let state := w.run.stateAt split tracks start (V.msgBound x)
    (∀ a : Path P clock Rounds,
      let τ := adaptiveResourceHistory P next clock Rounds a w.prior
      state τ = none → ∀ s, τ <+: s → out s = none) →
    (∀ a : Path P clock Rounds,
      let τ := adaptiveResourceHistory P next clock Rounds a w.prior
      ∀ s, state τ = some s →
        let chosen := cczStateMembers first s.verifierState node
        let live := L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member chosen j)
        read a chosen live = nativeAcceptedOutputLinear P next out (clock+Rounds) remain τ) →
    nativeAcceptedOutputLinear P next out clock (Rounds+remain) w.prior (amplitudeDensity ψ) =
      ∑ a : Path P clock Rounds, ∑ m : Pick, (w.onNode P j node hPast (member m) (hMembers m) a).readout ψ (read a m) := by
  intro clock next first L state hReject hRead
  funext o
  have hStop (a : Path P clock Rounds) :
      let τ := adaptiveResourceHistory P next clock Rounds a w.prior
      (state τ).isSome = false → ∀ s, τ <+: s → out s = none := by
    intro τ h
    apply hReject a
    cases hs : state τ <;> simp [hs] at h ⊢
  simp only [Finset.sum_apply]
  rw [show nativeAcceptedOutputLinear P next out clock (Rounds+remain) w.prior (amplitudeDensity ψ) o =
    nativeAcceptedOutput P next out clock (Rounds+remain) w.prior (amplitudeDensity ψ) o from rfl]
  rw [nativeAcceptedOutput_resourceCut P next out (fun t => (state t).isSome) clock Rounds remain w.prior hStop]
  apply Finset.sum_congr rfl
  intro a _
  let τ := adaptiveResourceHistory P next clock Rounds a w.prior
  let K := adaptivePathKraus P next clock Rounds a w.prior
  let D := amplitudeDensity ((adaptiveRecords P next clock Rounds a w.prior).foldl replayRecord ψ)
  have hDensity : K * amplitudeDensity ψ * Kᴴ = D := by
    rw [← syndromeDecoderDensity_mulVec,adaptivePathKraus_apply,adaptivePath_eq_replay]
  let front (m : Pick) := w.onNode P j node hPast (member m) (hMembers m) a
  have hCell (m : Pick) : (front m).readout ψ (read a m) =
      (state τ).elim 0 (fun s =>
        if cczStateMembers first s.verifierState node = m then
          read a m (L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member m j)) D else 0) := by
    unfold OriginalCCZNodeRealization.readout
    let rank := (w.run.literalForestNodeEquiv (j,node)).val
    let raw : Path P (start+rank*Rounds) Rounds := (show past = rank from hPast.symm) ▸ a
    let records := adaptiveRecords P next (start+rank*Rounds) Rounds raw w.prior
    let hist := adaptiveResourceHistory P next (start+rank*Rounds) Rounds raw w.prior
    change (state hist).elim 0 (fun s => if cczStateMembers first s.verifierState node = member m j node
      then read a m (L.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member m j))
        (amplitudeDensity (records.foldl replayRecord ψ)) else 0) = _
    have hRecords : records = adaptiveRecords P next clock Rounds a w.prior :=
      recordedNode_cast_rank P next start past rank hPast.symm a w.prior
    have hHistory : hist = τ := by
      change w.prior ++ records.map Prod.snd = w.prior ++ (adaptiveRecords P next clock Rounds a w.prior).map Prod.snd
      rw [hRecords]
    rw [hRecords,hHistory]
    rw [hSelected]
  change (if (state τ).isSome then nativeAcceptedOutput P next out (clock+Rounds) remain τ (K * amplitudeDensity ψ * Kᴴ) o else 0) =
    ∑ m : Pick, ((front m).readout ψ (read a m)) o
  simp only [hDensity,hCell]
  cases hs : state τ with
  | none => simp only [Option.isSome_none,Bool.false_eq_true,if_false,Option.elim_none,Pi.zero_apply,Finset.sum_const_zero]
  | some s =>
    let z := cczStateMembers first s.verifierState node
    simp only [Option.isSome_some,if_true,Option.elim_some]
    rw [Finset.sum_eq_single z]
    · simp only [z]
      exact congrArg (fun L : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) => L D o) (hRead a s hs).symm
    · intro m _ hm
      change (if z = m then _ else (0 : O → ℂ)) o = 0
      rw [if_neg hm.symm]
      rfl
    · simp

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization
