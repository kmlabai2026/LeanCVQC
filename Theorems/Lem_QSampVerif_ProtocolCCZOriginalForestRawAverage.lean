import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPublicChoice
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryContinuation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Pick := Fin 14 → Fin 3 → Bool

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth)
variable (j : Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev clock (start : ℕ) := start+rank R j node*Rounds
private abbrev OldPads (lam : ℕ) (C : TargetCircuit) :=
  R.originalCCZForestSlots lam C (rank R j node) member → Pad (Positions v)
private abbrev ChoicePads (lam : ℕ) (C : TargetCircuit) (m : Pick) :=
  R.originalCCZForestSlots lam C (rank R j node) (currentMember R member j node m) → Pad (Positions v)

variable (B : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)

/-- The exact original predecessor with the newly disclosed member
filled in. Its occupied pad coordinates are still the same uniform tape. -/
def selectedFamily (m : Pick) :
    OriginalCCZPhysicalBoundaryFamily R (currentMember R member j node m) (rank R j node)
      V x start gates reports split tracks lam C :=
  B.withMember R member (currentMember R member j node m) (currentMember_past R member j node m)

def selectedPadEquiv (lam : ℕ) (C : TargetCircuit) (m : Pick) :
    OldPads R member j node lam C ≃ ChoicePads R member j node lam C m :=
  memberPadEquiv (lam := lam) (C := C) R member (currentMember R member j node m) (currentMember_past R member j node m)

theorem selectedFamily_witness (m : Pick) (p : OldPads R member j node lam C) :
    (selectedFamily R member j node B m).witness (selectedPadEquiv R member j node lam C m p) = B.witness p :=
  B.withMember_witness R member (currentMember R member j node m) (currentMember_past R member j node m) p

private theorem selectedFamily_node_eq {P : Prover}
    (m : Pick) (p : OldPads R member j node lam C) (a : Path P (clock R j node start) Rounds) :
    let chosen := currentMember R member j node m
    let W := B.witness p
    let hJobs := B.originalJobs.trans W.jobs.symm
    let e := R.originalCCZRootIndexEquiv W.run hJobs
    let hRank := R.literalForestNodeEquiv_of_jobs W.run hJobs j node
    ∀ hMem : ∀ i n, (W.run.literalForestNodeEquiv (i,n)).val < rank R j node → W.member i n = chosen (e.symm i) n,
    onNode R chosen j node (selectedFamily R member j node B m) (selectedPadEquiv R member j node lam C m p) a =
      W.onNode P (e j) node hRank (chosen ∘ e.symm) hMem a := by
  intro chosen W hJobs e hRank hMem
  rfl

set_option linter.style.haveILetI false in
/-- The actual original 154-round chronology partitions the occupied
pad average by raw path and disclosed physical member. Each resulting
cell is read on the same family as the exact selected-node pad expansion. -/
theorem nativeReadout_average_node {O : Type*} [DecidableEq O]
    (P : Prover) (output : OldPads R member j node lam C → Transcript → Option O)
    (remain : ℕ) (ψ : OldPads R member j node lam C → QState P.n)
    (read : Path P (clock R j node start) Rounds → (m : Pick) → ChoicePads R member j node lam C m → RegisterKeys v 3 →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let S := OldPads R member j node lam C
    let clock := clock R j node start
    let W (p : S) := B.witness p
    letI : Fintype S := Fintype.ofFinite _
    letI (m : Pick) : Fintype (ChoicePads R member j node lam C m) := Fintype.ofFinite _
    (∀ p (a : Path P clock Rounds),
      let τ := adaptiveResourceHistory P (W p).next clock Rounds a (W p).prior
      (W p).run.stateAt split tracks start (V.msgBound x) τ = none →
        ∀ t, τ <+: t → output p t = none) →
    (∀ p (a : Path P clock Rounds) s,
      let w := W p
      let τ := adaptiveResourceHistory P w.next clock Rounds a w.prior
      let hJobs := B.originalJobs.trans w.jobs.symm
      let e := R.originalCCZRootIndexEquiv w.run hJobs
      let j' := e j
      let m := cczStateMembers (j'.val*cczDistillationNodes depth) s.verifierState node
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs j').liveTreePad w.layout.keyDigits s ∘ node.retainedPacket
        (currentMember R member j node m j)
      w.run.stateAt split tracks start (V.msgBound x) τ = some s →
      read a m (selectedPadEquiv R member j node lam C m p) live =
        nativeAcceptedOutputLinear P w.next (output p) (clock+Rounds) remain τ) →
    (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
      nativeAcceptedOutputLinear P (W p).next (output p) clock (Rounds+remain) (W p).prior (amplitudeDensity (ψ p)) =
      ∑ a : Path P clock Rounds, ∑ m : Pick,
        (Fintype.card (ChoicePads R member j node lam C m) : ℂ)⁻¹ • ∑ q : ChoicePads R member j node lam C m,
          (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m) q a).readout
            (ψ ((selectedPadEquiv R member j node lam C m).symm q)) (read a m q) := by
  intro S k W hReject hRead
  letI : Fintype S := Fintype.ofFinite _
  letI (m : Pick) : Fintype (ChoicePads R member j node lam C m) := Fintype.ofFinite _
  have hRow (p : S) :
      nativeAcceptedOutputLinear P (W p).next (output p) k (Rounds+remain) (W p).prior (amplitudeDensity (ψ p)) =
      ∑ a : Path P k Rounds, ∑ m : Pick,
        (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m)
          (selectedPadEquiv R member j node lam C m p) a).readout
            (ψ p) (read a m (selectedPadEquiv R member j node lam C m p)) := by
    let w := W p
    let e := R.originalCCZRootIndexEquiv w.run (B.originalJobs.trans w.jobs.symm)
    let nmem (m : Pick) := currentMember R member j node m ∘ e.symm
    have hRank := R.literalForestNodeEquiv_of_jobs w.run (B.originalJobs.trans w.jobs.symm) j node
    have hMem (m : Pick) (i : Roots w.run) (n : CCZTreeNode depth)
        (h : (w.run.literalForestNodeEquiv (i,n)).val < rank R j node) : w.member i n = nmem m i n := by
      obtain ⟨j',rfl⟩ := e.surjective i
      have he := R.literalForestNodeEquiv_of_jobs w.run (B.originalJobs.trans w.jobs.symm) j' n
      have hja : (R.literalForestNodeEquiv (j',n)).val < rank R j node := he ▸ h
      have hm := (B.selected p j' n hja).trans (currentMember_past R member j node m j' n hja)
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using hm
    have hChosen (m : Pick) : nmem m (e j) node = m := by
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using currentMember_at R member j node m
    have hAfter (a : Path P k Rounds) (s : NativeCCZKeyState v)
        (hs : w.run.stateAt split tracks start (V.msgBound x)
          (adaptiveResourceHistory P w.next k Rounds a w.prior) = some s) :
        let m := cczStateMembers ((e j).val*cczDistillationNodes depth) s.verifierState node
        let live := (w.run.originalCCZReplayBlock w.layout w.jobs (e j)).liveTreePad w.layout.keyDigits s ∘ node.retainedPacket
          (nmem m (e j))
        read a m (selectedPadEquiv R member j node lam C m p) live =
          nativeAcceptedOutputLinear P w.next (output p) (k+Rounds) remain
            (adaptiveResourceHistory P w.next k Rounds a w.prior) := by
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using hRead p a s hs
    have h := w.nativeAcceptedOutput_node P (output p) remain (ψ p) (e j) node hRank nmem hMem hChosen
      (fun a m l => read a m (selectedPadEquiv R member j node lam C m p) l) (hReject p) hAfter
    refine h.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      congrArg (fun nodeReplay => nodeReplay.readout (ψ p) (read a m (selectedPadEquiv R member j node lam C m p)))
        (selectedFamily_node_eq R member j node B m p a (hMem m)).symm
  simp only [hRow]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  let e := selectedPadEquiv R member j node lam C m
  rw [← Fintype.card_congr e]
  apply congrArg ((_ : ℂ) • ·)
  let term (q : ChoicePads R member j node lam C m) :=
    (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m) q a).readout
      (ψ (e.symm q)) (read a m q)
  have hSum := Equiv.sum_comp e term
  refine Eq.trans ?_ hSum
  apply Finset.sum_congr rfl
  intro p _
  simp only [term,e.symm_apply_apply]
  rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
