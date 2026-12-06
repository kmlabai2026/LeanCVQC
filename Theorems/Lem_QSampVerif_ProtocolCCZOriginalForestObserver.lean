import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAdmission
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestFamilyGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Roots R → CCZPublicMembers depth) (j : Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Boundary (k : ℕ) := OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports k split tracks
private abbrev Params (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)
private abbrev Old (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node) member
private abbrev New (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node+1) member

/-- Realize the outgoing original native reader on one common genuine
boundary family. Individual actual raw paths have exactly this reader
at their surviving physical pad assignment. -/
theorem selectedObserver_exists {O : Type*} [DecidableEq O]
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (raw : Path prover (start+rank R j node*Rounds) Rounds)
    (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields prover.n) (pick : Labels → Prop)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (onNode R member j node L p raw).run.π = π)
    (hFields : ∀ p, (onNode R member j node L p raw).publicFields = F)
    (hPick : ∀ p b, (onNode R member j node L p raw).selected b ↔ pick b)
    (count remain : ℕ)
    (output : Boundary (v := v) (depth := depth) (ambient := ambient) (lam := lam) (C := C) (V := V) (x := x)
      (start := start) (gates := gates) (reports := reports) (split := split) (tracks := tracks)
      (rank R j node+1) → Transcript → Option O) :
    let k := rank R j node+1
    let clock := start+k*Rounds
    let S := Old R member j node lam C
    let T := New R member j node lam C
    let AType := OriginalCCZBoundaryRealization v depth ambient lam C V x start gates reports k split tracks
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let W (p : Params R S) := onNode R member j node L p raw
    let Admit (p : Params R S) (s : NativeCCZKeyState v) :=
      let w := W p
      w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some s ∧
        cczStateMembers (w.root.val*cczDistillationNodes depth) s.verifierState w.node = w.member w.root w.node
    let OnPath (A : AType) (fresh : TargetOriginalFreshPacket lam C → Pad (Positions v)) :=
      ∃ p, A.run = (W p).run ∧ A.layout = (W p).layout ∧ A.tape = (W p).tape ∧
        A.prior = (W p).nextTranscript ∧ fresh = L.fresh p
    (∀ (A : AType) fresh, OnPath A fresh → k*Rounds+count ≤ A.run.horizon) →
    (∀ (A B : AType) freshA freshB, OnPath A freshA → OnPath B freshB → A.run.SuffixGeometryOn B.run (k*Rounds)) →
    (∀ (A : AType) fresh, OnPath A fresh → ∀ a : Path prover clock count,
      let τ := adaptiveResourceHistory prover A.next clock count a A.prior
      A.run.stateAt split tracks start (V.msgBound x) τ = none → ∀ q, τ <+: q → output A q = none) →
    (∀ (A B : AType) (p : Params R T) (freshA freshB : TargetOriginalFreshPacket lam C → Pad (Positions v)),
      OnPath A freshA → OnPath B freshB →
      OriginalCCZBoundaryOnPad R member A p freshA → OriginalCCZBoundaryOnPad R member B p freshB →
      ∀ a : Path prover clock count,
      let τ := adaptiveResourceHistory prover A.next clock count a A.prior
      let σ := adaptiveResourceHistory prover B.next clock count a B.prior
      let scope := A.run.boundaryPadSlots k (fun j : Roots A.run =>
        cczStateMembers (j.val*cczDistillationNodes depth) A.seed.verifierState)
      ∀ s t, A.run.stateAt split tracks start (V.msgBound x) τ = some s →
        B.run.stateAt split tracks start (V.msgBound x) σ = some t →
        A.run.OriginalBoundaryAgreement B.run k scope s t →
        nativeAcceptedOutputLinear prover A.next (output A) (clock+count) remain τ =
          nativeAcceptedOutputLinear prover B.next (output B) (clock+count) remain σ) →
    ∃ read : Params R T → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ p s, Admit p s →
        let w := W p
        let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
        ∃ A : AType, OnPath A (L.fresh p) ∧ A.run = w.run ∧ A.layout = w.layout ∧ A.tape = w.tape ∧
          A.prior = w.nextTranscript ∧ A.seed = s ∧
          read (D.symm (live,(E p).2)) =
            nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior) ∧
      ((∃ p s, Admit p s) →
        ∃ T : OriginalCCZPhysicalBoundaryFamily R member k V x start gates reports split tracks lam C,
          ReplaysNode R member j node L T raw ∧ ∀ p, let A := T.witness p
            read p = nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior) := by
  intro k clock S T AType E D W Admit OnPath hLen hGeom hReject hEnd
  by_cases h : ∃ p s, Admit p s
  · obtain ⟨p₀,s₀,h₀,hm₀⟩ := h
    obtain ⟨Q,hQ⟩ := next_of_admitted R member j node L raw π F pick hUse hSyn hBell hCode hFields hPick p₀ s₀ h₀ hm₀
    let read (p : Params R T) := let A := Q.witness p
      nativeAcceptedOutputLinear prover A.next (output A) clock (count+remain) A.prior
    refine ⟨read,?_,fun _ => ⟨Q,hQ,fun _ => rfl⟩⟩
    intro p s hs
    have hm : (W p).member (W p).root = member j := witnessMember_root R member j node L p
    have hc : cczStateMembers ((W p).root.val*cczDistillationNodes depth) s.verifierState node = member j node :=
      hs.2.trans (congrArg (fun m => m node) hm)
    obtain ⟨A,hRun,hLayout,hTape,hPrior,hSeed,hPad⟩ := admitted_onNextPad R member j node L p raw s hs.1 hc
    let q := D.symm ((W p).nativeLayout.liveTreePad (W p).layout.keyDigits s ∘ node.retainedPacket (member j),(E p).2)
    let B := Q.witness q
    have hPathA : OnPath A (L.fresh p) := ⟨p,hRun,hLayout,hTape,hPrior,rfl⟩
    have hPathB : OnPath B (Q.fresh q) := hQ q
    have hGT := hGeom B A (Q.fresh q) (L.fresh p) hPathB hPathA
    have hPast : k ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
    have hAgree := Q.agreement_with_actual hPast hPad hGT
    refine ⟨A,hPathA,hRun,hLayout,hTape,hPrior,hSeed,?_⟩
    exact B.nativeContinuation_eq A hGT prover (output B) (output A) count remain (hLen B (Q.fresh q) hPathB) hAgree
      (hReject B (Q.fresh q) hPathB) (hReject A (L.fresh p) hPathA)
      (hEnd B A q (Q.fresh q) (L.fresh p) hPathB hPathA (Q.onPad q) hPad)
  · refine ⟨fun _ => 0,?_,fun hh => (h hh).elim⟩
    intro p s hs
    exact (h ⟨p,s,hs⟩).elim

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
