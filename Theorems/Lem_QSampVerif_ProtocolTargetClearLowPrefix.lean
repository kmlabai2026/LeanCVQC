import Theorems.Lem_QSampVerif_ProtocolTargetClearCCZStep
import Theorems.Lem_QSampVerif_ProtocolTargetClearHadamardHandoff
import Theorems.Lem_QSampVerif_ProtocolTargetFirstHighPacket

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)
private abbrev Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

theorem nativeMeasuredWord_inverse_shift {a d : ℕ} (e : a = d) (x : NativeMeasuredWord a) (p : Label a) :
    (Equiv.cast (congrArg NativeMeasuredWord e.symm))
      (Equiv.cast (congrArg NativeMeasuredWord e) x + (Equiv.cast (congrArg Label e) p).1) = x+p.1 := by
  cases e
  rfl

theorem targetRoundLowWeight_reindex {v : ℕ} {r s : Option TargetReadRound}
    (e : r = s) (p : Label (targetRoundPadWidth v r)) :
    targetRoundLowWeight v r p → targetRoundLowWeight v s
      (Equiv.cast (congrArg (Label ∘ targetRoundPadWidth v) e) p) := by
  cases e
  exact id

theorem targetRoundNativeAccept_reindex {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    {r s : Option TargetReadRound} (e : r = s) (word : NativeMeasuredWord (targetRoundPadWidth v r)) :
    word ∈ targetRoundNativeAccept π b output r →
      Equiv.cast (congrArg (NativeMeasuredWord ∘ targetRoundPadWidth v) e) word ∈ targetRoundNativeAccept π b output s := by
  cases e
  exact id

private theorem clearTimeline_boundaryOfClock {B : ℕ → Type} {A : Type} (flow : ∀ j, B j → ℂ)
    {j k : ℕ} (e : j = k) (chart : B j = A) (state : A → ℂ)
    (h : flow k = state ∘ Equiv.cast ((congrArg B e.symm).trans chart)) :
    flow j = state ∘ Equiv.cast chart := by
  cases e
  exact h

/-- On every prefix of the original whole-gate schedule containing
only compatible low-weight checked rows, the carried clear state has
the compiled logical amplitude and the same unopened source resources. -/
theorem targetClearTimeline_lowPrefix {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, Label (targetReadPadWidth v lam C j)) (y : ∀ j, Word v lam C j)
    (idx : ℕ) (hIdx : idx ≤ Last lam C)
    (hY : ∀ j, j < targetReadGateStart lam C idx →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (hLow : ∀ j, j < targetReadGateStart lam C idx → targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j)) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let w (j : ℕ) := y j+(q j).1
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let flow := loadedClearTimeline U w ψ₀
    ∃ ξ : targetGatePastBasis v lam C R idx → ℂ,
      flow (targetReadGateStart lam C idx) = targetClearGateState v lam C orders idx ξ ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks idx hIdx) := by
  intro B selected U w ψ₀ flow
  induction idx with
  | zero => exact ⟨ξ₀,rfl⟩
  | succ n ih =>
    let i : Fin (Last lam C) := ⟨n,hIdx⟩
    let k := targetReadGateStart lam C i.val
    let k' := targetReadGateStart lam C (i.val+1)
    let chart := targetChronologicalBasis_boundary v lam C R hOut split tracks (i.val+1) i.isLt
    have hStart := targetReadGateStart_mono lam C (Nat.le_succ n)
    obtain ⟨ξ,hBoundary⟩ := ih (Nat.le_of_succ_le hIdx)
      (fun j hj => hY j (hj.trans_le hStart))
      (fun j hj => hLow j (hj.trans_le hStart))
    cases hGate : (compiledTargetWord lam C)[i] with
    | h wire =>
      let wLen := 1*(3*7^v+3*7^v)
      have hDesc := targetReadRound_hadamard lam C i wire hGate
      let e : targetReadPadWidth v lam C k = wLen := congrArg (targetRoundPadWidth v) hDesc
      let f := Equiv.cast (congrArg NativeMeasuredWord e)
      let Y := f (y k)
      let Q := Equiv.cast (congrArg Label e) (q k)
      have hClock : k' = k+1 := targetChronologicalHadamardSucc i wire hGate
      have hHere : k < k' := by rw [hClock]; exact Nat.lt_succ_self _
      have hY₁ := targetRoundNativeAccept_reindex π b output hDesc (y k) (hY k hHere)
      change Y ∈ targetRoundNativeAccept π b output (some (.hadamard i.val)) at hY₁
      rw [targetRoundNativeAccept,dif_pos i.isLt] at hY₁
      have hP := targetRoundLowWeight_reindex hDesc (q k) (hLow k hHere)
      change targetRoundLowWeight v (some (.hadamard i.val)) Q at hP
      have hQ : nativeUseGroupLowWeight v (.hadamard 0) Q :=
        (targetRoundLowWeight_iff_group v (.hadamard i.val) Q).mp hP
      have h := (targetClearGateState_hadamardStep R hOut π split tracks b selected orders i wire hGate ξ Q Y hY₁).1 hQ
      obtain ⟨scalar,hNext⟩ := h
      let θ (r : targetGatePastBasis v lam C R (i.val+1)) := scalar * ξ r.2
      let endChart : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) :=
        Equiv.cast ((congrArg B hClock.symm).trans chart)
      have hWord : Equiv.cast (congrArg NativeMeasuredWord e.symm) (Y+Q.1) = w k :=
        nativeMeasuredWord_inverse_shift e (y k) (q k)
      have hStep : flow (k+1) = scalar • (targetClearGateState v lam C orders (i.val+1) (fun r => ξ r.2) ∘ endChart) := by
        change (fun z => (U k *ᵥ flow k) (w k,z)) = _
        rw [← hWord]
        have hi : flow k = targetClearGateState v lam C orders i ξ ∘
            Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le) := hBoundary
        rw [hi]
        exact hNext
      have hGroup : flow (k+1) = targetClearGateState v lam C orders (i.val+1) θ ∘ endChart := by
        rw [hStep]
        funext r
        simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,targetClearGateState,θ]
        ac_rfl
      exact ⟨θ,clearTimeline_boundaryOfClock flow hClock chart _ hGroup⟩
    | ccz a d e =>
      let ordinaryWidth (s : Fin 10) := (nativeUseLayerGroup s).width v
      let hDesc (s : Fin 10) := targetReadRound_ccz lam C i a d e s hGate
      let wEq (s : Fin 10) : targetReadPadWidth v lam C (k+s.val) = ordinaryWidth s :=
        congrArg (targetRoundPadWidth v) (hDesc s)
      let Y (s : Fin 10) := Equiv.cast (congrArg NativeMeasuredWord (wEq s)) (y (k+s.val))
      let Q (s : Fin 10) := Equiv.cast (congrArg Label (wEq s)) (q (k+s.val))
      have hClock : k' = k+10 := targetChronologicalCCZSucc i a d e hGate
      have hY₁ (s : Fin 10) : Y s ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup s) := by
        have hs : k+s.val < k' := by rw [hClock]; exact Nat.add_lt_add_left s.isLt _
        have h := targetRoundNativeAccept_reindex π b output (hDesc s) (y (k+s.val)) (hY _ hs)
        change Y s ∈ targetRoundNativeAccept π b output (some (.ccz i.val s)) at h
        rwa [targetRoundNativeAccept,dif_pos i.isLt] at h
      have hLow₁ (s : Fin 10) : nativeUseGroupLowWeight v (nativeUseLayerGroup s) (Q s) := by
        have hHere : k+s.val < k' := by rw [hClock]; exact Nat.add_lt_add_left s.isLt _
        have h := targetRoundLowWeight_reindex (hDesc s) (q (k+s.val)) (hLow _ hHere)
        change targetRoundLowWeight v (some (.ccz i.val s)) (Q s) at h
        exact (targetRoundLowWeight_iff_group v (.ccz i.val s) (Q s)).mp h
      have hWord (s : Fin 10) : w (k+s.val) = Equiv.cast (congrArg NativeMeasuredWord (wEq s).symm) (Y s+(Q s).1) :=
        (nativeMeasuredWord_inverse_shift (wEq s) (y (k+s.val)) (q (k+s.val))).symm
      obtain ⟨θ,hStep⟩ := (targetClearTimeline_cczStep R hOut π split tracks b orders i a d e hGate (hOrder i)
        (aux i) w ψ₀ ξ Q Y hY₁ hBoundary hWord).1 hLow₁
      exact ⟨θ,clearTimeline_boundaryOfClock flow hClock chart _ hStep⟩

end QSampVerif
