import Theorems.Lem_QSampVerif_ProtocolTargetClearLowPrefix

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  NativeMeasuredWord (targetReadPadWidth v lam C j)
private abbrev Label (n : ℕ) := NativeMeasuredWord n × NativeMeasuredWord n

private theorem targetRoundAvoidsTraps_reindex {v : ℕ} (π : Equiv.Perm (Positions v))
    {r s : Option TargetReadRound} (e : r = s) (label : Label (targetRoundPadWidth v r)) :
    ¬targetRoundAvoidsTraps v π r label →
      ¬targetRoundAvoidsTraps v π s (Equiv.cast (congrArg (Label ∘ targetRoundPadWidth v) e) label) := by
  cases e
  exact id

/-- An earliest high-weight packet during the gate schedule annihilates
the full original clear branch whenever its inferred fault hits a trap. -/
theorem targetClearTimeline_firstGateTrapZero {v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, Label (targetReadPadWidth v lam C j)) (y : ∀ j, Word v lam C j)
    (hY : ∀ j, j < (targetReadRounds lam C).length →
      y j ∈ targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?))
    (first : Fin (targetReadRounds lam C).length) (fault : NativePacketHighRead v)
    (hFirst : targetEarliestHighPacket v lam C (fun j => q j) = some (first,fault))
    (hGateWindow : first.val < targetReadGateStart lam C (Last lam C))
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let selected := targetRefinedCCZMember b
    let U := targetChronologicalPrepare R hOut split tracks selected (some (π,b))
    let word (j : ℕ) := y j+(q j).1
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    loadedClearTimeline U word ψ₀ (targetReadRounds lam C).length = 0 := by
  intro B selected U word ψ₀
  let flow := loadedClearTimeline U word ψ₀
  refine loadedClearTimeline_zero_after U word ψ₀ first.isLt ?_
  have hEarlier (j : ℕ) (hj : j < first.val) :
      targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j) :=
    targetEarliestHighPacket_before v lam C (fun j => q j) first fault hFirst
      ⟨j,hj.trans first.isLt⟩ hj
  have hHit (j : ℕ) (he : first.val = j) :
      ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[j]?) (q j) :=
    he ▸ targetEarliestHighPacket_trap v lam C (fun j => q j) first fault hFirst π hTrap
  rcases targetReadRound_cases_at lam C first with ⟨i,wire,hGate,hClock,_⟩ | ⟨i,a,d,e,s,hGate,hClock,_⟩ | ⟨out,hClock,_⟩
  · let k := targetReadGateStart lam C i.val
    have hAt : first.val = k := hClock
    have hBefore : k ≤ first.val := hAt.symm ▸ le_rfl
    obtain ⟨ξ,hBoundary⟩ := targetClearTimeline_lowPrefix R hOut π split tracks b output
      orders hOrder aux ξ₀ q y i i.isLt.le
      (fun j hj => hY j ((hj.trans_le hBefore).trans first.isLt))
      (fun j hj => hEarlier j (hAt.symm ▸ hj))
    have hDesc := targetReadRound_hadamard lam C i wire hGate
    let width : targetReadPadWidth v lam C k = 1*(3*7^v+3*7^v) :=
      congrArg (targetRoundPadWidth v) hDesc
    let Y := Equiv.cast (congrArg NativeMeasuredWord width) (y k)
    let Q := Equiv.cast (congrArg Label width) (q k)
    have hk := (List.getElem?_eq_some_iff.mp hDesc).choose
    have hY₁ := targetRoundNativeAccept_reindex π b output hDesc (y k) (hY k hk)
    change Y ∈ targetRoundNativeAccept π b output (some (.hadamard i.val)) at hY₁
    rw [targetRoundNativeAccept,dif_pos i.isLt] at hY₁
    have hQ₁ := targetRoundAvoidsTraps_reindex π hDesc (q k) (hHit k hAt)
    change ¬targetRoundAvoidsTraps v π (some (.hadamard i.val)) Q at hQ₁
    have hQ : ¬nativeUseGroupAvoidsTrap v π (.hadamard 0) Q :=
      fun h => hQ₁ ((targetRoundAvoidsTraps_iff_group v π (.hadamard i.val) Q).mpr h)
    have h := (targetClearGateState_hadamardStep R hOut π split tracks b selected orders i wire hGate ξ Q Y hY₁).2 hQ
    change flow (first.val+1) = 0
    rw [hAt]
    change (fun z => (U k *ᵥ flow k) (word k,z)) = 0
    rw [show flow k = targetClearGateState v lam C orders i ξ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le) from hBoundary]
    have hWord : Equiv.cast (congrArg NativeMeasuredWord width.symm) (Y+Q.1) = word k :=
      nativeMeasuredWord_inverse_shift width (y k) (q k)
    rw [← hWord]
    exact h
  · let k := targetReadGateStart lam C i.val
    have hAt : first.val = k+s.val := hClock
    have hBefore : k ≤ first.val := hAt.symm ▸ Nat.le_add_right k s.val
    obtain ⟨ξ,hBoundary⟩ := targetClearTimeline_lowPrefix R hOut π split tracks b output
      orders hOrder aux ξ₀ q y i i.isLt.le
      (fun j hj => hY j ((hj.trans_le hBefore).trans first.isLt))
      (fun j hj => hEarlier j (hj.trans_le hBefore))
    let hDesc (t : Fin 10) := targetReadRound_ccz lam C i a d e t hGate
    let width (t : Fin 10) : targetReadPadWidth v lam C (k+t.val) = (nativeUseLayerGroup t).width v :=
      congrArg (targetRoundPadWidth v) (hDesc t)
    let Y (t : Fin 10) := Equiv.cast (congrArg NativeMeasuredWord (width t)) (y (k+t.val))
    let Q (t : Fin 10) := Equiv.cast (congrArg Label (width t)) (q (k+t.val))
    have hY₁ (t : Fin 10) : Y t ∈ nativeUseGroupAcceptSet v π (b.ccz i) (nativeUseLayerGroup t) := by
      have hk := (List.getElem?_eq_some_iff.mp (hDesc t)).choose
      have h := targetRoundNativeAccept_reindex π b output (hDesc t) (y (k+t.val)) (hY _ hk)
      change Y t ∈ targetRoundNativeAccept π b output (some (.ccz i.val t)) at h
      rwa [targetRoundNativeAccept,dif_pos i.isLt] at h
    have hLow (t : Fin 10) (ht : t < s) : nativeUseGroupLowWeight v (nativeUseLayerGroup t) (Q t) := by
      have ht' : k+t.val < first.val := hAt.symm ▸ Nat.add_lt_add_left ht k
      have h := targetRoundLowWeight_reindex (hDesc t) (q (k+t.val)) (hEarlier _ ht')
      change targetRoundLowWeight v (some (.ccz i.val t)) (Q t) at h
      exact (targetRoundLowWeight_iff_group v (.ccz i.val t) (Q t)).mp h
    have hWord (t : Fin 10) : word (k+t.val) =
        Equiv.cast (congrArg NativeMeasuredWord (width t).symm) (Y t+(Q t).1) :=
      (nativeMeasuredWord_inverse_shift (width t) (y (k+t.val)) (q (k+t.val))).symm
    have hQ₁ := targetRoundAvoidsTraps_reindex π (hDesc s) (q (k+s.val)) (hHit _ hAt)
    change ¬targetRoundAvoidsTraps v π (some (.ccz i.val s)) (Q s) at hQ₁
    have hQ : ¬nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) (Q s) :=
      fun h => hQ₁ ((targetRoundAvoidsTraps_iff_group v π (.ccz i.val s) (Q s)).mpr h)
    change flow (first.val+1) = 0
    rw [hAt]
    exact (targetClearTimeline_cczStep R hOut π split tracks b orders i a d e hGate (hOrder i)
      (aux i) word ψ₀ ξ Q Y hY₁ hBoundary hWord).2 s hLow hQ
  · exact False.elim (Nat.not_lt_of_ge (hClock.symm ▸ Nat.le_add_right _ out.val) hGateWindow)

end QSampVerif
