import Theorems.Lem_QSampVerif_ProtocolTargetCompiledPadTape
import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout
open scoped Classical

private abbrev RoundWordPad (m : ℕ → ℕ) (k : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (m k) × NativeFixedTranscript.NativeMeasuredWord (m k)

/-- Split the original tape at the indicated absolute read boundary. -/
private def splitFutureUseMasks (m : ℕ → ℕ) (k a b : ℕ) :
    FutureUseMasks m k (a+b) ≃ FutureUseMasks m k a × FutureUseMasks m (k+a) b := by
  induction a generalizing k with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero]
    exact {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega,show k+(a+1) = k+1+a by omega]
    change (RoundWordPad m k × FutureUseMasks m (k+1) (a+b)) ≃
      (RoundWordPad m k × FutureUseMasks m (k+1) a) × FutureUseMasks m (k+1+a) b
    exact ((Equiv.refl _).prodCongr (ih (k+1))).trans (Equiv.prodAssoc _ _ _).symm

abbrev TargetRetiredPadSuffix (retired : ℕ → Type) : ℕ → ℕ → Type
  | _,0 => Unit
  | k,h+1 => retired k × TargetRetiredPadSuffix retired (k+1) h

/-- Each logical gate's local pad equivalence consumes a consecutive
physical reply block. Concatenating these blocks places every consumed
pad at its original absolute native clock. -/
private noncomputable def targetSpentPadReadEquiv {K : Type} (cut : ℕ → TargetGatePadCut K)
    (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃
      FutureUseMasks m (start k) (start (k+1) - start k) × retired k) (k h : ℕ) :
    targetSpentPadSuffix cut k h ≃
      FutureUseMasks m (start k) (start (k+h)-start k) × TargetRetiredPadSuffix retired k h := by
  induction h generalizing k with
  | zero =>
    rw [Nat.add_zero,Nat.sub_self]
    exact {
      toFun := fun _ => ((),())
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun ((),()) => rfl }
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : start (k+(h+1))-start k = a+b := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start k+a = start (k+1) := by dsimp only [a]; omega
    rw [hLen]
    let join : (FutureUseMasks m (start k) a × FutureUseMasks m (start (k+1)) b) ≃
        FutureUseMasks m (start k) (a+b) :=
      ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail.symm))).trans
        (splitFutureUseMasks m (start k) a b).symm
    exact (((localPad k).prodCongr (ih (k+1))).trans (Equiv.prodProdProdComm _ _ _ _)).trans
      (join.prodCongr (Equiv.refl _))

/-- Width of the actual authenticated native read, indexed by the
literal original target schedule. -/
noncomputable def targetRoundPadWidth (v : ℕ) : Option TargetReadRound → ℕ
  | some (.hadamard _) => 1*(3*7^v+3*7^v)
  | some (.ccz _ s) => (nativeUseLayerGroup s).width v
  | some (.terminalZ _) => 3*7^v
  | none => 0

noncomputable def targetReadPadWidth (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : ℕ :=
  targetRoundPadWidth v (targetReadRounds lam C)[k]?

/-- Lower-track and unopened member keys remain in their original gate
blocks after the measured pads are moved into the native read tape. -/
def targetReadRetiredPads (v lam : ℕ) (C : TargetCircuit) (k : ℕ) : Type :=
  match (compiledTargetWord lam C)[k]? with
  | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
  | _ => Unit

private def targetReadPadReindex {m : ℕ → ℕ} {k h : ℕ} (w : Fin h → ℕ)
    (hWidth : ∀ s : Fin h, w s = m (k+s)) :
    (∀ s : Fin h, NativeFixedTranscript.NativeMeasuredWord (w s) × NativeFixedTranscript.NativeMeasuredWord (w s)) ≃
      FutureUseMasks m k h :=
  (Equiv.piCongrRight fun s => Equiv.cast (congrArg (fun t => NativeFixedTranscript.NativeMeasuredWord t ×
    NativeFixedTranscript.NativeMeasuredWord t) (hWidth s))).trans (futureUseMasksEquiv m k h)

private def targetCompiledPadReadStart (lam : ℕ) (C : TargetCircuit) (k : ℕ) : ℕ :=
  targetReadGateStart lam C (min k (compiledTargetWord lam C).length)

private theorem targetCompiledPadReadStart_mono (lam : ℕ) (C : TargetCircuit) :
    Monotone (targetCompiledPadReadStart lam C) := by
  intro a b h
  exact targetReadGateStart_mono lam C (min_le_min_right _ h)

private noncomputable def targetCompiledGateSpentReadEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) :
    (targetCompiledGatePadCut π split tracks b k).Spent ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetCompiledPadReadStart lam C k)
        (targetCompiledPadReadStart lam C (k+1)-targetCompiledPadReadStart lam C k) × targetReadRetiredPads v lam C k := by
  let m := targetReadPadWidth v lam C
  let start := targetCompiledPadReadStart lam C
  by_cases hk : k < (compiledTargetWord lam C).length
  · let i : Fin (compiledTargetWord lam C).length := ⟨k,hk⟩
    have hThis : start k = targetReadGateStart lam C k := by
      simp only [start,targetCompiledPadReadStart,Nat.min_eq_left hk.le]
    have hNext : start (k+1) = targetReadGateStart lam C (k+1) := by
      simp only [start,targetCompiledPadReadStart,Nat.min_eq_left hk]
    have hStart := targetReadGateStart_succ lam C i
    cases hg : (compiledTargetWord lam C)[i] with
    | h wire =>
      have hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_hadamard π split tracks b i wire hg)
      have hLen : start (k+1)-start k = 1 := by
        rw [hg] at hStart
        rw [hNext,hThis]
        change targetReadGateStart lam C (k+1) = targetReadGateStart lam C k+1 at hStart
        rw [hStart,Nat.add_sub_cancel_left]
      have hW : m (start k) = 1*(3*7^v+3*7^v) := by
        rw [hThis]
        unfold m targetReadPadWidth
        rw [targetReadRound_hadamard lam C i wire hg,targetRoundPadWidth]
      have hRet : targetReadRetiredPads v lam C k = Unit := by
        unfold targetReadRetiredPads
        rw [List.getElem?_eq_getElem hk]
        change (match some ((compiledTargetWord lam C)[i]) with
          | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
          | _ => Unit) = _
        rw [hg]
      change (targetCompiledGatePadCut π split tracks b k).Spent ≃
        FutureUseMasks m (start k) (start (k+1)-start k) × targetReadRetiredPads v lam C k
      rw [hSpent,hLen,hRet]
      change (NativeFixedTranscript.NativeMeasuredWord _ × NativeFixedTranscript.NativeMeasuredWord _) ≃
        (RoundWordPad m (start k) × Unit) × Unit
      rw [show RoundWordPad m (start k) = (NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v)) ×
          NativeFixedTranscript.NativeMeasuredWord (1*(3*7^v+3*7^v))) from
        congrArg (fun n => NativeFixedTranscript.NativeMeasuredWord n × NativeFixedTranscript.NativeMeasuredWord n) hW]
      exact {
        toFun := fun p => ((p,()),())
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_,()⟩,()⟩ => rfl }
    | ccz a d e =>
      have hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hg)
      have hLen : start (k+1)-start k = 10 := by
        rw [hg] at hStart
        rw [hNext,hThis]
        change targetReadGateStart lam C (k+1) = targetReadGateStart lam C k +
          (List.ofFn (TargetReadRound.ccz k)).length at hStart
        rw [List.length_ofFn] at hStart
        rw [hStart,Nat.add_sub_cancel_left]
      have hW (s : Fin 10) : (nativeUseLayerGroup s).width v = m (start k+s) := by
        rw [hThis]
        unfold m targetReadPadWidth
        rw [targetReadRound_ccz lam C i a d e s hg,targetRoundPadWidth]
      have hRet : targetReadRetiredPads v lam C k =
          (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v) := by
        unfold targetReadRetiredPads
        rw [List.getElem?_eq_getElem hk]
        change (match some ((compiledTargetWord lam C)[i]) with
          | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
          | _ => Unit) = _
        rw [hg]
      change (targetCompiledGatePadCut π split tracks b k).Spent ≃
        FutureUseMasks m (start k) (start (k+1)-start k) × targetReadRetiredPads v lam C k
      rw [hSpent,hLen,hRet]
      exact (Equiv.prodAssoc _ _ _).trans
        ((targetReadPadReindex (fun s : Fin 10 => (nativeUseLayerGroup s).width v) hW).prodCongr (Equiv.refl _))
  · have hRet : targetReadRetiredPads v lam C k = Unit := by
      unfold targetReadRetiredPads
      rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hk)]
    have hLen : start (k+1)-start k = 0 := by
      simp only [start,targetCompiledPadReadStart,Nat.min_eq_right (Nat.le_of_not_lt hk),
        Nat.min_eq_right ((Nat.le_of_not_lt hk).trans (Nat.le_succ _)),Nat.sub_self]
    change (targetCompiledGatePadCut π split tracks b k).Spent ≃
        FutureUseMasks m (start k) (start (k+1)-start k) × targetReadRetiredPads v lam C k
    rw [targetCompiledGatePadCut,dif_neg hk,hRet,hLen]
    exact {
      toFun := fun _ => ((),())
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun ((),()) => rfl }

/-- After the original logical gates are reindexed, their spent-pad
coordinates flatten into the actual chronological native mask tape. -/
noncomputable def targetCompiledSpentPadReadEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    let count := (compiledTargetWord lam C).length
    targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 count ≃
      FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadGateStart lam C count) ×
        TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 count := by
  intro count
  have hZero : targetCompiledPadReadStart lam C 0 = 0 := rfl
  have hEnd : targetCompiledPadReadStart lam C (0+count)-targetCompiledPadReadStart lam C 0 =
      targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero,Nat.zero_add]
    simp only [targetCompiledPadReadStart,count,Nat.min_self]
  have h := targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) (targetReadPadWidth v lam C)
    (targetCompiledPadReadStart lam C) (targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) 0 count
  rw [hEnd,hZero] at h
  exact h

/-- The exact literal terminal report selector on the whole arbitrary
prover reply. The clipping bound is the original verifier bound. -/
def targetTerminalNativeSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) :
    NativeFixedTranscript.NativeMeasuredWord (3*7^v) :=
  useReportWord v (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)

theorem targetTerminalNativeSelector_accept {reports : ℕ} (v cap : ℕ) (raw : Qubits reports)
    (π : Equiv.Perm (Positions v)) (p : Report v × Report v) (b : Bool)
    (hWidth : 3*7^v ≤ ((List.ofFn raw).take cap).length) :
    targetTerminalNativeSelector v cap raw + useReportWord v p.1 ∈
      strictUseMeasurementWords MeasurementBasis.z v π b ↔
      (if 3*7^v ≤ ((List.ofFn raw).take cap).length then
        MeasurementBasis.z.decode v π (padComponents _ p)
          (nativeRawPacket (reports := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)
        else none) = some b := by
  rw [if_pos hWidth]
  exact strictUseMeasurementWords_iff MeasurementBasis.z v π (padComponents _ p) _ b

private noncomputable def targetTerminalPadReadEquiv (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :
    (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetReadGateStart lam C (compiledTargetWord lam C).length)
        C.outW.length × (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) := by
  let k := targetReadGateStart lam C (compiledTargetWord lam C).length
  have hWidth (s : Fin C.outW.length) : 3*7^v = targetReadPadWidth v lam C (k+s) := by
    let j := Fin.cast (targetTerminalWires_length lam C).symm s
    have hj := targetReadRound_terminal lam C j
    change (targetReadRounds lam C)[k+s.val]? = some (.terminalZ s.val) at hj
    rw [targetReadPadWidth,hj,targetRoundPadWidth]
  let pack := Equiv.piCongrRight (fun _ : Fin C.outW.length => (useReportWord v).prodCongr (useReportWord v))
  exact (targetTerminalPadSplit v lam C hOut).trans
    ((pack.trans (targetReadPadReindex (fun _ => 3*7^v) hWidth)).prodCongr (Equiv.refl _))

/-- The original input and prepared gate pads are bijectively the masks
of every literal native read, the final work keys, and the retired keys
at their original instruction cuts. -/
noncomputable def targetOriginalNativeReadPadTapeEquiv {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    ((Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) × targetFreshPadSuffix cut 0 count) ≃
      FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length ×
        ((Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v) ×
          TargetRetiredPadSuffix (targetReadRetiredPads v lam C) 0 count) := by
  intro cut count
  let m := targetReadPadWidth v lam C
  let k := targetReadGateStart lam C count
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  rw [hLength]
  let join : (FutureUseMasks m 0 k × FutureUseMasks m k C.outW.length) ≃ FutureUseMasks m 0 (k+C.outW.length) :=
    (((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length)
      (Nat.zero_add k).symm))).trans (splitFutureUseMasks m 0 k C.outW.length).symm)
  exact (targetOriginalPadTapeEquiv cut 0 count).trans
    (((targetTerminalPadReadEquiv v lam C hOut).prodCongr (targetCompiledSpentPadReadEquiv π split tracks b)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (join.prodCongr (Equiv.refl _)))))

end QSampVerif
