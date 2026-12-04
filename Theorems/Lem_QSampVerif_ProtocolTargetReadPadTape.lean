import Theorems.Lem_QSampVerif_ProtocolTargetCompiledPadTape
import Theorems.Lem_QSampVerif_CCZLoadedSuffixReplay
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript
import Theorems.Lem_QSampVerif_NativePacketCompletePaths

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev RoundWordPad (m : ℕ → ℕ) (k : ℕ) :=
  NativeFixedTranscript.NativeMeasuredWord (m k) × NativeFixedTranscript.NativeMeasuredWord (m k)

/-- Split the original tape at the indicated absolute read boundary. -/
private def splitFutureUseMasks (m : ℕ → ℕ) (k : ℕ) :
    (a b : ℕ) → FutureUseMasks m k (a+b) ≃ FutureUseMasks m k a × FutureUseMasks m (k+a) b
  | 0,b => (Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))).trans {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | a+1,b =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    (Equiv.cast (congrArg (FutureUseMasks m k) length)).trans
      ((((Equiv.refl _).prodCongr (splitFutureUseMasks m (k+1) a b)).trans (Equiv.prodAssoc _ _ _).symm).trans
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start))))

private theorem nativeReadPasses_lengthCast {n k a b : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (e : a = b) (p : FutureUseMasks m k a) :
    R.passes k b ((Equiv.cast (congrArg (FutureUseMasks m k) e)) p) ↔ R.passes k a p := by
  cases e
  rfl

private theorem nativeReadPasses_startCast {n k j h : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (e : k = j) (p : FutureUseMasks m k h) :
    R.passes j h ((Equiv.cast (congrArg (fun r => FutureUseMasks m r h) e)) p) ↔ R.passes k h p := by
  cases e
  rfl

private theorem nativeReadPasses_split {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (k a b : ℕ) (p : FutureUseMasks m k (a+b)) :
    R.passes k (a+b) p ↔ R.passes k a (splitFutureUseMasks m k a b p).1 ∧
      R.passes (k+a) b (splitFutureUseMasks m k a b p).2 := by
  induction a generalizing k with
  | zero =>
    change R.passes k (0+b) p ↔ True ∧
      R.passes k b ((Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p)
    rw [true_and]
    exact (nativeReadPasses_lengthCast R (Nat.zero_add b) p).symm
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := splitFutureUseMasks m (k+1) a b t.2
    refine (nativeReadPasses_lengthCast R length p).symm.trans ?_
    change (R.select k (R.raw k)+t.1.1 ∈ R.accept k ∧ R.passes (k+1) (a+b) t.2) ↔
      (R.select k (R.raw k)+t.1.1 ∈ R.accept k ∧ R.passes (k+1) a tail.1) ∧
      R.passes (k+(a+1)) b ((Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2)
    rw [ih (k+1) t.2,nativeReadPasses_startCast R start tail.2]
    exact and_assoc.symm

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
    let empty : Unit ≃ FutureUseMasks m (start k) 0 × Unit :=
      { toFun := fun _ => ((),()), invFun := fun _ => (),
        left_inv := fun () => rfl, right_inv := fun ((),()) => rfl }
    exact empty.trans
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)).prodCongr (Equiv.refl _))
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let join : (FutureUseMasks m (start k) a × FutureUseMasks m (start (k+1)) b) ≃
        FutureUseMasks m (start k) (a+b) :=
      ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail))).trans
        (splitFutureUseMasks m (start k) a b).symm
    let length := Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)
    exact (((localPad k).prodCongr (ih (k+1))).trans (Equiv.prodProdProdComm _ _ _ _)).trans
      ((join.trans length).prodCongr (Equiv.refl _))

/-- Test each consecutive block of spent pads in its original order. -/
def targetSpentPadSuffixPasses {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, (cut k).Spent → Prop) (k : ℕ) : (h : ℕ) → targetSpentPadSuffix cut k h → Prop
  | 0,_ => True
  | h+1,p => test k p.1 ∧ targetSpentPadSuffixPasses cut test (k+1) h p.2

/-- Carry the original live keys while testing each instruction's
actual current and freshly supplied packet keys. -/
def targetOriginalPadTapePasses {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, K → (cut k).Fresh → Prop) (k : ℕ) : (h : ℕ) → K × targetFreshPadSuffix cut k h → Prop
  | 0,_ => True
  | h+1,p =>
    let next := (cut k).reindex (p.1,p.2.1)
    test k p.1 p.2.1 ∧ targetOriginalPadTapePasses cut test (k+1) h (next.1,p.2.2)

/-- The complete spent-pad guard replays the actual evolving live keys
on the original fresh key tape. Fresh keys are consumed at their own
gate, before testing the next gate. -/
theorem targetSpentPadSuffixPasses_of_original {K : Type} (cut : ℕ → TargetGatePadCut K)
    (test : ∀ k, (cut k).Spent → Prop) (k h : ℕ) (p : K × targetFreshPadSuffix cut k h) :
    targetSpentPadSuffixPasses cut test k h ((targetOriginalPadTapeEquiv cut k h) p).2 ↔
      targetOriginalPadTapePasses cut (fun i old fresh => test i ((cut i).reindex (old,fresh)).2) k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    exact and_congr Iff.rfl (ih (k+1) (((cut k).reindex (p.1,p.2.1)).1,p.2.2))

private theorem targetSpentPadReadEquiv_passes {K : Type} {n : ℕ}
    (cut : ℕ → TargetGatePadCut K) (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃ FutureUseMasks m (start k) (start (k+1)-start k) × retired k)
    (R : NativePacketReadPath n m) (k h : ℕ) (p : targetSpentPadSuffix cut k h) :
    R.passes (start k) (start (k+h)-start k)
        (targetSpentPadReadEquiv cut m start hStart retired localPad k h p).1 ↔
      targetSpentPadSuffixPasses cut
        (fun j a => R.passes (start j) (start (j+1)-start j) (localPad j a).1) k h p := by
  induction h generalizing k with
  | zero =>
    change R.passes (start k) (start k-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)) ()) ↔ True
    exact nativeReadPasses_lengthCast R (Nat.sub_self (start k)).symm ()
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let head := (localPad k p.1).1
    let rest := (targetSpentPadReadEquiv cut m start hStart retired localPad (k+1) h p.2).1
    let aligned := (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail)) rest
    let joined := (splitFutureUseMasks m (start k) a b).symm (head,aligned)
    change R.passes (start k) (start (k+(h+1))-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)) joined) ↔ _
    refine (nativeReadPasses_lengthCast R hLen joined).trans ((nativeReadPasses_split R _ _ _ joined).trans ?_)
    rw [(splitFutureUseMasks m (start k) a b).apply_symm_apply, nativeReadPasses_startCast R hTail]
    exact and_congr Iff.rfl (ih (k+1) p.2)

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

def targetCompiledPadReadStart (lam : ℕ) (C : TargetCircuit) (k : ℕ) : ℕ :=
  targetReadGateStart lam C (min k (compiledTargetWord lam C).length)

private theorem targetCompiledPadReadStart_mono (lam : ℕ) (C : TargetCircuit) :
    Monotone (targetCompiledPadReadStart lam C) := by
  intro a b h
  exact targetReadGateStart_mono lam C (min_le_min_right _ h)

private noncomputable def targetGateReadFromTable {m : ℕ → ℕ} {clock k count duration : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired) :
    Spent ≃ FutureUseMasks m k duration × Retired :=
  let time := (Equiv.cast (congrArg (fun j => FutureUseMasks m j count) hStart)).trans
    (Equiv.cast (congrArg (FutureUseMasks m k) hLength))
  table.trans (((targetReadPadReindex w hWidth).trans time).prodCongr (Equiv.refl _))

private theorem targetGateReadFromTable_passes {m : ℕ → ℕ} {clock k count duration n : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired)
    (R : NativePacketReadPath n m) (p : Spent) :
    let mask (i : Fin count) := (Equiv.cast (congrArg
      (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (hWidth i))) ((table p).1 i)
    R.passes k duration ((targetGateReadFromTable w hWidth hStart hLength table) p).1 ↔
      ∀ i : Fin count, R.select (clock+i.val) (R.raw (clock+i.val))+(mask i).1 ∈ R.accept (clock+i.val) := by
  intro mask
  let raw := futureUseMasksEquiv m clock count mask
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j count) hStart)) raw
  change R.passes k duration ((Equiv.cast (congrArg (FutureUseMasks m k) hLength)) atStart) ↔ _
  exact (nativeReadPasses_lengthCast R hLength atStart).trans
    ((nativeReadPasses_startCast R hStart raw).trans (R.passes_table clock count mask))

private theorem targetCompiledPadReadStart_at {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    targetReadGateStart lam C i.val = targetCompiledPadReadStart lam C i.val := by
  simp only [targetCompiledPadReadStart,Nat.min_eq_left i.isLt.le]

private theorem targetCompiledPadReadLength_at {lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) :
    (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length =
      targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i.val := by
  rw [← targetCompiledPadReadStart_at i]
  have hNext : targetCompiledPadReadStart lam C (i.val+1) = targetReadGateStart lam C (i.val+1) := by
    simp only [targetCompiledPadReadStart,Nat.min_eq_left i.isLt]
  rw [hNext,targetReadGateStart_succ,Nat.add_sub_cancel_left]

private noncomputable def targetCompiledHadamardReadTable {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h wire) :
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      (Fin 1 → NativeMeasuredWord (1*(3*7^v+3*7^v)) × NativeMeasuredWord (1*(3*7^v+3*7^v))) ×
        targetReadRetiredPads v lam C i := by
  let hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)
  have hRet : targetReadRetiredPads v lam C i = Unit := by
    unfold targetReadRetiredPads
    rw [List.getElem?_eq_getElem i.isLt]
    change (match some ((compiledTargetWord lam C)[i]) with
      | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
      | _ => Unit) = _
    rw [hGate]
  let convert : (targetHadamardPadCut π wire (b.hadamard i)).Spent ≃
      (Fin 1 → NativeMeasuredWord (1*(3*7^v+3*7^v)) × NativeMeasuredWord (1*(3*7^v+3*7^v))) × Unit :=
    { toFun := fun p => (fun _ => p,())
      invFun := fun p => p.1 0
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨p,u⟩
        cases u
        exact Prod.ext (funext fun j => congrArg p (Subsingleton.elim 0 j)) rfl }
  exact (Equiv.cast hSpent).trans (convert.trans ((Equiv.refl _).prodCongr (Equiv.cast hRet.symm)))

private noncomputable def targetCompiledCCZReadTable {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) :
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      (∀ s : Fin 10, NativeMeasuredWord ((nativeUseLayerGroup s).width v) × NativeMeasuredWord ((nativeUseLayerGroup s).width v)) ×
        targetReadRetiredPads v lam C i := by
  let hSpent := congrArg TargetGatePadCut.Spent (targetCompiledGatePadCut_ccz π split tracks b i op hGate)
  have hRet : targetReadRetiredPads v lam C i = (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v) := by
    unfold targetReadRetiredPads
    rw [List.getElem?_eq_getElem i.isLt]
    change (match some ((compiledTargetWord lam C)[i]) with
      | some (.ccz _ _ _) => UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v
      | _ => Unit) = _
    rw [hGate]
  exact (Equiv.cast hSpent).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.cast hRet.symm)))

private theorem targetCompiledHadamardReadWidth {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (s : Fin 1) :
    1*(3*7^v+3*7^v) = targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) := by
  have hs : s.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ s.isLt)
  rw [hs,Nat.add_zero,targetReadPadWidth,targetReadRound_hadamard lam C i wire hGate,targetRoundPadWidth]

private theorem targetCompiledCCZReadWidth {v lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (op : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) (s : Fin 10) :
    (nativeUseLayerGroup s).width v = targetReadPadWidth v lam C (targetReadGateStart lam C i.val+s.val) := by
  rw [targetReadPadWidth,targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate,targetRoundPadWidth]

noncomputable def targetCompiledGateSpentReadEquivAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) :
    (g : RealInstr (ambientWidth C.n (targetTicketBits lam C))) → (compiledTargetWord lam C)[i] = g →
    (targetCompiledGatePadCut π split tracks b i).Spent ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetCompiledPadReadStart lam C i)
        (targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i) × targetReadRetiredPads v lam C i
  | .h wire,hGate =>
    let hLen := targetCompiledPadReadLength_at i
    let length : 1 = targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i :=
      (by rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen; exact hLen)
    targetGateReadFromTable (fun _ => 1*(3*7^v+3*7^v)) (targetCompiledHadamardReadWidth i wire hGate)
      (targetCompiledPadReadStart_at i) length (targetCompiledHadamardReadTable π split tracks b i wire hGate)
  | .ccz a d e,hGate =>
    let hLen := targetCompiledPadReadLength_at i
    let length : 10 = targetCompiledPadReadStart lam C (i.val+1)-targetCompiledPadReadStart lam C i :=
      (by rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen; exact hLen)
    targetGateReadFromTable (fun s => (nativeUseLayerGroup s).width v) (targetCompiledCCZReadWidth i ![a,d,e] hGate)
      (targetCompiledPadReadStart_at i) length (targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate)

noncomputable def targetCompiledGateSpentReadEquiv {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k : ℕ) :
    (targetCompiledGatePadCut π split tracks b k).Spent ≃
      FutureUseMasks (targetReadPadWidth v lam C) (targetCompiledPadReadStart lam C k)
        (targetCompiledPadReadStart lam C (k+1)-targetCompiledPadReadStart lam C k) × targetReadRetiredPads v lam C k := by
  by_cases hk : k < (compiledTargetWord lam C).length
  · exact targetCompiledGateSpentReadEquivAt π split tracks b ⟨k,hk⟩ (compiledTargetWord lam C)[k] rfl
  · have hRet : targetReadRetiredPads v lam C k = Unit := by
      unfold targetReadRetiredPads
      rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hk)]
    have hLen : targetCompiledPadReadStart lam C (k+1)-targetCompiledPadReadStart lam C k = 0 := by
      simp only [targetCompiledPadReadStart,Nat.min_eq_right (Nat.le_of_not_lt hk),
        Nat.min_eq_right ((Nat.le_of_not_lt hk).trans (Nat.le_succ _)),Nat.sub_self]
    rw [targetCompiledGatePadCut,dif_neg hk,hRet,hLen]
    exact {
      toFun := fun _ => ((),())
      invFun := fun _ => ()
      left_inv := fun () => rfl
      right_inv := fun ((),()) => rfl }

/-- The global spent coordinate for one original instruction is its
literal read tape, followed by precisely the pads that survive the cut. -/
theorem targetCompiledGateSpentReadEquiv_on {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (g : RealInstr (ambientWidth C.n (targetTicketBits lam C))) (h : (compiledTargetWord lam C)[i] = g) :
    targetCompiledGateSpentReadEquiv π split tracks b i = targetCompiledGateSpentReadEquivAt π split tracks b i g h := by
  cases h
  rw [targetCompiledGateSpentReadEquiv,dif_pos i.isLt]
  cases i
  rfl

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
  let m := targetReadPadWidth v lam C
  let start := targetCompiledPadReadStart lam C
  let read := targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m
    start (targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) 0 count
  let align := (Equiv.cast (congrArg (fun k => FutureUseMasks m k (start (0+count)-start 0)) hZero)).trans
    (Equiv.cast (congrArg (FutureUseMasks m 0) hEnd))
  exact read.trans (align.prodCongr (Equiv.refl _))

/-- The untouched pads of each original cut, in the forward gate order
of the complete uniform equivalence. -/
noncomputable def targetCompiledSpentRetired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) :
    ∀ k h, targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) k h →
      TargetRetiredPadSuffix (targetReadRetiredPads v lam C) k h
  | _,0,_ => ()
  | k,h+1,p => ((targetCompiledGateSpentReadEquiv π split tracks b k p.1).2,
      targetCompiledSpentRetired π split tracks b (k+1) h p.2)

private theorem targetSpentPadReadEquiv_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (k h : ℕ)
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) k h) :
    let start := targetCompiledPadReadStart lam C
    let m := targetReadPadWidth v lam C
    (targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m start
      (targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
      (targetCompiledGateSpentReadEquiv π split tracks b) k h p).2 =
      targetCompiledSpentRetired π split tracks b k h p := by
  intro start m
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    apply Prod.ext
    · rfl
    · exact ih (k+1) p.2

theorem targetCompiledSpentPadReadEquiv_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C)
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    (targetCompiledSpentPadReadEquiv π split tracks b p).2 =
      targetCompiledSpentRetired π split tracks b 0 (compiledTargetWord lam C).length p :=
  targetSpentPadReadEquiv_retired π split tracks b 0 (compiledTargetWord lam C).length p

/-- The native decoder guard on one original instruction's spent
pad record. The read count is the size of its actual clock window. -/
def targetCompiledNativeGateGuard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (k : ℕ) (p : (targetCompiledGatePadCut π split tracks b k).Spent) : Prop :=
  let start := targetCompiledPadReadStart lam C
  R.passes (start k) (start (k+1)-start k) ((targetCompiledGateSpentReadEquiv π split tracks b k) p).1

/-- The Hadamard guard on the original tape tests its actual Bell mask
at its single scheduled cut. -/
theorem targetCompiledNativeGateGuard_hadamard {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (p : (targetCompiledGatePadCut π split tracks b i).Spent) :
    let k := targetReadGateStart lam C i.val
    let measured := (Equiv.cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate))) p
    let mask : RoundWordPad (targetReadPadWidth v lam C) k :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm))) measured
    targetCompiledNativeGateGuard π split tracks b R i p ↔ R.select k (R.raw k)+mask.1 ∈ R.accept k := by
  intro k measured mask
  unfold targetCompiledNativeGateGuard
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.h wire) hGate]
  have hLen := targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen
  have h := targetGateReadFromTable_passes (fun _ => 1*(3*7^v+3*7^v)) (targetCompiledHadamardReadWidth i wire hGate)
    (targetCompiledPadReadStart_at i) hLen (targetCompiledHadamardReadTable π split tracks b i wire hGate) R p
  dsimp only at h
  refine h.trans ⟨fun ht => ht 0,?_⟩
  intro ht s
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  exact ht

/-- The CCZ guard on the original tape tests all ten measured masks
in the original marked group order. -/
theorem targetCompiledNativeGateGuard_ccz {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (i : Fin (compiledTargetWord lam C).length) (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent) :
    let k := targetReadGateStart lam C i.val
    let measured := (Equiv.cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate))) p
    let mask (s : Fin 10) : RoundWordPad (targetReadPadWidth v lam C) (k+s.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (targetCompiledCCZReadWidth i ![a,d,e] hGate s))) (measured.1.1 s)
    targetCompiledNativeGateGuard π split tracks b R i p ↔
      ∀ s : Fin 10, R.select (k+s.val) (R.raw (k+s.val))+ (mask s).1 ∈ R.accept (k+s.val) := by
  intro k measured mask
  unfold targetCompiledNativeGateGuard
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  have hLen := targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen
  exact targetGateReadFromTable_passes (fun s => (nativeUseLayerGroup s).width v) (targetCompiledCCZReadWidth i ![a,d,e] hGate)
    (targetCompiledPadReadStart_at i) hLen (targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate) R p

private theorem targetCompiledSpentPadReadEquiv_passes {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    R.passes 0 (targetReadGateStart lam C (compiledTargetWord lam C).length)
      (targetCompiledSpentPadReadEquiv π split tracks b p).1 ↔
      targetSpentPadSuffixPasses (targetCompiledGatePadCut π split tracks b)
        (targetCompiledNativeGateGuard π split tracks b R) 0 (compiledTargetWord lam C).length p := by
  let count := (compiledTargetWord lam C).length
  let m := targetReadPadWidth v lam C
  let start := targetCompiledPadReadStart lam C
  have hZero : start 0 = 0 := rfl
  have hEnd : start (0+count)-start 0 = targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero]
    simp only [start,targetCompiledPadReadStart,count,Nat.min_self,Nat.zero_add]
  let pad := (targetSpentPadReadEquiv (targetCompiledGatePadCut π split tracks b) m start
    (targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
    (targetCompiledGateSpentReadEquiv π split tracks b) 0 count p).1
  let atZero := (Equiv.cast (congrArg (fun k => FutureUseMasks m k (start (0+count)-start 0)) hZero)) pad
  change R.passes 0 (targetReadGateStart lam C count) ((Equiv.cast (congrArg (FutureUseMasks m 0) hEnd)) atZero) ↔ _
  refine (nativeReadPasses_lengthCast R hEnd atZero).trans ((nativeReadPasses_startCast R hZero pad).trans ?_)
  exact targetSpentPadReadEquiv_passes (targetCompiledGatePadCut π split tracks b) m start
    (targetCompiledPadReadStart_mono lam C) (targetReadRetiredPads v lam C)
    (targetCompiledGateSpentReadEquiv π split tracks b) R 0 count p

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

noncomputable def targetTerminalPadReadEquiv (v lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) :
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

theorem targetTerminalPadReadEquiv_table {v : ℕ} (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup)
    (p : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length
    let m := targetReadPadWidth v lam C
    let before (i : Fin C.outW.length) := p (targetOutputSelection lam C hOut i)
    let width (i : Fin C.outW.length) : 3*7^v = m (k+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    let q (i : Fin C.outW.length) : RoundWordPad m (k+i.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (width i)))
        ((useReportWord v).prodCongr (useReportWord v) (before i))
    (targetTerminalPadReadEquiv v lam C hOut p).1 = futureUseMasksEquiv m k C.outW.length q := rfl

/-- The translated terminal mask tape uses the final live keys at
the output wire ordinals, with the original width at each clock. -/
theorem targetTerminalPadReadEquiv_passes {v n : ℕ} (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup)
    (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) :
    let k := targetReadGateStart lam C (compiledTargetWord lam C).length
    let m := targetReadPadWidth v lam C
    let before (i : Fin C.outW.length) := p (targetOutputSelection lam C hOut i)
    let width (i : Fin C.outW.length) : 3*7^v = m (k+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    let q (i : Fin C.outW.length) : RoundWordPad m (k+i.val) :=
      (Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (width i)))
        ((useReportWord v).prodCongr (useReportWord v) (before i))
    R.passes k C.outW.length (targetTerminalPadReadEquiv v lam C hOut p).1 ↔
      ∀ i : Fin C.outW.length, R.select (k+i.val) (R.raw (k+i.val))+(q i).1 ∈ R.accept (k+i.val) := by
  intro k m before width q
  change R.passes k C.outW.length (futureUseMasksEquiv m k C.outW.length q) ↔ _
  exact R.passes_table k C.outW.length q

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
  let join : (FutureUseMasks m 0 k × FutureUseMasks m k C.outW.length) ≃ FutureUseMasks m 0 (k+C.outW.length) :=
    (((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length)
      (Nat.zero_add k).symm))).trans (splitFutureUseMasks m 0 k C.outW.length).symm)
  let length := Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)
  exact (targetOriginalPadTapeEquiv cut 0 count).trans
    (((targetTerminalPadReadEquiv v lam C hOut).prodCongr (targetCompiledSpentPadReadEquiv π split tracks b)).trans
      ((Equiv.prodProdProdComm _ _ _ _).trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans ((join.trans length).prodCongr (Equiv.refl _)))))

/-- Split the guard of the actual original uniform key tape into its
chronological gate blocks and the original final live packet table.
Both components are read from the very same pad witness. -/
theorem targetOriginalNativeReadPadTapeEquiv_passes {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (R : NativePacketReadPath n (targetReadPadWidth v lam C))
    (p : (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    let k := targetReadGateStart lam C count
    let final := targetOriginalPadTapeEquiv cut 0 count p
    R.passes 0 (targetReadRounds lam C).length (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 ↔
      targetSpentPadSuffixPasses cut (targetCompiledNativeGateGuard π split tracks b R) 0 count final.2 ∧
      R.passes k C.outW.length (targetTerminalPadReadEquiv v lam C hOut final.1).1 := by
  intro cut count k final
  let m := targetReadPadWidth v lam C
  let gate := (targetCompiledSpentPadReadEquiv π split tracks b final.2).1
  let term := (targetTerminalPadReadEquiv v lam C hOut final.1).1
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length) (Nat.zero_add k).symm)) term
  let joined := (splitFutureUseMasks m 0 k C.outW.length).symm (gate,atStart)
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  change R.passes 0 (targetReadRounds lam C).length
    ((Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)) joined) ↔ _
  refine (nativeReadPasses_lengthCast R hLength.symm joined).trans ((nativeReadPasses_split R 0 k C.outW.length joined).trans ?_)
  rw [(splitFutureUseMasks m 0 k C.outW.length).apply_symm_apply]
  exact and_congr (targetCompiledSpentPadReadEquiv_passes π split tracks b R final.2)
    (nativeReadPasses_startCast R (Nat.zero_add k).symm term)

private theorem loadedPadTransportAlong_cast {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ) {k j a b : ℕ} (hClock : k = j) (hLength : a = b)
    (p : FutureUseMasks m k a) :
    loadedPadTransportAlong m B W U P terminal j b
      ((Equiv.cast (congrArg (FutureUseMasks m j) hLength))
        ((Equiv.cast (congrArg (fun s => FutureUseMasks m s a) hClock)) p)) ↔
      loadedPadTransportAlong m B W U P terminal k a p := by
  cases hClock
  cases hLength
  rfl

private theorem loadedPadTransportAlong_split {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ) (k a b : ℕ) (p : FutureUseMasks m k (a+b))
    (hFirst : loadedPadTransportAlong m B W U P P k a (splitFutureUseMasks m k a b p).1)
    (hLast : loadedPadTransportAlong m B W U P terminal (k+a) b (splitFutureUseMasks m k a b p).2) :
    loadedPadTransportAlong m B W U P terminal k (a+b) p := by
  induction a generalizing k with
  | zero =>
    change loadedPadTransportAlong m B W U P terminal k b
      ((Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p) at hLast
    exact (loadedPadTransportAlong_cast W U P terminal rfl (Nat.zero_add b) p).mp hLast
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := splitFutureUseMasks m (k+1) a b t.2
    change loadedPadTransportAlong m B W U P P k (a+1) (t.1,tail.1) at hFirst
    change loadedPadTransportAlong m B W U P terminal (k+(a+1)) b
      ((Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2) at hLast
    have hTail : loadedPadTransportAlong m B W U P terminal (k+1+a) b tail.2 :=
      (loadedPadTransportAlong_cast W U P terminal start rfl tail.2).mp hLast
    have hJoined : loadedPadTransportAlong m B W U P terminal k (a+b+1) t :=
      ⟨hFirst.1,ih (k+1) t.2 hFirst.2 hTail⟩
    exact (loadedPadTransportAlong_cast W U P terminal rfl length p).mp hJoined

theorem loadedPadTransportAlong_table_dep {B : ℕ → Type*} [∀ k, Fintype (B k)] (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (q : ∀ i : Fin h, RoundWordPad m (k+i.val))
    (hRead : ∀ i : Fin h, ∃ phase : ZMod 2, W (k+i.val) * P (k+i.val) =
      PauliBinary.sign phase • ((wordPadMatrix (q i) ⊗ₖ P (k+i.val+1)) * U (k+i.val))) :
    loadedPadTransportAlong m B W U P P k h (futureUseMasksEquiv m k h q) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) : RoundWordPad m (k+1+i.val) :=
      Equiv.cast (congrArg (RoundWordPad m) (e i)) (q i.succ)
    change (∃ phase : ZMod 2, W k * P k =
      PauliBinary.sign phase • ((wordPadMatrix (q ⟨0,Nat.succ_pos h⟩) ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m B W U P P (k+1) h (futureUseMasksEquiv m (k+1) h tail)
    refine ⟨hRead ⟨0,Nat.succ_pos h⟩, ih (k+1) tail (fun i => ?_)⟩
    have hMove {a d : ℕ} (e : a = d) (p : RoundWordPad m a)
        (hp : ∃ phase : ZMod 2, W a * P a =
          PauliBinary.sign phase • ((wordPadMatrix p ⊗ₖ P (a+1)) * U a)) :
        ∃ phase : ZMod 2, W d * P d =
          PauliBinary.sign phase • ((wordPadMatrix (Equiv.cast (congrArg (RoundWordPad m) e) p) ⊗ₖ P (d+1)) * U d) := by
      cases e
      exact hp
    exact hMove (e i) (q i.succ) (hRead i.succ)

/-- Replace the terminal bookkeeping by any matrix function with the
same pad on the final carried register. -/
theorem loadedPadTransportAlong_terminal_congr {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P Q Q' : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (tape : FutureUseMasks m k h)
    (hEnd : Q (k+h) = Q' (k+h)) (hc : loadedPadTransportAlong m B W U P Q k h tape) :
    loadedPadTransportAlong m B W U P Q' k h tape := by
  induction h generalizing k with
  | zero => exact hc.trans hEnd
  | succ h ih =>
    exact ⟨hc.1,ih (k+1) tape.2 (by rwa [show k+1+h = k+(h+1) by omega]) hc.2⟩

private theorem targetGateReadFromTable_transport {B : ℕ → Type*} [∀ k, Fintype (B k)] {m : ℕ → ℕ}
    {clock k count duration : ℕ} {Spent Retired : Type}
    (w : Fin count → ℕ) (hWidth : ∀ i : Fin count, w i = m (clock+i))
    (hStart : clock = k) (hLength : count = duration)
    (table : Spent ≃ (∀ i : Fin count, NativeMeasuredWord (w i) × NativeMeasuredWord (w i)) × Retired)
    (W U : ∀ j, Matrix (NativeMeasuredWord (m j) × B (j+1)) (B j) ℂ) (P : ∀ j, Matrix (B j) (B j) ℂ)
    (p : Spent) :
    let mask (i : Fin count) := Equiv.cast (congrArg
      (fun t => NativeMeasuredWord t × NativeMeasuredWord t) (hWidth i)) ((table p).1 i)
    (∀ i : Fin count, ∃ phase : ZMod 2, W (clock+i.val) * P (clock+i.val) =
      PauliBinary.sign phase • ((wordPadMatrix (mask i) ⊗ₖ P (clock+i.val+1)) * U (clock+i.val))) →
    loadedPadTransportAlong m B W U P P k duration (targetGateReadFromTable w hWidth hStart hLength table p).1 := by
  intro mask hRead
  exact (loadedPadTransportAlong_cast W U P P hStart hLength (futureUseMasksEquiv m clock count mask)).mpr
    (loadedPadTransportAlong_table_dep m W U P clock count mask hRead)

/-- The actual compiled Hadamard spent mask is exactly the mask
transported at its single original read. -/
theorem targetCompiledGateSpentReadEquiv_hadamard_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i : Fin (compiledTargetWord lam C).length) (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) :
    let m := targetReadPadWidth v lam C
    let k := targetReadGateStart lam C i.val
    let start := targetCompiledPadReadStart lam C
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) p
    let mask : RoundWordPad m k :=
      Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm)) measured
    (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase • ((wordPadMatrix mask ⊗ₖ P (k+1)) * U k)) →
    loadedPadTransportAlong m B W U P P (start i) (start (i.val+1)-start i)
      (targetCompiledGateSpentReadEquiv π split tracks b i p).1 := by
  intro m k start measured mask hStep
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.h wire) hGate]
  have hLen := targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hLen
  apply targetGateReadFromTable_transport (fun _ => 1*(3*7^v+3*7^v))
    (targetCompiledHadamardReadWidth i wire hGate) (targetCompiledPadReadStart_at i) hLen
    (targetCompiledHadamardReadTable π split tracks b i wire hGate)
  intro s
  have hs : s = 0 := Subsingleton.elim _ _
  subst s
  exact hStep

/-- The actual compiled CCZ spent tape is the sequence of the ten
physical masks together with the two retired key groups. -/
theorem targetCompiledGateSpentReadEquiv_ccz_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (i : Fin (compiledTargetWord lam C).length)
    (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) :
    let m := targetReadPadWidth v lam C
    let k := targetReadGateStart lam C i.val
    let start := targetCompiledPadReadStart lam C
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate)) p
    let mask (s : Fin 10) : RoundWordPad m (k+s.val) :=
      Equiv.cast (congrArg (fun t => NativeMeasuredWord t × NativeMeasuredWord t)
        (targetCompiledCCZReadWidth i ![a,d,e] hGate s)) (measured.1.1 s)
    (∀ s : Fin 10, ∃ phase : ZMod 2, W (k+s.val) * P (k+s.val) =
      PauliBinary.sign phase • ((wordPadMatrix (mask s) ⊗ₖ P (k+s.val+1)) * U (k+s.val))) →
    loadedPadTransportAlong m B W U P P (start i) (start (i.val+1)-start i)
      (targetCompiledGateSpentReadEquiv π split tracks b i p).1 := by
  intro m k start measured mask hStep
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  have hLen := targetCompiledPadReadLength_at i
  rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hLen
  exact targetGateReadFromTable_transport (fun s => (nativeUseLayerGroup s).width v)
    (targetCompiledCCZReadWidth i ![a,d,e] hGate) (targetCompiledPadReadStart_at i) hLen
    (targetCompiledCCZReadTable π split tracks b i ![a,d,e] hGate) W U P p hStep

theorem targetCompiledGateSpentReadEquiv_ccz_retired {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (a d e : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz a d e) (p : (targetCompiledGatePadCut π split tracks b i).Spent)
    (hRetired : targetReadRetiredPads v lam C i = (UseDiscardedPads (Report v × Report v) × TargetCCZInactivePads v)) :
    let measured := cast (congrArg TargetGatePadCut.Spent
      (targetCompiledGatePadCut_ccz π split tracks b i ![a,d,e] hGate)) p
    cast hRetired (targetCompiledGateSpentReadEquiv π split tracks b i p).2 = (measured.1.2,measured.2) := by
  intro measured
  rw [targetCompiledGateSpentReadEquiv_on π split tracks b i (.ccz a d e) hGate]
  change (Equiv.cast hRetired) ((Equiv.cast hRetired.symm) (measured.1.2,measured.2)) = _
  exact (Equiv.cast hRetired).apply_symm_apply _

private theorem targetSpentPadReadEquiv_transport {B : ℕ → Type*} [∀ k, Fintype (B k)] {K : Type}
    (cut : ℕ → TargetGatePadCut K) (m start : ℕ → ℕ) (hStart : Monotone start) (retired : ℕ → Type)
    (localPad : ∀ k, (cut k).Spent ≃ FutureUseMasks m (start k) (start (k+1)-start k) × retired k)
    (W U : ∀ k, Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ) (k h : ℕ) (p : targetSpentPadSuffix cut k h)
    (hGate : targetSpentPadSuffixPasses cut
      (fun j a => loadedPadTransportAlong m B W U P P (start j) (start (j+1)-start j) (localPad j a).1) k h p) :
    loadedPadTransportAlong m B W U P P (start k) (start (k+h)-start k)
      (targetSpentPadReadEquiv cut m start hStart retired localPad k h p).1 := by
  induction h generalizing k with
  | zero =>
    change loadedPadTransportAlong m B W U P P (start k) (start k-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) (Nat.sub_self (start k)).symm)) ())
    exact (loadedPadTransportAlong_cast W U P P rfl (Nat.sub_self (start k)).symm ()).mpr rfl
  | succ h ih =>
    let a := start (k+1)-start k
    let b := start (k+1+h)-start (k+1)
    have hBefore : start k ≤ start (k+1) := hStart (Nat.le_succ _)
    have hAfter : start (k+1) ≤ start (k+1+h) := hStart (Nat.le_add_right ..)
    have hLen : a+b = start (k+(h+1))-start k := by
      dsimp only [a,b]
      rw [show k+(h+1) = k+1+h by omega]
      omega
    have hTail : start (k+1) = start k+a := by dsimp only [a]; omega
    let head := (localPad k p.1).1
    let rest := (targetSpentPadReadEquiv cut m start hStart retired localPad (k+1) h p.2).1
    let aligned := (Equiv.cast (congrArg (fun j => FutureUseMasks m j b) hTail)) rest
    let joined := (splitFutureUseMasks m (start k) a b).symm (head,aligned)
    have hFirst : loadedPadTransportAlong m B W U P P (start k) a head := hGate.1
    have hLast₀ : loadedPadTransportAlong m B W U P P (start (k+1)) b rest := ih (k+1) p.2 hGate.2
    have hLast : loadedPadTransportAlong m B W U P P (start k+a) b aligned :=
      (loadedPadTransportAlong_cast W U P P hTail rfl rest).mpr hLast₀
    have hSplit := loadedPadTransportAlong_split W U P P (start k) a b joined
    rw [(splitFutureUseMasks m (start k) a b).apply_symm_apply] at hSplit
    change loadedPadTransportAlong m B W U P P (start k) (start (k+(h+1))-start k)
      ((Equiv.cast (congrArg (FutureUseMasks m (start k)) hLen)) joined)
    exact (loadedPadTransportAlong_cast W U P P rfl hLen joined).mpr (hSplit hFirst hLast)

/-- The exact original gate-tape bijection concatenates its individual
physical pad transports on the same carried register. -/
theorem targetCompiledSpentPadReadEquiv_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P : ∀ k, Matrix (B k) (B k) ℂ)
    (spent : targetSpentPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let start := targetCompiledPadReadStart lam C
    let m := targetReadPadWidth v lam C
    let count := (compiledTargetWord lam C).length
    targetSpentPadSuffixPasses cut (fun j a => loadedPadTransportAlong m B W U P P
      (start j) (start (j+1)-start j) (targetCompiledGateSpentReadEquiv π split tracks b j a).1) 0 count spent →
    loadedPadTransportAlong m B W U P P 0 (targetReadGateStart lam C count)
      (targetCompiledSpentPadReadEquiv π split tracks b spent).1 := by
  intro cut start m count hGate
  have hZero : start 0 = 0 := rfl
  have hEnd : start (0+count)-start 0 = targetReadGateStart lam C count := by
    rw [hZero,Nat.sub_zero,Nat.zero_add]
    simp only [start,targetCompiledPadReadStart,count,Nat.min_self]
  let table := targetSpentPadReadEquiv cut m start (targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) 0 count spent
  apply (loadedPadTransportAlong_cast W U P P hZero hEnd table.1).mpr
  exact targetSpentPadReadEquiv_transport cut m start (targetCompiledPadReadStart_mono lam C)
    (targetReadRetiredPads v lam C) (targetCompiledGateSpentReadEquiv π split tracks b) W U P 0 count spent hGate

/-- Join the original gate transports with the final live-register
measurement window using the actual complete uniform tape equivalence. -/
theorem targetOriginalNativeReadPadTapeEquiv_transport {v lam : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (W U : ∀ k, Matrix (NativeMeasuredWord (targetReadPadWidth v lam C k) × B (k+1)) (B k) ℂ)
    (P terminal : ∀ k, Matrix (B k) (B k) ℂ)
    (p : (Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) ×
      targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (compiledTargetWord lam C).length) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    let k := targetReadGateStart lam C count
    let final := targetOriginalPadTapeEquiv cut 0 count p
    let m := targetReadPadWidth v lam C
    loadedPadTransportAlong m B W U P P 0 k (targetCompiledSpentPadReadEquiv π split tracks b final.2).1 →
    loadedPadTransportAlong m B W U P terminal k C.outW.length (targetTerminalPadReadEquiv v lam C hOut final.1).1 →
    loadedPadTransportAlong m B W U P terminal 0 (targetReadRounds lam C).length
      (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 := by
  intro cut count k final m hGate hTerminal
  let gate := (targetCompiledSpentPadReadEquiv π split tracks b final.2).1
  let term := (targetTerminalPadReadEquiv v lam C hOut final.1).1
  let atStart := (Equiv.cast (congrArg (fun j => FutureUseMasks m j C.outW.length) (Nat.zero_add k).symm)) term
  let joined := (splitFutureUseMasks m 0 k C.outW.length).symm (gate,atStart)
  have hLength : (targetReadRounds lam C).length = k+C.outW.length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  change loadedPadTransportAlong m B W U P terminal 0 (targetReadRounds lam C).length
    ((Equiv.cast (congrArg (FutureUseMasks m 0) hLength.symm)) joined)
  apply (loadedPadTransportAlong_cast W U P terminal rfl hLength.symm joined).mpr
  have hSplit := loadedPadTransportAlong_split W U P terminal 0 k C.outW.length joined
  rw [(splitFutureUseMasks m 0 k C.outW.length).apply_symm_apply] at hSplit
  exact hSplit hGate ((loadedPadTransportAlong_cast W U P terminal (Nat.zero_add k).symm rfl term).mpr hTerminal)

end QSampVerif
