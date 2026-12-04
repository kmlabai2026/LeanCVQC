import Theorems.Lem_QSampVerif_ProtocolTargetCCZOpenedPads
import Theorems.Lem_QSampVerif_ProtocolTargetNativePauliPath
import Theorems.Lem_QSampVerif_ProtocolTargetGatePadState

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev PadPair (v : ℕ) := Report v × Report v

/-- Replay the original clear decoder at one compiled instruction on
its actual live keys, fresh packet keys, and literal prover responses. -/
noncomputable def targetCompiledLiteralGateCheckAt {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (Last lam C)) (old : Fin (Width lam C) → PadPair v)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    (g : RealInstr (Width lam C)) → (compiledTargetWord lam C)[i] = g → Prop
  | .h wire,hGate =>
    let fresh : PadPair v × PadPair v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_hadamard π split tracks b i wire hGate)) p
    let r := (List.ofFn (raw (targetReadGateStart lam C i.val))).take cap
    decodeBell v π (padComponents _ (old wire)) (padComponents _ fresh.1)
      (nativeBellRawPair (pairs := 1) (fun j => r.getD j.val false) 0) = some (b.hadamard i)
  | .ccz a d e,hGate =>
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hGate
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
      (targetCompiledGatePadCut_ccz π split tracks b i op hGate)) p
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    let used := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)) key
    let k := targetReadGateStart lam C i.val
    decodeNativeUse split tracks π (originalNativeUseAux used) (originalNativeUseKeys used)
      (targetCCZNativeRawTape v cap (fun s => (step (k+s.val)).outW.length) (fun s => raw (k+s.val))) = some (b.ccz i)

noncomputable def targetCompiledLiteralGateCheck {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : ℕ) (old : Fin (Width lam C) → PadPair v)
    (p : (targetCompiledGatePadCut π split tracks b i).Fresh) : Prop :=
  if hi : i < Last lam C then
    targetCompiledLiteralGateCheckAt π split tracks cap b step raw ⟨i,hi⟩ old p (compiledTargetWord lam C)[i] rfl
  else True

private theorem targetCompiledLiteralGateCheck_on {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin (Last lam C)) (old : Fin (Width lam C) → PadPair v) (p : (targetCompiledGatePadCut π split tracks b i).Fresh)
    (g : RealInstr (Width lam C)) (h : (compiledTargetWord lam C)[i] = g) :
    targetCompiledLiteralGateCheck π split tracks cap b step raw i old p =
      targetCompiledLiteralGateCheckAt π split tracks cap b step raw i old p g h := by
  cases h
  rw [targetCompiledLiteralGateCheck,dif_pos i.isLt]
  cases i
  rfl

/-- The chronological native tests on a produced spent-pad coordinate
are exactly the verifier's strict decoder on the original input keys. -/
theorem targetCompiledLiteralGateCheck_spent {v lam n : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (fits : ∀ k < (targetReadRounds lam C).length, targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length)
    (i : Fin (Last lam C)) (old : Fin (Width lam C) → PadPair v) (p : (targetCompiledGatePadCut π split tracks b i).Fresh) :
    let path := targetNativePauliPath π cap b output step msg raw
    targetCompiledNativeGateGuard π split tracks b path i ((targetCompiledGatePadCut π split tracks b i).reindex (old,p)).2 ↔
      targetCompiledLiteralGateCheck π split tracks cap b step raw i old p := by
  intro path
  let cut := targetCompiledGatePadCut π split tracks b i
  let spent := (cut.reindex (old,p)).2
  cases hg : (compiledTargetWord lam C)[i] with
  | h wire =>
    let e := targetCompiledGatePadCut_hadamard π split tracks b i wire hg
    let fresh : PadPair v × PadPair v := cast (congrArg TargetGatePadCut.Fresh e) p
    have hReindex := targetGatePadCut_reindex_cast e old p
    change ((cut.reindex (old,p)).1,cast (congrArg TargetGatePadCut.Spent e) spent) =
      targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,fresh) at hReindex
    have hMeasured : Equiv.cast (congrArg TargetGatePadCut.Spent e) spent =
        (targetHadamardOriginalPadEquiv v π wire (b.hadamard i) (old,fresh)).2 :=
      (Prod.mk.inj hReindex).2
    rw [targetCompiledLiteralGateCheck_on π split tracks cap b step raw i old p (.h wire) hg]
    have hTest := targetCompiledNativeGateGuard_hadamard π split tracks b path i wire hg spent
    dsimp only at hTest
    rw [hMeasured] at hTest
    have hClock := targetReadRound_hadamard lam C i wire hg
    have hWidth := fits _ (List.getElem?_eq_some_iff.mp hClock).choose
    rw [targetReadPadWidth,hClock,targetRoundPadWidth] at hWidth
    have hFits : 2*(3*7^v) ≤ ((List.ofFn (raw (targetReadGateStart lam C i.val))).take cap).length := by
      rw [show 2*(3*7^v) = 1*(3*7^v+3*7^v) by ring]
      exact hWidth
    have hLocal := targetNativePauliPath_hadamard π cap b output step msg raw i wire hg old fresh.1 fresh.2 hFits
    refine hTest.trans (hLocal.trans ?_)
    rw [if_pos hFits]
    rfl
  | ccz a d e =>
    let op := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i op hg
    let eq := targetCompiledGatePadCut_ccz π split tracks b i op hg
    let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh eq) p
    let key := targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh
    have hKey (j : Fin 3) : key (.inl (Fin.natAdd 3 j)) = padComponents _ (old (op j)) :=
      targetCCZSelectedGateKeys_old operand (padComponents _ ∘ old) fresh j
    have hFresh : targetCCZPhysicalFreshPads key = fresh :=
      targetCCZSelectedGateKeys_fresh operand (padComponents _ ∘ old) fresh
    let next := (targetCCZCompletePadCut operand split tracks π (b.order i) (b.ccz i)).reindex (old,fresh)
    have hReindex := targetGatePadCut_reindex_cast eq old p
    change ((cut.reindex (old,p)).1,cast (congrArg TargetGatePadCut.Spent eq) spent) = next at hReindex
    have hMeasured : Equiv.cast (congrArg TargetGatePadCut.Spent eq) spent = next.2 :=
      (Prod.mk.inj hReindex).2
    rw [targetCompiledLiteralGateCheck_on π split tracks cap b step raw i old p (.ccz a d e) hg]
    have hTest := targetCompiledNativeGateGuard_ccz π split tracks b path i a d e hg spent
    dsimp only at hTest
    rw [hMeasured] at hTest
    have hLocal := targetNativePauliPath_ccz π cap b output step msg raw split tracks i op hg key old hKey
    dsimp only at hLocal
    rw [hFresh] at hLocal
    exact hTest.trans hLocal.symm

private theorem targetOriginalPadTapePasses_congr {K : Type} (cut : ℕ → TargetGatePadCut K)
    (left right : ∀ i, K → (cut i).Fresh → Prop) (k h : ℕ) (p : K × targetFreshPadSuffix cut k h)
    (hLocal : ∀ i, k ≤ i → i < k+h → ∀ old fresh, left i old fresh ↔ right i old fresh) :
    targetOriginalPadTapePasses cut left k h p ↔ targetOriginalPadTapePasses cut right k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let next := (cut k).reindex (p.1,p.2.1)
    exact and_congr (hLocal k le_rfl (by omega) p.1 p.2.1)
      (ih (k+1) (next.1,p.2.2) (fun i ha hb => hLocal i (by omega) (by omega)))

/-- The exact complete original uniform tape tests the literal native
decoders on the evolving live keys and the original terminal replies. -/
theorem targetOriginalNativeReadPadTapeEquiv_literalGuard {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (fits : ∀ k < (targetReadRounds lam C).length, targetReadPadWidth v lam C k ≤ ((List.ofFn (raw k)).take cap).length)
    (p : (Fin (Width lam C) → PadPair v) × targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) 0 (Last lam C)) :
    let cut := targetCompiledGatePadCut π split tracks b
    let final := targetOriginalPadTapeEquiv cut 0 (Last lam C) p
    let path := targetNativePauliPath π cap b output step msg raw
    let start := targetReadGateStart lam C (Last lam C)
    path.passes 0 (targetReadRounds lam C).length (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1 ↔
      targetOriginalPadTapePasses cut (targetCompiledLiteralGateCheck π split tracks cap b step raw) 0 (Last lam C) p ∧
      ∀ j : Fin C.outW.length, let reply := (List.ofFn (raw (start+j.val))).take cap
        MeasurementBasis.z.decode v π (padComponents _ (final.1 (targetOutputSelection lam C hOut j)))
          (nativeRawPacket (reports := 1) (fun r => reply.getD r.val false) 0) = some (output j) := by
  intro cut final path start
  refine (targetOriginalNativeReadPadTapeEquiv_passes hOut π split tracks b path p).trans ?_
  apply and_congr
  · refine (targetSpentPadSuffixPasses_of_original cut
      (targetCompiledNativeGateGuard π split tracks b path) 0 (Last lam C) p).trans ?_
    apply targetOriginalPadTapePasses_congr
    intro i _ hi old fresh
    exact targetCompiledLiteralGateCheck_spent π split tracks cap b output step msg raw fits
      ⟨i, by simpa only [Nat.zero_add] using hi⟩ old fresh
  · refine (targetTerminalPadReadEquiv_passes lam C hOut path final.1).trans ?_
    apply forall_congr'
    intro j
    let i := Fin.cast (targetTerminalWires_length lam C).symm j
    let k := start+j.val
    have hClock := targetReadRound_terminal lam C i
    have hWidth := fits k (List.getElem?_eq_some_iff.mp hClock).choose
    change targetReadPadWidth v lam C (targetReadGateStart lam C (Last lam C)+i.val) ≤ _ at hWidth
    rw [targetReadPadWidth,hClock,targetRoundPadWidth] at hWidth
    have hDecode := targetNativePauliPath_terminal π cap b output step msg raw i
      (final.1 (targetOutputSelection lam C hOut j)) hWidth
    have hIdx : Fin.cast (targetTerminalWires_length lam C) i = j := Fin.ext rfl
    have hWidth' : 3*7^v ≤
        ((List.ofFn (raw (targetReadGateStart lam C (Last lam C)+i.val))).take cap).length := hWidth
    refine hDecode.trans ?_
    rw [if_pos hWidth',hIdx]
    rfl

end QSampVerif
