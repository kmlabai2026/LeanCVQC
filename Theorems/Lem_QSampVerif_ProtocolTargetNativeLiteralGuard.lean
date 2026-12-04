import Theorems.Lem_QSampVerif_ProtocolTargetNativeGuard

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection TriorthogonalCCZ RealCompilerLayout
open NativeFixedTranscript

noncomputable section

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev PadWord (m : ℕ → ℕ) (r : ℕ) := NativeMeasuredWord (m r) × NativeMeasuredWord (m r)
private abbrev PadPair (v : ℕ) := Report v × Report v
private abbrev Gate (lam : ℕ) (C : TargetCircuit) := Fin (compiledTargetWord lam C).length
private abbrev Terminal (lam : ℕ) (C : TargetCircuit) := Fin (targetTerminalWires lam C).length

private def nativeReadMaskCast {v lam : ℕ} {C : TargetCircuit} {k : ℕ} {d : TargetReadRound}
    (e : (targetReadRounds lam C)[k]? = some d)
    (p : NativeMeasuredWord (targetRoundPadWidth v (some d)) × NativeMeasuredWord (targetRoundPadWidth v (some d))) :
    PadWord (targetReadPadWidth v lam C) k :=
  (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w)
    (congrArg (targetRoundPadWidth v) e.symm))) p

/-- The exact spent Hadamard mask in its actual chronological word. -/
def targetNativeHadamardReadMask {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (i : Gate lam C) (wire : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .h wire) (b : BellLabel)
    (old : Fin (Width lam C) → PadPair v) (left right : PadPair v) :
    PadWord (targetReadPadWidth v lam C) (targetReadGateStart lam C i.val) :=
  nativeReadMaskCast (targetReadRound_hadamard lam C i wire hGate)
    ((targetHadamardOriginalPadEquiv v π wire b (old,left,right)).2)

/-- The exact spent CCZ mask for each stage from the original typed
input and auxiliary keys. -/
def targetNativeCCZReadMask {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Gate lam C) (op : Fin 3 → Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2))
    (old : Fin (Width lam C) → PadPair v) (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (s : Fin 10) : PadWord (targetReadPadWidth v lam C) (targetReadGateStart lam C i.val+s.val) :=
  let select := targetCCZOperandEmbedding lam C i op hGate
  let pads := (targetCCZCompletePadCut select split tracks π (b.order i) (b.ccz i)).reindex
    (old,targetCCZPhysicalFreshPads key)
  nativeReadMaskCast (targetReadRound_ccz lam C i (op 0) (op 1) (op 2) s hGate) (pads.2.1.1 s)

/-- The final packet mask uses the original terminal ordinal. -/
def targetNativeTerminalReadMask {v lam : ℕ} {C : TargetCircuit} (i : Terminal lam C) (p : PadPair v) :
    PadWord (targetReadPadWidth v lam C) (targetReadGateStart lam C (compiledTargetWord lam C).length+i.val) :=
  nativeReadMaskCast (targetReadRound_terminal lam C i) ((useReportWord v).prodCongr (useReportWord v) p)

private theorem width_of_guarded_some {D : Type*} {p : Prop} [Decidable p] (x : Option D) (y : D)
    (h : (if p then x else none) = some y) : p := by
  by_contra hn
  rw [if_neg hn] at h
  cases h

/-- The full chronological Pauli path tests exactly the original
clipped Bell report, all ten selected CCZ reports, and every terminal
decoder. The explicit width checks retain rejecting short transcripts. -/
theorem targetNativePauliPath_passes_literalDecoders {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (old : ℕ → Fin (Width lam C) → PadPair v)
    (left right : Gate lam C → PadPair v)
    (keys : Gate lam C → (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (mask : ∀ k, PadWord (targetReadPadWidth v lam C) k) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let gateStart := targetReadGateStart lam C
    let zStart := gateStart (compiledTargetWord lam C).length
    let pz (i : Terminal lam C) := old (compiledTargetWord lam C).length ((targetTerminalWires lam C)[i])
    let table (i : Fin count) := (Equiv.cast (congrArg (PadWord m) (Nat.zero_add i.val).symm)) (mask i.val)
    let reply (k : ℕ) := (List.ofFn (raw k)).take cap
    let fitH (i : Gate lam C) := 2*(3*7^v) ≤ (reply (gateStart i)).length
    let fitC (i : Gate lam C) := ∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply (gateStart i+s.val)).length
    let fitZ (i : Terminal lam C) := 3*7^v ≤ (reply (zStart+i.val)).length
    let hRead (i : Gate lam C) (wire : Fin (Width lam C)) :=
      if fitH i then decodeBell v π (padComponents _ (old i wire)) (padComponents _ (left i))
        (nativeBellRawPair (pairs := 1) (fun j => (reply (gateStart i)).getD j.val false) 0) else none
    let cRead (i : Gate lam C) :=
      let p := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit (b.ccz i).2.2) (b.order i)) (keys i)
      decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p)
        (targetCCZNativeRawTape v cap (fun s => (step (gateStart i+s.val)).outW.length) (fun s => raw (gateStart i+s.val)))
    let zRead (i : Terminal lam C) :=
      if fitZ i then MeasurementBasis.z.decode v π (padComponents _ (pz i))
        (nativeRawPacket (reports := 1) (fun j => (reply (zStart+i.val)).getD j.val false) 0) else none
    (∀ (i : Gate lam C) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire),
      mask (gateStart i) = targetNativeHadamardReadMask π i wire hGate (b.hadamard i) (old i) (left i) (right i)) →
    (∀ (i : Gate lam C) (op : Fin 3 → Fin (Width lam C)) (_ : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) (j : Fin 3),
      keys i (.inl (Fin.natAdd 3 j)) = padComponents _ (old i (op j))) →
    (∀ (i : Gate lam C) (op : Fin 3 → Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) (s : Fin 10),
      mask (gateStart i+s.val) = targetNativeCCZReadMask π split tracks b i op hGate (old i) (keys i) s) →
    (∀ i, mask (zStart+i.val) = targetNativeTerminalReadMask i (pz i)) →
    ((((∀ (i : Gate lam C) (wire : Fin (Width lam C)), (compiledTargetWord lam C)[i] = .h wire → fitH i) ∧
      (∀ (i : Gate lam C) (a d e : Fin (Width lam C)), (compiledTargetWord lam C)[i] = .ccz a d e → fitC i) ∧ (∀ i, fitZ i)) ∧
      R.passes 0 count (futureUseMasksEquiv m 0 count table)) ↔
    (∀ (i : Gate lam C) (wire : Fin (Width lam C)), (compiledTargetWord lam C)[i] = .h wire → hRead i wire = some (b.hadamard i)) ∧
    (∀ (i : Gate lam C) (a d e : Fin (Width lam C)), (compiledTargetWord lam C)[i] = .ccz a d e → fitC i ∧ cRead i = some (b.ccz i)) ∧
    (∀ i, zRead i = some (output (Fin.cast (targetTerminalWires_length lam C) i)))) := by
  intro R m count gateStart zStart pz table reply fitH fitC fitZ hRead cRead zRead hMaskH hKeys hMaskC hMaskZ
  let test (k : ℕ) := R.select k (R.raw k) + (mask k).1 ∈ R.accept k
  have hH (i : Gate lam C) (wire : Fin (Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
      (hFit : fitH i) : test (gateStart i) ↔ hRead i wire = some (b.hadamard i) := by
    dsimp only [test]
    rw [hMaskH i wire hGate]
    exact targetNativePauliPath_hadamard π cap b output step msg raw i wire hGate (old i) (left i) (right i) hFit
  have hC (i : Gate lam C) (op : Fin 3 → Fin (Width lam C))
      (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) :
      cRead i = some (b.ccz i) ↔ ∀ s : Fin 10, test (gateStart i+s.val) := by
    have hLocal := targetNativePauliPath_ccz π cap b output step msg raw split tracks i op hGate
      (keys i) (old i) (hKeys i op hGate)
    refine hLocal.trans (forall_congr' fun s => ?_)
    dsimp only [test]
    rw [hMaskC i op hGate s]
    rfl
  have hZ (i : Terminal lam C) (hFit : fitZ i) :
      test (zStart+i.val) ↔ zRead i = some (output (Fin.cast (targetTerminalWires_length lam C) i)) := by
    dsimp only [test]
    rw [hMaskZ i]
    exact targetNativePauliPath_terminal π cap b output step msg raw i (pz i) hFit
  have hAll := targetNativePauliPath_passes_byInstruction R mask
  dsimp only at hAll
  constructor
  · rintro ⟨⟨hFitH,hFitC,hFitZ⟩,hPass⟩
    obtain ⟨gH,gC,gZ⟩ := hAll.mp hPass
    refine ⟨fun i wire he => (hH i wire he (hFitH i wire he)).mp (gH i wire he),?_,
      fun i => (hZ i (hFitZ i)).mp (gZ i)⟩
    intro i a d e hGate
    let op : Fin 3 → Fin (Width lam C) := ![a,d,e]
    exact ⟨hFitC i a d e hGate,(hC i op hGate).mpr (gC i a d e hGate)⟩
  · rintro ⟨gH,gC,gZ⟩
    have hFitH (i : Gate lam C) (wire : Fin (Width lam C)) (he : (compiledTargetWord lam C)[i] = .h wire) :
        fitH i := width_of_guarded_some (p := fitH i) _ _ (gH i wire he)
    have hFitZ (i : Terminal lam C) : fitZ i := width_of_guarded_some (p := fitZ i) _ _ (gZ i)
    refine ⟨⟨hFitH,fun i a d e he => (gC i a d e he).1,hFitZ⟩,hAll.mpr ?_⟩
    refine ⟨(fun i wire he => (hH i wire he (hFitH i wire he)).mpr (gH i wire he)),?_,
      (fun i => (hZ i (hFitZ i)).mpr (gZ i))⟩
    intro i a d e hGate
    let op : Fin 3 → Fin (Width lam C) := ![a,d,e]
    exact (hC i op hGate).mp (gC i a d e hGate).2

end

end QSampVerif
