import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHistory

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection Distillation NativeEvalProgram
open scoped Classical

/-- The invariant at an actual CCZ gate supplies its exact loaded
physical input, and each strict adaptive outcome gives the invariant
for the original survivor chart after that compiled gate. -/
theorem targetCCZBoundary_step {v depth base height ambient lam gates reports : ℕ} {C : TargetCircuit}
    {roster : List Str} {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (old : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (magicKeys : RegisterKeys v 3)
    (resources : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (hWithin : TargetResourceWithin global support)
    (hResource : ∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resources g x = resources g y)
    (φ : QState ambient) (hState : TargetPhysicalBoundary global resources support π i.val chart old φ)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) :
    let physicalKeys := targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
    let ordered := targetCCZOrderedPadTable physicalKeys order
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let before := chart.place.trans global
    let curr := targetActiveFutureWires support i.val
    let later := targetActiveFutureWires support (i.val+1)
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (j : Fin 3) b, G.incomingPlace (E (.inl j),b) = magic (j,b)) →
    (∀ (j : Fin 3) b, G.incomingPlace (E (.inr j),b) = before (operand j,b)) →
    (∀ j, keys (E (.inl j)) = magicKeys j) →
    (∀ j, keys (E (.inr j)) = old (operand j)) →
    (∀ p, G.place p ∈ Set.range before ∨ G.place p ∈ curr) →
    (∀ p, G.place p ∉ later) →
    (∀ x, resources i x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
      targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1) →
    (∀ j : OutsideSelection operand, ∀ b, before (j.val,b) ∉ Set.range bank) →
    ∃ history : (TargetCCZOutside bank before → Bool) → ℂ,
      (∀ x, φ x = authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
        encodeRegister v _ π old (fun z (_ : Unit) => targetLogicalStateAt lam C i.val z) (ambientPacketBasis before x).1 () *
        (targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1 * history (fun w => x w.val))) ∧
      ∀ (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord),
        let selected := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
        let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
        decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
          (useBankRawRecord raw) = some decoded →
        ∀ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C)),
        let after := next.place.trans global
        (∀ (j : Fin 3) b, targetCCZSurvivorPlacement G selected (j,b) = after (operand j,b)) →
        (∀ j : OutsideSelection operand, ∀ b, after (j.val,b) = before (j.val,b)) →
        let outKeys := LivePreparedRoster.replaceKeys operand old (nativeUseBoundaryWorkingKeys split tracks π original decoded 10)
        TargetPhysicalBoundary global resources support π (i.val+1) next outKeys
          (targetCCZSharedUsePrefix G.place split tracks (fun _ => selected) raw hCount hGates φ (Fin.last 10)) := by
  intro physicalKeys ordered bank before curr later E hMagic hData hMagicKeys hDataKeys hCurrent hNoLater hFactor hOutside
  obtain ⟨history,hHist,hφ⟩ := hState
  let future := targetRemainingResources resources (i.val+1)
  let wide (x : Qubits ambient) := history (ambientPacketBasis before x).2
  have hLaterCurr : later ⊆ curr := targetActiveFutureWires_antitone support (Nat.le_succ _)
  have hOld (p) : before p ∉ curr := fun h => targetOlderWire_not_future global (chart.place p) (chart.earlier p.1 p.2)
    (targetActiveFutureWires_subset global support hWithin i.val h)
  have hWide (x y : Qubits ambient) (h : ∀ j ∉ curr, x j = y j) : wide x = wide y := by
    apply hHist
    intro j hj
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h j.val hj
  let needed := {w : Fin ambient | w ∉ Set.range bank ∧ w ∉ Set.range before}
  have hBank (j : Fin ambient) : j ∈ Set.range bank ↔ j ∈ Set.range G.place := by
    rw [show Set.range bank = Set.range G.place from targetCCZOrderedBank_range G order]
  have hPast (j : Fin ambient) (hj : j ∉ curr) (hw : j ∉ Set.range before) : j ∈ needed := by
    refine ⟨?_,hw⟩
    intro hb
    obtain ⟨p,rfl⟩ := (hBank j).mp hb
    exact (hCurrent p).elim hw hj
  obtain ⟨reduced,hReduced⟩ := targetHistory_restrict needed wide (fun x y h => by
    apply hHist
    intro j hj
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h j.val (hPast j.val hj j.2))
  let rest (x : Qubits ambient) := future x * wide x
  obtain ⟨ξ,hξ⟩ := targetHistory_restrict needed rest (fun x y h => by
    apply congrArg₂ (· * ·)
    · apply targetRemainingResources_futureWires resources support hResource
      intro j hj
      apply h j
      constructor
      · intro hOn
        obtain ⟨p,rfl⟩ := (hBank j).mp hOn
        exact hNoLater p hj
      · rintro ⟨p,rfl⟩
        exact hOld p (hLaterCurr hj)
    · exact (hReduced x).trans ((congrArg reduced (funext fun j => h j.val j.2)).trans (hReduced y).symm))
  let logical := targetLogicalStateAt lam C i.val
  let live (x : Qubits ambient) := encodeRegister v _ π old (fun z (_ : Unit) => logical z) (ambientPacketBasis before x).1 ()
  let plain (x : Qubits ambient) := live x * resources i x * wide x
  have hSplit : φ = fun x => future x * plain x := by
    funext x
    rw [hφ]
    change targetRemainingResources resources i.val x * (live x * wide x) = _
    rw [targetRemainingResources_succ]
    dsimp only [plain,future,before]
    ac_rfl
  refine ⟨ξ,?_,?_⟩
  · intro x
    rw [hSplit]
    change future x * plain x = _
    unfold plain
    have hRef : ξ (fun w : TargetCCZOutside bank before => x w.val) = future x * wide x := (hξ x).symm
    rw [hFactor x,hRef]
    unfold live
    ac_rfl
  intro raw decoded selected original hDecode next after hAfter hKeep outKeys
  have hFuture (x y : Qubits ambient) (h : ∀ j ∉ Set.range G.place, x j = y j) : future x = future y := by
    apply targetRemainingResources_futureWires resources support hResource
    intro j hj
    apply h j
    rintro ⟨p,rfl⟩
    exact hNoLater p hj
  have hPlain (x y : Qubits ambient) (h : ∀ j ∉ later, x j = y j) : plain x = plain y := by
    have hLive : live x = live y := by
      have hBasis : (ambientPacketBasis before x).1 = (ambientPacketBasis before y).1 := by
        funext a b
        rw [ambientPacketBasis_used,ambientPacketBasis_used]
        exact congrArg packetBit (h _ (fun hj => hOld (a,finProdFinEquiv b) (hLaterCurr hj)))
      simp only [live,hBasis]
    have hResource' : resources i x = resources i y := hResource i x y (fun w hw => by
      obtain ⟨a,_,ha,rfl⟩ := hWithin i w hw
      exact h (global a) (fun h' => targetOlderWire_not_future global a ha
        (targetActiveFutureWires_subset global support hWithin (i.val+1) h')))
    unfold plain
    rw [hLive,hResource',hWide x y (fun j hj => h j (fun hk => hj (hLaterCurr hk)))]
  have hLoad (x : Qubits ambient) : plain x =
      authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 * live x *
      (targetCCZPreparedAuxColumn π ordered (ambientPacketBasis bank x).1 * reduced (fun w => x w.val)) := by
    unfold plain
    rw [hFactor x,hReduced x]
    ac_rfl
  obtain ⟨outHistory,hOutSupport,hOut⟩ := targetCCZHistory_step G fallback split tracks π order keys raw hCount hGates
    decoded before after operand i hGate old magic magicKeys future later hMagic hData hMagicKeys hDataKeys
    hAfter hKeep hDecode hNoLater hFuture hOutside reduced plain hLoad hPlain
  rw [hSplit]
  exact ⟨outHistory,hOutSupport,hOut⟩

end QSampVerif
