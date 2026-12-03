import Theorems.Lem_QSampVerif_ProtocolTargetCCZActiveGeometry
import Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace
import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory
import Theorems.Lem_QSampVerif_CCZNativeLocalInitial

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation

/-- The reference for the local injection retains every other logical data
packet in its original physical basis, plus the surrounding reference. -/
def targetCCZRegisterReference {Ref : Type*} {v logical ambient : ℕ}
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range place)
    (memory : AmbientPacketReference place → Ref) (r : AmbientPacketReference place) :
    (OutsideSelection operand → Report v) × Ref :=
  (fun i p => packetBit (r ⟨before (i.val,finProdFinEquiv p),hOutside i _⟩),memory r)

private theorem targetCCZFocus_replace {Ref : Type*} {v logical : ℕ} (operand : Fin 3 ↪ Fin logical)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3)
    (ψ : Qubits logical → Ref → ℂ) :
    focusSelectedRegister operand π (LivePreparedRoster.replaceKeys operand old next) ψ =
      focusSelectedRegister operand π old ψ := by
  funext b r
  unfold focusSelectedRegister
  have h (i : OutsideSelection operand) : LivePreparedRoster.replaceKeys operand old next i.val = old i.val :=
    LivePreparedRoster.replaceKeys_kept operand old next i.val (fun j he => i.2 ⟨j,he⟩)
  simp only [h]

/-- The input and output of the original target CCZ local bank rejoin the
full live-register encoding. Only the three selected physical addresses
and masks move, and the resulting gate is on the original logical slots. -/
theorem targetCCZWholeRegister_basis {Ref : Type*} {v logical ambient : ℕ}
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical) (chosen : Fin 3 → Bool)
    (hInput : ∀ (i : Fin 3) j, place (useBankPacketIndex (.inl ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr i))),j) = before (operand i,j))
    (hOutput : ∀ (i : Fin 3) j, place (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j))
    (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range place)
    (hKeep : ∀ i : OutsideSelection operand, ∀ j, after (i.val,j) = before (i.val,j))
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v logical) (next : RegisterKeys v 3)
    (ψ : Qubits logical → Ref → ℂ) (memory : AmbientPacketReference place → Ref) (x : Qubits ambient) :
    let bank := ambientPacketBasis place x
    let r := targetCCZRegisterReference place before operand hOutside memory
    let localInput (z : Qubits 3) (t : AmbientPacketReference place) := focusSelectedRegister operand π old ψ z (r t)
    let data (i : Fin 3) := bank.1 (useBankPacketIndex (.inl ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr i))))
    let work (i : Fin 3) := bank.1 (useBankPacketIndex (useBankWorkingRole chosen 10 i))
    let keys := LivePreparedRoster.replaceKeys operand old next
    (encodeRegister v logical π old ψ (ambientPacketBasis before x).1 (memory bank.2) =
      encodeRegister v 3 π (old ∘ operand) localInput data bank.2) ∧
    (encodeRegister v logical π keys (logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) ψ)
      (ambientPacketBasis after x).1 (memory bank.2) =
        encodeRegister v 3 π next (logicalInstruction (.ccz 0 1 2) localInput) work bank.2) := by
  intro bank r localInput data work keys
  have hData : (ambientPacketBasis before x).1 ∘ operand = data := by
    funext i p
    change (ambientPacketBasis before x).1 (operand i) p = bank.1 _ p
    rw [ambientPacketBasis_used,show bank.1 _ p = _ from ambientPacketBasis_used place x _ p,hInput]
  have hWork : (ambientPacketBasis after x).1 ∘ operand = work := by
    funext i p
    change (ambientPacketBasis after x).1 (operand i) p = bank.1 _ p
    rw [ambientPacketBasis_used,show bank.1 _ p = _ from ambientPacketBasis_used place x _ p,hOutput]
  have hRef : (fun i : OutsideSelection operand => (ambientPacketBasis before x).1 i.val) = (r bank.2).1 := by
    funext i p
    rw [ambientPacketBasis_used]
    let j := finProdFinEquiv p
    have h := ambientPacketBasis_unused place x ⟨before (i.val,j),hOutside i j⟩
    exact (congrArg packetBit h).symm
  have hRefAfter : (fun i : OutsideSelection operand => (ambientPacketBasis after x).1 i.val) = (r bank.2).1 := by
    rw [← hRef]
    funext i p
    rw [ambientPacketBasis_used,ambientPacketBasis_used,hKeep]
  have hMem : (r bank.2).2 = memory bank.2 := rfl
  constructor
  · rw [encodeRegister_select operand,hData,hRef,← hMem,Prod.eta]
    rfl
  · have hKeys : keys ∘ operand = next := funext fun i => LivePreparedRoster.replaceKeys_written operand old next i
    rw [encodeRegister_select operand,hKeys,hWork,hRefAfter,← hMem,Prod.eta]
    rw [targetCCZFocus_replace,focusSelectedRegister_ccz]
    rfl

/-- Load the effective target injection with the original authenticated
root packets, the full current live ciphertext, and the original
fresh auxiliaries. The decomposition works for any entangled data. -/
theorem targetCCZWholeRegister_initial {Ref : Type*} {v base height logical ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (decoded : UseDecodedRecord) (before : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (operand : Fin 3 ↪ Fin logical) (old : RegisterKeys v logical) (ψ : Qubits logical → Ref → ℂ)
    (magic : Fin 3 × Fin (3*7^v) ↪ Fin ambient) (magicKeys : RegisterKeys v 3) :
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let chosen := useDecodedBit decoded.2.2
    let original := targetCCZSelectedOriginalPads G fallback tracks (orderedNativeUseMembers chosen order) keys
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inl i),j) = magic (i,j)) →
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inr i),j) = before (operand i,j)) →
    (∀ i, keys (E (.inl i)) = magicKeys i) →
    (∀ i, keys (E (.inr i)) = old (operand i)) →
    ∀ (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range bank)
      (memory : AmbientPacketReference bank → Ref)
      (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → AmbientPacketReference bank → ℂ)
      (x : Qubits ambient),
      let a := ambientPacketBasis bank x
      let spectator := targetCCZRegisterReference bank before operand hOutside memory
      let localInput (b : Qubits 3) (r : AmbientPacketReference bank) :=
        focusSelectedRegister operand π old ψ b (spectator r)
      ambientPacketState bank (literalLocalCCZInput split tracks chosen 0 π original raw decoded localInput extra) x =
        authenticatedMagicColumn π magicKeys (ambientPacketBasis magic x).1 *
          encodeRegister v logical π old ψ (ambientPacketBasis before x).1 (memory a.2) *
          (literalLocalUseResourceTail split tracks chosen 0 π (literalUseReplayAux split tracks π original decoded) 0 a.1 *
            extra (literalUseInactiveBankBasis chosen a.1) a.2) := by
  intro bank chosen original E hMagic hData hMagicKey hDataKey hOutside memory extra x a spectator localInput
  let inRows : RegisterBasis v 6 := fun j => a.1 (useBankPacketIndex (.inl j))
  let initial : RegisterKeys v 6 := fun j => originalNativeUseKeys original (useWire j)
  have hInitial : initial = keys := funext (targetCCZSelectedOriginalPads_incoming G fallback tracks
    (orderedNativeUseMembers chosen order) keys)
  have hInitialMagic : initial ∘ Fin.castAdd 3 = magicKeys := by
    rw [hInitial]
    exact funext hMagicKey
  have hInitialData : initial ∘ Fin.natAdd 3 = old ∘ operand := by
    rw [hInitial]
    exact funext hDataKey
  have hWorking := targetCCZOrderedWorkingPlace_initial G chosen order
  have hWork (i : Fin 6) (j : Fin (3*7^v)) : bank (useBankPacketIndex (.inl i),j) = G.incomingPlace (i,j) := by
    have h := congrArg (fun f : Fin 6 × Fin (3*7^v) ↪ Fin ambient => f (i,j)) hWorking
    convert h using 1
    fin_cases i <;> rfl
  have hMagicRows : inRows ∘ Fin.castAdd 3 = (ambientPacketBasis magic x).1 := by
    funext i p
    change a.1 _ p = _
    rw [show a.1 _ p = _ from ambientPacketBasis_used bank x _ p,ambientPacketBasis_used,hWork]
    exact congrArg (fun y => packetBit (x y)) (hMagic i _)
  have hDataRows : inRows ∘ Fin.natAdd 3 = (ambientPacketBasis before x).1 ∘ operand := by
    funext i p
    change a.1 _ p = (ambientPacketBasis before x).1 (operand i) p
    rw [show a.1 _ p = _ from ambientPacketBasis_used bank x _ p,ambientPacketBasis_used,hWork]
    exact congrArg (fun y => packetBit (x y)) (hData i _)
  have hRef : (fun i : OutsideSelection operand => (ambientPacketBasis before x).1 i.val) = (spectator a.2).1 := by
    funext i p
    rw [ambientPacketBasis_used]
    exact (congrArg packetBit (ambientPacketBasis_unused bank x ⟨before (i.val,finProdFinEquiv p),hOutside i _⟩)).symm
  have hDataEncode : encodeRegister v 3 π (old ∘ operand) localInput ((ambientPacketBasis before x).1 ∘ operand) a.2 =
      encodeRegister v logical π old ψ (ambientPacketBasis before x).1 (memory a.2) := by
    rw [encodeRegister_select operand,hRef]
    rfl
  change literalLocalCCZInput split tracks chosen 0 π original raw decoded localInput extra a.1 a.2 = _
  rw [literalLocalCCZInput_initial]
  change authenticatedMagicColumn π (initial ∘ Fin.castAdd 3) (inRows ∘ Fin.castAdd 3) *
    encodeRegister v 3 π (initial ∘ Fin.natAdd 3) localInput (inRows ∘ Fin.natAdd 3) a.2 * _ = _
  rw [hInitialMagic,hInitialData,hMagicRows,hDataRows,hDataEncode]

/-- A strict honest target CCZ acts on the three named slots of the
entire live register. In the new physical chart, the same arbitrary
logical reference and every unaffected private key survive. -/
theorem targetCCZWholeRegister_orderedAction {Ref : Type*}
    {v base height logical ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (old : RegisterKeys v logical) (ψ : Qubits logical → Ref → ℂ) :
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let chosen := useDecodedBit decoded.2.2
    let selected := orderedNativeUseMembers chosen order
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ (i : Fin 3) j, G.incomingPlace (E (.inr i),j) = before (operand i,j)) →
    (∀ (i : Fin 3) j, targetCCZSurvivorPlacement G selected (i,j) = after (operand i,j)) →
    ∀ (hOutside : ∀ i : OutsideSelection operand, ∀ j, before (i.val,j) ∉ Set.range bank),
    (∀ i : OutsideSelection operand, ∀ j, after (i.val,j) = before (i.val,j)) →
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    ∀ (memory : AmbientPacketReference bank → Ref)
      (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → AmbientPacketReference bank → ℂ)
      (φ : QState ambient),
    let spectator := targetCCZRegisterReference bank before operand hOutside memory
    let localInput (b : Qubits 3) (r : AmbientPacketReference bank) :=
      focusSelectedRegister operand π old ψ b (spectator r)
    φ = ambientPacketState bank (literalLocalCCZInput split tracks chosen 0 π original raw decoded localInput extra) →
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    let finKeys := nativeUseBoundaryWorkingKeys split tracks π original decoded 10
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      ∀ x : Qubits ambient,
        let physical := ambientPacketBasis bank x
        let terminal := localTerminalUseBasis v split tracks chosen 0 physical.1
        let coeff := nativeAcceptedCoeff split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
          (useBankRawRecord raw) terminal.1.2
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates φ (Fin.last 10) x =
          if terminal.1.1 = raw then coeff *
            encodeRegister v logical π (LivePreparedRoster.replaceKeys operand old finKeys)
              (logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) ψ)
              (ambientPacketBasis after x).1 (memory physical.2) * extra terminal.2.2 physical.2
          else 0 := by
  intro bank chosen selected original E hInput hOutput hOutside hKeep hDecode memory extra φ spectator localInput hφ
    seed pad reply advance finKeys
  obtain ⟨states,hAt,hMember,hLive,hPhysical⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys raw
    hCount hGates decoded hDecode
  obtain ⟨states',hAt',hMember',hAction⟩ := targetCCZHonestReplay_orderedAction G fallback split tracks π order keys raw
    hCount hGates decoded hDecode localInput extra
  have hStates : states' = states := by
    funext j
    exact Option.some.inj ((hAt' j).symm.trans (hAt j))
  subst states'
  refine ⟨states,hAt,?_⟩
  intro x physical terminal coeff
  rw [hφ,show targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
    raw hCount hGates (ambientPacketState bank (literalLocalCCZInput split tracks chosen 0 π original raw decoded localInput extra))
    (Fin.last 10) = _ from hAction]
  have hFirst (i : Fin 3) (j : Fin (3*7^v)) : bank (useBankPacketIndex (.inl (E (.inr i))),j) = before (operand i,j) := by
    have h := congrArg (fun f : Fin 6 × Fin (3*7^v) ↪ Fin ambient => f (E (.inr i),j))
      (targetCCZOrderedWorkingPlace_initial G chosen order)
    exact h.trans (hInput i j)
  have hLast (i : Fin 3) (j : Fin (3*7^v)) : bank (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j) := by
    have h := congrArg (fun f : Fin 3 × Fin (3*7^v) ↪ Fin ambient => f (i,j))
      (targetCCZOrderedWorkingPlace_survivor G chosen order)
    exact h.trans (hOutput i j)
  have hBasis := (targetCCZWholeRegister_basis bank before after operand chosen hFirst hLast hOutside hKeep π old finKeys ψ memory x).2
  change _ = encodeRegister v 3 π finKeys (logicalInstruction (.ccz 0 1 2) localInput) terminal.2.1 physical.2 at hBasis
  change (if terminal.1.1 = raw then coeff * _ * extra terminal.2.2 physical.2 else 0) = _
  congr 1
  rw [hBasis]
  exact congrArg (fun k => coeff * encodeRegister v 3 π k (logicalInstruction (.ccz 0 1 2) localInput) terminal.2.1 physical.2 *
    extra terminal.2.2 physical.2) hLive

end QSampVerif
