import Theorems.Lem_QSampVerif_ProtocolTargetCCZWholeRegister

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation PauliBinary

/-- Wires outside both the local injection and the old live register
carry the same surrounding resource and history state before and after
the target operation. -/
abbrev TargetCCZOutside {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) :=
  {w : Fin ambient // w ∉ Set.range bank ∧ w ∉ Set.range before}

/-- The local physical reference consists of every other live packet and
the untouched coordinates outside both the live register and the bank. -/
noncomputable def targetCCZOutsideEquiv {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (hIn : ∀ i j, before (operand i,j) ∈ Set.range bank)
    (hOutside : ∀ u : OutsideSelection operand, ∀ j, before (u.val,j) ∉ Set.range bank) :
    AmbientPacketReference bank ≃ (OutsideSelection operand → Report v) × (TargetCCZOutside bank before → Bool) := by
  let left (p : OutsideSelection operand × Fin (3*7^v)) : {w : Fin ambient // w ∉ Set.range bank} :=
    ⟨before (p.1.val,p.2),hOutside p.1 p.2⟩
  let right (w : TargetCCZOutside bank before) : {w : Fin ambient // w ∉ Set.range bank} := ⟨w.val,w.2.1⟩
  let slots := Sum.elim left right
  have hInj : Function.Injective slots := by
    intro s t he
    rcases s with s | s <;> rcases t with t | t
    · have h : (s.1.val,s.2) = (t.1.val,t.2) := before.injective (congrArg Subtype.val he)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (congrArg (fun p : Fin logical × Fin (3*7^v) => p.2) h))
    · exact (t.2.2 ⟨(s.1.val,s.2),congrArg Subtype.val he⟩).elim
    · exact (s.2.2 ⟨(t.1.val,t.2),(congrArg Subtype.val he).symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun w : {w : Fin ambient // w ∉ Set.range bank} => w.val) he))
  have hSurj : Function.Surjective slots := by
    intro w
    by_cases h : w.val ∈ Set.range before
    · obtain ⟨⟨u,j⟩,he⟩ := h
      have hu : u ∉ Set.range operand := by
        rintro ⟨i,rfl⟩
        exact w.2 (he ▸ hIn i j)
      exact ⟨.inl (⟨u,hu⟩,j),Subtype.ext he⟩
    · exact ⟨.inr ⟨w.val,w.2,h⟩,rfl⟩
  let e := Equiv.ofBijective slots ⟨hInj,hSurj⟩
  let report := (Equiv.curry (OutsideSelection operand) (Fin (3*7^v)) Bool).trans
    (Equiv.piCongrRight fun _ => (bitsEquiv (3*7^v)).symm.trans ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (ZMod 2)))))
  exact ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)).trans
    (report.prodCongr (Equiv.refl _))

theorem targetCCZOutsideEquiv_apply {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (hIn : ∀ i j, before (operand i,j) ∈ Set.range bank)
    (hOutside : ∀ u : OutsideSelection operand, ∀ j, before (u.val,j) ∉ Set.range bank)
    (r : AmbientPacketReference bank) :
    targetCCZOutsideEquiv bank before operand hIn hOutside r =
      (fun u p => packetBit (r ⟨before (u.val,finProdFinEquiv p),hOutside u _⟩),fun w => r ⟨w.val,w.2.1⟩) := rfl

/-- A terminal packet other than a surviving working packet is outside
the entire subsequent live register, even before the other resources
have been traced or measured. -/
theorem targetCCZTerminal_disjoint {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (after : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (operand : Fin 3 ↪ Fin logical) (chosen : Fin 3 → Bool)
    (hOut : ∀ i j, bank (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j))
    (hRest : ∀ u : OutsideSelection operand, ∀ j, after (u.val,j) ∉ Set.range bank)
    (p : UseBankPacket) (hDead : ∀ i : Fin 3, p ≠ useBankWorkingRole chosen 10 i) (j : Fin (3*7^v)) :
    bank (useBankPacketIndex p,j) ∉ Set.range after := by
  rintro ⟨⟨u,k⟩,he⟩
  by_cases hu : u ∈ Set.range operand
  · obtain ⟨i,rfl⟩ := hu
    have hd := bank.injective ((hOut i k).trans he)
    exact hDead i ((useBankPacketIndex.injective (congrArg Prod.fst hd)).symm)
  · exact hRest ⟨u,hu⟩ k ⟨(useBankPacketIndex p,j),he.symm⟩

/-- The strict CCZ branch factor on the original records is entirely a
function of the complement of the new live register chart. This includes
its original raw guards, six lower reports and all inactive packets. -/
theorem targetCCZTerminalSpectator_off {v logical ambient : ℕ}
    (bank : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient)
    (operand : Fin 3 ↪ Fin logical) (chosen : Fin 3 → Bool)
    (hOut : ∀ i j, bank (useBankPacketIndex (useBankWorkingRole chosen 10 i),j) = after (operand i,j))
    (hKeep : ∀ u : OutsideSelection operand, ∀ j, after (u.val,j) = before (u.val,j))
    (hOutside : ∀ u : OutsideSelection operand, ∀ j, before (u.val,j) ∉ Set.range bank)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (coeff : (Fin 3 → Fin 2 → Report v) → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → (TargetCCZOutside bank before → Bool) → ℂ) :
    let ξ (x : Qubits ambient) :=
      let a := ambientPacketBasis bank x
      let term := localTerminalUseBasis v split tracks chosen 0 a.1
      if term.1.1 = raw then coeff term.1.2 * extra term.2.2 (fun w => x w.val) else 0
    ∃ rest : AmbientPacketReference after → ℂ,
      ∀ x, ξ x = rest (ambientPacketBasis after x).2 := by
  classical
  intro ξ
  have hRest (u : OutsideSelection operand) (j : Fin (3*7^v)) : after (u.val,j) ∉ Set.range bank := by
    rw [hKeep]
    exact hOutside u j
  have hOldRest (w : TargetCCZOutside bank before) : w.val ∉ Set.range after := by
    rintro ⟨⟨u,j⟩,he⟩
    by_cases hu : u ∈ Set.range operand
    · obtain ⟨r,rfl⟩ := hu
      exact w.2.1 ⟨_,(hOut r j).trans he⟩
    · exact w.2.2 ⟨(u,j),(hKeep ⟨u,hu⟩ j).symm.trans he⟩
  refine ⟨fun r => ξ ((ambientPacketBasis after).symm (fun _ _ => 0,r)),?_⟩
  intro x
  let y := (ambientPacketBasis after).symm (fun _ _ => 0,(ambientPacketBasis after x).2)
  have hAgree (w : Fin ambient) (hw : w ∉ Set.range after) : x w = y w := by
    change (ambientPacketBasis after x).2 ⟨w,hw⟩ = (ambientPacketBasis after y).2 ⟨w,hw⟩
    exact (congrFun (congrArg Prod.snd ((ambientPacketBasis after).apply_symm_apply
      (fun _ _ => 0,(ambientPacketBasis after x).2))) ⟨w,hw⟩).symm
  have hPackets (p : UseBankPacket) (hp : ∀ i : Fin 3, p ≠ useBankWorkingRole chosen 10 i) :
      (ambientPacketBasis bank x).1 (useBankPacketIndex p) = (ambientPacketBasis bank y).1 (useBankPacketIndex p) := by
    funext j
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (hAgree _ (targetCCZTerminal_disjoint bank after operand chosen hOut hRest p hp _))
  let term (w : Qubits ambient) := localTerminalUseBasis v split tracks chosen 0 (ambientPacketBasis bank w).1
  have hRaw : (term x).1.1 = (term y).1.1 := by
    funext s r
    dsimp only [term,localTerminalUseBasis_apply]
    rw [localUseRecordBasis_raw,localUseRecordBasis_raw]
    exact hPackets _ (terminalRaw_ne_work split tracks chosen 0 ⟨s,r⟩)
  have hLower : (term x).1.2 = (term y).1.2 := by
    funext g r
    dsimp only [term,localTerminalUseBasis_apply,useBankLowerReport]
    exact hPackets _ (fun i => (terminalWork_ne_lower chosen i (g,r)).symm)
  have hExtra : (term x).2.2 = (term y).2.2 := by
    funext g r
    dsimp only [term,localTerminalUseBasis_apply]
    exact hPackets (terminalInactiveSlot chosen (g,r)) (fun i => (terminalWork_ne_inactive chosen i (g,r)).symm)
  have hHistory : (fun w : TargetCCZOutside bank before => x w.val) = fun w => y w.val :=
    funext fun w => hAgree w.val (hOldRest w)
  change ξ x = ξ y
  change (if (term x).1.1 = raw then coeff (term x).1.2 * extra (term x).2.2 (fun w => x w.val) else 0) =
    (if (term y).1.1 = raw then coeff (term y).1.2 * extra (term y).2.2 (fun w => y w.val) else 0)
  rw [hRaw,hLower,hExtra,hHistory]

/-- On a product input of the live ciphertext and its enclosing resource
state, the actual ten-command branch returns the next encoded logical
register tensored with a state on its physical complement. -/
theorem targetCCZWholeRegister_product {v base height logical ambient gates reports : ℕ}
    {roster : List Str} {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord)
    (before after : Fin logical × Fin (3*7^v) ↪ Fin ambient) (operand : Fin 3 ↪ Fin logical)
    (old : RegisterKeys v logical) (ψ : QState logical) :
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
    ∀ (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → (TargetCCZOutside bank before → Bool) → ℂ)
      (φ : QState ambient),
    let spectator := targetCCZRegisterReference bank before operand hOutside (fun _ => ())
    let localInput (b : Qubits 3) (r : AmbientPacketReference bank) :=
      focusSelectedRegister operand π old (fun x (_ : Unit) => ψ x) b (spectator r)
    let external (u : Fin 3 → GadgetMemberEndpoint 2 → Report v) (r : AmbientPacketReference bank) :=
      extra u (fun w => r ⟨w.val,w.2.1⟩)
    φ = ambientPacketState bank (literalLocalCCZInput split tracks chosen 0 π original raw decoded localInput external) →
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    let finKeys := nativeUseBoundaryWorkingKeys split tracks π original decoded 10
    let image := logicalInstruction (.ccz (operand 0) (operand 1) (operand 2)) (fun b (_ : Unit) => ψ b)
    ∃ states : Fin 11 → NativeCCZKeyState v, (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      ∃ rest : AmbientPacketReference after → ℂ,
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates φ (Fin.last 10) = ambientPacketState after (fun a r =>
            encodeRegister v logical π (LivePreparedRoster.replaceKeys operand old finKeys) image a () * rest r) := by
  classical
  intro bank chosen selected original E hIn hOut hOutside hKeep hDecode extra φ spectator localInput external hφ seed pad reply
    advance finKeys image
  obtain ⟨states,hAt,hAction⟩ := targetCCZWholeRegister_orderedAction G fallback split tracks π order keys raw hCount hGates decoded
    before after operand old (fun b (_ : Unit) => ψ b) hIn hOut hOutside hKeep hDecode (fun _ => ()) external φ hφ
  have hRead (r : Fin 3) (j : Fin (3*7^v)) : bank (useBankPacketIndex (useBankWorkingRole chosen 10 r),j) = after (operand r,j) := by
    exact (congrArg (fun p : Fin 3 × Fin (3*7^v) ↪ Fin ambient => p (r,j))
      (targetCCZOrderedWorkingPlace_survivor G chosen order)).trans (hOut r j)
  let coefficient := nativeAcceptedCoeff split tracks π (originalNativeUseAux original) (originalNativeUseKeys original) (useBankRawRecord raw)
  obtain ⟨rest,hRest⟩ := targetCCZTerminalSpectator_off bank before after operand chosen hRead hKeep hOutside split tracks raw coefficient extra
  refine ⟨states,hAt,rest,?_⟩
  funext x
  refine (hAction x).trans ?_
  let a := ambientPacketBasis bank x
  let term := localTerminalUseBasis v split tracks chosen 0 a.1
  let value := encodeRegister v logical π (LivePreparedRoster.replaceKeys operand old finKeys) image (ambientPacketBasis after x).1 ()
  change (if term.1.1 = raw then coefficient term.1.2 * value * external term.2.2 a.2 else 0) =
    value * rest (ambientPacketBasis after x).2
  refine Eq.trans ?_ (congrArg (value * ·) (hRest x))
  change (if term.1.1 = raw then coefficient term.1.2 * value * external term.2.2 a.2 else 0) =
    value * (if term.1.1 = raw then coefficient term.1.2 * extra term.2.2 (fun w => x w.val) else 0)
  by_cases hh : term.1.1 = raw
  · rw [if_pos hh,if_pos hh]
    change coefficient term.1.2 * value * extra term.2.2 (fun w => x w.val) =
      value * (coefficient term.1.2 * extra term.2.2 (fun w => x w.val))
    ring
  · rw [if_neg hh,if_neg hh,mul_zero]

end QSampVerif
