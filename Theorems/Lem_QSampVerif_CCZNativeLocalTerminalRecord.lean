import Theorems.Lem_QSampVerif_CCZNativeLocalRecordChart

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection GardenHose Distillation
open scoped Classical

private abbrev TerminalUseSlot := LocalUseRecordSlot ⊕ (Fin 3 ⊕ (Fin 3 × GadgetMemberEndpoint 2))

def terminalInactiveSlot (selected : Fin 3 → Bool) (p : Fin 3 × GadgetMemberEndpoint 2) : UseBankPacket :=
  .inr (.inr (.inl (p.1,((!selected p.1,p.2.1),p.2.2))))

private theorem inactiveSlot_injective (selected : Fin 3 → Bool) : Function.Injective (terminalInactiveSlot selected) := by
  rintro ⟨g,⟨e,a⟩⟩ ⟨h,⟨f,b⟩⟩ hEq
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq))
  refine Prod.ext (congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.1) he) (Prod.ext ?_ ?_)
  · exact congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2) he
  · exact congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.2) he

private theorem activeSlot_ne_inactive (selected : Fin 3 → Bool) (g : Fin 3) (e : GadgetMemberEndpoint 2)
    (p : Fin 3 × GadgetMemberEndpoint 2) :
    (.inr (.inr (.inl (g,((selected g,e.1),e.2)))) : UseBankPacket) ≠ terminalInactiveSlot selected p := by
  rintro h
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  have hG : g = p.1 := congrArg Prod.fst he
  have hB := congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.1) he
  change selected g = !selected p.1 at hB
  rw [hG] at hB
  cases hChoice : selected p.1 <;> simp [hChoice] at hB

theorem terminalWork_ne_inactive (selected : Fin 3 → Bool) (r : Fin 3) (p : Fin 3 × GadgetMemberEndpoint 2) :
    useBankWorkingRole selected 10 r ≠ terminalInactiveSlot selected p := by
  fin_cases r
  · exact activeSlot_ne_inactive selected 1 ((false,false,0),1) p
  · exact activeSlot_ne_inactive selected 2 ((false,false,0),1) p
  · intro he
    cases he

theorem terminalWork_ne_lower (selected : Fin 3 → Bool) (r : Fin 3) (p : Fin 3 × Fin 2) :
    useBankWorkingRole selected 10 r ≠ useBankLowerSlot selected p.1 p.2 := by
  fin_cases r
  · intro h
    have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
    have hTrack : false = true := congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2.2.1) he
    cases hTrack
  · intro h
    have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
    have hTrack : false = true := congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2.2.1) he
    cases hTrack
  · intro h
    cases h

theorem terminalWork_readTime (selected : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) :
    cczUsePacketReadTime (nativeLocalBankResolve i (useBankWorkingRole selected 10 r)) = none := by
  fin_cases r
  · rfl
  · rfl
  · change (match CCZNodeAuxPacket.hadamardRoster.symm
      (CCZNodeAuxPacket.hadamardRoster (.inl (i,3))) with
      | .inl (_,g) => if (1 : Fin 2) = 0 then some (cczUseOpenHadamard g) else ![some 1,some 3,some 8,none] g
      | .inr _ => none) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem terminalRaw_ne_work (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : LocalUseRawSlot) (r : Fin 3) :
    nativeLocalUseRole split tracks selected i a.1 ((cczUseReadWord a.1).get a.2) ≠ useBankWorkingRole selected 10 r := by
  intro he
  have h := congrArg (cczUsePacketReadTime ∘ nativeLocalBankResolve i) he
  change cczUsePacketReadTime (nativeLocalBankResolve i
    (nativeLocalUseRole split tracks selected i a.1 ((cczUseReadWord a.1).get a.2))) =
      cczUsePacketReadTime (nativeLocalBankResolve i (useBankWorkingRole selected 10 r)) at h
  rw [nativeLocalUseRawRole_time,terminalWork_readTime] at h
  cases h

private theorem terminalRaw_ne_inactive (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : LocalUseRawSlot) (p : Fin 3 × GadgetMemberEndpoint 2) :
    nativeLocalUseRole split tracks selected i a.1 ((cczUseReadWord a.1).get a.2) ≠ terminalInactiveSlot selected p := by
  let member := fun _ : Fin 14 => selected
  let goal (r : CCZResolvedUsePacket) := r ≠ nativeLocalBankResolve i (terminalInactiveSlot selected p)
  intro he
  have hq := congrArg (nativeLocalBankResolve i) he
  rw [nativeLocalUseRole_resolve] at hq
  have h := cczUseReadRole_selected_cases split tracks member i goal
    (fun r => by intro he; cases he) (fun g e => by intro he; cases he)
    (fun g e => by
      intro he
      exact activeSlot_ne_inactive selected g e p (nativeLocalBankResolve_injective i he))
    (fun g e => by intro he; cases he) a.1 ((cczUseReadWord a.1).get a.2)
  exact h hq

private noncomputable def terminalUseSlotIndex (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) : TerminalUseSlot → Fin (Fintype.card UseBankPacket) :=
  Sum.elim (localUseRecordIndex split tracks selected i)
    (useBankPacketIndex ∘ Sum.elim (useBankWorkingRole selected 10) (terminalInactiveSlot selected))

private theorem terminalUseSlotIndex_injective (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) :
    Function.Injective (terminalUseSlotIndex split tracks selected i) := by
  let record := localUseRecordIndex split tracks selected i
  have hOther (r : LocalUseRecordSlot) (p : Fin 3 ⊕ (Fin 3 × GadgetMemberEndpoint 2)) :
      record r ≠ useBankPacketIndex (Sum.elim (useBankWorkingRole selected 10) (terminalInactiveSlot selected) p) := by
    intro he
    rcases r with a | a <;> rcases p with j | j
    · exact terminalRaw_ne_work split tracks selected i a j (useBankPacketIndex.injective he)
    · exact terminalRaw_ne_inactive split tracks selected i a j (useBankPacketIndex.injective he)
    · exact terminalWork_ne_lower selected j a (useBankPacketIndex.injective he.symm)
    · exact activeSlot_ne_inactive selected a.1 ((false,true,a.2),1) j (useBankPacketIndex.injective he)
  intro r p he
  rcases r with r | (r | r) <;> rcases p with p | (p | p)
  · exact congrArg Sum.inl (record.injective he)
  · exact (hOther r (.inl p) he).elim
  · exact (hOther r (.inr p) he).elim
  · exact (hOther p (.inl r) he.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (useBankWorkingRole_injective selected 10 (useBankPacketIndex.injective he))
  · exact (terminalWork_ne_inactive selected r p (useBankPacketIndex.injective he)).elim
  · exact (hOther p (.inr r) he.symm).elim
  · exact (terminalWork_ne_inactive selected p r (useBankPacketIndex.injective he.symm)).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (inactiveSlot_injective selected (useBankPacketIndex.injective he))

private theorem terminalUseSlot_card : Fintype.card TerminalUseSlot = Fintype.card UseBankPacket := by
  simp only [TerminalUseSlot,LocalUseRecordSlot,LocalUseRawSlot,UseBankPacket,UseBankAux,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_bool]
  decide

private noncomputable def terminalUseSlotEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) : TerminalUseSlot ≃ Fin (Fintype.card UseBankPacket) :=
  Equiv.ofBijective (terminalUseSlotIndex split tracks selected i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨terminalUseSlotIndex_injective split tracks selected i,by
      rw [Fintype.card_fin,terminalUseSlot_card]⟩)

/-- The terminal bank basis gives all original raw packet words, the
lower outputs, the three working outputs and the unselected resources. -/
noncomputable def localTerminalUseBasis (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) :
    RegisterBasis v (Fintype.card UseBankPacket) ≃
      (CCZGlobalPreparationLayout.UseBankReports v × (Fin 3 → Fin 2 → Report v)) ×
        (RegisterBasis v 3 × (Fin 3 → GadgetMemberEndpoint 2 → Report v)) :=
  let e := terminalUseSlotEquiv split tracks selected i
  let raw := (Equiv.sumArrowEquivProdArrow LocalUseRawSlot (Fin 3 × Fin 2) (Report v)).trans
    ((Equiv.piCurry (α := Fin 10) (β := fun s => Fin (cczUseReadWord s).length) (fun _ _ => Report v)).prodCongr
      (Equiv.curry _ _ _))
  let final := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3 × GadgetMemberEndpoint 2) (Report v)).trans
    ((Equiv.refl _).prodCongr (Equiv.curry _ _ _))
  ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans (raw.prodCongr final)

theorem localTerminalUseBasis_apply {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    localTerminalUseBasis v split tracks selected i a =
      (((localUseRecordBasis v split tracks selected i a).1.1,useBankLowerReport selected a),
        (fun r => a (useBankPacketIndex (useBankWorkingRole selected 10 r)),fun g e =>
          a (useBankPacketIndex (.inr (.inr (.inl (g,((!selected g,e.1),e.2)))))))) := rfl

end QSampVerif.TriorthogonalCCZ
