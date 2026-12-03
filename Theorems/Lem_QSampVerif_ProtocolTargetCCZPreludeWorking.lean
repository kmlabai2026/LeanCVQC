import Theorems.Lem_QSampVerif_ProtocolTargetCCZDirectKeys

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

private theorem targetCCZPrelude_zero_rows (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (j : Fin 6) :
    targetCCZReadAddress split tracks selected 0 j =
      ![Sum.inl 5,Sum.inr (.hadamard 0 0),Sum.inl 0,Sum.inl 3,Sum.inl 1,Sum.inl 4] j := by
  fin_cases j <;> try rfl
  exact targetCCZHadamardRead_first split tracks selected 0

private theorem targetCCZWorking_zero_incoming (selected : Fin 3 → Bool) (j : Fin 6) :
    targetCCZLocalBank (useBankWorkingRole selected 0 j) = .inl j := by
  fin_cases j <;> rfl

/-- The opening CNOT prelude leaves the original H recipient's pad intact. -/
theorem targetCCZPrelude_zero_recipient {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    let P := targetCCZPlacedUse G fallback split tracks selected 0
    targetCCZBankKey G fallback (P.prelude 0 s) (.inr (.hadamard 0 1)) =
      targetCCZBankKey G fallback s (.inr (.hadamard 0 1)) := by
  intro P
  apply (targetCCZBankKey_prelude G fallback split tracks selected 0 s hLen).2
  rintro ⟨r,hr⟩
  have he := targetCCZPrelude_zero_rows split tracks selected r
  rw [hr] at he
  fin_cases r <;> cases he

/-- The physical two-CNOT opening prelude gives the original grouped
decoder's key table on all six current working packets. -/
theorem targetCCZWorkingPrelude_zero {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) :
    let P := targetCCZPlacedUse G fallback split tracks selected 0
    (∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback s selected 0 j = key (useWire j)) →
    ∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback (P.prelude 0 s) selected 0 j =
      nativeUsePreludeKeys 0 key (useWire j) := by
  intro P hBefore j
  let rows : Fin 6 ↪ Fin 6 ⊕ TargetCCZAuxPacket := targetCCZReadAddress split tracks selected 0
  let k : RegisterKeys v 6 := targetCCZBankKey G fallback s ∘ rows
  let f : RegisterKeys v 6 := runAddressedCnotKeys id (cczUsePreludeKeyWord 0) k
  let next := P.prelude 0 s
  have hApplied := targetCCZBankKey_prelude G fallback split tracks selected 0 s hLen
  have hin (i : Fin 6) : targetCCZBankKey G fallback s (.inl i) = key (useWire i) := by
    have h := hBefore i
    change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected 0 i)) = _ at h
    rwa [targetCCZWorking_zero_incoming] at h
  have hslot (r i : Fin 6) (h : rows r = .inl i) : k r = key (useWire i) := by
    change targetCCZBankKey G fallback s (rows r) = _
    rw [h,hin]
  have hPatch (r i : Fin 6) (h : rows r = .inl i) : targetCCZBankKey G fallback next (.inl i) = f r := by
    rw [← h]
    exact hApplied.1 r
  have hOne := (cczUsePrelude_zero_CNOTKeys k).1
  rw [show k 2 = key (useWire 0) from hslot 2 0 rfl,show k 3 = key (useWire 3) from hslot 3 3 rfl] at hOne
  have hTwo := (cczUsePrelude_zero_CNOTKeys k).2
  rw [show k 4 = key (useWire 1) from hslot 4 1 rfl,show k 5 = key (useWire 4) from hslot 5 4 rfl] at hTwo
  have hAway : Sum.inl (2 : Fin 6) ∉ Set.range rows := by
    rintro ⟨r,hr⟩
    have he := targetCCZPrelude_zero_rows split tracks selected r
    rw [show targetCCZReadAddress split tracks selected 0 r = _ from hr] at he
    fin_cases r <;> cases he
  change targetCCZBankKey G fallback next (targetCCZLocalBank (useBankWorkingRole selected 0 j)) = _
  rw [targetCCZWorking_zero_incoming]
  let k' := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) key)
  change _ = k' (useWire j)
  fin_cases j
  · change targetCCZBankKey G fallback next (.inl 0) = k' (useWire 0)
    rw [hPatch 2 0 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_left]
    exact congrArg Prod.fst hOne
  · change targetCCZBankKey G fallback next (.inl 1) = k' (useWire 1)
    rw [hPatch 4 1 rfl]
    unfold k'
    rw [useCNOTKeys_left,
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact congrArg Prod.fst hTwo
  · change targetCCZBankKey G fallback next (.inl 2) = k' (useWire 2)
    trans key (useWire 2)
    · exact (hApplied.2 _ hAway).trans (hin 2)
    · unfold k'
      rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
  · change targetCCZBankKey G fallback next (.inl 3) = k' (useWire 3)
    rw [hPatch 3 3 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_right]
    exact congrArg Prod.snd hOne
  · change targetCCZBankKey G fallback next (.inl 4) = k' (useWire 4)
    rw [hPatch 5 4 rfl]
    unfold k'
    rw [useCNOTKeys_right,
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact congrArg Prod.snd hTwo
  · change targetCCZBankKey G fallback next (.inl 5) = k' (useWire 5)
    rw [hPatch 0 5 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact (cczUsePrelude_zero_measuredKeys k).1.trans (hslot 0 5 rfl)

/-- The third original CNOT uses the first H recipient and working
coordinate two. Its physical store implements the corresponding two-pad
update and retains all other current working keys. -/
theorem targetCCZWorkingPrelude_one {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) :
    let P := targetCCZPlacedUse G fallback split tracks selected 1
    (∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback s selected 1 j = key (useWire j)) →
    ∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback (P.prelude 1 s) selected 1 j =
      nativeUsePreludeKeys 1 key (useWire j) := by
  intro P hBefore j
  let rows : Fin 2 ↪ Fin 6 ⊕ TargetCCZAuxPacket := targetCCZReadAddress split tracks selected 1
  let k : RegisterKeys v 2 := targetCCZBankKey G fallback s ∘ rows
  let f : RegisterKeys v 2 := runAddressedCnotKeys id (cczUsePreludeKeyWord 1) k
  let next := P.prelude 1 s
  let loc : Fin 6 → Fin 6 ⊕ TargetCCZAuxPacket := targetCCZLocalBank ∘ useBankWorkingRole selected 1
  let a : Fin 2 → Fin 6 := ![5,2]
  have hLoc : Function.Injective loc :=
    targetCCZLocalBank.injective.comp (useBankWorkingRole_injective selected 1)
  have hRows (r : Fin 2) : rows r = loc (a r) := by
    fin_cases r
    · exact targetCCZDirectRead_working split tracks selected 0
    · rfl
  have hApplied := targetCCZBankKey_prelude G fallback split tracks selected 1 s hLen
  have hInput (r : Fin 2) : k r = key (useWire (a r)) := by
    change targetCCZBankKey G fallback s (rows r) = _
    rw [hRows]
    exact hBefore (a r)
  have hPatch (r : Fin 2) : targetCCZBankKey G fallback next (loc (a r)) = f r := by
    rw [← hRows]
    exact hApplied.1 r
  obtain ⟨h0,h1⟩ := cczUsePrelude_one_measuredKey k
  rw [hInput 0,hInput 1] at h0 h1
  change targetCCZBankKey G fallback next (loc j) = useCNOTKeys 5 2 (by decide) key (useWire j)
  by_cases h5 : j = 5
  · subst j
    rw [useCNOTKeys_left]
    exact (hPatch 0).trans h0
  by_cases h2 : j = 2
  · subst j
    rw [useCNOTKeys_right]
    exact (hPatch 1).trans h1
  have hAway : loc j ∉ Set.range rows := by
    rintro ⟨r,hr⟩
    have he : a r = j := hLoc ((hRows r).symm.trans hr)
    fin_cases r
    · exact h5 he.symm
    · exact h2 he.symm
  have he := useCNOTKeys_away 5 2 (by decide) key (useWire j)
    (fun h => h5 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
  exact (hApplied.2 _ hAway).trans ((hBefore j).trans he.symm)

/-- A direct check retires the last working packet. Its classical control
write changes neither the pads nor the order on the surviving ports. -/
theorem targetCCZDirectPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (selected : Fin 3 → Bool) (g : Fin 3) (s : NativeCCZKeyState v) (bits : Str) (key : NativeUseKeys v) :
    let stage : Fin 10 := ![1,5,7] g
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    ∀ r : Fin (nativeUseWorkingCount stage.succ),
      targetCCZNativeWorkingKeys G fallback (s.writeControl g.val bits) selected stage.succ r =
        key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage hBefore r
  let old := r.castLE (show nativeUseWorkingCount stage.succ ≤ nativeUseWorkingCount stage.castSucc from by fin_cases g <;> decide)
  have hAddress : useBankWorkingRole selected stage.succ r = useBankWorkingRole selected stage.castSucc old := by
    fin_cases g <;> fin_cases r <;> rfl
  change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected stage.succ r)) = _
  rw [hAddress]
  exact hBefore old

end QSampVerif
