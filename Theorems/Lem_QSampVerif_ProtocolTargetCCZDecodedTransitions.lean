import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestReplay

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation TriorthogonalCCZ

/-- Recover the original grouped strict outcomes from each successful
literal native CCZ feedback transition. The direct outcomes also give
the private and masked bits written to the actual control store. -/
theorem targetCCZDecodedRecord_of_transitions {v base depth ambient reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base depth roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ j, (cczUseReadWord j).length*(3*7^v) ≤ reports) (state : Fin 11 → NativeCCZKeyState v)
    (hControl : ∀ j, 3 ≤ (state j).controls.length) :
    let padded (j : Fin 10) := List.ofFn (paddedOutcome (hCount j) ((nativeRawPacketEquiv v _).symm (raw j)))
    (∀ j : Fin 10, targetCCZNativeAdvance G fallback split tracks π order j.val (padded j) (state j.castSucc) = some (state j.succ)) →
    ∃ b : UseDecodedRecord,
      (∀ g : Fin 4, let stage := cczUseOpenHadamard g
        let s := state stage.castSucc
        let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
        let ready := if g = 0 then P.prelude stage s else s
        let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
        let e : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
        decodeBell v π (P.readKeys ready a) (P.readKeys ready e) ((useBankRawRecord raw).1 g) = some (b.1 g)) ∧
      (∀ g : Fin 3, let stage := cczUseControlCut g
        let s := state stage.castSucc
        let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
        let read := P.readKeys s ∘ finCongr (cczControlledReads g)
        decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0)) (fun j => read (bellReadAddressPair j 1))
          ((useBankRawRecord raw).2.1 g) = some (b.2.1 g)) ∧
      (∀ g : Fin 3, let stage : Fin 10 := ![1,5,7] g
        let s := state stage.castSucc
        let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
        let ready := if g = 0 then P.prelude stage s else s
        let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
        let basis : MeasurementBasis := if g = 0 then .x else .z
        let bit := useDecodedBit b.2.2 g
        basis.decode v π (P.readKeys ready a) ((useBankRawRecord raw).2.2 g) = some bit ∧
          (state stage.succ).controls[g.val]? = some [bit,xor bit (order g)]) := by
  intro padded hAdvance
  let H (g : Fin 4) : Option BellLabel :=
    let stage := cczUseOpenHadamard g
    let s := state stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let ready := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let e : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    decodeBell v π (P.readKeys ready a) (P.readKeys ready e) ((useBankRawRecord raw).1 g)
  let C (g : Fin 3) : Option (Fin 8 → BellLabel) :=
    let stage := cczUseControlCut g
    let s := state stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let read := P.readKeys s ∘ finCongr (cczControlledReads g)
    decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0)) (fun j => read (bellReadAddressPair j 1))
      ((useBankRawRecord raw).2.1 g)
  let D (g : Fin 3) : Option Bool :=
    let stage : Fin 10 := ![1,5,7] g
    let s := state stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let ready := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
    let basis : MeasurementBasis := if g = 0 then .x else .z
    basis.decode v π (P.readKeys ready a) ((useBankRawRecord raw).2.2 g)
  have hH (g : Fin 4) : ∃ b, H g = some b := by
    let stage := cczUseOpenHadamard g
    let s := state stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let ready := if g = 0 then P.prelude stage s else s
    let out : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
    have h := (targetCCZNativeAdvance_hadamard_padded G fallback split tracks π order s raw hCount g).symm.trans (hAdvance stage)
    change P.applyPatch ready ((H g).map fun z _ => absorbLogicalFrame π (P.writeKeys ready out) z.1 z.2) = some (state stage.succ) at h
    obtain ⟨patch,hPatch,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,(Option.map_eq_some_iff.mp hPatch).choose_spec.1⟩
  have hC (g : Fin 3) : ∃ b, C g = some b := by
    let stage := cczUseControlCut g
    let s := state stage.castSucc
    have h := (targetCCZNativeAdvance_controlled_padded G fallback split tracks π order s raw hCount g).symm.trans (hAdvance stage)
    have hSome : (C g).isSome = true := by
      have he := congrArg Option.isSome h
      simpa only [NativeCCZPlacedUse.applyPatch,Option.isSome_map,Option.isSome_some,C] using he
    exact Option.isSome_iff_exists.mp hSome
  have hD (g : Fin 3) : ∃ b, D g = some b ∧
      (state ((![1,5,7] : Fin 3 → Fin 10) g).succ).controls[g.val]? = some [b,xor b (order g)] := by
    let stage : Fin 10 := ![1,5,7] g
    let s := state stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let ready := if g = 0 then P.prelude stage s else s
    have h := (targetCCZNativeAdvance_direct_padded G fallback split tracks π order s raw hCount g).symm.trans (hAdvance stage)
    change (D g).map (fun z => ready.writeControl g.val [z,xor z (order g)]) = some (state stage.succ) at h
    obtain ⟨val,hLabel,hState⟩ := Option.map_eq_some_iff.mp h
    have hFit : g.val < ready.controls.length := by
      have hBefore : ready.controls = s.controls := by unfold ready; split <;> rfl
      rw [hBefore]
      exact g.isLt.trans_le (hControl stage.castSucc)
    refine ⟨val,hLabel,?_⟩
    change (state stage.succ).controls[g.val]? = _
    rw [← hState]
    exact List.getElem?_set_self hFit
  choose bell hBell using hH
  choose controlled hControlled using hC
  choose bits hBit hSaved using hD
  let b : UseDecodedRecord := (bell,controlled,(bits 0,bits 1,bits 2))
  have he (g : Fin 3) : useDecodedBit b.2.2 g = bits g := by fin_cases g <;> rfl
  refine ⟨b,?_,?_,?_⟩
  · intro g
    exact hBell g
  · intro g
    exact hControlled g
  · intro g
    rw [he g]
    exact ⟨hBit g,hSaved g⟩

end QSampVerif
