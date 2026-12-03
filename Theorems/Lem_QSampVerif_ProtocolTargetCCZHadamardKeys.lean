import Theorems.Lem_QSampVerif_ProtocolTargetCCZAdaptiveKeys
import Theorems.Lem_QSampVerif_ProtocolTargetCCZKeyTrajectory

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- The four literal H checks consume the designated current working
packet alongside the first endpoint of its original prepared H pair. -/
def targetCCZHadamardSite (g : Fin 4) : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).castSucc) :=
  ⟨(![5,1,1,2] : Fin 4 → ℕ) g,by fin_cases g <;> decide⟩

theorem targetCCZHadamardRead_working (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    let stage := cczUseOpenHadamard g
    targetCCZReadAddress split tracks selected stage ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩ =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc (targetCCZHadamardSite g)) := by
  intro stage
  let site := targetCCZHadamardSite g
  let i := site.castLE (show nativeUseWorkingCount stage.castSucc ≤ 6 from by fin_cases g <;> decide)
  have hRole : cczUseReadRole split tracks 0 stage ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩ =
      useActiveAddress 0 stage i := by fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) =
      targetCCZLocalBank (useBankWorkingRole selected stage.castSucc site)
  rw [hRole,useWorkingRole_eq_active,targetCCZLocalBank_apply]
  congr 1

theorem targetCCZHadamardRead_first (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    targetCCZReadAddress split tracks selected (cczUseOpenHadamard g) ⟨1,cczHadamardReads g⟩ =
      .inr (.hadamard g 0) := by
  let stage := cczUseOpenHadamard g
  have hRole : cczUseReadRole split tracks 0 stage ⟨1,cczHadamardReads g⟩ = useHadamard 0 g 0 := by
    fin_cases g <;> rfl
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseReadRole split tracks 0 stage _)) = _
  rw [hRole]
  change Sum.inr (TargetCCZAuxPacket.fromUseAddress
    (if selected 0 then CCZNodeAuxPacket.useH 0 g 0 else CCZNodeAuxPacket.useH 0 g 0)) = _
  rw [ite_self]
  exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g 0))

theorem targetCCZHadamardWrite_recipient (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (g : Fin 4) :
    targetCCZWriteAddress tracks selected (cczUseOpenHadamard g) ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩ =
      .inr (.hadamard g 1) := by
  let stage := cczUseOpenHadamard g
  have hRole (r : Fin (cczUseUpdateChoices tracks 0 stage).length) :
      (cczUseUpdateChoices tracks 0 stage)[r] = useHadamard 0 g 1 := by
    fin_cases g <;> change Fin 1 at r <;> fin_cases r <;> rfl
  let r : Fin (cczUseUpdateChoices tracks 0 stage).length := ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩
  change Sum.map id TargetCCZAuxPacket.fromUseAddress
    (resolveUsePacket (fun _ => selected) (cczUseUpdateChoices tracks 0 stage)[r]) = _
  rw [hRole r]
  change Sum.inr (TargetCCZAuxPacket.fromUseAddress
    (if selected 0 then CCZNodeAuxPacket.useH 0 g 1 else CCZNodeAuxPacket.useH 0 g 1)) = _
  rw [ite_self]
  exact congrArg Sum.inr (TargetCCZAuxPacket.fromUseAddress_toUseAddress (.hadamard g 1))

/-- The working pad of an H operand agrees with the ideal grouped decoder.
The earlier disjoint Z mask never touches the intervening H operand. -/
theorem targetCCZHadamardPreKey_eq {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (initial : NativeUseKeys v) (g : Fin 4) :
    let i := useWire (![5,1,1,2] g)
    targetCCZAlignedBoundaryKeys split tracks π decoded initial (cczUseOpenHadamard g).castSucc i =
      nativeUsePreGroupKeys split tracks π decoded initial (.hadamard g) i := by
  fin_cases g
  · change initial (useWire 5) = useCNOTKeys 1 4 (by decide)
      (useCNOTKeys 0 3 (by decide) initial) (useWire 5)
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
  · rfl
  · intro i
    change usePauliKeys π 2 false (useDecodedBit decoded.2.2 0)
      (nativeUseBoundaryKeys split tracks π decoded initial 4) i = _
    rw [usePauliKeys_away _ _ _ _ _ _ (by decide)]
    rfl
  · rfl

/-- The initial grouped CNOTs update the other four rows and preserve both
physical pads consumed by the first strict H check. -/
theorem targetCCZHadamardPrelude_reads {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 6 1 ambient roster) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    (P.readKeys (P.prelude 0 s) 0 = P.readKeys s 0) ∧ (P.readKeys (P.prelude 0 s) 1 = P.readKeys s 1) := by
  have hAt (r : Fin 6) : P.readKeys (P.prelude 0 s) r =
      runAddressedCnotKeys id (cczUsePreludeKeyWord 0) (P.readKeys s) r :=
    s.writePads_live P.read P.readOrigin _ hLen r
  rw [hAt,hAt]
  exact cczUsePrelude_zero_measuredKeys (P.readKeys s)

/-- The actual placed Bell operand has the same two pads as the strict
grouped decoder on the selected original resource record. -/
theorem targetCCZHadamardReadKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (g : Fin 4)
    (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected key
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc),
      targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
        targetCCZAlignedBoundaryKeys split tracks π decoded (originalNativeUseKeys original) stage.castSucc
          (useWire (Fin.ofNat 6 r.val))) →
    targetCCZBankKey G fallback s (.inr (.hadamard g 0)) = key (.inr (.hadamard g 0)) →
    (P.readKeys prepared a,P.readKeys prepared b) =
      nativeUseGroupMeasuredPads split tracks π decoded (originalNativeUseKeys original) (originalNativeUseAux original) (.hadamard g) := by
  intro stage original P prepared a b hKnown hWorking hFresh
  have hPrep : (P.readKeys prepared a,P.readKeys prepared b) = (P.readKeys s a,P.readKeys s b) := by
    fin_cases g
    · exact Prod.ext (targetCCZHadamardPrelude_reads P s hLen).1 (targetCCZHadamardPrelude_reads P s hLen).2
    · rfl
    · rfl
    · rfl
  rw [hPrep]
  unfold P
  rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown]
  rw [targetCCZBankKey_read,targetCCZBankKey_read,targetCCZLocalBank_readRole,targetCCZLocalBank_readRole]
  rw [show targetCCZReadAddress split tracks selected stage a = _ from targetCCZHadamardRead_working split tracks selected g]
  rw [show targetCCZReadAddress split tracks selected stage b = _ from targetCCZHadamardRead_first split tracks selected g,hFresh]
  change (targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (targetCCZHadamardSite g),_) = _
  rw [hWorking]
  have hi : Fin.ofNat 6 (targetCCZHadamardSite g).val = (![5,1,1,2] : Fin 4 → Fin 6) g := by fin_cases g <;> rfl
  rw [hi,targetCCZHadamardPreKey_eq]
  apply Prod.ext
  · rfl
  · change key (.inr (.hadamard g 0)) = (originalNativeUseAux original).1 g
    rw [show originalNativeUseAux original = _ from targetCCZOriginalUsePads_aux tracks selected key]

end QSampVerif
