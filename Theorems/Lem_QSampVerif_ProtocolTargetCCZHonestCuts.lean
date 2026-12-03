import Theorems.Lem_QSampVerif_ProtocolTargetCCZPaddedDecode
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBankKeys

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

private theorem cczHadamardReads (g : Fin 4) : 2 ≤ cczUseReadRoleCount (cczUseOpenHadamard g) := by
  fin_cases g <;> decide

private theorem cczDirectReads (g : Fin 3) : 0 < cczUseReadRoleCount (![1,5,7] g) := by
  fin_cases g <;> decide

/-- On a canonical padded Bell reply, the literal target round performs the
original strict H check, then writes the decoded frame on that same fresh
recipient. The first such cut includes its two physical CNOT preludes. -/
theorem targetCCZNativeAdvance_hadamard_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 4) :
    let stage := cczUseOpenHadamard g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
    let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
    let out : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let result := decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b) ((useBankRawRecord raw).1 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch prepared (result.map fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) := by
  intro stage P prepared a b out reply result
  have hRaw := (targetCCZPaddedDecode_original raw hCount).1 g
  change nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0 = (useBankRawRecord raw).1 g at hRaw
  have hLen : 2*(3*7^v) ≤ reply.length := by
    have hn : 2 ≤ (cczUseReadWord stage).length := by fin_cases g <;> decide
    exact (Nat.mul_le_mul_right _ hn).trans (by simpa only [reply,List.length_ofFn] using hCount stage)
  have hRun (g : Fin 4) (a b : Fin (cczUseReadRoleCount (cczUseOpenHadamard g)))
      (out : Fin (cczUseWriteRoleCount (cczUseOpenHadamard g))) (ha : a.val = 0) (hb : b.val = 1) (ho : out.val = 0) :
      let stage := cczUseOpenHadamard g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let prepared := if g = 0 then P.prelude stage s else s
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        P.applyPatch prepared (if 2*(3*7^v) ≤ input.length then
          (decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b)
            (nativeBellRawPair (pairs := 1) (fun j => input.getD j.val false) 0)).map
            (fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) else none) := by
    fin_cases g
    all_goals
      have hA : a = ⟨0,by decide⟩ := Fin.ext ha
      have hB : b = ⟨1,by decide⟩ := Fin.ext hb
      have hO : out = ⟨0,by decide⟩ := Fin.ext ho
      subst a
      subst b
      subst out
      intro stage P prepared input
      rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g a b out rfl rfl rfl reply]
  rw [if_pos hLen,hRaw]

/-- The three literal direct cuts write the decoded private bit and its
one-time masked member bit in the chronological control table. -/
theorem targetCCZNativeAdvance_direct_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage : Fin 10 := ![1,5,7] g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let prepared := if g = 0 then P.prelude stage s else s
    let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
    let basis : MeasurementBasis := if g = 0 then .x else .z
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let result := basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      result.map (fun z => prepared.writeControl g.val [z,xor z (order g)]) := by
  intro stage P prepared a basis reply result
  have hRaw := (targetCCZPaddedDecode_original raw hCount).2.2 g
  change nativeRawPacket (reports := 1) (fun j => reply.getD j.val false) 0 = (useBankRawRecord raw).2.2 g at hRaw
  have hLen : 3*7^v ≤ reply.length := by
    have hn : 1 ≤ (cczUseReadWord stage).length := by fin_cases g <;> decide
    simpa only [Nat.one_mul,reply,List.length_ofFn] using (Nat.mul_le_mul_right (3*7^v) hn).trans (hCount stage)
  have hRun (g : Fin 3) (a : Fin (cczUseReadRoleCount (![1,5,7] g))) (ha : a.val = 0) :
      let stage : Fin 10 := ![1,5,7] g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let prepared := if g = 0 then P.prelude stage s else s
      let basis : MeasurementBasis := if g = 0 then .x else .z
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        (if 3*7^v ≤ input.length then
          basis.decode v π (P.readKeys prepared a) (nativeRawPacket (reports := 1) (fun j => input.getD j.val false) 0)
          else none).map (fun z => prepared.writeControl g.val [z,xor z (order g)]) := by
    fin_cases g
    all_goals
      have he : a = ⟨0,by decide⟩ := Fin.ext ha
      subst a
      intro stage P prepared basis input
      unfold targetCCZNativeAdvance
      rw [dif_pos stage.isLt]
      change (nativeCCZAuthenticatedControl basis π (P.readKeys prepared ⟨0,by decide⟩) input (order _) |>.map
        (fun z => prepared.writeControl _ [z.1,z.2])) = _
      unfold nativeCCZAuthenticatedControl
      split
      · rw [Option.map_map]
        rfl
      · rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g a rfl reply]
  rw [if_pos hLen,hRaw]

private theorem cczControlledReads (g : Fin 3) : 16 = cczUseReadRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

private theorem cczControlledWrites (g : Fin 3) : 5 = cczUseWriteRoleCount (cczUseControlCut g) := by
  fin_cases g <;> rfl

/-- The literal controlled cut applies the two strict native Bell layers,
then writes the four selected output frames and the disjoint virtual Pauli
correction to their original physical slots. -/
theorem targetCCZNativeAdvance_controlled_padded {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (s : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (g : Fin 3) :
    let stage := cczUseControlCut g
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let read := P.readKeys s ∘ finCongr (cczControlledReads g)
    let out := finCongr (cczControlledWrites g)
    let write := P.writeKeys s ∘ out
    let c := s.verifierState.privateControl 0 0 g
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let labels := decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0))
      (fun j => read (bellReadAddressPair j 1)) ((useBankRawRecord raw).2.1 g)
    targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch s (labels.map fun z =>
        let i := layerReports tracks (splitLayerLabels split z).1
        let o := layerReports tracks (splitLayerLabels split z).2
        let ready := updateOutputKeys tracks π (fun j : Fin 4 => write j.castSucc)
          (gadgetOutputFrames cnotFrameUpdate c i o)
        let correction := nativeCCZPauliCorrection g c
        fun r => if h : (out.symm r).val < 4 then ready ⟨(out.symm r).val,h⟩
          else absorbLogicalFrame π (write 4) correction.1 correction.2) := by
  intro stage P read out write c reply labels
  have hRaw : (nativeBellRawPair (pairs := 8) (fun j => reply.getD j.val false)) = (useBankRawRecord raw).2.1 g :=
    funext ((targetCCZPaddedDecode_original raw hCount).2.1 g)
  have hLen : 16*(3*7^v) ≤ reply.length := by
    have hn : 16 = (cczUseReadWord stage).length := by fin_cases g <;> rfl
    simpa only [hn,reply,List.length_ofFn] using hCount stage
  have hRun (g : Fin 3) :
      let stage := cczUseControlCut g
      let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
      let read := P.readKeys s ∘ finCongr (cczControlledReads g)
      let out := finCongr (cczControlledWrites g)
      let write := P.writeKeys s ∘ out
      let c := s.verifierState.privateControl 0 0 g
      ∀ input : Str, targetCCZNativeAdvance G fallback split tracks π order stage.val input s =
        P.applyPatch s ((nativeCCZAuthenticatedControlledKeys split tracks g π read write input c).map
          (fun k => k ∘ out.symm)) := by
    fin_cases g <;> intro stage P read out write c input <;>
      change P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks _ π read write input c) = _
    all_goals
      apply congrArg (P.applyPatch s)
      let checked := nativeCCZAuthenticatedControlledKeys split tracks (targetCCZControlOrdinal stage) π read write input c
      change checked = checked.map (fun k => k ∘ out.symm)
      cases checked <;> rfl
  rw [show targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = _ from hRun g reply]
  unfold nativeCCZAuthenticatedControlledKeys
  rw [if_pos hLen,hRaw,Option.map_map]
  rfl

/-- A successful direct check retains both decoded private and masked
public bits at its original chronological member cell. -/
theorem targetCCZWriteControl_read {v : ℕ} (s : NativeCCZKeyState v) (hCount : 3 ≤ s.controls.length)
    (g : Fin 3) (c order : Bool) :
    let next := (s.writeControl g.val [c,xor c order]).verifierState
    next.privateControl 0 0 g = c ∧ next.member 0 0 g = xor c order := by
  intro next
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  have hFits : g.val < s.controls.length := g.isLt.trans_le hCount
  unfold NativeCCZVerifierState.privateControl NativeCCZVerifierState.member
  rw [hIndex]
  have hCell : next.controls[g.val]? = some [c,xor c order] := List.getElem?_set_self hFits
  rw [hCell]
  exact ⟨rfl,rfl⟩

end QSampVerif
