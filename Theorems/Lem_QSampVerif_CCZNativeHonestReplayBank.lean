import Theorems.Lem_QSampVerif_CCZNativeHonestLocalCCZ
import Theorems.Lem_QSampVerif_CCZNativePlacedUseSyndromeInput

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped BigOperators Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

private theorem literalReplayCCZSign_report (d : Qubits 3) :
    literalReplayCCZSign d = PauliBinary.sign (packetBit (d 0) * packetBit (d 1) * packetBit (d 2)) := by
  unfold literalReplayCCZSign
  cases h₀ : d 0 <;> cases h₁ : d 1 <;> cases h₂ : d 2 <;> simp [packetBit,PauliBinary.sign]

private theorem idealCCZ_delta (d : Qubits 3) :
    logicalInstruction (.ccz 0 1 2) (fun x (_ : Unit) => (if x = d then 1 else 0 : ℂ)) =
      fun x (_ : Unit) => literalReplayCCZSign d * (if x = d then 1 else 0) := by
  funext x t
  change (if x 0 && x 1 && x 2 then -(if x = d then 1 else 0 : ℂ) else (if x = d then 1 else 0 : ℂ)) =
    (if d 0 && d 1 && d 2 then -1 else 1 : ℂ) * (if x = d then 1 else 0)
  by_cases hx : x = d
  · subst x
    split <;> simp
  · simp [hx]

/-- Independent physical amplitude of the retained reports and the unused
resource member, expressed on the relative complete invocation basis. -/
noncomputable def literalRetainedUseGain (raw : UseBankReports v)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) : ℂ :=
  if literalLocalUseReports split tr (member node i) i a = raw then
    nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
      (useBankLowerReport (member node i) a) * extra (literalUseInactiveBankBasis (member node i) a)
  else 0

private theorem localCCZInput_column (raw : UseBankReports v) (b : UseDecodedRecord)
    (d : Qubits 3) (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ) (a : BankBasis v) :
    let k : RegisterKeys v 6 := nativeUseBoundaryWorkingKeys split tr π p b 0
    literalLocalCCZInput split tr (member node i) i π p raw b (fun x (_ : Unit) => if x = d then 1 else 0)
      (fun z (_ : Unit) => extra z) a () =
      (∏ r : Fin 3, cipherBasis v π (k (r.natAdd 3)) (d r) (a (useBankPacketIndex (.inl (r.natAdd 3))))) *
        P.literalLoadedUseResource node member split tr i π p b (fun z => extra (literalUseInactiveBankBasis (member node i) z)) a := by
  intro k
  let input : RegisterBasis v 6 := fun j => a (useBankPacketIndex (useBankWorkingRole (member node i) 0 j))
  let aux := literalUseReplayAux split tr π p b
  have hLow : literalLocalUseLowerGain split tr (member node i) π p raw b 0 a = 1 := by
    have h (g : Fin 3) : ¬ (cczUseControlCut g).val < (0 : Fin 11).val := Nat.not_lt_zero _
    simp only [literalLocalUseLowerGain,h,if_false,Finset.prod_const_one]
  have hi : input = fun j => a (useBankPacketIndex (.inl j)) := by
    funext j
    fin_cases j <;> rfl
  change encodeRegister v 6 π k (nativeUseMagicDataColumn d) input () *
    (literalLocalUseResourceTail split tr (member node i) i π aux 0 a *
      (literalLocalUseLowerGain split tr (member node i) π p raw b 0 a * extra (literalUseInactiveBankBasis (member node i) a))) = _
  rw [encodeNativeUseMagicDataColumn π k d input,hi,hLow,one_mul,
    P.literalLoadedUseResource_eq_local node member split tr i π p b]
  dsimp only [Function.comp_apply]
  ac_rfl

/-- The local column identity used by the entangled fourteenfold use layer.
The logical data output, exact final pad and independent retained gain
match the original syndrome-input chart at each accepted history. -/
theorem useBankBranch_literalReplayColumn
    (raw : Fin 14 → UseBankReports v) (b : UseDecodedRecord) (d : Qubits 3)
    (beforeKeys afterKeys : RegisterKeys v 42) (resource gain : Fin 14 → BankBasis v → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (raw i)) = some b)
    (hMember : ∀ g, member node i g = useDecodedBit b.2.2 g)
    (hInputKeys : ∀ r : Fin 3, nativeUseBoundaryWorkingKeys split tr π p b 0 (r.natAdd 3) = beforeKeys (transversalAddress i r))
    (hOutputKeys : ∀ r : Fin 3, nativeUseBoundaryWorkingKeys split tr π p b 10 r = afterKeys (transversalAddress i r))
    (hResource : resource i = P.literalLoadedUseResource node member split tr i π p b
      (fun z => extra (literalUseInactiveBankBasis (member node i) z)))
    (hGain : gain i = literalRetainedUseGain node member split tr i π p (raw i) extra) :
    useBankBranch node member split tr raw i (useBankEncodedInput π beforeKeys resource i d) =
      useBankEncodedOutput node member π afterKeys gain i d := by
  let ψ (x : Qubits 3) (_ : Unit) : ℂ := if x = d then 1 else 0
  let input := literalLocalCCZInput split tr (member node i) i π p (raw i) b ψ (fun z (_ : Unit) => extra z)
  have hInput : (fun a (_ : Unit) => useBankEncodedInput π beforeKeys resource i d a) = input := by
    funext a r
    cases r
    have h := P.localCCZInput_column node member split tr i π p (raw i) b d extra a
    change input a () = _ at h
    rw [h]
    unfold useBankEncodedInput
    simp only [hInputKeys,hResource]
  funext a
  unfold useBankBranch
  rw [hInput,useBankProjectedPrefix_eq_local]
  have h := nativeLocalBankPrefix_honestCCZ split tr (member node i) i π p (raw i) b ψ (fun z (_ : Unit) => extra z)
    hDecode hMember a ()
  change nativeLocalBankPrefix split tr (member node i) i (raw i) input 10 a () = _ at h
  rw [h]
  unfold useBankEncodedOutput
  rw [hGain]
  unfold literalRetainedUseGain
  split
  · have hLogical : logicalInstruction (.ccz 0 1 2) ψ =
        fun x (_ : Unit) => literalReplayCCZSign d * (if x = d then 1 else 0) := idealCCZ_delta d
    let k : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tr π p b 10
    let work : RegisterBasis v 3 := fun j => a (useBankPacketIndex (useBankWorkingRole (member node i) 10 j))
    let coeff := nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (raw i))
      (useBankLowerReport (member node i) a)
    change coeff * encodeRegister v 3 π k (logicalInstruction (.ccz 0 1 2) ψ) work () *
      extra (literalUseInactiveBankBasis (member node i) a) = _
    rw [hLogical]
    rw [encodeRegister_delta π k d work (literalReplayCCZSign d),literalReplayCCZSign_report]
    simp only [k,work,hOutputKeys,useBankOutputSlot]
    ring
  · simp only [mul_zero]

/-- All fourteen physically placed honest invocations apply the literal
transversal CCZ phase to a coherent input on the 42 outer-code packets.
Each original raw report and retained lower-track amplitude is preserved. -/
theorem projectNodeUseLayer_literalReplay (raw : Fin 14 → UseBankReports v)
    (pads : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (beforeKeys afterKeys : RegisterKeys v 42) (ψ : Qubits 42 → ℂ) (η : QState ambient)
    (extra : Fin 14 → (Fin 3 → GadgetMemberEndpoint 2 → Report v) → ℂ)
    (hDecode : ∀ j, decodeNativeUse split tr π (originalNativeUseAux (pads j)) (originalNativeUseKeys (pads j))
      (useBankRawRecord (raw j)) = some (b j))
    (hMember : ∀ j g, member node j g = useDecodedBit (b j).2.2 g)
    (hInputKeys : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 0 (r.natAdd 3) =
      beforeKeys (transversalAddress j r))
    (hOutputKeys : ∀ j (r : Fin 3), nativeUseBoundaryWorkingKeys split tr π (pads j) (b j) 10 r =
      afterKeys (transversalAddress j r))
    (hη : ∀ j x a, η (P.replaceUseBank node member j x a) = η x) :
    let resource (j : Fin 14) := P.literalLoadedUseResource node member split tr j π (pads j) (b j)
      (fun z => extra j (literalUseInactiveBankBasis (member node j) z))
    let gain (j : Fin 14) := literalRetainedUseGain node member split tr j π (pads j) (raw j) (extra j)
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.projectNodeUseLayer node member split tr raw
      (fun x => encodeRegister v 42 π beforeKeys (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource η x) =
      fun x => encodeRegister v 42 π afterKeys (fun a (_ : Unit) =>
        let z := transversalBasis a
        PauliBinary.sign (parity z.1 z.2.1 z.2.2) * ψ a) (P.decoderWorkingReport node member 0 x) () *
          P.useBankProduct node member gain η x := by
  intro resource gain place
  apply P.projectNodeUseLayer_syndromeInput node member split tr π beforeKeys afterKeys raw ψ resource gain η hη
  intro j d
  exact P.useBankBranch_literalReplayColumn node member split tr j π (pads j) raw (b j) d beforeKeys afterKeys
    resource gain (extra j) (hDecode j) (hMember j) (hInputKeys j) (hOutputKeys j) rfl rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
