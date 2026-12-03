import Theorems.Lem_QSampVerif_CCZNativeHonestLocalCCZ

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose
open scoped BigOperators Classical

/-- Before any target report, the injection state is the tensor product
of the original authenticated root magic, the current encoded data, and
its fresh resource bank, with the inactive packet amplitudes retained. -/
theorem literalLocalCCZInput_initial {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (original : OriginalUsePads v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (decoded : UseDecodedRecord) (ψ : Qubits 3 → Ref → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → Ref → ℂ)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) (r : Ref) :
    let keys : RegisterKeys v 6 := fun j => originalNativeUseKeys original (useWire j)
    let rows : RegisterBasis v 6 := fun j => a (useBankPacketIndex (.inl j))
    let aux := literalUseReplayAux split tracks π original decoded
    literalLocalCCZInput split tracks selected i π original raw decoded ψ extra a r =
      authenticatedMagicColumn π (keys ∘ Fin.castAdd 3) (rows ∘ Fin.castAdd 3) *
        encodeRegister v 3 π (keys ∘ Fin.natAdd 3) ψ (rows ∘ Fin.natAdd 3) r *
        (literalLocalUseResourceTail split tracks selected i π aux 0 a *
          extra (literalUseInactiveBankBasis selected a) r) := by
  intro keys rows aux
  let seed (z : Qubits 6) (t : Ref) : ℂ := (magicState (z 0,z 1,z 2) : ℂ) * ψ (z ∘ Fin.natAdd 3) t
  let work : RegisterBasis v 6 := fun j => a (useBankPacketIndex (useBankWorkingRole selected 0 j))
  have hKeys : nativeUseBoundaryWorkingKeys split tracks π original decoded 0 = keys := by
    funext j
    unfold nativeUseBoundaryWorkingKeys
    rw [nativeUseBoundaryKeys_zero,show Fin.ofNat 6 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  have hRows : work = rows := by
    funext j
    fin_cases j <;> rfl
  have hZero : literalLocalUseLowerGain split tracks selected π original raw decoded 0 a = 1 := by
    unfold literalLocalUseLowerGain
    simp only [Fin.val_zero,Nat.not_lt_zero,if_false,Finset.prod_const_one]
  have hAppend := encodeRegister_append v 3 3 π keys (fun z => (magicState (z 0,z 1,z 2) : ℂ)) ψ rows r
  change encodeRegister v 6 π keys seed rows r =
    authenticatedMagicColumn π (keys ∘ Fin.castAdd 3) (rows ∘ Fin.castAdd 3) *
      encodeRegister v 3 π (keys ∘ Fin.natAdd 3) ψ (rows ∘ Fin.natAdd 3) r at hAppend
  unfold literalLocalCCZInput literalLocalUseReplayState
  rw [hZero,hKeys,one_mul,show (fun j => a (useBankPacketIndex (useBankWorkingRole selected 0 j))) = rows from hRows]
  apply congrArg (fun c => c * (literalLocalUseResourceTail split tracks selected i π aux 0 a *
    extra (literalUseInactiveBankBasis selected a) r))
  trans encodeRegister v 6 π keys seed rows r
  · change encodeRegister v 6 π keys
      (fun (z : Qubits 6) (_ : Unit) => (magicState (z 0,z 1,z 2) : ℂ) * ψ ![z 3,z 4,z 5] r) rows () = _
    unfold encodeRegister
    apply Finset.sum_congr rfl
    intro z _
    apply congrArg (fun d => (∏ j, cipherBasis v π (keys j) (z j) (rows j)) * (magicState (z 0,z 1,z 2) * d))
    exact congrArg (fun b => ψ b r) (funext fun j => by fin_cases j <;> rfl)
  · exact hAppend

/-- An unopened native resource bank depends only on its initial pads
and physical member choices. The future logical replies and feedback
keys enter only the excluded live input slots. -/
theorem literalLocalUseResourceTail_reply_independent {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (original : OriginalUsePads v) (b b' : UseDecodedRecord) (s : Fin 11)
    (a : RegisterBasis v (Fintype.card UseBankPacket)) :
    literalLocalUseResourceTail split tracks selected i π (literalUseReplayAux split tracks π original b) s a =
      literalLocalUseResourceTail split tracks selected i π (literalUseReplayAux split tracks π original b') s a := by
  let aux := literalUseReplayAux split tracks π original b
  let aux' := literalUseReplayAux split tracks π original b'
  unfold literalLocalUseResourceTail
  have hControlled (g : Fin 3) :
      controlledResourceCipher split tracks π (aux.left g) (aux.right g) (aux.output g) (selected g)
        (fun j => a (nativeLocalUseWires split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)))
        (fun j => a (useBankPacketIndex (.inr (.inr (.inl (g,((selected g,false,(tracks j).1,(tracks j).2),1))))))) =
      controlledResourceCipher split tracks π (aux'.left g) (aux'.right g) (aux'.output g) (selected g)
        (fun j => a (nativeLocalUseWires split tracks selected i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)))
        (fun j => a (useBankPacketIndex (.inr (.inr (.inl (g,((selected g,false,(tracks j).1,(tracks j).2),1))))))) := by
    unfold controlledResourceCipher
    apply Finset.sum_congr rfl
    intro z _
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) rfl
    intro j _
    exact congrArg (fun key => cipherBasis v π key (z j) _) (literalUseReplayAux_resource split tracks π original b b' g j)
  apply congrArg₂ (· * ·) rfl
  apply Finset.prod_congr rfl
  intro g _
  by_cases h : s.val ≤ (cczUseControlCut g).val
  · simpa only [if_pos h] using hControlled g
  · simp only [if_neg h]

/-- Once the relative resource members are fixed, their freshly prepared
initial state is independent of the future physical and logical replies. -/
theorem literalLocalCCZInput_reply_independent {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (original : OriginalUsePads v) (raw raw' : CCZGlobalPreparationLayout.UseBankReports v)
    (decoded decoded' : UseDecodedRecord) (ψ : Qubits 3 → Ref → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → Ref → ℂ) :
    literalLocalCCZInput split tracks selected i π original raw decoded ψ extra =
      literalLocalCCZInput split tracks selected i π original raw' decoded' ψ extra := by
  funext a r
  rw [literalLocalCCZInput_initial,literalLocalCCZInput_initial,
    literalLocalUseResourceTail_reply_independent split tracks selected i π original decoded decoded' 0 a]

end QSampVerif.TriorthogonalCCZ
