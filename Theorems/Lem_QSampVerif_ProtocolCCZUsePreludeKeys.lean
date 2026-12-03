import Theorems.Lem_QSampVerif_CCZNativeUsePacketRows
import Theorems.Lem_QSampVerif_TriorthogonalNativePadBank

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval CCZInjection

/-- Pull back the literal prelude to the same ordered role list used to
compile the packet reads. The extra rows are the actual CNOT operands. -/
def cczUsePreludeKeyWord : (s : Fin 10) → List (Fin 2 ↪ Fin (cczUseReadRoleCount s))
  | ⟨0,_⟩ => [useAddressPair (n := 6) 2 3 (by decide),useAddressPair (n := 6) 4 5 (by decide)]
  | ⟨1,_⟩ => [useAddressPair (n := 2) 0 1 (by decide)]
  | ⟨_+2,_⟩ => []

theorem nativeCCZUsePreludeKeys_polytime (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v (cczUseReadRoleCount s)),
      f (tup [unary (3*7^v),nativePacketKeys keys]) =
        nativePacketKeys (runAddressedCnotKeys id (cczUsePreludeKeyWord s) keys) :=
  nativePacketCNOTWordKeys_polytime (cczUsePreludeKeyWord s)

theorem cczUsePrelude_zero_roles (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) :
    (cczUseReadRole split tracks i 0 ⟨2,by decide⟩,cczUseReadRole split tracks i 0 ⟨3,by decide⟩,
      cczUseReadRole split tracks i 0 ⟨4,by decide⟩,cczUseReadRole split tracks i 0 ⟨5,by decide⟩) =
        (.inl 0,.inl 3,.inl 1,.inl 4) := rfl

theorem cczUsePrelude_one_roles (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) :
    (cczUseReadRole split tracks i 1 ⟨0,by decide⟩,cczUseReadRole split tracks i 1 ⟨1,by decide⟩) =
      (useHadamard i 0 1,.inl 2) := rfl

theorem cczUsePrelude_zero_measuredKeys {v : ℕ} (keys : RegisterKeys v 6) :
    (runAddressedCnotKeys id (cczUsePreludeKeyWord 0) keys) (0 : Fin 6) = keys 0 ∧
      (runAddressedCnotKeys id (cczUsePreludeKeyWord 0) keys) (1 : Fin 6) = keys 1 := by
  simp only [cczUsePreludeKeyWord,runAddressedCnotKeys,id_eq]
  change registerCNOTKeys (useAddressPair 4 5 (by decide))
    (registerCNOTKeys (useAddressPair 2 3 (by decide)) keys) 0 = keys 0 ∧
    registerCNOTKeys (useAddressPair 4 5 (by decide))
    (registerCNOTKeys (useAddressPair 2 3 (by decide)) keys) 1 = keys 1
  constructor <;> rw [nativeRegisterCNOTKey_other _ _ _ (by decide) (by decide),
    nativeRegisterCNOTKey_other _ _ _ (by decide) (by decide)]

/-- The two disjoint opening CNOTs update each exact original operand
pair independently of the other pair and the measured Bell rows. -/
theorem cczUsePrelude_zero_CNOTKeys {v : ℕ} (keys : RegisterKeys v 6) :
    let next := runAddressedCnotKeys id (cczUsePreludeKeyWord 0) keys
    (next (2 : Fin 6),next (3 : Fin 6)) = cnotPadUpdate (keys 2) (keys 3) ∧
      (next (4 : Fin 6),next (5 : Fin 6)) = cnotPadUpdate (keys 4) (keys 5) := by
  let a : Fin 2 ↪ Fin 6 := useAddressPair 2 3 (by decide)
  let b : Fin 2 ↪ Fin 6 := useAddressPair 4 5 (by decide)
  let k := registerCNOTKeys a keys
  change (registerCNOTKeys b k 2,registerCNOTKeys b k 3) = cnotPadUpdate (keys 2) (keys 3) ∧
    (registerCNOTKeys b k 4,registerCNOTKeys b k 5) = cnotPadUpdate (keys 4) (keys 5)
  constructor
  · rw [nativeRegisterCNOTKey_other b k 2 (by decide) (by decide),
      nativeRegisterCNOTKey_other b k 3 (by decide) (by decide)]
    change (registerCNOTKeys a keys (a 0),registerCNOTKeys a keys (a 1)) = _
    rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
    rfl
  · change (registerCNOTKeys b k (b 0),registerCNOTKeys b k (b 1)) = _
    rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
    change cnotPadUpdate (registerCNOTKeys a keys 4) (registerCNOTKeys a keys 5) = _
    rw [nativeRegisterCNOTKey_other a keys 4 (by decide) (by decide),
      nativeRegisterCNOTKey_other a keys 5 (by decide) (by decide)]

theorem cczUsePrelude_one_measuredKey {v : ℕ} (keys : RegisterKeys v 2) :
    (runAddressedCnotKeys id (cczUsePreludeKeyWord 1) keys) (0 : Fin 2) = (cnotPadUpdate (keys 0) (keys 1)).1 ∧
      (runAddressedCnotKeys id (cczUsePreludeKeyWord 1) keys) (1 : Fin 2) = (cnotPadUpdate (keys 0) (keys 1)).2 := by
  simp only [cczUsePreludeKeyWord,runAddressedCnotKeys,id_eq]
  let gate : Fin 2 ↪ Fin 2 := useAddressPair 0 1 (by decide)
  change registerCNOTKeys gate keys (gate 0) = _ ∧ registerCNOTKeys gate keys (gate 1) = _
  rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
  exact ⟨rfl,rfl⟩

end QSampVerif.TriorthogonalCCZ
