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

theorem cczUsePrelude_one_measuredKey {v : ℕ} (keys : RegisterKeys v 2) :
    (runAddressedCnotKeys id (cczUsePreludeKeyWord 1) keys) (0 : Fin 2) = (cnotPadUpdate (keys 0) (keys 1)).1 ∧
      (runAddressedCnotKeys id (cczUsePreludeKeyWord 1) keys) (1 : Fin 2) = (cnotPadUpdate (keys 0) (keys 1)).2 := by
  simp only [cczUsePreludeKeyWord,runAddressedCnotKeys,id_eq]
  let gate : Fin 2 ↪ Fin 2 := useAddressPair 0 1 (by decide)
  change registerCNOTKeys gate keys (gate 0) = _ ∧ registerCNOTKeys gate keys (gate 1) = _
  rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
  exact ⟨rfl,rfl⟩

end QSampVerif.TriorthogonalCCZ
