import Theorems.Lem_QSampVerif_ProtocolTargetCCZHadamardKeys

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

private theorem targetCCZHadamard_workingCount (g : Fin 4) :
    nativeUseWorkingCount (cczUseOpenHadamard g).succ = nativeUseWorkingCount (cczUseOpenHadamard g).castSucc := by
  fin_cases g <;> rfl

private theorem targetCCZHadamard_workingAfter (selected : Fin 3 → Bool) (g : Fin 4)
    (r : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).succ)) :
    let stage := cczUseOpenHadamard g
    let old := Fin.cast (targetCCZHadamard_workingCount g) r
    useBankWorkingRole selected stage.succ r =
      if r.val = (targetCCZHadamardSite g).val then .inr (.inl (g,1)) else useBankWorkingRole selected stage.castSucc old := by
  fin_cases g <;> fin_cases r <;> rfl

private theorem targetCCZHadamard_workingAway (selected : Fin 3 → Bool) (g : Fin 4)
    (r : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).castSucc)) :
    targetCCZLocalBank (useBankWorkingRole selected (cczUseOpenHadamard g).castSucc r) ≠ .inr (.hadamard g 1) := by
  fin_cases g <;> fin_cases r <;> intro h <;> cases h

theorem targetCCZHadamardPatchAddress (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 4) (r : Fin (cczUseWriteRoleCount (cczUseOpenHadamard g))) :
    let stage := cczUseOpenHadamard g
    let address := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
      (targetCCZWriteAddress tracks selected stage)
    address r = .inr (.hadamard g 1) := by
  intro stage address
  have he : r.val = 0 := by
    have hn : cczUseWriteRoleCount stage = 1 := by fin_cases g <;> rfl
    exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (r.isLt.trans_eq hn))
  change targetCCZWriteAddress tracks selected stage (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r) = _
  have hr : Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r =
      ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩ := Fin.ext he
  rw [hr]
  exact targetCCZHadamardWrite_recipient tracks selected g

/-- The literal H feedback changes only the consumed working operand,
whose replacement pad is the original recipient's decoded H frame.
The prepared state includes the physical CNOT prelude when applicable. -/
theorem targetCCZHadamardPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (selected : Fin 3 → Bool) (g : Fin 4) (prepared next : NativeCCZKeyState v) (hLen : prepared.pads.length = ambient)
    (key : NativeUseKeys v) (label : BellLabel) :
    let stage := cczUseOpenHadamard g
    let P := targetCCZPlacedUse G fallback split tracks selected stage
    let out := absorbLogicalFrame π (key (useHadamardEndpoint g)) label.1 label.2
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    P.applyPatch prepared (some fun _ => out) = some next →
    ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
      useHKeys π (![5,1,1,2] g) g label key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage P out hBefore hStep r
  let address := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
    (targetCCZWriteAddress tracks selected stage)
  let a : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
  have hAt := targetCCZBankKey_applyPatch G fallback split tracks selected stage prepared next hLen (fun _ => out) hStep
  have hRecipient (t : Fin (cczUseWriteRoleCount stage)) : address t = .inr (.hadamard g 1) :=
    targetCCZHadamardPatchAddress tracks selected g t
  have hSite : Fin.ofNat 6 (targetCCZHadamardSite g).val = (![5,1,1,2] : Fin 4 → Fin 6) g := by
    fin_cases g <;> rfl
  unfold targetCCZNativeWorkingKeys
  simp only [Function.comp_apply]
  rw [show useBankWorkingRole selected stage.succ r = _ from targetCCZHadamard_workingAfter selected g r]
  by_cases h : r.val = (targetCCZHadamardSite g).val
  · rw [if_pos h,show Fin.ofNat 6 r.val = (![5,1,1,2] : Fin 4 → Fin 6) g from
      (congrArg (Fin.ofNat 6) h).trans hSite,useHKeys_live]
    change targetCCZBankKey G fallback next (.inr (.hadamard g 1)) = out
    rw [← hRecipient a]
    exact hAt.1 a
  · rw [if_neg h]
    let old := Fin.cast (targetCCZHadamard_workingCount g) r
    let p := targetCCZLocalBank (useBankWorkingRole selected stage.castSucc old)
    have hAway : p ∉ Set.range address := by
      rintro ⟨t,he⟩
      exact targetCCZHadamard_workingAway selected g old (he.symm.trans (hRecipient t))
    have hWord : useWire (Fin.ofNat 6 r.val) ≠ useWire (![5,1,1,2] g) := by
      intro he
      apply h
      have hLe : nativeUseWorkingCount stage.succ ≤ 6 := by fin_cases g <;> decide
      have hLt : r.val < 6 := r.isLt.trans_le hLe
      have hn : (Fin.ofNat 6 r.val).val = r.val := Nat.mod_eq_of_lt hLt
      rw [← hSite] at he
      have hh := congrArg (Fin.val : Fin 6 → ℕ) (Sum.inl.inj he)
      rw [hn] at hh
      exact hh.trans (Nat.mod_eq_of_lt (by fin_cases g <;> decide))
    have hH : useWire (Fin.ofNat 6 r.val) ≠ useHadamardEndpoint g := by intro he; cases he
    rw [useHKeys_away π _ g label key _ hWord hH]
    exact (hAt.2 p hAway).trans (hBefore old)

end QSampVerif
