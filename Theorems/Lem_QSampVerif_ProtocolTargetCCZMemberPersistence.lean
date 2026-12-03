import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSharedReadout

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

/-- Once a direct target check writes its private and public bits, every
later typed transition preserves the whole control cell. -/
theorem targetCCZNativeAdvance_preservesControl {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (s t : NativeCCZKeyState v) (g : Fin 3)
    (hPast : ((![1,5,7] : Fin 3 → Fin 10) g).val < r)
    (hStep : targetCCZNativeAdvance G fallback split tracks π order r raw s = some t) :
    t.controls[g.val]? = s.controls[g.val]? := by
  have hr : r < 10 := by
    by_contra! h
    simp [targetCCZNativeAdvance,h] at hStep
  let stage : Fin 10 := ⟨r,hr⟩
  let cell := targetCCZControlOrdinal stage
  change ((![1,5,7] : Fin 3 → Fin 10) g).val < stage.val at hPast
  have hMiss : stage.val = 1 ∨ stage.val = 5 ∨ stage.val = 7 → cell.val ≠ g.val := by
    intro h
    rcases h with h | h | h
    · have he : stage = 1 := Fin.ext h
      rw [he] at hPast
      fin_cases g <;> contradiction
    · have he : stage = 5 := Fin.ext h
      change (targetCCZControlOrdinal stage).val ≠ g.val
      rw [he] at hPast ⊢
      fin_cases g <;> first | decide | contradiction
    · have he : stage = 7 := Fin.ext h
      change (targetCCZControlOrdinal stage).val ≠ g.val
      rw [he] at hPast ⊢
      fin_cases g <;> first | decide | contradiction
  unfold targetCCZNativeAdvance at hStep
  rw [dif_pos hr] at hStep
  exact nativeCCZUseAdvance_control_at split tracks π stage (targetCCZPlacedUse G fallback split tracks
    (s.verifierState.member 0 0) stage) s t raw (s.verifierState.privateControl 0 0 cell) (order cell) cell.val g.val hMiss hStep

/-- Once a member is used by an original controlled cut, no later successful
target transition can change its selection. -/
theorem targetCCZNativeAdvance_preservesMember {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (s t : NativeCCZKeyState v) (g : Fin 3)
    (hPast : (cczUseControlCut g).val ≤ r) (hStep : targetCCZNativeAdvance G fallback split tracks π order r raw s = some t) :
    t.verifierState.member 0 0 g = s.verifierState.member 0 0 g := by
  have hDirect : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  have h := targetCCZNativeAdvance_preservesControl G fallback split tracks π order r raw s t g (hDirect.trans_le hPast) hStep
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  unfold NativeCCZVerifierState.member
  rw [hIndex]
  change ((t.controls[g.val]?).getD []).getD 1 false = ((s.controls[g.val]?).getD []).getD 1 false
  rw [h]

/-- On an accepted target segment, the complete control cells agree with
each earlier state after the corresponding direct check. -/
theorem targetCCZNativeCompleted_control_agrees {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : ℕ → Str) (k n : ℕ) (g : Fin 3)
    (hKnown : ((![1,5,7] : Fin 3 → Fin 10) g).val < k) (hKn : k ≤ n) :
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    let current (j : ℕ) := (List.range j).foldl advance (some seed)
    ∀ s t : NativeCCZKeyState v, current k = some s → current n = some t →
      s.controls[g.val]? = t.controls[g.val]? := by
  intro advance current s t hStart hFinish
  induction n generalizing t with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hKn
    rw [hk,hFinish,Option.some.injEq] at hStart
    rw [hStart]
  | succ n ih =>
    by_cases hk : k = n+1
    · rw [hk,hFinish,Option.some.injEq] at hStart
      rw [hStart]
    · have hn : k ≤ n := by omega
      have hSucc : current (n+1) = advance (current n) n := by
        unfold current
        rw [List.range_succ,List.foldl_append]
        rfl
      rw [hSucc] at hFinish
      cases hMid : current n with
      | none => rw [hMid] at hFinish; contradiction
      | some u =>
        rw [hMid] at hFinish
        exact (ih hn u hMid).trans (targetCCZNativeAdvance_preservesControl G fallback split tracks π order n (raw n) u t g
          (hKnown.trans_le hn) hFinish).symm

/-- On a completed target transcript, the final member table agrees with
every earlier cut on all choices available by that cut. -/
theorem targetCCZNativeCompleted_member_agrees {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : ℕ → Str) (k n : ℕ) (g : Fin 3)
    (hKnown : (cczUseControlCut g).val ≤ k) (hKn : k ≤ n) :
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    let current (j : ℕ) := (List.range j).foldl advance (some seed)
    ∀ s t : NativeCCZKeyState v, current k = some s → current n = some t →
      s.verifierState.member 0 0 g = t.verifierState.member 0 0 g := by
  intro advance current s t hStart hFinish
  have hDirect : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  have h := targetCCZNativeCompleted_control_agrees G fallback split tracks π order seed raw k n g
    (hDirect.trans_le hKnown) hKn s t hStart hFinish
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  unfold NativeCCZVerifierState.member
  rw [hIndex]
  change ((s.controls[g.val]?).getD []).getD 1 false = ((t.controls[g.val]?).getD []).getD 1 false
  rw [h]

/-- The actual per-cut member table and original padded records of a
successful target replay produce the native ten-cut bank operator. -/
theorem targetCCZSharedUsePrefix_ofReplay {v base height ambient gates reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) (ψ : QState ambient) (cut : Fin 11)
    (states : Fin 11 → NativeCCZKeyState v) :
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    (∀ j : Fin 11, (List.range j.val).foldl advance (some seed) = some (states j)) →
    let member (s : Fin 10) := (states s.castSucc).verifierState.member 0 0
    let chosen := (states (Fin.last 10)).verifierState.member 0 0
    targetCCZSharedUsePrefix G.place split tracks member raw hCount hGates ψ cut =
      nativeLocalUsePrefix split tracks chosen 0 raw (targetCCZLocalBankPlace G.place) ψ cut := by
  intro pad reply advance hAt member chosen
  refine targetCCZSharedUsePrefix_eq_local G.place split tracks member chosen ?_ raw hCount hGates ψ cut
  intro s g hKnown
  exact targetCCZNativeCompleted_member_agrees G fallback split tracks π order seed reply s.val 10 g hKnown s.isLt.le
    (states s.castSucc) (states (Fin.last 10)) (hAt s.castSucc) (hAt (Fin.last 10))

end QSampVerif
