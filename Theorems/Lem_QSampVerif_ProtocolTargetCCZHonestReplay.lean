import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestHadamardStep
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestDirectStep
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestControlledStep

set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- Every grouped strict report on the selected original target resource
bank passes the actual typed verifier. The chronological state has the
analytic working keys and exactly the earlier decoded control cells. -/
theorem targetCCZHonestReplay_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (decoded : UseDecodedRecord) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let c := useDecodedBit decoded.2.2
    let selected (g : Fin 3) := xor (c g) (order g)
    let source := targetCCZBankKey G fallback seed
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      (∀ j r, targetCCZNativeWorkingKeys G fallback (states j) selected j r = boundary j (useWire (Fin.ofNat 6 r.val))) ∧
      (∀ j g, ((![1,5,7] : Fin 3 → Fin 10) g).val < j.val →
        (states j).controls[g.val]? = some [c g,selected g]) := by
  classical
  intro seed c selected source original key aux pad reply advance boundary hDecode
  let direct (g : Fin 3) : Fin 10 := ![1,5,7] g
  let works (q : NativeCCZKeyState v) (j : Fin 11) := ∀ r : Fin (nativeUseWorkingCount j),
    targetCCZNativeWorkingKeys G fallback q selected j r = boundary j (useWire (Fin.ofNat 6 r.val))
  let controls (q : NativeCCZKeyState v) (j : Fin 11) := ∀ g : Fin 3, (direct g).val < j.val →
    q.controls[g.val]? = some [c g,selected g]
  have hChrono (k : ℕ) : ∀ hk : k < 11, ∃ q,
      (List.range k).foldl advance (some seed) = some q ∧ works q ⟨k,hk⟩ ∧ controls q ⟨k,hk⟩ := by
    induction k with
    | zero =>
      intro hk
      refine ⟨seed,rfl,?_,fun g h => (Nat.not_lt_zero _ h).elim⟩
      intro r
      change targetCCZNativeWorkingKeys G fallback seed selected 0 r = boundary 0 (useWire (Fin.ofNat 6 r.val))
      rw [targetCCZNativeWorkingKeys_initial G fallback keys selected]
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      change keys r = key (useWire (Fin.ofNat 6 r.val))
      rw [he]
      exact (targetCCZSelectedOriginalPads_incoming G fallback tracks selected keys r).symm
    | succ k ih =>
      intro hk
      let stage : Fin 10 := ⟨k,by omega⟩
      obtain ⟨s,hAt,hWork,hCells⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
      have hh : (List.range k).foldl advance (some seed) = some s := hAt
      have hf := targetCCZReplay_futureKeys G fallback split tracks π order reply keys k s hh
      have hs : s.pads.length = ambient := hf.1.1
      have hc : 3 ≤ s.controls.length := by simp [hf.1.2.1]
      have hFresh (p : TargetCCZAuxPacket) (hp : stage.val ≤ p.openCut.val) :
          targetCCZBankKey G fallback s (.inr p) = source (.inr p) := hf.2 p hp
      have hBefore : works s stage.castSucc := hWork
      have hStored (g : Fin 3) (h : (direct g).val < stage.val) :
          s.verifierState.privateControl 0 0 g = c g ∧ s.verifierState.member 0 0 g = selected g := by
        have hi : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
        unfold NativeCCZVerifierState.privateControl NativeCCZVerifierState.member
        rw [hi]
        change ((s.controls[g.val]?).getD []).getD 0 false = c g ∧ ((s.controls[g.val]?).getD []).getD 1 false = selected g
        rw [hCells g h]
        exact ⟨rfl,rfl⟩
      have hEarlier (g : Fin 3) : (direct g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
      have known (j : Fin 10) (h : j = stage) (g : Fin 3) (hg : (cczUseControlCut g).val ≤ j.val) :
          s.verifierState.member 0 0 g = selected g := (hStored g ((hEarlier g).trans_le (h ▸ hg))).2
      have hStep :
          ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val (pad stage) s = some next ∧
            works next stage.succ ∧
            ∀ g : Fin 3, direct g = stage → next.controls[g.val]? = some [c g,selected g] := by
        by_cases hH : ∃ g, cczUseOpenHadamard g = stage
        · obtain ⟨g,he⟩ := hH
          obtain ⟨n,hn,hw⟩ := targetCCZHadamardStep_aligned G fallback split tracks π order selected source raw decoded hCount g s hs
            (known _ he) (he ▸ hBefore) (fun p hp => hFresh p (he ▸ hp)) hDecode
          refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
          intro j hj
          have hn : direct j ≠ cczUseOpenHadamard g := by fin_cases g <;> fin_cases j <;> decide
          exact (hn (hj.trans he.symm)).elim
        by_cases hD : ∃ g, direct g = stage
        · obtain ⟨g,he⟩ := hD
          have hb : works s (direct g).castSucc := he.symm ▸ hBefore
          obtain ⟨n,hn,hd,hw⟩ := targetCCZDirectStep_aligned G fallback split tracks π order selected source raw decoded hCount g s hs hc
            (known _ he) hb hDecode
          refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
          intro j hj
          have hdInj : Function.Injective direct := by
            intro a b hh
            fin_cases a <;> fin_cases b <;> first | rfl | cases hh
          have hv : j = g := hdInj (hj.trans he.symm)
          exact hv ▸ hd
        have hC : ∃ g, cczUseControlCut g = stage := by
          generalize he : stage = j at hH hD ⊢
          fin_cases j
          · exact (hH ⟨0,rfl⟩).elim
          · exact (hD ⟨0,rfl⟩).elim
          · exact (hH ⟨1,rfl⟩).elim
          · exact ⟨0,rfl⟩
          · exact (hH ⟨2,rfl⟩).elim
          · exact (hD ⟨1,rfl⟩).elim
          · exact ⟨1,rfl⟩
          · exact (hD ⟨2,rfl⟩).elim
          · exact ⟨2,rfl⟩
          · exact (hH ⟨3,rfl⟩).elim
        obtain ⟨g,he⟩ := hC
        have hPrivate := (hStored g (he ▸ hEarlier g)).1
        obtain ⟨n,hn,hw⟩ := targetCCZControlledStep_aligned G fallback split tracks π order selected source raw decoded
          hCount g s hs (known _ he) hPrivate (he ▸ hBefore) (fun p hp => hFresh p (he ▸ hp)) hDecode
        refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
        intro j hj
        have hn : direct j ≠ cczUseControlCut g := by fin_cases g <;> fin_cases j <;> decide
        exact (hn (hj.trans he.symm)).elim
      obtain ⟨n,hn,hw,hDirect⟩ := hStep
      have hReply : reply k = pad stage := dif_pos stage.isLt
      refine ⟨n,?_,hw,?_⟩
      · rw [List.range_succ,List.foldl_append,hAt]
        change targetCCZNativeAdvance G fallback split tracks π order k (reply k) s = some n
        rw [hReply]
        exact hn
      · intro g hg
        change (direct g).val < k+1 at hg
        by_cases he : (direct g).val < k
        · exact (targetCCZNativeAdvance_preservesControl G fallback split tracks π order k (pad stage) s n g he hn).trans (hCells g he)
        · exact hDirect g (Fin.ext (by change (direct g).val = k; omega))
  have ht (j : Fin 11) := hChrono j.val j.isLt
  choose states hRun hWork hCells using ht
  exact ⟨states,hRun,hWork,hCells⟩

/-- A physical reply word can belong to at most one accepted decoded
control fiber, even when the original resource pads selected by distinct
control fibers are different. -/
theorem targetCCZHonestReport_unique {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (a b : UseDecodedRecord) :
    let original (d : UseDecodedRecord) := targetCCZSelectedOriginalPads G fallback tracks
      (fun g => xor (useDecodedBit d.2.2 g) (order g)) keys
    let check (d : UseDecodedRecord) := decodeNativeUse split tracks π
      (originalNativeUseAux (original d)) (originalNativeUseKeys (original d)) (useBankRawRecord raw) = some d
    check a → check b → a = b := by
  intro original check ha hb
  obtain ⟨A,hA,_,haCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount a ha
  obtain ⟨B,hB,_,hbCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount b hb
  let final := Fin.last 10
  have hSame : A final = B final := Option.some.inj ((hA final).symm.trans (hB final))
  have hBit (g : Fin 3) : useDecodedBit a.2.2 g = useDecodedBit b.2.2 g := by
    have hPast : ((![1,5,7] : Fin 3 → Fin 10) g).val < final.val := by fin_cases g <;> decide
    have h := (haCells final g hPast).symm.trans ((congrArg (fun s : NativeCCZKeyState v => s.controls[g.val]?) hSame).trans
      (hbCells final g hPast))
    exact congrArg (fun w : Str => w.getD 0 false) (Option.some.inj h)
  have hReports : a.2.2 = b.2.2 := Prod.ext (hBit 0) (Prod.ext (hBit 1) (hBit 2))
  have hOriginal : original a = original b := by
    unfold original
    rw [hReports]
  unfold check at ha hb
  rw [hOriginal,hb] at ha
  exact (Option.some.inj ha).symm

end QSampVerif
