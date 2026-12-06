import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketSpectator
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorReference

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The physical spectator after refilling a graph ticket cell has the
same original unused axes and tags. Its first replies are exactly the
refilled pristine bits and the retained marked raw bits. -/
theorem graphTickets_spectatorCompletion {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (plans : List MBQCCopyPlan)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n)
    (K : ℕ) (hK : K = modes.length) :
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    ∀ (ticket : Fin m → (Qubits 2 × Bool) × Qubits 4) (answer : Fin windows.before.length → Bool),
    let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site ticket coins)
    let refill := path.withFreshLabels request (path.computationReplies answer)
    path.request = rspIndexedRequest calibration defect modes coins →
    ∀ (hKeep : r*r ≤ (path.log (r*r)).retained.length)
      (hRefill : r*r ≤ (refill.log (r*r)).retained.length),
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let A : NativeSourceOrientationHistory S κ L P.n r Index :=
      {path.orientationHistory (r := r) hFull hKeep input hInput false with copied := copied}
    let B : NativeSourceOrientationHistory S κ L P.n r Index :=
      {refill.orientationHistory (r := r) hFull hRefill input hInput false with copied := copied}
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let addr := nativeSourceGraphPrefixAddresses hSize
    let unused (j : Fin (r*r-m)) : Bool :=
      let i := Fin.cast hFull.symm (rspTagVertexOrder r (addr (.inr j)))
      if family i = none then answer i else nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0
    (∀ s : RSPTagVertex r → Bool,
      nativeSourceGraphSpectatorKet hSize marks s (B.graphLabels marks tags) ψ₀ =
      nativeSourceGraphSpectatorKet hSize marks s
        (nativeSourceGraphSpectatorLabelCompletion hSize (A.graphLabels marks tags) unused) ψ₀) ∧
    (∀ u : Qubits m, (∏ j : Fin m, let read := B.graphLabels marks tags (addr (.inl j)) 0
      (computationSiteLabel read.1 read.2).unpadded (u j)) =
      ∏ j : Fin m, (computationSiteLabel ((modes.getD j.val .computational).axis 0) false).unpadded (u j)) := by
  subst K
  intro m pick windows family path hSlot hFull hFit site ticket answer request refill hOld hKeep hRefill
    Index A B hSize addr unused
  let K := modes.length
  let old := rspIndexedRequest calibration defect modes coins
  have hWindow := rspSourceKeepWindows_spec pick K N
  have hPickOld : sourceRequestPrepares path.request = pick :=
    (congrArg sourceRequestPrepares hOld).trans (nativeSourceIndexedRequest_prepares calibration defect modes coins)
  have hPickNew : sourceRequestPrepares refill.request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site ticket coins)
  have hSchedule (p' : NativeSourceLowFixedPath P S κ L windows family) (h : sourceRequestPrepares p'.request = pick) :
      windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p'.request) (r*r) N := by
    rw [h,← hModes]
    exact hWindow.1
  have hTagAxis (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (path.request (windows.before.get i).2) j.succ := by
    let clock := (windows.before.get i).2
    have h := originalGraphReticket_request calibration defect modes site ticket coins clock
    change request clock = (match old clock with
      | .test trial => .test trial
      | .prepare u => .prepare (Fin.cons _ (Fin.tail u))) at h
    change sourceRequestAxes (request clock) j.succ = sourceRequestAxes (path.request clock) j.succ
    have hBase : path.request clock = old clock := congrFun hOld clock
    rw [h,hBase]
    cases old clock <;> rfl
  have hAux := path.withComputationReplies_referenceAux hFull hWindow.2 (hSchedule path hPickOld)
    request answer (hPickOld.trans hPickNew.symm) hTagAxis marks tags input hInput copied false hKeep hRefill
  have hClock (j : Fin m) : site j = (windows.before.get (j.castLE hSlot)).2 :=
    originalGraphRetainedAttemptEmbedding_window pick K N m hSlot j
  have hNo : (windows.before.map Prod.snd).Nodup := by
    rw [hWindow.1]
    exact (List.nodup_range.filter _).take
  have hFirst (j : Fin (r*r-m)) : B.graphLabels marks tags (addr (.inr j)) 0 =
      nativeSourceGraphSpectatorLabelCompletion hSize (A.graphLabels marks tags) unused (addr (.inr j)) 0 := by
    let v := addr (.inr j)
    let i := Fin.cast hFull.symm (rspTagVertexOrder r v)
    let clock := (windows.before.get i).2
    have hRank : m ≤ i.val := by
      change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hSize) (finSumFinEquiv (.inr j))))).val
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      change m ≤ m+j.val
      omega
    have hOutside : clock ∉ Set.range site := by
      rintro ⟨l,hl⟩
      rw [hClock] at hl
      change (windows.before.get (l.castLE hSlot)).2 = (windows.before.get i).2 at hl
      have hLen : windows.before.length = (windows.before.map Prod.snd).length := by rw [List.length_map]
      have hRows : (windows.before.map Prod.snd).get (Fin.cast hLen (l.castLE hSlot)) =
          (windows.before.map Prod.snd).get (Fin.cast hLen i) := by
        simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using hl
      have hRanks := congrArg Fin.val (hNo.get_inj_iff.mp hRows)
      change l.val = i.val at hRanks
      exact (Nat.not_lt_of_ge hRank) (hRanks ▸ l.isLt)
    have hOldFirst := path.graphLabels_first hFull hWindow.2 (hSchedule path hPickOld)
      hKeep input hInput false copied marks tags v
    have hNewFirst := refill.graphLabels_first hFull hWindow.2 (hSchedule refill hPickNew)
      hRefill input hInput false copied marks tags v
    have hRequest : refill.request clock = path.request clock :=
      (originalGraphReticket_request_off calibration defect modes site ticket coins clock hOutside).trans (congrFun hOld clock).symm
    have hReply : nativeSourceLowActiveKeptLabel (family i) (refill.raw i).2 0 = unused j := by
      have h := congrFun (path.withComputationReplies_label request answer i) 0
      change _ = unused j
      by_cases hNone : family i = none
      · simpa only [unused,i,v,if_pos hNone,Fin.cons_zero] using h
      · simpa only [unused,i,v,if_neg hNone] using h
    change B.graphLabels marks tags v 0 = nativeSourceGraphSpectatorLabelCompletion hSize (A.graphLabels marks tags) unused v 0
    refine hNewFirst.trans (Eq.trans ?_ (nativeSourceGraphSpectatorLabelCompletion_unused hSize (A.graphLabels marks tags) unused j).symm)
    exact congrArg₂ Prod.mk ((congrArg (fun req => sourceRequestAxes req 0) hRequest).trans
      (congrArg Prod.fst hOldFirst).symm) hReply
  refine ⟨fun s => nativeSourceGraphSpectatorKet_congr hSize marks s _ _ ψ₀ hFirst (fun v j => hAux.1 v j),?_⟩
  have hMode (j : Fin m) :
      let i := j.castLE (hSize.trans hFull.symm.le)
      ∃ c : Fin 4, sourceRequestAxes (refill.request (windows.before.get i).2) 0 = (modes.getD j.val .computational).axis c := by
    intro i
    refine ⟨bitsEquivFin 2 (ticket j).1.1,?_⟩
    have h := originalGraphReticket_request_at (N := N) calibration defect modes coins ticket hFit j
    change request (site j) = .prepare _ at h
    rw [hClock] at h
    change sourceRequestAxes (request ((windows.before.get (j.castLE hSlot)).2)) 0 = _
    rw [h]
    rfl
  exact refill.graphClearKet_of_modes hFull hWindow.2 (hSchedule refill hPickNew) hRefill hSize
    input hInput false copied marks tags (fun j => modes.getD j.val .computational) hMode

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
