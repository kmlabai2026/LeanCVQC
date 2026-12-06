import Theorems.Lem_QSampVerif_NativeSourceLowComputationReplies
import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators
import Theorems.Lem_QSampVerif_NativeSourceLowGraphSeedDecode
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorKet

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12600

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- Two original graph ticket refills of the same raw source cell preserve
its unused computation and tag spectator at every common orientation.
Their active clear computation vectors come from the same public modes. -/
theorem graphTickets_spectator {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (plans : List MBQCCopyPlan)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (side : Bool) (copied : Fin (r*r) → Bool) (ψ₀ : QState P.n) :
    let K := modes.length
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration K defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family)
      (hSlots : m ≤ windows.before.length) (hFull : windows.before.length = r*r),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := modes.getD j.val .computational
    ∀ (left right : Fin m → Ticket) (unused : Fin windows.before.length → Bool),
    let request (tickets : Fin m → Ticket) := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    let answer (tickets : Fin m → Ticket) (i : Fin windows.before.length) :=
      if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
    let refill (tickets : Fin m → Ticket) := path.withFreshLabels (request tickets) (path.computationReplies (answer tickets))
    path.request = rspIndexedRequest calibration defect modes coins →
    ∀ (hLeft : r*r ≤ ((refill left).log (r*r)).retained.length)
      (hRight : r*r ≤ ((refill right).log (r*r)).retained.length),
    let Index (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X : NativeSourceOrientationHistory S κ L P.n r Index := {(refill left).orientationHistory (r := r) hFull hLeft input hInput side with copied := copied}
    let Y : NativeSourceOrientationHistory S κ L P.n r Index := {(refill right).orientationHistory (r := r) hFull hRight input hInput side with copied := copied}
    let hSize : m ≤ r*r := hSlots.trans hFull.le
    let addr : Fin m ⊕ Fin (r*r-m) ≃ RSPTagVertex r := nativeSourceGraphPrefixAddresses hSize
    let active (label : RSPTagVertex r → Fin 9 → Axis × Bool) (word : Qubits m) := ∏ j : Fin m,
      let read := label (addr (.inl j)) 0
      (computationSiteLabel read.1 read.2).unpadded (word j)
    let clear (word : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((mode j).axis 0) false).unpadded (word j)
    (∀ (orient : RSPTagVertex r → Bool), nativeSourceGraphSpectatorKet hSize marks orient (X.graphLabels marks tags) ψ₀ =
      nativeSourceGraphSpectatorKet hSize marks orient (Y.graphLabels marks tags) ψ₀) ∧
    X.computationReferenceAux marks tags = Y.computationReferenceAux marks tags ∧
    active (X.graphLabels marks tags) = clear ∧ active (Y.graphLabels marks tags) = clear := by
  intro K m pick windows family path hSlots hFull hFit site mode left right unused request answer refill hOld
    hLeft hRight Index X Y hSize addr active clear
  have hWindow := rspSourceKeepWindows_spec pick K N
  let old := rspIndexedRequest calibration defect modes coins
  have hOldPick : sourceRequestPrepares path.request = pick :=
    (congrArg sourceRequestPrepares hOld).trans (nativeSourceIndexedRequest_prepares calibration defect modes coins)
  have hPick (tickets : Fin m → Ticket) : sourceRequestPrepares (refill tickets).request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site tickets coins)
  have hKeep (q : NativeSourceLowFixedPath P S κ L windows family) (hq : sourceRequestPrepares q.request = pick) :
      windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares q.request) (r*r) N := by
    rw [hq,← hModes]
    exact hWindow.1
  have hBase : r*r ≤ (path.log (r*r)).retained.length := by
    rw [path.retained_length (r*r) N hWindow.2 (hKeep path hOldPick),hFull]
  have hTagAxis (tickets : Fin m → Ticket) (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request tickets (windows.before.get i).2) j.succ =
        sourceRequestAxes (path.request (windows.before.get i).2) j.succ := by
    let clock := (windows.before.get i).2
    have h := originalGraphReticket_request calibration defect modes site tickets coins clock
    change request tickets clock = (match old clock with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons _ (Fin.tail axes))) at h
    change sourceRequestAxes (request tickets clock) j.succ = sourceRequestAxes (path.request clock) j.succ
    have hBase : path.request clock = old clock := congrFun hOld clock
    rw [h,hBase]
    cases old clock <;> rfl
  have hAuxL := path.withComputationReplies_referenceAux hFull hWindow.2 (hKeep path hOldPick)
    (request left) (answer left) (hOldPick.trans (hPick left).symm) (hTagAxis left) marks tags input hInput copied side hBase hLeft
  have hAuxR := path.withComputationReplies_referenceAux hFull hWindow.2 (hKeep path hOldPick)
    (request right) (answer right) (hOldPick.trans (hPick right).symm) (hTagAxis right) marks tags input hInput copied side hBase hRight
  have hTags (v : RSPTagVertex r) (j : Fin 8) : X.graphLabels marks tags v j.succ = Y.graphLabels marks tags v j.succ :=
    (hAuxL.1 v j).trans (hAuxR.1 v j).symm
  have hClock (j : Fin m) : site j = (windows.before.get (j.castLE hSlots)).2 :=
    originalGraphRetainedAttemptEmbedding_window pick K N m hSlots j
  have hNo : (windows.before.map Prod.snd).Nodup := by
    rw [hWindow.1]
    exact (List.nodup_range.filter _).take
  have hOutside (i : Fin windows.before.length) (hi : m ≤ i.val) : (windows.before.get i).2 ∉ Set.range site := by
    rintro ⟨j,hj⟩
    rw [hClock] at hj
    have hLen : windows.before.length = (windows.before.map Prod.snd).length := by rw [List.length_map]
    have hRows : (windows.before.map Prod.snd).get (Fin.cast hLen (j.castLE hSlots)) =
        (windows.before.map Prod.snd).get (Fin.cast hLen i) := by
      simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using hj
    have hRanks := congrArg Fin.val (hNo.get_inj_iff.mp hRows)
    change j.val = i.val at hRanks
    exact (Nat.not_lt_of_ge hi) (hRanks ▸ j.isLt)
  have hUnused (j : Fin (r*r-m)) : X.graphLabels marks tags (addr (.inr j)) 0 = Y.graphLabels marks tags (addr (.inr j)) 0 := by
    let v := addr (.inr j)
    let i := Fin.cast hFull.symm (rspTagVertexOrder r v)
    let clock := (windows.before.get i).2
    have hRank : m ≤ i.val := by
      change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hSize) (finSumFinEquiv (.inr j))))).val
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      change m ≤ m+j.val
      omega
    have hClockL := originalGraphReticket_request_off calibration defect modes site left coins clock (hOutside i hRank)
    have hClockR := originalGraphReticket_request_off calibration defect modes site right coins clock (hOutside i hRank)
    have hReq : request left clock = request right clock := hClockL.trans hClockR.symm
    have hLabelL := path.withComputationReplies_label (request left) (answer left) i
    have hLabelR := path.withComputationReplies_label (request right) (answer right) i
    have hAnswer : answer left i = answer right i := by simp only [answer,dif_neg (Nat.not_lt_of_ge hRank)]
    have hRaw : nativeSourceLowActiveKeptLabel (family i) ((refill left).raw i).2 =
        nativeSourceLowActiveKeptLabel (family i) ((refill right).raw i).2 := by
      dsimp only at hLabelL hLabelR
      rw [hAnswer] at hLabelL
      exact hLabelL.trans hLabelR.symm
    have hFirstL := (refill left).graphLabels_first hFull hWindow.2 (hKeep (refill left) (hPick left))
      hLeft input hInput side copied marks tags v
    have hFirstR := (refill right).graphLabels_first hFull hWindow.2 (hKeep (refill right) (hPick right))
      hRight input hInput side copied marks tags v
    exact hFirstL.trans ((congrArg₂ Prod.mk (congrArg (fun x => sourceRequestAxes x 0) hReq)
      (congrFun hRaw 0)).trans hFirstR.symm)
  have hMode (tickets : Fin m → Ticket) (j : Fin m) :
      let i := j.castLE (hSize.trans hFull.symm.le)
      ∃ c : Fin 4, sourceRequestAxes ((refill tickets).request (windows.before.get i).2) 0 = (mode j).axis c := by
    intro i
    refine ⟨bitsEquivFin 2 (tickets j).1.1,?_⟩
    have h := originalGraphReticket_request_at (N := N) calibration defect modes coins tickets hFit j
    change request tickets (site j) = .prepare _ at h
    rw [hClock] at h
    change sourceRequestAxes (request tickets ((windows.before.get (j.castLE hSlots)).2)) 0 = _
    rw [h]
    rfl
  refine ⟨fun orient => nativeSourceGraphSpectatorKet_congr hSize marks orient _ _ ψ₀ hUnused hTags,
    hAuxL.2.trans hAuxR.2.symm,funext ?_,funext ?_⟩
  · exact (refill left).graphClearKet_of_modes hFull hWindow.2 (hKeep (refill left) (hPick left)) hLeft hSize
      input hInput side copied marks tags mode (hMode left)
  · exact (refill right).graphClearKet_of_modes hFull hWindow.2 (hKeep (refill right) (hPick right)) hRight hSize
      input hInput side copied marks tags mode (hMode right)

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
