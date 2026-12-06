import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators
import Theorems.Lem_QSampVerif_NativeSourceComputationReplayGuard
import Theorems.Lem_QSampVerif_NativeSourceLowComputationReplies

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open NativeMeasurement NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- In the common chronological key chart the physical first axis and
reply at a marked input are determined by its fixed mode and long key. -/
theorem originalRSPGraphSeedTickets_modeKey (left right : List RSPComputationMode) {m : ℕ}
    (a b : Fin m → MBQCPadWord.Key) (i : Fin m)
    (hMode : left.getD i.val .computational = right.getD i.val .computational) (hKey : a i = b i) :
    let mode (p : List RSPComputationMode) (j : Fin m) := decide (p.getD j.val .computational = .computational)
    let l := originalRSPGraphSeedTickets (mode left) a i
    let r := originalRSPGraphSeedTickets (mode right) b i
    ((left.getD i.val .computational).axis (bitsEquivFin 2 l.1.1),l.1.2) =
      ((right.getD i.val .computational).axis (bitsEquivFin 2 r.1.1),r.1.2) := by
  intro mode l r
  have hSlot (p : List RSPComputationMode) :
      (if mode p i then RSPComputationMode.computational else .equatorial) = p.getD i.val .computational := by
    unfold mode
    cases p.getD i.val .computational <;> rfl
  have hLeft := originalRSPGraphSeedTickets_axisReply (mode left) a i
  have hRight := originalRSPGraphSeedTickets_axisReply (mode right) b i
  dsimp only at hLeft hRight
  rw [hSlot left] at hLeft
  rw [hSlot right] at hRight
  change _ = nativeSourceComputationKeyAxisReply (mode left i) (a i) at hLeft
  change _ = nativeSourceComputationKeyAxisReply (mode right i) (b i) at hRight
  rw [hLeft,hRight,hKey]
  have hBit : mode left i = mode right i := congrArg (fun s : RSPComputationMode => decide (s = .computational)) hMode
  rw [hBit]

/-- The original private tag axes at a retained clock are common
across the ranked modes and independent first-axis tickets. -/
theorem originalGraphReticket_tagAxis_roster {S : QFHEScheme} {κ L bits m : ℕ}
    (calibration defect : ℕ) (left right : List RSPComputationMode)
    (site : Fin m ↪ ℕ) (leftTicket rightTicket : Fin m → Ticket)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLength : left.length = right.length)
    (clock : ℕ) (j : Fin 8) :
    sourceRequestAxes (rspIndexedRequest calibration defect left (originalGraphReticketCoins site leftTicket coins) clock) j.succ =
      sourceRequestAxes (rspIndexedRequest calibration defect right (originalGraphReticketCoins site rightTicket coins) clock) j.succ := by
  have hLeft : (originalGraphReticketCoins site leftTicket coins clock).keep = (coins clock).keep := rfl
  have hRight : (originalGraphReticketCoins site rightTicket coins clock).keep = (coins clock).keep := rfl
  unfold rspIndexedRequest rspAttemptRequestAtCount
  rw [hLeft,hRight,hLength]
  by_cases hKeep : rspChoosePreparation calibration right.length defect (coins clock).keep = true
  · simp only [if_pos hKeep]
    rfl
  · simp only [if_neg hKeep]
    rfl

/-- At a common original source clock, the test request uses the same
test coin in every private roster. A retained request is determined
by its actual first axis and eight unchanged tag axes. -/
theorem rspIndexedRequest_eq_of_clockAxis {S : QFHEScheme} {κ L bits : ℕ}
    (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (left right : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ)
    (hLen : leftModes.length = rightModes.length)
    (hKeep : ∀ j, (left j).keep = (right j).keep)
    (hTest : (left i).test = (right i).test) (hTags : (left i).tags = (right i).tags) :
    let pick := rspIndexedChoice calibration leftModes.length defect left
    let slot := (rspKeptIndices pick leftModes.length i).length
    (pick i = true →
      (leftModes.getD slot .computational).axis (bitsEquivFin 2 (left i).equatorial) =
        (rightModes.getD slot .computational).axis (bitsEquivFin 2 (right i).equatorial)) →
    rspIndexedRequest calibration defect leftModes left i = rspIndexedRequest calibration defect rightModes right i := by
  intro pick slot hAxis
  have hPick : rspIndexedChoice calibration rightModes.length defect right = pick := by
    funext j
    unfold pick rspIndexedChoice
    rw [hLen,hKeep j]
  unfold rspIndexedRequest
  rw [hPick,← hLen]
  change rspAttemptRequestAtCount calibration defect leftModes slot (left i) =
    rspAttemptRequestAtCount calibration defect rightModes slot (right i)
  unfold rspAttemptRequestAtCount
  rw [← hLen,← hKeep i]
  change (if pick i then RSPAttemptRequest.prepare _ else RSPAttemptRequest.test _) =
    (if pick i then RSPAttemptRequest.prepare _ else RSPAttemptRequest.test _)
  cases hi : pick i
  · simp only [Bool.false_eq_true,if_false,hTest]
  · simp only [if_true,rspPreparationAxes,hTags,hAxis hi]

/-- One physical source clock reads the same preparation or test
request across the original rosters whenever its actual marked axis
agrees. A clock outside the graph uses the common mode suffix. -/
theorem originalGraphReticket_request_roster {S : QFHEScheme} {κ L bits N m : ℕ}
    (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (left right : Fin m → Ticket)
    (hLen : leftModes.length = rightModes.length)
    (hTail : leftModes.drop m = rightModes.drop m) :
    let K := leftModes.length
    let pick := rspIndexedChoice calibration K defect coins
    ∀ (hFit : m ≤ (rspKeptIndices pick K N).length),
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    ∀ (i : ℕ), i < N →
      (∀ j : Fin m, site j = i →
        (leftModes.getD j.val .computational).axis (bitsEquivFin 2 (left j).1.1) =
          (rightModes.getD j.val .computational).axis (bitsEquivFin 2 (right j).1.1)) →
      rspIndexedRequest calibration defect leftModes (originalGraphReticketCoins site left coins) i =
        rspIndexedRequest calibration defect rightModes (originalGraphReticketCoins site right coins) i := by
  intro K pick hFit site i hi hActive
  let cL := originalGraphReticketCoins site left coins
  let cR := originalGraphReticketCoins site right coins
  let slot := (rspKeptIndices pick K i).length
  refine rspIndexedRequest_eq_of_clockAxis calibration defect leftModes rightModes cL cR i
    hLen (fun _ => rfl) rfl rfl ?_
  change pick i = true → (leftModes.getD slot .computational).axis (bitsEquivFin 2 (cL i).equatorial) =
    (rightModes.getD slot .computational).axis (bitsEquivFin 2 (cR i).equatorial)
  intro hPick
  by_cases ha : i ∈ Set.range site
  · obtain ⟨j,hj⟩ := ha
    have hRank := (rspKeptIndices_rank pick K N j.val (j.isLt.trans_le hFit)).2.2
    change (rspKeptIndices pick K (site j)).length = j.val at hRank
    have hSlot : slot = j.val := by unfold slot; rw [← hj]; exact hRank
    have hL : (cL i).equatorial = (left j).1.1 := by
      rw [← hj]
      change Function.extend site (fun k => (left k).1.1) (fun k => (coins k).equatorial) (site j) = _
      exact site.injective.extend_apply (fun k => (left k).1.1) (fun k => (coins k).equatorial) j
    have hR : (cR i).equatorial = (right j).1.1 := by
      rw [← hj]
      change Function.extend site (fun k => (right k).1.1) (fun k => (coins k).equatorial) (site j) = _
      exact site.injective.extend_apply (fun k => (right k).1.1) (fun k => (coins k).equatorial) j
    simpa only [hSlot,hL,hR] using hActive j hj
  · have hBound : m ≤ slot := by
      by_contra! h
      have hK : (rspKeptIndices pick K N).length ≤ K := by rw [rspKeptIndices_count]; exact min_le_left ..
      have hMem : i ∈ rspKeptIndices pick K N := (rspKeptIndices_mem_at pick K hi).2 ⟨hPick,h.trans_le (hFit.trans hK)⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hMem
      have hRank := (rspKeptIndices_rank pick K N j.val j.isLt).2.2
      change (rspKeptIndices pick K ((rspKeptIndices pick K N).get j)).length = j.val at hRank
      have hjm : j.val < m := by rw [hj] at hRank; exact hRank ▸ h
      exact ha ⟨⟨j.val,hjm⟩,hj⟩
    have hModes : leftModes.getD slot .computational = rightModes.getD slot .computational := by
      have h := congrArg (fun modes : List RSPComputationMode => modes.getD (slot-m) .computational) hTail
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_sub_of_le hBound] using h
    have hCoin : (cL i).equatorial = (cR i).equatorial := by
      change Function.extend site (fun j => (left j).1.1) (fun j => (coins j).equatorial) i =
        Function.extend site (fun j => (right j).1.1) (fun j => (coins j).equatorial) i
      rw [Function.extend_apply' _ _ _ ha,Function.extend_apply' _ _ _ ha]
    rw [hModes,hCoin]

namespace NativeSourceLowFixedPath

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The original source ciphertext operator is common to different
private rosters at fixed physical tickets on the marked graph sites.
The pristine requests may use each roster's own graph input modes. -/
theorem reticketGraphRoster_orientationPathOperator {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (hLen : leftModes.length = rightModes.length) (hTail : leftModes.drop m = rightModes.drop m) :
    let K₀ := leftModes.length
    let pick := rspIndexedChoice calibration K₀ defect coins
    let windows := rspSourceKeepWindows pick K₀ N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hGrid : windows.before.length = K) (D : Finset (Fin K))
      (_hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hGrid.symm i)).isSome = true),
    let hFit : m ≤ (rspKeptIndices pick K₀ N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K₀ N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K₀ N m hFit
    ∀ (left right : Fin m → Ticket) (a b : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin K → Bool) (side : Bool),
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let fill (mode : List RSPComputationMode) (q : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      path.withFreshLabels (rspIndexedRequest calibration defect mode (originalGraphReticketCoins site q coins)) fresh
    let op (p : NativeSourceLowFixedPath P S κ L windows family) :=
      nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hGrid.symm i) side).ideal)
        D I (fun i => (p.retained (Fin.cast hGrid.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hGrid) p.trailing.2)
    (∀ j : Fin m, (family (j.castLE hSlots)).isSome = true →
      (leftModes.getD j.val .computational).axis (bitsEquivFin 2 (left j).1.1) =
        (rightModes.getD j.val .computational).axis (bitsEquivFin 2 (right j).1.1)) →
    op (fill leftModes left a) = op (fill rightModes right b) := by
  intro K₀ pick windows family path hSlots K hGrid D hD hFit site left right a b copied side I fill op hAxis
  let L := fill leftModes left a
  let request := rspIndexedRequest calibration defect rightModes (originalGraphReticketCoins site right coins)
  have hChron := rspSourceKeepWindows_spec pick K₀ N
  have hSite (j : Fin m) : site j = (windows.before.get (j.castLE hSlots)).2 :=
    originalGraphRetainedAttemptEmbedding_window pick K₀ N m hSlots j
  have hRank (j : Fin windows.before.length) :
      (rspKeptIndices pick K₀ N).get (Fin.cast (by rw [← hChron.1,List.length_map]) j) =
        (windows.before.get j).2 := by
    have hl : j.val < (windows.before.map Prod.snd).length := by rw [List.length_map]; exact j.isLt
    have hr : j.val < (rspKeptIndices pick K₀ N).length := by rw [← hChron.1,List.length_map]; exact j.isLt
    have hList : windows.before.map Prod.snd = rspKeptIndices pick K₀ N := hChron.1
    have h := congrArg (fun row : List ℕ => row[j.val]?) hList
    change (windows.before.map Prod.snd)[j.val]? = (rspKeptIndices pick K₀ N)[j.val]? at h
    rw [List.getElem?_eq_getElem hl,List.getElem?_eq_getElem hr] at h
    change (rspKeptIndices pick K₀ N)[j.val]'hr = _
    calc
      _ = (windows.before.map Prod.snd)[j.val]'hl := (Option.some.inj h).symm
      _ = _ := by rw [List.getElem_map]; rfl
  have hNodup : (rspKeptIndices pick K₀ N).Nodup := (List.nodup_range.filter _).take
  have hMarked (j : Fin windows.before.length) (hj : (family j).isSome = true) :
      L.request (windows.before.get j).2 = request (windows.before.get j).2 := by
    have hAt := rspKeptIndices_rank pick K₀ N j.val (by rw [← hChron.1,List.length_map]; exact j.isLt)
    change (rspKeptIndices pick K₀ N).get (Fin.cast (by rw [← hChron.1,List.length_map]) j) < N ∧ _ at hAt
    rw [hRank j] at hAt
    refine originalGraphReticket_request_roster calibration defect leftModes rightModes coins left right hLen hTail
      hFit _ hAt.1 ?_
    intro k hk
    have hEq : k.castLE hSlots = j := by
      apply Fin.ext
      have he := (hRank (k.castLE hSlots)).trans ((hSite k).symm.trans (hk.trans (hRank j).symm))
      exact congrArg (fun j : Fin (rspKeptIndices pick K₀ N).length => j.val) (hNodup.get_inj_iff.mp he)
    exact hAxis k (hEq.symm ▸ hj)
  have hUnkept (i : ℕ) (hi : i < N) (hOff : i ∈ windows.before.flatMap Prod.fst++windows.after) :
      L.request i = request i := by
    refine originalGraphReticket_request_roster calibration defect leftModes rightModes coins left right hLen hTail
      hFit i hi (fun j hj => ?_)
    have hIn : i ∈ windows.before.map Prod.snd := by
      rw [← hj,hSite]
      exact List.mem_map_of_mem (f := Prod.snd) (List.get_mem windows.before _)
    exact False.elim (List.disjoint_left.mp (rspKeepWindows_unretained_disjoint windows N hChron.2) hOff hIn)
  have hBefore (i : Fin windows.before.length) (j : ℕ) (hj : j ∈ (windows.before.get i).1) :
      L.request j = request j := by
    apply hUnkept j _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.get_mem _ i,hj⟩))
    apply List.mem_range.mp
    rw [← hChron.2]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.get_mem _ i,List.mem_append_left _ hj⟩)
  have hAfter (j : ℕ) (hj : j ∈ windows.after) : L.request j = request j := by
    apply hUnkept j _ (List.mem_append_right _ hj)
    apply List.mem_range.mp
    rw [← hChron.2]
    exact List.mem_append_right _ hj
  have hReplay : L.withFreshLabels request b = fill rightModes right b := by
    unfold L fill withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  have h := L.withFreshLabels_orientationPathOperator hGrid request b D hD hBefore hMarked hAfter copied side
  change op (L.withFreshLabels request b) = op L at h
  rw [hReplay] at h
  exact h.symm

/-- The original source score and public Bell question are common
across the full ranked rosters of one raw source cell. The sampled
test requests and raw test openings are independent of graph modes. -/
theorem reticketGraphRoster_score_bellQuestion {S : QFHEScheme} {κ L bits N m r : ℕ}
    (P : Prover) (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (K : ℕ)
    (hLen : leftModes.length = rightModes.length) :
    let pick := rspIndexedChoice calibration leftModes.length defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    ∀ (left right : Fin m → Ticket) (a b : ∀ i, NativeSourceLowFreshLabel (family i)),
    let requestL := rspIndexedRequest calibration defect leftModes (originalGraphReticketCoins site left coins)
    let requestR := rspIndexedRequest calibration defect rightModes (originalGraphReticketCoins site right coins)
    let leftLog := (path.withFreshLabels requestL a).log K
    let rightLog := (path.withFreshLabels requestR b).log K
    rspAttemptChecks calibration defect K rightLog = rspAttemptChecks calibration defect K leftLog ∧
      rspVerifierTagMessage r rightLog = rspVerifierTagMessage r leftLog := by
  intro pick windows family path hSlots hFit site left right a b requestL requestR leftLog rightLog
  let base := path.withFreshLabels requestL a
  let cL := originalGraphReticketCoins site left coins
  let cR := originalGraphReticketCoins site right coins
  have hPickL : sourceRequestPrepares base.request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect leftModes cL
  have hPickR : sourceRequestPrepares requestR = pick := by
    refine (nativeSourceIndexedRequest_prepares calibration defect rightModes cR).trans ?_
    funext j
    unfold pick rspIndexedChoice
    exact congrArg (fun k => rspChoosePreparation calibration k defect (coins j).keep) hLen.symm
  have hWindow := rspSourceKeepWindows_spec pick K N
  have hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares base.request) K N := by
    rw [hPickL]
    exact hWindow.1
  have hTest (i : ℕ) (hi : sourceRequestPrepares base.request i = false) : base.request i = requestR i := by
    have hi' : pick i = false := (congrFun hPickL i).symm.trans hi
    change rspIndexedRequest calibration defect leftModes cL i = rspIndexedRequest calibration defect rightModes cR i
    apply rspIndexedRequest_eq_of_clockAxis calibration defect leftModes rightModes cL cR i hLen (fun _ => rfl) rfl rfl
    intro h
    have hp : pick i = true := h
    exact Bool.false_ne_true (hi'.symm.trans hp) |>.elim
  have h := base.withFreshLabels_score_bellQuestion_of_requests calibration defect K N r hWindow.2 hKeep
    requestR b (hPickL.trans hPickR.symm) hTest
  have hReplay : base.withFreshLabels requestR b = path.withFreshLabels requestR b := by
    unfold base withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  have hRead := congrArg (fun p : NativeSourceLowFixedPath P S κ L windows family => p.log K) hReplay
  change rspAttemptChecks calibration defect K ((base.withFreshLabels requestR b).log K) =
    rspAttemptChecks calibration defect K leftLog ∧ rspVerifierTagMessage r ((base.withFreshLabels requestR b).log K) =
      rspVerifierTagMessage r leftLog at h
  simpa only [hRead,rightLog] using h

/-- The same original checked private tag table and Bell verdict are
used across ranked rosters of one raw cell, including its unused
pristine first replies. -/
theorem reticketGraphRoster_checkedBell {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : leftModes.length = rightModes.length) :
    let pick := rspIndexedChoice calibration leftModes.length defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r),
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    ∀ (left right : Fin m → Ticket) (a b : Fin windows.before.length → Bool)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let requestL := rspIndexedRequest calibration defect leftModes (originalGraphReticketCoins site left coins)
    let requestR := rspIndexedRequest calibration defect rightModes (originalGraphReticketCoins site right coins)
    let L := path.withFreshLabels requestL (path.computationReplies a)
    let R := path.withFreshLabels requestR (path.computationReplies b)
    let logL := (L.log (r*r)).withCheckedTags r marks tags
    let logR := (R.log (r*r)).withCheckedTags r marks tags
    rspAttemptChecks calibration defect (r*r) logR = rspAttemptChecks calibration defect (r*r) logL ∧
      rspVerifierTagMessage r logR = rspVerifierTagMessage r logL ∧
      rspTagPrivateLabel r logR = rspTagPrivateLabel r logL ∧
      ∀ raw, rspTagReplyAccepted r logR raw = rspTagReplyAccepted r logL raw := by
  intro pick windows family path hSlots hFull hFit site left right a b marks tags requestL requestR L R logL logR
  have hChoiceL : sourceRequestPrepares L.request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect leftModes (originalGraphReticketCoins site left coins)
  have hChoiceR : sourceRequestPrepares requestR = pick := by
    refine (nativeSourceIndexedRequest_prepares calibration defect rightModes (originalGraphReticketCoins site right coins)).trans ?_
    funext j
    unfold pick rspIndexedChoice
    exact congrArg (fun k => rspChoosePreparation calibration k defect (coins j).keep) hLen.symm
  have hSchedule := rspSourceKeepWindows_spec pick (r*r) N
  have hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares L.request) (r*r) N := by
    rw [hChoiceL]
    exact hSchedule.1
  have hReplay : L.withFreshLabels requestR (path.computationReplies b) = R := by
    unfold L R withFreshLabels
    dsimp only
    rw [Equiv.apply_symm_apply]
  have hAnswers (i : Fin windows.before.length) (j : Fin 8) :
      nativeSourceLowActiveKeptLabel (family i) (R.raw i).2 j.succ =
        nativeSourceLowActiveKeptLabel (family i) (L.raw i).2 j.succ := by
    have hL := path.withComputationReplies_label requestL a i
    have hR := path.withComputationReplies_label requestR b i
    dsimp only at hL hR
    unfold R L
    rw [hL,hR]
    split <;> rfl
  have hAxes (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (requestR (windows.before.get i).2) j.succ =
        sourceRequestAxes (L.request (windows.before.get i).2) j.succ :=
    (originalGraphReticket_tagAxis_roster calibration defect leftModes rightModes site left right coins hLen _ j).symm
  have hLabels := L.withFreshLabels_tagLabels_of_requests hFull hSchedule.2 hKeep requestR (path.computationReplies b)
    (hChoiceL.trans hChoiceR.symm) hAxes marks tags
  dsimp only at hLabels
  rw [hReplay] at hLabels
  have hPrivate : rspTagPrivateLabel r logR = rspTagPrivateLabel r logL := hLabels hAnswers
  have hShared := reticketGraphRoster_score_bellQuestion (N := N) (r := r) P calibration defect leftModes rightModes coins
    (r*r) hLen path hSlots left right (path.computationReplies a) (path.computationReplies b)
  refine ⟨?_,?_,hPrivate,?_⟩
  · simpa only [logR,logL,RSPAttemptLog.withCheckedTags_score] using hShared.1
  · simpa only [logR,logL,RSPAttemptLog.withCheckedTags_question] using hShared.2
  · intro raw
    unfold rspTagReplyAccepted
    rw [hPrivate]

end NativeSourceLowFixedPath

end QSampVerif.HNTest.NativeLabel
