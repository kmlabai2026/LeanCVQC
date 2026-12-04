import Theorems.Lem_QSampVerif_NativeSourceLowFixedPath
import Theorems.Lem_QSampVerif_NativeSourceLowRawLabelSplit
import Theorems.Lem_QSampVerif_NativeSourceOpenedScore
import Theorems.Lem_QSampVerif_NativeSourcePristineTagAssignment
import Theorems.Lem_QSampVerif_NativeSourceLowPristineOperators
import Theorems.Lem_QSampVerif_NativeSourceLowPristineOperators

set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

private theorem filledPristineLabel (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (reference : Question 9) (window : List ℕ)
    (family : Option SourceDefectFamily) (fixed : NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family)
    (u : NativeSourceLowFreshLabel family) (hNone : family = none) :
    nativeSourceLowActiveKeptLabel family
      ((nativeSourceLowActiveWindowRaw_labelSplit P S κ L k first next reference window family).symm (fixed,u)).2 =
        cast (congrArg NativeSourceLowFreshLabel hNone) u := by
  subst family
  rfl

/-- Reload the original fresh preparation labels while keeping all
raw ciphertexts, reported responses, and marked records fixed. -/
def withFreshLabels (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) : NativeSourceLowFixedPath P S κ L windows family :=
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  {p with request := request, raw := e.symm ((e p.raw).1,fresh)}

theorem raw_eq_fill_background (p : NativeSourceLowFixedPath P S κ L windows family) (i : Fin windows.before.length) :
    let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
    let g := nativeSourceLowActiveWindowRaw_labelSplit P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      p.reference (windows.before.get i).1 (family i)
    g.symm ((e p.raw).1 i,(e p.raw).2 i) = p.raw i := by
  intro e g
  have h := nativeSourceLowWindowLabelsSplit_fill P S κ L windows p.reference family (e p.raw).1 (e p.raw).2 i
  exact h.symm.trans (congrFun (e.symm_apply_apply p.raw) i)

theorem withFreshLabels_raw_eq_fill_background (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) :
    let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
    let g := nativeSourceLowActiveWindowRaw_labelSplit P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      p.reference (windows.before.get i).1 (family i)
    g.symm ((e p.raw).1 i,fresh i) = (p.withFreshLabels request fresh).raw i :=
  (nativeSourceLowWindowLabelsSplit_fill ..).symm

theorem withFreshLabels_raw_before (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) :
    ((p.withFreshLabels request fresh).raw i).1 = (p.raw i).1 := by
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  let split := nativeSourceLowActiveWindowRaw_labelSplit P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    p.reference (windows.before.get i).1 (family i)
  let fixed := (e p.raw).1
  let old := (e p.raw).2
  have hApply (label : ∀ i, NativeSourceLowFreshLabel (family i)) :
      (e.symm (fixed,label) i).1 = (fixed i).1 := by
    rw [nativeSourceLowWindowLabelsSplit_fill]
    exact nativeSourceLowActiveWindowRaw_fill_opening P S κ L i.val _ _ p.reference (windows.before.get i).1
      (family i) (fixed i) (label i)
  change (e.symm (fixed,fresh) i).1 = (p.raw i).1
  rw [hApply,← hApply old]
  have hOld : (fixed,old) = e p.raw := Prod.eta _
  rw [hOld,e.symm_apply_apply]

theorem withFreshLabels_raw_marked (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) (hMark : (family i).isSome = true) :
    (p.withFreshLabels request fresh).raw i = p.raw i := by
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  let fixed := (e p.raw).1
  let old := (e p.raw).2
  have hOld : e.symm (fixed,old) = p.raw :=
    (congrArg e.symm (Prod.eta (e p.raw))).trans (e.symm_apply_apply p.raw)
  change e.symm (fixed,fresh) i = p.raw i
  rw [← hOld,nativeSourceLowWindowLabelsSplit_fill,nativeSourceLowWindowLabelsSplit_fill]
  exact nativeSourceLowActiveWindowRaw_fill_marked P S κ L i.val _ _ p.reference (windows.before.get i).1
    (family i) (fixed i) (fresh i) (old i) hMark

theorem withFreshLabels_raw_label (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) (hNone : family i = none) :
    nativeSourceLowActiveKeptLabel (family i) ((p.withFreshLabels request fresh).raw i).2 =
      cast (congrArg NativeSourceLowFreshLabel hNone) (fresh i) := by
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  change nativeSourceLowActiveKeptLabel (family i) (e.symm ((e p.raw).1,fresh) i).2 = _
  rw [nativeSourceLowWindowLabelsSplit_fill]
  exact filledPristineLabel P S κ L i.val _ _ p.reference (windows.before.get i).1 (family i)
    ((e p.raw).1 i) (fresh i) hNone

theorem withFreshLabels_trailing (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (hRequest : ∀ j ∈ windows.after, p.request j = request j) :
    p.trailing.2 = (p.withFreshLabels request fresh).trailing.2 :=
  nativeSourceOriginalRawWindowPath_matrix_of_tagResampling P S κ L windows.before.length p.decode p.request request windows.after
    (p.history windows.before.length) ((p.withFreshLabels request fresh).history windows.before.length) p.tail hRequest

theorem withFreshLabels_retained_ideal (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) (right : Bool)
    (hRequests : ∀ j ∈ (windows.before.get i).1, p.request j = request j) (hNone : family i = none) :
    let q := p.withFreshLabels request fresh
    let labels (j : Fin 9) := (sourceRequestAxes (request (windows.before.get i).2) j,
      (cast (congrArg NativeSourceLowFreshLabel hNone) (fresh i) : Qubits 9) j)
    (q.retained i right).ideal = (p.retained i right).ideal.withLabels labels := by
  intro q labels
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  let first := nativeOriginalRetainedStep P windows false i.val
  let next := nativeOriginalRetainedStep P windows true i.val
  let g := nativeSourceLowActiveWindowRaw_labelSplit P S κ L i.val first next p.reference (windows.before.get i).1 (family i)
  have hp : g (p.raw i) = ((e p.raw).1 i,(e p.raw).2 i) :=
    (congrArg g (p.raw_eq_fill_background i).symm).trans (g.apply_symm_apply _)
  have hq : g (q.raw i) = ((e p.raw).1 i,fresh i) :=
    (congrArg g (p.withFreshLabels_raw_eq_fill_background request fresh i).symm).trans (g.apply_symm_apply _)
  have hBg : (g (p.raw i)).1 = (g (q.raw i)).1 :=
    (congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm
  let axes (ask : ℕ → RSPAttemptRequest) (k : ℕ) := nativeSourceWindowKeptAxes windows ask k []
  have h := nativeSourceLowWindowBranch_sameActivePristine P S κ L i.val first next p.decode p.request request p.anchor p.reference
    (axes p.request) (axes request) right (windows.before.get i).1 (p.history i.val) (q.history i.val) (family i)
    (p.raw i) (q.raw i) hRequests hNone hBg
  have hAxis : axes request i.val = sourceRequestAxes (request (windows.before.get i).2) := by
    unfold axes nativeSourceWindowKeptAxes nativeSourceWindowKeptClock
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  change (q.retained i right).ideal = (p.retained i right).ideal.withLabels (fun j => (axes request i.val j,
    (cast (congrArg NativeSourceLowFreshLabel hNone) (g (q.raw i)).2 : Qubits 9) j)) at h
  rw [hAxis,hq] at h
  exact h

theorem withFreshLabels_retained_marked (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) (i : Fin windows.before.length) (right : Bool)
    (hRequests : ∀ j ∈ (windows.before.get i).1, p.request j = request j)
    (hRequest : p.request (windows.before.get i).2 = request (windows.before.get i).2) (hMark : (family i).isSome = true) :
    ((p.withFreshLabels request fresh).retained i right).marked = (p.retained i right).marked := by
  let q := p.withFreshLabels request fresh
  let first := nativeOriginalRetainedStep P windows false i.val
  let next := nativeOriginalRetainedStep P windows true i.val
  let axes (ask : ℕ → RSPAttemptRequest) (k : ℕ) := nativeSourceWindowKeptAxes windows ask k []
  have hAxis : axes p.request i.val = axes request i.val := by
    unfold axes nativeSourceWindowKeptAxes nativeSourceWindowKeptClock
    rw [List.getElem?_eq_getElem i.isLt]
    exact congrArg sourceRequestAxes hRequest
  have hRaw : q.raw i = p.raw i := p.withFreshLabels_raw_marked request fresh i hMark
  exact nativeSourceLowWindowBranch_sameActiveMarked P S κ L i.val first next p.decode p.request request p.anchor p.reference
    (axes p.request) (axes request) right (windows.before.get i).1 (p.history i.val) (q.history i.val) (family i)
    (p.raw i) (q.raw i) hRequests hAxis hMark hRaw

theorem withFreshLabels_openings (p : NativeSourceLowFixedPath P S κ L windows family) (request : ℕ → RSPAttemptRequest)
    (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :
    (p.withFreshLabels request fresh).openings = p.openings := by
  unfold openings
  apply congrArg (· ++ _)
  apply List.flatMap_congr
  intro i _
  rw [p.withFreshLabels_raw_before request fresh i]

private theorem rspKeptIndices_mem_prepares (pick : ℕ → Bool) (K N : ℕ) (i : ℕ)
    (hi : i ∈ rspKeptIndices pick K N) : pick i = true :=
  (List.mem_filter.mp (List.mem_of_mem_take hi)).2

/-- A complete original raw source response, replayed with only the
checked pristine labels changed, produces exactly the corresponding
relabeling of the original grouped verifier log. Both histories use
the same original test openings through the trailing physical window. -/
theorem withFreshLabels_log_checkedTags (p : NativeSourceLowFixedPath P S κ L windows family)
    {r attempts : ℕ} [NeZero r] (hLen : windows.before.length = r*r)
    (hClock : windows.flatten = List.range attempts)
    (hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) attempts)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hPrepares : sourceRequestPrepares request = sourceRequestPrepares p.request)
    (hTest : ∀ i, sourceRequestPrepares request i = false → request i = p.request i)
    {I : Fin (r*r) → Type*} (X : NativeSourceOrientationHistory S κ L P.n r I) (hLog : X.log = p.log (r*r))
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMark : ∀ i, (family i).isSome = true ↔ (rspTagVertexOrder r).symm (Fin.cast hLen i) ∈ marks)
    (hMarkAxes : ∀ i : Fin windows.before.length, (family i).isSome = true →
      sourceRequestAxes (request (windows.before.get i).2) = sourceRequestAxes (p.request (windows.before.get i).2))
    (hPristine : ∀ v ∉ marks, let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
      ∀ j, (sourceRequestAxes (request (windows.before.get i).2) j,
        nativeSourceLowActiveKeptLabel (family i) ((p.withFreshLabels request fresh).raw i).2 j) = X.labels marks a v j) :
    (p.withFreshLabels request fresh).log (r*r) = X.log.withCheckedTags r marks a := by
  let q := p.withFreshLabels request fresh
  have hReq : sourceRequestPrepares q.request = sourceRequestPrepares p.request := hPrepares
  have hKeep' : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares q.request) (r*r) attempts := by
    rw [hReq]
    exact hKeep
  have hP : ∀ i : Fin windows.before.length, sourceRequestPrepares p.request (windows.before.get i).2 = true := by
    intro i
    apply rspKeptIndices_mem_prepares (sourceRequestPrepares p.request) (r*r) attempts
    rw [← hKeep]
    exact List.mem_map.mpr ⟨windows.before.get i,List.get_mem _ _,rfl⟩
  have hQ (i : Fin windows.before.length) : sourceRequestPrepares q.request (windows.before.get i).2 = true := by
    rw [hReq]
    exact hP i
  obtain ⟨pRows,hPC,hPR,hPV,hPO⟩ := p.openedRows hP
  obtain ⟨qRows,hQC,hQR,hQV,hQO⟩ := q.openedRows hQ
  have hOpen : qRows.map NativeSourceOpenedRow.opening = pRows.map NativeSourceOpenedRow.opening :=
    hQO.trans ((p.withFreshLabels_openings request fresh).trans hPO.symm)
  have hC := nativeSourceOpenedRows_sameCounts (r*r) attempts p.decode q.request p.request qRows pRows
    (hQC.trans hClock) (hPC.trans hClock) hOpen hQV hPV hReq hTest
  dsimp only at hC
  rw [hQR,hPR] at hC
  have hPFull : (p.log (r*r)).retained.length = r*r := (p.retained_length (r*r) attempts hClock hKeep).trans hLen
  have hQFull : (q.log (r*r)).retained.length = r*r := (q.retained_length (r*r) attempts hClock hKeep').trans hLen
  have hXFull : X.log.retained.length = r*r := (congrArg (fun log : RSPAttemptLog => log.retained.length) hLog).trans hPFull
  have hCounts : ((q.log (r*r)).attempts,(q.log (r*r)).tests,(q.log (r*r)).wins) = (X.log.attempts,X.log.tests,X.log.wins) := by
    rw [hLog]
    exact hC
  apply X.checkedTags_eq_of_keptRows marks a (q.log (r*r)) hXFull hQFull hCounts
  · intro v hv
    let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
    have hM : (family i).isSome = true := (hMark i).mpr
      (by simpa only [i,Fin.cast_cast,Fin.cast_refl,id_eq,Equiv.symm_apply_apply] using hv)
    have hp := p.retainedRow hLen hClock hKeep hPFull.ge v
    have hq := q.retainedRow hLen hClock hKeep' hQFull.ge v
    change keptAtTagVertex r (q.log (r*r)) hQFull.ge v = keptAtTagVertex r X.log hXFull.ge v
    have hX := congrArg (fun log => if h : r*r ≤ log.retained.length then some (keptAtTagVertex r log h v) else none) hLog
    simp only [dif_pos hXFull.ge,dif_pos hPFull.ge,Option.some.injEq] at hX
    rw [hX,hp,hq]
    have hRaw : q.raw i = p.raw i := p.withFreshLabels_raw_marked request fresh i hM
    change RSPRetainedPreparation.mk _ (sourceRequestAxes (request (windows.before.get i).2))
      (nativeSourceLowActiveKeptLabel (family i) (q.raw i).2) = _
    rw [hMarkAxes i hM,hRaw]
    rfl
  · intro v hv
    let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
    have hp := p.retainedRow hLen hClock hKeep hPFull.ge v
    have hq := q.retainedRow hLen hClock hKeep' hQFull.ge v
    have hX := congrArg (fun log => if h : r*r ≤ log.retained.length then some (keptAtTagVertex r log h v) else none) hLog
    simp only [dif_pos hXFull.ge,dif_pos hPFull.ge,Option.some.injEq] at hX
    dsimp only
    rw [hX,hp,hq]
    exact ⟨rfl,hPristine v hv⟩

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
