import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceBell
import Theorems.Lem_QSampVerif_NativeSourceLowGraphSpectatorCompletion

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private def originalModeRequestPath {P : Prover} {S : QFHEScheme} {κ depth : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ depth windows family) (request : ℕ → RSPAttemptRequest) :
    NativeSourceLowFixedPath P S κ depth windows family :=
  {p with request := request}

private def completedSpectator {P : Prover} {S : QFHEScheme} {κ depth r m : ℕ} [NeZero r] {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ depth windows family) (hFull : windows.before.length = r*r)
    (fit : m ≤ r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (s : RSPTagVertex r → Bool) (word : Qubits (r*r-m)) (ψ₀ : QState P.n) :=
  let X := {p.orientationHistory hFull hKeep input hInput false with copied := copied}
  nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (X.graphLabels marks tags) word) ψ₀

/-- The exact source spectator comparison on a shared original raw schedule. -/
def OriginalRankedModeRequestSpectator {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (pick : ℕ → Bool) : Prop :=
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hFull : windows.before.length = r*r)
      (_hRequest : p.request = rspIndexedRequest calibration defect left coins)
      (fit : m ≤ r*r),
    let q := originalModeRequestPath p (rspIndexedRequest calibration defect right coins)
    ∀ (hKeepP : r*r ≤ (p.log (r*r)).retained.length) (hKeepQ : r*r ≤ (q.log (r*r)).retained.length)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (copied : Fin (r*r) → Bool) (s : RSPTagVertex r → Bool) (word : Qubits (r*r-m)) (ψ₀ : QState P.n),
    completedSpectator p hFull fit hKeepP marks tags input hInput copied s word ψ₀ =
    completedSpectator q hFull fit hKeepQ marks tags input hInput copied s word ψ₀

/-- The two canonical rosters carry exactly the same original unused
source and tag spectator when the mode books agree beyond the graph
prefix. The first replies of the unused sites keep their original
common completion. -/
theorem originalRankedModeRequest_spectator {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (hSquare : left.length = r*r) :
    OriginalRankedModeRequestSpectator (N := N) (r := r) (m := m) P calibration defect left right coins
      (rspIndexedChoice calibration left.length defect coins) := by
  unfold OriginalRankedModeRequestSpectator
  intro windows family p hFull hRequest fit q hKeepP hKeepQ marks tags input hInput copied s word ψ₀
  let pick := rspIndexedChoice calibration left.length defect coins
  let L := {p.orientationHistory hFull hKeepP input hInput false with copied := copied}
  let R := {q.orientationHistory hFull hKeepQ input hInput false with copied := copied}
  have hPick (table : List RSPComputationMode) (hb : table.length = left.length) :
      sourceRequestPrepares (rspIndexedRequest calibration defect table coins) = pick :=
    (nativeSourceIndexedRequest_prepares calibration defect table coins).trans
      (congrArg (fun k => rspIndexedChoice calibration k defect coins) hb)
  have hSch := rspSourceKeepWindows_spec pick (r*r) N
  have hP : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    rw [hRequest,hPick left rfl]
    exact hSch.1
  have hQ : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares q.request) (r*r) N := by
    change windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (rspIndexedRequest calibration defect right coins)) (r*r) N
    rw [hPick right hLen.symm]
    exact hSch.1
  have hBell := originalRankedModeRequest_checkedBell (N := N) P calibration defect left right coins hLen p hFull hRequest marks tags
  change nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (L.graphLabels marks tags) word) ψ₀ =
    nativeSourceGraphSpectatorKet fit marks s (nativeSourceGraphSpectatorLabelCompletion fit (R.graphLabels marks tags) word) ψ₀
  apply nativeSourceGraphSpectatorKet_congr
  · intro j
    let z := nativeSourceGraphPrefixAddresses fit (.inr j)
    let i := Fin.cast hFull.symm (rspTagVertexOrder r z)
    have hUnused : m ≤ i.val := by
      change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm
        (finCongr (Nat.add_sub_of_le fit) (finSumFinEquiv (.inr j))))).val
      rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      change m ≤ m+j.val
      omega
    let clk := (windows.before.get i).2
    have hCount : (rspKeptIndices pick (r*r) clk).length = i.val := by
      have hLength := (congrArg List.length hSch.1).symm.trans (List.length_map Prod.snd)
      let a := Fin.cast hLength.symm i
      have hAt : (rspKeptIndices pick (r*r) N).get a = clk := by
        have hMap : i.val < (windows.before.map Prod.snd).length := by simpa only [List.length_map] using i.isLt
        have h := congrArg (fun xs : List ℕ => xs[i.val]?) hSch.1
        change (windows.before.map Prod.snd)[i.val]? = (rspKeptIndices pick (r*r) N)[a.val]? at h
        rw [List.getElem?_eq_getElem hMap,List.getElem?_eq_getElem a.isLt] at h
        have he := Option.some.inj h
        rw [List.getElem_map] at he
        exact he.symm
      have h := (rspKeptIndices_rank pick (r*r) N a.val a.isLt).2.2
      change (rspKeptIndices pick (r*r) ((rspKeptIndices pick (r*r) N).get a)).length = i.val at h
      rwa [hAt] at h
    have hSameReq : p.request clk = q.request clk := by
      rw [hRequest]
      change rspIndexedRequest calibration defect left coins clk = rspIndexedRequest calibration defect right coins clk
      apply rspIndexedRequest_eq_of_clockAxis calibration defect left right coins coins clk hLen (fun _ => rfl) rfl rfl
      intro _
      let slot := (rspKeptIndices pick left.length clk).length
      change (left.getD slot .computational).axis _ = (right.getD slot .computational).axis _
      have hSlot : slot = i.val := (congrArg (fun k => (rspKeptIndices pick k clk).length) hSquare).trans hCount
      rw [hSlot]
      have hMode := congrArg (fun table : List RSPComputationMode => table.getD (i.val-m) .computational) hTail
      rw [show left.getD i.val .computational = right.getD i.val .computational by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop,Nat.add_sub_of_le hUnused] using hMode]
    change nativeSourceGraphSpectatorLabelCompletion fit (L.graphLabels marks tags) word z 0 =
      nativeSourceGraphSpectatorLabelCompletion fit (R.graphLabels marks tags) word z 0
    rw [nativeSourceGraphSpectatorLabelCompletion_unused,nativeSourceGraphSpectatorLabelCompletion_unused]
    have hFirstP := p.graphLabels_first hFull hSch.2 hP hKeepP input hInput false copied marks tags z
    have hFirstQ := q.graphLabels_first hFull hSch.2 hQ hKeepQ input hInput false copied marks tags z
    change ((L.graphLabels marks tags z 0).1,word j) = ((R.graphLabels marks tags z 0).1,word j)
    rw [hFirstP,hFirstQ,hSameReq]
  · intro z j
    by_cases h : z ∈ marks
    · simp only [nativeSourceGraphSpectatorLabelCompletion,Fin.cons_succ,NativeSourceOrientationHistory.graphLabels,
        NativeSourceOrientationHistory.labels,if_pos h]
    · simp only [nativeSourceGraphSpectatorLabelCompletion,Fin.cons_succ,NativeSourceOrientationHistory.graphLabels,
        NativeSourceOrientationHistory.labels,if_neg h]
      exact congrFun hBell.2.2.1 (z,j) |>.symm

/-- Use the actual shared original source schedule for the spectator. -/
theorem originalRankedModeRequest_spectator_onSchedule {S : QFHEScheme} {κ L bits N r m : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) (hSquare : left.length = r*r) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice calibration left.length defect coins = pick) :
    OriginalRankedModeRequestSpectator (N := N) (r := r) (m := m) P calibration defect left right coins pick := by
  subst pick
  exact originalRankedModeRequest_spectator (N := N) (r := r) (m := m) P calibration defect left right coins hLen hTail hSquare

end

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
