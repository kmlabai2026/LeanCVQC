import Theorems.Lem_QSampVerif_RSPPreparedSourceAdvice
import Theorems.Lem_QSampVerif_RSPAttemptCoinPacking
import Theorems.Lem_QSampVerif_RSPSyntheticPreparedLog
import Theorems.Lem_QSampVerif_RSPSyntheticViewProgram

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic

private noncomputable def syntheticEquatorialChoice (a : Axis) : Fin 4 :=
  open Classical in
  if h : ∃ θ : Fin 4, RSPComputationMode.equatorial.axis θ = a then h.choose else 0

/-- Each table entry packages a genuine private coin row for the original
attempt decoder. The same equatorial seed works for either compatible
mode because the computational mode always uses Z. -/
noncomputable def RSPPreparedSourceAdvice.attemptCoins {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) :
    RSPAttemptCoins S κ L bits :=
  ⟨seed,fun _ => false,(sampleRSPTagAxes_surjective bits (fun i => axes i.succ)).choose,
    (bitsEquivFin 2).symm (syntheticEquatorialChoice (axes 0)),A.keygen axes labels,A.encrypt axes labels⟩

theorem RSPPreparedSourceAdvice.attemptCoins_axes {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9)
    (mode : RSPComputationMode) (hMode : ∃ θ : Fin 4, mode.axis θ = axes 0) :
    let c := A.attemptCoins seed axes labels
    rspPreparationAxes mode (bitsEquivFin 2 c.equatorial) (sampleRSPTagAxes bits c.tags) = axes := by
  intro c
  have hTags : sampleRSPTagAxes bits c.tags = fun i => axes i.succ :=
    (sampleRSPTagAxes_surjective bits (fun i => axes i.succ)).choose_spec
  have hChoice : bitsEquivFin 2 c.equatorial = syntheticEquatorialChoice (axes 0) :=
    Equiv.apply_symm_apply (bitsEquivFin 2) _
  rw [hTags,hChoice]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [rspPreparationAxes_computation]
    cases mode with
    | computational => obtain ⟨θ,hθ⟩ := hMode; exact hθ
    | equatorial => exact (congrArg (RSPComputationMode.axis .equatorial)
        (dif_pos hMode : syntheticEquatorialChoice (axes 0) = hMode.choose)).trans hMode.choose_spec
  · exact rspPreparationAxes_tag ..

theorem RSPPreparedSourceAdvice.attemptCoins_decode {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) :
    rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.prepare axes) (A.attemptCoins seed axes labels)
      (A.report axes labels) = List.ofFn labels := A.decoded axes labels

/-- The row contains both the original unframed coin block and the capped
first report. Its framing is the input expected by `rspSyntheticView`. -/
noncomputable def RSPPreparedSourceAdvice.attemptRow {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (axes : Fin 9 → Axis) (labels : Qubits 9) : Str × Str :=
  ((A.attemptCoins seed axes labels).rawWord,A.report axes labels)

private def syntheticPadLabel : (Fin 9 → Axis) × Qubits 9 := (fun _ => Z,fun _ => false)

private def syntheticAttemptLabel {N : ℕ} {modes : List RSPComputationMode}
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) (i : Fin N) :
    (Fin 9 → Axis) × Qubits 9 :=
  if h : i.val < modes.length then (axes ⟨i.val,h⟩,labels ⟨i.val,h⟩) else syntheticPadLabel

/-- Prepare one row for every source clock position. Only the first K
rows depend on protected measured labels. -/
noncomputable def RSPPreparedSourceAdvice.attemptRows {S : QFHEScheme} {κ L cap bits N : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) : List (Str × Str) :=
  List.ofFn fun i : Fin N =>
    let p := syntheticAttemptLabel (modes := modes) axes labels i
    A.attemptRow seed p.1 p.2

/-- The advice table selected by the measured labels packs the exact
original N-round source interaction, with the same retained labels. -/
theorem RSPPreparedSourceAdvice.attemptRows_exact {S : QFHEScheme} {κ L cap bits N C₀ d : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9) (later : Str)
    (hK : modes.length ≤ N) (hSeed : rspChoosePreparation C₀ modes.length d seed = true)
    (hModes : ∀ i : Fin modes.length, ∃ θ : Fin 4, modes[i].axis θ = axes i 0) :
    let rows := A.attemptRows (N := N) seed modes axes labels
    let tape := rows.flatMap Prod.fst++later
    let raw := rows.flatMap fun row => [row.2,[]]
    rows.length = N ∧ tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ raw.length = 2*N ∧
    (∀ r ∈ rows, r.2.length ≤ cap) ∧
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape raw
    log.tests = 0 ∧ log.wins = 0 ∧ log.retainedLabels = List.ofFn (fun i => (axes i,labels i)) := by
  intro rows tape raw
  let atLabel := syntheticAttemptLabel (N := N) (modes := modes) axes labels
  let coins (i : Fin N) := A.attemptCoins seed (atLabel i).1 (atLabel i).2
  let reports (i : Fin N) := A.report (atLabel i).1 (atLabel i).2
  have hTape : tape = (List.ofFn coins).flatMap RSPAttemptCoins.rawWord++later := by
    change (List.ofFn (fun i => ((coins i).rawWord,reports i))).flatMap Prod.fst ++ later = _
    let pairs := List.ofFn (fun i => ((coins i).rawWord,reports i))
    have hw : pairs.map Prod.fst = (List.ofFn coins).map RSPAttemptCoins.rawWord := by
      simp only [pairs,List.map_ofFn,Function.comp_def]
    calc
      pairs.flatMap Prod.fst ++ later = (pairs.map Prod.fst).flatMap id ++ later := by
        rw [List.flatMap_map]
        rfl
      _ = _ := by rw [hw,List.flatMap_map]; rfl
  have hRaw : raw = (List.ofFn reports).flatMap (fun report => [report,[]]) := by
    change (List.ofFn (fun i => ((coins i).rawWord,reports i))).flatMap (fun row => [row.2,[]]) = _
    have hw : (List.ofFn (fun i => ((coins i).rawWord,reports i))).map Prod.snd = List.ofFn reports := List.map_ofFn
    rw [← hw,List.flatMap_map]
  have hTapeLen : ((List.ofFn coins).flatMap RSPAttemptCoins.rawWord).length = N*rspAttemptCoinWidth S κ L bits := by
    rw [rspAttemptCoins_rawWords_length,List.length_ofFn]
  refine ⟨List.length_ofFn,by rw [hTape,← hTapeLen,List.drop_left],?_,?_,?_⟩
  · have hf (ws : List Str) : (ws.flatMap (fun w => [w,[]])).length = 2*ws.length := by
      induction ws with
      | nil => simp
      | cons w ws ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
        omega
    rw [hRaw,hf,List.length_ofFn]
  · intro row hRow
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
    exact A.bounded (atLabel i).1 (atLabel i).2
  · have hLoaded (i : Fin N) : rspAttemptCoinsAt S κ L bits i.val tape = coins i := by
      let j : Fin (List.ofFn coins).length := Fin.cast List.length_ofFn.symm i
      rw [hTape]
      exact (rspAttemptCoinsAt_rawWords (List.ofFn coins) later j).trans (List.getElem_ofFn ..)
    rw [hRaw]
    apply rspPreparedPrefix_allKeeps_of_packed κ L bits C₀ d N modes (sourceFirstDecoder sourceCircuit.code) tape
      coins reports axes labels hK (fun _ => hSeed) ?_ ?_ hLoaded
    · intro i
      have hLabel : atLabel (Fin.castLE hK i) = (axes i,labels i) := dif_pos i.isLt
      change rspPreparationAxes modes[i] (bitsEquivFin 2 (A.attemptCoins seed _ _).equatorial)
        (sampleRSPTagAxes bits (A.attemptCoins seed _ _).tags) = axes i
      rw [hLabel]
      exact A.attemptCoins_axes seed (axes i) (labels i) modes[i] (hModes i)
    · intro i
      have hLabel : atLabel (Fin.castLE hK i) = (axes i,labels i) := dif_pos i.isLt
      change rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.prepare (axes i))
        (A.attemptCoins seed _ _) (A.report _ _) = List.ofFn (labels i)
      rw [hLabel]
      exact A.attemptCoins_decode seed (axes i) (labels i)

/-- Clock positions beyond the retained bank use the single fixed
independent fallback row, whose measured reply is never selected. -/
noncomputable def RSPPreparedSourceAdvice.attemptPadding {S : QFHEScheme} {κ L cap bits : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (count : ℕ) : List (Str × Str) :=
  List.replicate count (A.attemptRow seed syntheticPadLabel.1 syntheticPadLabel.2)

/-- The first K synthetic rows are exactly the lookup of the protected
chronological rows. The remaining inputs are fixed for the instance. -/
theorem RSPPreparedSourceAdvice.attemptRows_eq_lookup {S : QFHEScheme} {κ L cap bits N : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (modes : List RSPComputationMode)
    (axes : Fin modes.length → Fin 9 → Axis) (labels : Fin modes.length → Qubits 9)
    (log : RSPAttemptLog) (hK : modes.length ≤ N)
    (hLog : log.retainedLabels = List.ofFn (fun i => (axes i,labels i))) :
    A.attemptRows (N := N) seed modes axes labels =
      (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++A.attemptPadding seed (N-modes.length) := by
  let active := List.ofFn (fun i : Fin modes.length => A.attemptRow seed (axes i) (labels i))
  have hActive : (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label) = active := by
    calc
      _ = log.retainedLabels.map (fun p => A.attemptRow seed p.1 p.2) := by
        simp only [RSPAttemptLog.retainedLabels,List.map_map,Function.comp_def]
      _ = active := by rw [hLog,List.map_ofFn]; rfl
  rw [hActive]
  apply List.ext_getElem
  · simp only [RSPPreparedSourceAdvice.attemptRows,List.length_ofFn,List.length_append,active,
      RSPPreparedSourceAdvice.attemptPadding,List.length_replicate]
    omega
  · intro i hi hRight
    let f (j : Fin N) := let p := syntheticAttemptLabel (modes := modes) axes labels j; A.attemptRow seed p.1 p.2
    have hf : i < (List.ofFn f).length := hi
    have hFin : i < N := by simpa only [List.length_ofFn] using hf
    have he : (A.attemptRows (N := N) seed modes axes labels)[i] = f ⟨i,hFin⟩ := List.getElem_ofFn (f := f) hf
    apply he.trans
    by_cases hFirst : i < modes.length
    · have ha : i < active.length := by simpa only [active,List.length_ofFn] using hFirst
      have hNth : active[i] = A.attemptRow seed (axes ⟨i,hFirst⟩) (labels ⟨i,hFirst⟩) := List.getElem_ofFn (f := fun j : Fin modes.length => A.attemptRow seed (axes j) (labels j)) ha
      rw [List.getElem_append_left ha,hNth]
      have hp : syntheticAttemptLabel (modes := modes) axes labels (⟨i,hFin⟩ : Fin N) = (axes ⟨i,hFirst⟩,labels ⟨i,hFirst⟩) := dif_pos hFirst
      exact congrArg (fun p => A.attemptRow seed p.1 p.2) hp
    · have ha : active.length ≤ i := by simpa only [active,List.length_ofFn] using Nat.le_of_not_gt hFirst
      rw [List.getElem_append_right ha]
      have hBound : i-active.length < (List.replicate (N-modes.length) (A.attemptRow seed syntheticPadLabel.1 syntheticPadLabel.2)).length := by
        simp only [List.length_replicate,active,List.length_ofFn]
        omega
      have hNth := List.getElem_replicate hBound
      have hp : syntheticAttemptLabel (modes := modes) axes labels (⟨i,hFin⟩ : Fin N) = syntheticPadLabel := dif_neg hFirst
      exact (congrArg (fun p => A.attemptRow seed p.1 p.2) hp).trans hNth.symm

end QSampVerif.HNTest
