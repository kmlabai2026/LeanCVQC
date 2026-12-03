import Theorems.Lem_QSampVerif_RSPCounterRuntime
import Theorems.Lem_QSampVerif_NativeTapeProgram

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate HonestSourceEval

/-- The private verifier view is generated directly from the original tape
and the capped raw report wires. Outgoing transcript fields may be empty,
since the counter program recomputes each public request from the tape. -/
def rspCounterTemplate {width size : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) : Template width :=
  let tape : Template width := List.ofFn fun j => Sum.inr (source j)
  let header := tuple
    [literal (unary C₀), literal (unary modes.length), literal (unary d),
      literal (unary κ), literal (unary L), literal (unary bits), tape]
  let history := tuple (rows.flatMap fun row => [[], (row.take clip).map Sum.inr])
  let view := tuple [literal input, tape, history]
  tuple [tuple [header, literal (rspModeWord modes), literal code, view], literal (unary n)]

theorem rspCounterTemplate_instantiate {width size : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
    (V : ClassicalVerifier) (hClip : V.msgBound input = clip) :
    instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) =
      rspVerifierCounterInput C₀ d κ L bits n modes (List.ofFn (x ∘ source)) code
        (V.view input (List.ofFn (x ∘ source)) (rows.map fun row => ([], row.map x))) := by
  have hTape : instantiate x (List.ofFn fun j => Sum.inr (source j)) = List.ofFn (x ∘ source) := by
    rw [instantiate, List.map_ofFn]
    rfl
  have hRow (row : List (Fin width)) :
      instantiate x ((row.take clip).map Sum.inr) = (row.map x).take clip := by
    rw [instantiate, List.map_map, List.map_take]
    rfl
  have hFlat : (rows.flatMap fun row => [[], (row.take clip).map Sum.inr]).map (instantiate x) =
      (rows.map fun row => (([] : Str), row.map x)).flatMap fun p => [p.1.take clip, p.2.take clip] := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.flatMap_cons, List.map_cons, List.cons_append,
        List.nil_append, List.take_nil, hRow, ih, show instantiate x ([] : Template width) = [] from rfl]
  simp only [rspCounterTemplate, rspVerifierCounterInput, rspReplayHeader, ClassicalVerifier.view,
    instantiate_tuple, List.map_cons, List.map_nil, instantiate_literal, hTape, hClip, hFlat]

/-- The exact counter machine runs on physical prepared report bits, using
only bounded tape and report words. The counters match the original indexed
private verifier replay. -/
theorem rspCounterTemplate_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width size : ℕ} (source : Fin size ↪ Fin width) (rows : List (List (Fin width)))
        (clip C₀ d κ L bits n : ℕ) (modes : List RSPComputationMode) (code input : Str) (x : Qubits width)
        (V : ClassicalVerifier) (_hClip : V.msgBound input = clip),
        2 * n = rows.length → 1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) (List.ofFn (x ∘ source))
          (rows.map fun row => (row.map x).take clip)
        f (instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input)) =
          tup [unary log.retained.length, unary log.tests, unary log.wins] := by
  obtain ⟨f, hf, hCounts⟩ := rspVerifierCounters_polytime hS
  refine ⟨f, hf, ?_⟩
  intro width size source rows clip C₀ d κ L bits n modes code input x V hClip hRows hC hd hK
  let tape := List.ofFn (x ∘ source)
  let tr : List (Str × Str) := rows.map fun row => ([], row.map x)
  let raw : List Str := rows.map fun row => (row.map x).take clip
  have hRaw : tr.map (fun p => p.2.take (V.msgBound input)) = raw := by
    simp [tr, raw, hClip, List.map_map, Function.comp_def]
  have hN : raw.length / 2 = n := by
    simp only [raw, List.length_map, ← hRows]
    omega
  have hTr : n ≤ tr.length / 2 := by simp [tr, ← hRows]
  have he := hCounts V input tr C₀ d κ L bits n modes tape code hTr hC hd hK
  dsimp only at he ⊢
  rw [hRaw] at he
  rw [rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input x V hClip]
  rw [rspVerifierPrefixLog_eq_indexed, hN]
  exact he


/-- The source counter program is insensitive to arbitrary changes of the
retained quantum payload when its template reads disjoint history wires. -/
theorem rspCounterTemplate_payload_free {width size payloadWidth : ℕ} (source : Fin size ↪ Fin width)
    (rows : List (List (Fin width))) (clip C₀ d κ L bits n : ℕ)
    (modes : List RSPComputationMode) (code input : Str) (V : ClassicalVerifier) (hClip : V.msgBound input = clip)
    (payload : Fin payloadWidth ↪ Fin width)
    (hTape : ∀ i j, source i ≠ payload j)
    (hReports : ∀ row ∈ rows, ∀ wire ∈ row, ∀ j, wire ≠ payload j)
    (x : Qubits width) (v : Qubits payloadWidth) :
    instantiate (Steane.replaceBits payload x v) (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) =
      instantiate x (rspCounterTemplate source rows clip C₀ d κ L bits n modes code input) := by
  let y := Steane.replaceBits payload x v
  have hRawTape : y ∘ source = x ∘ source := by
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => hTape i j h.symm)
  have hRows : (rows.map fun row => (([] : Str), row.map y)) =
      (rows.map fun row => (([] : Str), row.map x)) := by
    apply List.map_congr_left
    intro row hRow
    congr 1
    apply List.map_congr_left
    intro wire hWire
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, h⟩ => hReports row hRow wire hWire j h.symm)
  change instantiate y _ = _
  rw [rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input y V hClip,
    rspCounterTemplate_instantiate source rows clip C₀ d κ L bits n modes code input x V hClip, hRawTape, hRows]

end QSampVerif.HNTest
