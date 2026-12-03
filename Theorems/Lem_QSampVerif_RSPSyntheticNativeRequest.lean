import Theorems.Lem_QSampVerif_RSPProtectedSyntheticCallbacks
import Theorems.Lem_QSampVerif_NativeReportOnlySchedule

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeTapeTemplate NativeFixedTranscript
attribute [local irreducible] rspProtectedAdviceRows

private noncomputable def protectedAxisTemplate {tape : ℕ} (axis : Axis) (wire : Fin tape) : Template tape :=
  literal ((rspProtectedAxisWord axis false).take 3) ++ [Sum.inr wire]

private theorem instantiate_protectedAxisTemplate {tape : ℕ} (axis : Axis) (wire : Fin tape) (a : Qubits tape) :
    instantiate a (protectedAxisTemplate axis wire) = rspProtectedAxisWord axis (a wire) := by
  let axisBits := List.ofFn ((bitsEquivFin 3).symm ⟨axis.val,by have h := axis.isLt; omega⟩)
  have hLen : axisBits.length = 3 := List.length_ofFn
  have hTake : (rspProtectedAxisWord axis false).take 3 = axisBits := by
    change (axisBits++[false]).take 3 = axisBits
    rw [← hLen,List.take_append_length]
  have hInst : instantiate a (literal axisBits ++ [Sum.inr wire]) = axisBits++[a wire] := by
    change instantiate a (literal axisBits) ++ [a wire] = _
    rw [instantiate_literal]
  unfold protectedAxisTemplate
  rw [hTake,hInst]
  rfl

/-- Each bank contributes its fixed axes and the actual nine measured
label wires. The attempt address is never copied into the synthetic view. -/
noncomputable def measuredProtectedLabelsTemplate {K tape : ℕ} (axes : Fin K → Fin 9 → Axis)
    (label : Fin K → Fin 9 → Fin tape) : Template tape :=
  tuple (List.ofFn fun i => tuple (List.ofFn fun j => protectedAxisTemplate (axes i j) (label i j)))

theorem instantiate_measuredProtectedLabelsTemplate {K tape : ℕ} (axes : Fin K → Fin 9 → Axis)
    (label : Fin K → Fin 9 → Fin tape) (attempt : Fin K → ℕ) (a : Qubits tape) :
    instantiate a (measuredProtectedLabelsTemplate axes label) =
      tup ((List.ofFn fun i => (⟨attempt i,axes i,fun j => a (label i j)⟩ : RSPRetainedPreparation)).map rspProtectedPreparationWord) := by
  unfold measuredProtectedLabelsTemplate
  simp only [instantiate_tuple,List.map_ofFn,Function.comp_def,instantiate_protectedAxisTemplate,rspProtectedPreparationWord]

/-- Build the request directly from its already framed private records.
This is the format read by the callback, even for malformed reports. -/
noncomputable def rspProtectedSyntheticRequestWord (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Str)
    (padding : List (Str × Str)) (bell tail : Str) : Str :=
  let frame (row : Str × Str) := tup [row.1,row.2]
  let header := selfDelim (tup (rspProtectedAdviceRows (fun a b => frame (payload a b))))
  tup [x,later,header++measured,tup (padding.map frame),bell,tail]

/-- Assemble the circuit's bounded-stack input from fixed instance
advice, actual measured label wires, the Bell reply and copied tail.
The advice and later private coins may be fixed before the CPA challenge. -/
noncomputable def rspProtectedSyntheticRequestTemplate {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) : Template tape :=
  let frame (row : Str × Str) := tup [row.1,row.2]
  let header := selfDelim (tup (rspProtectedAdviceRows (fun a b => frame (payload a b))))
  tuple [literal x,literal later,literal header++measured,literal (tup (padding.map frame)),bell,tail]

theorem instantiate_rspProtectedSyntheticRequestTemplate_word {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) (a : Qubits tape) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell tail) =
      rspProtectedSyntheticRequestWord x later payload (instantiate a measured) padding (instantiate a bell) (instantiate a tail) := by
  have hAppend (l r : Template tape) : instantiate a (l++r) = instantiate a l++instantiate a r := List.map_append
  simp only [rspProtectedSyntheticRequestTemplate,rspProtectedSyntheticRequestWord,instantiate_tuple,List.map_cons,List.map_nil,
    hAppend,instantiate_literal]

theorem instantiate_rspProtectedSyntheticRequestTemplate {tape : ℕ} (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (measured : Template tape)
    (padding : List (Str × Str)) (bell tail : Template tape) (a : Qubits tape)
    (rows : List RSPRetainedPreparation) (hMeasured : instantiate a measured = tup (rows.map rspProtectedPreparationWord)) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell tail) =
      rspProtectedSyntheticRequest x later payload rows padding (instantiate a bell) (instantiate a tail) := by
  rw [instantiate_rspProtectedSyntheticRequestTemplate_word,hMeasured]
  rfl

/-- The adaptive scheduler carries one private initial record. It
contains only protected labels and the Bell reply, with no challenge
secret or original encrypted source replies. -/
def protectedInitialRecord {tape : ℕ} (measured bell : Template tape) (a : Qubits tape) : Transcript :=
  [(instantiate a measured,instantiate a bell)]

/-- The synthetic continuation state is reconstructed from the private
initial record and the newly copied raw reports. -/
noncomputable def rspProtectedSyntheticReplayRequest (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (cap : ℕ) (records : Transcript) : Str :=
  let initial := records.getD 0 ([],[])
  let tail := replayTail true (records.drop 1)
  rspProtectedSyntheticRequestWord x later payload initial.1 padding initial.2
    (tup (tail.flatMap fun row => [row.1.take cap,row.2.take cap]))

/-- For each chronological round, the actual native input template is
exactly the synthetic request read from protected copied reports. -/
theorem instantiate_rspProtectedSyntheticReplayRequest {P : Prover} {tape : ℕ}
    (D : AdaptiveRawTape P tape) (next : Transcript → Str) (i cap : ℕ) (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (measured bell : Template tape) (a : Qubits tape) :
    instantiate a (rspProtectedSyntheticRequestTemplate x later payload measured padding bell (D.clippedReplyTailTemplate i cap)) =
      rspProtectedSyntheticReplayRequest x later payload padding cap (D.replay next (protectedInitialRecord measured bell) i a) := by
  let initial := protectedInitialRecord measured bell
  have hInitial (j : ℕ) : ((D.replay next initial j a).getD 0 ([],[])) = (instantiate a measured,instantiate a bell) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hp : 0 < (D.replay next initial j a).length := by
        rw [D.replay_length]
        change 0 < 1+j
        omega
      simp only [AdaptiveRawTape.replay,List.getD_eq_getElem?_getD,List.getElem?_append_left hp] at ⊢
      exact ih
  rw [instantiate_rspProtectedSyntheticRequestTemplate_word,D.instantiate_clippedReplyTailTemplate next initial i cap a]
  unfold rspProtectedSyntheticReplayRequest
  rw [hInitial i]
  rfl

end QSampVerif.HNTest
