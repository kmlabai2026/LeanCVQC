import Theorems.Lem_QSampVerif_NativeSourceRetainedCutCircuit
import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedCut

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private theorem nativeSourceTapeSlice_core {n size tape : ℕ} (e : Fin size ↪ Fin tape) :
    (coreWire n size).trans (nativeSourceTapeSlicePlacement n e) = coreWire n tape :=
  Function.Embedding.ext fun j => nativeSourceTapeSlicePlacement_core e j

/-- Allocating a local raw bank in the full verifier tape gives exactly
the same original response and copy, with only its tape addresses changed. -/
theorem nativeSourceFixedReply_embedSlice {n size tape : ℕ} (slot : Fin size ↪ Fin tape)
    (s : RoundStep n) (msg : Str) (dst : Fin s.outW.length ↪ Fin size) :
    Steane.embedCircuit (nativeSourceTapeSlicePlacement n slot) (nativeSourceFixedReply s msg dst) =
      nativeSourceFixedReply s msg (dst.trans slot) := by
  rw [nativeSourceFixedReply,nativeSourceFixedReply,native_embedCircuit_append,native_embedCircuit_trans,nativeSourceTapeSlice_core]
  congr 1
  apply nativeSourceWireGather_embed
  · intro j
    exact nativeSourceTapeSlicePlacement_core slot j
  · intro j
    exact nativeSourceTapeSlicePlacement_packet slot (dst j)
  · rfl

private theorem nativeSourceTapeMoveLabel_embedSlice {n size tape : ℕ} (slot : Fin size ↪ Fin tape)
    (answer : Fin 9 ↪ Fin size) :
    Steane.embedCircuit (nativeSourceTapeSlicePlacement (regularTagWidth n) slot)
      (nativeSourceTapeReentryLayout n size answer).moveLabel =
      (nativeSourceTapeReentryLayout n tape (answer.trans slot)).moveLabel := by
  rw [MarkedReentryLayout.moveLabel,MarkedReentryLayout.moveLabel,native_embedCircuit_append]
  congr 1
  · apply nativeSourceWireGather_embed
    · intro j
      exact nativeSourceTapeSlicePlacement_core slot ((retainedLabelLayout n).report j)
    · intro j
      exact nativeSourceTapeSlicePlacement_packet slot (answer j)
    · rfl
  · apply nativeSourceWireGather_embed
    · intro j
      exact nativeSourceTapeSlicePlacement_packet slot (answer j)
    · intro j
      exact nativeSourceTapeSlicePlacement_core slot ((retainedLabelLayout n).report j)
    · rfl

/-- The selected physical word on its private attempt slice coincides
with its direct placement on the full chronological source tape. -/
theorem nativeSourceTapeRetainedWord_embedSlice {n size tape : ℕ} (slot : Fin size ↪ Fin tape)
    (next : RoundStep n) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (answer : Fin 9 ↪ Fin size) (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin size) :
    Steane.embedCircuit (nativeSourceTapeSlicePlacement (regularTagWidth n) slot)
        (nativeSourceTapeRetainedWord next anchor word answer secondRaw) =
      nativeSourceTapeRetainedWord next anchor word (answer.trans slot) (secondRaw.trans slot) := by
  rw [nativeSourceTapeRetainedWord,nativeSourceTapeRetainedWord,native_embedCircuit_append,native_embedCircuit_trans,
    nativeSourceTapeSlice_core,native_embedCircuit_append (nativeSourceTapeSlicePlacement (regularTagWidth n) slot),
    nativeSourceTapeMoveLabel_embedSlice,nativeSourceFixedReply_embedSlice]

/-- Embedding the complete selected ciphertext attempt in its
canonical chronological slice keeps the literal original cutoff. -/
theorem nativeSourceTapeFixedRetainedWord_embedSlice {n size tape : ℕ} (slot : Fin size ↪ Fin tape)
    (first next : RoundStep n) (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin size) (answer : Fin 9 ↪ Fin size)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin size) :
    Steane.embedCircuit (nativeSourceTapeSlicePlacement (regularTagWidth n) slot)
        (nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw answer secondRaw) =
      nativeSourceTapeFixedRetainedWord first next msg anchor word (firstRaw.trans slot) (answer.trans slot) (secondRaw.trans slot) := by
  rw [nativeSourceTapeFixedRetainedWord,nativeSourceTapeFixedRetainedWord,native_embedCircuit_append,
    nativeSourceTapeRetainedWord_embedSlice,native_embedCircuit_trans,← nativeSourceTapeSlicePlacement_comp_chart,
    ← native_embedCircuit_trans,nativeSourceFixedReply_embedSlice]

end QSampVerif.HNTest.NativeLabel
