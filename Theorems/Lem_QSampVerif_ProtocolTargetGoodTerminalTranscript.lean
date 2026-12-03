import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminal

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ HonestSourceEval RealCompilerLayout
open scoped Classical

theorem targetTerminalWires_length (lam : ℕ) (C : TargetCircuit) :
    (targetTerminalWires lam C).length = C.outW.length := List.length_map _

theorem targetOutputSelection_get (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (j : Fin (targetTerminalWires lam C).length) :
    (targetTerminalWires lam C)[j] =
      targetOutputSelection lam C h (Fin.cast (targetTerminalWires_length lam C) j) := by
  have hGet := List.getElem_of_eq (targetOutputSelection_wires lam C h).symm j.isLt
  rw [List.getElem_ofFn] at hGet
  exact hGet

/-- The terminal packet chart is obtained by restricting the actual final
physical live table to the output ordinals. -/
def targetOutputPacketPlace {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient) :
    Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient :=
  ((targetOutputSelection lam C h).prodMap (Function.Embedding.refl _)).trans place

theorem targetOutputPacketPlace_read {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (j : Fin (targetTerminalWires lam C).length) :
    nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalWires lam C)[j])) =
      nativePacketReadEval .z (targetTerminalPacketPlace (targetOutputPacketPlace lam C h place)
        (Fin.cast (targetTerminalWires_length lam C) j)) := by
  congr 1
  apply Function.Embedding.ext
  intro a
  change place ((targetTerminalWires lam C)[j],a.2) =
    place (targetOutputSelection lam C h (Fin.cast (targetTerminalWires_length lam C) j),a.2)
  rw [targetOutputSelection_get lam C h j]

theorem targetOutputPacketPlace_basis {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    (ambientPacketBasis (targetOutputPacketPlace lam C h place) x).1 =
      (ambientPacketBasis place x).1 ∘ targetOutputSelection lam C h := by
  funext j a
  rw [ambientPacketBasis_used]
  change packetBit (x (place (targetOutputSelection lam C h j,finProdFinEquiv a))) =
    (ambientPacketBasis place x).1 (targetOutputSelection lam C h j) a
  rw [ambientPacketBasis_used]

/-- The original guarded final callback, evaluated on the actual clipped
padded transcript, returns precisely the strict decoded output packet
string. The physical chart can be the final table of the original actor. -/
theorem targetGoodTerminal_originalDecoder {v ambient reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (raw : RegisterBasis v C.outW.length) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+(targetTerminalWires lam C).length ≤ tr.length) (hWidth : 3*7^v ≤ reports)
    (output : Option Str)
    (hOutput : output = targetTerminalOutput (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
        (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none))
    (hRaw : ∀ j : Fin (targetTerminalWires lam C).length, (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap =
      List.ofFn (literalTerminalPaddedReport (reports := reports) (targetOutputPacketPlace lam C h place) raw
        (Fin.cast (by simp only [targetTerminalWires_length,targetTerminalPacketOrder,List.length_ofFn]) j)))
    (b : Qubits C.outW.length) :
    output = some (List.ofFn b) ↔ decodeRegisterZ v C.outW.length π (keys ∘ targetOutputSelection lam C h) raw = some b := by
  let wires := targetTerminalWires lam C
  let E := targetOutputPacketPlace lam C h place
  let padded := literalTerminalPaddedReport (reports := reports) E raw
  have hb : (targetTerminalPacketOrder C.outW.length).length = C.outW.length := List.length_ofFn
  have ha : wires.length = (targetTerminalPacketOrder C.outW.length).length := (targetTerminalWires_length lam C).trans hb.symm
  have hPadded : output =
      targetTerminalReplyOutput π keys wires (padded ∘ Fin.cast ha) := by
    rw [hOutput]
    exact targetTerminalReplyOutput_ofTranscript π keys wires _ tr start cap hRounds hWidth hRaw
  rw [hPadded]
  have hChange : targetTerminalReplyOutput π keys wires (padded ∘ Fin.cast ha) =
      targetTerminalReplyOutput π (keys ∘ targetOutputSelection lam C h)
        (targetTerminalPacketOrder C.outW.length) padded := by
    unfold targetTerminalReplyOutput
    apply congrArg
    apply List.ext_getElem
    · simp only [List.length_ofFn,ha]
    · intro j hJ hJ'
      simp only [List.getElem_ofFn,Function.comp_apply]
      let a : Fin wires.length := ⟨j,by simpa only [List.length_ofFn] using hJ⟩
      let a' : Fin (targetTerminalPacketOrder C.outW.length).length := Fin.cast ha a
      change MeasurementBasis.z.decode v π (keys wires[a])
        (nativeRawPacket (reports := 1) (fun k => (List.ofFn (padded a')).getD k.val false) 0) =
        MeasurementBasis.z.decode v π (keys (targetOutputSelection lam C h ((targetTerminalPacketOrder C.outW.length)[a'])))
        (nativeRawPacket (reports := 1) (fun k => (List.ofFn (padded a')).getD k.val false) 0)
      rw [targetOutputSelection_get lam C h a,targetTerminalPacketOrder_get a']
      rfl
  rw [hChange]
  exact literalTerminalPaddedReport_decoder π (keys ∘ targetOutputSelection lam C h) E raw hWidth b

/-- The original decoder reads only the report prefix. A malicious
continuation may retain arbitrary extra bytes and every copy of the
physical raw packet. -/
theorem targetGoodTerminal_originalDecoder_ofRawPacket {v : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (raw : RegisterBasis v C.outW.length) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+(targetTerminalWires lam C).length ≤ tr.length)
    (output : Option Str)
    (hOutput : output = targetTerminalOutput (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
        (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none))
    (hRaw : ∀ j : Fin (targetTerminalWires lam C).length,
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      3*7^v ≤ word.length ∧ nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0 =
        raw (Fin.cast (targetTerminalWires_length lam C) j)) (b : Qubits C.outW.length) :
    output = some (List.ofFn b) ↔ decodeRegisterZ v C.outW.length π (keys ∘ targetOutputSelection lam C h) raw = some b := by
  rw [hOutput]
  have hEq :
      (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
        let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
        if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
          (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none) =
      List.ofFn (fun j : Fin C.outW.length => MeasurementBasis.z.decode v π (keys (targetOutputSelection lam C h j)) (raw j)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,targetTerminalWires_length]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      let i : Fin (targetTerminalWires lam C).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      have hi := hRaw i
      dsimp only at hi
      change (if 3*7^v ≤ ((tr[start+i.val]'(by have := i.isLt; omega)).2.take cap).length then
        MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[i])
          (nativeRawPacket (reports := 1) (fun k => ((tr[start+i.val]'(by have := i.isLt; omega)).2.take cap).getD k.val false) 0)
        else none) = _
      rw [if_pos hi.1,hi.2,targetOutputSelection_get lam C h i]
      rfl
  rw [hEq,targetTerminalOutput_eq_some_iff,List.map_ofFn,List.ofFn_inj,funext_iff,decodeRegisterZ_eq_some]
  rfl

end QSampVerif
