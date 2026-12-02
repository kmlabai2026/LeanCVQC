import Theorems.Lem_QSampVerif_DynamicTargetMetadata
import Theorems.Lem_QSampVerif_NativeCircuitEmitter
import Theorems.Lem_QSampVerif_StringTransducers
import Theorems.Lem_QSampVerif_TupleFieldEmitter

set_option autoImplicit false

namespace QSampVerif.UniformTargetCode

open QAlgorithms.Complexity RealCompilerLayout

/-- The target description is the second field of the published common input. -/
theorem inputTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = C.encode := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨f, hf, fun lam C => ?_⟩
  have hInput : commonInput lam C = tup [unary lam] ++ selfDelim C.encode ++ [] := by
    simp [commonInput, tup, selfDelim, List.append_assoc]
  rw [hInput, hs [unary lam] rfl]

/-- The original readout codes travel unchanged through realification. -/
theorem inputReadout_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = wireList C.outW := by
  obtain ⟨target, hTarget, ht⟩ := inputTarget_polytime
  obtain ⟨readout, hReadout, hr⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨readout ∘ target, hReadout.comp hTarget, fun lam C => ?_⟩
  have hCode : C.encode = tup [unary C.n, encCirc C.circ] ++ selfDelim (wireList C.outW) ++ [] := by
    simp [TargetCircuit.encode, tup, List.append_assoc]
  change readout (target (commonInput lam C)) = _
  rw [ht lam C, hCode, hr [unary C.n, encCirc C.circ] rfl]

/-- Read and terminate the input circuit width. -/
theorem inputWidth_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = encNat C.n := by
  obtain ⟨target, hTarget, ht⟩ := inputTarget_polytime
  obtain ⟨width, hWidth, hw⟩ := TupleFieldEmitter.extractField_polytime 0
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime _ _ _
  refine ⟨close ∘ (width ∘ target), hClose.comp (hWidth.comp hTarget), fun lam C => ?_⟩
  have hCode : C.encode = tup [] ++ selfDelim (unary C.n) ++ tup [encCirc C.circ, wireList C.outW] := by
    rfl
  change close (width (target (commonInput lam C))) = _
  rw [ht lam C, hCode, hw [] rfl]
  simp [close, StringTransducers.rewriteBits, encNat, unary]

/-- The exact published target encoding is a polynomial-time result once a precision
encoder and a serializer for the real compiler word are supplied. This construction
routes the dynamic width and readout from the original common input. -/
theorem compiledTargetCode_polytime
    (hBits : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = encNat (targetTicketBits lam C))
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode := by
  obtain ⟨bits, hBits, hb⟩ := hBits
  obtain ⟨gates, hGates, hg⟩ := NativeCircuitEmitter.compiledTargetGates_polytime_ofRealCode hReal
  obtain ⟨width, hWidth, hw⟩ := inputWidth_polytime
  obtain ⟨readout, hReadout, hr⟩ := inputReadout_polytime
  obtain ⟨finish, hFinish, hs⟩ := DynamicTargetMetadata.wrapCompiledTarget_polytime
  let fields (w : Str) := tup [gates w, readout w]
  let request (w : Str) := width w ++ (bits w ++ fields w)
  have hFields : PolyTimeComputable fields := hGates.tup2 hReadout
  have hRequest : PolyTimeComputable request := hWidth.append (hBits.append hFields)
  refine ⟨finish ∘ request, hFinish.comp hRequest, fun lam C => ?_⟩
  change finish (width (commonInput lam C) ++ (bits (commonInput lam C) ++
    tup [gates (commonInput lam C), readout (commonInput lam C)])) = _
  rw [hw lam C, hb lam C, hg lam C, hr lam C]
  exact hs lam C

end QSampVerif.UniformTargetCode
