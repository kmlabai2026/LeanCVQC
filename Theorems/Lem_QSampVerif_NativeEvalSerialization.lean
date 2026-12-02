import Theorems.Lem_QSampVerif_NativeEvalProgram
import Theorems.Lem_QSampVerif_NativeOpcodeSerialization
import Theorems.Lem_QSampVerif_NativeReadoutSerialization
import Theorems.Lem_QSampVerif_NativeDynamicWireList

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

noncomputable section

theorem interpreterWidth_hasProgram {k : ℕ} {data slots bits : (Fin k → ℕ) → ℕ}
    (hd : HasProgram data) (hs : HasProgram slots) (hb : HasProgram bits) :
    HasProgram (fun a => NativeProgramInterpreter.width (data a) (slots a) (bits a)) :=
  add (add (add hd (mul hs hb)) hb) (constant 5)

theorem programWidth_hasProgram {k : ℕ} {n gates : (Fin k → ℕ) → ℕ}
    (hn : HasProgram n) (hg : HasProgram gates) :
    HasProgram (fun a => NativeProgramCode.width (n a) (gates a)) :=
  interpreterWidth_hasProgram hn hg (add (constant 5) (add hn hn))

theorem readoutWidth_hasProgram {k : ℕ} {n reports : (Fin k → ℕ) → ℕ}
    (hn : HasProgram n) (hr : HasProgram reports) :
    HasProgram (fun a => NativeProgrammableReadout.width (n a) (reports a)) :=
  interpreterWidth_hasProgram (add hn hr) hr hn

theorem width_hasProgram {k : ℕ} {n gates reports : (Fin k → ℕ) → ℕ}
    (hn : HasProgram n) (hg : HasProgram gates) (hr : HasProgram reports) :
    HasProgram (fun a => width (n a) (gates a) (reports a)) :=
  add (programWidth_hasProgram hn hg) (sub (readoutWidth_hasProgram hn hr) hn)

private theorem flatten_singletons {n : ℕ} (p : Layered n) :
    (singletonLayers p).flatten = p.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' p.flatten

private theorem flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    (Steane.embedCircuit e p).flatten = p.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem embed_singletonLayers {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    singletonLayers (Steane.embedCircuit e (singletonLayers p)) = singletonLayers (Steane.embedCircuit e p) := by
  change (Steane.embedCircuit e (singletonLayers p)).flatten.map (fun g => [g]) =
    (Steane.embedCircuit e p).flatten.map (fun g => [g])
  rw [flatten_embed, flatten_singletons, ← flatten_embed]

private theorem gatePlacement_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n gates reports,
      f (input ![n, gates, reports]) =
        encCirc (singletonLayers (Steane.embedCircuit (contiguous n gates reports).program
          (NativeProgramCode.circuit n gates))) := by
  obtain ⟨code, hCode, hc⟩ := NativeProgramCode.circuit_polytime
  obtain ⟨args, hArgs, ha⟩ := repack_polytime (fun (i : Fin 2) (a : Fin 3 → ℕ) => ![a 0, a 1] i)
    (by intro i; fin_cases i; exact argument 0; exact argument 1)
  obtain ⟨shift, hShift, hs⟩ := offsetCircuit_polytime
  let package := fun w => tup [unary 0, code (args w)]
  have hz : PolyTimeComputable (fun _ => unary 0) := by
    have he : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => unary 0 := by
      funext w
      simp [StringTransducers.rewriteBits, unary]
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨shift ∘ package, hShift.comp (hz.tup2 (hCode.comp hArgs)), fun n gates reports => ?_⟩
  change shift (tup [unary 0, code (args (input ![n, gates, reports]))]) = _
  have hPack : (fun i : Fin 2 => ![(![n, gates, reports] : Fin 3 → ℕ) 0,
      (![n, gates, reports] : Fin 3 → ℕ) 1] i) = ![n, gates] := rfl
  rw [ha, hPack, hc]
  have hFit : 0 + NativeProgramCode.width n gates ≤ width n gates reports := by
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  rw [hs _ _ _ hFit]
  have he : wireOffset 0 hFit = (contiguous n gates reports).program := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    change 0 + j.val = j.val
    omega
  rw [he, embed_singletonLayers]

private abbrev Task := ℕ × ℕ × ℕ

private def evalArgs (d : Task) : Fin 3 → ℕ := ![d.1, d.2.1, d.2.2]

private theorem readoutAddress_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n gates reports,
      f (input ![n, gates, reports]) =
        wireList (List.ofFn (contiguous n gates reports).readout) := by
  let count (a : Fin 3 → ℕ) := NativeProgrammableReadout.width (a 0) (a 2)
  have hCount : HasProgram count := readoutWidth_hasProgram (argument 0) (argument 2)
  let value (a : Fin 4 → ℕ) := if a 3 < a 0 then a 3 else a 3 + (NativeProgramCode.width (a 0) (a 1) - a 0)
  have hp : HasProgram value := ifLt (argument 3) (argument 0) (argument 3)
    (add (argument 3) (sub (programWidth_hasProgram (argument 0) (argument 1)) (argument 0)))
  obtain ⟨f, hf, h⟩ := NativeDynamicWireList.wireList_polytime evalArgs hCount
    (fun d => (contiguous d.1 d.2.1 d.2.2).readout) value hp (fun _ _ => rfl)
  exact ⟨f, hf, fun n gates reports => h (n, gates, reports)⟩

private theorem readoutPlacement_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n gates reports,
      f (input ![n, gates, reports]) =
        encCirc (singletonLayers (Steane.embedCircuit (contiguous n gates reports).readout
          (NativeProgrammableReadout.circuit n reports))) := by
  obtain ⟨code, hCode, hc⟩ := NativeProgrammableReadout.circuit_polytime
  obtain ⟨args, hArgs, ha⟩ := repack_polytime (fun (i : Fin 2) (a : Fin 3 → ℕ) => ![a 0, a 2] i)
    (by intro i; fin_cases i; exact argument 0; exact argument 2)
  obtain ⟨addresses, hAddresses, hA⟩ := readoutAddress_polytime
  obtain ⟨place, hPlace, hp⟩ := remapCircuit_polytime
  refine ⟨place ∘ (fun w => tup [addresses w, code (args w)]),
    hPlace.comp (hAddresses.tup2 (hCode.comp hArgs)), fun n gates reports => ?_⟩
  change place (tup [addresses (input ![n, gates, reports]), code (args (input ![n, gates, reports]))]) = _
  have hPack : (fun i : Fin 2 => ![(![n, gates, reports] : Fin 3 → ℕ) 0,
      (![n, gates, reports] : Fin 3 → ℕ) 2] i) = ![n, reports] := rfl
  rw [hA, ha, hPack, hc, hp, embed_singletonLayers]

/-- Serialize the complete fixed native Eval interpreter, including its runtime
readout on the shared quantum data bank, from the three unary size bounds. -/
theorem circuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n gates reports,
      f (input ![n, gates, reports]) = encCirc (singletonLayers (circuit (contiguous n gates reports))) := by
  obtain ⟨gate, hGate, hg⟩ := gatePlacement_polytime
  obtain ⟨readout, hReadout, hr⟩ := readoutPlacement_polytime
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ (fun w => tup [gate w, readout w]), hJoin.comp (hGate.tup2 hReadout), fun n gates reports => ?_⟩
  let L := contiguous n gates reports
  let g := Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)
  let r := Steane.embedCircuit L.readout (NativeProgrammableReadout.circuit n reports)
  change join (tup [gate (input ![n, gates, reports]), readout (input ![n, gates, reports])]) = _
  rw [hg, hr]
  change join (tup ([singletonLayers g, singletonLayers r].map encCirc)) = _
  rw [hj]
  change encCirc (([singletonLayers g, singletonLayers r].flatten).flatten.map (fun i => [i])) =
    encCirc ((g ++ r).flatten.map (fun i => [i]))
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append, flatten_singletons]

end

end QSampVerif.NativeEvalProgram
