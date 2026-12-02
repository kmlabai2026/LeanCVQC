import Theorems.Lem_QSampVerif_NativeRoundSerializer
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif.NativeTemplateStream

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

/-- Select one string from a fixed finite list using a computed unary index. -/
theorem select_polytime {D : Type} {k n : ℕ} (args : D → Fin k → ℕ)
    (table : Fin n → Str) {index : (Fin k → ℕ) → ℕ}
    (hIndex : HasProgram index) (hBound : ∀ d, index (args d) < n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = table ⟨index (args d), hBound d⟩ := by
  obtain ⟨p, hp, hValue⟩ := hIndex
  obtain ⟨select, hSelect, hAt⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let values := List.ofFn table
  have hJoin : PolyTimeComputable (fun w => p w ++ false :: tup values) := by
    have hConst : StringTransducers.rewriteBits (false :: tup values) [] (fun _ => []) =
        fun _ => false :: tup values := by
      funext w
      simp [StringTransducers.rewriteBits]
    have hRest : PolyTimeComputable (fun _ => false :: tup values) := by
      rw [← hConst]
      exact StringTransducers.rewriteBits_polytime ..
    exact hp.append hRest
  refine ⟨select ∘ (fun w => p w ++ false :: tup values), hSelect.comp hJoin, fun d => ?_⟩
  let a := args d
  have hPos : index a < values.length := by simpa [values] using hBound d
  let before := values.take (index a)
  let tail := values.drop (index a + 1)
  have hLen : before.length = index a := by simp [before, Nat.min_eq_left hPos.le]
  have hSplit : values = before ++ values[index a] :: tail := by
    dsimp [before, tail]
    rw [← List.drop_eq_getElem_cons hPos, List.take_append_drop]
  have hFrame : tup values = tup before ++ selfDelim values[index a] ++ tup tail := by
    conv_lhs => rw [hSplit]
    simp [tup, List.append_assoc]
  change select (p (input a) ++ false :: tup values) = _
  rw [hValue, hFrame]
  rw [← List.singleton_append, ← List.append_assoc]
  change select (encNat (index a) ++ (tup before ++ selfDelim values[index a] ++ tup tail)) = _
  have hs := hAt before values[index a] (tup tail)
  rw [hLen] at hs
  rw [hs]
  simp [values, a]

/-- Each wire in a fixed-width template can be computed by a separate unary
program, while the ambient register can vary with the input. -/
theorem wireList_polytime {D : Type} {k width : ℕ} {ambient : D → ℕ}
    (args : D → Fin k → ℕ) (e : ∀ d, Fin width ↪ Fin (ambient d))
    (value : Fin width → (Fin k → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d j, value j (args d) = (e d j).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = wireList (List.ofFn (e d)) := by
  choose p hp hSpec using hValue
  let fs := List.ofFn p
  refine ⟨fun w => tup (fs.map fun f => f w), tuple_polytime fs ?_, fun d => ?_⟩
  · intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    exact hp j
  · simp [wireList, fs, List.map_ofFn, Function.comp_def, hSpec, he]

/-- Pair a common wire layout with every selected fixed circuit. -/
def jobs {ambient width : ℕ} (e : Fin width ↪ Fin ambient)
    (sources : List (Layered width)) : List (CircuitTemplate ambient) :=
  sources.map fun source => ⟨width, e, source⟩

/-- A row of fixed templates with computed wire placement and finite opcode
choice has an exact polynomial-time program for its framed job records. -/
theorem jobs_polytime {D : Type} {k width n : ℕ} {ambient : D → ℕ}
    (args : D → Fin k → ℕ) (e : ∀ d, Fin width ↪ Fin (ambient d))
    (value : Fin width → (Fin k → ℕ) → ℕ) (hValue : ∀ j, HasProgram (value j))
    (he : ∀ d j, value j (args d) = (e d j).val)
    (table : Fin n → List (Layered width)) {index : (Fin k → ℕ) → ℕ}
    (hIndex : HasProgram index) (hBound : ∀ d, index (args d) < n) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = tup ((jobs (e d) (table ⟨index (args d), hBound d⟩)).map CircuitTemplate.input) := by
  obtain ⟨wires, hWires, hWireSpec⟩ := wireList_polytime args e value hValue he
  obtain ⟨select, hSelect, hSelectSpec⟩ := select_polytime args (fun i => tup ((table i).map encCirc)) hIndex hBound
  obtain ⟨pack, hPack, hPackSpec⟩ := TupleSharedHeader.prependHeader_polytime
  refine ⟨pack ∘ (fun w => selfDelim (wires w) ++ select w),
    hPack.comp ((StringTransducers.selfDelim_polytime.comp hWires).append hSelect), fun d => ?_⟩
  change pack (selfDelim (wires (input (args d))) ++ select (input (args d))) = _
  rw [hWireSpec, hSelectSpec, hPackSpec]
  simp [jobs, CircuitTemplate.input, List.map_map, Function.comp_def]

/-- Enumerate a unary number of records carrying one common payload and
their individual indices, then concatenate a certified row program's outputs. -/
theorem indexedRows_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ header n,
      p (tup [header, unary n]) = (List.range n).flatMap (fun i => f (tup [header, unary i])) := by
  obtain ⟨head, hHead, hHeadSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨second, hSecond, hSecondSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  have hh (x y : Str) : head (tup [x, y]) = x := by
    simpa [tup] using hHeadSpec [] rfl x (selfDelim y)
  have hs (x y : Str) : second (tup [x, y]) = y := by
    simpa [tup] using hSecondSpec [x] rfl y []
  let repack := fun x => tup [head x, second (second x)]
  have hRepack : PolyTimeComputable repack := hHead.tup2 (hSecond.comp hSecond)
  obtain ⟨runRows, hRunRows, hRan⟩ := StackMachineComposition.TupleMap.map_polytime (hf.comp hRepack)
  obtain ⟨share, hShare, hShared⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨rows, hRows, hRowsSpec⟩ := TicketRows.rowInputs_polytime
  let prepare := fun x => selfDelim (head x) ++ rows (second x)
  have hPrepare : PolyTimeComputable prepare :=
    (StringTransducers.selfDelim_polytime.comp hHead).append (hRows.comp hSecond)
  refine ⟨runRows ∘ share ∘ prepare, hRunRows.comp (hShare.comp hPrepare), fun header n => ?_⟩
  dsimp only [Function.comp_apply, prepare]
  rw [hh, hs, hRowsSpec, hShared, hRan]
  simp [TicketRows.rowInputs, TicketRows.rowInput, repack, hh, hs, List.flatMap_map, Function.comp_def]

/-- Enumerate one extra coordinate after a fixed-arity tuple of unary
parameters. Each row program receives the flat tuple, including its index. -/
theorem indexedTupleRows_polytime {k : ℕ} {f : Str → Str} (hf : PolyTimeComputable f)
    {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count) :
    ∃ p : Str → Str, PolyTimeComputable p ∧ ∀ a,
      p (input a) = (List.range (count a)).flatMap (fun i => f (input (Fin.snoc a i))) := by
  obtain ⟨head, hHead, hHeadSpec⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨tail, hTail, hTailSpec⟩ := TupleFieldEmitter.extractField_polytime 1
  let repack := fun w => head w ++ selfDelim (tail w)
  have hRepack : PolyTimeComputable repack :=
    hHead.append (StringTransducers.selfDelim_polytime.comp hTail)
  have hPack (a : Fin k → ℕ) (i : ℕ) : repack (tup [input a, unary i]) = input (Fin.snoc a i) := by
    have hh : head (tup [input a, unary i]) = input a := by
      simpa [tup] using hHeadSpec [] rfl (input a) (selfDelim (unary i))
    have ht : tail (tup [input a, unary i]) = unary i := by
      simpa [tup] using hTailSpec [input a] rfl (unary i) []
    change head (tup [input a, unary i]) ++ selfDelim (tail (tup [input a, unary i])) = _
    rw [hh, ht]
    simp only [input, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, tup,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  obtain ⟨rows, hRows, hRowsSpec⟩ := indexedRows_polytime (hf.comp hRepack)
  obtain ⟨n, hn, hN⟩ := hCount
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨rows ∘ (fun w => tup [id w, n w]), hRows.comp (hId.tup2 hn), fun a => ?_⟩
  change rows (tup [input a, n (input a)]) = _
  rw [hN, hRowsSpec]
  simp only [Function.comp_apply, hPack]

end QSampVerif.NativeTemplateStream
