import Theorems.Lem_QSampVerif_TriorthogonalNativeClifford
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The handoff stores the ordered coordinates of each authenticated packet
together. Keep that packet order on input to the column compiler. -/
def packetRows {roles n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) : Str :=
  tup (List.ofFn fun r : Fin roles => wireList (List.ofFn fun i : Fin n => place (r,i)))

theorem packetColumnsFromRows_polytime (roles : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient),
        f (tup [packetRows place,unary n]) = packetColumns place := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun r : Fin roles => tupField_polytime r)
  let address (r : Fin roles) (w : Str) := lookup (tup [pair 1 w,field r (pair 0 w)])
  have hAddress (r : Fin roles) : PolyTimeComputable (address r) :=
    hLookup.comp ((hPair 1).tup2 ((hField r).comp (hPair 0)))
  let column (w : Str) := tup (List.ofFn fun r => address r w)
  have hColumn : PolyTimeComputable column := by
    have h := tuple_polytime (List.ofFn address) (fun f hf => by
      obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
      exact hAddress r)
    simpa only [column,List.map_ofFn,Function.comp_def] using h
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime (StringTransducers.selfDelim_polytime.comp hColumn)
  refine ⟨f,hf,?_⟩
  intro n ambient place
  let wires (r : Fin roles) := List.ofFn fun i : Fin n => unary (place (r,i)).val
  have hRows : packetRows place = tup (List.ofFn fun r => tup (wires r)) := by
    simp only [packetRows,wireList,List.map_ofFn,Function.comp_def,wires]
  have hAt (i : Fin n) : column (tup [packetRows place,unary i.val]) =
      wireList (List.ofFn (placedPacketColumn place i)) := by
    let w := tup [packetRows place,unary i.val]
    have hOne (r : Fin roles) : address r w = unary (place (r,i)).val := by
      change lookup (tup [pair 1 w,field r (pair 0 w)]) = _
      rw [show pair 0 w = packetRows place from hP 0 ![packetRows place,unary i.val],
        show pair 1 w = unary i.val from hP 1 ![packetRows place,unary i.val],hRows,hF]
      have hi : i.val < (wires r).length := by simp [wires]
      rw [hl _ _ hi]
      simp only [wires,List.getElem_ofFn]
    change tup (List.ofFn fun r => address r w) = _
    simp only [hOne,wireList,List.map_ofFn,Function.comp_def]
    rfl
  rw [h,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => selfDelim (column (tup [packetRows place,unary i.val]))) = _
  rw [List.flatMap_congr (fun i _ => congrArg selfDelim (hAt i))]
  simp only [packetColumns,tup,List.ofFn_eq_map,List.flatMap_map]

/-- Compile the original placed packet rows to the fixed-width command
consumed by the shared prover. The same public limits determine padding. -/
theorem packetCliffordProgramFromRows_polytime {roles : ℕ} (ops : List (PacketGate roles))
    (reads : List (Fin roles)) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin roles × Fin n ↪ Fin ambient) (gates reports : ℕ),
      ops.length*n ≤ gates → reads.length*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (packetCliffordEval ops reads place) le_rfl := by
  obtain ⟨columns,hColumns,hc⟩ := packetColumnsFromRows_polytime roles
  obtain ⟨compile,hCompile,he⟩ := packetCliffordEval_polytime ops reads
  obtain ⟨program,hProgram,hp⟩ := NativeProgramEncoding.evalProgram_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let wires (w : Str) := columns (tup [field 3 w,field 4 w])
  have hWires : PolyTimeComputable wires := hColumns.comp ((hField 3).tup2 (hField 4))
  let circuit (w : Str) := compile (tup [field 0 w,wires w])
  have hCircuit : PolyTimeComputable circuit := hCompile.comp ((hField 0).tup2 hWires)
  let fs := [field 0,field 1,field 2,circuit]
  refine ⟨fun w => program (tup (fs.map fun f => f w)),hProgram.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hCircuit
  intro n ambient place gates reports hg hr
  let a : Fin 5 → Str := ![unary ambient,unary gates,unary reports,packetRows place,unary n]
  let w := tup (List.ofFn a)
  have ha (j : Fin 5) : field j w = a j := hF j a
  have hw : wires w = packetColumns place := by
    change columns (tup [field 3 w,field 4 w]) = _
    rw [ha,ha]
    exact hc place
  have hEval : circuit w = (packetCliffordEval ops reads place).encode := by
    change compile (tup [field 0 w,wires w]) = _
    rw [ha,hw]
    exact he place
  change program (tup [field 0 w,field 1 w,field 2 w,circuit w]) = _
  rw [ha,ha,ha,hEval]
  obtain ⟨hG,hR⟩ := packetCliffordEval_sizes ops reads place
  exact hp ambient gates reports (packetCliffordEval ops reads place) le_rfl (hG.le.trans hg) (hR.le.trans hr)

theorem nativeSyndromeProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 78 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      nativeSyndromeGateWord.length*n ≤ gates → 36*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeSyndromeEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime nativeSyndromeGateWord
    (syndromeXReadSites ++ syndromeZReadSites)
  exact ⟨f,hf,fun place gates reports hg hr => h place gates reports hg hr⟩

theorem nativeOuterDecoderProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      (threeBlockCNOTWord outerDecoderGates).length*n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime
    ((threeBlockCNOTWord outerDecoderGates).map PacketGate.cnot) []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports (by simpa only [List.length_map] using hg)
    (by simp)⟩

theorem nativeOuterEncoderProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 42 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      177*n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime
    ((threeBlockCNOTWord outerEncoderGates).map PacketGate.cnot) []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports
    (by simpa only [List.length_map,outerEncoderWord_length] using hg) (by simp)⟩

end QSampVerif.TriorthogonalCCZ
