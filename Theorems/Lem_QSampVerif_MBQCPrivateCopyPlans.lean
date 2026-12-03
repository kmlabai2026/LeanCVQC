import Theorems.Lem_QSampVerif_MBQCCopyModes
import Theorems.Lem_QSampVerif_PrioritySelection

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord UnaryTupleArithmetic

def mbqcPrivateCopyPlan (rows cols : ℕ) (angles : List (ZMod 8)) (trap color : Bool) : MBQCCopyPlan :=
  ⟨⟨rows,cols,if trap then some color else none⟩,angles⟩

def mbqcPrivateCopyPlans {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n) : List MBQCCopyPlan :=
  List.ofFn fun i => mbqcPrivateCopyPlan rows cols angles (traps i) (colors i)

theorem mbqcPrivateCopyPlans_geometry {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n) :
    (mbqcPrivateCopyPlans rows cols angles traps colors).map (fun p => (p.shape.rows,p.shape.columns)) = List.replicate n (rows,cols) := by
  rw [mbqcPrivateCopyPlans,List.map_ofFn]
  simp only [Function.comp_def,mbqcPrivateCopyPlan,List.ofFn_const]

theorem mbqcPrivateCopyPlans_valid {n : ℕ} (rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n)
    (ha : angles.length = rows*cols) : ∀ p ∈ mbqcPrivateCopyPlans rows cols angles traps colors, p.Valid := by
  intro p hp
  change p ∈ List.ofFn (fun j => mbqcPrivateCopyPlan rows cols angles (traps j) (colors j)) at hp
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hp
  exact fun _ => ha

def mbqcAnglesWord (angles : List (ZMod 8)) : Str := tup (angles.map fun a => List.ofFn (phaseBits a))

/-- Produce the original chronological real/trap plan table from the
secret trap membership and independent color tape on one public geometry. -/
theorem mbqcPrivateCopyPlans_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n rows cols : ℕ) (angles : List (ZMod 8)) (traps colors : Qubits n),
      f (tup [tup [unary rows,unary cols,mbqcAnglesWord angles,List.ofFn traps,List.ofFn colors],unary n]) =
        tup ((mbqcPrivateCopyPlans rows cols angles traps colors).map MBQCCopyPlan.encode) := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 5 => tupField_polytime j)
  let slot (j : Fin 5) := param j ∘ field 0
  have hSlot (j : Fin 5) : PolyTimeComputable (slot j) := (hParam j).comp (hField 0)
  let index := field 1
  let address := StringTransducers.rewriteBits [] (false :: encNat 1) (fun b => [b])
  have hAddr : PolyTimeComputable address := StringTransducers.rewriteBits_polytime ..
  let bit (j : Fin 5) (w : Str) := read (address (index w) ++ slot j w)
  have hBit (j : Fin 5) : PolyTimeComputable (bit j) := hRead.comp ((hAddr.comp (hField 1)).append (hSlot j))
  obtain ⟨color,hColor,hc⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w => [w.getD 0 false,w.getD 0 false && w.getD 1 false])
  let choice (w : Str) := color (bit 3 w ++ bit 4 w)
  have hChoice : PolyTimeComputable choice := hColor.comp ((hBit 3).append (hBit 4))
  let shape (w : Str) := tup [tup [choice w,slot 0 w],slot 1 w]
  have hShape : PolyTimeComputable shape := (hChoice.tup2 (hSlot 0)).tup2 (hSlot 1)
  let record (w : Str) := selfDelim (tup [shape w,slot 2 w])
  have hRecord : PolyTimeComputable record := StringTransducers.selfDelim_polytime.comp (hShape.tup2 (hSlot 2))
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hRecord
  refine ⟨f,hf,?_⟩
  intro n rows cols angles traps colors
  let a : Fin 5 → Str := ![unary rows,unary cols,mbqcAnglesWord angles,List.ofFn traps,List.ofFn colors]
  let header := tup (List.ofFn a)
  have hCell (i : Fin n) : record (tup [header,unary i.val]) =
      selfDelim (mbqcPrivateCopyPlan rows cols angles (traps i) (colors i)).encode := by
    let w := tup [header,unary i.val]
    have hS (j : Fin 5) : slot j w = a j := by
      change param j (field 0 w) = _
      rw [show field 0 w = header from hF 0 ![header,unary i.val]]
      exact hP j a
    have hIndex : index w = unary i.val := hF 1 ![header,unary i.val]
    have hAddress : address (index w) = encNat i.val ++ encNat 1 := by
      simp [hIndex,address,StringTransducers.rewriteBits,encNat,unary,List.append_assoc]
    have hReadWord (j : Fin 5) (b : Qubits n) (h : a j = List.ofFn b) : bit j w = [b i] := by
      dsimp only [bit]
      rw [hAddress,hS j,h,List.append_assoc,hr]
      simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero]
      have hi : i.val < (List.ofFn b).length := by simp
      rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
    have hC : choice w = RSPCopyShape.colorBits (if traps i then some (colors i) else none) := by
      dsimp only [choice]
      rw [hReadWord 3 traps rfl,hReadWord 4 colors rfl,hc _ (by simp)]
      cases traps i <;> cases colors i <;> rfl
    change selfDelim (tup [tup [tup [choice w,slot 0 w],slot 1 w],slot 2 w]) = _
    rw [hC,hS 0,hS 1,hS 2]
    rfl
  change f (tup [header,unary n]) = _
  rw [hs]
  have hIndices : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  rw [hIndices,List.flatMap_map]
  change ((List.finRange n).flatMap fun i => record (tup [header,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hCell i)]
  simp only [mbqcPrivateCopyPlans,tup,List.ofFn_eq_map,List.flatMap_map]

/-- The finite-tape setup for one cut-and-choose run. The two private
inputs are disjoint fair words for the priorities and the colors. -/
theorem mbqcPrivateCopyPlansFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n k width rows cols : ℕ) (hk : k ≤ n) (angles : List (ZMod 8))
      (priorityBits : Qubits (n*width)) (colorBits : Qubits n),
      let π := priorityOrder (priorityTapeEquiv n width priorityBits)
      f (tup [unary n,unary k,unary width,unary rows,unary cols,mbqcAnglesWord angles,List.ofFn priorityBits,List.ofFn colorBits]) =
        tup ((mbqcPrivateCopyPlans rows cols angles (permutationSelection hk π).val colorBits).map MBQCCopyPlan.encode) := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨select,hSelect,ht⟩ := permutationSelectionWord_polytime
  obtain ⟨plans,hPlans,hp⟩ := mbqcPrivateCopyPlans_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let priorityPacket (w : Str) := tup [field 6 w,zero w,field 2 w]
  have hPriority : PolyTimeComputable priorityPacket := by
    apply tuple_polytime [field 6,zero,field 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hField 6
    · exact hZero
    · exact hField 2
  let ranks (w : Str) := shuffle (tup [priorityPacket w,field 0 w])
  have hRanks : PolyTimeComputable ranks := hShuffle.comp (hPriority.tup2 (hField 0))
  let traps (w : Str) := select (tup [field 1 w,ranks w])
  have hTraps : PolyTimeComputable traps := hSelect.comp ((hField 1).tup2 hRanks)
  let run (w : Str) := tup [field 3 w,field 4 w,field 5 w,traps w,field 7 w]
  have hRun : PolyTimeComputable run := by
    apply tuple_polytime [field 3,field 4,field 5,traps,field 7]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hField 3
    · exact hField 4
    · exact hField 5
    · exact hTraps
    · exact hField 7
  refine ⟨fun w => plans (tup [run w,field 0 w]),hPlans.comp (hRun.tup2 (hField 0)),?_⟩
  intro n k width rows cols hk angles priorityBits colorBits π
  let a : Fin 8 → Str := ![unary n,unary k,unary width,unary rows,unary cols,mbqcAnglesWord angles,List.ofFn priorityBits,List.ofFn colorBits]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hP : priorityPacket w = tup [List.ofFn priorityBits,unary 0,unary width] := by
    dsimp only [priorityPacket]
    rw [hA 6,hA 2,show zero w = unary 0 by simp [zero,StringTransducers.rewriteBits]]
    rfl
  have hR : ranks w = tup (List.ofFn fun i => unary (π i).val) := by
    dsimp only [ranks]
    rw [hP,hA 0]
    exact hs n width priorityBits
  have hT : traps w = List.ofFn (permutationSelection hk π).val := by
    dsimp only [traps]
    rw [hA 1,hR]
    exact ht n k hk π
  change plans (tup [run w,field 0 w]) = _
  dsimp only [run]
  rw [hA 3,hA 4,hA 5,hT,hA 7,hA 0]
  exact hp n rows cols angles (permutationSelection hk π).val colorBits

end QSampVerif.HNTest
