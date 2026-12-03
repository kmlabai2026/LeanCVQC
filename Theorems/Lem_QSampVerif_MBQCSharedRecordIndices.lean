import Theorems.Lem_QSampVerif_MBQCSharedRecords
import Theorems.Lem_QSampVerif_MBQCCopyRoundIndex

set_option autoImplicit false

namespace QSampVerif.MBQCSharedRecords

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private theorem flatten_at {A : Type*} (blocks : List (List A)) (r i j : ℕ) (hi : i < blocks.length)
    (hAt : mbqcCopyAtRound (blocks.map List.length) r = (i,j)) :
    blocks.flatten[r]? = blocks[i][j]? := by
  induction blocks generalizing r i with
  | nil => simp at hi
  | cons b bs ih =>
    by_cases hR : r < b.length
    · simp only [List.map_cons,mbqcCopyAtRound,if_pos hR,Prod.mk.injEq] at hAt
      obtain ⟨hI,hJ⟩ := hAt
      subst i
      subst r
      exact List.getElem?_append_left hR
    · simp only [List.map_cons,mbqcCopyAtRound,if_neg hR,Prod.mk.injEq] at hAt
      obtain ⟨hI,hJ⟩ := hAt
      let k := (mbqcCopyAtRound (bs.map List.length) (r-b.length)).1
      have he : i = k+1 := hI.symm
      subst i
      have hk : k < bs.length := by simpa [k] using hi
      change (b ++ bs.flatten)[r]? = (bs[k]'hk)[j]?
      rw [List.getElem?_append_right (by omega)]
      exact ih _ k hk (Prod.ext rfl hJ)

private theorem blockSizes {I A : Type*} (copies : List I) (b : Fin copies.length → List A) (size : I → ℕ)
    (hSize : ∀ i : Fin copies.length, (b i).length = size copies[i]) :
    (List.ofFn b).map List.length = copies.map size := by
  apply List.ext_getElem
  · simp
  · intro i h₁ _
    have hi : i < copies.length := by simpa only [List.length_map,List.length_ofFn] using h₁
    simp only [List.getElem_map,List.getElem_ofFn]
    exact hSize ⟨i,hi⟩

private theorem place_blocks {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (rs : ∀ i, List (RoundRecord (logWidth copies i))) :
    placedRecords bank (List.ofFn (fun i => ⟨i,rs i⟩)) =
      (List.ofFn (fun i => (rs i).map (remapRecord (bank i)))).flatten := by
  simp only [placedRecords,List.flatMap,List.map_ofFn,Function.comp_def]

private theorem placedRecords_split {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay) :
    placedRecords bank (jobs copies B) =
      (List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))).flatten ++
      (List.ofFn (fun i => (localTerminal copies B i).map (remapRecord (bank i)))).flatten := by
  have hAppend (a b : List (CopyRecords (logWidth copies))) : placedRecords bank (a ++ b) =
      placedRecords bank a ++ placedRecords bank b := List.flatMap_append
  rw [jobs,hAppend,place_blocks,place_blocks]

private theorem edge_size (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (i : Fin copies.length) : (localEdge copies B i).length = copies[i].edgeRounds := List.length_map _

private theorem terminal_size (copies : List MBQCDimensions) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2) (i : Fin copies.length) :
    (localTerminal copies B i).length = copies[i].1 := by
  simp only [localTerminal,dif_pos (hCols i),MBQCRecordedCopy.terminalRecords,List.length_map,List.length_finRange]

theorem placedRecords_length {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2) :
    (placedRecords bank (jobs copies B)).length =
      (copies.map MBQCDimensions.edgeRounds).sum + (copies.map Prod.fst).sum := by
  rw [placedRecords_split,List.length_append,List.length_flatten,List.length_flatten,
    blockSizes copies _ MBQCDimensions.edgeRounds (fun i => (List.length_map _).trans (edge_size copies B i)),
    blockSizes copies _ Prod.fst (fun i => (List.length_map _).trans (terminal_size copies B hCols i))]

theorem placedRecords_edges_at {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (r : ℕ) (hRound : r < (copies.map MBQCDimensions.edgeRounds).sum)
    (i : Fin copies.length) (j : ℕ) (hAt : mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) r = (i.val,j))
    (e : BrickworkEdge) (hEdge : (brickworkEdges copies[i].1 copies[i].2)[j]? = some e) :
    (placedRecords bank (jobs copies B))[r]? = some (remapRecord (bank i)
      (MBQCRecordedCopy.edgeRecord (MBQCQuantumGrid.affine copies[i].1 copies[i].2) (B i) e)) := by
  let blocks := List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))
  have hSizes : blocks.map List.length = copies.map MBQCDimensions.edgeRounds :=
    blockSizes copies _ _ (fun i => (List.length_map _).trans (edge_size copies B i))
  have hLen : blocks.flatten.length = (copies.map MBQCDimensions.edgeRounds).sum := by rw [List.length_flatten,hSizes]
  rw [placedRecords_split]
  change (blocks.flatten ++ _)[r]? = _
  rw [List.getElem?_append_left (by rwa [hLen]),flatten_at blocks r i.val j (by simp [blocks]) (by rwa [hSizes])]
  simp only [blocks,List.getElem_ofFn,localEdge,MBQCRecordedCopy.edgeRecords,List.getElem?_map,hEdge,Option.map_some]

theorem placedRecords_terminal_at {n : ℕ} (copies : List MBQCDimensions)
    (bank : ∀ i, Fin (logWidth copies i) ↪ Fin n) (B : Fin copies.length → MBQCCopyReplay)
    (hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
    (r : ℕ) (i : Fin copies.length) (row : Fin copies[i].1)
    (hAt : mbqcCopyAtRound (copies.map Prod.fst) r = (i.val,row.val)) :
    (placedRecords bank (jobs copies B))[(copies.map MBQCDimensions.edgeRounds).sum+r]? =
      some (remapRecord (bank i) (some ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradePorts
        row ⟨copies[i].2-1,by have := hCols i; omega⟩).step,
        (MBQCNativeTerminal.packet (fun j : Fin copies[i].1 => (B i).outputKey copies[i].2 j.val) row,[]))) := by
  let edges := List.ofFn (fun i => (localEdge copies B i).map (remapRecord (bank i)))
  let terms := List.ofFn (fun i => (localTerminal copies B i).map (remapRecord (bank i)))
  have hESizes : edges.map List.length = copies.map MBQCDimensions.edgeRounds :=
    blockSizes copies _ _ (fun i => (List.length_map _).trans (edge_size copies B i))
  have hSize : edges.flatten.length = (copies.map MBQCDimensions.edgeRounds).sum := by rw [List.length_flatten,hESizes]
  have hTSizes : terms.map List.length = copies.map Prod.fst :=
    blockSizes copies _ _ (fun i => (List.length_map _).trans (terminal_size copies B hCols i))
  rw [placedRecords_split]
  change (edges.flatten ++ terms.flatten)[(copies.map MBQCDimensions.edgeRounds).sum+r]? = _
  rw [← hSize,List.getElem?_append_right (by omega),show edges.flatten.length+r-edges.flatten.length = r by omega,
    flatten_at terms r i.val row.val (by simp [terms]) (by rwa [hTSizes])]
  have hRow : (List.finRange copies[i].1)[row.val]? = some row := by
    rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
    rfl
  simp only [terms,List.getElem_ofFn,localTerminal,dif_pos (hCols i),MBQCRecordedCopy.terminalRecords,
    List.getElem?_map,hRow,Option.map_some]
  rfl

end

end QSampVerif.MBQCSharedRecords
