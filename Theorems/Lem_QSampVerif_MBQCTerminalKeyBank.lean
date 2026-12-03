import Theorems.Lem_QSampVerif_MBQCTerminalDispatch
import Theorems.Lem_QSampVerif_VerifierPrefixView

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

/-- The chronological private key record of a terminal slot, computed
from the same transcript prefix that was available when it was sent. -/
def mbqcTerminalKeyAt (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (slot : ℕ) : Str :=
  let address := mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot
  let c := copies.getD address.1 ⟨⟨0,0,0,0,0⟩,.trap false⟩
  let old := (c.layout.replay c.choice keys maskTape V x (tr.take (first+slot))).outputKey c.layout.columns address.2
  [decide (old.1 = 1),decide (downgradePhase old.1 old.2 = 1)]

/-- Replay all terminal rounds and extract only the private Pauli keys.
The records are in the chronological output order used for the next stage. -/
theorem mbqcTerminalKeyBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (modes : List Str),
      let sizes := copies.map MBQCVerifierCopy.terminalRounds
      (∀ c ∈ copies, c.layout.firstRound+c.rounds ≤ first ∧ c.layout.firstVertex+c.layout.columns*c.layout.rows ≤ keys.length) →
      first+sizes.sum ≤ tr.length →
      f (tup [mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes,unary sizes.sum]) =
        tup ((List.range sizes.sum).map (mbqcTerminalKeyAt first copies keys maskTape V x tr)) := by
  obtain ⟨record,hRecord,hr⟩ := mbqcTerminalRecord_polytime
  obtain ⟨shorten,hShorten,hs⟩ := verifierPrefixView_polytime
  obtain ⟨extract,hExtract,he⟩ := FiniteStateReadout.bounded_polytime 4 (fun w => [w.getD 2 false,w.getD 3 false])
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let header (j : Fin 6) := field j ∘ pair 0
  have hHeader (j : Fin 6) : PolyTimeComputable (header j) := (hField j).comp (hPair 0)
  let view (w : Str) := shorten (tup [header 0 w ++ pair 1 w,header 4 w])
  have hView : PolyTimeComputable view := hShorten.comp (((hHeader 0).append (hPair 1)).tup2 (hHeader 4))
  let packet (w : Str) := tup [header 0 w,header 1 w,header 2 w,header 3 w,view w,header 5 w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [header 0,header 1,header 2,header 3,view,header 5]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hHeader 0
    · exact hHeader 1
    · exact hHeader 2
    · exact hHeader 3
    · exact hView
    · exact hHeader 5
  let cell := selfDelim ∘ extract ∘ record ∘ packet
  have hCell : PolyTimeComputable cell := StringTransducers.selfDelim_polytime.comp (hExtract.comp (hRecord.comp hPacket))
  obtain ⟨f,hf,h⟩ := NativeTemplateStream.indexedRows_polytime hCell
  refine ⟨f,hf,?_⟩
  intro first copies keys maskTape V x tape tr modes sizes hCopies hFull
  let encoded := mbqcSweepInput first copies keys maskTape (V.view x tape tr) modes
  have hRow (slot : ℕ) (hSlot : slot < sizes.sum) :
      cell (tup [encoded,unary slot]) = selfDelim (mbqcTerminalKeyAt first copies keys maskTape V x tr slot) := by
    let w := tup [encoded,unary slot]
    let past := tr.take (first+slot)
    let a : Fin 6 → Str := ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (keys.map word),
      maskTape,V.view x tape tr,tup modes]
    have hA (j : Fin 6) : header j w = a j := by
      change field j (pair 0 w) = _
      rw [show pair 0 w = encoded from hP 0 ![encoded,unary slot]]
      exact hF j a
    have hClock : pair 1 w = unary slot := hP 1 ![encoded,unary slot]
    have hViewEq : view w = V.view x tape past := by
      change shorten (tup [header 0 w ++ pair 1 w,header 4 w]) = _
      rw [show header 0 w = unary first from hA 0,show header 4 w = V.view x tape tr from hA 4,hClock,
        show unary first ++ unary slot = unary (first+slot) from (List.replicate_add first slot true).symm,hs]
    have hPacketEq : packet w = mbqcSweepInput first copies keys maskTape (V.view x tape past) modes := by
      dsimp only [packet]
      rw [hA 0,hA 1,hA 2,hA 3,hViewEq,hA 5]
      rfl
    obtain ⟨j,hIdx,hRow⟩ := mbqcCopyAtRound_within hSlot
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let row := (mbqcCopyAtRound sizes slot).2
    let p := copies[i]
    have hRowSize : row < p.terminalRounds := by
      change (mbqcCopyAtRound sizes slot).2 < (copies.map MBQCVerifierCopy.terminalRounds)[j.val]'j.isLt at hRow
      rwa [List.getElem_map] at hRow
    have hCols : 0 < p.layout.columns := by
      by_contra! hf
      simp [MBQCVerifierCopy.terminalRounds,show p.layout.columns = 0 by omega] at hRowSize
    have hR : row < p.layout.rows := by simpa only [MBQCVerifierCopy.terminalRounds,if_pos hCols] using hRowSize
    have hp : p ∈ copies := List.getElem_mem i.isLt
    have hPast : past.length = first+slot := by
      simp only [past,List.length_take]
      exact Nat.min_eq_left (by omega)
    have hAddress : mbqcCopyAtRound sizes (past.length-first) = (i.val,row) := by
      rw [hPast,Nat.add_sub_cancel_left]
      exact Prod.ext hIdx rfl
    have hRead := hr first copies keys maskTape V x tape past modes i row (by omega) hAddress hCols hR
      (hCopies p hp).1 (hCopies p hp).2
    change selfDelim (extract (record (packet w))) = _
    rw [hPacketEq,hRead]
    let k := (p.layout.replay p.choice keys maskTape V x past).outputKey p.layout.columns row
    let command := List.ofFn ((QAlgorithms.bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2)))
    let keyBits := [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)]
    change selfDelim (extract (command ++ keyBits)) = _
    have hLen : command.length = 2 := List.length_ofFn
    rw [he _ (by simp [hLen,keyBits]),show (command ++ keyBits).getD 2 false = keyBits.getD 0 false by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLen,List.getD_eq_getElem?_getD],
      show (command ++ keyBits).getD 3 false = keyBits.getD 1 false by
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLen,List.getD_eq_getElem?_getD]]
    have hGet : copies.getD (mbqcCopyAtRound sizes slot).1 ⟨⟨0,0,0,0,0⟩,.trap false⟩ = p := by
      rw [hIdx,List.getD_eq_getElem _ _ i.isLt]
      rfl
    have hBank : mbqcTerminalKeyAt first copies keys maskTape V x tr slot = keyBits := by
      simp only [mbqcTerminalKeyAt]
      rw [show copies.getD (mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) slot).1
        ⟨⟨0,0,0,0,0⟩,.trap false⟩ = p from hGet]
    rw [hBank]
    rfl
  rw [h,List.flatMap_congr (fun slot hm => hRow slot (List.mem_range.mp hm))]
  simp only [tup,List.flatMap_map]

private theorem mbqcCopyAtRound_at {sizes : List ℕ} (i : ℕ) (hi : i < sizes.length) (r : ℕ) (hR : r < sizes[i]) :
    mbqcCopyAtRound sizes ((sizes.take i).sum+r) = (i,r) := by
  induction sizes generalizing i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      change r < n at hR
      simp only [List.take_zero,List.sum_nil,zero_add]
      rw [mbqcCopyAtRound,if_pos hR]
    | succ i =>
      have hi' : i < ns.length := by simpa using hi
      have hR' : r < ns[i] := hR
      change mbqcCopyAtRound (n::ns) (n+(ns.take i).sum+r) = (i+1,r)
      have hN : ¬ n+(ns.take i).sum+r < n := by omega
      rw [mbqcCopyAtRound,if_neg hN,show n+(ns.take i).sum+r-n = (ns.take i).sum+r by omega,ih i hi' hR']

/-- Translate a copy and terminal row into its index in the chronological
Pauli bank. The same row is used by the output-wire placement. -/
def mbqcTerminalKeyIndex (copies : List MBQCVerifierCopy) (i r : ℕ) : ℕ :=
  (((copies.map MBQCVerifierCopy.terminalRounds).take i).sum)+r

theorem mbqcTerminalKeyAt_copy (first : ℕ) (copies : List MBQCVerifierCopy) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (i : Fin copies.length) (row : ℕ) (hRow : row < copies[i].terminalRounds) :
    let j := mbqcTerminalKeyIndex copies i.val row
    let p := copies[i]
    let k := (p.layout.replay p.choice keys maskTape V x (tr.take (first+j))).outputKey p.layout.columns row
    mbqcTerminalKeyAt first copies keys maskTape V x tr j = [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  intro j p k
  let sizes := copies.map MBQCVerifierCopy.terminalRounds
  have hi : i.val < sizes.length := by simpa only [sizes,List.length_map] using i.isLt
  have hFit : row < sizes[i.val] := by
    change row < (copies.map MBQCVerifierCopy.terminalRounds)[i.val]
    rw [List.getElem_map]
    exact hRow
  have hAt : mbqcCopyAtRound sizes j = (i.val,row) := mbqcCopyAtRound_at i.val hi row hFit
  change mbqcTerminalKeyAt first copies keys maskTape V x tr j = _
  unfold mbqcTerminalKeyAt
  rw [show mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) j = (i.val,row) from hAt]
  simp only [List.getD_eq_getElem _ _ i.isLt]
  rfl

end QSampVerif
