import Theorems.Lem_QSampVerif_NativeSteaneReadout
import Theorems.Lem_QSampVerif_NativePermutedPauliReport
import Theorems.Lem_QSampVerif_TrapMeasurementTail
import Theorems.Lem_QSampVerif_HonestAuthenticatedHadamard

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic PauliBinary

private theorem binaryZeroCheck_polytime : PolyTimeComputable (fun w : Str => unary ((w.all (!·)).toNat)) := by
  let advance (seen : Bool) (bit : Bool) := seen && !bit
  have h (w : Str) (s : Bool) : w.foldl advance s = (s && w.all (!·)) := by
    induction w generalizing s with
    | nil => simp
    | cons b bs ih => simp [advance,ih,Bool.and_assoc]
  have hEq : (fun w : Str => unary ((w.foldl advance true).toNat)) = (fun w : Str => unary ((w.all (!·)).toNat)) := by
    funext w
    simp [h]
  exact hEq ▸ FiniteStateReadout.polytime advance (fun s => unary s.toNat) true

private theorem wordStr_zeroCheck_iff {n : ℕ} (w : Fin n → ZMod 2) : (wordStr w).all (!·) = true ↔ w = 0 := by
  have hBit : ∀ a : ZMod 2, (!decide (a = 1)) = true ↔ a = 0 := by decide
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact (hBit (w i)).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · rintro rfl b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact (hBit _).mpr rfl

open Classical in
/-- Once the chosen trap bin and data bin are in plaintext order, accept
only zero trap outcomes and run the strict decoder on the data bin. -/
private theorem checkedSteaneDataTrap_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (data traps : Fin (7^v) → ZMod 2),
      f (tup [unary (7^v),wordStr data,wordStr traps]) =
        encOptBool (if traps = 0 then strictDecZ (Steane.checks v) data else none) := by
  obtain ⟨read,hRead,hr⟩ := Steane.strictSteaneReadout_polytime
  obtain ⟨pick,hPick,hk⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let index (w : Str) := unary ((field 2 w).all (!·)).toNat
  have hIndex : PolyTimeComputable index := binaryZeroCheck_polytime.comp (hField 2)
  let bad := StringTransducers.rewriteBits (encOptBool none) [] (fun _ => [])
  have hBad : PolyTimeComputable bad := StringTransducers.rewriteBits_polytime ..
  let good (w : Str) := read (tup [field 0 w,field 1 w])
  have hGood : PolyTimeComputable good := hRead.comp ((hField 0).tup2 (hField 1))
  refine ⟨fun w => pick (tup [index w,tup [bad w,good w]]),hPick.comp (hIndex.tup2 (hBad.tup2 hGood)),?_⟩
  intro v data traps
  let a : Fin 3 → Str := ![unary (7^v),wordStr data,wordStr traps]
  let w := tup (List.ofFn a)
  have hA (i : Fin 3) : field i w = a i := hF i a
  have hBadEq : bad w = encOptBool none := by
    have h : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    simp only [bad,StringTransducers.rewriteBits,h,List.append_nil]
  have hGoodEq : good w = encOptBool (strictDecZ (Steane.checks v) data) := by
    change read (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = unary (7^v) from hA 0,show field 1 w = wordStr data from hA 1]
    exact (hr v data).1
  change pick (tup [index w,tup [bad w,good w]]) = _
  rw [hBadEq,hGoodEq]
  by_cases he : traps = 0
  · have hi : index w = unary 1 := by
      change unary ((field 2 w).all (!·)).toNat = _
      rw [show field 2 w = wordStr traps from hA 2,(wordStr_zeroCheck_iff traps).mpr he]
      rfl
    rw [hi,if_pos he]
    exact hk _ 1 (by change 1 < 2; decide)
  · have hi : index w = unary 0 := by
      change unary ((field 2 w).all (!·)).toNat = _
      have h : (wordStr traps).all (!·) = false := Bool.eq_false_iff.mpr (he ∘ (wordStr_zeroCheck_iff traps).mp)
      rw [show field 2 w = wordStr traps from hA 2,h]
      rfl
    rw [hi,if_neg he]
    exact hk _ 0 (by change 0 < 2; decide)

/-- The original physical report addresses of one logical data or trap bin. -/
def trapBinAddress {v : ℕ} (π : Equiv.Perm (Positions v)) (bin : Fin 3) : Fin (7^v) → Fin (3*7^v) :=
  fun i => finProdFinEquiv (π (bin,i))

private def unpackTrapBin {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) (bin : Fin 3) : Fin (7^v) → ZMod 2 :=
  fun i => (raw + B.flipMask pad) (π (bin,i))

private theorem decodedBin_formula {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) (bin : Fin 3) :
    (fun i => flatTrapReport raw (trapBinAddress π bin i) +
      flatTrapReport (B.flipMask pad) (trapBinAddress π bin i)) = unpackTrapBin B π pad raw bin := by
  funext i
  simp [flatTrapReport,trapBinAddress,unpackTrapBin]

private theorem decode_of_plainBins {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (pad : Pad (Positions v)) (raw : Report v) :
    B.decode v π pad raw = (if unpackTrapBin B π pad raw B.trapSlot = 0
      then strictDecZ (Steane.checks v) (unpackTrapBin B π pad raw 0) else none) := by
  cases B with
  | z =>
    have he : zeroTraps (rawZIndex π pad raw) ↔ unpackTrapBin .z π pad raw 1 = 0 := by
      rw [funext_iff]
      rfl
    simp only [MeasurementBasis.decode,decodeRawZ,he,MeasurementBasis.trapSlot]
    rfl
  | x =>
    have he : plusPart (rawXIndex π pad raw) = unpackTrapBin .x π pad raw 2 := rfl
    simp only [MeasurementBasis.decode,decodeRawX,he,MeasurementBasis.trapSlot]
    exact congrArg (fun d : Decidable (unpackTrapBin .x π pad raw 2 = 0) =>
      @ite (Option Bool) _ d (strictDecZ (Steane.checks v) (unpackTrapBin .x π pad raw 0)) none) (Subsingleton.elim _ _)

/-- Verify the original physical X or Z report. The two selected address
lists come from the same permutation and the mask is the actual pad
component that flips this report's basis. -/
theorem nativeTrapReportReadout_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v (B : MeasurementBasis) (π : Equiv.Perm (Positions v)) (pad : Pad (Positions v)) (raw : Report v),
      f (tup [unary (7^v),wireList (List.ofFn (trapBinAddress π 0)),
        wireList (List.ofFn (trapBinAddress π B.trapSlot)),wordStr (flatTrapReport raw),
        wordStr (flatTrapReport (B.flipMask pad))]) = encOptBool (B.decode v π pad raw) := by
  obtain ⟨unpad,hUnpad,hu⟩ := permutedPauliReport_polytime
  obtain ⟨decode,hDecode,hd⟩ := checkedSteaneDataTrap_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let pieces (i : Fin 5) (w : Str) := tup [field i w,field 3 w,field 4 w,field 0 w]
  have hPieces (i : Fin 5) : PolyTimeComputable (pieces i) := by
    apply tuple_polytime [field i,field 3,field 4,field 0]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let packet (w : Str) := tup [field 0 w,unpad (pieces 1 w),unpad (pieces 2 w)]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [field 0,unpad ∘ pieces 1,unpad ∘ pieces 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hUnpad.comp (hPieces 1)
    · exact hUnpad.comp (hPieces 2)
  refine ⟨decode ∘ packet,hDecode.comp hPacket,?_⟩
  intro v B π pad raw
  let data := trapBinAddress π 0
  let traps := trapBinAddress π B.trapSlot
  let rawWord := wordStr (flatTrapReport raw)
  let maskWord := wordStr (flatTrapReport (B.flipMask pad))
  let a : Fin 5 → Str := ![unary (7^v),wireList (List.ofFn data),wireList (List.ofFn traps),rawWord,maskWord]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  have hBin (i : Fin 5) (bin : Fin 3) (hi : field i w = wireList (List.ofFn (trapBinAddress π bin))) :
      unpad (pieces i w) = wordStr (unpackTrapBin B π pad raw bin) := by
    change unpad (tup [field i w,field 3 w,field 4 w,field 0 w]) = _
    rw [hi,show field 3 w = rawWord from hA 3,show field 4 w = maskWord from hA 4,show field 0 w = unary (7^v) from hA 0]
    exact (hu (trapBinAddress π bin) (flatTrapReport raw) (flatTrapReport (B.flipMask pad))).trans
      (congrArg wordStr (decodedBin_formula B π pad raw bin))
  change decode (tup [field 0 w,unpad (pieces 1 w),unpad (pieces 2 w)]) = _
  rw [show field 0 w = unary (7^v) from hA 0,hBin 1 0 (hA 1),hBin 2 B.trapSlot (hA 2),hd,← decode_of_plainBins]

end QSampVerif.TrapCode
