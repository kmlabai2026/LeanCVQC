import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms.Complexity UnaryTupleArithmetic

/-- Decode only the ciphertext prefix of the first measured report. On a short
adversarial report all available bits are passed to the original decryption. -/
def firstCiphertext (S : QFHEScheme) (ek code ct raw : Str) : Str :=
  raw.take (S.eval ek code ct).outW.length

def decodeFirstReport (S : QFHEScheme) (sk ek code ct raw : Str) : Str :=
  S.dec sk (firstCiphertext S ek code ct raw)

theorem firstCiphertext_short (S : QFHEScheme) (ek code ct raw : Str)
    (h : raw.length ≤ (S.eval ek code ct).outW.length) :
    firstCiphertext S ek code ct raw = raw :=
  List.take_of_length_le h

theorem firstCiphertext_length (S : QFHEScheme) (ek code ct raw : Str) :
    (firstCiphertext S ek code ct raw).length = min (S.eval ek code ct).outW.length raw.length := by
  simp [firstCiphertext]

theorem firstCiphertext_range (S : QFHEScheme) (ek code ct word : Str) :
    (∃ raw, firstCiphertext S ek code ct raw = word) ↔ word.length ≤ (S.eval ek code ct).outW.length := by
  constructor
  · rintro ⟨raw, rfl⟩
    rw [firstCiphertext_length]
    exact Nat.min_le_left _ _
  · intro h
    exact ⟨word, firstCiphertext_short S ek code ct word h⟩

theorem decodeFirstReport_honest (S : QFHEScheme) (sk ek code ct : Str) (reports : ℕ)
    (h : (S.eval ek code ct).outW.length ≤ reports) (p : Fin (S.eval ek code ct).N → Bool) :
    decodeFirstReport S sk ek code ct
      (List.ofFn (fun i : Fin reports => ((S.eval ek code ct).outW[i.val]?.map p).getD false)) =
      S.dec sk ((S.eval ek code ct).outW.map p) := by
  unfold decodeFirstReport firstCiphertext
  rw [take_report _ reports h]

private def readField : Str → Str × Str
  | true :: bit :: rest => let p := readField rest; (bit :: p.1, p.2)
  | false :: rest => ([], rest)
  | _ => ([], [])

private theorem readField_selfDelim (s tail : Str) : readField (selfDelim s ++ tail) = (s, tail) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (b :: (readField (selfDelim s ++ tail)).1, (readField (selfDelim s ++ tail)).2) = _
    rw [ih]

/-- Read the ciphertext field of the first message the verifier itself sent. -/
def packetCiphertext (msg : Str) : Str := (readField (readField msg).2).1

/-- Read the evaluation key alongside that ciphertext. -/
def packetEvaluationKey (msg : Str) : Str := (readField msg).1

@[simp] theorem packetCiphertext_tup (ek ct : Str) : packetCiphertext (tup [ek, ct]) = ct := by
  change (readField (readField (selfDelim ek ++ (selfDelim ct ++ []))).2).1 = ct
  rw [readField_selfDelim, readField_selfDelim]

@[simp] theorem packetEvaluationKey_tup (ek ct : Str) : packetEvaluationKey (tup [ek, ct]) = ek := by
  change (readField (selfDelim ek ++ (selfDelim ct ++ []))).1 = ek
  rw [readField_selfDelim]

/-- A transcript-based verifier can recover its own ciphertext from the first
message and then apply the same total report decoder. -/
def decodeFirstReply (S : QFHEScheme) (sk code msg raw : Str) : Str :=
  decodeFirstReport S sk (packetEvaluationKey msg) code (packetCiphertext msg) raw

@[simp] theorem decodeFirstReply_tup (S : QFHEScheme) (sk ek code ct raw : Str) :
    decodeFirstReply S sk code (tup [ek, ct]) raw = decodeFirstReport S sk ek code ct raw := by
  simp [decodeFirstReply]

/-- Fix the evaluated circuit across both uses of the first response. -/
def sourceFirstDecoder (code : Str) (S : QFHEScheme) (sk _plaintext msg raw : Str) : Str :=
  decodeFirstReply S sk code msg raw

private theorem unaryLength_polytime : PolyTimeComputable (fun w : Str => unary w.length) := by
  let count := StringTransducers.rewriteBits [] [] (fun _ => [true])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  have h (w : Str) : count w = unary w.length := by
    induction w with
    | nil => rfl
    | cons _ w ih =>
      change true :: count w = List.replicate (w.length + 1) true
      rw [ih, List.replicate_succ]
      rfl
  simpa only [show count = fun w => unary w.length from funext h] using hCount

/-- A unary length and an arbitrary payload suffice to return its prefix in
polynomial time, including when the payload is shorter than requested. -/
theorem takePrefix_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n (raw : Str), f (tup [unary n, raw]) = raw.take n := by
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨select, hSelect, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := TicketWordAssembly.affineField 1 0
  have hClose : PolyTimeComputable close := TicketWordAssembly.affineField_polytime 1 0
  let row := fun w => select (close (field 1 w) ++ field 0 w)
  have hRow : PolyTimeComputable row := hSelect.comp ((hClose.comp (hField 1)).append (hField 0))
  obtain ⟨emit, hEmit, he⟩ := NativeTemplateStream.indexedRows_polytime hRow
  obtain ⟨clip, hClip, hc⟩ := min (argument (0 : Fin 2)) (argument 1)
  let pack := StringTransducers.rewriteBits [] [] (fun b => selfDelim [b])
  have hPack : PolyTimeComputable pack := StringTransducers.rewriteBits_polytime ..
  let len := fun w => unary (field 1 w).length
  have hL : PolyTimeComputable len := unaryLength_polytime.comp (hField 1)
  let capped := fun w => clip (tup [field 0 w, len w])
  have hCapped : PolyTimeComputable capped := hClip.comp ((hField 0).tup2 hL)
  refine ⟨fun w => emit (tup [pack (field 1 w), capped w]),
    hEmit.comp ((hPack.comp (hField 1)).tup2 hCapped), ?_⟩
  intro n raw
  let w := tup [unary n, raw]
  have hw : w = tup (List.ofFn (![unary n, raw] : Fin 2 → Str)) := rfl
  have hn : field 0 w = unary n := by rw [hw, hF]; rfl
  have hp : field 1 w = raw := by rw [hw, hF]; rfl
  have hClipped : capped w = unary (Min.min n raw.length) := by
    change clip (tup [field 0 w, unary (field 1 w).length]) = _
    rw [hn, hp]
    exact hc ![n, raw.length]
  have hPacked : pack raw = tup (raw.map fun b => [b]) := by
    simp [pack, StringTransducers.rewriteBits, tup, List.flatMap_map]
  change emit (tup [pack (field 1 w), capped w]) = _
  rw [hp, hClipped, hPacked, he]
  let bits := raw.map fun b => [b]
  have hRowSpec (i : ℕ) (hi : i < raw.length) : row (tup [tup bits, unary i]) = [raw[i]] := by
    let v := tup [tup bits, unary i]
    have hv : v = tup (List.ofFn (![tup bits, unary i] : Fin 2 → Str)) := rfl
    have hIdx : close (field 1 v) = encNat i := by rw [hv, hF]; simp [close, TicketWordAssembly.affineField_spec]
    have hStr : field 0 v = tup bits := by rw [hv, hF]; rfl
    change select (close (field 1 v) ++ field 0 v) = _
    rw [hIdx, hStr]
    have hi' : i < bits.length := by simpa [bits] using hi
    have hLen : (bits.take i).length = i := by simp [Nat.min_eq_left hi'.le]
    have hSplit : bits = bits.take i ++ bits[i] :: bits.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
    conv_lhs => rw [hSplit]
    have hSpec := hs (bits.take i) bits[i] (tup (bits.drop (i + 1)))
    rw [hLen, List.append_assoc] at hSpec
    simpa only [tup, List.flatMap_append, List.flatMap_cons, bits, List.getElem_map] using hSpec
  have hLoop := List.flatMap_congr (l := List.range (Min.min n raw.length))
    (f := fun i => row (tup [tup bits, unary i])) (g := fun i => [raw.getD i false]) (by
      intro i hi
      have hLt := (List.mem_range.mp hi).trans_le (Nat.min_le_right n raw.length)
      rw [hRowSpec i hLt, List.getD_eq_getElem _ _ hLt])
  change (List.range (Min.min n raw.length)).flatMap (fun i => row (tup [tup bits, unary i])) = _
  rw [hLoop]
  have hMap : (List.range (Min.min n raw.length)).flatMap (fun i => [raw.getD i false]) =
      (List.range (Min.min n raw.length)).map (fun i => raw.getD i false) := by
    simpa only [List.flatMap_map, Function.comp_apply] using
      List.flatMap_singleton' ((List.range (Min.min n raw.length)).map (fun i => raw.getD i false))
  rw [hMap]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hLt : i < raw.length := (by simpa using hj : i < Min.min n raw.length).trans_le (Nat.min_le_right _ _)
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem _ _ hLt]

/-- Implement the report length selection from the public Eval encoding and
apply decryption to the prefix. The specification covers every raw reply. -/
theorem decodeFirstReport_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ sk ek code ct raw,
      f (tup [sk, ek, code, ct, raw]) = decodeFirstReport S sk ek code ct raw := by
  obtain ⟨_, _, _, _, _, _, ⟨eval, hEval, he⟩, ⟨dec, hDec, hd⟩, _⟩ := hS
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  obtain ⟨outputs, hOut, ho⟩ := tupField_polytime (n := 3) 2
  obtain ⟨count, hCount, hc⟩ := NativeProgramEncoding.count_rows_polytime
  obtain ⟨take, hTake, ht⟩ := takePrefix_polytime
  let evalArgs := fun w => tup [field 1 w, field 2 w, field 3 w]
  have hEvalArgs : PolyTimeComputable evalArgs := by
    apply tuple_polytime [field 1, field 2, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl <;> apply hField
  let length := fun w => count (outputs (eval (evalArgs w)))
  have hLen := hCount.comp (hOut.comp (hEval.comp hEvalArgs))
  let limit := fun w => take (tup [length w, field 4 w])
  have hLimit := hTake.comp (hLen.tup2 (hField 4))
  refine ⟨fun w => dec (tup [field 0 w, limit w]), hDec.comp ((hField 0).tup2 hLimit), ?_⟩
  intro sk ek code ct raw
  let w := tup [sk, ek, code, ct, raw]
  let E := S.eval ek code ct
  have hw : w = tup (List.ofFn (![sk, ek, code, ct, raw] : Fin 5 → Str)) := rfl
  have ha : evalArgs w = tup [ek, code, ct] := by simp only [evalArgs, hw, hF]; rfl
  have hSecret : field 0 w = sk := by rw [hw, hF]; rfl
  have hRaw : field 4 w = raw := by rw [hw, hF]; rfl
  have hOutputs : outputs E.encode = wireList E.outW := by
    exact ho (![unary E.N, encCirc E.circ, wireList E.outW] : Fin 3 → Str)
  have hLength : length w = unary E.outW.length := by
    change count (outputs (eval (evalArgs w))) = _
    rw [ha, show eval (tup [ek, code, ct]) = E.encode from he .., hOutputs, wireList, hc, List.length_map]
  have hPrefix : limit w = firstCiphertext S ek code ct raw := by
    change take (tup [length w, field 4 w]) = _
    rw [hLength, hRaw, ht]
    rfl
  change dec (tup [field 0 w, limit w]) = _
  rw [hSecret, hPrefix, hd]
  rfl

/-- The transcript wrapper is polynomial time on the verifier's literal first
message and every raw report it may receive. -/
theorem decodeFirstReply_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ sk code ek ct raw,
      f (tup [sk, code, tup [ek, ct], raw]) = decodeFirstReply S sk code (tup [ek, ct]) raw := by
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReport_polytime hS
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  choose packet hPacket hP using (fun i : Fin 2 => tupField_polytime i)
  let evalKey := packet 0 ∘ field 2
  let cipher := packet 1 ∘ field 2
  let packed := fun w => tup [field 0 w, evalKey w, field 1 w, cipher w, field 3 w]
  have hPacked : PolyTimeComputable packed := by
    apply tuple_polytime [field 0, evalKey, field 1, cipher, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact (hPacket 0).comp (hField 2)
    · exact hField 1
    · exact (hPacket 1).comp (hField 2)
    · exact hField 3
  refine ⟨decode ∘ packed, hDecode.comp hPacked, ?_⟩
  intro sk code ek ct raw
  let msg := tup [ek, ct]
  let w := tup [sk, code, msg, raw]
  have hMsg : msg = tup (List.ofFn (![ek, ct] : Fin 2 → Str)) := rfl
  have hw : w = tup (List.ofFn (![sk, code, msg, raw] : Fin 4 → Str)) := rfl
  have hPack : packed w = tup [sk, ek, code, ct, raw] := by
    simp only [packed, evalKey, cipher, Function.comp_apply, hw, hF]
    change tup [sk, packet 0 msg, code, packet 1 msg, raw] = _
    rw [hMsg, hP, hP]
    rfl
  change decode (packed w) = _
  rw [hPack, hd, decodeFirstReply_tup]

end QSampVerif.HonestSourceEval
