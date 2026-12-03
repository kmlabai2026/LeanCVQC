import Theorems.Lem_QSampVerif_NativeAuthenticatedReplyGuard
import Theorems.Lem_QSampVerif_CCZNativeUsePacketRows

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval TriorthogonalCCZ

/-- The verifier keeps the decoded control bit private and uses its XOR
with the original hidden order for the public gadget member selection. -/
def nativeCCZControlCode (order : Bool) : Option Bool → Str
  | none => [false]
  | some c => [true,c,xor c order]

private theorem nativeCCZControlCode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (order : Bool) (bit : Option Bool), f ([order] ++ encOptBool bit) = nativeCCZControlCode order bit := by
  let read (w : Str) :=
    if w.getD 1 false then
      let c := w.getD 2 false
      [true,c,xor c (w.getD 0 false)]
    else [false]
  obtain ⟨f,hf,h⟩ := FiniteStateReadout.bounded_polytime 3 read
  refine ⟨f,hf,?_⟩
  intro order bit
  rw [h _ (by cases bit <;> simp [encOptBool])]
  cases bit <;> rfl

/-- An original direct control reply contributes both chronological bits
only after the strict decoder accepts the full physical read. -/
theorem nativeCCZControlReadPatch_polytime (B : MeasurementBasis) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (order : Bool) (key : Pad (Positions v)) (raw : Str),
      f (tup [[order],tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]]) =
        if 3*7^v ≤ raw.length then
          nativeCCZControlCode order (B.decode v π key
            (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨decode,hDecode,hd⟩ := nativeDirectPacketReply_polytime B
  obtain ⟨encode,hEncode,he⟩ := nativeCCZControlCode_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  refine ⟨fun w => encode (pair 0 w ++ decode (pair 1 w)),hEncode.comp ((hPair 0).append (hDecode.comp (hPair 1))),?_⟩
  intro v π order key raw
  let args := tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,raw]
  let w := tup [[order],args]
  have h0 : pair 0 w = [order] := hP 0 ![[order],args]
  have h1 : pair 1 w = args := hP 1 ![[order],args]
  change encode (pair 0 w ++ decode (pair 1 w)) = _
  rw [h0,h1,show decode args = _ from hd π key raw]
  split
  · exact he order _
  · exact he order none

/-- The three controlling reports follow the literal X, Z, Z schedule
of each of the fourteen native uses. -/
def nativeCCZControlReportIndex (i : Fin 3) : Fin 10 := ![1,5,7] i

def nativeCCZControlReportBasis (i : Fin 3) : MeasurementBasis := ![.x,.z,.z] i

theorem nativeCCZControlReportIndex_group (i : Fin 3) :
    cczUseReadGroup (nativeCCZControlReportIndex i) = .direct i := by
  fin_cases i <;> rfl

end QSampVerif
