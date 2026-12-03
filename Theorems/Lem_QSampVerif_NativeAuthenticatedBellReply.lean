import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram
import Theorems.Lem_QSampVerif_NativePacketReportRequest

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection PauliBinary TriorthogonalCCZ
  HonestSourceEval UnaryTupleArithmetic

/-- A Bell label is available only after both authenticated packet reads
pass. The verifier preserves the X/Z order in the accepted label. -/
def nativeBellLabelCode : Option BellLabel → Str
  | none => [false]
  | some (x,z) => [true,x,z]

private theorem pairReportDecode_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (raw : Report v × Report v),
      f (tup [nativeTrapReadoutRequest v .x π p raw.1,nativeTrapReadoutRequest v .z π q raw.2]) =
        nativeBellLabelCode (do
          let x ← MeasurementBasis.decode .x v π p raw.1
          let z ← MeasurementBasis.decode .z v π q raw.2
          return (x,z)) := by
  obtain ⟨decode,hDecode,hd⟩ := nativeTrapReportFromPermutation_polytime
  let pack (w : Str) : Str :=
    if w.length = 4 && w.getD 0 false && w.getD 2 false then [true,w.getD 1 false,w.getD 3 false] else [false]
  obtain ⟨combine,hCombine,hc⟩ := FiniteStateReadout.bounded_polytime 4 pack
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let a := decode ∘ field 0
  let b := decode ∘ field 1
  refine ⟨fun w => combine (a w ++ b w),hCombine.comp ((hDecode.comp (hField 0)).append (hDecode.comp (hField 1))),?_⟩
  intro v π p q raw
  let x := nativeTrapReadoutRequest v .x π p raw.1
  let z := nativeTrapReadoutRequest v .z π q raw.2
  let w := tup [x,z]
  let xVal := MeasurementBasis.decode .x v π p raw.1
  let zVal := MeasurementBasis.decode .z v π q raw.2
  have hx : a w = encOptBool xVal := (congrArg decode (hF 0 ![x,z])).trans (hd v .x π p raw.1)
  have hz : b w = encOptBool zVal := (congrArg decode (hF 1 ![x,z])).trans (hd v .z π q raw.2)
  change combine (a w ++ b w) = nativeBellLabelCode (do let x ← xVal; let z ← zVal; return (x,z))
  rw [hx,hz,hc _ (by cases xVal <;> cases zVal <;> simp [encOptBool])]
  cases xVal <;> cases zVal <;> rfl

private theorem bellReadAddressPair_disjoint {pairs : ℕ} {i k : Fin pairs} (h : i ≠ k) (a b : Fin 2) :
    bellReadAddressPair i a ≠ bellReadAddressPair k b :=
  fun e => h (congrArg Prod.fst (finProdFinEquiv.injective e))

private theorem bellReadWordKeys_away {v pairs : ℕ} (ls : List (Fin pairs)) (keys : RegisterKeys v (pairs*2))
    (i : Fin pairs) (hi : i ∉ ls) (a : Fin 2) :
    runAddressedCnotKeys bellReadAddressPair ls keys (bellReadAddressPair i a) = keys (bellReadAddressPair i a) := by
  induction ls generalizing keys with
  | nil => rfl
  | cons k ls ih =>
    have hk : i ≠ k := fun e => hi (List.mem_cons.mpr (Or.inl e))
    have ht : i ∉ ls := fun e => hi (List.mem_cons_of_mem _ e)
    change runAddressedCnotKeys bellReadAddressPair ls (registerCNOTKeys (bellReadAddressPair k) keys)
      (bellReadAddressPair i a) = _
    rw [ih _ ht]
    exact nativeRegisterCNOTKey_other (bellReadAddressPair k) keys _
      (bellReadAddressPair_disjoint hk a 0) (bellReadAddressPair_disjoint hk a 1)

private theorem bellReadWordKeys_pair {v pairs : ℕ} (ls : List (Fin pairs)) (hls : ls.Nodup)
    (keys : RegisterKeys v (pairs*2)) (i : Fin pairs) (hi : i ∈ ls) :
    let next := runAddressedCnotKeys bellReadAddressPair ls keys
    (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) =
      cnotPadUpdate (keys (bellReadAddressPair i 0)) (keys (bellReadAddressPair i 1)) := by
  induction ls generalizing keys with
  | nil => exact (List.not_mem_nil hi).elim
  | cons k ls ih =>
    let updated := registerCNOTKeys (bellReadAddressPair k) keys
    let next := runAddressedCnotKeys bellReadAddressPair ls updated
    change (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) = _
    obtain ⟨hAbsent,hTail⟩ := List.nodup_cons.mp hls
    rcases List.mem_cons.mp hi with rfl | hm
    · change (runAddressedCnotKeys bellReadAddressPair ls updated (bellReadAddressPair i 0),
        runAddressedCnotKeys bellReadAddressPair ls updated (bellReadAddressPair i 1)) = _
      rw [bellReadWordKeys_away _ _ _ hAbsent,bellReadWordKeys_away _ _ _ hAbsent]
      change (registerCNOTKeys (bellReadAddressPair i) keys (bellReadAddressPair i 0),
        registerCNOTKeys (bellReadAddressPair i) keys (bellReadAddressPair i 1)) = _
      rw [nativeRegisterCNOTKey_control,nativeRegisterCNOTKey_target]
      rfl
    · have hk : i ≠ k := fun e => hAbsent (e ▸ hm)
      have hSame (a : Fin 2) : updated (bellReadAddressPair i a) = keys (bellReadAddressPair i a) :=
        nativeRegisterCNOTKey_other (bellReadAddressPair k) keys _
          (bellReadAddressPair_disjoint hk a 0) (bellReadAddressPair_disjoint hk a 1)
      exact (ih hTail updated hm).trans (by rw [hSame 0,hSame 1])

def nativeBellRawPair {v pairs : ℕ} (raw : Qubits ((pairs*2)*(3*7^v))) (i : Fin pairs) : BellRecord v :=
  (nativeRawPacket raw (bellReadAddressPair i 0),nativeRawPacket raw (bellReadAddressPair i 1))

private theorem nativeBellReplyPair_polytime {pairs : ℕ} (i : Fin pairs) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (pairs*2))
        (raw : Qubits ((pairs*2)*(3*7^v))) (padding : Str),
        let p := keys (bellReadAddressPair i 0)
        let q := keys (bellReadAddressPair i 1)
        let next := runAddressedCnotKeys bellReadAddressPair (List.finRange pairs) keys
        f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys next,List.ofFn raw ++ padding]) =
          nativeBellLabelCode (decodeBell v π p q (nativeBellRawPair raw i)) := by
  obtain ⟨emitX,hx,hX⟩ := nativePacketReportRequest_polytime (bellReadAddressPair i 0) (bellReadAddressPair i 0) .x
  obtain ⟨emitZ,hz,hZ⟩ := nativePacketReportRequest_polytime (bellReadAddressPair i 1) (bellReadAddressPair i 1) .z
  obtain ⟨decode,hDecode,hd⟩ := pairReportDecode_polytime
  refine ⟨fun w => decode (tup [emitX w,emitZ w]),hDecode.comp (hx.tup2 hz),?_⟩
  intro v π keys raw padding p q next
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let w := tup [unary (7^v),perm,nativePacketKeys next,List.ofFn raw ++ padding]
  have hK : (next (bellReadAddressPair i 0),next (bellReadAddressPair i 1)) = cnotPadUpdate p q :=
    bellReadWordKeys_pair (List.finRange pairs) (List.nodup_finRange pairs) keys i (List.mem_finRange i)
  change decode (tup [emitX w,emitZ w]) = _
  rw [show emitX w = _ from hX π next raw padding,show emitZ w = _ from hZ π next raw padding]
  refine (hd π (next (bellReadAddressPair i 0)) (next (bellReadAddressPair i 1)) (nativeBellRawPair raw i)).trans ?_
  have h0 := congrArg Prod.fst hK
  have h1 := congrArg Prod.snd hK
  change nativeBellLabelCode (do
    let x ← MeasurementBasis.decode .x v π (next (bellReadAddressPair i 0)) (nativeBellRawPair raw i).1
    let z ← MeasurementBasis.decode .z v π (next (bellReadAddressPair i 1)) (nativeBellRawPair raw i).2
    return (x,z)) = _
  change next (bellReadAddressPair i 0) = (cnotPadUpdate p q).1 at h0
  change next (bellReadAddressPair i 1) = (cnotPadUpdate p q).2 at h1
  rw [h0,h1]
  rfl

/-- Each original X/Z pair is decoded with its actual input pads. All
individual rejection flags are retained for the adaptive verifier. -/
theorem nativeBellReadReply_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (pairs*2))
      (raw : Qubits ((pairs*2)*(3*7^v))) (padding : Str),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,List.ofFn raw ++ padding]) =
        tup (List.ofFn fun i : Fin pairs => nativeBellLabelCode (decodeBell v π
          (keys (bellReadAddressPair i 0)) (keys (bellReadAddressPair i 1)) (nativeBellRawPair raw i))) := by
  obtain ⟨update,hUpdate,hu⟩ := nativePacketCNOTWordKeys_polytime ((List.finRange pairs).map bellReadAddressPair)
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose record hRecord hR using (fun i : Fin pairs => nativeBellReplyPair_polytime i)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let put := selfDelim ∘ field 0
  let bank (w : Str) := update (tup [width (put w),field 2 w])
  have hBank : PolyTimeComputable bank := hUpdate.comp
    ((hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))).tup2 (hField 2))
  let fs := [field 0,field 1,bank,field 3]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hBank
    · exact hField 3
  let rows (w : Str) := tup ((List.ofFn record).map fun f => f w)
  have hRows : PolyTimeComputable rows := by
    apply tuple_polytime
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact hRecord i
  refine ⟨rows ∘ args,hRows.comp hArgs,?_⟩
  intro v π keys raw padding
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let bits := List.ofFn raw ++ padding
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKeys keys,bits]
  let w := tup (List.ofFn a)
  let next := runAddressedCnotKeys bellReadAddressPair (List.finRange pairs) keys
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hPut' : put w = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (field 0 w) = _
    rw [hA]
    simp [input,tup,a]
  have hB : bank w = nativePacketKeys next := by
    change update (tup [width (put w),field 2 w]) = _
    rw [hPut',hw,hA]
    refine (hu keys).trans (congrArg nativePacketKeys ?_)
    simp only [next,runAddressedCnotKeys,List.foldl_map,id_eq]
  have hArgs' : args w = tup [unary (7^v),perm,nativePacketKeys next,bits] := by
    change tup [field 0 w,field 1 w,bank w,field 3 w] = _
    rw [hA,hA,hA,hB]
    rfl
  change tup ((List.ofFn record).map fun f => f (args w)) = _
  rw [hArgs',List.map_ofFn]
  apply congrArg (tup ∘ List.ofFn)
  funext i
  exact hR i π keys raw padding

/-- The aggregate Bell check succeeds precisely when each original pair
has an authenticated X/Z result. -/
theorem nativeBellLabelTableAccepted_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ labels : Fin pairs → Option BellLabel,
      f (tup (List.ofFn fun i => nativeBellLabelCode (labels i))) = [decide (∀ i, (labels i).isSome)] := by
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 3 (fun w : Str => [w.getD 0 false])
  obtain ⟨flags,hFlags,hs⟩ := StackMachineComposition.TupleMap.map_polytime hFlag
  let accept (w : Str) := [w.foldl Bool.and true]
  have hAccept : PolyTimeComputable accept := FiniteStateReadout.polytime Bool.and (fun b => [b]) true
  refine ⟨accept ∘ flags,hAccept.comp hFlags,?_⟩
  intro labels
  have hAt (b : Option BellLabel) : flag (nativeBellLabelCode b) = [b.isSome] := by
    rw [hf _ (by cases b <;> simp [nativeBellLabelCode])]
    cases b <;> rfl
  have hFlags' : flags (tup (List.ofFn fun i => nativeBellLabelCode (labels i))) =
      List.ofFn fun i => (labels i).isSome := by
    rw [hs,List.ofFn_eq_map,List.flatMap_map]
    simp only [hAt,List.ofFn_eq_map,← List.map_eq_flatMap]
  have hFold (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => simp
    | cons a w ih => simp [ih,Bool.and_assoc]
  change accept (flags (tup (List.ofFn fun i => nativeBellLabelCode (labels i)))) = _
  rw [hFlags']
  change [((List.ofFn fun i => (labels i).isSome).foldl Bool.and true)] = _
  simp only [hFold,Bool.true_and]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i

end QSampVerif
