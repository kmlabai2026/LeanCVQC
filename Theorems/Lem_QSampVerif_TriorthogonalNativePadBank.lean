import Theorems.Lem_QSampVerif_TriorthogonalNativeClifford
import Theorems.Lem_QSampVerif_NativePermutedPauliReport

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

def nativePacketKey {v : ℕ} (key : Pad (Positions v)) : Str :=
  tup [wordStr (flatTrapReport key.x),wordStr (flatTrapReport key.z)]

/-- Packet order and the original physical coordinates of both masks are
preserved in the verifier's private table. -/
def nativePacketKeys {v roles : ℕ} (keys : RegisterKeys v roles) : Str :=
  tup (List.ofFn fun r => nativePacketKey (keys r))

theorem alignedWordSum_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (a b : Fin n → ZMod 2),
      f (tup [unary n,wordStr a,wordStr b]) = wordStr (a+b) := by
  obtain ⟨addWord,hAddWord,ha⟩ := permutedPauliReport_polytime
  obtain ⟨bank,hBank,hb⟩ := NativeRoundSerializer.bankWireList_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let address (w : Str) := bank (tup [empty w,field 0 w])
  have hAddress : PolyTimeComputable address := hBank.comp (hEmpty.tup2 (hField 0))
  let fs := [address,field 1,field 2,field 0]
  refine ⟨fun w => addWord (tup (fs.map fun f => f w)),hAddWord.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hAddress
    · exact hField 1
    · exact hField 2
    · exact hField 0
  intro n a b
  let args : Fin 3 → Str := ![unary n,wordStr a,wordStr b]
  let w := tup (List.ofFn args)
  have hA (j : Fin 3) : field j w = args j := hF j args
  have hAddr : address w = wireList (List.ofFn (id : Fin n → Fin n)) := by
    change bank (tup [empty w,field 0 w]) = _
    have hE : empty w = [] := by simp [empty,StringTransducers.rewriteBits]
    rw [hE,hA]
    change bank (tup [unary 0,unary n]) = _
    rw [hb n n 0 (by simp),List.ofFn_eq_map]
    apply congrArg wireList
    apply List.map_congr_left
    intro i _
    exact Fin.ext (by simp)
  change addWord (tup [address w,field 1 w,field 2 w,field 0 w]) = _
  rw [hAddr,hA,hA,hA]
  exact ha id a b

theorem nativeRegisterCNOTKey_control {v roles : ℕ} (select : Fin 2 ↪ Fin roles)
    (keys : RegisterKeys v roles) : registerCNOTKeys select keys (select 0) =
      ⟨(keys (select 0)).x,(keys (select 0)).z + (keys (select 1)).z⟩ := by
  simp only [registerCNOTKeys,selectedRegister_symm_used]
  rfl

theorem nativeRegisterCNOTKey_target {v roles : ℕ} (select : Fin 2 ↪ Fin roles)
    (keys : RegisterKeys v roles) : registerCNOTKeys select keys (select 1) =
      ⟨(keys (select 1)).x + (keys (select 0)).x,(keys (select 1)).z⟩ := by
  simp only [registerCNOTKeys,selectedRegister_symm_used]
  rfl

theorem nativeRegisterCNOTKey_other {v roles : ℕ} (select : Fin 2 ↪ Fin roles)
    (keys : RegisterKeys v roles) (r : Fin roles) (h0 : r ≠ select 0) (h1 : r ≠ select 1) :
    registerCNOTKeys select keys r = keys r := by
  have h : r ∉ Set.range select := by
    rintro ⟨i,hi⟩
    fin_cases i
    · exact h0 hi.symm
    · exact h1 hi.symm
  exact selectedRegister_symm_unused select _ _ ⟨r,h⟩

private theorem nativePacketCNOTKeys_polytime {roles : ℕ} (select : Fin 2 ↪ Fin roles) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (keys : RegisterKeys v roles),
        f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (registerCNOTKeys select keys) := by
  obtain ⟨addWord,hAddWord,ha⟩ := alignedWordSum_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose row hRow hR using (fun r : Fin roles => tupField_polytime r)
  let mask (j : Fin 2) (r : Fin roles) := pair j ∘ row r ∘ pair 1
  have hMask (j : Fin 2) (r : Fin roles) : PolyTimeComputable (mask j r) := (hPair j).comp ((hRow r).comp (hPair 1))
  let sum (j : Fin 2) (r s : Fin roles) (w : Str) := addWord (tup [pair 0 w,mask j r w,mask j s w])
  have hSum (j : Fin 2) (r s : Fin roles) : PolyTimeComputable (sum j r s) := by
    apply hAddWord.comp
    apply tuple_polytime [pair 0,mask j r,mask j s]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hMask j r
    · exact hMask j s
  let update (r : Fin roles) : Str → Str :=
    if r = select 0 then fun w => tup [mask 0 r w,sum 1 r (select 1) w]
    else if r = select 1 then fun w => tup [sum 0 r (select 0) w,mask 1 r w]
    else row r ∘ pair 1
  have hUpdate (r : Fin roles) : PolyTimeComputable (update r) := by
    dsimp only [update]
    by_cases h0 : r = select 0
    · rw [if_pos h0]
      exact (hMask 0 r).tup2 (hSum 1 r (select 1))
    · by_cases h1 : r = select 1
      · rw [if_neg h0,if_pos h1]
        exact (hSum 0 r (select 0)).tup2 (hMask 1 r)
      · rw [if_neg h0,if_neg h1]
        exact (hRow r).comp (hPair 1)
  refine ⟨fun w => tup ((List.ofFn update).map fun f => f w),tuple_polytime (List.ofFn update) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hUpdate r
  intro v keys
  let w := tup [unary (3*7^v),nativePacketKeys keys]
  have h0 : pair 0 w = unary (3*7^v) := hP 0 ![unary (3*7^v),nativePacketKeys keys]
  have h1 : pair 1 w = nativePacketKeys keys := hP 1 ![unary (3*7^v),nativePacketKeys keys]
  have hRowAt (r : Fin roles) : row r (pair 1 w) = nativePacketKey (keys r) :=
    (congrArg (row r) h1).trans (hR r (fun j => nativePacketKey (keys j)))
  have hx (r : Fin roles) : mask 0 r w = wordStr (flatTrapReport (keys r).x) :=
    (congrArg (pair 0) (hRowAt r)).trans (hP 0 ![wordStr (flatTrapReport (keys r).x),wordStr (flatTrapReport (keys r).z)])
  have hz (r : Fin roles) : mask 1 r w = wordStr (flatTrapReport (keys r).z) :=
    (congrArg (pair 1) (hRowAt r)).trans (hP 1 ![wordStr (flatTrapReport (keys r).x),wordStr (flatTrapReport (keys r).z)])
  have hAt (r : Fin roles) : update r w = nativePacketKey (registerCNOTKeys select keys r) := by
    dsimp only [update]
    by_cases he0 : r = select 0
    · subst r
      rw [if_pos rfl,nativeRegisterCNOTKey_control]
      change tup [mask 0 (select 0) w,addWord (tup [pair 0 w,mask 1 (select 0) w,mask 1 (select 1) w])] = _
      rw [hx,h0,hz,hz,ha]
      rfl
    · by_cases he1 : r = select 1
      · subst r
        rw [if_neg he0,if_pos rfl,nativeRegisterCNOTKey_target]
        change tup [addWord (tup [pair 0 w,mask 0 (select 1) w,mask 0 (select 0) w]),mask 1 (select 1) w] = _
        rw [hz,h0,hx,hx,ha]
        rfl
      · rw [if_neg he0,if_neg he1,nativeRegisterCNOTKey_other select keys r he0 he1]
        exact hRowAt r
  change tup ((List.ofFn update).map fun f => f w) = nativePacketKeys (registerCNOTKeys select keys)
  simp only [List.map_ofFn,Function.comp_def,hAt]
  rfl

/-- Update each original key at the exact steps of the public CNOT word. -/
theorem nativePacketCNOTWordKeys_polytime {roles : ℕ} (word : List (Fin 2 ↪ Fin roles)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v : ℕ} (keys : RegisterKeys v roles),
        f (tup [unary (3*7^v),nativePacketKeys keys]) =
          nativePacketKeys (runAddressedCnotKeys id word keys) := by
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  induction word with
  | nil =>
    refine ⟨field 1,hField 1,?_⟩
    intro v keys
    exact hF 1 ![unary (3*7^v),nativePacketKeys keys]
  | cons gate word ih =>
    obtain ⟨first,hFirst,hf⟩ := nativePacketCNOTKeys_polytime gate
    obtain ⟨rest,hRest,hr⟩ := ih
    refine ⟨fun w => rest (tup [field 0 w,first w]),hRest.comp ((hField 0).tup2 hFirst),?_⟩
    intro v keys
    let w := tup [unary (3*7^v),nativePacketKeys keys]
    change rest (tup [field 0 w,first w]) = _
    have h0 : field 0 w = unary (3*7^v) := hF 0 ![unary (3*7^v),nativePacketKeys keys]
    rw [h0,show first w = nativePacketKeys (registerCNOTKeys gate keys) from hf keys,hr]
    rfl

theorem nativeSyndromeKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v 78),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (runSyndromeKeys keys) := by
  obtain ⟨f,hf,h⟩ := nativePacketCNOTWordKeys_polytime syndromeCNOTWord
  exact ⟨f,hf,fun keys => (h keys).trans (congrArg nativePacketKeys (runSyndromeKeys_eq_word keys).symm)⟩

theorem nativeOuterDecoderKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (runThreeBlockCnotKeys outerDecoderGates keys) := by
  obtain ⟨f,hf,h⟩ := nativePacketCNOTWordKeys_polytime (threeBlockCNOTWord outerDecoderGates)
  exact ⟨f,hf,fun keys => (h keys).trans (congrArg nativePacketKeys (runThreeBlockCnotKeys_eq_word _ keys).symm)⟩

theorem nativeOuterEncoderKeys_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (runThreeBlockCnotKeys outerEncoderGates keys) := by
  obtain ⟨f,hf,h⟩ := nativePacketCNOTWordKeys_polytime (threeBlockCNOTWord outerEncoderGates)
  exact ⟨f,hf,fun keys => (h keys).trans (congrArg nativePacketKeys (runThreeBlockCnotKeys_eq_word _ keys).symm)⟩

end QSampVerif.TriorthogonalCCZ
