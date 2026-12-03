import Theorems.Lem_QSampVerif_TriorthogonalNativePadBank
import Theorems.Lem_QSampVerif_NativeTrapReportPermutation
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity PauliBinary TriorthogonalCCZ HonestSourceEval UnaryTupleArithmetic

private theorem unaryMember_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (i : ℕ) (xs : List ℕ), f (tup [unary i,tup (xs.map unary)]) = [decide (i ∈ xs)] := by
  let left := argument (0 : Fin 2)
  let right := argument (1 : Fin 2)
  obtain ⟨equal,hEqual,he⟩ := ifLt left right (constant 0)
    (ifLt right left (constant 0) (constant 1))
  obtain ⟨flag,hFlag,hf⟩ := FiniteStateReadout.bounded_polytime 1 (fun w : Str => [w.length = 1])
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime (hFlag.comp hEqual)
  obtain ⟨share,hShare,hs⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let any (w : Str) := [w.foldl Bool.or false]
  have hAny : PolyTimeComputable any := FiniteStateReadout.polytime Bool.or (fun b => [b]) false
  let args (w : Str) := selfDelim (field 0 w) ++ field 1 w
  have hArgs : PolyTimeComputable args := (StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1)
  refine ⟨any ∘ map ∘ share ∘ args,hAny.comp (hMap.comp (hShare.comp hArgs)),?_⟩
  intro i xs
  let w := tup [unary i,tup (xs.map unary)]
  have h0 : field 0 w = unary i := hF 0 ![unary i,tup (xs.map unary)]
  have h1 : field 1 w = tup (xs.map unary) := hF 1 ![unary i,tup (xs.map unary)]
  have hAt (j : ℕ) : flag (equal (tup [unary i,unary j])) = [decide (i = j)] := by
    have hRequest : tup [unary i,unary j] = input (![i,j] : Fin 2 → ℕ) := rfl
    rw [hRequest,he]
    change flag (unary (if i < j then 0 else if j < i then 0 else 1)) = _
    by_cases h : i = j
    · subst j
      simp only [lt_self_iff_false,if_false]
      rw [hf _ (by decide)]
      rfl
    · by_cases hl : i < j
      · rw [if_pos hl,hf _ (by decide)]
        simp [h,unary]
      · rw [if_neg hl,if_pos (by omega),hf _ (by decide)]
        simp [h,unary]
  change any (map (share (selfDelim (field 0 w) ++ field 1 w))) = _
  rw [h0,h1,hs,hm,List.flatMap_map,List.flatMap_map]
  change any (xs.flatMap fun j => flag (equal (tup [unary i,unary j]))) = _
  rw [List.flatMap_congr (fun j _ => hAt j)]
  have hAnySpec (ws : Str) (a : Bool) : ws.foldl Bool.or a = (a || ws.any id) := by
    induction ws generalizing a with
    | nil => simp
    | cons b ws ih => simp [ih,Bool.or_assoc]
  simp only [any,hAnySpec,Bool.false_or]
  apply congrArg (fun b : Bool => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_flatMap,List.mem_singleton,decide_eq_true_eq,id_eq]
  constructor
  · rintro ⟨b,⟨j,hj,rfl⟩,h⟩
    exact (of_decide_eq_true h).symm ▸ hj
  · intro h
    exact ⟨true,⟨i,h,(decide_eq_true rfl).symm⟩,rfl⟩

private theorem dataBin_mem {v : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin (3*7^v)) :
    i.val ∈ (List.ofFn (trapBinAddress π 0)).map Fin.val ↔ ((π.symm (finProdFinEquiv.symm i)).1 = 0) := by
  constructor
  · intro hi
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    have h := Fin.ext he
    change finProdFinEquiv (π (0,j)) = i at h
    rw [← h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · intro h
    let pos := π.symm (finProdFinEquiv.symm i)
    have hPos : (0,pos.2) = pos := Prod.ext h.symm rfl
    apply List.mem_map.mpr
    refine ⟨trapBinAddress π 0 pos.2,List.mem_ofFn.mpr ⟨pos.2,rfl⟩,?_⟩
    change (finProdFinEquiv (π (0,pos.2))).val = i.val
    rw [hPos]
    change (finProdFinEquiv (π (π.symm (finProdFinEquiv.symm i)))).val = i.val
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- A logical correction toggles precisely the original physical data bin
under the private permutation, leaving every trap coordinate's key intact. -/
theorem nativeLogicalPhysicalMask_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (b : Bool),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),[b]]) =
        wordStr (flatTrapReport (logicalPhysicalMask π b)) := by
  obtain ⟨member,hMember,hm⟩ := unaryMember_polytime
  obtain ⟨dataBin,hDataBin,hd⟩ := trapBinAddress_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨gate,hGate,hg⟩ := FiniteStateReadout.bounded_polytime 2
    (fun w : Str => [w.getD 0 false && w.getD 1 false])
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let haveAddr (w : Str) := member (tup [pair 1 w,pair 0 (pair 0 w)])
  let enable := pair 1 ∘ pair 0
  let emit (w : Str) := gate (enable w ++ haveAddr w)
  have hEmit : PolyTimeComputable emit := hGate.comp
    (((hPair 1).comp (hPair 0)).append (hMember.comp ((hPair 1).tup2 ((hPair 0).comp (hPair 0)))))
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let dataArg (w : Str) := tup [field 1 w,field 0 w,zero w]
  have hDataArg : PolyTimeComputable dataArg := by
    apply tuple_polytime [field 1,field 0,zero]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hField 0
    · exact hZero
  let header (w : Str) := tup [dataBin (dataArg w),field 2 w]
  have hHeader : PolyTimeComputable header := (hDataBin.comp hDataArg).tup2 (hField 2)
  let count := width ∘ selfDelim ∘ field 0
  have hCount : PolyTimeComputable count := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  refine ⟨fun w => loop (tup [header w,count w]),hLoop.comp (hHeader.tup2 hCount),?_⟩
  intro v π b
  let n := 3*7^v
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 3 → Str := ![unary (7^v),perm,[b]]
  let w := tup (List.ofFn a)
  let addrs := (List.ofFn (trapBinAddress π 0)).map Fin.val
  let fields := tup (addrs.map unary)
  let initial := tup [fields,[b]]
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hH : header w = initial := by
    have hz : zero w = unary 0 := by simp [zero,unary,StringTransducers.rewriteBits]
    change tup [dataBin (tup [field 1 w,field 0 w,zero w]),field 2 w] = _
    rw [hA,hA,hA,hz]
    change tup [dataBin (tup [perm,unary (7^v),unary 0]),[b]] = _
    rw [show dataBin (tup [perm,unary (7^v),unary 0]) = wireList (List.ofFn (trapBinAddress π 0)) from hd v π 0]
    simp only [initial,fields,addrs,wireList,List.map_map,Function.comp_def]
  have hCount' : count w = unary n := by
    change width (selfDelim (field 0 w)) = _
    rw [hA]
    change width (selfDelim (unary (7^v))) = _
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hItem (i : Fin n) : emit (tup [initial,unary i.val]) =
      [decide (flatTrapReport (logicalPhysicalMask π b) i = 1)] := by
    let row := tup [initial,unary i.val]
    have h0 : pair 0 row = initial := hP 0 ![initial,unary i.val]
    have h1 : pair 1 row = unary i.val := hP 1 ![initial,unary i.val]
    have hData : pair 0 initial = fields := hP 0 ![fields,[b]]
    have hB : pair 1 initial = [b] := hP 1 ![fields,[b]]
    change gate (pair 1 (pair 0 row) ++ member (tup [pair 1 row,pair 0 (pair 0 row)])) = _
    rw [h0,h1,hData,hB,show member (tup [unary i.val,fields]) = [decide (i.val ∈ addrs)] from hm _ _,hg _ (by simp)]
    have he := dataBin_mem π i
    change (i.val ∈ addrs ↔ _) at he
    change [b && decide (i.val ∈ addrs)] = [decide (flatTrapReport (logicalPhysicalMask π b) i = 1)]
    simp only [he,flatTrapReport,logicalPhysicalMask,Function.comp_def,dataMask]
    cases b
    · simp
    · by_cases h : (π.symm (finProdFinEquiv.symm i)).1 = 0 <;> simp_all
  change loop (tup [header w,count w]) = _
  rw [hH,hCount',hl,← TicketRows.finRange_values,List.flatMap_map]
  change (List.finRange n).flatMap (fun i => emit (tup [initial,unary i.val])) = _
  rw [List.flatMap_congr (fun i _ => hItem i),wordStr,List.ofFn_eq_map,List.map_eq_flatMap]

/-- Absorb the authenticated Bell or direct-read Pauli correction in the
live ciphertext's original private key, without another prover gate. -/
theorem nativeAbsorbLogicalFrame_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) (x z : Bool),
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKey key,[x],[z]]) =
        nativePacketKey (absorbLogicalFrame π key x z) := by
  obtain ⟨mask,hMask,hm⟩ := nativeLogicalPhysicalMask_polytime
  obtain ⟨addWord,hAddWord,ha⟩ := alignedWordSum_polytime
  obtain ⟨width,hWidth,hw⟩ := mul (constant 3) (argument (0 : Fin 1))
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let digit (j : Fin 2) : Fin 5 := ⟨3+j.val,by have := j.isLt; omega⟩
  let correction (j : Fin 2) (w : Str) := mask (tup [field 0 w,field 1 w,field (digit j) w])
  have hCorrection (j : Fin 2) : PolyTimeComputable (correction j) := by
    apply hMask.comp
    apply tuple_polytime [field 0,field 1,field (digit j)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hField _
  let old (j : Fin 2) := pair j ∘ field 2
  let count := width ∘ selfDelim ∘ field 0
  have hCount : PolyTimeComputable count := hWidth.comp (StringTransducers.selfDelim_polytime.comp (hField 0))
  let axis (j : Fin 2) (w : Str) := addWord (tup [count w,old j w,correction j w])
  have hAxis (j : Fin 2) : PolyTimeComputable (axis j) := by
    apply hAddWord.comp
    apply tuple_polytime [count,old j,correction j]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCount
    · exact (hPair j).comp (hField 2)
    · exact hCorrection j
  refine ⟨fun w => tup [axis 0 w,axis 1 w],(hAxis 0).tup2 (hAxis 1),?_⟩
  intro v π key x z
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let a : Fin 5 → Str := ![unary (7^v),perm,nativePacketKey key,[x],[z]]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hCnt : count w = unary (3*7^v) := by
    change width (selfDelim (field 0 w)) = _
    rw [hA]
    change width (selfDelim (unary (7^v))) = _
    have hIn : selfDelim (unary (7^v)) = input (![7^v] : Fin 1 → ℕ) := by simp [input,tup]
    rw [hIn,hw]
    rfl
  have hOld0 : old 0 w = wordStr (flatTrapReport key.x) :=
    (congrArg (pair 0) (hA 2)).trans (hP 0 ![wordStr (flatTrapReport key.x),wordStr (flatTrapReport key.z)])
  have hOld1 : old 1 w = wordStr (flatTrapReport key.z) :=
    (congrArg (pair 1) (hA 2)).trans (hP 1 ![wordStr (flatTrapReport key.x),wordStr (flatTrapReport key.z)])
  have hFix (j : Fin 2) : correction j w = wordStr (flatTrapReport (logicalPhysicalMask π (![x,z] j))) := by
    change mask (tup [field 0 w,field 1 w,field (digit j) w]) = _
    rw [hA,hA,hA]
    fin_cases j
    · exact hm π x
    · exact hm π z
  change tup [addWord (tup [count w,old 0 w,correction 0 w]),addWord (tup [count w,old 1 w,correction 1 w])] = _
  rw [hCnt,hOld0,hOld1,hFix,hFix,ha,ha]
  rfl

end QSampVerif.TrapCode
