import Theorems.Lem_QSampVerif_RSPPreparedSourceAdvice
import Theorems.Lem_QSampVerif_RSPProtectedLabelRows
import Theorems.Lem_QSampVerif_RSPAttemptCoinPacking
import Theorems.Lem_QSampVerif_RSPSyntheticPreparedLog
import Theorems.Lem_QSampVerif_TupleSharedHeader

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement UnaryTupleArithmetic
attribute [local irreducible] RSPPreparedSourceAdvice.index

theorem rspProtectedPreparationWord_length (a : RSPRetainedPreparation) :
    (rspProtectedPreparationWord a).length = 81 := by
  have hList (words : List Str) (h : ∀ w ∈ words, w.length = 4) : (tup words).length = 9*words.length := by
    induction words with
    | nil => rfl
    | cons w ws ih =>
      change (selfDelim w ++ tup ws).length = 9*(ws.length+1)
      rw [List.length_append,selfDelim_length,h w List.mem_cons_self,ih (fun u hu => h u (List.mem_cons_of_mem w hu))]
      omega
  unfold rspProtectedPreparationWord
  rw [hList _ (by intro w hw; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw; exact rspProtectedAxisWord_length ..)]
  rfl

private theorem protectedWord_labels {left right : RSPRetainedPreparation}
    (h : rspProtectedPreparationWord left = rspProtectedPreparationWord right) :
    (left.axes,left.label) = (right.axes,right.label) := by
  have hSite (i : Fin 9) : (left.axes i,left.label i) = (right.axes i,right.label i) := by
    obtain ⟨f,_,hf⟩ := tupField_polytime i
    have he := congrArg f h
    unfold rspProtectedPreparationWord at he
    rw [hf,hf] at he
    exact (readProtectedAxis_word _ _).symm.trans
      ((congrArg readProtectedAxis he).trans (readProtectedAxis_word _ _))
  exact Prod.ext (funext fun i => congrArg Prod.fst (hSite i)) (funext fun i => congrArg Prod.snd (hSite i))

/-- Obtain the bounded-stack table index from the protected labels, without
inspecting any actual source ciphertext or decryption key. The local
protected row is a fixed 81-cell word independent of all parameters. -/
theorem rspProtectedPreparationIndex_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ a : RSPRetainedPreparation,
      f (rspProtectedPreparationWord a) = unary (RSPPreparedSourceAdvice.index (a.axes,a.label)).val := by
  classical
  let answer (w : Str) : Str :=
    if h : ∃ a, rspProtectedPreparationWord a = w then
      unary (RSPPreparedSourceAdvice.index (h.choose.axes,h.choose.label)).val else []
  obtain ⟨f,hf,hs⟩ := FiniteStateReadout.bounded_polytime 81 answer
  refine ⟨f,hf,fun a => ?_⟩
  have ha : ∃ a', rspProtectedPreparationWord a' = rspProtectedPreparationWord a := ⟨a,rfl⟩
  rw [hs _ (rspProtectedPreparationWord_length a).le,show answer (rspProtectedPreparationWord a) = _ from dif_pos ha]
  exact congrArg (fun p => unary (RSPPreparedSourceAdvice.index p).val) (protectedWord_labels ha.choose_spec)

/-- A table associates each possible protected bank with a finite row of
independent advice. -/
noncomputable def rspProtectedAdviceRows (payload : (Fin 9 → Axis) → Qubits 9 → Str) : List Str :=
  List.ofFn fun i => let p := RSPPreparedSourceAdvice.index.symm i; payload p.1 p.2

private theorem lookup_ofFn (lookup : Str → Str)
    (h : ∀ (items : List Str) (i : ℕ) (hi : i < items.length),
      lookup (tup [unary i,tup items]) = items[i])
    {n : ℕ} (f : Fin n → Str) (i : Fin n) :
    lookup (tup [unary i.val,tup (List.ofFn f)]) = f i := by
  rw [h (List.ofFn f) i.val (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- Select arbitrary independent advice using each physically recorded
label row. The header is copied into every successive lookup, while its
contents and their widths can vary with the fixed protocol instance. -/
theorem rspProtectedAdviceRows_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (payload : (Fin 9 → Axis) → Qubits 9 → Str) (rows : List RSPRetainedPreparation),
        f (selfDelim (tup (rspProtectedAdviceRows payload)) ++ tup (rows.map rspProtectedPreparationWord)) =
          tup (rows.map fun a => payload a.axes a.label) := by
  obtain ⟨index,hIndex,hi⟩ := rspProtectedPreparationIndex_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hf using (fun j : Fin 2 => tupField_polytime j)
  let encode (w : Str) := tup [index (field 1 w),field 0 w]
  let getRow := lookup ∘ encode
  have hGetRow : PolyTimeComputable getRow := hLookup.comp ((hIndex.comp (hField 1)).tup2 (hField 0))
  have hFieldAt (a b : Str) : field 0 (tup [a,b]) = a ∧ field 1 (tup [a,b]) = b := by
    exact ⟨hf 0 (![a,b] : Fin 2 → Str),hf 1 (![a,b] : Fin 2 → Str)⟩
  have hEval (payload : (Fin 9 → Axis) → Qubits 9 → Str) (a : RSPRetainedPreparation) :
      getRow (tup [tup (rspProtectedAdviceRows payload),rspProtectedPreparationWord a]) = payload a.axes a.label := by
    let header := tup (rspProtectedAdviceRows payload)
    let row := rspProtectedPreparationWord a
    have hF := hFieldAt header row
    have hArg : encode (tup [header,row]) = tup [unary (RSPPreparedSourceAdvice.index (a.axes,a.label)).val,header] :=
      congrArg₂ (fun z w => tup [z,w]) ((congrArg index hF.2).trans (hi a)) hF.1
    have hValue := lookup_ofFn lookup hl (fun i => let p := RSPPreparedSourceAdvice.index.symm i; payload p.1 p.2)
      (RSPPreparedSourceAdvice.index (a.axes,a.label))
    exact (congrArg lookup hArg).trans (hValue.trans
      (congrArg (fun p => payload p.1 p.2) (Equiv.symm_apply_apply RSPPreparedSourceAdvice.index (a.axes,a.label))))
  obtain ⟨pair,hPair,hp⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨select,hSelect,hSelectSpec⟩ := StackMachineComposition.TupleMap.map_polytime (StringTransducers.selfDelim_polytime.comp hGetRow)
  refine ⟨select ∘ pair,hSelect.comp hPair,fun payload rows => ?_⟩
  change select (pair _) = _
  rw [hp,hSelectSpec]
  simp only [List.map_map,List.flatMap_map,Function.comp_def]
  change rows.flatMap (fun a => selfDelim (getRow (tup [tup (rspProtectedAdviceRows payload),rspProtectedPreparationWord a]))) =
    (rows.map fun a => payload a.axes a.label).flatMap selfDelim
  simp only [List.flatMap_map,hEval]

/-- The fixed table contributes one framed payload for each possible
local label, with no dependence on the number of measured banks. -/
theorem rspProtectedAdviceRows_word_length_le (payload : (Fin 9 → Axis) → Qubits 9 → Str) (cap : ℕ)
    (h : ∀ axes labels, (payload axes labels).length ≤ cap) :
    (tup (rspProtectedAdviceRows payload)).length ≤ (5^9*2^9)*(2*cap+1) := by
  have hRows (ws : List Str) (hw : ∀ w ∈ ws, w.length ≤ cap) : (tup ws).length ≤ ws.length*(2*cap+1) := by
    induction ws with
    | nil => simp [tup]
    | cons w ws ih =>
      have hHead := hw w List.mem_cons_self
      have hTail := ih (fun r hr => hw r (List.mem_cons_of_mem w hr))
      change (selfDelim w++tup ws).length ≤ (ws.length+1)*(2*cap+1)
      rw [List.length_append,selfDelim_length,Nat.add_mul,one_mul]
      omega
  have hBound : ∀ w ∈ rspProtectedAdviceRows payload, w.length ≤ cap := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h _ _
  exact (hRows _ hBound).trans_eq (congrArg (fun n => n*(2*cap+1)) List.length_ofFn)

/-- Protected measurements occupy exactly 163 framed public input cells
per retained bank. -/
theorem rspProtectedPreparationWords_length (rows : List RSPRetainedPreparation) :
    (tup (rows.map rspProtectedPreparationWord)).length = 163*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (selfDelim (rspProtectedPreparationWord row)++tup (rows.map rspProtectedPreparationWord)).length =
      163*(rows.length+1)
    rw [List.length_append,selfDelim_length,rspProtectedPreparationWord_length,ih]
    omega

end QSampVerif.HNTest
