import Theorems.Lem_QSampVerif_MBQCLocalKeyReplay
import Theorems.Lem_QSampVerif_MBQCCopyInput

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

private def earlierColumns (w : Str) : Str :=
  let s := w.foldl (fun (s : Bool × Bool) _ => (true,s.1)) (false,false)
  [s.1,s.2]

private theorem earlierColumns_spec (n : ℕ) : earlierColumns (unary n) = [decide (0 < n),decide (1 < n)] := by
  have stay (w : Str) : w.foldl (fun (s : Bool × Bool) _ => (true,s.1)) (true,true) = (true,true) := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [earlierColumns,unary,List.replicate_succ,List.foldl_cons,stay]
      rfl

private theorem enteringBits_eq (real previous earlier : Bool) (a b : Key) (m r m' r' : Bool) :
    List.ofFn (mbqcEnteringKeyBits real previous earlier a b m r m' r') =
      [real,previous,earlier] ++ word a ++ word b ++ [m,r,m',r'] := by
  simp only [mbqcEnteringKeyBits,word,List.ofFn_succ]
  rfl

private theorem enteringKey_ignores_missing (B : MBQCCopyReplay) (row col : ℕ) (r₁ r₂ : Bool)
    (h₁ : 0 < col → r₁ = B.report row (col-1)) (h₂ : 1 < col → r₂ = B.report row (col-2)) :
    mbqcEnteringKey B.choice.isReal (decide (0 < col)) (decide (1 < col))
      (B.initial row col) (B.initial row (col-1)) (B.mask row (col-1)) r₁ (B.mask row (col-2)) r₂ =
        B.enteringKey row col := by
  rw [MBQCCopyReplay.enteringKey_local]
  by_cases hPrev : 0 < col
  · rw [h₁ hPrev]
    by_cases hOld : 1 < col
    · rw [h₂ hOld]
    · simp [mbqcEnteringKey,hOld]
  · simp [mbqcEnteringKey,hPrev]

/-- The original clipped transcript and private tapes compute a column's
live key. Only completed reports in predecessor columns are accessed. -/
theorem mbqcEnteringKeyView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (layout : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ),
      MBQCCopyLayout.vertexIndex layout.rows row col layout.firstVertex < keys.length →
      (∀ before < col, layout.firstRound + brickworkHorizontalRound layout.rows row before < tr.length) →
      f (tup [input (![layout.rows,row,col,layout.firstVertex,layout.firstMask,layout.firstRound] : Fin 6 → ℕ),
        tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]) =
        word ((layout.replay choice keys maskTape V x tr).enteringKey row col) := by
  obtain ⟨initial,hInitial,hi⟩ := MBQCCopyLayout.initialKeyAt_polytime
  obtain ⟨mask,hMask,hm⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨reply,hReply,hReplyBit,hr⟩ := brickworkReportBit_polytime
  obtain ⟨replay,hReplay,hRun⟩ := mbqcEnteringKey_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let number (j : Fin 6) := param j ∘ field 0
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hField 0)
  let constant (n : ℕ) := StringTransducers.rewriteBits (unary n) [] (fun _ => [])
  have hConstant (n : ℕ) : PolyTimeComputable (constant n) := StringTransducers.rewriteBits_polytime ..
  let pred (n : ℕ) (w : Str) := subtract (tup [number 2 w,constant n w])
  have hPred (n : ℕ) : PolyTimeComputable (pred n) := hSubtract.comp ((hNumber 2).tup2 (hConstant n))
  let address (n : ℕ) (offset : Fin 6) (w : Str) := tup [number 0 w,number 1 w,pred n w,number offset w]
  have hAddress (n : ℕ) (offset : Fin 6) : PolyTimeComputable (address n offset) := by
    apply tuple_polytime [number 0,number 1,pred n,number offset]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hPred n
    · exact hNumber offset
  let readKey (n : ℕ) (w : Str) := initial (tup [address n 3 w,field 1 w])
  let readMask (n : ℕ) (w : Str) := mask (tup [address n 4 w,field 2 w])
  let readReply (n : ℕ) (w : Str) := reply (tup [tup [number 0 w,number 1 w,pred n w],number 5 w,field 3 w])
  have hKey (n : ℕ) : PolyTimeComputable (readKey n) := hInitial.comp ((hAddress n 3).tup2 (hField 1))
  have hReadMask (n : ℕ) : PolyTimeComputable (readMask n) := hMask.comp ((hAddress n 4).tup2 (hField 2))
  have hReadReply (n : ℕ) : PolyTimeComputable (readReply n) := by
    apply hReply.comp
    let site (w : Str) := tup [number 0 w,number 1 w,pred n w]
    have hSite : PolyTimeComputable site := by
      apply tuple_polytime [number 0,number 1,pred n]
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hNumber 0
      · exact hNumber 1
      · exact hPred n
    apply tuple_polytime [site,number 5,field 3]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hSite
    · exact hNumber 5
    · exact hField 3
  have hEarly : PolyTimeComputable earlierColumns :=
    FiniteStateReadout.polytime (fun (s : Bool × Bool) _ => (true,s.1)) (fun s => [s.1,s.2]) (false,false)
  let bits (w : Str) := field 4 w ++ earlierColumns (number 2 w) ++ readKey 0 w ++ readKey 1 w ++
    readMask 1 w ++ readReply 1 w ++ readMask 2 w ++ readReply 2 w
  have hBits : PolyTimeComputable bits := (((((((hField 4).append (hEarly.comp (hNumber 2))).append (hKey 0)).append
    (hKey 1)).append (hReadMask 1)).append (hReadReply 1)).append (hReadMask 2)).append (hReadReply 2)
  refine ⟨replay ∘ bits,hReplay.comp hBits,?_⟩
  intro L choice keys maskTape V x tape tr row col hFit hPast
  let B := L.replay choice keys maskTape V x tr
  let a : Fin 6 → ℕ := ![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields : Fin 5 → Str := ![input a,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let w := tup (List.ofFn fields)
  have hF' (j : Fin 5) : field j w = fields j := hF j fields
  have hN (j : Fin 6) : number j w = unary (a j) := by
    change param j (field 0 w) = _
    rw [show field 0 w = input a from hF' 0]
    exact hP j (fun j => unary (a j))
  have hPred' (n : ℕ) : pred n w = unary (col-n) := by
    change subtract (tup [number 2 w,constant n w]) = _
    rw [show number 2 w = unary col from hN 2,show constant n w = unary n by simp [constant,StringTransducers.rewriteBits]]
    exact hs ![col,n]
  have hAddr (n : ℕ) (offset : Fin 6) : address n offset w = input (![L.rows,row,col-n,a offset] : Fin 4 → ℕ) := by
    dsimp only [address]
    rw [hN 0,hN 1,hPred' n,hN offset]
    rfl
  have hKey' (n : ℕ) : readKey n w = word (B.initial row (col-n)) := by
    let j := MBQCCopyLayout.vertexIndex L.rows row (col-n) L.firstVertex
    have hj : j < keys.length := by
      have hLe := Nat.mul_le_mul_right L.rows (Nat.sub_le col n)
      dsimp only [j,MBQCCopyLayout.vertexIndex] at hFit ⊢
      omega
    change initial (tup [address n 3 w,field 1 w]) = _
    rw [hAddr,show field 1 w = tup (keys.map word) from hF' 1]
    change initial (tup [input (![L.rows,row,col-n,L.firstVertex] : Fin 4 → ℕ),tup (keys.map word)]) = _
    rw [hi _ _ _ _ _ hj]
    change word keys[j] = word (keys.getD j (0,0))
    rw [List.getD_eq_getElem _ _ hj]
  have hMask' (n : ℕ) : readMask n w = [B.mask row (col-n)] := by
    change mask (tup [address n 4 w,field 2 w]) = _
    rw [hAddr,show field 2 w = maskTape from hF' 2,hm]
    rfl
  have hReply' (n : ℕ) : ∃ b : Bool, readReply n w = [b] ∧ (col-n < col → b = B.report row (col-n)) := by
    change ∃ b, reply (tup [tup [number 0 w,number 1 w,pred n w],number 5 w,field 3 w]) = [b] ∧ _
    rw [hN 0,hN 1,hPred' n,hN 5,show field 3 w = V.view x tape tr from hF' 3]
    obtain ⟨b,hb⟩ := hReplyBit (tup [input (![L.rows,row,col-n] : Fin 3 → ℕ),unary L.firstRound,V.view x tape tr])
    refine ⟨b,hb,fun hBefore => ?_⟩
    have hI := hPast (col-n) hBefore
    have he := hr V x tape tr L.rows row (col-n) L.firstRound hI
    rw [hb] at he
    change b = (((tr.getD (L.firstRound+brickworkHorizontalRound L.rows row (col-n)) ([],[])).2).take (V.msgBound x)).getD 0 false
    rw [List.getD_eq_getElem _ _ hI]
    injection he
  obtain ⟨r₁,hR₁,h₁⟩ := hReply' 1
  obtain ⟨r₂,hR₂,h₂⟩ := hReply' 2
  change replay (bits w) = _
  simp only [bits,show field 4 w = [choice.isReal] from hF' 4,show number 2 w = unary col from hN 2,
    earlierColumns_spec,hKey',Nat.sub_zero,hMask',hR₁,hR₂,List.append_assoc]
  have hPacked := enteringBits_eq choice.isReal (decide (0 < col)) (decide (1 < col))
    (B.initial row col) (B.initial row (col-1)) (B.mask row (col-1)) r₁ (B.mask row (col-2)) r₂
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hPacked ⊢
  rw [← hPacked,hRun]
  exact congrArg word (enteringKey_ignores_missing B row col r₁ r₂ (fun _ => h₁ (by omega)) (fun _ => h₂ (by omega)))

end QSampVerif
