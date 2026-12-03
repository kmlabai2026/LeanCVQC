import Theorems.Lem_QSampVerif_RSPPreparedSourceHistory
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval

/-- The synthetic view keeps the absolute source clock and the literal
Bell and later reports. The source prefix is generated solely from
the independent preparation coins and replies supplied by the advice. -/
def rspSyntheticView (x later : Str) (rows : List (Str × Str)) (bell tail : Str) : Str :=
  tup [x,rows.flatMap Prod.fst++later,
    rows.flatMap (fun row => tup [[],row.2,[],[]])++tup [[],bell]++tail]

/-- Generate the verifier's entire ordinary view in polynomial time
from prepared source records and the original chronological replies.
This lets the ordinary verifier run on its own independent fabricated
ciphertexts with no decryption key from the tested source call. -/
theorem rspSyntheticView_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (x later : Str) (rows : List (Str × Str)) (bell tail : Str),
        f (tup [x,later,tup (rows.map (fun r => tup [r.1,r.2])),bell,tail]) =
          rspSyntheticView x later rows bell tail := by
  choose top hTop ht using (fun j : Fin 5 => tupField_polytime j)
  choose row hRow hr using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coins,hCoins,hCoin⟩ := StackMachineComposition.TupleMap.map_polytime (hRow 0)
  let blank := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hBlank : PolyTimeComputable blank := StringTransducers.rewriteBits_polytime ..
  have hBlankValue (w : Str) : blank w = [] := by
    unfold blank StringTransducers.rewriteBits
    induction w with
    | nil => rfl
    | cons b w ih => simpa only [List.flatMap_cons,List.nil_append,List.append_nil] using ih
  let report (w : Str) := tup [blank w,row 1 w,blank w,blank w]
  have hReport : PolyTimeComputable report := by
    apply tuple_polytime [blank,row 1,blank,blank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hBlank | exact hRow 1
  obtain ⟨reports,hReports,hReply⟩ := StackMachineComposition.TupleMap.map_polytime hReport
  let tape (w : Str) := coins (top 2 w)++top 1 w
  have hTape : PolyTimeComputable tape := (hCoins.comp (hTop 2)).append (hTop 1)
  let bellWord (w : Str) := tup [blank w,top 3 w]
  have hBell : PolyTimeComputable bellWord := hBlank.tup2 (hTop 3)
  let history (w : Str) := reports (top 2 w)++bellWord w++top 4 w
  have hHistory : PolyTimeComputable history := ((hReports.comp (hTop 2)).append hBell).append (hTop 4)
  refine ⟨fun w => tup [top 0 w,tape w,history w],tuple_polytime [top 0,tape,history] ?_,?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTop 0
    · exact hTape
    · exact hHistory
  intro x later frames bell tail
  let a : Fin 5 → Str := ![x,later,tup (frames.map fun r => tup [r.1,r.2]),bell,tail]
  let w := tup (List.ofFn a)
  have hAt (j : Fin 5) : top j w = a j := ht j a
  have hCoinRow (r : Str × Str) : row 0 (tup [r.1,r.2]) = r.1 := hr 0 ![r.1,r.2]
  have hReportRow (r : Str × Str) : report (tup [r.1,r.2]) = tup [[],r.2,[],[]] := by
    unfold report
    rw [show row 1 (tup [r.1,r.2]) = r.2 from hr 1 ![r.1,r.2]]
    simp only [hBlankValue]
  have hTape' : tape w = frames.flatMap Prod.fst++later := by
    unfold tape
    rw [hAt 2,hAt 1]
    change coins (tup (frames.map fun r => tup [r.1,r.2])) ++ later = _
    rw [hCoin]
    simp only [List.flatMap_map,hCoinRow]
  have hHistory' : history w = frames.flatMap (fun r => tup [[],r.2,[],[]])++tup [[],bell]++tail := by
    unfold history bellWord
    rw [hAt 2,hAt 3,hAt 4]
    change reports (tup (frames.map fun r => tup [r.1,r.2])) ++ tup [blank w,bell]++tail = _
    rw [hReply]
    simp only [List.flatMap_map,hReportRow]
    simp only [hBlankValue]
  change tup [top 0 w,tape w,history w] = _
  rw [hAt 0,hTape',hHistory']
  rfl

/-- The packed synthetic view is the verifier's literal framing of that
history. Source outgoing fields are empty, while all later fields remain
the original clipped transcript. -/
theorem rspSyntheticView_eq_view (V : ClassicalVerifier) (x later : Str)
    (rows : List (Str × Str)) (bell : Str) (tail : List (Str × Str))
    (hReports : ∀ r ∈ rows, r.2.length ≤ V.msgBound x) (hBell : bell.length ≤ V.msgBound x) :
    let prior := rows.flatMap (fun r => [([],r.2),([],[])])++[([],bell)]
    let measured := tup (tail.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
    rspSyntheticView x later rows bell measured =
      V.view x (rows.flatMap Prod.fst++later) (prior++tail) := by
  intro prior measured
  unfold rspSyntheticView ClassicalVerifier.view
  simp only [prior,measured,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.take_nil,
    List.take_of_length_le hBell]
  apply congrArg (fun body => tup [x,rows.flatMap Prod.fst++later,body])
  have hSource :
      (rows.flatMap fun r => tup [[],r.2,[],[]]) =
      tup ((rows.flatMap fun r => [(([] : Str),r.2),([],[])]).flatMap fun p =>
        [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]) := by
    rw [List.flatMap_assoc]
    simp only [tup,List.flatMap_assoc]
    apply List.flatMap_congr
    intro row h
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      List.take_nil,List.take_of_length_le (hReports row h)]
  rw [hSource]
  simp only [tup,List.flatMap_append,List.append_assoc]

/-- The original polynomial-time next command and terminal output can
be evaluated on the entire independent synthetic source view. -/
theorem rspSyntheticCallbacks_polytime (V : ClassicalVerifier) (h : V.IsPPT) :
    ∃ next output : Str → Str, PolyTimeComputable next ∧ PolyTimeComputable output ∧
      ∀ (x later : Str) (rows : List (Str × Str)) (bell tail : Str),
        let request := tup [x,later,tup (rows.map (fun r => tup [r.1,r.2])),bell,tail]
        next request = V.next (rspSyntheticView x later rows bell tail) ∧
        output request = encOpt (V.output (rspSyntheticView x later rows bell tail)) := by
  obtain ⟨view,hView,hSpec⟩ := rspSyntheticView_polytime
  refine ⟨V.next ∘ view,(fun w => encOpt (V.output w)) ∘ view,h.1.comp hView,h.2.1.comp hView,?_⟩
  intro x later rows bell tail request
  exact ⟨congrArg V.next (hSpec x later rows bell tail),
    congrArg (fun w => encOpt (V.output w)) (hSpec x later rows bell tail)⟩

end QSampVerif.HNTest
