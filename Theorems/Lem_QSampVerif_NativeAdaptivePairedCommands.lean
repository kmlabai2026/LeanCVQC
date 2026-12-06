import Theorems.Lem_QSampVerif_NativeAcceptedGuardedPaths
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReindexedTrace

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- The two adaptive records contain exactly the same raw reply at each common relative clock. -/
theorem adaptiveResourceHistory_reply_congr (P : Prover) (next other : Transcript → Str) (start count : ℕ)
    (a : Path P start count) (left right : Transcript) (k : ℕ) :
    let l := adaptiveResourceHistory P next start count a left
    let r := adaptiveResourceHistory P other start count a right
    (l[left.length+k]?.map Prod.snd).getD [] = (r[right.length+k]?.map Prod.snd).getD [] := by
  intro l r
  have hg (g : Transcript → Str) (past : Transcript) :
      ((adaptiveResourceHistory P g start count a past)[past.length+k]?.map Prod.snd).getD [] =
        ((adaptiveRecords P g start count a past).map (fun row => row.2.2))[k]?.getD [] := by
    unfold adaptiveResourceHistory
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map,Option.map_map]
    rw [List.getElem?_map]
    rfl
  rw [hg next left,hg other right,adaptiveRecords_replies_congr P next other start count a left right]

/-- The original native quantum operator depends on the commands at the two paths'
respective prefixes. This version allows the two admitted prior transcripts to differ. -/
theorem adaptivePathKraus_eq_of_pairedCommands (P : Prover) (next other : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (left right : Transcript) :
    let l := adaptiveResourceHistory P next start count a left
    let r := adaptiveResourceHistory P other start count a right
    (∀ j < count, next (l.take (left.length+j)) = other (r.take (right.length+j))) →
      adaptivePathKraus P next start count a left = adaptivePathKraus P other start count a right := by
  induction count generalizing start left right with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    obtain ⟨raw,tail⟩ := a
    intro l r h
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hl : l.take (left.length+0) = left := by unfold l adaptiveResourceHistory; simp only [Nat.add_zero,List.take_append_length]
    have hr : r.take (right.length+0) = right := by unfold r adaptiveResourceHistory; simp only [Nat.add_zero,List.take_append_length]
    rw [hl,hr] at h0
    let L := left++[(next left,reply P.steps[start]? raw)]
    let R := right++[(other right,reply P.steps[start]? raw)]
    have hL : adaptiveResourceHistory P next (start+1) n tail L = l := by
      simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,L,l,List.append_assoc,List.singleton_append]
    have hR : adaptiveResourceHistory P other (start+1) n tail R = r := by
      simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,R,r,List.append_assoc,List.singleton_append]
    have hTail := ih (start+1) tail L R (fun j hj => by
      rw [hL,hR]
      have hLenL : L.length+j = left.length+(j+1) := by simp only [L,List.length_append,List.length_singleton]; omega
      have hLenR : R.length+j = right.length+(j+1) := by simp only [R,List.length_append,List.length_singleton]; omega
      rw [hLenL,hLenR]
      exact h (j+1) (Nat.succ_lt_succ hj))
    change adaptivePathKraus P next (start+1) n tail L * responseKraus P.steps[start]? (next left) raw =
      adaptivePathKraus P other (start+1) n tail R * responseKraus P.steps[start]? (other right) raw
    rw [hTail,h0]

end QSampVerif.NativeFixedTranscript
