import Theorems.Lem_QSampVerif_RSPIndexedReplay
import Theorems.Lem_QSampVerif_VerifierTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval

/-- For a complete source row, the two replies are precisely the two indexed
entries in the raw verifier-view reply list. -/
theorem rspCompletedReplies_getD (raw : List Str) (i : ℕ) (h : 2*i+1 < raw.length) :
    (rspCompletedReplies raw).getD i ([], []) = (raw.getD (2*i) [], raw.getD (2*i+1) []) := by
  induction i generalizing raw with
  | zero =>
    match raw with
    | [] => simp at h
    | [_] => simp at h
    | _ :: _ :: _ => rfl
  | succ i ih =>
    match raw with
    | [] => simp at h
    | [_] => simp at h
    | first :: second :: rest =>
      have hRest : 2*i+1 < rest.length := by simp only [List.length_cons] at h; omega
      have h₀ : 2*(i+1) = 2*i+1+1 := by omega
      rw [h₀]
      change (rspCompletedReplies rest).getD i ([], []) = _
      exact ih rest hRest

/-- The optional trailing single reply is never part of the attempt log. -/
theorem rspCompletedReplies_take_even (raw : List Str) :
    rspCompletedReplies (raw.take (2*(raw.length/2))) = rspCompletedReplies raw := by
  match raw with
  | [] => rfl
  | [_] => simp [rspCompletedReplies]
  | first :: second :: rest =>
    have h : 2*((first :: second :: rest).length/2) = 2*(rest.length/2)+1+1 := by
      simp only [List.length_cons]
      omega
    rw [h]
    change (first,second) :: rspCompletedReplies (rest.take (2*(rest.length/2))) = _
    rw [rspCompletedReplies_take_even rest]
    rfl

theorem rspVerifierPrefixLog_take_even (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) :
    rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (raw.take (2*(raw.length/2))) =
      rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw := by
  simp only [rspVerifierPrefixLog, rspPrefixRows, rspCompletedReplies_take_even]

/-- Read both clipped replies from the actual `ClassicalVerifier.view`,
using the original two slots reserved for every source attempt. -/
theorem rspVerifierAttemptReplies_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input coins : Str) (tr : List (Str × Str)) (i : ℕ),
        2*i+1 < tr.length →
        let raw := tr.map fun p => p.2.take (V.msgBound input)
        let reply := (rspCompletedReplies raw).getD i ([], [])
        f (tup [unary i, V.view input coins tr]) = tup [reply.1, reply.2] := by
  obtain ⟨read, hRead, hr⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let get (offset : ℕ) (w : Str) := read (tup [TicketWordAssembly.affineField 4 offset (field 0 w), field 1 w])
  have hGet (offset : ℕ) : PolyTimeComputable (get offset) :=
    hRead.comp (((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).tup2 (hField 1))
  refine ⟨fun w => tup [get 1 w, get 3 w], (hGet 1).tup2 (hGet 3), ?_⟩
  intro V input coins tr i hi
  let w := tup [unary i, V.view input coins tr]
  let raw := tr.map fun p => p.2.take (V.msgBound input)
  have h₀ : field 0 w = unary i := hF 0 ![unary i, V.view input coins tr]
  have h₁ : field 1 w = V.view input coins tr := hF 1 ![unary i, V.view input coins tr]
  have hAt (j offset : ℕ) (hj : j < tr.length) (ho : 4*i+offset = 2*j+1) :
      get offset w = raw.getD j [] := by
    let before := tr.take j
    let after := tr.drop (j+1)
    let pair := tr[j]
    have hCount : before.length = j := by simp [before, Nat.min_eq_left hj.le]
    have hSplit : before ++ pair :: after = tr := by
      dsimp only [before, pair, after]
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have h := hr V input coins before after pair.1 pair.2
    have hPairs : (pair.1, pair.2) = pair := Prod.eta _
    rw [hCount, hPairs, hSplit] at h
    dsimp only [get]
    rw [h₀, h₁, TicketWordAssembly.affineField_spec, ho, h]
    have hIndex : j < raw.length := by simpa [raw] using hj
    rw [List.getD_eq_getElem _ _ hIndex, List.getElem_map]
  have hFirst := hAt (2*i) 1 (by omega) (by omega)
  have hSecond := hAt (2*i+1) 3 hi (by omega)
  have hRaw : 2*i+1 < raw.length := by simpa [raw] using hi
  change tup [get 1 w, get 3 w] = _
  rw [hFirst, hSecond, rspCompletedReplies_getD raw i hRaw]

/-- The clipped reply at any existing verifier round, including the final
tag round after the pairs of source replies. -/
theorem rspVerifierIndexedReply_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (input tape : Str) (tr : List (Str × Str)) (i : ℕ) (hi : i < tr.length),
        f (tup [unary i, V.view input tape tr]) = tr[i].2.take (V.msgBound input) := by
  obtain ⟨read, hRead, hr⟩ := verifierReplyField_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let code := TicketWordAssembly.affineField 2 1
  let ready (w : Str) := tup [code (field 0 w), field 1 w]
  have hReady : PolyTimeComputable ready :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hField 0)).tup2 (hField 1)
  refine ⟨read ∘ ready, hRead.comp hReady, ?_⟩
  intro V input tape tr i hi
  let before := tr.take i
  let after := tr.drop (i+1)
  let pair := tr[i]
  let w := tup [unary i, V.view input tape tr]
  have hLen : before.length = i := by simp [before, Nat.min_eq_left hi.le]
  have hSplit : before ++ pair :: after = tr := by
    dsimp only [before, pair, after]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h := hr V input tape before after pair.1 pair.2
  rw [hLen, show (pair.1, pair.2) = pair from Prod.eta _, hSplit] at h
  change read (ready w) = _
  simp only [ready, show field 0 w = unary i from hF 0 ![unary i,V.view input tape tr],
    show field 1 w = V.view input tape tr from hF 1 ![unary i,V.view input tape tr],
    code, TicketWordAssembly.affineField_spec]
  exact h

end QSampVerif.HNTest
