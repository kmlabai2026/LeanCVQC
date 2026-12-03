import Theorems.Lem_QSampVerif_NativeAdaptiveRawTape

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript.AdaptiveRawTape

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate

variable {P : Prover} {tape : ℕ} (D : AdaptiveRawTape P tape)

/-- The raw reply cells used by the verifier after its public length cap.
Their count is fixed by the submitted step and the verifier's cap. -/
def clippedTemplate (i cap : ℕ) : Template tape :=
  match hi : P.steps[i]? with
  | none => []
  | some s => List.ofFn (fun p : Fin (min cap s.outW.length) =>
      Sum.inr (D.dst i s hi (Fin.castLE (Nat.min_le_right ..) p)))

private theorem clippedTemplate_some (i cap : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) :
    D.clippedTemplate i cap = List.ofFn (fun p : Fin (min cap s.outW.length) =>
      Sum.inr (D.dst i s hi (Fin.castLE (Nat.min_le_right ..) p))) := by
  unfold clippedTemplate
  split
  · rename_i h
    rw [hi] at h
    contradiction
  · rename_i t ht
    have he : t = s := Option.some.inj (ht.symm.trans hi)
    subst t
    rfl

private theorem clippedTemplate_none (i cap : ℕ) (hi : P.steps[i]? = none) : D.clippedTemplate i cap = [] := by
  unfold clippedTemplate
  split
  · rfl
  · rename_i s hs
    rw [hi] at hs
    contradiction

theorem instantiate_clippedTemplate (i cap : ℕ) (a : Qubits tape) :
    instantiate a (D.clippedTemplate i cap) = (D.raw i a).take cap := by
  cases hi : P.steps[i]? with
  | none => simp [D.clippedTemplate_none _ _ hi,D.raw_none _ hi,instantiate]
  | some s =>
    rw [D.clippedTemplate_some i cap s hi,D.raw_eq i s hi]
    simp only [instantiate,List.map_ofFn,Function.comp_def,Sum.elim_inr]
    apply List.ext_getElem
    · simp
    · intro j hj hk
      rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
      rfl

/-- A reply-only view uses the original absolute clock, with blank records
up to the start of the part of the protocol that reads the reply tape. -/
def replyOnlyTranscript (first rounds cap : ℕ) (a : Qubits tape) : Transcript :=
  List.replicate first ([],[]) ++ (List.range rounds).map (fun j => ([],(D.raw (first+j) a).take cap))

theorem replyOnlyTranscript_length (first rounds cap : ℕ) (a : Qubits tape) :
    (D.replyOnlyTranscript first rounds cap a).length = first+rounds := by
  simp [replyOnlyTranscript]

/-- Starting at the original absolute source cutoff, the synthetic
transcript contains precisely the clipped measured replies. -/
theorem replyOnlyTranscript_raw (first rounds cap : ℕ) (a : Qubits tape) {j : ℕ} (hj : j < rounds) :
    ((D.replyOnlyTranscript first rounds cap a).getD (first+j) ([],[])).2 = (D.raw (first+j) a).take cap := by
  have hAppend : (List.replicate first (([],[]) : Str × Str)).length ≤ first+j := by simp
  simp only [replyOnlyTranscript,List.getD_eq_getElem?_getD,List.getElem?_append_right hAppend,
    List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some]

/-- The synthetic view can replace any original prefix with the same
absolute length and the same recorded later replies. -/
theorem replyOnlyTranscript_matches (first rounds cap : ℕ) (a : Qubits tape) (tr : Transcript)
    (hLength : tr.length = first+rounds)
    (hReplies : ∀ j < rounds, ((tr.getD (first+j) ([],[])).2).take cap = (D.raw (first+j) a).take cap) :
    ∀ k ≥ first, (((D.replyOnlyTranscript first rounds cap a).getD k ([],[])).2).take cap =
      (((tr.getD k ([],[])).2)).take cap := by
  intro k hk
  by_cases hlo : k-first < rounds
  · rw [show k = first+(k-first) by omega, D.replyOnlyTranscript_raw first rounds cap a hlo,
      hReplies _ hlo,List.take_take,Nat.min_self]
  · have hOutside : ¬k < first+rounds := by omega
    simp [List.getD_eq_getElem?_getD,D.replyOnlyTranscript_length,hLength,hOutside]

/-- A symbolic verifier view with fixed common input and a protected tape template.
The callback gets the exact clipped reports for the later stages and
blank source records to maintain their original absolute addresses. -/
def replyOnlyViewTemplate (x : Str) (privateTape : Template tape) (first rounds cap : ℕ) : Template tape :=
  tuple [literal x,privateTape,tuple (List.replicate (2*first) [] ++
    (List.range rounds).flatMap (fun j => [[],D.clippedTemplate (first+j) cap]))]

theorem instantiate_replyOnlyViewTemplate (V : ClassicalVerifier) (x : Str) (privateTape : Template tape)
    (first rounds : ℕ) (a : Qubits tape) :
    instantiate a (D.replyOnlyViewTemplate x privateTape first rounds (V.msgBound x)) =
      V.view x (instantiate a privateTape) (D.replyOnlyTranscript first rounds (V.msgBound x) a) := by
  have hClip (j : ℕ) : ((D.raw (first+j) a).take (V.msgBound x)).take (V.msgBound x) =
      (D.raw (first+j) a).take (V.msgBound x) := by simp [List.take_take]
  have hEmpty (n : ℕ) :
      (List.replicate n (([],[]) : Str × Str)).flatMap (fun _ => ([[],[]] : List Str)) = List.replicate (2*n) [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm (2*n),List.replicate_add]
      rfl
  have hSource : (List.replicate first (([],[]) : Str × Str)).flatMap
      (fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)]) = List.replicate (2*first) [] := by
    rw [List.flatMap_congr (g := fun _ => [[],[]])]
    · exact hEmpty first
    · intro p hp
      obtain rfl := List.eq_of_mem_replicate hp
      simp
  simp only [replyOnlyViewTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
    replyOnlyTranscript,ClassicalVerifier.view,List.map_append,List.flatMap_append,List.map_replicate,
    List.map_flatMap,List.flatMap_map,List.take_nil,instantiate_clippedTemplate,hClip,hSource]
  rfl

end QSampVerif.NativeFixedTranscript.AdaptiveRawTape
