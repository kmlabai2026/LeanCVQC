import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlSuffix
import Theorems.Lem_QSampVerif_NativeAdaptivePairedCommands

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeFixedTranscript

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient}

private abbrev Rounds := cczDistillationNodeRounds

private theorem relatedMapDefault {A B C : Type} {r : A → B → Prop} (l₀ : Option A) (r₀ : Option B)
    (hlr : Option.Rel r l₀ r₀) (f : A → C) (g : B → C) (z : C)
    (h : ∀ a b, r a b → f a = g b) : (l₀.map f).getD z = (r₀.map g).getD z := by
  cases hlr with
  | none => rfl
  | some hab => exact h _ _ hab

/-- Every original controller command or abort is the same on the paired live states. -/
theorem command_orAbort_forgetPrivate {past : ℕ} (h : R.SuffixGeometryOn T (past*Rounds)) {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j gates reports : ℕ)
    (hr : j < R.horizon) (ht : j < T.horizon) (l r : Option (NativeCCZKeyState v))
    (hp : Option.Rel (R.OriginalBoundaryAgreement T past slots) l r) :
    (l.map (R.command split tracks j gates reports hr)).getD [] =
      (r.map (T.command split tracks j gates reports ht)).getD [] :=
  relatedMapDefault l r hp _ _ [] (h.command_on_boundary split tracks j gates reports hr ht)

/-- On the literal Section 10 sender routes, the paired suffix uses the same adaptive commands
and the same raw reply operators, preserving the continuing state through each original guard.
Only future private controls and orders occur in this paired replay. -/
theorem adaptiveSuffix_agree_forgetPrivate {past : ℕ} (h : R.SuffixGeometryOn T (past*Rounds)) (P : Prover) (next other : Transcript → Str)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (count cap offset gates reports : ℕ) (history left : Transcript) (s t : NativeCCZKeyState v) :
    let begin := past*Rounds
    let first := offset+begin
    let old (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    let scope := R.boundaryPadSlots past old
    history.length = first → left.length = first → begin+count ≤ R.horizon →
    R.stateAt split tracks offset cap history = some s → T.stateAt split tracks offset cap left = some t →
    R.OriginalBoundaryAgreement T past scope s t →
    ∀ a : Path P first count,
    let L := adaptiveResourceHistory P next first count a history
    let U := adaptiveResourceHistory P other first count a left
    (∀ j (_hj : j < count) (fit : begin+j < R.horizon),
      let q := L.take (first+j)
      next q = (((R.stateAt split tracks offset cap q).map (R.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ j (_hj : j < count) (fit : begin+j < T.horizon),
      let q := U.take (first+j)
      other q = (((T.stateAt split tracks offset cap q).map (T.command split tracks (begin+j) gates reports fit)).getD []).take cap) →
    (∀ j ≤ count, Option.Rel (R.OriginalBoundaryAgreement T past scope)
        (R.stateAt split tracks offset cap (L.take (first+j))) (T.stateAt split tracks offset cap (U.take (first+j)))) ∧
    adaptivePathKraus P next first count a history = adaptivePathKraus P other first count a left := by
  intro begin first old scope hLen hLeft hEnd hStart hOther hp a L U hNext hRight
  have hLenL : L.length = first+count := (adaptiveResourceHistory_length P next first count a history).trans (congrArg (·+count) hLen)
  have hLenU : U.length = first+count := (adaptiveResourceHistory_length P other first count a left).trans (congrArg (·+count) hLeft)
  have hFirstL : L.take first = history := by
    have hh : L.take history.length = history := List.take_append_length
    exact (congrArg (fun n => L.take n) hLen.symm).trans hh
  have hFirstU : U.take first = left := by
    have hh : U.take left.length = left := List.take_append_length
    exact (congrArg (fun n => U.take n) hLeft.symm).trans hh
  have hRaw (k : ℕ) (hk : begin ≤ k) :
      ((((L[offset+k]?).map Prod.snd).getD []).take cap) = ((((U[offset+k]?).map Prod.snd).getD []).take cap) := by
    have hL : history.length+(k-begin) = offset+k := by rw [hLen]; unfold first; omega
    have hU : left.length+(k-begin) = offset+k := by rw [hLeft]; unfold first; omega
    have he := adaptiveResourceHistory_reply_congr P next other first count a history left (k-begin)
    change (L[history.length+(k-begin)]?.map Prod.snd).getD [] = (U[left.length+(k-begin)]?.map Prod.snd).getD [] at he
    rw [hL,hU] at he
    exact congrArg (fun w : Str => w.take cap) he
  have hPath (j : ℕ) (hj : j ≤ count) : Option.Rel (R.OriginalBoundaryAgreement T past scope)
      (R.stateAt split tracks offset cap (L.take (first+j))) (T.stateAt split tracks offset cap (U.take (first+j))) := by
    have h := h.stateAt_boundary j cap offset split tracks L U s t
      (by rw [← Nat.add_assoc]; change first+j ≤ L.length; rw [hLenL]; omega)
      (by rw [← Nat.add_assoc]; change first+j ≤ U.length; rw [hLenU]; omega)
      (by change begin+j ≤ R.horizon; omega) (by change R.stateAt split tracks offset cap (L.take first) = _; rwa [hFirstL])
      (by change T.stateAt split tracks offset cap (U.take first) = _; rwa [hFirstU]) hp (fun k hk _ => hRaw k hk)
    simpa only [Nat.add_assoc,first,begin] using h
  refine ⟨hPath,?_⟩
  apply adaptivePathKraus_eq_of_pairedCommands
  intro j hj
  have hFit : begin+j < R.horizon := by omega
  have hFit' : begin+j < T.horizon := h.horizon ▸ hFit
  change next (L.take (history.length+j)) = other (U.take (left.length+j))
  rw [hLen,hLeft,hNext j hj hFit,hRight j hj hFit']
  exact congrArg (fun m : Str => m.take cap)
    (h.command_orAbort_forgetPrivate split tracks (begin+j) gates reports hFit hFit' _ _ (hPath j hj.le))

end QSampVerif.TriorthogonalCCZ.NativeCCZRun.SuffixGeometryOn
