import Theorems.Lem_QSampVerif_ProtocolCCZUsePadAgreement

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode
open scoped Classical

noncomputable section

/-- Two original controllers agree on every effective live pad in these physical slots.
The original fallback records may differ wherever a retained pad was already installed. -/
structure CCZEffectivePadAgreement {v : ℕ} (slots : Set ℕ) (left right : ℕ → Pad (Positions v))
    (s t : NativeCCZKeyState v) : Prop where
  size : s.pads.length = t.pads.length
  controls : s.controls = t.controls
  live : ∀ i ∈ slots, (s.pads[i]?.getD none).getD (left i) = (t.pads[i]?.getD none).getD (right i)

namespace CCZEffectivePadAgreement

variable {v ambient : ℕ} {slots : Set ℕ} {left right : ℕ → Pad (Positions v)} {s t : NativeCCZKeyState v}

theorem writeControl (h : CCZEffectivePadAgreement slots left right s t) (i : ℕ) (word : Str) :
    CCZEffectivePadAgreement slots left right (s.writeControl i word) (t.writeControl i word) :=
  ⟨h.size,congrArg (fun cs : List Str => cs.set i word) h.controls,h.live⟩

theorem writePads (h : CCZEffectivePadAgreement slots left right s t) {rows : ℕ}
    (addresses : Fin rows → ℕ) (keys : RegisterKeys v rows) :
    CCZEffectivePadAgreement slots left right (s.writePads addresses keys) (t.writePads addresses keys) := by
  let step := fun (ps : List (Option (Pad (Positions v)))) (r : Fin rows) => ps.set (addresses r) (some (keys r))
  let read (fallback : ℕ → Pad (Positions v)) (ps : List (Option (Pad (Positions v)))) (j : ℕ) :=
    (ps[j]?.getD none).getD (fallback j)
  have run (rs : List (Fin rows)) (p q : List (Option (Pad (Positions v))))
      (hLen : p.length = q.length) (hp : ∀ j ∈ slots, read left p j = read right q j) :
      ∀ j ∈ slots, read left (rs.foldl step p) j = read right (rs.foldl step q) j := by
    induction rs generalizing p q with
    | nil => exact hp
    | cons r rest ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      · simpa only [step,List.length_set] using hLen
      · intro j hj
        unfold read step
        by_cases he : addresses r = j
        · subst j
          by_cases hFit : addresses r < p.length
          · have hFit' : addresses r < q.length := hLen ▸ hFit
            rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using hFit),
              List.getElem?_eq_getElem (by simpa only [List.length_set] using hFit'),
              List.getElem_set_self,List.getElem_set_self]
            rfl
          · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hFit),
                List.set_eq_of_length_le (hLen ▸ Nat.le_of_not_gt hFit)]
            exact hp _ hj
        · rw [List.getElem?_set_ne he,List.getElem?_set_ne he]
          exact hp _ hj
  refine ⟨(s.writePads_length _ _).trans (h.size.trans (t.writePads_length _ _).symm),h.controls,?_⟩
  exact run (List.finRange rows) s.pads t.pads h.size h.live

/-- Read the same ordered physical packet bank under the two original fallback records. -/
theorem readKeys (h : CCZEffectivePadAgreement slots left right s t) {roles : ℕ} {l r : List Str}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (originL : Fin roles → NativeRosterKeyOrigin v l) (originR : Fin roles → NativeRosterKeyOrigin v r)
    (hSlots : ∀ j, packetKeyAddress place (by positivity) j ∈ slots)
    (hl : ∀ j, nativeCCZFallbackPad (originL j) = left (packetKeyAddress place (by positivity) j))
    (hr : ∀ j, nativeCCZFallbackPad (originR j) = right (packetKeyAddress place (by positivity) j)) :
    s.live place originL = t.live place originR := by
  funext j
  let addr :=  packetKeyAddress place (by positivity) j
  change (s.pads[addr]?.getD none).getD (nativeCCZFallbackPad (originL j)) =
    (t.pads[addr]?.getD none).getD (nativeCCZFallbackPad (originR j))
  rw [hl,hr,h.live _ (hSlots j)]

theorem applyPatch (h : CCZEffectivePadAgreement slots left right s t) {reads writes : ℕ} {l r : List Str}
    (P : NativeCCZPlacedUse v reads writes ambient l) (Q : NativeCCZPlacedUse v reads writes ambient r)
    (hWrite : P.write = Q.write) (keys : Option (RegisterKeys v writes)) :
    Option.Rel (CCZEffectivePadAgreement slots left right) (P.applyPatch s keys) (Q.applyPatch t keys) := by
  unfold NativeCCZPlacedUse.applyPatch
  rw [← hWrite]
  cases keys with
  | none => exact Option.Rel.none
  | some keys => exact Option.Rel.some (h.writePads _ keys)

theorem applyControl (h : CCZEffectivePadAgreement slots left right s t) (i : ℕ) (answer : Option (Bool × Bool)) :
    Option.Rel (CCZEffectivePadAgreement slots left right)
      (answer.map fun bits => s.writeControl i [bits.1,bits.2]) (answer.map fun bits => t.writeControl i [bits.1,bits.2]) := by
  cases answer with
  | none => exact Option.Rel.none
  | some bits => exact Option.Rel.some (h.writeControl i [bits.1,bits.2])

end CCZEffectivePadAgreement

/-- A native use cut preserves effective pad agreement and equal controls while the original
records of already installed pads and unobserved slots can vary independently. -/
theorem nativeCCZUseAdvance_effectiveAgreement {v ambient : ℕ} {l r : List Str} {slots : Set ℕ}
    {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient l)
    (Q : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r)
    (s t : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell : ℕ)
    (h : CCZEffectivePadAgreement slots fallbackL fallbackR s t)
    (hRead : P.read = Q.read) (hWrite : P.write = Q.write)
    (hReadSlots : ∀ i, packetKeyAddress P.read (by positivity) i ∈ slots)
    (hWriteSlots : ∀ i, packetKeyAddress P.write (by positivity) i ∈ slots)
    (hReadL : ∀ i, nativeCCZFallbackPad (P.readOrigin i) = fallbackL (packetKeyAddress P.read (by positivity) i))
    (hReadR : ∀ i, nativeCCZFallbackPad (Q.readOrigin i) = fallbackR (packetKeyAddress Q.read (by positivity) i))
    (hWriteL : ∀ i, nativeCCZFallbackPad (P.writeOrigin i) = fallbackL (packetKeyAddress P.write (by positivity) i))
    (hWriteR : ∀ i, nativeCCZFallbackPad (Q.writeOrigin i) = fallbackR (packetKeyAddress Q.write (by positivity) i)) :
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (nativeCCZUseAdvance split tracks π s raw decoded order cell stage P)
      (nativeCCZUseAdvance split tracks π t raw decoded order cell stage Q) := by
  have hR (a b : NativeCCZKeyState v) (hh : CCZEffectivePadAgreement slots fallbackL fallbackR a b) :
      P.readKeys a = Q.readKeys b := by
    unfold NativeCCZPlacedUse.readKeys
    rw [← hRead]
    exact hh.readKeys P.read _ _ hReadSlots hReadL (hRead ▸ hReadR)
  have hW (a b : NativeCCZKeyState v) (hh : CCZEffectivePadAgreement slots fallbackL fallbackR a b) :
      P.writeKeys a = Q.writeKeys b := by
    unfold NativeCCZPlacedUse.writeKeys
    rw [← hWrite]
    exact hh.readKeys P.write _ _ hWriteSlots hWriteL (hWrite ▸ hWriteR)
  have hPre : CCZEffectivePadAgreement slots fallbackL fallbackR (P.prelude stage s) (Q.prelude stage t) := by
    unfold NativeCCZPlacedUse.prelude
    rw [← hRead,← hR s t h]
    exact h.writePads _ _
  fin_cases stage
  · change Option.Rel _ (P.applyPatch (P.prelude 0 s)
        (nativeCCZAuthenticatedHKeys π (P.readKeys (P.prelude 0 s)) (0 : Fin 6) (1 : Fin 6) (P.writeKeys (P.prelude 0 s) (0 : Fin 1)) raw))
      (Q.applyPatch (Q.prelude 0 t)
        (nativeCCZAuthenticatedHKeys π (Q.readKeys (Q.prelude 0 t)) (0 : Fin 6) (1 : Fin 6) (Q.writeKeys (Q.prelude 0 t) (0 : Fin 1)) raw))
    erw [← hR _ _ hPre,← hW _ _ hPre]
    exact hPre.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .x π (P.readKeys (P.prelude 1 s) (0 : Fin 2)) raw order).map
        (fun bits => (P.prelude 1 s).writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .x π (Q.readKeys (Q.prelude 1 t) (0 : Fin 2)) raw order).map
        (fun bits => (Q.prelude 1 t).writeControl cell [bits.1,bits.2]))
    erw [← hR _ _ hPre]
    exact hPre.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 0 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 0 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .z π (P.readKeys s (0 : Fin 1)) raw order).map
        (fun bits => s.writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .z π (Q.readKeys t (0 : Fin 1)) raw order).map
        (fun bits => t.writeControl cell [bits.1,bits.2]))
    rw [← hR _ _ h]
    exact h.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 1 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 1 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ ((nativeCCZAuthenticatedControl .z π (P.readKeys s (0 : Fin 1)) raw order).map
        (fun bits => s.writeControl cell [bits.1,bits.2]))
      ((nativeCCZAuthenticatedControl .z π (Q.readKeys t (0 : Fin 1)) raw order).map
        (fun bits => t.writeControl cell [bits.1,bits.2]))
    rw [← hR _ _ h]
    exact h.applyControl cell _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 2 π (P.readKeys s) (P.writeKeys s) raw decoded))
      (Q.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 2 π (Q.readKeys t) (Q.writeKeys t) raw decoded))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _
  · change Option.Rel _ (P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) (0 : Fin 2) (1 : Fin 2) (P.writeKeys s (0 : Fin 1)) raw))
      (Q.applyPatch t (nativeCCZAuthenticatedHKeys π (Q.readKeys t) (0 : Fin 2) (1 : Fin 2) (Q.writeKeys t (0 : Fin 1)) raw))
    rw [← hR _ _ h,← hW _ _ h]
    exact h.applyPatch P Q hWrite _

end
end QSampVerif.TriorthogonalCCZ
