import Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity NativeCCZKeyState HonestSourceEval TrapCode
open scoped Classical

noncomputable section

variable {v ambient : ℕ}

/-- Two verifier replays agree in the specified physical pad slots.
Additional packets and earlier raw control cells can remain private
to either replay. -/
def padAgreeOn (slots : Set ℕ) (s t : NativeCCZKeyState v) : Prop :=
  ∀ j ∈ slots, s.pads[j]? = t.pads[j]?

theorem padAgreeOn_writePads {slots : Set ℕ} (s t : NativeCCZKeyState v) (hAgree : padAgreeOn slots s t)
    (hSize : s.pads.length = t.pads.length) {rows : ℕ} (indices : Fin rows → ℕ) (keys : RegisterKeys v rows) :
    padAgreeOn slots (s.writePads indices keys) (t.writePads indices keys) := by
  let go := fun (p : List (Option (Pad (Positions v)))) (r : Fin rows) => p.set (indices r) (some (keys r))
  have run (rs : List (Fin rows)) (p q : List (Option (Pad (Positions v))))
      (hLen : p.length = q.length) (h : ∀ j ∈ slots, p[j]? = q[j]?) :
      ∀ j ∈ slots, (rs.foldl go p)[j]? = (rs.foldl go q)[j]? := by
    induction rs generalizing p q with
    | nil => exact h
    | cons r rest ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      · simpa only [go,List.length_set] using hLen
      · intro j hj
        by_cases he : indices r = j
        · subst j
          unfold go
          by_cases hj' : indices r < p.length
          · have hq : indices r < q.length := hLen ▸ hj'
            rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using hj'),
              List.getElem?_eq_getElem (by simpa only [List.length_set] using hq),
              List.getElem_set_self,List.getElem_set_self]
          · rw [List.set_eq_of_length_le (Nat.le_of_not_gt hj'),
                List.set_eq_of_length_le (hLen ▸ Nat.le_of_not_gt hj')]
            exact h _ hj
        · unfold go
          rw [List.getElem?_set_ne he,List.getElem?_set_ne he]
          exact h j hj
  exact run (List.finRange rows) s.pads t.pads hSize hAgree

def nativeCCZFallbackPad {roster : List Str} (o : NativeRosterKeyOrigin v roster) : Pad (Positions v) :=
  nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row

private theorem live_agree {slots : Set ℕ} {reads : ℕ} {r₁ r₂ : List Str}
    (s t : NativeCCZKeyState v) (hAgree : padAgreeOn slots s t)
    (w : Fin reads × Fin (3*7^v) ↪ Fin ambient)
    (o₁ : Fin reads → NativeRosterKeyOrigin v r₁) (o₂ : Fin reads → NativeRosterKeyOrigin v r₂)
    (hSlots : ∀ i, packetKeyAddress w (by positivity) i ∈ slots)
    (hOrigin : ∀ i, nativeCCZFallbackPad (o₁ i) = nativeCCZFallbackPad (o₂ i)) :
    s.live w o₁ = t.live w o₂ := by
  funext i
  change (s.pads[packetKeyAddress w (by positivity) i]?.getD none).getD (nativeCCZFallbackPad (o₁ i)) =
    (t.pads[packetKeyAddress w (by positivity) i]?.getD none).getD (nativeCCZFallbackPad (o₂ i))
  rw [hAgree _ (hSlots i),hOrigin]

/-- Every strict use cut depends only on the slot-local incoming pads and
the supplied control bit. Equal physical read and write charts and equal
fallback pads transfer an accepted step while preserving slot agreement. -/
theorem nativeCCZUseAdvance_transfer
    {r₁ r₂ : List Str} {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (left : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₁)
    (right : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₂)
    (s t after : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cellLeft cellRight : ℕ)
    (hAgree : padAgreeOn slots s t) (hSize : s.pads.length = t.pads.length)
    (hRead : left.read = right.read) (hWrite : left.write = right.write)
    (hReadSlots : ∀ i, packetKeyAddress left.read (by positivity) i ∈ slots)
    (hWriteSlots : ∀ i, packetKeyAddress left.write (by positivity) i ∈ slots)
    (hReadOrigin : ∀ i, nativeCCZFallbackPad (left.readOrigin i) = nativeCCZFallbackPad (right.readOrigin i))
    (hWriteOrigin : ∀ i, nativeCCZFallbackPad (left.writeOrigin i) = nativeCCZFallbackPad (right.writeOrigin i))
    (hControl : s.controls[cellLeft]? = t.controls[cellRight]?)
    (hLeftCell : cellLeft < s.controls.length) (hRightCell : cellRight < t.controls.length)
    (hStep : nativeCCZUseAdvance split tracks π s raw decoded order cellLeft stage left = some after) :
    ∃ next, nativeCCZUseAdvance split tracks π t raw decoded order cellRight stage right = some next ∧
      padAgreeOn slots after next ∧ after.controls[cellLeft]? = next.controls[cellRight]? := by
  have read_agreed (a b : NativeCCZKeyState v) (h : padAgreeOn slots a b) : left.readKeys a = right.readKeys b := by
    unfold NativeCCZPlacedUse.readKeys
    rw [← hRead]
    exact live_agree a b h left.read _ _ hReadSlots hReadOrigin
  have write_agreed (a b : NativeCCZKeyState v) (h : padAgreeOn slots a b) : left.writeKeys a = right.writeKeys b := by
    unfold NativeCCZPlacedUse.writeKeys
    rw [← hWrite]
    exact live_agree a b h left.write _ _ hWriteSlots hWriteOrigin
  have prelude_agreed : padAgreeOn slots (left.prelude stage s) (right.prelude stage t) := by
    unfold NativeCCZPlacedUse.prelude
    rw [← hRead,← read_agreed s t hAgree]
    exact padAgreeOn_writePads s t hAgree hSize _ _
  have prelude_size : (left.prelude stage s).pads.length = (right.prelude stage t).pads.length :=
    (s.writePads_length _ _).trans (hSize.trans (t.writePads_length _ _).symm)
  have patch (a b : NativeCCZKeyState v) (h : padAgreeOn slots a b) (hLen : a.pads.length = b.pads.length)
      (hc : a.controls[cellLeft]? = b.controls[cellRight]?)
      (keys : Option (RegisterKeys v (cczUseWriteRoleCount stage))) (hp : left.applyPatch a keys = some after) :
      ∃ next, right.applyPatch b keys = some next ∧ padAgreeOn slots after next ∧
        after.controls[cellLeft]? = next.controls[cellRight]? := by
    obtain ⟨k,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    refine ⟨b.writePads (packetKeyAddress right.write (by positivity)) k,rfl,?_,hc⟩
    rw [← hWrite]
    exact padAgreeOn_writePads a b h hLen _ _
  have controls (a b : NativeCCZKeyState v) (h : padAgreeOn slots a b)
      (ha : cellLeft < a.controls.length) (hb : cellRight < b.controls.length) (bits : Option (Bool × Bool))
      (hp : bits.map (fun c => a.writeControl cellLeft [c.1,c.2]) = some after) :
      ∃ next, bits.map (fun c => b.writeControl cellRight [c.1,c.2]) = some next ∧ padAgreeOn slots after next ∧
        after.controls[cellLeft]? = next.controls[cellRight]? := by
    obtain ⟨c,rfl,rfl⟩ := Option.map_eq_some_iff.mp hp
    refine ⟨b.writeControl cellRight [c.1,c.2],rfl,h,?_⟩
    change (a.controls.set cellLeft [c.1,c.2])[cellLeft]? = (b.controls.set cellRight [c.1,c.2])[cellRight]?
    rw [List.getElem?_eq_getElem (by simpa only [List.length_set] using ha),
      List.getElem?_eq_getElem (by simpa only [List.length_set] using hb),List.getElem_set_self,List.getElem_set_self]
  fin_cases stage
  · change left.applyPatch (left.prelude 0 s)
      (nativeCCZAuthenticatedHKeys π (left.readKeys (left.prelude 0 s)) (0 : Fin 6) (1 : Fin 6) (left.writeKeys (left.prelude 0 s) (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch (right.prelude 0 t)
      (nativeCCZAuthenticatedHKeys π (right.readKeys (right.prelude 0 t)) (0 : Fin 6) (1 : Fin 6) (right.writeKeys (right.prelude 0 t) (0 : Fin 1)) raw) = some next ∧ _
    erw [← read_agreed _ _ prelude_agreed,← write_agreed _ _ prelude_agreed]
    exact patch _ _ prelude_agreed prelude_size hControl _ hStep
  · change (nativeCCZAuthenticatedControl .x π (left.readKeys (left.prelude 1 s) (0 : Fin 2)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .x π (right.readKeys (right.prelude 1 t) (0 : Fin 2)) raw order).map _ = some next ∧ _
    erw [← read_agreed _ _ prelude_agreed]
    exact controls _ _ prelude_agreed hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 0 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 0 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change (nativeCCZAuthenticatedControl .z π (left.readKeys s (0 : Fin 1)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .z π (right.readKeys t (0 : Fin 1)) raw order).map _ = some next ∧ _
    rw [← read_agreed s t hAgree]
    exact controls s t hAgree hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 1 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 1 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change (nativeCCZAuthenticatedControl .z π (left.readKeys s (0 : Fin 1)) raw order).map _ = _ at hStep
    change ∃ next, (nativeCCZAuthenticatedControl .z π (right.readKeys t (0 : Fin 1)) raw order).map _ = some next ∧ _
    rw [← read_agreed s t hAgree]
    exact controls s t hAgree hLeftCell hRightCell _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks 2 π (left.readKeys s) (left.writeKeys s) raw decoded) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedControlledKeys split tracks 2 π (right.readKeys t) (right.writeKeys t) raw decoded) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep
  · change left.applyPatch s (nativeCCZAuthenticatedHKeys π (left.readKeys s) (0 : Fin 2) (1 : Fin 2) (left.writeKeys s (0 : Fin 1)) raw) = _ at hStep
    change ∃ next, right.applyPatch t (nativeCCZAuthenticatedHKeys π (right.readKeys t) (0 : Fin 2) (1 : Fin 2) (right.writeKeys t (0 : Fin 1)) raw) = some next ∧ _
    rw [← read_agreed s t hAgree,← write_agreed s t hAgree]
    exact patch s t hAgree hSize hControl _ hStep

end

end QSampVerif.TriorthogonalCCZ
