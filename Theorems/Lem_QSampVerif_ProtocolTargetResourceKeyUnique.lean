import Theorems.Lem_QSampVerif_ProtocolTargetFreshResource

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ Distillation

private theorem targetKeyField_parse (left right tailL tailR : Str)
    (h : selfDelim left ++ tailL = selfDelim right ++ tailR) :
    left = right ∧ tailL = tailR := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,List.cons.inj h |>.2⟩
    | cons b w => change false :: tailL = true :: _ at h; cases (List.cons.inj h).1
  | cons a u ih =>
    cases right with
    | nil => change true :: _ = false :: tailR at h; cases (List.cons.inj h).1
    | cons b w =>
      change true :: a :: (selfDelim u ++ tailL) = true :: b :: (selfDelim w ++ tailR) at h
      obtain ⟨hab,htail⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨hu,hr⟩ := ih w htail
      exact ⟨congrArg₂ List.cons hab hu,hr⟩

/-- Self-delimiting tuple bytes determine the entire list of records,
including records with no key digits. -/
theorem targetRosterTuple_injective : Function.Injective tup := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b tail =>
      cases b <;> simp [tup,selfDelim] at h
  | cons a tail ih =>
    cases b with
    | nil => cases a <;> simp [tup,selfDelim] at h
    | cons b rest =>
      change selfDelim a ++ tup tail = selfDelim b ++ tup rest at h
      obtain ⟨hFirst,hTail⟩ := targetKeyField_parse a b (tup tail) (tup rest) h
      exact congrArg₂ List.cons hFirst (ih hTail)

theorem targetDistillationKeyRecords_injective : Function.Injective distillationKeyRecords := by
  unfold distillationKeyRecords
  exact targetRosterTuple_injective.comp (List.map_injective_iff.mpr (by
    intro a b h
    have hPair := targetRosterTuple_injective h
    exact Prod.ext (List.cons.inj hPair).1 (targetRosterTuple_injective (List.cons.inj (List.cons.inj hPair).2).1)))

/-- The same accepted auxiliary roster bytes fix all original pads
independently of the typed live addresses used when opening the gate. -/
theorem TargetCCZAuxiliaryBank.keyOrigin_bank_eq {v base height : ℕ} {roster : List Str}
    (A B : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) :
    (A.keyOrigin p).bank = (B.keyOrigin p).bank :=
  targetDistillationKeyRecords_injective ((A.original p).symm.trans (B.original p))

/-- The fixed accepted CCZ auxiliary column is identical for any live
chart realizing the same original bank and original fresh placement. -/
theorem targetCCZFreshResource_eq_of_roster {v base height ambient : ℕ} {roster : List Str}
    (A B : TargetCCZAuxiliaryBank v base height roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (place : TargetCCZAuxPacket × Fin (3*7^v) → Fin ambient) :
    let original (R : TargetCCZAuxiliaryBank v base height roster) (p : TargetCCZAuxPacket) :=
      let o := R.keyOrigin p
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
    targetCCZFreshResource π order (original A) place = targetCCZFreshResource π order (original B) place := by
  intro original
  have hKeys : original A = original B := by
    funext p
    change nativePreparedPacketKeys p.kind v (A.keyOrigin p).bank 0 height p.row =
      nativePreparedPacketKeys p.kind v (B.keyOrigin p).bank 0 height p.row
    rw [A.keyOrigin_bank_eq B p]
  rw [hKeys]

end QSampVerif
