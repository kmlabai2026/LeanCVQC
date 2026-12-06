import Theorems.Lem_QSampVerif_ProtocolCCZUseRoundPayload
import Theorems.Lem_QSampVerif_CCZNativeUseOutputRows
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlQuotient

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary UnaryTupleArithmetic

def cczUseWriteRoleCount (s : Fin 10) : ℕ := ![1,0,1,5,1,0,5,0,5,1] s

theorem cczUseWriteRoleCount_eq (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14) (s : Fin 10) :
    (cczUseUpdateChoices tracks i s).length = cczUseWriteRoleCount s := by
  fin_cases s <;> rfl

private noncomputable def useHAdvance {v reads ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads 1 ambient roster) (a b : Fin reads) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (raw : Str) : Option (NativeCCZKeyState v) :=
  P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw)

private noncomputable def useControlAdvance {v reads ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads 0 ambient roster) (B : MeasurementBasis) (measured : Fin reads)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (order : Bool) (cell : ℕ) :
    Option (NativeCCZKeyState v) :=
  (nativeCCZAuthenticatedControl B π (P.readKeys s measured) raw order).map fun bits => s.writeControl cell [bits.1,bits.2]

private noncomputable def useCNOTAdvance {v ambient : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v 16 5 ambient roster) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (raw : Str) (decoded : Bool) : Option (NativeCCZKeyState v) :=
  P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks g π (P.readKeys s) (P.writeKeys s) raw decoded)

/-- The ten literal feedback transitions, including the two grouped
unconditional CNOT preludes and the three private direct controls. -/
noncomputable def nativeCCZUseAdvance {v ambient : ℕ} {roster : List Str} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v)
    (raw : Str) (decoded order : Bool) (cell : ℕ) :
    (stage : Fin 10) → NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster →
      Option (NativeCCZKeyState v)
  | ⟨0,_⟩,P => useHAdvance P (0 : Fin 6) (1 : Fin 6) π (P.prelude 0 s) raw
  | ⟨1,_⟩,P => useControlAdvance P .x (0 : Fin 2) π (P.prelude 1 s) raw order cell
  | ⟨2,_⟩,P => useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw
  | ⟨3,_⟩,P => useCNOTAdvance P split tracks 0 π s raw decoded
  | ⟨4,_⟩,P => useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw
  | ⟨5,_⟩,P => useControlAdvance P .z (0 : Fin 1) π s raw order cell
  | ⟨6,_⟩,P => useCNOTAdvance P split tracks 1 π s raw decoded
  | ⟨7,_⟩,P => useControlAdvance P .z (0 : Fin 1) π s raw order cell
  | ⟨8,_⟩,P => useCNOTAdvance P split tracks 2 π s raw decoded
  | ⟨9,_⟩,P => useHAdvance P (0 : Fin 2) (1 : Fin 2) π s raw

/-- Subsequent literal gadget feedback commutes with forgetting the
private bits of earlier gadgets. Its current selected read, key patch,
and authenticated decoded feedback have the original values. -/
theorem nativeCCZUseAdvance_forgetPrivateBefore {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str)
    (decoded order : Bool) (cell cells : ℕ) (h : cells ≤ cell) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster) :
    (nativeCCZUseAdvance split tracks π s raw decoded order cell stage P).map (NativeCCZKeyState.forgetPrivateBefore cells) =
      nativeCCZUseAdvance split tracks π (s.forgetPrivateBefore cells) raw decoded order cell stage P := by
  have hPrelude (t : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount t) (cczUseWriteRoleCount t) ambient roster) :
      (P.prelude t s).forgetPrivateBefore cells = P.prelude t (s.forgetPrivateBefore cells) := rfl
  fin_cases stage <;>
    simp only [nativeCCZUseAdvance,useHAdvance,useControlAdvance,useCNOTAdvance,NativeCCZPlacedUse.applyPatch]
  all_goals
    try rw [← hPrelude]
    rw [Option.map_map]
    apply congrArg (fun f => Option.map f _) (funext fun _ => ?_)
    first | exact NativeCCZKeyState.forgetPrivateBefore_writePads _ _ _ _
          | exact NativeCCZKeyState.forgetPrivateBefore_writeControl _ _ _ _ h

/-- The original use feedback depends on the physical read and write
slots and their effective keys, including keys changed by the prelude. -/
theorem nativeCCZUseAdvance_eq_of_placements_keys {v ambient : ℕ} {r₁ r₂ : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str)
    (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₁)
    (Q : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient r₂)
    (hRead : P.read = Q.read) (hWrite : P.write = Q.write)
    (hReadKeys : ∀ z, P.readKeys z = Q.readKeys z) (hWriteKeys : ∀ z, P.writeKeys z = Q.writeKeys z) :
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage P =
      nativeCCZUseAdvance split tracks π s raw decoded order cell stage Q := by
  have hPrelude : P.prelude stage s = Q.prelude stage s := by
    unfold NativeCCZPlacedUse.prelude
    rw [hRead,hReadKeys]
  fin_cases stage <;> simp only [nativeCCZUseAdvance,useHAdvance,useControlAdvance,useCNOTAdvance,
    NativeCCZPlacedUse.applyPatch,hWrite]
  all_goals
    try erw [hPrelude]
    erw [hReadKeys]
    try erw [hWriteKeys]
    try rfl

/-- Number of authenticated report packets consumed by the native
feedback at a given physical cut. The prelude's extra rows are untouched
by the strict decoder. -/
def nativeCCZUseFeedbackPackets (stage : Fin 10) : ℕ :=
  ![2,1,2,16,2,1,16,1,16,2] stage

/-- Every accepted native use transition has the full authenticated reply. -/
theorem nativeCCZUseAdvance_width_of_some {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (raw : Str) (t : NativeCCZKeyState v)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some t) :
    nativeCCZUseFeedbackPackets stage*(3*7^v) ≤ raw.length := by
  have hH {rows : ℕ} (P : NativeCCZPlacedUse v rows 1 ambient roster) (a b : Fin rows) (s : NativeCCZKeyState v)
      (he : useHAdvance P a b π s raw = some t) : 2*(3*7^v) ≤ raw.length := by
    by_contra hShort
    simp [useHAdvance,nativeCCZAuthenticatedHKeys,hShort,NativeCCZPlacedUse.applyPatch] at he
  have hD {rows : ℕ} (P : NativeCCZPlacedUse v rows 0 ambient roster) (B : MeasurementBasis)
      (a : Fin rows) (s : NativeCCZKeyState v) (he : useControlAdvance P B a π s raw order cell = some t) :
      3*7^v ≤ raw.length := by
    by_contra hShort
    simp [useControlAdvance,nativeCCZAuthenticatedControl,hShort] at he
  have hC (P : NativeCCZPlacedUse v 16 5 ambient roster) (g : Fin 3)
      (he : useCNOTAdvance P split tracks g π s raw decoded = some t) : 16*(3*7^v) ≤ raw.length := by
    by_contra hShort
    simp [useCNOTAdvance,nativeCCZAuthenticatedControlledKeys,hShort,NativeCCZPlacedUse.applyPatch] at he
  fin_cases stage
  · exact hH P _ _ _ h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .x _ _ h
  · exact hH P _ _ _ h
  · exact hC P 0 h
  · exact hH P _ _ _ h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .z _ _ h
  · exact hC P 1 h
  · change 1*(3*7^v) ≤ raw.length
    rw [Nat.one_mul]
    exact hD P .z _ _ h
  · exact hC P 2 h
  · exact hH P _ _ _ h

private theorem feedbackPrefix_guard {n : ℕ} {raw other : Str} (h : raw.take n = other.take n) :
    n ≤ raw.length ↔ n ≤ other.length := by
  have he := congrArg List.length h
  simp only [List.length_take] at he
  omega

private theorem feedbackPrefix_word {n : ℕ} {raw other : Str} (h : raw.take n = other.take n) :
    (fun j : Fin n => raw.getD j.val false) = fun j => other.getD j.val false := by
  funext j
  have hej := congrArg (fun a : Str => a.getD j.val false) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt j.isLt] using hej

/-- The literal CCZ state advance depends on exactly the authenticated
prefix of the original reply, including its short-reply guard. -/
theorem nativeCCZUseAdvance_prefix_congr {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (decoded order : Bool) (cell : ℕ) (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (raw other : Str)
    (hPrefix : raw.take (nativeCCZUseFeedbackPackets stage*(3*7^v)) =
      other.take (nativeCCZUseFeedbackPackets stage*(3*7^v))) :
    nativeCCZUseAdvance split tracks π s raw decoded order cell stage P =
      nativeCCZUseAdvance split tracks π s other decoded order cell stage P := by
  have hH {rows : ℕ} (keys : RegisterKeys v rows) (a b : Fin rows) (output : Pad (Positions v))
      (h : raw.take (2*(3*7^v)) = other.take (2*(3*7^v))) :
      nativeCCZAuthenticatedHKeys π keys a b output raw = nativeCCZAuthenticatedHKeys π keys a b output other := by
    unfold nativeCCZAuthenticatedHKeys
    rw [if_congr (feedbackPrefix_guard h) rfl rfl,feedbackPrefix_word h]
  have hC (g : Fin 3) (keys : RegisterKeys v 16) (out : RegisterKeys v 5)
      (h : raw.take (16*(3*7^v)) = other.take (16*(3*7^v))) :
      nativeCCZAuthenticatedControlledKeys split tracks g π keys out raw decoded =
        nativeCCZAuthenticatedControlledKeys split tracks g π keys out other decoded := by
    unfold nativeCCZAuthenticatedControlledKeys
    rw [if_congr (feedbackPrefix_guard h) rfl rfl,feedbackPrefix_word h]
  have hD (B : MeasurementBasis) (key : Pad (Positions v))
      (h : raw.take (3*7^v) = other.take (3*7^v)) :
      nativeCCZAuthenticatedControl B π key raw order = nativeCCZAuthenticatedControl B π key other order := by
    unfold nativeCCZAuthenticatedControl
    rw [if_congr (feedbackPrefix_guard h) rfl rfl]
    have hw : (fun j : Fin (1*(3*7^v)) => raw.getD j.val false) = fun j => other.getD j.val false :=
      feedbackPrefix_word (by simpa only [Nat.one_mul] using h)
    exact if_congr Iff.rfl (congrArg (fun input =>
      (B.decode v π key (nativeRawPacket (reports := 1) input 0)).map fun c => (c,xor c order)) hw) rfl
  have hUseH {reads : ℕ} (placed : NativeCCZPlacedUse v reads 1 ambient roster) (a b : Fin reads)
      (state : NativeCCZKeyState v)
      (h : raw.take (2*(3*7^v)) = other.take (2*(3*7^v))) :
      useHAdvance placed a b π state raw = useHAdvance placed a b π state other :=
    congrArg (placed.applyPatch state) (hH (placed.readKeys state) a b (placed.writeKeys state 0) h)
  have hUseC (placed : NativeCCZPlacedUse v 16 5 ambient roster) (g : Fin 3)
      (h : raw.take (16*(3*7^v)) = other.take (16*(3*7^v))) :
      useCNOTAdvance placed split tracks g π s raw decoded = useCNOTAdvance placed split tracks g π s other decoded :=
    congrArg (placed.applyPatch s) (hC g (placed.readKeys s) (placed.writeKeys s) h)
  have hUseD {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (B : MeasurementBasis)
      (a : Fin reads) (state : NativeCCZKeyState v)
      (h : raw.take (1*(3*7^v)) = other.take (1*(3*7^v))) :
      useControlAdvance placed B a π state raw order cell = useControlAdvance placed B a π state other order cell :=
    congrArg (Option.map fun bits : Bool × Bool => state.writeControl cell [bits.1,bits.2])
      (hD B (placed.readKeys state a) (by simpa only [Nat.one_mul] using h))
  fin_cases stage
  · exact hUseH P (0 : Fin 6) (1 : Fin 6) (P.prelude 0 s) hPrefix
  · exact hUseD P .x (0 : Fin 2) (P.prelude 1 s) hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix
  · exact hUseC P 0 hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix
  · exact hUseD P .z (0 : Fin 1) s hPrefix
  · exact hUseC P 1 hPrefix
  · exact hUseD P .z (0 : Fin 1) s hPrefix
  · exact hUseC P 2 hPrefix
  · exact hUseH P (0 : Fin 2) (1 : Fin 2) s hPrefix

/-- The only control-cell writes occur on the three direct readouts.
All other cells retain their recorded original bits on a passing step. -/
theorem nativeCCZUseAdvance_control_at {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (s q : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell j : ℕ)
    (hMiss : stage.val = 1 ∨ stage.val = 5 ∨ stage.val = 7 → cell ≠ j)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some q) :
    q.controls[j]? = s.controls[j]? := by
  have hPatch {reads writes : ℕ} (placed : NativeCCZPlacedUse v reads writes ambient roster)
      (above : NativeCCZKeyState v) (data : Option (RegisterKeys v writes))
      (he : placed.applyPatch above data = some q) : q.controls[j]? = above.controls[j]? := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  have hControl {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (basis : MeasurementBasis)
      (r : Fin reads) (above : NativeCCZKeyState v) (hNe : cell ≠ j)
      (he : useControlAdvance placed basis r π above raw order cell = some q) : q.controls[j]? = above.controls[j]? := by
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp he
    exact List.getElem?_set_ne hNe
  fin_cases stage
  · exact hPatch P (P.prelude 0 s) _ h
  · exact hControl P .x (0 : Fin 2) (P.prelude 1 s) (hMiss (Or.inl rfl)) h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h
  · exact hControl P .z (0 : Fin 1) s (hMiss (Or.inr (Or.inl rfl))) h
  · exact hPatch P _ _ h
  · exact hControl P .z (0 : Fin 1) s (hMiss (Or.inr (Or.inr rfl))) h
  · exact hPatch P _ _ h
  · exact hPatch P _ _ h

/-- Feedback on one original native cut preserves the pad at any physical
slot outside the cut's read and write rows. -/
theorem nativeCCZUseAdvance_pad_away {v ambient : ℕ} {roster : List Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (stage : Fin 10) (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (s q : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell j : ℕ)
    (hSize : s.pads.length = ambient) (hSlot : j < ambient)
    (hRead : ∀ r, packetKeyAddress P.read (by positivity) r ≠ j)
    (hWrite : ∀ r, packetKeyAddress P.write (by positivity) r ≠ j)
    (h : nativeCCZUseAdvance split tracks π s raw decoded order cell stage P = some q) :
    q.pads[j]? = s.pads[j]? := by
  have hKeep {rows : ℕ} (t : NativeCCZKeyState v) (hLen : t.pads.length = ambient)
      (place : Fin rows × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v rows)
      (hAway : ∀ r, packetKeyAddress place (by positivity) r ≠ j) :
      (t.writePads (packetKeyAddress place (by positivity)) keys).pads[j]? = t.pads[j]? := by
    let addr := packetKeyAddress place (by positivity)
    let updated := t.writePads addr keys
    have hFit : j < t.pads.length := hLen ▸ hSlot
    have hNext : j < updated.pads.length := by rw [NativeCCZKeyState.writePads_length]; exact hFit
    change updated.pads[j]? = t.pads[j]?
    rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
    exact congrArg some (nativePadSlotsWrite_retains addr _ _ j hFit hAway)
  have hPatch {reads writes : ℕ} (placed : NativeCCZPlacedUse v reads writes ambient roster)
      (above : NativeCCZKeyState v) (hLen : above.pads.length = ambient)
      (hAway : ∀ r, packetKeyAddress placed.write (by positivity) r ≠ j)
      (data : Option (RegisterKeys v writes)) (he : placed.applyPatch above data = some q) :
      q.pads[j]? = above.pads[j]? := by
    obtain ⟨keys,_,rfl⟩ := Option.map_eq_some_iff.mp he
    exact hKeep above hLen placed.write keys hAway
  have hControl {reads : ℕ} (placed : NativeCCZPlacedUse v reads 0 ambient roster) (basis : MeasurementBasis)
      (r : Fin reads) (above : NativeCCZKeyState v) (he : useControlAdvance placed basis r π above raw order cell = some q) :
      q.pads[j]? = above.pads[j]? := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    rfl
  have hPrelude : (P.prelude stage s).pads[j]? = s.pads[j]? := hKeep s hSize P.read _ hRead
  have hPreludeSize : (P.prelude stage s).pads.length = ambient :=
    (NativeCCZKeyState.writePads_length s _ _).trans hSize
  fin_cases stage
  · exact (hPatch P (P.prelude 0 s) hPreludeSize hWrite _ h).trans hPrelude
  · exact (hControl P .x (0 : Fin 2) (P.prelude 1 s) h).trans hPrelude
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h
  · exact hControl P .z (0 : Fin 1) s h
  · exact hPatch P s hSize hWrite _ h
  · exact hControl P .z (0 : Fin 1) s h
  · exact hPatch P s hSize hWrite _ h
  · exact hPatch P s hSize hWrite _ h

/-- Exact runtime for a CCZ injection stage. Both the distillation tree and
each compiled target use can pass the same physical packet context. -/
theorem nativeCCZUseStageReplay_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (stage : Fin 10)
      (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (cell : ℕ),
      s.pads.length = ambient → cell < s.controls.length →
      f (tup [unary stage.val,tup [P.payload (cczUseReplyContext π raw decoded order) cell,s.verifierState.code]]) =
        encOpt ((nativeCCZUseAdvance split tracks π s raw decoded order cell stage P).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨padArgs,hPadArgs,hPad⟩ := nativeCCZUseReplyArgs_polytime false
  obtain ⟨controlArgs,hControlArgs,hControl⟩ := nativeCCZUseReplyArgs_polytime true
  obtain ⟨h6,hH6,hh6⟩ := nativeCCZUseHadamardStep_polytime 6 0 1
  obtain ⟨h2,hH2,hh2⟩ := nativeCCZUseHadamardStep_polytime 2 0 1
  obtain ⟨directX,hDirectX,hx⟩ := nativeCCZUseDirectStep_polytime .x 2 0
  obtain ⟨directZ,hDirectZ,hz⟩ := nativeCCZUseDirectStep_polytime .z 1 0
  choose ctrl hCtrl hc using nativeCCZUseControlledStep_polytime split tracks
  obtain ⟨first,hFirst,hf⟩ := nativeCCZUsePreludedStep_polytime 0 (hH6.comp hPadArgs)
  obtain ⟨second,hSecond,hs⟩ := nativeCCZUsePreludedStep_polytime 1 (hDirectX.comp hControlArgs)
  let one : Fin 10 → Str → Str := ![first,second,h2 ∘ padArgs,ctrl 0 ∘ padArgs,h2 ∘ padArgs,
    directZ ∘ controlArgs,ctrl 1 ∘ padArgs,directZ ∘ controlArgs,ctrl 2 ∘ padArgs,h2 ∘ padArgs]
  have hOne (j : Fin 10) : PolyTimeComputable (one j) := by
    fin_cases j
    · exact hFirst
    · exact hSecond
    · exact hH2.comp hPadArgs
    · exact (hCtrl 0).comp hPadArgs
    · exact hH2.comp hPadArgs
    · exact hDirectZ.comp hControlArgs
    · exact (hCtrl 1).comp hPadArgs
    · exact hDirectZ.comp hControlArgs
    · exact (hCtrl 2).comp hPadArgs
    · exact hH2.comp hPadArgs
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  let cs (w : Str) := tup (List.ofFn fun j => one j (pair 1 w))
  have hCs : PolyTimeComputable cs := by
    have h := tuple_polytime (List.ofFn fun j => one j ∘ pair 1) (fun g hg => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hOne j).comp (hPair 1))
    simpa only [cs,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [pair 0 w,cs w]),hLookup.comp ((hPair 0).tup2 hCs),?_⟩
  intro v ambient roster stage P π s raw decoded order cell hLen hIndex
  let ctx := cczUseReplyContext π raw decoded order
  let payload := P.payload ctx cell
  let request := tup [payload,s.verifierState.code]
  let w := tup [unary stage.val,request]
  have h0 : pair 0 w = unary stage.val := hp 0 ![unary stage.val,request]
  have h1 : pair 1 w = request := hp 1 ![unary stage.val,request]
  have hCs' : cs w = tup (List.ofFn fun j => one j request) := by
    change tup (List.ofFn fun j => one j (pair 1 w)) = _
    rw [h1]
  change lookup (tup [pair 0 w,cs w]) = _
  rw [h0,hCs',hl _ _ (by simp),List.getElem_ofFn]
  have hPost (t : Fin 10) (W : ℕ) (B : NativeCCZPlacedUse v (cczUseReadRoleCount t) W ambient roster) :
      (B.prelude t s).pads.length = ambient := (s.writePads_length _ _).trans hLen
  fin_cases stage
  · change first request = _
    rw [show first request = h6 (padArgs (tup [P.payload ctx cell,(P.prelude 0 s).verifierState.code])) from hf P ctx cell s hLen,hPad]
    exact hh6 P π (P.prelude 0 s) raw decoded order (hPost 0 1 P)
  · change second request = _
    rw [show second request = directX (controlArgs (tup [P.payload ctx cell,(P.prelude 1 s).verifierState.code])) from hs P ctx cell s hLen,hControl]
    rw [if_pos rfl]
    have he := hx P π (P.prelude 1 s) raw decoded order cell (hPost 1 0 P) hIndex
    change directX (P.controlInput ctx (P.prelude 1 s) cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen
  · change ctrl 0 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 0 P π s raw decoded order hLen
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen
  · change directZ (controlArgs request) = _
    rw [show controlArgs request = P.controlInput ctx s cell from hControl P ctx cell s]
    have he := hz P π s raw decoded order cell hLen hIndex
    change directZ (P.controlInput ctx s cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change ctrl 1 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 1 P π s raw decoded order hLen
  · change directZ (controlArgs request) = _
    rw [show controlArgs request = P.controlInput ctx s cell from hControl P ctx cell s]
    have he := hz P π s raw decoded order cell hLen hIndex
    change directZ (P.controlInput ctx s cell) = _ at he
    rw [he]
    simp only [nativeCCZUseAdvance,useControlAdvance,Option.map_map,Function.comp_def]
    rfl
  · change ctrl 2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hc 2 P π s raw decoded order hLen
  · change h2 (padArgs request) = _
    rw [show padArgs request = P.input ctx s from hPad P ctx cell s]
    exact hh2 P π s raw decoded order hLen

end QSampVerif.TriorthogonalCCZ
