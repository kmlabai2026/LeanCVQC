import Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices
import Theorems.Lem_QSampVerif_NativeAdaptivePathJoin

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection

private def completeRoundRecord {n : ℕ} (r : RoundRecord n) : Prop :=
  ∃ step, r.1 = some step ∧ r.2.2.length = step.outW.length

private theorem reply_length_some {n : ℕ} {s : Option (RoundStep n)} {step : RoundStep n}
    (he : s = some step) (q : Outcome s) : (reply s q).length = step.outW.length := by
  cases he
  exact List.length_ofFn

/-- All original recorded replies have the full length of their actual
native step, whenever those steps exist. -/
private theorem adaptiveRecords_complete {P : Prover} (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length) :
    (adaptiveRecords P next start h a tr).length = h ∧
      ∀ r ∈ adaptiveRecords P next start h a tr, completeRoundRecord r := by
  induction h generalizing start tr with
  | zero => simp [adaptiveRecords]
  | succ h ih =>
    obtain ⟨q,tail⟩ := a
    let s := P.steps[start]?
    let head := (next tr,reply s q)
    change ((s,head) :: adaptiveRecords P next (start+1) h tail (tr++[head])).length = h+1 ∧ _
    have hTail := ih (start+1) tail (tr++[head]) (by omega)
    rw [List.length_cons,hTail.1]
    refine ⟨rfl,?_⟩
    intro r hr
    change r ∈ (s,head) :: adaptiveRecords P next (start+1) h tail (tr++[head]) at hr
    rw [List.mem_cons] at hr
    rcases hr with rfl | hr
    · have hs : start < P.steps.length := by omega
      obtain ⟨step,he⟩ : ∃ step, s = some step := ⟨P.steps[start]'hs,List.getElem?_eq_getElem hs⟩
      exact ⟨step,he,reply_length_some he q⟩
    · exact hTail.2 r hr

/-- An arbitrary complete native record reconstructed from its literal
step and raw reply fields. Outside the finite observed window no reply
is read. -/
structure NativePacketPathFields (n : ℕ) where
  step : ℕ → RoundStep n
  msg : ℕ → Str
  raw : ∀ k, Qubits (step k).outW.length

def NativePacketPathFields.record {n : ℕ} (S : NativePacketPathFields n) (k : ℕ) : RoundRecord n :=
  (some (S.step k), S.msg k, List.ofFn (S.raw k))

private def NativePacketPathFields.fromRecords {n : ℕ} (tr : List (RoundRecord n)) : NativePacketPathFields n :=
  let r (k : ℕ) := tr.getD k (none,[],[])
  let step (k : ℕ) := (r k).1.getD ⟨[],[],[]⟩
  ⟨step, fun k => (r k).2.1, fun k i => (r k).2.2.getD i.val false⟩

private theorem NativePacketPathFields.record_fromRecords {n : ℕ} (tr : List (RoundRecord n))
    (k : Fin tr.length) (h : completeRoundRecord tr[k]) :
    (NativePacketPathFields.fromRecords tr).record k = tr[k] := by
  obtain ⟨s,hStep,hReply⟩ := h
  let r := tr[k]
  have hr : tr.getD k.val (none,[],[]) = r := List.getD_eq_getElem _ _ k.isLt
  have hf : ((NativePacketPathFields.fromRecords tr).step k) = s := by
    change (tr.getD k.val (none,[],[])).1.getD ⟨[],[],[]⟩ = _
    rw [hr,hStep]
    rfl
  have hMsg : (NativePacketPathFields.fromRecords tr).msg k = r.2.1 := congrArg (fun a => a.2.1) hr
  have hRaw : (List.ofFn ((NativePacketPathFields.fromRecords tr).raw k)) = r.2.2 := by
    apply List.ext_getElem
    · rw [List.length_ofFn,hf]
      exact hReply.symm
    · intro i hi hi'
      rw [List.getElem_ofFn]
      change ((tr.getD k.val (none,[],[])).2.2).getD i false = _
      rw [hr,List.getD_eq_getElem _ _ hi']
  exact Prod.ext ((congrArg some hf).trans hStep.symm) (Prod.ext hMsg hRaw)

theorem NativePacketReadPath.records_ofFn {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) (k h : ℕ) :
    R.records k h = List.ofFn (fun i : Fin h => (some (R.step (k+i)),R.msg (k+i),List.ofFn (R.raw (k+i)))) := by
  induction h generalizing k with
  | zero => simp only [NativePacketReadPath.records,List.ofFn_zero]
  | succ h ih =>
    rw [NativePacketReadPath.records,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [show k+(i.val+1) = k+1+i.val by omega]

/-- Recover the step, message and complete raw response at each original
cut of the arbitrary prover's actual chronological path. -/
def NativePacketPathFields.adaptive (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) : NativePacketPathFields P.n :=
  NativePacketPathFields.fromRecords (adaptiveRecords P next start h a tr)

/-- The native fields on the suffix of an original joined path use
exactly the predecessor's complete actual transcript. -/
theorem NativePacketPathFields.adaptive_suffix_appendPath (P : Prover) (next : Transcript → Str)
    (start k m : ℕ) (a : Path P start k) (b : Path P (start+k) m) (tr : Transcript) :
    let F := NativePacketPathFields.adaptive P next start (k+m) (appendPath P start k m a b) tr
    let headRecords := adaptiveRecords P next start k a tr
    (⟨fun j => F.step (k+j),fun j => F.msg (k+j),fun j => F.raw (k+j)⟩ : NativePacketPathFields P.n) =
      NativePacketPathFields.adaptive P next (start+k) m b (tr++headRecords.map Prod.snd) := by
  intro F headRecords
  let left := adaptiveRecords P next start (k+m) (appendPath P start k m a b) tr
  let right := adaptiveRecords P next (start+k) m b (tr++headRecords.map Prod.snd)
  have hRecs : left = headRecords ++ right := adaptiveRecords_appendPath P next start k m a b tr
  have hLength : headRecords.length = k := adaptiveRecords_length P next start k a tr
  let empty : RoundRecord P.n := (none,[],[])
  have hAt (j : ℕ) : left.getD (k+j) empty = right.getD j empty := by
    rw [hRecs,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLength,Nat.add_sub_cancel_left]
    rfl
  let build (record : ℕ → RoundRecord P.n) : NativePacketPathFields P.n :=
    ⟨fun j => (record j).1.getD ⟨[],[],[]⟩,fun j => (record j).2.1,fun j i => (record j).2.2.getD i.val false⟩
  exact congrArg build (funext hAt)

/-- For a fixed original path, changing the adaptive sender or prior
preserves all scheduled steps and complete raw response words. -/
theorem NativePacketPathFields.adaptive_changeMessage (P : Prover) (next other : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr tr' : Transcript) :
    let X := NativePacketPathFields.adaptive P next start h a tr
    let Y := NativePacketPathFields.adaptive P other start h a tr'
    {X with msg := Y.msg} = Y := by
  intro X Y
  let takeRaw (r : RoundRecord P.n) := (r.1,r.2.2)
  have hRaw : (adaptiveRecords P next start h a tr).map takeRaw =
      (adaptiveRecords P other start h a tr').map takeRaw := by
    induction h generalizing start tr tr' with
    | zero => rfl
    | succ h ih =>
      obtain ⟨a,tail⟩ := a
      simp only [adaptiveRecords,List.map_cons,takeRaw]
      exact congrArg (List.cons (P.steps[start]?,reply P.steps[start]? a)) (ih (start+1) tail _ _)
  let l := adaptiveRecords P next start h a tr
  let r := adaptiveRecords P other start h a tr'
  let fallback : RoundRecord P.n := (none,[],[])
  have he : (fun k => takeRaw (l.getD k fallback)) = (fun k => takeRaw (r.getD k fallback)) := by
    funext k
    have hh := congrArg (fun (q : List (Option (RoundStep P.n) × Str)) => q.getD k (takeRaw fallback)) hRaw
    simpa only [List.getD_map] using hh
  let make (data : ℕ → Option (RoundStep P.n) × Str) (msg : ℕ → Str) : NativePacketPathFields P.n :=
    ⟨fun k => (data k).1.getD ⟨[],[],[]⟩,msg,fun k j => (data k).2.getD j.val false⟩
  change make (fun k => takeRaw (l.getD k fallback)) Y.msg = make (fun k => takeRaw (r.getD k fallback)) Y.msg
  exact congrArg (make · Y.msg) he

/-- The adaptive field reader uses the actual scheduled step, with the
empty response clock only when the original schedule has run out. -/
theorem NativePacketPathFields.adaptive_step (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (k : ℕ) (hk : k < h) :
    (NativePacketPathFields.adaptive P next start h a tr).step k = P.steps[start+k]?.getD ⟨[],[],[]⟩ := by
  let L := adaptiveRecords P next start h a tr
  have hp : k < L.length := (adaptiveRecords_length P next start h a tr).symm ▸ hk
  have hAt := (adaptiveRecords_at P next start h a tr k L[k] (List.getElem?_eq_getElem hp)).1
  change (L.getD k (none,[],[])).1.getD ⟨[],[],[]⟩ = _
  rw [List.getD_eq_getElem _ _ hp,hAt]

/-- At a scheduled native step, the fields recover the original whole
record on the observed adaptive word. -/
theorem NativePacketPathFields.adaptive_record_eq_getD (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length) (k : ℕ) (hk : k < h) :
    (NativePacketPathFields.adaptive P next start h a tr).record k =
      (adaptiveRecords P next start h a tr).getD k (none,[],[]) := by
  let rows := adaptiveRecords P next start h a tr
  obtain ⟨hSize,hComplete⟩ := adaptiveRecords_complete next start h a tr hLen
  have hj : k < rows.length := hSize.symm ▸ hk
  change _ = rows.getD k (none,[],[])
  rw [List.getD_eq_getElem _ _ hj]
  exact NativePacketPathFields.record_fromRecords rows ⟨k,hj⟩ (hComplete _ (List.getElem_mem hj))

/-- The packet field reader has the same complete raw reply as the
literal adaptive path, including its empty reply at a missing step. -/
theorem NativePacketPathFields.adaptive_raw_at (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (k : ℕ) (hk : k < h) :
    let full := tr ++ (adaptiveRecords P next start h a tr).map Prod.snd
    List.ofFn ((NativePacketPathFields.adaptive P next start h a tr).raw k) =
      (full.getD (tr.length+k) ([],[])).2 := by
  intro full
  let records := adaptiveRecords P next start h a tr
  have hk' : k < records.length := (adaptiveRecords_length P next start h a tr).symm ▸ hk
  let r := records[k]'hk'
  have hRecord : records[k]? = some r := List.getElem?_eq_getElem hk'
  have hLength := (adaptiveRecords_at P next start h a tr k r hRecord).2.2
  have hFull : full[tr.length+k]? = some r.2 := by
    change (tr++records.map Prod.snd)[tr.length+k]? = _
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem?_map,hRecord]
    rfl
  rw [List.getD_eq_getElem?_getD,hFull,Option.getD_some]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    change ((records.getD k (none,[],[])).1.getD ⟨[],[],[]⟩).outW.length = r.2.2.length
    rw [List.getD_eq_getElem _ _ hk']
    change (r.1.getD ⟨[],[],[]⟩).outW.length = r.2.2.length
    cases he : r.1 <;> simpa [he] using hLength.symm
  · intro i hi hi'
    rw [List.getElem_ofFn]
    change (records.getD k (none,[],[])).2.2.getD i false = r.2.2[i]
    rw [List.getD_eq_getElem _ _ hk']
    exact List.getD_eq_getElem _ _ hi'

def NativePacketPathFields.readPath {n : ℕ} {m : ℕ → ℕ} (S : NativePacketPathFields n)
    (select : ∀ k, Qubits (S.step k).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) : NativePacketReadPath n m :=
  ⟨S.step,S.msg,S.raw,select,accept⟩

/-- The first part of a joined original path reads exactly the
complete scheduled records of its original first part. -/
theorem NativePacketPathFields.adaptive_readPath_records_appendPath_left (P : Prover) (next : Transcript → Str)
    (start k m : ℕ) (a : Path P start k) (b : Path P (start+k) m) (tr : Transcript)
    (hLength : start+(k+m) ≤ P.steps.length) {w : ℕ → ℕ} :
    let F := NativePacketPathFields.adaptive P next start (k+m) (appendPath P start k m a b) tr
    ∀ (select : ∀ j, Qubits (F.step j).outW.length → NativeMeasuredWord (w j))
      (accept : ∀ j, Finset (NativeMeasuredWord (w j))),
    (F.readPath select accept).records 0 k = adaptiveRecords P next start k a tr := by
  intro F select accept
  let all := adaptiveRecords P next start (k+m) (appendPath P start k m a b) tr
  let headRecords := adaptiveRecords P next start k a tr
  let tail := adaptiveRecords P next (start+k) m b (tr++headRecords.map Prod.snd)
  have hAll : all = headRecords ++ tail := adaptiveRecords_appendPath P next start k m a b tr
  have hHead : headRecords.length = k := adaptiveRecords_length P next start k a tr
  have hComplete := adaptiveRecords_complete next start (k+m) (appendPath P start k m a b) tr hLength
  rw [NativePacketReadPath.records_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hHead.symm
  · intro i hi hj
    change i < headRecords.length at hj
    have hAll' : i < all.length := by
      rw [hAll,List.length_append]
      exact hj.trans_le (Nat.le_add_right _ _)
    have h := NativePacketPathFields.record_fromRecords all ⟨i,hAll'⟩
      (hComplete.2 _ (List.getElem_mem hAll'))
    rw [List.getElem_ofFn]
    change F.record (0+i) = headRecords[i]
    rw [Nat.zero_add]
    have he : F.record i = all[i] := h
    have hFind : all[i]? = headRecords[i]? := by rw [hAll,List.getElem?_append_left hj]
    exact he.trans (Option.some.inj ((List.getElem?_eq_getElem hAll').symm.trans
      (hFind.trans (List.getElem?_eq_getElem hj))))

/-- The packet read chart of an actual complete path has exactly the
verifier announcements and full prover reports of the literal record. -/
theorem NativePacketPathFields.adaptive_readPath_records (P : Prover) (next : Transcript → Str)
    (start h : ℕ) (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length)
    {m : ℕ → ℕ}
    (select : ∀ k, Qubits (((NativePacketPathFields.adaptive P next start h a tr).step k).outW.length) →
      NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) :
    ((NativePacketPathFields.adaptive P next start h a tr).readPath select accept).records 0 h =
      adaptiveRecords P next start h a tr := by
  let L := adaptiveRecords P next start h a tr
  have hL := adaptiveRecords_complete next start h a tr hLen
  let S := NativePacketPathFields.adaptive P next start h a tr
  rw [NativePacketReadPath.records_ofFn]
  change List.ofFn (fun i : Fin h => S.record (0+i.val)) = L
  simp only [Nat.zero_add]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hL.1.symm
  · intro i hi hi'
    rw [List.getElem_ofFn]
    exact NativePacketPathFields.record_fromRecords L ⟨i,hi'⟩ (hL.2 _ (List.getElem_mem hi'))

private abbrev WordPad (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

/-- The sorted original tape tests every cut with that cut's complete
native reply and the corresponding strict hidden acceptance fibre. -/
theorem NativePacketReadPath.passes_table {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (k h : ℕ) (p : ∀ i : Fin h, WordPad m (k+i)) :
    R.passes k h (futureUseMasksEquiv m k h p) ↔
      ∀ i : Fin h, R.select (k+i) (R.raw (k+i)) + (p i).1 ∈ R.accept (k+i) := by
  induction h generalizing k with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : WordPad m ((k+1)+i) := cast (congrArg (WordPad m) (e i)) (p i.succ)
    let zero : Fin (h+1) := ⟨0,Nat.zero_lt_succ _⟩
    change ((R.select (k+zero.val) (R.raw (k+zero.val)) + (p zero).1 ∈ R.accept (k+zero.val)) ∧
      R.passes (k+1) h (futureUseMasksEquiv m (k+1) h tail)) ↔ _
    rw [ih (k+1) tail,Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    have hCast {a b : ℕ} (eq : a = b) (q : WordPad m a) :
        R.select b (R.raw b) + (cast (congrArg (WordPad m) eq) q).1 ∈ R.accept b ↔
          R.select a (R.raw a) + q.1 ∈ R.accept a := by cases eq; rfl
    exact hCast (e i) (p i.succ)

end QSampVerif.NativeFixedTranscript
