import Theorems.Lem_QSampVerif_NativeSourceScheduledFormat
import Theorems.Lem_QSampVerif_NativeMarkedPrefixCounterPorts

set_option autoImplicit false
set_option maxHeartbeats 2250000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedRuntimeAttempt MarkedReplyPorts HonestSourceEval

private theorem sourceTuple_length {n : ℕ} (w : List (Template n)) :
    (tuple w).length = 2*(w.map List.length).sum+w.length := by
  have hPad (u : Template n) : (pad u).length = 2*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih => simp [pad,List.length_flatMap,Nat.mul_succ]; omega
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [tuple,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,List.map_cons,List.sum_cons]
    change (pad a).length + 1 + (tuple w).length = _
    rw [hPad,ih]
    omega

private theorem tupleBatch_length_le {n : ℕ} (w : List (Template n)) (B : ℕ)
    (h : ∀ x ∈ w, (x : Template n).length ≤ B) : (tuple w).length ≤ w.length*(2*B+1) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    have hA := h a (List.mem_cons_self)
    have hRest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [sourceTuple_length] at hRest
    rw [sourceTuple_length,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem indexWord_length_le (size C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) :
    (rspIndexedRequestTemplate size C₀ d κ L bits i modes).length ≤
      10*(size+C₀+d+κ+L+bits+i+modes.length)+40 := by
  simp only [rspIndexedRequestTemplate,sourceTuple_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,literal,tapeBits,unary,rspModeWord,List.length_map,List.length_ofFn,List.length_replicate]
  omega

private theorem familyWord_length_le {n : ℕ} (W : List (Template n)) (K : ℕ)
    (hK : W.length = K+1) (hW : ∀ w ∈ W, (w : Template n).length ≤ 121) :
    (tuple W).length ≤ 243*(K+1) := by
  simpa only [hK,Nat.mul_comm] using tupleBatch_length_le W 121 hW

private theorem staticFields_length_le {size width : ℕ} (tape : Fin size ↪ Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (mark : Fin modes.length ↪ Fin width) (family : Fin modes.length × Fin 121 ↪ Fin width)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) :
    (independentMarkedStaticFields tape C₀ d κ L bits round modes
      (nativeMarksTemplate mark) (nativeFamiliesTemplate family) fresh).length ≤
      1350*(size+C₀+d+κ+L+bits+round+modes.length+1) := by
  have hFamily := familyWord_length_le (nativeFamiliesTemplate family) modes.length (by simp only [nativeFamiliesTemplate,List.length_append,List.length_ofFn,List.length_singleton])
    (by
      intro w hw
      rw [nativeFamiliesTemplate,List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact List.length_ofFn.le
      · obtain rfl := List.mem_singleton.mp hw
        exact (by simp only [literal,List.length_map,List.length_ofFn]; exact Nat.le_refl _))
  have hIndex : (rspIndexedRequestTemplate size C₀ d κ L bits (round/2) modes).length ≤
      10*(size+C₀+d+κ+L+bits+round+modes.length)+40 := by
    have h := indexWord_length_le size C₀ d κ L bits (round/2) modes
    have hd := Nat.div_le_self round 2
    omega
  have hMod := Nat.mod_lt round (by decide : 0 < 2)
  simp only [independentMarkedStaticFields,nativeMarksTemplate,sourceTuple_length,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,literal,tapeBits,unary,List.length_map,
    List.length_ofFn,List.length_replicate,tagSampleBits]
  rw [sourceTuple_length] at hFamily
  omega

/-- A message template reads once from each bank for its fixed round. -/
theorem scheduledWords_length_le (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin (2*rounds)) :
    (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤
      1350*(original+C₀+d+κ+L+bits+2*rounds+modes.length+1) := by
  unfold scheduledWords independentMarkedScheduledWords
  refine (staticFields_length_le _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have hi := i.isLt
  omega

/-- The diagnosis adds one literal code string and one clipped raw reply. -/
theorem diagnosisWord_length_le {original rounds rawWidth : ℕ} (bits C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    (diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip).length ≤
      2700*(original+C₀+d+κ+L+bits+2*rounds+modes.length+1)+2*(code.length+clip)+3 := by
  let K := modes.length
  let e := coreWire (width original rounds K bits) rawWidth
  have hStatic := staticFields_length_le ((originalCoins original rounds K bits).trans e) C₀ d κ L bits (2*i.val)
    modes ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    ((diagnosisCoins original rounds K bits i).trans e)
  have hi := i.isLt
  simp only [diagnosisWord,independentMarkedStaticDiagnosisFields,sourceTuple_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,literal,List.length_map,List.length_take,List.length_ofFn]
  change _ ≤ _
  dsimp only [e,K] at hStatic
  omega

/-- Policy and continuation programs read the same static tape fields. -/
theorem policyWord_length_le {original rounds : ℕ} (bits C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin rounds) :
    (policyWord (original := original) bits C₀ d κ L modes i).length ≤
      580*(original+C₀+d+κ+L+bits+rounds+modes.length+1) := by
  let A := tapeLayout original rounds modes.length bits
  let rows : List (Template (width original rounds modes.length bits)) :=
    List.ofFn (fun j => List.ofFn (fun l => Sum.inr (A.family j l))) ++
      [literal (List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex none = j))]
  have hRows := familyWord_length_le rows modes.length (by simp only [rows,List.length_append,List.length_ofFn,List.length_singleton])
    (by
      intro w hw
      dsimp only [rows] at hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
        exact List.length_ofFn.le
      · obtain rfl := List.mem_singleton.mp hw
        exact (by simp only [literal,List.length_map,List.length_ofFn]; exact Nat.le_refl _))
  have hIndex := indexWord_length_le original C₀ d κ L bits (2*i.val/2) modes
  have hi := i.isLt
  have hQuot : 2*i.val/2 = i.val := by omega
  have hRem : (2*i.val)%2 = 0 := by omega
  simp only [policyWord,rspMarkedStaticTemplate,sourceTuple_length,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,literal,List.length_map,List.length_ofFn,unary,List.length_replicate,hQuot,hRem]
  rw [sourceTuple_length] at hRows
  rw [hQuot] at hIndex
  dsimp only [rows,A,literal] at hRows
  omega

theorem continuationWord_length_le {original rounds : ℕ} (bits C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (i : Fin rounds) :
    (continuationWord (original := original) bits C₀ d κ L modes i).length ≤
      1160*(original+C₀+d+κ+L+bits+rounds+modes.length+1)+42 := by
  have h := policyWord_length_le (original := original) bits C₀ d κ L modes i
  simp only [continuationWord,independentMarkedStaticContinuationFields,sourceTuple_length,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  unfold policyWord at h
  omega

/-- The counter reads the actual clipped raw reports, one abort bit,
and the physical mark and failure history. -/
theorem markedPrefixCounterWord_length_le {n N extra seedWidth : ℕ}
    (A : Fin N → MarkedRuntimeAttempt n N extra) (i C₀ d κ L bits clip : ℕ) (hi : i ≤ N)
    (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (marks : Fin modes.length → Fin extra) (zero : Fin extra) (code input : Str) :
    (markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marks zero code input).length ≤
      100*(seedWidth+C₀+d+κ+L+bits+i+modes.length+code.length+input.length+8+ i*(2*clip+1)) := by
  let rows := rawReplyRows A i
  let fields : List (Template (arenaWidth n N extra)) := rows.flatMap fun row => [[], (row.take clip).map Sum.inr]
  have hFields : fields.length = 2*rows.length := by
    dsimp only [fields]
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      simp only [List.flatMap_cons,List.length_cons,List.length_nil,List.length_append,ih]
      omega
  have hOne : ∀ w ∈ fields, (w : Template (arenaWidth n N extra)).length ≤ clip := by
    intro w hw
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact Nat.zero_le _
    · simpa only [List.length_map,List.length_take] using Nat.min_le_left clip r.length
  have hHistory := tupleBatch_length_le fields clip hOne
  rw [sourceTuple_length,hFields,rawReplyRows_length A i hi] at hHistory
  have hFailure : (markedFailureWires n N extra i).length = i := by
    unfold markedFailureWires
    simp only [List.length_map,List.length_take,List.length_finRange,min_eq_left hi]
  simp only [markedPrefixCounterWord,rspMarkedCounterTemplate,rspCounterTemplate,sourceTuple_length,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,literal,unary,rspModeWord,List.length_map,List.length_ofFn,
    List.length_replicate,hFailure]
  dsimp only [fields,rows] at hHistory
  have hProd : 2*(2*i)*(2*clip+1) = 4*(i*(2*clip+1)) := by ring
  rw [hProd] at hHistory
  have hFieldLength : ((rawReplyRows A i).flatMap fun row => [[], (row.take clip).map (Sum.inr : _ → Sum Bool _) ]).length =
      4*i := by
    change fields.length = _
    rw [hFields,rawReplyRows_length A i hi]
    omega
  rw [hFieldLength]
  omega

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
