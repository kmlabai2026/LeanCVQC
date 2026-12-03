import Theorems.Lem_QSampVerif_RSPRequestRuntime
import Theorems.Lem_QSampVerif_RSPEncryptedPacket
import Theorems.Lem_QSampVerif_FiniteProgramChoice
import Theorems.Lem_QSampVerif_HNNativeTwirlDistribution
import Theorems.Lem_QSampVerif_SourceMarkedCounterStep
import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The private marked-source branching uses the original request, the
fixed reference request, or one of the 19 forced-axis requests. -/
def markedPreparationChoice (s : SourceSubstitution SourceDefectFamily) : Fin 21 :=
  match s with
  | .ideal => 1
  | .paired f => f.1.1.elim 0 fun i => i.succ.succ
  | .real | .abort => 0

/-- Decode the question before encryption. An empty-family abort can
use the original question for its fixed-duration continuation. -/
def markedPreparationQuestion (reference : Question 9) (choice : Fin 21) (axes : Fin 9 → Axis) : Question 9 :=
  Fin.cases (preparationQuestion 9 axes)
    (Fin.cases reference fun i : Fin 19 => forcedSourceQuestion i axes) choice

def rspMarkedFirstQuestion (A : RSPAttemptRequest) (reference : Question 9)
    (substitution : SourceSubstitution SourceDefectFamily) : Question 9 :=
  match A with
  | .test t => t.first
  | .prepare axes => markedPreparationQuestion reference (markedPreparationChoice substitution) axes

theorem rspMarkedFirstQuestion_real (A : RSPAttemptRequest) (reference : Question 9) :
    rspMarkedFirstQuestion A reference .real = A.first := by cases A <;> rfl

theorem rspMarkedFirstQuestion_ideal (axes : Fin 9 → Axis) (reference : Question 9) :
    rspMarkedFirstQuestion (.prepare axes) reference .ideal = reference := rfl

theorem rspMarkedFirstQuestion_paired (axes : Fin 9 → Axis) (reference : Question 9) (f : SourceDefectFamily) :
    rspMarkedFirstQuestion (.prepare axes) reference (.paired f) =
      f.1.1.elim (preparationQuestion 9 axes) (fun i => forcedSourceQuestion i axes) := by
  rcases f with ⟨⟨j, sign⟩, pair⟩
  cases j <;> rfl

/-- The chosen alternative changes only the plaintext encrypted under the
fresh original packet key; the actual two-message shape is preserved. -/
def rspMarkedFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest) (reference : Question 9)
    (substitution : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn r.keygen)
  let msg := (rspMarkedFirstQuestion A reference substitution).fixedCode (Question.frameWidth 9)
  tup [ek, S.enc κ sk msg (List.ofFn r.encrypt)]

theorem rspMarkedFirstPacket_real {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest) (reference : Question 9)
    (r : RSPAttemptCoins S κ L bits) : rspMarkedFirstPacket A reference .real r = rspAttemptFirstPacket A r := by
  simp only [rspMarkedFirstPacket, rspMarkedFirstQuestion_real, rspAttemptFirstPacket]

def rspMarkedFirstLabel {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder) (A : RSPAttemptRequest)
    (reference : Question 9) (substitution : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits)
    (raw : Str) : Str :=
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  decode S sk ((rspMarkedFirstQuestion A reference substitution).fixedCode (Question.frameWidth 9))
    (rspMarkedFirstPacket A reference substitution r) raw

private def rspMarkedModeEquiv : RSPComputationMode ≃ Bool where
  toFun := RSPComputationMode.codeBit
  invFun b := if b then .equatorial else .computational
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def markedModeIndex : RSPComputationMode × Fin 4 ≃ Fin 8 :=
  (Equiv.prodCongr (rspMarkedModeEquiv.trans finTwoEquiv.symm) (Equiv.refl (Fin 4))).trans finProdFinEquiv

/-- A single uniform compiler selects the exact plaintext from the private
retained mode and stopped-source branch. It reads the original fair axis
coins on all branches. -/
theorem rspMarkedPreparationCode_polytime (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21) (bits : ℕ)
        (tags : Qubits (tagSampleBits bits)),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        f (tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]) =
          (markedPreparationQuestion reference choice axes).fixedCode (Question.frameWidth 9) := by
  choose packet hPacket hp using (fun (j : Fin 8) (choice : Fin 21) =>
    rspPreparationQuestionCode_map_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2
      (markedPreparationQuestion reference choice))
  choose dispatch hDispatch hd using (fun j : Fin 8 => finiteProgramChoice_polytime (packet j) (hPacket j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime dispatch hDispatch
  refine ⟨run, hRun, ?_⟩
  intro mode equator choice bits tags
  rw [hr, hd, hp]
  simp only [Equiv.symm_apply_apply]

/-- The selected plaintext is passed directly into the verified fresh-key
packet compiler. The secret key stays in its private output field. -/
theorem rspMarkedPreparationPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (κ L bits : ℕ) (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21)
        (tags : Qubits (tagSampleBits bits)) (g e : Str),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        let q := markedPreparationQuestion reference choice axes
        let keys := S.gen κ L g
        f (tup [unary κ, unary L, g,
          tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]], e]) =
          tup [keys.1, tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) e]] := by
  obtain ⟨prep, hPrep, hp⟩ := rspMarkedPreparationCode_polytime reference
  obtain ⟨enc, hEnc, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hRead using (fun j : Fin 5 => tupField_polytime j)
  let args : List (Str → Str) := [field 0, field 1, field 2, prep ∘ field 3, field 4]
  have hArgs : PolyTimeComputable (fun w => tup (args.map (fun g => g w))) := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro f hf
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hPrep.comp (hField 3)
    · exact hField 4
  refine ⟨fun w => enc (tup (args.map (fun f => f w))), hEnc.comp hArgs, ?_⟩
  intro κ L bits mode equator choice tags g e
  let msg := tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]
  let xs : Fin 5 → Str := ![unary κ, unary L, g, msg, e]
  have hGet (j : Fin 5) : field j (tup (List.ofFn xs)) = xs j := hRead j xs
  change enc (tup (args.map (fun f => f (tup (List.ofFn xs))))) = _
  simp only [args, List.map_cons, List.map_nil, Function.comp_apply, hGet]
  change enc (tup [unary κ, unary L, g, prep msg, e]) = _
  rw [show prep msg = _ from hp mode equator choice bits tags]
  exact he κ L g _ e

private theorem markedModeIndex_val (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode, c)).val = 4 * mode.codeBit.toNat + c.val := by
  have h : (finTwoEquiv.symm mode.codeBit).val = mode.codeBit.toNat := by cases mode <;> rfl
  change c.val + 4 * (finTwoEquiv.symm mode.codeBit).val = 4 * mode.codeBit.toNat + c.val
  rw [h, Nat.add_comm]

def rspMarkedIndexedInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (policy : SourceSubstitution SourceDefectFamily) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, unary (markedPreparationChoice policy).val]

/-- Compute the literal plaintext and second message at the original
indexed attempt. The private marked policy can affect only a keep request. -/
theorem rspMarkedIndexedRequestCodes_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        f (rspMarkedIndexedInput C₀ d κ L bits i modes tape policy) =
          tup [(rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9), A.secondMessage] := by
  obtain ⟨codes, hCodes, hCode⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨prep, hPrep, hPrepare⟩ := rspMarkedPreparationCode_polytime reference
  obtain ⟨isKeep, hIsKeep, hIs⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode, hMode, hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coinTag, hCoinTag, hTag⟩ := tupField_polytime (2 : Fin 6)
  let ordinary := codes ∘ field 0
  let ordinalInput := selfDelim ∘ ordinal ∘ field 0
  have hOrdinalInput : PolyTimeComputable ordinalInput :=
    StringTransducers.selfDelim_polytime.comp (hOrdinal.comp (hField 0))
  let branch := isKeep ∘ ordinalInput
  have hBranch : PolyTimeComputable branch := hIsKeep.comp hOrdinalInput
  let rawTags := coinTag ∘ coins ∘ field 0 ∘ field 0
  have hRawTags : PolyTimeComputable rawTags := hCoinTag.comp (hCoins.comp ((hField 0).comp (hField 0)))
  let kept (w : Str) := prep (tup [mode (ordinalInput w), tup [field 1 w, rawTags w]])
  have hKept : PolyTimeComputable kept :=
    hPrep.comp ((hMode.comp hOrdinalInput).tup2 ((hField 1).tup2 hRawTags))
  let p : Fin 2 → Str → Str := fun b => if b = 0 then field 0 ∘ ordinary else kept
  have hP (i : Fin 2) : PolyTimeComputable (p i) := by
    unfold p
    split
    · exact (hField 0).comp (hCodes.comp (hField 0))
    · exact hKept
  obtain ⟨choose, hChoose, hChosen⟩ := finiteProgramChoice_polytime p hP
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [choose (tup [branch w, w]), field 1 (ordinary w)],
    (hChoose.comp (hBranch.tup2 hId)).tup2 ((hField 1).comp (hCodes.comp (hField 0))), ?_⟩
  intro C₀ d κ L bits i modes tape policy hC hd hK
  let cs := fun j => rspAttemptCoinsAt S κ L bits j tape
  let request := rspIndexedRequest C₀ d modes cs i
  let nKeep := (rspKeptIndices (rspIndexedChoice C₀ modes.length d cs) modes.length i).length
  let modeNow := modes.getD nKeep .computational
  let equator := bitsEquivFin 2 (cs i).equatorial
  let go := rspIndexedChoice C₀ modes.length d cs i
  let idx := (rspIndexedCodeIndex C₀ d modes cs i).val
  let source := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let packet := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let j := markedPreparationChoice policy
  have hOld : field 0 packet = source := hF 0 ![source, unary j.val]
  have hChoice : field 1 packet = unary j.val := hF 1 ![source, unary j.val]
  have hRow : field 0 source = row := hF 0 ![row, rspModeWord modes]
  have hOldCodes : ordinary packet = tup [request.first.fixedCode (Question.frameWidth 9), request.secondMessage] := by
    change codes (field 0 packet) = _
    rw [hOld]
    exact hCode _ _ _ _ _ _ _ _ hC hd hK
  have hOrdinalEq : ordinalInput packet = input (![idx] : Fin 1 → ℕ) := by
    change selfDelim (ordinal (field 0 packet)) = _
    rw [hOld, hOrd _ _ _ _ _ _ _ _ hC hd hK]
    change selfDelim (unary idx) = _
    simp [input, tup]
  have hIdx : idx = if go then (markedModeIndex (modeNow, equator)).val + 1 else 0 := by
    change (rspRequestCodeIndex go modeNow equator).val = _
    rw [rspRequestCodeIndex_value, markedModeIndex_val]
    cases go
    · simp
    · simp
      omega
  have hBranchEq : branch packet = unary (finTwoEquiv.symm go).val := by
    change isKeep (ordinalInput packet) = _
    rw [hOrdinalEq, hIs]
    change unary (min 1 idx) = _
    rw [hIdx]
    cases go
    · rfl
    · have h : 1 ≤ (markedModeIndex (modeNow, equator)).val + 1 := by omega
      rw [if_pos rfl, min_eq_left h]
      rfl
  have hRaw : rawTags packet = List.ofFn (cs i).tags := by
    dsimp only [rawTags, Function.comp_apply]
    rw [hOld, hRow, hCoin C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hTag (cs i).fields
  have hRequest :
      request = if go then .prepare (rspPreparationAxes modeNow equator (sampleRSPTagAxes bits (cs i).tags))
        else .test (sourceTrial (sampleSourceCoins (bits + 120) (cs i).test)) := rfl
  have hSecond : field 1 (ordinary packet) = request.secondMessage := by
    rw [hOldCodes]
    exact hF 1 ![request.first.fixedCode (Question.frameWidth 9), request.secondMessage]
  change tup [choose (tup [branch packet, packet]), field 1 (ordinary packet)] = _
  rw [hBranchEq, hChosen, hSecond]
  apply congrArg (fun a => tup [a, request.secondMessage])
  change p (finTwoEquiv.symm go) packet = (rspMarkedFirstQuestion request reference policy).fixedCode (Question.frameWidth 9)
  by_cases hgo : go = true
  · rw [hRequest, if_pos hgo]
    have hModeEq : mode (ordinalInput packet) = unary (markedModeIndex (modeNow, equator)).val := by
      rw [hOrdinalEq, hModeVal]
      change unary (idx - 1) = _
      rw [hIdx, if_pos hgo, Nat.add_sub_cancel]
    change p (finTwoEquiv.symm go) packet = _
    rw [hgo]
    change kept packet = _
    dsimp only [kept]
    rw [hModeEq, hChoice, hRaw]
    exact hPrepare modeNow equator j bits (cs i).tags
  · rw [hRequest, if_neg hgo]
    have hg : go = false := Bool.eq_false_iff.mpr hgo
    change p (finTwoEquiv.symm go) packet = _
    rw [hg]
    change field 0 (ordinary packet) = _
    rw [hOldCodes, hRequest, if_neg hgo]
    exact hF 0 ![_, _]

/-- Generate the original public two-field packet under a fresh key, with
the marked choice applied to the plaintext before encryption. -/
theorem rspMarkedIndexedRequestPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (rspMarkedIndexedInput C₀ d κ L bits i modes tape policy) =
          tup [tup [sk, rspMarkedFirstPacket A reference policy seed], A.secondMessage] := by
  obtain ⟨query, hQuery, hq⟩ := rspMarkedIndexedRequestCodes_polytime hS reference
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose getHeader hHeader hH using (fun j : Fin 7 => tupField_polytime j)
  choose getCoin hGetCoin hCoin using (fun j : Fin 6 => tupField_polytime j)
  let row := field 0 ∘ field 0
  let header := field 0 ∘ row
  let headerArg (j : Fin 7) := getHeader j ∘ header
  let coin (j : Fin 6) := getCoin j ∘ readCoins ∘ row
  let plain := field 0 ∘ query
  let second := field 1 ∘ query
  have hRow := (hField 0).comp (hField 0)
  have hPublic (j : Fin 7) : PolyTimeComputable (headerArg j) := (hHeader j).comp ((hField 0).comp hRow)
  have hCoinField (j : Fin 6) : PolyTimeComputable (coin j) := (hGetCoin j).comp (hCoins.comp hRow)
  let args (w : Str) := tup [headerArg 3 w, headerArg 4 w, coin 4 w, plain w, coin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [headerArg 3, headerArg 4, coin 4, plain, coin 5]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoinField 4
    · exact (hField 0).comp hQuery
    · exact hCoinField 5
  refine ⟨fun w => tup [encrypt (args w), second w], (hEncrypt.comp hArgs).tup2 ((hField 1).comp hQuery), ?_⟩
  intro C₀ d κ L bits i modes tape policy hC hd hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let input := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let record := tup [h, unary i]
  let q := (rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  have hInp : field 0 w = input := hF 0 ![input, unary (markedPreparationChoice policy).val]
  have hRecord : row w = record := by
    change field 0 (field 0 w) = _
    rw [hInp]
    exact hF 0 ![record, rspModeWord modes]
  have hHed : header w = h := by
    change field 0 (row w) = _
    rw [hRecord]
    exact hF 0 ![h, unary i]
  have hPublicEq (j : Fin 7) : headerArg j w =
      (![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape] : Fin 7 → Str) j := by
    change getHeader j (header w) = _
    rw [hHed]
    exact hH j ![unary C₀, unary modes.length, unary d, unary κ, unary L, unary bits, tape]
  have hCoinEq (j : Fin 6) : coin j w = seed.fields j := by
    change getCoin j (readCoins (row w)) = _
    rw [hRecord, hc C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hCoin j seed.fields
  have hCode : query w = tup [q, s] := hq C₀ d κ L bits i modes tape policy hC hd hK
  have hPlain : plain w = q := by
    change field 0 (query w) = _
    rw [hCode]
    exact hF 0 ![q, s]
  have hSecond : second w = s := by
    change field 1 (query w) = _
    rw [hCode]
    exact hF 1 ![q, s]
  have hArgsEq : args w = tup [unary κ, unary L, List.ofFn seed.keygen, q, List.ofFn seed.encrypt] := by
    simp only [args, hPublicEq, hCoinEq, hPlain]
    rfl
  change tup [encrypt (args w), second w] = _
  rw [hArgsEq, hSecond, he]
  rfl

private theorem rspMarkedPacket_shape {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily) (r : RSPAttemptCoins S κ L bits) :
    let keys := S.gen κ L (List.ofFn r.keygen)
    rspMarkedFirstPacket A reference policy r = tup [keys.2, S.enc κ keys.1
      ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)] := by
  dsimp only [rspMarkedFirstPacket]

set_option maxHeartbeats 1800000 in
/-- Decode the actual raw first report using the chosen marked question's
ciphertext and its own key. The ordinary Eval code and reply clipping apply. -/
theorem rspMarkedIndexedFirstLabel_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let seed := rspAttemptCoinsAt S κ L bits i tape
        f (tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]) =
          rspMarkedFirstLabel (sourceFirstDecoder code) A reference policy seed raw := by
  obtain ⟨packet, hPacket, hp⟩ := rspMarkedIndexedRequestPacket_polytime hS reference
  obtain ⟨decode, hDecode, hd⟩ := decodeFirstReply_polytime hS
  choose get hGet hG using (fun j : Fin 3 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let privatePacket := field 0 ∘ packet ∘ get 0
  let key := field 0 ∘ privatePacket
  let message := field 1 ∘ privatePacket
  have hPrivate := (hField 0).comp (hPacket.comp (hGet 0))
  let unpack (w : Str) := tup [key w, get 1 w, message w, get 2 w]
  have hUnpack : PolyTimeComputable unpack := by
    apply tuple_polytime [key, get 1, message, get 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hField 0).comp hPrivate
    · exact hGet 1
    · exact (hField 1).comp hPrivate
    · exact hGet 2
  refine ⟨decode ∘ unpack, hDecode.comp hUnpack, ?_⟩
  intro C₀ d κ L bits i modes tape code raw policy hC hdp hK
  let input := rspMarkedIndexedInput C₀ d κ L bits i modes tape policy
  let w := tup [input, code, raw]
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let keys := S.gen κ L (List.ofFn r.keygen)
  let msg := rspMarkedFirstPacket A reference policy r
  have hGetEq (j : Fin 3) : get j w = (![input, code, raw] : Fin 3 → Str) j :=
    hG j ![input, code, raw]
  have hPacketEq : privatePacket w = tup [keys.1, msg] := by
    change field 0 (packet (get 0 w)) = _
    rw [hGetEq, show (![input, code, raw] : Fin 3 → Str) 0 = input from rfl,
      hp C₀ d κ L bits i modes tape policy hC hdp hK]
    exact hF 0 ![tup [keys.1, msg], A.secondMessage]
  have hKey : key w = keys.1 := by
    change field 0 (privatePacket w) = _
    rw [hPacketEq]
    exact hF 0 ![keys.1, msg]
  have hMsg : message w = msg := by
    change field 1 (privatePacket w) = _
    rw [hPacketEq]
    exact hF 1 ![keys.1, msg]
  have hArgs : unpack w = tup [keys.1, code, msg, raw] := by
    simp only [unpack, hKey, hMsg, hGetEq]
    rfl
  let cipher := S.enc κ keys.1
    ((rspMarkedFirstQuestion A reference policy).fixedCode (Question.frameWidth 9)) (List.ofFn r.encrypt)
  have hMsgShape : msg = tup [keys.2, cipher] := rspMarkedPacket_shape A reference policy r
  change decode (unpack w) = decodeFirstReply S keys.1 code msg raw
  rw [hArgs, hMsgShape]
  exact hd keys.1 code keys.2 cipher raw

/-- The branch selector sees two private control bits and the actual
one-hot output of the native family bank. -/
def rspMarkedPolicyWord (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) : Str :=
  [decide (prior < d), marked] ++
    List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex family = j)

private def rspMarkedPolicyRead (emit : SourceSubstitution SourceDefectFamily → Str) (w : Str) : Str :=
  let category := (List.finRange 121).find? (fun j => w.getD (j.val + 2) false)
  let family := category.bind sourceDefectFamilyIndex.symm
  emit (sourceSubstitution 0 (if w.getD 0 false then 1 else 0) (w.getD 1 false) family)

private theorem find_one_hot {i : Fin 121} (choices : List (Fin 121)) (hi : i ∈ choices) :
    choices.find? (fun j => decide (i = j)) = some i := by
  induction choices with
  | nil => simp at hi
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [List.find?]
    · have hMem := (List.mem_cons.mp hi).resolve_left h
      simp [List.find?, h, ih hMem]

/-- Read the branch policy from the live budget, mark and one-hot family
record, then emit its finite code for the question or continuation. -/
theorem rspMarkedPolicyFunction_polytime (emit : SourceSubstitution SourceDefectFamily → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily),
        f (rspMarkedPolicyWord prior d marked family) = emit (sourceSubstitution prior d marked family) := by
  obtain ⟨f, hf, h⟩ := FiniteStateReadout.bounded_polytime 123 (rspMarkedPolicyRead emit)
  refine ⟨f, hf, ?_⟩
  intro prior d marked family
  let j := sourceDefectFamilyIndex family
  let w := rspMarkedPolicyWord prior d marked family
  have hLen : w.length = 123 := by
    simp only [w, rspMarkedPolicyWord, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  rw [h _ hLen.le]
  have hAbove : w.getD 0 false = decide (prior < d) := rfl
  have hMark : w.getD 1 false = marked := rfl
  have hRead (i : Fin 121) : w.getD (i.val + 2) false = decide (j = i) := by
    have hi : i.val + 2 < w.length := by rw [hLen]; have := i.isLt; omega
    rw [List.getD_eq_getElem _ _ hi]
    simp only [w, rspMarkedPolicyWord, List.cons_append, List.nil_append, List.getElem_cons_succ,
      List.getElem_ofFn, j]
  have hFamily : (List.finRange 121).find? (fun i => w.getD (i.val + 2) false) = some j := by
    simp only [hRead]
    exact find_one_hot _ (List.mem_finRange j)
  simp only [rspMarkedPolicyRead, hAbove, hMark, hFamily, Option.bind_some, j, Equiv.symm_apply_apply]
  by_cases hc : prior < d
  · simp [sourceSubstitution, hc]
  · simp [sourceSubstitution, hc]

/-- Compute the original marked question policy before sending its
ciphertext to the prover. -/
theorem rspMarkedRequestPolicy_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily),
        f (rspMarkedPolicyWord prior d marked family) =
          unary (markedPreparationChoice (sourceSubstitution prior d marked family)).val :=
  rspMarkedPolicyFunction_polytime (fun policy => unary (markedPreparationChoice policy).val)

end QSampVerif.HNTest
