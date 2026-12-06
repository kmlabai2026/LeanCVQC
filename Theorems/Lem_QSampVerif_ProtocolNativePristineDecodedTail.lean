import Theorems.Lem_QSampVerif_ProtocolNativePristineRankAverage
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_ProtocolExactPreparationRoster

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationGeometry
  protocolNativePristineLowValue protocolGroupedSourceEffect

private theorem ProtocolGraphCoinsEq.trans {lam : ℕ} {C : TargetCircuit} {boundary sourceBits : ℕ}
    {a b c : Str} (h : ProtocolGraphCoinsEq lam C boundary sourceBits a b)
    (k : ProtocolGraphCoinsEq lam C boundary sourceBits b c) :
    ProtocolGraphCoinsEq lam C boundary sourceBits a c := by
  refine ⟨h.plans.trans k.plans,?_,?_⟩
  · have hk := k.keys
    rw [← h.plans] at hk
    exact h.keys.trans hk
  · have hk := k.masks
    rw [← h.plans] at hk
    exact h.masks.trans hk

private theorem ProtocolDecodedPreparationCoinsEq.trans {lam : ℕ} {C : TargetCircuit} {boundary sourceBits : ℕ}
    {a b c : Str} (h : ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits a b)
    (k : ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits b c) :
    ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits a c :=
  ⟨ProtocolGraphCoinsEq.trans h.graph k.graph,h.permutation.trans k.permutation,h.revealRows.trans k.revealRows,
    h.reveal.trans k.reveal,h.orders.trans k.orders⟩

/-- The literal weighted continuation can compare two completed
histories using their identical decoded preparation controls. -/
theorem ProtocolNativeSourceDecodedCallbacks.weightedEffect_eq {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) (p : RSPPublicSetup)
    (hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length leftTape)) :
    let x := commonInput lam C
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let log (tape : Str) (tr : Transcript) := protocolSourceLogOf S p (V.msgBound x) tape tr
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    left.length = 2*N → right.length = 2*N →
    ProtocolDecodedPreparationCoinsEq lam C (offset x).length sourceBits leftTape rightTape →
    log leftTape left = log rightTape right →
    nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) (2*N) (V.rounds x-2*N) left weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) (2*N) (V.rounds x-2*N) right weight := by
  intro x N sourceBits log next out hLeft hRight hCoins hLog
  subst p
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length leftTape)
  let cap := V.msgBound x
  have hSource := h lam C leftTape rightTape left right (fun _ => True) (fun _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
  have hApplied := hSource hLeft hRight hCoins (fun _ => hLog) (congrArg RSPAttemptLog.computationLabels hLog)
  have hProjection := hApplied (fun tail side _ hTail =>
    @rspVerifierAccepted_eq_of_pairedPrefix S p.security p.depth p.bits p.calibration p.defect p.side cap
      side p.modes (sourceFirstDecoder p.evalCode) leftTape rightTape left right tail hLeft hRight hTail hLog)
  apply nativeAcceptedWeightedEffect_congr_accepting_suffix
  · intro tail hLen hCan
    obtain ⟨extra,hExtra,hPass⟩ := hCan
    have hRawPass : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
      unfold out at hPass
      cases he : V.output (V.view x leftTape (left++tail++extra)) with
      | none => simpa only [he,Option.bind_none,Option.isSome_none] using hPass
      | some _ => rfl
    exact congrArg (List.take cap) (hProjection.2 tail True.intro hLen ⟨extra,hExtra,hRawPass⟩)
  · intro tail hLen
    exact congrArg (fun word : Option Str => word.bind decode) (hProjection.1 tail True.intro hLen)

private theorem sourceLogRealized_replaceTail {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (left right : Str) (log : RSPAttemptLog) (w : Str × Transcript)
    (h : ProtocolSourceLogRealized S p cap left log w) :
    ∃ w', ProtocolSourceLogRealized S p cap right log w' := by
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let width := rspAttemptCoinWidth S p.security p.depth p.bits
  let source := List.ofFn fun i : Fin (N*width) => w.1.getD i.val false
  let tape := source++right
  have hSource : source.length = N*width := List.length_ofFn
  have hCoin (i : ℕ) (hi : i < N) :
      rspAttemptCoinsAt S p.security p.depth p.bits i tape = rspAttemptCoinsAt S p.security p.depth p.bits i w.1 := by
    have hFit : i*width+width ≤ N*width := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have hGet (j : ℕ) (hj : j < N*width) : tape.getD j false = w.1.getD j false := by
      have hAt : j < source.length := hSource.symm ▸ hj
      rw [show tape = source++right from rfl,List.getD_append _ _ _ _ hAt,List.getD_eq_getElem _ _ hAt]
      simp only [source,List.getElem_ofFn]
    unfold rspAttemptCoinsAt
    dsimp only
    congr 1 <;> funext j <;>
      change tape.getD _ false = w.1.getD _ false <;>
      apply hGet <;> have hj := j.isLt <;> dsimp only [width,rspAttemptCoinWidth] at hFit ⊢ <;> omega
  have hLog : protocolSourceLogOf S p cap tape w.2 = protocolSourceLogOf S p cap w.1 w.2 := by
    let raw := w.2.map (fun row => row.2.take cap)
    have hLen : raw.length/2 = N := by
      have hW : w.2.length = 2*N := h.1
      simp only [raw,List.length_map,hW,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    unfold protocolSourceLogOf rspVerifierPrefixLog rspPrefixRows
    apply congrArg (rspReplayAttempts (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes RSPAttemptLog.empty)
    apply List.map_congr_left
    intro row hRow
    have hAt : row.2 < N := by
      have hi := List.snd_lt_of_mem_zipIdx hRow
      change row.2 < (rspCompletedReplies raw).length+0 at hi
      simpa only [Nat.add_zero,rspCompletedReplies_length,hLen] using hi
    exact congrArg (fun c => (c,row.1)) (hCoin row.2 hAt)
  refine ⟨(tape,w.2),h.1,?_,hLog.trans h.2.2⟩
  change (source++right).drop (N*width) = right
  exact (congrArg (fun n => (source++right).drop n) hSource.symm).trans List.drop_left

/-- The same source log and decoded preparation data give the same
weighted grouped effect on both original continuations. Realizability
is preserved by replacing only the post-source tape. -/
theorem protocolGroupedSourceEffect_eq_of_decodedControls {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (h : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (baseL baseR : Str) (p : RSPPublicSetup)
    (hp : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length baseL))
    (left right : Str) (log : RSPAttemptLog) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    sourceBits ≤ boundary → baseL.drop sourceBits = left → baseR.drop sourceBits = right →
    ProtocolDecodedPreparationCoinsEq lam C boundary sourceBits baseL baseR →
    protocolGroupedSourceEffect S p V x P decode weight left log =
      protocolGroupedSourceEffect S p V x P decode weight right log := by
  intro x boundary N sourceBits hBoundary hBaseL hBaseR hCoins
  let cap := V.msgBound x
  let realized (tape : Str) := ∃ w, ProtocolSourceLogRealized S p cap tape log w
  have hReal : realized left ↔ realized right := by
    constructor
    · exact fun ⟨w,hw⟩ => sourceLogRealized_replaceTail p cap left right log w hw
    · exact fun ⟨w,hw⟩ => sourceLogRealized_replaceTail p cap right left log w hw
  by_cases hLeft : realized left
  · have hRight := hReal.mp hLeft
    let wL := hLeft.choose
    let wR := hRight.choose
    have hL : ProtocolSourceLogRealized S p cap left log wL := hLeft.choose_spec
    have hR : ProtocolSourceLogRealized S p cap right log wR := hRight.choose_spec
    have hl := ProtocolDecodedPreparationCoinsEq.of_drop lam C boundary sourceBits wL.1 baseL hBoundary
      (hL.2.1.trans hBaseL.symm)
    have hr := ProtocolDecodedPreparationCoinsEq.of_drop lam C boundary sourceBits baseR wR.1 hBoundary
      (hBaseR.trans hR.2.1.symm)
    have hPaired := ProtocolDecodedPreparationCoinsEq.trans hl (ProtocolDecodedPreparationCoinsEq.trans hCoins hr)
    have hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C boundary wL.1) :=
      hp.trans (congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hl.graph.plans.symm)
    unfold protocolGroupedSourceEffect
    rw [dif_pos hLeft,dif_pos hRight]
    exact h.weightedEffect_eq P decode weight lam C wL.1 wR.1 wL.2 wR.2 p hP hL.1 hR.1 hPaired
      (hL.2.2.trans hR.2.2.symm)
  · have hRight : ¬ realized right := fun hr => hLeft (hReal.mpr hr)
    unfold protocolGroupedSourceEffect
    rw [dif_neg hLeft,dif_neg hRight]

/-- Two later tapes with identical decoded preparation controls give
the same canonical source payoff on the original verifier. -/
theorem protocolNativePristineSourceTailValue_eq_of_decodedControls
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (h : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (left right : Str) (weight : Qubits width → ℝ) :
    let x := commonInput lam C
    let n := protocolNativeSourceCoinWidth S b lam C
    let earlier := List.replicate n false
    ProtocolDecodedPreparationCoinsEq lam C (offset x).length n (earlier++left) (earlier++right) →
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width left weight =
      protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width right weight := by
  intro x n earlier hCoins
  let boundary := (offset x).length
  let baseL := earlier++left
  let baseR := earlier++right
  let plans := protocolRosterPlansFromTape lam C boundary baseL
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let hValid : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let side : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let count := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let decode (s : Str) := nativeOutputWord width (some s)
  let effect (tape : Str) := protocolGroupedSourceEffect S p V x P decode weight tape
  have hGeo := protocolRosterPlansFromTape_geometry lam C boundary baseL
  have hAttempts : N = protocolPreparationPublicAttempts lam C :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2.symm
  have hCount : count = n := by unfold count; rw [hAttempts]; rfl
  have hEarlier : earlier.length = n := List.length_replicate
  have hL : baseL.drop count = left :=
    (congrArg (fun k => baseL.drop k) (hCount.trans hEarlier.symm)).trans List.drop_left
  have hR : baseR.drop count = right :=
    (congrArg (fun k => baseR.drop k) (hCount.trans hEarlier.symm)).trans List.drop_left
  have hBoundary : count ≤ boundary := hFront.sourceCoins_le_preparationOffset lam C baseL
  have hPaired : ProtocolDecodedPreparationCoinsEq lam C boundary count baseL baseR := hCount.symm ▸ hCoins
  have hEffects : effect left = effect right := funext fun log =>
    protocolGroupedSourceEffect_eq_of_decodedControls h P decode weight lam C baseL baseR p rfl left right log
      hBoundary hL hR hPaired
  let payoff (row : List MBQCCopyPlan) (tape : Str) :=
    let q := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length row
    let valid : q.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length row
    letI : NeZero q.side := ⟨valid.2.2.2.1.ne'⟩
    let count := rspAttemptCount q.calibration q.modes.length q.defect
    protocolNativePristineLowValue (S := S) P q count valid.2.2.2.2 reference (fun _ => 0) (fun _ => default)
      (protocolGroupedSourceEffect S q V x P decode weight tape)
  unfold protocolNativePristineSourceTailValue
  change payoff plans left = payoff (protocolRosterPlansFromTape lam C boundary baseR) right
  exact (congrArg (@protocolNativePristineLowValue S P p side N hValid.2.2.2.2 reference (fun _ => 0) (fun _ => default))
      hEffects).trans (congrArg (fun row => payoff row right) hPaired.graph.plans)

/-- Equal decoded rank and color words preserve every physical
preparation control after the literal graph coin intervals. -/
theorem protocolDecodedPreparationCoinsEq_of_rosterSeeds
    {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (lam : ℕ) (C : TargetCircuit) :
    let x := commonInput lam C
    let n := protocolNativeSourceCoinWidth S b lam C
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let width := (slots.map (fun s => s.width bits)).sum
    ∀ (keys : Qubits (4*vertices)) (masks : Qubits vertices) (l r : Qubits width),
      decodePreparationCoins slots bits l = decodePreparationCoins slots bits r →
      let earlier := List.replicate n false
      let later (u : Qubits width) := List.ofFn keys++List.ofFn masks++List.ofFn u
      ProtocolDecodedPreparationCoinsEq lam C (offset x).length n (earlier++later l) (earlier++later r) := by
  intro x n vertices bits slots width keys masks l r hDecode earlier later
  let beforeRoster := earlier++List.ofFn keys++List.ofFn masks
  let tape (u : Qubits width) := earlier++later u
  let plans := protocolRosterPlansFromTape lam C (offset x).length (tape l)
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length (tape l)
  have hSize : mbqcPlanVertices plans = vertices :=
    congrArg (fun ds => (ds.map MBQCDimensions.vertices).sum) hGeo
  have hCount := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hN : n = rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits := by
    unfold n protocolNativeSourceCoinWidth
    rw [hCount]
    rfl
  have hOffset : (offset x).length = n+4*vertices+vertices := by
    have h := (hFront lam C (tape l)).2.2.2.2.1
    have hUnary : (unary (rspFrontPreparationOffset S p plans)).length = rspFrontPreparationOffset S p plans :=
      List.length_replicate
    exact ((congrArg List.length h).trans hUnary).trans (by rw [rspFrontPreparationOffset,← hN,hSize])
  have hPrefix : beforeRoster.length = (offset x).length := by
    rw [hOffset]
    simp only [beforeRoster,earlier,List.length_append,List.length_ofFn,List.length_replicate]
  have hTape (u : Qubits width) : tape u = beforeRoster++List.ofFn u := by
    unfold tape later beforeRoster
    simp only [List.append_assoc]
  obtain ⟨hPerm,hPlans,hRows,hReveal,hOrder⟩ := protocolPreparationRoster_of_sameCoins lam C beforeRoster l r hDecode
  rw [hPrefix,← hTape l,← hTape r] at hPerm hPlans hRows hReveal hOrder
  have hGraph (u : Qubits width) :
      mbqcKeyTape (tape u) n vertices = List.ofFn keys ∧ mbqcMaskTape (tape u) n vertices = List.ofFn masks := by
    let widths := slots.map (fun s => s.width bits)
    have h := protocolNativePreparationTailSections_fields vertices widths earlier keys masks u
    simp only [protocolNativePreparationTailSections_word,List.length_replicate,earlier] at h
    exact ⟨h.1,h.2.1⟩
  have hKeys : mbqcKeyTape (tape l) n (mbqcPlanVertices plans) = mbqcKeyTape (tape r) n (mbqcPlanVertices plans) := by
    rw [hSize]
    exact (hGraph l).1.trans (hGraph r).1.symm
  have hMasks : mbqcMaskTape (tape l) n (mbqcPlanVertices plans) = mbqcMaskTape (tape r) n (mbqcPlanVertices plans) := by
    rw [hSize]
    exact (hGraph l).2.trans (hGraph r).2.symm
  exact ⟨⟨hPlans,hKeys,hMasks⟩,hPerm,hRows,hReveal,hOrder⟩

attribute [local irreducible] protocolNativePristineRankReadout protocolNativePristineSourceTailValue
  nativePreparationRankAverage protocolPreparationCoinSlots encodePreparationCoins preparationCoinSlotsSetRanks
  decodePreparationCoins

/-- The actual exact-rank signed output has independent uniform graph
coins, exact private slot bits, and uniform per-slot permutations.
The canonical encoded word preserves the original continuation. -/
theorem protocolNativePristineRankReadout_decoded
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (h : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let pay (tape : Str) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference
      width tape (fun i => if i = o then 1 else 0)
    protocolNativePristineRankReadout S b V suffix offset family lam C P reference width o =
      (((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
        (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹ *
        ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ exactBits : PreparationExactCoins slots,
          ∑ π : PreparationPermutations slots,
            pay (List.ofFn key++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits exactBits π)) : ℝ) := by
  intro vertices bits slots pay
  let value (key : Qubits (4*vertices)) (mask : Qubits vertices)
      (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots) :=
    pay (List.ofFn key++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits exactBits π))
  have hValue (key : Qubits (4*vertices)) (mask : Qubits vertices)
      (seed : Qubits (slots.map (fun s => s.width bits)).sum) (π : PreparationPermutations slots) :
      pay (List.ofFn key++List.ofFn mask++List.ofFn (preparationCoinSlotsSetRanks slots bits seed π)) =
        value key mask (decodePreparationCoins slots bits seed).1 π := by
    let left := preparationCoinSlotsSetRanks slots bits seed π
    let right := encodePreparationCoins slots bits (decodePreparationCoins slots bits seed).1 π
    have hDecode : decodePreparationCoins slots bits left = decodePreparationCoins slots bits right :=
      (decodePreparationCoins_setRanks slots bits seed π).trans (decodePreparationCoins_encode slots bits _ π).symm
    have hCoins := protocolDecodedPreparationCoinsEq_of_rosterSeeds hFront lam C key mask left right hDecode
    exact @protocolNativePristineSourceTailValue_eq_of_decodedControls S b front V suffix setup offset config source family
      hFront h lam C P reference width
      (List.ofFn key++List.ofFn mask++List.ofFn left) (List.ofFn key++List.ofFn mask++List.ofFn right)
      (fun i => if i = o then 1 else 0) hCoins
  have hAverage := nativePreparationRankAverage_decoded vertices bits slots pay value hValue
  unfold protocolNativePristineRankReadout
  exact congrArg Complex.ofReal hAverage

end QSampVerif.HNTest.NativeMeasurement
