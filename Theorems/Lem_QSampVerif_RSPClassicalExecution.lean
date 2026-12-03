import Theorems.Lem_QSampVerif_RSPClassicalVerifier
import Theorems.Lem_QSampVerif_RSPHonestSourceCompleteness

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private theorem zero_coin_sum (w : ℝ) : (∑ _ : Qubits 0, w) = w := by simp

private def deterministicParty (next : Transcript → Str) (out : Transcript → Option Str) : ClassicalParty :=
  ⟨fun _ => 0, fun tr _ => next tr, out⟩

private theorem deterministic_runFrom (P : Prover) (next : Transcript → Str) (out : Transcript → Option Str)
    (z : Option Str) (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (deterministicParty next out) P z i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom (deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ))) := by
  let result :=
    match P.steps[i]? with
    | none => runFrom (deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, [])]) ψ
    | some s => ∑ a : Qubits s.outW.length,
        runFrom (deterministicParty next out) P z (i + 1) k (tr ++ [(next tr, List.ofFn a)])
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) ψ)))
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, result) = result
  simp only [pow_zero, inv_one, one_mul, zero_coin_sum]

/-- With enough message capacity for the specified interaction, the classical
verifier's literal rejection probability is the Boolean experiment's false
mass. The verifier still clips both directions in its own view. -/
theorem runFrom_verifier_reject_eq (V : ClassicalVerifier) (input tape : Str) (P : Prover)
    (next : List Str → Str) (accept : List Str → Bool)
    (hNext : ∀ tr : Transcript, V.next (V.view input tape tr) =
      next (tr.map fun p => p.2.take (V.msgBound input)))
    (hAccept : ∀ tr : Transcript, (V.output (V.view input tape tr)).isSome =
      accept (tr.map fun p => p.2.take (V.msgBound input)))
    (hMessage : ∀ raw : List Str, (next raw).length ≤ V.msgBound input)
    (hReport : ∀ s ∈ P.steps, s.outW.length ≤ V.msgBound input)
    (i k : ℕ) (tr : Transcript) (hTrace : ∀ p ∈ tr, p.2.length ≤ V.msgBound input) (ψ : QState P.n) :
    runFrom (V.party input tape) P none i k tr ψ =
      runFrom (party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)))
        P (some [false]) i k tr ψ := by
  induction k generalizing i tr ψ with
  | zero =>
    have hRaw : (tr.map fun p => p.2.take (V.msgBound input)) = tr.map Prod.snd :=
      List.map_congr_left fun p hp => List.take_of_length_le (hTrace p hp)
    have h := hAccept tr
    rw [hRaw] at h
    cases ho : V.output (V.view input tape tr) with
    | none =>
      have hb : accept (tr.map Prod.snd) = false := by simpa only [ho, Option.isSome_none] using h.symm
      simp [runFrom, ClassicalVerifier.party, party, ho, hb]
    | some z =>
      have hb : accept (tr.map Prod.snd) = true := by simpa only [ho, Option.isSome_some] using h.symm
      simp [runFrom, ClassicalVerifier.party, party, ho, hb]
  | succ k ih =>
    have hRaw : (tr.map fun p => p.2.take (V.msgBound input)) = tr.map Prod.snd :=
      List.map_congr_left fun p hp => List.take_of_length_le (hTrace p hp)
    have hm : (V.next (V.view input tape tr)).take (V.msgBound input) = next (tr.map Prod.snd) := by
      rw [hNext, hRaw]
      exact List.take_of_length_le (hMessage _)
    have hExtend (w : Str) (hw : w.length ≤ V.msgBound input) :
        ∀ p ∈ tr ++ [(next (tr.map Prod.snd), w)], p.2.length ≤ V.msgBound input := by
      intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hTrace p hp
      · exact hw
    rw [show V.party input tape = deterministicParty
        (fun tr => (V.next (V.view input tape tr)).take (V.msgBound input)) (fun tr => V.output (V.view input tape tr))
      from rfl, show party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)) =
        deterministicParty (fun tr => next (tr.map Prod.snd)) (fun tr => some [accept (tr.map Prod.snd)]) from rfl,
      deterministic_runFrom, deterministic_runFrom]
    simp only [hm]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ (hExtend [] (Nat.zero_le _)) _
    | some s =>
      have hWidth := hReport s (List.mem_of_getElem? hs)
      exact Finset.sum_congr rfl fun a _ => ih _ _ (hExtend (List.ofFn a) (by simp [hWidth])) _

/-- A deterministic Boolean party's two output strings account for the
entire incoming Born mass, also for adaptive messages. -/
theorem boolean_runFrom_total (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) i k tr ψ +
      runFrom (party next accept) P (some [false]) i k tr ψ = bornWeight ψ := by
  induction k generalizing i tr ψ with
  | zero => cases h : accept tr <;> simp [runFrom, party, bornWeight, h]
  | succ k ih =>
    rw [show party next accept = deterministicParty next (fun tr => some [accept tr]) from rfl,
      deterministic_runFrom, deterministic_runFrom]
    cases hs : P.steps[i]? with
    | none => exact ih _ _ _
    | some s =>
      rw [← Finset.sum_add_distrib]
      simp only [show ∀ (j : ℕ) (qs : Transcript) (φ : QState P.n),
        runFrom (deterministicParty next (fun tr => some [accept tr])) P (some [true]) j k qs φ +
          runFrom (deterministicParty next (fun tr => some [accept tr])) P (some [false]) j k qs φ =
          bornWeight φ from ih]
      rw [bornWeight_sum_project]
      exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open BoundedStackExecution Turing NativeFixedTranscript

/-- A shared message cap for the honest first and second source replies,
the two source questions and the final Bell packet and reply. -/
def rspHonestMessageCap (r attempts packetSize reports : ℕ) : ℕ :=
  packetSize + questionCap + rspTagPacketBound r attempts + reports + 9 + 8 * r ^ 2

private theorem rspRequest_first_fits {S : QFHEScheme} {κ L bits packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (log : RSPAttemptLog) (seed : RSPAttemptCoins S κ L bits) :
    (rspAttemptFirstPacket (rspAttemptRequest C₀ depth modes log seed) seed).length ≤ packetSize := by
  let q := (rspAttemptRequest C₀ depth modes log seed).first
  have hWidth : (q.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 := by
    dsimp only [q, rspAttemptRequest, rspAttemptRequestAtCount]
    split
    · exact sourcePrepare_code_length _
    · exact sourceTest_first_code_length _
  let x := q.fixedCode (Question.frameWidth 9)
  let k := S.gen κ L (List.ofFn seed.keygen)
  let coin : Qubits (S.encCoins κ x.length) := fun j =>
    seed.encrypt (Fin.cast (congrArg (S.encCoins κ) hWidth) j)
  have hCoin : List.ofFn coin = List.ofFn seed.encrypt := by
    unfold coin
    exact List.ofFn_congr (congrArg (S.encCoins κ) hWidth) _
  change (tup [k.2, S.enc κ k.1 x (List.ofFn seed.encrypt)]).length ≤ packetSize
  rw [← hCoin]
  exact (hPackets x hWidth seed.keygen coin).1

private theorem rspRequest_second_fits {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ depth : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog)
    (seed : RSPAttemptCoins S κ L bits) :
    (rspAttemptRequest C₀ depth modes log seed).secondMessage.length ≤ questionCap := by
  unfold rspAttemptRequest rspAttemptRequestAtCount
  split
  · exact Nat.zero_le _
  · exact (sourceSecondQuestion_fits _).2

/-- Outgoing messages fit on every raw transcript, including histories an
arbitrary prover can submit. -/
theorem rspVerifierNext_fits {S : QFHEScheme} {κ L bits packetSize data gates reports C₀ depth r : ℕ}
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) :
    (rspVerifierNext S κ L bits C₀ depth r modes decode tape raw).length ≤
      rspHonestMessageCap r (rspAttemptCount C₀ modes.length depth) packetSize reports := by
  unfold rspVerifierNext
  dsimp only
  split
  · split
    · exact (rspRequest_first_fits hPackets C₀ depth modes _ _).trans (by unfold rspHonestMessageCap; omega)
    · exact (rspRequest_second_fits C₀ depth modes _ _).trans (by unfold rspHonestMessageCap; omega)
  · split
    · rename_i hRound
      have hCount := rspVerifierPrefixLog_count S κ L bits C₀ depth modes decode tape raw
      rw [hRound.1, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hCount
      have hHistory := rspVerifierPrefixLog_retained_banks S κ L bits C₀ depth modes decode tape raw
      have hTag := rspVerifierTagMessage_length_le r _ hHistory.1 hHistory.2
      rw [hCount] at hTag
      unfold rspHonestMessageCap
      omega
    · exact Nat.zero_le _

section ReportWidths

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {r : ℕ} (A B : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)] [∀ k, Fintype (B.tm.Γ k)]

/-- The capacity controls the complete measured words, including padding and
blank preparation replies. -/
theorem sourceSchedule_report_fits (tag : TagRoundBounds r) (attempts : ℕ)
    (source : RoundBounds) (capacity : ℕ) (hK : 11 ≤ source.source.k)
    (hStride : scheduleWidth B source capacity ≤ tag.stride)
    (hBase : tag.base = source.pipeline.width B) (hData : attempts * tag.stride ≤ tag.pipeline.data)
    (packetSize : ℕ) :
    let d := HonestRSPSchedule.fromSource B tag attempts source capacity hK hStride hBase hData
    ∀ s ∈ (d.prover A).steps,
      s.outW.length ≤ rspHonestMessageCap r attempts packetSize source.pipeline.reports := by
  dsimp only
  let d := HonestRSPSchedule.fromSource B tag attempts source capacity hK hStride hBase hData
  change ∀ s ∈ d.sourceSteps A ++ [d.tag.step A],
    s.outW.length ≤ rspHonestMessageCap r attempts packetSize source.pipeline.reports
  intro s h
  rcases List.mem_append.mp h with hs | ht
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
    obtain ⟨s₀, hSource, rfl⟩ := List.mem_map.mp hi
    change s₀ ∈ [attachedFirst B source capacity, attachedSecond B source capacity hK] at hSource
    simp only [NativeRoundSerializer.relocateStep, List.length_map]
    rcases List.mem_cons.mp hSource with rfl | h₂
    · change ((source.firstStep B).outW.map (firstBank B source capacity)).length ≤
        rspHonestMessageCap r attempts packetSize source.pipeline.reports
      rw [List.length_map, source.reportWidth B]
      unfold rspHonestMessageCap
      omega
    · obtain rfl := List.mem_singleton.mp h₂
      change ((honestSecondStep capacity).outW.map (secondBank B source capacity hK)).length ≤
        rspHonestMessageCap r attempts packetSize source.pipeline.reports
      rw [List.length_map, honestSecondStep_report_width]
      unfold rspHonestMessageCap
      omega
  · obtain rfl := List.mem_singleton.mp ht
    rw [d.tag.step_reportLength A]
    unfold rspHonestMessageCap
    omega

end ReportWidths

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme} {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

set_option maxRecDepth 12000 in
/-- The actual PPT verifier on its source setup has the literal finite-tape
rejection bound against the checked honest schedule. -/
theorem honestSourceClassicalCompleteness_of_effect (hS : S.Efficient) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : modes.length = r * r)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : tag.BellEffectCorrect M.toTM2ComputableAux (rspAttemptCount C₀ modes.length depth))
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
      rspHonestMessageCap r N packetSize reports⟩
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let P := d.prover M.toTM2ComputableAux
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.rounds p.encode = 2 * N + 1 ∧
      V.coinLen p.encode = N * rspAttemptCoinWidth S κ L bits ∧
      V.msgBound p.encode = p.messageCap ∧
      rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
        runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤
        Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
          N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε := by
  let N := rspAttemptCount C₀ modes.length depth
  let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
    rspHonestMessageCap r N packetSize reports⟩
  let B₀ := B.toTM2ComputableAux
  let src := (sourcePublic packetSize data gates reports hFit).bounds B
  let hK : 11 ≤ src.source.k := by exact le_rfl
  let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap hK hStride hBase hData
  let A := M.toTM2ComputableAux
  let P := d.prover A
  let W := rspAttemptCoinWidth S κ L bits
  let decode := sourceFirstDecoder sourceCircuit.code
  let error := Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
    N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε
  obtain ⟨V, hV, hSpec⟩ := uniformSourceVerifier hS
  have hValid : p.Valid := ⟨hC₀, hd, hdK, Nat.pos_of_ne_zero (NeZero.ne r), hGrid⟩
  obtain ⟨hRounds, hCoins, hCap, hView⟩ := hSpec p hValid
  dsimp only [p] at hView
  refine ⟨V, hV, hRounds, hCoins, hCap, ?_⟩
  change rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
    runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤ error
  rw [hRounds, hCoins]
  let pass (tape : Qubits (N * W)) := runParty
    (rspTagTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)) P (2 * N + 1) (some [true])
  let reject (tape : Qubits (N * W)) := runParty (V.party p.encode (List.ofFn tape)) P (2 * N + 1) none
  have hPass : 1 - error ≤ rspFairAverage pass :=
    honestSourceTagCompleteness_of_effect B M κ L bits C₀ depth modes packetSize data gates reports hFit tag hStride hBase hData
      hC₀ hd hdK hGrid.ge hPackets hCompiler hTag σ ε hε hCorrect hDepth hSize
  have hTotal (seed : Qubits (N * W)) : pass seed + reject seed = 1 := by
    let tape := List.ofFn seed
    let next := rspVerifierNext S κ L bits C₀ depth r modes decode tape
    let accept := rspVerifierAccepted S κ L bits C₀ depth r modes decode tape
    have hNext (tr : Transcript) : V.next (V.view p.encode tape tr) =
        next (tr.map fun e => e.2.take (V.msgBound p.encode)) := by
      rw [hCap]
      exact (hView tape tr).1
    have hAccept (tr : Transcript) : (V.output (V.view p.encode tape tr)).isSome =
        accept (tr.map fun e => e.2.take (V.msgBound p.encode)) := by
      rw [hCap]
      exact (hView tape tr).2
    have hMessage (raw : List Str) : (next raw).length ≤ V.msgBound p.encode := by
      rw [hCap]
      exact rspVerifierNext_fits modes decode tape raw hPackets
    have hReport (s : RoundStep P.n) (hs : s ∈ P.steps) : s.outW.length ≤ V.msgBound p.encode := by
      rw [hCap]
      exact sourceSchedule_report_fits A B₀ tag N src questionCap hK hStride hBase hData packetSize s hs
    have hReject := runFrom_verifier_reject_eq V p.encode tape P next accept hNext hAccept hMessage hReport
      0 (2 * N + 1) [] (by simp) (zeroState P.n)
    change runFrom (party (fun tr => next (tr.map Prod.snd)) (fun tr => accept (tr.map Prod.snd)))
        P (some [true]) 0 (2 * N + 1) [] (zeroState P.n) +
      runFrom (V.party p.encode tape) P none 0 (2 * N + 1) [] (zeroState P.n) = 1
    rw [hReject, boolean_runFrom_total, bornWeight_zeroState]
  have hAverage := congrArg rspFairAverage (funext hTotal)
  rw [rspFairAverage_add pass reject, rspFairAverage_const] at hAverage
  change rspFairAverage reject ≤ error
  linarith only [hAverage, hPass]

theorem honestSourceClassicalCompleteness (hS : S.Efficient) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode)
    (packetSize data gates reports stride : ℕ) (hFit : 11 ≤ data)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ stride)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : modes.length = r * r)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports)
    (hCompiler : SourceCompilerCorrect S f) (hTag : SourceTagCompilerCorrect tagFn)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ) :
    let N := rspAttemptCount C₀ modes.length depth
    let p : RSPPublicSetup := ⟨C₀, depth, κ, L, bits, r, modes, sourceCircuit.code,
      rspHonestMessageCap r N packetSize reports⟩
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let tag := rspTagBounds M r N stride (src.pipeline.width B₀)
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride rfl (by exact le_rfl)
    let P := d.prover M.toTM2ComputableAux
    ∃ V : ClassicalVerifier, V.IsPPT ∧ V.rounds p.encode = 2 * N + 1 ∧
      V.coinLen p.encode = N * rspAttemptCoinWidth S κ L bits ∧
      V.msgBound p.encode = p.messageCap ∧
      rspFairAverage (fun tape : Qubits (V.coinLen p.encode) =>
        runParty (V.party p.encode (List.ofFn tape)) P (V.rounds p.encode) none) ≤
        Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
          N * (ε + 2 * ((2 : ℝ) ^ bits)⁻¹) + (r * r : ℕ) * ε := by
  let N := rspAttemptCount C₀ modes.length depth
  let tag := rspTagBounds M r N stride
    (((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
  exact honestSourceClassicalCompleteness_of_effect B M hS κ L bits C₀ depth modes packetSize data gates reports
    hFit tag hStride rfl (Nat.le_refl _) hC₀ hd hdK hGrid hPackets hCompiler (tag.bellEffectCorrect M N hTag rfl)
    σ ε hε hCorrect hDepth hSize

end

end QSampVerif.HNTest.NativeMeasurement
