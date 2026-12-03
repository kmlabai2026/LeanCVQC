import Theorems.Lem_QSampVerif_NativePublicSourceResidual

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix Classical

/-- Add the copied original raw reply and the public challenge packet to a
local retained ket. Its packet bank includes the exact outgoing padded
message. The private key and its generation coins are absent from it. -/
noncomputable def publicResidualRecordKet {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) :
    QState ((nativePublicRetainedBase first prep).dataSize K C) :=
  let T := nativePublicRetainedBase first prep
  let bank := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  withPacket (withPacket ψ (placedFirstReplyEquiv first.outW (regularTagInputWire n) raw)) bank

private theorem withPacket_scale {m p : ℕ} (ψ : QState m) (tape : Qubits p) (z : ℂ) :
    withPacket (z • ψ) tape = z • withPacket ψ tape := by
  funext x
  by_cases hx : x ∘ packetWire m p = tape <;>
    simp only [withPacket,hx,if_true,if_false,Pi.smul_apply,smul_eq_mul,mul_zero]

private theorem publicResidualRecordKet_smul {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) (z : ℂ) :
    publicResidualRecordKet first prep K C ek ct raw (z • ψ) = z • publicResidualRecordKet first prep K C ek ct raw ψ := by
  let r := (first.outW.map (regularTagInputWire n)).length
  let p := (nativePublicRetainedBase first prep).packetSize K C
  let rawBits : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) raw
  let T := nativePublicRetainedBase first prep
  let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  change withPacket (withPacket (z • ψ) rawBits) tape = z • withPacket (withPacket ψ rawBits) tape
  rw [withPacket_scale ψ,withPacket_scale]

private noncomputable def publicResidualRecordReadout {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) : ℝ :=
  ∑ x, if x answer then ‖runLayered body (publicResidualRecordKet first prep K C ek ct raw ψ) x‖^2 else 0

private theorem publicResidualRecordReadout_smul {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (ek ct : Str) (raw : Qubits first.outW.length) (ψ : QState (regularTagWidth n)) (z : ℂ) :
    publicResidualRecordReadout first prep K C body answer ek ct raw (z • ψ) =
      ‖z‖^2 * publicResidualRecordReadout first prep K C body answer ek ct raw ψ := by
  unfold publicResidualRecordReadout
  rw [Finset.mul_sum]
  simp only [publicResidualRecordKet_smul,← nativeCircuitLinear_apply,map_smul,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_congr rfl
  intro x _
  cases x answer <;> simp

private theorem publicResidualBranchValue_extract {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (K C : ℕ) (chart : Layered (regularTagWidth n))
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (ek ct : Str) :
    let message := padEnc (tup [ek,ct])
    let ψ := runLayered first.circ (loadX first.inW message (runLayered prep (zeroState n)))
    nativePublicSourceBranchValue first prep (regularTagInputWire n) (retainedFlagWire n) K C
      (publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ chart) body) answer ek ct =
      ∑ raw : Qubits first.outW.length, publicResidualRecordReadout first prep K C body answer ek ct raw
        (runLayered chart (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw ψ))) := by
  intro message ψ
  have hBody : publicSourceChartBody first prep K C (nativeMarkedExtraction B anchor ++ chart) body =
      retainedPublicExtractionBody first B prep anchor K C (publicSourceChartBody first prep K C chart body) := by
    simp only [publicSourceChartBody,retainedPublicExtractionBody,Steane.embedCircuit,List.map_append]
    exact List.append_assoc _ _ _
  rw [hBody,nativePublicRetainedResponse_value]
  apply Finset.sum_congr rfl
  intro raw _
  unfold publicResidualRecordReadout
  let γ := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ project first.outW raw ψ)
  have hExtend : runLayered (publicSourceChartBody first prep K C chart body)
        (publicResidualRecordKet first prep K C ek ct raw γ) =
      runLayered body (publicResidualRecordKet first prep K C ek ct raw (runLayered chart γ)) := by
    let m := regularTagWidth n
    let r := (first.outW.map (regularTagInputWire n)).length
    let p := (nativePublicRetainedBase first prep).packetSize K C
    let tail : Layered (m+r+p) := body
    let localWord := Steane.embedCircuit (coreWire (m+r) p) (Steane.embedCircuit (coreWire m r) chart)
    let z : QState (m+r+p) := publicResidualRecordKet first prep K C ek ct raw γ
    change runLayered (localWord ++ tail) z = _
    have hAppend : runLayered (localWord ++ tail) z = runLayered tail (runLayered localWord z) :=
      List.foldl_append ..
    rw [hAppend]
    let σ : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) raw
    let T := nativePublicRetainedBase first prep
    let tape : Qubits p := Steane.replaceBits (outputWire K C T.first.inW.length) (initial K C T.first.inW.length ek ct)
      (fun j => (padEnc (tup [ek,ct])).getD j.val false)
    change runLayered tail (runLayered localWord (withPacket (withPacket γ σ) tape)) =
      runLayered tail (withPacket (withPacket (runLayered chart γ) σ) tape)
    apply congrArg (runLayered tail)
    unfold localWord
    rw [withPacket_embed,withPacket_embed]
  change (∑ x, if x answer then ‖runLayered (publicSourceChartBody first prep K C chart body)
    (publicResidualRecordKet first prep K C ek ct raw γ) x‖^2 else 0) = _
  rw [hExtend]

/-- The physical CPA test and the selected-block instrument use the same
raw records and the same postselected retained ket, with exactly the two
private coin probabilities already included. The continuation can
inspect the original `(ek,ct)` packet and raw ciphertext answer. -/
theorem nativePublicResidualWordValue_eq_records {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) :
    nativePublicResidualWordValue S κ L K C first B prep anchor axes body answer word q =
      ∑ r : SourceRecord S κ L first,
        let keys := S.gen κ L (List.ofFn r.1)
        let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn r.2.1)
        let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
          (runLayered prep (zeroState n)) r
        let localState := runLayered (word.circuit n axes) (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ))
        nativeWordReadout body answer (Matrix.vecMulVec (publicResidualRecordKet first prep K C keys.2 ct r.2.2 localState)
          (star (publicResidualRecordKet first prep K C keys.2 ct r.2.2 localState))) := by
  unfold nativePublicResidualWordValue nativePublicResidualBody
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,nativeWordReadout_dyad]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [publicResidualBranchValue_extract]
  let c := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hcSq : ‖(Real.sqrt c : ℂ)‖^2 = c := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc]
  rw [← mul_assoc]
  change c * (∑ raw, _) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn e)
  let response := project first.outW raw (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2,ct])) (runLayered prep (zeroState n))))
  let input := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ response)
  let compiled := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n)) (g,e,raw)
  let chart := word.circuit n axes
  let score := publicResidualRecordReadout first prep K C body answer keys.2 ct raw
  change c * score (runLayered chart input) =
    score (runLayered chart (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ compiled)))
  have hCompiled : compiled = (Real.sqrt c : ℂ) • response := rfl
  have hInput : retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ compiled) = (Real.sqrt c : ℂ) • input := by
    rw [hCompiled,Matrix.mulVec_smul,map_smul]
  have hRun : runLayered chart ((Real.sqrt c : ℂ) • input) = (Real.sqrt c : ℂ) • runLayered chart input := calc
    _ = nativeCircuitLinear chart ((Real.sqrt c : ℂ) • input) := (nativeCircuitLinear_apply _ _).symm
    _ = (Real.sqrt c : ℂ) • runLayered chart input := by rw [map_smul,nativeCircuitLinear_apply]
  rw [hInput,hRun]
  unfold score
  rw [publicResidualRecordReadout_smul,hcSq]

end QSampVerif.HNTest.NativeLabel
