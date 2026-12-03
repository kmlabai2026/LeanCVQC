import Theorems.Lem_QSampVerif_SecurityParameters
import Theorems.Lem_QSampVerif_TicketPrecisionEmitter
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic
import Theorems.Lem_QSampVerif_HNSourceUniformCompleteness

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Compute the source and preparation scale from the real common input. -/
theorem protocolScale_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (protocolScale lam C.encode.length) := by
  obtain ⟨clog,hClog,hc⟩ := TicketPrecisionEmitter.clogUnary_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let two := StringTransducers.rewriteBits (unary 2) [] (fun _ => [])
  let one := StringTransducers.rewriteBits (unary 1) [] (fun _ => [])
  have hTwo : PolyTimeComputable two := StringTransducers.rewriteBits_polytime ..
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  let size (w : Str) := unary (field 1 w).length ++ two w
  have hSize : PolyTimeComputable size := (unaryLength_polytime.comp (hField 1)).append hTwo
  refine ⟨fun w => field 0 w ++ clog (size w) ++ one w,((hField 0).append (hClog.comp hSize)).append hOne,?_⟩
  intro lam C
  let w := commonInput lam C
  have h0 : field 0 w = unary lam := hF 0 ![unary lam,C.encode]
  have h1 : field 1 w = C.encode := hF 1 ![unary lam,C.encode]
  have hJoin (a b : ℕ) : unary a ++ unary b = unary (a+b) := (List.replicate_add a b true).symm
  have hSizeEq : size w = unary (C.encode.length+2) := by
    change unary (field 1 w).length ++ two w = _
    rw [h1,show two w = unary 2 by simp [two,StringTransducers.rewriteBits],hJoin]
  change field 0 w ++ clog (size w) ++ one w = _
  rw [h0,hSizeEq,hc,show one w = unary 1 by simp [one,StringTransducers.rewriteBits],hJoin,hJoin]
  rfl

private theorem protocolFixedPower_hasProgram {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (n : ℕ) :
    HasProgram (fun a => f a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (k := k) 1
  | succ n ih => simpa only [pow_succ] using mul ih hf

namespace HNTest.NativeMeasurement

/-- The source's homomorphic circuit is fixed. Its actual depth suffices
for the public QFHE request. -/
noncomputable def protocolSourceDepth : ℕ := depth sourceCircuit.circ

theorem protocolSourceRequest_polytime (b : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = (sourceRequest ((protocolScale lam C.encode.length)^b) protocolSourceDepth).serialInput := by
  obtain ⟨scale,hScale,hs⟩ := protocolScale_polytime
  obtain ⟨power,hPower,hp⟩ := protocolFixedPower_hasProgram (argument (0 : Fin 1)) b
  let security := power ∘ selfDelim ∘ scale
  have hSecurity : PolyTimeComputable security := hPower.comp (StringTransducers.selfDelim_polytime.comp hScale)
  let appendRequest (w : Str) := tup [w,unary protocolSourceDepth,unary (Question.frameWidth 9),unary sourceCircuit.k,sourceCircuit.code]
  let identity := StringTransducers.rewriteBits [] [] (fun b => [b])
  have hIdentity : PolyTimeComputable identity := StringTransducers.rewriteBits_polytime ..
  let constant (s : Str) := StringTransducers.rewriteBits s [] (fun _ => [])
  have hConstant (s : Str) : PolyTimeComputable (constant s) := StringTransducers.rewriteBits_polytime ..
  have hConstantApply (s w : Str) : constant s w = s := by
    induction w with
    | nil => simp [constant,StringTransducers.rewriteBits]
    | cons x w ih =>
      simp only [constant,StringTransducers.rewriteBits,List.flatMap_cons,List.nil_append] at ih ⊢
      exact ih
  have hPack (w : Str) : tup [identity w,constant (unary protocolSourceDepth) w,constant (unary (Question.frameWidth 9)) w,
      constant (unary sourceCircuit.k) w,constant sourceCircuit.code w] = appendRequest w := by
    rw [show identity w = w by simp [identity,StringTransducers.rewriteBits],hConstantApply,hConstantApply,hConstantApply,hConstantApply]
  have hAppend : PolyTimeComputable appendRequest := by
    have h := tuple_polytime [identity,constant (unary protocolSourceDepth),constant (unary (Question.frameWidth 9)),
      constant (unary sourceCircuit.k),constant sourceCircuit.code] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact hIdentity
      · apply hConstant
      · apply hConstant
      · apply hConstant
      · apply hConstant)
    simpa only [List.map_cons,List.map_nil,hPack] using h
  refine ⟨appendRequest ∘ security,hAppend.comp hSecurity,?_⟩
  intro lam C
  let μ := protocolScale lam C.encode.length
  have hκ : security (commonInput lam C) = unary (μ^b) := by
    change power (selfDelim (scale (commonInput lam C))) = _
    rw [hs lam C]
    simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hp (fun _ : Fin 1 => μ)
  change appendRequest (security (commonInput lam C)) = _
  rw [hκ]
  rfl

/-- The public source machine resources are derived from the actual
common input and bound all coins, packets, and compiled evaluations of
the designated source circuit. -/
theorem protocolSourcePublicFamily {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    ∃ (family : ℕ → TargetCircuit → PublicSource) (f : Str → Str), PolyTimeComputable f ∧
      ∀ lam C,
        let μ := protocolScale lam C.encode.length
        let p := family lam C
        f (commonInput lam C) = p.serialInput ∧ p.circuit = sourceCircuit ∧
        SourcePacketsFit S (μ^b) protocolSourceDepth p.packetSize p.data p.gates p.reports := by
  obtain ⟨request,hRequest,hr⟩ := protocolSourceRequest_polytime b
  obtain ⟨family,hCircuit,⟨encode,hEncode,he⟩,hFit⟩ := schemeBounds_polytime hS
  refine ⟨fun lam C => family (sourceRequest ((protocolScale lam C.encode.length)^b) protocolSourceDepth),
    encode ∘ request,hEncode.comp hRequest,?_⟩
  intro lam C μ p
  let d := sourceRequest (μ^b) protocolSourceDepth
  have hCode : p.circuit = sourceCircuit := hCircuit d
  refine ⟨?_,hCode,?_⟩
  · change encode (request (commonInput lam C)) = _
    rw [hr]
    exact he d
  · intro x hLen g e
    exact hFit d (List.ofFn g) x (List.ofFn e) List.length_ofFn hLen.le List.length_ofFn

end HNTest.NativeMeasurement

end QSampVerif
