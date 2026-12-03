import Theorems.Lem_QSampVerif_PhysicalGateTags
import Theorems.Lem_QSampVerif_ProtocolNativeParameters
import Theorems.Lem_QSampVerif_UniformRealCompiler

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout UnaryTupleArithmetic

/-- Every job is one independent cut-and-choose run feeding a particular
distillation tree. The CNOT gadget uses the arity-two bare pair. -/
inductive PreparationTreeKind where
  | zero | plus | hadamard | cnotPair | ccz
  deriving DecidableEq

namespace PreparationTreeKind

def code : PreparationTreeKind → Str
  | .zero => [false,false,false]
  | .plus => [false,false,true]
  | .hadamard => [false,true,false]
  | .cnotPair => [false,true,true]
  | .ccz => [true,false,false]

def logicalWires : PreparationTreeKind → ℕ
  | .zero | .plus => 1
  | .hadamard => 2
  | .cnotPair => 16*2
  | .ccz => 3

def arity : PreparationTreeKind → ℕ
  | .ccz => 14
  | _ => 4

def realCopies (k : PreparationTreeKind) (depth : ℕ) : ℕ := k.arity^depth
def copies (k : PreparationTreeKind) (depth : ℕ) : ℕ := 2*k.realCopies depth

end PreparationTreeKind

def preparationJobsCode (word : List PreparationTreeKind) : Str := tup (word.map PreparationTreeKind.code)

private theorem preparationJobsCode_append (a b : List PreparationTreeKind) :
    preparationJobsCode (a++b) = preparationJobsCode a ++ preparationJobsCode b := by
  simp only [preparationJobsCode,List.map_append,tup,List.flatMap_append]

private theorem preparationJobsCode_replicate (n : ℕ) (w : List PreparationTreeKind) :
    preparationJobsCode (List.replicate n w).flatten = RepeatEmitter.repeatPayload n (preparationJobsCode w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,preparationJobsCode_append,ih,RepeatEmitter.repeatPayload]

/-- One root for the magic state and a fresh H pair, gadget pair, or lower
track root for each respective use in the physical CCZ injection. -/
def cczEvaluationJobs : List PreparationTreeKind :=
  [.ccz] ++ List.replicate 4 .hadamard ++ List.replicate 3 .cnotPair ++ List.replicate 6 .zero

/-- The auxiliary roots for one complete Section 10 distillation block.
The zeros include both the syndrome and the lower-track inputs. -/
def cczDistillationNodeJobs : List PreparationTreeKind :=
  List.replicate 138 .zero ++ List.replicate 24 .plus ++
    List.replicate 67 .hadamard ++ List.replicate 42 .cnotPair

/-- The internal vertices of a complete 14-ary distillation tree. -/
def cczDistillationNodes (depth : ℕ) : ℕ := (14^depth-1)/13

theorem cczDistillationNodes_succ (depth : ℕ) :
    cczDistillationNodes (depth+1) = 1+14*cczDistillationNodes depth := by
  have h (d : ℕ) : 14^d = 13*cczDistillationNodes d + 1 := by
    induction d with
    | zero => decide
    | succ d ih =>
      have hEq : 14^(d+1) = 13*(14*cczDistillationNodes d+1)+1 := by rw [pow_succ,ih]; ring
      have hDiv : cczDistillationNodes (d+1) = 14*cczDistillationNodes d+1 := by
        change (14^(d+1)-1)/13 = 14*cczDistillationNodes d+1
        rw [hEq,Nat.add_sub_cancel]
        omega
      rw [hDiv]
      exact hEq
  have hNext := h (depth+1)
  rw [pow_succ,h depth] at hNext
  omega

def gatePreparationJobs (nodes : ℕ) : Bool → List PreparationTreeKind
  | false => [.hadamard]
  | true => cczEvaluationJobs ++ (List.replicate nodes cczDistillationNodeJobs).flatten

/-- Initialization includes every realified work wire. Each instruction
then receives its own disjoint interval of jobs in the shared roster. -/
def preparationJobs (wireCount nodes : ℕ) (tags : Str) : List PreparationTreeKind :=
  List.replicate wireCount .zero ++ tags.flatMap (gatePreparationJobs nodes)

def protocolPreparationJobs (lam : ℕ) (C : TargetCircuit) : List PreparationTreeKind :=
  let μ := protocolScale lam C.encode.length
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  preparationJobs (ambientWidth C.n (targetTicketBits lam C)) (cczDistillationNodes ell)
    ((compiledTargetWord lam C).map PhysicalEmitter.gateTag)

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have hf : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← hf]
  exact StringTransducers.rewriteBits_polytime ..

private theorem repeatFixed_polytime {p : Str → Str} (hp : PolyTimeComputable p) (s : Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ w n, p w = unary n → f w = RepeatEmitter.repeatPayload n s := by
  obtain ⟨repeatWord,hRepeat,hr⟩ := RepeatEmitter.repeatPayload_polytime
  let frame := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => repeatWord (frame (p w) ++ s),(hRepeat.comp ((hFrame.comp hp).append (constant_polytime s))),?_⟩
  intro w n hn
  have hEnc : frame (p w) = encNat n := by rw [hn]; simp [frame,encNat,unary,StringTransducers.rewriteBits]
  change repeatWord (frame (p w) ++ s) = _
  rw [hEnc,hr]

private theorem gatePreparationJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ nodes (b : Bool),
      f (input (![nodes,b.toNat] : Fin 2 → ℕ)) = preparationJobsCode (gatePreparationJobs nodes b) := by
  let bit := argument (1 : Fin 2)
  obtain ⟨hCount,hHCount,hh⟩ := sub (constant 1) bit
  obtain ⟨cCount,hCCount,hc⟩ := bit
  obtain ⟨auxCount,hAuxCount,ha⟩ := mul (argument (0 : Fin 2)) (argument 1)
  obtain ⟨hEmit,hH,heH⟩ := repeatFixed_polytime hHCount (preparationJobsCode [.hadamard])
  obtain ⟨cEmit,hC,heC⟩ := repeatFixed_polytime hCCount (preparationJobsCode cczEvaluationJobs)
  obtain ⟨auxEmit,hAux,heAux⟩ := repeatFixed_polytime hAuxCount (preparationJobsCode cczDistillationNodeJobs)
  refine ⟨fun w => hEmit w ++ (cEmit w ++ auxEmit w),hH.append (hC.append hAux),?_⟩
  intro nodes b
  let a : Fin 2 → ℕ := ![nodes,b.toNat]
  change hEmit (input a) ++ (cEmit (input a) ++ auxEmit (input a)) = _
  rw [heH _ _ (hh a),heC _ _ (hc a),heAux _ _ (ha a)]
  cases b
  · simp [a,gatePreparationJobs,RepeatEmitter.repeatPayload]
  · simp [a,gatePreparationJobs,preparationJobsCode_append,preparationJobsCode_replicate,RepeatEmitter.repeatPayload]

private theorem preparationJobs_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wireCount nodes tags, f (tup [unary wireCount,unary nodes,tags]) =
      preparationJobsCode (preparationJobs wireCount nodes tags) := by
  obtain ⟨emit,hEmit,he⟩ := gatePreparationJobs_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hEmit
  obtain ⟨distribute,hDistribute,hd⟩ := TupleSharedHeader.prependHeader_polytime
  choose field hField hF using (fun i : Fin 3 => HonestSourceEval.tupField_polytime i)
  obtain ⟨zeros,hZeros,hz⟩ := repeatFixed_polytime (hField 0) (preparationJobsCode [.zero])
  let frame := StringTransducers.rewriteBits [] [] (fun b => selfDelim (unary b.toNat))
  have hFrame : PolyTimeComputable frame := StringTransducers.rewriteBits_polytime ..
  let records (w : Str) := distribute (selfDelim (field 1 w) ++ frame (field 2 w))
  have hRecords : PolyTimeComputable records :=
    hDistribute.comp ((StringTransducers.selfDelim_polytime.comp (hField 1)).append (hFrame.comp (hField 2)))
  refine ⟨fun w => zeros w ++ map (records w),hZeros.append (hMap.comp hRecords),?_⟩
  intro wireCount nodes tags
  let w := tup [unary wireCount,unary nodes,tags]
  have hW : field 0 w = unary wireCount := hF 0 ![unary wireCount,unary nodes,tags]
  have hN : field 1 w = unary nodes := hF 1 ![unary wireCount,unary nodes,tags]
  have hT : field 2 w = tags := hF 2 ![unary wireCount,unary nodes,tags]
  change zeros w ++ map (distribute (selfDelim (field 1 w) ++ frame (field 2 w))) = _
  have hTagFrame : frame tags = tup (tags.map fun b => unary b.toNat) := by
    simp [frame,StringTransducers.rewriteBits,tup,List.flatMap_map]
  rw [hz _ _ hW,hN,hT,hTagFrame,hd,hm,List.flatMap_map]
  have hZerosEq : RepeatEmitter.repeatPayload wireCount (preparationJobsCode [.zero]) =
      preparationJobsCode (List.replicate wireCount .zero) := by
    rw [← preparationJobsCode_replicate]
    congr 1
    suffices ∀ n : ℕ, (List.replicate n [PreparationTreeKind.zero]).flatten = List.replicate n .zero from this _
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.singleton_append,ih]
  rw [hZerosEq,preparationJobs,preparationJobsCode_append]
  congr 1
  clear hTagFrame hT hN hW w
  induction tags with
  | nil => rfl
  | cons b tags ih =>
    change emit (input (![nodes,b.toNat] : Fin 2 → ℕ)) ++
      List.flatMap (fun a => emit (tup [unary nodes,a])) (tags.map fun b => unary b.toNat) =
      preparationJobsCode (gatePreparationJobs nodes b ++ tags.flatMap (gatePreparationJobs nodes))
    rw [he,preparationJobsCode_append,ih]

/-- Allocate the complete public roster directly from the original
security parameter and target circuit. -/
theorem protocolPreparationJobs_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = preparationJobsCode (protocolPreparationJobs lam C) := by
  obtain ⟨compiled,hCompiled,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨params,hParams,hp⟩ := protocolNativeParametersFromCommon_polytime
  obtain ⟨leaf,hLeaf,hl⟩ := TupleFieldEmitter.extractField_polytime 8
  obtain ⟨nodes,hNodes,hn⟩ := UnaryVariableDivision.div (sub (argument (0 : Fin 1)) (constant 1)) (constant 13)
  obtain ⟨physical,hPhysical,hPhys⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨emit,hEmit,he⟩ := preparationJobs_polytime
  let wn := width ∘ compiled
  let nn := nodes ∘ selfDelim ∘ leaf ∘ params
  let tn := tags ∘ physical
  have hnP : PolyTimeComputable nn := hNodes.comp
    (StringTransducers.selfDelim_polytime.comp (hLeaf.comp hParams))
  refine ⟨fun w => emit (tup [wn w,nn w,tn w]),hEmit.comp (tuple_polytime [wn,nn,tn] ?_),?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hWidth.comp hCompiled
    · exact hnP
    · exact hTags.comp hPhysical
  · intro lam C
    let μ := protocolScale lam C.encode.length
    let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let w := commonInput lam C
    have hWeq : wn w = unary (ambientWidth C.n (targetTicketBits lam C)) := by
      change width (compiled (commonInput lam C)) = _
      rw [hc]
      exact hw [] rfl (unary (ambientWidth C.n (targetTicketBits lam C))) _
    have hLeq : leaf (params w) = unary (14^ell) := by
      change leaf (params (commonInput lam C)) = _
      rw [hp]
      let before := [unary (8*μ),unary (256*(8*μ)),unary (μ^3),unary ell,unary (Nat.clog 3 (μ^3)),
        unary (3 ^ Nat.clog 3 (μ^3)),unary (7 ^ Nat.clog 3 (μ^3)),unary (4^ell)]
      have hFrame : protocolNativeParameterWord μ = tup before ++ selfDelim (unary (14^ell)) ++ [] := by
        simp [protocolNativeParameterWord,before,ell,tup,List.append_assoc]
      rw [hFrame]
      exact hl before rfl _ []
    have hNeq : nn w = unary (cczDistillationNodes ell) := by
      change nodes (selfDelim (leaf (params w))) = _
      rw [hLeq]
      simpa only [input,List.ofFn_succ,List.ofFn_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        cczDistillationNodes] using hn (fun _ : Fin 1 => 14^ell)
    have hTeq : tn w = (compiledTargetWord lam C).map PhysicalEmitter.gateTag := by
      change tags (physical (commonInput lam C)) = _
      rw [hPhys,ht]
    change emit (tup [wn w,nn w,tn w]) = _
    rw [hWeq,hNeq,hTeq,he]
    rfl

end QSampVerif
