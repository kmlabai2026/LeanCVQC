import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderLiteralReadPath
  originalDecoderPadMatrix originalDecoderFullSyndromePrepare originalDecoderPackedInput

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := P.OriginalDecoderRetainedBasis node member
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private theorem oneBadDecoder_phase_norm {v : ℕ} (k q : RegisterKeys v 42) :
    let a := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    a*star a = 1 := by
  intro a
  let t (j : Fin 42) := (q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x
  have ha : a = ∏ j, PauliBinary.sign (t j) * PauliBinary.sign 0 := by
    simp only [a,t,PauliBinary.sign_zero,mul_one]
  rw [ha]
  exact originalDecoderBell_pairPhase t (fun _ => 0)

/-- On the original decoder's complete physical reply, the arbitrary
native actor's inverse-CNOT response and all eleven complete Bell
responses remain in the common ciphertext operator. The one bad input
appears only as the reconstructed clear rows before the Bell guards. -/
theorem originalDecoderFullSyndromeOneBadDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (bad : Fin 14) (syn : SynKeys v) (o : OriginalDecoderOutsidePads v) (η : P.Ext node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.Input node member) ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (q : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm q,o)
    let fault := reconstructedTriple bad (unpermuteSyndromeFlips π syn)
    let ξ (q : OriginalDecoderPauliTape v) (a : P.Input node member) :=
      let U := P.originalDecoderSyndromeFreshInput node member π (key q).2 η
      let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase U)
      applyRegisterPads π (key q).1 (syndromeLivePauli bad fault D) a.1 a.2
    let W := P.originalDecoderFullSyndromePrepare node member
    let K := answerOperator step msg raw
    let G' := K*G*Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)
    let φ := originalDecoderReconstructedRows π bad syn η
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ q : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (K *ᵥ (G *ᵥ ξ q)))) =
      ∑ q : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape q) φ
          (originalDecoderDirectOuter cap F π decoded q G' * T) := by
  intro m path key fault ξ W K G' T φ
  let E := originalDecoderPadTape v
  let PadAt (q : OriginalDecoderPauliTape v) := originalDecoderPadMatrix π (E.symm q) T 0
  let χ (x : OriginalDecoderBasis v (P.Ref node member) 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hBranch (q : OriginalDecoderPauliTape v) : amplitudeDensity (K *ᵥ (G *ᵥ ξ q)) =
      amplitudeDensity (G' *ᵥ (PadAt q *ᵥ χ)) := by
    let k := (key q).1
    let keys := (key q).2
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let a := decoderPadCommutationPhase bad syn k
    let b := ∏ j, PauliBinary.sign ((Q j).z ⬝ᵥ (k' j).x+(k' j).z ⬝ᵥ (Q j).x)
    let A (r : RegisterBasis v 42) (y : Fin 11 → BellRecord v) (s : P.Ext node member) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k' (decodedPhaseInput η)) r s *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (y j).1 (y j).2
    have h₀ : W *ᵥ ξ q = a • originalDecoderPackedInput A :=
      P.originalDecoderFullSyndromePrepare_reconstructedPacked node member π k keys bad syn η
    let out : OriginalDecoderOutsidePads v := (fun j => k' j.val,fun j => (keys j).2)
    let first (j : Fin 11) := (k' (decoderHData j),(keys j).1)
    have hKey : (first,out) = (E.symm q,o) :=
      (originalDecoderSplitInputPads_apply k keys).symm.trans
        ((originalDecoderSplitInputPads v).apply_symm_apply (E.symm q,o))
    have hFirst : first = E.symm q := congrArg Prod.fst hKey
    have hOut : out = o := congrArg Prod.snd hKey
    have h₁ : originalDecoderPackedInput A = b •
        (originalDecoderPadMatrix π first (originalDecoderRetainedPad π out (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)) 0 *ᵥ χ) :=
      originalDecoderPackedReconstructed_ofBasis (inferInstance : Fintype (OriginalDecoderBasis v (P.Ref node member) 0))
        π bad syn k' keys η
    have h₂ : b • (originalDecoderPadMatrix π first
        (originalDecoderRetainedPad π out (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)) 0 *ᵥ χ) =
        b • (PadAt q *ᵥ χ) :=
      congrArg₂ (fun f o' => b • (originalDecoderPadMatrix π f
        (originalDecoderRetainedPad π o' (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)) 0 *ᵥ χ)) hFirst hOut
    have hW : W *ᵥ ξ q = (a*b) • (PadAt q *ᵥ χ) := by
      exact h₀.trans ((congrArg (a • ·) (h₁.trans h₂)).trans (smul_smul a b (PadAt q *ᵥ χ)))
    have hResponse : K *ᵥ (G *ᵥ ξ q) = G' *ᵥ (W *ᵥ ξ q) :=
      P.originalDecoderFullSyndromeResponse_factor node member step msg raw G (ξ q)
    have ha : a*star a=1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,decoderPadCommutationPhase_norm]
      norm_num
    have hb : b*star b=1 := oneBadDecoder_phase_norm k' Q
    have hab : (a*b)*star (a*b)=1 := by
      rw [star_mul,show (a*b)*(star b*star a)=(a*star a)*(b*star b) by ring,ha,hb,one_mul]
    rw [hResponse,hW,originalDecoderBell_conjugatePhase G' _ _ hab]
  simp only [hBranch]
  exact originalDecoderLiteralLayer_completeDensity π cap F decoded T G' φ

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
