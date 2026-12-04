import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeMatrix
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralStaticDecoders

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 36*(3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- The exact X-then-Z wire order of the original syndrome reply. -/
def nativeOriginalSyndromeWord (v : ℕ) : Word v ≃ SyndromeRegisters (Report v) :=
  (bitsEquiv (Width v)).trans (nativeSyndromeRawEquiv v)

theorem nativeOriginalSyndromeWord_z {v : ℕ} (w : Word v) (r : Fin 3) (c : Fin 9) (u : Positions v) :
    (nativeOriginalSyndromeWord v w).1 r c u = w (finProdFinEquiv (syndromeReadIndex (.inr (r,c)),finProdFinEquiv u)) := by
  change ((decide (w (finProdFinEquiv (syndromeReadIndex (.inr (r,c)),finProdFinEquiv u)) = 1)).toNat : ZMod 2) = _
  exact (by decide : ∀ t : ZMod 2, ((decide (t = 1)).toNat : ZMod 2) = t) _

theorem nativeOriginalSyndromeWord_x {v : ℕ} (w : Word v) (r c : Fin 3) (u : Positions v) :
    (nativeOriginalSyndromeWord v w).2 r c u = w (finProdFinEquiv (syndromeReadIndex (.inl (r,c)),finProdFinEquiv u)) := by
  change ((decide (w (finProdFinEquiv (syndromeReadIndex (.inl (r,c)),finProdFinEquiv u)) = 1)).toNat : ZMod 2) = _
  exact (by decide : ∀ t : ZMod 2, ((decide (t = 1)).toNat : ZMod 2) = t) _

theorem nativeOriginalSyndromeWord_add {v : ℕ} (a b : Word v) :
    nativeOriginalSyndromeWord v (a+b) = nativeOriginalSyndromeWord v a+nativeOriginalSyndromeWord v b := by
  apply Prod.ext <;> funext r c u
  · simp only [Prod.fst_add,Pi.add_apply,nativeOriginalSyndromeWord_z]
  · simp only [Prod.snd_add,Pi.add_apply,nativeOriginalSyndromeWord_x]

/-- The two uniform measured masks after the original syndrome basis
change. The X-checked packets exchange their pad components. -/
def nativeOriginalSyndromeMaskEquiv (v : ℕ) : Keys v ≃ Word v × Word v where
  toFun k := ((nativeOriginalSyndromeWord v).symm (fun r c => (k.1 r c).x,fun r c => (k.2 r c).z),
    (nativeOriginalSyndromeWord v).symm (fun r c => (k.1 r c).z,fun r c => (k.2 r c).x))
  invFun p := let a := nativeOriginalSyndromeWord v p.1; let b := nativeOriginalSyndromeWord v p.2
    (fun r c => ⟨a.1 r c,b.1 r c⟩,fun r c => ⟨b.2 r c,a.2 r c⟩)
  left_inv k := by rcases k with ⟨k,l⟩; simp only [Equiv.apply_symm_apply]
  right_inv p := by rcases p with ⟨p,q⟩; simp only [Prod.eta,Equiv.symm_apply_apply]

/-- Pick the syndrome packet prefix of an arbitrary complete native
prover reply after the verifier's exact clipping operation. -/
def nativeOriginalSyndromeSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : Word v :=
  (bitsEquiv (Width v)).symm (fun j => ((List.ofFn raw).take cap).getD j.val false)

/-- The permutation and strict code/trap checks applied to the decoded
physical syndrome row determine exactly the accepted rows. -/
noncomputable def nativeOriginalSyndromeAccept (v : ℕ) (π : Equiv.Perm (Positions v)) : Finset (Word v) :=
  Finset.univ.filter (fun w => zeroSyndromeAccepted v π (fun _ _ => ⟨0,0⟩,fun _ _ => ⟨0,0⟩)
    (nativeOriginalSyndromeWord v w))

theorem nativeOriginalSyndromeAccept_iff {v : ℕ} (π : Equiv.Perm (Positions v)) (k : Keys v) (w : Word v) :
    zeroSyndromeAccepted v π k (nativeOriginalSyndromeWord v w) ↔
      w+(nativeOriginalSyndromeMaskEquiv v k).1 ∈ nativeOriginalSyndromeAccept v π := by
  classical
  unfold nativeOriginalSyndromeAccept
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,nativeOriginalSyndromeWord_add]
  change zeroSyndromeAccepted v π k (nativeOriginalSyndromeWord v w) ↔
    zeroSyndromeAccepted v π (fun _ _ => ⟨0,0⟩,fun _ _ => ⟨0,0⟩)
      (nativeOriginalSyndromeWord v w + nativeOriginalSyndromeWord v
        ((nativeOriginalSyndromeWord v).symm (fun r c => (k.1 r c).x,fun r c => (k.2 r c).z)))
  simp only [Equiv.apply_symm_apply]
  unfold zeroSyndromeAccepted
  apply and_congr <;> apply forall_congr' <;> intro r <;> apply forall_congr' <;> intro c
  · unfold decodeRawZ rawZIndex
    simp only [Prod.fst_add,Pi.add_apply,add_zero]
  · unfold decodeRawX rawXIndex
    simp only [Prod.snd_add,Pi.add_apply,add_zero]
    split <;> rfl

/-- The literal original zero-syndrome test equals the measured word
guard on precisely its clipped authenticated reply. -/
theorem CCZGlobalPreparationLayout.literalSyndromeGuard_iff {v depth ambient reports : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (first : ℕ)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (digits : ∀ d ∈ P.keys, d.length ≤ 2)
    (cap : ℕ) (r : Qubits reports) (s : NativeCCZKeyState v) :
    let raw := (List.ofFn r).take cap
    let member := cczStateMembers (depth := depth) first s.verifierState
    let p := (P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) digits).readKeys s
    let m := nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys (runSyndromeKeys p))
    (P.roundAdvance split tracks node first π orders digits ⟨141,by decide⟩ raw s).isSome ↔
      Width v ≤ raw.length ∧ nativeOriginalSyndromeSelector v cap r+m.1 ∈ nativeOriginalSyndromeAccept v π := by
  intro raw member p m
  have hRead : nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap r) =
      nativeSyndromeRawEquiv v (fun j => raw.getD j.val false) := by
    unfold nativeOriginalSyndromeWord nativeOriginalSyndromeSelector
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hWidth,hGuard,_⟩ :=
      (P.roundAdvance_syndrome_literal split tracks node first π orders digits raw s t).1 ht
    refine ⟨hWidth,(nativeOriginalSyndromeAccept_iff π (syndromeReportKeys (runSyndromeKeys p)) _).1 ?_⟩
    rw [hRead]
    exact hGuard
  · rintro ⟨hWidth,hGuard⟩
    have hZero := (nativeOriginalSyndromeAccept_iff π (syndromeReportKeys (runSyndromeKeys p)) _).2 hGuard
    rw [hRead] at hZero
    unfold CCZGlobalPreparationLayout.roundAdvance
    rw [cczDistillationRoundAt_syndrome]
    change ((P.typedPacketContext (node.syndromePacket member) (node.decoderInputPacket member) digits).applyPatch s
      (nativeCCZAuthenticatedSyndromeKeys π p raw)).isSome
    unfold nativeCCZAuthenticatedSyndromeKeys
    have hIf : 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys p))
        (syndromeRawPackets (fun j => raw.getD j.val false)) := ⟨hWidth,hZero⟩
    rw [if_pos hIf]
    rfl

/-- Average the original syndrome measured keys in their exact physical
order, with the arbitrary prover's complete reply in the ciphertext
operator. The input density is expressed after the public syndrome
Clifford with the retained pads already carried. -/
theorem nativeOriginalSyndromeResponse_twirl {v ambient n : ℕ}
    (place : Fin 78 × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (τ : Matrix (Word v × (RegisterBasis v 42 × AmbientPacketReference place))
      (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ) :
    let E := nativeOriginalSyndromeMaskEquiv v
    let select := nativeOriginalSyndromeSelector v cap
    let K : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
      G * (nativeOriginalSyndromePrepare place)ᴴ
    let A : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
      answerOperator step msg raw * K
    (Fintype.card (Keys v) : ℂ)⁻¹ • (∑ p : Keys v,
      if Width v ≤ ((List.ofFn raw).take cap).length ∧
          zeroSyndromeAccepted v π p (nativeOriginalSyndromeWord v (select raw)) then
        let V : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
          A * nativePacketInputPad (E p)
        V * τ * Vᴴ
      else 0) =
    if Width v ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        let J := retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q
        J * τ * Jᴴ
    else 0 := by
  intro E select K A
  by_cases hWidth : Width v ≤ ((List.ofFn raw).take cap).length
  · rw [if_pos hWidth,show Fintype.card (Keys v) = Fintype.card (Word v × Word v) from Fintype.card_congr E]
    simp only [hWidth,true_and,nativeOriginalSyndromeAccept_iff]
    let f (q : Word v × Word v) := if select raw+q.1 ∈ nativeOriginalSyndromeAccept v π then
      let V : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
        A * nativePacketInputPad q
      V * τ * Vᴴ else 0
    change (↑(Fintype.card (Word v × Word v)) : ℂ)⁻¹ • (∑ p : Keys v, f (E p)) = _
    rw [E.sum_comp f]
    exact nativePacketResponse_originalPad_twirl step select msg K raw (nativeOriginalSyndromeAccept v π) τ
  · simp only [hWidth,false_and,if_false,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ
