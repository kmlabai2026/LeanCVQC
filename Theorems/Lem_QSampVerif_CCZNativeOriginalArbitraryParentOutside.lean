import Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredParentPlacement
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Retiring the two original Bell banks and the original use replies
leaves the outer node wires on exactly the original full-bank chart. -/
theorem originalNodeRetiredParentPlacement_outside
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.2 =
      (P.fullNodeBankBasis node member x).2 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let S := ambientPacketBasis (P.syndromePlace node member)
  let r := (S x).2
  let y := P.syndromeFiberBase node member r
  let F := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let terminal := P.originalNodeDecoderTerminalBasis node member x
  have hTerminal : terminal.1.2.2 = (J r).2 := rfl
  have hChart : (E x).1.2.2 =
      (P.originalNodeParentReferenceEquiv node member split tr (L terminal.1.2.2).2).2.2 := rfl
  have hRef := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hRef
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  have hS := congrArg Prod.snd (S.apply_symm_apply (0,r))
  change (S y).2 = r at hS
  calc
    (E x).1.2.2 = (P.originalNodeDecoderPassiveSpectators node member split tr (J r).2).2 :=
      hChart.trans ((congrArg (fun t => (P.originalNodeParentReferenceEquiv node member split tr (L t).2).2.2)
        hTerminal).trans (congrArg (fun t => t.2.2) hRef))
    _ = ((F y).1).2.2.2 := (congrArg Prod.snd hPassive).symm
    _ = (ambientPacketBasis (P.fullBankPlace node member) y).2 :=
      P.originalNodeUseTerminalBasis_outside node member split tr y
    _ = (P.fullNodeBankBasis node member x).2 := by
      funext w
      let a : {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)} :=
        ⟨w.val,fun h => w.property (P.syndromePlace_subset_fullNodeBank node member h)⟩
      have hy : (S y).2 a = y w.val := ambientPacketBasis_unused (P.syndromePlace node member) y a
      have hx : (S x).2 a = x w.val := ambientPacketBasis_unused (P.syndromePlace node member) x a
      exact (ambientPacketBasis_unused (P.fullBankPlace node member) y w).trans
        (hy.symm.trans ((congrFun hS a).trans hx))

/-- The active coordinate of the reinstalled parent is read at the
original three surviving packets. -/
theorem originalNodeRetiredParentPlacement_packetReports
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.1 =
      fun r => P.decoderPacketReport x (node.retainedPacket member r) := by
  rw [P.originalNodeRetiredParentPlacement_active node member split tr x]
  funext r p
  rw [ambientPacketBasis_used,P.originalNodeDecoderActivePlace_at]
  rfl

private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Parent := RegisterBasis v 3 × P.Passive node member
private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Live := RegisterBasis v 3 × AmbientPacketReference (P.fullBankPlace node member)
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Reports (v : ℕ) := Use v × Tail v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- Reinstall a separated original parent and its same outside state
on the physical wires. All current inactive and fixed report
coordinates belong to the indicated residue. -/
theorem originalNodeRetiredParentAmbient_factor {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Reports v) (G : Matrix (Qubits n) (P.Parent node member) ℂ)
    (parent : RegisterBasis v 3 → ℂ) (inactive : P.Passive node member → ℂ)
    (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let B := P.fullNodeBankBasis node member
    let residue (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2 else 0
    let φ (a : P.Parent node member) := parent a.1 * (inactive a.2 * external (B.symm (0,a.2.2)))
    P.originalNodeRetiredParentAmbient node member split tr raw G *ᵥ
      (fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * (residue x * external x)) =
      G *ᵥ φ := by
  intro E B residue φ
  have hLift (x : Qubits ambient) :
      (if (E x).2 = raw then φ (E x).1 else 0) =
        parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * (residue x * external x) := by
    have hActive : (E x).1.1 = _ := P.originalNodeRetiredParentPlacement_packetReports node member split tr x
    have hExtent : (E x).1.2.2 = (B x).2 := P.originalNodeRetiredParentPlacement_outside node member split tr x
    have hExt : external (B.symm (0,(E x).1.2.2)) = external x := by
      rw [hExtent,P.originalNodeFullBankOutside_read node member external hAway x]
    unfold φ residue
    rw [hActive,hExt]
    by_cases h : (E x).2 = raw <;> simp only [h,if_true,if_false,zero_mul,mul_zero]
  have hColumn := P.originalNodeRetiredParentAmbient_mulVec node member split tr raw G φ
  exact (congrArg (P.originalNodeRetiredParentAmbient node member split tr raw G *ᵥ ·) (funext hLift).symm).trans hColumn

/-- The prepared inactive members and the complete original retired
reports are carried by this diagonal on the reinstated ambient
operator, leaving the next live parent and outside state coherent. -/
def originalNodeRetiredParentInactiveDiagonal
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (inactive : Inactive v → ℂ) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  Matrix.diagonal fun x => if (E x).2 = raw then inactive (E x).1.2.1 else 0

/-- The joint carried reference, installed on the exact ambient
parent, outside and fixed report basis. The original inactive
coordinates are absorbed by the corresponding diagonal operator. -/
def originalNodeRetiredParentLiftedReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (Ω : Matrix (P.Live node member) (P.Live node member) ℂ) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let live (x : P.Parent node member) : P.Live node member := (x.1,x.2.2)
  let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
  ((Ω.submatrix live live) ⊗ₖ fixed).submatrix E E

theorem originalNodeRetiredParentLiftedReference_posSemidef
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (Ω : Matrix (P.Live node member) (P.Live node member) ℂ) (hΩ : Ω.PosSemidef) :
    (P.originalNodeRetiredParentLiftedReference node member split tr raw Ω).PosSemidef := by
  let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
  let ket (a : Reports v) : ℂ := if a = raw then 1 else 0
  have hFixed : fixed = amplitudeDensity ket := by
    ext a b
    by_cases ha : a = raw <;> by_cases hb : b = raw <;>
      simp [fixed,ket,ha,hb,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  have hPos : fixed.PosSemidef := hFixed.symm ▸ Matrix.posSemidef_vecMulVec_self_star ket
  exact ((hΩ.submatrix _).kronecker hPos).submatrix _

private theorem nodeInactiveDiagonal_mulVec {A : Type*} [Fintype A] [DecidableEq A]
    (d φ : A → ℂ) (x : A) : (Matrix.diagonal d *ᵥ φ) x = d x * φ x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The output of an arbitrary local CCZ parent is in the same
physical form required by the next node cut, with the retired
coordinates contracted into the outer matrix. -/
theorem originalNodeRetiredParentAmbient_absorb {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ)
    (parent : RegisterBasis v 3 → ℂ) (inactive : Inactive v → ℂ)
    (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let B := P.fullNodeBankBasis node member
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    (M * D) *ᵥ (fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * external x) =
      G *ᵥ (fun a : P.Parent node member => parent a.1 * (inactive a.2.1 * external (B.symm (0,a.2.2)))) := by
  intro B M D
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let f (x : Qubits ambient) := parent (fun j => P.decoderPacketReport x (node.retainedPacket member j))
  let d (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2.1 else 0
  have hState : D *ᵥ (fun x => f x * external x) = fun x => f x * (d x * external x) := by
    funext x
    change (Matrix.diagonal d *ᵥ (fun x => f x * external x)) x = _
    rw [nodeInactiveDiagonal_mulVec,mul_left_comm]
  rw [← Matrix.mulVec_mulVec,hState]
  exact P.originalNodeRetiredParentAmbient_factor node member split tr raw G parent
    (fun r => inactive r.1) external hAway

/-- Contraction of the fixed retired reports and prepared inactive
members preserves the joint budget exactly. The new reference reads
the same live parent and original outside coordinates and carries
the fixed report word. -/
theorem originalNodeRetiredParentAmbient_absorb_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) (inactive : Inactive v → ℂ)
    (Ω : Matrix (P.Live node member) (P.Live node member) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let live (x : P.Parent node member) : P.Live node member := (x.1,x.2.2)
    let Ω₀ : Matrix (P.Parent node member) _ ℂ := Ω.submatrix live live
    let Ω₁ : Matrix (P.Parent node member) _ ℂ :=
      Matrix.of fun a b => inactive a.2.1 * Ω₀ a b * star (inactive b.2.1)
    let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D) = refMass Ω₁ G := by
  intro E M D live Ω₀ Ω₁ fixed
  have hDiag : D * (Ω₀ ⊗ₖ fixed).submatrix E E * Dᴴ = (Ω₁ ⊗ₖ fixed).submatrix E E := by
    let f (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2.1 else 0
    change Matrix.diagonal f * _ * (Matrix.diagonal f)ᴴ = _
    ext a b
    rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases ha : (E a).2 = raw <;> by_cases hb : (E b).2 = raw <;>
      simp [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Pi.star_apply,f,fixed,Ω₁,ha,hb,mul_assoc]
  calc
    _ = refMass (D * (Ω₀ ⊗ₖ fixed).submatrix E E * Dᴴ) M := by
      simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hDiag]
      exact P.originalNodeRetiredParentAmbient_reference node member split tr raw G Ω₁

/-- The original normalized live-parent reference with its coherent
inactive and outside spectator factor is exactly the reference
carried into the next physical frontier. -/
theorem originalNodeRetiredParentAmbient_absorb_uniformReference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) (inactive : Inactive v → ℂ)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let live (x : P.Parent node member) : P.Live node member := (x.1,x.2.2)
    let Ω₀ : Matrix (P.Parent node member) _ ℂ := (liveReference (RegisterBasis v 3) Ω).submatrix live live
    let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D) =
      refMass (liveReference (RegisterBasis v 3) (amplitudeDensity inactive ⊗ₖ Ω)) G := by
  intro E M D live Ω₀ fixed
  let Ω₁ : Matrix (P.Parent node member) _ ℂ :=
    Matrix.of fun a b => inactive a.2.1 * Ω₀ a b * star (inactive b.2.1)
  have hTensor : Ω₁ = liveReference (RegisterBasis v 3) (amplitudeDensity inactive ⊗ₖ Ω) := by
    ext a b
    simp only [Ω₁,Ω₀,live,liveReference,Matrix.of_apply,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
    ring
  exact (P.originalNodeRetiredParentAmbient_absorb_reference node member split tr raw G inactive
    (liveReference (RegisterBasis v 3) Ω)).trans (congrArg (fun X => refMass X G) hTensor)

/-- Install a clean or arbitrary retained parent and advance to the
next original chronological frontier. The existing past amplitude
and future supplies are carried with the same joint outside word. -/
theorem originalArbitraryFrontier_absorbParent {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,
      6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) (inactive : Inactive v → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (parent : RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let next := Function.update column (.inr node) parent
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    P.TreeResidueSupported member (done ++ [node]) ρ ∧
    (M * D) *ᵥ P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external =
      G *ᵥ (fun a : P.Parent node member => parent a.1 * (inactive a.2.1 * out (B.symm (0,a.2.2)))) := by
  intro B out next M D
  have hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out :=
    (P.originalArbitraryFrontier_cut member gates reports hDigits hSlots column hOrder ρ external hρ hExt).1
  obtain ⟨hRetained,hAdvance⟩ := P.originalArbitraryFrontier_advance member gates reports hDigits hSlots
    column parent hOrder ρ (fun _ => 1) external hρ (fun _ _ _ => rfl)
  have hρ' : (fun x => (1 : ℂ) * ρ x) = ρ := funext fun x => one_mul (ρ x)
  rw [hρ'] at hRetained hAdvance
  have hNext : P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external =
      fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * out x := by
    funext x
    exact (hAdvance x).trans (congrArg (parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * ·)
      (one_mul (out x)))
  refine ⟨hRetained,(congrArg ((M * D) *ᵥ ·) hNext).trans ?_⟩
  exact P.originalNodeRetiredParentAmbient_absorb node member split tr raw G parent inactive out hAway

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
