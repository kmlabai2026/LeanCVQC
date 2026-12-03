import Theorems.Lem_QSampVerif_CCZNativeLocalWorkingChart
import Theorems.Lem_QSampVerif_CCZNativeHonestLocalReplay

set_option autoImplicit false
set_option maxRecDepth 5150
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation

/-- Actual selected physical labels under the independently reordered
pair of members in each controlled auxiliary bank. -/
def orderedNativeUseMembers (chosen order : Fin 3 → Bool) : Fin 3 → Bool :=
  fun g => xor (chosen g) (order g)

private theorem xor_member_involution (a o : Bool) : xor (xor a o) o = a := by
  cases a <;> cases o <;> rfl

private def relabelUseMemberPacket (order : Fin 3 → Bool) : UseBankPacket → UseBankPacket
  | .inr (.inr (.inl (g,((b,half,lower,j),s)))) =>
      .inr (.inr (.inl (g,((xor b (order g),half,lower,j),s))))
  | a => a

/-- Only the member label of each original controlled resource packet
moves under a change in the private member order. -/
def nativeUseMemberPacketPerm (order : Fin 3 → Bool) : Equiv.Perm UseBankPacket where
  toFun := relabelUseMemberPacket order
  invFun := relabelUseMemberPacket order
  left_inv := by
    rintro (r | (⟨g,s⟩ | (⟨g,⟨⟨b,half,lower,j⟩,s⟩⟩ | ⟨g,r⟩)))
    · rfl
    · rfl
    · exact congrArg (fun b => (.inr (.inr (.inl (g,((b,half,lower,j),s)))) : UseBankPacket))
        (xor_member_involution b (order g))
    · rfl
  right_inv := by
    rintro (r | (⟨g,s⟩ | (⟨g,⟨⟨b,half,lower,j⟩,s⟩⟩ | ⟨g,r⟩)))
    · rfl
    · rfl
    · exact congrArg (fun b => (.inr (.inr (.inl (g,((b,half,lower,j),s)))) : UseBankPacket))
        (xor_member_involution b (order g))
    · rfl

/-- The same member relabeling on the numerical bank packet indices. -/
noncomputable def nativeUseMemberPerm (order : Fin 3 → Bool) : Equiv.Perm (Fin (Fintype.card UseBankPacket)) :=
  useBankPacketIndex.symm.trans ((nativeUseMemberPacketPerm order).trans useBankPacketIndex)

theorem nativeUseMemberPerm_packet (order : Fin 3 → Bool) (a : UseBankPacket) :
    nativeUseMemberPerm order (useBankPacketIndex a) = useBankPacketIndex (nativeUseMemberPacketPerm order a) := by
  simp only [nativeUseMemberPerm,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- Each original literal read and gate role is carried to the
reordered member at the same chronological step. -/
theorem nativeLocalUseRole_ordered (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadRoleCount s)) :
    nativeLocalUseRole split tr (orderedNativeUseMembers chosen order) i s r =
      nativeUseMemberPacketPerm order (nativeLocalUseRole split tr chosen i s r) := by
  let E := nativeUseMemberPacketPerm order
  let F (a b : CCZResolvedUsePacket) :=
    ∀ x : UseBankPacket, nativeLocalBankResolve i x = a → nativeLocalBankResolve i (E x) = b
  have h := cczUseReadRole_pair_cases split tr (fun _ => chosen) (fun _ => orderedNativeUseMembers chosen order) i F
    (fun a x hx => by
      have e : x = .inl a := nativeLocalBankResolve_injective i hx
      rw [e]
      rfl)
    (fun g a x hx => by
      have e : x = .inr (.inl (g,a)) := nativeLocalBankResolve_injective i hx
      rw [e]
      rfl)
    (fun g a x hx => by
      let y : UseBankPacket := .inr (.inr (.inl (g,((chosen g,a.1),a.2))))
      have e : x = y := nativeLocalBankResolve_injective i hx
      rw [e]
      rcases a with ⟨⟨half,lower,j⟩,s⟩
      rfl)
    (fun g a x hx => by
      have e : x = .inr (.inr (.inr (g,a))) := nativeLocalBankResolve_injective i hx
      rw [e]
      rfl) s r
  apply nativeLocalBankResolve_injective i
  rw [nativeLocalUseRole_resolve]
  exact (h (nativeLocalUseRole split tr chosen i s r) (nativeLocalUseRole_resolve split tr chosen i s r)).symm

/-- Exact numerical read addresses of the reordered original bank. -/
theorem nativeLocalUseWires_ordered (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (chosen order : Fin 3 → Bool) (i : Fin 14) (s : Fin 10) :
    nativeLocalUseWires split tr (orderedNativeUseMembers chosen order) i s =
      (nativeLocalUseWires split tr chosen i s).trans (nativeUseMemberPerm order).toEmbedding := by
  apply Function.Embedding.ext
  intro r
  unfold nativeLocalUseWires
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    nativeLocalUseRole_ordered,nativeUseMemberPerm_packet]

/-- Interpret the original physical full bank in logical member order,
with every nonmember packet and every packet column kept in place. -/
noncomputable def orderedNativeUsePlace {v ambient : ℕ} (order : Fin 3 → Bool)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) :
    Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient :=
  (((nativeUseMemberPerm order).toEmbedding).prodMap (Function.Embedding.refl _)).trans place

private theorem nativeLocalUsePlace_ordered {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen order : Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) :
    ((nativeLocalUseWires split tr (orderedNativeUseMembers chosen order) i s).prodMap (Function.Embedding.refl _)).trans place =
      ((nativeLocalUseWires split tr chosen i s).prodMap (Function.Embedding.refl _)).trans (orderedNativeUsePlace order place) := by
  rw [nativeLocalUseWires_ordered]
  apply Function.Embedding.ext
  rintro ⟨a,j⟩
  rfl

/-- The actual reordered physical evaluator command is exactly the
logically ordered command under the relative packet embedding. -/
theorem nativeLocalUseEval_ordered {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen order : Fin 3 → Bool) (i : Fin 14) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) :
    nativeLocalUseEval split tr (orderedNativeUseMembers chosen order) i s place =
      nativeLocalUseEval split tr chosen i s (orderedNativeUsePlace order place) := by
  unfold nativeLocalUseEval
  rw [nativeLocalUsePlace_ordered split tr chosen order i s place]

/-- The exact original raw projection is also invariant under this
coordinate change, including its complete untouched reference. -/
theorem nativeLocalUseProjected_ordered {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen order : Fin 3 → Bool) (i : Fin 14)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (s : Fin 10)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) :
    nativeLocalUseProjected split tr (orderedNativeUseMembers chosen order) i raw s place ψ =
      nativeLocalUseProjected split tr chosen i raw s (orderedNativeUsePlace order place) ψ := by
  unfold nativeLocalUseProjected
  dsimp only
  exact congrArg (fun q : Fin (cczUseReadRoleCount s) × Fin (3*7^v) ↪ Fin ambient => fun x : Qubits ambient =>
    let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) q
    if ∀ r, nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) x) r = raw s r then
      @runLayered ambient E.circ ψ x else 0) (nativeLocalUsePlace_ordered split tr chosen order i s place)

theorem nativeLocalUsePrefix_ordered {v ambient : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen order : Fin 3 → Bool) (i : Fin 14)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (ψ : QState ambient) (s : Fin 11) :
    nativeLocalUsePrefix split tr (orderedNativeUseMembers chosen order) i raw place ψ s =
      nativeLocalUsePrefix split tr chosen i raw (orderedNativeUsePlace order place) ψ s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [nativeLocalUsePrefix,Fin.induction_succ]
    change nativeLocalUseProjected split tr (orderedNativeUseMembers chosen order) i raw s place
        (nativeLocalUsePrefix split tr (orderedNativeUseMembers chosen order) i raw place ψ s.castSucc) =
      nativeLocalUseProjected split tr chosen i raw s (orderedNativeUsePlace order place)
        (nativeLocalUsePrefix split tr chosen i raw (orderedNativeUsePlace order place) ψ s.castSucc)
    rw [ih,nativeLocalUseProjected_ordered split tr chosen order i raw s place]

/-- Under a bank coordinate permutation, read its logical packet words by
precomposing the original indexed basis with that permutation. -/
theorem orderedNativeUsePlace_basis {v ambient : ℕ} (order : Fin 3 → Bool)
    (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    (ambientPacketBasis (orderedNativeUsePlace order place) x).1 =
      (ambientPacketBasis place x).1 ∘ nativeUseMemberPerm order := by
  funext j p
  rw [Function.comp_apply,ambientPacketBasis_used,ambientPacketBasis_used]
  rfl

/-- Numerical terminal working rows are renamed by the same original
member permutation as all earlier read operands. -/
theorem nativeUseMemberPerm_working_final (chosen order : Fin 3 → Bool) (j : Fin 3) :
    nativeUseMemberPerm order (useBankPacketIndex (useBankWorkingRole chosen 10 j)) =
      useBankPacketIndex (useBankWorkingRole (orderedNativeUseMembers chosen order) 10 j) := by
  rw [nativeUseMemberPerm_packet]
  fin_cases j <;> rfl

private abbrev PhysicalOrderBank (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- A member permutation conjugates the relative physical bank operator
on every coherent reference fiber. -/
theorem nativeLocalBankPrefix_ordered {v : ℕ} {R : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (chosen order : Fin 3 → Bool) (i : Fin 14)
    (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (φ : PhysicalOrderBank v → R → ℂ) (r : R) (s : Fin 11) (a : PhysicalOrderBank v) :
    nativeLocalBankPrefix split tr (orderedNativeUseMembers chosen order) i raw φ s a r =
      nativeLocalBankPrefix split tr chosen i raw (fun b t => φ (b ∘ (nativeUseMemberPerm order).symm) t) s
        (a ∘ nativeUseMemberPerm order) r := by
  let N := Fintype.card UseBankPacket
  let ambient := N*(3*7^v)
  let place : Fin N × Fin (3*7^v) ↪ Fin ambient := finProdFinEquiv.toEmbedding
  let q := orderedNativeUsePlace order place
  let E := nativeUseMemberPerm order
  let F : PhysicalOrderBank v → AmbientPacketReference place → ℂ := fun b _ => φ b r
  let G : PhysicalOrderBank v → AmbientPacketReference q → ℂ := fun b _ => φ (b ∘ E.symm) r
  let x := (ambientPacketBasis place).symm (a,fun _ => false)
  have h₀ : ambientPacketBasis place x = (a,fun _ => false) := Equiv.apply_symm_apply _ _
  have hInput : ambientPacketState place F = ambientPacketState q G := by
    funext y
    unfold ambientPacketState F G
    have hY := orderedNativeUsePlace_basis order place y
    change φ (ambientPacketBasis place y).1 r = φ ((ambientPacketBasis q y).1 ∘ E.symm) r
    rw [hY]
    congr 1
    funext t
    simp only [Function.comp_apply,E,Equiv.apply_symm_apply]
  have hPhysical : ambientPacketState place (nativeLocalBankPrefix split tr (orderedNativeUseMembers chosen order) i raw F s) =
      ambientPacketState q (nativeLocalBankPrefix split tr chosen i raw G s) := by
    rw [← nativeLocalUsePrefix_run split tr (orderedNativeUseMembers chosen order) i raw place F s,
      nativeLocalUsePrefix_ordered split tr chosen order i raw place (ambientPacketState place F) s,hInput,
      nativeLocalUsePrefix_run split tr chosen i raw q G s]
  have hx := congrFun hPhysical x
  unfold ambientPacketState at hx
  have h₁ : (ambientPacketBasis q x).1 = a ∘ E :=
    (orderedNativeUsePlace_basis order place x).trans (congrArg (fun b => b.1 ∘ E) h₀)
  rw [h₀,h₁] at hx
  exact (nativeLocalBankPrefix_fixedRef split tr _ i raw φ r s a).symm.trans
    ((nativeLocalBankPrefix_fixedRef split tr _ i raw F (fun _ => false) s a).trans
      (hx.trans ((nativeLocalBankPrefix_fixedRef split tr chosen i raw G _ s (a ∘ E)).symm.trans
        (nativeLocalBankPrefix_fixedRef split tr chosen i raw (fun b t => φ (b ∘ E.symm) t) r s (a ∘ E)))))

end QSampVerif.TriorthogonalCCZ
