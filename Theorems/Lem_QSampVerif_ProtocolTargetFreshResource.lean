import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedWeight

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation
open scoped Classical BigOperators

/-- Translate a native fresh packet to its original roster position
using the private member order for its gadget. -/
def targetCCZFreshAuxRole (order : Fin 3 → Bool) (p : UseBankAux) : TargetCCZAuxPacket :=
  match p with
  | .inl (g,r) => .hadamard g r
  | .inr (.inl (g,((b,t),r))) => .gadget g ((xor b (order g),t),r)
  | .inr (.inr (g,r)) => .lower g r

private theorem targetCCZFreshAuxRole_packet (order : Fin 3 → Bool) (p : UseBankAux) :
    targetCCZLocalBank (nativeUseMemberPacketPerm order (.inr p)) = .inr (targetCCZFreshAuxRole order p) := by
  rcases p with ⟨g,r⟩ | (⟨g,⟨⟨b,t⟩,r⟩⟩ | ⟨g,r⟩) <;> rfl

/-- The original fresh CCZ column depends only on the auxiliary packet
keys and coordinates. The live data and Section 10 root can change
independently without changing that column. -/
noncomputable def targetCCZFreshResource {v ambient : ℕ}
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (original : TargetCCZAuxPacket → Pad (Positions v))
    (place : TargetCCZAuxPacket × Fin (3*7^v) → Fin ambient) : QState ambient :=
  fun x =>
    let chart : UseBankAux → Report v := fun p b => packetBit (x (place (targetCCZFreshAuxRole order p,finProdFinEquiv b)))
    targetCCZPreparedAuxColumn π (Sum.elim (fun _ => ⟨0,0⟩) (original ∘ targetCCZFreshAuxRole order))
      (Sum.elim (fun _ => 0) chart ∘ useBankPacketIndex.symm)

private theorem targetCCZPreparedAuxColumn_congr {v : ℕ} (π : Equiv.Perm (Positions v))
    {keys₁ keys₂ : UseBankPacket → Pad (Positions v)}
    {a b : RegisterBasis v (Fintype.card UseBankPacket)}
    (hKeys : ∀ p : UseBankAux, keys₁ (.inr p) = keys₂ (.inr p))
    (hBasis : ∀ p : UseBankAux, a (useBankPacketIndex (.inr p)) = b (useBankPacketIndex (.inr p))) :
    targetCCZPreparedAuxColumn π keys₁ a = targetCCZPreparedAuxColumn π keys₂ b := by
  unfold targetCCZPreparedAuxColumn
  have hMember (g : Fin 3) (m : Bool) : keys₁ ∘ targetUseMemberPacket g m = keys₂ ∘ targetUseMemberPacket g m := by
    funext p
    exact hKeys _
  have hMemberBasis (g : Fin 3) (m : Bool) :
      a ∘ useBankPacketIndex ∘ targetUseMemberPacket g m = b ∘ useBankPacketIndex ∘ targetUseMemberPacket g m := by
    funext p
    exact hBasis _
  simp only [hMember,hMemberBasis,targetUseLowerPacket,hKeys,hBasis]

/-- The fresh auxiliary part of the physical loaded product is literally
the fixed accepted roster columns after the private member relabeling. -/
theorem targetCCZFreshResource_eq_loaded {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (x : Qubits ambient) :
    let bank := orderedNativeUsePlace order (targetCCZLocalBankPlace G.place)
    let assigned := targetCCZOrderedPadTable (targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)) order
    let accepted (p : TargetCCZAuxPacket) :=
      let o := R.keyOrigin p
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
    targetCCZPreparedAuxColumn π assigned (ambientPacketBasis bank x).1 =
      targetCCZFreshResource π order accepted (fun p => G.place (.inr p.1,p.2)) x := by
  intro bank assigned accepted
  apply targetCCZPreparedAuxColumn_congr
  · intro p
    change targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys)
      (targetCCZLocalBank (nativeUseMemberPacketPerm order (.inr p))) = accepted (targetCCZFreshAuxRole order p)
    rw [targetCCZFreshAuxRole_packet,targetCCZBankKey_initial]
    rfl
  · intro p
    funext b
    rw [ambientPacketBasis_used]
    change packetBit (x (bank (useBankPacketIndex (.inr p),finProdFinEquiv b))) =
      (Sum.elim (fun _ => 0) (fun p b => packetBit (x (G.place (.inr (targetCCZFreshAuxRole order p),finProdFinEquiv b))))
        (useBankPacketIndex.symm (useBankPacketIndex (.inr p)))) b
    rw [Equiv.symm_apply_apply]
    change packetBit (x (G.place (targetCCZLocalBank (useBankPacketIndex.symm
      (nativeUseMemberPerm order (useBankPacketIndex (.inr p)))),finProdFinEquiv b))) = _
    rw [nativeUseMemberPerm_packet,Equiv.symm_apply_apply,targetCCZFreshAuxRole_packet]
    rfl

/-- The fresh column depends only on the original placed auxiliary bits. -/
theorem targetCCZFreshResource_congrBits {v ambient : ℕ}
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (original : TargetCCZAuxPacket → Pad (Positions v))
    (place : TargetCCZAuxPacket × Fin (3*7^v) → Fin ambient)
    (x y : Qubits ambient) (hEqual : ∀ p, x (place p) = y (place p)) :
    targetCCZFreshResource π order original place x = targetCCZFreshResource π order original place y := by
  unfold targetCCZFreshResource
  simp only [hEqual]

end QSampVerif
