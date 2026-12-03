import Theorems.Lem_QSampVerif_CCZNativePhysicalReadSplit

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private theorem cnotPlacedHead_eq {roles₁ roles₂ width ambient : ℕ}
    (p : Fin roles₁ × Fin width ↪ Fin ambient) (q : Fin roles₂ × Fin width ↪ Fin ambient)
    (g : Fin 2 ↪ Fin roles₁) (h : Fin 2 ↪ Fin roles₂)
    (same : ∀ i j, p (g i,j) = q (h i,j)) :
    (show Layered ambient from (packetCliffordEval [.cnot g] [] p).circ) =
      (show Layered ambient from (packetCliffordEval [.cnot h] [] q).circ) := by
  simp only [packetCliffordEval_circuit,List.flatMap_singleton]
  apply congrArg List.ofFn
  funext j
  have he : g.trans (placedPacketColumn p j) = h.trans (placedPacketColumn q j) :=
    Function.Embedding.ext fun i => same i j
  simp only [PacketGate.cnot]
  rw [he]

private theorem cnotPlacedTwo_eq {roles₁ roles₂ width ambient : ℕ}
    (p : Fin roles₁ × Fin width ↪ Fin ambient) (q : Fin roles₂ × Fin width ↪ Fin ambient)
    (g₀ g₁ : Fin 2 ↪ Fin roles₁) (h₀ h₁ : Fin 2 ↪ Fin roles₂)
    (same₀ : ∀ i j, p (g₀ i,j) = q (h₀ i,j)) (same₁ : ∀ i j, p (g₁ i,j) = q (h₁ i,j)) :
    (show Layered ambient from (packetCliffordEval [.cnot g₀,.cnot g₁] [] p).circ) =
      (show Layered ambient from (packetCliffordEval [.cnot h₀,.cnot h₁] [] q).circ) := by
  have hA := cnotPlacedHead_eq p q g₀ h₀ same₀
  have hB := cnotPlacedHead_eq p q g₁ h₁ same₁
  simp only [packetCliffordEval_circuit,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hA hB ⊢
  rw [hA,hB]

private def stageOneResolved (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) (j : Fin 6) : CCZResolvedUsePacket :=
  if j = 5 then resolveUsePacket member (useHadamard i 0 1) else .inl j

private theorem stageOneResolved_h (member : Fin 14 → Fin 3 → Bool) (i : Fin 14) :
    resolveUsePacket member (useHadamard i 0 1) = .inr (CCZNodeAuxPacket.useH i 0 1) := by
  change Sum.inr (if member 0 0 then _ else _) = _
  split <;> rfl

/-- Six live ciphertexts after the first H. Wire 5 is the original
teleportation recipient and every other wire still uses its incoming packet. -/
def CCZTreeNode.useAfterFirstH {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) : Fin 6 ↪ CCZTreePacket depth := by
  refine ⟨node.resolveUseAddress member i ∘ stageOneResolved (member node) i,
    node.resolveUseAddress_injective member i _ ?_ ?_⟩
  · intro a b he
    unfold stageOneResolved at he
    rw [stageOneResolved_h] at he
    by_cases ha : a = 5 <;> by_cases hb : b = 5 <;> simp [ha,hb] at he ⊢
    · exact he
  · intro a r he
    unfold stageOneResolved at he
    rw [stageOneResolved_h] at he
    split at he
    · exact Sum.inr_ne_inl (Sum.inr.inj he)
    · exact Sum.inl_ne_inr he

theorem CCZTreeNode.useAfterFirstH_at {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) : node.useAfterFirstH member i 5 = .inr (node,CCZNodeAuxPacket.useH i 0 1) := by
  change node.resolveUseAddress member i (stageOneResolved (member node) i 5) = _
  unfold stageOneResolved
  rw [if_pos rfl,stageOneResolved_h]
  rfl

theorem CCZTreeNode.useAfterFirstH_away {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) {r : Fin 6} (h : r ≠ 5) : node.useAfterFirstH member i r = node.useInputPacket member i r := by
  change node.resolveUseAddress member i (stageOneResolved (member node) i r) = _
  unfold stageOneResolved
  rw [if_neg h]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- Both prelude CNOTs at the first cut act on the original live working
packets, at positions 0→3 and 1→4 in the analysis. -/
theorem firstUsePrelude_circuit :
    (cczUseReadSplit 0).beforeCircuit (P.useReadPlace node member split tracks i 0) =
      (show Layered ambient from
        (packetCliffordEval [.cnot (useAddressPair (0 : Fin 6) 3 (by decide)),
          .cnot (useAddressPair (1 : Fin 6) 4 (by decide))] [] (P.useInput node member i)).circ) := by
  let p : Fin 6 × Fin (3*7^v) ↪ Fin ambient := P.useReadPlace node member split tracks i 0
  let q := P.useInput node member i
  exact cnotPlacedTwo_eq p q (useAddressPair (2 : Fin 6) 3 (by decide)) (useAddressPair (4 : Fin 6) 5 (by decide))
    (useAddressPair (0 : Fin 6) 3 (by decide)) (useAddressPair (1 : Fin 6) 4 (by decide))
    (fun b j => by fin_cases b <;> rfl) (fun b j => by fin_cases b <;> rfl)

/-- The second-cut prelude is the CNOT from the newly teleported packet 5
into the original live working packet 2. -/
theorem secondUsePrelude_circuit :
    (cczUseReadSplit 1).beforeCircuit (P.useReadPlace node member split tracks i 1) =
      (show Layered ambient from
        (packetCliffordEval [.cnot (useAddressPair (5 : Fin 6) 2 (by decide))] []
          (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place)).circ) := by
  let p : Fin 2 × Fin (3*7^v) ↪ Fin ambient := P.useReadPlace node member split tracks i 1
  let q := CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place
  exact cnotPlacedHead_eq p q (useAddressPair (0 : Fin 2) 1 (by decide)) (useAddressPair (5 : Fin 6) 2 (by decide))
    (fun b j => by fin_cases b <;> rfl)

/-- Its literal first command therefore uses exactly the working pullback
of `nativeUseCutPrelude`, even with all other packets entangled. -/
theorem firstUsePrelude_run (φ : RegisterBasis v 6 → AmbientPacketReference (P.useInput node member i) → ℂ) :
    let q := P.useInput node member i
    runLayered ((cczUseReadSplit 0).beforeCircuit (P.useReadPlace node member split tracks i 0)) (ambientPacketState q φ) =
      ambientPacketState q (fun a r => φ (nativeCNOTAtEquiv (useAddressPair 0 3 (by decide))
        (nativeCNOTAtEquiv (useAddressPair 1 4 (by decide)) a)) r) := by
  intro q
  rw [P.firstUsePrelude_circuit node member split tracks i]
  exact packetCnotWordEval_run q [useAddressPair 0 3 (by decide),useAddressPair 1 4 (by decide)] [] φ

theorem secondUsePrelude_run (φ : RegisterBasis v 6 →
    AmbientPacketReference (CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place) → ℂ) :
    let q := CCZTreeNode.placePackets (node.useAfterFirstH member i) P.place
    runLayered ((cczUseReadSplit 1).beforeCircuit (P.useReadPlace node member split tracks i 1)) (ambientPacketState q φ) =
      ambientPacketState q (fun a r => φ (nativeCNOTAtEquiv (useAddressPair 5 2 (by decide)) a) r) := by
  intro q
  rw [P.secondUsePrelude_circuit node member split tracks i]
  exact packetCnotWordEval_run q [useAddressPair 5 2 (by decide)] [] φ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
