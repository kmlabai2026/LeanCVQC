import Theorems.Lem_QSampVerif_ProtocolTargetOriginalPadTape

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

/-- The original clipped H reply passes exactly the decoder fibre indexed
by the consumed part of the original pad tape. -/
theorem targetHadamardOriginalPadEquiv_accept {n reports : ℕ} (v cap : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel)
    (old : Fin n → Report v × Report v) (first second : Report v × Report v)
    (raw : Qubits reports) (hWidth : 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length) :
    let pads := targetHadamardOriginalPadEquiv v π i b (old,first,second)
    targetHadamardNativeSelector v cap raw + pads.2.1 ∈ strictBellWords v 1 π (fun _ => b) ↔
      (if 2*(3*7^v) ≤ ((List.ofFn raw).take cap).length then
        decodeBell v π (padComponents _ (old i)) (padComponents _ first)
          (nativeBellRawPair (pairs := 1) (fun j => ((List.ofFn raw).take cap).getD j.val false) 0)
        else none) = some b := by
  dsimp only
  rw [targetHadamardOriginalPadEquiv_measured,if_pos hWidth]
  exact targetHadamardNativeSelector_accept v cap raw π (padComponents _ (old i)) (padComponents _ first) b

private theorem nativeGroupAt (s : Fin 10) : nativeUseLayerGroup s = nativeUseGroupEquiv s :=
  congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt s.isLt))

private theorem nativeUseRawGroup_accept_congr (v : ℕ) (g : NativeUseGroup)
    (π : Equiv.Perm (Positions v)) (a b : UseRawRecord v) (d : UseDecodedRecord) (p : g.measuredPads v)
    (h : nativeUseRawGroupEquiv v a g = nativeUseRawGroupEquiv v b g) :
    g.verifierAccepts v π a d p ↔ g.verifierAccepts v π b d p := by
  cases g with
  | hadamard j =>
    change packBellWords v 1 (fun _ => a.1 j) = packBellWords v 1 (fun _ => b.1 j) at h
    have hh := congrFun ((packBellWords v 1).injective h) 0
    change (decodeBell v π p.1 p.2 (a.1 j) = some (d.1 j)) ↔
      (decodeBell v π p.1 p.2 (b.1 j) = some (d.1 j))
    rw [hh]
  | controlled j =>
    change packBellWords v 8 (a.2.1 j) = packBellWords v 8 (b.2.1 j) at h
    have hh := (packBellWords v 8).injective h
    change (decodeBellPairs v 8 π p.1 p.2 (a.2.1 j) = some (d.2.1 j)) ↔
      (decodeBellPairs v 8 π p.1 p.2 (b.2.1 j) = some (d.2.1 j))
    rw [hh]
  | direct j =>
    change useReportWord v (a.2.2 j) = useReportWord v (b.2.2 j) at h
    have hh := (useReportWord v).injective h
    change (if j = 0 then MeasurementBasis.x else .z).decode v π p (a.2.2 j) = some (useDecodedBit d.2.2 j) ↔
      (if j = 0 then MeasurementBasis.x else .z).decode v π p (b.2.2 j) = some (useDecodedBit d.2.2 j)
    rw [hh]

/-- Extract the ten original clipped reply words into their grouped CCZ
record, allowing the arbitrary prover's readout width to vary by stage. -/
noncomputable def targetCCZNativeRawTape (v cap : ℕ) (width : Fin 10 → ℕ)
    (raw : ∀ s, Qubits (width s)) : UseRawRecord v :=
  (nativeUseRawGroupEquiv v).symm fun g => targetCCZGroupNativeSelector v g cap (raw (nativeUseGroupEquiv.symm g))

/-- Every group in the full record is the public selector at its original
chronological cut. Extra bytes stay in the original physical response. -/
theorem targetCCZNativeRawTape_group (v cap : ℕ) (width : Fin 10 → ℕ)
    (raw : ∀ s, Qubits (width s)) (s : Fin 10) :
    nativeUseRawGroupEquiv v (targetCCZNativeRawTape v cap width raw) (nativeUseLayerGroup s) =
      targetCCZGroupNativeSelector v (nativeUseLayerGroup s) cap (raw s) := by
  unfold targetCCZNativeRawTape
  rw [Equiv.apply_symm_apply]
  have hs : nativeUseGroupEquiv.symm (nativeUseLayerGroup s) = s := by
    rw [nativeGroupAt,Equiv.symm_apply_apply]
  rw [hs]

/-- The strict decoder of a literal ten-reply record is exactly the
product of shifted word memberships in the original pad coordinates. -/
theorem targetCCZPadCut_accept {n v : ℕ} (select : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (keys : Fin n → Report v × Report v)
    (p : OriginalUsePads v) (hData : ∀ i, p.1 (targetCCZIncomingPadSlots i) = keys (select i))
    (cap : ℕ) (width : Fin 10 → ℕ) (raw : ∀ s, Qubits (width s)) :
    let tape := targetCCZNativeRawTape v cap width raw
    let pads := (targetCCZPadCut select split tracks π b).reindex (keys,(fun j => p.1 j.val),p.2)
    decodeNativeUse split tracks π (originalNativeUseAux p) (originalNativeUseKeys p) tape = some b ↔
      ∀ s : Fin 10, let g := nativeUseLayerGroup s
        targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g := by
  intro tape pads
  let check (g : NativeUseGroup) := g.verifierAccepts v π tape b
    (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g)
  have hGroup (s : Fin 10) : let g := nativeUseLayerGroup s
      (targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g) ↔ check g := by
    dsimp only
    let g := nativeUseLayerGroup s
    let localPads := nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g
    have h := targetCCZPadCut_measured select split tracks π b keys p hData s
    dsimp only at h
    change (targetCCZGroupNativeSelector v g cap (raw s) + (pads.2.1 s).1 ∈ nativeUseGroupAcceptSet v π b g) ↔ check g
    rw [show pads.2.1 s = g.physicalWordPad v localPads from h]
    refine (targetCCZGroupNativeSelector_accept v cap g split tracks π (raw s) b localPads).trans ?_
    apply nativeUseRawGroup_accept_congr
    exact (targetCCZNativeRawTape_group v cap width raw s).symm
  rw [decodeNativeUse_eq_some_iff_groups]
  change (∀ g, check g) ↔ _
  constructor
  · intro h s
    exact (hGroup s).2 (h _)
  · intro h g
    have he : nativeUseLayerGroup (nativeUseGroupEquiv.symm g : Fin 10) = g :=
      (nativeGroupAt _).trans (nativeUseGroupEquiv.apply_symm_apply _)
    exact he ▸ (hGroup (nativeUseGroupEquiv.symm g)).1 (h _)

end QSampVerif
