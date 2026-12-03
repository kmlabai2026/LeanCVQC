import Theorems.Lem_QSampVerif_CCZNativeClearFrames

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose

/-- The verifier stage at each physical cut boundary, accounting for the
three unmeasured Pauli updates with the preceding read. -/
def nativeUseBoundaryKeyStage (s : Fin 11) : ℕ := ![0,3,4,5,6,8,8,10,10,12,13] s

/-- Actual key table carried between consecutive native read groups. -/
def nativeUseBoundaryKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v)
    (s : Fin 11) : NativeUseKeys v :=
  (((useKeyStages split tr π b.1 b.2.1 b.2.2).take (nativeUseBoundaryKeyStage s)).foldl
    Equiv.trans (Equiv.refl _)) p

/-- The preparation before a raw report applies precisely the three native
classical CNOT key updates on the ordered addressed pairs where relevant. -/
def nativeUsePreludeKeys {v : ℕ} (s : Fin 10) (p : NativeUseKeys v) : NativeUseKeys v :=
  if s = 0 then useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) p)
  else if s = 1 then useCNOTKeys 5 2 (by decide) p else p

theorem nativeUsePreGroupKeys_eq_prelude {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) (s : Fin 10) :
    nativeUsePreGroupKeys split tr π b p (nativeUseLayerGroup s) =
      nativeUsePreludeKeys s (nativeUseBoundaryKeys split tr π b p s.castSucc) := by
  fin_cases s <;> rfl

/-- After a raw report, the key table swaps the transported endpoints and
absorbs the decoded frames, including each following prescribed Pauli. -/
def nativeUseAfterReportKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (g : NativeUseGroup) (p : NativeUseKeys v) : NativeUseKeys v :=
  match g with
  | .hadamard h =>
    let y := useHKeys π (![5,1,1,2] h) h (b.1 h) p
    if h = 2 then usePauliKeys π 2 false (useDecodedBit b.2.2 0) y else y
  | .controlled c =>
    let y := useControlledCNOTKeys split tr π c (![0,0,1] c) (![1,2,2] c)
      (useDecodedBit b.2.2 c) (b.2.1 c) p
    if c = 1 then usePauliKeys π 1 (useDecodedBit b.2.2 1) false y
    else if c = 2 then usePauliKeys π 0 (useDecodedBit b.2.2 2) false y else y
  | .direct _ => p

theorem nativeUseBoundaryKeys_after_report {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) (s : Fin 10) :
    nativeUseBoundaryKeys split tr π b p s.succ =
      nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s)
        (nativeUsePreGroupKeys split tr π b p (nativeUseLayerGroup s)) := by
  fin_cases s <;> rfl

theorem nativeUseBoundaryKeys_zero {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) :
    nativeUseBoundaryKeys split tr π b p 0 = p := rfl

theorem nativeUseBoundaryKeys_last {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : NativeUseKeys v) :
    nativeUseBoundaryKeys split tr π b p 10 = useKeyTrajectory split tr π b.1 b.2.1 b.2.2 p := rfl

/-- The exact controlled-gadget clear frame changes a previously loaded
endpoint pad by the same affine rule as the verifier. -/
theorem absorb_nativeUseControlledFrame {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (c : Fin 3) (lower : Bool)
    (k : Fin 4 → Pad (Positions v)) (j : Fin 2) :
    let t := splitLayerLabels split (b.2.1 c)
    let f := gadgetOutputFrames cnotFrameUpdate (useDecodedBit b.2.2 c)
      (layerReports tr t.1) (layerReports tr t.2)
    trackKeys tr (updateOutputKeys tr π k f) lower j =
      absorbLogicalFrame π (trackKeys tr k lower j) (nativeUseControlledFrame split tr b c lower j).1
        (nativeUseControlledFrame split tr b c lower j).2 := rfl

/-- Before absorbing its clear frame, each surviving working packet keeps
the pad from its literal routed endpoint. An ordinary direct read only
shortens the working register. -/
def nativeUseWorkingRoutedSlot (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (i : Fin (nativeUseWorkingCount s.succ)) : UsePadSlot :=
  let wire := useWire (Fin.ofNat 6 i.val)
  let upper (g : Fin 3) (j : Fin 2) := useControlledEndpoint g (tr.symm (false,j))
  match s.val with
  | 0 => if i.val = 5 then useHadamardEndpoint 0 else wire
  | 2 => if i.val = 1 then useHadamardEndpoint 1 else wire
  | 3 => if i.val = 0 then upper 0 0 else if i.val = 1 then upper 0 1 else wire
  | 4 => if i.val = 1 then useHadamardEndpoint 2 else wire
  | 6 => if i.val = 0 then upper 1 0 else if i.val = 2 then upper 1 1 else wire
  | 8 => if i.val = 1 then upper 2 0 else if i.val = 2 then upper 2 1 else wire
  | 9 => if i.val = 2 then useHadamardEndpoint 3 else wire
  | _ => wire

/-- The two ends of each discarded controlled track retain their original
ordered virtual addresses for all following read groups. -/
def nativeUseLowerSlot (tr : Fin 4 ≃ Bool × Fin 2) {s : Fin 11}
    (i : Fin (nativeUseLowerCount s)) : UsePadSlot :=
  useControlledEndpoint (Fin.ofNat 3 (i.val / 2)) (tr.symm (true,Fin.ofNat 2 i.val))

private theorem controlledFrame_left {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (h : a ≠ d) (p : NativeUseKeys v) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p (useWire a) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (false,0))))
        (nativeUseControlledFrame split tr b c false 0).1 (nativeUseControlledFrame split tr b c false 0).2 :=
  (congrArg Prod.fst (useControlledCNOTKeys_live split tr π c a d h (useDecodedBit b.2.2 c) (b.2.1 c) p)).trans
    (absorb_nativeUseControlledFrame split tr π b c false (fun k => p (useControlledEndpoint c k)) 0)

private theorem controlledFrame_right {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (h : a ≠ d) (p : NativeUseKeys v) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p (useWire d) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (false,1))))
        (nativeUseControlledFrame split tr b c false 1).1 (nativeUseControlledFrame split tr b c false 1).2 :=
  (congrArg Prod.snd (useControlledCNOTKeys_live split tr π c a d h (useDecodedBit b.2.2 c) (b.2.1 c) p)).trans
    (absorb_nativeUseControlledFrame split tr π b c false (fun k => p (useControlledEndpoint c k)) 1)

private theorem noLogicalFrame {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) :
    absorbLogicalFrame π p false false = p := by
  have he : logicalPhysicalMask π false = 0 := by
    funext j
    simp [logicalPhysicalMask, dataMask, Function.comp_apply]
  cases p
  simp [absorbLogicalFrame, he]

private theorem usePauliKeys_apply_wire {v : ℕ} (π : Equiv.Perm (Positions v))
    (i j : Fin 6) (x z : Bool) (p : NativeUseKeys v) :
    usePauliKeys π i x z p (useWire j) =
      if j = i then absorbLogicalFrame π (p (useWire j)) x z else p (useWire j) := by
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, usePauliKeys_at]
  · rw [if_neg h, usePauliKeys_away]
    exact fun he => h (Sum.inl.inj he)

theorem nativeUseLayerGroup_values (s : Fin 10) :
    nativeUseLayerGroup s =
      ![.hadamard 0,.direct 0,.hadamard 1,.controlled 0,.hadamard 2,
        .direct 1,.controlled 1,.direct 2,.controlled 2,.hadamard 3] s := by
  fin_cases s <;> rfl

set_option maxHeartbeats 1500000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Exact coordinate identity between the decoded working frame and the
original verifier at each surviving packet on each native cut. -/
theorem nativeUseWorkingFrame_at_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : NativeUseKeys v) (i : Fin (nativeUseWorkingCount s.succ)) :
    let f := nativeUseWorkingFrame split tr b s i
    nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s) p (useWire (Fin.ofNat 6 i.val)) =
      absorbLogicalFrame π (p (nativeUseWorkingRoutedSlot tr s i)) f.1 f.2 := by
  rw [nativeUseLayerGroup_values s]
  fin_cases s <;> fin_cases i <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys, nativeUseWorkingFrame,
      nativeUseWorkingRoutedSlot, noLogicalFrame, usePauliKeys_apply_wire]
  all_goals
    first
      | rfl
      | apply useHKeys_live
      | (apply controlledFrame_left; decide)
      | (apply controlledFrame_right; decide)
      | (rw [useHKeys_away] <;> decide)
      | (rw [useControlledCNOTKeys_away] <;> first | decide | simp [useWire])

private theorem lower_frame_from_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (c : Fin 3) (a d : Fin 6) (p : NativeUseKeys v)
    (j : Fin 2) :
    useControlledCNOTKeys split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p
      (useControlledEndpoint c (tr.symm (true,j))) =
      absorbLogicalFrame π (p (useControlledEndpoint c (tr.symm (true,j))))
        (nativeUseControlledFrame split tr b c true j).1 (nativeUseControlledFrame split tr b c true j).2 :=
  (useControlledCNOTKeys_lower split tr π c a d (useDecodedBit b.2.2 c) (b.2.1 c) p j).trans
    (absorb_nativeUseControlledFrame split tr π b c true (fun k => p (useControlledEndpoint c k)) j)

private theorem usePauliKeys_at_lower {v : ℕ} (π : Equiv.Perm (Positions v))
    (a : Fin 6) (x z : Bool) (p : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    usePauliKeys π a x z p (useControlledEndpoint c j) = p (useControlledEndpoint c j) :=
  usePauliKeys_away π a x z p _ (by simp [useWire,useControlledEndpoint])

private theorem useHKeys_at_lower {v : ℕ} (π : Equiv.Perm (Positions v))
    (a : Fin 6) (h : Fin 4) (b : BellLabel) (p : NativeUseKeys v) (c : Fin 3) (j : Fin 4) :
    useHKeys π a h b p (useControlledEndpoint c j) = p (useControlledEndpoint c j) :=
  useHKeys_away π a h b p _ (by simp [useWire,useControlledEndpoint]) (by simp [useHadamardEndpoint,useControlledEndpoint])

private theorem useControlledCNOTKeys_at_old_lower {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (c g : Fin 3) (h : g ≠ c) (a d : Fin 6) (b : Bool) (lab : Fin 8 → BellLabel)
    (p : NativeUseKeys v) (j : Fin 4) :
    useControlledCNOTKeys split tr π c a d b lab p (useControlledEndpoint g j) =
      p (useControlledEndpoint g j) :=
  useControlledCNOTKeys_away split tr π c a d b lab p _
    (by simp [useWire,useControlledEndpoint]) (by simp [useWire,useControlledEndpoint])
    (fun k => by simp [useControlledEndpoint, h])

set_option maxHeartbeats 1000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Exact correspondence for both new lower output frames and every older
retired packet which the current controlled operation leaves alone. -/
theorem nativeUseLowerFrame_at_key {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : NativeUseKeys v) (i : Fin (nativeUseLowerCount s.succ)) :
    let f := nativeUseLowerFrame split tr b s i
    let slot := nativeUseLowerSlot tr i
    nativeUseAfterReportKeys split tr π b (nativeUseLayerGroup s) p slot =
      absorbLogicalFrame π (p slot) f.1 f.2 := by
  rw [nativeUseLayerGroup_values s]
  fin_cases s <;> fin_cases i <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys, nativeUseLowerFrame, nativeUseLowerSlot,
      noLogicalFrame, usePauliKeys_at_lower, useHKeys_at_lower, useControlledCNOTKeys_at_old_lower]
  all_goals exact lower_frame_from_key _ _ _ _ _ _ _ _ _

end QSampVerif.CCZInjection
