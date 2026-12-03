import Theorems.Lem_QSampVerif_NativeMagicSupply
import Theorems.Lem_QSampVerif_TriorthogonalHonestNodeRetained

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace QSampVerif.TrapCode

open QAlgorithms

/-- A fixed report branch is linear in its live input amplitudes. -/
theorem HonestAuthenticatedSchedule.runPhysical_smul {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs)
    (raw : InstructionRecords v gs) (k : RegisterKeys v n) (c : ℂ) (f : RegisterBasis v n → Ref → ℂ) :
    P.runPhysical raw k (c • f) =
      (P.runPhysical raw k f).map (fun out => (out.1,c • out.2)) := by
  induction P generalizing k f with
  | nil => rfl
  | @cons g gs s ss ih =>
    simp only [HonestAuthenticatedSchedule.runPhysical]
    cases h : s.update k raw.1 with
    | none => rfl
    | some next =>
      dsimp only
      rw [map_smul, ih]

end QSampVerif.TrapCode

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection

private abbrev NodeCipher (v : ℕ) (Ref : Type*) := RegisterBasis v 42 → Ref → ℂ

private def coordinateMagicColumns {v : ℕ} (m : Fin 14 → RegisterBasis v 3 → ℂ) :
    (is : List (Fin 14)) → NativeMagicColumns v (is.map transversalCCZInstruction)
  | [] => ()
  | i :: is => (m i,coordinateMagicColumns m is)

private def coordinateMagicWeights (w : Fin 14 → ℂ) :
    (is : List (Fin 14)) → NativeMagicWeights (is.map transversalCCZInstruction)
  | [] => ()
  | i :: is => (w i,coordinateMagicWeights w is)

private theorem coordinateMagicWeight (w : Fin 14 → ℂ) (is : List (Fin 14)) :
    nativeMagicWeight (is.map transversalCCZInstruction) (coordinateMagicWeights w is) = (is.map w).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change w i * nativeMagicWeight (is.map transversalCCZInstruction) (coordinateMagicWeights w is) =
      w i * (is.map w).prod
    rw [ih]

private theorem coordinateScaledMagic {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : TransversalResources v) (w : Fin 14 → ℂ) (is : List (Fin 14)) :
    (transversalResourceWord S is).scaledMagic π (coordinateMagicWeights w is) =
      coordinateMagicColumns
        (fun i => w i • authenticatedMagicColumn π (S.pads i ∘ useWire ∘ Fin.castAdd 3)) is := by
  induction is with
  | nil => rfl
  | cons i is ih => exact Prod.ext rfl ih

/-- Full physical 14-to-1 block execution with the supplied fourteen triples
consumed at their original transversal addresses. -/
noncomputable def runHonestNodeSupplied {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (m : Fin 14 → RegisterBasis v 3 → ℂ)
    (k : RegisterKeys v 42) (f : NodeCipher v Ref) (raw : HonestNodeReports v) :
    Option (RegisterKeys v 42 × NodeCipher v Ref) := do
  let k' := runThreeBlockCnotKeys outerEncoderGates k
  let V := transversalResourceWord S.transversal (List.finRange 14)
  let p ← V.runSupplied π (coordinateMagicColumns m _) raw.1 k' (runThreeBlockCnot outerEncoderGates f)
  let q ← honestSyndromeStep π S.syndrome p.1 p.2 raw.2.1
  let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
  D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1) (runThreeBlockCnot outerDecoderGates q.2)

universe u

private theorem bindSome {A B : Type u} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl

/-- Actual replay on supplied child ciphertexts, each carrying its own
possibly subnormalized amplitude. -/
theorem runHonestNodeSupplied_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (w : Fin 14 → ℂ) (k : RegisterKeys v 42) (f : NodeCipher v Ref)
    (raw : HonestNodeReports v) :
    runHonestNodeSupplied π S (fun i =>
      w i • authenticatedMagicColumn π (S.transversal.pads i ∘ useWire ∘ Fin.castAdd 3)) k f raw =
      (runHonestNode π S k f raw).map (fun out => (out.1, (∏ i,w i) • out.2)) := by
  let is := List.finRange 14
  let V := transversalResourceWord S.transversal is
  let magics := fun i => w i • authenticatedMagicColumn π (S.transversal.pads i ∘ useWire ∘ Fin.castAdd 3)
  let D : HonestAuthenticatedSchedule v 42 Ref π decoderHWord := decoderHSchedule π S.decoderH
  let k' := runThreeBlockCnotKeys outerEncoderGates k
  let f' := runThreeBlockCnot outerEncoderGates f
  have h := V.runSupplied_scale π (coordinateMagicWeights w is) raw.1 k' 1 f'
  rw [show V.scaledMagic π (coordinateMagicWeights w is) = coordinateMagicColumns magics is from
    coordinateScaledMagic π S.transversal w is, one_smul, coordinateMagicWeight, one_mul] at h
  have hProd : (is.map w).prod = ∏ i,w i := by
    change ((List.finRange 14).map w).prod = _
    rw [← List.ofFn_eq_map, List.prod_ofFn]
  rw [hProd] at h
  unfold runHonestNodeSupplied runHonestNode
  dsimp only
  change (do
    let p ← V.runSupplied π (coordinateMagicColumns magics is) raw.1 k' f'
    let q ← honestSyndromeStep π S.syndrome p.1 p.2 raw.2.1
    D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1) (runThreeBlockCnot outerDecoderGates q.2)) = _
  rw [h]
  change _ = (do
    let p ← (V.schedule π).runPhysical raw.1 k' f'
    let q ← honestSyndromeStep π S.syndrome p.1 p.2 raw.2.1
    D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1)
      (runThreeBlockCnot outerDecoderGates q.2)).map _
  cases hp : (V.schedule π).runPhysical raw.1 k' f' with
  | none => rfl
  | some p =>
    simp only [Option.map_some,bindSome]
    let t := ∏ i,w i
    change (do
      let q ← honestSyndromeStep π S.syndrome p.1 (t • p.2) raw.2.1
      D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1)
        (runThreeBlockCnot outerDecoderGates q.2)) = _
    rw [honestSyndromeStep_smul]
    cases hq : honestSyndromeStep π S.syndrome p.1 p.2 raw.2.1 with
    | none => rfl
    | some q =>
      change D.runPhysical raw.2.2 (runThreeBlockCnotKeys outerDecoderGates q.1)
        (runThreeBlockCnot outerDecoderGates (t • q.2)) = _
      rw [runThreeBlockCipher_smul, HonestAuthenticatedSchedule.runPhysical_smul]
      rfl

/-- The keyed resource word built from the accepted child keys feeds
precisely the resulting three-block ciphertext column of each child. -/
theorem runHonestNodeSupplied_child_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (S : HonestNodeResources v) (children : Fin 14 → RegisterKeys v 3) (w : Fin 14 → ℂ)
    (k : RegisterKeys v 42) (f : NodeCipher v Ref) (raw : HonestNodeReports v) :
    runHonestNodeSupplied π (useChildMagicKeys S children)
      (fun i => w i • authenticatedMagicColumn π (children i)) k f raw =
      (runHonestNode π (useChildMagicKeys S children) k f raw).map (fun out => (out.1, (∏ i,w i) • out.2)) := by
  have h : (fun i => w i • authenticatedMagicColumn π (children i)) = fun i =>
      w i • authenticatedMagicColumn π ((useChildMagicKeys S children).transversal.pads i ∘ useWire ∘ Fin.castAdd 3) := by
    funext i
    congr 2
    funext j
    exact (useChildMagicKeys_at S children i j).symm
  rw [h]
  exact runHonestNodeSupplied_scale π (useChildMagicKeys S children) w k f raw

end QSampVerif.TriorthogonalCCZ
