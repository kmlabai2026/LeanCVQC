import Theorems.Lem_QSampVerif_CCZNativeOriginalAmbientLayer
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralAcceptedTrajectory
import Theorems.Lem_QSampVerif_ProtocolTargetCCZPauli

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

private abbrev Cuts := 14*10
private abbrev Word (v k : ℕ) := NativeMeasuredWord (nativeUseLayerGroupWidth v k)

private theorem originalLayerWord_add (v : ℕ) (k : Fin Cuts) (a b : Word v k) :
    nativeUseLayerWordEquiv v k (a+b) = nativeUseLayerWordEquiv v k a + nativeUseLayerWordEquiv v k b := by
  let F (g : NativeUseGroup) := NativeMeasuredWord (g.width v)
  have h {g j : NativeUseGroup} (e : g = j) (x y : F g) :
      cast (congrArg F e) (x+y) = cast (congrArg F e) x + cast (congrArg F e) y := by
    cases e
    rfl
  exact h (nativeUseLayerGroup_eq_local k) a b

/-- Select the original authenticated reply at its chronological use
cut. Every additional native output wire stays in the physical reply. -/
noncomputable def nativeCCZOriginalLayerSelector (v cap k : ℕ) {reports : ℕ} (raw : Qubits reports) : Word v k :=
  if hk : k < Cuts then
    let c : Fin Cuts := ⟨k,hk⟩
    (nativeUseLayerWordEquiv v c).symm
      (targetCCZGroupNativeSelector v (nativeUseLayerGroup (nativeUseLayerAddress c).2) cap raw)
  else 0

/-- The fourteen raw use records are exactly the authenticated
projections of the original clipped physical replies. -/
noncomputable def nativeCCZOriginalLayerRaw {ambient : ℕ} (v cap : ℕ)
    (F : NativePacketPathFields ambient) : Fin 14 → UseRawRecord v :=
  (nativeUseLayerRawTableEquiv v).symm (fun k => nativeCCZOriginalLayerSelector v cap k (F.raw k))

theorem nativeCCZOriginalLayerRaw_at {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin Cuts) :
    nativeUseLayerOriginalRawAt v split tracks π (nativeCCZOriginalLayerRaw v cap F) b k =
      nativeCCZOriginalLayerSelector v cap k (F.raw k) := by
  rw [← nativeUseLayerRawTableEquiv_original v split tracks π _ b k,nativeCCZOriginalLayerRaw]
  exact congrFun ((nativeUseLayerRawTableEquiv v).apply_symm_apply _) k

/-- The physical read path uses all native step and reply fields, but
accepts only strict compatible words with the complete verified width. -/
noncomputable def nativeCCZOriginalLayerReadPath {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) : NativePacketReadPath ambient (nativeUseLayerGroupWidth v) :=
  let R := nativeCCZOriginalLayerRaw v cap F
  let select := fun k => nativeCCZOriginalLayerSelector v cap k
  F.readPath select fun k =>
    if nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length then
      nativeUseLayerOriginalAcceptAt v split tracks π R b k (select k (F.raw k))
    else ∅

private theorem originalLayerReadPath_at {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) (k : Fin Cuts) :
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let i := (nativeUseLayerAddress k).1
    let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
    let raw := (List.ofFn (F.raw k)).take cap
    let pad := nativeUseGroupMeasuredPads split tracks π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g
    path.select k (path.raw k) + (nativeUseOriginalWordPadAt split tracks π b p k).1 ∈ path.accept k ↔
      g.width v ≤ raw.length ∧ g.verifierAccepts v π (targetCCZGroupRawRecord v g raw) (b i) pad := by
  intro path i g raw pad
  let S := nativeCCZOriginalLayerSelector v cap k (F.raw k)
  let R := nativeCCZOriginalLayerRaw v cap F
  let q := nativeUseOriginalWordPadAt split tracks π b p k
  let width := nativeUseLayerGroupWidth v k
  change S+q.1 ∈ (if width ≤ raw.length then nativeUseLayerOriginalAcceptAt v split tracks π R b k S else ∅) ↔ _
  have hWidth : width = g.width v := congrArg (NativeUseGroup.width v) (nativeUseLayerGroup_eq_local k)
  rw [hWidth]
  by_cases h : g.width v ≤ raw.length
  · rw [if_pos h]
    simp only [h,true_and]
    let E := nativeUseLayerWordEquiv v k
    have hSelect : E S = targetCCZGroupNativeSelector v g cap (F.raw k) := by
      have hS : S = E.symm (targetCCZGroupNativeSelector v g cap (F.raw k)) :=
        dif_pos k.isLt
      exact (congrArg E hS).trans (E.apply_symm_apply _)
    have hKey : E q.1 = (g.physicalWordPad v pad).1 :=
      congrArg Prod.fst (nativeUseOriginalWordPadAt_eq_physical split tracks π b p k)
    refine (nativeUseLayerOriginalAcceptAt_mem_group v split tracks π R b k S (S+q.1)).trans ?_
    rw [originalLayerWord_add,hSelect,hKey]
    exact targetCCZGroupNativeSelector_accept v cap g split tracks π (F.raw k) (b i) pad
  · rw [if_neg h]
    simp only [Finset.notMem_empty,h,false_and]

/-- A single original pad tape passes the complete native injection
layer exactly when all actual clipped local reports pass with full
authenticated width and the original strict decoded refinement. -/
theorem nativeCCZOriginalLayerReadPath_passes {v ambient : ℕ}
    (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    path.passes 0 Cuts (nativeCCZOriginalLayerTapeEquiv π split tracks b p).1 ↔
      ∀ k : Fin Cuts,
        let i := (nativeUseLayerAddress k).1
        let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
        let raw := (List.ofFn (F.raw k)).take cap
        g.width v ≤ raw.length ∧
          g.verifierAccepts v π (targetCCZGroupRawRecord v g raw) (b i)
            (nativeUseGroupMeasuredPads split tracks π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g) := by
  intro path
  change path.passes 0 Cuts (originalUseSuffixPadEquiv split tracks π b p).2.1 ↔ _
  rw [originalUseSuffixPadEquiv_eq_wordPadAt,path.passes_table]
  apply forall_congr'
  intro k
  have castZero {a d : ℕ} (h : a = d) :
      path.select a (path.raw a) + (nativeUseOriginalWordPadAt split tracks π b p a).1 ∈ path.accept a ↔
      path.select d (path.raw d) + (nativeUseOriginalWordPadAt split tracks π b p d).1 ∈ path.accept d := by
    cases h
    rfl
  exact (castZero (Nat.zero_add k.val)).trans (originalLayerReadPath_at cap F π split tracks b p k)

/-- The layer clock reads exactly the verified physical prefix of the
addressed use at the original node cut one position after the encoder. -/
theorem cczDistillationVerifiedWidth_useLayer (v : ℕ) (k : Fin Cuts) :
    cczDistillationVerifiedWidth v ⟨1+k.val,by have := k.isLt; unfold Cuts cczDistillationNodeRounds at *; omega⟩ =
      nativeUseLayerGroupWidth v k := by
  let a := nativeUseLayerAddress k
  have h : (finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin Cuts) a = k := Equiv.apply_symm_apply _ _
  unfold cczDistillationVerifiedWidth
  have hRound := cczDistillationRoundAt_use a.1 a.2
  have hRound' : cczDistillationRoundAt ⟨1+k.val,by have := k.isLt; unfold Cuts cczDistillationNodeRounds at *; omega⟩ =
      .use a.1 a.2 := by
    have he : (⟨1+k.val,by have := k.isLt; unfold Cuts cczDistillationNodeRounds at *; omega⟩ :
        Fin cczDistillationNodeRounds) =
        ⟨1+((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin Cuts) a).val,
          by have hh := (finProdFinEquiv a : Fin Cuts).isLt; unfold Cuts cczDistillationNodeRounds at *; omega⟩ :=
      Fin.ext (congrArg (fun x : Fin Cuts => 1+x.val) h.symm)
    exact (congrArg cczDistillationRoundAt he).trans hRound
  rw [hRound']
  change nativeCCZUseFeedbackPackets a.2*(3*7^v) = (nativeUseLayerGroup k).width v
  rw [nativeUseLayerGroup_eq_local k]
  change nativeCCZUseFeedbackPackets a.2*(3*7^v) = (nativeUseLayerGroup a.2).width v
  generalize a.2 = j
  fin_cases j
  · change 2*(3*7^v) = 1*((3*7^v)+(3*7^v))
    omega
  · change 1*(3*7^v) = 3*7^v
    omega
  · change 2*(3*7^v) = 1*((3*7^v)+(3*7^v))
    omega
  · change 16*(3*7^v) = 8*((3*7^v)+(3*7^v))
    omega
  · change 2*(3*7^v) = 1*((3*7^v)+(3*7^v))
    omega
  · change 1*(3*7^v) = 3*7^v
    omega
  · change 16*(3*7^v) = 8*((3*7^v)+(3*7^v))
    omega
  · change 1*(3*7^v) = 3*7^v
    omega
  · change 16*(3*7^v) = 8*((3*7^v)+(3*7^v))
    omega
  · change 2*(3*7^v) = 1*((3*7^v)+(3*7^v))
    omega

end QSampVerif.CCZInjection
