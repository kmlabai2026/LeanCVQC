import Theorems.Lem_QSampVerif_NativeSourceLowFamilyState
import Theorems.Lem_QSampVerif_NativeSourceOriginalPristineAssignment
import Theorems.Lem_QSampVerif_NativeSourcePairedShortage

set_option autoImplicit false
set_option maxRecDepth 10800
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

/-- Index a canonical low marked set by the vertices at the retained
physical attempt positions. This is the original graph mark set and
uses exactly the canonical family on each retained slot. -/
theorem nativeSourceLowCanonicalGraphFamily {r N K d : ℕ} [NeZero r]
    (pick : ℕ → Bool) (hK : K = r*r) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (T : Finset (Fin K)) (hT : T.card < d) (f : ↥T → SourceDefectFamily) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let hCount := hLen.trans hK.symm
    let vertex := (rspTagVertexOrder r).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast hCount i ∈ T then some (f ⟨Fin.cast hCount i,h⟩) else none
    marks.card = T.card ∧
    (∀ i, (family i).isSome = true ↔ order.symm i ∈ marks) ∧
    (∀ i, (family i).elim (.inl true) Sum.inr = nativeSourceCanonicalMode d T f (Fin.cast hCount i)) := by
  intro windows order hCount vertex marks family
  refine ⟨Finset.card_map _,?_,?_⟩
  · intro i
    have hRank : vertex (order.symm i) = Fin.cast hCount i := by
      have h := order.apply_symm_apply i
      apply Fin.ext
      change (order (order.symm i)).val = i.val
      exact congrArg (fun j : Fin windows.before.length => j.val) h
    rw [show order.symm i ∈ marks ↔ vertex (order.symm i) ∈ T from Finset.mem_map_equiv (f := vertex.symm)]
    rw [hRank]
    unfold family
    split <;> simp_all
  · intro i
    unfold family nativeSourceCanonicalMode
    rw [if_neg hT.ne]
    split <;> rfl

private theorem sum_lowSourceMarks {K d : ℕ} (hd : d ≤ K+1)
    (v : Finset (Fin K) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun T => T.card < d), v T) =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, v T := by
  rw [Finset.sum_filter,Finset.sum_powerset]
  have hSum (j : ℕ) :
      (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, if T.card < d then v T else 0) =
        if j < d then ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, v T else 0 := by
    have hCard (T : Finset (Fin K)) (h : T ∈ (Finset.univ : Finset (Fin K)).powersetCard j) :
        T.card = j := (Finset.mem_powersetCard.mp h).2
    calc
      _ = ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, if j < d then v T else 0 :=
        Finset.sum_congr rfl fun T h => by rw [hCard T h]
      _ = _ := by split <;> simp_all
  simp only [Finset.card_univ,Fintype.card_fin,hSum]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- Below the cutoff, the switched multilinear state is the sum of
the actual paired densities with precisely the selected canonical
families and ideal unmarked slots. -/
theorem nativeSourceLowFamilyState_eq_paired (P : Prover) (S : QFHEScheme) (κ L d K : ℕ)
    (windows : RSPKeepWindows) (hLen : windows.before.length = K) (hd : d ≤ K+1)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) (ψ : QState P.n) :
    let N := windows.before.length
    let finish := nativeSourceHistoryObservable P.n N effect
    finish (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request choose d) =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        (∏ i : ↥T, sourceDefectCoefficient (f i)) *
          finish (nativeSourcePairedDensity P.n N (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ
            (fun i => nativeSourceCanonicalMode d T f (Fin.cast hLen i)))) := by
  subst K
  intro N finish
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let compose := nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
  let F := finish.compMultilinearMap compose
  let ideal (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
  let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
  let v (T : Finset (Fin N)) := ∑ f : ↥T → SourceDefectFamily,
    (∏ i : ↥T, sourceDefectCoefficient (f i)) * F (fun i => if h : i ∈ T then family i (f ⟨i,h⟩) else ideal i)
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun T => T.card < d), v T := by
      simp only [nativeSourceLowFamilyState,map_sum,map_smul,smul_eq_mul,v]
      rfl
    _ = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, v T :=
      sum_lowSourceMarks hd v
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro f _
      let mode (i : Fin N) := nativeSourceCanonicalMode d T f i
      have hLess : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
      have h := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode request choose ψ ψ mode
      refine congrArg (fun z : ℝ => (∏ i : ↥T, sourceDefectCoefficient (f i)) * z) ?_
      have he : (fun i : Fin N => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) =
        fun i => match mode i with
          | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
          | .inr f => family i f := by
        funext i
        unfold mode nativeSourceCanonicalMode
        rw [if_neg hLess.ne]
        split <;> rfl
      exact (congrArg F he).trans (congrArg finish h.symm)

/-- When the original clock retains too few preparations, the whole
switched low-source state has zero payoff in the literal verifier. -/
theorem nativeSourceLowFamilyState_shortage {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d rounds : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let K := modes.length
    let pick := rspIndexedChoice C₀ K d coins
    let windows := rspSourceKeepWindows pick K rounds
    let N := windows.before.length
    let request := rspIndexedRequest C₀ d modes coins
    N ≠ K →
    (∀ h, rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) = false → effect h = 0) →
    nativeSourceHistoryObservable P.n N effect
      (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode
        (fun i _ => request i) choose d) = 0 := by
  intro K pick windows N request hShort hReject
  let finish := nativeSourceHistoryObservable P.n N effect
  let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ))
    windows anchor decode (fun i _ => request i))
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let ideal (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
  let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
  change finish (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode
    (fun i _ => request i) choose d) = 0
  rw [nativeSourceLowFamilyState_observable]
  apply Finset.sum_eq_zero
  intro T hT
  apply Finset.sum_eq_zero
  intro f _
  let mode (i : Fin N) := if hi : i ∈ T then Sum.inr (f ⟨i,hi⟩) else Sum.inl true
  have hZero := nativeSourcePairedWindowObservable_shortage P C₀ d rounds modes coins decode anchor choose ψ ψ effect
    mode hShort hReject
  have hPair := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode (fun i _ => request i) choose ψ ψ mode
  have hMap : (fun i : Fin N => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) =
    fun i => match mode i with
      | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
      | .inr f => family i f := by
    funext i
    unfold mode
    split <;> rfl
  have hDone : F (fun i => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) = 0 :=
    (congrArg F hMap).trans ((congrArg finish hPair.symm).trans hZero)
  have hLess := (Finset.mem_filter.mp hT).2
  simp only [hLess,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  rw [hDone,smul_zero]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
