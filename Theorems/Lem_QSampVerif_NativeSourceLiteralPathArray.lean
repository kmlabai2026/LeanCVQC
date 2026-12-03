import Theorems.Lem_QSampVerif_NativeSourceLiteralAttemptReplay
import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths

set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private theorem dependentConstant_apply_eq_fold {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (initial : V) (K : Fin n → V →ₗ[ℝ] V) :
    dependentChronologicalApply (fun _ => V) initial n K =
      (List.finRange n).foldl (fun state i => K i state) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dependentChronologicalApply_succ,List.finRange_succ_last,List.foldl_append,List.foldl_map,ih]
    rfl

private noncomputable def nativeLiteralChoiceMap (P : Prover) {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (tag : ℕ × Bool) (setup : RSPAttemptSetupCoins bits)
    (z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P tag.1) :
    NativeSourceKetHistory P.n 0 →ₗ[ℝ] NativeSourceKetHistory P.n 0 :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single
    (nativeSourceLiteralAttempt P tag.1 tag.2 (request tag.1 p.1) decode (rspAttemptCoinsFromSections setup z.1) z.2 p) 1

private theorem nativeSourceCoreTaggedStep_eq_sum (P : Prover) (S : QFHEScheme) (κ L bits i : ℕ) (kept : Bool)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : RSPAttemptSetupCoins bits) :
    nativeSourceCoreTaggedStep P S κ L decode request (i,kept) =
      ∑ z : RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i,
        nativeLiteralChoiceMap P decode request (i,kept) setup z := by
  apply Finsupp.lhom_ext
  intro p r
  rw [show Finsupp.single p r = r • (Finsupp.single p (1 : ℝ)) by simp]
  rw [map_smul,map_smul]
  congr 1
  rw [nativeSourceCoreTaggedStep_literal P S κ L bits i kept decode request setup]
  simp only [LinearMap.sum_apply,nativeLiteralChoiceMap,Finsupp.linearCombination_single,one_smul]

private theorem foldChoice_single {I H : Type*} (indices : List I) (call : I → H → H) (start : H) :
    indices.foldl (fun state i => Finsupp.linearCombination ℝ
      (fun p => Finsupp.single (call i p) (1 : ℝ)) state) (Finsupp.single start (1 : ℝ)) =
      Finsupp.single (indices.foldl (fun state i => call i state) start) 1 := by
  induction indices generalizing start with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons,Finsupp.linearCombination_single,one_smul,ih]

/-- The whole real live-core chronology is the finite sum over the
literal independent cipher tapes and original two-reply outcome arrays.
The setup array is shared with the fixed keep windows. -/
theorem nativeSourceCoreWindowPaths_literalArray {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (setup : Fin N → RSPAttemptSetupCoins bits)
    (decode : RSPFirstDecoder) (ψ : QState P.n) :
    let choose := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows choose modes.length N
    let req := rspIndexedRequest C₀ d modes coins
    let axes k := sourceRequestAxes (req (windows.before[k]?.getD ([],0)).2)
    let retained i := decide (i ∈ rspKeptIndices choose modes.length N)
    nativeSourceCoreWindowPaths P S κ L windows decode (fun i _ => req i) (fun k _ => axes k) ψ =
      ∑ cipher : (Fin N → RSPAttemptCipherCoins S κ L), ∑ outputs : (∀ i : Fin N, NativeSourceAttemptRaw P i.val),
        Finsupp.single ((List.finRange N).foldl (fun st i => nativeSourceLiteralAttempt P i.val (retained i.val)
          (req i.val) decode (rspAttemptCoinsFromSections (setup i) (cipher i)) (outputs i) st) ([],ψ)) 1 := by
  intro choose windows req axes retained
  let V := NativeSourceKetHistory P.n 0
  let initial : V := Finsupp.single ([],ψ) 1
  let request := fun i (_ : List NativeSourcePublicRecord) => req i
  let X (i : Fin N) := RSPAttemptCipherCoins S κ L × NativeSourceAttemptRaw P i.val
  let call (i : Fin N) (z : X i) := nativeLiteralChoiceMap P decode request (i.val,retained i.val) (setup i) z
  let K (i : Fin N) := nativeSourceCoreTaggedStep P S κ L decode request (i.val,retained i.val)
  rw [nativeSourceCoreWindowPaths_eq_originalOrder P C₀ d N modes coins decode ψ]
  have hIndices : (List.finRange N).map Fin.val = List.range N := by
    apply List.ext_getElem
    · simp
    · intros; simp
  change (List.range N).foldl (fun st i => nativeSourceCoreTaggedStep P S κ L decode request (i,retained i) st)
    initial = _
  rw [← hIndices,List.foldl_map]
  change (List.finRange N).foldl (fun st i => K i st) initial = _
  rw [← dependentConstant_apply_eq_fold N initial K]
  have hK (i : Fin N) : K i = ∑ z : X i, (1 : ℝ) • call i z := by
    simp only [one_smul,K,call,X]
    exact nativeSourceCoreTaggedStep_eq_sum P S κ L bits i.val (retained i.val) decode request (setup i)
  rw [funext hK]
  rw [dependentChronologicalApply_independentChoices (V := fun _ => V) N initial X (fun _ _ => 1) call]
  simp only [Finset.prod_const_one,one_smul]
  let E : (∀ i, X i) ≃ ((Fin N → RSPAttemptCipherCoins S κ L) × (∀ i : Fin N, NativeSourceAttemptRaw P i.val)) := {
    toFun v := (fun i => (v i).1,fun i => (v i).2)
    invFun v i := (v.1 i,v.2 i)
    left_inv v := by funext i; exact Prod.eta _
    right_inv v := by rcases v with ⟨_,_⟩; rfl }
  let f (z : (Fin N → RSPAttemptCipherCoins S κ L) × (∀ i : Fin N, NativeSourceAttemptRaw P i.val)) :=
    dependentChronologicalApply (fun _ => V) initial N (fun i => call i (E.symm z i))
  change (∑ z, f (E z)) = _
  rw [E.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro cip _
  apply Finset.sum_congr rfl
  intro raw _
  rw [show f (cip,raw) = dependentChronologicalApply (fun _ => V) initial N (fun i => call i (cip i,raw i)) from rfl,
    dependentConstant_apply_eq_fold]
  exact foldChoice_single (List.finRange N) (fun i p => nativeSourceLiteralAttempt P i.val (retained i.val)
    (req i.val) decode (rspAttemptCoinsFromSections (setup i) (cip i)) (raw i) p) ([],ψ)

end QSampVerif.HNTest.NativeLabel
