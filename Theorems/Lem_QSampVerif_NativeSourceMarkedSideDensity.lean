import Theorems.Lem_QSampVerif_NativeSourceMarkedPairChronology
import Theorems.Lem_QSampVerif_NativeSourceMarkedSidePacket

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Observe one positive marked side on the original native public
register, before the reserved second reply. -/
noncomputable def nativeSourceMarkedSideFirstDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) : NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℝ fun history =>
    ∑ packet ∈ nativeSourceQuestionSupport S κ L first (choose history).reference,
      (Finsupp.lsingle (history++[packet])).comp
        (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet)

private theorem nativeSourceMarkedSideFirstDensity_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceMarkedSideFirstDensity k S κ L first next choose f right (Finsupp.single history ρ) =
      ∑ packet ∈ nativeSourceQuestionSupport S κ L first (choose history).reference,
        Finsupp.single (history++[packet])
          (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet ρ) := by
  rw [nativeSourceMarkedSideFirstDensity,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply]

private theorem sourceSelectedHistoryMap {A B Y : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    (Q : Finset Y) (f : A →ₗ[ℝ] B) (a : Y → A) (b : Y → B) (h : ∀ y, f (a y) = b y) :
    f (∑ y ∈ Q, a y) = ∑ y ∈ Q, b y := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => h y

/-- Group a positive marked side by its actual first packet and reserved
second reply, retaining all its internal native raw refinements. -/
theorem nativeSourceMarkedSideFixedRawCall_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose history
    let M (second : Qubits next.outW.length) := (nativeMarkedSecondLinear next anchor [] second).toMatrix'
    nativeRetainedSecondTransform k next anchor
      (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
        (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference, ∑ second : Qubits next.outW.length,
        Finsupp.single (history ++ [(r.1,tup [r.2.1,List.ofFn second],r.2.2)])
          (krausApply (fun s => M second * nativeSourceMarkedSidePacketKraus S κ L first next c f right r s * before) ρ) := by
  intro c M
  rw [nativeSourceMarkedSideFirstDensity,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply,map_sum]
  apply Finset.sum_congr rfl
  intro packet _
  rw [nativeRetainedSecondTransform_single]
  apply Finset.sum_congr rfl
  intro second _
  apply congrArg (Finsupp.single _)
  rw [nativeSourceMarkedSidePacketDensity_kraus]
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, M, c]

attribute [local irreducible] nativeSourceQuestionSupport nativeSourceMarkedPairPacketPaths nativeOriginalSourceStep

private theorem nativeSourceMarkedSideFirst_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourceMarkedSideFirst k S κ L first next choose f right x) =
      nativeSourceMarkedSideFirstDensity k S κ L first next choose f right (nativeSourceKetDensity n k x) := by
  let observed := nativeSourceKetDensity n (k+1)
  let M := nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
  let before := nativeSourceKetDensity n k
  let kept := nativeSourceMarkedSideFirst k S κ L first next choose f right
  have hComp : observed.comp kept = M.comp before := by
    apply Finsupp.lhom_ext
    rintro ⟨history,ψ⟩ weight
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    apply congrArg (weight • ·)
    let Q := nativeSourceQuestionSupport S κ L first (choose history).reference
    let a (packet : NativeSourcePublicRecord) := nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next (choose history) f history packet ψ ψ)
    let b (packet : NativeSourcePublicRecord) := Finsupp.single (history++[packet])
      (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet (Matrix.vecMulVec ψ (star ψ)))
    have hk : kept (Finsupp.single (history,ψ) 1) = ∑ packet ∈ Q, a packet :=
      nativeSourceMarkedSideFirst_single k S κ L first next choose f right history ψ
    have hSeq : observed (∑ packet ∈ Q, a packet) = ∑ packet ∈ Q, b packet :=
      sourceSelectedHistoryMap Q observed a b
        (nativeSourceMarkedSidePacketDensity_eq k S κ L first next (choose history) f right history · ψ)
    have hb : before (Finsupp.single (history,ψ) 1) = Finsupp.single history (Matrix.vecMulVec ψ (star ψ)) :=
      nativeSourceKetDensity_single (n := n) (k := k) history ψ
    have hm : M (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) = ∑ packet ∈ Q, b packet :=
      nativeSourceMarkedSideFirstDensity_single k S κ L first next choose f right history _
    simp only [LinearMap.comp_apply,hk,hb,hm,hSeq]
  exact LinearMap.congr_fun hComp x

theorem nativeSourceMarkedSideRetained_marked_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) (x : NativeSourceKetHistory P.n k) :
    nativeSourceKetDensity P.n (k+1) (nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) x) =
      nativeRetainedSecondTransform k (nativeOriginalSourceStep P k i true) (anchor k)
        (nativeSourceMarkedSideFirstDensity k S κ L (nativeOriginalSourceStep P k i false)
          (nativeOriginalSourceStep P k i true) (choose k) f right (nativeSourceKetDensity P.n k x)) := by
  rw [nativeSourceMarkedSideRetained_eq_marked]
  simp only [LinearMap.comp_apply, nativeSourceMarkedSideSecond_density (n := P.n),
    nativeSourceMarkedSideFirst_density (n := P.n)]

/-- The retained density transfer is either the same original source
instrument or one definite marked side. -/
noncomputable def nativeSourceMarkedSideRetainedDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k : ℕ) : Bool ⊕ SourceDefectFamily → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1)
  | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => { choose j h with ideal := b }) k
  | .inr f => nativeSourceMarkedSideFirstDensity k S κ L (first k) (next k) (choose k) f right

/-- The complete physical positive source side across the native
chronology, on exactly the original windows and reserved reply clocks. -/
theorem nativeSourceMarkedSideWindows_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    nativeSourceKetDensity P.n windows.before.length
      (nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right) =
      nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
        (fun i => nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i)) := by
  intro first second
  let N := windows.before.length
  let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
  let Q k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let U' k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
    (if h : k < N then mode ⟨k,h⟩ else .inl false)
  let step (i : Fin N) := (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let start : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  have hPhysical : nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right =
      nativeAttemptWindow (U N) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) start N step) := by
    have hTag := nativeSourceMarkedSideWindows_tagged P S κ L windows anchor decode request choose ψ mode right
    change windows.tagged.foldl (dependentSourceTaggedStep U R) ⟨0,start⟩ = _ at hTag
    rw [dependentSourceKeepWindows_eq_tagged] at hTag
    symm
    exact eq_of_heq (Sigma.mk.inj_iff.mp hTag).2
  have hWindow (k : ℕ) (L₀ : List ℕ) (x : NativeSourceKetHistory P.n k) :
      nativeSourceKetDensity P.n k (nativeAttemptWindow (U k) L₀ x) =
        nativeAttemptWindow (Q k) L₀ (nativeSourceKetDensity P.n k x) := by
    have hU : U k = U' k := funext (nativeSourceMarkedSideOrdinary_eq_ket P S κ L decode request right k)
    rw [hU]
    exact nativeSourceKetDensity_window k S κ L _ _ decode request L₀ x
  have hStart : nativeSourceKetDensity P.n 0 start = Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
    simp only [start,nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]
  let stepDensity (i : Fin N) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp
    (nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i))).comp
      (nativeAttemptWindow (Q i.val) (windows.before.get i).1)
  have hStep (i : Fin N) (x : NativeSourceKetHistory P.n i.val) :
      nativeSourceKetDensity P.n (i.val+1) (step i x) = stepDensity i (nativeSourceKetDensity P.n i.val x) := by
    let prior := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
    have hp := hWindow i.val (windows.before.get i).1 x
    change nativeSourceKetDensity P.n (i.val+1) (R i.val (windows.before.get i).2 prior) =
      nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)
        (nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i)
          (nativeAttemptWindow (Q i.val) (windows.before.get i).1 (nativeSourceKetDensity P.n i.val x)))
    rw [← hp]
    have hf : first i.val = nativeOriginalSourceStep P i.val (windows.before.get i).2 false := by
      unfold first nativeOriginalRetainedStep
      rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
      rfl
    have hs : second i.val = nativeOriginalSourceStep P i.val (windows.before.get i).2 true := by
      unfold second nativeOriginalRetainedStep
      rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
      rfl
    simp only [R,dif_pos i.isLt]
    cases hMode : mode i with
    | inl b =>
      rw [nativeSourceMarkedSideRetained_unmarked_eq_ket]
      simp only [LinearMap.comp_apply,← hf,← hs,nativeSourceMarkedSideRetainedDensity]
      rw [nativeSourceMarkedSideSecond_density]
      rw [nativeSourceKetDensity_preparation i.val S κ L first second (fun j h => {choose j h with ideal := b})]
    | inr f =>
      rw [nativeSourceMarkedSideRetained_marked_density]
      simp only [← hf,← hs,nativeSourceMarkedSideRetainedDensity,prior]
  have hChron := dependentChronologicalApply_map (nativeSourceKetDensity P.n) start N step stepDensity hStep
  have hPublic := nativeSourceOriginalWindows_apply P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
    (fun i => nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i))
  change _ = nativeAttemptWindow (Q N) windows.after
    (dependentChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N stepDensity) at hPublic
  rw [hPhysical,hWindow,hChron,hStart]
  exact hPublic.symm

end QSampVerif.HNTest.NativeLabel
