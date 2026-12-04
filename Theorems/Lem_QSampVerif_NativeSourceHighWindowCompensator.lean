import Theorems.Lem_QSampVerif_NativeSourceCanonicalSlotPolicy
import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 10900
set_option maxHeartbeats 2900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

theorem nativeSourceCanonicalMode_high_cast {J K d : ℕ} (e : J = K)
    (t : StoppedMarkedTerm J d) (i : Fin J) :
    let u := cast (congrArg (fun q => StoppedMarkedTerm q d) e) t
    nativeSourceCanonicalMode d u.1.val u.2 (Fin.cast e i) = nativeStoppedMarkedMode t.1.val t.2 i := by
  subst K
  have h := (Finset.mem_powersetCard.mp t.1.property).2
  simp only [Fin.cast_eq_self,nativeSourceCanonicalMode,cast_eq,if_pos h]

/-- The signed high window term in the switched multilinear expansion
is the density of its genuine paired original execution. -/
theorem nativeSourceHighWindowCompensator_eq (P : Prover) (S : QFHEScheme) (κ L d : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (ψ : QState P.n) (A : Finset (Fin windows.before.length)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let finish := nativeSourceHistoryObservable P.n N effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ))
      windows anchor decode request)
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let outside (i : Fin N) := if decide (¬(A.card < d ∨ ∃ j ∈ A, i < j)) then R i else I i
    F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (family ⟨i,h⟩) else outside i) =
      finish (nativeSourcePairedDensity P.n N
        (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ (nativeStoppedMarkedMode A family))) := by
  intro N first next finish F R I outside
  have he := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode request choose ψ ψ (nativeStoppedMarkedMode A family)
  refine (congrArg F ?_).trans (congrArg finish he.symm)
  funext i
  by_cases hi : i ∈ A
  · simp only [nativeStoppedMarkedMode,dif_pos hi,first,next]
  · by_cases hLater : ∃ j ∈ A, i < j
    · simp only [outside,nativeStoppedMarkedMode,dif_neg hi,hLater,or_true,not_true_eq_false,decide_false,Bool.false_eq_true,
        if_false,decide_true,I,first,next]
    · have hNot : ¬A.card < d := by rw [hA]; exact Nat.lt_irrefl d
      simp only [outside,nativeStoppedMarkedMode,dif_neg hi,hNot,hLater,or_false,not_false_eq_true,decide_true,
        if_true,decide_false,R,first,next]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
