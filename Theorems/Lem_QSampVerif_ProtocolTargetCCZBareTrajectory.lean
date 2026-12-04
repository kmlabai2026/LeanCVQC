import Theorems.Lem_QSampVerif_CCZNativeBareBranchSpectators
import Theorems.Lem_QSampVerif_NativePacketMeasuredPauli

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- Follow the actual original ten grouped reads after supplying each
active fresh resource at its own cut. All unchanged packets are kept
on the same native reference as the bare matrices. -/
noncomputable def targetCCZBareTrajectory {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (word : ∀ s : Fin 10, Word v s) (ψ : NativeUseBareRegister v 0 R → ℂ) :
    (s : Fin 11) → NativeUseBareRegister v s R → ℂ :=
  Fin.induction (motive := fun s => NativeUseBareRegister v s R → ℂ) ψ (fun s prior =>
    (nativeUseBareFrame v split tracks b s)ᴴ *ᵥ
      (measuredWordSlice (word s) *ᵥ (nativeUseBarePrepare v split tracks π b s *ᵥ prior)))

theorem targetCCZBareTrajectory_succ {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (word : ∀ s : Fin 10, Word v s)
    (ψ : NativeUseBareRegister v 0 R → ℂ) (s : Fin 10) :
    targetCCZBareTrajectory v split tracks π b word ψ s.succ =
      (nativeUseBareFrame v split tracks b s)ᴴ *ᵥ (measuredWordSlice (word s) *ᵥ
        (nativeUseBarePrepare v split tracks π b s *ᵥ
          targetCCZBareTrajectory v split tracks π b word ψ s.castSucc)) := by
  unfold targetCCZBareTrajectory
  rw [Fin.induction_succ]

theorem targetCCZBareTrajectory_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (word : ∀ s : Fin 10, Word v s)
    (project : R → S) (f : R → ℂ) (ψ : NativeUseBareRegister v 0 S → ℂ) (s : Fin 11) :
    targetCCZBareTrajectory v split tracks π b word
      (fun x => f x.2.2 * ψ (nativeUseBareMapRef v 0 project x)) s =
      fun x => f x.2.2 * targetCCZBareTrajectory v split tracks π b word ψ s
        (nativeUseBareMapRef v s project x) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [targetCCZBareTrajectory_succ,targetCCZBareTrajectory_succ,ih]
    funext x
    exact nativeUseBareDecoded_mulRef v split tracks π b s project f
      (targetCCZBareTrajectory v split tracks π b word ψ s.castSucc) (word s) x

end QSampVerif
