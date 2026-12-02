import Theorems.Lem_QSampVerif_AuthenticatedLastRead
import Theorems.Lem_QSampVerif_CCZPhysicalDirectPauliHistory

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref
private abbrev DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

private noncomputable instance (v : ℕ) : Fintype (Pad (Positions v)) :=
  Fintype.ofEquiv _ (padComponents (Positions v))

/-- Expose the last ciphertext packet to the measured word and leave the exact
prefix and private reference coordinates in the surviving matrix basis. -/
noncomputable def lastPacketPreparation (v n : ℕ) (Ref : Type*) :
    Matrix (Report v × LiveBasis v n Ref) (LiveBasis v (n + 1) Ref) ℂ :=
  Matrix.of fun x y => if y = (Fin.snoc x.2.1 x.1,x.2.2) then 1 else 0

theorem lastPacketPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (x : Report v) (s : LiveBasis v n Ref) :
    (lastPacketPreparation v n Ref *ᵥ (fun y => ψ y.1 y.2)) (x,s) = ψ (Fin.snoc s.1 x) s.2 := by
  simp only [Matrix.mulVec, dotProduct, lastPacketPreparation, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Apply a pad on the measured last packet only. The prefix ciphertext and
private reference coordinates are never relabeled. -/
noncomputable def padLastPacket {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (x : RegisterBasis v (n + 1)) (r : Ref) : ℂ :=
  encrypt π p (fun z t => ψ (Fin.snoc (Fin.init x) z) t) (x (Fin.last n)) r

theorem physicalReadLast_pad_apply {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p e : Pad (Positions v))
    (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (raw : Report v) (x : RegisterBasis v n) (r : Ref) :
    physicalReadLast basis raw (padLastPacket (Equiv.refl _) e (padLastPacket π p ψ)) x r =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p
        (fun z (s : LiveBasis v n Ref) => ψ (Fin.snoc s.1 z) s.2))) raw (x,r) := by
  rw [physicalReadLast_eq_basisAmplitude]
  have h (z : Report v) (s : LiveBasis v n Ref) :
      padLastPacket (Equiv.refl _) e (padLastPacket π p ψ) (Fin.snoc s.1 z) s.2 =
        encrypt (Equiv.refl _) e (encrypt π p (fun z s => ψ (Fin.snoc s.1 z) s.2)) z s := by
    simp only [padLastPacket, Fin.init_snoc, Fin.snoc_last]
    rfl
  rw [show (fun z (s : LiveBasis v n Ref) =>
    padLastPacket (Equiv.refl _) e (padLastPacket π p ψ) (Fin.snoc s.1 z) s.2) = _ from funext fun z => funext (h z)]

/-- The compiled adversarial X/Z cut is the exact averaged Fourier expansion
of the native trailing-wire read used for the three Figure 10 outcomes. -/
theorem nativeLastRead_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (M : Matrix (DirectWord v × B) (DirectWord v × LiveBasis v n Ref) ℂ)
    (raw : Report v) (decoded : Bool) (ψ χ : RegisterBasis v (n + 1) → Ref → ℂ) :
    let a := physicalDirectUseRound v basis π (lastPacketPreparation v n Ref) M raw decoded
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      ∑ e : Pad (Positions v),
        let R := retainedPauliResidual a.attack (directWordPad v basis e) a.raw
        let F (φ : RegisterBasis v (n + 1) → Ref → ℂ) := R *ᵥ (fun s : LiveBasis v n Ref =>
          physicalReadLast basis raw (padLastPacket (Equiv.refl _) e (padLastPacket π p φ)) s.1 s.2)
        Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (DirectWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalDirectUseRound_twirl_attackedDyads v basis π (lastPacketPreparation v n Ref)
    M raw decoded (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  simp only [lastPacketPreparation_apply] at h
  have hVector (p e : Pad (Positions v)) (φ : RegisterBasis v (n + 1) → Ref → ℂ) :
      (fun s : LiveBasis v n Ref => physicalReadLast basis raw
        (padLastPacket (Equiv.refl _) e (padLastPacket π p φ)) s.1 s.2) =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p
        (fun z (s : LiveBasis v n Ref) => φ (Fin.snoc s.1 z) s.2))) raw := by
    funext s
    exact physicalReadLast_pad_apply basis π p e φ raw s.1 s.2
  simpa only [hVector] using h

end QSampVerif.CCZInjection
