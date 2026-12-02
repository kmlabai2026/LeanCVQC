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

/-- Average the actual original pad of the native trailing packet and keep the
preceding ciphertext, the raw report, and the whole private reference. -/
noncomputable def nativeLastReadRawDensity {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v (n+1))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool) (ψ : QAlgorithms.Qubits (n+1) → Ref → ℂ)
    (a a' : RegisterBasis v n) (r s : Ref) : ℂ :=
  (Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ P : Report v × Report v,
    let p := padComponents (Positions v) P
    let F := physicalReadLast basis raw (padLastPacket (Equiv.refl _) e
      (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ))
    if basis.decode v π p raw = some decoded then F a r * star (F a' s) else 0

/-- A fixed low-weight history at the actual native trailing X/Z read removes
to the exact decoded logical projection, with the preceding authentication
map intact. A history caught by traps contributes zero. -/
theorem nativeLastReadRawDensity_lowWeight {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v (n+1))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool) (ψ : QAlgorithms.Qubits (n+1) → Ref → ℂ)
    (a a' : RegisterBasis v n) (r s : Ref) (he : (basis.flipSupport e).card < 3 ^ v) :
    nativeLastReadRawDensity basis π key e raw decoded ψ a a' r s =
      if basis.undetectedFlip v π e then
        let τ := encodeRegister v n π (fun j => key j.castSucc) (logicalReadLast basis decoded ψ)
        (Fintype.card (Report v) : ℂ)⁻¹ * (τ a r * star (τ a' s))
      else 0 := by
  let k' (j : Fin n) := key j.castSucc
  let φ (b : Bool) (t : LiveBasis v n Ref) :=
    encodeRegister v n π k' (fun x r => ψ (Fin.snoc x b) r) t.1 t.2
  have hInput (p : Pad (Positions v)) (x : Report v) (t : LiveBasis v n Ref) :
      encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ (Fin.snoc t.1 x) t.2 =
        encrypt π p (encodeWithTraps v φ) x t := by
    have hPrefix : (fun j : Fin n => Function.update key (Fin.last n) p j.castSucc) = k' := by
      funext j
      exact Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j)) p key
    rw [encodeRegister_last_as_packet, hPrefix, Function.update_self]
  have hRead (p : Pad (Positions v)) (z : RegisterBasis v n) (t : Ref) :
      physicalReadLast basis raw (padLastPacket (Equiv.refl _) e
        (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ)) z t =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v φ))) raw (z,t) := by
    rw [physicalReadLast_eq_basisAmplitude]
    have h (x : Report v) (u : LiveBasis v n Ref) :
      padLastPacket (Equiv.refl _) e (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ)
        (Fin.snoc u.1 x) u.2 = encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v φ)) x u := by
      simp only [padLastPacket, Fin.init_snoc, Fin.snoc_last, encrypt, hInput]
    rw [show (fun x (u : LiveBasis v n Ref) => padLastPacket (Equiv.refl _) e
      (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ) (Fin.snoc u.1 x) u.2) = _ from
        funext fun x => funext (h x)]
  have hOutput (z : RegisterBasis v n) (t : Ref) :
      basis.logicalRead φ decoded (z,t) =
        encodeRegister v n π k' (logicalReadLast basis decoded ψ) z t := by
    cases basis with
    | z => rfl
    | x =>
      unfold MeasurementBasis.logicalRead φ encodeRegister logicalReadLast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have h := basis.rawDensity_lowWeight_uniform v π e φ raw decoded (a,r) (a',s) he
  simpa only [nativeLastReadRawDensity, hRead, MeasurementBasis.decodedDensity, hOutput, k'] using h

end QSampVerif.CCZInjection
