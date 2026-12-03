import Theorems.Lem_QSampVerif_HNNativeSourceChronology

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The native continuation may use the actual sent packet, the original
raw reply, and the retained answer. Key-generation and encryption coins
and the extra twirl operation are internal branch indices. -/
abbrev NativeSourcePublicRecord := Str × Str × Qubits 9

/-- Recover the public packet and raw answer for a common source record. -/
def nativeSourceOriginalPacket {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (question : Question 9) (r : SourceRecord S κ L first) : Str × Str :=
  let width := Question.frameWidth 9
  let (sk,ek) := S.gen κ L (List.ofFn r.1)
  let ct := S.enc κ sk (question.fixedCode width) (List.ofFn r.2.1)
  (tup [ek,ct],List.ofFn r.2.2)

/-- Record projection for both physical alternatives, using the actual
question encrypted in each alternative. It erases the internal
real/ideal tag and private coins, without erasing the sent packet. -/
def nativeSourcePublicRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (choose : NativeSourceChoice) (p : Qubits 9 × NativePreparationRecord S κ L first) : NativeSourcePublicRecord :=
  let packet := match p.2 with
    | .inl r => nativeSourceOriginalPacket S κ L first (preparationQuestion 9 choose.axes) r
    | .inr (_,r) => nativeSourceOriginalPacket S κ L first choose.reference r
  (packet.1,packet.2,p.1)

/-- The complete public support is finite even though emitted packets
are represented as strings of unrestricted type. -/
noncomputable def nativeSourcePublicSupport {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (choose : NativeSourceChoice) : Finset NativeSourcePublicRecord :=
  Finset.univ.image (nativeSourcePublicRecord S κ L first choose)

/-- Subnormalized live density for exactly one public record of the
native call. Arbitrary incoming states remain in their original basis. -/
noncomputable def nativeSourcePublicBranch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (r : NativeSourcePublicRecord) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ where
  toFun ρ := ∑ p ∈ Finset.univ.filter (fun p => nativeSourcePublicRecord S κ L first choose p = r),
    let K := (nativeCompleteSourceCall S κ L first next choose).op p
    K*ρ*Kᴴ
  map_add' ρ τ := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c ρ := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

/-- Grouping the private branches by their original public records leaves
every record-dependent linear continuation unchanged. -/
theorem nativeSourcePublicBranch_fold {n : ℕ} {T : Type*} [AddCommGroup T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (choose : NativeSourceChoice)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (finish : NativeSourcePublicRecord → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ] T) :
    (∑ r ∈ nativeSourcePublicSupport S κ L first choose,
      finish r (nativeSourcePublicBranch S κ L first next choose r ρ)) =
      ∑ p : Qubits 9 × NativePreparationRecord S κ L first,
        let K := (nativeCompleteSourceCall S κ L first next choose).op p
        finish (nativeSourcePublicRecord S κ L first choose p) (K * ρ * Kᴴ) := by
  let project := nativeSourcePublicRecord S κ L first choose
  let K := (nativeCompleteSourceCall S κ L first next choose).op
  change (∑ r ∈ Finset.univ.image project, finish r (∑ p ∈ Finset.univ.filter (fun p => project p = r),
    K p * ρ * (K p)ᴴ)) = _
  simp only [map_sum]
  calc
    _ = ∑ r ∈ Finset.univ.image project, ∑ p ∈ Finset.univ.filter (fun p => project p = r),
        finish (project p) (K p * ρ * (K p)ᴴ) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image.mpr ⟨p,hp,rfl⟩) _

end QSampVerif.HNTest.NativeLabel
