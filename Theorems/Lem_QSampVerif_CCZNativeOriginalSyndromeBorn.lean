import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromePadTape
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeReadMasks

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape

private abbrev Width (v : ℕ) := 36*(3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Wires (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

private theorem syndromeWord_dot {v : ℕ} (a b : Word v) :
    a ⬝ᵥ b =
      (∑ j : Fin 3, ∑ c : Fin 9, (nativeOriginalSyndromeWord v a).1 j c ⬝ᵥ (nativeOriginalSyndromeWord v b).1 j c) +
      ∑ j : Fin 3, ∑ c : Fin 3, (nativeOriginalSyndromeWord v a).2 j c ⬝ᵥ (nativeOriginalSyndromeWord v b).2 j c := by
  let f (i : Fin (Width v)) := a i*b i
  let E : Fin 36 × Fin (3*7^v) ≃ Fin (Width v) := finProdFinEquiv
  let flat : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  let s (i : Fin 36) := ∑ u : Positions v, f (E (i,flat u))
  calc
    a ⬝ᵥ b = ∑ i : Fin 36, s i := by
      change ∑ i, f i = _
      rw [← E.sum_comp f,Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun i _ => (flat.sum_comp (fun u => f (E (i,u)))).symm)
    _ = (∑ p : Fin 3 × Fin 3, s (syndromeReadIndex (.inl p))) +
        ∑ p : Fin 3 × Fin 9, s (syndromeReadIndex (.inr p)) := by
      rw [← syndromeReadIndex.sum_comp s,Fintype.sum_sum_type]
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp only [dotProduct,nativeOriginalSyndromeWord_z,nativeOriginalSyndromeWord_x]
      exact add_comm _ _

/-- The Pauli order phase of the original X-syndrome packet reads. -/
def syndromeXPadPhase {v : ℕ} (k : Keys v) : ZMod 2 :=
  ∑ j : Fin 3, ∑ c : Fin 3, (k.2 j c).x ⬝ᵥ (k.2 j c).z

private theorem syndromeReadMeasured_sign {v : ℕ} (k : Keys v) (w : Word v) :
    let mask := nativeOriginalSyndromeMaskEquiv v k
    let raw := nativeOriginalSyndromeWord v w
    sign (syndromeXPadPhase k) * sign (mask.2 ⬝ᵥ (w+mask.1)) =
      (∏ j : Fin 3, ∏ c : Fin 9, sign ((k.1 j c).z ⬝ᵥ (raw.1 j c+(k.1 j c).x))) *
        ∏ j : Fin 3, ∏ c : Fin 3, sign (raw.2 j c ⬝ᵥ (k.2 j c).x) := by
  intro mask raw
  let Z := ∑ j : Fin 3, ∑ c : Fin 9, (k.1 j c).z ⬝ᵥ (raw.1 j c+(k.1 j c).x)
  let X := ∑ j : Fin 3, ∑ c : Fin 3, raw.2 j c ⬝ᵥ (k.2 j c).x
  let S := syndromeXPadPhase k
  have hMask1 : nativeOriginalSyndromeWord v mask.1 = (fun j c => (k.1 j c).x,fun j c => (k.2 j c).z) :=
    (nativeOriginalSyndromeWord v).apply_symm_apply _
  have hMask2 : nativeOriginalSyndromeWord v mask.2 = (fun j c => (k.1 j c).z,fun j c => (k.2 j c).x) :=
    (nativeOriginalSyndromeWord v).apply_symm_apply _
  have hx (j c : Fin 3) : (k.2 j c).x ⬝ᵥ (raw.2 j c+(k.2 j c).z) =
      raw.2 j c ⬝ᵥ (k.2 j c).x + (k.2 j c).x ⬝ᵥ (k.2 j c).z := by
    rw [dotProduct_add,dotProduct_comm (k.2 j c).x (raw.2 j c)]
  have he : mask.2 ⬝ᵥ (w+mask.1) = Z+(X+S) := by
    rw [syndromeWord_dot,nativeOriginalSyndromeWord_add,hMask1,hMask2]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,show nativeOriginalSyndromeWord v w = raw from rfl,hx,Finset.sum_add_distrib]
    rfl
  have hh : S+(Z+(X+S)) = Z+X := by
    rw [show S+(Z+(X+S)) = (Z+X)+(S+S) by abel,(by decide : ∀ t : ZMod 2, t+t = 0),add_zero]
  rw [he,← sign_add,hh,sign_add]
  simp only [Z,X,PauliBinary.sign_sum]

/-- Move the original measured Pauli to a shift of the syndrome word
and keep its exact scalar phase. -/
theorem nativeOriginalSyndromeFault_transport {v : ℕ} {Ref : Type*}
    (q : Keys v) (φ : RegisterBasis v 78 → Ref → ℂ) (w : Word v) (a : RegisterBasis v 42) (r : Ref) :
    let m := nativeOriginalSyndromeMaskEquiv v q
    physicalSyndromeRead (syndromeMeasuredFault q φ) (nativeOriginalSyndromeWord v w) a r =
      sign (syndromeXPadPhase q) * (sign (m.2 ⬝ᵥ (w+m.1)) *
        physicalSyndromeRead φ (nativeOriginalSyndromeWord v (w+m.1)) a r) := by
  intro m
  let k := interleaveSyndromeKeys (fun _ => ⟨0,0⟩) q
  let raw := nativeOriginalSyndromeWord v w
  have hd : syndromeDataKeys k = fun _ => ⟨0,0⟩ := by
    unfold k syndromeDataKeys interleaveSyndromeKeys
    rw [Equiv.apply_symm_apply]
  have hm : syndromeReportKeys k = q := by
    unfold k syndromeReportKeys interleaveSyndromeKeys
    rw [Equiv.apply_symm_apply]
  have hShift : nativeOriginalSyndromeWord v (w+m.1) = raw+(fun j c => (q.1 j c).x,fun j c => (q.2 j c).z) := by
    rw [nativeOriginalSyndromeWord_add,show nativeOriginalSyndromeWord v m.1 = _ from (nativeOriginalSyndromeWord v).apply_symm_apply _]
  change physicalSyndromeRead (applyRegisterPads (Equiv.refl _) k φ) raw a r = _
  rw [physicalSyndromeRead_applyRegisterPads,hd,hm,hShift]
  simp only [rawZIndex,rawXIndex,Equiv.coe_refl,Function.comp_id,zero_dotProduct,
    PauliBinary.sign_zero,Finset.prod_const_one,one_mul,add_zero]
  rw [← syndromeReadMeasured_sign q w,mul_assoc]
  rfl

/-- The actual post-Clifford syndrome read chart with its independent
measured masks removed and its 42 retained live keys kept. -/
noncomputable def nativeOriginalSyndromeRetainedInput {v ambient : ℕ} (place : Wires v ambient)
    (π : Equiv.Perm (Positions v)) (d : RegisterKeys v 42)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) :
    Word v × (RegisterBasis v 42 × AmbientPacketReference place) → ℂ :=
  fun x =>
    let raw := nativeOriginalSyndromeWord v x.1
    let a := x.2.1
    (∏ j : Fin 42, sign ((d j).z ⬝ᵥ (a j+(d j).x))) *
      physicalSyndromeRead (runSyndromeCipher φ) (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)
        (fun j => rawZIndex π (d j) (a j)) x.2.2

/-- The full original padded ambient input, through the literal
syndrome Clifford, gives exactly the independent measured mask on
the prepared syndrome chart with its retained keys. -/
theorem nativeOriginalSyndromePrepare_transport {v ambient : ℕ} (place : Wires v ambient)
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 78)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ) :
    let k := runSyndromeKeys p
    let t := syndromeReportKeys k
    let d := syndromeDataKeys k
    let m := nativeOriginalSyndromeMaskEquiv v t
    nativeOriginalSyndromePrepare place *ᵥ ambientPacketState place (applyRegisterPads π p φ) =
      sign (syndromeXPadPhase t) •
        (nativePacketInputPad m *ᵥ nativeOriginalSyndromeRetainedInput place π d φ) := by
  intro k t d m
  rw [nativePacketInputPad_mulVec]
  funext x
  rw [nativeOriginalSyndromePrepare_apply,runSyndromeCipher_applyRegisterPads,physicalSyndromeRead_applyRegisterPads]
  let raw := nativeOriginalSyndromeWord v x.1
  have hMask : nativeOriginalSyndromeWord v m.1 = (fun j c => (t.1 j c).x,fun j c => (t.2 j c).z) :=
    (nativeOriginalSyndromeWord v).apply_symm_apply _
  have hShift : nativeOriginalSyndromeWord v (x.1+m.1) = raw+(fun j c => (t.1 j c).x,fun j c => (t.2 j c).z) := by
    rw [nativeOriginalSyndromeWord_add,hMask]
  simp only [Pi.smul_apply,smul_eq_mul,nativePacketIncomingMaskedVector,nativeOriginalSyndromeRetainedInput,hShift]
  simp only [← mul_assoc]
  rw [syndromeReadMeasured_sign t x.1]
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,rawZIndex,rawXIndex]
  ac_rfl

/-- Each accepted native measured-Pauli row is the same physical
syndrome trajectory with that fault applied before the X Fourier read.
The complete native ciphertext operator can carry arbitrary residuals. -/
theorem nativeOriginalSyndromePauliBranch_density {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 78)
    (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) :
    let k := runSyndromeKeys p
    let t := syndromeReportKeys k
    let d := syndromeDataKeys k
    let m := nativeOriginalSyndromeMaskEquiv v
    let raw := nativeOriginalSyndromeWord v (y+(m t).1)
    let ψ := nativeOriginalSyndromeRetainedInput place π d φ
    let actual (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      physicalSyndromeRead (syndromeMeasuredFault q (runSyndromeCipher (applyRegisterPads π p φ))) raw u.1 u.2
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) = amplitudeDensity (K (m q) *ᵥ actual) := by
  intro k t d m raw ψ actual
  let ciph := runSyndromeCipher (applyRegisterPads π p φ)
  let w := y+(m t).1
  let w' := w+(m q).1
  let mid (u : RegisterBasis v 42 × AmbientPacketReference place) := physicalSyndromeRead ciph (nativeOriginalSyndromeWord v w') u.1 u.2
  have hFault : actual = sign (syndromeXPadPhase q) • (sign ((m q).2 ⬝ᵥ w') • mid) := by
    funext u
    exact nativeOriginalSyndromeFault_transport q ciph w u.1 u.2
  have hCancel : w'+(m t).1 = y+(m q).1 := by
    funext i
    exact (by decide : ∀ a b c : ZMod 2, a+b+c+b = a+c) (y i) ((m t).1 i) ((m q).1 i)
  have hPrepared : mid = sign (syndromeXPadPhase t) • (sign ((m t).2 ⬝ᵥ (y+(m q).1)) • fun u => ψ (y+(m q).1,u)) := by
    funext u
    have h := congrFun (nativeOriginalSyndromePrepare_transport place π p φ) (w',u)
    rw [nativeOriginalSyndromePrepare_apply,nativePacketInputPad_mulVec] at h
    change mid u = sign (syndromeXPadPhase t) * (sign ((m t).2 ⬝ᵥ (w'+(m t).1)) * ψ (w'+(m t).1,u)) at h
    rwa [hCancel] at h
  rw [nativePacketDecodedPauliBranch_apply,amplitudeDensity_sign,hFault,hPrepared]
  simp only [Matrix.mulVec_smul,amplitudeDensity_sign]

private theorem syndromeAmplitudeDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit,Matrix.vecMulVec_eq Unit,← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol,Matrix.replicateCol_mulVec,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The exact physical original syndrome output on a complete native
reply, conditioned on the live original pad table. All Fourier and
Pauli labels are identified with the original measured packet order. -/
theorem nativeOriginalSyndromeBorn_conditioned {v ambient n : ℕ} (place : Wires v ambient)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (φ : RegisterBasis v 78 → AmbientPacketReference place → ℂ)
    (d : RegisterKeys v 42) :
    let E := nativeOriginalSyndromePadTape v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p (q : Keys v) := E.symm (m q,d)
    let select := nativeOriginalSyndromeSelector v cap
    let K := G * (nativeOriginalSyndromePrepare place)ᴴ
    let F := nativeOriginalSyndromeRetainedInput place π d φ
    (Fintype.card (Keys v) : ℂ)⁻¹ • (∑ q : Keys v,
      if Width v ≤ ((List.ofFn raw).take cap).length ∧
        zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (p q))) (nativeOriginalSyndromeWord v (select raw)) then
        amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ)))
      else 0) =
    if Width v ≤ ((List.ofFn raw).take cap).length then
      ∑ q : Word v × Word v, ∑ y ∈ nativeOriginalSyndromeAccept v π,
        amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ F)
    else 0 := by
  intro E m p select K F
  have hFrame (q : Keys v) : (m (syndromeReportKeys (runSyndromeKeys (p q))),syndromeDataKeys (runSyndromeKeys (p q))) = (m q,d) :=
    nativeOriginalSyndromePadTape_symm (v := v) (m q,d)
  have hPhysical (q : Keys v) :
      amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ))) =
      let V : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
        (answerOperator step msg raw * K) * nativePacketInputPad (m q)
      V * amplitudeDensity F * Vᴴ := by
    dsimp only
    let U := nativeOriginalSyndromePrepare place
    let A : Matrix (Qubits n) (Word v × (RegisterBasis v 42 × AmbientPacketReference place)) ℂ :=
      answerOperator step msg raw * K
    let t := syndromeReportKeys (runSyndromeKeys (p q))
    let dt := syndromeDataKeys (runSyndromeKeys (p q))
    have hd : dt = d := congrArg Prod.snd (hFrame q)
    have hm : m t = m q := congrArg Prod.fst (hFrame q)
    have hPrep : U *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) =
        sign (syndromeXPadPhase t) • (nativePacketInputPad (m q) *ᵥ F) := by
      have he := nativeOriginalSyndromePrepare_transport place π (p q) φ
      change U *ᵥ ambientPacketState place (applyRegisterPads π (p q) φ) =
        sign (syndromeXPadPhase t) • (nativePacketInputPad (m t) *ᵥ nativeOriginalSyndromeRetainedInput place π dt φ) at he
      rw [hd,hm] at he
      exact he
    rw [nativeOriginalSyndromeResponse_factor place step msg raw G]
    rw [show answerOperator step msg raw * G * Uᴴ = A from Matrix.mul_assoc _ _ _,hPrep,
      Matrix.mulVec_smul,amplitudeDensity_sign,Matrix.mulVec_mulVec,syndromeAmplitudeDensity_mulVec]
  have hKey (q : Keys v) : syndromeReportKeys (runSyndromeKeys (p q)) = q :=
    m.injective (congrArg Prod.fst (hFrame q))
  simp only [hKey,hPhysical]
  simpa only [syndromeAmplitudeDensity_mulVec] using
    nativeOriginalSyndromeResponse_twirl place π cap step msg raw G (amplitudeDensity F)

end QSampVerif.TriorthogonalCCZ
