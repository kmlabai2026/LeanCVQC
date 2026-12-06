import Theorems.Lem_QSampVerif_NativePacketPauliSuffix
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix Classical

/-- One fixed native report path. The payloads are the original message
and the complete original reply at each physical cut. -/
structure NativePacketReadPath (n : ℕ) (m : ℕ → ℕ) where
  step : ℕ → RoundStep n
  msg : ℕ → Str
  raw : ∀ k, Qubits (step k).outW.length
  select : ∀ k, Qubits (step k).outW.length → NativeMeasuredWord (m k)
  accept : ∀ k, Finset (NativeMeasuredWord (m k))

def NativePacketReadPath.records {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) :
    ℕ → ℕ → List (RoundRecord n)
  | _,0 => []
  | k,h+1 => (some (R.step k),R.msg k,List.ofFn (R.raw k)) :: R.records (k+1) h

def NativePacketReadPath.passes {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) :
    (k h : ℕ) → FutureUseMasks m k h → Prop
  | _,0,_ => True
  | k,h+1,(p,tail) => (R.select k (R.raw k)+p.1 ∈ R.accept k) ∧ R.passes (k+1) h tail

/-- Before twirling, the guarded physical packet suffix is exactly the
original sequence of native reply projections. -/
theorem NativePacketReadPath.physicalSuffix_eq_replay {n : ℕ} {m : ℕ → ℕ}
    (R : NativePacketReadPath n m) (k h : ℕ) (pad : FutureUseMasks m k h) (ψ : QState n) :
    let φ := (R.records k h).foldl replayRecord ψ
    nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h pad (Matrix.vecMulVec ψ (star ψ)) =
      if R.passes k h pad then Matrix.vecMulVec φ (star φ) else 0 := by
  induction h generalizing k ψ with
  | zero =>
    simp only [nativePacketPhysicalSuffix,LinearMap.id_apply,NativePacketReadPath.records,List.foldl_nil,
      NativePacketReadPath.passes,if_true]
  | succ h ih =>
    obtain ⟨p,tail⟩ := pad
    rw [nativePacketPhysicalSuffix]
    let K := answerOperator (R.step k) (R.msg k) (R.raw k)
    let next := rawResponse (some (R.step k)) (R.msg k) (List.ofFn (R.raw k)) ψ
    have hNext : K *ᵥ ψ = next :=
      (answerOperator_apply _ _ _ _).trans (rawResponse_reply (some (R.step k)) _ _ _).symm
    by_cases hp : R.select k (R.raw k)+p.1 ∈ R.accept k
    · rw [if_pos hp,LinearMap.comp_apply]
      change nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept (k+1) h tail
        (physicalConjugation K (Matrix.vecMulVec ψ (star ψ))) = _
      rw [physicalConjugation_dyad,hNext,ih (k+1) tail next]
      simp only [NativePacketReadPath.passes,hp,true_and,NativePacketReadPath.records,List.foldl_cons,next,replayRecord]
    · simp only [LinearMap.zero_apply,NativePacketReadPath.passes,hp,false_and,if_false]

/-- Two later linear readouts that agree on an accepted private branch
give the same contribution from its physical path instrument. -/
theorem NativePacketReadPath.physicalSuffix_readout_congr {n : ℕ} {m : ℕ → ℕ} {A : Type*}
    [AddCommMonoid A] [Module ℂ A] (R : NativePacketReadPath n m) (k h : ℕ)
    (pad : FutureUseMasks m k h) (ψ : QState n)
    (left right : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] A)
    (hReadout : R.passes k h pad → left = right) :
    let ρ := nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h pad (Matrix.vecMulVec ψ (star ψ))
    left ρ = right ρ := by
  intro ρ
  by_cases hp : R.passes k h pad
  · rw [hReadout hp]
  · have hZero : ρ = 0 := (R.physicalSuffix_eq_replay k h pad ψ).trans (if_neg hp)
    rw [hZero,map_zero,map_zero]

/-- Apply the exact packet replay to an original arbitrary prover path.
A successful physical verification check is an equality on that actual
public trace, with the same literal message and reply bytes at every cut. -/
theorem NativePacketReadPath.physicalSuffix_eq_adaptivePath {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (start h : ℕ) (initial : Transcript)
    (a : Path P start h) (R : NativePacketReadPath P.n m) (pad : FutureUseMasks m 0 h)
    (ψ : QState P.n) (checks : Transcript → Prop)
    (hRecord : adaptiveRecords P next start h a initial = R.records 0 h)
    (hPass : R.passes 0 h pad ↔ checks (adaptivePath P next start h a initial ψ).1) :
    let leaf := adaptivePath P next start h a initial ψ
    nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept 0 h pad (Matrix.vecMulVec ψ (star ψ)) =
      if checks leaf.1 then Matrix.vecMulVec leaf.2 (star leaf.2) else 0 := by
  intro leaf
  rw [R.physicalSuffix_eq_replay,if_congr hPass rfl rfl]
  have hLeaf := congrArg Prod.snd (adaptivePath_eq_replay P next start h a initial ψ)
  change leaf.2 = (adaptiveRecords P next start h a initial).foldl replayRecord ψ at hLeaf
  rw [hRecord] at hLeaf
  rw [hLeaf]

private theorem nativePacketTrace_dyad {n : ℕ} (ψ : QState n) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = bornWeight ψ := by
  simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- A pure input's forward trace on a fixed native Kraus path equals
its original Born weight, without any normalization of the branch. -/
theorem adaptivePathKraus_trace_dyad (P : Prover) (next : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (past : Transcript) (ψ : QState P.n) :
    let K := adaptivePathKraus P next start count a past
    (K * Matrix.vecMulVec ψ (star ψ) * Kᴴ).trace.re = bornWeight (adaptivePath P next start count a past ψ).2 := by
  intro K
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  exact (nativePacketTrace_dyad (K *ᵥ ψ)).trans (congrArg bornWeight (adaptivePathKraus_apply P next start count a past ψ))

/-- Split the actual accepted output of the arbitrary prover into its
literal physical packet paths. Each path uses its original transcript,
chosen verified cuts and exact private decoder fibers. -/
theorem nativeAcceptedOutput_eq_packetPhysicalPaths {O : Type*} [DecidableEq O] {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start h : ℕ) (initial : Transcript) (ψ : QState P.n) (o : O)
    (R : Path P start h → NativePacketReadPath P.n m)
    (pad : Path P start h → FutureUseMasks m 0 h)
    (hRecord : ∀ a, adaptiveRecords P next start h a initial = (R a).records 0 h)
    (hPass : ∀ a, (R a).passes 0 h (pad a) ↔ output (adaptivePath P next start h a initial ψ).1 = some o) :
    (nativeAcceptedOutput P next output start h initial (Matrix.vecMulVec ψ (star ψ)) o).re =
      ∑ a : Path P start h, let Q := R a
        ((nativePacketPhysicalSuffix m Q.step Q.msg Q.raw Q.select Q.accept 0 h (pad a))
          (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [nativeAcceptedOutput_dyad]
  change runFrom (adaptiveParty next (fun tr => some [decide (output tr = some o)])) P (some [true])
    start h initial ψ = _
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next start h a initial ψ
  have hPath := NativePacketReadPath.physicalSuffix_eq_adaptivePath P next start h initial a (R a) (pad a) ψ
    (fun tr => output tr = some o) (hRecord a) (hPass a)
  dsimp only at hPath ⊢
  rw [hPath]
  by_cases hOut : output (adaptivePath P next start h a initial ψ).1 = some o
  · rw [if_pos (by simp [hOut]),if_pos hOut,nativePacketTrace_dyad]
  · simp [hOut]

/-- Missing native rounds and short replies can simply have no packet
chart. Such paths contribute zero if the original verifier rejects them.
Every represented path retains all its original replies. -/
theorem nativeAcceptedOutput_eq_optionalPacketPhysicalPaths {O : Type*} [DecidableEq O] {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start h : ℕ) (initial : Transcript) (ψ : QState P.n) (o : O)
    (R : Path P start h → Option (NativePacketReadPath P.n m))
    (pad : Path P start h → FutureUseMasks m 0 h)
    (hReject : ∀ a, R a = none → output (adaptivePath P next start h a initial ψ).1 ≠ some o)
    (hRecord : ∀ a Q, R a = some Q → adaptiveRecords P next start h a initial = Q.records 0 h)
    (hPass : ∀ a Q, R a = some Q → (Q.passes 0 h (pad a) ↔ output (adaptivePath P next start h a initial ψ).1 = some o)) :
    (nativeAcceptedOutput P next output start h initial (Matrix.vecMulVec ψ (star ψ)) o).re =
      ∑ a : Path P start h, (R a).elim 0 fun Q =>
        ((nativePacketPhysicalSuffix m Q.step Q.msg Q.raw Q.select Q.accept 0 h (pad a))
          (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [nativeAcceptedOutput_dyad]
  change runFrom (adaptiveParty next (fun tr => some [decide (output tr = some o)])) P (some [true])
    start h initial ψ = _
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next start h a initial ψ
  change (if some [decide (output leaf.1 = some o)] = some [true] then bornWeight leaf.2 else 0) = _
  cases he : R a with
  | none =>
    have hn : output (adaptivePath P next start h a initial ψ).1 ≠ some o := hReject a he
    simp [leaf,hn]
  | some Q =>
    simp only [Option.elim_some]
    have hPath := NativePacketReadPath.physicalSuffix_eq_adaptivePath P next start h initial a Q (pad a) ψ
      (fun tr => output tr = some o) (hRecord a Q he) (hPass a Q he)
    dsimp only at hPath
    rw [hPath]
    by_cases hOut : output (adaptivePath P next start h a initial ψ).1 = some o
    · rw [if_pos (by simp [leaf,hOut]),if_pos hOut,nativePacketTrace_dyad]
    · simp [leaf,hOut]

end QSampVerif.NativeFixedTranscript
