import Theorems.Lem_QSampVerif_NativeSourceFixedDensityAdvice

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- Every raw reply in an intervening original attempt window keeps its
own width. Its position is the actual absolute attempt index. -/
def NativeSourceRawWindow (R : ℕ → Type) : List ℕ → Type
  | [] => Unit
  | i :: rest => R i × NativeSourceRawWindow R rest

noncomputable instance nativeSourceRawWindowFintype (R : ℕ → Type) [∀ i, Fintype (R i)] :
    (L : List ℕ) → Fintype (NativeSourceRawWindow R L)
  | [] => inferInstanceAs (Fintype Unit)
  | i :: rest =>
    @instFintypeProd (R i) (NativeSourceRawWindow R rest) inferInstance (nativeSourceRawWindowFintype R rest)

/-- Fix the whole raw window and multiply the original selected
operators in execution order. The classical requests can use the exact
previous raw records. -/
noncomputable def nativeSourceRawWindowPath {A B : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ → Type} (step : ∀ i : ℕ, B → R i → B × Matrix A A ℂ) :
    (L : List ℕ) → B → NativeSourceRawWindow R L → B × Matrix A A ℂ
  | [], h, _ => (h,1)
  | i :: rest, h, q =>
    let first := step i h q.1
    let tail := nativeSourceRawWindowPath step rest first.1 q.2
    (tail.1,tail.2 * first.2)

/-- Exact expansion of the actual window into complete raw histories.
The matrix assigned to every history acts on the entire incoming density. -/
theorem nativeSourceRawWindowPath_density {A B : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ → Type} [∀ i, Fintype (R i)]
    (D : ℕ → (B →₀ Matrix A A ℂ) →ₗ[ℝ] (B →₀ Matrix A A ℂ))
    (step : ∀ i : ℕ, B → R i → B × Matrix A A ℂ)
    (hStep : ∀ i h ρ, D i (Finsupp.single h ρ) =
      ∑ u : R i, let q := step i h u; Finsupp.single q.1 (q.2 * ρ * q.2ᴴ))
    (L : List ℕ) (h : B) (ρ : Matrix A A ℂ) :
    nativeAttemptWindow D L (Finsupp.single h ρ) =
      ∑ u : NativeSourceRawWindow R L, let q := nativeSourceRawWindowPath step L h u
        Finsupp.single q.1 (q.2 * ρ * q.2ᴴ) := by
  induction L generalizing h ρ with
  | nil =>
    change Finsupp.single h ρ = ∑ _ : Unit, Finsupp.single h ((1 : Matrix A A ℂ) * ρ * 1ᴴ)
    simp only [Fintype.sum_unique, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  | cons i L ih =>
    change nativeAttemptWindow D L (D i (Finsupp.single h ρ)) =
      ∑ u : R i × NativeSourceRawWindow R L, let q := nativeSourceRawWindowPath step (i :: L) h u
        Finsupp.single q.1 (q.2 * ρ * q.2ᴴ)
    rw [hStep, map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [ih]
    apply Finset.sum_congr rfl
    intro v _
    simp only [nativeSourceRawWindowPath, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A fixed opening of the encrypted advice on each unretained original
attempt. The outer choice of ciphertext coins has already been moved
outside the raw history. -/
noncomputable def nativeSourceFixedRawWindowStep {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (k : ℕ) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : ℕ → RSPAttemptSetupCoins bits) (cipher : ℕ → RSPAttemptCipherCoins S κ L)
    (i : ℕ) (history : List NativeSourcePublicRecord)
    (raw : Qubits (nativeOriginalSourceStep P k i false).outW.length ×
      Qubits (nativeOriginalSourceStep P k i true).outW.length) :
    List NativeSourcePublicRecord × Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ :=
  let first := nativeOriginalSourceStep P k i false
  let next := nativeOriginalSourceStep P k i true
  let A := request i history
  let coins := rspAttemptCoinsFromSections (setup i) (cipher i)
  (history ++ [nativeUnretainedPublicRecord S κ L first next decode A (((cipher i).1,(cipher i).2,raw.1),raw.2)],
    answerOperator next A.secondMessage raw.2 * answerOperator first (rspAttemptFirstPacket A coins) raw.1)

/-- The actual intervening original test and surplus attempts yield
exactly the before-matrix of each complete fixed retained source
history, including every intervening raw reply. -/
theorem nativeSourceFixedRawWindow_density {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (k : ℕ) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (setup : ℕ → RSPAttemptSetupCoins bits) (cipher : ℕ → RSPAttemptCipherCoins S κ L)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let R (i : ℕ) := Qubits (nativeOriginalSourceStep P k i false).outW.length ×
      Qubits (nativeOriginalSourceStep P k i true).outW.length
    let D (i : ℕ) := nativeSourceFixedUnretainedDensity k (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i) (setup i) (cipher i)
    nativeAttemptWindow D window (Finsupp.single history ρ) =
      ∑ raw : NativeSourceRawWindow R window,
        let q := nativeSourceRawWindowPath (nativeSourceFixedRawWindowStep P k decode request setup cipher)
          window history raw
        Finsupp.single q.1 (q.2 * ρ * q.2ᴴ) := by
  intro R D
  apply nativeSourceRawWindowPath_density (R := R) D
  intro i h σ
  rw [show D i = nativeSourceFixedUnretainedDensity k (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i) (setup i) (cipher i) from rfl,
    nativeSourceFixedUnretainedDensity, Finsupp.lsum_single]
  rfl

/-- Resolve an actual original intervening attempt at the literal
encrypted question and its complete first and second raw replies. -/
noncomputable def nativeSourceOriginalRawWindowStep (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (i : ℕ) (history : List NativeSourcePublicRecord)
    (raw : NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true)) :
    List NativeSourcePublicRecord × Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ :=
  let first := nativeOriginalSourceStep P k i false
  let next := nativeOriginalSourceStep P k i true
  let A := request i history
  (history ++ [nativeUnretainedPublicRecord S κ L first next decode A raw],
    (nativeUnretainedAttempt S κ L first next A).op raw)

/-- The exact original unretained window, including its native
ciphertext coin probabilities, expands into the complete physical raw
paths at their actual growing source width. -/
theorem nativeSourceOriginalRawWindow_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let R (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true)
    let D (i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i)
    nativeAttemptWindow D window (Finsupp.single history ρ) =
      ∑ raw : NativeSourceRawWindow R window,
        let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw
        Finsupp.single q.1 (q.2 * ρ * q.2ᴴ) := by
  intro R D
  apply nativeSourceRawWindowPath_density (R := R) D
  intro i h x
  exact nativeUnretainedPublicTransform_single k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i) h x

/-- When the before-window uses the original setup requests fixed at
their absolute attempt indices, earlier private label replacements only
change the previous record. The intervening raw response product is
independent of that record. -/
theorem nativeSourceOriginalRawWindowPath_prefix (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true)) window) :
    let step := nativeSourceOriginalRawWindowStep P S κ L k decode (fun i _ => request i)
    let q := nativeSourceRawWindowPath step window [] raw
    nativeSourceRawWindowPath step window history raw = (history ++ q.1,q.2) := by
  intro step q
  induction window generalizing history with
  | nil => simp only [nativeSourceRawWindowPath,q,List.append_nil]
  | cons i rest ih =>
    obtain ⟨r,v⟩ := raw
    let row := (step i [] r).1
    let op := (step i [] r).2
    have hAt : step i history r = (history ++ row,op) := rfl
    have h0 : step i [] r = (row,op) := rfl
    change
      ((nativeSourceRawWindowPath step rest (step i history r).1 v).1,
        (nativeSourceRawWindowPath step rest (step i history r).1 v).2 * (step i history r).2) =
      (history ++ (nativeSourceRawWindowPath step rest (step i [] r).1 v).1,
        (nativeSourceRawWindowPath step rest (step i [] r).1 v).2 * (step i [] r).2)
    rw [hAt,h0,ih (history ++ row) v,ih row v]
    simp only [List.append_assoc]

end QSampVerif.HNTest.NativeLabel
