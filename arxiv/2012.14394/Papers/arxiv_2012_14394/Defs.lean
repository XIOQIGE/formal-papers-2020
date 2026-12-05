module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Hua Sun, Mingyue Ji, Daniela
   Tuninetti, Giuseppe Caire, "Cache-aided General Linear Function Retrieval", arXiv:2012.14394
   (v1), https://arxiv.org/abs/2012.14394v1, DOI: https://doi.org/10.3390/e23010025. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Extractor.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Uniform

/-!
# System Model and Load Formulas for Cache-Aided General Linear Function Retrieval

Formalizes the $(\mathsf{K}, \mathsf{F}, \mathsf{L}, \mathsf{q})$ shared-link cache-aided
general linear function retrieval problem, uncoded cache placement, deterministic and
zero-conditional-entropy decodability, normalized memory-load achievability, baseline load
expressions, and the proposed achievable normalized load formulas from Kai Wan, Hua Sun, Mingyue
Ji, Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear Function Retrieval*
(`arXiv:2012.14394v1`).

## Main declarations

- `Papers.arxiv_2012_14394.LinearRetrievalCode`: placement, delivery encoding, and user decoding
  functions for the $(\mathsf{K}, \mathsf{F}, \mathsf{L})$ shared-link retrieval problem.
- `Papers.arxiv_2012_14394.LinearRetrievalCode.IsUncoded`: uncoded cache placement predicate.
- `Papers.arxiv_2012_14394.LinearRetrievalCode.DecodesAll`: worst-case exact recovery predicate.
- `Papers.arxiv_2012_14394.LinearRetrievalCode.DecodesAll.uniform_condEntropy_eq_zero`:
  equivalence with the zero conditional Shannon entropy condition
  $H(\mathbf{D}_k \mathbf{w} \mid \mathbf{D}, Z_k, X) = 0$.
- `Papers.arxiv_2012_14394.IsAchievable`, `Papers.arxiv_2012_14394.IsUncodedAchievable`,
  `Papers.arxiv_2012_14394.IsNormalizedAchievable`,
  `Papers.arxiv_2012_14394.IsAsymptoticNormalizedAchievable`: finite-length and normalized
  memory-load achievability predicates.
- `Papers.arxiv_2012_14394.baselineLoad`, `Papers.arxiv_2012_14394.normalizedBaselineLoad`:
  uncoded baseline load expressions.
- `Papers.arxiv_2012_14394.rho1`, `Papers.arxiv_2012_14394.rho2`,
  `Papers.arxiv_2012_14394.rhoAchCase1`, `Papers.arxiv_2012_14394.rhoAchCase2`: proposed
  achievable normalized load formulas.

## Source correspondence

- `arxiv_revised_manuscript_entropy_cachefunction_v5.tex`:
  Section II (`sec:system`, equations `(1)`–`(14)`), Remark 3 (`rem:baseline`, equation `(17)`),
  Theorem 1 (`thm:main achievable scheme`, equations `(18)`–`(21)`), and Appendix A (`modPos`
  convention on line 1227).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14394

/-- A coded caching protocol `(place, encode, decode)` for the `(K, F_len, L)` shared-link
general linear function retrieval problem with cache size `M` and downlink load `R` over `F`. -/
@[ext]
structure LinearRetrievalCode (K F_len L M R : ℕ) (F : Type*) [Semiring F] where
  /-- Placement function `ϕ_k : F^F_len → F^M` mapping the library vector to user `k`'s cache. -/
  place : Fin K → (Fin F_len → F) → (Fin M → F)
  /-- Delivery encoder `ψ : (Fin K → Matrix (Fin L) (Fin F_len) F) → F^F_len → F^R`. -/
  encode : (Fin K → Matrix (Fin L) (Fin F_len) F) → (Fin F_len → F) → (Fin R → F)
  /-- Decoding function `ξ_k` reconstructing `D_k.mulVec w` from `(D, Z_k, X)`. -/
  decode : Fin K → (Fin K → Matrix (Fin L) (Fin F_len) F) → (Fin M → F) → (Fin R → F) →
    (Fin L → F)

section ProtocolProperties

variable {K F_len L M R : ℕ} {F : Type*} [Semiring F]

/-- Uncoded cache placement: each user directly copies `M` symbols from the library vector `w`
into its local cache without coding. -/
@[expose] def LinearRetrievalCode.IsUncoded (c : LinearRetrievalCode K F_len L M R F) : Prop :=
  ∃ idx : Fin K → Fin M → Fin F_len, ∀ (k : Fin K) (w : Fin F_len → F) (m : Fin M),
    c.place k w m = w (idx k m)

/-- Definitional unfolding of `LinearRetrievalCode.IsUncoded`. -/
lemma LinearRetrievalCode.isUncoded_def (c : LinearRetrievalCode K F_len L M R F) :
    c.IsUncoded ↔ ∃ idx : Fin K → Fin M → Fin F_len,
      ∀ (k : Fin K) (w : Fin F_len → F) (m : Fin M), c.place k w m = w (idx k m) :=
  Iff.rfl

/-- Exact worst-case decodability: for every demand tuple `D = (D_1, ..., D_K)`, every library
vector `w ∈ F^F_len`, and every user `k ∈ Fin K`, user `k` recovers `D_k.mulVec w`. -/
@[expose] def LinearRetrievalCode.DecodesAll (c : LinearRetrievalCode K F_len L M R F) : Prop :=
  ∀ (D : Fin K → Matrix (Fin L) (Fin F_len) F) (w : Fin F_len → F) (k : Fin K),
    c.decode k D (c.place k w) (c.encode D w) = (D k).mulVec w

/-- Definitional unfolding of `LinearRetrievalCode.DecodesAll`. -/
lemma LinearRetrievalCode.decodesAll_def (c : LinearRetrievalCode K F_len L M R F) :
    c.DecodesAll ↔ ∀ (D : Fin K → Matrix (Fin L) (Fin F_len) F) (w : Fin F_len → F) (k : Fin K),
      c.decode k D (c.place k w) (c.encode D w) = (D k).mulVec w :=
  Iff.rfl

end ProtocolProperties

section Achievability

/-- Achievability of the memory-load pair `(M, R)` for `(K, F_len, L)` over `F`. -/
@[expose] def IsAchievable (K F_len L M R : ℕ) (F : Type*) [Semiring F] : Prop :=
  ∃ c : LinearRetrievalCode K F_len L M R F, c.DecodesAll

/-- Definitional unfolding of `IsAchievable`. -/
lemma isAchievable_def {K F_len L M R : ℕ} {F : Type*} [Semiring F] :
    IsAchievable K F_len L M R F ↔ ∃ c : LinearRetrievalCode K F_len L M R F, c.DecodesAll :=
  Iff.rfl

/-- Achievability of `(M, R)` via an uncoded cache placement scheme. -/
@[expose] def IsUncodedAchievable (K F_len L M R : ℕ) (F : Type*) [Semiring F] : Prop :=
  ∃ c : LinearRetrievalCode K F_len L M R F, c.IsUncoded ∧ c.DecodesAll

/-- Definitional unfolding of `IsUncodedAchievable`. -/
lemma isUncodedAchievable_def {K F_len L M R : ℕ} {F : Type*} [Semiring F] :
    IsUncodedAchievable K F_len L M R F ↔
      ∃ c : LinearRetrievalCode K F_len L M R F, c.IsUncoded ∧ c.DecodesAll :=
  Iff.rfl

/-- Any uncoded achievable memory-load pair is achievable. -/
theorem IsUncodedAchievable.isAchievable {K F_len L M R : ℕ} {F : Type*} [Semiring F]
    (h : IsUncodedAchievable K F_len L M R F) :
    IsAchievable K F_len L M R F :=
  let ⟨c, _, hd⟩ := h
  ⟨c, hd⟩

/-- Normalized memory-load pair `(μ, ρ)` is achievable at demand ratio `λ` via uncoded cache
placement for some positive library length `F_len`. -/
@[expose] def IsNormalizedAchievable (K : ℕ) (μ lam ρ : ℝ) (F : Type*) [Semiring F] : Prop :=
  ∃ F_len M L R : ℕ, 0 < F_len ∧
    (M : ℝ) = μ * (F_len : ℝ) ∧
    (L : ℝ) = lam * (F_len : ℝ) ∧
    (R : ℝ) = ρ * (F_len : ℝ) ∧
    IsUncodedAchievable K F_len L M R F

/-- Definitional unfolding of `IsNormalizedAchievable`. -/
lemma isNormalizedAchievable_def {K : ℕ} {μ lam ρ : ℝ} {F : Type*} [Semiring F] :
    IsNormalizedAchievable K μ lam ρ F ↔
      ∃ F_len M L R : ℕ, 0 < F_len ∧
        (M : ℝ) = μ * (F_len : ℝ) ∧
        (L : ℝ) = lam * (F_len : ℝ) ∧
        (R : ℝ) = ρ * (F_len : ℝ) ∧
        IsUncodedAchievable K F_len L M R F :=
  Iff.rfl

/-- Asymptotic normalized achievability for arbitrary real `(μ, λ, ρ)` within any `ε > 0`. -/
@[expose] def IsAsymptoticNormalizedAchievable (K : ℕ) (μ lam ρ : ℝ) (F : Type*) [Semiring F] :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F_len M L R : ℕ, 0 < F_len ∧
    (M : ℝ) ≤ μ * (F_len : ℝ) ∧
    lam * (F_len : ℝ) ≤ (L : ℝ) ∧
    (R : ℝ) ≤ (ρ + ε) * (F_len : ℝ) ∧
    IsUncodedAchievable K F_len L M R F

/-- Exact normalized achievability implies asymptotic normalized achievability. -/
theorem IsNormalizedAchievable.isAsymptoticNormalizedAchievable
    {K : ℕ} {μ lam ρ : ℝ} {F : Type*} [Semiring F]
    (h : IsNormalizedAchievable K μ lam ρ F) :
    IsAsymptoticNormalizedAchievable K μ lam ρ F := by
  intro ε hε
  rcases h with ⟨F_len, M, L, R, hF, hM, hL, hR, hAch⟩
  refine ⟨F_len, M, L, R, hF, le_of_eq hM, le_of_eq hL.symm, ?_, hAch⟩
  rw [hR]
  have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := Nat.cast_nonneg F_len
  nlinarith

end Achievability

section InformationTheoretic

/-- Uniform i.i.d. probability measure over `Fin F_len → F` equipped with the discrete
measurable space `⊤`. -/
@[expose] noncomputable def uniformLibraryMeasure (F_len : ℕ) (F : Type*) [Fintype F] :
    @MeasureTheory.Measure (Fin F_len → F) ⊤ :=
  @MeasureTheory.Measure.uniformOfFinset (Fin F_len → F) ⊤ Finset.univ

/-- Exact worst-case decodability implies zero conditional Shannon entropy
`H(D_k w | D, Z_k, X) = 0` under any probability measure `P` on the library `Fin F_len → F`. -/
theorem LinearRetrievalCode.DecodesAll.condEntropyRVReal_eq_zero
    {K F_len L M R : ℕ} {F : Type*} [Semiring F] [Fintype F]
    {c : LinearRetrievalCode K F_len L M R F} (hc : c.DecodesAll)
    (P : @MeasureTheory.Measure (Fin F_len → F) ⊤)
    [@MeasureTheory.IsProbabilityMeasure (Fin F_len → F) ⊤ P]
    (D : Fin K → Matrix (Fin L) (Fin F_len) F) (k : Fin K) :
    @InformationTheory.condEntropyRVReal
      (Fin F_len → F) (Fin L → F)
      ((Fin K → Matrix (Fin L) (Fin F_len) F) × (Fin M → F) × (Fin R → F))
      ⊤ _ _ ⊤ ⊤
      (fun w : Fin F_len → F ↦ (D k).mulVec w)
      (fun w : Fin F_len → F ↦ (D, c.place k w, c.encode D w)) P = 0 := by
  let _ : MeasurableSpace (Fin F_len → F) := ⊤
  let _ : MeasurableSpace (Fin L → F) := ⊤
  let _ : MeasurableSpace ((Fin K → Matrix (Fin L) (Fin F_len) F) ×
    (Fin M → F) × (Fin R → F)) := ⊤
  let g : (Fin K → Matrix (Fin L) (Fin F_len) F) × (Fin M → F) × (Fin R → F) →
      (Fin L → F) := fun triple ↦ c.decode k triple.1 triple.2.1 triple.2.2
  have hcomp : (fun w : Fin F_len → F ↦ (D k).mulVec w) =
      g ∘ (fun w : Fin F_len → F ↦ (D, c.place k w, c.encode D w)) := by
    ext w i
    exact (congr_fun (hc D w k) i).symm
  rw [hcomp]
  exact InformationTheory.condEntropyRVReal_comp_self
    (fun _ _ ↦ trivial) (Measurable.aemeasurable fun _ _ ↦ trivial)

/-- Under the uniform i.i.d. distribution over `F^F_len`, any `DecodesAll` protocol satisfies
`H(D_k w | D, Z_k, X) = 0`. -/
theorem LinearRetrievalCode.DecodesAll.uniform_condEntropy_eq_zero
    {K F_len L M R : ℕ} {F : Type*} [Semiring F] [Fintype F] [Nonempty F]
    {c : LinearRetrievalCode K F_len L M R F} (hc : c.DecodesAll)
    (D : Fin K → Matrix (Fin L) (Fin F_len) F) (k : Fin K) :
    @InformationTheory.condEntropyRVReal
      (Fin F_len → F) (Fin L → F)
      ((Fin K → Matrix (Fin L) (Fin F_len) F) × (Fin M → F) × (Fin R → F))
      ⊤ _ _ ⊤ ⊤
      (fun w : Fin F_len → F ↦ (D k).mulVec w)
      (fun w : Fin F_len → F ↦ (D, c.place k w, c.encode D w))
      (uniformLibraryMeasure F_len F) = 0 := by
  have hprob : @MeasureTheory.IsProbabilityMeasure (Fin F_len → F) ⊤
      (uniformLibraryMeasure F_len F) :=
    @InformationTheory.isProbabilityMeasure_uniformOfFinset
      (Fin F_len → F) ⊤ Finset.univ Finset.univ_nonempty
  exact hc.condEntropyRVReal_eq_zero (uniformLibraryMeasure F_len F) D k

end InformationTheoretic

section ArithmeticAndLoads

/-- Positive-representative modulo operation `Mod(b, a) ∈ {1, ..., a}` with `Mod(b, a) = a`
when `a ∣ b`. -/
@[expose] def modPos (b a : ℕ) : ℕ :=
  if b % a = 0 then a else b % a

/-- Definitional unfolding of `modPos`. -/
lemma modPos_def (b a : ℕ) : modPos b a = if b % a = 0 then a else b % a := rfl

/-- For `0 < a`, `modPos b a` is strictly positive. -/
lemma modPos_pos (b : ℕ) {a : ℕ} (ha : 0 < a) : 0 < modPos b a := by
  rw [modPos_def]
  split_ifs with h
  · exact ha
  · exact Nat.pos_of_ne_zero h

/-- For `0 < a`, `modPos b a ≤ a`. -/
lemma modPos_le (b : ℕ) {a : ℕ} (ha : 0 < a) : modPos b a ≤ a := by
  rw [modPos_def]
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Nat.mod_lt b ha)

/-- For `1 ≤ k` and `0 < a`, `modPos k a - 1 = (k - 1) % a`. -/
lemma modPos_sub_one_eq_mod {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    modPos k a - 1 = (k - 1) % a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [modPos_def, Nat.succ_sub_one]
  by_cases hdiv : (m + 1) % a = 0
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 from by
      intro hq0
      rw [hq0, Nat.mul_zero] at hq
      omega)
    rw [hq'] at hq
    have hm : m = a * q' + (a - 1) := by
      have hsucc : a * q'.succ = a * q' + a := by rw [Nat.succ_eq_add_one]; ring
      omega
    rw [hm, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (Nat.sub_lt ha zero_lt_one)).symm
  · simp only [hdiv, ↓reduceIte]
    have hlt : m % a + 1 < a := by
      have hle : m % a + 1 ≤ a := Nat.mod_lt m ha
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hdiv
      have h1 : (m + 1) % a = (m % a + 1 % a) % a := Nat.add_mod m 1 a
      rcases eq_or_ne a 1 with rfl | ha1
      · exact Nat.mod_one (m + 1)
      · rw [Nat.mod_eq_of_lt (by omega : 1 < a), heq, Nat.mod_self] at h1
        exact h1
    have hsucc : (m + 1) % a = m % a + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < a)]
      exact Nat.mod_eq_of_lt hlt
    rw [hsucc, Nat.add_sub_cancel]

/-- Ceiling integer division `⌈a / b⌉` for natural numbers (`0` when `b = 0`). -/
@[expose] def ceilDiv (a b : ℕ) : ℕ :=
  if b = 0 then 0 else (a + b - 1) / b

/-- Definitional unfolding of `ceilDiv`. -/
lemma ceilDiv_def (a b : ℕ) : ceilDiv a b = if b = 0 then 0 else (a + b - 1) / b := rfl

/-- `ceilDiv a b` equals the rational ceiling `⌈(a : ℚ) / b⌉₊` for `0 < b`. -/
lemma natCeil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / (b : ℚ)⌉₊ = ceilDiv a b := by
  have hb0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb
  simp only [ceilDiv_def, hb0, ↓reduceIte]
  apply Nat.le_antisymm
  · rw [Nat.ceil_le]
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
    rw [div_le_iff₀ hb_pos]
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : a ≤ ((a + b - 1) / b) * b := by
      have h1 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := mul_comm _ _
      omega
    exact_mod_cast hmul
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have hceil : (a : ℚ) / (b : ℚ) ≤ (⌈(a : ℚ) / (b : ℚ)⌉₊ : ℚ) := Nat.le_ceil _
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
    rw [div_le_iff₀ hb_pos] at hceil
    have hmul : a ≤ ⌈(a : ℚ) / (b : ℚ)⌉₊ * b := by exact_mod_cast hceil
    have h1 : b * ⌈(a : ℚ) / (b : ℚ)⌉₊ = ⌈(a : ℚ) / (b : ℚ)⌉₊ * b := mul_comm _ _
    omega

/-- Uncoded baseline downlink load `R_baseline = min {K L, F - M}` for finite parameters. -/
@[expose] def baselineLoad (K F_len L M : ℕ) : ℕ :=
  min (K * L) (F_len - M)

/-- Definitional unfolding of `baselineLoad`. -/
lemma baselineLoad_def (K F_len L M : ℕ) :
    baselineLoad K F_len L M = min (K * L) (F_len - M) := rfl

/-- Normalized uncoded baseline load `ρ_baseline = min {K λ, 1 - μ}`. -/
@[expose] def normalizedBaselineLoad (K : ℕ) (μ lam : ℝ) : ℝ :=
  min ((K : ℝ) * lam) (1 - μ)

/-- Definitional unfolding of `normalizedBaselineLoad`. -/
lemma normalizedBaselineLoad_def (K : ℕ) (μ lam : ℝ) :
    normalizedBaselineLoad K μ lam = min ((K : ℝ) * lam) (1 - μ) := rfl

/-- First candidate normalized load `ρ_1` for `μ = α (g-1)/g + (1-α) g/(g+1)`. -/
@[expose] noncomputable def rho1 (K g : ℕ) (α lam : ℝ) : ℝ :=
  α / (g : ℝ) + min ((ceilDiv K (g + 1) : ℝ) * lam) ((1 - α) / ((g + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `rho1`. -/
lemma rho1_def (K g : ℕ) (α lam : ℝ) :
    rho1 K g α lam =
      α / (g : ℝ) + min ((ceilDiv K (g + 1) : ℝ) * lam) ((1 - α) / ((g + 1 : ℕ) : ℝ)) := rfl

/-- Second candidate normalized load `ρ_2` for `μ = α (g-1)/g + (1-α) g/(g+1)`. -/
@[expose] noncomputable def rho2 (K g : ℕ) (α lam : ℝ) : ℝ :=
  (ceilDiv K g : ℝ) * min (α / (g : ℝ)) lam +
    min ((ceilDiv K (g + 1) : ℝ) * max (lam - α / (g : ℝ)) 0) ((1 - α) / ((g + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `rho2`. -/
lemma rho2_def (K g : ℕ) (α lam : ℝ) :
    rho2 K g α lam =
      (ceilDiv K g : ℝ) * min (α / (g : ℝ)) lam +
        min ((ceilDiv K (g + 1) : ℝ) * max (lam - α / (g : ℝ)) 0)
          ((1 - α) / ((g + 1 : ℕ) : ℝ)) := rfl

/-- Proposed achievable normalized load in the first memory regime
`μ = α (g-1)/g + (1-α) g/(g+1)` with `g ∈ [K-1]` and `α ∈ [0, 1]`. -/
@[expose] noncomputable def rhoAchCase1 (K g : ℕ) (α lam : ℝ) : ℝ :=
  if (ceilDiv K g : ℝ) * lam ≤ α / (g : ℝ) then
    (ceilDiv K g : ℝ) * lam
  else
    min (rho1 K g α lam) (rho2 K g α lam)

/-- Definitional unfolding of `rhoAchCase1`. -/
lemma rhoAchCase1_def (K g : ℕ) (α lam : ℝ) :
    rhoAchCase1 K g α lam =
      if (ceilDiv K g : ℝ) * lam ≤ α / (g : ℝ) then
        (ceilDiv K g : ℝ) * lam
      else
        min (rho1 K g α lam) (rho2 K g α lam) := rfl

/-- Proposed achievable normalized load `ρ_3 = min {α / K, λ}` in the high-memory regime
`μ = α (K-1)/K + (1-α)` with `α ∈ [0, 1]`. -/
@[expose] noncomputable def rhoAchCase2 (K : ℕ) (α lam : ℝ) : ℝ :=
  min (α / (K : ℝ)) lam

/-- Definitional unfolding of `rhoAchCase2`. -/
lemma rhoAchCase2_def (K : ℕ) (α lam : ℝ) :
    rhoAchCase2 K α lam = min (α / (K : ℝ)) lam := rfl

end ArithmeticAndLoads

end Papers.arxiv_2012_14394
