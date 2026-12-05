module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Champagnat and Cédric Herzet, "Translation-invariant interpolation of parametric
dictionaries", arXiv:2011.14452 (v1), https://arxiv.org/abs/2011.14452. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_14452.PolarDecomposition

/-!
# Intended-Domain Witnesses and Sharpness Counterexamples

Concrete intended-domain witnesses and hypothesis-sharpness counterexamples for Theorem 1 in
`Papers.arxiv_2011_14452.PolarDecomposition`:

1. **Even-rank witness (`K = 2, L = 1, λ₀ = 0`)**: a separable 2D-parameter trigonometric
   dictionary `Papers.arxiv_2011_14452.evenRankDict` on `Papers.arxiv_2011_14452.evenBoxDomain`
   (`[0, 1]^2`) in `EuclideanSpace ℝ (Fin 4)` whose `2 × 2` Gram matrix at
   `Papers.arxiv_2011_14452.evenNodes` matches a single-harmonic zero-DC raised-cosine kernel,
   yielding an exact interpolating, translation-invariant, globally unit-norm rank-`2` polar
   approximation (`Papers.arxiv_2011_14452.polar_decomposition_evenRank_witness`).
2. **Odd-rank witness (`K = 3, L = 1, λ₀ = 1 / 3 > 0`)**: a separable 2D-parameter trigonometric
   dictionary `Papers.arxiv_2011_14452.oddRankDict` on `Papers.arxiv_2011_14452.oddBoxDomain`
   (`[0, 2]^2`) in `EuclideanSpace ℝ (Fin 5)` with a constant component whose `3 × 3` Gram matrix
   at `Papers.arxiv_2011_14452.oddNodes` matches a single-harmonic positive-DC raised-cosine kernel
   (`Papers.arxiv_2011_14452.polar_decomposition_oddRank_witness`).
3. **Hypothesis-sharpness counterexamples**:
   - `Papers.arxiv_2011_14452.exists_even_nonzero_dc_fails_raisedCosineInner`: necessity of
     `λ₀ = 0` for even rank `K = 2` (with `λ₀ = 1 / 2 ≠ 0`, `HasRaisedCosineInnerOn Set.univ`
     fails).
   - `Papers.arxiv_2011_14452.exists_linearDependent_fails_interpolation`: necessity of linear
     independence of sampled atoms for `InterpolatesOn`.

## Main declarations

* `Papers.arxiv_2011_14452.evenBoxDomain`, `Papers.arxiv_2011_14452.evenBoxDomain_def`,
  `Papers.arxiv_2011_14452.mem_evenBoxDomain_iff`
* `Papers.arxiv_2011_14452.evenRankDict`, `Papers.arxiv_2011_14452.evenRankDict_def`,
  `Papers.arxiv_2011_14452.evenRankDict_apply`
* `Papers.arxiv_2011_14452.evenNodes`, `Papers.arxiv_2011_14452.evenNodes_zero`,
  `Papers.arxiv_2011_14452.evenNodes_one`
* `Papers.arxiv_2011_14452.evenFreqs`, `Papers.arxiv_2011_14452.evenFreqs_apply`
* `Papers.arxiv_2011_14452.evenWeights`, `Papers.arxiv_2011_14452.evenWeights_apply`
* `Papers.arxiv_2011_14452.evenNodes_mem_evenBoxDomain`,
  `Papers.arxiv_2011_14452.isParametricDictionary_evenRankDict`,
  `Papers.arxiv_2011_14452.linearIndependent_evenRankDict_nodes`,
  `Papers.arxiv_2011_14452.gramMatrix_evenRankDict`,
  `Papers.arxiv_2011_14452.polar_decomposition_evenRank_witness`
* `Papers.arxiv_2011_14452.oddBoxDomain`, `Papers.arxiv_2011_14452.oddBoxDomain_def`,
  `Papers.arxiv_2011_14452.mem_oddBoxDomain_iff`
* `Papers.arxiv_2011_14452.oddRankDict`, `Papers.arxiv_2011_14452.oddRankDict_def`,
  `Papers.arxiv_2011_14452.oddRankDict_apply`
* `Papers.arxiv_2011_14452.oddNodes`, `Papers.arxiv_2011_14452.oddNodes_zero`,
  `Papers.arxiv_2011_14452.oddNodes_one`, `Papers.arxiv_2011_14452.oddNodes_two`
* `Papers.arxiv_2011_14452.oddFreqs`, `Papers.arxiv_2011_14452.oddFreqs_apply`
* `Papers.arxiv_2011_14452.oddWeights`, `Papers.arxiv_2011_14452.oddWeights_apply`
* `Papers.arxiv_2011_14452.oddNodes_mem_oddBoxDomain`,
  `Papers.arxiv_2011_14452.isParametricDictionary_oddRankDict`,
  `Papers.arxiv_2011_14452.linearIndependent_oddRankDict_nodes`,
  `Papers.arxiv_2011_14452.gramMatrix_oddRankDict`,
  `Papers.arxiv_2011_14452.polar_decomposition_oddRank_witness`
* `Papers.arxiv_2011_14452.exists_even_nonzero_dc_fails_raisedCosineInner`
* `Papers.arxiv_2011_14452.exists_linearDependent_fails_interpolation`

## Source correspondence

Concrete instances and hypothesis-sharpness counterexamples illustrating Section II, Theorem 1 and
Eqs. (7), (8), and (10) in `arXiv:2011.14452v1` (`itwist20iti.tex`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2011_14452

private lemma continuous_toLp_pi {α : Type*} {n : ℕ} [TopologicalSpace α]
    (f : α → Fin n → ℝ) (hf : ∀ i : Fin n, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ WithLp.toLp 2 (f x)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi hf)

private lemma inner_toLp_fin1 (x₀ y₀ : ℝ) :
    ⟪WithLp.toLp 2 ![x₀], WithLp.toLp 2 ![y₀]⟫_ℝ = x₀ * y₀ := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_toLp_fin2 (x₀ x₁ y₀ y₁ : ℝ) :
    ⟪WithLp.toLp 2 ![x₀, x₁], WithLp.toLp 2 ![y₀, y₁]⟫_ℝ = x₀ * y₀ + x₁ * y₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_freq_e0 (θ θ' : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![1, 0], θ - θ'⟫_ℝ = θ 0 - θ' 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, conj_trivial]

private lemma norm_toLp_fin2_eq_one (x₀ x₁ : ℝ) (h : x₀ ^ 2 + x₁ ^ 2 = 1) :
    ‖WithLp.toLp 2 ![x₀, x₁]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![x₀, x₁]‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_fin2]
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x₀, x₁])]

private lemma inner_toLp_fin4 (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ) :
    ⟪WithLp.toLp 2 ![x₀, x₁, x₂, x₃], WithLp.toLp 2 ![y₀, y₁, y₂, y₃]⟫_ℝ =
      x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_toLp_fin5 (x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : ℝ) :
    ⟪WithLp.toLp 2 ![x₀, x₁, x₂, x₃, x₄], WithLp.toLp 2 ![y₀, y₁, y₂, y₃, y₄]⟫_ℝ =
      x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃ + x₄ * y₄ := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp [RCLike.inner_apply, conj_trivial]
  ring

/-! ### Even-rank (`K = 2, L = 1, λ₀ = 0`) witness -/

/-- Unit square parameter domain `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def evenBoxDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | ∀ r : Fin 2, θ r ∈ Set.Icc 0 1}

/-- Definitional equality for `Papers.arxiv_2011_14452.evenBoxDomain`. -/
theorem evenBoxDomain_def :
    evenBoxDomain = {θ : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, θ r ∈ Set.Icc 0 1} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2011_14452.evenBoxDomain`. -/
@[simp, grind =]
theorem mem_evenBoxDomain_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ evenBoxDomain ↔ ∀ r : Fin 2, θ r ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Separable trigonometric parametric dictionary
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)` for the `K = 2` witness. -/
noncomputable def evenRankDict : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
  fun θ ↦ WithLp.toLp 2
    ![Real.cos (θ 0) / Real.sqrt 2, Real.sin (θ 0) / Real.sqrt 2,
      Real.cos (θ 1) / Real.sqrt 2, Real.sin (θ 1) / Real.sqrt 2]

/-- Definitional function equality for `Papers.arxiv_2011_14452.evenRankDict`. -/
theorem evenRankDict_def :
    evenRankDict = fun θ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
      ![Real.cos (θ 0) / Real.sqrt 2, Real.sin (θ 0) / Real.sqrt 2,
        Real.cos (θ 1) / Real.sqrt 2, Real.sin (θ 1) / Real.sqrt 2] :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.evenRankDict`. -/
@[simp, grind =]
theorem evenRankDict_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    evenRankDict θ = WithLp.toLp 2
      ![Real.cos (θ 0) / Real.sqrt 2, Real.sin (θ 0) / Real.sqrt 2,
        Real.cos (θ 1) / Real.sqrt 2, Real.sin (θ 1) / Real.sqrt 2] :=
  rfl

private lemma evenRankDict_val_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    evenRankDict θ 0 = Real.cos (θ 0) / Real.sqrt 2 :=
  rfl

private lemma evenRankDict_val_one (θ : EuclideanSpace ℝ (Fin 2)) :
    evenRankDict θ 1 = Real.sin (θ 0) / Real.sqrt 2 :=
  rfl

/-- Two interpolation nodes `(0, 0)` and `(1, 1)` in `evenBoxDomain`. -/
def evenNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, WithLp.toLp 2 ![1, 1]]

/-- First node `evenNodes 0 = 0`. -/
@[simp, grind =]
theorem evenNodes_zero : evenNodes 0 = 0 :=
  rfl

/-- Second node `evenNodes 1 = WithLp.toLp 2 ![1, 1]`. -/
@[simp, grind =]
theorem evenNodes_one : evenNodes 1 = WithLp.toLp 2 ![1, 1] :=
  rfl

/-- Frequency vector `ω₀ = (1, 0)` for the even-rank (`K = 2`) witness. -/
def evenFreqs : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.evenFreqs`. -/
@[simp, grind =]
theorem evenFreqs_apply (ℓ : Fin 1) : evenFreqs ℓ = WithLp.toLp 2 ![1, 0] :=
  rfl

/-- Harmonic weight `λ₁ = 1` for the even-rank (`K = 2`) witness. -/
def evenWeights : Fin 1 → ℝ :=
  fun _ ↦ 1

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.evenWeights`. -/
@[simp, grind =]
theorem evenWeights_apply (ℓ : Fin 1) : evenWeights ℓ = 1 :=
  rfl

private lemma inner_evenRankDict (θ θ' : EuclideanSpace ℝ (Fin 2)) :
    ⟪evenRankDict θ, evenRankDict θ'⟫_ℝ =
      (1 / 2 : ℝ) * Real.cos (θ 0 - θ' 0) + (1 / 2 : ℝ) * Real.cos (θ 1 - θ' 1) := by
  rw [evenRankDict_apply, evenRankDict_apply, inner_toLp_fin4]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 :
      (Real.cos (θ 0) / Real.sqrt 2) * (Real.cos (θ' 0) / Real.sqrt 2) +
        (Real.sin (θ 0) / Real.sqrt 2) * (Real.sin (θ' 0) / Real.sqrt 2) =
        (1 / 2 : ℝ) * Real.cos (θ 0 - θ' 0) := by
    rw [Real.cos_sub]
    calc
      (Real.cos (θ 0) / Real.sqrt 2) * (Real.cos (θ' 0) / Real.sqrt 2) +
          (Real.sin (θ 0) / Real.sqrt 2) * (Real.sin (θ' 0) / Real.sqrt 2)
          = (Real.cos (θ 0) * Real.cos (θ' 0) + Real.sin (θ 0) * Real.sin (θ' 0)) /
              (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = (1 / 2 : ℝ) * (Real.cos (θ 0) * Real.cos (θ' 0) +
            Real.sin (θ 0) * Real.sin (θ' 0)) := by rw [hsq]; ring
  have h1 :
      (Real.cos (θ 1) / Real.sqrt 2) * (Real.cos (θ' 1) / Real.sqrt 2) +
        (Real.sin (θ 1) / Real.sqrt 2) * (Real.sin (θ' 1) / Real.sqrt 2) =
        (1 / 2 : ℝ) * Real.cos (θ 1 - θ' 1) := by
    rw [Real.cos_sub]
    calc
      (Real.cos (θ 1) / Real.sqrt 2) * (Real.cos (θ' 1) / Real.sqrt 2) +
          (Real.sin (θ 1) / Real.sqrt 2) * (Real.sin (θ' 1) / Real.sqrt 2)
          = (Real.cos (θ 1) * Real.cos (θ' 1) + Real.sin (θ 1) * Real.sin (θ' 1)) /
              (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = (1 / 2 : ℝ) * (Real.cos (θ 1) * Real.cos (θ' 1) +
            Real.sin (θ 1) * Real.sin (θ' 1)) := by rw [hsq]; ring
  linarith

private lemma norm_evenRankDict (θ : EuclideanSpace ℝ (Fin 2)) : ‖evenRankDict θ‖ = 1 := by
  have hsq : ‖evenRankDict θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_evenRankDict]
    simp only [sub_self, Real.cos_zero]
    norm_num
  nlinarith [norm_nonneg (evenRankDict θ)]

/-- Every node `evenNodes j` lies in `evenBoxDomain`. -/
theorem evenNodes_mem_evenBoxDomain : ∀ j : Fin 2, evenNodes j ∈ evenBoxDomain := by
  intro j
  rw [mem_evenBoxDomain_iff]
  fin_cases j <;> intro r <;> fin_cases r <;> simp [Set.mem_Icc]

/-- `evenRankDict` is a parametric dictionary on `evenBoxDomain`. -/
theorem isParametricDictionary_evenRankDict :
    IsParametricDictionary evenBoxDomain evenRankDict := by
  rw [isParametricDictionary_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine continuous_toLp_pi _ fun i ↦ ?_
    fin_cases i <;> fun_prop
  · rw [isUnitNormOn_iff]
    intro θ _
    exact norm_evenRankDict θ
  · refine isTranslationInvariantOn_of_diff_kernel
      (fun δ : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * Real.cos (δ 0) + (1 / 2 : ℝ) * Real.cos (δ 1))
      fun θ θ' _ _ ↦ ?_
    rw [inner_evenRankDict θ θ', PiLp.sub_apply, PiLp.sub_apply]

/-- The sampled atoms `fun j : Fin 2 ↦ evenRankDict (evenNodes j)` are linearly
independent. -/
theorem linearIndependent_evenRankDict_nodes :
    LinearIndependent ℝ (fun j : Fin 2 ↦ evenRankDict (evenNodes j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_le_two zero_lt_one (by norm_num)
  have hcoord1 : (∑ j : Fin 2, c j • evenRankDict (evenNodes j)) 1 = 0 := by
    rw [hc, PiLp.zero_apply]
  have hcoord0 : (∑ j : Fin 2, c j • evenRankDict (evenNodes j)) 0 = 0 := by
    rw [hc, PiLp.zero_apply]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    evenRankDict_val_zero, evenRankDict_val_one, evenNodes_zero, evenNodes_one,
    PiLp.zero_apply, Real.sin_zero, Real.cos_zero, zero_div, mul_zero,
    zero_add] at hcoord1 hcoord0
  dsimp at hcoord1 hcoord0
  have hc1 : c 1 = 0 := by
    have hmul : c 1 * Real.sin 1 = 0 := by
      calc
        c 1 * Real.sin 1 = (c 1 * (Real.sin 1 / Real.sqrt 2)) * Real.sqrt 2 := by
          field_simp
        _ = 0 * Real.sqrt 2 := by rw [hcoord1]
        _ = 0 := zero_mul _
    exact (mul_eq_zero.mp hmul).resolve_right hsin1.ne'
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_mul, add_zero] at hcoord0
    calc
      c 0 = (c 0 * (1 / Real.sqrt 2)) * Real.sqrt 2 := by field_simp
      _ = 0 * Real.sqrt 2 := by rw [hcoord0]
      _ = 0 := zero_mul _
  intro j
  fin_cases j <;> assumption

/-- The `2 × 2` Gram matrix of `evenRankDict` at `evenNodes` matches
`raisedCosineKernel 0 evenWeights evenFreqs`. -/
theorem gramMatrix_evenRankDict :
    ∀ i j : Fin 2,
      gramMatrix evenRankDict evenNodes i j =
        raisedCosineKernel 0 evenWeights evenFreqs (evenNodes i) (evenNodes j) := by
  intro i j
  rw [gramMatrix_apply, inner_evenRankDict, raisedCosineKernel_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    evenWeights_apply, evenFreqs_apply, inner_freq_e0]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg] <;> ring

/-- Even-rank (`K = 2, L = 1, λ₀ = 0`) constructive polar decomposition witness:
`polarApproxAtom evenRankDict evenNodes 0 evenWeights evenFreqs` interpolates `evenRankDict` at
`evenNodes`, satisfies `HasRaisedCosineInnerOn evenBoxDomain`, and has global unit norm. -/
theorem polar_decomposition_evenRank_witness :
    InterpolatesOn evenRankDict evenNodes
        (polarApproxAtom evenRankDict evenNodes 0 evenWeights evenFreqs) ∧
      HasRaisedCosineInnerOn evenBoxDomain
        (polarApproxAtom evenRankDict evenNodes 0 evenWeights evenFreqs)
        0 evenWeights evenFreqs ∧
      ∀ θ : EuclideanSpace ℝ (Fin 2),
        ‖polarApproxAtom evenRankDict evenNodes 0 evenWeights evenFreqs θ‖ = 1 := by
  have hK : IsConsistentDCWeight 2 0 :=
    (isConsistentDCWeight_even (by decide : Even 2)).mpr rfl
  have hconv := polar_decomposition_converse evenBoxDomain
    linearIndependent_evenRankDict_nodes hK gramMatrix_evenRankDict
  have hnorm := norm_polarApproxAtom_eq_one_of_isUnitNormOn
    isParametricDictionary_evenRankDict.isUnitNormOn
    evenNodes_mem_evenBoxDomain
    linearIndependent_evenRankDict_nodes hK gramMatrix_evenRankDict
  exact ⟨hconv.1, hconv.2, hnorm⟩

/-! ### Odd-rank (`K = 3, L = 1, λ₀ = 1 / 3 > 0`) witness -/

/-- Square parameter domain `[0, 2]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
def oddBoxDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | ∀ r : Fin 2, θ r ∈ Set.Icc 0 2}

/-- Definitional equality for `Papers.arxiv_2011_14452.oddBoxDomain`. -/
theorem oddBoxDomain_def :
    oddBoxDomain = {θ : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, θ r ∈ Set.Icc 0 2} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2011_14452.oddBoxDomain`. -/
@[simp, grind =]
theorem mem_oddBoxDomain_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ oddBoxDomain ↔ ∀ r : Fin 2, θ r ∈ Set.Icc 0 2 :=
  Iff.rfl

/-- Separable trigonometric parametric dictionary
`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5)` with a DC component for `K = 3`. -/
noncomputable def oddRankDict : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5) :=
  fun θ ↦ WithLp.toLp 2
    ![1 / Real.sqrt 3,
      Real.cos (θ 0) / Real.sqrt 3, Real.sin (θ 0) / Real.sqrt 3,
      Real.cos (θ 1) / Real.sqrt 3, Real.sin (θ 1) / Real.sqrt 3]

/-- Definitional function equality for `Papers.arxiv_2011_14452.oddRankDict`. -/
theorem oddRankDict_def :
    oddRankDict = fun θ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2
      ![1 / Real.sqrt 3,
        Real.cos (θ 0) / Real.sqrt 3, Real.sin (θ 0) / Real.sqrt 3,
        Real.cos (θ 1) / Real.sqrt 3, Real.sin (θ 1) / Real.sqrt 3] :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.oddRankDict`. -/
@[simp, grind =]
theorem oddRankDict_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    oddRankDict θ = WithLp.toLp 2
      ![1 / Real.sqrt 3,
        Real.cos (θ 0) / Real.sqrt 3, Real.sin (θ 0) / Real.sqrt 3,
        Real.cos (θ 1) / Real.sqrt 3, Real.sin (θ 1) / Real.sqrt 3] :=
  rfl

private lemma oddRankDict_val_zero (θ : EuclideanSpace ℝ (Fin 2)) :
    oddRankDict θ 0 = 1 / Real.sqrt 3 :=
  rfl

private lemma oddRankDict_val_one (θ : EuclideanSpace ℝ (Fin 2)) :
    oddRankDict θ 1 = Real.cos (θ 0) / Real.sqrt 3 :=
  rfl

private lemma oddRankDict_val_two (θ : EuclideanSpace ℝ (Fin 2)) :
    oddRankDict θ 2 = Real.sin (θ 0) / Real.sqrt 3 :=
  rfl

/-- Three interpolation nodes `(0, 0)`, `(1, 1)`, and `(2, 2)` in `oddBoxDomain`. -/
def oddNodes : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![2, 2]]

/-- First node `oddNodes 0 = 0`. -/
@[simp, grind =]
theorem oddNodes_zero : oddNodes 0 = 0 :=
  rfl

/-- Second node `oddNodes 1 = WithLp.toLp 2 ![1, 1]`. -/
@[simp, grind =]
theorem oddNodes_one : oddNodes 1 = WithLp.toLp 2 ![1, 1] :=
  rfl

/-- Third node `oddNodes 2 = WithLp.toLp 2 ![2, 2]`. -/
@[simp, grind =]
theorem oddNodes_two : oddNodes 2 = WithLp.toLp 2 ![2, 2] :=
  rfl

/-- Frequency vector `ω₀ = (1, 0)` for the odd-rank (`K = 3`) witness. -/
def oddFreqs : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.oddFreqs`. -/
@[simp, grind =]
theorem oddFreqs_apply (ℓ : Fin 1) : oddFreqs ℓ = WithLp.toLp 2 ![1, 0] :=
  rfl

/-- Harmonic weight `λ₁ = 2 / 3` for the odd-rank (`K = 3`) witness. -/
noncomputable def oddWeights : Fin 1 → ℝ :=
  fun _ ↦ 2 / 3

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.oddWeights`. -/
@[simp, grind =]
theorem oddWeights_apply (ℓ : Fin 1) : oddWeights ℓ = 2 / 3 :=
  rfl

private lemma inner_oddRankDict (θ θ' : EuclideanSpace ℝ (Fin 2)) :
    ⟪oddRankDict θ, oddRankDict θ'⟫_ℝ =
      (1 / 3 : ℝ) + (1 / 3 : ℝ) * Real.cos (θ 0 - θ' 0) +
        (1 / 3 : ℝ) * Real.cos (θ 1 - θ' 1) := by
  rw [oddRankDict_apply, oddRankDict_apply, inner_toLp_fin5]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdc : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    calc
      (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 1 / 3 := by rw [hsq]
  have h0 :
      (Real.cos (θ 0) / Real.sqrt 3) * (Real.cos (θ' 0) / Real.sqrt 3) +
        (Real.sin (θ 0) / Real.sqrt 3) * (Real.sin (θ' 0) / Real.sqrt 3) =
        (1 / 3 : ℝ) * Real.cos (θ 0 - θ' 0) := by
    rw [Real.cos_sub]
    calc
      (Real.cos (θ 0) / Real.sqrt 3) * (Real.cos (θ' 0) / Real.sqrt 3) +
          (Real.sin (θ 0) / Real.sqrt 3) * (Real.sin (θ' 0) / Real.sqrt 3)
          = (Real.cos (θ 0) * Real.cos (θ' 0) + Real.sin (θ 0) * Real.sin (θ' 0)) /
              (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = (1 / 3 : ℝ) * (Real.cos (θ 0) * Real.cos (θ' 0) +
            Real.sin (θ 0) * Real.sin (θ' 0)) := by rw [hsq]; ring
  have h1 :
      (Real.cos (θ 1) / Real.sqrt 3) * (Real.cos (θ' 1) / Real.sqrt 3) +
        (Real.sin (θ 1) / Real.sqrt 3) * (Real.sin (θ' 1) / Real.sqrt 3) =
        (1 / 3 : ℝ) * Real.cos (θ 1 - θ' 1) := by
    rw [Real.cos_sub]
    calc
      (Real.cos (θ 1) / Real.sqrt 3) * (Real.cos (θ' 1) / Real.sqrt 3) +
          (Real.sin (θ 1) / Real.sqrt 3) * (Real.sin (θ' 1) / Real.sqrt 3)
          = (Real.cos (θ 1) * Real.cos (θ' 1) + Real.sin (θ 1) * Real.sin (θ' 1)) /
              (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = (1 / 3 : ℝ) * (Real.cos (θ 1) * Real.cos (θ' 1) +
            Real.sin (θ 1) * Real.sin (θ' 1)) := by rw [hsq]; ring
  linarith

private lemma norm_oddRankDict (θ : EuclideanSpace ℝ (Fin 2)) : ‖oddRankDict θ‖ = 1 := by
  have hsq : ‖oddRankDict θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_oddRankDict]
    simp only [sub_self, Real.cos_zero]
    norm_num
  nlinarith [norm_nonneg (oddRankDict θ)]

/-- Every node `oddNodes j` lies in `oddBoxDomain`. -/
theorem oddNodes_mem_oddBoxDomain : ∀ j : Fin 3, oddNodes j ∈ oddBoxDomain := by
  intro j
  rw [mem_oddBoxDomain_iff]
  fin_cases j <;> intro r <;> fin_cases r <;> simp [Set.mem_Icc]

/-- `oddRankDict` is a parametric dictionary on `oddBoxDomain`. -/
theorem isParametricDictionary_oddRankDict :
    IsParametricDictionary oddBoxDomain oddRankDict := by
  rw [isParametricDictionary_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    refine continuous_toLp_pi _ fun i ↦ ?_
    fin_cases i <;> fun_prop
  · rw [isUnitNormOn_iff]
    intro θ _
    exact norm_oddRankDict θ
  · refine isTranslationInvariantOn_of_diff_kernel
      (fun δ : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 3 : ℝ) + (1 / 3 : ℝ) * Real.cos (δ 0) + (1 / 3 : ℝ) * Real.cos (δ 1))
      fun θ θ' _ _ ↦ ?_
    rw [inner_oddRankDict θ θ', PiLp.sub_apply, PiLp.sub_apply]

/-- The sampled atoms `fun j : Fin 3 ↦ oddRankDict (oddNodes j)` are linearly
independent. -/
theorem linearIndependent_oddRankDict_nodes :
    LinearIndependent ℝ (fun j : Fin 3 ↦ oddRankDict (oddNodes j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_le_two zero_lt_one (by norm_num)
  have hcos1_ne : 1 - Real.cos 1 ≠ 0 := by
    intro hcos
    have h1 : Real.cos 1 = 1 := by linarith
    have hsq : Real.sin 1 ^ 2 = 0 := by
      have hid := Real.sin_sq_add_cos_sq 1
      rw [h1] at hid
      linarith
    exact hsin1.ne' (sq_eq_zero_iff.mp hsq)
  have hcoord0 : (∑ j : Fin 3, c j • oddRankDict (oddNodes j)) 0 = 0 := by
    rw [hc, PiLp.zero_apply]
  have hcoord1 : (∑ j : Fin 3, c j • oddRankDict (oddNodes j)) 1 = 0 := by
    rw [hc, PiLp.zero_apply]
  have hcoord2 : (∑ j : Fin 3, c j • oddRankDict (oddNodes j)) 2 = 0 := by
    rw [hc, PiLp.zero_apply]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    oddRankDict_val_zero, oddRankDict_val_one, oddRankDict_val_two, oddNodes_zero,
    oddNodes_one, oddNodes_two, PiLp.zero_apply, Real.sin_zero, Real.cos_zero,
    zero_div, mul_zero, zero_add] at hcoord0 hcoord1 hcoord2
  dsimp at hcoord1 hcoord2
  have hs0 : c 0 + c 1 + c 2 = 0 := by
    calc
      c 0 + c 1 + c 2 =
          (c 0 * (1 / Real.sqrt 3) + c 1 * (1 / Real.sqrt 3) +
            c 2 * (1 / Real.sqrt 3)) * Real.sqrt 3 := by field_simp
      _ = 0 * Real.sqrt 3 := by rw [hcoord0]
      _ = 0 := zero_mul _
  have hs1 : c 0 + c 1 * Real.cos 1 + c 2 * Real.cos 2 = 0 := by
    calc
      c 0 + c 1 * Real.cos 1 + c 2 * Real.cos 2 =
          (c 0 * (1 / Real.sqrt 3) + c 1 * (Real.cos 1 / Real.sqrt 3) +
            c 2 * (Real.cos 2 / Real.sqrt 3)) * Real.sqrt 3 := by field_simp
      _ = 0 * Real.sqrt 3 := by rw [hcoord1]
      _ = 0 := zero_mul _
  have hs2 : c 1 * Real.sin 1 + c 2 * Real.sin 2 = 0 := by
    calc
      c 1 * Real.sin 1 + c 2 * Real.sin 2 =
          (c 1 * (Real.sin 1 / Real.sqrt 3) +
            c 2 * (Real.sin 2 / Real.sqrt 3)) * Real.sqrt 3 := by field_simp
      _ = 0 * Real.sqrt 3 := by rw [hcoord2]
      _ = 0 := zero_mul _
  have hc2_prod : c 2 * (2 * Real.sin 1 * (1 - Real.cos 1)) = 0 := by
    have hsub : Real.sin 1 * Real.cos 2 - Real.cos 1 * Real.sin 2 = -Real.sin 1 := by
      rw [← Real.sin_sub]
      norm_num
    have hsin2 : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
      simpa [two_mul] using Real.sin_two_mul 1
    calc
      c 2 * (2 * Real.sin 1 * (1 - Real.cos 1))
          = c 2 * (Real.sin 1 + Real.sin 1 - Real.sin 2) := by rw [hsin2]; ring
      _ = c 2 * (Real.sin 1 - (Real.sin 1 * Real.cos 2 - Real.cos 1 * Real.sin 2) -
            Real.sin 2) := by rw [hsub]; ring
      _ = (Real.cos 1 - 1) * (c 1 * Real.sin 1 + c 2 * Real.sin 2) -
            Real.sin 1 * ((c 0 + c 1 * Real.cos 1 + c 2 * Real.cos 2) -
              (c 0 + c 1 + c 2)) := by ring
      _ = 0 := by rw [hs0, hs1, hs2]; ring
  have hc2 : c 2 = 0 := by
    have hne : 2 * Real.sin 1 * (1 - Real.cos 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hsin1.ne') hcos1_ne
    exact (mul_eq_zero.mp hc2_prod).resolve_right hne
  have hc1 : c 1 = 0 := by
    rw [hc2, zero_mul, add_zero] at hs2
    exact (mul_eq_zero.mp hs2).resolve_right hsin1.ne'
  have hc0 : c 0 = 0 := by
    linarith
  intro j
  fin_cases j <;> assumption

/-- The `3 × 3` Gram matrix of `oddRankDict` at `oddNodes` matches
`raisedCosineKernel (1 / 3) oddWeights oddFreqs`. -/
theorem gramMatrix_oddRankDict :
    ∀ i j : Fin 3,
      gramMatrix oddRankDict oddNodes i j =
        raisedCosineKernel (1 / 3) oddWeights oddFreqs (oddNodes i) (oddNodes j) := by
  intro i j
  rw [gramMatrix_apply, inner_oddRankDict, raisedCosineKernel_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    oddWeights_apply, oddFreqs_apply, inner_freq_e0]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg] <;> ring

/-- Odd-rank (`K = 3, L = 1, λ₀ = 1 / 3 > 0`) constructive polar decomposition witness:
`polarApproxAtom oddRankDict oddNodes (1 / 3) oddWeights oddFreqs` interpolates `oddRankDict` at
`oddNodes`, satisfies `HasRaisedCosineInnerOn oddBoxDomain`, and has global unit norm. -/
theorem polar_decomposition_oddRank_witness :
    InterpolatesOn oddRankDict oddNodes
        (polarApproxAtom oddRankDict oddNodes (1 / 3) oddWeights oddFreqs) ∧
      HasRaisedCosineInnerOn oddBoxDomain
        (polarApproxAtom oddRankDict oddNodes (1 / 3) oddWeights oddFreqs)
        (1 / 3) oddWeights oddFreqs ∧
      ∀ θ : EuclideanSpace ℝ (Fin 2),
        ‖polarApproxAtom oddRankDict oddNodes (1 / 3) oddWeights oddFreqs θ‖ = 1 := by
  have hK : IsConsistentDCWeight 3 (1 / 3) :=
    (isConsistentDCWeight_odd (by decide : Odd 3)).mpr (by norm_num)
  have hconv := polar_decomposition_converse oddBoxDomain
    linearIndependent_oddRankDict_nodes hK gramMatrix_oddRankDict
  have hnorm := norm_polarApproxAtom_eq_one_of_isUnitNormOn
    isParametricDictionary_oddRankDict.isUnitNormOn
    oddNodes_mem_oddBoxDomain
    linearIndependent_oddRankDict_nodes hK gramMatrix_oddRankDict
  exact ⟨hconv.1, hconv.2, hnorm⟩

/-! ### Hypothesis-sharpness counterexamples -/

/-- Sharpness of the even-rank zero-DC condition (`λ₀ = 0` for even `K`): for `K = 2` and
`λ₀ = 1 / 2 ≠ 0`, even when `a` has unit norm on `Set.univ`, the sampled atoms are linearly
independent, and `gramMatrix a θNode` agrees with `raisedCosineKernel lam₀ lam ω` at all nodes,
`polarApproxAtom a θNode lam₀ lam ω` fails `HasRaisedCosineInnerOn Set.univ` (at `θ = θ' = π`, the
inner product is `1 / 3 ≠ 1`). -/
theorem exists_even_nonzero_dc_fails_raisedCosineInner :
    ∃ (a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (θNode : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (lam₀ : ℝ) (lam : Fin 1 → ℝ) (ω : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      lam₀ ≠ 0 ∧
      IsUnitNormOn Set.univ a ∧
      LinearIndependent ℝ (fun j : Fin 2 ↦ a (θNode j)) ∧
      (∀ i j : Fin 2,
        gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) ∧
      ¬ HasRaisedCosineInnerOn Set.univ (polarApproxAtom a θNode lam₀ lam ω) lam₀ lam ω := by
  let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ WithLp.toLp 2 ![Real.cos ((2 / 3 : ℝ) * θ 0), Real.sin ((2 / 3 : ℝ) * θ 0)]
  let θNode : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![0, WithLp.toLp 2 ![Real.pi / 2]]
  let lam₀ : ℝ := 1 / 2
  let lam : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ω : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  have ha_inner : ∀ θ θ' : EuclideanSpace ℝ (Fin 1),
      ⟪a θ, a θ'⟫_ℝ = Real.cos ((2 / 3 : ℝ) * (θ 0 - θ' 0)) := by
    intro θ θ'
    rw [inner_toLp_fin2, ← Real.cos_sub]
    ring_nf
  have ha_unit : IsUnitNormOn Set.univ a := by
    rw [isUnitNormOn_iff]
    intro θ _
    refine norm_toLp_fin2_eq_one _ _ ?_
    simp
  have ha0 : a (θNode 0) = WithLp.toLp 2 ![1, 0] := by
    simp [a, θNode]
  have ha1 : a (θNode 1) = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := by
    have harg : (2 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 3 := by ring
    simp [a, θNode, harg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hli : LinearIndependent ℝ (fun j : Fin 2 ↦ a (θNode j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h1 : (∑ j : Fin 2, c j • a (θNode j)) 1 = 0 := by
      rw [hc, PiLp.zero_apply]
    have h0 : (∑ j : Fin 2, c j • a (θNode j)) 0 = 0 := by
      rw [hc, PiLp.zero_apply]
    simp only [Fin.sum_univ_two, ha0, ha1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at h1 h0
    have hc1 : c 1 = 0 := by
      calc
        c 1 = (c 1 * (Real.sqrt 3 / 2)) * (2 / Real.sqrt 3) := by field_simp
        _ = 0 * (2 / Real.sqrt 3) := by rw [h1]
        _ = 0 := zero_mul _
    have hc0 : c 0 = 0 := by
      linarith
    intro j
    fin_cases j <;> assumption
  have hω_inner : ∀ θ θ' : EuclideanSpace ℝ (Fin 1),
      ⟪ω 0, θ - θ'⟫_ℝ = θ 0 - θ' 0 := by
    intro θ θ'
    have hω0 : ω 0 = WithLp.toLp 2 ![1] := rfl
    have hdiff : θ - θ' = WithLp.toLp 2 ![θ 0 - θ' 0] := by
      ext i
      fin_cases i
      rfl
    rw [hω0, hdiff, inner_toLp_fin1, one_mul]
  have hgram : ∀ i j : Fin 2,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j) := by
    intro i j
    rw [gramMatrix_apply, ha_inner, raisedCosineKernel_apply]
    simp only [Fin.sum_univ_one, hω_inner]
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [θNode, lam₀, lam]
      norm_num
    · have harg : (2 / 3 : ℝ) * (0 - Real.pi / 2) = -(Real.pi / 3) := by ring
      simp only [θNode, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
      rw [harg, Real.cos_neg, Real.cos_pi_div_three]
      simp [lam₀, lam]
    · have harg : (2 / 3 : ℝ) * (Real.pi / 2 - 0) = Real.pi / 3 := by ring
      simp only [θNode, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
      rw [harg, Real.cos_pi_div_three]
      simp [lam₀, lam]
    · simp [θNode, lam₀, lam]
      norm_num
  refine ⟨a, θNode, lam₀, lam, ω, by norm_num, ha_unit, hli, hgram, fun hinner ↦ ?_⟩
  let Gmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]
  let Ginv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 3, -2 / 3], ![-2 / 3, 4 / 3]]
  have hG00 : gramMatrix a θNode 0 0 = 1 := by
    rw [hgram 0 0, raisedCosineKernel_apply]
    simp [lam₀, lam]
    norm_num
  have hG01 : gramMatrix a θNode 0 1 = 1 / 2 := by
    rw [hgram 0 1, raisedCosineKernel_apply]
    simp only [Fin.sum_univ_one, hω_inner]
    simp [lam₀, lam, θNode]
  have hG10 : gramMatrix a θNode 1 0 = 1 / 2 := by
    rw [hgram 1 0, raisedCosineKernel_apply]
    simp only [Fin.sum_univ_one, hω_inner]
    simp [lam₀, lam, θNode]
  have hG11 : gramMatrix a θNode 1 1 = 1 := by
    rw [hgram 1 1, raisedCosineKernel_apply]
    simp [lam₀, lam]
    norm_num
  have hG_eq : gramMatrix a θNode = Gmat := by
    ext i j
    fin_cases i
    · fin_cases j
      · exact hG00
      · exact hG01
    · fin_cases j
      · exact hG10
      · exact hG11
  have hGinv : gramMatrix a θNode * Ginv = 1 := by
    rw [hG_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte,
        Gmat, Ginv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hinv_eq : (gramMatrix a θNode)⁻¹ = Ginv :=
    Matrix.inv_eq_right_inv hGinv
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.pi]
  have hθ0 : θ 0 = Real.pi := rfl
  have hnode0 : θNode 0 0 = 0 := rfl
  have hnode1 : θNode 1 0 = Real.pi / 2 := rfl
  have hc0 : polarCoeff lam₀ lam ω θNode 0 θ = 0 := by
    rw [polarCoeff_apply, raisedCosineKernel_apply, Fin.sum_univ_one, hω_inner,
      hθ0, hnode0, sub_zero, Real.cos_pi]
    norm_num [lam₀, lam]
  have hc1 : polarCoeff lam₀ lam ω θNode 1 θ = 1 / 2 := by
    rw [polarCoeff_apply, raisedCosineKernel_apply, Fin.sum_univ_one, hω_inner]
    have hpi : θ 0 - θNode 1 0 = Real.pi / 2 := by
      rw [hθ0, hnode1]
      ring
    rw [hpi, Real.cos_pi_div_two]
    norm_num [lam₀, lam]
  have hatom : polarApproxAtom a θNode lam₀ lam ω θ =
      (1 / 2 : ℝ) • polarBasisVec a θNode 1 := by
    rw [polarApproxAtom_apply, lowRankAtom_apply, Fin.sum_univ_two, hc0, hc1, zero_smul, zero_add]
  have hinner_val :
      ⟪polarApproxAtom a θNode lam₀ lam ω θ, polarApproxAtom a θNode lam₀ lam ω θ⟫_ℝ =
        (1 / 3 : ℝ) := by
    rw [hatom, real_inner_smul_left, real_inner_smul_right, inner_polarBasisVec hli 1 1, hinv_eq]
    simp [Ginv]
    norm_num
  have hkern_val : raisedCosineKernel lam₀ lam ω θ θ = 1 := by
    rw [raisedCosineKernel_self]
    simp [lam₀, lam]
    norm_num
  have heq := (hasRaisedCosineInnerOn_iff.mp hinner) (Set.mem_univ θ) (Set.mem_univ θ)
  rw [hinner_val, hkern_val] at heq
  norm_num at heq

/-- Sharpness of linear independence of the sampled atoms: when `fun j : Fin 2 ↦ a (θNode j)` is
linearly dependent, even if `a` has unit norm on `Set.univ`, `IsConsistentDCWeight 2 lam₀` holds,
and `gramMatrix a θNode` agrees with `raisedCosineKernel lam₀ lam ω` at all nodes,
`polarApproxAtom a θNode lam₀ lam ω` can fail `InterpolatesOn a θNode`. -/
theorem exists_linearDependent_fails_interpolation :
    ∃ (a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (θNode : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (lam₀ : ℝ) (lam : Fin 1 → ℝ) (ω : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      IsUnitNormOn Set.univ a ∧
      IsConsistentDCWeight 2 lam₀ ∧
      (∀ i j : Fin 2,
        gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) ∧
      ¬ InterpolatesOn a θNode (polarApproxAtom a θNode lam₀ lam ω) := by
  let a : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![1, 0]
  let θNode : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![0, WithLp.toLp 2 ![1]]
  let lam₀ : ℝ := 0
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let ω : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have ha_unit : IsUnitNormOn Set.univ a := by
    rw [isUnitNormOn_iff]
    intro θ _
    exact norm_toLp_fin2_eq_one 1 0 (by norm_num)
  have hK : IsConsistentDCWeight 2 lam₀ :=
    (isConsistentDCWeight_even (by decide : Even 2)).mpr rfl
  have hgram : ∀ i j : Fin 2,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j) := by
    intro i j
    rw [gramMatrix_apply, inner_toLp_fin2, raisedCosineKernel_apply]
    simp [lam₀, lam, ω]
  have hdet : (gramMatrix a θNode).det = 0 := by
    rw [Matrix.det_fin_two]
    have hij : ∀ i j : Fin 2, gramMatrix a θNode i j = 1 := by
      intro i j
      rw [hgram i j, raisedCosineKernel_apply]
      simp [lam₀, lam, ω]
    rw [hij 0 0, hij 1 1, hij 0 1, hij 1 0]
    norm_num
  have hinv : (gramMatrix a θNode)⁻¹ = 0 := by
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
  have hatom0 : polarApproxAtom a θNode lam₀ lam ω (θNode 0) = 0 := by
    simp [polarApproxAtom_apply, lowRankAtom_apply, polarBasisVec_apply, hinv]
  refine ⟨a, θNode, lam₀, lam, ω, ha_unit, hK, hgram, fun hinterp ↦ ?_⟩
  have h0 := (interpolatesOn_iff.mp hinterp) 0
  rw [hatom0] at h0
  have hnorm0 : ‖a (θNode 0)‖ = 1 := isUnitNormOn_iff.mp ha_unit (θNode 0) (Set.mem_univ _)
  rw [← h0, norm_zero] at hnorm0
  norm_num at hnorm0

end Papers.arxiv_2011_14452
