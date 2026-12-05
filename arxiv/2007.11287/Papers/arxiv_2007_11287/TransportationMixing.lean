module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Satoshi
   Handa, Katsuhiro Kamakura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai, "Mixing time
   and simulated annealing for the stochastic cellular automata", arXiv:2007.11287 (v5),
   https://arxiv.org/abs/2007.11287. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11287.Defs

/-!
# Transportation Metric and High-Temperature Mixing for the SCA

Formalization of Section 2 of Fukushima-Kimura, Handa, Kamakura,
Kamijima, Kawamura, and Sakai (`arXiv:2007.11287v5`), establishing the transportation metric
$\rho_{\mathrm{TM}}$ on finite Boolean spin configurations, contraction-based mixing-time bounds,
rapid high-temperature mixing for the stochastic cellular automata (SCA), and exact spin-flip
comparisons against Glauber dynamics.

## Main declarations

* `Papers.arxiv_2007_11287.IsFiniteCoupling`, `Papers.arxiv_2007_11287.expectedHammingCoupling`,
  `Papers.arxiv_2007_11287.transportDist`: finite-state couplings and transportation metric
  $\rho_{\mathrm{TM}}(\mu, \nu) = \inf \mathbb{E}[|D_{X, Y}|]$ (Eq. 2.2).
* `Papers.arxiv_2007_11287.tvDistVec_le_transportDist`,
  `Papers.arxiv_2007_11287.transportDist_triangle`,
  `Papers.arxiv_2007_11287.transportDist_vecMul_le`: total-variation bound, gluing triangle
  inequality, and one-step Markov contraction under $\rho_{\mathrm{TM}}$.
* `Papers.arxiv_2007_11287.maxTvDist_le_pow_mul_card`,
  `Papers.arxiv_2007_11287.mixingTime_le_ceil_div_log`: Proposition 2.1 (`\label{prp:coupling}`,
  Eqs. 2.3–2.4).
* `Papers.arxiv_2007_11287.scaHighTempContractionRate`,
  `Papers.arxiv_2007_11287.scaSingleSiteCoupling`,
  `Papers.arxiv_2007_11287.transportDist_scaMatrix_le`,
  `Papers.arxiv_2007_11287.scaMixingTime_le`: Theorem 2.2 (`\label{thm:mixing}`, Eqs. 2.5–2.12).
* `Papers.arxiv_2007_11287.scaMatrix_eq_prod_flipProb`,
  `Papers.arxiv_2007_11287.binom_subset_expansion`,
  `Papers.arxiv_2007_11287.expectedFlips_glauber`, `Papers.arxiv_2007_11287.expectedFlips_sca`,
  `Papers.arxiv_2007_11287.expectedFlips_glauber_le_sca`: Remark 2.3(ii)–(iii)
  (`\label{rmk:mixing}`, Eqs. 2.13–2.19).

## Source correspondence

`sca.tex` (`arXiv:2007.11287v5`, Section 2):
* Eqs. (2.1)–(2.2): `IsFiniteCoupling`,
  `expectedHammingCoupling`, `transportDist`, `tvDistVec_le_transportDist`,
  `transportDist_triangle`.
* Proposition 2.1 (`\label{prp:coupling}`, Eqs. 2.3–2.4): `maxTvDist_le_pow_mul_card`,
  `mixingTime_le_ceil_div_log`.
* Theorem 2.2 (`\label{thm:mixing}`, Eqs. 2.5–2.12): `abs_tanh_add_sub_tanh_sub_le`,
  `scaHighTempContractionRate`, `scaSingleSiteCoupling`, `transportDist_scaMatrix_le`,
  `scaMixingTime_le`.
* Remark 2.3(ii)–(iii) (`\label{rmk:mixing}`, Eqs. 2.13–2.19): `scaMatrix_eq_prod_flipProb`,
  `binom_subset_expansion`, `expectedFlips_glauber`, `expectedFlips_sca`,
  `expectedFlips_glauber_le_sca`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2007_11287

section TransportationMetric

/-- A joint distribution `M : S → S → ℝ` on a finite state space `S` is a coupling of `μ` and `ν`
when its entries are nonnegative and its row and column marginals equal `μ` and `ν`. -/
def IsFiniteCoupling {S : Type*} [Fintype S] (μ ν : S → ℝ) (M : S → S → ℝ) : Prop :=
  (∀ x y : S, 0 ≤ M x y) ∧ (∀ x : S, ∑ y : S, M x y = μ x) ∧ (∀ y : S, ∑ x : S, M x y = ν y)

lemma isFiniteCoupling_def {S : Type*} [Fintype S] (μ ν : S → ℝ) (M : S → S → ℝ) :
    IsFiniteCoupling μ ν M =
      ((∀ x y : S, 0 ≤ M x y) ∧ (∀ x : S, ∑ y : S, M x y = μ x) ∧
        (∀ y : S, ∑ x : S, M x y = ν y)) := by
  unfold IsFiniteCoupling; rfl

@[simp]
lemma isFiniteCoupling_iff {S : Type*} [Fintype S] {μ ν : S → ℝ} {M : S → S → ℝ} :
    IsFiniteCoupling μ ν M ↔
      (∀ x y : S, 0 ≤ M x y) ∧ (∀ x : S, ∑ y : S, M x y = μ x) ∧
        (∀ y : S, ∑ x : S, M x y = ν y) := by
  unfold IsFiniteCoupling; exact Iff.rfl

lemma IsFiniteCoupling.nonneg {S : Type*} [Fintype S] {μ ν : S → ℝ} {M : S → S → ℝ}
    (hM : IsFiniteCoupling μ ν M) (x y : S) : 0 ≤ M x y :=
  (isFiniteCoupling_iff.mp hM).1 x y

lemma IsFiniteCoupling.row_sum {S : Type*} [Fintype S] {μ ν : S → ℝ} {M : S → S → ℝ}
    (hM : IsFiniteCoupling μ ν M) (x : S) : ∑ y : S, M x y = μ x :=
  (isFiniteCoupling_iff.mp hM).2.1 x

lemma IsFiniteCoupling.col_sum {S : Type*} [Fintype S] {μ ν : S → ℝ} {M : S → S → ℝ}
    (hM : IsFiniteCoupling μ ν M) (y : S) : ∑ x : S, M x y = ν y :=
  (isFiniteCoupling_iff.mp hM).2.2 y

lemma IsFiniteCoupling.comm {S : Type*} [Fintype S] {μ ν : S → ℝ} {M : S → S → ℝ}
    (hM : IsFiniteCoupling μ ν M) : IsFiniteCoupling ν μ (fun y x ↦ M x y) :=
  isFiniteCoupling_iff.mpr ⟨fun y x ↦ hM.nonneg x y, fun y ↦ hM.col_sum y, fun x ↦ hM.row_sum x⟩

lemma isFiniteCoupling_prod {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : IsFiniteCoupling μ ν (fun x y ↦ μ x * ν y) :=
  isFiniteCoupling_iff.mpr ⟨fun x y ↦ mul_nonneg (hμ.nonneg x) (hν.nonneg y),
    fun x ↦ by rw [← mul_sum, hν.sum_eq_one, mul_one],
    fun y ↦ by rw [← sum_mul, hμ.sum_eq_one, one_mul]⟩

lemma isFiniteCoupling_diag {S : Type*} [Fintype S] [DecidableEq S] {μ : S → ℝ}
    (hμ : ∀ x : S, 0 ≤ μ x) : IsFiniteCoupling μ μ (fun x y ↦ if x = y then μ x else 0) :=
  isFiniteCoupling_iff.mpr
    ⟨fun x y ↦ if h : x = y then by simp only [h, ↓reduceIte]; exact hμ y else by simp [h],
      fun x ↦ by simp, fun y ↦ by simp [eq_comm]⟩

/-- Expected Hamming disagreement $\mathbb{E}_M[|D_{X, Y}|]$ under a coupling `M`. -/
def expectedHammingCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (M : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * (hammingDist σ τ : ℝ)

lemma expectedHammingCoupling_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : (V → Bool) → (V → Bool) → ℝ) :
    expectedHammingCoupling M =
      ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * (hammingDist σ τ : ℝ) := by
  unfold expectedHammingCoupling; rfl

lemma expectedHammingCoupling_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {M : (V → Bool) → (V → Bool) → ℝ} (hM : ∀ σ τ, 0 ≤ M σ τ) :
    0 ≤ expectedHammingCoupling M := by
  rw [expectedHammingCoupling_def]
  exact sum_nonneg fun σ _ ↦ sum_nonneg fun τ _ ↦ mul_nonneg (hM σ τ) (Nat.cast_nonneg _)

/-- Transportation metric $\rho_{\mathrm{TM}}(\mu, \nu)$ on `V → Bool` (Eq. 2.2). -/
noncomputable def transportDist {V : Type*} [Fintype V] [DecidableEq V]
    (μ ν : (V → Bool) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ M, IsFiniteCoupling μ ν M ∧ r = expectedHammingCoupling M}

lemma transportDist_def {V : Type*} [Fintype V] [DecidableEq V] (μ ν : (V → Bool) → ℝ) :
    transportDist μ ν =
      sInf {r : ℝ | ∃ M, IsFiniteCoupling μ ν M ∧ r = expectedHammingCoupling M} := by
  unfold transportDist; rfl

lemma transportDist_nonneg {V : Type*} [Fintype V] [DecidableEq V] (μ ν : (V → Bool) → ℝ) :
    0 ≤ transportDist μ ν := by
  rw [transportDist_def]
  exact Real.sInf_nonneg fun _ ⟨_, hM, hr⟩ ↦ hr ▸ expectedHammingCoupling_nonneg hM.nonneg

lemma transportDist_le_expectedHammingCoupling {V : Type*} [Fintype V] [DecidableEq V]
    {μ ν : (V → Bool) → ℝ} {M : (V → Bool) → (V → Bool) → ℝ}
    (hM : IsFiniteCoupling μ ν M) :
    transportDist μ ν ≤ expectedHammingCoupling M := by
  rw [transportDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, hM', hr⟩ ↦ hr ▸ expectedHammingCoupling_nonneg hM'.nonneg⟩
    ⟨M, hM, rfl⟩

/-- Coupling inequality: $\|\mu - \nu\|_{\mathrm{TV}} \le \rho_{\mathrm{TM}}(\mu, \nu)$. -/
theorem tvDistVec_le_transportDist {V : Type*} [Fintype V] [DecidableEq V]
    {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec μ ν ≤ transportDist μ ν := by
  rw [transportDist_def]
  refine le_csInf ⟨expectedHammingCoupling (fun σ τ ↦ μ σ * ν τ),
    ⟨fun σ τ ↦ μ σ * ν τ, isFiniteCoupling_prod hμ hν, rfl⟩⟩ ?_
  rintro _ ⟨M, hM, rfl⟩
  have hpt (σ : V → Bool) :
      |μ σ - ν σ| ≤ (∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ) +
        ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M τ σ := by
    have hμσ : μ σ = M σ σ + ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ := by
      rw [← hM.row_sum σ, ← sum_add_sum_compl {σ}, sum_singleton]
    have hνσ : ν σ = M σ σ + ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M τ σ := by
      rw [← hM.col_sum σ, ← sum_add_sum_compl {σ}, sum_singleton]
    rw [hμσ, hνσ, add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (sum_nonneg fun τ _ ↦ hM.nonneg σ τ),
        abs_of_nonneg (sum_nonneg fun τ _ ↦ hM.nonneg τ σ)])
  have hfilt1 (σ : V → Bool) :
      ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M τ σ = ∑ τ : V → Bool, if τ ≠ σ then M τ σ else 0 := by
    rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hfilt2 (σ : V → Bool) :
      ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ = ∑ τ : V → Bool, if τ ≠ σ then M σ τ else 0 := by
    rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hswap : ∑ σ : V → Bool, ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M τ σ =
      ∑ σ : V → Bool, ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ := by
    simp_rw [hfilt1, hfilt2]
    rw [sum_comm]
    exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ by simp [ne_comm]
  have hoff (σ : V → Bool) :
      ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ ≤
        ∑ τ : V → Bool, M σ τ * (hammingDist σ τ : ℝ) := by
    rw [← sum_add_sum_compl {σ} (f := fun τ ↦ M σ τ * (hammingDist σ τ : ℝ)), sum_singleton,
      hammingDist_self, Nat.cast_zero, mul_zero, zero_add]
    refine sum_le_sum fun τ hτ ↦ le_mul_of_one_le_right (hM.nonneg σ τ)
      (Nat.one_le_cast.mpr (hammingDist_pos.mpr
        (Ne.symm (notMem_singleton.mp (mem_compl.mp hτ)))))
  rw [tvDistVec_apply, expectedHammingCoupling_def]
  have hsum : ∑ σ : V → Bool, |μ σ - ν σ| ≤
      2 * ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * (hammingDist σ τ : ℝ) := by
    calc ∑ σ : V → Bool, |μ σ - ν σ|
        ≤ ∑ σ : V → Bool, ((∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ) +
            ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M τ σ) := sum_le_sum fun σ _ ↦ hpt σ
      _ = 2 * ∑ σ : V → Bool, ∑ τ ∈ ({σ} : Finset (V → Bool))ᶜ, M σ τ := by
          rw [sum_add_distrib, hswap]; ring
      _ ≤ 2 * ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * (hammingDist σ τ : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ hoff σ) (by norm_num)
  linarith

lemma transportDist_self {V : Type*} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : IsProbDist μ) : transportDist μ μ = 0 := by
  refine le_antisymm ?_ (transportDist_nonneg μ μ)
  refine (transportDist_le_expectedHammingCoupling (isFiniteCoupling_diag hμ.nonneg)).trans_eq ?_
  simp only [expectedHammingCoupling_def]
  exact sum_eq_zero fun σ _ ↦ sum_eq_zero fun τ _ ↦ by
    by_cases hστ : σ = τ <;> [subst hστ; skip] <;> simp [*]

lemma transportDist_comm {V : Type*} [Fintype V] [DecidableEq V] (μ ν : (V → Bool) → ℝ) :
    transportDist μ ν = transportDist ν μ := by
  simp only [transportDist_def]
  congr 1; ext r; constructor <;>
    (rintro ⟨M, hM, rfl⟩; refine ⟨fun τ σ ↦ M σ τ, hM.comm, ?_⟩;
      simp only [expectedHammingCoupling_def]; rw [sum_comm];
      exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ by rw [hammingDist_comm])

lemma transportDist_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {μ ν : (V → Bool) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : transportDist μ ν = 0 ↔ μ = ν :=
  ⟨fun h0 ↦ tvDistVec_eq_zero_iff.mp
      (le_antisymm ((tvDistVec_le_transportDist hμ hν).trans_eq h0) (tvDistVec_nonneg μ ν)),
    fun heq ↦ heq ▸ transportDist_self hμ⟩

/-- Gluing lemma for couplings: any two couplings `(μ, ρ)` and `(ρ, ν)` glue to a coupling of
`(μ, ν)` whose expected Hamming distance is at most the sum of the two expected distances. -/
lemma exists_glued_coupling {V : Type*} [Fintype V] [DecidableEq V] {μ ρ ν : (V → Bool) → ℝ}
    {M₁ M₂ : (V → Bool) → (V → Bool) → ℝ}
    (hM₁ : IsFiniteCoupling μ ρ M₁) (hM₂ : IsFiniteCoupling ρ ν M₂) :
    ∃ M, IsFiniteCoupling μ ν M ∧
      expectedHammingCoupling M ≤ expectedHammingCoupling M₁ + expectedHammingCoupling M₂ := by
  let w (σ η τ : V → Bool) : ℝ := if ρ η = 0 then 0 else M₁ σ η * M₂ η τ / ρ η
  have hw_nonneg (σ η τ : V → Bool) : 0 ≤ w σ η τ := by
    dsimp only [w]; split_ifs with h0
    · exact le_rfl
    · have hρpos : 0 < ρ η := lt_of_le_of_ne
        (by rw [← hM₁.col_sum η]; exact sum_nonneg fun σ' _ ↦ hM₁.nonneg σ' η) (Ne.symm h0)
      exact div_nonneg (mul_nonneg (hM₁.nonneg σ η) (hM₂.nonneg η τ)) hρpos.le
  have hM₁_zero {η : V → Bool} (h0 : ρ η = 0) (σ : V → Bool) : M₁ σ η = 0 :=
    (sum_eq_zero_iff_of_nonneg fun σ' _ ↦ hM₁.nonneg σ' η).mp
      ((hM₁.col_sum η).trans h0) σ (mem_univ σ)
  have hM₂_zero {η : V → Bool} (h0 : ρ η = 0) (τ : V → Bool) : M₂ η τ = 0 :=
    (sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hM₂.nonneg η τ').mp
      ((hM₂.row_sum η).trans h0) τ (mem_univ τ)
  have hw_sum_τ (σ η : V → Bool) : ∑ τ : V → Bool, w σ η τ = M₁ σ η := by
    dsimp only [w]; split_ifs with h0
    · rw [hM₁_zero h0 σ, sum_const_zero]
    · simp_rw [mul_div_assoc]; rw [← mul_sum, ← sum_div, hM₂.row_sum η, div_self h0, mul_one]
  have hw_sum_σ (η τ : V → Bool) : ∑ σ : V → Bool, w σ η τ = M₂ η τ := by
    dsimp only [w]; split_ifs with h0
    · rw [hM₂_zero h0 τ, sum_const_zero]
    · simp_rw [← div_mul_eq_mul_div]; rw [← sum_mul, ← sum_div, hM₁.col_sum η, div_self h0, one_mul]
  refine ⟨fun σ τ ↦ ∑ η : V → Bool, w σ η τ, isFiniteCoupling_iff.mpr
    ⟨fun σ τ ↦ sum_nonneg fun η _ ↦ hw_nonneg σ η τ,
      fun σ ↦ by rw [sum_comm]; simp_rw [hw_sum_τ, hM₁.row_sum σ],
      fun τ ↦ by rw [sum_comm]; simp_rw [hw_sum_σ, hM₂.col_sum τ]⟩, ?_⟩
  have h1sum : ∑ σ : V → Bool, ∑ τ : V → Bool, ∑ η : V → Bool,
      w σ η τ * (hammingDist σ η : ℝ) =
      ∑ σ : V → Bool, ∑ η : V → Bool, M₁ σ η * (hammingDist σ η : ℝ) := by
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun η _ ↦ ?_; rw [← sum_mul, hw_sum_τ]
  have h2sum : ∑ σ : V → Bool, ∑ τ : V → Bool, ∑ η : V → Bool,
      w σ η τ * (hammingDist η τ : ℝ) =
      ∑ η : V → Bool, ∑ τ : V → Bool, M₂ η τ * (hammingDist η τ : ℝ) := by
    rw [sum_comm]
    conv_lhs => arg 2; ext τ; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun η _ ↦ sum_congr rfl fun τ _ ↦ ?_
    rw [← sum_mul, hw_sum_σ]
  simp only [expectedHammingCoupling_def, sum_mul]
  calc ∑ σ : V → Bool, ∑ τ : V → Bool, ∑ η : V → Bool, w σ η τ * (hammingDist σ τ : ℝ)
      ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, ∑ η : V → Bool,
          (w σ η τ * (hammingDist σ η : ℝ) + w σ η τ * (hammingDist η τ : ℝ)) :=
        sum_le_sum fun σ _ ↦ sum_le_sum fun τ _ ↦ sum_le_sum fun η _ ↦ by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast hammingDist_triangle σ η τ) (hw_nonneg σ η τ)
    _ = (∑ σ : V → Bool, ∑ η : V → Bool, M₁ σ η * (hammingDist σ η : ℝ)) +
          ∑ η : V → Bool, ∑ τ : V → Bool, M₂ η τ * (hammingDist η τ : ℝ) := by
        simp_rw [sum_add_distrib]; rw [h1sum, h2sum]

/-- Triangle inequality for `transportDist` via coupling gluing (lines 385–388 of `sca.tex`). -/
theorem transportDist_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {μ ρ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hρ : IsProbDist ρ) (hν : IsProbDist ν) :
    transportDist μ ν ≤ transportDist μ ρ + transportDist ρ ν := by
  have h1 : ∀ r₂ ∈ {r : ℝ | ∃ M₂, IsFiniteCoupling ρ ν M₂ ∧ r = expectedHammingCoupling M₂},
      transportDist μ ν - r₂ ≤ transportDist μ ρ := by
    rintro _ ⟨M₂, hM₂, rfl⟩
    rw [transportDist_def]
    refine le_csInf ⟨expectedHammingCoupling (fun σ η ↦ μ σ * ρ η),
      ⟨fun σ η ↦ μ σ * ρ η, isFiniteCoupling_prod hμ hρ, rfl⟩⟩ ?_
    rintro _ ⟨M₁, hM₁, rfl⟩
    obtain ⟨M, hM, hle⟩ := exists_glued_coupling hM₁ hM₂
    have hM_bd := transportDist_le_expectedHammingCoupling hM
    rw [transportDist_def] at hM_bd
    linarith
  have h2 : transportDist μ ν - transportDist μ ρ ≤ transportDist ρ ν := by
    rw [transportDist_def]
    refine le_csInf ⟨expectedHammingCoupling (fun η τ ↦ ρ η * ν τ),
      ⟨fun η τ ↦ ρ η * ν τ, isFiniteCoupling_prod hρ hν, rfl⟩⟩ fun r₂ hr₂ ↦ ?_
    have h1' := h1 r₂ hr₂
    rw [transportDist_def] at h1'
    linarith
  linarith

/-- One-step Markov contraction in `transportDist`. -/
theorem transportDist_vecMul_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ} (hP : IsStochasticMatrix P)
    {r : ℝ} (hr : 0 ≤ r)
    (hcontr : ∀ σ τ : V → Bool, transportDist (P σ) (P τ) ≤ r * (hammingDist σ τ : ℝ))
    {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    transportDist (μ ᵥ* P) (ν ᵥ* P) ≤ r * transportDist μ ν := by
  have hPprob (σ : V → Bool) : IsProbDist (P σ) := ⟨hP.nonneg σ, hP.row_sum σ⟩
  have hstep {M : (V → Bool) → (V → Bool) → ℝ} (hM : IsFiniteCoupling μ ν M) :
      transportDist (μ ᵥ* P) (ν ᵥ* P) ≤ r * expectedHammingCoupling M := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hK (σ τ : V → Bool) : ∃ K, IsFiniteCoupling (P σ) (P τ) K ∧
        expectedHammingCoupling K ≤ transportDist (P σ) (P τ) + δ := by
      have hne : {s : ℝ | ∃ K, IsFiniteCoupling (P σ) (P τ) K ∧
          s = expectedHammingCoupling K}.Nonempty :=
        ⟨expectedHammingCoupling (fun σ' τ' ↦ P σ σ' * P τ τ'),
          ⟨fun σ' τ' ↦ P σ σ' * P τ τ', isFiniteCoupling_prod (hPprob σ) (hPprob τ), rfl⟩⟩
      obtain ⟨s, ⟨K, hK, rfl⟩, hs⟩ := exists_lt_of_csInf_lt hne
        (by rw [← transportDist_def]; exact lt_add_of_pos_right _ hδ)
      exact ⟨K, hK, hs.le⟩
    choose K hK hKbd using hK
    let M' (σ' τ' : V → Bool) : ℝ := ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * K σ τ σ' τ'
    have hM' : IsFiniteCoupling (μ ᵥ* P) (ν ᵥ* P) M' := by
      refine isFiniteCoupling_iff.mpr ⟨fun σ' τ' ↦ sum_nonneg fun σ _ ↦ sum_nonneg fun τ _ ↦
          mul_nonneg (hM.nonneg σ τ) ((hK σ τ).nonneg σ' τ'), fun σ' ↦ ?_, fun τ' ↦ ?_⟩
      · simp only [M', Matrix.vecMul, dotProduct]; rw [sum_comm]
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [sum_comm]; simp_rw [← mul_sum, (hK σ _).row_sum σ', ← sum_mul, hM.row_sum σ]
      · simp only [M', Matrix.vecMul, dotProduct]; rw [sum_comm]
        have hcol : ∑ σ : V → Bool, ∑ σ' : V → Bool, ∑ τ : V → Bool, M σ τ * K σ τ σ' τ' =
            ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * P τ τ' := by
          refine sum_congr rfl fun σ _ ↦ ?_
          rw [sum_comm]; refine sum_congr rfl fun τ _ ↦ ?_; rw [← mul_sum, (hK σ τ).col_sum τ']
        rw [hcol, sum_comm]; simp_rw [← sum_mul, hM.col_sum]
    have hMsum : ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ = 1 := by
      simp_rw [hM.row_sum, hμ.sum_eq_one]
    have hrearr : ∑ σ' : V → Bool, ∑ τ' : V → Bool, ∑ σ : V → Bool, ∑ τ : V → Bool,
        M σ τ * K σ τ σ' τ' * (hammingDist σ' τ' : ℝ) =
        ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * expectedHammingCoupling (K σ τ) := by
      simp_rw [expectedHammingCoupling_def, mul_sum, mul_assoc]
      rw [← Fintype.sum_prod_type']
      have hinner (q : (V → Bool) × (V → Bool)) :
          ∑ σ : V → Bool, ∑ τ : V → Bool,
            M σ τ * (K σ τ q.1 q.2 * (hammingDist q.1 q.2 : ℝ)) =
          ∑ p : (V → Bool) × (V → Bool),
            M p.1 p.2 * (K p.1 p.2 q.1 q.2 * (hammingDist q.1 q.2 : ℝ)) :=
        (Fintype.sum_prod_type' _).symm
      simp_rw [hinner]; rw [sum_comm, ← Fintype.sum_prod_type',
        Fintype.sum_prod_type' (fun (p : (V → Bool) × (V → Bool)) (q : (V → Bool) × (V → Bool)) ↦
          M p.1 p.2 * (K p.1 p.2 q.1 q.2 * (hammingDist q.1 q.2 : ℝ)))]
      rw [← Fintype.sum_prod_type' (fun (σ : V → Bool) (τ : V → Bool) ↦
        ∑ σ' : V → Bool, ∑ τ' : V → Bool,
          M σ τ * (K σ τ σ' τ' * (hammingDist σ' τ' : ℝ)))]
      exact sum_congr rfl fun (p : (V → Bool) × (V → Bool)) _ ↦
        Fintype.sum_prod_type' (fun (σ' : V → Bool) (τ' : V → Bool) ↦
          M p.1 p.2 * (K p.1 p.2 σ' τ' * (hammingDist σ' τ' : ℝ)))
    have hexp : expectedHammingCoupling M' ≤ r * expectedHammingCoupling M + δ := by
      simp only [expectedHammingCoupling_def, M', sum_mul]
      rw [hrearr]
      calc ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * expectedHammingCoupling (K σ τ)
          ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ * (r * (hammingDist σ τ : ℝ) + δ) :=
            sum_le_sum fun σ _ ↦ sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
              ((hKbd σ τ).trans (add_le_add (hcontr σ τ) le_rfl)) (hM.nonneg σ τ)
        _ = r * expectedHammingCoupling M + δ * (∑ σ : V → Bool, ∑ τ : V → Bool, M σ τ) := by
            simp only [expectedHammingCoupling_def]
            simp_rw [mul_add, sum_add_distrib, mul_sum]
            congr 1
            · refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ by ring
            · refine sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ by ring
        _ = r * expectedHammingCoupling M + δ := by rw [hMsum, mul_one]
    exact (transportDist_le_expectedHammingCoupling hM').trans hexp
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simpa using hstep (isFiniteCoupling_prod hμ hν)
  · rw [mul_comm r, ← div_le_iff₀ hrpos, transportDist_def]
    refine le_csInf ⟨expectedHammingCoupling (fun σ τ ↦ μ σ * ν τ),
      ⟨fun σ τ ↦ μ σ * ν τ, isFiniteCoupling_prod hμ hν, rfl⟩⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact (div_le_iff₀ hrpos).mpr ((hstep hM).trans_eq (mul_comm _ _))

end TransportationMetric

section Proposition21

/-- Iterated Markov contraction in `transportDist`. -/
lemma transportDist_vecMul_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ} (hP : IsStochasticMatrix P)
    {r : ℝ} (hr : 0 ≤ r)
    (hcontr : ∀ σ τ : V → Bool, transportDist (P σ) (P τ) ≤ r * (hammingDist σ τ : ℝ))
    (t : ℕ) {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    transportDist (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ r ^ t * transportDist μ ν := by
  induction t with
  | zero => rw [pow_zero, pow_zero, Matrix.vecMul_one, Matrix.vecMul_one, one_mul]
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, pow_succ', mul_assoc]
    exact (transportDist_vecMul_le hP hr hcontr
      ((hP.pow t).vecMul_isProbDist hμ) ((hP.pow t).vecMul_isProbDist hν)).trans
      (mul_le_mul_of_nonneg_left ih hr)

lemma transportDist_le_card {V : Type*} [Fintype V] [DecidableEq V] {μ ν : (V → Bool) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : transportDist μ ν ≤ (Fintype.card V : ℝ) := by
  refine (transportDist_le_expectedHammingCoupling (isFiniteCoupling_prod hμ hν)).trans ?_
  simp only [expectedHammingCoupling_def]
  calc ∑ σ : V → Bool, ∑ τ : V → Bool, μ σ * ν τ * (hammingDist σ τ : ℝ)
      ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, μ σ * ν τ * (Fintype.card V : ℝ) :=
        sum_le_sum fun σ _ ↦ sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr hammingDist_le_card_fintype) (mul_nonneg (hμ.nonneg σ) (hν.nonneg τ))
    _ = (Fintype.card V : ℝ) := by
        simp_rw [mul_right_comm (μ _) (ν _) (Fintype.card V : ℝ), ← mul_sum, hν.sum_eq_one,
          mul_one]
        rw [← sum_mul, hμ.sum_eq_one, one_mul]

/-- Proposition 2.1, Eq. (2.3): exponential decay of worst-case total
variation distance under transportation-metric contraction. -/
theorem maxTvDist_le_pow_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ} (hP : IsStochasticMatrix P)
    {π : (V → Bool) → ℝ} (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcontr : ∀ σ τ : V → Bool, transportDist (P σ) (P τ) ≤ r * (hammingDist σ τ : ℝ))
    (t : ℕ) :
    P.maxTvDist π t ≤ r ^ t * (Fintype.card V : ℝ) := by
  have _ := hr1
  refine Matrix.maxTvDist_le_of_forall (mul_nonneg (pow_nonneg hr0.le t) (Nat.cast_nonneg _))
    fun ν hν ↦ ?_
  have hstat : π ᵥ* P ^ t = π := (isStationaryMeasure_iff _ _).mp (hπ.pow t)
  calc tvDistVec (ν ᵥ* P ^ t) π
      = tvDistVec (ν ᵥ* P ^ t) (π ᵥ* P ^ t) := by rw [hstat]
    _ ≤ transportDist (ν ᵥ* P ^ t) (π ᵥ* P ^ t) :=
        tvDistVec_le_transportDist ((hP.pow t).vecMul_isProbDist hν)
          ((hP.pow t).vecMul_isProbDist hπ_prob)
    _ ≤ r ^ t * transportDist ν π := transportDist_vecMul_pow_le hP hr0.le hcontr t hν hπ_prob
    _ ≤ r ^ t * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (transportDist_le_card hν hπ_prob) (pow_nonneg hr0.le t)

/-- Proposition 2.1, Eq. (2.4): logarithmic mixing-time upper bound. -/
theorem mixingTime_le_ceil_div_log {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ} (hP : IsStochasticMatrix P)
    {π : (V → Bool) → ℝ} (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcontr : ∀ σ τ : V → Bool, transportDist (P σ) (P τ) ≤ r * (hammingDist σ τ : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P.mixingTime π ε ≤
      Nat.ceil ((Real.log (Fintype.card V : ℝ) - Real.log ε) / Real.log (1 / r)) := by
  have _ := hε1
  let t := Nat.ceil ((Real.log (Fintype.card V : ℝ) - Real.log ε) / Real.log (1 / r))
  refine Matrix.mixingTime_le_of_le
    ((maxTvDist_le_pow_mul_card hP hπ hπ_prob hr0 hr1 hcontr t).trans ?_)
  have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogr : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 hr1)
  have hceil : (Real.log (Fintype.card V : ℝ) - Real.log ε) / Real.log (1 / r) ≤ (t : ℝ) :=
    Nat.le_ceil _
  have hlin : (t : ℝ) * Real.log r + Real.log (Fintype.card V : ℝ) ≤ Real.log ε := by
    have h1 := (div_le_iff₀ hlogr).mp hceil
    rw [one_div, Real.log_inv] at h1; linarith
  have hpos : 0 < r ^ t * (Fintype.card V : ℝ) := mul_pos (pow_pos hr0 t) (by positivity)
  rw [← Real.log_le_log_iff hpos hε0, Real.log_mul (pow_pos hr0 t).ne' (by positivity),
    Real.log_pow]
  exact hlin

end Proposition21

section Theorem22

/-- Hyperbolic tangent difference bound $|\tanh(a + b) - \tanh(a - b)| \le 2 \tanh |b|$
(line 491 of `sca.tex`). -/
lemma abs_tanh_add_sub_tanh_sub_le (a b : ℝ) :
    |Real.tanh (a + b) - Real.tanh (a - b)| ≤ 2 * Real.tanh |b| := by
  have hca_pos : 0 < Real.cosh (a + b) := Real.cosh_pos _
  have hcb_pos : 0 < Real.cosh (a - b) := Real.cosh_pos _
  have hnum : Real.sinh (a + b) * Real.cosh (a - b) - Real.cosh (a + b) * Real.sinh (a - b) =
      2 * Real.sinh b * Real.cosh b := by
    have h1 := Real.sinh_sub (a + b) (a - b)
    have h2 : a + b - (a - b) = 2 * b := by ring
    rw [h2, Real.sinh_two_mul] at h1; linarith
  have hden : Real.cosh (a + b) * Real.cosh (a - b) = Real.sinh a ^ 2 + Real.cosh b ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    have hsqa := Real.cosh_sq_sub_sinh_sq a
    have hsqb := Real.cosh_sq_sub_sinh_sq b
    nlinarith
  have hdiff : Real.tanh (a + b) - Real.tanh (a - b) =
      (2 * Real.sinh b * Real.cosh b) / (Real.sinh a ^ 2 + Real.cosh b ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_sub_div _ _ hca_pos.ne' hcb_pos.ne', hnum, hden]
  have hden_ge : Real.cosh b ^ 2 ≤ Real.sinh a ^ 2 + Real.cosh b ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hcb_b_pos : 0 < Real.cosh b := Real.cosh_pos b
  rw [hdiff, abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hcb_b_pos) hden_ge)]
  calc |2 * Real.sinh b * Real.cosh b| / (Real.sinh a ^ 2 + Real.cosh b ^ 2)
      ≤ |2 * Real.sinh b * Real.cosh b| / Real.cosh b ^ 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hcb_b_pos) hden_ge
    _ = 2 * (|Real.sinh b| / Real.cosh b) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hcb_b_pos, sq]
        field_simp [hcb_b_pos.ne']
    _ = 2 * Real.tanh |b| := by
        congr 1
        rcases le_total 0 b with hb | hb
        · have hsb : 0 ≤ Real.sinh b := by
            rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -b ≤ b)]
          rw [abs_of_nonneg hb, abs_of_nonneg hsb, Real.tanh_eq_sinh_div_cosh]
        · have hsb : Real.sinh b ≤ 0 := by
            rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : b ≤ -b)]
          rw [abs_of_nonpos hb, abs_of_nonpos hsb, Real.tanh_neg, neg_div,
            Real.tanh_eq_sinh_div_cosh]

/-- High-temperature contraction rate $r(\beta, J, q)$ in Eq. (2.5). -/
noncomputable def scaHighTempContractionRate {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (q : V → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun x : V ↦
    Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)

lemma scaHighTempContractionRate_def {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (q : V → ℝ) :
    scaHighTempContractionRate β J q =
      univ.sup' univ_nonempty fun x : V ↦
        Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2) := by
  unfold scaHighTempContractionRate; rfl

lemma le_scaHighTempContractionRate {V : Type*} [Fintype V] [Nonempty V]
    (β : ℝ) (J : Matrix V V ℝ) (q : V → ℝ) (x : V) :
    Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2) ≤
      scaHighTempContractionRate β J q := by
  rw [scaHighTempContractionRate_def]
  exact le_sup' (f := fun z : V ↦ Real.tanh (β * q z / 2) + ∑ y : V, Real.tanh (β * |J z y| / 2))
    (mem_univ x)

/-- Single-site SCA flip-up probability $p(\sigma, y)$ in Eq. (2.7). -/
noncomputable def scaSiteFlipUpProb {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) : ℝ :=
  Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) /
    (2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))))

lemma scaSiteFlipUpProb_def {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) :
    scaSiteFlipUpProb β J h q σ y =
      Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) /
        (2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) := by
  unfold scaSiteFlipUpProb; rfl

lemma scaSiteFlipUpProb_nonneg {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) :
    0 ≤ scaSiteFlipUpProb β J h q σ y := by
  rw [scaSiteFlipUpProb_def]
  have hcosh : 0 < 2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) := by
    linarith [Real.cosh_pos ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))]
  exact div_nonneg (Real.exp_nonneg _) hcosh.le

lemma scaSiteFlipUpProb_le_one {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) :
    scaSiteFlipUpProb β J h q σ y ≤ 1 := by
  rw [scaSiteFlipUpProb_def]
  have hcosh : 2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) =
      Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) +
        Real.exp (-((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) := by
    rw [Real.cosh_eq]; field_simp
  rw [hcosh]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) (by positivity)

/-- Tanh representation $p(\sigma, y) = \frac{1 + \tanh(\frac{\beta}{2}(\tilde h_y(\sigma) +
q_y \sigma_y))}{2}$ (Eq. 2.7). -/
lemma scaSiteFlipUpProb_eq_half_one_add_tanh {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) :
    scaSiteFlipUpProb β J h q σ y =
      (1 + Real.tanh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) / 2 := by
  rw [scaSiteFlipUpProb_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set u := (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))
  have hpos : 0 < Real.exp u + Real.exp (-u) := by positivity
  field_simp [hpos.ne']; ring

/-- Comonotone threshold coupling of two Bernoulli probabilities on `Bool`. -/
def bernoulliThresholdPair (p₁ p₂ : ℝ) (b₁ b₂ : Bool) : ℝ :=
  match b₁, b₂ with
  | true, true => min p₁ p₂
  | true, false => max (p₁ - p₂) 0
  | false, true => max (p₂ - p₁) 0
  | false, false => 1 - max p₁ p₂

lemma bernoulliThresholdPair_nonneg {p₁ p₂ : ℝ} (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    (hq₁ : 0 ≤ p₁) (hq₂ : 0 ≤ p₂) (b₁ b₂ : Bool) :
    0 ≤ bernoulliThresholdPair p₁ p₂ b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [bernoulliThresholdPair]
  · exact sub_nonneg.mpr (max_le hp₁ hp₂)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hq₁ hq₂

lemma sum_bernoulliThresholdPair_right (p₁ p₂ : ℝ) (b₁ : Bool) :
    ∑ b₂ : Bool, bernoulliThresholdPair p₁ p₂ b₁ b₂ = if b₁ then p₁ else 1 - p₁ := by
  rw [Fintype.sum_bool]
  cases b₁ <;> simp only [bernoulliThresholdPair, Bool.false_eq_true, ↓reduceIte] <;>
    rcases le_total p₁ p₂ with h | h <;> simp [h]

lemma sum_bernoulliThresholdPair_left (p₁ p₂ : ℝ) (b₂ : Bool) :
    ∑ b₁ : Bool, bernoulliThresholdPair p₁ p₂ b₁ b₂ = if b₂ then p₂ else 1 - p₂ := by
  rw [Fintype.sum_bool]
  cases b₂ <;> simp only [bernoulliThresholdPair, Bool.false_eq_true, ↓reduceIte] <;>
    rcases le_total p₁ p₂ with h | h <;> simp [h]

lemma sum_bernoulliThresholdPair_disagree (p₁ p₂ : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool,
      bernoulliThresholdPair p₁ p₂ b₁ b₂ * (if b₁ ≠ b₂ then (1 : ℝ) else 0) = |p₁ - p₂| := by
  simp only [Fintype.sum_bool, bernoulliThresholdPair]
  rcases le_total p₁ p₂ with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    simp [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]

/-- Explicit single-site uniform-threshold coupling of `scaMatrix β J h q σ` and
`scaMatrix β J h q (isingFlipSite σ x)` (Eq. 2.8). -/
noncomputable def scaSingleSiteCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (x : V)
    (τ₁ τ₂ : V → Bool) : ℝ :=
  ∏ y : V, bernoulliThresholdPair
    (scaSiteFlipUpProb β J h q σ y)
    (scaSiteFlipUpProb β J h q (isingFlipSite σ x) y)
    (τ₁ y) (τ₂ y)

lemma scaSingleSiteCoupling_def {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (x : V)
    (τ₁ τ₂ : V → Bool) :
    scaSingleSiteCoupling β J h q σ x τ₁ τ₂ =
      ∏ y : V, bernoulliThresholdPair
        (scaSiteFlipUpProb β J h q σ y)
        (scaSiteFlipUpProb β J h q (isingFlipSite σ x) y)
        (τ₁ y) (τ₂ y) := by
  unfold scaSingleSiteCoupling; rfl

lemma scaSiteStepProb_eq {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (y : V) (b : Bool) :
    (if b then scaSiteFlipUpProb β J h q σ y else 1 - scaSiteFlipUpProb β J h q σ y) =
      Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) * isingSpin b) /
        (2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) := by
  rw [scaSiteFlipUpProb_def]
  set u := (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))
  have hcosh : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by rw [Real.cosh_eq]; field_simp
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_false, isingSpin_true, mul_one,
    mul_neg_one]
  rw [hcosh]; field_simp [(by positivity : Real.exp u + Real.exp (-u) ≠ 0)]; ring

lemma isFiniteCoupling_scaSingleSiteCoupling {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ) (σ : V → Bool) (x : V) :
    IsFiniteCoupling (scaMatrix β J h q σ) (scaMatrix β J h q (isingFlipSite σ x))
      (scaSingleSiteCoupling β J h q σ x) := by
  refine isFiniteCoupling_iff.mpr ⟨fun τ₁ τ₂ ↦ prod_nonneg fun y _ ↦ bernoulliThresholdPair_nonneg
      (scaSiteFlipUpProb_le_one β J h q σ y)
      (scaSiteFlipUpProb_le_one β J h q (isingFlipSite σ x) y)
      (scaSiteFlipUpProb_nonneg β J h q σ y)
      (scaSiteFlipUpProb_nonneg β J h q (isingFlipSite σ x) y) (τ₁ y) (τ₂ y),
    fun τ₁ ↦ ?_, fun τ₂ ↦ ?_⟩
  · simp only [scaSingleSiteCoupling_def]; rw [← Fintype.prod_sum]
    simp only [sum_bernoulliThresholdPair_right, scaSiteStepProb_eq, scaMatrix_eq_prod hJ]
  · simp only [scaSingleSiteCoupling_def]
    rw [← Fintype.prod_sum (fun y b₁ ↦ bernoulliThresholdPair
      (scaSiteFlipUpProb β J h q σ y)
      (scaSiteFlipUpProb β J h q (isingFlipSite σ x) y) b₁ (τ₂ y))]
    simp only [sum_bernoulliThresholdPair_left, scaSiteStepProb_eq, scaMatrix_eq_prod hJ]

/-- Expected Hamming disagreement of `scaSingleSiteCoupling` (Eq. 2.9). -/
lemma expectedHammingCoupling_scaSingleSiteCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (x : V) :
    expectedHammingCoupling (scaSingleSiteCoupling β J h q σ x) =
      ∑ y : V, |scaSiteFlipUpProb β J h q σ y -
        scaSiteFlipUpProb β J h q (isingFlipSite σ x) y| := by
  let K (y : V) (b₁ b₂ : Bool) : ℝ :=
    bernoulliThresholdPair (scaSiteFlipUpProb β J h q σ y)
      (scaSiteFlipUpProb β J h q (isingFlipSite σ x) y) b₁ b₂
  have hK1 (y : V) : ∑ b₁ : Bool, ∑ b₂ : Bool, K y b₁ b₂ = 1 := by
    simp_rw [K, sum_bernoulliThresholdPair_right, Fintype.sum_bool]; simp
  have hhd (τ₁ τ₂ : V → Bool) :
      (hammingDist τ₁ τ₂ : ℝ) = ∑ y : V, if τ₁ y ≠ τ₂ y then (1 : ℝ) else 0 := by
    dsimp only [hammingDist]
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  have hmul (τ₁ τ₂ : V → Bool) :
      (∏ z : V, K z (τ₁ z) (τ₂ z)) * (∑ y : V, if τ₁ y ≠ τ₂ y then (1 : ℝ) else 0) =
        ∑ y : V, (∏ z : V, K z (τ₁ z) (τ₂ z)) * (if τ₁ y ≠ τ₂ y then (1 : ℝ) else 0) :=
    mul_sum _ _ _
  simp only [expectedHammingCoupling_def, scaSingleSiteCoupling_def]
  change ∑ τ₁ : V → Bool, ∑ τ₂ : V → Bool,
    (∏ z : V, K z (τ₁ z) (τ₂ z)) * (hammingDist τ₁ τ₂ : ℝ) = _
  simp_rw [hhd, hmul]
  conv_lhs => enter [2, τ₁]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have hpair : ∑ τ₁ : V → Bool, ∑ τ₂ : V → Bool,
      (∏ z : V, K z (τ₁ z) (τ₂ z)) * (if τ₁ y ≠ τ₂ y then (1 : ℝ) else 0) =
      ∑ p : V → Bool × Bool, ∏ z : V,
        (if z = y then K z (p z).1 (p z).2 * (if (p z).1 ≠ (p z).2 then (1 : ℝ) else 0)
        else K z (p z).1 (p z).2) := by
    let e : (V → Bool × Bool) ≃ (V → Bool) × (V → Bool) :=
      ⟨fun p ↦ (fun z ↦ (p z).1, fun z ↦ (p z).2), fun q z ↦ (q.1 z, q.2 z),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk]
    rw [← mul_prod_erase univ (fun z ↦ if z = y then K z (p z).1 (p z).2 *
        (if (p z).1 ≠ (p z).2 then (1 : ℝ) else 0) else K z (p z).1 (p z).2) (mem_univ y),
      ← mul_prod_erase univ (fun z ↦ K z (p z).1 (p z).2) (mem_univ y)]
    simp only [↓reduceIte]
    have hrest : ∏ z ∈ univ.erase y, (if z = y then K z (p z).1 (p z).2 *
        (if (p z).1 ≠ (p z).2 then (1 : ℝ) else 0) else K z (p z).1 (p z).2) =
        ∏ z ∈ univ.erase y, K z (p z).1 (p z).2 :=
      prod_congr rfl fun z hz ↦ by simp [(mem_erase.mp hz).1]
    rw [hrest]; ring
  rw [hpair, ← Fintype.prod_sum (fun (z : V) (b : Bool × Bool) ↦
    if z = y then K z b.1 b.2 * (if b.1 ≠ b.2 then (1 : ℝ) else 0) else K z b.1 b.2),
    prod_eq_single y]
  · simp only [↓reduceIte, Fintype.sum_prod_type]; exact sum_bernoulliThresholdPair_disagree _ _
  · intro z _ hzy; simp only [hzy, ↓reduceIte, Fintype.sum_prod_type]; exact hK1 z
  · intro hy; exact (hy (mem_univ y)).elim

/-- Single-site contraction bound for the SCA transition kernel (Eq. 2.12). -/
theorem transportDist_scaMatrix_isingFlipSite_le {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {J : Matrix V V ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (h : V → ℝ) {q : V → ℝ} (hq : ∀ x : V, 0 ≤ q x)
    (σ : V → Bool) (x : V) :
    transportDist (scaMatrix β J h q σ) (scaMatrix β J h q (isingFlipSite σ x)) ≤
      scaHighTempContractionRate β J q := by
  refine (transportDist_le_expectedHammingCoupling
    (isFiniteCoupling_scaSingleSiteCoupling hJ β h q σ x)).trans ?_
  rw [expectedHammingCoupling_scaSingleSiteCoupling]
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hx_term : |scaSiteFlipUpProb β J h q σ x -
      scaSiteFlipUpProb β J h q (isingFlipSite σ x) x| ≤ Real.tanh (β * q x / 2) := by
    rw [scaSiteFlipUpProb_eq_half_one_add_tanh, scaSiteFlipUpProb_eq_half_one_add_tanh,
      cavityField_isingFlipSite_self hdiag h σ x, isingFlipSite_same, isingSpin_not]
    set a := (β / 2) * cavityField J h σ x
    set b := (β / 2) * q x * isingSpin (σ x)
    have h1 : (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) = a + b := by ring
    have h2 : (β / 2) * (cavityField J h σ x + q x * -isingSpin (σ x)) = a - b := by ring
    have habs : |b| = β * q x / 2 := by
      simp only [b, abs_mul, abs_isingSpin, mul_one,
        abs_of_nonneg (mul_nonneg (div_nonneg hβ zero_le_two) (hq x))]; ring
    rw [h1, h2]
    calc |(1 + Real.tanh (a + b)) / 2 - (1 + Real.tanh (a - b)) / 2|
        = (1 / 2 : ℝ) * |Real.tanh (a + b) - Real.tanh (a - b)| := by
          rw [show (1 + Real.tanh (a + b)) / 2 - (1 + Real.tanh (a - b)) / 2 =
            (1 / 2 : ℝ) * (Real.tanh (a + b) - Real.tanh (a - b)) by ring,
            abs_mul, abs_of_pos hhalf_pos]
      _ ≤ (1 / 2 : ℝ) * (2 * Real.tanh |b|) :=
          mul_le_mul_of_nonneg_left (abs_tanh_add_sub_tanh_sub_le a b) hhalf_pos.le
      _ = Real.tanh (β * q x / 2) := by rw [habs]; ring
  have hy_term {y : V} (hy : y ≠ x) :
      |scaSiteFlipUpProb β J h q σ y - scaSiteFlipUpProb β J h q (isingFlipSite σ x) y| ≤
        Real.tanh (β * |J x y| / 2) := by
    rw [scaSiteFlipUpProb_eq_half_one_add_tanh, scaSiteFlipUpProb_eq_half_one_add_tanh,
      cavityField_isingFlipSite_of_ne hJ h σ hy, isingFlipSite_ne σ hy]
    set a := (β / 2) * (cavityField J h σ y - J x y * isingSpin (σ x) + q y * isingSpin (σ y))
    set b := (β / 2) * J x y * isingSpin (σ x)
    have h1 : (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) = a + b := by ring
    have h2 : (β / 2) * (cavityField J h σ y - 2 * J x y * isingSpin (σ x) +
        q y * isingSpin (σ y)) = a - b := by ring
    have habs : |b| = β * |J x y| / 2 := by
      simp only [b, abs_mul, abs_isingSpin, mul_one,
        abs_of_nonneg (div_nonneg hβ zero_le_two)]; ring
    rw [h1, h2]
    calc |(1 + Real.tanh (a + b)) / 2 - (1 + Real.tanh (a - b)) / 2|
        = (1 / 2 : ℝ) * |Real.tanh (a + b) - Real.tanh (a - b)| := by
          rw [show (1 + Real.tanh (a + b)) / 2 - (1 + Real.tanh (a - b)) / 2 =
            (1 / 2 : ℝ) * (Real.tanh (a + b) - Real.tanh (a - b)) by ring,
            abs_mul, abs_of_pos hhalf_pos]
      _ ≤ (1 / 2 : ℝ) * (2 * Real.tanh |b|) :=
          mul_le_mul_of_nonneg_left (abs_tanh_add_sub_tanh_sub_le a b) hhalf_pos.le
      _ = Real.tanh (β * |J x y| / 2) := by rw [habs]; ring
  rw [← sum_add_sum_compl {x}, sum_singleton]
  have hsum_y : ∑ y : V, Real.tanh (β * |J x y| / 2) =
      ∑ y ∈ ({x} : Finset V)ᶜ, Real.tanh (β * |J x y| / 2) := by
    rw [← sum_add_sum_compl {x}, sum_singleton, hdiag x, abs_zero, mul_zero, zero_div,
      Real.tanh_zero, zero_add]
  calc |scaSiteFlipUpProb β J h q σ x - scaSiteFlipUpProb β J h q (isingFlipSite σ x) x| +
        ∑ y ∈ ({x} : Finset V)ᶜ,
          |scaSiteFlipUpProb β J h q σ y - scaSiteFlipUpProb β J h q (isingFlipSite σ x) y|
      ≤ Real.tanh (β * q x / 2) + ∑ y ∈ ({x} : Finset V)ᶜ, Real.tanh (β * |J x y| / 2) :=
        add_le_add hx_term (sum_le_sum fun y hy ↦
          hy_term (notMem_singleton.mp (mem_compl.mp hy)))
    _ = Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2) := by rw [hsum_y]
    _ ≤ scaHighTempContractionRate β J q := le_scaHighTempContractionRate β J q x

/-- Global transportation-metric contraction for `scaMatrix` across arbitrary configurations
(Theorem 2.2, first claim). -/
theorem transportDist_scaMatrix_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (h : V → ℝ) {q : V → ℝ} (hq : ∀ x : V, 0 ≤ q x)
    (σ τ : V → Bool) :
    transportDist (scaMatrix β J h q σ) (scaMatrix β J h q τ) ≤
      scaHighTempContractionRate β J q * (hammingDist σ τ : ℝ) := by
  have hP := isStochasticMatrix_scaMatrix β J h q
  have hPprob (η : V → Bool) : IsProbDist (scaMatrix β J h q η) := ⟨hP.nonneg η, hP.row_sum η⟩
  have hpath : ∀ (l : List V) (σ₀ : V → Bool),
      transportDist (scaMatrix β J h q σ₀) (scaMatrix β J h q (l.foldl isingFlipSite σ₀)) ≤
        scaHighTempContractionRate β J q * (l.length : ℝ) := by
    intro l
    induction l with
    | nil => intro σ₀; simp [transportDist_self (hPprob σ₀)]
    | cons x xs ih =>
      intro σ₀
      rw [List.foldl_cons, List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm]
      exact (transportDist_triangle (hPprob σ₀) (hPprob (isingFlipSite σ₀ x))
        (hPprob (xs.foldl isingFlipSite (isingFlipSite σ₀ x)))).trans
        (add_le_add (transportDist_scaMatrix_isingFlipSite_le hJ hdiag hβ h hq σ₀ x)
          (ih (isingFlipSite σ₀ x)))
  obtain ⟨p, hp⟩ := exists_isingFlipSite_path σ τ
  simpa [hp] using hpath (List.ofFn p) σ

/-- Theorem 2.2: $O(\log |V|)$ high-temperature mixing-time upper bound for
the stochastic cellular automata. -/
theorem scaMixingTime_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (h : V → ℝ) {q : V → ℝ} (hq : ∀ x : V, 0 ≤ q x)
    (hr0 : 0 < scaHighTempContractionRate β J q) (hr1 : scaHighTempContractionRate β J q < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (scaMatrix β J h q).mixingTime (scaEquilibrium β J h q) ε ≤
      Nat.ceil ((Real.log (Fintype.card V : ℝ) - Real.log ε) /
        Real.log (1 / scaHighTempContractionRate β J q)) :=
  mixingTime_le_ceil_div_log (isStochasticMatrix_scaMatrix β J h q)
    (isStationaryMeasure_scaMatrix hJ β h q) (isProbDist_scaEquilibrium β J h q)
    hr0 hr1 (transportDist_scaMatrix_le hJ hdiag hβ h hq) hε0 hε1

end Theorem22

section Remark23

private lemma two_mul_cosh_mul_isingSpin (w : ℝ) (b : Bool) :
    2 * Real.cosh (w * isingSpin b) = Real.exp w + Real.exp (-w) := by
  cases b <;> simp only [isingSpin_false, isingSpin_true, mul_one, mul_neg_one, Real.cosh_neg]
  · rw [Real.cosh_eq]; field_simp
  · rw [Real.cosh_eq]; field_simp

private lemma exp_neg_div_two_cosh_spin (w : ℝ) (b : Bool) :
    Real.exp (-w) / (2 * Real.cosh (w * isingSpin b)) = 1 / (Real.exp (2 * w) + 1) := by
  rw [two_mul_cosh_mul_isingSpin, div_eq_div_iff (by positivity) (by positivity)]
  have hexp : Real.exp (-w) * Real.exp (2 * w) = Real.exp w := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-w) * (Real.exp (2 * w) + 1)
      = Real.exp (-w) * Real.exp (2 * w) + Real.exp (-w) := by ring
    _ = 1 * (Real.exp w + Real.exp (-w)) := by rw [hexp]; ring

/-- Effective per-site flip scale $\varepsilon_x(\sigma)$ in Eq. (2.14). -/
noncomputable def scaEffectiveFlipScale {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h q : V → ℝ) (σ : V → Bool) (x : V) : ℝ :=
  Real.exp (-(β / 2) * q x) * Real.cosh ((β / 2) * cavityField J h σ x) /
    Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)))

/-- Zero-pinning single-site flip probability $p_x(\sigma)$ in Eq. (2.14). -/
noncomputable def scaZeroPinFlipProb {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) : ℝ :=
  Real.exp (-(β / 2) * cavityField J h σ x * isingSpin (σ x)) /
    (2 * Real.cosh ((β / 2) * cavityField J h σ x))

/-- Remark 2.3(ii), Eq. (2.15) (line 541 of `sca.tex`): exact factorization of
$P_{\beta, q}^{\mathrm{SCA}}(\sigma, \tau)$ over the disagreement set $D_{\sigma, \tau}$. -/
theorem scaMatrix_eq_prod_flipProb {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ) (σ τ : V → Bool) :
    scaMatrix β J h q σ τ =
      (∏ x ∈ univ.filter (fun x ↦ σ x ≠ τ x),
        scaEffectiveFlipScale β J h q σ x * scaZeroPinFlipProb β J h σ x) *
      (∏ y ∈ (univ.filter (fun x ↦ σ x ≠ τ x))ᶜ,
        (1 - scaEffectiveFlipScale β J h q σ y * scaZeroPinFlipProb β J h σ y)) := by
  rw [scaMatrix_eq_prod hJ, ← prod_mul_prod_compl (univ.filter (fun x ↦ σ x ≠ τ x))]
  congr 1
  · refine prod_congr rfl fun x hx ↦ ?_
    have hne : σ x ≠ τ x := (mem_filter.mp hx).2
    have hspin : isingSpin (τ x) = -isingSpin (σ x) := by
      cases h1 : σ x <;> cases h2 : τ x <;> simp_all
    have hsq : isingSpin (σ x) * isingSpin (σ x) = 1 := by
      simpa [sq] using isingSpin_sq (σ x)
    have hexp_eq :
        (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin (τ x) =
          -(β / 2) * q x + -(β / 2) * cavityField J h σ x * isingSpin (σ x) := by
      rw [hspin]; linear_combination (-(β / 2) * q x) * hsq
    simp only [scaEffectiveFlipScale, scaZeroPinFlipProb]
    have hca : Real.cosh ((β / 2) * cavityField J h σ x) ≠ 0 := (Real.cosh_pos _).ne'
    have hcb : Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))) ≠ 0 :=
      (Real.cosh_pos _).ne'
    rw [hexp_eq, Real.exp_add]; field_simp [hca, hcb]
  · refine prod_congr rfl fun y hy ↦ ?_
    have heq : σ y = τ y := by simpa using hy
    have hsq : isingSpin (σ y) * isingSpin (σ y) = 1 := by
      simpa [sq] using isingSpin_sq (σ y)
    set w := (β / 2) * (cavityField J h σ y * isingSpin (σ y) + q y)
    have harg : (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) =
        w * isingSpin (σ y) := by
      calc (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))
          = (β / 2) * (cavityField J h σ y * (isingSpin (σ y) * isingSpin (σ y)) +
              q y * isingSpin (σ y)) := by rw [hsq, mul_one]
        _ = w * isingSpin (σ y) := by simp only [w]; ring
    have hexp_eq :
        (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) * isingSpin (τ y) = w := by
      rw [← heq]
      calc (β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) * isingSpin (σ y)
          = (β / 2) * (cavityField J h σ y * isingSpin (σ y) +
              q y * (isingSpin (σ y) * isingSpin (σ y))) := by ring
        _ = w := by simp only [w]; rw [hsq, mul_one]
    simp only [scaEffectiveFlipScale, scaZeroPinFlipProb]
    have hca : Real.cosh ((β / 2) * cavityField J h σ y) ≠ 0 := (Real.cosh_pos _).ne'
    have hcb : Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) ≠ 0 :=
      (Real.cosh_pos _).ne'
    have hexp_neg : -(β / 2) * q y + -(β / 2) * cavityField J h σ y * isingSpin (σ y) = -w := by
      simp only [w]; ring
    have hprod_simp :
        (Real.exp (-(β / 2) * q y) * Real.cosh ((β / 2) * cavityField J h σ y) /
          Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) *
        (Real.exp (-(β / 2) * cavityField J h σ y * isingSpin (σ y)) /
          (2 * Real.cosh ((β / 2) * cavityField J h σ y))) =
        Real.exp (-w) /
          (2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))) := by
      rw [← hexp_neg, Real.exp_add]; field_simp [hca, hcb]
    rw [hexp_eq, hprod_simp, harg, two_mul_cosh_mul_isingSpin,
      div_eq_iff (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    ring

/-- Remark 2.3(ii), Eq. (2.16) (line 549 of `sca.tex`): binomial subset expansion identity. -/
theorem binom_subset_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset V) (ε : ℝ) (p : V → ℝ) :
    (∏ x ∈ D, (ε * p x)) * (∏ y ∈ Dᶜ, ((1 - ε) + ε * (1 - p y))) =
      ∑ S ∈ univ.filter (fun S : Finset V ↦ D ⊆ S),
        ε ^ S.card * (1 - ε) ^ Sᶜ.card * (∏ x ∈ D, p x) * (∏ y ∈ S \ D, (1 - p y)) := by
  have hprod : ∏ y ∈ Dᶜ, ((1 - ε) + ε * (1 - p y)) =
      ∑ T ∈ Dᶜ.powerset, (∏ y ∈ T, (ε * (1 - p y))) * (∏ y ∈ Dᶜ \ T, (1 - ε)) := by
    rw [← prod_add (fun y ↦ ε * (1 - p y)) (fun _ ↦ 1 - ε) Dᶜ]
    exact prod_congr rfl fun y _ ↦ add_comm _ _
  rw [hprod, mul_sum]
  refine sum_bij (fun T _ ↦ D ∪ T) ?_ ?_ ?_ ?_
  · intro T _; exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : (D ∪ T₁) \ D = T₁ := union_sdiff_cancel_left
      (disjoint_left.mpr fun x hxD hxT ↦ (mem_compl.mp (mem_powerset.mp hT₁ hxT)) hxD)
    have h2 : (D ∪ T₂) \ D = T₂ := union_sdiff_cancel_left
      (disjoint_left.mpr fun x hxD hxT ↦ (mem_compl.mp (mem_powerset.mp hT₂ hxT)) hxD)
    rw [← h1, ← h2, heq]
  · intro S hS
    exact ⟨S \ D, mem_powerset.mpr fun x hx ↦ mem_compl.mpr fun hxD ↦ (mem_sdiff.mp hx).2 hxD,
      union_sdiff_of_subset (mem_filter.mp hS).2⟩
  · intro T hT
    have hdisj : Disjoint D T := disjoint_left.mpr fun x hxD hxT ↦
      (mem_compl.mp (mem_powerset.mp hT hxT)) hxD
    have hcompl : (D ∪ T)ᶜ = Dᶜ \ T := by ext x; simp
    rw [union_sdiff_cancel_left hdisj, hcompl, card_union_of_disjoint hdisj, pow_add,
      prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_const]
    ring

/-- Expected number of spin-flips per update $E^*[|D_{\sigma, X}|]$ for a transition kernel `P`. -/
def expectedFlips {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix (V → Bool) (V → Bool) ℝ) (σ : V → Bool) : ℝ :=
  ∑ τ : V → Bool, (hammingDist σ τ : ℝ) * P σ τ

lemma expectedFlips_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix (V → Bool) (V → Bool) ℝ) (σ : V → Bool) :
    expectedFlips P σ = ∑ τ : V → Bool, (hammingDist σ τ : ℝ) * P σ τ := by
  unfold expectedFlips; rfl

/-- Remark 2.3(iii), Eq. (2.17) (line 576 of `sca.tex`): exact expected number of spin-flips
per step for Glauber dynamics. -/
theorem expectedFlips_glauber {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0) (β : ℝ) (h : V → ℝ) (σ : V → Bool) :
    expectedFlips (glauberMatrix β J h) σ =
      (1 / (Fintype.card V : ℝ)) *
        ∑ x : V, 1 / (Real.exp (2 * β * cavityField J h σ x * isingSpin (σ x)) + 1) := by
  let flips : Finset (V → Bool) := univ.image (isingFlipSite σ)
  have hnotmem : σ ∉ flips := by
    simp only [flips, mem_image, mem_univ, true_and, not_exists]
    exact fun x ↦ isingFlipSite_ne_self σ x
  rw [expectedFlips_def, ← sum_add_sum_compl (insert σ flips)]
  have hcompl : ∑ τ ∈ (insert σ flips)ᶜ, (hammingDist σ τ : ℝ) * glauberMatrix β J h σ τ = 0 :=
    sum_eq_zero fun τ hτ ↦ by
      simp only [mem_compl, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists,
        flips] at hτ
      rw [glauberMatrix_eq_zero_of_ne β J h hτ.1 fun x hx ↦ hτ.2 x hx.symm, mul_zero]
  rw [hcompl, add_zero, sum_insert hnotmem, hammingDist_self, Nat.cast_zero, zero_mul, zero_add,
    sum_image (fun x _ y _ hxy ↦ isingFlipSite_injective_site hxy), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hammingDist_isingFlipSite_self, Nat.cast_one, one_mul,
    glauberMatrix_flip_eq_cosh hJ hdiag β h σ x]
  congr 1
  set u := β * cavityField J h σ x * isingSpin (σ x)
  have hsq : isingSpin (σ x) * isingSpin (σ x) = 1 := by simpa [sq] using isingSpin_sq (σ x)
  have harg : β * cavityField J h σ x = u * isingSpin (σ x) := by
    calc β * cavityField J h σ x
        = β * cavityField J h σ x * (isingSpin (σ x) * isingSpin (σ x)) := by rw [hsq, mul_one]
      _ = u * isingSpin (σ x) := by simp only [u]; ring
  have hneg : -β * cavityField J h σ x * isingSpin (σ x) = -u := by simp only [u]; ring
  have h2u : 2 * β * cavityField J h σ x * isingSpin (σ x) = 2 * u := by simp only [u]; ring
  rw [hneg, h2u, harg]
  exact exp_neg_div_two_cosh_spin u (σ x)

/-- Remark 2.3(iii), Eq. (2.18) (line 585 of `sca.tex`): exact expected number of spin-flips
per step for the SCA. -/
theorem expectedFlips_sca {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
    (hJ : J.IsSymm) (β : ℝ) (h q : V → ℝ) (σ : V → Bool) :
    expectedFlips (scaMatrix β J h q) σ =
      ∑ x : V, 1 / (Real.exp (β * (cavityField J h σ x * isingSpin (σ x) + q x)) + 1) := by
  let f (y : V) (b : Bool) : ℝ :=
    Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) * isingSpin b) /
      (2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))))
  have hf1 (y : V) : ∑ b : Bool, f y b = 1 := by
    rw [Fintype.sum_bool, ← add_div]
    have hcosh : Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) *
        isingSpin true) +
        Real.exp ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)) * isingSpin false) =
        2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) := by
      simp only [isingSpin_false, isingSpin_true, mul_one, mul_neg_one, Real.cosh_eq]; field_simp
    have hcosh_pos :
        0 < 2 * Real.cosh ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y))) := by
      linarith [Real.cosh_pos ((β / 2) * (cavityField J h σ y + q y * isingSpin (σ y)))]
    rw [hcosh]; exact div_self hcosh_pos.ne'
  have hhd (τ : V → Bool) :
      (hammingDist σ τ : ℝ) = ∑ x : V, if σ x ≠ τ x then (1 : ℝ) else 0 := by
    simp only [hammingDist, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [expectedFlips_def, scaMatrix_eq_prod hJ, hhd, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have hsite : ∑ τ : V → Bool, (if σ x ≠ τ x then (1 : ℝ) else 0) * (∏ y : V, f y (τ y)) =
      ∑ τ : V → Bool, ∏ y : V,
        (if y = x then (if σ y ≠ τ y then (1 : ℝ) else 0) * f y (τ y) else f y (τ y)) := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← mul_prod_erase univ (fun y ↦ if y = x then (if σ y ≠ τ y then (1 : ℝ) else 0) * f y (τ y)
        else f y (τ y)) (mem_univ x),
      ← mul_prod_erase univ (fun y ↦ f y (τ y)) (mem_univ x)]
    simp only [↓reduceIte]
    have hrest : ∏ y ∈ univ.erase x,
        (if y = x then (if σ y ≠ τ y then (1 : ℝ) else 0) * f y (τ y) else f y (τ y)) =
        ∏ y ∈ univ.erase x, f y (τ y) :=
      prod_congr rfl fun y hy ↦ by simp [(mem_erase.mp hy).1]
    rw [hrest]; ring
  rw [hsite, ← Fintype.prod_sum (fun y b ↦
      if y = x then (if σ y ≠ b then (1 : ℝ) else 0) * f y b else f y b), prod_eq_single x]
  · simp only [↓reduceIte, Fintype.sum_bool, f]
    have hsq : isingSpin (σ x) * isingSpin (σ x) = 1 := by simpa [sq] using isingSpin_sq (σ x)
    set w := (β / 2) * (cavityField J h σ x * isingSpin (σ x) + q x)
    have harg : (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) =
        w * isingSpin (σ x) := by
      calc (β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))
          = (β / 2) * (cavityField J h σ x * (isingSpin (σ x) * isingSpin (σ x)) +
              q x * isingSpin (σ x)) := by rw [hsq, mul_one]
        _ = w * isingSpin (σ x) := by simp only [w]; ring
    have hflip_val :
        (if σ x ≠ true then (1 : ℝ) else 0) *
          (Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin true) /
            (2 * Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))))) +
        (if σ x ≠ false then (1 : ℝ) else 0) *
          (Real.exp ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x)) * isingSpin false) /
            (2 * Real.cosh ((β / 2) * (cavityField J h σ x + q x * isingSpin (σ x))))) =
        Real.exp (-w) / (2 * Real.cosh (w * isingSpin (σ x))) := by
      rw [harg]
      cases hσx : σ x <;> simp
    rw [hflip_val, show β * (cavityField J h σ x * isingSpin (σ x) + q x) = 2 * w by
      simp only [w]; ring]
    exact exp_neg_div_two_cosh_spin w (σ x)
  · intro y _ hyx; simp only [hyx, ↓reduceIte]; exact hf1 y
  · intro hx; exact (hx (mem_univ x)).elim

/-- Remark 2.3(iii), Eq. (2.19) (`\label{eq:moreflipscond}`, line 596 of `sca.tex`): at
sufficiently high temperature, the SCA flips at least as many spins per step on average as
Glauber dynamics. -/
theorem expectedFlips_glauber_le_sca {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : J.IsSymm) (hdiag : ∀ x : V, J x x = 0)
    {β : ℝ} (hβ : 0 ≤ β) (h q : V → ℝ)
    (hcond : ∀ x : V,
      (β / 2) * (q x + |h x| + ∑ y : V, |J x y|) ≤
        Real.log (Real.sqrt (Fintype.card V : ℝ)))
    (σ : V → Bool) :
    expectedFlips (glauberMatrix β J h) σ ≤ expectedFlips (scaMatrix β J h q) σ := by
  rw [expectedFlips_glauber hJ hdiag β h σ, expectedFlips_sca hJ β h q σ, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hcav : |cavityField J h σ x * isingSpin (σ x)| ≤ |h x| + ∑ y : V, |J x y| := by
    rw [abs_mul, abs_isingSpin, mul_one, cavityField_apply]
    calc |∑ y : V, J x y * isingSpin (σ y) + h x|
        ≤ |∑ y : V, J x y * isingSpin (σ y)| + |h x| := abs_add_le _ _
      _ ≤ (∑ y : V, |J x y * isingSpin (σ y)|) + |h x| :=
          add_le_add (abs_sum_le_sum_abs _ _) le_rfl
      _ = |h x| + ∑ y : V, |J x y| := by
          simp_rw [abs_mul, abs_isingSpin, mul_one]; ring
  have hneg_cav : -(cavityField J h σ x * isingSpin (σ x)) ≤ |h x| + ∑ y : V, |J x y| :=
    (neg_le_abs _).trans hcav
  have hsq : Real.sqrt (Fintype.card V : ℝ) ^ (2 : ℕ) = (Fintype.card V : ℝ) :=
    Real.sq_sqrt hcard_pos.le
  have hlog_sq : 2 * Real.log (Real.sqrt (Fintype.card V : ℝ)) =
      Real.log (Fintype.card V : ℝ) := by
    rw [← hsq, Real.log_pow]; norm_num
  have hexp_ratio :
      Real.exp (β * (q x - cavityField J h σ x * isingSpin (σ x))) ≤ (Fintype.card V : ℝ) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hcard_pos, Real.log_exp, ← hlog_sq]
    calc β * (q x - cavityField J h σ x * isingSpin (σ x))
        ≤ β * (q x + |h x| + ∑ y : V, |J x y|) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ
      _ = 2 * ((β / 2) * (q x + |h x| + ∑ y : V, |J x y|)) := by ring
      _ ≤ 2 * Real.log (Real.sqrt (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcond x) (by norm_num)
  have hexp_cmp :
      Real.exp (β * (cavityField J h σ x * isingSpin (σ x) + q x)) ≤
        (Fintype.card V : ℝ) * Real.exp (2 * β * cavityField J h σ x * isingSpin (σ x)) := by
    have hsplit : β * (cavityField J h σ x * isingSpin (σ x) + q x) =
        β * (q x - cavityField J h σ x * isingSpin (σ x)) +
          2 * β * cavityField J h σ x * isingSpin (σ x) := by ring
    rw [hsplit, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hexp_ratio (Real.exp_nonneg _)
  have hden_le :
      Real.exp (β * (cavityField J h σ x * isingSpin (σ x) + q x)) + 1 ≤
        (Fintype.card V : ℝ) *
          (Real.exp (2 * β * cavityField J h σ x * isingSpin (σ x)) + 1) := by
    linarith
  have hpos1 : 0 < Real.exp (β * (cavityField J h σ x * isingSpin (σ x) + q x)) + 1 := by
    positivity
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le hpos1 hden_le

end Remark23

end Papers.arxiv_2007_11287
