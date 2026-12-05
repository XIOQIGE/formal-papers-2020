module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11071.Preliminaries
public import Papers.arxiv_2012_11071.Noise

/-!
# Proportional Feedback Impulse Cycle Stabilization: Multiplicative Perturbations

This module formalizes Section 3 of E. Braverman, J. Diblík, A. Rodkina, and
Z. Šmarda, *Stabilization of cycles for difference equations with a noisy PF control*
(`arXiv:2012.11071v1`), analyzing proportional feedback control applied at every $k$-th step in the
presence of bounded multiplicative stochastic perturbations:
$$
  x_{n+1} =
  \begin{cases}
    f((\nu + \ell \chi_{n+1}) x_n), & k \mid n, \\
    f(x_n), & k \nmid n.
  \end{cases}
$$

We first establish forward invariance of $(y_1 - \varepsilon, y_2 + \varepsilon)$ for the
deterministic variable-intensity $k$-step skeleton and impulsive orbit under
`IsPFSlopeMap` alone, and prove uniform-in-sequence global absorption from any $x_0 > 0$
under strict positivity of $f$ on $(0, \infty)$. Passing to `multPFOrbit`, we establish
nonrandom finite-time entry into an $\varepsilon$-neighborhood of the blurred $k$-cycle
$[f^j(\underline{y}), f^j(\overline{y})]$, almost-sure eventual boundedness and `liminf`/`limsup`
stabilization bounds, and small-noise convergence toward $\{f^j(\hat{x})\}_{j=1}^k$, under both
`IsPFDensityNoise` and `IsPFUpperChargedNoise`. Finally, we
formalize the truncated-logistic counterexample demonstrating necessity of strict positivity on
$(0, \infty)$ for global absorption from arbitrary $x_0 > 0$, alongside a concrete joint
non-vacuity witness.

## Main declarations

- `multPFOrbit`: stochastic proportional feedback trajectory with multiplicative noise
  applied when $k \mid n$, and its reduction to `varPFOrbit` and `varPFSkeleton`.
- `multLowerBound`, `multUpperBound`: cycle-endpoint preimages
  $\underline{y} = \Psi_k^{-1}(\nu - \ell)$ and $\overline{y} = \Psi_k^{-1}(\nu + \ell)$ satisfying
  $0 < \underline{y} < \overline{y} < b_k$.
- `varPFSkeleton_mem_Ioo_of_mem_Ioo`, `varPFOrbit_mem_Ioo_of_mem_Ioo`:
  deterministic forward invariance without global positivity beyond `IsPFSlopeMap`.
- `exists_varPFSkeleton_mem_Ioo`, `IsPFSlopeMap.exists_varPFSkeleton_mem_Ioo`,
  `exists_varPFOrbit_mem_Ioo`: uniform-in-sequence deterministic absorption.
- `ae_multPFOrbit_mem_Ioo_of_mem_Ioo`,
  `IsPFDensityNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo`,
  `IsPFUpperChargedNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo`: almost-sure forward
  invariance for `multPFOrbit`.
- `exists_ae_multPFOrbit_mem_Ioo`,
  `IsPFDensityNoise.exists_ae_multPFOrbit_blurred_cycle`,
  `IsPFUpperChargedNoise.exists_ae_multPFOrbit_blurred_cycle`: nonrandom
  finite-time almost-sure entry into $(f^j(\underline{y}) - \varepsilon,
  f^j(\overline{y}) + \varepsilon)$ for $1 \le j \le k$.
- `ae_liminf_limsup_multPFOrbit_mem_Icc`,
  `IsPFDensityNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle`,
  `IsPFUpperChargedNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle`: almost-sure
  eventual boundedness and `liminf`/`limsup` blurred $k$-cycle bounds.
- `exists_noise_bound_ae_multPFOrbit_near_cycle`,
  `IsPFDensityNoise.exists_noise_bound_ae_multPFOrbit_near_cycle`,
  `IsPFUpperChargedNoise.exists_noise_bound_ae_multPFOrbit_near_cycle`:
  small-noise stabilization in $(f^j(\hat{x}) - \varepsilon, f^j(\hat{x}) + \varepsilon)$.
- `multCounterexampleMap`, `isPFSlopeMap_multCounterexampleMap`,
  `refute_multPFOrbit_without_positivity`: truncated logistic map $f_2(x) =
  \max(3 x (1 - x), 0)$ witnessing collapse to $0$ from $x_0 = 4$ without strict positivity.
- `multPositiveExampleMap`, `nonvacuous_multPFOrbit`: concrete joint non-vacuity
  witness satisfying all hypotheses of the multiplicative stabilization theorems.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, lines 208–216 and 544–818):

- Equation `\label{3}`: `multPFOrbit`, `multPFOrbit_eq_varPFOrbit`,
  `multPFOrbit_mul_add`, `multPFOrbit_mul_eq_varPFSkeleton`.
- Equations `\label{y_bounds}` and `\label{def:alphal}`: `multLowerBound`,
  `multUpperBound`, `multLowerBound_pos`,
  `multLowerBound_lt_multUpperBound`, `multUpperBound_lt_pfThreshold`,
  `multNoiseBound_pos`, `iterate_pfIterInv_mem_Ioo_multBounds`.
- Lemma `\label{lem:multi}`: `exists_varPFSkeleton_mem_Ioo`,
  `IsPFSlopeMap.exists_varPFSkeleton_mem_Ioo`.
- Remark 3 (lines 602–610): `varPFSkeleton_mem_Ioo_of_mem_Ioo`,
  `varPFOrbit_mem_Ioo_of_mem_Ioo`, `ae_multPFOrbit_mem_Ioo_of_mem_Ioo`,
  `IsPFDensityNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo`,
  `IsPFUpperChargedNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo`.
- Lemma `\label{lem:multi_cycle}`: `exists_varPFOrbit_mem_Ioo`,
  `varPFOrbit_liminf_limsup_mem_Icc`.
- Lemma `\label{lem:multistoch}` and Theorem `\label{thm:mainmult}`(i):
  `exists_ae_multPFOrbit_mem_Ioo`,
  `IsPFDensityNoise.exists_ae_multPFOrbit_blurred_cycle`,
  `IsPFUpperChargedNoise.exists_ae_multPFOrbit_blurred_cycle`.
- Theorem `\label{thm:mainmult}`(ii): `ae_liminf_limsup_multPFOrbit_mem_Icc`,
  `IsPFDensityNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle`,
  `IsPFUpperChargedNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle`.
- Theorem `\label{prop:liml0}`: `exists_noise_bound_ae_multPFOrbit_near_cycle`,
  `IsPFDensityNoise.exists_noise_bound_ae_multPFOrbit_near_cycle`,
  `IsPFUpperChargedNoise.exists_noise_bound_ae_multPFOrbit_near_cycle`.

## Formalization Notes

- **Positivity requirement on $(0, \infty)$ for global absorption from arbitrary $x_0 > 0$**:
  Assumption `\label{as:slope}` (`IsPFSlopeMap`) constrains $f$ to be strictly positive on
  $(0, b]$, while allowing $f(x) = 0$ for large $x > b$ (as in the paper's truncated logistic
  example $f_2(x) = \max(r x (1 - x), 0)$ on line 289). When $\nu_0 x_0$ falls in the zero set of
  $f$, the trajectory hits the fixed point $0$ in one step and remains at $0$ permanently
  (`refute_multPFOrbit_without_positivity`). Global absorption results starting from
  arbitrary $x_0 > 0$ (`\label{lem:multi}`, and `\label{prop:liml0}`) therefore include the
  positivity hypothesis
  $\forall x > 0,\; 0 < f(x)$ (or $\forall x > 0,\; 0 < f^k(x)$ in `\label{lem:multi}`), matching
  the positivity assumption in `[DCDSB2017, Lemma 3.1]`. Forward-invariance results of Remark 3
  (`varPFSkeleton_mem_Ioo_of_mem_Ioo`, `varPFOrbit_mem_Ioo_of_mem_Ioo`,
  `ae_multPFOrbit_mem_Ioo_of_mem_Ioo`) operate inside $(0, b_k)$ and hold under
  `IsPFSlopeMap` alone.
- **Nonnegative noise amplitude in `\label{prop:liml0}`**: Theorem `\label{prop:liml0}` writes
  $\ell < \ell(\varepsilon)$ without an explicit lower bound on $\ell$; following the physical
  noise-amplitude convention $\ell \ge 0$ (`\label{3}` and `\label{def:alphal}`), we formalize this
  for all $0 \le \ell < \ell_{\max}$.
-/

public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2012_11071

/-! ### Stochastic Multiplicative PF Trajectory and Endpoint Bounds -/

/-- Trajectory of the proportional feedback difference equation with multiplicative stochastic
perturbations applied at every step $n$ divisible by $k$:
$x_0$ at $n = 0$, $x_{n+1} = f((\nu + \ell \chi_{n+1}(\omega)) x_n)$ when $k \mid n$, and
$x_{n+1} = f(x_n)$ otherwise. -/
noncomputable def multPFOrbit {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if k ∣ n then f ((ν + ℓ * χ (n + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω n)
    else f (multPFOrbit f k ν ℓ χ x₀ ω n)

@[simp, grind =]
theorem multPFOrbit_zero {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) :
    multPFOrbit f k ν ℓ χ x₀ ω 0 = x₀ := by rfl

/-- One-step unfolding of `multPFOrbit`. -/
theorem multPFOrbit_succ {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    multPFOrbit f k ν ℓ χ x₀ ω (n + 1) =
      if k ∣ n then f ((ν + ℓ * χ (n + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω n)
      else f (multPFOrbit f k ν ℓ χ x₀ ω n) := by rfl

@[simp]
theorem multPFOrbit_succ_of_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : k ∣ n) :
    multPFOrbit f k ν ℓ χ x₀ ω (n + 1) =
      f ((ν + ℓ * χ (n + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω n) := by
  simp [multPFOrbit_succ, h]

@[simp]
theorem multPFOrbit_succ_of_not_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : ¬ k ∣ n) :
    multPFOrbit f k ν ℓ χ x₀ ω (n + 1) = f (multPFOrbit f k ν ℓ χ x₀ ω n) := by
  simp [multPFOrbit_succ, h]

/-- Pathwise identification of `multPFOrbit` with `varPFOrbit` driven by
$n \mapsto \nu + \ell \chi_{n+1}(\omega)$. -/
theorem multPFOrbit_eq_varPFOrbit {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ : ℝ) (χ : ℕ → Ω → ℝ)
    (x₀ : ℝ) (ω : Ω) :
    multPFOrbit f k ν ℓ χ x₀ ω = varPFOrbit f k (fun n ↦ ν + ℓ * χ (n + 1) ω) x₀ := by
  funext n
  induction n with
  | zero => simp
  | succ n ih => rw [multPFOrbit_succ, varPFOrbit_succ, ih]

/-- At zero noise amplitude $\ell = 0$, `multPFOrbit` reduces to `detPFOrbit`. -/
theorem multPFOrbit_eq_detPFOrbit_of_zero {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) :
    multPFOrbit f k ν 0 χ x₀ ω = detPFOrbit f k ν x₀ := by
  rw [multPFOrbit_eq_varPFOrbit, detPFOrbit_def]
  simp

/-- Cycle-phase evaluation of `multPFOrbit`: for $1 \le j \le k$, the $(m k + j)$-th state
equals $f^j((\nu + \ell \chi_{m k + 1}(\omega)) x_{m k}(\omega))$. -/
theorem multPFOrbit_mul_add {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {ν ℓ : ℝ} {χ : ℕ → Ω → ℝ}
    {x₀ : ℝ} {ω : Ω} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) (m : ℕ) :
    multPFOrbit f k ν ℓ χ x₀ ω (m * k + j) =
      (f^[j]) ((ν + ℓ * χ (m * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω (m * k)) := by
  rw [multPFOrbit_eq_varPFOrbit, varPFOrbit_mul_add hj₁ hj₂ m, ← multPFOrbit_eq_varPFOrbit]

/-- Subsequence reduction of `multPFOrbit` along multiples of $k$: for $k \ge 1$, the
sampled states $x_{m k}(\omega)$ satisfy `varPFSkeleton` with control sequence
$m \mapsto \nu + \ell \chi_{m k + 1}(\omega)$. -/
theorem multPFOrbit_mul_eq_varPFSkeleton {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {ν ℓ : ℝ} {χ : ℕ → Ω → ℝ} {x₀ : ℝ} {ω : Ω} (m : ℕ) :
    multPFOrbit f k ν ℓ χ x₀ ω (m * k) =
      varPFSkeleton f k (fun m ↦ ν + ℓ * χ (m * k + 1) ω) x₀ m := by
  rw [multPFOrbit_eq_varPFOrbit, varPFOrbit_mul_eq_varPFSkeleton hk m]

/-- Lower preimage bound $\underline{y} = \Psi_k^{-1}(\nu - \ell)$ for a blurred $k$-cycle under
multiplicative noise of amplitude $\ell$. -/
noncomputable def multLowerBound (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (ν ℓ : ℝ) : ℝ :=
  pfPsiInv f b k (ν - ℓ)

/-- Definitional unfolding of `multLowerBound`. -/
theorem multLowerBound_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (ν ℓ : ℝ) :
    multLowerBound f b k ν ℓ = pfPsiInv f b k (ν - ℓ) := by rfl

/-- Upper preimage bound $\overline{y} = \Psi_k^{-1}(\nu + \ell)$ for a blurred $k$-cycle under
multiplicative noise of amplitude $\ell$. -/
noncomputable def multUpperBound (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (ν ℓ : ℝ) : ℝ :=
  pfPsiInv f b k (ν + ℓ)

/-- Definitional unfolding of `multUpperBound`. -/
theorem multUpperBound_def (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (ν ℓ : ℝ) :
    multUpperBound f b k ν ℓ = pfPsiInv f b k (ν + ℓ) := by rfl

section MultBoundsAPI

variable {f : ℝ → ℝ} {b : ℝ} {k : ℕ}

private lemma sub_mem_Ioo_pfPsi_of_mem_Ioo {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0))) :
    ν - ℓ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)) := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hℓ.2
  exact ⟨by linarith [hℓ.1], by linarith [hℓ.1]⟩

private lemma add_mem_Ioo_pfPsi_of_mem_Ioo {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0))) :
    ν + ℓ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)) := by
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hℓ.2
  exact ⟨by linarith [hℓ.1], by linarith [hℓ.1]⟩

/-- Strict positivity $0 < \underline{y}$ of `multLowerBound` for admissible noise
amplitude $\ell \in (0, \min(\Psi_k(b_k) - \nu, \nu - \Psi_k(0)))$. -/
theorem multLowerBound_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0))) :
    0 < multLowerBound f b k ν ℓ := by
  rw [multLowerBound_def]
  exact (pfPsiInv_mem_Ioo hf hk (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ)).1

/-- Strict ordering $\underline{y} < \overline{y}$ between `multLowerBound` and
`multUpperBound` for admissible noise amplitude $\ell > 0$. -/
theorem multLowerBound_lt_multUpperBound (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0))) :
    multLowerBound f b k ν ℓ < multUpperBound f b k ν ℓ := by
  rw [multLowerBound_def, multUpperBound_def]
  exact strictMonoOn_pfPsiInv_Ioo hf hk
    (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ) (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ) (by linarith [hℓ.1])

/-- Strict upper bound $\overline{y} < b_k$ on `multUpperBound` for admissible noise
amplitude $\ell \in (0, \min(\Psi_k(b_k) - \nu, \nu - \Psi_k(0)))$. -/
theorem multUpperBound_lt_pfThreshold (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0))) :
    multUpperBound f b k ν ℓ < pfThreshold f b k := by
  rw [multUpperBound_def]
  exact (pfPsiInv_mem_Ioo hf hk (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ)).2

/-- For every target state $x^* \in (0, f(b))$ and $k \ge 1$, the admissible multiplicative noise
bound $\min(\Psi_k(b_k) - \nu(x^*), \nu(x^*) - \Psi_k(0))$ is strictly positive. -/
theorem multNoiseBound_pos (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) :
    0 < min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
          (pfControlParam f b k xStar - pfPsi f k 0) := by
  have hν := pfControlParam_mem_Ioo_pfPsi hf hk hxStar
  exact lt_min (sub_pos.mpr hν.2) (sub_pos.mpr hν.1)

private lemma strictMonoOn_iterate_Icc (hf : IsPFSlopeMap f b) {j : ℕ} (hj : j ≤ k) :
    StrictMonoOn (f^[j]) (Set.Icc 0 (pfThreshold f b k)) := by
  induction j with
  | zero => exact strictMonoOn_id
  | succ i ih =>
    have hi_le : i ≤ k := Nat.le_of_succ_le hj
    have ih' := ih hi_le
    have hmaps : Set.MapsTo (f^[i]) (Set.Icc 0 (pfThreshold f b k)) (Set.Icc 0 b) := by
      intro u hu
      have h0 : (f^[i]) 0 = 0 := by
        clear * - hf
        induction i with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, hf.map_zero]
      have htop : (f^[i]) (pfThreshold f b k) ≤ b := by
        rw [show k = i + (k - i) from (Nat.add_sub_of_le hi_le).symm,
          hf.iterate_pfThreshold_add i (k - i)]
        exact hf.pfThreshold_le_self (by omega)
      exact ⟨by simpa [h0] using ih'.monotoneOn ⟨le_rfl, (hf.pfThreshold_pos k).le⟩ hu hu.1,
        (ih'.monotoneOn hu ⟨(hf.pfThreshold_pos k).le, le_rfl⟩ hu.2).trans htop⟩
    rw [Function.iterate_succ']
    exact hf.strictMonoOn_Icc.comp ih' hmaps

private lemma continuousOn_iterate_nonneg (hf : IsPFSlopeMap f b) (j : ℕ) :
    ContinuousOn (f^[j]) (Set.Ici 0) := by
  induction j with
  | zero => exact continuousOn_id
  | succ i ih =>
    have hmaps : Set.MapsTo (f^[i]) (Set.Ici 0) (Set.Ici 0) := by
      clear * - hf
      induction i with
      | zero => exact fun _ hx ↦ hx
      | succ m ihm => rw [Function.iterate_succ']; exact hf.mapsTo_nonneg.comp ihm
    rw [Function.iterate_succ']
    exact hf.continuousOn_nonneg.comp ih hmaps

/-- For $x^* \in (0, f(b))$, admissible noise amplitude $\ell$, and $j \le k$, the deterministic
cycle phase $f^j(f^{-k}(x^*))$ lies strictly between $f^j(\underline{y})$ and
$f^j(\overline{y})$. -/
theorem iterate_pfIterInv_mem_Ioo_multBounds (hf : IsPFSlopeMap f b) (hk : 1 ≤ k) {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo 0 (f b)) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
      (pfControlParam f b k xStar - pfPsi f k 0)))
    {j : ℕ} (hj : j ≤ k) :
    (f^[j]) (pfIterInv f b k xStar) ∈
      Set.Ioo ((f^[j]) (multLowerBound f b k (pfControlParam f b k xStar) ℓ))
        ((f^[j]) (multUpperBound f b k (pfControlParam f b k xStar) ℓ)) := by
  have hν := pfControlParam_mem_Ioo_pfPsi hf hk hxStar
  have hlo_lt : multLowerBound f b k (pfControlParam f b k xStar) ℓ < pfIterInv f b k xStar := by
    rw [multLowerBound_def, ← pfPsiInv_pfControlParam hf hk hxStar]
    exact strictMonoOn_pfPsiInv_Ioo hf hk (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ) hν (by linarith [hℓ.1])
  have hhi_gt : pfIterInv f b k xStar < multUpperBound f b k (pfControlParam f b k xStar) ℓ := by
    rw [multUpperBound_def, ← pfPsiInv_pfControlParam hf hk hxStar]
    exact strictMonoOn_pfPsiInv_Ioo hf hk hν (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ) (by linarith [hℓ.1])
  have hloIcc : multLowerBound f b k (pfControlParam f b k xStar) ℓ ∈
      Set.Icc 0 (pfThreshold f b k) :=
    ⟨(multLowerBound_pos hf hk hℓ).le, (multLowerBound_lt_multUpperBound hf hk hℓ).le.trans
      (multUpperBound_lt_pfThreshold hf hk hℓ).le⟩
  have hmidIcc := Set.Ioo_subset_Icc_self (pfIterInv_mem_Ioo hf k hxStar)
  have hhiIcc : multUpperBound f b k (pfControlParam f b k xStar) ℓ ∈
      Set.Icc 0 (pfThreshold f b k) :=
    ⟨hloIcc.1.trans (multLowerBound_lt_multUpperBound hf hk hℓ).le,
      (multUpperBound_lt_pfThreshold hf hk hℓ).le⟩
  have hmono := strictMonoOn_iterate_Icc hf hj
  exact ⟨hmono hloIcc hmidIcc hlo_lt, hmono hmidIcc hhiIcc hhi_gt⟩

end MultBoundsAPI

/-! ### Deterministic Variable-Intensity Skeleton and Cycle Bounds -/

section DeterministicVariableIntensity

private lemma pfPsi_eq_pfPsi_iterate_one (f : ℝ → ℝ) (k : ℕ) :
    pfPsi f k = pfPsi (f^[k]) 1 := by
  ext x; simp [pfPsi_def]

private lemma pfPsiInv_eq_pfPsiInv_iterate_one {f : ℝ → ℝ} {b : ℝ} {k : ℕ}
    (hfk : IsPFSlopeMap (f^[k]) (pfThreshold f b k)) :
    pfPsiInv f b k = pfPsiInv (f^[k]) (pfThreshold f b k) 1 := by
  ext μ
  rw [pfPsiInv_def, pfPsiInv_def, pfPsi_eq_pfPsi_iterate_one, hfk.pfThreshold_one]

private lemma varPFSkeleton_eq_iterate_one (f : ℝ → ℝ) (k : ℕ) (νSeq : ℕ → ℝ) (z₀ : ℝ) :
    varPFSkeleton f k νSeq z₀ = varPFSkeleton (f^[k]) 1 νSeq z₀ := by
  funext m
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

private lemma pfPsi_endpoint_bounds {F : ℝ → ℝ} {B : ℝ} (hF : IsPFSlopeMap F B)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi F 1 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ < pfPsi F 1 B)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv F B 1 μ₁) (B - pfPsiInv F B 1 μ₂)) :
    0 < μ₁ ∧ 0 < μ₂ ∧
    pfPsiInv F B 1 μ₁ - ε ∈ Set.Ioo 0 B ∧
    pfPsiInv F B 1 μ₂ + ε ∈ Set.Ioo 0 B ∧
    pfPsiInv F B 1 μ₁ - ε < μ₁ * F (pfPsiInv F B 1 μ₁ - ε) ∧
    μ₂ * F (pfPsiInv F B 1 μ₂ + ε) < pfPsiInv F B 1 μ₂ + ε := by
  have hB1 : pfThreshold F B 1 = B := hF.pfThreshold_one
  have hμ₁_mem : μ₁ ∈ Set.Ioo (pfPsi F 1 0) (pfPsi F 1 (pfThreshold F B 1)) := by
    rw [hB1]; exact ⟨hμ₁, hμ₁₂.trans_lt hμ₂⟩
  have hμ₂_mem : μ₂ ∈ Set.Ioo (pfPsi F 1 0) (pfPsi F 1 (pfThreshold F B 1)) := by
    rw [hB1]; exact ⟨hμ₁.trans_le hμ₁₂, hμ₂⟩
  have hy₁_mem : pfPsiInv F B 1 μ₁ ∈ Set.Ioo 0 B := by
    simpa only [hB1] using pfPsiInv_mem_Ioo hF le_rfl hμ₁_mem
  have hy₂_mem : pfPsiInv F B 1 μ₂ ∈ Set.Ioo 0 B := by
    simpa only [hB1] using pfPsiInv_mem_Ioo hF le_rfl hμ₂_mem
  obtain ⟨hε_y₁, hε_y₂⟩ := lt_min_iff.mp hε₂
  have ha_mem : pfPsiInv F B 1 μ₁ - ε ∈ Set.Ioo 0 B := ⟨by linarith, by linarith [hy₁_mem.2]⟩
  have hc_mem : pfPsiInv F B 1 μ₂ + ε ∈ Set.Ioo 0 B := ⟨by linarith [hy₂_mem.1], by linarith⟩
  have hpsi_mono : StrictMonoOn (pfPsi F 1) (Set.Ioo 0 B) :=
    hB1 ▸ strictMonoOn_pfPsi_Ioo hF le_rfl
  have hpsi_mul : ∀ {x : ℝ}, x ∈ Set.Ioo 0 B → pfPsi F 1 x * F x = x := fun hx ↦ by
    rw [pfPsi_of_pos F 1 hx.1, Function.iterate_one,
      div_mul_cancel₀ _ (hF.pos_of_mem_Ioc ⟨hx.1, hx.2.le⟩).ne']
  have hpsi_a_lt : pfPsi F 1 (pfPsiInv F B 1 μ₁ - ε) < μ₁ :=
    (hpsi_mono ha_mem hy₁_mem (by linarith)).trans_eq (pfPsi_pfPsiInv hF le_rfl hμ₁_mem)
  have hpsi_c_gt : μ₂ < pfPsi F 1 (pfPsiInv F B 1 μ₂ + ε) :=
    (pfPsi_pfPsiInv hF le_rfl hμ₂_mem).symm.trans_lt (hpsi_mono hy₂_mem hc_mem (by linarith))
  have hFa_pos : 0 < F (pfPsiInv F B 1 μ₁ - ε) := hF.pos_of_mem_Ioc ⟨ha_mem.1, ha_mem.2.le⟩
  have hFc_pos : 0 < F (pfPsiInv F B 1 μ₂ + ε) := hF.pos_of_mem_Ioc ⟨hc_mem.1, hc_mem.2.le⟩
  have hμ₁_pos : 0 < μ₁ := (pfPsi_zero_nonneg hF le_rfl).trans_lt hμ₁
  refine ⟨hμ₁_pos, hμ₁_pos.trans_le hμ₁₂, ha_mem, hc_mem, ?_, ?_⟩
  · exact (hpsi_mul ha_mem).symm.trans_lt (mul_lt_mul_of_pos_right hpsi_a_lt hFa_pos)
  · exact (mul_lt_mul_of_pos_right hpsi_c_gt hFc_pos).trans_eq (hpsi_mul hc_mem)

private lemma step_mem_Ioo_of_le {F : ℝ → ℝ} {B : ℝ} (hF : IsPFSlopeMap F B)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi F 1 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ < pfPsi F 1 B)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv F B 1 μ₁) (B - pfPsiInv F B 1 μ₂))
    {ν' u : ℝ} (hν' : ν' ∈ Set.Icc μ₁ μ₂)
    (hu : u ∈ Set.Ioo (pfPsiInv F B 1 μ₁ - ε) (pfPsiInv F B 1 μ₂ + ε)) :
    ν' * F u ∈ Set.Ioo (pfPsiInv F B 1 μ₁ - ε) (pfPsiInv F B 1 μ₂ + ε) := by
  obtain ⟨hμ₁_pos, hμ₂_pos, ha_mem, hc_mem, ha_lt_mul, hmul_lt_c⟩ :=
    pfPsi_endpoint_bounds hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂
  have hu_mem : u ∈ Set.Ioo 0 B := ⟨ha_mem.1.trans hu.1, hu.2.trans hc_mem.2⟩
  have hFu_pos : 0 < F u := hF.pos_of_mem_Ioc ⟨hu_mem.1, hu_mem.2.le⟩
  refine ⟨?_, ?_⟩
  · exact (ha_lt_mul.trans (mul_lt_mul_of_pos_left
      (hF.strictMonoOn_Ioo ha_mem hu_mem hu.1) hμ₁_pos)).trans_le
      (mul_le_mul_of_nonneg_right hν'.1 hFu_pos.le)
  · exact ((mul_le_mul_of_nonneg_right hν'.2 hFu_pos.le).trans_lt
      (mul_lt_mul_of_pos_left (hF.strictMonoOn_Ioo hu_mem hc_mem hu.2) hμ₂_pos)).trans hmul_lt_c

private lemma varPFSkeleton_one_mem_Ioo_of_le {F : ℝ → ℝ} {B : ℝ} (hF : IsPFSlopeMap F B)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi F 1 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ < pfPsi F 1 B)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv F B 1 μ₁) (B - pfPsiInv F B 1 μ₂))
    {νSeq : ℕ → ℝ} (hν : ∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) {z₀ : ℝ} {m₀ : ℕ}
    (hm₀ : νSeq m₀ * varPFSkeleton F 1 νSeq z₀ m₀ ∈
      Set.Ioo (pfPsiInv F B 1 μ₁ - ε) (pfPsiInv F B 1 μ₂ + ε))
    (j : ℕ) :
    νSeq (m₀ + j) * varPFSkeleton F 1 νSeq z₀ (m₀ + j) ∈
      Set.Ioo (pfPsiInv F B 1 μ₁ - ε) (pfPsiInv F B 1 μ₂ + ε) := by
  induction j with
  | zero => simpa using hm₀
  | succ j ih =>
    rw [← Nat.add_assoc, varPFSkeleton_succ, Function.iterate_one]
    exact step_mem_Ioo_of_le hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂ (hν (m₀ + j + 1)) ih

/-- Forward invariance of $(y_1 - \varepsilon, y_2 + \varepsilon)$ along `varPFSkeleton`
(without requiring strict positivity of $f$ above $b_k$): once $\nu_{m_0} z_{m_0}$ enters
$(\Psi_k^{-1}(\mu_1) - \varepsilon, \Psi_k^{-1}(\mu_2) + \varepsilon)$, all subsequent scaled
states $\nu_{m_0 + j} z_{m_0 + j}$ remain in that interval. -/
theorem varPFSkeleton_mem_Ioo_of_mem_Ioo {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv f b k μ₁) (pfThreshold f b k - pfPsiInv f b k μ₂))
    {νSeq : ℕ → ℝ} (hν : ∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) {z₀ : ℝ} {m₀ : ℕ}
    (hm₀ : νSeq m₀ * varPFSkeleton f k νSeq z₀ m₀ ∈
      Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε))
    (j : ℕ) :
    νSeq (m₀ + j) * varPFSkeleton f k νSeq z₀ (m₀ + j) ∈
      Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε) := by
  have hfk := hf.iterate hk
  rw [varPFSkeleton_eq_iterate_one, pfPsiInv_eq_pfPsiInv_iterate_one hfk] at hm₀ ⊢
  exact varPFSkeleton_one_mem_Ioo_of_le hfk (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₁) hμ₁₂.le
    (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₂) hε₁
    (pfPsiInv_eq_pfPsiInv_iterate_one hfk ▸ hε₂) hν hm₀ j

/-- Forward invariance of $(y_1 - \varepsilon, y_2 + \varepsilon)$ along $k$-multiples of
`varPFOrbit` (without requiring strict positivity of $f$ above $b_k$). -/
theorem varPFOrbit_mem_Ioo_of_mem_Ioo {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv f b k μ₁) (pfThreshold f b k - pfPsiInv f b k μ₂))
    {νSeq : ℕ → ℝ} (hν : ∀ n, νSeq n ∈ Set.Icc μ₁ μ₂) {x₀ : ℝ} {m₀ : ℕ}
    (hm₀ : νSeq (m₀ * k) * varPFOrbit f k νSeq x₀ (m₀ * k) ∈
      Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε))
    (j : ℕ) :
    νSeq ((m₀ + j) * k) * varPFOrbit f k νSeq x₀ ((m₀ + j) * k) ∈
      Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε) := by
  rw [varPFOrbit_mul_eq_varPFSkeleton hk] at hm₀ ⊢
  exact varPFSkeleton_mem_Ioo_of_mem_Ioo hf hk hμ₁ hμ₁₂ hμ₂ hε₁ hε₂
    (fun m ↦ hν (m * k)) hm₀ j

private lemma exists_varPFSkeleton_one_mem_Ioo_of_le {F : ℝ → ℝ} {B : ℝ}
    (hF : IsPFSlopeMap F B) (hF_pos : ∀ x > 0, 0 < F x)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi F 1 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hμ₂ : μ₂ < pfPsi F 1 B)
    {z₀ : ℝ} (hz₀ : 0 < z₀) {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv F B 1 μ₁) (B - pfPsiInv F B 1 μ₂)) :
    ∃ m₀ : ℕ, ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) → ∀ m ≥ m₀,
      νSeq m * varPFSkeleton F 1 νSeq z₀ m ∈
        Set.Ioo (pfPsiInv F B 1 μ₁ - ε) (pfPsiInv F B 1 μ₂ + ε) := by
  obtain ⟨hμ₁_pos, hμ₂_pos, ha_mem, hc_mem, ha_lt_mul, hmul_lt_c⟩ :=
    pfPsi_endpoint_bounds hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂
  set a := pfPsiInv F B 1 μ₁ - ε
  set c := pfPsiInv F B 1 μ₂ + ε
  -- Step 1: Uniform upper contraction into `(0, c)`.
  let q_hi : ℝ := μ₂ * F c / c
  have hq_hi_pos : 0 < q_hi := div_pos (mul_pos hμ₂_pos (hF_pos c hc_mem.1)) hc_mem.1
  have hq_hi_lt_one : q_hi < 1 := (div_lt_one hc_mem.1).mpr hmul_lt_c
  have hu_pos : ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) →
      ∀ m, 0 < νSeq m * varPFSkeleton F 1 νSeq z₀ m := by
    intro νSeq hν m
    induction m with
    | zero => exact mul_pos (hμ₁_pos.trans_le (hν 0).1) hz₀
    | succ m ih =>
      rw [varPFSkeleton_succ, Function.iterate_one]
      exact mul_pos (hμ₁_pos.trans_le (hν (m + 1)).1) (hF_pos _ ih)
  have hstep_lt_c : ∀ {ν' u : ℝ}, ν' ∈ Set.Icc μ₁ μ₂ → u ∈ Set.Ioo 0 c → ν' * F u < c := by
    intro ν' u hν' hu
    have hFu_lt : F u < F c := hF.strictMonoOn_Ioo ⟨hu.1, hu.2.trans hc_mem.2⟩ hc_mem hu.2
    exact ((mul_le_mul_of_nonneg_right hν'.2 (hF_pos u hu.1).le).trans_lt
      (mul_lt_mul_of_pos_left hFu_lt hμ₂_pos)).trans hmul_lt_c
  have hstep_contract : ∀ {ν' u : ℝ}, ν' ∈ Set.Icc μ₁ μ₂ → c ≤ u → ν' * F u ≤ q_hi * u := by
    intro ν' u hν' hcu
    have hu_pos' : 0 < u := hc_mem.1.trans_le hcu
    have hdiv_le : F u / u ≤ F c / c := by
      rcases le_or_gt u B with huB | hBu
      · exact hF.strictAntiOn_div_Ioc.antitoneOn ⟨hc_mem.1, hc_mem.2.le⟩ ⟨hu_pos', huB⟩ hcu
      · exact ((hF.div_lt_div_of_gt hBu).trans
          (hF.strictAntiOn_div_Ioc ⟨hc_mem.1, hc_mem.2.le⟩ ⟨hF.b_pos, le_rfl⟩ hc_mem.2)).le
    have hFu_le : F u ≤ (F c / c) * u := (div_le_iff₀ hu_pos').mp hdiv_le
    calc
      ν' * F u ≤ μ₂ * F u := mul_le_mul_of_nonneg_right hν'.2 (hF_pos u hu_pos').le
      _ ≤ μ₂ * ((F c / c) * u) := mul_le_mul_of_nonneg_left hFu_le hμ₂_pos.le
      _ = q_hi * u := by ring
  have hupper_disj : ∀ (m : ℕ) ⦃νSeq : ℕ → ℝ⦄, (∀ n, νSeq n ∈ Set.Icc μ₁ μ₂) →
      νSeq m * varPFSkeleton F 1 νSeq z₀ m < c ∨
        νSeq m * varPFSkeleton F 1 νSeq z₀ m ≤ q_hi ^ m * (μ₂ * z₀) := by
    intro m
    induction m with
    | zero =>
      intro νSeq hν; right
      simpa using mul_le_mul_of_nonneg_right (hν 0).2 hz₀.le
    | succ m ih =>
      intro νSeq hν
      rw [varPFSkeleton_succ, Function.iterate_one]
      rcases lt_or_ge (νSeq m * varPFSkeleton F 1 νSeq z₀ m) c with hlt | hge
      · exact Or.inl (hstep_lt_c (hν (m + 1)) ⟨hu_pos hν m, hlt⟩)
      · right
        have hle := (ih hν).resolve_left (not_lt.mpr hge)
        calc
          νSeq (m + 1) * F (νSeq m * varPFSkeleton F 1 νSeq z₀ m)
            ≤ q_hi * (νSeq m * varPFSkeleton F 1 νSeq z₀ m) := hstep_contract (hν (m + 1)) hge
          _ ≤ q_hi * (q_hi ^ m * (μ₂ * z₀)) := mul_le_mul_of_nonneg_left hle hq_hi_pos.le
          _ = q_hi ^ (m + 1) * (μ₂ * z₀) := by ring
  have htend_hi : Tendsto (fun m : ℕ ↦ q_hi ^ m * (μ₂ * z₀)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_hi_pos.le hq_hi_lt_one).mul_const (μ₂ * z₀)
  obtain ⟨M₁, hM₁⟩ := (htend_hi.eventually (gt_mem_nhds hc_mem.1)).exists
  have hu_lt_c_M₁ : ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ n, νSeq n ∈ Set.Icc μ₁ μ₂) →
      νSeq M₁ * varPFSkeleton F 1 νSeq z₀ M₁ < c := fun νSeq hν ↦
    (hupper_disj M₁ hν).elim id fun hle ↦ hle.trans_lt hM₁
  -- Step 2: Uniform positive lower bound at step `M₁`.
  have hex_box : ∀ m : ℕ, ∃ L U : ℝ, 0 < L ∧ L ≤ U ∧
      ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ n, νSeq n ∈ Set.Icc μ₁ μ₂) →
        νSeq m * varPFSkeleton F 1 νSeq z₀ m ∈ Set.Icc L U := by
    intro m
    induction m with
    | zero =>
      exact ⟨μ₁ * z₀, μ₂ * z₀, mul_pos hμ₁_pos hz₀, mul_le_mul_of_nonneg_right hμ₁₂ hz₀.le,
        fun νSeq hν ↦ ⟨mul_le_mul_of_nonneg_right (hν 0).1 hz₀.le,
          mul_le_mul_of_nonneg_right (hν 0).2 hz₀.le⟩⟩
    | succ m ih =>
      obtain ⟨L, U, hL_pos, hLU, hmem⟩ := ih
      have hne : (Set.Icc L U).Nonempty := Set.nonempty_Icc.mpr hLU
      have hcont : ContinuousOn F (Set.Icc L U) :=
        hF.continuousOn_nonneg.mono fun x hx ↦ hL_pos.le.trans hx.1
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
      obtain ⟨x_max, hx_max_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
      have hFmin_pos : 0 < F x_min := hF_pos x_min (hL_pos.trans_le hx_min_mem.1)
      refine ⟨μ₁ * F x_min, μ₂ * F x_max, mul_pos hμ₁_pos hFmin_pos,
        mul_le_mul hμ₁₂ (hx_min hx_max_mem) hFmin_pos.le hμ₂_pos.le, fun νSeq hν ↦ ?_⟩
      have hum := hmem hν
      rw [varPFSkeleton_succ, Function.iterate_one]
      exact ⟨mul_le_mul (hν (m + 1)).1 (hx_min hum) hFmin_pos.le (hμ₁_pos.le.trans (hν (m + 1)).1),
        mul_le_mul (hν (m + 1)).2 (hx_max hum) (hFmin_pos.le.trans (hx_min hum)) hμ₂_pos.le⟩
  obtain ⟨L₁, _, hL₁_pos, _, hL₁_mem⟩ := hex_box M₁
  -- Step 3: Uniform lower expansion from `[L₁, c)` into `(a, c)`.
  let q_lo : ℝ := μ₁ * F a / a
  have hone_lt_q_lo : 1 < q_lo := (one_lt_div ha_mem.1).mpr ha_lt_mul
  have hstep_expand : ∀ {ν' u : ℝ}, ν' ∈ Set.Icc μ₁ μ₂ → u ∈ Set.Ioc 0 a →
      q_lo * u ≤ ν' * F u := by
    intro ν' u hν' hu
    have hdiv_ge : F a / a ≤ F u / u :=
      hF.strictAntiOn_div_Ioc.antitoneOn ⟨hu.1, hu.2.trans ha_mem.2.le⟩
        ⟨ha_mem.1, ha_mem.2.le⟩ hu.2
    have hFu_ge : (F a / a) * u ≤ F u := (le_div_iff₀ hu.1).mp hdiv_ge
    calc
      q_lo * u = μ₁ * ((F a / a) * u) := by ring
      _ ≤ μ₁ * F u := mul_le_mul_of_nonneg_left hFu_ge hμ₁_pos.le
      _ ≤ ν' * F u := mul_le_mul_of_nonneg_right hν'.1 (hF_pos u hu.1).le
  have hlower_disj : ∀ (j : ℕ) ⦃νSeq : ℕ → ℝ⦄, (∀ n, νSeq n ∈ Set.Icc μ₁ μ₂) →
      νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) ∈ Set.Ioo a c ∨
        (q_lo ^ j * L₁ ≤ νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) ∧
          νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) < c) := by
    intro j
    induction j with
    | zero =>
      intro νSeq hν; right
      simpa using ⟨(hL₁_mem hν).1, hu_lt_c_M₁ hν⟩
    | succ j ih =>
      intro νSeq hν
      have hidx : M₁ + (j + 1) = (M₁ + j) + 1 := (Nat.add_assoc M₁ j 1).symm
      rw [hidx, varPFSkeleton_succ, Function.iterate_one]
      rcases ih hν with hin | ⟨hge_q, hlt_c⟩
      · exact Or.inl (step_mem_Ioo_of_le hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂ (hν (M₁ + j + 1)) hin)
      · by_cases hin' : νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) ∈ Set.Ioo a c
        · exact Or.inl (step_mem_Ioo_of_le hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂ (hν (M₁ + j + 1)) hin')
        · right
          have huj_le_a : νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) ≤ a :=
            le_of_not_gt fun hgt ↦ hin' ⟨hgt, hlt_c⟩
          have huj_pos : 0 < νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j) :=
            (mul_pos (pow_pos (zero_lt_one.trans hone_lt_q_lo) j) hL₁_pos).trans_le hge_q
          refine ⟨?_, hstep_lt_c (hν (M₁ + j + 1)) ⟨huj_pos, hlt_c⟩⟩
          calc
            q_lo ^ (j + 1) * L₁ = q_lo * (q_lo ^ j * L₁) := by ring
            _ ≤ q_lo * (νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j)) :=
              mul_le_mul_of_nonneg_left hge_q (zero_lt_one.trans hone_lt_q_lo).le
            _ ≤ νSeq (M₁ + j + 1) * F (νSeq (M₁ + j) * varPFSkeleton F 1 νSeq z₀ (M₁ + j)) :=
              hstep_expand (hν (M₁ + j + 1)) ⟨huj_pos, huj_le_a⟩
  have htend_lo : Tendsto (fun j : ℕ ↦ q_lo ^ j * L₁) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hone_lt_q_lo).atTop_mul_const hL₁_pos
  obtain ⟨M₂, hM₂⟩ := (htend_lo.eventually (eventually_ge_atTop c)).exists
  refine ⟨M₁ + M₂, fun νSeq hν m hm ↦ ?_⟩
  have hhit : νSeq (M₁ + M₂) * varPFSkeleton F 1 νSeq z₀ (M₁ + M₂) ∈ Set.Ioo a c :=
    (hlower_disj M₂ hν).elim id fun ⟨hge_q, hlt_c⟩ ↦ absurd (hM₂.trans hge_q) (not_le.mpr hlt_c)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact varPFSkeleton_one_mem_Ioo_of_le hF hμ₁ hμ₁₂ hμ₂ hε₁ hε₂ hν hhit d

/-- Uniform deterministic absorption for `varPFSkeleton` when $f^k$ satisfies
`IsPFSlopeMap` at threshold $b_k$ and is strictly positive on $(0, \infty)$: for every
$z_0 > 0$ and $0 < \varepsilon < \min(\Psi_k^{-1}(\mu_1), b_k - \Psi_k^{-1}(\mu_2))$, there exists
$m_0 \in \mathbb{N}$ independent of $(\nu_m)$ such that every trajectory with
$\nu_m \in [\mu_1, \mu_2]$ satisfies
$\nu_m z_m \in (\Psi_k^{-1}(\mu_1) - \varepsilon, \Psi_k^{-1}(\mu_2) + \varepsilon)$ for all
$m \ge m_0$. -/
theorem exists_varPFSkeleton_mem_Ioo {f : ℝ → ℝ} {b : ℝ} {k : ℕ}
    (hfk : IsPFSlopeMap (f^[k]) (pfThreshold f b k)) (hfk_pos : ∀ x > 0, 0 < (f^[k]) x)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {z₀ : ℝ} (hz₀ : 0 < z₀)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv f b k μ₁) (pfThreshold f b k - pfPsiInv f b k μ₂)) :
    ∃ m₀ : ℕ, ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) → ∀ m ≥ m₀,
      νSeq m * varPFSkeleton f k νSeq z₀ m ∈
        Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε) := by
  obtain ⟨m₀, hm₀⟩ := exists_varPFSkeleton_one_mem_Ioo_of_le hfk hfk_pos
    (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₁) hμ₁₂.le
    (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₂) hz₀ hε₁
    (pfPsiInv_eq_pfPsiInv_iterate_one hfk ▸ hε₂)
  refine ⟨m₀, fun νSeq hν m hm ↦ ?_⟩
  rw [varPFSkeleton_eq_iterate_one, pfPsiInv_eq_pfPsiInv_iterate_one hfk]
  exact hm₀ hν m hm

private lemma iterate_pos_of_pos {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (k : ℕ) :
    ∀ x > 0, 0 < (f^[k]) x := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf_pos _ (ih x hx)

/-- Specialization of `exists_varPFSkeleton_mem_Ioo` from single-step hypotheses
`IsPFSlopeMap f b`, $\forall x > 0,\; 0 < f(x)$, and $1 \le k$. -/
theorem IsPFSlopeMap.exists_varPFSkeleton_mem_Ioo {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {z₀ : ℝ} (hz₀ : 0 < z₀)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (pfPsiInv f b k μ₁) (pfThreshold f b k - pfPsiInv f b k μ₂)) :
    ∃ m₀ : ℕ, ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq m ∈ Set.Icc μ₁ μ₂) → ∀ m ≥ m₀,
      νSeq m * varPFSkeleton f k νSeq z₀ m ∈
        Set.Ioo (pfPsiInv f b k μ₁ - ε) (pfPsiInv f b k μ₂ + ε) :=
  Papers.arxiv_2012_11071.exists_varPFSkeleton_mem_Ioo (hf.iterate hk)
    (iterate_pos_of_pos hf_pos k) hμ₁ hμ₁₂ hμ₂ hz₀ hε₁ hε₂

private lemma exists_varPFOrbit_mem_Ioo_of_le {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq (m * k) ∈ Set.Icc μ₁ μ₂) →
      ∀ m ≥ m₀, ∀ j, 1 ≤ j → j ≤ k →
        varPFOrbit f k νSeq x₀ (m * k + j) ∈
          Set.Ioo ((f^[j]) (pfPsiInv f b k μ₁) - ε) ((f^[j]) (pfPsiInv f b k μ₂) + ε) := by
  set B := pfThreshold f b k
  set y₁ := pfPsiInv f b k μ₁
  set y₂ := pfPsiInv f b k μ₂
  have hy₁ : y₁ ∈ Set.Ioo 0 B := pfPsiInv_mem_Ioo hf hk ⟨hμ₁, hμ₁₂.trans_lt hμ₂⟩
  have hy₂ : y₂ ∈ Set.Ioo 0 B := pfPsiInv_mem_Ioo hf hk ⟨hμ₁.trans_le hμ₁₂, hμ₂⟩
  have hnhds : ∀ {y : ℝ}, y ∈ Set.Ioo 0 B →
      (⋂ j ∈ Finset.Icc 1 k, (f^[j]) ⁻¹' Set.Ioo ((f^[j]) y - ε) ((f^[j]) y + ε)) ∈ 𝓝 y := by
    intro y hy
    rw [biInter_finset_mem]
    exact fun j _ ↦ ((continuousOn_iterate_nonneg hf j).continuousAt
      (Ici_mem_nhds hy.1)).preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp (hnhds hy₁)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hnhds hy₂)
  let M := min (min y₁ (B - y₂)) (min δ₁ δ₂)
  have hM_pos : 0 < M := lt_min (lt_min hy₁.1 (sub_pos.mpr hy₂.2)) (lt_min hδ₁_pos hδ₂_pos)
  let ε₂ := M / 2
  have hε₂_pos : 0 < ε₂ := half_pos hM_pos
  have hε₂_lt_M : ε₂ < M := half_lt_self hM_pos
  have hε₂_bounds : ε₂ < min y₁ (B - y₂) := hε₂_lt_M.trans_le (min_le_left _ _)
  have hfk := hf.iterate hk
  obtain ⟨m₀, hm₀⟩ := exists_varPFSkeleton_one_mem_Ioo_of_le hfk
    (iterate_pos_of_pos hf_pos k) (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₁) hμ₁₂
    (pfPsi_eq_pfPsi_iterate_one f k ▸ hμ₂) hx₀ hε₂_pos
    (pfPsiInv_eq_pfPsiInv_iterate_one hfk ▸ hε₂_bounds)
  refine ⟨m₀, fun νSeq hν m hm j hj₁ hj₂ ↦ ?_⟩
  have hum : νSeq (m * k) * varPFOrbit f k νSeq x₀ (m * k) ∈ Set.Ioo (y₁ - ε₂) (y₂ + ε₂) := by
    rw [varPFOrbit_mul_eq_varPFSkeleton hk m, varPFSkeleton_eq_iterate_one]
    simpa [y₁, y₂, pfPsiInv_eq_pfPsiInv_iterate_one hfk] using hm₀ hν m hm
  obtain ⟨hε₂_y₁, hε₂_y₂⟩ := lt_min_iff.mp hε₂_bounds
  have ha_Icc : y₁ - ε₂ ∈ Set.Icc 0 B := ⟨by linarith, by linarith [hy₁.2]⟩
  have hc_Icc : y₂ + ε₂ ∈ Set.Icc 0 B := ⟨by linarith [hy₂.1], by linarith⟩
  have hu_Icc : νSeq (m * k) * varPFOrbit f k νSeq x₀ (m * k) ∈ Set.Icc 0 B :=
    ⟨ha_Icc.1.trans hum.1.le, hum.2.le.trans hc_Icc.2⟩
  have hmono_j := strictMonoOn_iterate_Icc hf hj₂
  have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩
  have ha_ball : y₁ - ε₂ ∈ Metric.ball y₁ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, show y₁ - ε₂ - y₁ = -ε₂ by ring, abs_neg,
      abs_of_pos hε₂_pos]
    exact (hε₂_lt_M.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hc_ball : y₂ + ε₂ ∈ Metric.ball y₂ δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, show y₂ + ε₂ - y₂ = ε₂ by ring, abs_of_pos hε₂_pos]
    exact (hε₂_lt_M.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  rw [varPFOrbit_mul_add hj₁ hj₂ m]
  exact ⟨((Set.mem_iInter₂.mp (hδ₁ ha_ball) j hj_mem).1).trans (hmono_j ha_Icc hu_Icc hum.1),
    (hmono_j hu_Icc hc_Icc hum.2).trans ((Set.mem_iInter₂.mp (hδ₂ hc_ball) j hj_mem).2)⟩

/-- Uniform deterministic blurred $k$-cycle absorption for `varPFOrbit`: under
`IsPFSlopeMap f b`, strict positivity $\forall x > 0,\; 0 < f(x)$, $1 \le k$, and
$\Psi_k(0) < \mu_1 < \mu_2 < \Psi_k(b_k)$, for every $x_0 > 0$ and $\varepsilon > 0$ there exists
$m_0 \in \mathbb{N}$ independent of $(\nu_n)$ such that whenever $\nu_{m k} \in [\mu_1, \mu_2]$
for all $m$, every cycle phase $1 \le j \le k$ satisfies
$x_{m k + j} \in (f^j(\Psi_k^{-1}(\mu_1)) - \varepsilon,
f^j(\Psi_k^{-1}(\mu_2)) + \varepsilon)$ for all $m \ge m_0$. -/
theorem exists_varPFOrbit_mem_Ioo {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ ⦃νSeq : ℕ → ℝ⦄, (∀ m, νSeq (m * k) ∈ Set.Icc μ₁ μ₂) →
      ∀ m ≥ m₀, ∀ j, 1 ≤ j → j ≤ k →
        varPFOrbit f k νSeq x₀ (m * k + j) ∈
          Set.Ioo ((f^[j]) (pfPsiInv f b k μ₁) - ε) ((f^[j]) (pfPsiInv f b k μ₂) + ε) :=
  exists_varPFOrbit_mem_Ioo_of_le hf hf_pos hk hμ₁ hμ₁₂.le hμ₂ hx₀ hε

/-- Asymptotic boundedness and `liminf`/`limsup` bounds along each cycle phase $1 \le j \le k$ of
`varPFOrbit` when $\nu_{m k} \in [\mu_1, \mu_2]$ for all $m \in \mathbb{N}$. -/
theorem varPFOrbit_liminf_limsup_mem_Icc {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {μ₁ μ₂ : ℝ} (hμ₁ : pfPsi f k 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hμ₂ : μ₂ < pfPsi f k (pfThreshold f b k)) {νSeq : ℕ → ℝ}
    (hν : ∀ m, νSeq (m * k) ∈ Set.Icc μ₁ μ₂) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) ∧
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) ∧
    (f^[j]) (pfPsiInv f b k μ₁) ≤
      Filter.liminf (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) Filter.atTop ∧
    Filter.limsup (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) Filter.atTop ≤
      (f^[j]) (pfPsiInv f b k μ₂) := by
  have hev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ m in atTop, varPFOrbit f k νSeq x₀ (m * k + j) ∈
      Set.Ioo ((f^[j]) (pfPsiInv f b k μ₁) - ε) ((f^[j]) (pfPsiInv f b k μ₂) + ε) := by
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_varPFOrbit_mem_Ioo_of_le hf hf_pos hk hμ₁ hμ₁₂ hμ₂ hx₀ hε
    exact eventually_atTop.mpr ⟨m₀, fun m hm ↦ hm₀ hν m hm j hj₁ hj₂⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) :=
    isBoundedUnder_of_eventually_ge ((hev zero_lt_one).mono fun _ hm ↦ hm.1.le)
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) :=
    isBoundedUnder_of_eventually_le ((hev zero_lt_one).mono fun _ hm ↦ hm.2.le)
  refine ⟨hbdd_ge, hbdd_le, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hε : 0 < ((f^[j]) (pfPsiInv f b k μ₁) -
        Filter.liminf (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) atTop) / 2 :=
      half_pos (sub_pos.mpr hlt)
    have hle := le_liminf_of_le hbdd_le.isCobounded_ge ((hev hε).mono fun _ hm ↦ hm.1.le)
    linarith
  · by_contra hgt
    push Not at hgt
    have hε : 0 < (Filter.limsup (fun m ↦ varPFOrbit f k νSeq x₀ (m * k + j)) atTop -
        (f^[j]) (pfPsiInv f b k μ₂)) / 2 :=
      half_pos (sub_pos.mpr hgt)
    have hle := limsup_le_of_le hbdd_ge.isCobounded_le ((hev hε).mono fun _ hm ↦ hm.2.le)
    linarith

end DeterministicVariableIntensity

/-! ### Stochastic Multiplicative Cycle Stabilization -/

section StochasticMultiplicative

private lemma mul_noise_mem_Icc_of_mem_Icc {ν ℓ x : ℝ} (hℓ : 0 ≤ ℓ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ν + ℓ * x ∈ Set.Icc (ν - ℓ) (ν + ℓ) :=
  ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Almost-sure forward invariance of $(\underline{y} - \varepsilon, \overline{y} + \varepsilon)$
for `multPFOrbit` (without requiring strict positivity of $f$ above $b_k$). -/
theorem ae_multPFOrbit_mem_Ioo_of_mem_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) {k : ℕ} (hk : 1 ≤ k)
    {ν ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0)))
    {χ : ℕ → Ω → ℝ} (hχ : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) (x₀ : ℝ)
    {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (multLowerBound f b k ν ℓ) (pfThreshold f b k - multUpperBound f b k ν ℓ)) :
    ∀ᵐ ω ∂P, ∀ (m₀ : ℕ),
      (ν + ℓ * χ (m₀ * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω (m₀ * k) ∈
        Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) →
      ∀ (d : ℕ),
        (ν + ℓ * χ ((m₀ + d) * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k) ∈
          Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) ∧
        ∀ j, 1 ≤ j → j ≤ k →
          multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k + j) ∈
            Set.Ioo ((f^[j]) (multLowerBound f b k ν ℓ - ε))
              ((f^[j]) (multUpperBound f b k ν ℓ + ε)) := by
  have hμ₁ : pfPsi f k 0 < ν - ℓ := (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ).1
  have hμ₂ : ν + ℓ < pfPsi f k (pfThreshold f b k) := (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ).2
  have hμ₁₂ : ν - ℓ < ν + ℓ := by linarith [hℓ.1]
  obtain ⟨hε_lo, hε_hi⟩ := lt_min_iff.mp hε₂
  have ha_Icc : multLowerBound f b k ν ℓ - ε ∈ Set.Icc 0 (pfThreshold f b k) :=
    ⟨by linarith, by linarith [multLowerBound_lt_multUpperBound hf hk hℓ,
      multUpperBound_lt_pfThreshold hf hk hℓ]⟩
  have hc_Icc : multUpperBound f b k ν ℓ + ε ∈ Set.Icc 0 (pfThreshold f b k) :=
    ⟨by linarith [multLowerBound_pos hf hk hℓ, multLowerBound_lt_multUpperBound hf hk hℓ],
      by linarith⟩
  have hε₂' : ε < min (pfPsiInv f b k (ν - ℓ)) (pfThreshold f b k - pfPsiInv f b k (ν + ℓ)) := by
    rwa [← multLowerBound_def, ← multUpperBound_def]
  filter_upwards [hχ] with ω hω m₀ hm₀ d
  have hνSeq : ∀ n, ν + ℓ * χ (n + 1) ω ∈ Set.Icc (ν - ℓ) (ν + ℓ) :=
    fun n ↦ mul_noise_mem_Icc_of_mem_Icc hℓ.1.le (hω (n + 1))
  have hm₀' : (ν + ℓ * χ (m₀ * k + 1) ω) *
      varPFOrbit f k (fun n ↦ ν + ℓ * χ (n + 1) ω) x₀ (m₀ * k) ∈
      Set.Ioo (pfPsiInv f b k (ν - ℓ) - ε) (pfPsiInv f b k (ν + ℓ) + ε) := by
    rwa [← multPFOrbit_eq_varPFOrbit, ← multLowerBound_def, ← multUpperBound_def]
  have hd := varPFOrbit_mem_Ioo_of_mem_Ioo hf hk hμ₁ hμ₁₂ hμ₂ hε₁ hε₂' hνSeq hm₀' d
  rw [← multPFOrbit_eq_varPFOrbit, ← multLowerBound_def, ← multUpperBound_def] at hd
  refine ⟨hd, fun j hj₁ hj₂ ↦ ?_⟩
  have hmono_j := strictMonoOn_iterate_Icc hf hj₂
  have hu_Icc : (ν + ℓ * χ ((m₀ + d) * k + 1) ω) *
      multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k) ∈ Set.Icc 0 (pfThreshold f b k) :=
    ⟨ha_Icc.1.trans hd.1.le, hd.2.le.trans hc_Icc.2⟩
  rw [multPFOrbit_mul_add hj₁ hj₂ (m₀ + d)]
  exact ⟨hmono_j ha_Icc hu_Icc hd.1, hmono_j hu_Icc hc_Icc hd.2⟩

/-- Nonrandom finite-time almost-sure absorption of `multPFOrbit` into an
$\varepsilon$-neighborhood of the blurred $k$-cycle $[f^j(\underline{y}), f^j(\overline{y})]$ for
any almost surely $[-1, 1]$-bounded noise process. -/
theorem exists_ae_multPFOrbit_mem_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0)))
    {χ : ℕ → Ω → ℝ} (hχ : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₀, ∀ j, 1 ≤ j → j ≤ k →
      multPFOrbit f k ν ℓ χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) (multLowerBound f b k ν ℓ) - ε)
          ((f^[j]) (multUpperBound f b k ν ℓ) + ε) := by
  have hμ₁ : pfPsi f k 0 < ν - ℓ := (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ).1
  have hμ₂ : ν + ℓ < pfPsi f k (pfThreshold f b k) := (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ).2
  obtain ⟨m₀, hm₀⟩ := exists_varPFOrbit_mem_Ioo hf hf_pos hk hμ₁ (by linarith [hℓ.1]) hμ₂ hx₀ hε
  refine ⟨m₀, ?_⟩
  filter_upwards [hχ] with ω hω m hm j hj₁ hj₂
  rw [multPFOrbit_eq_varPFOrbit, multLowerBound_def, multUpperBound_def]
  exact @hm₀ (fun n ↦ ν + ℓ * χ (n + 1) ω)
    (fun n ↦ mul_noise_mem_Icc_of_mem_Icc hℓ.1.le (hω (n * k + 1))) m hm j hj₁ hj₂

/-- Almost-sure eventual boundedness and asymptotic `liminf`/`limsup` blurred $k$-cycle bounds for
`multPFOrbit` under almost surely $[-1, 1]$-bounded noise. -/
theorem ae_liminf_limsup_multPFOrbit_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0)))
    {χ : ℕ → Ω → ℝ} (hχ : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ᵐ ω ∂P, ∀ j, 1 ≤ j → j ≤ k →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k ν ℓ χ x₀ ω (m * k + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k ν ℓ χ x₀ ω (m * k + j)) ∧
      (f^[j]) (multLowerBound f b k ν ℓ) ≤
        Filter.liminf (fun m ↦ multPFOrbit f k ν ℓ χ x₀ ω (m * k + j)) Filter.atTop ∧
      Filter.limsup (fun m ↦ multPFOrbit f k ν ℓ χ x₀ ω (m * k + j)) Filter.atTop ≤
        (f^[j]) (multUpperBound f b k ν ℓ) := by
  have hμ₁ : pfPsi f k 0 < ν - ℓ := (sub_mem_Ioo_pfPsi_of_mem_Ioo hℓ).1
  have hμ₂ : ν + ℓ < pfPsi f k (pfThreshold f b k) := (add_mem_Ioo_pfPsi_of_mem_Ioo hℓ).2
  filter_upwards [hχ] with ω hω j hj₁ hj₂
  simp_rw [multPFOrbit_eq_varPFOrbit, multLowerBound_def, multUpperBound_def]
  exact varPFOrbit_liminf_limsup_mem_Icc hf hf_pos hk hμ₁ (by linarith [hℓ.1]) hμ₂
    (νSeq := fun n ↦ ν + ℓ * χ (n + 1) ω)
    (fun m ↦ mul_noise_mem_Icc_of_mem_Icc hℓ.1.le (hω (m * k + 1))) hx₀ hj₁ hj₂

/-- Small-noise stabilization of `multPFOrbit` near the deterministic $k$-cycle
$\{f^j(\hat{x})\}_{j=1}^k$ generated by $\hat{x} \in (0, b_k)$ and
$\nu = \nu(f^k(\hat{x}))$: for every $\varepsilon > 0$ there exists a noise threshold
$\ell_{\max} > 0$ such that for every $0 \le \ell < \ell_{\max}$ there is a nonrandom horizon
$m_1 \in \mathbb{N}$ after which $x_{m k + j} \in (f^j(\hat{x}) - \varepsilon,
f^j(\hat{x}) + \varepsilon)$ almost surely for all $1 \le j \le k$. -/
theorem exists_noise_bound_ae_multPFOrbit_near_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Ω → ℝ} (hχ : ∀ᵐ ω ∂P, ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    {xHat : ℝ} (hxHat : xHat ∈ Set.Ioo 0 (pfThreshold f b k))
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
      ∃ m₁ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ k →
        multPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) := by
  set B := pfThreshold f b k
  set ν := pfControlParam f b k ((f^[k]) xHat)
  have hν_eq : ν = pfPsi f k xHat := by
    change pfControlParam f b k ((f^[k]) xHat) = pfPsi f k xHat
    rw [pfControlParam_def, pfIterInv_iterate hf k (Set.Ioo_subset_Icc_self hxHat)]
  have hν_mem : ν ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k B) :=
    hν_eq ▸ (bijOn_pfPsi_Ioo hf hk).mapsTo hxHat
  have hpsiInv_ν : pfPsiInv f b k ν = xHat := hν_eq ▸ pfPsiInv_pfPsi hf hk hxHat
  have hnhds_xHat : (⋂ j ∈ Finset.Icc 1 k,
      (f^[j]) ⁻¹' Set.Ioo ((f^[j]) xHat - ε / 2) ((f^[j]) xHat + ε / 2)) ∈ 𝓝 xHat := by
    rw [biInter_finset_mem]
    exact fun j _ ↦ ((continuousOn_iterate_nonneg hf j).continuousAt
      (Ici_mem_nhds hxHat.1)).preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hnhds_ν : (pfPsiInv f b k) ⁻¹' (⋂ j ∈ Finset.Icc 1 k,
      (f^[j]) ⁻¹' Set.Ioo ((f^[j]) xHat - ε / 2) ((f^[j]) xHat + ε / 2)) ∈ 𝓝 ν :=
    ((continuousOn_pfPsiInv_Ioo hf hk).continuousAt
      (Ioo_mem_nhds hν_mem.1 hν_mem.2)).preimage_mem_nhds (hpsiInv_ν ▸ hnhds_xHat)
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Metric.mem_nhds_iff.mp hnhds_ν
  let ℓMax := min ℓ₀ (min (pfPsi f k B - ν) (ν - pfPsi f k 0))
  refine ⟨ℓMax, lt_min hℓ₀_pos (lt_min (sub_pos.mpr hν_mem.2) (sub_pos.mpr hν_mem.1)), ?_⟩
  intro ℓ hℓ_nonneg hℓ_lt
  have hℓ_lt_ℓ₀ : ℓ < ℓ₀ := hℓ_lt.trans_le (min_le_left _ _)
  obtain ⟨hℓ_hi, hℓ_lo⟩ := lt_min_iff.mp (hℓ_lt.trans_le (min_le_right _ _))
  obtain ⟨m₁, hm₁⟩ := exists_varPFOrbit_mem_Ioo_of_le hf hf_pos hk
    (by linarith : pfPsi f k 0 < ν - ℓ) (by linarith : ν - ℓ ≤ ν + ℓ)
    (by linarith : ν + ℓ < pfPsi f k B) hx₀ (half_pos hε)
  have hball_lo : ν - ℓ ∈ Metric.ball ν ℓ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, show ν - ℓ - ν = -ℓ by ring, abs_neg,
      abs_of_nonneg hℓ_nonneg]
    exact hℓ_lt_ℓ₀
  have hball_hi : ν + ℓ ∈ Metric.ball ν ℓ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, show ν + ℓ - ν = ℓ by ring, abs_of_nonneg hℓ_nonneg]
    exact hℓ_lt_ℓ₀
  refine ⟨m₁, ?_⟩
  filter_upwards [hχ] with ω hω m hm j hj₁ hj₂
  have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩
  have hlo_near := (Set.mem_iInter₂.mp (hℓ₀ hball_lo) j hj_mem).1
  have hhi_near := (Set.mem_iInter₂.mp (hℓ₀ hball_hi) j hj_mem).2
  have horb := @hm₁ (fun n ↦ ν + ℓ * χ (n + 1) ω)
    (fun n ↦ mul_noise_mem_Icc_of_mem_Icc hℓ_nonneg (hω (n * k + 1))) m hm j hj₁ hj₂
  rw [← multPFOrbit_eq_varPFOrbit] at horb
  exact ⟨by linarith [horb.1], by linarith [horb.2]⟩

end StochasticMultiplicative

/-! ### `IsPFDensityNoise` and `IsPFUpperChargedNoise` Specializations -/

section NoiseModelSpecializations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ}

/-- Almost-sure forward invariance of $(\underline{y} - \varepsilon, \overline{y} + \varepsilon)$
for `multPFOrbit` under `IsPFDensityNoise` (without requiring strict
positivity of $f$ above $b_k$). -/
theorem IsPFDensityNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo
    (hχ : IsPFDensityNoise P χ ϕ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0)))
    (x₀ : ℝ) {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (multLowerBound f b k ν ℓ) (pfThreshold f b k - multUpperBound f b k ν ℓ)) :
    ∀ᵐ ω ∂P, ∀ (m₀ : ℕ),
      (ν + ℓ * χ (m₀ * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω (m₀ * k) ∈
        Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) →
      ∀ (d : ℕ),
        (ν + ℓ * χ ((m₀ + d) * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k) ∈
          Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) ∧
        ∀ j, 1 ≤ j → j ≤ k →
          multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k + j) ∈
            Set.Ioo ((f^[j]) (multLowerBound f b k ν ℓ - ε))
              ((f^[j]) (multUpperBound f b k ν ℓ + ε)) :=
  Papers.arxiv_2012_11071.ae_multPFOrbit_mem_Ioo_of_mem_Ioo hf hk hℓ
    hχ.ae_forall_mem_Icc x₀ hε₁ hε₂

/-- Under `IsPFDensityNoise`, `IsPFSlopeMap f b`, and strict positivity
$\forall x > 0,\; 0 < f(x)$, for any target parameter $x^*$, initial state $x_0 > 0$, admissible
noise amplitude $\ell \in (0, \min(\Psi_k(b_k) - \nu(x^*), \nu(x^*) - \Psi_k(0)))$, and
$\varepsilon > 0$, there exists a nonrandom horizon $m_0 \in \mathbb{N}$ after which every cycle
phase $x_{m k + j}$ ($1 \le j \le k$) stays in
$(f^j(\underline{y}) - \varepsilon, f^j(\overline{y}) + \varepsilon)$ almost surely. -/
theorem IsPFDensityNoise.exists_ae_multPFOrbit_blurred_cycle
    (hχ : IsPFDensityNoise P χ ϕ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k) {xStar x₀ ℓ : ℝ} (hx₀ : 0 < x₀)
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
      (pfControlParam f b k xStar - pfPsi f k 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₀, ∀ j, 1 ≤ j → j ≤ k →
      multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) (multLowerBound f b k (pfControlParam f b k xStar) ℓ) - ε)
          ((f^[j]) (multUpperBound f b k (pfControlParam f b k xStar) ℓ) + ε) :=
  exists_ae_multPFOrbit_mem_Ioo hf hf_pos hk hℓ hχ.ae_forall_mem_Icc hx₀ hε

/-- Under `IsPFDensityNoise`, `IsPFSlopeMap f b`, and strict positivity
$\forall x > 0,\; 0 < f(x)$, almost surely every cycle phase $x_{m k + j}$ ($1 \le j \le k$) is
eventually bounded above and below and satisfies
$f^j(\underline{y}) \le \liminf_{m \to \infty} x_{m k + j}$ and
$\limsup_{m \to \infty} x_{m k + j} \le f^j(\overline{y})$. -/
theorem IsPFDensityNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle
    (hχ : IsPFDensityNoise P χ ϕ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k) {xStar x₀ ℓ : ℝ} (hx₀ : 0 < x₀)
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
      (pfControlParam f b k xStar - pfPsi f k 0))) :
    ∀ᵐ ω ∂P, ∀ j, 1 ≤ j → j ≤ k →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      (f^[j]) (multLowerBound f b k (pfControlParam f b k xStar) ℓ) ≤
        Filter.liminf
          (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ≤
        (f^[j]) (multUpperBound f b k (pfControlParam f b k xStar) ℓ) :=
  ae_liminf_limsup_multPFOrbit_mem_Icc hf hf_pos hk hℓ hχ.ae_forall_mem_Icc hx₀

/-- Small-noise stabilization near the target $k$-cycle $\{f^j(\hat{x})\}_{j=1}^k$ under
`IsPFDensityNoise`. -/
theorem IsPFDensityNoise.exists_noise_bound_ae_multPFOrbit_near_cycle
    (hχ : IsPFDensityNoise P χ ϕ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {xHat : ℝ} (hxHat : xHat ∈ Set.Ioo 0 (pfThreshold f b k))
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
      ∃ m₁ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ k →
        multPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) :=
  Papers.arxiv_2012_11071.exists_noise_bound_ae_multPFOrbit_near_cycle hf hf_pos hk
    hχ.ae_forall_mem_Icc hxHat hx₀ hε

/-- Almost-sure forward invariance of $(\underline{y} - \varepsilon, \overline{y} + \varepsilon)$
for `multPFOrbit` under `IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_multPFOrbit_mem_Ioo_of_mem_Ioo
    (hχ : IsPFUpperChargedNoise P χ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {ν ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - ν) (ν - pfPsi f k 0)))
    (x₀ : ℝ) {ε : ℝ} (hε₁ : 0 < ε)
    (hε₂ : ε < min (multLowerBound f b k ν ℓ) (pfThreshold f b k - multUpperBound f b k ν ℓ)) :
    ∀ᵐ ω ∂P, ∀ (m₀ : ℕ),
      (ν + ℓ * χ (m₀ * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω (m₀ * k) ∈
        Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) →
      ∀ (d : ℕ),
        (ν + ℓ * χ ((m₀ + d) * k + 1) ω) * multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k) ∈
          Set.Ioo (multLowerBound f b k ν ℓ - ε) (multUpperBound f b k ν ℓ + ε) ∧
        ∀ j, 1 ≤ j → j ≤ k →
          multPFOrbit f k ν ℓ χ x₀ ω ((m₀ + d) * k + j) ∈
            Set.Ioo ((f^[j]) (multLowerBound f b k ν ℓ - ε))
              ((f^[j]) (multUpperBound f b k ν ℓ + ε)) :=
  Papers.arxiv_2012_11071.ae_multPFOrbit_mem_Ioo_of_mem_Ioo hf hk hℓ
    hχ.ae_forall_mem_Icc x₀ hε₁ hε₂

/-- Nonrandom finite-time almost-sure entry into the blurred $k$-cycle neighborhood under
`IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_ae_multPFOrbit_blurred_cycle
    (hχ : IsPFUpperChargedNoise P χ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k) {xStar x₀ ℓ : ℝ} (hx₀ : 0 < x₀)
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
      (pfControlParam f b k xStar - pfPsi f k 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₀, ∀ j, 1 ≤ j → j ≤ k →
      multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) (multLowerBound f b k (pfControlParam f b k xStar) ℓ) - ε)
          ((f^[j]) (multUpperBound f b k (pfControlParam f b k xStar) ℓ) + ε) :=
  exists_ae_multPFOrbit_mem_Ioo hf hf_pos hk hℓ hχ.ae_forall_mem_Icc hx₀ hε

/-- Almost-sure eventual boundedness and `liminf`/`limsup` blurred $k$-cycle bounds under
`IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle
    (hχ : IsPFUpperChargedNoise P χ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k) {xStar x₀ ℓ : ℝ} (hx₀ : 0 < x₀)
    (hℓ : ℓ ∈ Set.Ioo 0 (min (pfPsi f k (pfThreshold f b k) - pfControlParam f b k xStar)
      (pfControlParam f b k xStar - pfPsi f k 0))) :
    ∀ᵐ ω ∂P, ∀ j, 1 ≤ j → j ≤ k →
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j)) ∧
      (f^[j]) (multLowerBound f b k (pfControlParam f b k xStar) ℓ) ≤
        Filter.liminf
          (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ∧
      Filter.limsup
          (fun m ↦ multPFOrbit f k (pfControlParam f b k xStar) ℓ χ x₀ ω (m * k + j))
          Filter.atTop ≤
        (f^[j]) (multUpperBound f b k (pfControlParam f b k xStar) ℓ) :=
  ae_liminf_limsup_multPFOrbit_mem_Icc hf hf_pos hk hℓ hχ.ae_forall_mem_Icc hx₀

/-- Small-noise stabilization near the target $k$-cycle $\{f^j(\hat{x})\}_{j=1}^k$ under
`IsPFUpperChargedNoise`. -/
theorem IsPFUpperChargedNoise.exists_noise_bound_ae_multPFOrbit_near_cycle
    (hχ : IsPFUpperChargedNoise P χ) {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {xHat : ℝ} (hxHat : xHat ∈ Set.Ioo 0 (pfThreshold f b k))
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
      ∃ m₁ : ℕ, ∀ᵐ ω ∂P, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ k →
        multPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) :=
  Papers.arxiv_2012_11071.exists_noise_bound_ae_multPFOrbit_near_cycle hf hf_pos hk
    hχ.ae_forall_mem_Icc hxHat hx₀ hε

end NoiseModelSpecializations

/-! ### Truncated-Logistic Counterexample Without Strict Positivity & Non-Vacuity Witness -/

/-- Truncated logistic map $f(x) = \max(3 x (1 - x), 0)$ on $[0, \infty)$ (extended by $0$ on
$(-\infty, 0)$), which satisfies `IsPFSlopeMap` at $b = 1 / 2$ while vanishing on
$[1, \infty)$. -/
noncomputable def multCounterexampleMap (x : ℝ) : ℝ :=
  if 0 ≤ x then max (3 * x * (1 - x)) 0 else 0

/-- Definitional unfolding of `multCounterexampleMap`. -/
theorem multCounterexampleMap_def (x : ℝ) :
    multCounterexampleMap x = if 0 ≤ x then max (3 * x * (1 - x)) 0 else 0 := by rfl

@[simp]
theorem multCounterexampleMap_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    multCounterexampleMap x = max (3 * x * (1 - x)) 0 := by
  simp [multCounterexampleMap, hx]

@[simp]
theorem multCounterexampleMap_of_neg {x : ℝ} (hx : x < 0) :
    multCounterexampleMap x = 0 := by
  simp [multCounterexampleMap, not_le.mpr hx]

/-- `multCounterexampleMap` satisfies `IsPFSlopeMap` at threshold $b = 1 / 2$. -/
theorem isPFSlopeMap_multCounterexampleMap : IsPFSlopeMap multCounterexampleMap (1 / 2) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num [multCounterexampleMap], ?_, ?_,
    by norm_num [multCounterexampleMap], ?_⟩
  · intro x hx
    rw [multCounterexampleMap_of_nonneg hx]
    exact le_max_right _ _
  · have hcont : Continuous (fun x : ℝ ↦ max (3 * x * (1 - x)) (0 : ℝ)) :=
      ((continuous_const.mul continuous_id).mul
        (continuous_const.sub continuous_id)).max continuous_const
    exact hcont.continuousOn.congr fun x hx ↦ multCounterexampleMap_of_nonneg hx
  · intro x₁ hx₁ x₂ hx₂ hlt
    rw [multCounterexampleMap_of_nonneg hx₁.1.le, multCounterexampleMap_of_nonneg hx₂.1.le]
    have h1 : 0 < 3 * x₁ * (1 - x₁) := by nlinarith [hx₁.1, hx₁.2]
    have h2 : 0 < 3 * x₂ * (1 - x₂) := by nlinarith [hx₂.1, hx₂.2]
    rw [max_eq_left h1.le, max_eq_left h2.le]
    have hdiff : 3 * x₂ * (1 - x₂) - 3 * x₁ * (1 - x₁) =
        3 * (x₂ - x₁) * (1 - x₁ - x₂) := by ring
    linarith [mul_pos (by linarith : 0 < 3 * (x₂ - x₁))
      (by linarith [hx₁.2, hx₂.2] : 0 < 1 - x₁ - x₂)]
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [multCounterexampleMap_of_nonneg hx₁.1.le, multCounterexampleMap_of_nonneg hx₂.1.le]
    have h1 : 0 < 3 * x₁ * (1 - x₁) := by nlinarith [hx₁.1, hx₁.2]
    have h2 : 0 < 3 * x₂ * (1 - x₂) := by nlinarith [hx₂.1, hx₂.2]
    have eq1 : max (3 * x₁ * (1 - x₁)) 0 / x₁ = 3 * (1 - x₁) := by
      rw [max_eq_left h1.le, mul_right_comm, mul_div_cancel_right₀ _ hx₁.1.ne']
    have eq2 : max (3 * x₂ * (1 - x₂)) 0 / x₂ = 3 * (1 - x₂) := by
      rw [max_eq_left h2.le, mul_right_comm, mul_div_cancel_right₀ _ hx₂.1.ne']
    linarith
  · intro x hx
    have hx_pos : 0 < x := by linarith
    rw [multCounterexampleMap_of_nonneg hx_pos.le,
      show multCounterexampleMap (1 / 2) / (1 / 2) = 3 / 2 by norm_num [multCounterexampleMap]]
    rcases le_or_gt (3 * x * (1 - x)) 0 with hnonpos | hpos
    · rw [max_eq_right hnonpos, zero_div]; norm_num
    · rw [max_eq_left hpos.le, mul_right_comm, mul_div_cancel_right₀ _ hx_pos.ne']; linarith

private lemma pfPsi_multCounterexampleMap_zero :
    pfPsi multCounterexampleMap 1 0 = 1 / 3 := by
  have htend1 :=
    isPFSlopeMap_multCounterexampleMap.tendsto_div_iterate_nhdsWithin_Ioi_zero le_rfl
  have hcont : ContinuousAt (fun y : ℝ ↦ 1 / (3 * (1 - y))) 0 :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (by norm_num)
  have htend2 : Tendsto (fun y : ℝ ↦ 1 / (3 * (1 - y))) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun y : ℝ ↦ y / (multCounterexampleMap^[1]) y) =ᶠ[𝓝[>] 0]
      (fun y : ℝ ↦ 1 / (3 * (1 - y))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have hpos : 0 < 3 * y * (1 - y) := by nlinarith [hy.1, hy.2]
    rw [Function.iterate_one, multCounterexampleMap_of_nonneg hy.1.le, max_eq_left hpos.le]
    field_simp [hy.1.ne']
  exact tendsto_nhds_unique htend1 (htend2.congr' heq.symm)

private lemma multPFOrbit_multCounterexampleMap_eq_zero {ℓ : ℝ} (hℓ_nonneg : 0 ≤ ℓ)
    (hℓ_le : ℓ ≤ 1 / 12) {ω : UniformSymmSampleSpace}
    (hω : ∀ n, uniformSymmNoise n ω ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) :
    multPFOrbit multCounterexampleMap 1 (1 / 2) ℓ uniformSymmNoise 4 ω (m + 1) = 0 := by
  induction m with
  | zero =>
    rw [multPFOrbit_succ_of_dvd _ _ _ _ _ _ (dvd_zero 1), multPFOrbit_zero]
    have hu_ge_one : 1 ≤ (1 / 2 + ℓ * uniformSymmNoise 1 ω) * 4 := by
      nlinarith [(hω 1).1, (hω 1).2]
    rw [multCounterexampleMap_of_nonneg (by linarith),
      max_eq_right (by nlinarith : 3 * ((1 / 2 + ℓ * uniformSymmNoise 1 ω) * 4) *
        (1 - (1 / 2 + ℓ * uniformSymmNoise 1 ω) * 4) ≤ 0)]
  | succ m ih =>
    rw [multPFOrbit_succ_of_dvd _ _ _ _ _ _ (one_dvd (m + 1)), ih, mul_zero]
    norm_num [multCounterexampleMap]

private lemma not_ae_false_uniformSymm
    (h : ∀ᵐ _ : UniformSymmSampleSpace ∂uniformSymmMeasure, False) : False := by
  have h0 : uniformSymmMeasure Set.univ = 0 := by simpa using ae_iff.mp h
  exact one_ne_zero (measure_univ.symm.trans h0)

/-- Without strict positivity $\forall x > 0,\; 0 < f(x)$, global absorption from $x_0 = 4 > 0$
fails for `multCounterexampleMap` on (`uniformSymmMeasure`,
`uniformSymmNoise`) at $\hat{x} = 1 / 3 \in (0, b_1)$,
$x^* = f(\hat{x}) = 2 / 3 \in (0, f(b))$, and $\nu = \nu(x^*) = 1 / 2$, both for fixed admissible
noise $\ell_0 = 1 / 12$ and in the small-noise regime $\varepsilon = 1 / 3$. -/
theorem refute_multPFOrbit_without_positivity :
    let f := multCounterexampleMap
    let b : ℝ := 1 / 2
    let xHat : ℝ := 1 / 3
    let xStar : ℝ := f xHat
    let ν : ℝ := pfControlParam f b 1 xStar
    let ℓ₀ : ℝ := 1 / 12
    IsPFSlopeMap f b ∧
    IsPFDensityNoise uniformSymmMeasure uniformSymmNoise uniformSymmDensity ∧
    xHat ∈ Set.Ioo 0 (pfThreshold f b 1) ∧
    xStar ∈ Set.Ioo 0 (f b) ∧
    ℓ₀ ∈ Set.Ioo 0 (min (pfPsi f 1 (pfThreshold f b 1) - ν) (ν - pfPsi f 1 0)) ∧
    0 < f (multLowerBound f b 1 ν ℓ₀) ∧
    (∀ᵐ ω ∂uniformSymmMeasure, ∀ m : ℕ,
      multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m + 1) = 0) ∧
    (∀ᵐ ω ∂uniformSymmMeasure,
      Filter.liminf (fun m ↦ multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m * 1 + 1))
        Filter.atTop < f (multLowerBound f b 1 ν ℓ₀)) ∧
    (¬ ∃ m₀ : ℕ, ∀ᵐ ω ∂uniformSymmMeasure, ∀ m ≥ m₀,
      multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m * 1 + 1) ∈
        Set.Ioo (f (multLowerBound f b 1 ν ℓ₀) - f (multLowerBound f b 1 ν ℓ₀) / 2)
          (f (multUpperBound f b 1 ν ℓ₀) + f (multLowerBound f b 1 ν ℓ₀) / 2)) ∧
    (¬ ∃ ℓMax > 0, ∀ ℓ, 0 ≤ ℓ → ℓ < ℓMax →
      ∃ m₁ : ℕ, ∀ᵐ ω ∂uniformSymmMeasure, ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ 1 →
        multPFOrbit f 1 ν ℓ uniformSymmNoise 4 ω (m * 1 + j) ∈
          Set.Ioo ((f^[j]) xHat - 1 / 3) ((f^[j]) xHat + 1 / 3)) := by
  let f := multCounterexampleMap
  let b : ℝ := 1 / 2
  let xHat : ℝ := 1 / 3
  let xStar : ℝ := f xHat
  let ν : ℝ := pfControlParam f b 1 xStar
  let ℓ₀ : ℝ := 1 / 12
  have hf : IsPFSlopeMap f b := isPFSlopeMap_multCounterexampleMap
  have hb1 : pfThreshold f b 1 = 1 / 2 := hf.pfThreshold_one
  have hfb : f b = 3 / 4 := by norm_num [f, b, multCounterexampleMap]
  have hxStar_val : xStar = 2 / 3 := by norm_num [xStar, f, xHat, multCounterexampleMap]
  have hxHat_mem : xHat ∈ Set.Ioo 0 (pfThreshold f b 1) := by rw [hb1]; norm_num [xHat]
  have hxStar_mem : xStar ∈ Set.Ioo 0 (f b) := by rw [hxStar_val, hfb]; norm_num
  have hν_val : ν = 1 / 2 := by
    have hiter : pfIterInv f b 1 xStar = xHat :=
      pfIterInv_iterate hf 1 (Set.Ioo_subset_Icc_self hxHat_mem)
    change pfControlParam f b 1 xStar = 1 / 2
    rw [pfControlParam_def, hiter, pfPsi_of_pos f 1 (by norm_num [xHat]), Function.iterate_one,
      show f xHat = xStar from rfl, hxStar_val]
    norm_num [xHat]
  have hpsi_b1 : pfPsi f 1 (pfThreshold f b 1) = 2 / 3 := by
    rw [pfPsi_threshold_eq hf, hb1, hfb]; norm_num
  have hℓ₀_mem : ℓ₀ ∈ Set.Ioo 0 (min (pfPsi f 1 (pfThreshold f b 1) - ν) (ν - pfPsi f 1 0)) := by
    rw [hpsi_b1, hν_val, pfPsi_multCounterexampleMap_zero]; norm_num [ℓ₀]
  have hy_lo_pos : 0 < f (multLowerBound f b 1 ν ℓ₀) := by
    have hlo_lt := (multLowerBound_lt_multUpperBound hf le_rfl hℓ₀_mem).trans
      (multUpperBound_lt_pfThreshold hf le_rfl hℓ₀_mem)
    rw [hb1] at hlo_lt
    exact hf.pos_of_mem_Ioc ⟨multLowerBound_pos hf le_rfl hℓ₀_mem, hlo_lt.le⟩
  have hae_zero : ∀ᵐ ω ∂uniformSymmMeasure, ∀ m : ℕ,
      multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m + 1) = 0 := by
    filter_upwards [isPFDensityNoise_uniformSymm.ae_forall_mem_Icc] with ω hω m
    rw [hν_val]
    exact multPFOrbit_multCounterexampleMap_eq_zero (by norm_num [ℓ₀]) le_rfl hω m
  refine ⟨hf, isPFDensityNoise_uniformSymm, hxHat_mem, hxStar_mem, hℓ₀_mem, hy_lo_pos, hae_zero,
    ?_, ?_, ?_⟩
  · filter_upwards [hae_zero] with ω hω
    have hconst : (fun m ↦ multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m * 1 + 1)) =
        fun _ ↦ (0 : ℝ) := funext fun m ↦ by simpa using hω m
    rw [hconst, liminf_const]
    exact hy_lo_pos
  · rintro ⟨m₀, hm₀⟩
    refine not_ae_false_uniformSymm ?_
    filter_upwards [hae_zero, hm₀] with ω hω₁ hω₂
    have hmem := hω₂ m₀ le_rfl
    have hz : multPFOrbit f 1 ν ℓ₀ uniformSymmNoise 4 ω (m₀ * 1 + 1) = 0 := by simpa using hω₁ m₀
    rw [hz] at hmem
    linarith [hmem.1, hy_lo_pos]
  · rintro ⟨ℓMax, hℓMax_pos, hprop⟩
    let ℓ := min (ℓMax / 2) (1 / 12)
    have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓMax_pos) (by norm_num)
    obtain ⟨m₁, hm₁⟩ := hprop ℓ hℓ_pos.le ((min_le_left _ _).trans_lt (half_lt_self hℓMax_pos))
    refine not_ae_false_uniformSymm ?_
    filter_upwards [isPFDensityNoise_uniformSymm.ae_forall_mem_Icc, hm₁] with ω hω₁ hω₂
    have hmem := hω₂ m₁ le_rfl 1 le_rfl le_rfl
    have hz : multPFOrbit f 1 ν ℓ uniformSymmNoise 4 ω (m₁ * 1 + 1) = 0 := by
      rw [Nat.mul_one, hν_val]
      exact multPFOrbit_multCounterexampleMap_eq_zero hℓ_pos.le (min_le_right _ _) hω₁ m₁
    change multPFOrbit f 1 ν ℓ uniformSymmNoise 4 ω (m₁ * 1 + 1) ∈
      Set.Ioo ((f^[1]) xHat - 1 / 3) ((f^[1]) xHat + 1 / 3) at hmem
    rw [hz, Function.iterate_one, show f xHat = xStar from rfl, hxStar_val] at hmem
    linarith [hmem.1]

/-- Beverton–Holt map $f(x) = 5 x / (1 + x)$ on $[0, \infty)$ (extended by $0$ on $(-\infty, 0)$),
satisfying both `IsPFSlopeMap` at $b = 1$ and strict positivity on $(0, \infty)$. -/
noncomputable def multPositiveExampleMap (x : ℝ) : ℝ :=
  if 0 ≤ x then 5 * x / (1 + x) else 0

/-- Definitional unfolding of `multPositiveExampleMap`. -/
theorem multPositiveExampleMap_def (x : ℝ) :
    multPositiveExampleMap x = if 0 ≤ x then 5 * x / (1 + x) else 0 := by rfl

/-- `multPositiveExampleMap` satisfies `IsPFSlopeMap` at threshold $b = 1$. -/
theorem isPFSlopeMap_multPositiveExampleMap : IsPFSlopeMap multPositiveExampleMap 1 := by
  refine ⟨zero_lt_one, ?_, ?_, by simp [multPositiveExampleMap], ?_, ?_,
    by norm_num [multPositiveExampleMap], ?_⟩
  · intro x hx
    rw [Set.mem_Ici] at hx ⊢
    simp only [multPositiveExampleMap, hx, ↓reduceIte]
    exact div_nonneg (by linarith) (by linarith)
  · have hcont : ContinuousOn (fun x : ℝ ↦ 5 * x / (1 + x)) (Set.Ici 0) :=
      (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add continuousOn_id) fun x hx ↦ by linarith [Set.mem_Ici.mp hx]
    exact hcont.congr fun x hx ↦ by simp [multPositiveExampleMap, Set.mem_Ici.mp hx]
  · intro x₁ hx₁ x₂ hx₂ hlt
    simp only [multPositiveExampleMap, hx₁.1.le, hx₂.1.le, ↓reduceIte]
    rw [div_lt_div_iff₀ (by linarith [hx₁.1]) (by linarith [hx₂.1])]
    nlinarith
  · intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    simp only [multPositiveExampleMap, hx₁.1.le, hx₂.1.le, ↓reduceIte]
    have h1 : 5 * x₁ / (1 + x₁) / x₁ = 5 / (1 + x₁) := by field_simp [hx₁.1.ne']
    have h2 : 5 * x₂ / (1 + x₂) / x₂ = 5 / (1 + x₂) := by field_simp [hx₂.1.ne']
    rw [h1, h2]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [hx₁.1]) (by linarith)
  · intro x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    simp only [multPositiveExampleMap, hx_pos.le, zero_le_one, ↓reduceIte]
    have h1 : 5 * x / (1 + x) / x = 5 / (1 + x) := by field_simp [hx_pos.ne']
    rw [h1, div_lt_iff₀ (by linarith)]
    linarith

/-- `multPositiveExampleMap` is strictly positive on $(0, \infty)$. -/
theorem multPositiveExampleMap_pos : ∀ x > 0, 0 < multPositiveExampleMap x := by
  intro x hx
  simp only [multPositiveExampleMap, hx.le, ↓reduceIte]
  exact div_pos (by linarith) (by linarith)

/-- Joint non-vacuity witness instantiating
`IsPFDensityNoise.ae_liminf_limsup_multPFOrbit_blurred_cycle` on
`multPositiveExampleMap` with $b = 1$, period $k = 2$, target $x^* = 2 \in (0, f(1))$,
initial condition $x_0 = 10 > 0$, and (`uniformSymmMeasure`,
`uniformSymmNoise`). -/
theorem nonvacuous_multPFOrbit :
    ∃ (f : ℝ → ℝ) (b xStar x₀ ℓ : ℝ),
      IsPFSlopeMap f b ∧
      (∀ x > 0, 0 < f x) ∧
      xStar ∈ Set.Ioo 0 (f b) ∧
      0 < x₀ ∧
      ℓ ∈ Set.Ioo 0 (min (pfPsi f 2 (pfThreshold f b 2) - pfControlParam f b 2 xStar)
        (pfControlParam f b 2 xStar - pfPsi f 2 0)) ∧
      (∀ j, 1 ≤ j → j ≤ 2 →
        (f^[j]) (pfIterInv f b 2 xStar) ∈
          Set.Ioo ((f^[j]) (multLowerBound f b 2 (pfControlParam f b 2 xStar) ℓ))
            ((f^[j]) (multUpperBound f b 2 (pfControlParam f b 2 xStar) ℓ))) ∧
      (∀ᵐ ω ∂uniformSymmMeasure, ∀ j, 1 ≤ j → j ≤ 2 →
        Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
          (fun m ↦ multPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise x₀ ω
            (m * 2 + j)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun m ↦ multPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise x₀ ω
            (m * 2 + j)) ∧
        (f^[j]) (multLowerBound f b 2 (pfControlParam f b 2 xStar) ℓ) ≤
          Filter.liminf
            (fun m ↦ multPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise x₀ ω
              (m * 2 + j))
            Filter.atTop ∧
        Filter.limsup
            (fun m ↦ multPFOrbit f 2 (pfControlParam f b 2 xStar) ℓ uniformSymmNoise x₀ ω
              (m * 2 + j))
            Filter.atTop ≤
          (f^[j]) (multUpperBound f b 2 (pfControlParam f b 2 xStar) ℓ)) := by
  let f := multPositiveExampleMap
  let b : ℝ := 1
  let xStar : ℝ := 2
  have hf : IsPFSlopeMap f b := isPFSlopeMap_multPositiveExampleMap
  have hk : 1 ≤ (2 : ℕ) := by decide
  have hxStar : xStar ∈ Set.Ioo 0 (f b) := by
    norm_num [xStar, f, b, multPositiveExampleMap]
  let M := min (pfPsi f 2 (pfThreshold f b 2) - pfControlParam f b 2 xStar)
    (pfControlParam f b 2 xStar - pfPsi f 2 0)
  have hM_pos : 0 < M := multNoiseBound_pos hf hk hxStar
  let ℓ := M / 2
  have hℓ : ℓ ∈ Set.Ioo 0 M := ⟨half_pos hM_pos, half_lt_self hM_pos⟩
  refine ⟨f, b, xStar, 10, ℓ, hf, multPositiveExampleMap_pos, hxStar, by norm_num, hℓ,
    fun j _ hj₂ ↦ iterate_pfIterInv_mem_Ioo_multBounds hf hk hxStar hℓ hj₂,
    isPFDensityNoise_uniformSymm.ae_liminf_limsup_multPFOrbit_blurred_cycle hf
      multPositiveExampleMap_pos hk (by norm_num) hℓ⟩

end Papers.arxiv_2012_11071
