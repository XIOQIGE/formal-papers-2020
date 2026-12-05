module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.MainResult

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Regimes, Trace Complexity, and Identity-Matrix Compression

This module formalizes the asymptotic regime remarks and identity-matrix benchmark from Section 3
of Paria Abbasi, Andreas Klingler, and Tim Netzer, *Approximate Completely Positive Semidefinite
Rank* (`arXiv:2012.06471`, `main.tex`, lines 398–420):

1. **Asymptotic regime comparison and hidden complexity**: for fixed $\varepsilon > 0$, the
   logarithmic bound $(6\ell)^4 \log(n \lceil 18 L \ell^2 / \varepsilon^2 \rceil + 1) /
   \varepsilon^2$ is eventually smaller than $n \lceil 9 L \ell^2 / (2 \varepsilon^2) \rceil$ as
   $n \to \infty$, whereas for fixed $n \ge 1$ the linear bound is eventually smaller as
   $\varepsilon \to 0^+$. Moreover, $\ell = \max_i \mathrm{tr}(A_i)$ can grow as $\sqrt{d}$ across
   Gram representations, while $\ell \le L$ holds whenever all nonzero eigenvalues satisfy
   $\lambda \ge 1$.
2. **Identity matrix $I_n$**: rank-one orthogonal-projection Gram representation by elementary
   matrices $E_{ii}$, logarithmic `cpsdRank` approximation, asymptotic strict compression below
   $\mathrm{cpsd\text{-}rank}(I_n) = n$, concrete compression at $\varepsilon = 1 / 10$,
   $n = 2.9 \times 10^6$, and the $\varepsilon = 1 / 2$ crossover between $80\,000$ and $83\,000$.

## Main declarations

- `Papers.arxiv_2012_06471.eventually_cpsdRank_log_bound_lt_atTop`,
  `Papers.arxiv_2012_06471.eventually_cpsdRank_linear_bound_lt_nhdsWithin`,
  `Papers.arxiv_2012_06471.exists_posSemidef_gram_one_trace_eq_sqrt`,
  `Papers.arxiv_2012_06471.trace_le_of_one_le_eigenvalues`,
  `Papers.arxiv_2012_06471.sup_trace_le_of_one_le_eigenvalues`.
- `Papers.arxiv_2012_06471.posSemidef_single_self_one`,
  `Papers.arxiv_2012_06471.rank_single_self_one`,
  `Papers.arxiv_2012_06471.one_apply_eq_trace_single_mul`,
  `Papers.arxiv_2012_06471.one_single_gram_repr`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_approx_one`,
  `Papers.arxiv_2012_06471.eventually_exists_cpsdRank_lt_one`,
  `Papers.arxiv_2012_06471.cpsdRank_log_bound_lt_2900000`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_lt_one_2900000`,
  `Papers.arxiv_2012_06471.exists_cpsdRank_lt_one_2900000_of_proj`,
  `Papers.arxiv_2012_06471.lt_cpsdRank_log_bound_80000`,
  `Papers.arxiv_2012_06471.cpsdRank_log_bound_lt_83000`.

## Source correspondence

`main.tex`, Section 3 (lines 398–420):
- `\label{RemCP}` ($i$) (lines 398–399): `eventually_cpsdRank_log_bound_lt_atTop`,
  `eventually_cpsdRank_linear_bound_lt_nhdsWithin`.
- `\label{RemCP}` ($iii$) (lines 404–405): `exists_posSemidef_gram_one_trace_eq_sqrt`,
  `trace_le_of_one_le_eigenvalues`, `sup_trace_le_of_one_le_eigenvalues`.
- Identity-matrix example (lines 419–420): `one_single_gram_repr`, `exists_cpsdRank_approx_one`,
  `eventually_exists_cpsdRank_lt_one`, `cpsdRank_log_bound_lt_2900000`,
  `exists_cpsdRank_lt_one_2900000`, `exists_cpsdRank_lt_one_2900000_of_proj`,
  `lt_cpsdRank_log_bound_80000`, `cpsdRank_log_bound_lt_83000`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix

/-! ### 1. Asymptotic regime comparison and hidden complexity of Gram representations -/

section RegimeAndComplexity

private lemma eventually_const_mul_log_lt_atTop {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ a * Real.log ((n : ℝ) * b + 1) < (n : ℝ) * c := by
  let K : ℝ := a * (2 * √(b + 1)) / c
  refine Filter.eventually_atTop.mpr ⟨max 1 ⌈K ^ 2⌉₊, fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 ⌈K ^ 2⌉₊).trans hn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hK_le : K ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le <|
    (Nat.le_ceil (K ^ 2)).trans (by exact_mod_cast (le_max_right 1 ⌈K ^ 2⌉₊).trans hn)
  have hy_pos : 0 < (n : ℝ) * b + 1 := by positivity
  have hy_le : (n : ℝ) * b + 1 ≤ (n : ℝ) * (b + 1) := by linarith
  have hlog : Real.log ((n : ℝ) * b + 1) < 2 * √(b + 1) * √(n : ℝ) := by
    have hlog_sq : Real.log ((n : ℝ) * b + 1) = 2 * Real.log √((n : ℝ) * b + 1) := by
      conv_lhs => rw [← Real.sq_sqrt hy_pos.le]
      simp
    have hlt : Real.log ((n : ℝ) * b + 1) < 2 * √((n : ℝ) * b + 1) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)]
    calc Real.log ((n : ℝ) * b + 1)
      _ < 2 * √((n : ℝ) * b + 1) := hlt
      _ ≤ 2 * √((n : ℝ) * (b + 1)) := by gcongr
      _ = 2 * √(b + 1) * √(n : ℝ) := by rw [Real.sqrt_mul hn_pos.le]; ring
  calc a * Real.log ((n : ℝ) * b + 1)
    _ < a * (2 * √(b + 1) * √(n : ℝ)) := mul_lt_mul_of_pos_left hlog ha
    _ = K * c * √(n : ℝ) := by dsimp only [K]; field_simp [hc.ne']
    _ ≤ √(n : ℝ) * c * √(n : ℝ) := by gcongr
    _ = (n : ℝ) * c := by
        calc √(n : ℝ) * c * √(n : ℝ) = (√(n : ℝ) * √(n : ℝ)) * c := by ring
          _ = (n : ℝ) * c := by rw [Real.mul_self_sqrt hn_pos.le]

/-- **Large-$n$ regime**: for fixed positive parameters `ℓ`, `L`, and `ε`, eventually as `n → ∞`
the Johnson–Lindenstrauss logarithmic rank bound is strictly smaller than the linear-in-`n` bound
`n * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊`. -/
theorem eventually_cpsdRank_log_bound_lt_atTop {ℓ L ε : ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (6 * ℓ) ^ 4 * Real.log ((n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2 <
        (n : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) := by
  have hM₁ : 0 < (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hM₂ : 0 < (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  refine (eventually_const_mul_log_lt_atTop (a := (6 * ℓ) ^ 4 / ε ^ 2) (by positivity) hM₂
    hM₁).mono fun n ⟨_, hlt⟩ ↦ ?_
  rwa [div_mul_eq_mul_div] at hlt

/-- **Small-$\varepsilon$ regime**: for fixed dimension `1 ≤ n` and positive `ℓ`, `L`, eventually as
`ε → 0⁺` in `nhdsWithin 0 (Set.Ioi 0)` the linear-in-`n` bound `n * ⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊`
is strictly smaller than the logarithmic bound. -/
theorem eventually_cpsdRank_linear_bound_lt_nhdsWithin {n : ℕ} (hn : 1 ≤ n) {ℓ L : ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (n : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) <
        (6 * ℓ) ^ 4 * Real.log ((n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2 := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let B : ℝ := (n : ℝ) * (9 * L * ℓ ^ 2 / 2 + 1)
  let E : ℝ := Real.exp (B / (6 * ℓ) ^ 4)
  have hE_pos : 0 < E := Real.exp_pos _
  let δ : ℝ := min 1 √(18 * L * ℓ ^ 2 / E)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  refine eventually_nhdsWithin_iff.mpr
    (Filter.eventually_of_mem (Iio_mem_nhds hδ_pos) fun ε hεδ hε_pos ↦ ?_)
  replace hε_pos : 0 < ε := hε_pos
  have hε_lt_one : ε < 1 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε_lt_sqrt : ε < √(18 * L * ℓ ^ 2 / E) := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε_sq_lt_one : ε ^ 2 < 1 := by nlinarith
  have hceil_lt : (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) < 9 * L * ℓ ^ 2 / (2 * ε ^ 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlhs : (n : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2 < B := by
    have hmul : (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2 < 9 * L * ℓ ^ 2 / 2 + 1 := by
      have h1 : (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2 < 9 * L * ℓ ^ 2 / 2 + ε ^ 2 := by
        calc (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2
          _ < (9 * L * ℓ ^ 2 / (2 * ε ^ 2) + 1) * ε ^ 2 :=
              mul_lt_mul_of_pos_right hceil_lt hε_sq_pos
          _ = 9 * L * ℓ ^ 2 / 2 + ε ^ 2 := by field_simp [hε_sq_pos.ne']
      linarith
    calc (n : ℝ) * (⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2
      _ = (n : ℝ) * ((⌈9 * L * ℓ ^ 2 / (2 * ε ^ 2)⌉₊ : ℝ) * ε ^ 2) := by ring
      _ < (n : ℝ) * (9 * L * ℓ ^ 2 / 2 + 1) := mul_lt_mul_of_pos_left hmul (by positivity)
  have hE_lt : E < (n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1 := by
    have hsq : ε ^ 2 < 18 * L * ℓ ^ 2 / E := by
      calc ε ^ 2 < √(18 * L * ℓ ^ 2 / E) ^ 2 := sq_lt_sq' (by linarith) hε_lt_sqrt
        _ = 18 * L * ℓ ^ 2 / E := Real.sq_sqrt (by positivity)
    have hE1 : E < 18 * L * ℓ ^ 2 / ε ^ 2 := by
      rw [lt_div_iff₀ hε_sq_pos]; linarith [(lt_div_iff₀ hE_pos).mp hsq]
    have hceil_ge : 18 * L * ℓ ^ 2 / ε ^ 2 ≤ (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hn_ge : (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) ≤ (n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hn_cast
    linarith
  have hrhs : B < (6 * ℓ) ^ 4 * Real.log ((n : ℝ) * (⌈18 * L * ℓ ^ 2 / ε ^ 2⌉₊ : ℝ) + 1) := by
    have hlog := Real.log_lt_log hE_pos hE_lt
    rw [show E = Real.exp (B / (6 * ℓ) ^ 4) from rfl, Real.log_exp] at hlog
    exact (div_lt_iff₀' (by positivity)).mp hlog
  exact (lt_div_iff₀ hε_sq_pos).mpr (hlhs.trans hrhs)

/-- **Non-uniqueness of trace complexity across Gram representations**: for every `d ≥ 1`, the
`1 × 1` identity matrix admits the `d × d` positive semidefinite Gram factor `(1 / √d) • 1` whose
trace is `√d`, showing that `max_i (A i).trace` can grow as `√d` at fixed `M`. -/
theorem exists_posSemidef_gram_one_trace_eq_sqrt {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Fin 1 → Matrix (Fin d) (Fin d) ℝ,
      (A 0).PosSemidef ∧
      (∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = (A i * A j).trace) ∧
      (A 0).trace = √(d : ℝ) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let A : Fin 1 → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ (1 / √(d : ℝ)) • 1
  refine ⟨A, PosSemidef.one.smul (by positivity), fun i j ↦ ?_, ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [A, Matrix.one_apply_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt hd_pos.le, one_div_mul_cancel hd_pos.ne']
  · simp only [A, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [one_div_mul_eq_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hd_pos.le]

/-- **Pointwise trace bound under eigenvalue lower bound `λ ≥ 1`**: if `A : ι → Matrix (Fin d)
(Fin d) ℝ` is a positive semidefinite Gram representation of `M` such that every nonzero eigenvalue
of `A i` is at least `1`, then `(A i).trace ≤ M i i`. -/
theorem trace_le_of_one_le_eigenvalues {ι : Type*} {d : ℕ} {M : Matrix ι ι ℝ}
    {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace)
    (heig : ∀ i k, (hA i).isHermitian.eigenvalues k ≠ 0 → 1 ≤ (hA i).isHermitian.eigenvalues k)
    (i : ι) : (A i).trace ≤ M i i := by
  let hH := (hA i).isHermitian
  let lam := hH.eigenvalues
  have htr : (A i).trace = ∑ k : Fin d, lam k := by
    simpa [lam, hH] using hH.trace_eq_sum_eigenvalues
  have hsq : (A i * A i).trace = ∑ k : Fin d, lam k * lam k := by
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (RCLike.ofReal ∘ lam)
    have hspec : A i = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
        hH.eigenvectorUnitary D := hH.spectral_theorem
    have hmul : A i * A i = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
        hH.eigenvectorUnitary (D * D) := by
      conv_lhs => rw [hspec]
      exact (map_mul _ D D).symm
    rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rw [hM i i, htr, hsq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : lam k = 0
  · simp [hk]
  · nlinarith [heig i k hk, (hA i).eigenvalues_nonneg k]

/-- **Uniform trace-to-diagonal bound (`ℓ ≤ L`) under eigenvalue lower bound `λ ≥ 1`**: if every
nonzero eigenvalue of every positive semidefinite Gram factor `A i` is at least `1`, then
`sup'_i (A i).trace ≤ sup'_i M i i`. -/
theorem sup_trace_le_of_one_le_eigenvalues {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℝ} {A : ι → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hM : ∀ i j, M i j = (A i * A j).trace)
    (heig : ∀ i k, (hA i).isHermitian.eigenvalues k ≠ 0 → 1 ≤ (hA i).isHermitian.eigenvalues k) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (A i).trace) ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ M i i :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    (trace_le_of_one_le_eigenvalues hA hM heig i).trans
      (Finset.le_sup' (fun j ↦ M j j) (Finset.mem_univ i))

end RegimeAndComplexity

/-! ### 2. Identity matrix $I_n$: logarithmic approximation and concrete rank compression -/

section IdentityCompression

/-- Every elementary diagonal matrix unit `Matrix.single i i (1 : ℝ)` is positive semidefinite. -/
theorem posSemidef_single_self_one {n : ℕ} (i : Fin n) :
    (Matrix.single i i (1 : ℝ)).PosSemidef := by
  have hdiag : Matrix.single i i (1 : ℝ) = Matrix.diagonal (Pi.single i (1 : ℝ)) := by
    ext p q; rw [Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]
    by_cases hp : i = p <;> by_cases hq : i = q <;> simp [hp, hq, eq_comm]
  rw [hdiag]
  exact PosSemidef.diagonal fun k ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num

private lemma single_self_one_mul_self {n : ℕ} (i : Fin n) :
    Matrix.single i i (1 : ℝ) * Matrix.single i i (1 : ℝ) = Matrix.single i i (1 : ℝ) := by
  simp

/-- Every elementary diagonal matrix unit `Matrix.single i i (1 : ℝ)` has rank `1`. -/
theorem rank_single_self_one {n : ℕ} (i : Fin n) :
    (Matrix.single i i (1 : ℝ)).rank = 1 := by
  refine le_antisymm ?_ ?_
  · have hvec : Matrix.single i i (1 : ℝ) =
        Matrix.vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) := by
      ext p q; rw [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply, Pi.single_apply]
      by_cases hp : i = p <;> by_cases hq : i = q <;> simp [hp, hq, eq_comm]
    rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
  · have hsub : (Matrix.single i i (1 : ℝ)).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp
    simpa [hsub] using Matrix.rank_submatrix_le (Matrix.single i i (1 : ℝ))
      (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)

/-- Orthogonal-projection Gram representation of `(1 : Matrix (Fin n) (Fin n) ℝ)` by the elementary
matrices `Matrix.single i i (1 : ℝ)`. -/
theorem one_apply_eq_trace_single_mul {n : ℕ} (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      (Matrix.single i i (1 : ℝ) * Matrix.single j j (1 : ℝ)).trace := by
  rw [Matrix.one_apply, Matrix.trace_single_mul, one_smul, Matrix.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma sup_trace_single_self_one {n : ℕ} [NeZero n] :
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ (Matrix.single i i (1 : ℝ)).trace) =
      1 := by
  have htr : ∀ i : Fin n, (Matrix.single i i (1 : ℝ)).trace = 1 := fun i ↦ by simp [Matrix.trace]
  simp_rw [htr]; exact Finset.sup'_const Finset.univ_nonempty 1

private lemma sup_diag_one {n : ℕ} [NeZero n] :
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i i) =
      1 := by
  simp [Finset.sup'_const]

/-- **Elementary Rank-One Projection Gram Representation of $I_n$**: for `[NeZero n]`, the
elementary matrices `Matrix.single i i (1 : ℝ)` (`i : Fin n`) are rank-one positive semidefinite
orthogonal projections forming a Gram representation of `(1 : Matrix (Fin n) (Fin n) ℝ)` with
`ℓ = 1`, `L = 1`, and `cpsdRank (1 : Matrix (Fin n) (Fin n) ℝ) = n`. -/
theorem one_single_gram_repr (n : ℕ) [NeZero n] :
    (∀ i : Fin n, (Matrix.single i i (1 : ℝ)).PosSemidef) ∧
    (∀ i : Fin n, Matrix.single i i (1 : ℝ) * Matrix.single i i (1 : ℝ) =
      Matrix.single i i (1 : ℝ)) ∧
    (∀ i : Fin n, (Matrix.single i i (1 : ℝ)).rank = 1) ∧
    (∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j =
      (Matrix.single i i (1 : ℝ) * Matrix.single j j (1 : ℝ)).trace) ∧
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      (Matrix.single i i (1 : ℝ)).trace) = 1 ∧
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
      (1 : Matrix (Fin n) (Fin n) ℝ) i i) = 1 ∧
    cpsdRank (1 : Matrix (Fin n) (Fin n) ℝ) = n :=
  ⟨posSemidef_single_self_one, single_self_one_mul_self, rank_single_self_one,
    one_apply_eq_trace_single_mul, sup_trace_single_self_one, sup_diag_one, by simp [cpsdRank_one]⟩

/-- **Logarithmic `cpsdRank` approximation of the identity matrix**: for `[NeZero n]` and every
`0 < ε < 1 / 2`, there exists `N : Matrix (Fin n) (Fin n) ℝ` with `IsCompletelyPosSemidef N`,
`(cpsdRank N : ℝ) ≤ 6 ^ 4 * log (n * ⌈18 / ε ^ 2⌉₊ + 1) / ε ^ 2`, and entrywise error `< ε`. -/
theorem exists_cpsdRank_approx_one {n : ℕ} [NeZero n] {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPosSemidef N ∧
      (cpsdRank N : ℝ) ≤ 6 ^ 4 * Real.log ((n : ℝ) * (⌈18 / ε ^ 2⌉₊ : ℝ) + 1) / ε ^ 2 ∧
      ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - N i j| < ε := by
  have hε_proj : ε < (1 / 2 : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
        (1 : Matrix (Fin n) (Fin n) ℝ) i i) ^ 2 := by
    simpa [sup_diag_one] using hε
  obtain ⟨N, hN_cpsd, hN_rank, hN_err⟩ :=
    exists_cpsdRank_approx_of_proj posSemidef_single_self_one single_self_one_mul_self
      one_apply_eq_trace_single_mul hε₀ hε_proj
  exact ⟨N, hN_cpsd, by simpa [sup_diag_one] using hN_rank.trans (min_le_right _ _), hN_err⟩

/-- **Asymptotic strict `cpsdRank` compression of $I_n$**: for every fixed `0 < ε < 1 / 2`,
eventually as `n → ∞` there exists `N : Matrix (Fin n) (Fin n) ℝ` with `IsCompletelyPosSemidef N`,
`cpsdRank N < cpsdRank (1 : Matrix (Fin n) (Fin n) ℝ)`, and entrywise error `< ε`. -/
theorem eventually_exists_cpsdRank_lt_one {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧
      ∃ N : Matrix (Fin n) (Fin n) ℝ, IsCompletelyPosSemidef N ∧
        cpsdRank N < cpsdRank (1 : Matrix (Fin n) (Fin n) ℝ) ∧
        ∀ i j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j - N i j| < ε := by
  have hM₂ : 0 < (⌈18 / ε ^ 2⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  refine (eventually_const_mul_log_lt_atTop (a := 6 ^ 4 / ε ^ 2) (by positivity) hM₂
    zero_lt_one).mono fun n ⟨hn1, hlt⟩ ↦ ⟨hn1, ?_⟩
  have hn_nz : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
  obtain ⟨N, hN_cpsd, hN_le, hN_err⟩ := exists_cpsdRank_approx_one (n := n) hε₀ hε
  refine ⟨N, hN_cpsd, ?_, hN_err⟩
  rw [cpsdRank_one, Fintype.card_fin]
  rw [div_mul_eq_mul_div, mul_one] at hlt
  exact_mod_cast hN_le.trans_lt hlt

/-- **Concrete benchmark at $\varepsilon = 1 / 10$, $n = 2\,900\,000$**:
`6 ^ 4 * log (2900000 * ⌈18 / (1 / 10) ^ 2⌉₊ + 1) / (1 / 10) ^ 2 < 2900000`. -/
theorem cpsdRank_log_bound_lt_2900000 :
    6 ^ 4 * Real.log ((2900000 : ℝ) * (⌈18 / (1 / 10 : ℝ) ^ 2⌉₊ : ℝ) + 1) / (1 / 10 : ℝ) ^ 2 <
      2900000 := by
  have hceil : ⌈18 / (1 / 10 : ℝ) ^ 2⌉₊ = 1800 := by norm_num
  rw [hceil]
  have hdiv : 6 ^ 4 * Real.log ((2900000 : ℝ) * (1800 : ℕ) + 1) / (1 / 10 : ℝ) ^ 2 < 2900000 ↔
      Real.log 5220000001 < 3625 / 162 := by
    norm_num; constructor <;> intro h <;> linarith
  rw [hdiv, Real.log_lt_iff_lt_exp (by norm_num)]
  have hsplit : (3625 / 162 : ℝ) = (22 : ℕ) * 1 + 61 / 162 := by norm_num
  rw [hsplit, Real.exp_add, Real.exp_nat_mul]
  have he22 : (2.7182818283 : ℝ) ^ 22 < Real.exp 1 ^ 22 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hsum := Real.sum_le_exp_of_nonneg (x := (61 / 162 : ℝ)) (by norm_num) 5
  have hp4 : (1 : ℝ) + 61 / 162 + (61 / 162) ^ 2 / 2 + (61 / 162) ^ 3 / 6 + (61 / 162) ^ 4 / 24 ≤
      Real.exp (61 / 162) := by
    refine le_trans ?_ hsum
    simp [Finset.sum_range_succ, Nat.factorial]
  have hnum : (5220000001 : ℝ) < (2.7182818283 : ℝ) ^ 22 *
      (1 + 61 / 162 + (61 / 162) ^ 2 / 2 + (61 / 162) ^ 3 / 6 + (61 / 162) ^ 4 / 24) := by
    norm_num
  exact hnum.trans_le (mul_le_mul he22.le hp4 (by norm_num) (by positivity))

/-- **Concrete strict rank compression at $n = 2\,900\,000$, $\varepsilon = 1 / 10$ (instantiating
`exists_cpsdRank_approx`)**: jointly witnessing all hypotheses of `exists_cpsdRank_approx` on the
identity matrix of size `2_900_000`. -/
theorem exists_cpsdRank_lt_one_2900000 :
    ∃ N : Matrix (Fin 2900000) (Fin 2900000) ℝ, IsCompletelyPosSemidef N ∧
      cpsdRank N < cpsdRank (1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) ∧
      ∀ i j, |(1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) i j - N i j| < 1 / 10 := by
  have hε : (1 / 10 : ℝ) < (1 / 2 : ℝ) * min
      ((Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 2900000 ↦ (Matrix.single i i (1 : ℝ)).trace) ^ 2)
      (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 2900000 ↦ (1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) i i) := by
    rw [sup_trace_single_self_one, sup_diag_one]; norm_num
  obtain ⟨N, hN_cpsd, hN_le, hN_err⟩ :=
    exists_cpsdRank_approx posSemidef_single_self_one one_apply_eq_trace_single_mul
      (by norm_num : (0 : ℝ) < 1 / 10) hε
  refine ⟨N, hN_cpsd, ?_, hN_err⟩
  have hle_log : (cpsdRank N : ℝ) ≤
      6 ^ 4 * Real.log ((2900000 : ℝ) * (⌈18 / (1 / 10 : ℝ) ^ 2⌉₊ : ℝ) + 1) / (1 / 10 : ℝ) ^ 2 := by
    simpa [sup_trace_single_self_one, sup_diag_one] using hN_le.trans (min_le_right _ _)
  rw [cpsdRank_one, Fintype.card_fin]
  exact_mod_cast hle_log.trans_lt cpsdRank_log_bound_lt_2900000

/-- **Concrete strict rank compression at $n = 2\,900\,000$, $\varepsilon = 1 / 10$ (instantiating
`exists_cpsdRank_approx_of_proj`)**: jointly witnessing all orthogonal-projection hypotheses of
`exists_cpsdRank_approx_of_proj` on `(1 : Matrix (Fin 2900000) (Fin 2900000) ℝ)`. -/
theorem exists_cpsdRank_lt_one_2900000_of_proj :
    ∃ N : Matrix (Fin 2900000) (Fin 2900000) ℝ, IsCompletelyPosSemidef N ∧
      cpsdRank N < cpsdRank (1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) ∧
      ∀ i j, |(1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) i j - N i j| < 1 / 10 := by
  have hε : (1 / 10 : ℝ) < (1 / 2 : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 2900000 ↦ (1 : Matrix (Fin 2900000) (Fin 2900000) ℝ) i i) ^ 2 := by
    rw [sup_diag_one]; norm_num
  obtain ⟨N, hN_cpsd, hN_le, hN_err⟩ :=
    exists_cpsdRank_approx_of_proj posSemidef_single_self_one single_self_one_mul_self
      one_apply_eq_trace_single_mul (by norm_num : (0 : ℝ) < 1 / 10) hε
  refine ⟨N, hN_cpsd, ?_, hN_err⟩
  have hle_log : (cpsdRank N : ℝ) ≤
      6 ^ 4 * Real.log ((2900000 : ℝ) * (⌈18 / (1 / 10 : ℝ) ^ 2⌉₊ : ℝ) + 1) / (1 / 10 : ℝ) ^ 2 := by
    simpa [sup_diag_one] using hN_le.trans (min_le_right _ _)
  rw [cpsdRank_one, Fintype.card_fin]
  exact_mod_cast hle_log.trans_lt cpsdRank_log_bound_lt_2900000

/-- **Formula crossover lower side at $\varepsilon = 1 / 2$, $n = 80\,000$**: at
$n = 8 \times 10^4$, the logarithmic formula still slightly exceeds $n$. -/
theorem lt_cpsdRank_log_bound_80000 :
    80000 <
      6 ^ 4 * Real.log ((80000 : ℝ) * (⌈18 / (1 / 2 : ℝ) ^ 2⌉₊ : ℝ) + 1) / (1 / 2 : ℝ) ^ 2 := by
  have hceil : ⌈18 / (1 / 2 : ℝ) ^ 2⌉₊ = 72 := by norm_num
  rw [hceil]
  have hdiv : (80000 : ℝ) <
      6 ^ 4 * Real.log ((80000 : ℝ) * (72 : ℕ) + 1) / (1 / 2 : ℝ) ^ 2 ↔
      1250 / 81 < Real.log 5760001 := by
    norm_num; constructor <;> intro h <;> linarith
  rw [hdiv, Real.lt_log_iff_exp_lt (by norm_num)]
  have hsplit : (1250 / 81 : ℝ) = (15 : ℕ) * 1 + 35 / 81 := by norm_num
  rw [hsplit, Real.exp_add, Real.exp_nat_mul]
  have he15 : Real.exp 1 ^ 15 < (2.7182818286 : ℝ) ^ 15 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hfrac : Real.exp (35 / 81) < 1 / (1 - (35 / 81 : ℝ)) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have hmul : Real.exp 1 ^ 15 * Real.exp (35 / 81) <
      (2.7182818286 : ℝ) ^ 15 * (1 / (1 - (35 / 81 : ℝ))) :=
    mul_lt_mul'' he15 hfrac (by positivity) (Real.exp_pos _).le
  exact hmul.trans_le (by norm_num)

/-- **Formula crossover upper side at $\varepsilon = 1 / 2$, $n = 83\,000$**: by $n = 83\,000$, the
logarithmic formula drops strictly below $n$, placing the $\varepsilon = 1 / 2$ crossover right
around $8 \times 10^4$ between $80\,000$ and $83\,000$. -/
theorem cpsdRank_log_bound_lt_83000 :
    6 ^ 4 * Real.log ((83000 : ℝ) * (⌈18 / (1 / 2 : ℝ) ^ 2⌉₊ : ℝ) + 1) / (1 / 2 : ℝ) ^ 2 <
      83000 := by
  have hceil : ⌈18 / (1 / 2 : ℝ) ^ 2⌉₊ = 72 := by norm_num
  rw [hceil]
  have hdiv : 6 ^ 4 * Real.log ((83000 : ℝ) * (72 : ℕ) + 1) / (1 / 2 : ℝ) ^ 2 < 83000 ↔
      Real.log 5976001 < 10375 / 648 := by
    norm_num; constructor <;> intro h <;> linarith
  rw [hdiv, Real.log_lt_iff_lt_exp (by norm_num)]
  have hgt16 : Real.exp ((16 : ℕ) * 1) < Real.exp (10375 / 648) :=
    Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_nat_mul] at hgt16
  have he16 : (2.7182818283 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  exact (by norm_num : (5976001 : ℝ) < (2.7182818283 : ℝ) ^ 16).trans (he16.trans hgt16)

end IdentityCompression

end Papers.arxiv_2012_06471
