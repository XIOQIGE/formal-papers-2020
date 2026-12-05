module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2009_11424.Calculus
public import Papers.arxiv_2009_11424.Defs
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Real

/-!
# $(k, n)$-Continuity on $\mathbb{R}^{Z_<}$

This module formalizes $(k, n)$-continuity on `Rzl`, including nested $\Delta^p$-interval
inclusions, concrete examples (the standard-part jump function and the identity), the constancy
criterion on $\Delta^m$-neighborhoods together with a counterexample showing global constancy fails
across infinite separations and its sharp repair on finite-difference classes, monotonicity in
$(k, n)$, closure under addition, subtraction, and composition, and counterexamples plus the sharp
$(\min(k, l), \max(n, o))$ repair for products of finite-valued functions. All results are proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

/-! ### Definitions of $(k, n)$-Continuity -/

/-- A function `f : Rzl → Rzl` is `(k, n)`-continuous at `c` if for every positive `e₁ ∈ Delta k`
there exists a positive `e₂ ∈ Delta n` such that `|x - c| < e₂` implies `|f x - f c| < e₁`. -/
def IsKNContinuousAt (k n : ℕ) (f : Rzl → Rzl) (c : Rzl) : Prop :=
  ∀ e₁ ∈ Delta k, 0 < e₁ →
    ∃ e₂ ∈ Delta n, 0 < e₂ ∧ ∀ x : Rzl, |x - c| < e₂ → |f x - f c| < e₁

theorem isKNContinuousAt_def (k n : ℕ) (f : Rzl → Rzl) (c : Rzl) :
    IsKNContinuousAt k n f c =
      ∀ e₁ ∈ Delta k, 0 < e₁ →
        ∃ e₂ ∈ Delta n, 0 < e₂ ∧ ∀ x : Rzl, |x - c| < e₂ → |f x - f c| < e₁ := by rfl

/-- A function `f : Rzl → Rzl` is `(k, n)`-continuous if it is `(k, n)`-continuous at every point
of `Rzl`. -/
def IsKNContinuous (k n : ℕ) (f : Rzl → Rzl) : Prop :=
  ∀ c : Rzl, IsKNContinuousAt k n f c

theorem isKNContinuous_def (k n : ℕ) (f : Rzl → Rzl) :
    IsKNContinuous k n f = ∀ c : Rzl, IsKNContinuousAt k n f c := by rfl

/-! ### Helper Lemmas on Monomial Strata $\Delta^p$ -/

private theorem delta_mul_eps_mem {p : ℕ} {d : Rzl} (hd : d ∈ Delta p) (hd_pos : 0 < d) :
    d * eps ∈ Delta (p + 1) ∧ 0 < d * eps := by
  rcases mem_delta_pos_iff.mp ⟨hd, hd_pos⟩ with ⟨a, ha, rfl⟩
  refine mem_delta_pos_iff.mpr ⟨a, ha, ?_⟩
  rw [mul_assoc, pow_succ]

private theorem delta_half_mem {p : ℕ} {d : Rzl} (hd : d ∈ Delta p) (hd_pos : 0 < d) :
    d / 2 ∈ Delta p ∧ 0 < d / 2 := by
  rcases mem_delta_pos_iff.mp ⟨hd, hd_pos⟩ with ⟨a, ha, rfl⟩
  refine mem_delta_pos_iff.mpr ⟨a / 2, half_pos ha, ?_⟩
  rw [map_div₀, map_ofNat, div_mul_eq_mul_div]

private theorem delta_min_mem {p : ℕ} {d₁ d₂ : Rzl}
    (hd₁ : d₁ ∈ Delta p) (hd₁_pos : 0 < d₁) (hd₂ : d₂ ∈ Delta p) (hd₂_pos : 0 < d₂) :
    min d₁ d₂ ∈ Delta p ∧ 0 < min d₁ d₂ := by
  rcases le_total d₁ d₂ with hle | hle
  · rw [min_eq_left hle]; exact ⟨hd₁, hd₁_pos⟩
  · rw [min_eq_right hle]; exact ⟨hd₂, hd₂_pos⟩

private theorem eps_pow_le_one (k : ℕ) : eps ^ k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [eps_pow, ← single_one_zero]
    exact (single_lt_single_of_gt (by positivity) one_pos).le

private theorem ofReal_mem_delta_zero {a : ℝ} (ha : 0 < a) :
    ofReal a ∈ Delta 0 ∧ 0 < ofReal a :=
  mem_delta_pos_iff.mpr ⟨a, ha, by simp⟩

private theorem abs_sub_lt_iff_mem_Ioo {x c e : Rzl} :
    |x - c| < e ↔ x ∈ Set.Ioo (c - e) (c + e) := by
  rw [Set.mem_Ioo, abs_sub_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-! ### Nested $\Delta^p$-Intervals -/

/-- For any center `r`, positive `d ∈ Delta p`, and positive `e ∈ Delta (p + 1)`, the open
interval `(r - e, r + e)` is contained in `(r - d, r + d)`. -/
theorem Ioo_delta_succ_subset (r : Rzl) {p : ℕ} {d e : Rzl}
    (hd : d ∈ Delta p) (hd_pos : 0 < d) (he : e ∈ Delta (p + 1)) (he_pos : 0 < e) :
    Set.Ioo (r - e) (r + e) ⊆ Set.Ioo (r - d) (r + d) := by
  have hed : e < d := delta_pos_lt_of_lt (Nat.lt_succ_self p) hd hd_pos he he_pos
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### Basic Examples: Constant Functions, Standard-Part Jump, and Identity -/

/-- Every constant function on `Rzl` is `(k, n)`-continuous for all `k, n`. -/
theorem IsKNContinuous.const (k n : ℕ) (v : Rzl) : IsKNContinuous k n (fun _ => v) := by
  intro c e₁ _ he₁_pos
  exact ⟨eps ^ n, eps_pow_mem_delta n, eps_pow_pos n, fun _ _ => by simpa using he₁_pos⟩

/-- The piecewise function equal to `x` when `st x ≤ 1` and `x + 1` otherwise. -/
def stJumpFn (x : Rzl) : Rzl :=
  if st x ≤ 1 then x else x + 1

theorem stJumpFn_def (x : Rzl) :
    stJumpFn x = if st x ≤ 1 then x else x + 1 := by rfl

/-- The standard-part jump function `stJumpFn` is not `(0, 0)`-continuous. -/
theorem not_isKNContinuous_zero_zero_stJumpFn : ¬ IsKNContinuous 0 0 stJumpFn := by
  intro hcont
  have he₁ : ofReal (1 / 2) ∈ Delta 0 ∧ 0 < ofReal (1 / 2) :=
    ofReal_mem_delta_zero (by norm_num)
  rcases hcont 1 (ofReal (1 / 2)) he₁.1 he₁.2 with ⟨e₂, he₂, he₂_pos, hball⟩
  rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨a, ha, rfl⟩
  simp only [pow_zero, mul_one] at hball
  set x : Rzl := 1 + ofReal (a / 2)
  have hx_lt : |x - 1| < ofReal a := by
    have hsub : x - 1 = ofReal (a / 2) := by simp [x]
    rw [hsub, ← ofReal_abs, abs_of_pos (half_pos ha), ofReal_lt_ofReal]
    linarith
  have hst_x : ¬ st x ≤ 1 := by
    have hst : st x = 1 + a / 2 := by
      simp only [x, st_add, st_one, st_ofReal]
    linarith
  have hfx : stJumpFn x = x + 1 := by
    rw [stJumpFn_def, ite_eq_right_iff.mpr fun h => False.elim (hst_x h)]
  have hf1 : stJumpFn 1 = 1 := by
    rw [stJumpFn_def, ite_eq_left_iff.mpr fun h => False.elim (h (by simp))]
  have hdiff : stJumpFn x - stJumpFn 1 = ofReal (1 + a / 2) := by
    rw [hfx, hf1, map_add, map_one]
    simp only [x]
    ring
  have hlt := hball x hx_lt
  rw [hdiff, ← ofReal_abs, abs_of_pos (by linarith), ofReal_lt_ofReal] at hlt
  linarith

/-- The standard-part jump function `stJumpFn` is `(0, 1)`-continuous everywhere on `Rzl`. -/
theorem isKNContinuous_zero_one_stJumpFn : IsKNContinuous 0 1 stJumpFn := by
  intro c e₁ he₁ he₁_pos
  refine ⟨eps, by simpa using eps_pow_mem_delta 1, eps_pos, fun x hx => ?_⟩
  have hst_eq : st x = st c := by
    have hx' : |x - c| < single 1 1 := by simpa [eps_def] using hx
    have h0 := (coeff_eq_zero_of_abs_lt_single hx').1 0 zero_lt_one
    simpa [st_def, sub_eq_zero] using h0
  have hdiff : stJumpFn x - stJumpFn c = x - c := by
    rw [stJumpFn_def, stJumpFn_def, hst_eq]
    split_ifs <;> ring
  rw [hdiff]
  exact hx.trans (delta_pos_lt_of_lt zero_lt_one he₁ he₁_pos
    (by simpa using eps_pow_mem_delta 1) eps_pos)

/-- The identity function on `Rzl` is `(k, n)`-continuous if and only if `k ≤ n`. -/
theorem isKNContinuous_id_iff (k n : ℕ) : IsKNContinuous k n (id : Rzl → Rzl) ↔ k ≤ n := by
  constructor
  · intro hcont
    by_contra hnot
    have hnk : n < k := Nat.lt_of_not_ge hnot
    rcases hcont 0 (eps ^ k) (eps_pow_mem_delta k) (eps_pow_pos k) with ⟨e₂, he₂, he₂_pos, hball⟩
    rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨a, ha, rfl⟩
    set x : Rzl := single (n : ℤ) (a / 2)
    have hx_pos : 0 < x := single_pos_iff.mpr (half_pos ha)
    have hx_lt : |x - 0| < ofReal a * eps ^ n := by
      rw [sub_zero, abs_of_pos hx_pos, ofReal_mul_eps_pow, single_lt_single_same]
      linarith
    have hfx := hball x hx_lt
    rw [id_eq, id_eq, sub_zero, abs_of_pos hx_pos, eps_pow] at hfx
    have hgt : single (k : ℤ) 1 < x :=
      single_lt_single_of_gt (by exact_mod_cast hnk) (half_pos ha)
    exact not_lt_of_gt hgt hfx
  · intro hkn c e₁ he₁ he₁_pos
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact ⟨e₁, he₁, he₁_pos, fun _ hx => hx⟩
    · refine ⟨eps ^ n, eps_pow_mem_delta n, eps_pow_pos n, fun x hx => ?_⟩
      exact hx.trans (delta_pos_lt_of_lt hlt he₁ he₁_pos (eps_pow_mem_delta n) (eps_pow_pos n))

/-- The identity function on `Rzl` is `(0, 0)`-continuous. -/
theorem isKNContinuous_zero_zero_id : IsKNContinuous 0 0 (id : Rzl → Rzl) :=
  (isKNContinuous_id_iff 0 0).mpr le_rfl

/-- The identity function on `Rzl` is not `(1, 0)`-continuous. -/
theorem not_isKNContinuous_one_zero_id : ¬ IsKNContinuous 1 0 (id : Rzl → Rzl) := by
  rw [isKNContinuous_id_iff]
  omega

/-! ### Constancy on $\Delta^m$-Neighborhoods and Global Counterexample -/

/-- Indicator of the finite elements of `Rzl`: `0` on finite numbers and `1` on infinite ones. -/
def finiteIndicator (x : Rzl) : Rzl :=
  @ite Rzl (IsFinite x) (Classical.propDecidable _) 0 1

theorem finiteIndicator_of_isFinite {x : Rzl} (hx : IsFinite x) : finiteIndicator x = 0 := by
  classical
  simp [finiteIndicator, hx]

theorem finiteIndicator_of_not_isFinite {x : Rzl} (hx : ¬ IsFinite x) : finiteIndicator x = 1 := by
  classical
  simp [finiteIndicator, hx]

/-- The finite-part indicator is `(k, n)`-continuous for every pair `(k, n)`. -/
theorem isKNContinuous_finiteIndicator (k n : ℕ) : IsKNContinuous k n finiteIndicator := by
  intro c e₁ _ he₁_pos
  refine ⟨eps ^ n, eps_pow_mem_delta n, eps_pow_pos n, fun x hx => ?_⟩
  have hfin_sub : IsFinite (x - c) := by
    rw [eps_pow] at hx
    have hbelow := (coeff_eq_zero_of_abs_lt_single hx).1
    exact isFinite_iff_coeff.mpr fun z hz => hbelow z (lt_of_lt_of_le hz (Nat.cast_nonneg n))
  have hfin_iff : IsFinite x ↔ IsFinite c := by
    constructor
    · intro hfx
      have hc : c = x - (x - c) := by ring
      rw [hc]
      exact isFinite_sub hfx hfin_sub
    · intro hfc
      have hx_eq : x = (x - c) + c := by ring
      rw [hx_eq]
      exact isFinite_add hfin_sub hfc
  have hval : finiteIndicator x = finiteIndicator c := by
    by_cases hfc : IsFinite c
    · rw [finiteIndicator_of_isFinite (hfin_iff.mpr hfc), finiteIndicator_of_isFinite hfc]
    · rw [finiteIndicator_of_not_isFinite (fun hx => hfc (hfin_iff.mp hx)),
        finiteIndicator_of_not_isFinite hfc]
  simpa [hval] using he₁_pos

/-- The finite-part indicator is non-constant on `Rzl`, taking distinct values at `0` and `omega`,
refuting global constancy from all-`(k, n)` continuity without a finite-difference restriction. -/
theorem finiteIndicator_zero_ne_omega : finiteIndicator 0 ≠ finiteIndicator omega := by
  have hfin0 : IsFinite (0 : Rzl) := by simpa using isFinite_ofReal 0
  have hnot_omega : ¬ IsFinite omega := by
    rw [isFinite_iff_coeff]
    push Not
    exact ⟨-1, by norm_num, by simp⟩
  rw [finiteIndicator_of_isFinite hfin0, finiteIndicator_of_not_isFinite hnot_omega]
  exact zero_ne_one

/-- The $\Delta^m$-neighborhood (galaxy) of `c`: elements `x` whose difference `x - c` has
vanishing coefficients strictly below order `m`. -/
def InDeltaNeighborhood (m : ℕ) (c x : Rzl) : Prop :=
  ∀ z : ℤ, z < m → coeff (x - c) z = 0

theorem inDeltaNeighborhood_def (m : ℕ) (c x : Rzl) :
    InDeltaNeighborhood m c x = ∀ z : ℤ, z < m → coeff (x - c) z = 0 := by rfl

private def ApproxEq (k : ℕ) (y₁ y₂ : Rzl) : Prop :=
  ∀ z : ℤ, z ≤ k → coeff y₁ z = coeff y₂ z

private theorem approxEq_refl (k : ℕ) (y : Rzl) : ApproxEq k y y :=
  fun _ _ => rfl

private theorem approxEq_symm {k : ℕ} {y₁ y₂ : Rzl} (h : ApproxEq k y₁ y₂) :
    ApproxEq k y₂ y₁ :=
  fun z hz => (h z hz).symm

private theorem approxEq_trans {k : ℕ} {y₁ y₂ y₃ : Rzl}
    (h₁ : ApproxEq k y₁ y₂) (h₂ : ApproxEq k y₂ y₃) : ApproxEq k y₁ y₃ :=
  fun z hz => (h₁ z hz).trans (h₂ z hz)

private theorem approxEq_of_abs_sub_lt_eps_pow {k : ℕ} {y₁ y₂ : Rzl}
    (h : |y₁ - y₂| < eps ^ (k + 1)) : ApproxEq k y₁ y₂ := by
  rw [eps_pow] at h
  have hbelow := (coeff_eq_zero_of_abs_lt_single h).1
  intro z hz
  have hlt : z < ((k + 1 : ℕ) : ℤ) := by omega
  have hsub := hbelow z hlt
  rw [coeff_sub, sub_eq_zero] at hsub
  exact hsub

private theorem eq_of_forall_approxEq {y₁ y₂ : Rzl} (h : ∀ k : ℕ, ApproxEq k y₁ y₂) :
    y₁ = y₂ := by
  ext z
  exact h z.toNat z (by omega)

/-- If `f` is `(k, m)`-continuous for every `k : ℕ`, then `f` is constant on the
$\Delta^m$-neighborhood of any point `c`. -/
theorem eq_on_deltaNeighborhood_of_forall_k {m : ℕ} {f : Rzl → Rzl}
    (hf : ∀ k : ℕ, IsKNContinuous k m f) {c x : Rzl} (hx : InDeltaNeighborhood m c x) :
    f x = f c := by
  apply eq_of_forall_approxEq
  intro k
  let γ : ℝ → Rzl := fun t => c + ofReal t * eps ^ m
  have hloc : ∀ t₀ : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, |t - t₀| < δ → ApproxEq k (f (γ t)) (f (γ t₀)) := by
    intro t₀
    rcases hf (k + 1) (γ t₀) (eps ^ (k + 1)) (eps_pow_mem_delta (k + 1))
        (eps_pow_pos (k + 1)) with ⟨e₂, he₂, he₂_pos, hball⟩
    rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨δ, hδ, rfl⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hdiff : γ t - γ t₀ = single (m : ℤ) (t - t₀) := by
      simp only [γ]
      have hsub : c + ofReal t * eps ^ m - (c + ofReal t₀ * eps ^ m) =
          ofReal (t - t₀) * eps ^ m := by
        rw [map_sub]
        ring
      rw [hsub, ofReal_mul_eps_pow]
    have hlt : |γ t - γ t₀| < ofReal δ * eps ^ m := by
      rw [hdiff, abs_single, ofReal_mul_eps_pow, single_lt_single_same]
      exact ht
    exact approxEq_of_abs_sub_lt_eps_pow (hball (γ t) hlt)
  let S : Set ℝ := {t : ℝ | ApproxEq k (f (γ t)) (f c)}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    rcases hloc t₀ with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    exact approxEq_trans (hδ_prop t ht) ht₀
  have hSc_open : IsOpen Sᶜ := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    rcases hloc t₀ with ⟨δ, hδ, hδ_prop⟩
    refine ⟨δ, hδ, fun t ht hmem => ht₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at ht
    exact approxEq_trans (approxEq_symm (hδ_prop t ht)) hmem
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have h0_mem : (0 : ℝ) ∈ S := by
    change ApproxEq k (f (c + ofReal 0 * eps ^ m)) (f c)
    simp only [map_zero, zero_mul, add_zero]
    exact approxEq_refl k (f c)
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      rw [hemp] at h0_mem
      exact h0_mem
    · exact huniv
  set t : ℝ := coeff (x - c) m
  have ht_approx : ApproxEq k (f (γ t)) (f c) := by
    have : t ∈ S := by rw [hS_univ]; trivial
    exact this
  rcases hf (k + 1) (γ t) (eps ^ (k + 1)) (eps_pow_mem_delta (k + 1))
      (eps_pow_pos (k + 1)) with ⟨e₂, he₂, he₂_pos, hball⟩
  rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨δ, hδ, rfl⟩
  have hzero_le : ∀ z : ℤ, z ≤ (m : ℤ) → coeff (x - γ t) z = 0 := by
    intro z hz
    have hsub : x - γ t = (x - c) - single (m : ℤ) t := by
      simp only [γ, ofReal_mul_eps_pow]
      ring
    rw [hsub, coeff_sub, coeff_single]
    rcases lt_or_eq_of_le hz with hlt | rfl
    · rw [hx z hlt, ite_eq_right_iff.mpr (fun h => False.elim (hlt.ne h)), sub_zero]
    · simp [t]
  have hx_near : |x - γ t| < ofReal δ * eps ^ m := by
    rw [ofReal_mul_eps_pow]
    exact abs_lt_single_of_coeff_zero_le hzero_le hδ
  exact approxEq_trans (approxEq_of_abs_sub_lt_eps_pow (hball x hx_near)) ht_approx

/-- Sharp repair of constancy under all-`(k, n)` continuity: if `f` is `(k, n)`-continuous for
every `k, n : ℕ`, then `f` is constant on every finite-difference class. -/
theorem eq_of_isFinite_sub_of_forall_kn {f : Rzl → Rzl}
    (hf : ∀ k n : ℕ, IsKNContinuous k n f) {a b : Rzl} (hab : IsFinite (b - a)) :
    f b = f a :=
  eq_on_deltaNeighborhood_of_forall_k (m := 0) (fun k => hf k 0) (isFinite_iff_coeff.mp hab)

/-- If `f` is `(k, n)`-continuous for every `k, n : ℕ`, then `f` is constant on the set of all
finite elements of `Rzl`. -/
theorem eq_on_isFinite_of_forall_kn {f : Rzl → Rzl}
    (hf : ∀ k n : ℕ, IsKNContinuous k n f) {a b : Rzl} (ha : IsFinite a) (hb : IsFinite b) :
    f b = f a :=
  eq_of_isFinite_sub_of_forall_kn hf (isFinite_sub hb ha)

/-- If `f` is `(k, n)`-continuous for every `k, n : ℕ`, then `f` is constant on every real-bounded
closed interval `[ofReal r, ofReal s]` in `Rzl`. -/
theorem eq_of_mem_Icc_ofReal_of_forall_kn {f : Rzl → Rzl}
    (hf : ∀ k n : ℕ, IsKNContinuous k n f) {r s : ℝ} {x y : Rzl}
    (hx : x ∈ Set.Icc (ofReal r) (ofReal s)) (hy : y ∈ Set.Icc (ofReal r) (ofReal s)) :
    f y = f x := by
  have hfin : ∀ u : Rzl, u ∈ Set.Icc (ofReal r) (ofReal s) → IsFinite u := by
    intro u hu
    rw [isFinite_iff_exists_real]
    refine ⟨max |r| |s| + 1, ?_⟩
    rw [abs_lt]
    have hr : -(max |r| |s| + 1) < r := by
      have : -|r| ≤ r := neg_abs_le r
      have : |r| ≤ max |r| |s| := le_max_left _ _
      linarith
    have hs : s < max |r| |s| + 1 := by
      have : s ≤ |s| := le_abs_self s
      have : |s| ≤ max |r| |s| := le_max_right _ _
      linarith
    have hlo : -ofReal (max |r| |s| + 1) < ofReal r := by
      rw [← map_neg, ofReal_lt_ofReal]
      exact hr
    exact ⟨hlo.trans_le hu.1, hu.2.trans_lt (ofReal_lt_ofReal.mpr hs)⟩
  exact eq_on_isFinite_of_forall_kn hf (hfin x hx) (hfin y hy)

/-! ### Monotonicity in $(k, n)$ -/

/-- Increasing the domain stratum index preserves continuity: `(k, n)`-continuity implies
`(k, n + 1)`-continuity. -/
theorem IsKNContinuous.succ_right {k n : ℕ} {f : Rzl → Rzl}
    (hf : IsKNContinuous k n f) : IsKNContinuous k (n + 1) f := by
  intro c e₁ he₁ he₁_pos
  rcases hf c e₁ he₁ he₁_pos with ⟨e₂, he₂, he₂_pos, hball⟩
  rcases delta_mul_eps_mem he₂ he₂_pos with ⟨he₂', he₂'_pos⟩
  refine ⟨e₂ * eps, he₂', he₂'_pos, fun x hx => hball x ?_⟩
  exact abs_sub_lt_iff_mem_Ioo.mpr
    (Ioo_delta_succ_subset c he₂ he₂_pos he₂' he₂'_pos (abs_sub_lt_iff_mem_Ioo.mp hx))

/-- Monotonicity in the second index: if `n₁ ≤ n₂` and `f` is `(k, n₁)`-continuous, then `f` is
`(k, n₂)`-continuous. -/
theorem IsKNContinuous.mono_right {k n₁ n₂ : ℕ} {f : Rzl → Rzl}
    (h : n₁ ≤ n₂) (hf : IsKNContinuous k n₁ f) : IsKNContinuous k n₂ f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ_right

/-- By right-monotonicity, `stJumpFn` is `(0, n + 1)`-continuous for every `n : ℕ`. -/
theorem isKNContinuous_zero_succ_stJumpFn (n : ℕ) : IsKNContinuous 0 (n + 1) stJumpFn :=
  isKNContinuous_zero_one_stJumpFn.mono_right (Nat.succ_le_succ (Nat.zero_le n))

/-- Decreasing the codomain stratum index preserves continuity: `(k + 1, n)`-continuity implies
`(k, n)`-continuity. -/
theorem IsKNContinuous.pred_left {k n : ℕ} {f : Rzl → Rzl}
    (hf : IsKNContinuous (k + 1) n f) : IsKNContinuous k n f := by
  intro c e₁ he₁ he₁_pos
  rcases delta_mul_eps_mem he₁ he₁_pos with ⟨he₁', he₁'_pos⟩
  rcases hf c (e₁ * eps) he₁' he₁'_pos with ⟨e₂, he₂, he₂_pos, hball⟩
  refine ⟨e₂, he₂, he₂_pos, fun x hx => ?_⟩
  exact abs_sub_lt_iff_mem_Ioo.mpr
    (Ioo_delta_succ_subset (f c) he₁ he₁_pos he₁' he₁'_pos (abs_sub_lt_iff_mem_Ioo.mp (hball x hx)))

/-- Antitonicity in the first index: if `k₁ ≤ k₂` and `f` is `(k₂, n)`-continuous, then `f` is
`(k₁, n)`-continuous. -/
theorem IsKNContinuous.mono_left {k₁ k₂ n : ℕ} {f : Rzl → Rzl}
    (h : k₁ ≤ k₂) (hf : IsKNContinuous k₂ n f) : IsKNContinuous k₁ n f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih (hf.pred_left)

/-! ### Algebraic Operations and Composition -/

/-- `(k, n)`-continuity is preserved by negation. -/
theorem IsKNContinuous.neg {k n : ℕ} {f : Rzl → Rzl}
    (hf : IsKNContinuous k n f) : IsKNContinuous k n (fun x => -f x) := by
  intro c e₁ he₁ he₁_pos
  rcases hf c e₁ he₁ he₁_pos with ⟨e₂, he₂, he₂_pos, hball⟩
  refine ⟨e₂, he₂, he₂_pos, fun x hx => ?_⟩
  have hneg : -f x - -f c = -(f x - f c) := by ring
  rw [hneg, abs_neg]
  exact hball x hx

/-- `(k, n)`-continuity is closed under pointwise addition. -/
theorem IsKNContinuous.add {k n : ℕ} {f g : Rzl → Rzl}
    (hf : IsKNContinuous k n f) (hg : IsKNContinuous k n g) :
    IsKNContinuous k n (fun x => f x + g x) := by
  intro c e₁ he₁ he₁_pos
  rcases delta_half_mem he₁ he₁_pos with ⟨hhalf, hhalf_pos⟩
  rcases hf c (e₁ / 2) hhalf hhalf_pos with ⟨d₁, hd₁, hd₁_pos, hball₁⟩
  rcases hg c (e₁ / 2) hhalf hhalf_pos with ⟨d₂, hd₂, hd₂_pos, hball₂⟩
  rcases delta_min_mem hd₁ hd₁_pos hd₂ hd₂_pos with ⟨hd, hd_pos⟩
  refine ⟨min d₁ d₂, hd, hd_pos, fun x hx => ?_⟩
  have h1 := hball₁ x (lt_of_lt_of_le hx (min_le_left d₁ d₂))
  have h2 := hball₂ x (lt_of_lt_of_le hx (min_le_right d₁ d₂))
  calc |(f x + g x) - (f c + g c)|
      = |(f x - f c) + (g x - g c)| := by ring_nf
    _ ≤ |f x - f c| + |g x - g c| := abs_add_le _ _
    _ < e₁ / 2 + e₁ / 2 := add_lt_add h1 h2
    _ = e₁ := add_halves e₁

/-- `(k, n)`-continuity is closed under pointwise subtraction. -/
theorem IsKNContinuous.sub {k n : ℕ} {f g : Rzl → Rzl}
    (hf : IsKNContinuous k n f) (hg : IsKNContinuous k n g) :
    IsKNContinuous k n (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Composition of a `(k, n)`-continuous function with an `(n, q)`-continuous function is
`(k, q)`-continuous. -/
theorem IsKNContinuous.comp {k n q : ℕ} {f g : Rzl → Rzl}
    (hf : IsKNContinuous k n f) (hg : IsKNContinuous n q g) :
    IsKNContinuous k q (f ∘ g) := by
  intro c e₁ he₁ he₁_pos
  rcases hf (g c) e₁ he₁ he₁_pos with ⟨e₂, he₂, he₂_pos, hball_f⟩
  rcases hg c e₂ he₂ he₂_pos with ⟨e₃, he₃, he₃_pos, hball_g⟩
  exact ⟨e₃, he₃, he₃_pos, fun x hx => hball_f (g x) (hball_g x hx)⟩

/-! ### Multiplication: Counterexamples and Sharp Repair -/

/-- The truncation to finite elements: `x` when `IsFinite x` and `0` otherwise. -/
def finitePart (x : Rzl) : Rzl :=
  @ite Rzl (IsFinite x) (Classical.propDecidable _) x 0

theorem finitePart_of_isFinite {x : Rzl} (hx : IsFinite x) : finitePart x = x := by
  classical
  simp [finitePart, hx]

theorem finitePart_of_not_isFinite {x : Rzl} (hx : ¬ IsFinite x) : finitePart x = 0 := by
  classical
  simp [finitePart, hx]

/-- Counterexample showing the first index in the product rule cannot be `max k l`:
`f ≡ 1` is finite-valued and `(1, 0)`-continuous, and `g = finitePart` is
finite-valued and `(0, 0)`-continuous, yet `f * g` is not `(max 1 0, min 0 0)`-continuous. -/
theorem mul_knContinuous_max_counterexample :
    IsFiniteValued (fun _ : Rzl => (1 : Rzl)) ∧
      IsFiniteValued finitePart ∧
      IsKNContinuous 1 0 (fun _ : Rzl => (1 : Rzl)) ∧
      IsKNContinuous 0 0 finitePart ∧
      ¬ IsKNContinuous (max 1 0) (min 0 0) (fun x : Rzl => (1 : Rzl) * finitePart x) := by
  have hfin1 : IsFiniteValued (fun _ : Rzl => (1 : Rzl)) := by
    rw [isFiniteValued_def]
    exact fun _ => by simpa using isFinite_ofReal 1
  have hfin_g : IsFiniteValued finitePart := by
    rw [isFiniteValued_def]
    intro x
    by_cases hx : IsFinite x
    · rwa [finitePart_of_isFinite hx]
    · rw [finitePart_of_not_isFinite hx]
      simpa using isFinite_ofReal 0
  have hcont_g : IsKNContinuous 0 0 finitePart := by
    intro c e₁ he₁ he₁_pos
    rcases mem_delta_pos_iff.mp ⟨he₁, he₁_pos⟩ with ⟨a, ha, rfl⟩
    refine ⟨ofReal a * eps ^ 0, he₁, he₁_pos, fun x hx => ?_⟩
    have hfin_sub : IsFinite (x - c) := by
      rw [isFinite_iff_exists_real]
      exact ⟨a, by simpa using hx⟩
    have hfin_iff : IsFinite x ↔ IsFinite c := by
      constructor
      · intro hfx
        have hc : c = x - (x - c) := by ring
        rw [hc]
        exact isFinite_sub hfx hfin_sub
      · intro hfc
        have hx_eq : x = (x - c) + c := by ring
        rw [hx_eq]
        exact isFinite_add hfin_sub hfc
    by_cases hfc : IsFinite c
    · rw [finitePart_of_isFinite (hfin_iff.mpr hfc), finitePart_of_isFinite hfc]
      exact hx
    · rw [finitePart_of_not_isFinite (fun hx => hfc (hfin_iff.mp hx)),
        finitePart_of_not_isFinite hfc, sub_self, abs_zero]
      exact he₁_pos
  refine ⟨hfin1, hfin_g, IsKNContinuous.const 1 0 1, hcont_g, fun hmul => ?_⟩
  have hmul' : IsKNContinuous 1 0 finitePart := by
    simpa using hmul
  rcases hmul' 0 eps (by simpa using eps_pow_mem_delta 1) eps_pos with ⟨e₂, he₂, he₂_pos, hball⟩
  rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨a, ha, rfl⟩
  simp only [pow_zero, mul_one] at hball
  set x : Rzl := ofReal (a / 2)
  have hx_lt : |x - 0| < ofReal a := by
    rw [sub_zero, ← ofReal_abs, abs_of_pos (half_pos ha), ofReal_lt_ofReal]
    linarith
  have hlt := hball x hx_lt
  have hfin0 : IsFinite (0 : Rzl) := by simpa using isFinite_ofReal 0
  have hfinx : IsFinite x := isFinite_ofReal (a / 2)
  rw [finitePart_of_isFinite hfinx, finitePart_of_isFinite hfin0,
    sub_zero, ← ofReal_abs, abs_of_pos (half_pos ha), ofReal_def, eps_def] at hlt
  exact not_lt_of_gt (single_lt_single_of_gt zero_lt_one (half_pos ha)) hlt

/-- Counterexample showing the second index in the product rule cannot be `min n o`:
`f ≡ 1` is finite-valued and `(0, 0)`-continuous, and `g x = if st x ≤ 0 then 0 else 1` is
finite-valued and `(0, 1)`-continuous, yet `f * g` is not `(max 0 0, min 0 1)`-continuous. -/
theorem mul_knContinuous_min_counterexample :
    IsFiniteValued (fun _ : Rzl => (1 : Rzl)) ∧
      IsFiniteValued (fun x : Rzl => if st x ≤ 0 then (0 : Rzl) else 1) ∧
      IsKNContinuous 0 0 (fun _ : Rzl => (1 : Rzl)) ∧
      IsKNContinuous 0 1 (fun x : Rzl => if st x ≤ 0 then (0 : Rzl) else 1) ∧
      ¬ IsKNContinuous (max 0 0) (min 0 1)
        (fun x : Rzl => (1 : Rzl) * (if st x ≤ 0 then (0 : Rzl) else 1)) := by
  have hfin1 : IsFiniteValued (fun _ : Rzl => (1 : Rzl)) := by
    rw [isFiniteValued_def]
    exact fun _ => by simpa using isFinite_ofReal 1
  have hfin_g : IsFiniteValued (fun x : Rzl => if st x ≤ 0 then (0 : Rzl) else 1) := by
    rw [isFiniteValued_def]
    intro x
    by_cases hx : st x ≤ 0
    · simpa [hx] using isFinite_ofReal 0
    · simpa [hx] using isFinite_ofReal 1
  have hcont_g : IsKNContinuous 0 1 (fun x : Rzl => if st x ≤ 0 then (0 : Rzl) else 1) := by
    intro c e₁ _ he₁_pos
    refine ⟨eps, by simpa using eps_pow_mem_delta 1, eps_pos, fun x hx => ?_⟩
    have hx' : |x - c| < single 1 1 := by simpa [eps_def] using hx
    have hst_eq : st x = st c := by
      have h0 := (coeff_eq_zero_of_abs_lt_single hx').1 0 zero_lt_one
      simpa [st_def, sub_eq_zero] using h0
    simpa [hst_eq] using he₁_pos
  refine ⟨hfin1, hfin_g, IsKNContinuous.const 0 0 1, hcont_g, fun hmul => ?_⟩
  have hmul' : IsKNContinuous 0 0 (fun x : Rzl => if st x ≤ 0 then (0 : Rzl) else 1) := by
    simpa using hmul
  have he₁ : ofReal (1 / 2) ∈ Delta 0 ∧ 0 < ofReal (1 / 2) :=
    ofReal_mem_delta_zero (by norm_num)
  rcases hmul' 0 (ofReal (1 / 2)) he₁.1 he₁.2 with ⟨e₂, he₂, he₂_pos, hball⟩
  rcases mem_delta_pos_iff.mp ⟨he₂, he₂_pos⟩ with ⟨a, ha, rfl⟩
  simp only [pow_zero, mul_one] at hball
  set x : Rzl := ofReal (a / 2)
  have hx_lt : |x - 0| < ofReal a := by
    rw [sub_zero, ← ofReal_abs, abs_of_pos (half_pos ha), ofReal_lt_ofReal]
    linarith
  have hlt := hball x hx_lt
  have hst_x : ¬ st x ≤ 0 := by
    have hst : st x = a / 2 := st_ofReal (a / 2)
    linarith
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hst_x h)),
    ite_eq_left_iff.mpr (fun h => False.elim (h (by simp))),
    sub_zero, abs_one, ← map_one ofReal, ofReal_lt_ofReal] at hlt
  linarith

/-- Sharp repair of the product rule for finite-valued functions: if `f` is `(k, n)`-continuous
and `g` is `(l, o)`-continuous and both are finite-valued, then `f * g` is
`(min k l, max n o)`-continuous. -/
theorem IsKNContinuous.mul_of_isFiniteValued {k n l o : ℕ} {f g : Rzl → Rzl}
    (hf_fin : IsFiniteValued f) (hg_fin : IsFiniteValued g)
    (hf : IsKNContinuous k n f) (hg : IsKNContinuous l o g) :
    IsKNContinuous (min k l) (max n o) (fun x => f x * g x) := by
  rw [isFiniteValued_def] at hf_fin hg_fin
  set K : ℕ := min k l
  set N : ℕ := max n o
  have hf' : IsKNContinuous K N f :=
    (hf.mono_left (min_le_left k l)).mono_right (le_max_left n o)
  have hg' : IsKNContinuous K N g :=
    (hg.mono_left (min_le_right k l)).mono_right (le_max_right n o)
  intro c e₁ he₁ he₁_pos
  rcases mem_delta_pos_iff.mp ⟨he₁, he₁_pos⟩ with ⟨r, hr, rfl⟩
  rcases isFinite_iff_exists_real.mp (hf_fin c) with ⟨Mf, hMf⟩
  rcases isFinite_iff_exists_real.mp (hg_fin c) with ⟨Mg, hMg⟩
  have hMf_pos : 0 < Mf := ofReal_pos.mp (lt_of_le_of_lt (abs_nonneg (f c)) hMf)
  have hMg_pos : 0 < Mg := ofReal_pos.mp (lt_of_le_of_lt (abs_nonneg (g c)) hMg)
  set af : ℝ := min 1 (r / (2 * Mg))
  set ag : ℝ := r / (2 * (Mf + 1))
  have haf_pos : 0 < af := lt_min one_pos (by positivity)
  have hag_pos : 0 < ag := by positivity
  have hef_mem : ofReal af * eps ^ K ∈ Delta K ∧ 0 < ofReal af * eps ^ K :=
    mem_delta_pos_iff.mpr ⟨af, haf_pos, rfl⟩
  have heg_mem : ofReal ag * eps ^ K ∈ Delta K ∧ 0 < ofReal ag * eps ^ K :=
    mem_delta_pos_iff.mpr ⟨ag, hag_pos, rfl⟩
  rcases hf' c (ofReal af * eps ^ K) hef_mem.1 hef_mem.2 with ⟨df, hdf, hdf_pos, hball_f⟩
  rcases hg' c (ofReal ag * eps ^ K) heg_mem.1 heg_mem.2 with ⟨dg, hdg, hdg_pos, hball_g⟩
  rcases delta_min_mem hdf hdf_pos hdg hdg_pos with ⟨hd, hd_pos⟩
  refine ⟨min df dg, hd, hd_pos, fun x hx => ?_⟩
  have hfx_lt : |f x - f c| < ofReal af * eps ^ K :=
    hball_f x (lt_of_lt_of_le hx (min_le_left df dg))
  have hgx_lt : |g x - g c| < ofReal ag * eps ^ K :=
    hball_g x (lt_of_lt_of_le hx (min_le_right df dg))
  have haf_le_one : ofReal af * eps ^ K ≤ 1 := by
    have h1 : ofReal af ≤ 1 := by
      rw [← map_one ofReal, ofReal_le_ofReal]
      exact min_le_left _ _
    have h2 : eps ^ K ≤ 1 := eps_pow_le_one K
    have h0 : 0 ≤ ofReal af := ofReal_nonneg.mpr haf_pos.le
    calc ofReal af * eps ^ K ≤ 1 * 1 := mul_le_mul h1 h2 (eps_pow_pos K).le zero_le_one
      _ = 1 := one_mul 1
  have hfx_bound : |f x| < ofReal (Mf + 1) := by
    have htri : |f x| ≤ |f x - f c| + |f c| := by
      have h := abs_add_le (f x - f c) (f c)
      simpa [sub_add_cancel] using h
    calc |f x| ≤ |f x - f c| + |f c| := htri
      _ < 1 + ofReal Mf := add_lt_add (hfx_lt.trans_le haf_le_one) hMf
      _ = ofReal (Mf + 1) := by rw [map_add, map_one, add_comm]
  have hterm1 : |f x * (g x - g c)| < ofReal (r / 2) * eps ^ K := by
    rw [abs_mul]
    have hmul : |f x| * |g x - g c| < ofReal (Mf + 1) * (ofReal ag * eps ^ K) :=
      mul_lt_mul'' hfx_bound hgx_lt (abs_nonneg _) (abs_nonneg _)
    have heq : ofReal (Mf + 1) * (ofReal ag * eps ^ K) = ofReal (r / 2) * eps ^ K := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      simp only [ag]
      field_simp [show Mf + 1 ≠ 0 by linarith]
    exact heq ▸ hmul
  have hterm2 : |(f x - f c) * g c| < ofReal (r / 2) * eps ^ K := by
    rw [abs_mul]
    have hfx_lt' : |f x - f c| < ofReal (r / (2 * Mg)) * eps ^ K := by
      refine hfx_lt.trans_le ?_
      exact mul_le_mul_of_nonneg_right (ofReal_le_ofReal.mpr (min_le_right _ _))
        (eps_pow_pos K).le
    have hmul : |f x - f c| * |g c| < (ofReal (r / (2 * Mg)) * eps ^ K) * ofReal Mg :=
      mul_lt_mul'' hfx_lt' hMg (abs_nonneg _) (abs_nonneg _)
    have heq : (ofReal (r / (2 * Mg)) * eps ^ K) * ofReal Mg = ofReal (r / 2) * eps ^ K := by
      rw [mul_right_comm, ← map_mul]
      congr 2
      field_simp [hMg_pos.ne']
    exact heq ▸ hmul
  have hsum : ofReal (r / 2) * eps ^ K + ofReal (r / 2) * eps ^ K = ofReal r * eps ^ K := by
    rw [← add_mul, ← map_add, add_halves]
  calc |f x * g x - f c * g c|
      = |f x * (g x - g c) + (f x - f c) * g c| := by ring_nf
    _ ≤ |f x * (g x - g c)| + |(f x - f c) * g c| := abs_add_le _ _
    _ < ofReal (r / 2) * eps ^ K + ofReal (r / 2) * eps ^ K := add_lt_add hterm1 hterm2
    _ = ofReal r * eps ^ K := hsum

end

end Papers.arxiv_2009_11424
