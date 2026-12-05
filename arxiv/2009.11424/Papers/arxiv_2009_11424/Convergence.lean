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

public import Papers.arxiv_2009_11424.Defs
public import Papers.arxiv_2009_11424.Topology
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Convergence of Sequences in $\mathbb{R}^{Z_<}$

This module formalizes the three notions of sequence convergence in $\mathbb{R}^{Z_<}$ —
classical convergence (`IsClassConv`, $\mathrm{CC}$), hyperconvergence (`IsHyperConv`,
$\mathrm{HC}$), and coordinatewise uniform convergence (`IsRzlConv`, $\mathrm{RC}$) — together
with their comparison theorems on $\mathbb{R}$ and $\mathbb{R}^{Z_<}$, the sequential
characterization of $e$-continuity at a point, hyper-Cauchy sequences (`IsHyperCauchy`), a
complete proof that $\mathbb{R}^{Z_<}$ is hyper-Cauchy complete with respect to the $e$-topology
(resolving the paper's conjecture), the eventual-constancy criterion for real-valued hyper-Cauchy
sequences, and the separating examples illustrating the trade-offs among the three notions. All
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

open scoped Topology

/-! ### Private Arithmetic and Neighborhood Helpers -/

private theorem one_div_pnat_eq_single (n : ℕ+) :
    (1 : Rzl) / (n : Rzl) = single 0 (1 / (n : ℝ)) := by
  rw [← ofReal_def, map_div₀, map_one, ofReal_natCast]

private theorem one_div_pnat_pos (n : ℕ+) : (0 : Rzl) < (1 : Rzl) / (n : Rzl) :=
  div_pos one_pos (Nat.cast_pos.mpr n.pos)

private theorem ofReal_one_div_succ (n : ℕ) :
    ofReal (1 / ((n + 1 : ℕ) : ℝ)) = (1 : Rzl) / ((n + 1 : ℕ) : Rzl) := by
  rw [map_div₀, map_one, ofReal_natCast]

private theorem eps_lt_ofReal_of_pos {a : ℝ} (ha : 0 < a) : eps < ofReal a := by
  rw [eps_def, ofReal_def]
  exact single_lt_single_of_gt (by omega) ha

private theorem mem_nhds_eTopology_iff {x : Rzl} {U : Set Rzl} :
    U ∈ @nhds Rzl eTopology x ↔ ∃ r : Rzl, 0 < r ∧ ball x r ⊆ U := by
  let _ : TopologicalSpace Rzl := eTopology
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨V, hVU, hV, hxV⟩
    rcases isEOpen_iff_pos_ball.mp ((isOpen_eTopology_iff V).mp hV) x hxV with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans hVU⟩
  · rintro ⟨r, hr, hsub⟩
    refine ⟨ball x r, hsub, ?_, mem_ball_self hr⟩
    rw [isOpen_eTopology_iff, ball_eq_Ioo]
    exact isEOpen_Ioo _ _

/-! ### Classical Convergence and Hyperconvergence -/

/-- A sequence `s : ℕ → R` in a linearly ordered field *classically converges* (`CC`) to `l` iff
for every positive natural number `m`, eventually `|s n - l| < 1 / m`. -/
def IsClassConv {R : Type*} [Field R] [LinearOrder R] (s : ℕ → R) (l : R) : Prop :=
  ∀ m : ℕ+, ∃ N : ℕ, ∀ n > N, |s n - l| < 1 / (m : R)

theorem isClassConv_def {R : Type*} [Field R] [LinearOrder R] (s : ℕ → R) (l : R) :
    IsClassConv s l = ∀ m : ℕ+, ∃ N : ℕ, ∀ n > N, |s n - l| < 1 / (m : R) := by rfl

/-- A sequence `s : ℕ → R` in a linearly ordered abelian group *hyperconverges* (`HC`) to `l` iff
for every `r > 0` in `R`, eventually `|s n - l| < r`. -/
def IsHyperConv {R : Type*} [AddCommGroup R] [LinearOrder R] (s : ℕ → R) (l : R) : Prop :=
  ∀ r : R, 0 < r → ∃ N : ℕ, ∀ n > N, |s n - l| < r

theorem isHyperConv_def {R : Type*} [AddCommGroup R] [LinearOrder R] (s : ℕ → R) (l : R) :
    IsHyperConv s l = ∀ r : R, 0 < r → ∃ N : ℕ, ∀ n > N, |s n - l| < r := by rfl

/-- Hyperconvergence is unchanged when replacing strict index inequality `n > N` with `n ≥ N`. -/
theorem isHyperConv_iff_ge {R : Type*} [AddCommGroup R] [LinearOrder R]
    {s : ℕ → R} {l : R} :
    IsHyperConv s l ↔ ∀ r : R, 0 < r → ∃ N : ℕ, ∀ n ≥ N, |s n - l| < r := by
  rw [isHyperConv_def]
  constructor
  · intro h r hr
    rcases h r hr with ⟨N, hN⟩
    exact ⟨N + 1, fun n hn => hN n (by omega)⟩
  · intro h r hr
    rcases h r hr with ⟨N, hN⟩
    exact ⟨N, fun n hn => hN n (by omega)⟩

/-- Hyperconvergence in `Rzl` is equivalent to topological convergence in the `e`-topology. -/
theorem isHyperConv_rzl_iff_tendsto_eTopology {s : ℕ → Rzl} {l : Rzl} :
    IsHyperConv s l ↔ Filter.Tendsto s Filter.atTop (@nhds Rzl eTopology l) := by
  rw [isHyperConv_iff_ge, Filter.tendsto_def]
  constructor
  · intro h U hU
    rcases mem_nhds_eTopology_iff.mp hU with ⟨r, hr, hsub⟩
    rcases h r hr with ⟨N, hN⟩
    rw [Filter.mem_atTop_sets]
    exact ⟨N, fun n hn => hsub (mem_ball_iff.mpr (hN n hn))⟩
  · intro h r hr
    have hball : ball l r ∈ @nhds Rzl eTopology l :=
      mem_nhds_eTopology_iff.mpr ⟨r, hr, subset_rfl⟩
    have hpre := h (ball l r) hball
    rw [Filter.mem_atTop_sets] at hpre
    rcases hpre with ⟨N, hN⟩
    exact ⟨N, fun n hn => mem_ball_iff.mp (hN n hn)⟩

/-- Hyperconvergence in `ℝ` coincides with standard metric/topological convergence in `ℝ`. -/
theorem isHyperConv_real_iff_tendsto (s : ℕ → ℝ) (l : ℝ) :
    IsHyperConv s l ↔ Filter.Tendsto s Filter.atTop (nhds l) := by
  rw [isHyperConv_iff_ge, Metric.tendsto_atTop]
  simp only [Real.dist_eq]

/-- Hyperconvergence limits in `Rzl` are unique. -/
theorem IsHyperConv.unique {s : ℕ → Rzl} {l₁ l₂ : Rzl}
    (h₁ : IsHyperConv s l₁) (h₂ : IsHyperConv s l₂) : l₁ = l₂ := by
  let _ : TopologicalSpace Rzl := eTopology
  have : T2Space Rzl := t2Space_eTopology
  exact tendsto_nhds_unique (isHyperConv_rzl_iff_tendsto_eTopology.mp h₁)
    (isHyperConv_rzl_iff_tendsto_eTopology.mp h₂)

/-! ### Example: Powers of $\varepsilon$ Hyperconverge to $0$ -/

/-- The sequence `n ↦ eps ^ (n + 1)` hyperconverges to `0` in `Rzl`. -/
theorem isHyperConv_eps_pow : IsHyperConv (fun n : ℕ => eps ^ (n + 1)) 0 := by
  rw [isHyperConv_def]
  intro r hr
  rcases exists_eps_pow_lt hr with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero, abs_of_pos (eps_pow_pos (n + 1))]
  have hlt : eps ^ (n + 1) < eps ^ N :=
    delta_pos_lt_of_lt (by omega) (eps_pow_mem_delta N) (eps_pow_pos N)
      (eps_pow_mem_delta (n + 1)) (eps_pow_pos (n + 1))
  exact hlt.trans hN

/-- The sequence `n ↦ eps ^ n` hyperconverges to `0` in `Rzl`. -/
theorem isHyperConv_eps_pow_nat : IsHyperConv (fun n : ℕ => eps ^ n) 0 := by
  rw [isHyperConv_def]
  intro r hr
  rcases exists_eps_pow_lt hr with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero, abs_of_pos (eps_pow_pos n)]
  have hlt : eps ^ n < eps ^ N :=
    delta_pos_lt_of_lt hn (eps_pow_mem_delta N) (eps_pow_pos N)
      (eps_pow_mem_delta n) (eps_pow_pos n)
  exact hlt.trans hN

/-! ### Comparison of Classical Convergence and Hyperconvergence -/

/-- Over `ℝ`, classical convergence and hyperconvergence are equivalent. -/
theorem isClassConv_real_iff_isHyperConv (s : ℕ → ℝ) (l : ℝ) :
    IsClassConv s l ↔ IsHyperConv s l := by
  rw [isClassConv_def, isHyperConv_def]
  constructor
  · intro h r hr
    rcases exists_nat_one_div_lt hr with ⟨k, hk⟩
    set m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    rcases h m with ⟨N, hN⟩
    refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
    simpa [m] using hk
  · intro h m
    exact h (1 / (m : ℝ)) (by positivity)

/-- In `Rzl`, every hyperconvergent sequence is classically convergent to the same limit. -/
theorem isClassConv_of_isHyperConv {s : ℕ → Rzl} {l : Rzl} (h : IsHyperConv s l) :
    IsClassConv s l := by
  rw [isClassConv_def]
  rw [isHyperConv_def] at h
  intro m
  exact h ((1 : Rzl) / (m : Rzl)) (one_div_pnat_pos m)

/-- The reciprocal sequence `t n = 1 / (n + 1)` in `Rzl` classically converges to `0`. -/
theorem isClassConv_one_div_succ :
    IsClassConv (fun n : ℕ => (1 : Rzl) / ((n + 1 : ℕ) : Rzl)) 0 := by
  rw [isClassConv_def]
  intro m
  refine ⟨(m : ℕ), fun n hn => ?_⟩
  rw [sub_zero, abs_of_pos (div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos n)))]
  have hm_pos : (0 : Rzl) < (m : Rzl) := Nat.cast_pos.mpr m.pos
  have hlt : (m : Rzl) < ((n + 1 : ℕ) : Rzl) := by exact_mod_cast (show (m : ℕ) < n + 1 by omega)
  exact one_div_lt_one_div_of_lt hm_pos hlt

/-- The reciprocal sequence `t n = 1 / (n + 1)` in `Rzl` does not hyperconverge to any limit. -/
theorem not_isHyperConv_one_div_succ (l : Rzl) :
    ¬ IsHyperConv (fun n : ℕ => (1 : Rzl) / ((n + 1 : ℕ) : Rzl)) l := by
  intro h
  rw [isHyperConv_def] at h
  rcases h (eps / 2) (half_pos eps_pos) with ⟨N, hN⟩
  have h1 := hN (N + 1) (by omega)
  have h2 := hN (N + 2) (by omega)
  have htri : |(1 : Rzl) / ((N + 2 : ℕ) : Rzl) - (1 : Rzl) / ((N + 3 : ℕ) : Rzl)| < eps := by
    have hle : |(1 : Rzl) / ((N + 2 : ℕ) : Rzl) - (1 : Rzl) / ((N + 3 : ℕ) : Rzl)| ≤
        |(1 : Rzl) / ((N + 2 : ℕ) : Rzl) - l| + |l - (1 : Rzl) / ((N + 3 : ℕ) : Rzl)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm l] at hle
    have hsum : eps / 2 + eps / 2 = eps := add_halves eps
    linarith
  have hdiff : (1 : Rzl) / ((N + 2 : ℕ) : Rzl) - (1 : Rzl) / ((N + 3 : ℕ) : Rzl) =
      ofReal (1 / ((N + 2 : ℕ) : ℝ) - 1 / ((N + 3 : ℕ) : ℝ)) := by
    rw [map_sub, ofReal_one_div_succ (N + 1), ofReal_one_div_succ (N + 2)]
  have hpos_real : (0 : ℝ) < 1 / ((N + 2 : ℕ) : ℝ) - 1 / ((N + 3 : ℕ) : ℝ) := by
    rw [sub_pos]
    have h2pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have h23 : ((N + 2 : ℕ) : ℝ) < ((N + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (N + 2)
    exact one_div_lt_one_div_of_lt h2pos h23
  rw [hdiff, ← ofReal_abs, abs_of_pos hpos_real] at htri
  exact not_lt_of_gt (eps_lt_ofReal_of_pos hpos_real) htri

/-- In `Rzl`, classical convergence does not imply hyperconvergence: the sequence
`t n = 1 / (n + 1)` classically converges to `0` yet hyperconverges to no element of `Rzl`. -/
theorem exists_isClassConv_not_isHyperConv_rzl :
    ∃ t : ℕ → Rzl, IsClassConv t 0 ∧ ∀ l : Rzl, ¬ IsHyperConv t l :=
  ⟨fun n : ℕ => (1 : Rzl) / ((n + 1 : ℕ) : Rzl), isClassConv_one_div_succ,
    not_isHyperConv_one_div_succ⟩

/-! ### Absolute Value Preservation and Sequential Characterization of $e$-Continuity -/

/-- If a sequence `s` in `Rzl` hyperconverges to `l`, then `|s n|` hyperconverges to `|l|`. -/
theorem IsHyperConv.abs {s : ℕ → Rzl} {l : Rzl} (h : IsHyperConv s l) :
    IsHyperConv (fun n => |s n|) |l| := by
  rw [isHyperConv_def] at h ⊢
  intro r hr
  rcases h r hr with ⟨N, hN⟩
  exact ⟨N, fun n hn => (abs_abs_sub_abs_le_abs_sub (s n) l).trans_lt (hN n hn)⟩

/-- Pointwise `e`-continuity of `f : Rzl → Rzl` relative to a subset `X ⊆ Rzl` at `x₀`. -/
def IsEContinuousAtOn (X : Set Rzl) (f : Rzl → Rzl) (x₀ : Rzl) : Prop :=
  ∀ e₁ : Rzl, 0 < e₁ → ∃ e₂ : Rzl, 0 < e₂ ∧ ∀ x ∈ X, |x - x₀| < e₂ → |f x - f x₀| < e₁

theorem isEContinuousAtOn_def (X : Set Rzl) (f : Rzl → Rzl) (x₀ : Rzl) :
    IsEContinuousAtOn X f x₀ =
      ∀ e₁ : Rzl, 0 < e₁ → ∃ e₂ : Rzl, 0 < e₂ ∧ ∀ x ∈ X, |x - x₀| < e₂ → |f x - f x₀| < e₁ := by
  rfl

/-- `IsEContinuousAtOn X f x₀` coincides with topological continuity of the restriction
`f|_X : X → Rzl` at `⟨x₀, hx₀⟩` with respect to `eTopology` and its subspace topology on `X`. -/
theorem isEContinuousAtOn_iff_continuousAt {X : Set Rzl} {f : Rzl → Rzl} {x₀ : Rzl}
    (hx₀ : x₀ ∈ X) :
    IsEContinuousAtOn X f x₀ ↔
      @ContinuousAt X Rzl (TopologicalSpace.induced Subtype.val eTopology) eTopology
        (fun x => f x.1) ⟨x₀, hx₀⟩ := by
  let _ : TopologicalSpace Rzl := eTopology
  rw [isEContinuousAtOn_def, ContinuousAt, Filter.tendsto_def]
  constructor
  · intro h U hU
    rcases mem_nhds_eTopology_iff.mp hU with ⟨e₁, he₁, hsubU⟩
    rcases h e₁ he₁ with ⟨e₂, he₂, hcont⟩
    rw [nhds_induced, Filter.mem_comap]
    refine ⟨ball x₀ e₂, mem_nhds_eTopology_iff.mpr ⟨e₂, he₂, subset_rfl⟩, ?_⟩
    rintro ⟨x, hx⟩ hxb
    exact hsubU (mem_ball_iff.mpr (hcont x hx (mem_ball_iff.mp hxb)))
  · intro h e₁ he₁
    have hball : ball (f x₀) e₁ ∈ 𝓝 (f x₀) :=
      mem_nhds_eTopology_iff.mpr ⟨e₁, he₁, subset_rfl⟩
    have hpre := h (ball (f x₀) e₁) hball
    rw [nhds_induced, Filter.mem_comap] at hpre
    rcases hpre with ⟨V, hV, hsubV⟩
    rcases mem_nhds_eTopology_iff.mp hV with ⟨e₂, he₂, hsubB⟩
    refine ⟨e₂, he₂, fun x hx hlt => ?_⟩
    have hxV : (⟨x, hx⟩ : X) ∈ Subtype.val ⁻¹' V := hsubB (mem_ball_iff.mpr hlt)
    exact mem_ball_iff.mp (hsubV hxV)

/-- Sequential characterization of `e`-continuity: `f` is `e`-continuous on `X` at `x₀` iff every
sequence in `X` hyperconverging to `x₀` is mapped to a sequence hyperconverging to `f x₀`. -/
theorem isEContinuousAtOn_iff_seq_isHyperConv {X : Set Rzl} {f : Rzl → Rzl} {x₀ : Rzl} :
    IsEContinuousAtOn X f x₀ ↔
      ∀ s : ℕ → Rzl, (∀ n, s n ∈ X) → IsHyperConv s x₀ →
        IsHyperConv (fun n => f (s n)) (f x₀) := by
  rw [isEContinuousAtOn_def]
  constructor
  · intro hcont s hsX hs
    rw [isHyperConv_def] at hs ⊢
    intro e₁ he₁
    rcases hcont e₁ he₁ with ⟨e₂, he₂, hδ⟩
    rcases hs e₂ he₂ with ⟨N, hN⟩
    exact ⟨N, fun n hn => hδ (s n) (hsX n) (hN n hn)⟩
  · intro hseq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨e₁, he₁, hfail⟩
    have hex : ∀ n : ℕ, ∃ x ∈ X, |x - x₀| < eps ^ (n + 1) ∧ e₁ ≤ |f x - f x₀| :=
      fun n => hfail (eps ^ (n + 1)) (eps_pow_pos (n + 1))
    choose s hsX hsd hsf using hex
    have hs_conv : IsHyperConv s x₀ := by
      rw [isHyperConv_def]
      intro r hr
      rcases exists_eps_pow_lt hr with ⟨N, hN⟩
      refine ⟨N, fun n hn => (hsd n).trans ?_⟩
      have hlt : eps ^ (n + 1) < eps ^ N :=
        delta_pos_lt_of_lt (by omega) (eps_pow_mem_delta N) (eps_pow_pos N)
          (eps_pow_mem_delta (n + 1)) (eps_pow_pos (n + 1))
      exact hlt.trans hN
    have hf_conv := hseq s hsX hs_conv
    rw [isHyperConv_def] at hf_conv
    rcases hf_conv e₁ he₁ with ⟨N, hN⟩
    exact not_lt_of_ge (hsf (N + 1)) (hN (N + 1) (Nat.lt_succ_self N))

/-- Topological form of the sequential characterization of `e`-continuity at `x₀ ∈ X`. -/
theorem continuousAt_eTopology_iff_seq_isHyperConv {X : Set Rzl} {f : Rzl → Rzl} {x₀ : Rzl}
    (hx₀ : x₀ ∈ X) :
    @ContinuousAt X Rzl (TopologicalSpace.induced Subtype.val eTopology) eTopology
        (fun x => f x.1) ⟨x₀, hx₀⟩ ↔
      ∀ s : ℕ → Rzl, (∀ n, s n ∈ X) → IsHyperConv s x₀ →
        IsHyperConv (fun n => f (s n)) (f x₀) :=
  (isEContinuousAtOn_iff_continuousAt hx₀).symm.trans isEContinuousAtOn_iff_seq_isHyperConv

/-! ### Hyper-Cauchy Sequences and Completeness of $\mathbb{R}^{Z_<}$ -/

/-- A sequence `s : ℕ → Rzl` is *hyper-Cauchy* iff for every `r > 0` in `Rzl`, there exists `N`
such that `|s l - s m| < r` for all `l, m ≥ N`. -/
def IsHyperCauchy (s : ℕ → Rzl) : Prop :=
  ∀ r : Rzl, 0 < r → ∃ N : ℕ, ∀ l m, N ≤ l → N ≤ m → |s l - s m| < r

theorem isHyperCauchy_def (s : ℕ → Rzl) :
    IsHyperCauchy s = ∀ r : Rzl, 0 < r → ∃ N : ℕ, ∀ l m, N ≤ l → N ≤ m → |s l - s m| < r := by
  rfl

/-- Every hyperconvergent sequence in `Rzl` is hyper-Cauchy. -/
theorem isHyperCauchy_of_isHyperConv {s : ℕ → Rzl} {l : Rzl} (h : IsHyperConv s l) :
    IsHyperCauchy s := by
  rw [isHyperCauchy_def]
  rw [isHyperConv_def] at h
  intro r hr
  rcases h (r / 2) (half_pos hr) with ⟨N, hN⟩
  refine ⟨N + 1, fun a b ha hb => ?_⟩
  have h1 := hN a (by omega)
  have h2 := hN b (by omega)
  have htri : |s a - s b| ≤ |s a - l| + |l - s b| := abs_sub_le (s a) l (s b)
  rw [abs_sub_comm l (s b)] at htri
  have hsum : r / 2 + r / 2 = r := add_halves r
  linarith

/-- Hyper-Cauchy completeness of `Rzl` with respect to the `e`-topology: every hyper-Cauchy
sequence in `Rzl` hyperconverges to an element of `Rzl`. -/
theorem hyperCauchy_complete_rzl {s : ℕ → Rzl} (hs : IsHyperCauchy s) :
    ∃ l : Rzl, IsHyperConv s l := by
  rw [isHyperCauchy_def] at hs
  have hex : ∀ k : ℤ, ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b → |s a - s b| < single (k + 1) 1 :=
    fun k => hs (single (k + 1) 1) (single_pos_iff.mpr one_pos)
  choose N hN using hex
  have hstab : ∀ k : ℤ, ∀ a b, N k ≤ a → N k ≤ b → ∀ j ≤ k, coeff (s a) j = coeff (s b) j := by
    intro k a b ha hb j hj
    have hlt := hN k a b ha hb
    have hzero := (coeff_eq_zero_of_abs_lt_single hlt).1 j (by omega)
    rw [coeff_sub] at hzero
    exact sub_eq_zero.mp hzero
  rcases exists_coeff_eq_zero_below (s (N 0)) with ⟨M, hM⟩
  have hvanish : ∀ z < min M 0, coeff (s (N z)) z = 0 := by
    intro z hz
    have hzM : z < M := lt_of_lt_of_le hz (min_le_left M 0)
    have hz0 : z < 0 := lt_of_lt_of_le hz (min_le_right M 0)
    let m : ℕ := max (N z) (N 0)
    have h1 : coeff (s (N z)) z = coeff (s m) z :=
      hstab z (N z) m le_rfl (le_max_left _ _) z le_rfl
    have h2 : coeff (s m) z = coeff (s (N 0)) z :=
      hstab 0 m (N 0) (le_max_right _ _) le_rfl z hz0.le
    rw [h1, h2, hM z hzM]
  let l : Rzl := ofLeftFinite (fun z => coeff (s (N z)) z) (min M 0) hvanish
  have hagree : ∀ k : ℤ, ∀ a, N k ≤ a → ∀ j ≤ k, coeff (s a) j = coeff l j := by
    intro k a ha j hj
    let m : ℕ := max a (N j)
    have h1 : coeff (s a) j = coeff (s m) j :=
      hstab k a m ha (le_trans ha (le_max_left _ _)) j hj
    have h2 : coeff (s m) j = coeff (s (N j)) j :=
      hstab j m (N j) (le_max_right _ _) le_rfl j le_rfl
    rw [h1, h2]
    simp only [l, coeff_ofLeftFinite]
  refine ⟨l, ?_⟩
  rw [isHyperConv_def]
  intro r hr
  rcases exists_eps_pow_lt hr with ⟨k, hk⟩
  refine ⟨N (k : ℤ), fun n hn => ?_⟩
  have hzero : ∀ j ≤ (k : ℤ), coeff (s n - l) j = 0 := fun j hj => by
    rw [coeff_sub, hagree (k : ℤ) n (by omega) j hj, sub_self]
  have hlt : |s n - l| < eps ^ k := by
    rw [eps_pow]
    exact abs_lt_single_of_coeff_zero_le hzero one_pos
  exact hlt.trans hk

/-- A sequence in `Rzl` is hyper-Cauchy iff it hyperconverges. -/
theorem isHyperCauchy_iff_exists_isHyperConv {s : ℕ → Rzl} :
    IsHyperCauchy s ↔ ∃ l : Rzl, IsHyperConv s l :=
  ⟨hyperCauchy_complete_rzl, fun ⟨_, hl⟩ => isHyperCauchy_of_isHyperConv hl⟩

/-! ### Real-Valued Hyper-Cauchy Sequences -/

private theorem eq_ofReal_st_of_nst_eq_zero {x : Rzl}
    (heps : nstEps x = 0) (homega : nstOmega x = 0) : x = ofReal (st x) := by
  have h := decomp_rzl x
  rw [homega, heps, zero_add, add_zero] at h
  exact h.symm

/-- A sequence in `Rzl` whose terms are purely real (`nstEps = 0` and `nstOmega = 0`) is
hyper-Cauchy iff it is eventually constant. -/
theorem isHyperCauchy_realSeq_iff {s : ℕ → Rzl}
    (hreal : ∀ n, nstEps (s n) = 0 ∧ nstOmega (s n) = 0) :
    IsHyperCauchy s ↔ ∃ N : ℕ, ∀ m ≥ N, s m = s N := by
  rw [isHyperCauchy_def]
  constructor
  · intro hs
    rcases hs eps eps_pos with ⟨N, hN⟩
    refine ⟨N, fun m hm => ?_⟩
    have hlt : |s m - s N| < single 1 1 := by
      rw [← eps_def]
      exact hN m N hm le_rfl
    have h0 := (coeff_eq_zero_of_abs_lt_single hlt).1 0 (by omega)
    rw [coeff_sub] at h0
    have hst : st (s m) = st (s N) := by
      rw [st_def, st_def]
      exact sub_eq_zero.mp h0
    rw [eq_ofReal_st_of_nst_eq_zero (hreal m).1 (hreal m).2,
      eq_ofReal_st_of_nst_eq_zero (hreal N).1 (hreal N).2, hst]
  · rintro ⟨N, hN⟩ r hr
    refine ⟨N, fun a b ha hb => ?_⟩
    rw [hN a ha, hN b hb, sub_self, abs_zero]
    exact hr

/-- A real sequence embedded into `Rzl` via `ofReal` is hyper-Cauchy iff it is eventually
constant. -/
theorem isHyperCauchy_ofReal_iff (a : ℕ → ℝ) :
    IsHyperCauchy (fun n => ofReal (a n)) ↔ ∃ N : ℕ, ∀ m ≥ N, a m = a N := by
  have hreal : ∀ n, nstEps (ofReal (a n)) = 0 ∧ nstOmega (ofReal (a n)) = 0 := fun n => by
    constructor
    · ext z
      by_cases hz : 0 < z
      · simp [hz, show z ≠ 0 by omega]
      · simp [hz]
    · ext z
      by_cases hz : z < 0
      · simp [hz, show z ≠ 0 by omega]
      · simp [hz]
  rw [isHyperCauchy_realSeq_iff hreal]
  simp only [ofReal_inj]

/-! ### $\mathbb{R}^{Z_<}$-Convergence ($\ell^\infty$-Convergence) and Separating Examples -/

/-- A sequence `s : ℕ → Rzl` is *`Rzl`-convergent* (`RC`, uniform coordinatewise convergence) to
`l` iff for every `m : ℕ+`, eventually `|coeff (s n) i - coeff l i| < 1 / m` uniformly for all
`i : ℤ`. -/
def IsRzlConv (s : ℕ → Rzl) (l : Rzl) : Prop :=
  ∀ m : ℕ+, ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℤ, |coeff (s n) i - coeff l i| < 1 / (m : ℝ)

theorem isRzlConv_def (s : ℕ → Rzl) (l : Rzl) :
    IsRzlConv s l =
      ∀ m : ℕ+, ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℤ, |coeff (s n) i - coeff l i| < 1 / (m : ℝ) := by rfl

/-- `Rzl`-convergence limits are unique. -/
theorem IsRzlConv.unique {s : ℕ → Rzl} {l₁ l₂ : Rzl}
    (h₁ : IsRzlConv s l₁) (h₂ : IsRzlConv s l₂) : l₁ = l₂ := by
  rw [isRzlConv_def] at h₁ h₂
  ext i
  by_contra hne
  have hpos : (0 : ℝ) < |coeff l₁ i - coeff l₂ i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases exists_nat_one_div_lt (half_pos hpos) with ⟨k, hk⟩
  set m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  rcases h₁ m with ⟨N₁, hN₁⟩
  rcases h₂ m with ⟨N₂, hN₂⟩
  let n := max N₁ N₂
  have h1 := hN₁ n (le_max_left _ _) i
  have h2 := hN₂ n (le_max_right _ _) i
  have htri : |coeff l₁ i - coeff l₂ i| ≤
      |coeff l₁ i - coeff (s n) i| + |coeff (s n) i - coeff l₂ i| := abs_sub_le _ _ _
  rw [abs_sub_comm (coeff l₁ i) (coeff (s n) i)] at htri
  have hm_lt : 1 / (m : ℝ) < |coeff l₁ i - coeff l₂ i| / 2 := by simpa [m] using hk
  linarith

/-- The sequence `n ↦ ofReal (1 / (n + 1))` is `Rzl`-convergent to `0`. -/
theorem isRzlConv_one_div :
    IsRzlConv (fun n : ℕ => ofReal (1 / ((n + 1 : ℕ) : ℝ))) 0 := by
  rw [isRzlConv_def]
  intro m
  refine ⟨(m : ℕ), fun n hn i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    simp only [coeff_ofReal, ite_true, coeff_zero, sub_zero]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ))]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hlt : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show (m : ℕ) < n + 1 by omega)
    exact one_div_lt_one_div_of_lt hm_pos hlt
  · simp only [coeff_ofReal, hi, ite_false, coeff_zero, sub_self, abs_zero]
    positivity

/-- For every real constant `c`, the sequence `n ↦ (n + 1) · ε` classically converges to `c · ε`,
demonstrating that classical convergence limits in `Rzl` are not unique. -/
theorem isClassConv_nat_mul_eps (c : ℝ) :
    IsClassConv (fun n : ℕ => ofReal ((n + 1 : ℕ) : ℝ) * eps) (ofReal c * eps) := by
  rw [isClassConv_def]
  intro m
  refine ⟨0, fun n _ => ?_⟩
  have hdiff : ofReal ((n + 1 : ℕ) : ℝ) * eps - ofReal c * eps =
      single 1 (((n + 1 : ℕ) : ℝ) - c) := by
    rw [← sub_mul, ← map_sub, ← zpow_one eps, ofReal_mul_eps_zpow]
  rw [hdiff, abs_single, one_div_pnat_eq_single]
  exact single_lt_single_of_gt (by omega) (by positivity)

/-- The sequence `n ↦ (n + 1) · ε` classically converges to `100 · ε`. -/
theorem isClassConv_nat_mul_eps_100 :
    IsClassConv (fun n : ℕ => ofReal ((n + 1 : ℕ) : ℝ) * eps) (ofReal 100 * eps) :=
  isClassConv_nat_mul_eps 100

/-- The sequence `n ↦ (n + 1) · ε` classically converges to `200 · ε`. -/
theorem isClassConv_nat_mul_eps_200 :
    IsClassConv (fun n : ℕ => ofReal ((n + 1 : ℕ) : ℝ) * eps) (ofReal 200 * eps) :=
  isClassConv_nat_mul_eps 200

/-- The sequence `n ↦ (n + 1) · ε` classically converges to `300 · ε`. -/
theorem isClassConv_nat_mul_eps_300 :
    IsClassConv (fun n : ℕ => ofReal ((n + 1 : ℕ) : ℝ) * eps) (ofReal 300 * eps) :=
  isClassConv_nat_mul_eps 300

/-- Classical convergence limits are not unique in `Rzl`. -/
theorem exists_isClassConv_nonunique :
    ∃ (s : ℕ → Rzl) (l₁ l₂ : Rzl), l₁ ≠ l₂ ∧ IsClassConv s l₁ ∧ IsClassConv s l₂ := by
  refine ⟨fun n : ℕ => ofReal ((n + 1 : ℕ) : ℝ) * eps,
    ofReal 100 * eps, ofReal 200 * eps, ?_,
    isClassConv_nat_mul_eps_100, isClassConv_nat_mul_eps_200⟩
  intro heq
  have hc := congrArg (fun x => coeff x 1) heq
  simp only [coeff_ofReal_mul, coeff_eps, ite_true, mul_one] at hc
  norm_num at hc

/-- The sequence `n ↦ ofReal (1 / (n + 1))` does not hyperconverge to `0` in `Rzl`. -/
theorem not_isHyperConv_one_div :
    ¬ IsHyperConv (fun n : ℕ => ofReal (1 / ((n + 1 : ℕ) : ℝ))) 0 := by
  intro h
  rw [isHyperConv_def] at h
  rcases h eps eps_pos with ⟨N, hN⟩
  have hlt := hN (N + 1) (Nat.lt_succ_self N)
  have hpos : (0 : ℝ) < 1 / ((N + 2 : ℕ) : ℝ) := by positivity
  rw [sub_zero, ← ofReal_abs, abs_of_pos hpos] at hlt
  exact not_lt_of_gt (eps_lt_ofReal_of_pos hpos) hlt

/-- The sequence `n ↦ eps ^ (n + 1)` is not `Rzl`-convergent to `0`. -/
theorem not_isRzlConv_eps_pow :
    ¬ IsRzlConv (fun n : ℕ => eps ^ (n + 1)) 0 := by
  intro h
  rw [isRzlConv_def] at h
  rcases h 1 with ⟨N, hN⟩
  have hlt := hN N le_rfl ((N + 1 : ℕ) : ℤ)
  simp only [eps_pow, coeff_single, ite_true, coeff_zero, sub_zero, abs_one] at hlt
  norm_num at hlt

/-- The sequence `n ↦ eps ^ n` is not `Rzl`-convergent to `0`. -/
theorem not_isRzlConv_eps_pow_nat :
    ¬ IsRzlConv (fun n : ℕ => eps ^ n) 0 := by
  intro h
  rw [isRzlConv_def] at h
  rcases h 1 with ⟨N, hN⟩
  have hlt := hN N le_rfl (N : ℤ)
  simp only [eps_pow, coeff_single, ite_true, coeff_zero, sub_zero, abs_one] at hlt
  norm_num at hlt

end

end Papers.arxiv_2009_11424
