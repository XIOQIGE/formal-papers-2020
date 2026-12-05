module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, K. Kalinin, Yu.
   Petrova, N. Rastegaev, S. Tikhomirov, "Optimal polymer slugs injection profiles",
   arXiv:2012.03114, https://arxiv.org/abs/2012.03114, DOI:
   https://doi.org/10.1016/j.cam.2022.115042. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2012_03114.Compactness

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Koval Model: Admissibility, Volume Gain, Mesh Decay, and Limiting Profile

Complete mathematical formalization of the generalized Koval mixing-zone model from Sections 2–4 of
F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov,
*Optimal polymer slugs injection profiles* (`arXiv:2012.03114`).

## Main declarations

* `Papers.arxiv_2012_03114.genKovalFrontVel`, `Papers.arxiv_2012_03114.genKovalBackVel`:
  leading and trailing mixing-zone velocities $v^f(a, b) = 1 / f(m(b) / m(a))$ and
  $v^b(a, b) = f(m(b) / m(a))$.
* `Papers.arxiv_2012_03114.IsGenKovalPair`: repaired hypothesis bundle encoding `(A)`,
  `(B)`, `(C)`, `(D')`, and strictness ruling out constant-volume equality counterexamples.
* `Papers.arxiv_2012_03114.genKovalTailProd`,
  `Papers.arxiv_2012_03114.genKoval_equalityCumulTime_succ`,
  `Papers.arxiv_2012_03114.genKoval_admissible`: explicit product formula
  and admissibility of boundary-equality switching times for all concentration partitions.
* `Papers.arxiv_2012_03114.genKovalPairGain`,
  `Papers.arxiv_2012_03114.genKoval_exists_tailProd_lower_bound`,
  `Papers.arxiv_2012_03114.genKoval_boundaryVolume_sub_insertPoint_ge`,
  `Papers.arxiv_2012_03114.genKoval_exists_isOptimalConfig`,
  `Papers.arxiv_2012_03114.genKoval_exists_gain_succ`: strict local refinement gain, uniform
  exponential lower bound on the tail product, existence of optimal $n$-configurations, and
  uniform modulus volume-gain theorem.
* `Papers.arxiv_2012_03114.genKoval_partitionMesh_tendsto_zero`: partition mesh decay
  $\delta(\mathbf{c}^n) \to 0$.
* `Papers.arxiv_2012_03114.genKovalResidue`,
  `Papers.arxiv_2012_03114.genKovalResidue_uniform_littleO`,
  `genKoval_one_sub_profile_bounds`: $C^1$ residue expansion and exponential error estimates.
* `Papers.arxiv_2012_03114.genKoval_tendsto_limitingProfile`,
  `Papers.arxiv_2012_03114.genKoval_tendsto_limitingProfile_of_viscosity`,
  `Papers.arxiv_2012_03114.genKoval_tendsto_polymerVolume`,
  `Papers.arxiv_2012_03114.genKoval_tendsto_polymerGain`: convergence of optimal injection
  profiles, optimal polymer volumes, and relative polymer mass gains.

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 94–107, 120–126`):
  - `lines 94–107`, `\label{03-genKoval}`: `genKovalFrontVel`, `genKovalBackVel`,
    `IsGenKovalPair`.
  - `lines 120–126`, `\label{02-main_theorem}`: `genKoval_tendsto_limitingProfile`,
    `genKoval_tendsto_limitingProfile_of_viscosity`.
* `06-New-proof.tex`, Section 3 (`lines 81–137, 157–193, 211–264`):
  - `lines 81–87`, `\label{Tj-Koval}`: `genKovalTailProd`, `genKoval_equalityCumulTime_succ`.
  - `lines 88–137`, `\label{lm2}`: `genKovalPairGain`, `genKoval_exists_tailProd_lower_bound`,
    `genKoval_boundaryVolume_sub_insertPoint_ge`, `genKoval_exists_gain_succ`.
  - `lines 157–193`, `\label{lm3}`: `genKoval_partitionMesh_tendsto_zero`.
  - `lines 211–264`, `\label{eq:Koval_ln_H_estimate}`:
    `genKovalResidue`, `genKovalResidue_uniform_littleO`, `genKoval_one_sub_profile_bounds`,
    `genKoval_tendsto_limitingProfile`.
* `05-NumericalSolution.tex`, Section 4 (`lines 8–16`):
  `genKoval_tendsto_polymerVolume`, `genKoval_tendsto_polymerGain`.

## Formalization Notes

* Condition `(D)` in `02-ProblemStatement.tex`, line 106, writes $c < c'$ for convexity of
  $c \mapsto f(m(c')/m(c))$, whereas the argument in `06-New-proof.tex`, line 107, evaluates
  convexity at $c' = c_{k+1} < \tilde{c} < c_k$ ($c \ge c'$) so that $m(c')/m(c) \in [1, M]$.
  `IsGenKovalPair.hconv_right` records the intended $c \ge c'$ interval `[c', c_max]`.
* Strictness in `IsGenKovalPair.hstrict` requires either strict submultiplicativity in `(C)` on
  $(1, M]$ or strict convexity in `(D')` on $[c', c_{\max}]$ for $c' < c_{\max}$ to exclude
  constant-volume affine equality cases such as $f(x) = x^{-1}$ with affine mobility.
* In `06-New-proof.tex`, line 126, the uniform lower bound on $g_k(\mathbf{c})$ omits the
  interval-length factor $c_{\max} - c_{\min}$ in the exponent;
  `genKoval_exists_tailProd_lower_bound` records `Real.exp (-2 * K * (c_max - c_min))`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2012_03114

/-! ### 1. Generalized Koval velocities and hypothesis bundle -/

/-- Leading mixing-zone velocity $v^f(a, b) = 1 / f(m(b) / m(a))$ for the generalized Koval
model. -/
noncomputable def genKovalFrontVel (f m : ℝ → ℝ) (a b : ℝ) : ℝ :=
  1 / f (m b / m a)

/-- Trailing mixing-zone velocity $v^b(a, b) = f(m(b) / m(a))$ for the generalized Koval
model. -/
noncomputable def genKovalBackVel (f m : ℝ → ℝ) (a b : ℝ) : ℝ :=
  f (m b / m a)

/-- Definitional unfolding of `genKovalFrontVel`. -/
theorem genKovalFrontVel_def (f m : ℝ → ℝ) (a b : ℝ) :
    genKovalFrontVel f m a b = 1 / f (m b / m a) := rfl

/-- Definitional unfolding of `genKovalBackVel`. -/
theorem genKovalBackVel_def (f m : ℝ → ℝ) (a b : ℝ) :
    genKovalBackVel f m a b = f (m b / m a) := rfl

@[simp, grind =]
theorem genKovalFrontVel_self {f m : ℝ → ℝ} {x : ℝ} (hm : m x ≠ 0) (hf1 : f 1 = 1) :
    genKovalFrontVel f m x x = 1 := by
  simp [genKovalFrontVel_def, div_self hm, hf1]

@[simp, grind =]
theorem genKovalBackVel_self {f m : ℝ → ℝ} {x : ℝ} (hm : m x ≠ 0) (hf1 : f 1 = 1) :
    genKovalBackVel f m x x = 1 := by
  simp [genKovalBackVel_def, div_self hm, hf1]

/-- Repaired hypothesis bundle for a generalized Koval velocity function `f` and mobility `m` on
the concentration range `[c_min, c_max]` (`02-ProblemStatement.tex`, lines 100–107). -/
structure IsGenKovalPair (c_min c_max : ℝ) (f m : ℝ → ℝ) : Prop where
  /-- Nondegeneracy of the concentration range. -/
  hc_lt : c_min < c_max
  /-- $C^1$ regularity of the mobility function on `[c_min, c_max]`. -/
  hm_contDiff : ContDiffOn ℝ 1 m (Set.Icc c_min c_max)
  /-- Positivity of the mobility function on `[c_min, c_max]`. -/
  hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c
  /-- Strict antitone monotonicity of mobility on `[c_min, c_max]`. -/
  hm_strictAnti : StrictAntiOn m (Set.Icc c_min c_max)
  /-- $C^1$ regularity of `f` on `[1, m c_min / m c_max]`. -/
  hf_contDiff : ContDiffOn ℝ 1 f (Set.Icc 1 (m c_min / m c_max))
  /-- Normalization `f 1 = 1`. -/
  hf_one : f 1 = 1
  /-- Positivity of `f` on `[1, m c_min / m c_max]`. -/
  hf_pos : ∀ x ∈ Set.Icc 1 (m c_min / m c_max), 0 < f x
  /-- Strict antitone monotonicity of `f` on `[1, m c_min / m c_max]`. -/
  hf_strictAnti : StrictAntiOn f (Set.Icc 1 (m c_min / m c_max))
  /-- Submultiplicativity `f (a * b) ≤ f a * f b` whenever `a, b, a * b ∈ [1, M]`. -/
  hf_submul : ∀ a ∈ Set.Icc 1 (m c_min / m c_max),
    ∀ b ∈ Set.Icc 1 (m c_min / m c_max),
    a * b ≤ m c_min / m c_max → f (a * b) ≤ f a * f b
  /-- Repaired convexity condition `(D')`: `c ↦ f (m c' / m c)` is convex on `[c', c_max]`. -/
  hconv_right : ∀ c' ∈ Set.Icc c_min c_max,
    ConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ f (m c' / m c))
  /-- Strictness excluding affine-ratio equality counterexamples: either `f` is strictly
  submultiplicative on `(1, M]` or `c ↦ f (m c' / m c)` is strictly convex on `[c', c_max]` for
  every `c' ∈ [c_min, c_max)`. -/
  hstrict :
    (∀ a ∈ Set.Ioc 1 (m c_min / m c_max), ∀ b ∈ Set.Ioc 1 (m c_min / m c_max),
      a * b ≤ m c_min / m c_max → f (a * b) < f a * f b) ∨
    (∀ c' ∈ Set.Ico c_min c_max,
      StrictConvexOn ℝ (Set.Icc c' c_max) (fun c ↦ f (m c' / m c)))

private lemma contDiffOn_Icc_lipschitz {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc a b)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ L * |x - y| := by
  have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn_derivWithin huniq le_rfl)
  let L : ℝ≥0 := ⟨max C 1, le_trans zero_le_one (le_max_right C 1)⟩
  have hlip := (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hg.differentiableOn_one
    fun x hx ↦ show ‖derivWithin g (Set.Icc a b) x‖₊ ≤ L from
      Subtype.mk_le_mk.mpr ((hC x hx).trans (le_max_left C 1))
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x hx y hy ↦ ?_⟩
  simpa [Real.dist_eq] using hlip.dist_le_mul x hx y hy
namespace IsGenKovalPair

variable {c_min c_max : ℝ} {f m : ℝ → ℝ}

/-- Endpoint mobility ratio $M = m(c_{\min}) / m(c_{\max}) > 1$. -/
theorem one_lt_ratio (h : IsGenKovalPair c_min c_max f m) : 1 < m c_min / m c_max :=
  (one_lt_div (h.hm_pos c_max ⟨h.hc_lt.le, le_rfl⟩)).mpr
    (h.hm_strictAnti ⟨le_rfl, h.hc_lt.le⟩ ⟨h.hc_lt.le, le_rfl⟩ h.hc_lt)

/-- Nonvanishing of mobility on `[c_min, c_max]`. -/
theorem hm_ne (h : IsGenKovalPair c_min c_max f m) {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    m c ≠ 0 := (h.hm_pos c hc).ne'

/-- Continuity of `m` on `[c_min, c_max]`. -/
theorem hm_cont (h : IsGenKovalPair c_min c_max f m) :
    ContinuousOn m (Set.Icc c_min c_max) := h.hm_contDiff.continuousOn

/-- Continuity of `f` on `[1, m c_min / m c_max]`. -/
theorem hf_cont (h : IsGenKovalPair c_min c_max f m) :
    ContinuousOn f (Set.Icc 1 (m c_min / m c_max)) := h.hf_contDiff.continuousOn

/-- Any ordered concentration pair `c_min ≤ b ≤ a ≤ c_max` has mobility ratio in `[1, M]`. -/
theorem ratio_mem_Icc (h : IsGenKovalPair c_min c_max f m) {a b : ℝ}
    (hb : c_min ≤ b) (hba : b ≤ a) (ha : a ≤ c_max) :
    m b / m a ∈ Set.Icc 1 (m c_min / m c_max) := by
  have hmin : c_min ∈ Set.Icc c_min c_max := ⟨le_rfl, h.hc_lt.le⟩
  have hmax : c_max ∈ Set.Icc c_min c_max := ⟨h.hc_lt.le, le_rfl⟩
  have hb_mem : b ∈ Set.Icc c_min c_max := ⟨hb, hba.trans ha⟩
  have ha_mem : a ∈ Set.Icc c_min c_max := ⟨hb.trans hba, ha⟩
  refine ⟨(one_le_div (h.hm_pos a ha_mem)).mpr
      (h.hm_strictAnti.antitoneOn hb_mem ha_mem hba),
    div_le_div₀ (h.hm_pos c_min hmin).le (h.hm_strictAnti.antitoneOn hmin hb_mem hb)
      (h.hm_pos c_max hmax) (h.hm_strictAnti.antitoneOn ha_mem hmax ha)⟩

/-- Any strictly ordered pair `c_min ≤ b < a ≤ c_max` has mobility ratio in `(1, M]`. -/
theorem ratio_mem_Ioc (h : IsGenKovalPair c_min c_max f m) {a b : ℝ}
    (hb : c_min ≤ b) (hba : b < a) (ha : a ≤ c_max) :
    m b / m a ∈ Set.Ioc 1 (m c_min / m c_max) :=
  ⟨(one_lt_div (h.hm_pos a ⟨hb.trans hba.le, ha⟩)).mpr
      (h.hm_strictAnti ⟨hb, hba.le.trans ha⟩ ⟨hb.trans hba.le, ha⟩ hba),
    (h.ratio_mem_Icc hb hba.le ha).2⟩

/-- Upper bound `f x ≤ 1` for `x ∈ [1, M]`. -/
theorem f_le_one (h : IsGenKovalPair c_min c_max f m) {x : ℝ}
    (hx : x ∈ Set.Icc 1 (m c_min / m c_max)) : f x ≤ 1 := by
  simpa [h.hf_one] using h.hf_strictAnti.antitoneOn ⟨le_rfl, h.one_lt_ratio.le⟩ hx hx.1

/-- Strict upper bound `f x < 1` for `x ∈ (1, M]`. -/
theorem f_lt_one_of_one_lt (h : IsGenKovalPair c_min c_max f m) {x : ℝ}
    (hx : x ∈ Set.Ioc 1 (m c_min / m c_max)) : f x < 1 := by
  simpa [h.hf_one] using
    h.hf_strictAnti ⟨le_rfl, h.one_lt_ratio.le⟩ (Ioc_subset_Icc_self hx) hx.1

/-- Positivity of `f (m b / m a)` on ordered concentration pairs. -/
theorem f_ratio_pos (h : IsGenKovalPair c_min c_max f m) {a b : ℝ}
    (hb : c_min ≤ b) (hba : b ≤ a) (ha : a ≤ c_max) : 0 < f (m b / m a) :=
  h.hf_pos _ (h.ratio_mem_Icc hb hba ha)

/-- Upper bound `f (m b / m a) ≤ 1` on ordered concentration pairs. -/
theorem f_ratio_le_one (h : IsGenKovalPair c_min c_max f m) {a b : ℝ}
    (hb : c_min ≤ b) (hba : b ≤ a) (ha : a ≤ c_max) : f (m b / m a) ≤ 1 :=
  h.f_le_one (h.ratio_mem_Icc hb hba ha)

/-- Strict upper bound `f (m b / m a) < 1` on strictly ordered concentration pairs. -/
theorem f_ratio_lt_one (h : IsGenKovalPair c_min c_max f m) {a b : ℝ}
    (hb : c_min ≤ b) (hba : b < a) (ha : a ≤ c_max) : f (m b / m a) < 1 :=
  h.f_lt_one_of_one_lt (h.ratio_mem_Ioc hb hba ha)

/-- Positivity of `genKovalBackVel` on `orderedPairSet c_min c_max`. -/
theorem genKovalBackVel_pos (h : IsGenKovalPair c_min c_max f m) :
    ∀ p ∈ orderedPairSet c_min c_max, 0 < genKovalBackVel f m p.1 p.2 := fun _ hp ↦
  h.f_ratio_pos hp.1 hp.2.1 hp.2.2

/-- Positivity of `genKovalFrontVel` on `orderedPairSet c_min c_max`. -/
theorem genKovalFrontVel_pos (h : IsGenKovalPair c_min c_max f m) :
    ∀ p ∈ orderedPairSet c_min c_max, 0 < genKovalFrontVel f m p.1 p.2 := fun p hp ↦
  one_div_pos.mpr (h.genKovalBackVel_pos p hp)

/-- Continuity of `genKovalBackVel` on `orderedPairSet c_min c_max`. -/
theorem continuousOn_genKovalBackVel (h : IsGenKovalPair c_min c_max f m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ genKovalBackVel f m p.1 p.2) (orderedPairSet c_min c_max) := by
  have hm1 : ContinuousOn (fun p : ℝ × ℝ ↦ m p.1) (orderedPairSet c_min c_max) :=
    h.hm_cont.comp continuous_fst.continuousOn fun _ hp ↦ ⟨hp.1.trans hp.2.1, hp.2.2⟩
  have hm2 : ContinuousOn (fun p : ℝ × ℝ ↦ m p.2) (orderedPairSet c_min c_max) :=
    h.hm_cont.comp continuous_snd.continuousOn fun _ hp ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩
  have hrat : ContinuousOn (fun p : ℝ × ℝ ↦ m p.2 / m p.1) (orderedPairSet c_min c_max) :=
    hm2.div hm1 fun _ hp ↦ h.hm_ne ⟨hp.1.trans hp.2.1, hp.2.2⟩
  exact h.hf_cont.comp hrat fun _ hp ↦ h.ratio_mem_Icc hp.1 hp.2.1 hp.2.2

/-- Continuity of `genKovalFrontVel` on `orderedPairSet c_min c_max`. -/
theorem continuousOn_genKovalFrontVel (h : IsGenKovalPair c_min c_max f m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ genKovalFrontVel f m p.1 p.2) (orderedPairSet c_min c_max) :=
  continuousOn_const.div h.continuousOn_genKovalBackVel fun p hp ↦
    (h.genKovalBackVel_pos p hp).ne'

/-- Global Lipschitz constant of `m` on `[c_min, c_max]`. -/
theorem exists_lipschitz_m (h : IsGenKovalPair c_min c_max f m) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Set.Icc c_min c_max, ∀ y ∈ Set.Icc c_min c_max,
      |m x - m y| ≤ L * |x - y| :=
  contDiffOn_Icc_lipschitz h.hc_lt h.hm_contDiff

/-- Global Lipschitz constant of `log ∘ m` on `[c_min, c_max]`. -/
theorem exists_lipschitz_log_m (h : IsGenKovalPair c_min c_max f m) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Set.Icc c_min c_max, ∀ y ∈ Set.Icc c_min c_max,
      |Real.log (m x) - Real.log (m y)| ≤ L * |x - y| :=
  contDiffOn_Icc_lipschitz h.hc_lt (h.hm_contDiff.log fun _ hc ↦ h.hm_ne hc)

/-- Global Lipschitz constant of `log ∘ f` on `[1, m c_min / m c_max]`. -/
theorem exists_lipschitz_log_f (h : IsGenKovalPair c_min c_max f m) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Set.Icc 1 (m c_min / m c_max),
      ∀ y ∈ Set.Icc 1 (m c_min / m c_max),
      |Real.log (f x) - Real.log (f y)| ≤ L * |x - y| :=
  contDiffOn_Icc_lipschitz h.one_lt_ratio (h.hf_contDiff.log fun x hx ↦ (h.hf_pos x hx).ne')
end IsGenKovalPair
/-! ### 2. Formula `Tj-Koval`, admissibility, local gain, and Lemma `lm2` -/

section TailProdAndAdmissibility

variable {c_min c_max : ℝ} {n : ℕ}

/-- Squared cumulative mobility-ratio product
$g_j(\mathbf{c}) = \prod_{i < j} f(m(c_{i+1}) / m(c_i))^2$. -/
noncomputable def genKovalTailProd (f m : ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (j : ℕ) : ℝ :=
  ∏ i : Fin n,
    if i.val < j then (f (m (p.c i.succ) / m (p.c i.castSucc))) ^ 2 else 1

/-- Definitional unfolding of `genKovalTailProd`. -/
theorem genKovalTailProd_def (f m : ℝ → ℝ) (p : SlugPartition c_min c_max n) (j : ℕ) :
    genKovalTailProd f m p j =
      ∏ i : Fin n,
        if i.val < j then (f (m (p.c i.succ) / m (p.c i.castSucc))) ^ 2 else 1 := rfl

@[simp, grind =]
theorem genKovalTailProd_zero (f m : ℝ → ℝ) (p : SlugPartition c_min c_max n) :
    genKovalTailProd f m p 0 = 1 := by
  simp [genKovalTailProd_def]

@[simp, grind =]
theorem genKovalTailProd_succ (f m : ℝ → ℝ) (p : SlugPartition c_min c_max n) (j : Fin n) :
    genKovalTailProd f m p (j.val + 1) =
      genKovalTailProd f m p j.val * (f (m (p.c j.succ) / m (p.c j.castSucc))) ^ 2 := by
  simp only [genKovalTailProd_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ite_eq_left (Nat.lt_succ_self j.val), mul_comm]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ite_eq_right (lt_irrefl j.val), one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
  simp [hiff]

/-- Strict positivity of `genKovalTailProd f m p j` under `IsGenKovalPair`. -/
theorem genKovalTailProd_pos {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (p : SlugPartition c_min c_max n) (j : ℕ) :
    0 < genKovalTailProd f m p j := by
  rw [genKovalTailProd_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs
  · exact sq_pos_of_pos (h.f_ratio_pos (p.c_mem_Icc i.succ).1 (p.c_succ_le_castSucc i)
      (p.c_mem_Icc i.castSucc).2)
  · exact zero_lt_one

/-- Upper bound `genKovalTailProd f m p j ≤ 1` under `IsGenKovalPair`. -/
theorem genKovalTailProd_le_one {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (p : SlugPartition c_min c_max n) (j : ℕ) :
    genKovalTailProd f m p j ≤ 1 := by
  rw [genKovalTailProd_def]
  refine Finset.prod_le_one₀ (fun i _ ↦ by split_ifs <;> positivity) fun i _ ↦ ?_
  split_ifs
  · have h0 : 0 ≤ f (m (p.c i.succ) / m (p.c i.castSucc)) :=
      (h.f_ratio_pos (p.c_mem_Icc i.succ).1 (p.c_succ_le_castSucc i)
        (p.c_mem_Icc i.castSucc).2).le
    have h1 : f (m (p.c i.succ) / m (p.c i.castSucc)) ≤ 1 :=
      h.f_ratio_le_one (p.c_mem_Icc i.succ).1 (p.c_succ_le_castSucc i)
        (p.c_mem_Icc i.castSucc).2
    nlinarith
  · exact le_rfl

/-- Explicit generalized Koval formula for $1 - T_{j+1}$. -/
theorem genKoval_equalityCumulTime_succ (f m : ℝ → ℝ)
    (p : SlugPartition c_min c_max n) (j : Fin n) :
    1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1) =
      f (m (p.c j.succ) / m (p.c j.castSucc)) * genKovalTailProd f m p j.val := by
  obtain ⟨k, hk_lt, rfl⟩ : ∃ k : ℕ, ∃ hk : k < n, j = ⟨k, hk⟩ := ⟨j.val, j.isLt, Fin.ext rfl⟩
  induction k with
  | zero =>
    have heq := equalityCumulTime_succ (genKovalFrontVel f m) (genKovalBackVel f m) p ⟨0, hk_lt⟩
    simpa [equalityCumulTime_zero, prevBackVel_zero _ _ hk_lt, genKovalFrontVel_def] using heq
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk_lt
    have heq := equalityCumulTime_succ (genKovalFrontVel f m) (genKovalBackVel f m) p ⟨k + 1, hk_lt⟩
    rw [heq, prevBackVel_succ _ _ k hk_lt, genKovalFrontVel_def, genKovalBackVel_def]
    have hidx1 : (⟨k, Nat.lt_succ_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hk_lt)⟩ :
        Fin (n + 1)) = (⟨k, hk'⟩ : Fin n).castSucc := rfl
    have hidx2 : (⟨k + 1, Nat.lt_succ_of_lt hk_lt⟩ : Fin (n + 1)) =
        (⟨k, hk'⟩ : Fin n).succ := rfl
    rw [hidx1, hidx2]
    change (f (m (p.c (⟨k, hk'⟩ : Fin n).succ) / m (p.c (⟨k, hk'⟩ : Fin n).castSucc)) /
        (1 / f (m (p.c (⟨k + 1, hk_lt⟩ : Fin n).succ) /
          m (p.c (⟨k + 1, hk_lt⟩ : Fin n).castSucc)))) *
        (1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (k + 1)) = _
    rw [ih hk', genKovalTailProd_succ f m p ⟨k, hk'⟩]
    simp only [one_div, div_inv_eq_mul]
    ring

/-- Admissibility of `equalityCumulTime` for any concentration partition under `IsGenKovalPair`. -/
theorem genKoval_admissible {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (hn : 1 ≤ n) (p : SlugPartition c_min c_max n) :
    0 < equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p 1 ∧
      (∀ j : Fin n,
        equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p j.val ≤
          equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1)) ∧
      equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p n ≤ 1 := by
  let vf := genKovalFrontVel f m
  let vb := genKovalBackVel f m
  have h1 : 0 < equalityCumulTime vf vb p 1 := by
    have heq := genKoval_equalityCumulTime_succ f m p ⟨0, hn⟩
    simp only [genKovalTailProd_zero, mul_one] at heq
    have hlt := h.f_ratio_lt_one (p.c_mem_Icc _).1
      (p.strictAnti_c (@Fin.castSucc_lt_succ n ⟨0, hn⟩)) (p.c_mem_Icc _).2
    linarith
  have hnonneg : ∀ m ≤ n, 0 ≤ 1 - equalityCumulTime vf vb p m := fun m hm ↦ by
    cases m with
    | zero => simp
    | succ k =>
      have heq := genKoval_equalityCumulTime_succ f m p ⟨k, hm⟩
      linarith [mul_pos (h.f_ratio_pos (p.c_mem_Icc _).1
        (p.c_succ_le_castSucc ⟨k, hm⟩) (p.c_mem_Icc _).2) (genKovalTailProd_pos h p k)]
  have hstep_le : ∀ j : Fin n, prevBackVel vb p j / vf (p.c j.castSucc) (p.c j.succ) ≤ 1 := by
    intro j
    have hfj_le := h.f_ratio_le_one (p.c_mem_Icc _).1 (p.c_succ_le_castSucc j) (p.c_mem_Icc _).2
    have hfj_nn := (h.f_ratio_pos (p.c_mem_Icc _).1 (p.c_succ_le_castSucc j)
      (p.c_mem_Icc _).2).le
    dsimp only [vf, vb]; rw [genKovalFrontVel_def, one_div, div_inv_eq_mul]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      rw [hj_eq, prevBackVel_zero _ _ hn, one_mul]
      simpa [hj_eq] using hfj_le
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      have hj_lt : k + 1 < n := by have := j.isLt; omega
      have hj_eq : j = ⟨k + 1, hj_lt⟩ := Fin.ext hk_eq
      rw [hj_eq, prevBackVel_succ _ _ k hj_lt, genKovalBackVel_def]
      let kFin : Fin n := ⟨k, Nat.lt_of_succ_lt hj_lt⟩
      let jFin : Fin n := ⟨k + 1, hj_lt⟩
      have hfk_le := h.f_ratio_le_one (p.c_mem_Icc _).1 (p.c_succ_le_castSucc kFin)
        (p.c_mem_Icc _).2
      have hfk_nn := (h.f_ratio_pos (p.c_mem_Icc _).1 (p.c_succ_le_castSucc kFin)
        (p.c_mem_Icc _).2).le
      have hfj_le' := h.f_ratio_le_one (p.c_mem_Icc _).1 (p.c_succ_le_castSucc jFin)
        (p.c_mem_Icc _).2
      have hfj_nn' := (h.f_ratio_pos (p.c_mem_Icc _).1 (p.c_succ_le_castSucc jFin)
        (p.c_mem_Icc _).2).le
      change f (m (p.c kFin.succ) / m (p.c kFin.castSucc)) *
          f (m (p.c jFin.succ) / m (p.c jFin.castSucc)) ≤ 1
      nlinarith
  refine ⟨h1, fun j ↦ ?_, by linarith [hnonneg n le_rfl]⟩
  have heq := equalityCumulTime_succ vf vb p j
  linarith [mul_le_of_le_one_left (hnonneg j.val j.isLt.le) (hstep_le j)]
end TailProdAndAdmissibility

section PairGainAndRefinement

variable {c_min c_max : ℝ} {n : ℕ}

/-- Division-free scaled local refinement gain
`(a - c_tilde) * f (m c_tilde / m a) + (c_tilde - b) * (f (m c_tilde / m a)) ^ 2 *`
`f (m b / m c_tilde) - (a - b) * f (m b / m a)`. -/
noncomputable def genKovalPairGain (f m : ℝ → ℝ) (a c_tilde b : ℝ) : ℝ :=
  (a - c_tilde) * f (m c_tilde / m a) +
    (c_tilde - b) * (f (m c_tilde / m a)) ^ 2 * f (m b / m c_tilde) -
    (a - b) * f (m b / m a)

/-- Definitional unfolding of `genKovalPairGain`. -/
theorem genKovalPairGain_def (f m : ℝ → ℝ) (a c_tilde b : ℝ) :
    genKovalPairGain f m a c_tilde b =
      (a - c_tilde) * f (m c_tilde / m a) +
        (c_tilde - b) * (f (m c_tilde / m a)) ^ 2 * f (m b / m c_tilde) -
        (a - b) * f (m b / m a) := rfl

/-- Continuity of `genKovalPairGain` on `orderedTripleSet c_min c_max`. -/
theorem continuousOn_genKovalPairGain {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m) :
    ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ genKovalPairGain f m t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max) := by
  have hcomp : ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ), ContinuousOn g (orderedTripleSet c_min c_max) →
      (∀ t ∈ orderedTripleSet c_min c_max, g t ∈ orderedPairSet c_min c_max) →
      ContinuousOn (fun t ↦ genKovalBackVel f m (g t).1 (g t).2)
        (orderedTripleSet c_min c_max) := fun g hg hmem ↦
    h.continuousOn_genKovalBackVel.comp hg hmem
  have hf21 := hcomp (fun t ↦ (t.1, t.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousOn
    fun _ ht ↦ ⟨ht.1.trans ht.2.1, ht.2.2.1, ht.2.2.2⟩
  have hf32 := hcomp (fun t ↦ (t.2.1, t.2.2))
    (continuous_snd.fst.prodMk continuous_snd.snd).continuousOn
    fun _ ht ↦ ⟨ht.1, ht.2.1, ht.2.2.1.trans ht.2.2.2⟩
  have hf31 := hcomp (fun t ↦ (t.1, t.2.2))
    (continuous_fst.prodMk continuous_snd.snd).continuousOn
    fun _ ht ↦ ⟨ht.1, ht.2.1.trans ht.2.2.1, ht.2.2.2⟩
  exact (((continuous_fst.continuousOn.sub continuous_snd.fst.continuousOn).mul hf21).add
    (((continuous_snd.fst.continuousOn.sub continuous_snd.snd.continuousOn).mul
      (hf21.pow 2)).mul hf32)).sub
    ((continuous_fst.continuousOn.sub continuous_snd.snd.continuousOn).mul hf31)

/-- Boundary vanishing of `genKovalPairGain` at `c_tilde = b`. -/
theorem genKovalPairGain_left {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    {a b : ℝ} (hb : c_min ≤ b) (hba : b ≤ a) (ha : a ≤ c_max) :
    genKovalPairGain f m a b b = 0 := by
  simp [genKovalPairGain_def, div_self (h.hm_ne ⟨hb, hba.trans ha⟩), h.hf_one]

/-- Boundary vanishing of `genKovalPairGain` at `c_tilde = a`. -/
theorem genKovalPairGain_right {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    {a b : ℝ} (hb : c_min ≤ b) (hba : b ≤ a) (ha : a ≤ c_max) :
    genKovalPairGain f m a a b = 0 := by
  simp [genKovalPairGain_def, div_self (h.hm_ne ⟨hb.trans hba, ha⟩), h.hf_one]

/-- Strict positivity of `genKovalPairGain f m a c_tilde b` for `c_min ≤ b < c_tilde < a ≤ c_max`,
using `(B)`, `(C)`, `(D')`, and `hstrict`. -/
theorem genKovalPairGain_pos {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    {a c_tilde b : ℝ} (hb : c_min ≤ b) (hbc : b < c_tilde) (hca : c_tilde < a) (ha : a ≤ c_max) :
    0 < genKovalPairGain f m a c_tilde b := by
  have hba : b < a := hbc.trans hca
  have hmc_ne : m c_tilde ≠ 0 := h.hm_ne ⟨hb.trans hbc.le, hca.le.trans ha⟩
  have hmb_ne : m b ≠ 0 := h.hm_ne ⟨hb, hba.le.trans ha⟩
  set u : ℝ := m c_tilde / m a
  set v : ℝ := m b / m c_tilde
  set w : ℝ := m b / m a
  have hu_mem : u ∈ Set.Ioc 1 (m c_min / m c_max) := h.ratio_mem_Ioc (hb.trans hbc.le) hca ha
  have hv_mem : v ∈ Set.Ioc 1 (m c_min / m c_max) := h.ratio_mem_Ioc hb hbc (hca.le.trans ha)
  have hw_mem : w ∈ Set.Ioc 1 (m c_min / m c_max) := h.ratio_mem_Ioc hb hba ha
  have huv : u * v = w := by dsimp [u, v, w]; field_simp
  have hfu_pos : 0 < f u := h.hf_pos u (Ioc_subset_Icc_self hu_mem)
  set la : ℝ := (a - c_tilde) / (a - b)
  have hba_pos : 0 < a - b := sub_pos.mpr hba
  have hla_pos : 0 < la := div_pos (sub_pos.mpr hca) hba_pos
  have h1la_eq : 1 - la = (c_tilde - b) / (a - b) := by dsimp [la]; field_simp; ring
  have h1la_pos : 0 < 1 - la := by rw [h1la_eq]; exact div_pos (sub_pos.mpr hbc) hba_pos
  have hcomb : la • b + (1 - la) • a = c_tilde := by
    dsimp [la, smul_eq_mul]; field_simp; ring
  have hsubmul_le : f w ≤ f u * f v := by
    rw [← huv]
    exact h.hf_submul u (Ioc_subset_Icc_self hu_mem) v (Ioc_subset_Icc_self hv_mem)
      (by rw [huv]; exact hw_mem.2)
  have hconv_le : f v ≤ la + (1 - la) * f w := by
    have hconv := (h.hconv_right b ⟨hb, hba.le.trans ha⟩).2 (left_mem_Icc.mpr (hba.le.trans ha))
      ⟨hba.le, ha⟩ hla_pos.le h1la_pos.le (by ring)
    rw [hcomb] at hconv
    simpa [v, w, div_self hmb_ne, h.hf_one, smul_eq_mul] using hconv
  have hmain : f w / f u < la + (1 - la) * (f u * f v) := by
    rcases h.hstrict with hsub_strict | hconv_strict
    · have hlt : f w < f u * f v := by
        rw [← huv]
        exact hsub_strict u hu_mem v hv_mem (by rw [huv]; exact hw_mem.2)
      have h1 : f w / f u < f v := (div_lt_iff₀ hfu_pos).mpr (by linarith)
      have h3 : la + (1 - la) * f w < la + (1 - la) * (f u * f v) := by gcongr
      exact lt_trans h1 (hconv_le.trans_lt h3)
    · have hb_Ico : b ∈ Set.Ico c_min c_max := ⟨hb, lt_of_lt_of_le hba ha⟩
      have hconv_lt := (hconv_strict b hb_Ico).2 (left_mem_Icc.mpr (hba.le.trans ha))
        ⟨hba.le, ha⟩ hba.ne hla_pos h1la_pos (by ring)
      rw [hcomb] at hconv_lt
      have h2 : f v < la + (1 - la) * f w := by
        simpa [v, w, div_self hmb_ne, h.hf_one, smul_eq_mul] using hconv_lt
      have h1 : f w / f u ≤ f v := (div_le_iff₀ hfu_pos).mpr (by linarith)
      have h3 : la + (1 - la) * f w ≤ la + (1 - la) * (f u * f v) := by gcongr
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hmul := mul_lt_mul_of_pos_left hmain (mul_pos hba_pos hfu_pos)
  have hlhs : (a - b) * f u * (f w / f u) = (a - b) * f w := by field_simp [hfu_pos.ne']
  have hrhs : (a - b) * f u * (la + (1 - la) * (f u * f v)) =
      (a - c_tilde) * f u + (c_tilde - b) * f u ^ 2 * f v := by
    rw [h1la_eq]; dsimp [la]; field_simp [hba_pos.ne']
  rw [hlhs, hrhs] at hmul
  rw [genKovalPairGain_def]
  exact sub_pos.mpr hmul

private lemma sum_ite_lt_sub (p : SlugPartition c_min c_max n) {k : ℕ} (hk : k ≤ n) :
    ∑ i : Fin n, (if i.val < k then p.c i.castSucc - p.c i.succ else 0) =
      c_max - p.c ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
    simp [h0]
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_lt hk
    let kFin : Fin n := ⟨k, hk⟩
    have ihk := ih hk'
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kFin),
      ite_eq_right (lt_irrefl k), zero_add] at ihk
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kFin),
      ite_eq_left (Nat.lt_succ_self k)]
    have hrest : ∑ i ∈ Finset.univ.erase kFin,
        (if i.val < k + 1 then p.c i.castSucc - p.c i.succ else 0) =
        ∑ i ∈ Finset.univ.erase kFin,
          (if i.val < k then p.c i.castSucc - p.c i.succ else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [hiff]
    rw [hrest, ihk]
    have hcs : p.c kFin.castSucc = p.c ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
    have hsc : p.c kFin.succ = p.c ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [hcs, hsc]
    ring

/-- Uniform positive lower bound on `genKovalTailProd` (`06-New-proof.tex`, lines 122–131). -/
theorem genKoval_exists_tailProd_lower_bound {f m : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f m) :
    ∃ K > 0, ∀ {n : ℕ} (p : SlugPartition c_min c_max n) (k : Fin n),
      Real.exp (-2 * K * (c_max - c_min)) ≤ genKovalTailProd f m p k.val := by
  obtain ⟨L_m, hLm_pos, hLm⟩ := h.exists_lipschitz_m
  obtain ⟨L_lf, hLlf_pos, hLlf⟩ := h.exists_lipschitz_log_f
  have hmc_max_pos : 0 < m c_max := h.hm_pos c_max ⟨h.hc_lt.le, le_rfl⟩
  let K : ℝ := L_lf * L_m / m c_max
  have hK_pos : 0 < K := div_pos (mul_pos hLlf_pos hLm_pos) hmc_max_pos
  refine ⟨K, hK_pos, fun {n} p k ↦ ?_⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc 1 (m c_min / m c_max) := ⟨le_rfl, h.one_lt_ratio.le⟩
  have hstep_log : ∀ i : Fin n,
      -K * (p.c i.castSucc - p.c i.succ) ≤
        Real.log (f (m (p.c i.succ) / m (p.c i.castSucc))) := by
    intro i
    have hle : p.c i.succ ≤ p.c i.castSucc := p.c_succ_le_castSucc i
    have hma_pos : 0 < m (p.c i.castSucc) := h.hm_pos _ (p.c_mem_Icc i.castSucc)
    have hmc_le_ma : m c_max ≤ m (p.c i.castSucc) :=
      h.hm_strictAnti.antitoneOn (p.c_mem_Icc i.castSucc) ⟨h.hc_lt.le, le_rfl⟩
        (p.c_mem_Icc i.castSucc).2
    have hlog_bd := hLlf _ (h.ratio_mem_Icc (p.c_mem_Icc i.succ).1 hle (p.c_mem_Icc i.castSucc).2)
      1 h1_mem
    rw [h.hf_one, Real.log_one, sub_zero] at hlog_bd
    have hdiff_m : |m (p.c i.succ) - m (p.c i.castSucc)| ≤ L_m * (p.c i.castSucc - p.c i.succ) := by
      have hbm := hLm _ (p.c_mem_Icc i.succ) _ (p.c_mem_Icc i.castSucc)
      rwa [abs_sub_comm (p.c i.succ), abs_of_nonneg (sub_nonneg.mpr hle)] at hbm
    have hrat_sub : |m (p.c i.succ) / m (p.c i.castSucc) - 1| ≤
        (L_m / m c_max) * (p.c i.castSucc - p.c i.succ) := by
      rw [show m (p.c i.succ) / m (p.c i.castSucc) - 1 =
          (m (p.c i.succ) - m (p.c i.castSucc)) / m (p.c i.castSucc) by
            field_simp [hma_pos.ne'],
        abs_div, abs_of_pos hma_pos]
      calc |m (p.c i.succ) - m (p.c i.castSucc)| / m (p.c i.castSucc)
          ≤ (L_m * (p.c i.castSucc - p.c i.succ)) / m (p.c i.castSucc) :=
            div_le_div_of_nonneg_right hdiff_m hma_pos.le
        _ ≤ (L_m * (p.c i.castSucc - p.c i.succ)) / m c_max :=
            div_le_div_of_nonneg_left (mul_nonneg hLm_pos.le (sub_nonneg.mpr hle))
              hmc_max_pos hmc_le_ma
        _ = (L_m / m c_max) * (p.c i.castSucc - p.c i.succ) := by ring
    have habs : |Real.log (f (m (p.c i.succ) / m (p.c i.castSucc)))| ≤
        K * (p.c i.castSucc - p.c i.succ) :=
      hlog_bd.trans ((mul_le_mul_of_nonneg_left hrat_sub hLlf_pos.le).trans_eq (by
        dsimp [K]; ring))
    calc -K * (p.c i.castSucc - p.c i.succ)
        = -(K * (p.c i.castSucc - p.c i.succ)) := by ring
      _ ≤ -|Real.log (f (m (p.c i.succ) / m (p.c i.castSucc)))| := neg_le_neg habs
      _ ≤ Real.log (f (m (p.c i.succ) / m (p.c i.castSucc))) := neg_abs_le _
  have hsum_le : -2 * K * (c_max - c_min) ≤
      ∑ i : Fin n,
        (if i.val < k.val then 2 * Real.log (f (m (p.c i.succ) / m (p.c i.castSucc))) else 0) := by
    have hsum1 :
        (-2 * K) * ∑ i : Fin n, (if i.val < k.val then p.c i.castSucc - p.c i.succ else 0) ≤
        ∑ i : Fin n, if i.val < k.val then
          2 * Real.log (f (m (p.c i.succ) / m (p.c i.castSucc))) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · linarith [hstep_log i]
      · simp
    rw [sum_ite_lt_sub p k.isLt.le] at hsum1
    have hk_mem : c_min ≤ p.c k.castSucc := (p.c_mem_Icc k.castSucc).1
    exact (by nlinarith : -2 * K * (c_max - c_min) ≤ -2 * K * (c_max - p.c k.castSucc)).trans hsum1
  have hexp_eq : Real.exp (∑ i : Fin n,
      if i.val < k.val then 2 * Real.log (f (m (p.c i.succ) / m (p.c i.castSucc))) else 0) =
      genKovalTailProd f m p k.val := by
    rw [Real.exp_sum, genKovalTailProd_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · have hf_pos := h.f_ratio_pos (p.c_mem_Icc i.succ).1 (p.c_succ_le_castSucc i)
        (p.c_mem_Icc i.castSucc).2
      rw [two_mul, Real.exp_add, Real.exp_log hf_pos, sq]
    · exact Real.exp_zero
  exact (Real.exp_le_exp.mpr hsum_le).trans_eq hexp_eq

private lemma insertPoint_tailProd_eq_of_le {f m : ℝ → ℝ} (p : SlugPartition c_min c_max n)
    (k : Fin n) (c_tilde : ℝ) (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    {j : ℕ} (hj : j ≤ k.val) :
    genKovalTailProd f m (p.insertPoint k c_tilde h_lo h_hi) j = genKovalTailProd f m p j := by
  simp only [genKovalTailProd_def]
  rw [← Finset.prod_filter (p := fun r : Fin (n + 1) ↦ r.val < j),
    ← Finset.prod_filter (p := fun i : Fin n ↦ i.val < j)]
  refine Finset.prod_bij
    (fun r hr ↦ ⟨r.val, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hr).2 (hj.trans k.isLt.le)⟩)
    (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congr_arg Fin.val heq))
    (fun i hi ↦ ⟨i.castSucc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
    fun r hr ↦ ?_
  have hrk : r.val < k.val := lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hj
  rw [p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega),
    p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)]
  rfl

private lemma insertPoint_tailProd_ge_of_gt {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    {j : ℕ} (hj : k.val < j) :
    genKovalTailProd f m p j ≤
      genKovalTailProd f m (p.insertPoint k c_tilde h_lo h_hi) (j + 1) := by
  let p' := p.insertPoint k c_tilde h_lo h_hi
  let F' : Fin (n + 1) → ℝ := fun r ↦
    if r.val < j + 1 then (f (m (p'.c r.succ) / m (p'.c r.castSucc))) ^ 2 else 1
  let F : Fin n → ℝ := fun i ↦
    if i.val < j then (f (m (p.c i.succ) / m (p.c i.castSucc))) ^ 2 else 1
  have hsplit_F' : ∏ r : Fin (n + 1), F' r =
      F' k.castSucc * (F' k.succ * ∏ i ∈ Finset.univ.erase k, F' (k.castSucc.succAbove i)) := by
    rw [Fin.prod_univ_succAbove F' k.castSucc,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ F' (k.castSucc.succAbove i)) (Finset.mem_univ k),
      Fin.succAbove_of_le_castSucc k.castSucc k le_rfl]
  have hsplit_F : ∏ i : Fin n, F i = F k * ∏ i ∈ Finset.univ.erase k, F i :=
    (Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k)).symm
  have hprod_eq : ∏ i ∈ Finset.univ.erase k, F i =
      ∏ i ∈ Finset.univ.erase k, F' (k.castSucc.succAbove i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i.val ≠ k.val := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · rw [Fin.succAbove_of_castSucc_lt k.castSucc i hlt]
      have hiff : i.val < j ↔ i.castSucc.val < j + 1 := by simp; omega
      by_cases h1 : i.val < j
      · simp only [F, F', ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        rw [p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega),
          p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)]
        rfl
      · simp only [F, F', ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
    · rw [Fin.succAbove_of_le_castSucc k.castSucc i hgt.le]
      have hiff : i.val < j ↔ i.succ.val < j + 1 := by simp
      by_cases h1 : i.val < j
      · simp only [F, F', ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        rw [p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega),
          p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)]
        rfl
      · simp only [F, F', ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hFk : F k = (f (m (p.c k.succ) / m (p.c k.castSucc))) ^ 2 := ite_eq_left hj
  have hFk_cs : F' k.castSucc = (f (m c_tilde / m (p.c k.castSucc))) ^ 2 := by
    have hc1 : p'.c k.castSucc.castSucc = p.c k.castSucc :=
      p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp)
    have hc2 : p'.c k.castSucc.succ = c_tilde :=
      p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp)
    dsimp only [F']
    rw [Fin.val_castSucc, ite_eq_left (Nat.lt_trans hj (Nat.lt_succ_self _)), hc1, hc2]
  have hFk_sc : F' k.succ = (f (m (p.c k.succ) / m c_tilde)) ^ 2 := by
    have hc3 : p'.c k.succ.castSucc = c_tilde :=
      p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp)
    have hc4 : p'.c k.succ.succ = p.c k.succ :=
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp)
    dsimp only [F']
    rw [Fin.val_succ, ite_eq_left (Nat.succ_lt_succ hj), hc3, hc4]
  have hmc_ne : m c_tilde ≠ 0 :=
    h.hm_ne ⟨(p.c_mem_Icc k.succ).1.trans h_lo.le, h_hi.le.trans (p.c_mem_Icc k.castSucc).2⟩
  have hrat_u := h.ratio_mem_Icc ((p.c_mem_Icc k.succ).1.trans h_lo.le) h_hi.le
    (p.c_mem_Icc k.castSucc).2
  have hrat_v := h.ratio_mem_Icc (p.c_mem_Icc k.succ).1 h_lo.le
    (h_hi.le.trans (p.c_mem_Icc k.castSucc).2)
  have hrat_w := h.ratio_mem_Icc (p.c_mem_Icc k.succ).1 (p.c_succ_le_castSucc k)
    (p.c_mem_Icc k.castSucc).2
  have hmul_rat : (m c_tilde / m (p.c k.castSucc)) * (m (p.c k.succ) / m c_tilde) =
      m (p.c k.succ) / m (p.c k.castSucc) := by field_simp [hmc_ne]
  have hsubmul : f (m (p.c k.succ) / m (p.c k.castSucc)) ≤
      f (m c_tilde / m (p.c k.castSucc)) * f (m (p.c k.succ) / m c_tilde) := by
    rw [← hmul_rat]
    exact h.hf_submul _ hrat_u _ hrat_v (by rw [hmul_rat]; exact hrat_w.2)
  have hsq_le : F k ≤ F' k.castSucc * F' k.succ := by
    rw [hFk, hFk_cs, hFk_sc, ← mul_pow]
    exact pow_le_pow_left₀ (h.hf_pos _ hrat_w).le hsubmul 2
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase k, F' (k.castSucc.succAbove i) :=
    Finset.prod_nonneg fun i _ ↦ by dsimp only [F']; split_ifs <;> positivity
  change ∏ i : Fin n, F i ≤ ∏ r : Fin (n + 1), F' r
  rw [hsplit_F, hsplit_F', hprod_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq_le hprod_nonneg

/-- Exact switching-time comparison `(i)` (`i < k`) and `(ii)` (`k < i`) plus the local step
gain upon inserting `c_tilde ∈ (p.c k.succ, p.c k.castSucc)` (`06-New-proof.tex`, lines 88–97). -/
theorem genKoval_boundaryVolume_sub_insertPoint_ge {f m : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f m) (p : SlugPartition c_min c_max n) (k : Fin n)
    (c_tilde : ℝ) (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc) :
    genKovalTailProd f m p k.val *
        genKovalPairGain f m (p.c k.castSucc) c_tilde (p.c k.succ) ≤
      boundaryVolume (genKovalFrontVel f m) (genKovalBackVel f m) p -
        boundaryVolume (genKovalFrontVel f m) (genKovalBackVel f m)
          (p.insertPoint k c_tilde h_lo h_hi) := by
  let p' := p.insertPoint k c_tilde h_lo h_hi
  let vf := genKovalFrontVel f m
  let vb := genKovalBackVel f m
  have h_lt : ∀ i : Fin n, i.val < k.val →
      equalityCumulTime vf vb p (i.val + 1) = equalityCumulTime vf vb p' (i.val + 1) := by
    intro i hik
    have h1 := genKoval_equalityCumulTime_succ f m p i
    have h2 := genKoval_equalityCumulTime_succ f m p' i.castSucc
    have hc1 : p'.c i.castSucc.castSucc = p.c i.castSucc :=
      p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)
    have hc2 : p'.c i.castSucc.succ = p.c i.succ :=
      p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)
    rw [Fin.val_castSucc, hc1, hc2,
      insertPoint_tailProd_eq_of_le p k c_tilde h_lo h_hi hik.le] at h2
    linarith
  have h_gt : ∀ i : Fin n, k.val < i.val →
      equalityCumulTime vf vb p' (i.val + 2) ≤ equalityCumulTime vf vb p (i.val + 1) := by
    intro i hik
    have h1 := genKoval_equalityCumulTime_succ f m p i
    have h2 := genKoval_equalityCumulTime_succ f m p' i.succ
    have hc1 : p'.c i.succ.castSucc = p.c i.castSucc :=
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)
    have hc2 : p'.c i.succ.succ = p.c i.succ :=
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)
    rw [Fin.val_succ, hc1, hc2] at h2
    have hmul := mul_le_mul_of_nonneg_left
      (insertPoint_tailProd_ge_of_gt h p k c_tilde h_lo h_hi hik)
      (h.f_ratio_pos (p.c_mem_Icc i.succ).1 (p.c_succ_le_castSucc i)
        (p.c_mem_Icc i.castSucc).2).le
    linarith
  have hk_step :
      (p.c k.castSucc - p.c k.succ) * equalityCumulTime vf vb p (k.val + 1) -
        ((p'.c k.castSucc.castSucc - p'.c k.castSucc.succ) *
            equalityCumulTime vf vb p' (k.val + 1) +
          (p'.c k.succ.castSucc - p'.c k.succ.succ) *
            equalityCumulTime vf vb p' (k.val + 2)) =
        genKovalTailProd f m p k.val *
          genKovalPairGain f m (p.c k.castSucc) c_tilde (p.c k.succ) := by
    have hk1 := genKoval_equalityCumulTime_succ f m p k
    have hk2 := genKoval_equalityCumulTime_succ f m p' k.castSucc
    have hk3 := genKoval_equalityCumulTime_succ f m p' k.succ
    have hc1 : p'.c k.castSucc.castSucc = p.c k.castSucc :=
      p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp)
    have hc2 : p'.c k.castSucc.succ = c_tilde :=
      p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp)
    have hc3 : p'.c k.succ.castSucc = c_tilde :=
      p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp)
    have hc4 : p'.c k.succ.succ = p.c k.succ :=
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp)
    have htail_k := insertPoint_tailProd_eq_of_le (f := f) (m := m) p k c_tilde h_lo h_hi le_rfl
    have htail_k1 : genKovalTailProd f m p' (k.val + 1) =
        genKovalTailProd f m p k.val * (f (m c_tilde / m (p.c k.castSucc))) ^ 2 := by
      have hsucc := genKovalTailProd_succ f m p' k.castSucc
      rwa [Fin.val_castSucc, htail_k, hc1, hc2] at hsucc
    rw [Fin.val_castSucc, hc1, hc2, htail_k] at hk2
    rw [Fin.val_succ, hc3, hc4, htail_k1] at hk3
    rw [hc1, hc2, hc3, hc4, genKovalPairGain_def]
    rw [show equalityCumulTime vf vb p (k.val + 1) =
        1 - f (m (p.c k.succ) / m (p.c k.castSucc)) * genKovalTailProd f m p k.val by linarith,
      show equalityCumulTime vf vb p' (k.val + 1) =
        1 - f (m c_tilde / m (p.c k.castSucc)) * genKovalTailProd f m p k.val by linarith,
      show equalityCumulTime vf vb p' (k.val + 2) =
        1 - f (m (p.c k.succ) / m c_tilde) *
          (genKovalTailProd f m p k.val * (f (m c_tilde / m (p.c k.castSucc))) ^ 2) by linarith]
    ring
  let A : Fin n → ℝ := fun j ↦ (p.c j.castSucc - p.c j.succ) * equalityCumulTime vf vb p (j.val + 1)
  let B : Fin (n + 1) → ℝ := fun r ↦
    (p'.c r.castSucc - p'.c r.succ) * equalityCumulTime vf vb p' (r.val + 1)
  have hsumA : ∑ j : Fin n, A j = A k + ∑ j ∈ Finset.univ.erase k, A j :=
    (Finset.add_sum_erase Finset.univ A (Finset.mem_univ k)).symm
  have hsumB : ∑ r : Fin (n + 1), B r =
      B k.castSucc + (B k.succ + ∑ j ∈ Finset.univ.erase k, B (k.castSucc.succAbove j)) := by
    rw [Fin.sum_univ_succAbove B k.castSucc, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ B (k.castSucc.succAbove j)) (Finset.mem_univ k),
      Fin.succAbove_of_le_castSucc k.castSucc k le_rfl]
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase k, (A j - B (k.castSucc.succAbove j)) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hne : j.val ≠ k.val := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc1 : p'.c j.castSucc.castSucc = p.c j.castSucc :=
        p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)
      have hc2 : p'.c j.castSucc.succ = p.c j.succ :=
        p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)
      have hAB : A j = B (k.castSucc.succAbove j) := by
        dsimp only [A, B]
        rw [Fin.succAbove_of_castSucc_lt k.castSucc j hlt, hc1, hc2, h_lt j hlt]
        rfl
      linarith
    · have hc1 : p'.c j.succ.castSucc = p.c j.castSucc :=
        p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)
      have hc2 : p'.c j.succ.succ = p.c j.succ :=
        p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)
      dsimp only [A, B]
      rw [Fin.succAbove_of_le_castSucc k.castSucc j hgt.le, hc1, hc2, Fin.val_succ, ← mul_sub]
      exact mul_nonneg (p.sub_succ_pos j).le (sub_nonneg.mpr (h_gt j hgt))
  rw [boundaryVolume_def, boundaryVolume_def]
  change _ ≤ ((∑ j : Fin n, A j) + c_min) - ((∑ r : Fin (n + 1), B r) + c_min)
  rw [hsumA, hsumB]
  have hdiff : ((A k + ∑ j ∈ Finset.univ.erase k, A j) + c_min) -
      ((B k.castSucc + (B k.succ + ∑ j ∈ Finset.univ.erase k, B (k.castSucc.succAbove j))) +
        c_min) =
      (A k - (B k.castSucc + B k.succ)) +
        ∑ j ∈ Finset.univ.erase k, (A j - B (k.castSucc.succAbove j)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  have hAk : A k - (B k.castSucc + B k.succ) =
      genKovalTailProd f m p k.val *
        genKovalPairGain f m (p.c k.castSucc) c_tilde (p.c k.succ) := hk_step
  linarith

/-- Existence of an optimal `n`-configuration for the generalized Koval model (`1 ≤ n`). -/
theorem genKoval_exists_isOptimalConfig {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (hn : 1 ≤ n) :
    ∃ cfg : SlugConfig c_min c_max n,
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) cfg := by
  refine exists_isOptimalConfig_of_step_gain h.hc_lt hn
    h.continuousOn_genKovalFrontVel h.continuousOn_genKovalBackVel
    h.genKovalFrontVel_pos h.genKovalBackVel_pos
    (fun x hx ↦ genKovalFrontVel_self (h.hm_ne hx) h.hf_one)
    (fun x hx ↦ genKovalBackVel_self (h.hm_ne hx) h.hf_one)
    (fun _ hd p ↦ genKoval_admissible h hd p)
    fun _ hd p ↦ ?_
  let k : Fin _ := ⟨0, hd⟩
  let c_tilde : ℝ := (p.c k.succ + p.c k.castSucc) / 2
  have hgap : p.c k.succ < p.c k.castSucc := p.strictAnti_c k.castSucc_lt_succ
  have h_lo : p.c k.succ < c_tilde := by dsimp [c_tilde]; linarith
  have h_hi : c_tilde < p.c k.castSucc := by dsimp [c_tilde]; linarith
  refine ⟨p.insertPoint k c_tilde h_lo h_hi, ?_⟩
  have hgain := genKoval_boundaryVolume_sub_insertPoint_ge h p k c_tilde h_lo h_hi
  have hpos := mul_pos (genKovalTailProd_pos h p k.val)
    (genKovalPairGain_pos h (p.c_mem_Icc k.succ).1 h_lo h_hi (p.c_mem_Icc k.castSucc).2)
  linarith

/-- Uniform strict volume-gain step for optimal generalized Koval configurations. -/
theorem genKoval_exists_gain_succ {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ (Set.Icc 0 (c_max - c_min)) ∧
      MonotoneOn φ (Set.Icc 0 (c_max - c_min)) ∧
      (∀ d ∈ Set.Ioc 0 (c_max - c_min), 0 < φ d) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (cfg : SlugConfig c_min c_max n),
        IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) cfg →
        ∃ cfg' : SlugConfig c_min c_max (n + 1),
          NoBreakthrough (genKovalFrontVel f m) (genKovalBackVel f m) cfg' ∧
          cfg'.polymerVolume < cfg.polymerVolume - φ cfg.partition.partitionMesh := by
  obtain ⟨K, _, hK⟩ := genKoval_exists_tailProd_lower_bound h
  let Δ := genKovalPairGain f m
  have hΔ_cont := continuousOn_genKovalPairGain h
  have hΔ_pos : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max →
      ∃ c_tilde ∈ Set.Ioo b a, 0 < Δ a c_tilde b := fun a b hb hba ha ↦
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      genKovalPairGain_pos h hb (by linarith) (by linarith) ha⟩
  have hzero_l : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max → Δ a b b = 0 :=
    fun a b hb hba ha ↦ genKovalPairGain_left h hb hba.le ha
  have hzero_r : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max → Δ a a b = 0 :=
    fun a b hb hba ha ↦ genKovalPairGain_right h hb hba.le ha
  let c0 : ℝ := Real.exp (-2 * K * (c_max - c_min))
  have hc0_pos : 0 < c0 := Real.exp_pos _
  let φ : ℝ → ℝ := fun d ↦ c0 * gapMinGain c_min c_max Δ d
  refine ⟨φ, (continuousOn_gapMinGain hΔ_cont).const_mul c0,
    fun _ hd₁ _ hd₂ hd₁₂ ↦
      mul_le_mul_of_nonneg_left (monotoneOn_gapMinGain hΔ_cont hd₁ hd₂ hd₁₂) hc0_pos.le,
    fun d hd ↦ mul_pos hc0_pos (gapMinGain_pos hΔ_cont hΔ_pos d hd), ?_⟩
  intro n hn cfg hopt
  let vf := genKovalFrontVel f m
  let vb := genKovalBackVel f m
  have hadm := genKoval_admissible h hn cfg.partition
  have hbd_eq := isBoundaryEquality_of_isOptimalConfig cfg hn hopt
    (fun j ↦ h.genKovalFrontVel_pos _ (antitonePartitionSet_pair_mem
      cfg.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
    (fun j ↦ h.genKovalBackVel_pos _ (antitonePartitionSet_pair_mem
      cfg.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
    hadm.1 hadm.2.1 hadm.2.2
  obtain ⟨k, hk_mesh⟩ := cfg.partition.exists_eq_partitionMesh hn
  obtain ⟨c_tilde, hc_tilde, hΔ_ge⟩ := exists_midpoint_ge_two_mul_gapMinGain hΔ_cont hΔ_pos
    hzero_l hzero_r (cfg.partition.c_mem_Icc k.succ).1
    (cfg.partition.strictAnti_c k.castSucc_lt_succ) (cfg.partition.c_mem_Icc k.castSucc).2
  let p' := cfg.partition.insertPoint k c_tilde hc_tilde.1 hc_tilde.2
  have hadm' := genKoval_admissible h (Nat.le_add_left 1 n) p'
  let cfg' := mkEqualityConfig vf vb p' (Nat.le_add_left 1 n) hadm'.1 hadm'.2.1 hadm'.2.2
  have hnb' : NoBreakthrough vf vb cfg' := mkEqualityConfig_noBreakthrough vf vb p'
    (Nat.le_add_left 1 n) hadm'.1 hadm'.2.1 hadm'.2.2 fun j ↦ (h.genKovalFrontVel_pos _
      (antitonePartitionSet_pair_mem p'.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).ne'
  have hvol_eq := mkEqualityConfig_polymerVolume vf vb p'
    (Nat.le_add_left 1 n) hadm'.1 hadm'.2.1 hadm'.2.2
  have hvol_sub := genKoval_boundaryVolume_sub_insertPoint_ge h cfg.partition k c_tilde
    hc_tilde.1 hc_tilde.2
  have hδ_mem : cfg.partition.partitionMesh ∈ Set.Ioc 0 (c_max - c_min) :=
    ⟨cfg.partition.partitionMesh_pos hn, cfg.partition.partitionMesh_le hn⟩
  have h2φ_le : 2 * φ cfg.partition.partitionMesh ≤ genKovalTailProd f m cfg.partition k.val *
      Δ (cfg.partition.c k.castSucc) c_tilde (cfg.partition.c k.succ) := by
    rw [show 2 * φ cfg.partition.partitionMesh =
        c0 * (2 * gapMinGain c_min c_max Δ cfg.partition.partitionMesh) by dsimp [φ]; ring]
    rw [hk_mesh] at hΔ_ge
    exact mul_le_mul (hK cfg.partition k) hΔ_ge (mul_nonneg zero_le_two
      (gapMinGain_pos hΔ_cont hΔ_pos _ hδ_mem).le) (genKovalTailProd_pos h cfg.partition k.val).le
  refine ⟨cfg', hnb', ?_⟩
  rw [hvol_eq, hbd_eq.2]
  linarith [mul_pos hc0_pos (gapMinGain_pos hΔ_cont hΔ_pos _ hδ_mem)]

end PairGainAndRefinement
/-! ### 3. Mesh decay (`lm3`), residue expansion (`key-idea`), and main convergence theorem -/

section MeshDecayAndMainTheorem

variable {c_min c_max : ℝ} {n : ℕ}

/-- Partition meshes of optimal $n$-configurations for the generalized Koval model converge to `0`
as `n → ∞`. -/
theorem genKoval_partitionMesh_tendsto_zero {f m : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f m)
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh) atTop (𝓝 0) := by
  obtain ⟨φ, _, hφ_mono, hφ_pos, hstep⟩ := genKoval_exists_gain_succ h
  exact partitionMesh_tendsto_zero_of_gain h.hc_lt cfg hopt hφ_pos
    (hφ_mono.mono Ioc_subset_Icc_self) fun _ hn cfg' hopt' ↦ hstep hn cfg' hopt'

/-- Multiplicative power-law residue $h(x, y) = f(m(x) / m(y)) / (m(x) / m(y))^q - 1$. -/
noncomputable def genKovalResidue (f m : ℝ → ℝ) (q x y : ℝ) : ℝ :=
  f (m x / m y) / (m x / m y) ^ q - 1

/-- Definitional unfolding of `genKovalResidue`. -/
theorem genKovalResidue_def (f m : ℝ → ℝ) (q x y : ℝ) :
    genKovalResidue f m q x y = f (m x / m y) / (m x / m y) ^ q - 1 := rfl

@[simp, grind =]
theorem genKovalResidue_self {f m : ℝ → ℝ} {q x : ℝ} (hm : m x ≠ 0) (hf1 : f 1 = 1) :
    genKovalResidue f m q x x = 0 := by
  simp [genKovalResidue_def, div_self hm, hf1]

/-- Uniform little-o estimate for `genKovalResidue` at `q := derivWithin f (Set.Icc 1 M) 1`,
derived from $C^1$ regularity of `u ↦ f u / u ^ q - 1` at `1` and Lipschitzness of `m`
(`06-New-proof.tex`, lines 216–224). -/
theorem genKovalResidue_uniform_littleO {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m) :
    let q : ℝ := derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc c_min c_max, ∀ y ∈ Set.Icc c_min c_max,
      x ≤ y → y - x < δ → |genKovalResidue f m q x y| ≤ ε * (y - x) := by
  intro q ε hε
  let M : ℝ := m c_min / m c_max
  have hM : 1 < M := h.one_lt_ratio
  have huniq : UniqueDiffOn ℝ (Set.Icc 1 M) := uniqueDiffOn_Icc hM
  let ψ : ℝ → ℝ := fun u ↦ f u / u ^ q - 1
  have h1_mem : (1 : ℝ) ∈ Set.Icc 1 M := ⟨le_rfl, hM.le⟩
  have hu_pos : ∀ u ∈ Set.Icc 1 M, 0 < u := fun u hu ↦ lt_of_lt_of_le zero_lt_one hu.1
  have hψ_cd : ContDiffOn ℝ 1 ψ (Set.Icc 1 M) :=
    (h.hf_contDiff.div (contDiffOn_id.rpow_const_of_ne fun u hu ↦ (hu_pos u hu).ne')
      fun u hu ↦ (Real.rpow_pos_of_pos (hu_pos u hu) q).ne').sub contDiffOn_const
  have hf_at1 : HasDerivWithinAt f q (Set.Icc 1 M) 1 :=
    (h.hf_contDiff.differentiableOn_one 1 h1_mem).hasDerivWithinAt
  have hrpow_at1 : HasDerivWithinAt (fun u : ℝ ↦ u ^ q) q (Set.Icc 1 M) 1 := by
    have hd := ((hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
      (p := q)).hasDerivWithinAt (s := Set.Icc 1 M)
    simpa using hd
  have hψ_at1 : HasDerivWithinAt ψ 0 (Set.Icc 1 M) 1 := by
    have hdiv : HasDerivWithinAt (fun u ↦ f u / u ^ q - 1)
        ((q * (1 : ℝ) ^ q - f 1 * q) / ((1 : ℝ) ^ q) ^ 2 - 0) (Set.Icc 1 M) 1 :=
      (hf_at1.div hrpow_at1 (by simp)).sub (hasDerivWithinAt_const 1 (Set.Icc 1 M) 1)
    simpa [ψ, h.hf_one] using hdiv
  have hψ_deriv1 : derivWithin ψ (Set.Icc 1 M) 1 = 0 := hψ_at1.derivWithin (huniq 1 h1_mem)
  obtain ⟨L_m, hLm_pos, hLm⟩ := h.exists_lipschitz_m
  have hmc_max_pos : 0 < m c_max := h.hm_pos c_max ⟨h.hc_lt.le, le_rfl⟩
  let C_m : ℝ := L_m / m c_max
  have hCm_pos : 0 < C_m := div_pos hLm_pos hmc_max_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    ((hψ_cd.continuousOn_derivWithin huniq le_rfl) 1 h1_mem) (ε / C_m) (div_pos hε hCm_pos)
  refine ⟨δ₁ / C_m, div_pos hδ₁_pos hCm_pos, fun x hx y hy hxy hdiff ↦ ?_⟩
  have hu_mem : m x / m y ∈ Set.Icc 1 M := h.ratio_mem_Icc hx.1 hxy hy.2
  have hmy_pos : 0 < m y := h.hm_pos y hy
  have hmc_le_my : m c_max ≤ m y := h.hm_strictAnti.antitoneOn hy ⟨h.hc_lt.le, le_rfl⟩ hy.2
  have hu_sub : m x / m y - 1 ≤ C_m * (y - x) := by
    have hmxmy : |m x - m y| ≤ L_m * (y - x) := by
      have hbm := hLm x hx y hy
      rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at hbm
    rw [show m x / m y - 1 = (m x - m y) / m y by field_simp [hmy_pos.ne']]
    calc (m x - m y) / m y
        ≤ |m x - m y| / m y := div_le_div_of_nonneg_right (le_abs_self _) hmy_pos.le
      _ ≤ (L_m * (y - x)) / m y := div_le_div_of_nonneg_right hmxmy hmy_pos.le
      _ ≤ (L_m * (y - x)) / m c_max :=
          div_le_div_of_nonneg_left (mul_nonneg hLm_pos.le (sub_nonneg.mpr hxy))
            hmc_max_pos hmc_le_my
      _ = C_m * (y - x) := by dsimp [C_m]; ring
  have hu_lt_δ₁ : m x / m y - 1 < δ₁ := by
    calc m x / m y - 1 ≤ C_m * (y - x) := hu_sub
      _ < C_m * (δ₁ / C_m) := mul_lt_mul_of_pos_left hdiff hCm_pos
      _ = δ₁ := mul_div_cancel₀ δ₁ hCm_pos.ne'
  have hsub_icc : Set.Icc 1 (m x / m y) ⊆ Set.Icc 1 M := Set.Icc_subset_Icc_right hu_mem.2
  have hmvi : ‖ψ (m x / m y) - ψ 1‖ ≤ (ε / C_m) * ‖m x / m y - 1‖ := by
    refine (convex_Icc 1 (m x / m y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw ↦ (hψ_cd.differentiableOn_one w (hsub_icc hw)).hasDerivWithinAt.mono hsub_icc)
      (fun w hw ↦ ?_) (left_mem_Icc.mpr hu_mem.1) (right_mem_Icc.mpr hu_mem.1)
    have hw_dist : dist w 1 < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
      exact lt_of_le_of_lt (sub_le_sub_right hw.2 1) hu_lt_δ₁
    have hbd := hδ₁ (hsub_icc hw) hw_dist
    rw [hψ_deriv1, Real.dist_eq, sub_zero] at hbd
    exact hbd.le
  have hψ1 : ψ 1 = 0 := by simp [ψ, h.hf_one]
  rw [hψ1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu_mem.1)] at hmvi
  calc |genKovalResidue f m q x y| = |ψ (m x / m y)| := rfl
    _ ≤ (ε / C_m) * (m x / m y - 1) := hmvi
    _ ≤ (ε / C_m) * (C_m * (y - x)) := mul_le_mul_of_nonneg_left hu_sub (div_pos hε hCm_pos).le
    _ = ε * (y - x) := by field_simp [hCm_pos.ne']

/-- Telescoping representation of $1 - T_{j+1}$ in terms of `genKovalResidue`. -/
theorem genKoval_equalityCumulTime_eq_rpow_mul {f m : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f m) (p : SlugPartition c_min c_max n) (j : Fin n) :
    let q : ℝ := derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1
    1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1) =
      (m (p.c j.castSucc) * m (p.c j.succ) / (m c_max) ^ 2) ^ q *
        ((1 + genKovalResidue f m q (p.c j.succ) (p.c j.castSucc)) *
          ∏ i : Fin n,
            if i.val < j.val then
              (1 + genKovalResidue f m q (p.c i.succ) (p.c i.castSucc)) ^ 2
            else 1) := by
  intro q
  have hm_pos_all : ∀ r : Fin (n + 1), 0 < m (p.c r) := fun r ↦ h.hm_pos _ (p.c_mem_Icc r)
  have hmc_max_pos : 0 < m c_max := h.hm_pos c_max ⟨h.hc_lt.le, le_rfl⟩
  have hres_eq : ∀ i : Fin n,
      f (m (p.c i.succ) / m (p.c i.castSucc)) =
        (m (p.c i.succ) / m (p.c i.castSucc)) ^ q *
          (1 + genKovalResidue f m q (p.c i.succ) (p.c i.castSucc)) := by
    intro i
    have hrpow_pos : 0 < (m (p.c i.succ) / m (p.c i.castSucc)) ^ q :=
      Real.rpow_pos_of_pos (div_pos (hm_pos_all _) (hm_pos_all _)) q
    rw [genKovalResidue_def, add_sub_cancel]
    exact (mul_div_cancel₀ _ hrpow_pos.ne').symm
  have htele : ∀ k (hk : k ≤ n),
      (∏ i : Fin n,
        if i.val < k then (m (p.c i.succ) / m (p.c i.castSucc)) ^ q else 1) =
      (m (p.c ⟨k, Nat.lt_succ_of_le hk⟩) / m c_max) ^ q := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
      simp [h0, div_self hmc_max_pos.ne']
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_lt hk
      let kFin : Fin n := ⟨k, hk⟩
      have ihk := ih hk'
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin),
        ite_eq_right (lt_irrefl k), one_mul] at ihk
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ kFin),
        ite_eq_left (Nat.lt_succ_self k)]
      have hrest : ∏ i ∈ Finset.univ.erase kFin,
          (if i.val < k + 1 then (m (p.c i.succ) / m (p.c i.castSucc)) ^ q else 1) =
          ∏ i ∈ Finset.univ.erase kFin,
            (if i.val < k then (m (p.c i.succ) / m (p.c i.castSucc)) ^ q else 1) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hne : i.val ≠ k := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [hiff]
      rw [hrest, ihk, mul_comm, ← Real.mul_rpow (div_nonneg (hm_pos_all _).le hmc_max_pos.le)
        (div_nonneg (hm_pos_all _).le (hm_pos_all _).le)]
      congr 1
      have hcs : p.c kFin.castSucc = p.c ⟨k, Nat.lt_succ_of_le hk'⟩ := rfl
      have hsc : p.c kFin.succ = p.c ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcs, hsc]; field_simp [(hm_pos_all _).ne']
  have htele_sq :
      (∏ i : Fin n,
        if i.val < j.val then ((m (p.c i.succ) / m (p.c i.castSucc)) ^ q) ^ 2 else 1) =
      ((m (p.c j.castSucc) / m c_max) ^ q) ^ 2 := by
    have hcs : p.c j.castSucc = p.c ⟨j.val, Nat.lt_succ_of_le j.isLt.le⟩ := rfl
    rw [hcs, ← htele j.val j.isLt.le, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [genKoval_equalityCumulTime_succ, genKovalTailProd_def, hres_eq j]
  have htail_split :
      (∏ i : Fin n, if i.val < j.val then (f (m (p.c i.succ) / m (p.c i.castSucc))) ^ 2 else 1) =
      (∏ i : Fin n,
        if i.val < j.val then ((m (p.c i.succ) / m (p.c i.castSucc)) ^ q) ^ 2 else 1) *
      (∏ i : Fin n, if i.val < j.val then
        (1 + genKovalResidue f m q (p.c i.succ) (p.c i.castSucc)) ^ 2 else 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> [rw [hres_eq i, mul_pow]; simp]
  rw [htail_split, htele_sq]
  have hrpow_prod : (m (p.c j.succ) / m (p.c j.castSucc)) ^ q *
      ((m (p.c j.castSucc) / m c_max) ^ q) ^ 2 =
      (m (p.c j.castSucc) * m (p.c j.succ) / (m c_max) ^ 2) ^ q := by
    rw [sq, ← Real.mul_rpow (div_nonneg (hm_pos_all _).le hmc_max_pos.le)
      (div_nonneg (hm_pos_all _).le hmc_max_pos.le),
      ← Real.mul_rpow (div_nonneg (hm_pos_all _).le (hm_pos_all _).le)
        (mul_nonneg (div_nonneg (hm_pos_all _).le hmc_max_pos.le)
          (div_nonneg (hm_pos_all _).le hmc_max_pos.le))]
    congr 1; field_simp [(hm_pos_all _).ne', hmc_max_pos.ne']
  rw [← hrpow_prod]; ring

private lemma exp_neg_two_abs_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp (-2 * |x|) ≤ 1 + x ∧ 1 + x ≤ Real.exp |x| := by
  have hpos : 0 < 1 - |x| := by linarith
  have hlog : Real.log (1 - |x|)⁻¹ ≤ (1 - |x|)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have hinv : (1 - |x|)⁻¹ - 1 ≤ 2 * |x| := by
    rw [show (1 - |x|)⁻¹ - 1 = |x| / (1 - |x|) by field_simp [hpos.ne']; ring]
    calc |x| / (1 - |x|) ≤ |x| / (1 / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg x) one_half_pos (by linarith)
      _ = 2 * |x| := by ring
  have hneg_log : -2 * |x| ≤ Real.log (1 - |x|) := by
    rw [Real.log_inv] at hlog; linarith
  have hexp_lo : Real.exp (-2 * |x|) ≤ 1 - |x| :=
    (Real.exp_le_exp.mpr hneg_log).trans_eq (Real.exp_log hpos)
  exact ⟨by linarith [neg_abs_le x],
    (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x).trans
      (Real.exp_le_exp.mpr (le_abs_self x))⟩

private lemma prod_ite_exp_eq (p : SlugPartition c_min c_max n) (j : Fin n) (a : ℝ) :
    (∏ i : Fin n, if i.val < j.val then Real.exp (a * (p.c i.castSucc - p.c i.succ)) else 1) =
      Real.exp (a * (c_max - p.c j.castSucc)) := by
  have hite : ∀ i : Fin n,
      (if i.val < j.val then Real.exp (a * (p.c i.castSucc - p.c i.succ)) else 1) =
      Real.exp (a * (if i.val < j.val then p.c i.castSucc - p.c i.succ else 0)) := by
    intro i; split_ifs <;> simp
  simp_rw [hite, ← Real.exp_sum, ← Finset.mul_sum, sum_ite_lt_sub p j.isLt.le]
  rfl

/-- Two-sided exponential bounds on $1 - T_{j+1}$ from uniform residue bounds. -/
theorem genKoval_one_sub_profile_bounds {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (p : SlugPartition c_min c_max n) (j : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_half : ε * (c_max - c_min) ≤ 1 / 2)
    (hres : ∀ i : Fin n,
      |genKovalResidue f m (derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1)
        (p.c i.succ) (p.c i.castSucc)| ≤ ε * (p.c i.castSucc - p.c i.succ)) :
    let q : ℝ := derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1
    (m (p.c j.castSucc) * m (p.c j.succ) / (m c_max) ^ 2) ^ q *
        Real.exp (-4 * ε * (c_max - c_min)) ≤
      1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1) ∧
    1 - equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m) p (j.val + 1) ≤
      (m (p.c j.castSucc) * m (p.c j.succ) / (m c_max) ^ 2) ^ q *
        Real.exp (2 * ε * (c_max - c_min)) := by
  intro q
  let r : Fin n → ℝ := fun i ↦ genKovalResidue f m q (p.c i.succ) (p.c i.castSucc)
  have hstep_bd : ∀ i : Fin n,
      Real.exp (-2 * ε * (p.c i.castSucc - p.c i.succ)) ≤ 1 + r i ∧
      1 + r i ≤ Real.exp (ε * (p.c i.castSucc - p.c i.succ)) := by
    intro i
    have hgap_le : p.c i.castSucc - p.c i.succ ≤ c_max - c_min := by
      linarith [(p.c_mem_Icc i.castSucc).2, (p.c_mem_Icc i.succ).1]
    have hexp := exp_neg_two_abs_le_one_add
      ((hres i).trans ((mul_le_mul_of_nonneg_left hgap_le hε).trans hε_half))
    exact ⟨(Real.exp_le_exp.mpr (by linarith [hres i])).trans hexp.1,
      hexp.2.trans (Real.exp_le_exp.mpr (hres i))⟩
  let H : ℝ := (1 + r j) * ∏ i : Fin n, if i.val < j.val then (1 + r i) ^ 2 else 1
  have hj_gap_nn : 0 ≤ p.c j.castSucc - p.c j.succ := (p.sub_succ_pos j).le
  have hj_succ_ge : c_min ≤ p.c j.succ := (p.c_mem_Icc j.succ).1
  have htot_le : 2 * (c_max - p.c j.castSucc) + (p.c j.castSucc - p.c j.succ) ≤
      2 * (c_max - c_min) := by linarith
  have hH_lo : Real.exp (-4 * ε * (c_max - c_min)) ≤ H := by
    have hprod_lo : (∏ i : Fin n,
        if i.val < j.val then Real.exp ((-4 * ε) * (p.c i.castSucc - p.c i.succ)) else 1) ≤
        ∏ i : Fin n, if i.val < j.val then (1 + r i) ^ 2 else 1 := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by split_ifs <;> positivity) fun i _ ↦ ?_
      split_ifs
      · have hsq := pow_le_pow_left₀ (Real.exp_pos _).le (hstep_bd i).1 2
        rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-2 * ε * (p.c i.castSucc - p.c i.succ)) =
          (-4 * ε) * (p.c i.castSucc - p.c i.succ) by push_cast; ring] at hsq
      · exact le_rfl
    have hmul_lo := mul_le_mul (hstep_bd j).1 hprod_lo
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity)
      ((Real.exp_pos _).le.trans (hstep_bd j).1)
    rw [prod_ite_exp_eq p j (-4 * ε), ← Real.exp_add] at hmul_lo
    refine (Real.exp_le_exp.mpr ?_).trans hmul_lo
    have hmul_le := mul_le_mul_of_nonneg_left htot_le hε
    linarith
  have hH_hi : H ≤ Real.exp (2 * ε * (c_max - c_min)) := by
    have hprod_hi : (∏ i : Fin n, if i.val < j.val then (1 + r i) ^ 2 else 1) ≤
        ∏ i : Fin n,
          if i.val < j.val then Real.exp ((2 * ε) * (p.c i.castSucc - p.c i.succ)) else 1 := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ by split_ifs <;> positivity) fun i _ ↦ ?_
      split_ifs
      · have hsq := pow_le_pow_left₀ ((Real.exp_pos _).le.trans (hstep_bd i).1) (hstep_bd i).2 2
        rwa [← Real.exp_nat_mul, show (2 : ℕ) * (ε * (p.c i.castSucc - p.c i.succ)) =
          (2 * ε) * (p.c i.castSucc - p.c i.succ) by push_cast; ring] at hsq
      · exact le_rfl
    have hmul_hi := mul_le_mul (hstep_bd j).2 hprod_hi
      (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity) (Real.exp_pos _).le
    rw [prod_ite_exp_eq p j (2 * ε), ← Real.exp_add] at hmul_hi
    refine hmul_hi.trans (Real.exp_le_exp.mpr ?_)
    have hmul_le := mul_le_mul_of_nonneg_left htot_le hε
    linarith
  have hbase_nn : 0 ≤ (m (p.c j.castSucc) * m (p.c j.succ) / (m c_max) ^ 2) ^ q :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg (h.hm_pos _ (p.c_mem_Icc j.castSucc)).le
      (h.hm_pos _ (p.c_mem_Icc j.succ)).le) (sq_nonneg _)) q
  rw [genKoval_equalityCumulTime_eq_rpow_mul h p j]
  exact ⟨mul_le_mul_of_nonneg_left hH_lo hbase_nn, mul_le_mul_of_nonneg_left hH_hi hbase_nn⟩

/-- Main convergence theorem for the generalized Koval model: optimal injection profiles converge
pointwise on all of `[c_min, c_max]` (including `c = c_max`) to
`limitingProfile m c_max (-2 * derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1)`. -/
theorem genKoval_tendsto_limitingProfile {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (limitingProfile m c_max (-2 * derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1) c)) := by
  let q : ℝ := derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1
  let L : ℝ := (m c_max / m c) ^ (-2 * q)
  have hmc_pos : 0 < m c := h.hm_pos c hc
  have hmc_max_pos : 0 < m c_max := h.hm_pos c_max ⟨h.hc_lt.le, le_rfl⟩
  rw [← show 1 - L = limitingProfile m c_max (-2 * q) c from limitingProfile_def m c_max (-2 * q) c]
  suffices hsub : Tendsto (fun n : ℕ ↦ 1 - (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c)
      atTop (𝓝 L) by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  let pickJ : ∀ n : ℕ, Fin (n + 1) := fun n ↦
    if hlt : c < c_max then
      ((cfg (n + 1) (Nat.succ_pos n)).partition.existsUnique_mem_Ico hc.1 hlt).choose
    else ⟨0, Nat.succ_pos n⟩
  have hpick_mem : ∀ n : ℕ,
      (cfg (n + 1) (Nat.succ_pos n)).partition.c (pickJ n).succ ≤ c ∧
      c ≤ (cfg (n + 1) (Nat.succ_pos n)).partition.c (pickJ n).castSucc := by
    intro n
    dsimp only [pickJ]
    split_ifs with hlt
    · have hspec :=
        ((cfg (n + 1) (Nat.succ_pos n)).partition.existsUnique_mem_Ico hc.1 hlt).choose_spec
      exact ⟨hspec.1.1, hspec.1.2.le⟩
    · have hce : c = c_max := le_antisymm hc.2 (le_of_not_gt hlt)
      have hsucc_le : (cfg (n + 1) (Nat.succ_pos n)).partition.c
          ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).succ) ≤ c_max :=
        ((cfg (n + 1) (Nat.succ_pos n)).partition.c_mem_Icc _).2
      have hcs_eq : (cfg (n + 1) (Nat.succ_pos n)).partition.c
          ((⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc) = c_max :=
        (cfg (n + 1) (Nat.succ_pos n)).partition.c_zero
      exact ⟨le_trans hsucc_le hce.symm.le, le_trans hce.le (le_of_eq hcs_eq.symm)⟩
  have hpick_prof : ∀ n : ℕ,
      (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c =
        equalityCumulTime (genKovalFrontVel f m) (genKovalBackVel f m)
          (cfg (n + 1) (Nat.succ_pos n)).partition ((pickJ n).val + 1) := by
    intro n
    let cfg_n := cfg (n + 1) (Nat.succ_pos n)
    have hadm := genKoval_admissible h (Nat.succ_pos n) cfg_n.partition
    have hbd := isBoundaryEquality_of_isOptimalConfig cfg_n (Nat.succ_pos n)
      (hopt (n + 1) (Nat.succ_pos n))
      (fun j ↦ h.genKovalFrontVel_pos _ (antitonePartitionSet_pair_mem
        cfg_n.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
      (fun j ↦ h.genKovalBackVel_pos _ (antitonePartitionSet_pair_mem
        cfg_n.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
      hadm.1 hadm.2.1 hadm.2.2
    dsimp only [pickJ]
    split_ifs with hlt
    · have hspec := (cfg_n.partition.existsUnique_mem_Ico hc.1 hlt).choose_spec
      rw [cfg_n.injectionProfile_eq_of_mem_Ico hspec.1.1 hspec.1.2]
      exact hbd.1 _
    · rw [le_antisymm hc.2 (le_of_not_gt hlt), cfg_n.injectionProfile_c_max (Nat.succ_pos n)]
      exact hbd.1 ⟨0, Nat.succ_pos n⟩
  have hmesh_lim := genKoval_partitionMesh_tendsto_zero h cfg hopt
  have hm_lim : ∀ (f_idx : ∀ n, Fin (n + 2)),
      (∀ n, ‖(cfg (n + 1) (Nat.succ_pos n)).partition.c (f_idx n) - c‖ ≤
        (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh) →
      Tendsto (fun n : ℕ ↦ m ((cfg (n + 1) (Nat.succ_pos n)).partition.c (f_idx n)))
        atTop (𝓝 (m c)) := fun f_idx hf_bd ↦
    (h.hm_cont c hc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hf_bd hmesh_lim))
      (Eventually.of_forall fun n ↦ (cfg (n + 1) (Nat.succ_pos n)).partition.c_mem_Icc _))
  have hm_left_lim := hm_lim (fun n ↦ (pickJ n).castSucc) fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hpick_mem n).2)]
    have hgap := (cfg (n + 1) (Nat.succ_pos n)).partition.sub_le_partitionMesh (pickJ n)
    linarith [(hpick_mem n).1]
  have hm_right_lim := hm_lim (fun n ↦ (pickJ n).succ) fun n ↦ by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hpick_mem n).1)]
    have hgap := (cfg (n + 1) (Nat.succ_pos n)).partition.sub_le_partitionMesh (pickJ n)
    linarith [(hpick_mem n).2]
  let A : ℕ → ℝ := fun n ↦
    (m ((cfg (n + 1) (Nat.succ_pos n)).partition.c (pickJ n).castSucc) *
      m ((cfg (n + 1) (Nat.succ_pos n)).partition.c (pickJ n).succ) / (m c_max) ^ 2) ^ q
  have hA_lim : Tendsto A atTop (𝓝 L) := by
    have hbase_pos : 0 < m c * m c / (m c_max) ^ 2 := by positivity
    have hL_eq' : (m c * m c / (m c_max) ^ 2) ^ q = L := by
      have heq1 : m c * m c / (m c_max) ^ 2 = (m c_max / m c) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (div_pos hmc_max_pos hmc_pos).le, Real.rpow_two]
        field_simp [hmc_pos.ne', hmc_max_pos.ne']
      rw [heq1, ← Real.rpow_mul (div_pos hmc_max_pos hmc_pos).le]
    rw [← hL_eq']
    exact (continuousAt_id.rpow continuousAt_const (Or.inl hbase_pos.ne')).tendsto.comp
      ((hm_left_lim.mul hm_right_lim).div_const ((m c_max) ^ 2))
  rw [Metric.tendsto_atTop]
  intro η hη
  have hgap_pos : 0 < c_max - c_min := sub_pos.mpr h.hc_lt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt
    (η / (3 * (L + 1))) (by positivity)
  let ε : ℝ := min (1 / (2 * (c_max - c_min))) (ρ / (8 * (c_max - c_min)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_half : ε * (c_max - c_min) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hgap_pos.le).trans_eq
      (by field_simp [hgap_pos.ne'])
  have hexp_bd : ∀ t : ℝ, |t| ≤ 4 * ε * (c_max - c_min) → |Real.exp t - 1| < η / (3 * (L + 1)) :=
    fun t ht ↦ by
      have hdist : dist t 0 < ρ := by
        rw [Real.dist_eq, sub_zero]
        calc |t| ≤ 4 * ε * (c_max - c_min) := ht
          _ ≤ 4 * (ρ / (8 * (c_max - c_min))) * (c_max - c_min) := by gcongr; exact min_le_right _ _
          _ = ρ / 2 := by field_simp [hgap_pos.ne']; ring
          _ < ρ := half_lt_self hρ_pos
      simpa [Real.dist_eq] using hρ hdist
  have hexp_lo_bd := hexp_bd (-4 * ε * (c_max - c_min)) (by
    rw [show -4 * ε * (c_max - c_min) = -(4 * ε * (c_max - c_min)) by ring, abs_neg,
      abs_of_nonneg (by positivity)])
  have hexp_hi_bd := hexp_bd (2 * ε * (c_max - c_min)) (by
    rw [abs_of_nonneg (by positivity)]; nlinarith [hε_pos.le, hgap_pos.le])
  obtain ⟨δ, hδ_pos, hδ⟩ := genKovalResidue_uniform_littleO h ε hε_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hmesh_lim δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hA_lim (min (η / 3) 1)
    (lt_min (by positivity) one_pos)
  refine ⟨max N₁ N₂, fun n hnN ↦ ?_⟩
  let p_n := (cfg (n + 1) (Nat.succ_pos n)).partition
  have hmesh_n : p_n.partitionMesh < δ := by
    have h0 := hN₁ n (le_trans (le_max_left N₁ N₂) hnN)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (p_n.partitionMesh_pos (Nat.succ_pos n))] at h0
  have hA_n : |A n - L| < min (η / 3) 1 := by
    have h0 := hN₂ n (le_trans (le_max_right N₁ N₂) hnN)
    rwa [Real.dist_eq] at h0
  have hres_n : ∀ i : Fin (n + 1),
      |genKovalResidue f m q (p_n.c i.succ) (p_n.c i.castSucc)| ≤
        ε * (p_n.c i.castSucc - p_n.c i.succ) := fun i ↦
    hδ _ (p_n.c_mem_Icc i.succ) _ (p_n.c_mem_Icc i.castSucc) (p_n.c_succ_le_castSucc i)
      (lt_of_le_of_lt (p_n.sub_le_partitionMesh i) hmesh_n)
  obtain ⟨hlo, hhi⟩ := genKoval_one_sub_profile_bounds h p_n (pickJ n) hε_pos.le hε_half hres_n
  rw [← hpick_prof n] at hlo hhi
  have hA_le : A n ≤ L + 1 := by linarith [(abs_lt.mp hA_n).2, min_le_right (η / 3) 1]
  have hA_abs : |A n - L| < η / 3 := lt_of_lt_of_le hA_n (min_le_left _ _)
  have hL1_eq : (L + 1) * (η / (3 * (L + 1))) = η / 3 := by
    field_simp [(by positivity : (0 : ℝ) < L + 1).ne']
  have h1 : A n * (Real.exp (2 * ε * (c_max - c_min)) - 1) ≤ (L + 1) * (η / (3 * (L + 1))) :=
    mul_le_mul hA_le ((le_abs_self _).trans hexp_hi_bd.le)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hexp_lt : 1 - Real.exp (-4 * ε * (c_max - c_min)) < η / (3 * (L + 1)) := by
    have := (abs_lt.mp hexp_lo_bd).1
    linarith
  have h2 : A n * (1 - Real.exp (-4 * ε * (c_max - c_min))) ≤ (L + 1) * (η / (3 * (L + 1))) :=
    mul_le_mul hA_le hexp_lt.le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hε_pos.le, hgap_pos.le])))
      (by positivity)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hA_abs).1], by linarith [(abs_lt.mp hA_abs).2]⟩

/-- Viscosity form of the generalized Koval limiting profile theorem. -/
theorem genKoval_tendsto_limitingProfile_of_viscosity {c_min c_max k : ℝ} {f μ : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f (mobility k μ))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f (mobility k μ))
        (genKovalBackVel f (mobility k μ)) (cfg n hn))
    {c : ℝ} (hc : c ∈ Set.Icc c_min c_max) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
      (𝓝 (1 - (μ c / μ c_max) ^
        (-2 * derivWithin f (Set.Icc 1 (μ c_max / μ c_min)) 1))) := by
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    have hpos := h.hm_pos c hc; rw [mobility_def, hk0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hμ_ne : ∀ x ∈ Set.Icc c_min c_max, μ x ≠ 0 := fun x hx hμ0 ↦ by
    have hpos := h.hm_pos x hx; rw [mobility_def, hμ0, div_zero] at hpos; exact lt_irrefl 0 hpos
  have hμ_min := hμ_ne c_min ⟨le_rfl, h.hc_lt.le⟩
  have hμ_max := hμ_ne c_max ⟨h.hc_lt.le, le_rfl⟩
  have hratio : mobility k μ c_min / mobility k μ c_max = μ c_max / μ c_min := by
    simp only [mobility_def]; field_simp [hk_ne, hμ_min, hμ_max]
  have hlim := genKoval_tendsto_limitingProfile h cfg hopt hc
  rwa [limitingProfile_eq_viscosity hk_ne (hμ_ne c hc) hμ_max, hratio] at hlim

/-- Convergence of optimal polymer volumes in the generalized Koval model
(`05-NumericalSolution.tex`, lines 13–16). -/
theorem genKoval_tendsto_polymerVolume {f m : ℝ → ℝ} (h : IsGenKovalPair c_min c_max f m)
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).polymerVolume) atTop
      (𝓝 (limitingPolymerVolume m c_min c_max
        (-2 * derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1))) :=
  (limitingPolymerVolume_def m c_min c_max _).symm ▸ tendsto_polymerVolume_of_tendsto h.hc_lt
    (fun n ↦ Nat.succ_pos n) (fun n ↦ cfg (n + 1) (Nat.succ_pos n))
    fun _ hc ↦ genKoval_tendsto_limitingProfile h cfg hopt hc

/-- Convergence of optimal relative polymer mass gains in the generalized Koval model
(`05-NumericalSolution.tex`, lines 8–16). -/
theorem genKoval_tendsto_polymerGain {V₁ : ℝ} {f m : ℝ → ℝ}
    (h : IsGenKovalPair c_min c_max f m)
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (genKovalFrontVel f m) (genKovalBackVel f m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ polymerGain V₁ (cfg (n + 1) (Nat.succ_pos n)).polymerVolume) atTop
      (𝓝 (limitingPolymerGain m c_min c_max
        (-2 * derivWithin f (Set.Icc 1 (m c_min / m c_max)) 1) V₁)) :=
  (limitingPolymerGain_def m c_min c_max _ V₁).symm ▸
    (limitingPolymerVolume_def m c_min c_max _).symm ▸ tendsto_polymerGain_of_tendsto h.hc_lt
      (fun n ↦ Nat.succ_pos n) (fun n ↦ cfg (n + 1) (Nat.succ_pos n))
      fun _ hc ↦ genKoval_tendsto_limitingProfile h cfg hopt hc

end MeshDecayAndMainTheorem
/-! ### 4. Intended-domain non-vacuity check -/

section NonVacuity

/-- Intended-domain witness: the naive Koval / Todd–Longstaff velocity law `f x = x⁻¹` paired
with exponential mobility `m c = Real.exp (-c)` on `[0, 1]` satisfies `IsGenKovalPair` with
limiting exponent `β = 2`. -/
theorem exists_isGenKovalPair_witness :
    IsGenKovalPair 0 1 (fun x : ℝ ↦ x⁻¹) (fun c : ℝ ↦ Real.exp (-c)) ∧
      -2 * derivWithin (fun x : ℝ ↦ x⁻¹)
        (Set.Icc 1 (Real.exp (-0) / Real.exp (-1))) 1 = 2 := by
  have hsc : ∀ c' : ℝ, StrictConvexOn ℝ Set.univ (fun c : ℝ ↦ (Real.exp (-c') / Real.exp (-c))⁻¹) :=
    fun c' ↦ by
      have heq : (fun c : ℝ ↦ (Real.exp (-c') / Real.exp (-c))⁻¹) =
          fun c : ℝ ↦ Real.exp (c' - c) := by
        ext c; rw [inv_div, ← Real.exp_sub]; ring_nf
      rw [heq]
      refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      have hcomb : c' - (a • x + b • y) = a • (c' - x) + b • (c' - y) := by
        calc c' - (a • x + b • y) = (a + b) * c' - (a * x + b * y) := by
              rw [hab, one_mul]; simp only [smul_eq_mul]
          _ = a • (c' - x) + b • (c' - y) := by simp only [smul_eq_mul]; ring
      dsimp only; rw [hcomb]
      exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (fun h ↦ hxy (by linarith))
        ha hb hab
  have hPair : IsGenKovalPair 0 1 (fun x : ℝ ↦ x⁻¹) (fun c : ℝ ↦ Real.exp (-c)) :=
    ⟨zero_lt_one, (contDiff_id.neg.exp).contDiffOn, fun c _ ↦ Real.exp_pos (-c),
      fun _ _ _ _ hab ↦ Real.exp_lt_exp.mpr (neg_lt_neg hab),
      (contDiffOn_inv (𝕜 := ℝ) (n := 1)).mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1),
      by simp, fun x hx ↦ inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx.1),
      fun _ hx _ _ hxy ↦ inv_strictAnti₀ (lt_of_lt_of_le zero_lt_one hx.1) hxy,
      fun a _ b _ _ ↦ le_of_eq (mul_inv a b),
      fun c' _ ↦ (hsc c').convexOn.subset (Set.subset_univ _) (convex_Icc c' 1),
      Or.inr fun c' _ ↦ (hsc c').subset (Set.subset_univ _) (convex_Icc c' 1)⟩
  refine ⟨hPair, ?_⟩
  have huniq := uniqueDiffOn_Icc hPair.one_lt_ratio 1 ⟨le_rfl, hPair.one_lt_ratio.le⟩
  have hd : HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-1)
      (Set.Icc 1 (Real.exp (-0) / Real.exp (-1))) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).hasDerivWithinAt
      (s := Set.Icc 1 (Real.exp (-0) / Real.exp (-1)))
  rw [hd.derivWithin huniq]; ring

end NonVacuity

end Papers.arxiv_2012_03114
