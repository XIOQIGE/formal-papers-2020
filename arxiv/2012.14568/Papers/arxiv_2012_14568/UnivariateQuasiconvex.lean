module

public import Papers.arxiv_2012_14568.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Univariate Quasi-Convex Polynomials and the Constancy Subspace

This module establishes the univariate and directional preliminaries from Section 2 of
He-Jing Hong and Ze-Chun Hu, *Unlinking Theorem for Symmetric Quasi-convex Polynomials*
(`arXiv:2012.14568`, `main.tex`).

## Main declarations

- `MvPolynomial.restrictLine`: restriction of `p : MvPolynomial (Fin n) ℝ` to an affine line
  `t ↦ b + t • v`, as a univariate `Polynomial ℝ`.
- `Polynomial.quasiconvex_strictMono_atTop_or_strictAnti_atBot`: any non-constant univariate
  quasi-convex polynomial is eventually strictly increasing with limit `+∞` at `+∞` or eventually
  strictly decreasing with limit `+∞` at `-∞`.
- `Polynomial.tendsto_atTop_of_nonneg`: if a non-constant univariate polynomial is nonnegative
  everywhere, then it diverges to `+∞` as `t → +∞`.
- `Polynomial.eq_C_of_quasiconvex_bddAbove`: every univariate quasi-convex polynomial that is
  bounded above is constant.
- `MvPolynomial.evalEuclidean_add_smul_const_of_quasiconvex`: if a quasi-convex polynomial on
  `EuclideanSpace ℝ (Fin n)` is constant along one affine line in direction `β₂`, then it is
  constant along every affine line in direction `β₂`.
- `MvPolynomial.constancySubspace`: the constancy subspace `S_U` of vectors `α` along which
  `t ↦ U (t • α)` vanishes identically, together with its characterization for quasi-convex
  polynomials vanishing at `0`.

## Source correspondence

- `main.tex`:
  - Lemma 2.1 (lines 133–145):
    `Polynomial.quasiconvex_strictMono_atTop_or_strictAnti_atBot`.
  - Corollary 2.2 (lines 233–236):
    `Polynomial.eq_C_of_quasiconvex_bddAbove`.
  - Corollary 2.3 (lines 239–247):
    `MvPolynomial.evalEuclidean_add_smul_const_of_quasiconvex`.
  - Corollary 2.4 (lines 279–287):
    `MvPolynomial.constancySubspace`, `MvPolynomial.coe_constancySubspace_of_quasiconvex`,
    `MvPolynomial.mem_constancySubspace_iff`.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.«arxiv_2012_14568»

namespace Polynomial

private lemma quasiconvex_atTop_of_lt {g : Polynomial ℝ}
    (hg_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ g.eval t))
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hval : g.eval t₁ < g.eval t₂) :
    ∃ t₀ : ℝ, (∀ u v : ℝ, t₀ ≤ u → u < v → g.eval u < g.eval v) ∧
      Tendsto (fun t ↦ g.eval t) atTop atTop := by
  have hge : ∀ t : ℝ, t₂ < t → g.eval t₂ ≤ g.eval t := by
    intro t ht
    let α : ℝ := (t - t₂) / (t - t₁)
    have ht1_pos : 0 < t - t₁ := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by linarith) ht1_pos.le
    have hα1 : α ≤ 1 := (div_le_one ht1_pos).mpr (by linarith)
    have hconv : α * t₁ + (1 - α) * t = t₂ := by
      dsimp only [α]
      field_simp [ht1_pos.ne']
      ring
    have hqc := (quasiconvexOn_univ_iff_Icc.mp hg_qc) α ⟨hα0, hα1⟩ t₁ t
    simp only [smul_eq_mul, hconv] at hqc
    rcases le_max_iff.mp hqc with h1 | h2
    · exact False.elim (not_le_of_gt hval h1)
    · exact h2
  have hdeg_nat : g.natDegree ≠ 0 := by
    intro h0
    have hC := _root_.Polynomial.eq_C_of_natDegree_eq_zero h0
    have heq : g.eval t₁ = g.eval t₂ := by rw [hC]; simp
    exact hval.ne heq
  have hdeg : 0 < g.degree :=
    _root_.Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg_nat)
  have hlc_pos : 0 < g.leadingCoeff := by
    by_contra hle
    rw [not_lt] at hle
    have hbot := g.tendsto_atBot_of_leadingCoeff_nonpos hdeg hle
    obtain ⟨t, ht_lt, ht_gt⟩ := ((hbot.eventually_lt_atBot (g.eval t₂)).and
      (eventually_gt_atTop t₂)).exists
    exact not_le_of_gt ht_lt (hge t ht_gt)
  have hderiv_pos : ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → 0 < g.derivative.eval t := by
    by_cases h1 : g.natDegree = 1
    · refine ⟨0, fun t _ ↦ ?_⟩
      have hd0 : g.derivative.natDegree = 0 := by rw [_root_.Polynomial.natDegree_derivative, h1]
      rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero hd0, _root_.Polynomial.eval_C, ← hd0,
        ← _root_.Polynomial.leadingCoeff, _root_.Polynomial.leadingCoeff_derivative, h1]
      simpa using hlc_pos
    · have hdg : 0 < g.derivative.natDegree := by
        rw [_root_.Polynomial.natDegree_derivative]
        omega
      have hdg' : 0 < g.derivative.degree :=
        _root_.Polynomial.natDegree_pos_iff_degree_pos.mp hdg
      have hdlc : 0 ≤ g.derivative.leadingCoeff := by
        rw [_root_.Polynomial.leadingCoeff_derivative]
        positivity
      have htop := g.derivative.tendsto_atTop_of_leadingCoeff_nonneg hdg' hdlc
      exact Filter.eventually_atTop.mp (htop.eventually_gt_atTop 0)
  obtain ⟨t₀, ht₀⟩ := hderiv_pos
  refine ⟨t₀, fun u v hu huv ↦ ?_, g.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc_pos.le⟩
  have hmono : StrictMonoOn (fun t ↦ g.eval t) (Set.Ici t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici t₀) g.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(g.hasDerivAt t).deriv]
    exact ht₀ t ht.le
  exact hmono hu (hu.trans huv.le) huv

private lemma quasiconvex_atBot_of_gt {g : Polynomial ℝ}
    (hg_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ g.eval t))
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hval : g.eval t₂ < g.eval t₁) :
    ∃ t₀ : ℝ, (∀ u v : ℝ, v < u → u ≤ t₀ → g.eval u < g.eval v) ∧
      Tendsto (fun t ↦ g.eval t) atBot atTop := by
  let h : Polynomial ℝ := g.comp (-_root_.Polynomial.X)
  have hh_eval : ∀ t : ℝ, h.eval t = g.eval (-t) := fun t ↦ by simp [h]
  have hh_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ h.eval t) := by
    rw [quasiconvexOn_univ_iff_Icc] at hg_qc ⊢
    intro α hα x y
    have := hg_qc α hα (-x) (-y)
    simpa [hh_eval, neg_add, mul_neg, add_comm] using this
  obtain ⟨t₀, ht₀, hlim⟩ := quasiconvex_atTop_of_lt hh_qc (neg_lt_neg ht₁₂)
    (by simpa [hh_eval] using hval)
  refine ⟨-t₀, fun u v hvu hu ↦ ?_, ?_⟩
  · simpa [hh_eval] using ht₀ (-u) (-v) (le_neg.mpr hu) (neg_lt_neg hvu)
  · have hcomp : (fun t ↦ g.eval t) = (fun t ↦ h.eval t) ∘ Neg.neg := by
      funext t
      simp [hh_eval]
    rw [hcomp]
    exact hlim.comp tendsto_neg_atBot_atTop

/-- **Univariate quasi-convex polynomial dichotomy**: any non-constant univariate quasi-convex
polynomial is either eventually strictly increasing with limit `+∞` at `+∞` or eventually
strictly decreasing with limit `+∞` at `-∞`. -/
theorem quasiconvex_strictMono_atTop_or_strictAnti_atBot {g : Polynomial ℝ}
    (hg_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ g.eval t))
    (hnonconst : ∃ t₁ t₂ : ℝ, g.eval t₁ ≠ g.eval t₂) :
    (∃ t₀ : ℝ, (∀ u v : ℝ, t₀ ≤ u → u < v → g.eval u < g.eval v) ∧
        Tendsto (fun t ↦ g.eval t) atTop atTop) ∨
      (∃ t₀ : ℝ, (∀ u v : ℝ, v < u → u ≤ t₀ → g.eval u < g.eval v) ∧
        Tendsto (fun t ↦ g.eval t) atBot atTop) := by
  obtain ⟨a, b, hab⟩ := hnonconst
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rcases lt_or_gt_of_ne hab with h1 | h2
    · exact Or.inl (quasiconvex_atTop_of_lt hg_qc hlt h1)
    · exact Or.inr (quasiconvex_atBot_of_gt hg_qc hlt h2)
  · exact False.elim (hab rfl)
  · rcases lt_or_gt_of_ne hab.symm with h1 | h2
    · exact Or.inl (quasiconvex_atTop_of_lt hg_qc hgt h1)
    · exact Or.inr (quasiconvex_atBot_of_gt hg_qc hgt h2)

/-- A non-constant univariate polynomial that is everywhere nonnegative diverges to `+∞` as
`t → +∞`. -/
theorem tendsto_atTop_of_nonneg {g : Polynomial ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ g.eval t)
    (hnonconst : ∃ t₁ t₂ : ℝ, g.eval t₁ ≠ g.eval t₂) :
    Tendsto (fun t ↦ g.eval t) atTop atTop := by
  have hdeg_nat : g.natDegree ≠ 0 := by
    intro h0
    obtain ⟨t₁, t₂, hne⟩ := hnonconst
    have hC := _root_.Polynomial.eq_C_of_natDegree_eq_zero h0
    exact hne (by rw [hC]; simp)
  have hdeg : 0 < g.degree :=
    _root_.Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg_nat)
  have hlc_pos : 0 < g.leadingCoeff := by
    by_contra hle
    rw [not_lt] at hle
    have hbot := g.tendsto_atBot_of_leadingCoeff_nonpos hdeg hle
    obtain ⟨t, ht⟩ := (hbot.eventually_lt_atBot 0).exists
    exact not_le_of_gt ht (hnonneg t)
  exact g.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc_pos.le

/-- Any univariate quasi-convex polynomial bounded above is constant. -/
theorem eq_C_of_quasiconvex_bddAbove {g : Polynomial ℝ}
    (hg_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ g.eval t))
    (hbdd : BddAbove (Set.range fun t ↦ g.eval t)) :
    g = _root_.Polynomial.C (g.eval 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hconst : ∀ t₁ t₂ : ℝ, g.eval t₁ = g.eval t₂ := by
    by_contra hne
    push Not at hne
    rcases quasiconvex_strictMono_atTop_or_strictAnti_atBot hg_qc hne with
      ⟨_, _, htop⟩ | ⟨_, _, hbot⟩
    · obtain ⟨t, ht⟩ := (htop.eventually_gt_atTop M).exists
      exact not_le_of_gt ht (hM ⟨t, rfl⟩)
    · obtain ⟨t, ht⟩ := (hbot.eventually_gt_atTop M).exists
      exact not_le_of_gt ht (hM ⟨t, rfl⟩)
  have hdeg : g.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < g.degree :=
      _root_.Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hpos)
    have habs := g.abs_tendsto_atTop hdeg_pos
    obtain ⟨t, ht⟩ := (habs.eventually_gt_atTop |g.eval 0|).exists
    rw [hconst t 0] at ht
    exact lt_irrefl _ ht
  have hC := _root_.Polynomial.eq_C_of_natDegree_eq_zero hdeg
  conv_lhs => rw [hC]
  conv_rhs => rw [hC]
  simp

/-- Evaluation form of `Polynomial.eq_C_of_quasiconvex_bddAbove`. -/
theorem eval_eq_const_of_quasiconvex_bddAbove {g : Polynomial ℝ}
    (hg_qc : QuasiconvexOn ℝ Set.univ (fun t ↦ g.eval t))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, g.eval t ≤ M) (t : ℝ) :
    g.eval t = g.eval 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hC := eq_C_of_quasiconvex_bddAbove hg_qc ⟨M, Set.forall_mem_range.mpr hM⟩
  conv_lhs => rw [hC]
  simp

end Polynomial

namespace MvPolynomial

variable {n : ℕ}

/-- Restrict a multivariate polynomial `p : MvPolynomial (Fin n) ℝ` to the affine line
`t ↦ b + t • v` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def restrictLine (p : MvPolynomial (Fin n) ℝ)
    (b v : EuclideanSpace ℝ (Fin n)) : Polynomial ℝ :=
  _root_.MvPolynomial.aeval
    (fun i ↦ _root_.Polynomial.C (b i) + _root_.Polynomial.C (v i) * _root_.Polynomial.X) p

theorem restrictLine_def (p : MvPolynomial (Fin n) ℝ)
    (b v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.restrictLine p b v =
      _root_.MvPolynomial.aeval
        (fun i ↦ _root_.Polynomial.C (b i) + _root_.Polynomial.C (v i) * _root_.Polynomial.X) p :=
  rfl

@[simp, grind =]
theorem eval_restrictLine (p : MvPolynomial (Fin n) ℝ)
    (b v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (MvPolynomial.restrictLine p b v).eval t = evalEuclidean p (b + t • v) := by
  rw [restrictLine_def, evalEuclidean_apply,
    _root_.MvPolynomial.eval_aeval_C_add_C_mul_X (p := p) (a := fun i ↦ b i) (v := fun i ↦ v i) t]
  rfl

/-- Restricting a quasi-convex multivariate polynomial to an affine line yields a univariate
quasi-convex polynomial. -/
theorem quasiconvexOn_eval_restrictLine {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (b v : EuclideanSpace ℝ (Fin n)) :
    QuasiconvexOn ℝ Set.univ (fun t ↦ (MvPolynomial.restrictLine U b v).eval t) := by
  rw [quasiconvexOn_univ_iff_Icc] at hU_qc ⊢
  intro α hα t₁ t₂
  simp only [eval_restrictLine, smul_eq_mul]
  have hpt : b + (α * t₁ + (1 - α) * t₂) • v =
      α • (b + t₁ • v) + (1 - α) • (b + t₂ • v) := by
    ext i
    simp
    ring
  rw [hpt]
  exact hU_qc α hα (b + t₁ • v) (b + t₂ • v)

/-- If a quasi-convex polynomial `U` on `EuclideanSpace ℝ (Fin n)` is constant along one affine
line `t ↦ β₁ + t • β₂`, then it is constant along every affine line `t ↦ b + t • β₂` in the
same direction `β₂`. -/
theorem evalEuclidean_add_smul_const_of_quasiconvex {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    {β₁ β₂ : EuclideanSpace ℝ (Fin n)}
    (hconst : ∀ t : ℝ, evalEuclidean U (β₁ + t • β₂) = evalEuclidean U β₁)
    (b : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalEuclidean U (b + t • β₂) = evalEuclidean U b := by
  have hg_qc := quasiconvexOn_eval_restrictLine hU_qc b β₂
  have hbdd : ∃ M : ℝ, ∀ s : ℝ, (MvPolynomial.restrictLine U b β₂).eval s ≤ M := by
    refine ⟨max (evalEuclidean U ((2 : ℝ) • b - β₁)) (evalEuclidean U β₁), fun s ↦ ?_⟩
    rw [eval_restrictLine]
    have hmid : b + s • β₂ =
        (1 / 2 : ℝ) • ((2 : ℝ) • b - β₁) + (1 - 1 / 2 : ℝ) • (β₁ + (2 * s) • β₂) := by
      ext i
      simp
      ring
    rw [hmid]
    have hle := (quasiconvexOn_univ_iff_Icc.mp hU_qc) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
      ((2 : ℝ) • b - β₁) (β₁ + (2 * s) • β₂)
    rwa [hconst (2 * s)] at hle
  have heq := Polynomial.eval_eq_const_of_quasiconvex_bddAbove hg_qc hbdd t
  simpa [eval_restrictLine] using heq

/-- The constancy subspace `S_U` of a polynomial `U : MvPolynomial (Fin n) ℝ`: the linear span
of all directions `α` along which `t ↦ U (t • α)` vanishes identically. When `U` is quasi-convex
with `U 0 = 0`, this subspace coincides with `{α | ∀ t : ℝ, evalEuclidean U (t • α) = 0}`. -/
@[expose]
def constancySubspace (U : MvPolynomial (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {α : EuclideanSpace ℝ (Fin n) | ∀ t : ℝ, evalEuclidean U (t • α) = 0}

theorem constancySubspace_def (U : MvPolynomial (Fin n) ℝ) :
    constancySubspace U =
      Submodule.span ℝ {α : EuclideanSpace ℝ (Fin n) | ∀ t : ℝ, evalEuclidean U (t • α) = 0} :=
  rfl

/-- For a quasi-convex polynomial `U` with `U 0 = 0`, `{α | ∀ t : ℝ, U (t • α) = 0}` is a vector
subspace of `EuclideanSpace ℝ (Fin n)` equal to `constancySubspace U`. -/
theorem coe_constancySubspace_of_quasiconvex {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hU0 : evalEuclidean U 0 = 0) :
    (constancySubspace U : Set (EuclideanSpace ℝ (Fin n))) =
      {α : EuclideanSpace ℝ (Fin n) | ∀ t : ℝ, evalEuclidean U (t • α) = 0} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {α | ∀ t : ℝ, evalEuclidean U (t • α) = 0}
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := fun t ↦ by simpa using hU0
  have hadd : ∀ {α₁ α₂ : EuclideanSpace ℝ (Fin n)}, α₁ ∈ S → α₂ ∈ S → α₁ + α₂ ∈ S := by
    intro α₁ α₂ h₁ h₂ t
    have hconst₂ : ∀ s : ℝ, evalEuclidean U (0 + s • α₂) = evalEuclidean U 0 := fun s ↦ by
      rw [zero_add, h₂ s, hU0]
    have hstep := evalEuclidean_add_smul_const_of_quasiconvex hU_qc hconst₂ (t • α₁) t
    have hsum : t • (α₁ + α₂) = t • α₁ + t • α₂ := smul_add t α₁ α₂
    rw [hsum, hstep, h₁ t]
  have hsmul : ∀ (c : ℝ) {α : EuclideanSpace ℝ (Fin n)}, α ∈ S → c • α ∈ S := by
    intro c α h t
    rw [smul_smul]
    exact h (t * c)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := S
      zero_mem' := h0
      add_mem' := hadd
      smul_mem' := hsmul }
  have hspan : Submodule.span ℝ S = W :=
    le_antisymm (Submodule.span_le.mpr subset_rfl) Submodule.subset_span
  rw [constancySubspace_def]
  change ((Submodule.span ℝ S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n))) = S
  rw [hspan]
  rfl

/-- Membership characterization for `constancySubspace U` when `U` is quasi-convex with
`U 0 = 0`. -/
theorem mem_constancySubspace_iff {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hU0 : evalEuclidean U 0 = 0) (α : EuclideanSpace ℝ (Fin n)) :
    α ∈ constancySubspace U ↔ ∀ t : ℝ, evalEuclidean U (t • α) = 0 := by
  rw [← SetLike.mem_coe, coe_constancySubspace_of_quasiconvex hU_qc hU0]
  rfl

/-- Translating any point by a vector in `constancySubspace U` leaves `evalEuclidean U`
unchanged. -/
theorem evalEuclidean_add_mem_constancySubspace {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hU0 : evalEuclidean U 0 = 0) {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ∈ constancySubspace U) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean U (x + α) = evalEuclidean U x := by
  have hα' := (mem_constancySubspace_iff hU_qc hU0 α).mp hα
  have hconst : ∀ s : ℝ, evalEuclidean U (0 + s • α) = evalEuclidean U 0 := fun s ↦ by
    rw [zero_add, hα' s, hU0]
  simpa using evalEuclidean_add_smul_const_of_quasiconvex hU_qc hconst x 1

/-- Subtracting a vector in `constancySubspace U` leaves `evalEuclidean U` unchanged. -/
theorem evalEuclidean_sub_mem_constancySubspace {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hU0 : evalEuclidean U 0 = 0) {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ∈ constancySubspace U) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean U (x - α) = evalEuclidean U x := by
  rw [sub_eq_add_neg]
  exact evalEuclidean_add_mem_constancySubspace hU_qc hU0 (Submodule.neg_mem _ hα) x

end MvPolynomial

end Papers.«arxiv_2012_14568»
