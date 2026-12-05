module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "On Lagrange
   multiplier theorems for non-smooth optimization for a large class of variational models in
   Banach spaces", arXiv:2007.02772v3, https://arxiv.org/abs/2007.02772. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential Clarke Directional Derivatives and Generalized Local Subgradients

This module formalizes the introductory nonsmooth variational calculus of Fabio Silva Botelho,
*On Lagrange multiplier theorems for non-smooth optimization for a large class of variational
models in Banach spaces* (`arXiv:2007.02772v3`), under standard Lean axioms, and establishes its
exact equivalence with the filter-based Clarke calculus in `VariationalAnalysis`:

1. **Ball-form local Lipschitz continuity**: equivalence between pointwise local Lipschitz
   continuity (`VariationalAnalysis.IsLocallyLipschitzAt`) and existence of an open ball radius
   `r > 0` and constant `K > 0` satisfying `|F u - F v| ≤ K * ‖u - v‖` on `Metric.ball u₀ r`.
2. **Sequential generalized directional derivative and generalized local subgradient**: admissible
   approaching sequence pairs `(uSeq, tSeq)` (`IsAdmissibleClarkeSeq`), real sequential difference
   quotient upper limits (`seqDiffQuotientLimsup`) with local Lipschitz boundedness and
   coboundedness guards, the sequential Clarke directional derivative $H_u(\varphi)$
   (`seqClarkeDirDeriv`), exact agreement and attainment against
   `(VariationalAnalysis.clarkeDirDeriv F u φ).toReal`, continuous-parameter `𝓝[>] 0` difference
   quotient bounds, and characterization of `VariationalAnalysis.clarkeSubdiff F u` as the dual set
   `{uStar : StrongDual ℝ U | ∀ φ, uStar φ ≤ seqClarkeDirDeriv F u φ}`.
3. **Sublinearity, convexity, continuity, and nonsmooth benchmarks**: directional subadditivity,
   positive scalar homogeneity, vanishing at zero, convexity, Lipschitz continuity of
   `seqClarkeDirDeriv F u`, and closed-form evaluations for `x ↦ ‖x‖` and `t ↦ -|t|` at `0`.

## Main declarations

- `Papers.arxiv_2007_02772.isLocallyLipschitzAt_iff_exists_ball`
- `Papers.arxiv_2007_02772.IsAdmissibleClarkeSeq`,
  `Papers.arxiv_2007_02772.seqDiffQuotientLimsup`,
  `Papers.arxiv_2007_02772.seqClarkeDirDeriv`
- `Papers.arxiv_2007_02772.isBoundedUnder_seqDiffQuotient`,
  `Papers.arxiv_2007_02772.isCoboundedUnder_seqDiffQuotient`,
  `Papers.arxiv_2007_02772.abs_seqDiffQuotientLimsup_le`
- `Papers.arxiv_2007_02772.seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv`,
  `Papers.arxiv_2007_02772.isGreatest_setOf_seqDiffQuotientLimsup`,
  `Papers.arxiv_2007_02772.limsup_nhdsGT_le_seqClarkeDirDeriv`,
  `Papers.arxiv_2007_02772.nonneg_seqClarkeDirDeriv_of_quadratic_perturbation`
- `Papers.arxiv_2007_02772.mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv`,
  `Papers.arxiv_2007_02772.setOf_forall_le_seqClarkeDirDeriv_eq_clarkeSubdiff`
- `Papers.arxiv_2007_02772.seqClarkeDirDeriv_add_le`,
  `Papers.arxiv_2007_02772.seqClarkeDirDeriv_smul_of_pos`,
  `Papers.arxiv_2007_02772.convexOn_seqClarkeDirDeriv`,
  `Papers.arxiv_2007_02772.continuous_seqClarkeDirDeriv`,
  `Papers.arxiv_2007_02772.seqClarkeDirDeriv_norm_zero`,
  `Papers.arxiv_2007_02772.seqClarkeDirDeriv_neg_abs_zero`

## Source correspondence

Anchored to `main.tex`, Section 1 (lines 50–183; Theorem 1.1 analytic Hahn–Banach at
lines 70–93, Definition 1.2 dual spaces at lines 97–107, and Theorem 1.3 geometric Hahn–Banach
at lines 111–116 are unproved textbook preliminaries imported from Mathlib):

- Definition 1.4 (`main.tex:121–126`): `isLocallyLipschitzWithAt_iff_exists_ball`,
  `isLocallyLipschitzAt_iff_exists_ball`.
- Definition 1.5 (`main.tex:130–138`): `IsAdmissibleClarkeSeq`, `isAdmissibleClarkeSeq_def`,
  `isAdmissibleClarkeSeq_iff`, `isAdmissibleClarkeSeq_const_invSucc`, `seqDiffQuotientLimsup`,
  `seqDiffQuotientLimsup_def`, `eventually_abs_seqDiffQuotient_le`,
  `isBoundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt`,
  `isCoboundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt`, `isBoundedUnder_seqDiffQuotient`,
  `isCoboundedUnder_seqDiffQuotient`, `abs_seqDiffQuotientLimsup_le`, `seqClarkeDirDeriv`,
  `seqClarkeDirDeriv_def`, `nonempty_setOf_seqDiffQuotientLimsup`,
  `bddAbove_setOf_seqDiffQuotientLimsup`, `le_seqClarkeDirDeriv_of_isAdmissibleClarkeSeq`,
  `seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv`, `isGreatest_setOf_seqDiffQuotientLimsup`,
  `exists_isAdmissibleClarkeSeq_seqDiffQuotientLimsup_eq`,
  `ereal_limsup_nhdsGT_le_seqClarkeDirDeriv`, `limsup_nhdsGT_le_seqClarkeDirDeriv`,
  `le_seqClarkeDirDeriv_of_eventually_nhdsGT`,
  `nonneg_seqClarkeDirDeriv_of_quadratic_perturbation`,
  `mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv`,
  `setOf_forall_le_seqClarkeDirDeriv_eq_clarkeSubdiff`,
  `exists_mem_clarkeSubdiff_apply_eq_seqClarkeDirDeriv`.
- Proposition 1.6 (`main.tex:144–183`): `seqClarkeDirDeriv_add_le`, `seqClarkeDirDeriv_smul_of_pos`,
  `seqClarkeDirDeriv_smul_of_nonneg`, `seqClarkeDirDeriv_zero`, `abs_seqClarkeDirDeriv_le`,
  `abs_seqClarkeDirDeriv_sub_le`, `convexOn_seqClarkeDirDeriv`, `continuous_seqClarkeDirDeriv`,
  `seqClarkeDirDeriv_norm_zero`, `seqClarkeDirDeriv_neg_abs_zero`,
  `seqClarkeDirDeriv_norm_zero_strict_subadd`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2007_02772

/-! ### Filter and `EReal` Upper-Limit Helpers -/

private lemma ereal_limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) :
    Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isBoundedUnder_of_eventually_abs_le {α : Type*} {l : Filter α} {u : α → ℝ} {M : ℝ}
    (h : ∀ᶠ x in l, |u x| ≤ M) : l.IsBoundedUnder (· ≤ ·) u :=
  ⟨M, by simpa [eventually_map] using h.mono fun _ hx ↦ (abs_le.1 hx).2⟩

private lemma isCoboundedUnder_of_eventually_abs_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → ℝ} {M : ℝ} (h : ∀ᶠ x in l, |u x| ≤ M) : l.IsCoboundedUnder (· ≤ ·) u :=
  ⟨-M, fun a ha ↦ by
    have ha' : ∀ᶠ x in l, u x ≤ a := by simpa [eventually_map] using ha
    obtain ⟨x, hx₁, hx₂⟩ := (h.and ha').exists
    exact (abs_le.1 hx₁).1.trans hx₂⟩

private lemma abs_limsup_le_of_eventually_abs_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → ℝ} {M : ℝ} (h : ∀ᶠ x in l, |u x| ≤ M) : |Filter.limsup u l| ≤ M := by
  have hbd := isBoundedUnder_of_eventually_abs_le h
  have hco := isCoboundedUnder_of_eventually_abs_le h
  refine abs_le.2 ⟨?_, Filter.limsup_le_of_le hco (h.mono fun _ hx ↦ (abs_le.1 hx).2)⟩
  refine Filter.le_limsup_of_le hbd fun b hb ↦ ?_
  obtain ⟨x, hx₁, hx₂⟩ := (h.and hb).exists
  exact (abs_le.1 hx₁).1.trans hx₂

private lemma coe_limsup_eq_limsup_coe {α : Type*} {l : Filter α} [l.NeBot] {u : α → ℝ}
    (hco : l.IsCoboundedUnder (· ≤ ·) u) (hbd : l.IsBoundedUnder (· ≤ ·) u) :
    ((Filter.limsup u l : ℝ) : EReal) = Filter.limsup (fun x ↦ (u x : EReal)) l := by
  set L : ℝ := Filter.limsup u l
  refine le_antisymm ?_ ?_
  · have hlow : ∀ ε > (0 : ℝ), ((L - ε : ℝ) : EReal) ≤ Filter.limsup (fun x ↦ (u x : EReal)) l :=
      fun ε hε ↦ by
        have hfreq : ∃ᶠ x in l, L - ε < u x :=
          (Filter.le_limsup_iff hco hbd).1 le_rfl (L - ε) (by linarith)
        exact Filter.le_limsup_of_frequently_le
          (hfreq.mono fun _ hx ↦ EReal.coe_le_coe_iff.2 hx.le)
    generalize Filter.limsup (fun x ↦ (u x : EReal)) l = z at hlow ⊢
    induction z with
    | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 (hlow 1 zero_lt_one)))
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.1 (hlow ε hε)]
  · have hupp : ∀ ε > (0 : ℝ), Filter.limsup (fun x ↦ (u x : EReal)) l ≤ ((L + ε : ℝ) : EReal) :=
      fun ε hε ↦ by
        have hev : ∀ᶠ x in l, u x < L + ε :=
          (Filter.limsup_le_iff hco hbd).1 le_rfl (L + ε) (by linarith)
        exact ereal_limsup_le_of_eventually_le (hev.mono fun _ hx ↦ EReal.coe_le_coe_iff.2 hx.le)
    have hlow₁ : ((L - 1 : ℝ) : EReal) ≤ Filter.limsup (fun x ↦ (u x : EReal)) l := by
      have hfreq : ∃ᶠ x in l, L - 1 < u x :=
        (Filter.le_limsup_iff hco hbd).1 le_rfl (L - 1) (by linarith)
      exact Filter.le_limsup_of_frequently_le
        (hfreq.mono fun _ hx ↦ EReal.coe_le_coe_iff.2 hx.le)
    generalize Filter.limsup (fun x ↦ (u x : EReal)) l = z at hupp hlow₁ ⊢
    induction z with
    | bot => exact bot_le
    | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 (hupp 1 zero_lt_one)))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hupp ε hε)

/-! ### Ball-Form Local Lipschitz Continuity -/

section LocallyLipschitzBall

variable {U : Type*} [SeminormedAddCommGroup U]

/-- Open-ball characterization of `VariationalAnalysis.IsLocallyLipschitzWithAt`: `F : U → ℝ` is
locally `K`-Lipschitz at `u₀` if and only if `0 ≤ K` and `|F u - F v| ≤ K * ‖u - v‖` holds on some
open ball `Metric.ball u₀ r` with `r > 0`. -/
theorem isLocallyLipschitzWithAt_iff_exists_ball {K : ℝ} {F : U → ℝ} {u₀ : U} :
    VariationalAnalysis.IsLocallyLipschitzWithAt K F u₀ ↔
      0 ≤ K ∧ ∃ r > 0, ∀ u ∈ Metric.ball u₀ r, ∀ v ∈ Metric.ball u₀ r,
        |F u - F v| ≤ K * ‖u - v‖ := by
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨V, hV, hlip⟩ ↦ ?_, fun ⟨r, hr, hlip⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨r, hr, fun u hu v hv ↦ hlip u (hsub hu) v (hsub hv)⟩
  · exact ⟨Metric.ball u₀ r, Metric.ball_mem_nhds u₀ hr, hlip⟩

/-- Open-ball characterization of `VariationalAnalysis.IsLocallyLipschitzAt` with strictly positive
radius and Lipschitz constant: `F : U → ℝ` is locally Lipschitz at `u₀` if and only if there exist
`r > 0` and `K > 0` such that `|F u - F v| ≤ K * ‖u - v‖` for all `u, v ∈ Metric.ball u₀ r`. -/
theorem isLocallyLipschitzAt_iff_exists_ball {F : U → ℝ} {u₀ : U} :
    VariationalAnalysis.IsLocallyLipschitzAt F u₀ ↔
      ∃ r > 0, ∃ K > 0, ∀ u ∈ Metric.ball u₀ r, ∀ v ∈ Metric.ball u₀ r,
        |F u - F v| ≤ K * ‖u - v‖ := by
  rw [VariationalAnalysis.isLocallyLipschitzAt_iff]
  refine ⟨fun ⟨K₀, hK₀⟩ ↦ ?_, fun ⟨r, hr, K, hK, hlip⟩ ↦ ?_⟩
  · obtain ⟨hK₀_nonneg, r, hr, hlip⟩ := isLocallyLipschitzWithAt_iff_exists_ball.1 hK₀
    refine ⟨r, hr, K₀ + 1, by positivity, fun u hu v hv ↦ ?_⟩
    exact (hlip u hu v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith : K₀ ≤ K₀ + 1) (norm_nonneg _))
  · exact ⟨K, isLocallyLipschitzWithAt_iff_exists_ball.2 ⟨hK.le, r, hr, hlip⟩⟩

end LocallyLipschitzBall

/-! ### Admissible Approaching Sequences and Sequential Clarke Calculus -/

section SequentialClarke

variable {U : Type*} [SeminormedAddCommGroup U]

/-- An admissible approaching sequence pair `(uSeq, tSeq)` at `u : U` for the sequential Clarke
directional derivative: `0 < tSeq n` for all `n : ℕ`, `uSeq` converges to `u`, and `tSeq` converges
to `0` along `atTop`. -/
def IsAdmissibleClarkeSeq (u : U) (uSeq : ℕ → U) (tSeq : ℕ → ℝ) : Prop :=
  (∀ n, 0 < tSeq n) ∧ Tendsto uSeq atTop (𝓝 u) ∧ Tendsto tSeq atTop (𝓝 0)

/-- Definitional unfolding of `IsAdmissibleClarkeSeq`. -/
theorem isAdmissibleClarkeSeq_def (u : U) (uSeq : ℕ → U) (tSeq : ℕ → ℝ) :
    IsAdmissibleClarkeSeq u uSeq tSeq ↔
      (∀ n, 0 < tSeq n) ∧ Tendsto uSeq atTop (𝓝 u) ∧ Tendsto tSeq atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `IsAdmissibleClarkeSeq`. -/
@[simp, grind =]
theorem isAdmissibleClarkeSeq_iff {u : U} {uSeq : ℕ → U} {tSeq : ℕ → ℝ} :
    IsAdmissibleClarkeSeq u uSeq tSeq ↔
      (∀ n, 0 < tSeq n) ∧ Tendsto uSeq atTop (𝓝 u) ∧ Tendsto tSeq atTop (𝓝 0) := Iff.rfl

/-- Canonical admissible sequence witness `(fun _ ↦ u, fun n ↦ (n + 1)⁻¹)` at any point `u : U`. -/
theorem isAdmissibleClarkeSeq_const_invSucc (u : U) :
    IsAdmissibleClarkeSeq u (fun _ ↦ u) (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨fun n ↦ inv_pos.2 (by positivity), tendsto_const_nhds, by simpa [one_div] using h0⟩

private lemma IsAdmissibleClarkeSeq.tendsto_prod_nhdsGT {u : U} {uSeq : ℕ → U} {tSeq : ℕ → ℝ}
    (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    Tendsto (fun n ↦ (uSeq n, tSeq n)) atTop (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) :=
  hadm.2.1.prodMk (tendsto_nhdsWithin_iff.2 ⟨hadm.2.2, Eventually.of_forall hadm.1⟩)

end SequentialClarke

section SequentialDirDeriv

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- The real upper limit $\limsup_{n \to \infty} \frac{F(u_n + t_n \varphi) - F(u_n)}{t_n}$ of the
difference quotients of `F : U → ℝ` in direction `φ : U` along `(uSeq, tSeq)`. -/
noncomputable def seqDiffQuotientLimsup (F : U → ℝ) (φ : U) (uSeq : ℕ → U) (tSeq : ℕ → ℝ) : ℝ :=
  Filter.limsup (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) atTop

/-- Definitional unfolding of `seqDiffQuotientLimsup`. -/
theorem seqDiffQuotientLimsup_def (F : U → ℝ) (φ : U) (uSeq : ℕ → U) (tSeq : ℕ → ℝ) :
    seqDiffQuotientLimsup F φ uSeq tSeq =
      Filter.limsup (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) atTop := rfl

/-- Under `VariationalAnalysis.IsLocallyLipschitzWithAt K F u`, the sequential difference quotients
along any admissible pair `(uSeq, tSeq)` are eventually bounded in absolute value by `K * ‖φ‖`. -/
theorem eventually_abs_seqDiffQuotient_le {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) {uSeq : ℕ → U}
    {tSeq : ℕ → ℝ} (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    ∀ᶠ n in atTop, |(F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n| ≤ K * ‖φ‖ := by
  obtain ⟨_, r, hr, hlip⟩ := isLocallyLipschitzWithAt_iff_exists_ball.1 hF
  have hshift : Tendsto (fun n ↦ uSeq n + tSeq n • φ) atTop (𝓝 u) := by
    simpa using hadm.2.1.add (hadm.2.2.smul_const φ)
  filter_upwards [hadm.2.1.eventually (Metric.ball_mem_nhds u hr),
    hshift.eventually (Metric.ball_mem_nhds u hr)] with n hu hup
  have ht : 0 < tSeq n := hadm.1 n
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc |F (uSeq n + tSeq n • φ) - F (uSeq n)|
      ≤ K * ‖uSeq n + tSeq n • φ - uSeq n‖ := hlip _ hup _ hu
    _ = K * ‖φ‖ * tSeq n := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        ring

/-- Totalization guard: under `VariationalAnalysis.IsLocallyLipschitzWithAt K F u`, the difference
quotients along any admissible pair `(uSeq, tSeq)` are bounded above along `atTop`. -/
theorem isBoundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) {uSeq : ℕ → U}
    {tSeq : ℕ → ℝ} (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) :=
  isBoundedUnder_of_eventually_abs_le (eventually_abs_seqDiffQuotient_le hF φ hadm)

/-- Totalization guard: under `VariationalAnalysis.IsLocallyLipschitzWithAt K F u`, the difference
quotients along any admissible pair `(uSeq, tSeq)` are cobounded above along `atTop`. -/
theorem isCoboundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) {uSeq : ℕ → U}
    {tSeq : ℕ → ℝ} (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) :=
  isCoboundedUnder_of_eventually_abs_le (eventually_abs_seqDiffQuotient_le hF φ hadm)

/-- Totalization guard: under `VariationalAnalysis.IsLocallyLipschitzAt F u`, the difference
quotients along any admissible pair `(uSeq, tSeq)` are bounded above along `atTop`. -/
theorem isBoundedUnder_seqDiffQuotient {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) {uSeq : ℕ → U} {tSeq : ℕ → ℝ}
    (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) :=
  let ⟨_, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  isBoundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hK φ hadm

/-- Totalization guard: under `VariationalAnalysis.IsLocallyLipschitzAt F u`, the difference
quotients along any admissible pair `(uSeq, tSeq)` are cobounded above along `atTop`. -/
theorem isCoboundedUnder_seqDiffQuotient {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) {uSeq : ℕ → U} {tSeq : ℕ → ℝ}
    (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ (F (uSeq n + tSeq n • φ) - F (uSeq n)) / tSeq n) :=
  let ⟨_, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  isCoboundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hK φ hadm

/-- Under `VariationalAnalysis.IsLocallyLipschitzWithAt K F u`, every admissible sequence pair has
sequential upper limit bounded in absolute value by `K * ‖φ‖`. -/
theorem abs_seqDiffQuotientLimsup_le {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) {uSeq : ℕ → U}
    {tSeq : ℕ → ℝ} (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    |seqDiffQuotientLimsup F φ uSeq tSeq| ≤ K * ‖φ‖ :=
  abs_limsup_le_of_eventually_abs_le (eventually_abs_seqDiffQuotient_le hF φ hadm)

/-- The sequential generalized directional derivative $H_u(\varphi)$ of `F : U → ℝ` at `u : U` in
direction `φ : U`, defined as the supremum of `seqDiffQuotientLimsup F φ uSeq tSeq` over all
admissible approaching sequence pairs `(uSeq, tSeq)`. -/
noncomputable def seqClarkeDirDeriv (F : U → ℝ) (u φ : U) : ℝ :=
  sSup {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
    IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F φ uSeq tSeq = r}

/-- Definitional unfolding of `seqClarkeDirDeriv`. -/
theorem seqClarkeDirDeriv_def (F : U → ℝ) (u φ : U) :
    seqClarkeDirDeriv F u φ =
      sSup {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
        IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F φ uSeq tSeq = r} := rfl

/-- Totalization guard: the set of sequential upper limits over admissible approaching sequences at
`u` is nonempty. -/
theorem nonempty_setOf_seqDiffQuotientLimsup (F : U → ℝ) (u φ : U) :
    {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F φ uSeq tSeq = r}.Nonempty :=
  ⟨_, _, _, isAdmissibleClarkeSeq_const_invSucc u, rfl⟩

/-- Totalization guard: under `VariationalAnalysis.IsLocallyLipschitzAt F u`, the set of sequential
upper limits over admissible approaching sequences is bounded above. -/
theorem bddAbove_setOf_seqDiffQuotientLimsup {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) :
    BddAbove {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F φ uSeq tSeq = r} := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  exact ⟨K * ‖φ‖, fun _ ⟨_, _, hadm, h⟩ ↦
    h ▸ (le_abs_self _).trans (abs_seqDiffQuotientLimsup_le hK φ hadm)⟩

/-- Under `VariationalAnalysis.IsLocallyLipschitzAt F u`, the upper limit along any admissible
sequence pair is bounded above by `seqClarkeDirDeriv F u φ`. -/
theorem le_seqClarkeDirDeriv_of_isAdmissibleClarkeSeq {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) {uSeq : ℕ → U} {tSeq : ℕ → ℝ}
    (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    seqDiffQuotientLimsup F φ uSeq tSeq ≤ seqClarkeDirDeriv F u φ :=
  le_csSup (bddAbove_setOf_seqDiffQuotientLimsup hF φ) ⟨uSeq, tSeq, hadm, rfl⟩

private lemma seqDiffQuotientLimsup_le_toReal_clarkeDirDeriv {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) {uSeq : ℕ → U}
    {tSeq : ℕ → ℝ} (hadm : IsAdmissibleClarkeSeq u uSeq tSeq) :
    seqDiffQuotientLimsup F φ uSeq tSeq ≤ (VariationalAnalysis.clarkeDirDeriv F u φ).toReal := by
  rw [← EReal.coe_le_coe_iff, hF.coe_toReal_clarkeDirDeriv φ, seqDiffQuotientLimsup_def,
    coe_limsup_eq_limsup_coe
      (isCoboundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hF φ hadm)
      (isBoundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hF φ hadm),
    VariationalAnalysis.clarkeDirDeriv_def]
  exact ereal_limsup_comp_le_of_tendsto hadm.tendsto_prod_nhdsGT
    (fun p : U × ℝ ↦ (((F (p.1 + p.2 • φ) - F p.1) / p.2 : ℝ) : EReal))

private lemma exists_admissible_seqDiffQuotientLimsup_eq_toReal {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) :
    ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧
        seqDiffQuotientLimsup F φ uSeq tSeq =
          (VariationalAnalysis.clarkeDirDeriv F u φ).toReal := by
  classical
  set L : ℝ := (VariationalAnalysis.clarkeDirDeriv F u φ).toReal
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.2 (by positivity)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := (isAdmissibleClarkeSeq_const_invSucc u).2.2
  have hex : ∀ n : ℕ, ∃ p : U × ℝ,
      p ∈ Metric.ball u (ε n) ×ˢ Ioo 0 (ε n) ∧
        L - ε n < (F (p.1 + p.2 • φ) - F p.1) / p.2 := fun n ↦ by
    by_contra! hle
    have hmem : Metric.ball u (ε n) ×ˢ Ioo 0 (ε n) ∈ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ) :=
      prod_mem_prod (Metric.ball_mem_nhds u (hε_pos n)) (Ioo_mem_nhdsGT (hε_pos n))
    have hbd : VariationalAnalysis.clarkeDirDeriv F u φ ≤ ((L - ε n : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      exact ereal_limsup_le_of_eventually_le
        (Filter.eventually_of_mem hmem fun p hp ↦ EReal.coe_le_coe_iff.2 (hle p hp))
    have hL : L ≤ L - ε n :=
      EReal.coe_le_coe_iff.1 ((hF.coe_toReal_clarkeDirDeriv φ).trans_le hbd)
    linarith [hε_pos n]
  choose p hp_mem hp_gt using hex
  let uSeq : ℕ → U := fun n ↦ (p n).1
  let tSeq : ℕ → ℝ := fun n ↦ (p n).2
  have hadm : IsAdmissibleClarkeSeq u uSeq tSeq := by
    refine ⟨fun n ↦ (hp_mem n).2.1, ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hε_tendsto.eventually (gt_mem_nhds hδ)] with n hn
      exact (Metric.mem_ball.1 (hp_mem n).1).trans hn
    · exact squeeze_zero (fun n ↦ (hp_mem n).2.1.le) (fun n ↦ (hp_mem n).2.2.le) hε_tendsto
  refine ⟨uSeq, tSeq, hadm, le_antisymm
    (seqDiffQuotientLimsup_le_toReal_clarkeDirDeriv hF φ hadm) ?_⟩
  rw [seqDiffQuotientLimsup_def]
  refine (Filter.le_limsup_iff
    (isCoboundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hF φ hadm)
    (isBoundedUnder_seqDiffQuotient_of_isLocallyLipschitzWithAt hF φ hadm)).2 fun y hy ↦ ?_
  have hlim : Tendsto (fun n ↦ L - ε n) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub hε_tendsto
  exact ((hlim.eventually (lt_mem_nhds hy)).mono fun n hn ↦ hn.trans (hp_gt n)).frequently

/-- Exact agreement between the sequential generalized directional derivative `seqClarkeDirDeriv`
and the real value of the filter-based Clarke directional derivative
`VariationalAnalysis.clarkeDirDeriv` under local Lipschitz continuity. -/
theorem seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) :
    seqClarkeDirDeriv F u φ = (VariationalAnalysis.clarkeDirDeriv F u φ).toReal := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  refine IsGreatest.csSup_eq ⟨?_, fun _ ⟨_, _, hadm, hr⟩ ↦
    hr ▸ seqDiffQuotientLimsup_le_toReal_clarkeDirDeriv hK φ hadm⟩
  obtain ⟨uSeq, tSeq, hadm, heq⟩ := exists_admissible_seqDiffQuotientLimsup_eq_toReal hK φ
  exact ⟨uSeq, tSeq, hadm, heq⟩

/-- Attainment of the supremum in `seqClarkeDirDeriv`: under `IsLocallyLipschitzAt F u`,
`seqClarkeDirDeriv F u φ` is the greatest element of the set of admissible sequential upper
limits. -/
theorem isGreatest_setOf_seqDiffQuotientLimsup {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) :
    IsGreatest {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F φ uSeq tSeq = r}
      (seqClarkeDirDeriv F u φ) := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ]
  refine ⟨?_, fun _ ⟨_, _, hadm, hr⟩ ↦
    hr ▸ seqDiffQuotientLimsup_le_toReal_clarkeDirDeriv hK φ hadm⟩
  obtain ⟨uSeq, tSeq, hadm, heq⟩ := exists_admissible_seqDiffQuotientLimsup_eq_toReal hK φ
  exact ⟨uSeq, tSeq, hadm, heq⟩

/-- Under `VariationalAnalysis.IsLocallyLipschitzAt F u`, there exists an admissible approaching
sequence pair `(uSeq, tSeq)` attaining `seqClarkeDirDeriv F u φ`. -/
theorem exists_isAdmissibleClarkeSeq_seqDiffQuotientLimsup_eq {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) :
    ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧
        seqDiffQuotientLimsup F φ uSeq tSeq = seqClarkeDirDeriv F u φ :=
  (isGreatest_setOf_seqDiffQuotientLimsup hF φ).1

private lemma eventually_abs_nhdsGT_diffQuotient_le {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) {γ : ℝ → U}
    (hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 u)) (φ : U) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |(F (γ t + t • φ) - F (γ t)) / t| ≤ K * ‖φ‖ := by
  obtain ⟨_, r, hr, hlip⟩ := isLocallyLipschitzWithAt_iff_exists_ball.1 hF
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun t : ℝ ↦ γ t + t • φ) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa using hγ.add (hid.smul_const φ)
  filter_upwards [hγ.eventually (Metric.ball_mem_nhds u hr),
    hshift.eventually (Metric.ball_mem_nhds u hr),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t h₁ h₂ ht_pos
  have ht : 0 < t := ht_pos
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc |F (γ t + t • φ) - F (γ t)|
      ≤ K * ‖γ t + t • φ - γ t‖ := hlip _ h₂ _ h₁
    _ = K * ‖φ‖ * t := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        ring

/-- Extended-real upper-limit bound along a continuous-parameter curve `γ : ℝ → U` approaching `u`
as `t → 0⁺`: the `EReal` upper limit of `(F (γ t + t • φ) - F (γ t)) / t` is bounded above by
`seqClarkeDirDeriv F u φ`. -/
theorem ereal_limsup_nhdsGT_le_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {γ : ℝ → U}
    (hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 u)) (φ : U) :
    Filter.limsup (fun t : ℝ ↦ (((F (γ t + t • φ) - F (γ t)) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (seqClarkeDirDeriv F u φ : EReal) := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ, hK.coe_toReal_clarkeDirDeriv φ,
    VariationalAnalysis.clarkeDirDeriv_def]
  exact ereal_limsup_comp_le_of_tendsto (hγ.prodMk tendsto_id)
    (fun p : U × ℝ ↦ (((F (p.1 + p.2 • φ) - F p.1) / p.2 : ℝ) : EReal))

/-- Real upper-limit bound along a curve `γ : ℝ → U` approaching `u` as `t → 0⁺`: under local
Lipschitz continuity of `F` at `u`, the real `𝓝[>] 0` upper limit of
`(F (γ t + t • φ) - F (γ t)) / t` is bounded above by `seqClarkeDirDeriv F u φ`. -/
theorem limsup_nhdsGT_le_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {γ : ℝ → U}
    (hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 u)) (φ : U) :
    Filter.limsup (fun t : ℝ ↦ (F (γ t + t • φ) - F (γ t)) / t) (𝓝[>] (0 : ℝ)) ≤
      seqClarkeDirDeriv F u φ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  have hev := eventually_abs_nhdsGT_diffQuotient_le hK hγ φ
  rw [← EReal.coe_le_coe_iff,
    coe_limsup_eq_limsup_coe (isCoboundedUnder_of_eventually_abs_le hev)
      (isBoundedUnder_of_eventually_abs_le hev)]
  exact ereal_limsup_nhdsGT_le_seqClarkeDirDeriv hF hγ φ

/-- If `a ≤ (F (γ t + t • φ) - F (γ t)) / t` eventually as `t → 0⁺` along a curve `γ t → u` and
`F` is locally Lipschitz at `u`, then `a ≤ seqClarkeDirDeriv F u φ`. -/
theorem le_seqClarkeDirDeriv_of_eventually_nhdsGT {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {γ : ℝ → U}
    (hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 u)) {φ : U} {a : ℝ}
    (ha : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a ≤ (F (γ t + t • φ) - F (γ t)) / t) :
    a ≤ seqClarkeDirDeriv F u φ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  have hbd := isBoundedUnder_of_eventually_abs_le (eventually_abs_nhdsGT_diffQuotient_le hK hγ φ)
  refine (Filter.le_limsup_of_le hbd fun b hb ↦ ?_).trans
    (limsup_nhdsGT_le_seqClarkeDirDeriv hF hγ φ)
  obtain ⟨t, ht₁, ht₂⟩ := (ha.and hb).exists
  exact ht₁.trans ht₂

/-- First-order stationarity along a quadratically perturbed tangent curve: if `F` is locally
Lipschitz at `u`, `ψ : ℝ → U` is eventually bounded in norm as `t → 0⁺`, and
`F u ≤ F (u + t • φ + t ^ 2 • ψ t)` eventually for `t > 0`, then `0 ≤ seqClarkeDirDeriv F u φ`. -/
theorem nonneg_seqClarkeDirDeriv_of_quadratic_perturbation {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {φ : U} {ψ : ℝ → U}
    (hψ : ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖ψ t‖ ≤ M)
    (hmin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F u ≤ F (u + t • φ + t ^ 2 • ψ t)) :
    0 ≤ seqClarkeDirDeriv F u φ := by
  obtain ⟨M₀, hM₀⟩ := hψ
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖ψ t‖ ≤ M :=
    hM₀.mono fun _ ht ↦ ht.trans (le_max_left M₀ 0)
  let γ : ℝ → U := fun t ↦ u + t ^ 2 • ψ t
  have hquad_zero : Tendsto (fun t : ℝ ↦ t ^ 2 • ψ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 * M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * M) := (continuous_id.pow 2).mul continuous_const
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsq
    filter_upwards [hM] with t ht
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg t)
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa [γ] using tendsto_const_nhds.add hquad_zero
  obtain ⟨r, hr, K, hK, hlip⟩ := isLocallyLipschitzAt_iff_exists_ball.1 hF
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices hneg : -ε ≤ seqClarkeDirDeriv F u φ by linarith
  refine le_seqClarkeDirDeriv_of_eventually_nhdsGT hF hγ ?_
  have ht_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * (K * M) ≤ ε := by
    have hlin : Tendsto (fun t : ℝ ↦ t * (K * M)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t * (K * M)) := continuous_id.mul continuous_const
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact (hlin.eventually (gt_mem_nhds hε)).mono fun _ ht ↦ ht.le
  filter_upwards [hM, hmin, hγ.eventually (Metric.ball_mem_nhds u hr), ht_small,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_norm ht_min hγ_ball ht_ε ht_pos
  have ht : 0 < t := ht_pos
  have hshift_eq : u + t • φ + t ^ 2 • ψ t = γ t + t • φ := by
    dsimp [γ]
    abel
  rw [hshift_eq] at ht_min
  have hrem : |F (γ t) - F u| ≤ t ^ 2 * (K * M) := by
    calc |F (γ t) - F u|
        ≤ K * ‖γ t - u‖ := hlip (γ t) hγ_ball u (Metric.mem_ball_self hr)
      _ = K * (t ^ 2 * ‖ψ t‖) := by
          dsimp [γ]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      _ ≤ K * (t ^ 2 * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_norm (sq_nonneg t)) hK.le
      _ = t ^ 2 * (K * M) := by ring
  have hrem_div : (F (γ t) - F u) / t ≤ t * (K * M) := by
    rw [div_le_iff₀ ht]
    exact ((le_abs_self _).trans hrem).trans_eq (by ring)
  have hquot_nonneg : 0 ≤ (F (γ t + t • φ) - F u) / t :=
    div_nonneg (sub_nonneg.2 ht_min) ht.le
  have hsplit : (F (γ t + t • φ) - F u) / t =
      (F (γ t + t • φ) - F (γ t)) / t + (F (γ t) - F u) / t := by ring
  linarith

/-! ### Generalized Local Subgradient Set Characterization -/

/-- Membership in `VariationalAnalysis.clarkeSubdiff F u` is equivalent under local Lipschitz
continuity to pointwise domination by `seqClarkeDirDeriv F u` on all directions `φ : U`. -/
theorem mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {uStar : StrongDual ℝ U} :
    uStar ∈ VariationalAnalysis.clarkeSubdiff F u ↔
      ∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u φ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  rw [VariationalAnalysis.mem_clarkeSubdiff_iff]
  refine forall_congr' fun φ ↦ ?_
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ]
  exact ⟨fun h ↦ EReal.coe_le_coe_iff.1 (h.trans_eq (hK.coe_toReal_clarkeDirDeriv φ).symm),
    fun h ↦ (EReal.coe_le_coe_iff.2 h).trans_eq (hK.coe_toReal_clarkeDirDeriv φ)⟩

/-- Set equality identifying the paper's generalized local subgradient set
`{uStar : StrongDual ℝ U | ∀ φ, uStar φ ≤ seqClarkeDirDeriv F u φ}` with
`VariationalAnalysis.clarkeSubdiff F u` under local Lipschitz continuity. -/
theorem setOf_forall_le_seqClarkeDirDeriv_eq_clarkeSubdiff {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) :
    {uStar : StrongDual ℝ U | ∀ φ : U, uStar φ ≤ seqClarkeDirDeriv F u φ} =
      VariationalAnalysis.clarkeSubdiff F u := by
  ext uStar
  exact (mem_clarkeSubdiff_iff_forall_le_seqClarkeDirDeriv hF).symm

/-- Directional support attainment in terms of `seqClarkeDirDeriv`: if `F` is locally Lipschitz at
`u`, then for every direction `φ : U` there exists `uStar ∈ VariationalAnalysis.clarkeSubdiff F u`
such that `uStar φ = seqClarkeDirDeriv F u φ`. -/
theorem exists_mem_clarkeSubdiff_apply_eq_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ : U) :
    ∃ uStar ∈ VariationalAnalysis.clarkeSubdiff F u, uStar φ = seqClarkeDirDeriv F u φ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  obtain ⟨uStar, huStar, heq⟩ := hK.exists_mem_clarkeSubdiff_apply_eq φ
  refine ⟨uStar, huStar, ?_⟩
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ, ← heq, EReal.toReal_coe]

/-! ### Sublinearity, Convexity, Continuity, and Nonsmooth Benchmarks -/

/-- Directional subadditivity of the sequential Clarke directional derivative: if `F` is locally
Lipschitz at `u`, then
`seqClarkeDirDeriv F u (φ₁ + φ₂) ≤ seqClarkeDirDeriv F u φ₁ + seqClarkeDirDeriv F u φ₂`. -/
theorem seqClarkeDirDeriv_add_le {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) (φ₁ φ₂ : U) :
    seqClarkeDirDeriv F u (φ₁ + φ₂) ≤
      seqClarkeDirDeriv F u φ₁ + seqClarkeDirDeriv F u φ₂ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF (φ₁ + φ₂),
    seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ₁,
    seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ₂]
  exact hK.toReal_clarkeDirDeriv_add_le φ₁ φ₂

/-- Positive homogeneity of the sequential Clarke directional derivative: if `F` is locally
Lipschitz at `u` and `0 < lam`, then
`seqClarkeDirDeriv F u (lam • φ) = lam * seqClarkeDirDeriv F u φ`. -/
theorem seqClarkeDirDeriv_smul_of_pos {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {lam : ℝ} (hlam : 0 < lam) (φ : U) :
    seqClarkeDirDeriv F u (lam • φ) = lam * seqClarkeDirDeriv F u φ := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF (lam • φ),
    seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF φ]
  conv_lhs =>
    rw [VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos F u φ hlam,
      ← hK.coe_toReal_clarkeDirDeriv φ, ← EReal.coe_mul, EReal.toReal_coe]

/-- At direction `0`, the sequential Clarke directional derivative vanishes unconditionally. -/
@[simp]
theorem seqClarkeDirDeriv_zero (F : U → ℝ) (u : U) : seqClarkeDirDeriv F u 0 = 0 := by
  rw [seqClarkeDirDeriv_def]
  have hset : {r : ℝ | ∃ (uSeq : ℕ → U) (tSeq : ℕ → ℝ),
      IsAdmissibleClarkeSeq u uSeq tSeq ∧ seqDiffQuotientLimsup F 0 uSeq tSeq = r} = {0} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff, seqDiffQuotientLimsup_def, smul_zero, add_zero,
      sub_self, zero_div, Filter.limsup_const]
    exact ⟨fun ⟨_, _, _, hr⟩ ↦ hr.symm, fun hr ↦
      ⟨_, _, isAdmissibleClarkeSeq_const_invSucc u, hr.symm⟩⟩
  rw [hset, csSup_singleton]

/-- Nonnegative scalar homogeneity of `seqClarkeDirDeriv` under local Lipschitz continuity: for
`0 ≤ lam`, `seqClarkeDirDeriv F u (lam • φ) = lam * seqClarkeDirDeriv F u φ`. -/
theorem seqClarkeDirDeriv_smul_of_nonneg {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) {lam : ℝ} (hlam : 0 ≤ lam) (φ : U) :
    seqClarkeDirDeriv F u (lam • φ) = lam * seqClarkeDirDeriv F u φ := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · exact seqClarkeDirDeriv_smul_of_pos hF hpos φ

/-- Under `VariationalAnalysis.IsLocallyLipschitzWithAt K F u`, `|seqClarkeDirDeriv F u φ|` is
bounded by `K * ‖φ‖`. -/
theorem abs_seqClarkeDirDeriv_le {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ : U) :
    |seqClarkeDirDeriv F u φ| ≤ K * ‖φ‖ := by
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF.isLocallyLipschitzAt φ]
  exact hF.abs_toReal_clarkeDirDeriv_le φ

/-- Directional `K`-Lipschitz continuity of `seqClarkeDirDeriv F u` under
`VariationalAnalysis.IsLocallyLipschitzWithAt K F u`. -/
theorem abs_seqClarkeDirDeriv_sub_le {K : ℝ} {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzWithAt K F u) (φ₁ φ₂ : U) :
    |seqClarkeDirDeriv F u φ₁ - seqClarkeDirDeriv F u φ₂| ≤ K * ‖φ₁ - φ₂‖ := by
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF.isLocallyLipschitzAt φ₁,
    seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hF.isLocallyLipschitzAt φ₂]
  exact hF.abs_toReal_clarkeDirDeriv_sub_le φ₁ φ₂

/-- Convexity of `φ ↦ seqClarkeDirDeriv F u φ` on `U` when `F` is locally Lipschitz at `u`. -/
theorem convexOn_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) :
    ConvexOn ℝ Set.univ (seqClarkeDirDeriv F u) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb _ ↦ ?_⟩
  calc seqClarkeDirDeriv F u (a • φ₁ + b • φ₂)
      ≤ seqClarkeDirDeriv F u (a • φ₁) + seqClarkeDirDeriv F u (b • φ₂) :=
        seqClarkeDirDeriv_add_le hF (a • φ₁) (b • φ₂)
    _ = a * seqClarkeDirDeriv F u φ₁ + b * seqClarkeDirDeriv F u φ₂ := by
        rw [seqClarkeDirDeriv_smul_of_nonneg hF ha φ₁,
          seqClarkeDirDeriv_smul_of_nonneg hF hb φ₂]

/-- Continuity of `φ ↦ seqClarkeDirDeriv F u φ` when `F` is locally Lipschitz at `u`. -/
theorem continuous_seqClarkeDirDeriv {F : U → ℝ} {u : U}
    (hF : VariationalAnalysis.IsLocallyLipschitzAt F u) :
    Continuous (seqClarkeDirDeriv F u) := by
  obtain ⟨K, hK⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1 hF
  have hlip : LipschitzWith (Real.toNNReal K) (seqClarkeDirDeriv F u) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro φ₁ φ₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK.nonneg]
    exact abs_seqClarkeDirDeriv_sub_le hK φ₁ φ₂
  exact hlip.continuous

/-- Closed-form benchmark: at `0`, the sequential Clarke directional derivative of the norm
`x ↦ ‖x‖` in direction `φ` equals `‖φ‖`. -/
theorem seqClarkeDirDeriv_norm_zero (φ : U) :
    seqClarkeDirDeriv (fun x : U ↦ ‖x‖) 0 φ = ‖φ‖ := by
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv
    (VariationalAnalysis.isLocallyLipschitzWithAt_norm (0 : U)).isLocallyLipschitzAt φ,
    VariationalAnalysis.clarkeDirDeriv_norm_zero φ, EReal.toReal_coe]

/-- Closed-form benchmark on `ℝ`: at `0`, the sequential Clarke directional derivative of the
concave cusp `t ↦ -|t|` in direction `v` equals `|v|`. -/
theorem seqClarkeDirDeriv_neg_abs_zero (v : ℝ) :
    seqClarkeDirDeriv (fun t : ℝ ↦ -|t|) 0 v = |v| := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt (fun t : ℝ ↦ -|t|) 0 := by
    change VariationalAnalysis.IsLocallyLipschitzAt (-(fun t : ℝ ↦ ‖t‖)) 0
    exact (VariationalAnalysis.isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt.neg
  rw [seqClarkeDirDeriv_eq_toReal_clarkeDirDeriv hlip v,
    VariationalAnalysis.clarkeDirDeriv_neg_abs_zero v, EReal.toReal_coe]

/-- Strict subadditivity witness: for any nonzero direction `φ ≠ 0` in a real normed space, the
norm functional `x ↦ ‖x‖` at `0` satisfies strict directional subadditivity
`seqClarkeDirDeriv (fun x ↦ ‖x‖) 0 (φ + (-φ)) <
  seqClarkeDirDeriv (fun x ↦ ‖x‖) 0 φ + seqClarkeDirDeriv (fun x ↦ ‖x‖) 0 (-φ)`. -/
theorem seqClarkeDirDeriv_norm_zero_strict_subadd {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : V} (hφ : φ ≠ 0) :
    seqClarkeDirDeriv (fun x : V ↦ ‖x‖) 0 (φ + (-φ)) <
      seqClarkeDirDeriv (fun x : V ↦ ‖x‖) 0 φ +
        seqClarkeDirDeriv (fun x : V ↦ ‖x‖) 0 (-φ) := by
  rw [add_neg_cancel, seqClarkeDirDeriv_zero, seqClarkeDirDeriv_norm_zero,
    seqClarkeDirDeriv_norm_zero, norm_neg]
  have hpos : 0 < ‖φ‖ := norm_pos_iff.2 hφ
  linarith

end SequentialDirDeriv

end Papers.arxiv_2007_02772
