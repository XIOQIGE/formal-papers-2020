module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.BijectivityKappaInfty
public import Papers.arxiv_2011_06199.BijectivityKappaOne
public import Papers.arxiv_2011_06199.BijectivityPosMain
public import Papers.arxiv_2011_06199.BijectivityPosNonExist
public import Papers.arxiv_2011_06199.NegKappaReduction
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Main Existence Theorem and Canonical Lambert-Tsallis Function $W_{\kappa,\gamma}$

Complete synthesis of Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions*
(`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.MainBranchCond`: exact parameter region `(i)–(v)` of Theorem 1.2.
* `Papers.arxiv_2011_06199.bijOn_omegaDomain_of_cond`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_of_cond`: global bijectivity of $f_{\kappa,\gamma}$
  from $\Omega_{\kappa,\gamma}$ onto $\mathbb{C} \setminus \overline{\mathcal{S}}$ and from
  $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ onto $\mathbb{C}^+$ across all valid parameters.
* `Papers.arxiv_2011_06199.theorem_lambert_tsallis_iff`,
  `Papers.arxiv_2011_06199.hasMainBranch_iff`: full characterization (Theorem 1.2) of when the
  main branch $W_{\kappa,\gamma}$ exists.
* `Papers.arxiv_2011_06199.lambertTsallisW`: canonical single-valued Lambert-Tsallis function
  $W_{\kappa,\gamma}$ with holomorphy, uniqueness, two-sided inversion on $\Omega_{\kappa,\gamma}$
  and $\mathbb{C} \setminus \overline{\mathcal{S}}$, derivative $1$ at $0$, and specialization to
  the classical Lambert $W$ function at $(\kappa,\gamma) = (\infty, 0)$.
* `Papers.arxiv_2011_06199.not_exists_isMainBranchOn_of_not_cond`,
  `Papers.arxiv_2011_06199.not_bijOn_omegaUpper_of_not_cond`,
  `Papers.arxiv_2011_06199.lemma_cutSetS_one_gt_one_frontier_counterexample`,
  `Papers.arxiv_2011_06199.mainBranch_nonVacuity_witnesses`: unified failure theorems for
  Remark 1.3, Lemma 4.4(4) boundary-image witness at $\kappa = 1, \gamma > 1$, and joint
  non-vacuity witnesses across all parameter regimes.

## Source correspondence

* Section 1.2, Definition 1.1, Theorem 1.2, and Remark 1.3
  (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 287–323).
* Section 4.2, Lemma 4.4(4) (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2042–2046).
* Section 5 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2306–2382).

## Formalization notes

* Lemma 4.4(4) (`arXiv:2011.06199v1`, lines 2042–2046) includes $\kappa = 1$ in the claim that
  $f_{\kappa,\gamma}(\partial\Omega_{\kappa,\gamma} \cap \mathbb{C}^+) = (-\infty, 0)$ whenever
  $D(0) < 0$. For $\kappa = 1$ and $\gamma > 1$, $\Omega_{1,\gamma} = \mathbb{C} \setminus
  \{-1/\gamma\}$ has $\partial\Omega_{1,\gamma} \cap \mathbb{C}^+ = \emptyset$, so the upper
  frontier image is empty; see `lemma_cutSetS_one_gt_one_frontier_counterexample` at
  $\kappa = 1, \gamma = 2$.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Part 1: Parameter Region and Basic Main-Branch Equivalence -/

/-- Exact parameter region `(i)–(v)` characterizing existence of the main branch
$W_{\kappa,\gamma}$:
* `(i)` $0 < \kappa < 1$ and $\gamma \le 0$;
* `(ii)` $\kappa \ge 1$ and $\gamma \le \frac{1}{4}(1 + 1/\kappa)^2$;
* `(iii)` $-1 < \kappa < 0$ and $\gamma \le 1/\kappa$;
* `(iv)` $\kappa \le -1$ and $\gamma \le \frac{1}{4}(1 + 1/\kappa)^2$;
* `(v)` $\kappa = \infty$ and $\gamma \le 1/4$. -/
@[expose] def MainBranchCond (κ : WithTop ℝ) (γ : ℝ) : Prop :=
  match κ with
  | ⊤ => γ ≤ 1 / 4
  | (k : ℝ) =>
      (0 < k ∧ k < 1 ∧ γ ≤ 0) ∨
      (1 ≤ k ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2) ∨
      (-1 < k ∧ k < 0 ∧ γ ≤ 1 / k) ∨
      (k ≤ -1 ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2)

/-- Definitional characterization of `MainBranchCond`. -/
theorem mainBranchCond_def (κ : WithTop ℝ) (γ : ℝ) :
    MainBranchCond κ γ ↔
      match κ with
      | ⊤ => γ ≤ 1 / 4
      | (k : ℝ) =>
          (0 < k ∧ k < 1 ∧ γ ≤ 0) ∨
          (1 ≤ k ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2) ∨
          (-1 < k ∧ k < 0 ∧ γ ≤ 1 / k) ∨
          (k ≤ -1 ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2) :=
  Iff.rfl

@[simp] theorem mainBranchCond_top (γ : ℝ) : MainBranchCond ⊤ γ ↔ γ ≤ 1 / 4 := Iff.rfl

@[simp] theorem mainBranchCond_coe (k γ : ℝ) :
    MainBranchCond (k : WithTop ℝ) γ ↔
      (0 < k ∧ k < 1 ∧ γ ≤ 0) ∨
      (1 ≤ k ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2) ∨
      (-1 < k ∧ k < 0 ∧ γ ≤ 1 / k) ∨
      (k ≤ -1 ∧ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2) :=
  Iff.rfl

@[simp] theorem not_mainBranchCond_zero (γ : ℝ) : ¬ MainBranchCond 0 γ := by
  change ¬ MainBranchCond ((0 : ℝ) : WithTop ℝ) γ
  rw [mainBranchCond_coe]; norm_num

/-- Nonnegativity of the quadratic discriminant $\Delta_{\kappa,\gamma}$ at finite $\kappa$ is
equivalent to $\gamma \le \frac{1}{4}(1 + 1/\kappa)^2$. -/
theorem quadDisc_nonneg_iff_le_quarter_sq (k γ : ℝ) :
    0 ≤ quadDisc (k : WithTop ℝ) γ ↔ γ ≤ (1 / 4 : ℝ) * (1 + 1 / k) ^ 2 := by
  rw [quadDisc_coe]; constructor <;> intro h <;> linarith

/-- Whenever $\kappa \neq 0$, uniqueness of a main branch on
$\mathbb{C} \setminus \overline{\mathcal{S}}$ is automatic by analytic continuation from $0$, so
`HasMainBranch κ γ` is equivalent to the existence of some `IsMainBranchOn κ γ W`. -/
theorem hasMainBranch_iff_exists_isMainBranchOn {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    HasMainBranch κ γ ↔ ∃ W : ℂ → ℂ, IsMainBranchOn κ γ W := by
  rw [hasMainBranch_def]
  exact ⟨fun ⟨W, hW, _⟩ ↦ ⟨W, hW⟩,
    fun ⟨W, hW⟩ ↦ ⟨W, hW, fun W' hW' ↦ eqOn_of_isMainBranchOn hκ hW' hW⟩⟩

private lemma im_ne_zero_mem_slitComplement (κ : WithTop ℝ) (γ : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    w ∈ slitComplement κ γ := by
  rw [slitComplement_def]
  refine ⟨trivial, fun hcl ↦ hw ?_⟩
  exact closure_minimal (by rintro _ ⟨y, _, rfl⟩; exact Complex.ofReal_im y)
    (isClosed_eq Complex.continuous_im continuous_const) hcl

/-- At the degenerate parameter $\kappa = 0$, no main branch exists because
$\mathcal{D}(f_{0,\gamma}) = \emptyset$ while
$i \in \mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem not_exists_isMainBranchOn_zero (γ : ℝ) : ¬ ∃ W : ℂ → ℂ, IsMainBranchOn 0 γ W := by
  rintro ⟨W, hW⟩
  have hmaps := ((isMainBranchOn_def 0 γ W).mp hW).2.1
  have him : W Complex.I ∈ domainF 0 γ :=
    hmaps (im_ne_zero_mem_slitComplement 0 γ (by simp))
  simp [domainF_zero] at him

/-- At the degenerate parameter $\kappa = 0$, `HasMainBranch 0 γ` fails for all
$\gamma \in \mathbb{R}$. -/
theorem not_hasMainBranch_zero (γ : ℝ) : ¬ HasMainBranch 0 γ := by
  rw [hasMainBranch_def]; rintro ⟨W, hW, _⟩
  exact not_exists_isMainBranchOn_zero γ ⟨W, hW⟩

/-! ### Part 2: Global Bijectivity and Theorem 1.2 Across All Parameters -/

private lemma bijOn_omegaDomain_pos {k γ : ℝ} (hk : 0 < k)
    (hcond : MainBranchCond (k : WithTop ℝ) γ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaDomain (k : WithTop ℝ) γ)
      (slitComplement (k : WithTop ℝ) γ) := by
  rw [mainBranchCond_coe] at hcond
  rcases hcond with ⟨_, hk1, hγ0⟩ | ⟨hk1, hγ⟩ | ⟨_, hk0, _⟩ | ⟨hk1, _⟩
  · rcases lt_or_eq_of_le hγ0 with hneg | rfl
    · exact bijOn_omegaDomain_coe_of_neg hk hk1.ne hneg
    · exact bijOn_omegaDomain_coe_zero hk hk1.ne
  · rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · have hγ1 : γ ≤ 1 := by norm_num at hγ; exact hγ
      exact bijOn_omegaDomain_one_of_le_one hγ1
    · have hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ :=
        (quadDisc_nonneg_iff_le_quarter_sq k γ).mpr hγ
      rcases lt_trichotomy γ 0 with hneg | rfl | hpos
      · exact bijOn_omegaDomain_coe_of_neg hk hk_gt.ne' hneg
      · exact bijOn_omegaDomain_coe_zero hk hk_gt.ne'
      · exact bijOn_omegaDomain_coe_of_gt_one_pos_disc_nonneg hk_gt hpos hΔ
  · linarith
  · linarith

private lemma bijOn_omegaUpper_pos {k γ : ℝ} (hk : 0 < k)
    (hcond : MainBranchCond (k : WithTop ℝ) γ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  rw [mainBranchCond_coe] at hcond
  rcases hcond with ⟨_, hk1, hγ0⟩ | ⟨hk1, hγ⟩ | ⟨_, hk0, _⟩ | ⟨hk1, _⟩
  · rcases lt_or_eq_of_le hγ0 with hneg | rfl
    · exact bijOn_omegaUpper_coe_of_neg hk hk1.ne hneg
    · exact bijOn_omegaUpper_coe_zero hk hk1.ne
  · rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · have hγ1 : γ ≤ 1 := by norm_num at hγ; exact hγ
      exact bijOn_omegaUpper_one_of_le_one hγ1
    · have hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ :=
        (quadDisc_nonneg_iff_le_quarter_sq k γ).mpr hγ
      rcases lt_trichotomy γ 0 with hneg | rfl | hpos
      · exact bijOn_omegaUpper_coe_of_neg hk hk_gt.ne' hneg
      · exact bijOn_omegaUpper_coe_zero hk hk_gt.ne'
      · exact bijOn_omegaUpper_coe_of_gt_one_pos_disc_nonneg hk_gt hpos hΔ
  · linarith
  · linarith

private lemma hasMainBranch_pos_iff {k : ℝ} (hk : 0 < k) (γ : ℝ) :
    HasMainBranch (k : WithTop ℝ) γ ↔ MainBranchCond (k : WithTop ℝ) γ := by
  constructor
  · intro hhas
    rw [mainBranchCond_coe]
    rcases lt_trichotomy k 1 with hk1 | rfl | hk1
    · left; refine ⟨hk, hk1, le_of_not_gt fun hγ ↦ ?_⟩
      exact not_hasMainBranch_coe_of_lt_one_pos hk hk1 hγ hhas
    · right; left; refine ⟨le_rfl, ?_⟩
      have hγ1 : γ ≤ 1 := (hasMainBranch_one_iff γ).mp hhas
      norm_num; exact hγ1
    · right; left; refine ⟨hk1.le, ?_⟩
      rw [← quadDisc_nonneg_iff_le_quarter_sq k γ]
      exact le_of_not_gt fun hD ↦ not_hasMainBranch_coe_of_gt_one_disc_neg hk1 hD hhas
  · intro hcond
    rw [mainBranchCond_coe] at hcond
    rcases hcond with ⟨_, hk1, hγ0⟩ | ⟨hk1, hγ⟩ | ⟨_, hk0, _⟩ | ⟨hk1, _⟩
    · rcases lt_or_eq_of_le hγ0 with hneg | rfl
      · exact hasMainBranch_coe_of_neg hk hk1.ne hneg
      · exact hasMainBranch_coe_zero hk hk1.ne
    · rcases eq_or_lt_of_le hk1 with rfl | hk_gt
      · have hγ1 : γ ≤ 1 := by norm_num at hγ; exact hγ
        exact hasMainBranch_one_of_le_one hγ1
      · have hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ :=
          (quadDisc_nonneg_iff_le_quarter_sq k γ).mpr hγ
        rcases lt_trichotomy γ 0 with hneg | rfl | hpos
        · exact hasMainBranch_coe_of_neg hk hk_gt.ne' hneg
        · exact hasMainBranch_coe_zero hk hk_gt.ne'
        · exact hasMainBranch_coe_of_gt_one_pos_disc_nonneg hk_gt hpos hΔ
    · linarith
    · linarith

private lemma mainBranchCond_negKappa_iff {k : ℝ} (hk : k < 0) (γ : ℝ) :
    MainBranchCond (k : WithTop ℝ) γ ↔ MainBranchCond ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  rw [mainBranchCond_coe, mainBranchCond_coe]
  rcases lt_trichotomy k (-1) with hk_lt | rfl | hk_gt
  · have hk'_gt : 1 < -k := by linarith
    have heq := negKappa_cond_le_neg_one_iff (γ := γ) hk_lt.le
    constructor
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, h0, _⟩ | ⟨_, hγ⟩)
      · linarith
      · linarith
      · linarith
      · right; left; exact heq.mpr hγ
    · rintro (⟨_, hlt, _⟩ | ⟨_, hγ⟩ | ⟨_, h0, _⟩ | ⟨hle, _⟩)
      · linarith
      · right; right; right; exact ⟨hk_lt.le, (heq.mp ⟨hk'_gt.le, hγ⟩)⟩
      · linarith
      · linarith
  · constructor
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hγ⟩)
      · norm_num at h0
      · norm_num at h1
      · norm_num at h1
      · right; left; constructor <;> [norm_num; (norm_num at hγ ⊢; linarith)]
    · rintro (⟨_, hlt, _⟩ | ⟨_, hγ⟩ | ⟨_, h0, _⟩ | ⟨hle, _⟩)
      · norm_num at hlt
      · right; right; right; constructor <;> [norm_num; (norm_num at hγ ⊢; linarith)]
      · norm_num at h0
      · norm_num at hle
  · have hpos : 0 < -k := by linarith
    have hlt1 : -k < 1 := by linarith
    have heq := negKappa_cond_between_neg_one_zero_iff (γ := γ) hk_gt hk
    constructor
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hγ⟩ | ⟨hle, _⟩)
      · linarith
      · linarith
      · left; exact heq.mpr hγ
      · linarith
    · rintro (⟨_, _, hγ⟩ | ⟨h1, _⟩ | ⟨_, h0, _⟩ | ⟨hle, _⟩)
      · right; right; left; exact ⟨hk_gt, hk, (heq.mp ⟨hpos, hlt1, hγ⟩)⟩
      · linarith
      · linarith
      · linarith

/-- For valid parameters with $\kappa < 0$, the excluded pole point $\kappa$ lies outside the
conjugate principal domain $\Omega_{-\kappa, \gamma - 1/\kappa}$. -/
theorem neg_kappa_notMem_omegaDomain_of_cond {k γ : ℝ} (hk : k < 0)
    (hcond : MainBranchCond (k : WithTop ℝ) γ) :
    (k : ℂ) ∉ omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) := by
  have hk' : 0 < -k := neg_pos.mpr hk
  have hcond' : MainBranchCond ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) :=
    (mainBranchCond_negKappa_iff hk γ).mp hcond
  rcases eq_or_ne (-k) 1 with hk1 | hk1
  · have hk_neg1 : k = -1 := by linarith
    subst hk_neg1
    have hγ' : γ + 1 ≤ 1 := by
      rw [mainBranchCond_coe] at hcond'
      norm_num at hcond'
      linarith
    simpa using neg_one_notMem_omegaDomain_one_of_le_one hγ'
  · intro hmem
    have hbij' := bijOn_omegaDomain_pos hk' hcond'
    have hdom := omegaDomain_subset_domainF ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) hmem
    by_cases hint : ∃ n : ℤ, -k = n
    · have hbase : 1 + (k : ℂ) / ((-k : ℝ) : ℂ) = 0 := by
        have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne
        rw [Complex.ofReal_neg, div_neg, div_self hkC, add_neg_cancel]
      have hfk : tsallisFun ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) (k : ℂ) = 0 := by
        rw [tsallisFun_coe, hbase,
          Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hk'.ne'), mul_zero]
      have h0_mem : (0 : ℂ) ∈ omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) :=
        zero_mem_omegaDomain (WithTop.coe_ne_zero.mpr hk'.ne') (γ - 1 / k)
      have heq0 : (k : ℂ) = 0 :=
        hbij'.injOn hmem h0_mem (hfk.trans (tsallisFun_zero _ _).symm)
      exact hk.ne (Complex.ofReal_eq_zero.mp heq0)
    · rw [domainF_of_not_int hk'.ne' hint, Set.mem_ofPred_eq] at hdom
      have hbase : 1 + (k : ℂ) / ((-k : ℝ) : ℂ) = 0 := by
        have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne
        rw [Complex.ofReal_neg, div_neg, div_self hkC, add_neg_cancel]
      exact Complex.slitPlane_ne_zero (hbase ▸ hdom.2) rfl

/-- Global bijectivity for $\kappa < 0$ satisfying `MainBranchCond`: $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma}$ bijectively onto $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_negKappa {k γ : ℝ} (hk : k < 0)
    (hcond : MainBranchCond (k : WithTop ℝ) γ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaDomain (k : WithTop ℝ) γ)
      (slitComplement (k : WithTop ℝ) γ) := by
  have hk' : 0 < -k := neg_pos.mpr hk
  have hbij' := bijOn_omegaDomain_pos hk' ((mainBranchCond_negKappa_iff hk γ).mp hcond)
  have hnot_mem := neg_kappa_notMem_omegaDomain_of_cond hk hcond
  have hmaps : Set.MapsTo (negKappaMap k) (omegaDomain (k : WithTop ℝ) γ)
      (omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) :=
    fun z hz ↦ ((mem_omegaDomain_negKappa_iff hk γ z).mp hz).2
  have hinj : Set.InjOn (negKappaMap k) (omegaDomain (k : WithTop ℝ) γ) := by
    intro z₁ hz₁ z₂ hz₂ h12
    have hw₁ := ((mem_omegaDomain_negKappa_iff hk γ z₁).mp hz₁).1
    have hw₂ := ((mem_omegaDomain_negKappa_iff hk γ z₂).mp hz₂).1
    exact (negKappaMap_inv_left hk.ne hw₁).symm.trans
      ((congr_arg (negKappaMap (-k)) h12).trans (negKappaMap_inv_left hk.ne hw₂))
  have hsurj : Set.SurjOn (negKappaMap k) (omegaDomain (k : WithTop ℝ) γ)
      (omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k)) := by
    intro z' hz'
    have hz'_diff : z' ∈ omegaDomain ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) \ {(k : ℂ)} :=
      ⟨hz', fun h ↦ hnot_mem (h ▸ hz')⟩
    rwa [← omegaDomain_negKappa_eq hk γ] at hz'_diff
  have hcomp_bij : Set.BijOn (tsallisFun ((-k : ℝ) : WithTop ℝ) (γ - 1 / k) ∘ negKappaMap k)
      (omegaDomain (k : WithTop ℝ) γ) (slitComplement (k : WithTop ℝ) γ) := by
    rw [slitComplement_negKappa_eq hk γ]
    exact hbij'.comp ⟨hmaps, hinj, hsurj⟩
  exact hcomp_bij.congr fun z hz ↦
    (tsallisFun_negKappa hk (omegaDomain_subset_domainF _ _ hz)).symm

/-- Global bijectivity of $f_{\kappa,\gamma}$ from $\Omega_{\kappa,\gamma}$ onto
$\mathbb{C} \setminus \overline{\mathcal{S}}$ under `MainBranchCond κ γ` ($\kappa \neq 0$). -/
theorem bijOn_omegaDomain_of_cond {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    Set.BijOn (tsallisFun κ γ) (omegaDomain κ γ) (slitComplement κ γ) := by
  cases κ with
  | top => exact bijOn_omegaDomain_top_of_le_quarter (mainBranchCond_top γ |>.mp hcond)
  | coe k =>
      have hk_ne : k ≠ 0 := fun h ↦ hκ (by simp [h])
      rcases lt_or_gt_of_ne hk_ne with hk | hk
      · exact bijOn_omegaDomain_negKappa hk hcond
      · exact bijOn_omegaDomain_pos hk hcond

/-- Global bijectivity of $f_{\kappa,\gamma}$ from $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ onto
$\mathbb{C}^+$ under `MainBranchCond κ γ` ($\kappa \neq 0$). -/
theorem bijOn_omegaUpper_of_cond {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    Set.BijOn (tsallisFun κ γ) (omegaUpper κ γ) {w : ℂ | 0 < w.im} := by
  cases κ with
  | top => exact bijOn_omegaUpper_top_of_le_quarter (mainBranchCond_top γ |>.mp hcond)
  | coe k =>
      have hk_ne : k ≠ 0 := fun h ↦ hκ (by simp [h])
      rcases lt_or_gt_of_ne hk_ne with hk | hk
      · rw [bijOn_omegaUpper_negKappa_iff hk γ]
        exact bijOn_omegaUpper_pos (neg_pos.mpr hk) ((mainBranchCond_negKappa_iff hk γ).mp hcond)
      · exact bijOn_omegaUpper_pos hk hcond

/-- Main-branch existence criterion: for $\kappa \neq 0$, the main branch $W_{\kappa,\gamma}$ of
the Lambert-Tsallis function exists if and only if `MainBranchCond κ γ` holds (cases `(i)–(v)`). -/
theorem theorem_lambert_tsallis_iff {κ : WithTop ℝ} (hκ : κ ≠ 0) (γ : ℝ) :
    HasMainBranch κ γ ↔ MainBranchCond κ γ := by
  cases κ with
  | top => simpa using hasMainBranch_top_iff γ
  | coe k =>
      have hk_ne : k ≠ 0 := fun h ↦ hκ (by simp [h])
      rcases lt_or_gt_of_ne hk_ne with hk | hk
      · rw [hasMainBranch_negKappa_iff hk γ, mainBranchCond_negKappa_iff hk γ]
        exact hasMainBranch_pos_iff (neg_pos.mpr hk) (γ - 1 / k)
      · exact hasMainBranch_pos_iff hk γ

/-- Complete `HasMainBranch` equivalence across all `(κ, γ) : WithTop ℝ × ℝ`, including the
degenerate parameter $\kappa = 0$ where both sides fail. -/
theorem hasMainBranch_iff (κ : WithTop ℝ) (γ : ℝ) : HasMainBranch κ γ ↔ MainBranchCond κ γ := by
  by_cases hκ : κ = 0
  · subst hκ; exact ⟨fun h ↦ absurd h (not_hasMainBranch_zero γ),
      fun h ↦ absurd h (not_mainBranchCond_zero γ)⟩
  · exact theorem_lambert_tsallis_iff hκ γ

/-! ### Part 3: Canonical Main Branch $W_{\kappa,\gamma}$ and Lambert $W$ Specialization -/

/-- Canonical single-valued main branch $W_{\kappa,\gamma} : \mathbb{C} \to \mathbb{C}$ of the
Lambert-Tsallis function, given on $\mathbb{C} \setminus \overline{\mathcal{S}}$ as the inverse of
$f_{\kappa,\gamma}$ on $\Omega_{\kappa,\gamma}$. -/
@[expose] noncomputable def lambertTsallisW (κ : WithTop ℝ) (γ : ℝ) : ℂ → ℂ :=
  Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ)

/-- Definitional characterization of `lambertTsallisW`. -/
theorem lambertTsallisW_def (κ : WithTop ℝ) (γ : ℝ) :
    lambertTsallisW κ γ = Function.invFunOn (tsallisFun κ γ) (omegaDomain κ γ) :=
  rfl

/-- Whenever $\kappa \neq 0$ and `MainBranchCond κ γ` holds, `lambertTsallisW κ γ` is a main branch
on $\mathbb{C} \setminus \overline{\mathcal{S}}$ mapping into $\Omega_{\kappa,\gamma}$. -/
theorem lambertTsallisW_isMainBranchOn {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    IsMainBranchOn κ γ (lambertTsallisW κ γ) := by
  have hbij := bijOn_omegaDomain_of_cond hκ hcond
  have hW_maps : Set.MapsTo (lambertTsallisW κ γ) (slitComplement κ γ) (omegaDomain κ γ) :=
    fun w hw ↦ Function.invFunOn_mem (hbij.surjOn hw)
  have hW_diff : DifferentiableOn ℂ (lambertTsallisW κ γ) (slitComplement κ γ) := by
    rw [lambertTsallisW_def, ← hbij.image_eq]
    exact ((differentiableOn_tsallisFun κ γ).mono (omegaDomain_subset_domainF κ γ)).invFunOn
      (isOpen_omegaDomain κ γ) hbij.injOn
  have hW_ev : lambertTsallisW κ γ =ᶠ[𝓝 (0 : ℂ)] localBranchW κ γ := by
    have htend : Tendsto (localBranchW κ γ) (𝓝 0) (𝓝 0) := by
      simpa [localBranchW_zero κ γ] using
        (hasStrictDerivAt_localBranchW_zero hκ γ).hasDerivAt.continuousAt.tendsto
    have hmem_ev : ∀ᶠ w in 𝓝 (0 : ℂ), localBranchW κ γ w ∈ omegaDomain κ γ :=
      htend.eventually ((isOpen_omegaDomain κ γ).mem_nhds (zero_mem_omegaDomain hκ γ))
    filter_upwards [hmem_ev, eventually_right_inv_localBranchW hκ γ] with w hw_mem hw_inv
    calc lambertTsallisW κ γ w
        = lambertTsallisW κ γ (tsallisFun κ γ (localBranchW κ γ w)) := by rw [hw_inv]
      _ = localBranchW κ γ w := hbij.injOn.leftInvOn_invFunOn hw_mem
  exact (isMainBranchOn_def κ γ (lambertTsallisW κ γ)).mpr
    ⟨hW_diff, hW_maps.mono_right (omegaDomain_subset_domainF κ γ), hW_ev⟩

/-- Uniqueness of the main branch: any `W'` satisfying `IsMainBranchOn κ γ W'`
($\kappa \neq 0$) agrees with `lambertTsallisW κ γ` on
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem lambertTsallisW_unique {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ} {W' : ℂ → ℂ}
    (hW' : IsMainBranchOn κ γ W') :
    Set.EqOn W' (lambertTsallisW κ γ) (slitComplement κ γ) :=
  eqOn_of_isMainBranchOn hκ hW'
    (lambertTsallisW_isMainBranchOn hκ ((theorem_lambert_tsallis_iff hκ γ).mp
      ((hasMainBranch_iff_exists_isMainBranchOn hκ γ).mpr ⟨W', hW'⟩)))

/-- Holomorphy of `lambertTsallisW κ γ` on $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem lambertTsallisW_differentiableOn {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    DifferentiableOn ℂ (lambertTsallisW κ γ) (slitComplement κ γ) :=
  ((isMainBranchOn_def κ γ _).mp (lambertTsallisW_isMainBranchOn hκ hcond)).1

/-- Mapping property `lambertTsallisW κ γ : slitComplement κ γ → omegaDomain κ γ`. -/
theorem lambertTsallisW_mapsTo_omegaDomain {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    Set.MapsTo (lambertTsallisW κ γ) (slitComplement κ γ) (omegaDomain κ γ) :=
  fun _ hw ↦ Function.invFunOn_mem ((bijOn_omegaDomain_of_cond hκ hcond).surjOn hw)

/-- Right-inverse identity $f_{\kappa,\gamma}(W_{\kappa,\gamma}(w)) = w$ on
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem tsallisFun_lambertTsallisW {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) {w : ℂ} (hw : w ∈ slitComplement κ γ) :
    tsallisFun κ γ (lambertTsallisW κ γ w) = w :=
  Function.invFunOn_eq ((bijOn_omegaDomain_of_cond hκ hcond).surjOn hw)

/-- Left-inverse identity $W_{\kappa,\gamma}(f_{\kappa,\gamma}(z)) = z$ on
$\Omega_{\kappa,\gamma}$. -/
theorem lambertTsallisW_tsallisFun {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) {z : ℂ} (hz : z ∈ omegaDomain κ γ) :
    lambertTsallisW κ γ (tsallisFun κ γ z) = z :=
  (bijOn_omegaDomain_of_cond hκ hcond).injOn.leftInvOn_invFunOn hz

/-- Bijectivity of `lambertTsallisW κ γ` from $\mathbb{C} \setminus \overline{\mathcal{S}}$ onto
$\Omega_{\kappa,\gamma}$. -/
theorem lambertTsallisW_bijOn {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    Set.BijOn (lambertTsallisW κ γ) (slitComplement κ γ) (omegaDomain κ γ) :=
  ⟨lambertTsallisW_mapsTo_omegaDomain hκ hcond,
    fun w₁ hw₁ w₂ hw₂ heq ↦
      calc w₁ = tsallisFun κ γ (lambertTsallisW κ γ w₁) :=
            (tsallisFun_lambertTsallisW hκ hcond hw₁).symm
        _ = tsallisFun κ γ (lambertTsallisW κ γ w₂) := congrArg (tsallisFun κ γ) heq
        _ = w₂ := tsallisFun_lambertTsallisW hκ hcond hw₂,
    fun z hz ↦ ⟨tsallisFun κ γ z, (bijOn_omegaDomain_of_cond hκ hcond).mapsTo hz,
      lambertTsallisW_tsallisFun hκ hcond hz⟩⟩

/-- Normalization $W_{\kappa,\gamma}(0) = 0$ under `MainBranchCond κ γ` ($\kappa \neq 0$). -/
@[simp] theorem lambertTsallisW_zero {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) : lambertTsallisW κ γ 0 = 0 := by
  simpa [tsallisFun_zero] using
    lambertTsallisW_tsallisFun hκ hcond (zero_mem_omegaDomain hκ γ)

/-- Strict complex derivative $W'_{\kappa,\gamma}(0) = 1$ under `MainBranchCond κ γ`
($\kappa \neq 0$). -/
theorem hasStrictDerivAt_lambertTsallisW_zero {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hcond : MainBranchCond κ γ) :
    HasStrictDerivAt (lambertTsallisW κ γ) 1 0 :=
  (hasStrictDerivAt_localBranchW_zero hκ γ).congr_of_eventuallyEq
    ((isMainBranchOn_def κ γ _).mp (lambertTsallisW_isMainBranchOn hκ hcond)).2.2.symm

/-- At $(\kappa,\gamma) = (\infty, 0)$, the slit complement agrees with the classical Lambert
cut plane $\mathbb{C} \setminus (-\infty, -e^{-1}]$. -/
theorem slitComplement_top_zero_eq :
    slitComplement ⊤ 0 = Set.univ \ closure (((↑) : ℝ → ℂ) '' Iic (-Real.exp (-1))) := by
  rw [slitComplement_def, cutSetS_top_zero]

/-- Classical Lambert $W$ specialization: $W_{\infty,0}$ is the unique main branch inverse to
$z e^z$ on $\mathbb{C} \setminus (-\infty, -e^{-1}]$. -/
theorem lambertTsallisW_top_zero_spec :
    IsMainBranchOn ⊤ 0 (lambertTsallisW ⊤ 0) ∧
      (∀ w ∈ slitComplement ⊤ 0,
        lambertTsallisW ⊤ 0 w * Complex.exp (lambertTsallisW ⊤ 0 w) = w) ∧
      (∀ z ∈ omegaDomain ⊤ 0, lambertTsallisW ⊤ 0 (z * Complex.exp z) = z) ∧
      lambertTsallisW ⊤ 0 0 = 0 ∧ HasStrictDerivAt (lambertTsallisW ⊤ 0) 1 0 := by
  have hcond : MainBranchCond ⊤ 0 := by norm_num
  refine ⟨lambertTsallisW_isMainBranchOn (by simp) hcond, fun w hw ↦ ?_, fun z hz ↦ ?_,
    lambertTsallisW_zero (by simp) hcond, hasStrictDerivAt_lambertTsallisW_zero (by simp) hcond⟩
  · simpa [tsallisFun_infty_zero] using tsallisFun_lambertTsallisW (by simp) hcond hw
  · simpa [tsallisFun_infty_zero] using lambertTsallisW_tsallisFun (by simp) hcond hz

/-! ### Part 4: Failing Regimes, Non-Uniqueness, and Frontier-Image Counterexample -/

/-- Outside `MainBranchCond κ γ` (when $\kappa \neq 0$), no holomorphic function
$W : \mathbb{C} \setminus \overline{\mathcal{S}} \to \mathcal{D}(f_{\kappa,\gamma})$ can satisfy
`IsMainBranchOn κ γ W`. -/
theorem not_exists_isMainBranchOn_of_not_cond {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hnot : ¬ MainBranchCond κ γ) : ¬ ∃ W : ℂ → ℂ, IsMainBranchOn κ γ W := by
  rw [← hasMainBranch_iff_exists_isMainBranchOn hκ γ, theorem_lambert_tsallis_iff hκ γ]
  exact hnot

private lemma not_bijOn_omegaUpper_pos {k γ : ℝ} (hk : 0 < k)
    (hnot : ¬ MainBranchCond (k : WithTop ℝ) γ) :
    ¬ Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  rcases lt_trichotomy k 1 with hk1 | rfl | hk1
  · have hγ : 0 < γ := lt_of_not_ge fun hle ↦ hnot (by simp [hk, hk1, hle])
    exact not_bijOn_omegaUpper_coe_of_lt_one_pos hk hk1 hγ
  · have hγ : 1 < γ := lt_of_not_ge fun hle ↦
      hnot (by simp only [mainBranchCond_coe]; right; left; norm_num; exact hle)
    exact not_bijOn_omegaUpper_one_of_gt_one hγ
  · have hγ_gt : (1 / 4 : ℝ) * (1 + 1 / k) ^ 2 < γ := lt_of_not_ge fun hle ↦
      hnot (by rw [mainBranchCond_coe]; right; left; exact ⟨hk1.le, hle⟩)
    have hD : quadDisc (k : WithTop ℝ) γ < 0 :=
      lt_of_not_ge (mt (quadDisc_nonneg_iff_le_quarter_sq k γ).mp (not_le.mpr hγ_gt))
    exact not_bijOn_omegaUpper_coe_of_gt_one_disc_neg hk1 hD

/-- Outside `MainBranchCond κ γ` (when $\kappa \neq 0$), $f_{\kappa,\gamma}$ fails to map
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem not_bijOn_omegaUpper_of_not_cond {κ : WithTop ℝ} (hκ : κ ≠ 0) {γ : ℝ}
    (hnot : ¬ MainBranchCond κ γ) :
    ¬ Set.BijOn (tsallisFun κ γ) (omegaUpper κ γ) {w : ℂ | 0 < w.im} := by
  cases κ with
  | top =>
      have hγ : 1 / 4 < γ := lt_of_not_ge fun hle ↦ hnot hle
      exact not_bijOn_omegaUpper_top_of_gt_quarter hγ
  | coe k =>
      have hk_ne : k ≠ 0 := fun h ↦ hκ (by simp [h])
      rcases lt_or_gt_of_ne hk_ne with hk | hk
      · rw [bijOn_omegaUpper_negKappa_iff hk γ]
        exact not_bijOn_omegaUpper_pos (neg_pos.mpr hk)
          (fun h ↦ hnot ((mainBranchCond_negKappa_iff hk γ).mpr h))
      · exact not_bijOn_omegaUpper_pos hk hnot

/-- Failing-regime dichotomy: when $\kappa = 1$ with $\gamma > 1$, $\kappa > 1$ with
$\Delta_{\kappa,\gamma} < 0$, or $\kappa = \infty$ with $\gamma > 1/4$, one has
$\mathcal{S} = \emptyset$, $f_{\kappa,\gamma}$ fails to be injective on
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, and no main branch exists; when $0 < \kappa < 1$
and $\gamma > 0$, no main branch exists and $f_{\kappa,\gamma}$ is not bijective from
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ onto $\mathbb{C}^+$. -/
theorem remark_branching_and_nonuniqueness_summary :
    (∀ γ : ℝ, 1 < γ →
      ¬ (∃ W : ℂ → ℂ, IsMainBranchOn (1 : WithTop ℝ) γ W) ∧
      cutSetS (1 : WithTop ℝ) γ = ∅ ∧
      ¬ Set.InjOn (tsallisFun (1 : WithTop ℝ) γ) (omegaUpper (1 : WithTop ℝ) γ)) ∧
    (∀ k γ : ℝ, 1 < k → quadDisc (k : WithTop ℝ) γ < 0 →
      ¬ (∃ W : ℂ → ℂ, IsMainBranchOn (k : WithTop ℝ) γ W) ∧
      cutSetS (k : WithTop ℝ) γ = ∅ ∧
      ¬ Set.InjOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)) ∧
    (∀ γ : ℝ, 1 / 4 < γ →
      ¬ (∃ W : ℂ → ℂ, IsMainBranchOn ⊤ γ W) ∧
      cutSetS ⊤ γ = ∅ ∧
      ¬ Set.InjOn (tsallisFun ⊤ γ) (omegaUpper ⊤ γ)) ∧
    (∀ k γ : ℝ, 0 < k → k < 1 → 0 < γ →
      ¬ (∃ W : ℂ → ℂ, IsMainBranchOn (k : WithTop ℝ) γ W) ∧
      ¬ Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
        {w : ℂ | 0 < w.im}) := by
  refine ⟨fun γ hγ ↦ ?_, fun k γ hk hD ↦ ?_, fun γ hγ ↦ ?_, fun k γ hk0 hk1 hγ ↦ ?_⟩
  · exact ⟨not_exists_isMainBranchOn_of_not_cond (by simp) (by
        change ¬ MainBranchCond ((1 : ℝ) : WithTop ℝ) γ
        rw [mainBranchCond_coe]; push Not; norm_num; exact hγ),
      cutSetS_one_of_gt_one hγ, (two_to_one_omegaUpper_one_of_gt_one hγ).2.1⟩
  · have hk_ne : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr (by linarith)
    exact ⟨(hasMainBranch_iff_exists_isMainBranchOn hk_ne γ).not.mp
        (not_hasMainBranch_coe_of_gt_one_disc_neg hk hD),
      cutSetS_coe_of_gt_one_disc_neg hk hD,
      not_injOn_omegaUpper_coe_of_gt_one_disc_neg hk hD⟩
  · exact ⟨not_exists_isMainBranchOn_of_not_cond (by simp) (by exact not_le.mpr hγ),
      cutSetS_top_of_gt_quarter hγ, not_injOn_omegaUpper_top_of_gt_quarter hγ⟩
  · have hk_ne : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr hk0.ne'
    exact ⟨(hasMainBranch_iff_exists_isMainBranchOn hk_ne γ).not.mp
        (not_hasMainBranch_coe_of_lt_one_pos hk0 hk1 hγ),
      not_bijOn_omegaUpper_coe_of_lt_one_pos hk0 hk1 hγ⟩

/-- Frontier-image counterexample at $\kappa = 1, \gamma = 2$: $\Delta_{1,2} = -4 < 0$ and
$\mathcal{S} = \emptyset$, yet $\Omega_{1,2} = \mathbb{C} \setminus \{-1/2\}$ has empty upper
frontier $\partial\Omega_{1,2} \cap \mathbb{C}^+ = \emptyset$, so the image of
$\partial\Omega_{1,2} \cap \mathbb{C}^+$ under $f_{1,2}$ is $\emptyset \neq (-\infty, 0)$. -/
theorem lemma_cutSetS_one_gt_one_frontier_counterexample :
    (1 : ℝ) ≤ 1 ∧ quadDisc (1 : WithTop ℝ) 2 < 0 ∧ cutSetS (1 : WithTop ℝ) 2 = ∅ ∧
      frontier (omegaDomain (1 : WithTop ℝ) 2) ∩ {z : ℂ | 0 < z.im} = ∅ ∧
      tsallisFun (1 : WithTop ℝ) 2 ''
          (frontier (omegaDomain (1 : WithTop ℝ) 2) ∩ {z : ℂ | 0 < z.im}) ≠
        ((↑) : ℝ → ℂ) '' Iio (0 : ℝ) := by
  have hD : quadDisc (1 : WithTop ℝ) 2 < 0 := by
    change quadDisc ((1 : ℝ) : WithTop ℝ) 2 < 0; rw [quadDisc_coe]; norm_num
  have hS : cutSetS (1 : WithTop ℝ) 2 = ∅ := cutSetS_one_of_gt_one (by norm_num)
  have hΩ : omegaDomain (1 : WithTop ℝ) 2 = {z : ℂ | z ≠ -1 / ((2 : ℝ) : ℂ)} :=
    omegaDomain_one_of_gt_one (by norm_num)
  have hcl : closure (omegaDomain (1 : WithTop ℝ) 2) = Set.univ := by
    refine Subset.antisymm (subset_univ _) fun z _ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    by_cases hz : z = -1 / ((2 : ℝ) : ℂ)
    · refine ⟨z + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [hΩ, Set.mem_ofPred_eq, hz]; intro heq
        have := congr_arg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re] at this; linarith
      · rw [dist_eq_norm, show z - (z + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) by ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · exact ⟨z, hΩ ▸ hz, by simp [hε]⟩
  have hfr : frontier (omegaDomain (1 : WithTop ℝ) 2) = {-1 / ((2 : ℝ) : ℂ)} := by
    rw [frontier, hcl, (isOpen_omegaDomain (1 : WithTop ℝ) 2).interior_eq, hΩ]
    ext z; simp
  have hfr_up : frontier (omegaDomain (1 : WithTop ℝ) 2) ∩ {z : ℂ | 0 < z.im} = ∅ := by
    rw [hfr]; ext z; simp only [mem_inter_iff, mem_singleton_iff, Set.mem_ofPred_eq,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    rw [show -1 / ((2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    exact lt_irrefl _
  refine ⟨le_rfl, hD, hS, hfr_up, fun heq ↦ ?_⟩
  rw [hfr_up, image_empty] at heq
  have hmem : (-1 : ℂ) ∈ ((↑) : ℝ → ℂ) '' Iio (0 : ℝ) :=
    ⟨-1, by norm_num, by simp⟩
  rw [← heq] at hmem
  exact hmem

/-! ### Part 5: Joint Non-Vacuity Witnesses Across All Parameter Regimes -/

/-- Joint non-vacuity across all five valid regimes `(i)–(v)` (evaluating `lambertTsallisW` on
both $0$ and the non-zero slit-complement point $i$), together with concrete failing-regime
witnesses and $\kappa = 0$. -/
theorem mainBranch_nonVacuity_witnesses :
    (∀ κγ ∈ ({((1 / 2 : ℝ), (-1 : ℝ)), ((1 : ℝ), (1 : ℝ)), ((2 : ℝ), (1 / 2 : ℝ)),
        ((-1 / 2 : ℝ), (-2 : ℝ)), ((-1 : ℝ), (0 : ℝ)), ((-2 : ℝ), (1 / 16 : ℝ))} :
        Set (ℝ × ℝ)),
      MainBranchCond (κγ.1 : WithTop ℝ) κγ.2 ∧
      HasMainBranch (κγ.1 : WithTop ℝ) κγ.2 ∧
      Complex.I ∈ slitComplement (κγ.1 : WithTop ℝ) κγ.2 ∧
      lambertTsallisW (κγ.1 : WithTop ℝ) κγ.2 Complex.I ∈
        omegaDomain (κγ.1 : WithTop ℝ) κγ.2 ∧
      lambertTsallisW (κγ.1 : WithTop ℝ) κγ.2 Complex.I ≠ 0 ∧
      tsallisFun (κγ.1 : WithTop ℝ) κγ.2
        (lambertTsallisW (κγ.1 : WithTop ℝ) κγ.2 Complex.I) = Complex.I) ∧
    (MainBranchCond ⊤ (1 / 4) ∧ HasMainBranch ⊤ (1 / 4) ∧
      Complex.I ∈ slitComplement ⊤ (1 / 4) ∧
      lambertTsallisW ⊤ (1 / 4) Complex.I ∈ omegaDomain ⊤ (1 / 4) ∧
      lambertTsallisW ⊤ (1 / 4) Complex.I ≠ 0 ∧
      tsallisFun ⊤ (1 / 4) (lambertTsallisW ⊤ (1 / 4) Complex.I) = Complex.I) ∧
    (¬ HasMainBranch ((1 / 2 : ℝ) : WithTop ℝ) 1 ∧
      ¬ HasMainBranch (1 : WithTop ℝ) 2 ∧
      ¬ HasMainBranch ((2 : ℝ) : WithTop ℝ) 1 ∧
      ¬ HasMainBranch ((-1 / 2 : ℝ) : WithTop ℝ) (-1) ∧
      ¬ HasMainBranch ((-2 : ℝ) : WithTop ℝ) 1 ∧
      ¬ HasMainBranch ⊤ 1 ∧
      ¬ HasMainBranch 0 0) := by
  have hvalid : ∀ k γ : ℝ, k ≠ 0 → MainBranchCond (k : WithTop ℝ) γ →
      MainBranchCond (k : WithTop ℝ) γ ∧ HasMainBranch (k : WithTop ℝ) γ ∧
        Complex.I ∈ slitComplement (k : WithTop ℝ) γ ∧
        lambertTsallisW (k : WithTop ℝ) γ Complex.I ∈ omegaDomain (k : WithTop ℝ) γ ∧
        lambertTsallisW (k : WithTop ℝ) γ Complex.I ≠ 0 ∧
        tsallisFun (k : WithTop ℝ) γ (lambertTsallisW (k : WithTop ℝ) γ Complex.I) =
          Complex.I := by
    intro k γ hk hcond
    have hk' : (k : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr hk
    have hI : Complex.I ∈ slitComplement (k : WithTop ℝ) γ :=
      im_ne_zero_mem_slitComplement (k : WithTop ℝ) γ (by simp)
    have hinv := tsallisFun_lambertTsallisW hk' hcond hI
    exact ⟨hcond, (theorem_lambert_tsallis_iff hk' γ).mpr hcond, hI,
      lambertTsallisW_mapsTo_omegaDomain hk' hcond hI,
      fun h0 ↦ Complex.I_ne_zero (by rw [h0, tsallisFun_zero] at hinv; exact hinv.symm), hinv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨k, γ⟩ hmem
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; left; norm_num)
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; right; left; norm_num)
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; right; left; norm_num)
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; right; right; left; norm_num)
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; right; right; right; norm_num)
    · exact hvalid _ _ (by norm_num) (by rw [mainBranchCond_coe]; right; right; right; norm_num)
  · have hcond : MainBranchCond ⊤ (1 / 4) := by norm_num
    have hI : Complex.I ∈ slitComplement ⊤ (1 / 4) :=
      im_ne_zero_mem_slitComplement ⊤ (1 / 4) (by simp)
    have hinv := tsallisFun_lambertTsallisW (by simp) hcond hI
    exact ⟨hcond, (theorem_lambert_tsallis_iff (by simp) _).mpr hcond, hI,
      lambertTsallisW_mapsTo_omegaDomain (by simp) hcond hI,
      fun h0 ↦ Complex.I_ne_zero (by rw [h0, tsallisFun_zero] at hinv; exact hinv.symm), hinv⟩
  · refine ⟨not_hasMainBranch_coe_of_lt_one_pos (by norm_num) (by norm_num) (by norm_num),
      not_hasMainBranch_one_of_gt_one (by norm_num),
      not_hasMainBranch_coe_of_gt_one_disc_neg (by norm_num) (by rw [quadDisc_coe]; norm_num),
      ?_, ?_, not_hasMainBranch_top_of_gt_quarter (by norm_num), not_hasMainBranch_zero 0⟩ <;>
      rw [hasMainBranch_iff, mainBranchCond_coe] <;> norm_num

end Papers.arxiv_2011_06199
