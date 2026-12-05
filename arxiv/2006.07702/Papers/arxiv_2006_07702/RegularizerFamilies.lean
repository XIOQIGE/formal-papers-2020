module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2006_07702.ConcaveRegularizers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Regularizer Families, Dual Penalties, and Strong Convexity

Verification of Assumptions 1--3, closed-form inverse slopes $q(t)$, closed-form scalar dual
penalties $g(w)$, strong convexity on $(0, \kappa]$, and paper counterexamples for Example 1 and
all six regularizer families of Tables 1 and 2 in `arXiv:2006.07702v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.exampleOneReg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_exampleOneReg`: Example 1 piecewise-quadratic
  regularizer (`manuscript.tex:439-488`).
* `Papers.arxiv_2006_07702.traceInverseReg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_traceInverseReg`,
  `Papers.arxiv_2006_07702.strongConvexOn_dualPenaltyScalar_traceInverseReg`,
  `Papers.arxiv_2006_07702.exists_traceInverse_deriv_inv_counterexample`: Trace Inverse
  regularizer $\rho(x) = 1 - \gamma / (\gamma + x)$ and Eq. (12) counterexample.
* `Papers.arxiv_2006_07702.cappedL1Reg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_cappedL1Reg`: Capped $\ell_1$ regularizer
  $\min(\gamma x, 1)$.
* `Papers.arxiv_2006_07702.logDetReg`, `Papers.arxiv_2006_07702.isConcaveRegularizer_logDetReg`,
  `Papers.arxiv_2006_07702.strongConvexOn_dualPenaltyScalar_logDetReg`,
  `Papers.arxiv_2006_07702.tendsto_logDetReg_atTop`,
  `Papers.arxiv_2006_07702.raw_log_shift_not_zero_at_zero`: zero-anchored LogDet regularizer
  $\gamma \log(1 + x / \gamma)$.
* `Papers.arxiv_2006_07702.schattenPReg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_schattenPReg`,
  `Papers.arxiv_2006_07702.dualPenaltyScalar_schattenPReg`,
  `Papers.arxiv_2006_07702.strongConvexOn_dualPenaltyScalar_schattenPReg`,
  `Papers.arxiv_2006_07702.schattenPReg_two`: zero-anchored Schatten-$p$ regularizer
  $(x + \gamma)^{p/2} - \gamma^{p/2}$, its dual penalty formula, and strong convexity.
* `Papers.arxiv_2006_07702.scadReg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_scadReg`: SCAD regularizer and its quadratic
  dual penalty.
* `Papers.arxiv_2006_07702.laplaceReg`,
  `Papers.arxiv_2006_07702.isConcaveRegularizer_laplaceReg`,
  `Papers.arxiv_2006_07702.strongConvexOn_dualPenaltyScalar_laplaceReg`: Laplace regularizer
  $1 - e^{-\gamma x}$.
* `Papers.arxiv_2006_07702.tableOne_discrepancies`,
  `Papers.arxiv_2006_07702.tableTwo_discrepancies`: Table 1 & Table 2 discrepancy lemmas.

## Source correspondence

* Tables 1 and 2 (`manuscript.tex:182-206, 735-749`), Example 1 (`manuscript.tex:439-488`),
  and Lemma 2 Eq. (12) (`manuscript.tex:388`).
-/

public section

namespace Papers.arxiv_2006_07702

open Filter Set
open scoped Topology

local notation "∂₊" => concaveSubdiffIci
local notation "J_" => regInvSlopeDom
local notation "J̄_" => regInvSlopeBarDom
local notation "q_" => regInvSlope
local notation "g_" => dualPenaltyScalar
local notation "κ_" => regKappa
local notation "β_" => regBeta
local notation "∂c" => convexSubdiffOn

private lemma mk_sub' {ρ : ℝ → ℝ} {x w : ℝ} (hx : 0 ≤ x)
    (h : ∀ y, 0 ≤ y → ρ y ≤ ρ x + w * (y - x)) : w ∈ ∂₊ ρ x :=
  mem_concaveSubdiffIci_iff.mpr ⟨hx, h⟩

private lemma sub_le' {ρ : ℝ → ℝ} {x w y : ℝ} (h : w ∈ ∂₊ ρ x) (hy : 0 ≤ y) :
    ρ y ≤ ρ x + w * (y - x) :=
  (mem_concaveSubdiffIci_iff.mp h).2 y hy

private lemma mk_dom' {ρ : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x) (ht : t ∈ ∂₊ ρ x) : t ∈ J_ ρ :=
  mem_regInvSlopeDom_iff.mpr ⟨x, hx, ht⟩

private lemma κ_mem_zero' {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) : κ_ ρ ∈ ∂₊ ρ 0 := by
  rw [concaveSubdiffIci_zero hρ]; exact le_rfl

/-! ### Definitions of Example 1 and the Six Table 1 Regularizer Families -/

/-- Piecewise-quadratic regularizer from Example 1 (`manuscript.tex:441-449`). -/
noncomputable def exampleOneReg (x : ℝ) : ℝ :=
  if x ≤ 2 then 4 * x else if x ≤ 3 then 6 * x - x ^ 2 else 9

/-- Definitional unfolding of `exampleOneReg`. -/
theorem exampleOneReg_def (x : ℝ) :
    exampleOneReg x = if x ≤ 2 then 4 * x else if x ≤ 3 then 6 * x - x ^ 2 else 9 := by rfl

/-- Trace-inverse regularizer $1 - \gamma / (\gamma + x)$ (`manuscript.tex:188`). -/
noncomputable def traceInverseReg (γ x : ℝ) : ℝ := 1 - γ / (γ + x)

/-- Definitional unfolding of `traceInverseReg`. -/
theorem traceInverseReg_def (γ x : ℝ) : traceInverseReg γ x = 1 - γ / (γ + x) := by rfl

/-- Capped $\ell_1$ regularizer $\min(\gamma x, 1)$ (`manuscript.tex:189`). -/
def cappedL1Reg (γ x : ℝ) : ℝ := min (γ * x) 1

/-- Definitional unfolding of `cappedL1Reg`. -/
theorem cappedL1Reg_def (γ x : ℝ) : cappedL1Reg γ x = min (γ * x) 1 := by rfl

/-- Zero-anchored LogDet regularizer $\gamma \log(1 + x / \gamma)$
(`manuscript.tex:190, 219, 742`). -/
noncomputable def logDetReg (γ x : ℝ) : ℝ := γ * Real.log (1 + x / γ)

/-- Definitional unfolding of `logDetReg`. -/
theorem logDetReg_def (γ x : ℝ) : logDetReg γ x = γ * Real.log (1 + x / γ) := by rfl

/-- Zero-anchored Schatten-$p$ regularizer $(x + \gamma)^{p/2} - \gamma^{p/2}$
(`manuscript.tex:191, 232-234, 743`). -/
noncomputable def schattenPReg (p γ x : ℝ) : ℝ := (x + γ) ^ (p / 2) - γ ^ (p / 2)

/-- Definitional unfolding of `schattenPReg`. -/
theorem schattenPReg_def (p γ x : ℝ) :
    schattenPReg p γ x = (x + γ) ^ (p / 2) - γ ^ (p / 2) := by rfl

/-- SCAD regularizer (`manuscript.tex:192-203, 744`). -/
noncomputable def scadReg (α γ x : ℝ) : ℝ :=
  if x ≤ γ then γ * x
  else if x ≤ α * γ then (-x ^ 2 + 2 * γ * α * x - γ ^ 2) / (2 * (α - 1))
  else γ ^ 2 * (α + 1) / 2

/-- Definitional unfolding of `scadReg`. -/
theorem scadReg_def (α γ x : ℝ) :
    scadReg α γ x =
      if x ≤ γ then γ * x
      else if x ≤ α * γ then (-x ^ 2 + 2 * γ * α * x - γ ^ 2) / (2 * (α - 1))
      else γ ^ 2 * (α + 1) / 2 := by
  rfl

/-- Laplace regularizer $1 - e^{-\gamma x}$ (`manuscript.tex:204`). -/
noncomputable def laplaceReg (γ x : ℝ) : ℝ := 1 - Real.exp (-γ * x)

/-- Definitional unfolding of `laplaceReg`. -/
theorem laplaceReg_def (γ x : ℝ) : laplaceReg γ x = 1 - Real.exp (-γ * x) := by rfl

/-! ### Example 1 (`manuscript.tex:439-488`) -/

private lemma ex1_mem (x w : ℝ) (hx : 0 ≤ x)
    (hw : (2 ≤ x ∧ x ≤ 3 ∧ w = 6 - 2 * x) ∨ (x = 2 ∧ 2 ≤ w ∧ w ≤ 4) ∨ (x ≤ 2 ∧ w = 4) ∨
      (3 ≤ x ∧ w = 0) ∨ (x = 0 ∧ 4 ≤ w)) : w ∈ ∂₊ exampleOneReg x := by
  refine mk_sub' hx fun y hy ↦ ?_; simp only [exampleOneReg_def]
  rcases hw with ⟨_, _, rfl⟩ | ⟨hx2, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hx0, _⟩
  · split_ifs <;>
      nlinarith [sq_nonneg (x - y), sq_nonneg (x - 3), sq_nonneg (y - 2), sq_nonneg (3 - y)]
  · subst hx2; split_ifs <;> nlinarith [sq_nonneg (y - 2), sq_nonneg (y - 3), sq_nonneg y]
  · split_ifs <;> nlinarith [sq_nonneg (y - 2), sq_nonneg (y - 3), sq_nonneg y]
  · split_ifs <;> nlinarith [sq_nonneg (y - 2), sq_nonneg (y - 3), sq_nonneg y]
  · subst hx0; split_ifs <;> nlinarith [sq_nonneg (y - 2), sq_nonneg (y - 3), sq_nonneg y]

/-- Example 1 regularizer properties and closed-form dual expressions (`manuscript.tex:439-488`). -/
theorem isConcaveRegularizer_exampleOneReg :
    IsConcaveRegularizer exampleOneReg ∧ regKappa exampleOneReg = 4 ∧
      regBeta exampleOneReg = 0 ∧ regInvSlopeDom exampleOneReg = Ici 0 ∧
      (∀ t : ℝ, 0 ≤ t → regInvSlope exampleOneReg t =
        if t ≤ 2 then 3 - t / 2 else if t < 4 then 2 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → dualPenaltyScalar exampleOneReg t =
        if t ≤ 2 then 9 + t ^ 2 / 4 - 3 * t else if t ≤ 4 then 2 * (4 - t) else 0) ∧
      (∀ w : ℝ, 0 ≤ w →
        convexSubdiffOn (regInvSlopeDom exampleOneReg) (dualPenaltyScalar exampleOneReg) w =
          if w = 0 then Iic (-3) else if w ≤ 2 then {w / 2 - 3} else if w < 4 then {-2}
          else if w = 4 then Icc (-2) 0 else {0}) := by
  have hw_fam : ∀ x, 0 ≤ x → (if x ≤ 2 then 4 else if x ≤ 3 then 6 - 2 * x else 0) ∈
      ∂₊ exampleOneReg x := fun x hx ↦ by
    split_ifs with h2 h3
    · exact ex1_mem x _ hx (by right; right; left; exact ⟨h2, rfl⟩)
    · exact ex1_mem x _ hx (Or.inl ⟨by linarith, h3, rfl⟩)
    · exact ex1_mem x _ hx (by right; right; right; left; exact ⟨by linarith, rfl⟩)
  have hmono : MonotoneOn exampleOneReg (Ici 0) := fun x hx y hy _ ↦ by
    rw [mem_Ici] at hx hy
    have : 0 ≤ if y ≤ 2 then 4 else if y ≤ 3 then 6 - 2 * y else (0 : ℝ) := by
      split_ifs <;> linarith
    nlinarith [sub_le' (hw_fam y hy) hx]
  have h0 : exampleOneReg 0 = 0 := by simp [exampleOneReg_def]
  have hρ : IsConcaveRegularizer exampleOneReg := isConcaveRegularizer_iff.mpr
    ⟨fun x hx ↦ h0 ▸ hmono le_rfl hx hx, concaveOn_Ici_zero_of_subdiff hw_fam, hmono, h0, 4,
      ex1_mem 0 4 le_rfl (by norm_num)⟩
  have hfiber : ∀ w, 0 ≤ w → {x : ℝ | 0 ≤ x ∧ w ∈ ∂₊ exampleOneReg x} =
      if w = 0 then Ici 3 else if w ≤ 2 then {3 - w / 2} else if w < 4 then {2}
      else if w = 4 then Icc 0 2 else {0} := fun w hw ↦ Set.ext fun x ↦ by
    rw [mem_ofPred_eq]; split_ifs with hw0 hw2 hw4lt hw4eq
    · subst hw0; refine ⟨fun ⟨_, hm⟩ ↦ mem_Ici.mpr ?_, fun hx3 ↦ ⟨by linarith [mem_Ici.mp hx3],
        ex1_mem x 0 (by linarith [mem_Ici.mp hx3])
          (by right; right; right; left; exact ⟨hx3, rfl⟩)⟩⟩
      have h3 := sub_le' hm (by norm_num : (0 : ℝ) ≤ 3)
      simp only [exampleOneReg_def] at h3; split_ifs at h3 <;> nlinarith [sq_nonneg (x - 3)]
    · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
      refine ⟨fun ⟨_, hm⟩ ↦ mem_singleton_iff.mpr ?_, fun h ↦ ?_⟩
      · have hy := sub_le' hm (by linarith : 0 ≤ 3 - w / 2)
        have hex : exampleOneReg (3 - w / 2) = 6 * (3 - w / 2) - (3 - w / 2) ^ 2 := by
          simp only [exampleOneReg_def]; split_ifs <;> nlinarith
        rw [hex] at hy; simp only [exampleOneReg_def] at hy
        split_ifs at hy <;> nlinarith [sq_nonneg (2 - w), sq_nonneg (x - (3 - w / 2)), sq_nonneg w]
      · subst h; exact ⟨by linarith,
          ex1_mem _ w (by linarith) (Or.inl ⟨by linarith, by linarith, by ring⟩)⟩
    · refine ⟨fun ⟨_, hm⟩ ↦ mem_singleton_iff.mpr ?_, fun h ↦ ?_⟩
      · have hy := sub_le' hm (by norm_num : (0 : ℝ) ≤ 2)
        simp only [exampleOneReg_def] at hy; split_ifs at hy <;> nlinarith
      · subst h; exact ⟨by norm_num,
          ex1_mem 2 w (by norm_num) (Or.inr (Or.inl ⟨rfl, by linarith, hw4lt.le⟩))⟩
    · subst hw4eq; refine ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hx2⟩ ↦
        ⟨hx, ex1_mem x 4 hx (by right; right; left; exact ⟨hx2, rfl⟩)⟩⟩
      have hy := sub_le' hm (by norm_num : (0 : ℝ) ≤ 2)
      simp only [exampleOneReg_def] at hy; split_ifs at hy <;> nlinarith
    · have hw4gt : 4 < w := lt_of_le_of_ne (not_lt.mp hw4lt) (Ne.symm hw4eq)
      refine ⟨fun ⟨_, hm⟩ ↦ mem_singleton_iff.mpr ?_, fun h ↦ ?_⟩
      · have hy := sub_le' hm le_rfl
        simp only [exampleOneReg_def] at hy; split_ifs at hy <;> nlinarith
      · subst h; exact ⟨le_rfl,
          ex1_mem 0 w le_rfl (by right; right; right; right; exact ⟨rfl, hw4gt.le⟩)⟩
  have hκ : κ_ exampleOneReg = 4 := le_antisymm
    (by have h4 := ex1_mem 0 4 le_rfl (by norm_num)
        rwa [concaveSubdiffIci_zero hρ, mem_Ici] at h4)
    (by have h := sub_le' (κ_mem_zero' hρ) zero_le_one; simp [exampleOneReg_def] at h; linarith)
  have hdom : J_ exampleOneReg = Ici 0 := Subset.antisymm
    (fun _ ht ↦ (regBeta_nonneg hρ).trans (regInvSlopeDom_subset_Ici_regBeta hρ ht))
    (fun _ ht ↦ regInvSlopeDom_upward hρ
      (mk_dom' (by norm_num) (ex1_mem 3 0 (by norm_num) (by norm_num))) ht)
  refine ⟨hρ, hκ, by rw [regBeta_def, hdom, csInf_Ici], hdom, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun w hw ↦ ?_⟩
  · rw [regInvSlope_def, hfiber t ht]
    split_ifs <;> first | linarith | norm_num [csInf_Ici, csInf_Icc, *]
  · split_ifs with ht2 ht4
    · have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ
        (ex1_mem (3 - t / 2) t (by linarith) (Or.inl ⟨by linarith, by linarith, by ring⟩))
      have hex : exampleOneReg (3 - t / 2) = 6 * (3 - t / 2) - (3 - t / 2) ^ 2 := by
        simp only [exampleOneReg_def]; split_ifs <;> nlinarith
      rw [hex] at heq; linarith
    · have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ
        (ex1_mem 2 t (by norm_num) (Or.inr (Or.inl ⟨rfl, by linarith, ht4⟩)))
      simp only [exampleOneReg_def, le_refl, ↓reduceIte] at heq; linarith
    · exact dualPenaltyScalar_eq_zero_of_ge hρ (by linarith [hκ])
  · rw [convexSubdiffOn_dualPenaltyScalar_eq hρ (hdom.symm ▸ mem_Ici.mpr hw)]; ext ξ
    have hiff : (∃ x, 0 ≤ x ∧ w ∈ ∂₊ exampleOneReg x ∧ ξ = -x) ↔
        -ξ ∈ {x | 0 ≤ x ∧ w ∈ ∂₊ exampleOneReg x} :=
      ⟨by rintro ⟨x, hx0, hwx, rfl⟩; rw [mem_ofPred_eq, neg_neg]; exact ⟨hx0, hwx⟩,
       fun h ↦ ⟨-ξ, (mem_ofPred_eq.mp h).1, (mem_ofPred_eq.mp h).2, by ring⟩⟩
    rw [mem_ofPred_eq, hiff, hfiber w hw]
    split_ifs <;> simp only [mem_Ici, mem_Iic, mem_singleton_iff, mem_Icc] <;>
      constructor <;> intro h <;> first | (constructor <;> linarith) | linarith

/-! ### 1. Trace Inverse (`manuscript.tex:188, 740`) -/

/-- Assumptions 1--3 and dual closed forms for `traceInverseReg`. -/
theorem isConcaveRegularizer_traceInverseReg {γ : ℝ} (hγ : 0 < γ) :
    IsConcaveRegularizer (traceInverseReg γ) ∧ IsStrictConcaveRegularizer (traceInverseReg γ) ∧
      IsDiffConcaveRegularizer (traceInverseReg γ) ∧ regKappa (traceInverseReg γ) = 1 / γ ∧
      (∀ x : ℝ, 0 ≤ x → derivWithin (traceInverseReg γ) (Ici 0) x = γ / (γ + x) ^ 2) ∧
      regInvSlopeBarDom (traceInverseReg γ) = Ioc 0 (1 / γ) ∧
      (∀ w ∈ Ioc 0 (1 / γ), regInvSlope (traceInverseReg γ) w = √(γ / w) - γ ∧
        dualPenaltyScalar (traceInverseReg γ) w = 1 + γ * w - 2 * √(γ * w)) := by
  let d : ℝ → ℝ := fun x ↦ γ / (γ + x) ^ 2
  have hd_at : ∀ x, 0 ≤ x → HasDerivAt (traceInverseReg γ) (d x) x := fun x hx ↦ by
    have h1 := (((hasDerivAt_id x).const_add γ).inv (by linarith : γ + x ≠ 0)).const_mul γ
    exact (((hasDerivAt_const x (1 : ℝ)).sub h1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [traceInverseReg_def, div_eq_mul_inv])).congr_deriv
      (by simp [d]; ring)
  have hd_sa : StrictAntiOn d (Ici 0) := fun x hx _ _ hxy ↦ by
    have hgx : 0 < γ + x := by linarith [mem_Ici.mp hx]
    exact div_lt_div_of_pos_left hγ (pow_pos hgx 2)
      (pow_lt_pow_left₀ (by linarith) hgx.le two_ne_zero)
  obtain ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, hfg⟩ := isStrictDiffConcaveRegularizer_of_hasDerivAt
    (1 / γ) (by simp [traceInverseReg_def, hγ.ne']) hd_at (fun _ _ ↦ by dsimp [d]; positivity)
    hd_sa (by dsimp [d]; field_simp [hγ.ne']; ring) (inv := fun w ↦ √(γ / w) - γ) fun w hw ↦ by
      have hge : γ ^ 2 ≤ γ / w := by
        linarith [div_le_div_of_nonneg_left hγ.le hw.1 hw.2,
          show γ / (1 / γ) = γ ^ 2 by field_simp [hγ.ne']]
      refine ⟨by have := Real.sqrt_le_sqrt hge; rwa [Real.sqrt_sq hγ.le, ← sub_nonneg] at this, ?_⟩
      dsimp [d]
      rw [show γ + (√(γ / w) - γ) = √(γ / w) by ring, Real.sq_sqrt (div_nonneg hγ.le hw.1.le)]
      field_simp [hγ.ne', hw.1.ne']
  refine ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, fun w hw ↦ ⟨(hfg w hw).1, ?_⟩⟩
  have hsw0 : √w ≠ 0 := (Real.sqrt_pos.mpr hw.1).ne'
  have hsg0 : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have h1 : γ / (γ + (√(γ / w) - γ)) = √(γ * w) := by
    rw [show γ + (√(γ / w) - γ) = √(γ / w) by ring, Real.sqrt_div hγ.le, Real.sqrt_mul hγ.le]
    field_simp [hsg0, hsw0]; rw [Real.sq_sqrt hγ.le]
  have h2 : √(γ / w) * w = √(γ * w) := by
    rw [Real.sqrt_div hγ.le, Real.sqrt_mul hγ.le]; field_simp [hsw0]; rw [Real.sq_sqrt hw.1.le]
  have hg := (hfg w hw).2; rw [traceInverseReg_def] at hg; linarith

/-- Modulus-$\gamma^2/2$ strong convexity of $g(w)$ for `traceInverseReg` on $(0, 1 / \gamma]$. -/
theorem strongConvexOn_dualPenaltyScalar_traceInverseReg {γ : ℝ} (hγ : 0 < γ) :
    StrongConvexOn (Ioc 0 (1 / γ)) (γ ^ 2 / 2) (dualPenaltyScalar (traceInverseReg γ)) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        StrongConvexOn (Ioc ε (1 / γ)) (γ ^ 2 / 2) (dualPenaltyScalar (traceInverseReg γ)) := by
  obtain ⟨hρ, hstrict, _, _, _, hbar, hform⟩ := isConcaveRegularizer_traceInverseReg hγ
  have hSJ : Ioc 0 (1 / γ) ⊆ J_ (traceInverseReg γ) := fun w hw ↦
    (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw)).1
  have hsc : StrongConvexOn (Ioc 0 (1 / γ)) (γ ^ 2 / 2) (g_ (traceInverseReg γ)) := by
    refine strongConvexOn_dualPenaltyScalar_of_strict hρ hstrict (convex_Ioc 0 (1 / γ)) hSJ
      fun u hu v hv huv ↦ ?_
    have hu' := interior_subset hu; have hv' := interior_subset hv
    rw [(hform u hu').1, (hform v hv').1]
    have hsu : 0 < √u := Real.sqrt_pos.mpr hu'.1; have hsv : 0 < √v := Real.sqrt_pos.mpr hv'.1
    have hsg : 0 < √γ := Real.sqrt_pos.mpr hγ
    have hu_ub : √u * √γ ≤ 1 := by
      rw [← Real.sqrt_mul hu'.1.le]; exact Real.sqrt_le_one.mpr ((le_div_iff₀ hγ).mp hu'.2)
    have hv_ub : √v * √γ ≤ 1 := by
      rw [← Real.sqrt_mul hv'.1.le]; exact Real.sqrt_le_one.mpr ((le_div_iff₀ hγ).mp hv'.2)
    have hprod : (√u * √γ) * (√v * √γ) * (√u * √γ + √v * √γ) ≤ 2 := by
      have : 0 ≤ √u * √γ := by positivity
      have : 0 ≤ √v * √γ := by positivity
      have : (√u * √γ) * (√v * √γ) ≤ 1 := by nlinarith
      nlinarith
    have hmul_le : (γ ^ 2 / 2) * (√u * √v * (√u + √v)) ≤ √γ := by
      have hg4 : √γ ^ 4 = γ ^ 2 := by linear_combination (√γ ^ 2 + γ) * Real.sq_sqrt hγ.le
      have hid : (γ ^ 2 / 2) * (√u * √v * (√u + √v)) * (2 / √γ) =
          (√u * √γ) * (√v * √γ) * (√u * √γ + √v * √γ) := by field_simp [hsg.ne']; rw [← hg4]
      nlinarith [(le_div_iff₀ (div_pos zero_lt_two hsg)).mpr (hid.trans_le hprod)]
    have hdiff_sqrt : √(γ / u) - √(γ / v) = √γ * (v - u) / (√u * √v * (√u + √v)) := by
      rw [Real.sqrt_div hγ.le, Real.sqrt_div hγ.le,
        show √γ / √u - √γ / √v = √γ * ((√v - √u) * (√u + √v)) / (√u * √v * (√u + √v)) by
          field_simp [hsu.ne', hsv.ne'],
        show (√v - √u) * (√u + √v) = √v ^ 2 - √u ^ 2 by ring,
        Real.sq_sqrt hv'.1.le, Real.sq_sqrt hu'.1.le]
    have hstep : (γ ^ 2 / 2) * (v - u) ≤ √(γ / u) - √(γ / v) := by
      rw [hdiff_sqrt, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hmul_le (sub_nonneg.mpr huv),
        show (γ ^ 2 / 2) * (√u * √v * (√u + √v)) * (v - u) =
          (γ ^ 2 / 2) * (v - u) * (√u * √v * (√u + √v)) by ring]
    linarith
  exact ⟨hsc, fun ε hε ↦ strongConvexOn_iff_convex.mpr (ConvexOn.subset
    (strongConvexOn_iff_convex.mp hsc) (Ioc_subset_Ioc_left hε) (convex_Ioc ε (1 / γ)))⟩

/-- Counterexample refuting literal $g'((\rho')^{-1}(x)) = -x$ for $\rho(z)=z/(1+z)$ at
$x=1/4$. -/
theorem exists_traceInverse_deriv_inv_counterexample :
    let ρ := traceInverseReg 1; let x : ℝ := 1 / 4; let y : ℝ := 1
    IsConcaveRegularizer ρ ∧ IsStrictConcaveRegularizer ρ ∧ IsDiffConcaveRegularizer ρ ∧
      (∀ z : ℝ, 0 ≤ z → ρ z = z / (1 + z)) ∧
      (∀ z : ℝ, 0 ≤ z → (derivWithin ρ (Ici 0) z = x ↔ z = y)) ∧
      deriv (dualPenaltyScalar ρ) y = 0 ∧ deriv (dualPenaltyScalar ρ) y ≠ -x := by
  intro ρ x y
  obtain ⟨hρ, hstrict, hdiff, hκ, hdw, _, _⟩ := isConcaveRegularizer_traceInverseReg zero_lt_one
  have hyκ : κ_ ρ ≤ y := by dsimp [ρ, y]; linarith [hκ]
  have hgy : deriv (g_ ρ) y = 0 := by
    rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ hstrict
      (Ici_regKappa_subset_regInvSlopeDom hρ hyκ)).deriv,
      regInvSlope_eq_zero_of_ge hρ hyκ, neg_zero]
  refine ⟨hρ, hstrict, hdiff, fun z hz ↦ by
      dsimp [ρ]; rw [traceInverseReg_def]; field_simp [show 1 + z ≠ 0 by linarith]; ring,
    fun z hz ↦ ?_, hgy, by dsimp [x]; linarith⟩
  dsimp [ρ, x, y]; rw [hdw z hz]; have hpos : 0 < (1 + z) ^ 2 := by positivity
  exact ⟨fun h ↦ by have : (1 + z) ^ 2 = 4 := by field_simp [hpos.ne'] at h; linarith
                    nlinarith, fun h ↦ by subst h; norm_num⟩

/-! ### 2. Capped $\ell_1$ (`manuscript.tex:189, 741`) -/

/-- Assumption 1 and closed-form dual penalty for `cappedL1Reg`. -/
theorem isConcaveRegularizer_cappedL1Reg {γ : ℝ} (hγ : 0 < γ) :
    IsConcaveRegularizer (cappedL1Reg γ) ∧ regKappa (cappedL1Reg γ) = γ ∧
      regBeta (cappedL1Reg γ) = 0 ∧ regInvSlopeBarDom (cappedL1Reg γ) = Icc 0 γ ∧
      (∀ w ∈ Icc 0 γ, regInvSlope (cappedL1Reg γ) w = (if w < γ then 1 / γ else 0) ∧
        dualPenaltyScalar (cappedL1Reg γ) w = 1 - w / γ) := by
  have hw_fam : ∀ x, 0 ≤ x → (if x ≤ 1 / γ then γ else 0) ∈ ∂₊ (cappedL1Reg γ) x := fun x hx ↦ by
    refine mk_sub' hx fun y _ ↦ ?_; simp only [cappedL1Reg_def]; split_ifs with hx1
    · exact (min_le_left _ _).trans
        (by rw [min_eq_left (by linarith [(le_div_iff₀ hγ).mp hx1])]; linarith)
    · exact (min_le_right _ _).trans
        (by rw [min_eq_right (by linarith [(div_lt_iff₀ hγ).mp (not_le.mp hx1)])]; linarith)
  have hmono : MonotoneOn (cappedL1Reg γ) (Ici 0) := fun _ _ _ _ hxy ↦
    min_le_min_right 1 (mul_le_mul_of_nonneg_left hxy hγ.le)
  have h0 : cappedL1Reg γ 0 = 0 := by simp [cappedL1Reg_def]
  have hγ0 : γ ∈ ∂₊ (cappedL1Reg γ) 0 := by simpa [hγ.le] using hw_fam 0 le_rfl
  have hρ : IsConcaveRegularizer (cappedL1Reg γ) := isConcaveRegularizer_iff.mpr
    ⟨fun x hx ↦ h0 ▸ hmono le_rfl hx hx, concaveOn_Ici_zero_of_subdiff hw_fam, hmono, h0, γ, hγ0⟩
  have hκ : κ_ (cappedL1Reg γ) = γ := by
    refine le_antisymm (by have h := hγ0; rwa [concaveSubdiffIci_zero hρ, mem_Ici] at h) ?_
    have h := sub_le' (κ_mem_zero' hρ) (by positivity : 0 ≤ 1 / γ); rw [h0] at h
    simp only [cappedL1Reg_def, mul_one_div_cancel hγ.ne', min_self, zero_add, sub_zero] at h
    rw [mul_one_div] at h; linarith [(le_div_iff₀ hγ).mp h]
  have hmem_inv : ∀ w ∈ Icc 0 γ, w ∈ ∂₊ (cappedL1Reg γ) (1 / γ) := fun w hw ↦ by
    refine mk_sub' (by positivity) fun y _ ↦ ?_
    simp only [cappedL1Reg_def, mul_one_div_cancel hγ.ne', min_self]
    rcases le_total y (1 / γ) with hle | hge
    · exact (min_le_left _ _).trans
        (by linarith [mul_le_mul_of_nonpos_right hw.2 (sub_nonpos.mpr hle),
          show 1 + γ * (y - 1 / γ) = γ * y by field_simp [hγ.ne']; ring])
    · exact (min_le_right _ _).trans (by nlinarith [hw.1, sub_nonneg.mpr hge])
  have hdom : J_ (cappedL1Reg γ) = Ici 0 := Subset.antisymm
    (fun _ ht ↦ (regBeta_nonneg hρ).trans (regInvSlopeDom_subset_Ici_regBeta hρ ht))
    (fun _ ht ↦ regInvSlopeDom_upward hρ (mk_dom' (by positivity) (hmem_inv 0 ⟨le_rfl, hγ.le⟩)) ht)
  have hbar : J̄_ (cappedL1Reg γ) = Icc 0 γ := by
    ext; simp [mem_regInvSlopeBarDom_iff, hdom, hκ]
  refine ⟨hρ, hκ, by rw [regBeta_def, hdom, csInf_Ici], hbar, fun w hw ↦ ⟨?_, ?_⟩⟩
  · split_ifs with hwlt
    · refine le_antisymm (regInvSlope_le_of_mem_concaveSubdiffIci (hmem_inv w hw)) ?_
      have hqmem := mem_concaveSubdiffIci_regInvSlope hρ (hdom.symm ▸ mem_Ici.mpr hw.1)
      by_contra hlt; push Not at hlt
      have hqx : γ * q_ (cappedL1Reg γ) w < 1 := by linarith [(lt_div_iff₀ hγ).mp hlt]
      have hy := sub_le' hqmem (by positivity : 0 ≤ 1 / γ)
      simp only [cappedL1Reg_def, mul_one_div_cancel hγ.ne', min_self, min_eq_left hqx.le] at hy
      have hid : 1 - γ * q_ (cappedL1Reg γ) w = γ * (1 / γ - q_ (cappedL1Reg γ) w) := by
        field_simp [hγ.ne']
      nlinarith [sub_pos.mpr hlt]
    · exact regInvSlope_eq_zero_of_ge hρ (by linarith [hw.2, hκ])
  · have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ (hmem_inv w hw)
    simp only [cappedL1Reg_def, mul_one_div_cancel hγ.ne', min_self] at heq
    linarith [show (1 / γ) * w = w / γ by ring]

/-! ### 3. LogDet (`manuscript.tex:190, 219, 284, 742`) -/

/-- Counterexample showing raw $\log(x + \gamma)$ violates $\rho(0) = 0$ (motivating zero-anchored
`logDetReg`). -/
theorem raw_log_shift_not_zero_at_zero :
    let γ : ℝ := 1 / 2
    Real.log (0 + γ) < 0 ∧ Real.log (0 + γ) ≠ 0 := by
  intro γ
  have hlt : Real.log (0 + γ) < 0 := by
    rw [zero_add]
    exact Real.log_neg (by norm_num [γ]) (by norm_num [γ])
  exact ⟨hlt, hlt.ne⟩

/-- Assumptions 1--3 and dual closed forms for `logDetReg`. -/
theorem isConcaveRegularizer_logDetReg {γ : ℝ} (hγ : 0 < γ) :
    IsConcaveRegularizer (logDetReg γ) ∧ IsStrictConcaveRegularizer (logDetReg γ) ∧
      IsDiffConcaveRegularizer (logDetReg γ) ∧ regKappa (logDetReg γ) = 1 ∧
      (∀ x : ℝ, 0 ≤ x → derivWithin (logDetReg γ) (Ici 0) x = γ / (γ + x)) ∧
      regInvSlopeBarDom (logDetReg γ) = Ioc 0 1 ∧
      (∀ w ∈ Ioc 0 1, regInvSlope (logDetReg γ) w = γ / w - γ ∧
        dualPenaltyScalar (logDetReg γ) w = γ * w - γ * Real.log w - γ) := by
  let d : ℝ → ℝ := fun x ↦ γ / (γ + x)
  have hd_at : ∀ x, 0 ≤ x → HasDerivAt (logDetReg γ) (d x) x := fun x hx ↦ by
    have hpos : 0 < 1 + x / γ := by positivity
    have hlin : HasDerivAt (fun y ↦ 1 + y / γ) (1 / γ) x := by
      simpa using ((hasDerivAt_id x).div_const γ).const_add 1
    have hlog := (Real.hasDerivAt_log hpos.ne').comp x hlin
    exact (hlog.const_mul γ).congr_deriv (by
      dsimp [d]; field_simp [hγ.ne', hpos.ne'])
  have hd_sa : StrictAntiOn d (Ici 0) := fun x hx _ _ hxy ↦
    div_lt_div_of_pos_left hγ (by linarith [mem_Ici.mp hx]) (by linarith)
  obtain ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, hfg⟩ := isStrictDiffConcaveRegularizer_of_hasDerivAt
    1 (by simp [logDetReg_def]) hd_at (fun x hx ↦ div_nonneg hγ.le (by linarith))
    hd_sa (by dsimp [d]; simp [add_zero, div_self hγ.ne'])
    (inv := fun w ↦ γ / w - γ) fun w hw ↦ by
      refine ⟨sub_nonneg.mpr (le_div_iff₀ hw.1 |>.mpr (by nlinarith [hw.2])), ?_⟩
      dsimp [d]; rw [show γ + (γ / w - γ) = γ / w by ring]
      field_simp [hγ.ne', hw.1.ne']
  refine ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, fun w hw ↦ ⟨(hfg w hw).1, ?_⟩⟩
  have hg := (hfg w hw).2
  rw [logDetReg_def, show 1 + (γ / w - γ) / γ = w⁻¹ by field_simp [hγ.ne', hw.1.ne']; ring,
    Real.log_inv] at hg
  have hmul : (γ / w - γ) * w = γ - γ * w := by field_simp [hw.1.ne']
  linarith

/-- Modulus-$\gamma$ strong convexity of $g(w)$ for `logDetReg` on $(0, 1]$. -/
theorem strongConvexOn_dualPenaltyScalar_logDetReg {γ : ℝ} (hγ : 0 < γ) :
    StrongConvexOn (Ioc 0 1) γ (dualPenaltyScalar (logDetReg γ)) := by
  obtain ⟨hρ, hstrict, _, _, _, hbar, hform⟩ := isConcaveRegularizer_logDetReg hγ
  have hSJ : Ioc 0 1 ⊆ J_ (logDetReg γ) := fun w hw ↦ (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw)).1
  refine strongConvexOn_dualPenaltyScalar_of_strict hρ hstrict (convex_Ioc 0 1) hSJ
    fun u hu v hv huv ↦ ?_
  have hu' := interior_subset hu; have hv' := interior_subset hv
  rw [(hform u hu').1, (hform v hv').1]
  have hdiv : γ * (v - u) ≤ γ / u - γ / v := by
    rw [show γ / u - γ / v = γ * (v - u) / (u * v) by field_simp [hu'.1.ne', hv'.1.ne']]
    exact le_div_iff₀ (mul_pos hu'.1 hv'.1) |>.mpr
      (mul_le_of_le_one_right (mul_nonneg hγ.le (sub_nonneg.mpr huv))
        (by nlinarith [hu'.2, hv'.1, hv'.2]))
  linarith

/-- Divergence of `logDetReg` to $+\infty$ as $x \to \infty$. -/
theorem tendsto_logDetReg_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (logDetReg γ) atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ 1 + x / γ) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const hγ)
  exact (Real.tendsto_log_atTop.comp hlin).const_mul_atTop hγ

/-! ### 4. Schatten-$p$ (`manuscript.tex:191, 232-234, 743`) -/

/-- Assumptions 1--3 and dual closed forms for `schattenPReg` with $0 < p < 2$. -/
theorem isConcaveRegularizer_schattenPReg {p γ : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp2 : p < 2) :
    IsConcaveRegularizer (schattenPReg p γ) ∧
      IsStrictConcaveRegularizer (schattenPReg p γ) ∧
      IsDiffConcaveRegularizer (schattenPReg p γ) ∧
      regKappa (schattenPReg p γ) = (p / 2) * γ ^ (p / 2 - 1) ∧
      (∀ x : ℝ, 0 ≤ x →
        derivWithin (schattenPReg p γ) (Ici 0) x = (p / 2) * (x + γ) ^ (p / 2 - 1)) ∧
      regInvSlopeBarDom (schattenPReg p γ) = Ioc 0 ((p / 2) * γ ^ (p / 2 - 1)) ∧
      (∀ w ∈ Ioc 0 ((p / 2) * γ ^ (p / 2 - 1)),
        regInvSlope (schattenPReg p γ) w = (2 * w / p) ^ (1 / (p / 2 - 1)) - γ) ∧
      Tendsto (schattenPReg p γ) atTop atTop := by
  let κ : ℝ := (p / 2) * γ ^ (p / 2 - 1)
  let d : ℝ → ℝ := fun x ↦ (p / 2) * (x + γ) ^ (p / 2 - 1)
  have hp2_pos : 0 < p / 2 := half_pos hp0
  have hexp_neg : p / 2 - 1 < 0 := by linarith
  have hexp_ne : p / 2 - 1 ≠ 0 := hexp_neg.ne
  have hd_at : ∀ x, 0 ≤ x → HasDerivAt (schattenPReg p γ) (d x) x := fun x hx ↦ by
    have hgx : x + γ ≠ 0 := by linarith
    have hpow := ((hasDerivAt_id x).add_const γ).rpow_const (p := p / 2) (Or.inl hgx)
    exact ((hpow.sub_const (γ ^ (p / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [schattenPReg_def])).congr_deriv (by dsimp [d]; ring)
  have hd_nn : ∀ x, 0 ≤ x → 0 ≤ d x := fun x hx ↦
    mul_nonneg hp2_pos.le (Real.rpow_nonneg (by linarith) _)
  have hd_sa : StrictAntiOn d (Ici 0) := fun x hx y _ hxy ↦
    mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg (by linarith [mem_Ici.mp hx]) (by linarith) hexp_neg) hp2_pos
  let inv : ℝ → ℝ := fun w ↦ (2 * w / p) ^ (1 / (p / 2 - 1)) - γ
  have hinv : ∀ w ∈ Ioc 0 κ, 0 ≤ inv w ∧ d (inv w) = w := fun w hw ↦ by
    have hbase : 0 < 2 * w / p := div_pos (mul_pos two_pos hw.1) hp0
    have hbase_le : 2 * w / p ≤ γ ^ (p / 2 - 1) := by
      have : w ≤ (p / 2) * γ ^ (p / 2 - 1) := hw.2
      linarith [div_le_iff₀ hp0 |>.mpr (by linarith : 2 * w ≤ γ ^ (p / 2 - 1) * p)]
    have hγ_le : γ ≤ (2 * w / p) ^ (1 / (p / 2 - 1)) := by
      have hr : (γ ^ (p / 2 - 1)) ^ (1 / (p / 2 - 1)) ≤ (2 * w / p) ^ (1 / (p / 2 - 1)) :=
        Real.rpow_le_rpow_of_nonpos hbase hbase_le (one_div_nonpos.mpr hexp_neg.le)
      rwa [← Real.rpow_mul hγ.le, mul_one_div_cancel hexp_ne, Real.rpow_one] at hr
    refine ⟨sub_nonneg.mpr hγ_le, ?_⟩
    dsimp [d, inv]
    rw [show (2 * w / p) ^ (1 / (p / 2 - 1)) - γ + γ = (2 * w / p) ^ (1 / (p / 2 - 1)) by ring,
      ← Real.rpow_mul hbase.le, one_div_mul_cancel hexp_ne, Real.rpow_one]
    field_simp [hp0.ne']
  obtain ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, hfg⟩ := isStrictDiffConcaveRegularizer_of_hasDerivAt
    κ (by simp [schattenPReg_def]) hd_at hd_nn hd_sa (by dsimp [d, κ]; rw [zero_add]) hinv
  have hdiv : Tendsto (schattenPReg p γ) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ (x + γ) ^ (p / 2)) atTop atTop :=
      (tendsto_rpow_atTop hp2_pos).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun x : ℝ ↦ (x + γ) ^ (p / 2) - γ ^ (p / 2)) atTop atTop := by
      simpa [sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := -γ ^ (p / 2)))
    exact h2.congr fun x ↦ (schattenPReg_def p γ x).symm
  exact ⟨hρ, hstrict, hdiff, hκ, hdw, hbar, fun w hw ↦ (hfg w hw).1, hdiv⟩

/-- Boundary case $p = 2$: zero-anchored `schattenPReg 2 γ x = x` on $[0, \infty)$. -/
theorem schattenPReg_two {γ x : ℝ} (_hγ : 0 < γ) (_hx : 0 ≤ x) :
    schattenPReg 2 γ x = x := by
  rw [schattenPReg_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  ring

/-- Closed-form dual penalty $g(w) = (1 - \frac{p}{2}) (\frac{2w}{p})^{p/(p-2)} + \gamma w -
\gamma^{p/2}$ for `schattenPReg` with $0 < p < 2$ and $\gamma > 0$. -/
theorem dualPenaltyScalar_schattenPReg {p γ : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp2 : p < 2)
    {w : ℝ} (hw : w ∈ Ioc 0 ((p / 2) * γ ^ (p / 2 - 1))) :
    dualPenaltyScalar (schattenPReg p γ) w =
      (1 - p / 2) * (2 * w / p) ^ (p / (p - 2)) + γ * w - γ ^ (p / 2) := by
  obtain ⟨hρ, _, _, _, _, hbar, hq, _⟩ := isConcaveRegularizer_schattenPReg hγ hp0 hp2
  have hw_J : w ∈ J_ (schattenPReg p γ) := (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw)).1
  have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ
    (mem_concaveSubdiffIci_regInvSlope hρ hw_J)
  have hqw := hq w hw
  have hu_pos : 0 < 2 * w / p := div_pos (mul_pos two_pos hw.1) hp0
  have hp2_ne : p - 2 ≠ 0 := by linarith
  have hexp1 : 1 / (p / 2 - 1) = 2 / (p - 2) := by field_simp
  have hexp2 : (2 / (p - 2)) * (p / 2) = p / (p - 2) := by field_simp [hp2_ne]
  have hexp3 : 2 / (p - 2) + 1 = p / (p - 2) := by field_simp [hp2_ne]; ring
  have hpow1 : (schattenPReg p γ (q_ (schattenPReg p γ) w)) =
      (2 * w / p) ^ (p / (p - 2)) - γ ^ (p / 2) := by
    rw [hqw, schattenPReg_def,
      show (2 * w / p) ^ (1 / (p / 2 - 1)) - γ + γ = (2 * w / p) ^ (2 / (p - 2)) by
        rw [hexp1]; ring,
      ← Real.rpow_mul hu_pos.le, hexp2]
  have hpow2 : q_ (schattenPReg p γ) w * w = (p / 2) * (2 * w / p) ^ (p / (p - 2)) - γ * w := by
    rw [hqw, hexp1, sub_mul,
      show (2 * w / p) ^ (2 / (p - 2)) * w = (p / 2) * ((2 * w / p) ^ (2 / (p - 2)) *
        (2 * w / p) ^ (1 : ℝ)) by rw [Real.rpow_one]; field_simp [hp0.ne'],
      ← Real.rpow_add hu_pos, hexp3]
  rw [hpow1, hpow2] at heq; linarith

/-- Strong convexity of $g(w)$ for `schattenPReg` ($0 < p < 2, \gamma > 0$) on $(0, \kappa]$
with modulus $\frac{4}{p (2 - p)} \gamma^{2 - p / 2}$. -/
theorem strongConvexOn_dualPenaltyScalar_schattenPReg {p γ : ℝ} (hγ : 0 < γ) (hp0 : 0 < p)
    (hp2 : p < 2) :
    StrongConvexOn (Ioc 0 ((p / 2) * γ ^ (p / 2 - 1)))
        ((4 / (p * (2 - p))) * γ ^ (2 - p / 2)) (dualPenaltyScalar (schattenPReg p γ)) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        StrongConvexOn (Ioc ε ((p / 2) * γ ^ (p / 2 - 1)))
          ((4 / (p * (2 - p))) * γ ^ (2 - p / 2)) (dualPenaltyScalar (schattenPReg p γ)) := by
  let κ := (p / 2) * γ ^ (p / 2 - 1)
  let μ := (4 / (p * (2 - p))) * γ ^ (2 - p / 2)
  obtain ⟨hρ, hstrict, _, _, _, hbar, hq, _⟩ := isConcaveRegularizer_schattenPReg hγ hp0 hp2
  have hSJ : Ioc 0 κ ⊆ J_ (schattenPReg p γ) := fun w hw ↦
    (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw)).1
  have hsc : StrongConvexOn (Ioc 0 κ) μ (g_ (schattenPReg p γ)) := by
    refine strongConvexOn_dualPenaltyScalar_of_strict hρ hstrict (convex_Ioc 0 κ) hSJ
      fun u hu v hv huv ↦ ?_
    have hu' := interior_subset hu; have hv' := interior_subset hv
    rw [hq u hu', hq v hv']
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · let e : ℝ := 2 / (p - 2)
      let φ : ℝ → ℝ := fun t ↦ (2 / p * t) ^ e
      let φ' : ℝ → ℝ := fun t ↦ e * (2 / p * t) ^ (e - 1) * (2 / p)
      have hp2_ne : p - 2 ≠ 0 := by linarith
      have hd : ∀ t ∈ Icc u v, HasDerivAt φ (φ' t) t := fun t ht ↦ by
        have ht_pos : 0 < t := hu'.1.trans_le ht.1
        have hbase_ne : 2 / p * t ≠ 0 := by positivity
        exact (((hasDerivAt_id t).const_mul (2 / p)).rpow_const (Or.inl hbase_ne)).congr_deriv
          (by dsimp [φ']; ring)
      have hcont : ContinuousOn φ (Icc u v) := fun t ht ↦
        (hd t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont fun t ht ↦
        hd t (Ioo_subset_Icc_self ht)
      have hc_pos : 0 < c := hu'.1.trans hc.1
      have hc_le : c ≤ κ := hc.2.le.trans hv'.2
      have hc_base_pos : 0 < 2 * c / p := div_pos (mul_pos two_pos hc_pos) hp0
      have hc_base_le : 2 * c / p ≤ γ ^ (p / 2 - 1) := by
        dsimp [κ] at hc_le
        exact (div_le_iff₀ hp0).mpr (by linarith)
      have hexp_neg : e - 1 ≤ 0 := by
        rw [show e - 1 = (4 - p) / (p - 2) by dsimp [e]; field_simp [hp2_ne]; ring]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hpow_le : γ ^ (2 - p / 2) ≤ (2 * c / p) ^ (e - 1) := by
        have hle := Real.rpow_le_rpow_of_nonpos hc_base_pos hc_base_le hexp_neg
        rw [← Real.rpow_mul hγ.le,
          show (p / 2 - 1) * (e - 1) = 2 - p / 2 by dsimp [e]; field_simp [hp2_ne]; ring] at hle
        simpa [show 2 / p * c = 2 * c / p by ring] using hle
      have hderiv_le : μ ≤ -φ' c := by
        have hcoef : -e * (2 / p) = 4 / (p * (2 - p)) := by
          dsimp [e]; field_simp [hp2_ne, hp0.ne']; ring
        have hpos_coef : 0 ≤ 4 / (p * (2 - p)) :=
          div_nonneg (by norm_num) (mul_nonneg hp0.le (by linarith))
        dsimp [φ', μ]
        rw [show 2 / p * c = 2 * c / p by ring,
          show -(e * (2 * c / p) ^ (e - 1) * (2 / p)) =
            (-e * (2 / p)) * (2 * c / p) ^ (e - 1) by ring, hcoef]
        exact mul_le_mul_of_nonneg_left hpow_le hpos_coef
      have hdiff_eq : φ u - φ v = (-φ' c) * (v - u) := by
        have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
        rw [hslope]; field_simp [hne]; ring
      have hφ_eq : ((2 * u / p) ^ (1 / (p / 2 - 1)) - γ) -
          ((2 * v / p) ^ (1 / (p / 2 - 1)) - γ) = φ u - φ v := by
        dsimp [φ, e]
        rw [show 1 / (p / 2 - 1) = 2 / (p - 2) by field_simp,
          show 2 * u / p = 2 / p * u by ring, show 2 * v / p = 2 / p * v by ring]
        ring
      rw [hφ_eq, hdiff_eq]
      exact mul_le_mul_of_nonneg_right hderiv_le (sub_nonneg.mpr hlt.le)
  exact ⟨hsc, fun ε hε ↦ strongConvexOn_iff_convex.mpr (ConvexOn.subset
    (strongConvexOn_iff_convex.mp hsc) (Ioc_subset_Ioc_left hε) (convex_Ioc ε κ))⟩

/-! ### 5. SCAD (`manuscript.tex:192-203, 744`) -/

/-- Assumption 1, Assumption 3, dual closed forms, and strong convexity for `scadReg`. -/
theorem isConcaveRegularizer_scadReg {α γ : ℝ} (hγ : 0 < γ) (hα : 1 < α) :
    IsConcaveRegularizer (scadReg α γ) ∧ IsDiffConcaveRegularizer (scadReg α γ) ∧
      regKappa (scadReg α γ) = γ ∧
      (∀ x : ℝ, 0 ≤ x → derivWithin (scadReg α γ) (Ici 0) x =
        if x ≤ γ then γ else if x ≤ α * γ then (α * γ - x) / (α - 1) else 0) ∧
      regInvSlopeBarDom (scadReg α γ) = Icc 0 γ ∧
      (∀ w ∈ Icc 0 γ,
        regInvSlope (scadReg α γ) w = (if w < γ then α * γ - (α - 1) * w else 0) ∧
        dualPenaltyScalar (scadReg α γ) w =
          (α - 1) / 2 * w ^ 2 - α * γ * w + (α + 1) / 2 * γ ^ 2) ∧
      StrongConvexOn (Icc 0 γ) (α - 1) (dualPenaltyScalar (scadReg α γ)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hγα : γ < α * γ := by nlinarith
  let d : ℝ → ℝ := fun x ↦ if x ≤ γ then γ else if x ≤ α * γ then (α * γ - x) / (α - 1) else 0
  have hd_nn : ∀ x, 0 ≤ x → 0 ≤ d x := fun x _ ↦ by
    dsimp [d]; split_ifs with h1 h2
    · exact hγ.le
    · exact div_nonneg (sub_nonneg.mpr h2) hα1.le
    · exact le_rfl
  have hd_anti : AntitoneOn d (Ici 0) := fun x _ y _ hxy ↦ by
    by_cases hx1 : x ≤ γ
    · rw [show d x = γ by simp [d, hx1]]; dsimp [d]; split_ifs with hy1 _
      · exact le_rfl
      · exact (div_le_iff₀ hα1).mpr (by have : γ < y := not_le.mp hy1; nlinarith)
      · exact hγ.le
    · have hy1 : ¬ y ≤ γ := fun h ↦ hx1 (hxy.trans h)
      by_cases hx2 : x ≤ α * γ
      · rw [show d x = (α * γ - x) / (α - 1) by simp [d, hx1, hx2]]
        dsimp [d]; simp only [hy1, ↓reduceIte]; split_ifs with hy2
        · exact div_le_div_of_nonneg_right (by linarith) hα1.le
        · exact div_nonneg (by linarith) hα1.le
      · have hy2 : ¬ y ≤ α * γ := fun h ↦ hx2 (hxy.trans h)
        simp [d, hx1, hx2, hy1, hy2]
  let φ₁ : ℝ → ℝ := fun x ↦ γ * x
  let φ₂ : ℝ → ℝ := fun x ↦ (-x ^ 2 + 2 * γ * α * x - γ ^ 2) / (2 * (α - 1))
  let φ₃ : ℝ → ℝ := fun _ ↦ γ ^ 2 * (α + 1) / 2
  have hφ₂_eq_γ : φ₂ γ = φ₁ γ := by dsimp [φ₁, φ₂]; field_simp [hα1.ne']; ring
  have hφ₂_eq_αγ : φ₂ (α * γ) = φ₃ (α * γ) := by dsimp [φ₂, φ₃]; field_simp [hα1.ne']; ring
  have hd_φ₁ : ∀ x, HasDerivAt φ₁ γ x := fun x ↦ by
    simpa [φ₁] using (hasDerivAt_id x).const_mul γ
  have hd_φ₂ : ∀ x, HasDerivAt φ₂ ((α * γ - x) / (α - 1)) x := fun x ↦ by
    have h := ((((hasDerivAt_pow 2 x).neg).add ((hasDerivAt_id x).const_mul (2 * γ * α))).sub_const
      (γ ^ 2)).div_const (2 * (α - 1))
    exact h.congr_deriv (by field_simp [hα1.ne']; ring)
  have hd_φ₃ : ∀ x, HasDerivAt φ₃ 0 x := fun x ↦ hasDerivAt_const x _
  have hagree₁ : EqOn (scadReg α γ) φ₁ (Iic γ) := fun x hx ↦ by
    have hxle : x ≤ γ := hx
    simp [scadReg_def, φ₁, hxle]
  have hagree₂ : EqOn (scadReg α γ) φ₂ (Icc γ (α * γ)) := fun x hx ↦ by
    by_cases hxeq : x = γ
    · subst hxeq; simp [scadReg_def, ← hφ₂_eq_γ, φ₁]
    · have hgt : ¬ x ≤ γ := not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxeq))
      simp [scadReg_def, φ₂, hgt, hx.2]
  have hagree₃ : EqOn (scadReg α γ) φ₃ (Ici (α * γ)) := fun x hx ↦ by
    by_cases hxeq : x = α * γ
    · subst hxeq
      simp only [scadReg_def, hγα.not_ge, ↓reduceIte, le_refl]
      exact hφ₂_eq_αγ
    · have hgt : ¬ x ≤ α * γ := not_le.mpr (lt_of_le_of_ne hx (Ne.symm hxeq))
      have hgt1 : ¬ x ≤ γ := not_le.mpr (hγα.trans (lt_of_le_of_ne hx (Ne.symm hxeq)))
      simp [scadReg_def, φ₃, hgt1, hgt]
  have hdw_at : ∀ x, 0 ≤ x → HasDerivWithinAt (scadReg α γ) (d x) (Ici 0) x := fun x _ ↦ by
    rcases lt_trichotomy x γ with hxlt | hxγ | hxgt
    · have hsub : Iic γ ∈ 𝓝[Ici 0] x := nhdsWithin_le_nhds (Iic_mem_nhds hxlt)
      exact ((hd_φ₁ x).hasDerivWithinAt.congr_of_eventuallyEq
        (Eventually.mono hsub hagree₁) (hagree₁ hxlt.le)).congr_deriv (by simp [d, hxlt.le])
    · rw [hxγ]
      have hL : HasDerivWithinAt (scadReg α γ) γ (Iic γ) γ :=
        (hd_φ₁ γ).hasDerivWithinAt.congr hagree₁ (hagree₁ le_rfl)
      have hR : HasDerivWithinAt (scadReg α γ) γ (Ici γ) γ := by
        have hsub : Icc γ (α * γ) ∈ 𝓝[Ici γ] γ := Icc_mem_nhdsGE hγα
        have hdR : HasDerivWithinAt (scadReg α γ) ((α * γ - γ) / (α - 1)) (Ici γ) γ :=
          (hd_φ₂ γ).hasDerivWithinAt.congr_of_eventuallyEq
            (Eventually.mono hsub fun y hy ↦ hagree₂ hy) (hagree₂ ⟨le_rfl, hγα.le⟩)
        exact hdR.congr_deriv (by field_simp [hα1.ne'])
      have hU := hL.union hR
      rw [Iic_union_Ici] at hU
      exact ((hasDerivWithinAt_univ.mp hU).hasDerivWithinAt (s := Ici 0)).congr_deriv
        (by simp [d])
    · rcases lt_trichotomy x (α * γ) with hxlt2 | hxαγ | hxgt2
      · have hmem : Ioo γ (α * γ) ∈ 𝓝 x := Ioo_mem_nhds hxgt hxlt2
        have h1 : HasDerivAt (scadReg α γ) ((α * γ - x) / (α - 1)) x :=
          (hd_φ₂ x).congr_of_eventuallyEq
            (Eventually.mono hmem fun y hy ↦ hagree₂ ⟨hy.1.le, hy.2.le⟩)
        exact h1.hasDerivWithinAt.congr_deriv (by simp [d, hxgt.not_ge, hxlt2.le])
      · rw [hxαγ]
        have hL : HasDerivWithinAt (scadReg α γ) 0 (Iic (α * γ)) (α * γ) := by
          have hsub : Icc γ (α * γ) ∈ 𝓝[Iic (α * γ)] (α * γ) := Icc_mem_nhdsLE hγα
          have hdL : HasDerivWithinAt (scadReg α γ) ((α * γ - α * γ) / (α - 1))
              (Iic (α * γ)) (α * γ) :=
            (hd_φ₂ (α * γ)).hasDerivWithinAt.congr_of_eventuallyEq
              (Eventually.mono hsub fun y hy ↦ hagree₂ hy) (hagree₂ ⟨hγα.le, le_rfl⟩)
          exact hdL.congr_deriv (by simp)
        have hR : HasDerivWithinAt (scadReg α γ) 0 (Ici (α * γ)) (α * γ) :=
          (hd_φ₃ (α * γ)).hasDerivWithinAt.congr hagree₃ (hagree₃ le_rfl)
        have hU := hL.union hR
        rw [Iic_union_Ici] at hU
        exact ((hasDerivWithinAt_univ.mp hU).hasDerivWithinAt (s := Ici 0)).congr_deriv
          (by simp [d, hγα.not_ge])
      · have hmem : Ioi (α * γ) ∈ 𝓝 x := Ioi_mem_nhds hxgt2
        have h1 : HasDerivAt (scadReg α γ) 0 x :=
          (hd_φ₃ x).congr_of_eventuallyEq (Eventually.mono hmem fun y hy ↦ hagree₃ hy.le)
        exact h1.hasDerivWithinAt.congr_deriv
          (by simp [d, (hγα.trans hxgt2).not_ge, hxgt2.not_ge])
  obtain ⟨hρ, hdiff, hκ0, hdw⟩ := isDiffConcaveRegularizer_of_hasDerivWithinAt
    (by simp [scadReg_def, hγ.le]) hdw_at hd_nn hd_anti
  have hκ : κ_ (scadReg α γ) = γ := by rw [hκ0]; simp [d, hγ.le]
  have hmem_bar : ∀ w ∈ Icc 0 γ,
      w ∈ ∂₊ (scadReg α γ) (if w < γ then α * γ - (α - 1) * w else 0) :=
    fun w hw ↦ by
      split_ifs with hwlt
      · set x := α * γ - (α - 1) * w
        have hx0 : 0 ≤ x := by nlinarith [hw.2]
        have hx1 : ¬ x ≤ γ := by nlinarith
        have hx2 : x ≤ α * γ := by nlinarith [hw.1]
        have hdw_x : w ∈ regSubdiff (scadReg α γ) x := by
          rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hx0, hdw x hx0]
          dsimp [d]
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1 h)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx2))]
          have : (α * γ - x) / (α - 1) = w := by dsimp [x]; field_simp [hα1.ne']; ring
          rw [this, mem_singleton_iff]
        exact (mem_regSubdiff_iff.mp hdw_x).1
      · have hwγ : w = γ := le_antisymm hw.2 (not_lt.mp hwlt)
        have hkm := κ_mem_zero' hρ; rw [hκ] at hkm; rwa [hwγ]
  have hdom : J_ (scadReg α γ) = Ici 0 := Subset.antisymm
    (fun _ ht ↦ (regBeta_nonneg hρ).trans (regInvSlopeDom_subset_Ici_regBeta hρ ht))
    (fun _ ht ↦ regInvSlopeDom_upward hρ
      (mk_dom' (x := α * γ) (by nlinarith) (by
        have h0mem := hmem_bar 0 ⟨le_rfl, hγ.le⟩
        rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hγ h), mul_zero, sub_zero] at h0mem)) ht)
  have hbar : J̄_ (scadReg α γ) = Icc 0 γ := by
    ext; simp [mem_regInvSlopeBarDom_iff, hdom, hκ]
  have hq : ∀ w ∈ Icc 0 γ, q_ (scadReg α γ) w = if w < γ then α * γ - (α - 1) * w else 0 :=
    fun w hw ↦ by
      split_ifs with hwlt
      · refine le_antisymm (regInvSlope_le_of_mem_concaveSubdiffIci (by
          have hwm := hmem_bar w hw
          rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hwlt h)] at hwm)) ?_
        have hq0 : 0 ≤ q_ (scadReg α γ) w :=
          regInvSlope_nonneg (hdom.symm ▸ mem_Ici.mpr hw.1)
        have hqmem := mem_concaveSubdiffIci_regInvSlope hρ (hdom.symm ▸ mem_Ici.mpr hw.1)
        have hdw_q : derivWithin (scadReg α γ) (Ici 0) (q_ (scadReg α γ) w) = w := by
          have hsub : w ∈ regSubdiff (scadReg α γ) (q_ (scadReg α γ) w) :=
            mem_regSubdiff_iff.mpr ⟨hqmem, hw.2.trans_eq hκ.symm⟩
          rw [regSubdiff_eq_singleton_derivWithin hρ hdiff hq0, mem_singleton_iff] at hsub
          exact hsub.symm
        rw [hdw _ hq0] at hdw_q
        dsimp [d] at hdw_q; split_ifs at hdw_q with hq1 hq2
        · linarith
        · have : q_ (scadReg α γ) w = α * γ - (α - 1) * w := by
            field_simp [hα1.ne'] at hdw_q; linarith
          linarith
        · have hw0 : w = 0 := hdw_q.symm
          subst hw0; linarith
      · have hwγ : w = γ := le_antisymm hw.2 (not_lt.mp hwlt)
        rw [hwγ]; exact regInvSlope_eq_zero_of_ge hρ hκ.le
  have hg : ∀ w ∈ Icc 0 γ,
      g_ (scadReg α γ) w = (α - 1) / 2 * w ^ 2 - α * γ * w + (α + 1) / 2 * γ ^ 2 :=
    fun w hw ↦ by
      have heq := eq_mul_add_dualPenaltyScalar_of_mem_concaveSubdiffIci hρ (hmem_bar w hw)
      split_ifs at heq with hwlt
      · set x := α * γ - (α - 1) * w
        have hx1 : ¬ x ≤ γ := by nlinarith
        have hx2 : x ≤ α * γ := by nlinarith [hw.1]
        have hscad : scadReg α γ x = (-x ^ 2 + 2 * γ * α * x - γ ^ 2) / (2 * (α - 1)) := by
          simp [scadReg_def, hx1, hx2]
        rw [hscad] at heq
        have halg : (-x ^ 2 + 2 * γ * α * x - γ ^ 2) / (2 * (α - 1)) - x * w =
            (α - 1) / 2 * w ^ 2 - α * γ * w + (α + 1) / 2 * γ ^ 2 := by
          dsimp [x]; field_simp [hα1.ne']; ring
        linarith
      · have hwγ : w = γ := le_antisymm hw.2 (not_lt.mp hwlt)
        rw [hwγ, dualPenaltyScalar_eq_zero_of_ge hρ hκ.le]; ring
  have hsc : StrongConvexOn (Icc 0 γ) (α - 1) (g_ (scadReg α γ)) := by
    rw [strongConvexOn_iff_convex]
    have hpoly : ConvexOn ℝ (Icc 0 γ)
        (fun w : ℝ ↦ (α - 1) / 2 * w ^ 2 - α * γ * w + (α + 1) / 2 * γ ^ 2 -
          (α - 1) / 2 * ‖w‖ ^ 2) := by
      have heq : (fun w : ℝ ↦ (α - 1) / 2 * w ^ 2 - α * γ * w + (α + 1) / 2 * γ ^ 2 -
            (α - 1) / 2 * ‖w‖ ^ 2) =
          fun w : ℝ ↦ -α * γ * w + (α + 1) / 2 * γ ^ 2 := by
        ext w; simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [heq]
      have hlin : ConvexOn ℝ (Icc 0 γ) ((-α * γ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) :=
        LinearMap.convexOn _ (convex_Icc 0 γ)
      have hsum := hlin.add (convexOn_const ((α + 1) / 2 * γ ^ 2) (convex_Icc 0 γ))
      refine hsum.congr fun w _ ↦ ?_
      simp
    exact hpoly.congr fun w hw ↦ by simp only [hg w hw]
  exact ⟨hρ, hdiff, hκ, hdw, hbar, fun w hw ↦ ⟨hq w hw, hg w hw⟩, hsc⟩

/-! ### 6. Laplace (`manuscript.tex:204, 745`) -/

/-- Assumptions 1--3 and closed-form dual penalty for `laplaceReg`. -/
theorem isConcaveRegularizer_laplaceReg {γ : ℝ} (hγ : 0 < γ) :
    IsConcaveRegularizer (laplaceReg γ) ∧ IsStrictConcaveRegularizer (laplaceReg γ) ∧
      IsDiffConcaveRegularizer (laplaceReg γ) ∧ regKappa (laplaceReg γ) = γ ∧
      regInvSlopeBarDom (laplaceReg γ) = Ioc 0 γ ∧
      (∀ w ∈ Ioc 0 γ, regInvSlope (laplaceReg γ) w = -Real.log (w / γ) / γ ∧
        dualPenaltyScalar (laplaceReg γ) w = 1 + (w / γ) * (Real.log (w / γ) - 1)) := by
  let d : ℝ → ℝ := fun x ↦ γ * Real.exp (-γ * x)
  have hd_at : ∀ x, 0 ≤ x → HasDerivAt (laplaceReg γ) (d x) x := fun x _ ↦
    ((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).const_mul (-γ)).exp)).congr_deriv
      (by simp [d]; ring)
  have hd_sa : StrictAntiOn d (Ici 0) := fun _ _ _ _ hxy ↦
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hγ
  obtain ⟨hρ, hstrict, hdiff, hκ, _, hbar, hfg⟩ := isStrictDiffConcaveRegularizer_of_hasDerivAt
    γ (by simp [laplaceReg_def]) hd_at (fun _ _ ↦ by dsimp [d]; positivity) hd_sa (by simp [d])
    (inv := fun w ↦ -Real.log (w / γ) / γ) fun w hw ↦ by
      have hdiv : 0 < w / γ := div_pos hw.1 hγ
      refine ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos hdiv.le ((div_le_one hγ).mpr hw.2)))
        hγ.le, ?_⟩
      dsimp [d]; rw [show -γ * (-Real.log (w / γ) / γ) = Real.log (w / γ) by field_simp [hγ.ne'],
        Real.exp_log hdiv, mul_div_cancel₀ _ hγ.ne']
  refine ⟨hρ, hstrict, hdiff, hκ, hbar, fun w hw ↦ ⟨(hfg w hw).1, ?_⟩⟩
  have hg := (hfg w hw).2
  rw [laplaceReg_def, show -γ * (-Real.log (w / γ) / γ) = Real.log (w / γ) by field_simp [hγ.ne'],
    Real.exp_log (div_pos hw.1 hγ)] at hg
  linarith [show (-Real.log (w / γ) / γ) * w = -(w / γ) * Real.log (w / γ) by ring]

/-- Modulus-$1/\gamma^2$ strong convexity of $g(w)$ for `laplaceReg` on $(0, \gamma]$. -/
theorem strongConvexOn_dualPenaltyScalar_laplaceReg {γ : ℝ} (hγ : 0 < γ) :
    StrongConvexOn (Ioc 0 γ) (1 / γ ^ 2) (dualPenaltyScalar (laplaceReg γ)) := by
  obtain ⟨hρ, hstrict, _, _, hbar, hform⟩ := isConcaveRegularizer_laplaceReg hγ
  have hSJ : Ioc 0 γ ⊆ J_ (laplaceReg γ) := fun w hw ↦ (mem_regInvSlopeBarDom_iff.mp (hbar ▸ hw)).1
  refine strongConvexOn_dualPenaltyScalar_of_strict hρ hstrict (convex_Ioc 0 γ) hSJ
    fun u hu v hv huv ↦ ?_
  have hu' := interior_subset hu; have hv' := interior_subset hv
  rw [(hform u hu').1, (hform v hv').1]
  have hdiff_log : -Real.log (u / γ) / γ - (-Real.log (v / γ) / γ) = Real.log (v / u) / γ := by
    rw [Real.log_div hv'.1.ne' hu'.1.ne', Real.log_div hv'.1.ne' hγ.ne',
      Real.log_div hu'.1.ne' hγ.ne']
    ring
  have hlog_lb : (v - u) / γ ≤ Real.log (v / u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu'.1 hv'.1)
    rw [Real.log_div hu'.1.ne' hv'.1.ne'] at h1
    have h2 : 1 - u / v ≤ Real.log v - Real.log u := by linarith
    have h3 : (v - u) / v = 1 - u / v := by field_simp [hv'.1.ne']
    have h4 : (v - u) / γ ≤ (v - u) / v :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hv'.1 hv'.2
    rw [Real.log_div hv'.1.ne' hu'.1.ne']; linarith
  rw [hdiff_log, le_div_iff₀ hγ]
  have hgoal : (1 / γ ^ 2) * (v - u) * γ = (v - u) / γ := by field_simp [hγ.ne']
  linarith [hlog_lb]

/-! ### 7. Table 1 and Table 2 Discrepancies (`manuscript.tex:182-206, 735-749`) -/

/-- Table 1 discrepancies (`manuscript.tex:189-191`):
1. Capped $\ell_1$ ($\gamma = 1$): at $x = 1$, $1/2 \in \partial \rho(1)$ ($1/2 \ne 0$), refuting
   the $x \ge 1/\gamma$ branch assigning $\{0\}$.
2. LogDet ($\gamma = 2$): raw $\log(0 + 2) \ne 0$ and its derivative at $0$ is $1/2 \ne 1$.
3. Schatten-$p$ ($p = 1, \gamma = 4$): raw $(0 + 4)^{1/2} = 2 \ne 0$, and with $\lambda = 2$,
   $\frac{p}{2\lambda} (0 + 4)^{p/2 - 1} = 1/8 \ne 1/4$. -/
theorem tableOne_discrepancies :
    ((1 / 2 : ℝ) ∈ regSubdiff (cappedL1Reg 1) 1 ∧ (1 / 2 : ℝ) ≠ 0) ∧
      (Real.log (0 + 2 : ℝ) ≠ 0 ∧
        derivWithin (fun x : ℝ ↦ Real.log (x + 2)) (Ici 0) 0 = 1 / 2 ∧
        derivWithin (logDetReg 2) (Ici 0) 0 = 1) ∧
      ((0 + 4 : ℝ) ^ ((1 : ℝ) / 2) = 2 ∧
        ((1 : ℝ) / (2 * 2)) * (0 + 4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 8 ∧
        derivWithin (schattenPReg 1 4) (Ici 0) 0 = 1 / 4) := by
  obtain ⟨hρ_cap, _, _, hbar_cap, hform_cap⟩ := isConcaveRegularizer_cappedL1Reg one_pos
  have hhalf_bar : (1 / 2 : ℝ) ∈ J̄_ (cappedL1Reg 1) := by rw [hbar_cap]; norm_num
  have hhalf_sub : (1 / 2 : ℝ) ∈ regSubdiff (cappedL1Reg 1) 1 := by
    rw [← eq_mul_add_dualPenaltyScalar_iff hρ_cap zero_le_one hhalf_bar]
    have hg := (hform_cap (1 / 2) (hbar_cap ▸ hhalf_bar)).2
    simp only [cappedL1Reg_def, one_mul, min_self]; linarith
  have hlog_hd : HasDerivAt (fun x : ℝ ↦ Real.log (x + 2)) (1 / 2 : ℝ) 0 := by
    have h := (Real.hasDerivAt_log (by norm_num : (0 : ℝ) + 2 ≠ 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).add_const 2)
    exact h.congr_deriv (by norm_num)
  have hlog_dw : derivWithin (fun x : ℝ ↦ Real.log (x + 2)) (Ici 0) 0 = 1 / 2 :=
    hlog_hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  obtain ⟨_, _, _, _, hdw_ld, _, _⟩ := isConcaveRegularizer_logDetReg two_pos
  have hdw_ld0 : derivWithin (logDetReg 2) (Ici 0) 0 = 1 := by
    rw [hdw_ld 0 le_rfl]; norm_num
  obtain ⟨_, _, _, _, hdw_sp, _, _, _⟩ :=
    isConcaveRegularizer_schattenPReg (by norm_num : (0 : ℝ) < 4) zero_lt_one one_lt_two
  have hr4_pos : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr4_neg : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), hr4_pos]
    norm_num
  have hsp_dw0 : derivWithin (schattenPReg 1 4) (Ici 0) 0 = 1 / 4 := by
    rw [hdw_sp 0 le_rfl, zero_add, hr4_neg]; norm_num
  refine ⟨⟨hhalf_sub, by norm_num⟩, ⟨(Real.log_pos (by norm_num)).ne', hlog_dw, hdw_ld0⟩,
    ⟨by rw [zero_add, hr4_pos], by rw [zero_add, hr4_neg]; norm_num, hsp_dw0⟩⟩

/-- Table 2 discrepancies (`manuscript.tex:741-745`):
1. Capped $\ell_1$ ($\gamma = 1, w = 1$): $g(1) = 0 \ne -1/1$.
2. LogDet ($\gamma = 1, w = 1$): $g(1) = 0 \ne 1 \cdot 1 - 1 \log 1$.
3. Schatten-$p$ ($p = 1, \gamma = 4, w = 1/8$): $g'(1/8) = -12 \ne 3$ and $g(1/8) = 1/2 \ne -15/2$.
4. SCAD ($\alpha = 2, \gamma = 1, w = 1$): $g(1) = 0 \ne -3/2$.
5. Laplace ($\gamma = 1$): at $w = e^{-1}$, $g'(e^{-1}) = -1 \ne 1$; at $w = 1$,
   $g(1) = 0 \ne -1$. -/
theorem tableTwo_discrepancies :
    (dualPenaltyScalar (cappedL1Reg 1) 1 = 0 ∧ -(1 / 1 : ℝ) * 1 = -1) ∧
      (dualPenaltyScalar (logDetReg 1) 1 = 0 ∧ (1 : ℝ) * 1 - 1 * Real.log 1 = 1) ∧
      ((1 / 8 : ℝ) ∈ regInvSlopeBarDom (schattenPReg 1 4) ∧
        deriv (dualPenaltyScalar (schattenPReg 1 4)) (1 / 8) = -12 ∧
        (4 : ℝ) - (1 / 8 / 1 : ℝ) ^ ((1 : ℝ) / (1 - 1)) = 3 ∧
        dualPenaltyScalar (schattenPReg 1 4) (1 / 8) = 1 / 2 ∧
        (4 : ℝ) * (1 / 8) - ((2 - 1 : ℝ) / 1) * (1 / 8 : ℝ) ^ ((1 : ℝ) / (1 - 2)) = -15 / 2) ∧
      (dualPenaltyScalar (scadReg 2 1) 1 = 0 ∧
        ((2 - 1 : ℝ) / 2) * 1 ^ 2 - 2 * 1 * 1 = -3 / 2) ∧
      ((Real.exp 1)⁻¹ ∈ regInvSlopeBarDom (laplaceReg 1) ∧
        deriv (dualPenaltyScalar (laplaceReg 1)) (Real.exp 1)⁻¹ = -1 ∧
        -(1 / 1 : ℝ) * Real.log ((Real.exp 1)⁻¹ / 1) = 1 ∧
        dualPenaltyScalar (laplaceReg 1) 1 = 0 ∧
        ((1 : ℝ) / 1) * (Real.log (1 / 1) - 1) = -1) := by
  obtain ⟨hρ_cap, hκ_cap, _, _, _⟩ := isConcaveRegularizer_cappedL1Reg one_pos
  have hcap1 : g_ (cappedL1Reg 1) 1 = 0 := dualPenaltyScalar_eq_zero_of_ge hρ_cap hκ_cap.le
  obtain ⟨hρ_ld, _, _, hκ_ld, _, _, _⟩ := isConcaveRegularizer_logDetReg one_pos
  have hld1 : g_ (logDetReg 1) 1 = 0 := dualPenaltyScalar_eq_zero_of_ge hρ_ld hκ_ld.le
  obtain ⟨hρ_sp, hstrict_sp, _, hκ_sp, _, hbar_sp, hq_sp, _⟩ :=
    isConcaveRegularizer_schattenPReg (by norm_num : (0 : ℝ) < 4) zero_lt_one one_lt_two
  have hr4_neg : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 2 := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hκ_sp_eq : (1 / 2 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 4 := by rw [hr4_neg]; norm_num
  have h18_mem : (1 / 8 : ℝ) ∈ Ioc 0 ((1 / 2 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 2 - 1)) := by
    rw [hκ_sp_eq]; norm_num
  have h18_bar : (1 / 8 : ℝ) ∈ J̄_ (schattenPReg 1 4) := by rw [hbar_sp]; exact h18_mem
  have hq18 : q_ (schattenPReg 1 4) (1 / 8) = 12 := by
    rw [hq_sp (1 / 8) h18_mem,
      show (2 * (1 / 8 : ℝ) / 1) = (4 : ℝ)⁻¹ by norm_num,
      show (1 : ℝ) / (1 / 2 - 1) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
    norm_num
  have hd_sp : deriv (g_ (schattenPReg 1 4)) (1 / 8) = -12 := by
    rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ_sp hstrict_sp
      (mem_regInvSlopeBarDom_iff.mp h18_bar).1).deriv, hq18]
  have hg_sp : g_ (schattenPReg 1 4) (1 / 8) = 1 / 2 := by
    rw [dualPenaltyScalar_schattenPReg (by norm_num) zero_lt_one one_lt_two h18_mem,
      show (2 * (1 / 8 : ℝ) / 1) = (4 : ℝ)⁻¹ by norm_num,
      show (1 : ℝ) / (1 - 2) = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_one, inv_inv, show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hprint_sp_g : (4 : ℝ) * (1 / 8) - ((2 - 1 : ℝ) / 1) * (1 / 8 : ℝ) ^ ((1 : ℝ) / (1 - 2)) =
      -15 / 2 := by
    rw [show (1 : ℝ) / (1 - 2) = -(1 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_one]; norm_num
  obtain ⟨hρ_scad, _, hκ_scad, _, _, _, _⟩ := isConcaveRegularizer_scadReg one_pos one_lt_two
  have hscad1 : g_ (scadReg 2 1) 1 = 0 := dualPenaltyScalar_eq_zero_of_ge hρ_scad hκ_scad.le
  obtain ⟨hρ_lap, hstrict_lap, _, hκ_lap, hbar_lap, hform_lap⟩ :=
    isConcaveRegularizer_laplaceReg one_pos
  have hexp_mem : (Real.exp 1)⁻¹ ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (Real.exp_pos 1), inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)⟩
  have hexp_bar : (Real.exp 1)⁻¹ ∈ J̄_ (laplaceReg 1) := by rw [hbar_lap]; exact hexp_mem
  have hd_lap : deriv (g_ (laplaceReg 1)) (Real.exp 1)⁻¹ = -1 := by
    rw [(hasDerivAt_dualPenaltyScalar_of_strict hρ_lap hstrict_lap
      (mem_regInvSlopeBarDom_iff.mp hexp_bar).1).deriv, (hform_lap _ hexp_mem).1,
      div_one, div_one, Real.log_inv, Real.log_exp]
    ring
  have hlap1 : g_ (laplaceReg 1) 1 = 0 := dualPenaltyScalar_eq_zero_of_ge hρ_lap hκ_lap.le
  refine ⟨⟨hcap1, by norm_num⟩, ⟨hld1, by simp⟩,
    ⟨h18_bar, hd_sp, by norm_num, hg_sp, hprint_sp_g⟩, ⟨hscad1, by norm_num⟩,
    ⟨hexp_bar, hd_lap, by simp, hlap1, by simp⟩⟩

end Papers.arxiv_2006_07702
