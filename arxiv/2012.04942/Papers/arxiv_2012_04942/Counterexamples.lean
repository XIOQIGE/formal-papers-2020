module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Correa, A. Hantoute, M. A. López,
   "Alternative representations of the normal cone to the domain of supremum functions and
   subdifferential calculus", arXiv:2012.04942v1, https://arxiv.org/abs/2012.04942v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2012_04942.FiniteSections
public import Papers.arxiv_2012_04942.NormalCone
public import Papers.arxiv_2012_04942.Subdifferential
public import Papers.arxiv_2012_04942.SubdifferentialCorollaries
public import Papers.arxiv_2012_04942.SemiInfiniteOpt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Model (`arXiv:2012.04942v1`)

Provides compiling genuine-carrier counterexamples for the compiled source discrepancies in
`arXiv:2012.04942v1` (Section 2 Lemma 2, Section 3 Corollary 7, and Section 4 Corollary 17 /
Remark 3) together with an explicit infinite-dimensional Hilbert sequence space ($\ell^2$) and
compact interval index ($[0, 1]$) non-vacuity model jointly satisfying the standing hypotheses
of the normal-cone, subdifferential, and semi-infinite optimization theorems under standard Lean
axioms.

## Source correspondence

* Lemma 2 (eq. (18), `main.tex` L528): `lemma2_literal_Ak_counterexample` refuting the literal
  $\bigcup_{i=1,\ldots,k} A_k$ index typo on $\mathbb{R}$.
* Corollary 7 (eq. (29), `main.tex` L973):
  `corollary7_literal_Ioo_on_epsActiveSet_counterexample` refuting the literal strict inequality
  $\varepsilon_t < 1$ on $T_\varepsilon(x)$.
* Section 4, Corollary 17 & Remark 3 (`main.tex` L1942, L1969, L2044):
  `corollary17_empty_active_counterexample`, `corollary17_empty_inactive_counterexample`, and
  `corollary17_slater_zero_multiplier_counterexample` refuting $T(\bar{x}) \neq \emptyset$,
  $m \ge 1$, $n \ge 1$, and $\lambda_0 > 0$ for an arbitrary KKT tuple under Slater.
* Non-vacuity (`HilbSeq`, `hilbFamily`, `hilbMinFamily`, `hilbOptObj`, `hilbOptConstraint`):
  joint inhabitation on $\ell^2(\mathbb{N}, \mathbb{R})$ indexed by $[0, 1]$, instantiating
  `hilbFamily_joint_normalCone_and_sections`, `hilbFamily_joint_subdifferential`,
  `hilbMinFamily_joint_t1`, and `hilbOpt_joint_kkt`.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology VariationalAnalysis
open scoped Pointwise

/-! ### 1. Genuine-Carrier Counterexamples for Compiled Source Discrepancies -/

section DiscrepancyCounterexamples
private lemma isGammaZero_coe_real {φ : ℝ → ℝ}
    (hconv : ∀ x₁ x₂ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a * x₁ + b * x₂) ≤ a * φ x₁ + b * φ x₂)
    (hcont : Continuous φ) : IsGammaZero (fun x : ℝ ↦ (φ x : EReal)) := by
  refine isGammaZero_iff.mpr ⟨⟨0, mem_effDom_iff.mpr (EReal.coe_lt_top _)⟩,
    fun _ ↦ EReal.coe_ne_bot _, ?_, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  have hc := hconv x₁ x₂ a b ha hb hab
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Counterexample on $\mathbb{R}$ showing that replacing the finite Minkowski sum
$\sum_{i=1}^k A_i$ by the literal index-typo union $\bigcup_{i=1,\dots,k} A_k$ fails for
recession cones of closed convex hulls: taking $A = \{0\}$, $A_1 = [0, +\infty)$, and
$A_2 = \{0\}$ makes all sets nonempty, closed, and convex, while the literal left-hand side has
recession cone $\{0\}$ and the right-hand side has recession cone $[0, +\infty)$. -/
theorem lemma2_literal_Ak_counterexample :
    let A : Set ℝ := {(0 : ℝ)}
    let B : Fin 2 → Set ℝ := ![Set.Ici (0 : ℝ), {(0 : ℝ)}]
    A.Nonempty ∧ (∀ i : Fin 2, (B i).Nonempty) ∧
      Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ ⋃ _ : Fin 2, B ⟨1, by omega⟩)) ≠
        Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ ∑ i : Fin 2, B i)) := by
  intro A B
  have hB : ∀ i : Fin 2, (B i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨0, Set.mem_Ici.mpr le_rfl⟩
    · exact ⟨0, mem_singleton 0⟩
  refine ⟨⟨0, mem_singleton 0⟩, hB, fun heq ↦ ?_⟩
  have hL : closedConvexHull ℝ (A ∪ ⋃ _ : Fin 2, B ⟨1, by omega⟩) = {(0 : ℝ)} := by
    have hu : A ∪ ⋃ _ : Fin 2, B ⟨1, by omega⟩ = {(0 : ℝ)} := by
      ext x; simp [A, B, Matrix.cons_val_one]
    rw [hu]
    exact (closedConvexHull_min Subset.rfl (convex_singleton 0) isClosed_singleton).antisymm
      subset_closedConvexHull
  have hR : closedConvexHull ℝ (A ∪ ∑ i : Fin 2, B i) = Set.Ici (0 : ℝ) := by
    have hsum : ∑ i : Fin 2, B i = Set.Ici (0 : ℝ) := by
      rw [Fin.sum_univ_two]
      ext x; simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_add, Set.mem_Ici,
        mem_singleton_iff]
      exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by linarith, fun hx ↦ ⟨x, hx, 0, rfl, add_zero x⟩⟩
    have hu : A ∪ ∑ i : Fin 2, B i = Set.Ici (0 : ℝ) := by
      rw [hsum]; ext x; simp [A]
    rw [hu]
    exact (closedConvexHull_min Subset.rfl (convex_Ici 0) isClosed_Ici).antisymm
      subset_closedConvexHull
  have hmemR : (1 : ℝ) ∈ Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ ∑ i : Fin 2, B i)) := by
    rw [hR, Set.mem_recessionCone]
    intro x hx t ht; exact add_nonneg hx (mul_nonneg ht zero_le_one)
  have hmemL :
      (1 : ℝ) ∈ Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ ⋃ _ : Fin 2, B ⟨1, by omega⟩)) :=
    heq ▸ hmemR
  rw [hL, Set.mem_recessionCone] at hmemL
  have hbad := hmemL 0 (mem_singleton 0) 1 zero_le_one
  simp at hbad

/-- Counterexample on $X = \mathbb{R}$, $T = \mathrm{Bool}$ satisfying `IsCompactUscFamily` and
$\Gamma_0(\mathbb{R})$ showing that the strict inequality $0 < \varepsilon_t < 1$ fails on
$T_\varepsilon(x)$ because `cp1Weight` equals $1$ on $T_\varepsilon(x)$. -/
theorem corollary7_literal_Ioo_on_epsActiveSet_counterexample :
    let F : Bool → ℝ → EReal := fun t x ↦ if t then ((x - 2 : ℝ) : EReal) else (x : EReal)
    IsCompactUscFamily F ∧ (∀ t : Bool, IsGammaZero (F t)) ∧
      (0 : ℝ) ∈ effDom (supFun F) ∧ false ∈ epsActiveSet F 1 0 ∧
      ¬ (0 < cp1Weight F 1 0 false ∧ cp1Weight F 1 0 false < 1) := by
  intro F
  have husc : ∀ z : ℝ, UpperSemicontinuous (fun t : Bool ↦ F t z) := fun _ ↦
    continuous_of_discreteTopology.upperSemicontinuous
  have hF : ∀ t : Bool, IsGammaZero (F t) := fun t ↦ by
    cases t
    · exact isGammaZero_coe_real (fun _ _ _ _ _ _ _ ↦ le_rfl) continuous_id
    · exact isGammaZero_coe_real (fun _ _ _ _ _ _ hab ↦ by linarith)
        (continuous_id.sub continuous_const)
  have hsup0 : supFun F 0 = (0 : EReal) := by
    rw [supFun_apply]; refine le_antisymm (iSup_le fun t ↦ ?_) ?_
    · cases t <;> simp [F]
    · exact le_iSup_of_le false (by simp [F])
  have hact : false ∈ epsActiveSet F 1 0 := by
    rw [mem_epsActiveSet_iff, hsup0]
    change (0 : EReal) - (1 : EReal) ≤ (0 : EReal)
    rw [← EReal.coe_zero, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    norm_num
  have hw : cp1Weight F 1 0 false = 1 := cp1Weight_of_mem hact
  refine ⟨isCompactUscFamily_iff.mpr ⟨inferInstance, inferInstance, husc⟩, hF, ?_, hact,
    fun ⟨_, hlt⟩ ↦ by linarith⟩
  rw [mem_effDom_iff, hsup0]; exact EReal.coe_lt_top 0

/-- Counterexample on $X = \mathbb{R}$, $T = \mathrm{Unit}$ satisfying the semi-infinite convex
optimization hypotheses together with the Slater condition, while the active constraint set at
$\bar{x} = 0$ is empty, showing that neither $T(\bar{x}) \neq \emptyset$ nor $m \ge 1$ holds in
general even under Slater. -/
theorem corollary17_empty_active_counterexample :
    let g : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let F : Unit → ℝ → EReal := fun _ x ↦ ((x - 1 : ℝ) : EReal)
    IsCompactUscFamily F ∧ IsGammaZero g ∧ (∀ t : Unit, IsGammaZero (F t)) ∧
      (0 : ℝ) ∈ effDom g ∧ (∀ t : Unit, F t 0 ≤ 0) ∧
      (∀ z : ℝ, (∀ t : Unit, F t z ≤ 0) → g 0 ≤ g z) ∧
      (∃ x₀ : ℝ, ∀ t : Unit, F t x₀ < 0) ∧ activeConstraintSet F 0 = ∅ := by
  intro g F
  refine ⟨isCompactUscFamily_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦
      continuous_const.upperSemicontinuous⟩, ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_, fun z _ ↦ ?_,
      ⟨0, fun _ ↦ ?_⟩, ?_⟩
  · exact isGammaZero_coe_real (fun x₁ x₂ a b ha hb hab ↦ by
      rw [← one_mul (a * x₁ ^ 2 + b * x₂ ^ 2), ← hab]
      nlinarith [sq_nonneg (x₁ - x₂), mul_nonneg ha hb]) (continuous_id.pow 2)
  · exact isGammaZero_coe_real (fun _ _ _ _ _ _ hab ↦ by linarith)
      (continuous_id.sub continuous_const)
  · exact mem_effDom_iff.mpr (EReal.coe_lt_top _)
  · simp only [F, zero_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  · simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, EReal.coe_zero,
      EReal.coe_nonneg]
    positivity
  · simp only [F, zero_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  · ext t; simp only [mem_activeConstraintSet_iff, Set.mem_empty_iff_false, iff_false]
    change ((0 - 1 : ℝ) : EReal) ≠ (0 : EReal)
    rw [← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]; norm_num

/-- Counterexample on $X = \mathbb{R}$, $T = \mathrm{Unit}$ satisfying the semi-infinite convex
optimization hypotheses together with the Slater condition, while the inactive constraint set at
$\bar{x} = 0$ is empty, showing that $n \ge 1$ can fail even under Slater. -/
theorem corollary17_empty_inactive_counterexample :
    let g : ℝ → EReal := fun x ↦ (x : EReal)
    let F : Unit → ℝ → EReal := fun _ x ↦ ((-x : ℝ) : EReal)
    IsCompactUscFamily F ∧ IsGammaZero g ∧ (∀ t : Unit, IsGammaZero (F t)) ∧
      (0 : ℝ) ∈ effDom g ∧ (∀ t : Unit, F t 0 ≤ 0) ∧
      (∀ z : ℝ, (∀ t : Unit, F t z ≤ 0) → g 0 ≤ g z) ∧
      (∃ x₀ : ℝ, ∀ t : Unit, F t x₀ < 0) ∧
      Set.univ \ activeConstraintSet F 0 = ∅ := by
  intro g F
  refine ⟨isCompactUscFamily_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦
      continuous_const.upperSemicontinuous⟩, ?_, fun _ ↦ ?_, ?_, fun _ ↦ ?_, fun z hz ↦ ?_,
      ⟨1, fun _ ↦ ?_⟩, ?_⟩
  · exact isGammaZero_coe_real (fun _ _ _ _ _ _ _ ↦ le_rfl) continuous_id
  · exact isGammaZero_coe_real (fun _ _ _ _ _ _ _ ↦ by linarith) continuous_neg
  · exact mem_effDom_iff.mpr (EReal.coe_lt_top _)
  · simp [F]
  · have hz0 := hz ()
    simp only [F, g, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz0 ⊢; linarith
  · simp only [F, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  · ext t; simp [F]

/-- Counterexample on $X = \mathbb{R}$, $T = \mathrm{Bool}$ satisfying all standing hypotheses,
nonemptiness of both the active and inactive constraint sets, and the Slater condition at
$\bar{x} = 0$, while for every $\varepsilon > 0$ and weak-* neighborhood $U$ of $0$ there exists a
valid approximate KKT tuple with $\lambda_0 = 0$, showing that Slater guarantees the existence of
some tuple with $\lambda_0 > 0$ rather than positivity of $\lambda_0$ for every KKT tuple. -/
theorem corollary17_slater_zero_multiplier_counterexample :
    let g : ℝ → EReal := fun x ↦ ((-x : ℝ) : EReal)
    let F : Bool → ℝ → EReal := fun t x ↦ if t then (x : EReal) else ((-x - 1 : ℝ) : EReal)
    let ρ : Bool → ℝ := fun _ ↦ 1
    IsCompactUscFamily F ∧ IsGammaZero g ∧ (∀ t : Bool, IsGammaZero (F t)) ∧
      (0 : ℝ) ∈ effDom g ∧ (∀ t : Bool, F t 0 ≤ 0) ∧
      (∀ z : ℝ, (∀ t : Bool, F t z ≤ 0) → g 0 ≤ g z) ∧
      (activeConstraintSet F 0).Nonempty ∧ (Set.univ \ activeConstraintSet F 0).Nonempty ∧
      (∃ x₀ : ℝ, ∀ t : Bool, F t x₀ < 0) ∧
      (∀ t ∈ Set.univ \ activeConstraintSet F 0, 0 < ρ t ∧ ρ t ≤ 1) ∧
      ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F 0, erealScale (ρ t) (F t) 0 ∧
      ∀ ε ∈ Set.Ioi (0 : ℝ), ∀ U ∈ 𝓝 (0 : WeakDual ℝ ℝ),
        ∃ (m n : ℕ) (tAct : Fin m → Bool) (tInact : Fin n → Bool)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
          (∀ i, tAct i ∈ activeConstraintSet F 0) ∧
          (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F 0) ∧
          lam0 = 0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
          lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
          (0 : WeakDual ℝ ℝ) ∈
            lam0 • epsSubdiff g ε 0 +
              (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε 0) +
              (∑ j : Fin n, (ε * lamInact j) •
                epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε 0) + U := by
  intro g F ρ
  have hSH : IsCompactUscFamily F := isCompactUscFamily_iff.mpr
    ⟨inferInstance, inferInstance, fun _ ↦ continuous_of_discreteTopology.upperSemicontinuous⟩
  have hg : IsGammaZero g := isGammaZero_coe_real (fun _ _ _ _ _ _ _ ↦ by linarith) continuous_neg
  have hF : ∀ t : Bool, IsGammaZero (F t) := fun t ↦ by
    cases t
    · exact isGammaZero_coe_real (fun _ _ _ _ _ _ hab ↦ by linarith)
        (continuous_neg.sub continuous_const)
    · exact isGammaZero_coe_real (fun _ _ _ _ _ _ _ ↦ le_rfl) continuous_id
  have hact_true : true ∈ activeConstraintSet F 0 := by simp [F]
  have hinact_false : false ∈ Set.univ \ activeConstraintSet F 0 := ⟨mem_univ _, by
    rw [mem_activeConstraintSet_iff]; change ((-0 - 1 : ℝ) : EReal) ≠ (0 : EReal)
    rw [← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]; norm_num⟩
  refine ⟨hSH, hg, hF, mem_effDom_iff.mpr (EReal.coe_lt_top _), fun t ↦ ?_, fun z hz ↦ ?_,
    ⟨true, hact_true⟩, ⟨false, hinact_false⟩, ⟨(-1 / 2 : ℝ), fun t ↦ ?_⟩,
    fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩, ?_, fun ε hε U hU ↦ ?_⟩
  · cases t
    · change ((-0 - 1 : ℝ) : EReal) ≤ (0 : EReal)
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
    · simp [F]
  · have hzt := hz true
    simp only [F, g, ↓reduceIte, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hzt ⊢; linarith
  · cases t <;> simp only [F, Bool.false_eq_true, ↓reduceIte, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff] <;> norm_num
  · refine lt_of_lt_of_le (EReal.bot_lt_coe (-2)) (le_iInf fun t ↦ le_iInf fun _ ↦ ?_)
    rw [show ρ t = 1 from rfl, erealScale_one]
    cases t <;> simp only [F, Bool.false_eq_true, ↓reduceIte, neg_zero, zero_sub,
      EReal.coe_le_coe_iff] <;> norm_num
  · have hε_pos : 0 < ε := mem_Ioi.mp hε
    let idStar : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
    have hid_act : idStar ∈ epsSubdiff (F true) ε 0 := by
      rw [mem_epsSubdiff_iff]; refine ⟨EReal.coe_ne_bot 0, mem_effDom_iff.mpr
        (EReal.coe_lt_top 0), fun y ↦ ?_⟩
      simp only [F, ↓reduceIte, sub_zero]
      change (0 : EReal) + ((y - ε : ℝ) : EReal) ≤ (y : EReal)
      rw [zero_add, EReal.coe_le_coe_iff]; linarith
    have hneg_inact : -idStar ∈ epsSubdiff (erealScale (ρ false) (F false)) ε 0 := by
      rw [show ρ false = 1 from rfl, erealScale_one, mem_epsSubdiff_iff]
      refine ⟨EReal.coe_ne_bot _, mem_effDom_iff.mpr (EReal.coe_lt_top _), fun y ↦ ?_⟩
      simp only [F, Bool.false_eq_true, ↓reduceIte, neg_zero, zero_sub, sub_zero]
      change ((-1 : ℝ) : EReal) + ((-y - ε : ℝ) : EReal) ≤ ((-y - 1 : ℝ) : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    have hneg_g : -idStar ∈ epsSubdiff g ε 0 := by
      rw [mem_epsSubdiff_iff]; refine ⟨EReal.coe_ne_bot _, mem_effDom_iff.mpr
        (EReal.coe_lt_top _), fun y ↦ ?_⟩
      simp only [g, neg_zero, sub_zero]
      change (0 : EReal) + ((-y - ε : ℝ) : EReal) ≤ ((-y : ℝ) : EReal)
      rw [zero_add, EReal.coe_le_coe_iff]; linarith
    refine ⟨1, 1, fun _ ↦ true, fun _ ↦ false, 0, fun _ ↦ ε / (1 + ε), fun _ ↦ 1 / (1 + ε),
      fun _ ↦ hact_true, fun _ ↦ hinact_false, rfl, fun _ ↦ div_nonneg hε_pos.le (by linarith),
      fun _ ↦ div_nonneg zero_le_one (by linarith), ?_, ?_⟩
    · simp only [Fin.sum_univ_one, zero_add]; field_simp [(by linarith : 1 + ε ≠ 0)]; ring
    · have h0_g : (0 : WeakDual ℝ ℝ) ∈ (0 : ℝ) • epsSubdiff g ε 0 :=
        ⟨-idStar, hneg_g, zero_smul ℝ _⟩
      have h_act : (ε / (1 + ε)) • idStar ∈
          ∑ i : Fin 1, (ε / (1 + ε)) • epsSubdiff (F true) ε 0 := by
        rw [Fin.sum_univ_one]; exact ⟨idStar, hid_act, rfl⟩
      have h_inact : (ε * (1 / (1 + ε))) • (-idStar) ∈ ∑ j : Fin 1,
          (ε * (1 / (1 + ε))) • epsSubdiff (erealScale (ρ false) (F false)) ε 0 := by
        rw [Fin.sum_univ_one]; exact ⟨-idStar, hneg_inact, rfl⟩
      have hsum0 : (0 : WeakDual ℝ ℝ) + (ε / (1 + ε)) • idStar +
          (ε * (1 / (1 + ε))) • (-idStar) + 0 = 0 := by
        rw [zero_add, add_zero, smul_neg, show ε * (1 / (1 + ε)) = ε / (1 + ε) by ring,
          add_neg_cancel]
      rw [← hsum0]
      exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h0_g h_act) h_inact)
        (mem_of_mem_nhds hU)
end DiscrepancyCounterexamples

/-! ### 2. Infinite-Dimensional Hilbert Sequence Space (`ℓ²`) Non-Vacuity Model -/

section HilbertModel
/-- Canonical real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ as the
infinite-dimensional separated locally convex space for intended-domain non-vacuity checks. -/
abbrev HilbSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Proof that `HilbSeq` is genuinely infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_hilbSeq : ¬ FiniteDimensional ℝ HilbSeq := by
  intro hfin
  let b : Fin (Module.finrank ℝ HilbSeq + 1) → HilbSeq :=
    fun i ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) 1
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h1 := congrArg (fun f : HilbSeq ↦ (f : ℕ → ℝ) (i : ℕ)) hg
    simp only [b, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne (Fin.val_ne_of_ne hj.symm), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one] at h1
    exact h1
  have hle := hli.fintype_card_le_finrank; simp at hle

/-- Coordinate continuous linear projection on `HilbSeq`. -/
private def hilbCoord (n : ℕ) : HilbSeq →L[ℝ] ℝ where
  toFun x := (x : ℕ → ℝ) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hlip : LipschitzWith 1 (fun x : HilbSeq ↦ (x : ℕ → ℝ) n) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hle := lp.norm_apply_le_norm (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) (x - y) n
      simpa [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hle
    exact hlip.continuous

private lemma hilbCoord_apply (n : ℕ) (x : HilbSeq) : hilbCoord n x = (x : ℕ → ℝ) n := rfl

/-- Closed convex domain slice $\{x \in \ell^2 : x_1 \ge 0\}$. -/
def hilbHalfspace : Set HilbSeq := {x : HilbSeq | 0 ≤ (x : ℕ → ℝ) 1}

theorem hilbHalfspace_nonempty : hilbHalfspace.Nonempty := ⟨0, by simp [hilbHalfspace]⟩

theorem hilbHalfspace_convex : Convex ℝ hilbHalfspace := by
  intro x hx y hy a b ha hb _
  change 0 ≤ a * (x : ℕ → ℝ) 1 + b * (y : ℕ → ℝ) 1
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem hilbHalfspace_isClosed : IsClosed hilbHalfspace :=
  isClosed_Ici.preimage (hilbCoord 1).continuous

private lemma hilbHalfspace_shifted_isCompactUscFamily (φ : HilbSeq → ℝ) :
    IsCompactUscFamily (fun (t : Set.Icc (0 : ℝ) 1) (x : HilbSeq) ↦
      ((φ x - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x) := by
  refine isCompactUscFamily_iff.mpr ⟨inferInstance, inferInstance, fun z ↦ ?_⟩
  by_cases hz : z ∈ hilbHalfspace
  · have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        ((φ z - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace z) := by
      simp only [VariationalAnalysis.charIndicator_of_mem hz, add_zero]
      exact continuous_coe_real_ereal.comp (continuous_const.sub continuous_subtype_val)
    exact hcont.upperSemicontinuous
  · have htop : (fun t : Set.Icc (0 : ℝ) 1 ↦
        ((φ z - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace z) =
        fun _ ↦ ⊤ := by
      ext t; simp only [VariationalAnalysis.charIndicator_of_notMem hz]
      exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
    rw [htop]; exact continuous_const.upperSemicontinuous

private lemma hilbHalfspace_shifted_isGammaZero {φ : HilbSeq → ℝ}
    (hconv : ∀ x₁ x₂ : HilbSeq, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a • x₁ + b • x₂) ≤ a * φ x₁ + b * φ x₂)
    (hcont : Continuous φ) (t : Set.Icc (0 : ℝ) 1) :
    IsGammaZero (fun x : HilbSeq ↦ ((φ x - (t : ℝ) : ℝ) : EReal) +
      VariationalAnalysis.charIndicator hilbHalfspace x) := by
  have h0_mem : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  have hne_bot : ∀ z : HilbSeq, ((φ z - (t : ℝ) : ℝ) : EReal) +
      VariationalAnalysis.charIndicator hilbHalfspace z ≠ ⊥ := fun z ↦ by
    by_cases hz : z ∈ hilbHalfspace
    · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero]; exact EReal.coe_ne_bot _
    · rw [VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact top_ne_bot
  refine isGammaZero_iff.mpr ⟨⟨0, by
    rw [mem_effDom_iff, VariationalAnalysis.charIndicator_of_mem h0_mem, add_zero]
    exact EReal.coe_lt_top _⟩, hne_bot, ?_, ?_⟩
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at h₁ h₂ ⊢
    have hx₁ : x₁ ∈ hilbHalfspace := by_contra fun h ↦ not_le_of_gt (EReal.coe_lt_top _)
      (by rwa [VariationalAnalysis.charIndicator_of_notMem h,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h₁)
    have hx₂ : x₂ ∈ hilbHalfspace := by_contra fun h ↦ not_le_of_gt (EReal.coe_lt_top _)
      (by rwa [VariationalAnalysis.charIndicator_of_notMem h,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h₂)
    have hcomb := hilbHalfspace_convex hx₁ hx₂ ha hb hab
    rw [VariationalAnalysis.charIndicator_of_mem hx₁, add_zero, EReal.coe_le_coe_iff] at h₁
    rw [VariationalAnalysis.charIndicator_of_mem hx₂, add_zero, EReal.coe_le_coe_iff] at h₂
    rw [VariationalAnalysis.charIndicator_of_mem hcomb, add_zero, EReal.coe_le_coe_iff]
    have hc := hconv x₁ x₂ a b ha hb hab
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
      show (a + b) * (t : ℝ) = (t : ℝ) by rw [hab, one_mul]]
  · refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ ?_
    induction a with
    | bot =>
      convert isOpen_univ; ext z
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, bot_lt_iff_ne_bot]; exact hne_bot z
    | top => convert isOpen_empty; ext z; simp
    | coe r =>
      have heq : ((fun x : HilbSeq ↦ ((φ x - (t : ℝ) : ℝ) : EReal) +
          VariationalAnalysis.charIndicator hilbHalfspace x) ⁻¹' Ioi (r : EReal)) =
          hilbHalfspaceᶜ ∪ {z : HilbSeq | r + (t : ℝ) < φ z} := by
        ext z; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_ofPred_eq]
        by_cases hz : z ∈ hilbHalfspace
        · simp only [hz, not_true_eq_false, false_or, VariationalAnalysis.charIndicator_of_mem hz,
            add_zero, EReal.coe_lt_coe_iff]; constructor <;> intro h <;> linarith
        · simp only [hz, not_false_eq_true, VariationalAnalysis.charIndicator_of_notMem hz,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_lt_top, true_or]
      rw [heq]; exact hilbHalfspace_isClosed.isOpen_compl.union (isOpen_Ioi.preimage hcont)

private lemma hilbHalfspace_shifted_supFun_eq (φ : HilbSeq → ℝ) (x : HilbSeq) :
    supFun (fun (t : Set.Icc (0 : ℝ) 1) (y : HilbSeq) ↦
        ((φ y - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace y) x =
      ((φ x : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x := by
  rw [supFun_apply]; refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · by_cases hx : x ∈ hilbHalfspace
    · simp only [VariationalAnalysis.charIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
      linarith [show (0 : ℝ) ≤ (t : ℝ) from t.2.1]
    · rw [VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · exact le_iSup_of_le ⟨0, by norm_num⟩ (by simp)

/-- Compact interval index family on `HilbSeq`:
$F_t(x) = x_0 - t + \mathrm{I}_{\{y_1 \ge 0\}}(x)$ for $t \in [0, 1]$, giving an uncountable
compact Hausdorff index space, proper domain boundary at $x = 0$, active index $t = 0$, and
nonempty inactive indices $(0, 1]$. -/
def hilbFamily (t : Set.Icc (0 : ℝ) 1) (x : HilbSeq) : EReal :=
  (((x : ℕ → ℝ) 0 - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x

theorem hilbFamily_isCompactUscFamily : IsCompactUscFamily hilbFamily :=
  hilbHalfspace_shifted_isCompactUscFamily (fun x : HilbSeq ↦ (x : ℕ → ℝ) 0)

theorem hilbFamily_isGammaZero (t : Set.Icc (0 : ℝ) 1) : IsGammaZero (hilbFamily t) :=
  hilbHalfspace_shifted_isGammaZero (fun _ _ _ _ _ _ _ ↦ le_rfl) (hilbCoord 0).continuous t

theorem hilbFamily_supFun_eq (x : HilbSeq) :
    supFun hilbFamily x =
      (((x : ℕ → ℝ) 0 : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x :=
  hilbHalfspace_shifted_supFun_eq (fun y : HilbSeq ↦ (y : ℕ → ℝ) 0) x

private lemma hilbFamily_zero_mem_effDom : (0 : HilbSeq) ∈ effDom (supFun hilbFamily) := by
  have h0 : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  rw [mem_effDom_iff, hilbFamily_supFun_eq, VariationalAnalysis.charIndicator_of_mem h0]; simp

private lemma hilbFamily_bddBelow_zero : ⊥ < ⨅ t : Set.Icc (0 : ℝ) 1, hilbFamily t 0 := by
  have h0 : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  refine lt_of_lt_of_le (EReal.bot_lt_coe (-1)) (le_iInf fun t ↦ ?_)
  simp only [hilbFamily, VariationalAnalysis.charIndicator_of_mem h0, lp.coeFn_zero,
    Pi.zero_apply, zero_sub, add_zero, EReal.coe_le_coe_iff]
  linarith [show (t : ℝ) ≤ 1 from t.2.2]

theorem hilbFamily_joint_normalCone_and_sections :
    (0 : HilbSeq) ∈ effDom (supFun hilbFamily) ∧
      (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ activeSet hilbFamily 0 ∧
      (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ Set.univ \ activeSet hilbFamily 0 ∧
      normalCone (effDom (supFun hilbFamily)) 0 =
        (Set.recessionCone ℝ (closedConvexHull ℝ (⋃ t : Set.Icc (0 : ℝ) 1,
          epsSubdiff (hilbFamily t) 1 0)) : Set (WeakDual ℝ HilbSeq)) ∧
      subdiff (supFun hilbFamily) 0 =
        ⋂ L ∈ finDimSubspacesThrough (0 : HilbSeq), ⋂ ε ∈ Set.Ioi (0 : ℝ),
          closedConvexHull ℝ
            ((⋃ t ∈ activeSet hilbFamily 0, epsSubdiff (hilbFamily t) ε 0) +
              normalCone ((L : Set HilbSeq) ∩ effDom (supFun hilbFamily)) 0) := by
  have h0_mem : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  have hsup0 : supFun hilbFamily 0 = 0 := by
    rw [hilbFamily_supFun_eq, VariationalAnalysis.charIndicator_of_mem h0_mem]; simp
  refine ⟨hilbFamily_zero_mem_effDom, ?_, ?_,
    corollary_ccor hilbFamily_isCompactUscFamily hilbFamily_isGammaZero
      hilbFamily_zero_mem_effDom hilbFamily_bddBelow_zero zero_lt_one,
    subdiff_supFun_eq_iInter_finDim_active hilbFamily_isCompactUscFamily
      hilbFamily_isGammaZero hilbFamily_zero_mem_effDom⟩
  · rw [mem_activeSet_iff, hsup0, hilbFamily, VariationalAnalysis.charIndicator_of_mem h0_mem]
    simp
  · refine ⟨mem_univ _, fun hmem ↦ ?_⟩
    rw [mem_activeSet_iff, hsup0, hilbFamily, VariationalAnalysis.charIndicator_of_mem h0_mem]
      at hmem
    simp only [lp.coeFn_zero, Pi.zero_apply, zero_sub, ← EReal.coe_zero] at hmem
    have hcoe := EReal.coe_eq_coe_iff.mp hmem; norm_num at hcoe

/-- Joint non-vacuity instantiation on `(HilbSeq, [0, 1], hilbFamily)` at `0`: since `0` does
not minimize `supFun hilbFamily`, the forward active/inactive representation holds with strict
inclusion on the shifted extension, while the general, explicit-weight, and unweighted
representations hold with equality. -/
theorem hilbFamily_joint_subdifferential :
    let ρ : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 1
    let act := activeSet hilbFamily 0
    let inact := Set.univ \ act
    let G : Set.Icc (0 : ℝ) 1 ⊕ Unit → HilbSeq → EReal := Sum.elim hilbFamily
      (fun _ : Unit ↦ fun _ : HilbSeq ↦ (((supFun hilbFamily 0).toReal - 1 : ℝ) : EReal))
    let ρG : Set.Icc (0 : ℝ) 1 ⊕ Unit → ℝ := Sum.elim ρ (fun _ : Unit ↦ 1)
    ¬ IsMinOn (supFun hilbFamily) Set.univ 0 ∧
      (subdiff (supFun hilbFamily) 0 ⊆ ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbFamily t) ε 0) ∪
          (⋃ t ∈ inact, ε • epsSubdiff (erealScale (ρ t) (hilbFamily t)) ε 0))) ∧
      (subdiff (supFun G) 0 = subdiff (supFun hilbFamily) 0 ∧
        (0 : WeakDual ℝ HilbSeq) ∉ subdiff (supFun G) 0 ∧
        subdiff (supFun G) 0 ⊂ ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
          ((⋃ s ∈ activeSet G 0, epsSubdiff (G s) ε 0) ∪
            (⋃ s ∈ Set.univ \ activeSet G 0,
              ε • epsSubdiff (erealScale (ρG s) (G s)) ε 0))) ∧
      (subdiff (supFun hilbFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbFamily t) ε 0) + insert (0 : WeakDual ℝ HilbSeq)
          (⋃ t ∈ inact, ({(0 : ℝ), ε} : Set ℝ) •
            epsSubdiff (erealScale (ρ t) (hilbFamily t)) ε 0))) ∧
      (subdiff (supFun hilbFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbFamily t) ε 0) + insert (0 : WeakDual ℝ HilbSeq)
          (⋃ t ∈ inact, ({(0 : ℝ), ε} : Set ℝ) •
            epsSubdiff (erealScale (corrWeight hilbFamily ε 0 t) (hilbFamily t)) ε 0))) ∧
      (subdiff (supFun hilbFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbFamily t) ε 0) + insert (0 : WeakDual ℝ HilbSeq)
          (⋃ t ∈ inact, ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (hilbFamily t) ε 0))) := by
  have h0_mem : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  have hbdd_sc : ⊥ < ⨅ t : Set.Icc (0 : ℝ) 1, erealScale (1 : ℝ) (hilbFamily t) 0 := by
    simpa only [erealScale_one] using hilbFamily_bddBelow_zero
  have hnot : ¬ IsMinOn (supFun hilbFamily) Set.univ 0 := by
    intro hmin; let x₁ : HilbSeq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ)
    have hx₁ : x₁ ∈ hilbHalfspace := by simp [hilbHalfspace, x₁]
    have hle : supFun hilbFamily 0 ≤ supFun hilbFamily x₁ := hmin (mem_univ x₁)
    rw [hilbFamily_supFun_eq 0, hilbFamily_supFun_eq x₁, VariationalAnalysis.charIndicator_of_mem
      h0_mem, VariationalAnalysis.charIndicator_of_mem hx₁, add_zero, add_zero] at hle
    simp only [lp.coeFn_zero, Pi.zero_apply, x₁, lp.coeFn_single, Pi.single_eq_same,
      EReal.coe_le_coe_iff] at hle; norm_num at hle
  have hex := example_strict_inclusion_of_not_isMinOn hilbFamily_isCompactUscFamily
    hilbFamily_isGammaZero hilbFamily_zero_mem_effDom hnot (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
    hbdd_sc zero_lt_one le_rfl
  exact ⟨hnot, theorem_t1_subset hilbFamily_isCompactUscFamily hilbFamily_isGammaZero
      hilbFamily_zero_mem_effDom (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hbdd_sc,
    ⟨hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2⟩,
    theorem_t1bis hilbFamily_isCompactUscFamily hilbFamily_isGammaZero
      hilbFamily_zero_mem_effDom (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hbdd_sc,
    corollary_corr hilbFamily_isCompactUscFamily hilbFamily_isGammaZero
      hilbFamily_zero_mem_effDom,
    corollary_unweighted_subdiff hilbFamily_isCompactUscFamily hilbFamily_isGammaZero
      hilbFamily_zero_mem_effDom hilbFamily_bddBelow_zero⟩

/-- Compact interval index family on `HilbSeq` attaining its global minimum at `0`:
$F_t(x) = \|x\|^2 - t + \mathrm{I}_{\{y_1 \ge 0\}}(x)$ for $t \in [0, 1]$. -/
def hilbMinFamily (t : Set.Icc (0 : ℝ) 1) (x : HilbSeq) : EReal :=
  ((‖x‖ ^ (2 : ℝ) - (t : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x

/-- Unapplied unfolding equation for `hilbMinFamily`. -/
theorem hilbMinFamily_def (t : Set.Icc (0 : ℝ) 1) : hilbMinFamily t = fun x ↦
    ((‖x‖ ^ (2 : ℝ) - (t : ℝ) : ℝ) : EReal) +
      VariationalAnalysis.charIndicator hilbHalfspace x := (rfl)

/-- Pointwise evaluation formula for `hilbMinFamily`. -/
@[simp, grind =] theorem hilbMinFamily_apply (t : Set.Icc (0 : ℝ) 1) (x : HilbSeq) :
    hilbMinFamily t x = ((‖x‖ ^ (2 : ℝ) - (t : ℝ) : ℝ) : EReal) +
      VariationalAnalysis.charIndicator hilbHalfspace x := (rfl)

theorem hilbMinFamily_isCompactUscFamily : IsCompactUscFamily hilbMinFamily :=
  hilbHalfspace_shifted_isCompactUscFamily (fun x : HilbSeq ↦ ‖x‖ ^ (2 : ℝ))

theorem hilbMinFamily_isGammaZero (t : Set.Icc (0 : ℝ) 1) : IsGammaZero (hilbMinFamily t) :=
  hilbHalfspace_shifted_isGammaZero (fun x₁ x₂ a b ha hb hab ↦
    (Real.rpow_le_rpow (norm_nonneg _)
      (convexOn_univ_norm.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab) (by norm_num)).trans
      ((convexOn_rpow (p := (2 : ℝ)) (by norm_num)).2
        (Set.mem_Ici.mpr (norm_nonneg x₁)) (Set.mem_Ici.mpr (norm_nonneg x₂)) ha hb hab))
    (continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))) t

theorem hilbMinFamily_supFun_eq (x : HilbSeq) :
    supFun hilbMinFamily x =
      ((‖x‖ ^ (2 : ℝ) : ℝ) : EReal) + VariationalAnalysis.charIndicator hilbHalfspace x :=
  hilbHalfspace_shifted_supFun_eq (fun y : HilbSeq ↦ ‖y‖ ^ (2 : ℝ)) x

theorem hilbMinFamily_isMinOn_zero : IsMinOn (supFun hilbMinFamily) Set.univ 0 := by
  intro z _; have h0 : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  change supFun hilbMinFamily 0 ≤ supFun hilbMinFamily z
  rw [hilbMinFamily_supFun_eq 0, hilbMinFamily_supFun_eq z,
    VariationalAnalysis.charIndicator_of_mem h0, add_zero, norm_zero,
    Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), EReal.coe_zero]
  by_cases hz : z ∈ hilbHalfspace
  · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero, EReal.coe_nonneg]
    exact Real.rpow_nonneg (norm_nonneg z) 2
  · rw [VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Joint non-vacuity instantiation on `(HilbSeq, [0, 1], hilbMinFamily)` at its global
minimizer `0`, instantiating the scaled, explicit-weight, and unweighted minimizer equality
representations. -/
theorem hilbMinFamily_joint_t1 :
    let ρ : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 1
    let act := activeSet hilbMinFamily 0
    let inact := Set.univ \ act
    (0 : HilbSeq) ∈ effDom (supFun hilbMinFamily) ∧
      IsMinOn (supFun hilbMinFamily) Set.univ 0 ∧
      ⊥ < ⨅ t : Set.Icc (0 : ℝ) 1, hilbMinFamily t 0 ∧
      (subdiff (supFun hilbMinFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbMinFamily t) ε 0) ∪
          (⋃ t ∈ inact, ε • epsSubdiff (erealScale (ρ t) (hilbMinFamily t)) ε 0))) ∧
      (subdiff (supFun hilbMinFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbMinFamily t) ε 0) ∪ (⋃ t ∈ inact,
          ε • epsSubdiff (erealScale (corrWeight hilbMinFamily ε 0 t) (hilbMinFamily t)) ε 0))) ∧
      (subdiff (supFun hilbMinFamily) 0 = ⋂ ε ∈ Set.Ioi (0 : ℝ), closedConvexHull ℝ
        ((⋃ t ∈ act, epsSubdiff (hilbMinFamily t) ε 0) ∪
          (⋃ t ∈ inact, ε • epsSubdiff (hilbMinFamily t) ε 0))) := by
  have h0_mem : (0 : HilbSeq) ∈ hilbHalfspace := by simp [hilbHalfspace]
  have hx0 : (0 : HilbSeq) ∈ effDom (supFun hilbMinFamily) := by
    rw [mem_effDom_iff, hilbMinFamily_supFun_eq, VariationalAnalysis.charIndicator_of_mem h0_mem]
    simp
  have hbdd : ⊥ < ⨅ t : Set.Icc (0 : ℝ) 1, hilbMinFamily t 0 := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (-1)) (le_iInf fun t ↦ ?_)
    simp only [hilbMinFamily_apply, VariationalAnalysis.charIndicator_of_mem h0_mem, norm_zero,
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_sub, add_zero, EReal.coe_le_coe_iff]
    linarith [show (t : ℝ) ≤ 1 from t.2.2]
  have hbdd_sc : ⊥ < ⨅ t : Set.Icc (0 : ℝ) 1, erealScale (1 : ℝ) (hilbMinFamily t) 0 := by
    simpa only [erealScale_one] using hbdd
  exact ⟨hx0, hilbMinFamily_isMinOn_zero, hbdd,
    theorem_t1_eq hilbMinFamily_isCompactUscFamily hilbMinFamily_isGammaZero hx0
      (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hbdd_sc hilbMinFamily_isMinOn_zero,
    corollary_corr_min hilbMinFamily_isCompactUscFamily hilbMinFamily_isGammaZero hx0
      hilbMinFamily_isMinOn_zero,
    corollary_unweighted_subdiff_min hilbMinFamily_isCompactUscFamily hilbMinFamily_isGammaZero
      hx0 hbdd hilbMinFamily_isMinOn_zero⟩

/-- Convex quadratic objective $g(x) = \|x\|^2 - 2 x_0$ on `HilbSeq`. -/
def hilbOptObj (x : HilbSeq) : EReal := ((‖x‖ ^ (2 : ℝ) - 2 * (x : ℕ → ℝ) 0 : ℝ) : EReal)

theorem hilbOptObj_isGammaZero : IsGammaZero hilbOptObj := by
  refine isGammaZero_iff.mpr ⟨⟨0, by simp [hilbOptObj]⟩,
    fun _ ↦ EReal.coe_ne_bot _, ?_, ?_⟩
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, hilbOptObj, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hnorm := convexOn_univ_norm.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    have hrpow := (convexOn_rpow (p := (2 : ℝ)) (by norm_num)).2
      (Set.mem_Ici.mpr (norm_nonneg x₁)) (Set.mem_Ici.mpr (norm_nonneg x₂)) ha hb hab
    have hsq : ‖a • x₁ + b • x₂‖ ^ (2 : ℝ) ≤ a * ‖x₁‖ ^ (2 : ℝ) + b * ‖x₂‖ ^ (2 : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)).trans hrpow
    have hlin : (a • x₁ + b • x₂ : HilbSeq) 0 = a * (x₁ : ℕ → ℝ) 0 + b * (x₂ : ℕ → ℝ) 0 := rfl
    change ‖a • x₁ + b • x₂‖ ^ (2 : ℝ) - 2 * (a • x₁ + b • x₂ : HilbSeq) 0 ≤ a * r₁ + b * r₂
    rw [hlin]; nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  · exact (continuous_coe_real_ereal.comp
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))).sub
        (continuous_const.mul (hilbCoord 0).continuous))).lowerSemicontinuous

/-- Compact-indexed linear constraint family $C_t(x) = x_0 - t$ for $t \in [0, 1]$ on
`HilbSeq`. -/
def hilbOptConstraint (t : Set.Icc (0 : ℝ) 1) (x : HilbSeq) : EReal :=
  (((x : ℕ → ℝ) 0 - (t : ℝ) : ℝ) : EReal)

theorem hilbOptConstraint_isCompactUscFamily : IsCompactUscFamily hilbOptConstraint :=
  isCompactUscFamily_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦
    (continuous_coe_real_ereal.comp
      (continuous_const.sub continuous_subtype_val)).upperSemicontinuous⟩

theorem hilbOptConstraint_isGammaZero (t : Set.Icc (0 : ℝ) 1) :
    IsGammaZero (hilbOptConstraint t) := by
  refine isGammaZero_iff.mpr ⟨⟨0, ?_⟩, fun _ ↦ EReal.coe_ne_bot _, ?_, ?_⟩
  · rw [mem_effDom_iff, hilbOptConstraint]; exact EReal.coe_lt_top _
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul, hilbOptConstraint, EReal.coe_le_coe_iff, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply] at h₁ h₂ ⊢
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
      show (a + b) * (t : ℝ) = (t : ℝ) by rw [hab, one_mul]]
  · exact (continuous_coe_real_ereal.comp
      ((hilbCoord 0).continuous.sub continuous_const)).lowerSemicontinuous

/-- Verification that $(0, \text{hilbOptObj}, \text{hilbOptConstraint})$ solves the convex
semi-infinite optimization problem on `HilbSeq` with Slater point $x_0 = -e_0$. -/
theorem hilbOpt_slater_and_optimal :
    (∀ t : Set.Icc (0 : ℝ) 1, hilbOptConstraint t 0 ≤ 0) ∧
      (∀ z : HilbSeq, (∀ t : Set.Icc (0 : ℝ) 1, hilbOptConstraint t z ≤ 0) →
        hilbOptObj 0 ≤ hilbOptObj z) ∧
      (∃ x₀ : HilbSeq, ∀ t : Set.Icc (0 : ℝ) 1, hilbOptConstraint t x₀ < 0) := by
  refine ⟨fun t ↦ ?_, fun z hz ↦ ?_, ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ), fun t ↦ ?_⟩⟩
  · simp only [hilbOptConstraint, lp.coeFn_zero, Pi.zero_apply, zero_sub, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    linarith [show (0 : ℝ) ≤ (t : ℝ) from t.2.1]
  · have hz0 := hz ⟨0, by norm_num⟩
    simp only [hilbOptConstraint, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz0
    simp only [hilbOptObj, norm_zero, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), lp.coeFn_zero,
      Pi.zero_apply, mul_zero, sub_self, EReal.coe_le_coe_iff]
    have hnn : 0 ≤ ‖z‖ ^ (2 : ℝ) := Real.rpow_nonneg (norm_nonneg z) 2
    change (0 : ℝ) ≤ ‖z‖ ^ (2 : ℝ) - 2 * (z : ℕ → ℝ) 0
    have hz0' : (z : ℕ → ℝ) 0 ≤ 0 := hz0
    linarith
  · simp only [hilbOptConstraint, lp.coeFn_single, Pi.single_eq_same, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    linarith [show (0 : ℝ) ≤ (t : ℝ) from t.2.1]

/-- Joint non-vacuity instantiation of the semi-infinite convex KKT optimality theorems on
`(HilbSeq, [0, 1], hilbOptObj, hilbOptConstraint)` at `0` with `ρ = 1`, for both
`(ε = 1, U = Set.univ)` and arbitrary `ε > 0`, `U ∈ 𝓝 0`, including nonempty active/inactive
index bounds, strictly positive multiplier `0 < lam0`, and the Slater strengthenings. -/
theorem hilbOpt_joint_kkt :
    let ρ : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 1
    let C := hilbOptConstraint
    let act := activeConstraintSet C 0
    let inact := Set.univ \ act
    (0 : HilbSeq) ∈ effDom hilbOptObj ∧ act.Nonempty ∧ inact.Nonempty ∧
      (∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
        (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
        lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
        (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj 1 0 +
          (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) 1 0) +
          (∑ j : Fin n, (1 * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) 1 0) + Set.univ) ∧
      (∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
        1 ≤ m ∧ 1 ≤ n ∧ (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
        0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
        lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
        (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj 1 0 +
          (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) 1 0) +
          (∑ j : Fin n, (1 * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) 1 0) + Set.univ) ∧
      (∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
        (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
        0 < lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
        lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
        (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj 1 0 +
          (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) 1 0) +
          (∑ j : Fin n, (1 * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) 1 0) + Set.univ) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (WeakDual ℝ HilbSeq)}, U ∈ 𝓝 (0 : WeakDual ℝ HilbSeq) →
        ∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
          (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
          lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
          (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj ε 0 +
            (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) ε 0) +
            (∑ j : Fin n, (ε * lamInact j) •
              epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) ε 0) + U) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (WeakDual ℝ HilbSeq)}, U ∈ 𝓝 (0 : WeakDual ℝ HilbSeq) →
        ∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
          1 ≤ m ∧ 1 ≤ n ∧ (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
          0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
          lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
          (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj ε 0 +
            (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) ε 0) +
            (∑ j : Fin n, (ε * lamInact j) •
              epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) ε 0) + U) ∧
      ((act.Nonempty → (0 : WeakDual ℝ HilbSeq) ∉ subdiff (supFun C) 0) ∧
      (act = Set.univ → ∃ ε₀ ∈ Set.Ioi (0 : ℝ), ∃ U₀ ∈ 𝓝 (0 : WeakDual ℝ HilbSeq),
        ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ (m : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ), (∀ i, tAct i ∈ act) →
          0 ≤ lam0 → (∀ i, 0 ≤ lamAct i) → lam0 + ∑ i : Fin m, lamAct i = 1 →
          (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj ε 0 +
            (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) ε 0) + U₀ → 0 < lam0) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (WeakDual ℝ HilbSeq)}, U ∈ 𝓝 (0 : WeakDual ℝ HilbSeq) →
        ∃ (m n : ℕ) (tAct : Fin m → Set.Icc (0 : ℝ) 1) (tInact : Fin n → Set.Icc (0 : ℝ) 1)
          (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
          (∀ i, tAct i ∈ act) ∧ (∀ j, tInact j ∈ inact) ∧
          0 < lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
          lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
          (0 : WeakDual ℝ HilbSeq) ∈ lam0 • epsSubdiff hilbOptObj ε 0 +
            (∑ i : Fin m, lamAct i • epsSubdiff (C (tAct i)) ε 0) +
            (∑ j : Fin n, (ε * lamInact j) •
              epsSubdiff (erealScale (ρ (tInact j)) (C (tInact j))) ε 0) + U)) := by
  have hx0 : (0 : HilbSeq) ∈ effDom hilbOptObj := mem_effDom_iff.mpr (EReal.coe_lt_top _)
  have hact : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ activeConstraintSet hilbOptConstraint 0 :=
    by simp [hilbOptConstraint]
  have hinact : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      Set.univ \ activeConstraintSet hilbOptConstraint 0 := ⟨mem_univ _, by
    rw [mem_activeConstraintSet_iff]; simp only [hilbOptConstraint, lp.coeFn_zero, Pi.zero_apply,
      zero_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff]; norm_num⟩
  have hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet hilbOptConstraint 0,
      erealScale (1 : ℝ) (hilbOptConstraint t) 0 := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (-1)) (le_iInf fun t ↦ le_iInf fun _ ↦ ?_)
    rw [erealScale_one]; simp only [hilbOptConstraint, lp.coeFn_zero, Pi.zero_apply, zero_sub,
      EReal.coe_le_coe_iff]; linarith [show (t : ℝ) ≤ 1 from t.2.2]
  obtain ⟨hf, ho, hsl⟩ := hilbOpt_slater_and_optimal
  have hopt {ε : ℝ} (hε : 0 < ε) {U : Set (WeakDual ℝ HilbSeq)} (hU : U ∈ 𝓝 0) :=
    corollary_semi_infinite_opt hilbOptConstraint_isCompactUscFamily hilbOptObj_isGammaZero
      hilbOptConstraint_isGammaZero hx0 hf ho (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl)
      hbdd hε hU
  have hne {ε : ℝ} (hε : 0 < ε) {U : Set (WeakDual ℝ HilbSeq)} (hU : U ∈ 𝓝 0) :=
    corollary_semi_infinite_opt_nonempty hilbOptConstraint_isCompactUscFamily
      hilbOptObj_isGammaZero hilbOptConstraint_isGammaZero hx0 hf ho (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ le_rfl) hbdd ⟨_, hact⟩ ⟨_, hinact⟩ hε hU
  exact ⟨hx0, ⟨_, hact⟩, ⟨_, hinact⟩, hopt zero_lt_one Filter.univ_mem,
    hne zero_lt_one Filter.univ_mem,
    corollary_semi_infinite_opt_pos hilbOptConstraint_isCompactUscFamily hilbOptObj_isGammaZero
      hilbOptConstraint_isGammaZero hx0 hf ho (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl)
      hbdd zero_lt_one Filter.univ_mem,
    hopt, hne,
    corollary_semi_infinite_opt_slater hilbOptConstraint_isCompactUscFamily
      hilbOptObj_isGammaZero hilbOptConstraint_isGammaZero hx0 hf ho (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ le_rfl) hbdd hsl⟩
end HilbertModel

end Papers.arxiv_2012_04942
end
end
