module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Group Lasso Definitions, Duality, and Local Rademacher Fixed-Point Bounds

Foundational definitions and local Rademacher fixed-point bounds for the group sparse linear model
of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`):

- Group partitions `IsGroupPartition`, block Euclidean norms `groupBlockNorm`, coordinate block
  projections `groupProj`, and the group Lasso seminorm `groupLassoSeminorm`.
- Coercivity (`groupLassoSeminorm_coercive`), continuity (`continuous_groupLassoSeminorm`),
  explicit dual norm characterization (`dualNorm_groupLassoSeminorm`), and continuity of the dual
  norm (`continuous_dualNorm_groupLassoSeminorm`).
- Group size summaries (`groupMaxSize`, `groupMinSize`, `groupImbalance`) and `s`-group sparsity
  (`IsGroupSparse`).
- Local Rademacher fixed-point upper and positive lower bounds under isotropic Gaussian design
  (`localRadFixedPoint_groupLasso_le`, `inv_sqrt_le_localRadFixedPoint_groupLasso`,
  `localRadFixedPoint_groupLasso_pos`).

## Main declarations

- `Papers.arxiv_2012_00807.IsGroupPartition`,
  `Papers.arxiv_2012_00807.groupBlockNorm`,
  `Papers.arxiv_2012_00807.groupProj`,
  `Papers.arxiv_2012_00807.groupLassoSeminorm`,
  `Papers.arxiv_2012_00807.groupLassoSeminorm_coercive`,
  `Papers.arxiv_2012_00807.continuous_groupLassoSeminorm`,
  `Papers.arxiv_2012_00807.dualNorm_groupLassoSeminorm`,
  `Papers.arxiv_2012_00807.continuous_dualNorm_groupLassoSeminorm`,
  `Papers.arxiv_2012_00807.groupMaxSize`,
  `Papers.arxiv_2012_00807.groupMinSize`,
  `Papers.arxiv_2012_00807.groupImbalance`,
  `Papers.arxiv_2012_00807.IsGroupSparse`.
- `Papers.arxiv_2012_00807.localRadFixedPoint_groupLasso_le`,
  `Papers.arxiv_2012_00807.inv_sqrt_le_localRadFixedPoint_groupLasso`,
  `Papers.arxiv_2012_00807.localRadFixedPoint_groupLasso_pos`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`):
- Section 3.2 (`lines 500–520`): `IsGroupPartition`, `groupBlockNorm`, `groupLassoSeminorm`,
  `groupImbalance`, `IsGroupSparse`.
- Section 5.5 (`lines 981–999`): Steps 1–3 (`dualNorm_groupLassoSeminorm`,
  `localRadFixedPoint_groupLasso_le`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Group Partition, Group Lasso Norm, and Duality -/
section GroupLassoNorm

/-- A partition of `Fin p` into `M` nonempty pairwise disjoint index groups. -/
def IsGroupPartition {p M : ℕ} (G : Fin M → Finset (Fin p)) : Prop :=
  Pairwise (Function.onFun Disjoint G) ∧ Finset.biUnion Finset.univ G = Finset.univ ∧
    ∀ i, (G i).Nonempty

lemma isGroupPartition_iff {p M : ℕ} (G : Fin M → Finset (Fin p)) :
    IsGroupPartition G ↔
      Pairwise (Function.onFun Disjoint G) ∧ Finset.biUnion Finset.univ G = Finset.univ ∧
        ∀ i, (G i).Nonempty :=
  Iff.rfl

lemma IsGroupPartition.pairwise_disjoint {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) : Pairwise (Function.onFun Disjoint G) :=
  hG.1

lemma IsGroupPartition.biUnion_eq_univ {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) : Finset.biUnion Finset.univ G = Finset.univ :=
  hG.2.1

lemma IsGroupPartition.nonempty {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (i : Fin M) : (G i).Nonempty :=
  hG.2.2 i

/-- Euclidean norm of the coordinates of `h` restricted to a subset `S : Finset (Fin p)`. -/
def groupBlockNorm {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (∑ j ∈ S, (h j) ^ 2)

lemma groupBlockNorm_def {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S h = Real.sqrt (∑ j ∈ S, (h j) ^ 2) := by rfl

@[simp]
lemma groupBlockNorm_nonneg {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    0 ≤ groupBlockNorm S h := by
  rw [groupBlockNorm_def]; exact Real.sqrt_nonneg _

@[simp]
lemma groupBlockNorm_zero {p : ℕ} (S : Finset (Fin p)) : groupBlockNorm S 0 = 0 := by
  simp [groupBlockNorm_def]

@[simp]
lemma groupBlockNorm_neg {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S (-h) = groupBlockNorm S h := by
  simp [groupBlockNorm_def]

lemma groupBlockNorm_sq {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S h ^ 2 = ∑ j ∈ S, (h j) ^ 2 := by
  rw [groupBlockNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma groupBlockNorm_eq_zero_iff {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S h = 0 ↔ ∀ j ∈ S, h j = 0 := by
  rw [groupBlockNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

lemma groupBlockNorm_le_norm {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S h ≤ ‖h‖ := by
  rw [groupBlockNorm_def, ← Real.sqrt_sq (norm_nonneg h), EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j ∈ S, (h j) ^ 2
      ≤ ∑ j : Fin p, (h j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ∑ j : Fin p, ‖h j‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal coordinate projection onto a subset `S : Finset (Fin p)` of coordinates. -/
def groupProj {p : ℕ} (S : Finset (Fin p)) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun h := WithLp.toLp 2 fun j ↦ if j ∈ S then h j else 0
  map_add' h₁ h₂ := by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c h := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

@[simp]
lemma groupProj_apply {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    groupProj S h j = if j ∈ S then h j else 0 := by rfl

lemma norm_groupProj_eq {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    ‖groupProj S h‖ = groupBlockNorm S h := by
  rw [groupBlockNorm_def, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  congr 1
  simp only [groupProj_apply, Real.norm_eq_abs, sq_abs]
  rw [show (∑ j : Fin p, (if j ∈ S then h j else 0) ^ 2) =
      ∑ j : Fin p, if j ∈ S then (h j) ^ 2 else 0 from
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma inner_groupProj_eq {p : ℕ} (S : Finset (Fin p)) (g h : EuclideanSpace ℝ (Fin p)) :
    ⟪g, groupProj S h⟫_ℝ = ∑ j ∈ S, g j * h j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, groupProj_apply]
  rw [show (∑ j : Fin p, (if j ∈ S then h j else 0) * g j) =
      ∑ j : Fin p, if j ∈ S then g j * h j else 0 from
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma inner_groupProj_self_eq {p : ℕ} (S : Finset (Fin p)) (g h : EuclideanSpace ℝ (Fin p)) :
    ⟪groupProj S g, groupProj S h⟫_ℝ = ∑ j ∈ S, g j * h j := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, groupProj_apply]
  rw [show (∑ j : Fin p, (if j ∈ S then h j else 0) * (if j ∈ S then g j else 0)) =
      ∑ j : Fin p, if j ∈ S then g j * h j else 0 from
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma groupBlockNorm_groupProj_eq {p : ℕ} (S : Finset (Fin p)) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S (groupProj S h) = groupBlockNorm S h := by
  rw [groupBlockNorm_def, groupBlockNorm_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp [groupProj_apply, hj]

lemma groupBlockNorm_groupProj_of_disjoint {p : ℕ} {S T : Finset (Fin p)}
    (hST : Disjoint S T) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S (groupProj T h) = 0 := by
  rw [groupBlockNorm_eq_zero_iff]
  intro j hjS
  have hjT : j ∉ T := Finset.disjoint_left.mp hST hjS
  simp [groupProj_apply, hjT]

lemma groupBlockNorm_smul {p : ℕ} (S : Finset (Fin p)) (c : ℝ) (h : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S (c • h) = |c| * groupBlockNorm S h := by
  rw [← norm_groupProj_eq, map_smul, norm_smul, Real.norm_eq_abs, norm_groupProj_eq]

lemma groupBlockNorm_add_le {p : ℕ} (S : Finset (Fin p)) (h₁ h₂ : EuclideanSpace ℝ (Fin p)) :
    groupBlockNorm S (h₁ + h₂) ≤ groupBlockNorm S h₁ + groupBlockNorm S h₂ := by
  rw [← norm_groupProj_eq, map_add, ← norm_groupProj_eq, ← norm_groupProj_eq]
  exact norm_add_le _ _

lemma abs_sum_mul_le_groupBlockNorm {p : ℕ} (S : Finset (Fin p))
    (g h : EuclideanSpace ℝ (Fin p)) :
    |∑ j ∈ S, g j * h j| ≤ groupBlockNorm S g * groupBlockNorm S h := by
  rw [← inner_groupProj_self_eq, ← norm_groupProj_eq S g, ← norm_groupProj_eq S h]
  exact abs_real_inner_le_norm (groupProj S g) (groupProj S h)

lemma sum_mul_le_groupBlockNorm {p : ℕ} (S : Finset (Fin p))
    (g h : EuclideanSpace ℝ (Fin p)) :
    ∑ j ∈ S, g j * h j ≤ groupBlockNorm S g * groupBlockNorm S h :=
  (le_abs_self _).trans (abs_sum_mul_le_groupBlockNorm S g h)

/-- The group Lasso seminorm `‖h‖_{GL} = ∑ i, ‖h_{G_i}‖₂`. -/
def groupLassoSeminorm {p M : ℕ} (G : Fin M → Finset (Fin p)) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin p)) where
  toFun h := ∑ i : Fin M, groupBlockNorm (G i) h
  map_zero' := by simp
  add_le' h₁ h₂ := by
    simpa only [Finset.sum_add_distrib] using
      Finset.sum_le_sum fun i _ ↦ groupBlockNorm_add_le (G i) h₁ h₂
  neg' h := by simp [groupBlockNorm_neg]
  smul' c h := by
    simp only [groupBlockNorm_smul, Real.norm_eq_abs, ← Finset.mul_sum]

@[simp]
lemma groupLassoSeminorm_apply {p M : ℕ} (G : Fin M → Finset (Fin p))
    (h : EuclideanSpace ℝ (Fin p)) :
    groupLassoSeminorm G h = ∑ i : Fin M, groupBlockNorm (G i) h := by rfl

lemma sum_groupBlockNorm_sq_eq_norm_sq {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (h : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin M, groupBlockNorm (G i) h ^ 2 = ‖h‖ ^ 2 := by
  simp_rw [groupBlockNorm_sq]
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ (Finset.univ : Finset (Fin M)),
      i ≠ j → Disjoint (G i) (G j) := fun i _ j _ hij ↦ hG.1 hij
  calc ∑ i : Fin M, ∑ j ∈ G i, (h j) ^ 2
      = ∑ j ∈ Finset.univ.biUnion G, (h j) ^ 2 := (Finset.sum_biUnion hdisj).symm
    _ = ∑ j : Fin p, (h j) ^ 2 := by rw [hG.2.1]
    _ = ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]

lemma sum_group_inner_eq_inner {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (g h : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin M, ∑ j ∈ G i, g j * h j = ⟪g, h⟫_ℝ := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ (Finset.univ : Finset (Fin M)),
      i ≠ j → Disjoint (G i) (G j) := fun i _ j _ hij ↦ hG.1 hij
  calc ∑ i : Fin M, ∑ j ∈ G i, g j * h j
      = ∑ j ∈ Finset.univ.biUnion G, g j * h j := (Finset.sum_biUnion hdisj).symm
    _ = ∑ j : Fin p, g j * h j := by rw [hG.2.1]
    _ = ⟪g, h⟫_ℝ := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hf' : ∀ i ∈ s', 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s')
    have hsum : 0 ≤ ∑ i ∈ s', f i := Finset.sum_nonneg hf'
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    linarith [ih hf', mul_nonneg hfa hsum]

/-- Under a group partition, the group Lasso seminorm dominates the Euclidean norm (`c = 1`). -/
theorem groupLassoSeminorm_coercive {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (h : EuclideanSpace ℝ (Fin p)) :
    ‖h‖ ≤ groupLassoSeminorm G h := by
  have hsq : ‖h‖ ^ 2 ≤ (groupLassoSeminorm G h) ^ 2 := by
    rw [← sum_groupBlockNorm_sq_eq_norm_sq hG h, groupLassoSeminorm_apply]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ groupBlockNorm_nonneg (G i) h
  exact le_of_sq_le_sq hsq (apply_nonneg (groupLassoSeminorm G) h)

/-- Continuity of the group Lasso seminorm on `EuclideanSpace ℝ (Fin p)`. -/
theorem continuous_groupLassoSeminorm {p M : ℕ} (G : Fin M → Finset (Fin p)) :
    Continuous (groupLassoSeminorm G) := by
  have heq : (groupLassoSeminorm G : EuclideanSpace ℝ (Fin p) → ℝ) =
      fun h ↦ ∑ i : Fin M, Real.sqrt (∑ j ∈ G i, (h j) ^ 2) := by
    funext h; simp [groupLassoSeminorm_apply, groupBlockNorm_def]
  rw [heq]; fun_prop

/-- Dual norm characterization of the group Lasso seminorm:
`‖g‖_{GL}* = max_{i ∈ [M]} ‖g_{G_i}‖₂`. -/
theorem dualNorm_groupLassoSeminorm {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (g : EuclideanSpace ℝ (Fin p)) :
    dualNorm (groupLassoSeminorm G) g =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i ↦ groupBlockNorm (G i) g) := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set m : ℝ := Finset.univ.sup' hne (fun i ↦ groupBlockNorm (G i) g)
  have hm_nonneg : 0 ≤ m :=
    (groupBlockNorm_nonneg (G ⟨0, hM⟩) g).trans
      (Finset.le_sup' (fun k ↦ groupBlockNorm (G k) g) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
  apply le_antisymm
  · refine dualNorm_le_of_forall_le fun x hx ↦ ?_
    rw [← sum_group_inner_eq_inner hG g x]
    calc ∑ i : Fin M, ∑ j ∈ G i, g j * x j
        ≤ ∑ i : Fin M, groupBlockNorm (G i) g * groupBlockNorm (G i) x :=
          Finset.sum_le_sum fun i _ ↦ sum_mul_le_groupBlockNorm (G i) g x
      _ ≤ ∑ i : Fin M, m * groupBlockNorm (G i) x :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k ↦ groupBlockNorm (G k) g) (Finset.mem_univ i))
            (groupBlockNorm_nonneg (G i) x)
      _ = m * groupLassoSeminorm G x := by rw [← Finset.mul_sum, groupLassoSeminorm_apply]
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hx hm_nonneg
      _ = m := mul_one m
  · have hbdd : BddAbove {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin p),
        groupLassoSeminorm G x ≤ 1 ∧ t = ⟪g, x⟫_ℝ} :=
      dualNorm_bddAbove_of_coercive
        ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩ g
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rcases eq_or_lt_of_le (groupBlockNorm_nonneg (G i) g) with h0 | hpos
    · rw [← h0]; exact dualNorm_nonneg _ _
    · let x : EuclideanSpace ℝ (Fin p) := (groupBlockNorm (G i) g)⁻¹ • groupProj (G i) g
      have hx_norm : groupLassoSeminorm G x ≤ 1 := by
        rw [groupLassoSeminorm_apply]
        have hterm : ∀ k : Fin M, groupBlockNorm (G k) x = if k = i then 1 else 0 := by
          intro k
          rw [groupBlockNorm_smul, abs_of_pos (inv_pos.mpr hpos)]
          split_ifs with hk
          · subst hk
            rw [groupBlockNorm_groupProj_eq, inv_mul_cancel₀ hpos.ne']
          · rw [groupBlockNorm_groupProj_of_disjoint (hG.1 hk), mul_zero]
        simp_rw [hterm]
        simp
      have hx_inner : ⟪g, x⟫_ℝ = groupBlockNorm (G i) g := by
        rw [real_inner_smul_right, inner_groupProj_eq]
        simp_rw [← sq]
        rw [← groupBlockNorm_sq, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hpos.ne']
      rw [← hx_inner]
      exact le_dualNorm_of_le_one hbdd hx_norm

private lemma continuous_finset_sup' {E ι : Type*} [TopologicalSpace E] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  revert hs hf
  induction s using Finset.induction_on with
  | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
  | @insert a s' ha ih =>
    intro hs hf
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · rw [show (fun x ↦ (insert a s').sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s'.sup' hs' (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert hs' _]
      exact (hf a (Finset.mem_insert_self a s')).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the dual group Lasso norm `‖g‖_{GL}*` on `EuclideanSpace ℝ (Fin p)`. -/
theorem continuous_dualNorm_groupLassoSeminorm {p M : ℕ} (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) :
    Continuous (dualNorm (groupLassoSeminorm G)) := by
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have heq : dualNorm (groupLassoSeminorm G) =
      fun g ↦ Finset.univ.sup' hM_ne (fun i ↦ groupBlockNorm (G i) g) :=
    funext fun g ↦ dualNorm_groupLassoSeminorm hM hG g
  rw [heq]
  refine continuous_finset_sup' Finset.univ hM_ne (fun i g ↦ groupBlockNorm (G i) g) fun i _ ↦ ?_
  have hb : (fun g : EuclideanSpace ℝ (Fin p) ↦ groupBlockNorm (G i) g) =
      fun g ↦ Real.sqrt (∑ j ∈ G i, (g j) ^ 2) :=
    funext fun g ↦ groupBlockNorm_def (G i) g
  rw [hb]; fun_prop

/-- Maximum group size `max_{i ∈ [M]} |G_i|`. -/
def groupMaxSize {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) : ℕ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i ↦ (G i).card)

lemma groupMaxSize_def {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) :
    groupMaxSize hM G = Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i ↦ (G i).card) := by
  rfl

/-- Minimum group size `min_{i ∈ [M]} |G_i|`. -/
def groupMinSize {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i ↦ (G i).card)

lemma groupMinSize_def {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) :
    groupMinSize hM G = Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i ↦ (G i).card) := by
  rfl

/-- Group imbalance ratio `W = max_i |G_i| / min_i |G_i|`. -/
def groupImbalance {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) : ℝ :=
  (groupMaxSize hM G : ℝ) / (groupMinSize hM G : ℝ)

lemma groupImbalance_def {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) :
    groupImbalance hM G = (groupMaxSize hM G : ℝ) / (groupMinSize hM G : ℝ) := by rfl

/-- `hStar` is `s`-group sparse with respect to `G` if at most `s` group blocks are nonzero. -/
def IsGroupSparse {p M : ℕ} (G : Fin M → Finset (Fin p)) (s : ℕ)
    (hStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  (Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0).card ≤ s

lemma isGroupSparse_iff {p M : ℕ} (G : Fin M → Finset (Fin p)) (s : ℕ)
    (hStar : EuclideanSpace ℝ (Fin p)) :
    IsGroupSparse G s hStar ↔
      (Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0).card ≤ s :=
  Iff.rfl

lemma card_le_groupMaxSize {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) (i : Fin M) :
    (G i).card ≤ groupMaxSize hM G :=
  Finset.le_sup' (fun k ↦ (G k).card) (Finset.mem_univ i)

lemma groupMinSize_le_card {p M : ℕ} (hM : 0 < M) (G : Fin M → Finset (Fin p)) (i : Fin M) :
    groupMinSize hM G ≤ (G i).card :=
  Finset.inf'_le (fun k ↦ (G k).card) (Finset.mem_univ i)

lemma one_le_groupMinSize {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    1 ≤ groupMinSize hM G := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.le_inf' hne _ fun i _ ↦ Finset.card_pos.mpr (hG.2.2 i)

lemma groupMinSize_pos {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    0 < groupMinSize hM G :=
  one_le_groupMinSize hM hG

lemma groupMaxSize_pos {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    0 < groupMaxSize hM G :=
  lt_of_lt_of_le (groupMinSize_pos hM hG)
    ((groupMinSize_le_card hM G ⟨0, hM⟩).trans (card_le_groupMaxSize hM G ⟨0, hM⟩))

lemma one_le_groupImbalance {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    1 ≤ groupImbalance hM G := by
  rw [groupImbalance_def, one_le_div (Nat.cast_pos.mpr (groupMinSize_pos hM hG))]
  exact_mod_cast (groupMinSize_le_card hM G ⟨0, hM⟩).trans (card_le_groupMaxSize hM G ⟨0, hM⟩)

lemma sum_card_eq_of_isGroupPartition {p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    ∑ i : Fin M, (G i).card = p := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ (Finset.univ : Finset (Fin M)),
      i ≠ j → Disjoint (G i) (G j) := fun i _ j _ hij ↦ hG.1 hij
  calc ∑ i : Fin M, (G i).card
      = (Finset.univ.biUnion G).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin p)).card := by rw [hG.2.1]
    _ = p := Finset.card_fin p

lemma pos_p_of_isGroupPartition {p M : ℕ} (hM : 0 < M) {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) :
    0 < p := by
  have h1 : 1 ≤ (G ⟨0, hM⟩).card := Finset.card_pos.mpr (hG.2.2 ⟨0, hM⟩)
  have h2 : (G ⟨0, hM⟩).card ≤ ∑ i : Fin M, (G i).card :=
    Finset.single_le_sum (f := fun i ↦ (G i).card) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hM⟩ : Fin M))
  rw [sum_card_eq_of_isGroupPartition hG] at h2
  linarith

lemma sparse_zero_groupLassoSeminorm_eq_zero {p M : ℕ} {G : Fin M → Finset (Fin p)}
    {hStar : EuclideanSpace ℝ (Fin p)} (hsp : IsGroupSparse G 0 hStar) :
    groupLassoSeminorm G hStar = 0 := by
  have hcard : (Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0).card = 0 :=
    Nat.eq_zero_of_le_zero ((isGroupSparse_iff G 0 hStar).mp hsp)
  have hemp := Finset.card_eq_zero.mp hcard
  rw [groupLassoSeminorm_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_contra hne
  have hi : i ∈ Finset.univ.filter fun i : Fin M ↦ groupBlockNorm (G i) hStar ≠ 0 := by
    simp [hne]
  rw [hemp] at hi
  exact Finset.notMem_empty i hi

end GroupLassoNorm

/-! ### 2. Step 3: Local Rademacher Fixed-Point Bounds -/
section LocalRademacherGroupLasso

lemma predNorm_stdGaussian {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    predNorm (stdGaussian (EuclideanSpace ℝ (Fin p))) h = ‖h‖ := by
  rw [predNorm_def, predNormSq_def, integral_inner_sq_stdGaussian, Real.sqrt_sq (norm_nonneg h)]

lemma integrable_rademacher_groupLasso {n p M : ℕ} {G : Fin M → Finset (Fin p)}
    (hG : IsGroupPartition G) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) ''
          localRadSet (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) s))
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let S := localRadSet (groupLassoSeminorm G) μ s
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hs.le⟩
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
    exact ⟨1, fun h hh ↦ by
      have hh' := (mem_localRadSet_iff _ μ s h).mp hh
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (groupLassoSeminorm_coercive hG h).trans hh'.1⟩
  have hterm : ∀ ε : Fin n → ℤˣ, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S))
      (Measure.pi fun _ : Fin n ↦ μ) := by
    intro ε
    let φ : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
      fun x ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i
    have hφ_cont : Continuous φ := by fun_prop
    have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)) =
        fun x ↦ sSup ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S) := by
      funext x; congr 1; ext t; simp only [mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h, hh, by simp [φ, sum_inner, real_inner_smul_left]⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h, hh, by simp [φ, sum_inner, real_inner_smul_left]⟩
    rw [heq]
    have hcont : Continuous (fun x ↦ sSup ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S)) :=
      (continuous_sSup_inner hS_ne hS_bdd).comp hφ_cont
    have hdom_coord : ∀ i : Fin n, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ‖x i‖) (Measure.pi fun _ : Fin n ↦ μ) := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp_of_integrable
        (IsGaussian.integrable_id (μ := μ)).norm
    have hdom : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, ‖x i‖)
        (Measure.pi fun _ : Fin n ↦ μ) :=
      integrable_finsetSum Finset.univ fun i _ ↦ hdom_coord i
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hφ_le : ‖φ x‖ ≤ ∑ i : Fin n, ‖x i‖ := by
      calc ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i‖
          ≤ ∑ i : Fin n, ‖((ε i : ℤ) : ℝ) • x i‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖x i‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
    have hbdd_sup : BddAbove ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S) := by
      refine ⟨‖φ x‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      have hh' := (mem_localRadSet_iff _ μ s h).mp hh
      calc ⟪φ x, h⟫_ℝ ≤ ‖φ x‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left
            ((groupLassoSeminorm_coercive hG h).trans hh'.1) (norm_nonneg _)
        _ = ‖φ x‖ := mul_one _
    have hup : sSup ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S) ≤ ∑ i : Fin n, ‖x i‖ := by
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      have hh' := (mem_localRadSet_iff _ μ s h).mp hh
      exact (real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _)
          ((groupLassoSeminorm_coercive hG h).trans hh'.1)).trans hφ_le)
    have hlow : -(∑ i : Fin n, ‖x i‖) ≤ sSup ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S) := by
      have h0 : (0 : ℝ) ≤ sSup ((fun h ↦ ⟪φ x, h⟫_ℝ) '' S) :=
        le_csSup hbdd_sup ⟨0, zero_mem_localRadSet hs.le, by simp⟩
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (x i)]
    exact ⟨hlow, hup⟩
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum Finset.univ fun ε _ ↦ hterm ε).div_const _

private lemma localRadComplexity_groupLasso_le {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {r : ℝ} (hr : 0 < r) :
    localRadComplexity (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) n r ≤
      Real.sqrt n * Real.sqrt ((groupMaxSize hM G : ℝ) +
        2 * Real.sqrt ((groupMaxSize hM G : ℝ) * Real.log M) + 2 * Real.log M) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let N := groupLassoSeminorm G
  let S := localRadSet N μ r
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hr.le⟩
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
    exact ⟨1, fun h hh ↦ by
      have hh' := (mem_localRadSet_iff N μ r h).mp hh
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (groupLassoSeminorm_coercive hG h).trans hh'.1⟩
  have hsym := integral_expect_rademacher_sup_multivariateGaussian (ι := Fin p) hn
    Matrix.PosSemidef.one hS_ne hS_bdd
  rw [multivariateGaussian_zero_one (ι := Fin p)] at hsym
  rw [localRadComplexity_def]
  change (∫ x : Fin n → EuclideanSpace ℝ (Fin p),
    𝔼 ε : Fin n → ℤˣ, sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)
      ∂Measure.pi fun _ : Fin n ↦ μ) ≤ _
  rw [hsym]
  simp_rw [CFC.sqrt_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hpt : ∀ g : EuclideanSpace ℝ (Fin p),
      sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S) ≤ dualNorm N g := by
    intro g
    refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    have hh' := (mem_localRadSet_iff N μ r h).mp hh
    have hbdd := dualNorm_bddAbove_of_coercive
      ⟨1, one_pos, fun x ↦ by rw [one_mul]; exact groupLassoSeminorm_coercive hG x⟩ g
    exact le_dualNorm_of_le_one hbdd hh'.1
  have hint_sup : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
      sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S)) μ :=
    integrable_sSup_inner_stdGaussian hS_ne hS_bdd
  have hcont_dual : Continuous (fun g : EuclideanSpace ℝ (Fin p) ↦ dualNorm N g) :=
    continuous_dualNorm_groupLassoSeminorm hM hG
  have hdual_le_norm : ∀ g : EuclideanSpace ℝ (Fin p), dualNorm N g ≤ ‖g‖ := by
    intro g
    rw [dualNorm_groupLassoSeminorm hM hG]
    exact Finset.sup'_le hM_ne _ fun i _ ↦ groupBlockNorm_le_norm (G i) g
  have hint_dual : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ dualNorm N g) μ := by
    refine (IsGaussian.integrable_id (μ := μ)).norm.mono' hcont_dual.aestronglyMeasurable
      (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (dualNorm_nonneg N g)]
    exact hdual_le_norm g
  have hint_normSq : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖g‖ ^ 2) μ := by
    have heq : (fun g : EuclideanSpace ℝ (Fin p) ↦ ‖g‖ ^ 2) =
        fun g ↦ ∑ j : Fin p, (g j) ^ 2 := by
      funext g; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hmem := (TauCeti.Probability.memLp_inner_stdGaussian
      (EuclideanSpace.basisFun (Fin p) ℝ j) 2 (by simp)).integrable_sq
    exact hmem.congr (.of_forall fun g ↦ by simp only [EuclideanSpace.basisFun_inner])
  have hint_dualSq : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦ dualNorm N g ^ 2) μ := by
    refine hint_normSq.mono' (hcont_dual.pow 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (dualNorm_nonneg N g) (hdual_le_norm g) 2
  have hjensen : (∫ g, dualNorm N g ∂μ) ^ 2 ≤ ∫ g, dualNorm N g ^ 2 ∂μ := by
    simpa only [Function.id_comp] using (convexOn_pow 2).map_integral_le
      (continuous_pow 2).continuousOn isClosed_Ici (.of_forall fun g ↦ dualNorm_nonneg N g)
      hint_dual hint_dualSq
  have hZ_int : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
      Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2)) μ := by
    have hcontZ : Continuous (fun g : EuclideanSpace ℝ (Fin p) ↦
        Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2)) :=
      continuous_finset_sup' Finset.univ hM_ne _ fun i _ ↦ by fun_prop
    refine hint_normSq.mono' hcontZ.aestronglyMeasurable (.of_forall fun g ↦ ?_)
    have hnn : 0 ≤ Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2) :=
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans
        (Finset.le_sup' (fun i ↦ ∑ j ∈ G i, (g j) ^ 2) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le hM_ne _ fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j ∈ G i, (g j) ^ 2
        ≤ ∑ j : Fin p, (g j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ∑ j : Fin p, ‖g j‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  have hdualSq_le : ∀ g : EuclideanSpace ℝ (Fin p),
      dualNorm N g ^ 2 ≤ Finset.univ.sup' hM_ne (fun i ↦ ∑ j ∈ G i, (g j) ^ 2) := by
    intro g
    rw [dualNorm_groupLassoSeminorm hM hG]
    obtain ⟨i₀, _, heq⟩ := Finset.univ.exists_mem_eq_sup' hM_ne (fun i ↦ groupBlockNorm (G i) g)
    rw [heq, groupBlockNorm_sq]
    exact Finset.le_sup' (fun i ↦ ∑ j ∈ G i, (g j) ^ 2) (Finset.mem_univ i₀)
  have hmax := integral_sup'_groupNormSq_stdGaussian_le hM G
  have hE_sq : (∫ g, dualNorm N g ∂μ) ^ 2 ≤
      (groupMaxSize hM G : ℝ) + 2 * Real.sqrt ((groupMaxSize hM G : ℝ) * Real.log M) +
        2 * Real.log M :=
    hjensen.trans ((integral_mono hint_dualSq hZ_int hdualSq_le).trans hmax)
  have hE_le : ∫ g, dualNorm N g ∂μ ≤
      Real.sqrt ((groupMaxSize hM G : ℝ) +
        2 * Real.sqrt ((groupMaxSize hM G : ℝ) * Real.log M) + 2 * Real.log M) := by
    rw [← Real.sqrt_sq (integral_nonneg fun g ↦ dualNorm_nonneg N g)]
    exact Real.sqrt_le_sqrt hE_sq
  have hmono_E : ∫ g, sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S) ∂μ ≤ ∫ g, dualNorm N g ∂μ :=
    integral_mono hint_sup hint_dual hpt
  exact mul_le_mul_of_nonneg_left (hmono_E.trans hE_le) (Real.sqrt_nonneg n)

lemma localRadFixedPoint_nonempty_groupLasso {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {γ : ℝ} (hγ : 0 < γ) :
    ({r : ℝ | 0 < r ∧
      localRadComplexity (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) n r ≤
        γ * (n : ℝ) * r}).Nonempty := by
  let B : ℝ := Real.sqrt n * Real.sqrt ((groupMaxSize hM G : ℝ) +
    2 * Real.sqrt ((groupMaxSize hM G : ℝ) * Real.log M) + 2 * Real.log M) + 1
  have hB_pos : 0 < B := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r₀ : ℝ := B / (γ * (n : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos hB_pos (mul_pos hγ hn_pos)
  refine ⟨r₀, hr₀_pos, ?_⟩
  have h1 := localRadComplexity_groupLasso_le hn hM hG hr₀_pos
  have h2 : γ * (n : ℝ) * r₀ = B := by dsimp [r₀]; field_simp [hγ.ne', hn_pos.ne']
  linarith

/-- **Local Rademacher fixed-point upper bound for the group Lasso**:
when `log M ≤ max_i |G_i|`, `r*(γ) ≤ (√5 / γ) √(max_i |G_i| / n)`. -/
theorem localRadFixedPoint_groupLasso_le {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {γ : ℝ} (hγ : 0 < γ)
    (hlog : Real.log M ≤ groupMaxSize hM G) :
    localRadFixedPoint (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) n γ ≤
      (Real.sqrt 5 / γ) * Real.sqrt ((groupMaxSize hM G : ℝ) / n) := by
  set dMax := groupMaxSize hM G
  have hd_pos : 0 < (dMax : ℝ) := Nat.cast_pos.mpr (groupMaxSize_pos hM hG)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r₀ : ℝ := (Real.sqrt 5 / γ) * Real.sqrt ((dMax : ℝ) / n)
  have hr₀_pos : 0 < r₀ := by positivity
  refine localRadFixedPoint_le_of_le hr₀_pos ?_
  have hcomp := localRadComplexity_groupLasso_le hn hM hG hr₀_pos
  have hsqrt_le : Real.sqrt ((dMax : ℝ) * Real.log M) ≤ (dMax : ℝ) := by
    calc Real.sqrt ((dMax : ℝ) * Real.log M)
        ≤ Real.sqrt ((dMax : ℝ) * (dMax : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hd_pos.le)
      _ = (dMax : ℝ) := Real.sqrt_mul_self hd_pos.le
  have hfive : (dMax : ℝ) + 2 * Real.sqrt ((dMax : ℝ) * Real.log M) + 2 * Real.log M ≤
      5 * (dMax : ℝ) := by linarith
  have hbound : Real.sqrt n * Real.sqrt ((dMax : ℝ) +
      2 * Real.sqrt ((dMax : ℝ) * Real.log M) + 2 * Real.log M) ≤
      Real.sqrt 5 * Real.sqrt ((n : ℝ) * (dMax : ℝ)) := by
    calc Real.sqrt n * Real.sqrt ((dMax : ℝ) +
          2 * Real.sqrt ((dMax : ℝ) * Real.log M) + 2 * Real.log M)
        ≤ Real.sqrt n * Real.sqrt (5 * (dMax : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfive) (Real.sqrt_nonneg n)
      _ = Real.sqrt 5 * (Real.sqrt n * Real.sqrt dMax) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ = Real.sqrt 5 * Real.sqrt ((n : ℝ) * (dMax : ℝ)) := by
          rw [← Real.sqrt_mul hn_pos.le]
  have hrhs : γ * (n : ℝ) * r₀ = Real.sqrt 5 * Real.sqrt ((n : ℝ) * (dMax : ℝ)) := by
    dsimp [r₀]
    rw [Real.sqrt_div hd_pos.le]
    have hsq_n : (n : ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
      calc (n : ℝ) * (Real.sqrt n)⁻¹
          = (Real.sqrt n * Real.sqrt n) * (Real.sqrt n)⁻¹ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ = Real.sqrt n := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', mul_one]
    have hmul : (n : ℝ) * (Real.sqrt dMax / Real.sqrt n) = Real.sqrt ((n : ℝ) * dMax) := by
      rw [Real.sqrt_mul hn_pos.le, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, hsq_n]
    calc γ * (n : ℝ) * ((Real.sqrt 5 / γ) * (Real.sqrt dMax / Real.sqrt n))
        = Real.sqrt 5 * ((n : ℝ) * (Real.sqrt dMax / Real.sqrt n)) := by
          field_simp [hγ.ne']
      _ = Real.sqrt 5 * Real.sqrt ((n : ℝ) * (dMax : ℝ)) := by rw [hmul]
  linarith

private lemma integral_norm_stdGaussian_ge {p : ℕ} (hp : 16 ≤ p) :
    Real.sqrt ((p : ℝ) / 2) / 2 ≤
      ∫ g : EuclideanSpace ℝ (Fin p), ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let A : Set (EuclideanSpace ℝ (Fin p)) := {g | (p : ℝ) / 2 < ‖g‖ ^ 2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
  have hchi := measureReal_chiSquared_le_sub_le (d := p) (by omega)
    (t := (p : ℝ) / 16) (by positivity)
  have hval : (p : ℝ) - 2 * Real.sqrt ((p : ℝ) * ((p : ℝ) / 16)) = (p : ℝ) / 2 := by
    have h1 : (p : ℝ) * ((p : ℝ) / 16) = ((p : ℝ) / 4) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity)]; ring
  rw [hval, ← neg_div] at hchi
  have hcompl_eq : Aᶜ = {g : EuclideanSpace ℝ (Fin p) | ‖g‖ ^ 2 ≤ (p : ℝ) / 2} := by
    ext g; simp [A]
  have hA_prob : 1 - Real.exp (-(p : ℝ) / 16) ≤ μ.real A := by
    have h1 : μ.real Aᶜ = 1 - μ.real A := by rw [measureReal_compl hA_meas, probReal_univ]
    rw [hcompl_eq] at h1
    linarith
  have hexp_le : Real.exp (-(p : ℝ) / 16) ≤ 1 / 2 := by
    have hp16 : -(p : ℝ) / 16 ≤ -1 := by
      have : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    exact (Real.exp_le_exp.mpr hp16).trans hinv
  have hA_half : 1 / 2 ≤ μ.real A := by linarith
  have hpt : ∀ g : EuclideanSpace ℝ (Fin p),
      A.indicator (fun _ ↦ Real.sqrt ((p : ℝ) / 2)) g ≤ ‖g‖ := by
    intro g
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_mem hg]
      have hg' : (p : ℝ) / 2 < ‖g‖ ^ 2 := hg
      rw [← Real.sqrt_sq (norm_nonneg g)]
      exact Real.sqrt_le_sqrt hg'.le
    · rw [Set.indicator_of_notMem hg]; exact norm_nonneg g
  have hint_ind : Integrable (A.indicator fun _ : EuclideanSpace ℝ (Fin p) ↦
      Real.sqrt ((p : ℝ) / 2)) μ :=
    (integrable_const _).indicator hA_meas
  have hmono := integral_mono hint_ind (IsGaussian.integrable_id (μ := μ)).norm hpt
  rw [integral_indicator_const _ hA_meas, smul_eq_mul] at hmono
  calc Real.sqrt ((p : ℝ) / 2) / 2
      = (1 / 2) * Real.sqrt ((p : ℝ) / 2) := by ring
    _ ≤ μ.real A * Real.sqrt ((p : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hA_half (Real.sqrt_nonneg _)
    _ ≤ ∫ g, ‖g‖ ∂μ := hmono

/-- Lower bound `1 / √M ≤ r*(γ)` for the group Lasso local Rademacher fixed point when `p` is
large enough relative to `n` and `γ`. -/
theorem inv_sqrt_le_localRadFixedPoint_groupLasso {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {γ : ℝ} (hγ : 0 < γ)
    (hp : 16 ≤ p) (hγp : γ * Real.sqrt n < Real.sqrt ((p : ℝ) / 2) / 2) :
    1 / Real.sqrt M ≤
      localRadFixedPoint (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) n γ := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  let N := groupLassoSeminorm G
  have hne := localRadFixedPoint_nonempty_groupLasso hn hM hG hγ
  refine le_localRadFixedPoint_of_forall_lt hne fun r hr_pos hr_lt ↦ ?_
  let S := localRadSet N μ r
  have hS_ne : S.Nonempty := ⟨0, zero_mem_localRadSet hr_pos.le⟩
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin p))]
    exact ⟨1, fun h hh ↦ by
      have hh' := (mem_localRadSet_iff N μ r h).mp hh
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (groupLassoSeminorm_coercive hG h).trans hh'.1⟩
  have hsym := integral_expect_rademacher_sup_multivariateGaussian (ι := Fin p) hn
    Matrix.PosSemidef.one hS_ne hS_bdd
  rw [multivariateGaussian_zero_one (ι := Fin p)] at hsym
  rw [localRadComplexity_def]
  change γ * (n : ℝ) * r <
    ∫ x : Fin n → EuclideanSpace ℝ (Fin p),
      𝔼 ε : Fin n → ℤˣ, sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' S)
        ∂Measure.pi fun _ : Fin n ↦ μ
  rw [hsym]
  simp_rw [CFC.sqrt_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_le_cs : ∀ h : EuclideanSpace ℝ (Fin p), N h ≤ Real.sqrt M * ‖h‖ := by
    intro h
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin M))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ groupBlockNorm (G i) h)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sum_groupBlockNorm_sq_eq_norm_sq hG h,
      Real.sqrt_sq (norm_nonneg h)] at hcs
    exact hcs
  have hpt : ∀ g : EuclideanSpace ℝ (Fin p),
      r * ‖g‖ ≤ sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S) := by
    intro g
    have hbdd : BddAbove ((fun h ↦ ⟪g, h⟫_ℝ) '' S) := by
      refine ⟨‖g‖, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      have hh' := (mem_localRadSet_iff N μ r h).mp hh
      calc ⟪g, h⟫_ℝ ≤ ‖g‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left
            ((groupLassoSeminorm_coercive hG h).trans hh'.1) (norm_nonneg _)
        _ = ‖g‖ := mul_one _
    rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
    · rw [← hg0, mul_zero]
      exact le_csSup hbdd ⟨0, zero_mem_localRadSet hr_pos.le, by simp⟩
    · let h : EuclideanSpace ℝ (Fin p) := (r / ‖g‖) • g
      have hh_mem : h ∈ S := by
        refine (mem_localRadSet_iff N μ r h).mpr ⟨?_, ?_⟩
        · have hh_norm : ‖h‖ = r := by
            simp only [h, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hr_pos hg_pos)]
            field_simp [hg_pos.ne']
          calc N h ≤ Real.sqrt M * ‖h‖ := hN_le_cs h
            _ = Real.sqrt M * r := by rw [hh_norm]
            _ ≤ Real.sqrt M * (1 / Real.sqrt M) :=
                mul_le_mul_of_nonneg_left hr_lt.le (Real.sqrt_nonneg M)
            _ = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr hM_pos).ne'
        · rw [predNorm_stdGaussian, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hr_pos hg_pos), div_mul_cancel₀ _ hg_pos.ne']
      have hh_val : ⟪g, h⟫_ℝ = r * ‖g‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hg_pos.ne']
      rw [← hh_val]
      exact le_csSup hbdd ⟨h, hh_mem, rfl⟩
  have hint_sup : Integrable (fun g : EuclideanSpace ℝ (Fin p) ↦
      sSup ((fun h ↦ ⟪g, h⟫_ℝ) '' S)) μ :=
    integrable_sSup_inner_stdGaussian hS_ne hS_bdd
  have hmono := integral_mono ((IsGaussian.integrable_id (μ := μ)).norm.const_mul r)
    hint_sup hpt
  rw [integral_const_mul] at hmono
  have hE_ge := integral_norm_stdGaussian_ge hp
  have hstrict : γ * (n : ℝ) * r < Real.sqrt n * (r * ∫ g, ‖g‖ ∂μ) := by
    have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have h1 : γ * Real.sqrt n < ∫ g, ‖g‖ ∂μ := lt_of_lt_of_le hγp hE_ge
    have h2 : (γ * Real.sqrt n) * (Real.sqrt n * r) < (∫ g, ‖g‖ ∂μ) * (Real.sqrt n * r) :=
      mul_lt_mul_of_pos_right h1 (mul_pos hsqrt_n_pos hr_pos)
    have hlhs : (γ * Real.sqrt n) * (Real.sqrt n * r) = γ * (n : ℝ) * r := by
      rw [mul_assoc, ← mul_assoc (Real.sqrt n), Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring
    have hrhs : (∫ g, ‖g‖ ∂μ) * (Real.sqrt n * r) = Real.sqrt n * (r * ∫ g, ‖g‖ ∂μ) := by ring
    linarith
  exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg n))

/-- Positivity of the group Lasso local Rademacher fixed point when `p` is large enough relative
to `n` and `γ`. -/
theorem localRadFixedPoint_groupLasso_pos {n p M : ℕ} (hn : 0 < n) (hM : 0 < M)
    {G : Fin M → Finset (Fin p)} (hG : IsGroupPartition G) {γ : ℝ} (hγ : 0 < γ)
    (hp : 16 ≤ p) (hγp : γ * Real.sqrt n < Real.sqrt ((p : ℝ) / 2) / 2) :
    0 < localRadFixedPoint (groupLassoSeminorm G) (stdGaussian (EuclideanSpace ℝ (Fin p))) n γ :=
  lt_of_lt_of_le (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)))
    (inv_sqrt_le_localRadFixedPoint_groupLasso hn hM hG hγ hp hγp)

end LocalRademacherGroupLasso

end Papers.arxiv_2012_00807
