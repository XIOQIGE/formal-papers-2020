module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.CoordinateTriTensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Section 2.1 Multinomial Bounds, Section 4 Partitioned Tensor Setup, and Appendices A–B

This module formalizes the combinatorial, analytic, and tensor-partitioning infrastructure for
the refined laser method of Alman and Vassilevska Williams (arXiv:2010.05846):

1. **Entropy terms** (`entTerm`): `p ^ (-p)` with the convention `0 ^ 0 = 1`, positivity,
   boundedness, continuity, and quantitative log-ratio bounds.
2. **Section 4 partitioned tensor setup** (`PPartitionedTensor`): a `P`-partitioned coordinate
   3-tensor `T : X × Y × Z → F` with partitions `partX, partY, partZ` into `kX, kY, kZ` parts
   such that every nonzero subtensor `T_{ijk}` satisfies `(i + 1) + (j + 1) + (k + 1) = P`,
   together with support `support`, probability distributions `IsDist`, marginals
   `xMarginal`/`yMarginal`/`zMarginal`, entropy and value factors `alphaN`/`alphaB`/`alphaV`,
   fixed-marginal polytope `sameMarginals` (`D_α`), and maximum entropy `maxBetaN`
   (`max_{β ∈ D_α} β_N`) with compactness and attainment proofs.
3. **Appendix B** (`exists_ratio_rpow_ge_of_sum_le`, `exists_ratio_rpow_ge_of_sum_eq`):
   the power-mean averaging lemma for `a_i^{3/2} / b_i^{1/2}` (both the exact positive
   statement of Lemma B.1 and the zero-safe generalization needed in Step 3 of Theorem 4.1).
4. **Appendix A** (`exists_grid_rounding`, `PPartitionedTensor.exists_grid_rounding`,
   `PPartitionedTensor.alphaN_ratio_bound_of_approx`, and convergence / `2^{± o(n)}` bounds
   for `alphaN`, `alphaB`, `alphaV`, and `maxBetaN`).
5. **Section 2.1 multinomial bounds** (`multinomial_le_prod_entTerm_pow`,
   `prod_entTerm_pow_div_le_multinomial`, `multinomial_entTerm_bounds`,
   `card_fun_hist_eq_multinomial`): Stirling-free two-sided entropy bounds on multinomial
   coefficients and exact histogram fiber counts.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_05846

open Filter Topology PaperLib PaperLib.PiTensorProduct

private lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, b i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, b i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (1 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Entropy factor `p ^ (-p)` -/

section EntropyTerm

/-- Entropy factor `p ^ (-p)` with the convention `0 ^ 0 = 1` (and `1` for `p ≤ 0`). -/
noncomputable def entTerm (p : ℝ) : ℝ := if p ≤ 0 then 1 else p ^ (-p)

/-- Pointwise evaluation formula for `entTerm`. -/
theorem entTerm_apply (p : ℝ) : entTerm p = if p ≤ 0 then 1 else p ^ (-p) := by rfl

@[simp]
theorem entTerm_of_nonpos {p : ℝ} (hp : p ≤ 0) : entTerm p = 1 := by
  rw [entTerm_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

/-- Evaluation `entTerm 0 = 1`. -/
theorem entTerm_zero : entTerm 0 = 1 := entTerm_of_nonpos le_rfl

@[simp]
theorem entTerm_one : entTerm 1 = 1 := by
  rw [entTerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]; simp

/-- Formula for `entTerm p` when `0 < p`. -/
theorem entTerm_of_pos {p : ℝ} (hp : 0 < p) : entTerm p = p ^ (-p) := by
  rw [entTerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp)]

/-- Exponential representation `entTerm p = exp (-p * log p)` for `0 ≤ p`. -/
theorem entTerm_eq_exp_neg_mul_log {p : ℝ} (hp : 0 ≤ p) :
    entTerm p = Real.exp (-(p * Real.log p)) := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp
  · rw [entTerm_of_pos hpos, Real.rpow_def_of_pos hpos]; ring_nf

/-- `entTerm p` is strictly positive for every real `p`. -/
theorem entTerm_pos (p : ℝ) : 0 < entTerm p := by
  by_cases hp : p ≤ 0
  · simp [hp]
  · rw [entTerm_of_pos (lt_of_not_ge hp)]; exact Real.rpow_pos_of_pos (lt_of_not_ge hp) _

/-- `1 ≤ entTerm p` for `p ∈ [0, 1]`. -/
theorem one_le_entTerm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 1 ≤ entTerm p := by
  rw [entTerm_eq_exp_neg_mul_log hp0, Real.one_le_exp_iff]
  rcases eq_or_lt_of_le hp0 with rfl | _
  · simp
  · nlinarith [Real.log_nonpos hp0 hp1]

/-- Elementary upper bound `-(p * log p) ≤ exp (-1)` for all `0 ≤ p`. -/
theorem neg_mul_log_le_exp_neg_one {p : ℝ} (hp : 0 ≤ p) : -(p * Real.log p) ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp [Real.exp_nonneg]
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 / (Real.exp 1 * p) by positivity)
    rw [Real.log_div one_ne_zero (mul_ne_zero he.ne' hpos.ne'), Real.log_one,
      Real.log_mul he.ne' hpos.ne', Real.log_exp] at hlog
    have h2 := mul_le_mul_of_nonneg_left (show -Real.log p ≤ 1 / (Real.exp 1 * p) by linarith)
      hpos.le
    have h3 : p * (1 / (Real.exp 1 * p)) = Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [hpos.ne', he.ne']
    linarith

/-- Uniform upper bound `entTerm p ≤ exp (exp (-1))` for all `0 ≤ p`. -/
theorem entTerm_le_exp_inv_e {p : ℝ} (hp : 0 ≤ p) : entTerm p ≤ Real.exp (Real.exp (-1)) := by
  rw [entTerm_eq_exp_neg_mul_log hp]; exact Real.exp_le_exp.mpr (neg_mul_log_le_exp_neg_one hp)

/-- `entTerm` is continuous on all of `ℝ`. -/
theorem continuous_entTerm : Continuous entTerm := by
  have heq : entTerm = fun p : ℝ ↦ Real.exp (-(max p 0 * Real.log (max p 0))) := by
    ext p; by_cases hp : p ≤ 0
    · rw [entTerm_of_nonpos hp, max_eq_right hp]; simp
    · rw [entTerm_eq_exp_neg_mul_log (le_of_not_ge hp), max_eq_left (le_of_not_ge hp)]
  rw [heq]
  exact Real.continuous_exp.comp
    (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg

/-- Quantitative log-Lipschitz bound for `p ↦ p * log p` away from `0`: if `p / 2 ≤ q ≤ 2 * p`
for `p > 0`, then `|q * log q - p * log p| ≤ (2 + max |log (p / 2)| |log (2 * p)|) * |q - p|`. -/
theorem abs_mul_log_sub_le {p q : ℝ} (hp : 0 < p) (hq1 : p / 2 ≤ q) (hq2 : q ≤ 2 * p) :
    |q * Real.log q - p * Real.log p| ≤
      (2 + max |Real.log (p / 2)| |Real.log (2 * p)|) * |q - p| := by
  have hq : 0 < q := by linarith
  have hsplit : q * Real.log q - p * Real.log p =
      p * Real.log (q / p) + (q - p) * Real.log q := by rw [Real.log_div hq.ne' hp.ne']; ring
  have hpart1 : |p * Real.log (q / p)| ≤ 2 * |q - p| := by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
      have hdiv : Real.log (p / q) = -Real.log (q / p) := by
        rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']; ring
      have h1 : -Real.log (q / p) ≤ (p - q) / q := by
        have : p / q - 1 = (p - q) / q := by field_simp [hq.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hp.le
      have habs : p - q ≤ |q - p| := by rw [abs_sub_comm]; exact le_abs_self _
      have h4 : (p / q) * (p - q) ≤ 2 * |q - p| :=
        (mul_le_mul_of_nonneg_left habs (div_pos hp hq).le).trans
          (mul_le_mul_of_nonneg_right ((div_le_iff₀ hq).mpr (by linarith)) (abs_nonneg _))
      have h3 : p * ((p - q) / q) = (p / q) * (p - q) := by ring
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
      have h2 : p * (q / p - 1) = q - p := by field_simp [hp.ne']
      linarith [le_abs_self (q - p), abs_nonneg (q - p)]
  have hlogq : |Real.log q| ≤ max |Real.log (p / 2)| |Real.log (2 * p)| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le _).trans (Real.log_le_log (by linarith) hq1)),
      (Real.log_le_log hq hq2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hpart2 : |(q - p) * Real.log q| ≤ max |Real.log (p / 2)| |Real.log (2 * p)| * |q - p| := by
    rw [abs_mul, mul_comm |q - p|]; exact mul_le_mul_of_nonneg_right hlogq (abs_nonneg _)
  rw [hsplit]; linarith [abs_add_le (p * Real.log (q / p)) ((q - p) * Real.log q)]

/-- Quantitative exponential ratio bound for `entTerm p / entTerm q` when `p / 2 ≤ q ≤ 2 * p`. -/
theorem entTerm_div_bounds {p q : ℝ} (hp : 0 < p) (hq1 : p / 2 ≤ q) (hq2 : q ≤ 2 * p) :
    Real.exp (-(2 + max |Real.log (p / 2)| |Real.log (2 * p)|) * |q - p|) ≤
        entTerm p / entTerm q ∧
      entTerm p / entTerm q ≤
        Real.exp ((2 + max |Real.log (p / 2)| |Real.log (2 * p)|) * |q - p|) := by
  have hq : 0 < q := by linarith
  have hratio : entTerm p / entTerm q = Real.exp (q * Real.log q - p * Real.log p) := by
    rw [entTerm_eq_exp_neg_mul_log hp.le, entTerm_eq_exp_neg_mul_log hq.le, ← Real.exp_sub]
    congr 1; ring
  have habs := abs_le.mp (abs_mul_log_sub_le hp hq1 hq2)
  rw [hratio]; exact ⟨Real.exp_le_exp.mpr (by linarith [habs.1]), Real.exp_le_exp.mpr habs.2⟩

end EntropyTerm

/-! ### Section 4: `P`-partitioned tensors and distribution parameters -/

section PartitionedTensor

/-- A `P`-partitioned coordinate 3-tensor over a field `F`, with variable sets `X, Y, Z`
partitioned into `kX, kY, kZ` parts such that every nonzero subtensor `T_{ijk}` satisfies
`(i + 1) + (j + 1) + (k + 1) = P` (1-indexed, matching `[k_X] × [k_Y] × [k_Z]`). -/
structure PPartitionedTensor (F : Type*) [Field F] where
  /-- First-mode variable index type. -/
  X : Type*
  /-- Second-mode variable index type. -/
  Y : Type*
  /-- Third-mode variable index type. -/
  Z : Type*
  /-- Finiteness instance on `X`. -/
  [fintypeX : Fintype X]
  /-- Finiteness instance on `Y`. -/
  [fintypeY : Fintype Y]
  /-- Finiteness instance on `Z`. -/
  [fintypeZ : Fintype Z]
  /-- Decidable equality on `X`. -/
  [decEqX : DecidableEq X]
  /-- Decidable equality on `Y`. -/
  [decEqY : DecidableEq Y]
  /-- Decidable equality on `Z`. -/
  [decEqZ : DecidableEq Z]
  /-- Underlying coordinate 3-tensor `T : X × Y × Z → F`. -/
  T : X × Y × Z → F
  /-- Number of parts in the partition of `X`. -/
  kX : ℕ
  /-- Number of parts in the partition of `Y`. -/
  kY : ℕ
  /-- Number of parts in the partition of `Z`. -/
  kZ : ℕ
  /-- Positivity of `kX`. -/
  hkX : 0 < kX
  /-- Positivity of `kY`. -/
  hkY : 0 < kY
  /-- Positivity of `kZ`. -/
  hkZ : 0 < kZ
  /-- Partition map on `X`. -/
  partX : X → Fin kX
  /-- Partition map on `Y`. -/
  partY : Y → Fin kY
  /-- Partition map on `Z`. -/
  partZ : Z → Fin kZ
  /-- Integer sum parameter `P` for 1-indexed nonzero subtensors. -/
  P : ℤ
  /-- Every nonzero subtensor `T_{ijk}` satisfies `(i + 1) + (j + 1) + (k + 1) = P`. -/
  hP : ∀ i : Fin kX, ∀ j : Fin kY, ∀ k : Fin kZ,
    triRestrictSub T {x | partX x = i} {y | partY y = j} {z | partZ z = k} ≠ 0 →
    (i.1 : ℤ) + 1 + ((j.1 : ℤ) + 1) + ((k.1 : ℤ) + 1) = P

namespace PPartitionedTensor

variable {F : Type*} [Field F]

/-- The `(i, j, k)` subtensor `T_{ijk} = T|_{X_i, Y_j, Z_k}` of a `P`-partitioned tensor. -/
def subtensor (P : PPartitionedTensor F) (i : Fin P.kX) (j : Fin P.kY) (k : Fin P.kZ) :
    {x : P.X // P.partX x = i} × {y : P.Y // P.partY y = j} × {z : P.Z // P.partZ z = k} → F :=
  triRestrictSub P.T {x | P.partX x = i} {y | P.partY y = j} {z | P.partZ z = k}

@[simp]
theorem subtensor_apply (P : PPartitionedTensor F) (i : Fin P.kX) (j : Fin P.kY) (k : Fin P.kZ)
    (x : {x : P.X // P.partX x = i}) (y : {y : P.Y // P.partY y = j})
    (z : {z : P.Z // P.partZ z = k}) : P.subtensor i j k (x, y, z) = P.T (x.1, y.1, z.1) := by
  exact triRestrictSub_apply P.T {x | P.partX x = i} {y | P.partY y = j} {z | P.partZ z = k} x y z

/-- Characterization of nonvanishing subtensors `T_{ijk} ≠ 0`. -/
theorem subtensor_ne_zero_iff (P : PPartitionedTensor F) (i : Fin P.kX) (j : Fin P.kY)
    (k : Fin P.kZ) :
    P.subtensor i j k ≠ 0 ↔
      ∃ x y z, P.partX x = i ∧ P.partY y = j ∧ P.partZ z = k ∧ P.T (x, y, z) ≠ 0 := by
  constructor
  · intro h; by_contra hnone; push Not at hnone
    apply h; ext ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩; rw [P.subtensor_apply]; exact hnone x y z hx hy hz
  · rintro ⟨x, y, z, hx, hy, hz, hT⟩ hzero
    have hval := congrFun hzero (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩)
    rw [P.subtensor_apply] at hval; exact hT hval

/-- The support `S` of triples `(i, j, k)` whose subtensor `T_{ijk}` is nonzero. -/
noncomputable def support (P : PPartitionedTensor F) :
    Finset (Fin P.kX × Fin P.kY × Fin P.kZ) := by
  classical exact Finset.univ.filter fun t ↦ P.subtensor t.1 t.2.1 t.2.2 ≠ 0

@[simp]
theorem mem_support_iff (P : PPartitionedTensor F) (t : Fin P.kX × Fin P.kY × Fin P.kZ) :
    t ∈ P.support ↔ P.subtensor t.1 t.2.1 t.2.2 ≠ 0 := by classical simp [support]

/-- Every triple `(i, j, k) ∈ S` satisfies `(i + 1) + (j + 1) + (k + 1) = P`. -/
theorem sum_indices_eq_P (P : PPartitionedTensor F) {t : Fin P.kX × Fin P.kY × Fin P.kZ}
    (ht : t ∈ P.support) :
    (t.1.1 : ℤ) + 1 + ((t.2.1.1 : ℤ) + 1) + ((t.2.2.1 : ℤ) + 1) = P.P :=
  P.hP t.1 t.2.1 t.2.2 ((P.mem_support_iff t).mp ht)

/-- If `(i, j, k) ∉ S`, then `T (x, y, z) = 0` for all `x ∈ X_i, y ∈ Y_j, z ∈ Z_k`. -/
theorem apply_eq_zero_of_not_mem_support (P : PPartitionedTensor F)
    {i : Fin P.kX} {j : Fin P.kY} {k : Fin P.kZ} (h : (i, j, k) ∉ P.support)
    {x : P.X} {y : P.Y} {z : P.Z}
    (hx : P.partX x = i) (hy : P.partY y = j) (hz : P.partZ z = k) : P.T (x, y, z) = 0 := by
  by_contra hne
  exact h ((P.mem_support_iff (i, j, k)).mpr
    ((P.subtensor_ne_zero_iff i j k).mpr ⟨x, y, z, hx, hy, hz, hne⟩))

/-- A probability distribution `α ∈ D` supported on `P.support`. -/
def IsDist (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : Prop :=
  (∀ t, 0 ≤ α t) ∧ (∀ t, t ∉ P.support → α t = 0) ∧ ∑ t ∈ P.support, α t = 1

/-- Logical characterization of `P.IsDist α`. -/
theorem isDist_iff (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.IsDist α ↔
      (∀ t, 0 ≤ α t) ∧ (∀ t, t ∉ P.support → α t = 0) ∧ ∑ t ∈ P.support, α t = 1 := by rfl

section DistAPI

variable {P : PPartitionedTensor F} {α β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}

/-- Every probability weight `α t` is nonnegative. -/
theorem IsDist.nonneg (hα : P.IsDist α) (t : Fin P.kX × Fin P.kY × Fin P.kZ) : 0 ≤ α t := hα.1 t

/-- A distribution `α` vanishes outside `P.support`. -/
theorem IsDist.eq_zero_of_not_mem (hα : P.IsDist α) {t : Fin P.kX × Fin P.kY × Fin P.kZ}
    (ht : t ∉ P.support) : α t = 0 := hα.2.1 t ht

/-- A distribution `α` sums to `1` over `P.support`. -/
theorem IsDist.sum_support_eq_one (hα : P.IsDist α) : ∑ t ∈ P.support, α t = 1 := hα.2.2

/-- A distribution `α` sums to `1` over the full product type. -/
theorem IsDist.sum_univ_eq_one (hα : P.IsDist α) :
    ∑ t : Fin P.kX × Fin P.kY × Fin P.kZ, α t = 1 := by
  rw [← hα.sum_support_eq_one]
  exact (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ hα.eq_zero_of_not_mem ht).symm

/-- Every probability weight `α t` is at most `1`. -/
theorem IsDist.le_one (hα : P.IsDist α) (t : Fin P.kX × Fin P.kY × Fin P.kZ) : α t ≤ 1 := by
  rw [← hα.sum_univ_eq_one]
  exact Finset.single_le_sum (fun s _ ↦ hα.nonneg s) (Finset.mem_univ t)

/-- Existence of a distribution implies `P.support` is nonempty. -/
theorem IsDist.support_nonempty (hα : P.IsDist α) : P.support.Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsum := hα.sum_support_eq_one; rw [hempty, Finset.sum_empty] at hsum; norm_num at hsum

end DistAPI

/-- `X`-marginal `α_{X_i} = ∑_{j, k} α(i, j, k)`. -/
def xMarginal (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (i : Fin P.kX) : ℝ := ∑ j : Fin P.kY, ∑ k : Fin P.kZ, α (i, j, k)

@[simp]
theorem xMarginal_apply (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (i : Fin P.kX) : P.xMarginal α i = ∑ j : Fin P.kY, ∑ k : Fin P.kZ, α (i, j, k) := by rfl

/-- `Y`-marginal `α_{Y_j} = ∑_{i, k} α(i, j, k)`. -/
def yMarginal (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (j : Fin P.kY) : ℝ := ∑ i : Fin P.kX, ∑ k : Fin P.kZ, α (i, j, k)

@[simp]
theorem yMarginal_apply (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (j : Fin P.kY) : P.yMarginal α j = ∑ i : Fin P.kX, ∑ k : Fin P.kZ, α (i, j, k) := by rfl

/-- `Z`-marginal `α_{Z_k} = ∑_{i, j} α(i, j, k)`. -/
def zMarginal (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (k : Fin P.kZ) : ℝ := ∑ i : Fin P.kX, ∑ j : Fin P.kY, α (i, j, k)

@[simp]
theorem zMarginal_apply (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (k : Fin P.kZ) : P.zMarginal α k = ∑ i : Fin P.kX, ∑ j : Fin P.kY, α (i, j, k) := by rfl

section MarginalAPI

variable {P : PPartitionedTensor F} {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}

/-- Nonnegativity of `xMarginal`. -/
theorem xMarginal_nonneg (hα : P.IsDist α) (i : Fin P.kX) : 0 ≤ P.xMarginal α i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hα.nonneg _

/-- Nonnegativity of `yMarginal`. -/
theorem yMarginal_nonneg (hα : P.IsDist α) (j : Fin P.kY) : 0 ≤ P.yMarginal α j :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hα.nonneg _

/-- Nonnegativity of `zMarginal`. -/
theorem zMarginal_nonneg (hα : P.IsDist α) (k : Fin P.kZ) : 0 ≤ P.zMarginal α k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hα.nonneg _

/-- The `X`-marginal sums to `1`. -/
theorem sum_xMarginal_eq_one (hα : P.IsDist α) : ∑ i : Fin P.kX, P.xMarginal α i = 1 := by
  rw [← hα.sum_univ_eq_one]; simp only [xMarginal_apply]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]

/-- The `Y`-marginal sums to `1`. -/
theorem sum_yMarginal_eq_one (hα : P.IsDist α) : ∑ j : Fin P.kY, P.yMarginal α j = 1 := by
  rw [← hα.sum_univ_eq_one]; simp only [yMarginal_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]

/-- The `Z`-marginal sums to `1`. -/
theorem sum_zMarginal_eq_one (hα : P.IsDist α) : ∑ k : Fin P.kZ, P.zMarginal α k = 1 := by
  rw [← hα.sum_univ_eq_one]; simp only [zMarginal_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Each `X`-marginal entry is at most `1`. -/
theorem xMarginal_le_one (hα : P.IsDist α) (i : Fin P.kX) : P.xMarginal α i ≤ 1 := by
  rw [← sum_xMarginal_eq_one hα]
  exact Finset.single_le_sum (fun i' _ ↦ xMarginal_nonneg hα i') (Finset.mem_univ i)

/-- Each `Y`-marginal entry is at most `1`. -/
theorem yMarginal_le_one (hα : P.IsDist α) (j : Fin P.kY) : P.yMarginal α j ≤ 1 := by
  rw [← sum_yMarginal_eq_one hα]
  exact Finset.single_le_sum (fun j' _ ↦ yMarginal_nonneg hα j') (Finset.mem_univ j)

/-- Each `Z`-marginal entry is at most `1`. -/
theorem zMarginal_le_one (hα : P.IsDist α) (k : Fin P.kZ) : P.zMarginal α k ≤ 1 := by
  rw [← sum_zMarginal_eq_one hα]
  exact Finset.single_le_sum (fun k' _ ↦ zMarginal_nonneg hα k') (Finset.mem_univ k)

end MarginalAPI

/-- Continuity of `P.xMarginal`. -/
theorem continuous_xMarginal (P : PPartitionedTensor F) :
    Continuous (P.xMarginal : (Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) → Fin P.kX → ℝ) :=
  continuous_pi fun i ↦ continuous_finset_sum_real _ fun j _ ↦
    continuous_finset_sum_real _ fun k _ ↦ continuous_apply (i, j, k)

/-- Continuity of `P.yMarginal`. -/
theorem continuous_yMarginal (P : PPartitionedTensor F) :
    Continuous (P.yMarginal : (Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) → Fin P.kY → ℝ) :=
  continuous_pi fun j ↦ continuous_finset_sum_real _ fun i _ ↦
    continuous_finset_sum_real _ fun k _ ↦ continuous_apply (i, j, k)

/-- Continuity of `P.zMarginal`. -/
theorem continuous_zMarginal (P : PPartitionedTensor F) :
    Continuous (P.zMarginal : (Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) → Fin P.kZ → ℝ) :=
  continuous_pi fun k ↦ continuous_finset_sum_real _ fun i _ ↦
    continuous_finset_sum_real _ fun j _ ↦ continuous_apply (i, j, k)

/-- Entropy factor `α_N = ∏_{t ∈ S} α(t)^{-α(t)}` with `0^0 = 1`. -/
noncomputable def alphaN (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
  ∏ t ∈ P.support, entTerm (α t)

@[simp]
theorem alphaN_apply (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.alphaN α = ∏ t ∈ P.support, entTerm (α t) := by rfl

/-- Block-count entropy factor
`α_B = (∏_i α_{X_i}^{-α_{X_i}})^{1/3} · (∏_j α_{Y_j}^{-α_{Y_j}})^{1/3} ·
(∏_k α_{Z_k}^{-α_{Z_k}})^{1/3}`. -/
noncomputable def alphaB (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
  (∏ i : Fin P.kX, entTerm (P.xMarginal α i)) ^ ((1 : ℝ) / 3) *
  (∏ j : Fin P.kY, entTerm (P.yMarginal α j)) ^ ((1 : ℝ) / 3) *
  (∏ k : Fin P.kZ, entTerm (P.zMarginal α k)) ^ ((1 : ℝ) / 3)

@[simp]
theorem alphaB_apply (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.alphaB α =
      (∏ i : Fin P.kX, entTerm (P.xMarginal α i)) ^ ((1 : ℝ) / 3) *
      (∏ j : Fin P.kY, entTerm (P.yMarginal α j)) ^ ((1 : ℝ) / 3) *
      (∏ k : Fin P.kZ, entTerm (P.zMarginal α k)) ^ ((1 : ℝ) / 3) := by rfl

/-- Weighted subtensor value product `α_V = ∏_{t ∈ S} V(t)^{α(t)}` for any valuation `V`. -/
noncomputable def alphaV (P : PPartitionedTensor F) (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ := ∏ t ∈ P.support, V t.1 t.2.1 t.2.2 ^ α t

@[simp]
theorem alphaV_apply (P : PPartitionedTensor F) (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.alphaV V α = ∏ t ∈ P.support, V t.1 t.2.1 t.2.2 ^ α t := by rfl

/-- Positivity of `P.alphaN α`. -/
theorem alphaN_pos (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    0 < P.alphaN α := Finset.prod_pos fun t _ ↦ entTerm_pos (α t)

/-- Lower bound `1 ≤ P.alphaN α` for any distribution `α`. -/
theorem one_le_alphaN {P : PPartitionedTensor F} {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hα : P.IsDist α) : 1 ≤ P.alphaN α :=
  one_le_finset_prod_real P.support fun t _ ↦ one_le_entTerm (hα.nonneg t) (hα.le_one t)

/-- Uniform upper bound on `P.alphaN α` in terms of `P.support.card`. -/
theorem alphaN_le_exp {P : PPartitionedTensor F} {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hα : P.IsDist α) : P.alphaN α ≤ Real.exp (Real.exp (-1)) ^ P.support.card :=
  (finset_prod_le_prod_real P.support (fun _ _ ↦ (entTerm_pos _).le) fun t _ ↦
    entTerm_le_exp_inv_e (hα.nonneg t)).trans_eq (by simp)

/-- Positivity of `P.alphaB α`. -/
theorem alphaB_pos (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    0 < P.alphaB α := by
  rw [alphaB_apply]; refine mul_pos (mul_pos ?_ ?_) ?_ <;>
    exact Real.rpow_pos_of_pos (Finset.prod_pos fun _ _ ↦ entTerm_pos _) _

/-- Lower bound `1 ≤ P.alphaB α` for any distribution `α`. -/
theorem one_le_alphaB {P : PPartitionedTensor F} {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hα : P.IsDist α) : 1 ≤ P.alphaB α := by
  rw [alphaB_apply]
  have hX := Real.one_le_rpow (one_le_finset_prod_real Finset.univ fun i _ ↦
    one_le_entTerm (xMarginal_nonneg hα i) (xMarginal_le_one hα i)) (by norm_num : (0 : ℝ) ≤ 1/3)
  have hY := Real.one_le_rpow (one_le_finset_prod_real Finset.univ fun j _ ↦
    one_le_entTerm (yMarginal_nonneg hα j) (yMarginal_le_one hα j)) (by norm_num : (0 : ℝ) ≤ 1/3)
  have hZ := Real.one_le_rpow (one_le_finset_prod_real Finset.univ fun k _ ↦
    one_le_entTerm (zMarginal_nonneg hα k) (zMarginal_le_one hα k)) (by norm_num : (0 : ℝ) ≤ 1/3)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hX hY) hZ

/-- Cube identity `(α_B)^3 = (∏_i α_{X_i}^{-α_{X_i}}) (∏_j α_{Y_j}^{-α_{Y_j}})
(∏_k α_{Z_k}^{-α_{Z_k}})`. -/
theorem alphaB_pow_three (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.alphaB α ^ 3 =
      (∏ i : Fin P.kX, entTerm (P.xMarginal α i)) *
      (∏ j : Fin P.kY, entTerm (P.yMarginal α j)) *
      (∏ k : Fin P.kZ, entTerm (P.zMarginal α k)) := by
  have hpow : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := fun {x} hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [alphaB_apply, mul_pow, mul_pow, hpow (Finset.prod_pos fun _ _ ↦ entTerm_pos _).le,
    hpow (Finset.prod_pos fun _ _ ↦ entTerm_pos _).le,
    hpow (Finset.prod_pos fun _ _ ↦ entTerm_pos _).le]

/-- Nonnegativity of `P.alphaV V α` for nonnegative subtensor valuations `V`. -/
theorem alphaV_nonneg {P : PPartitionedTensor F} {V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ}
    (hV : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    0 ≤ P.alphaV V α := Finset.prod_nonneg fun t ht ↦ Real.rpow_nonneg (hV t ht) _

/-- Strict positivity of `P.alphaV V α` when `V` is positive on positive-weight triples. -/
theorem alphaV_pos {P : PPartitionedTensor F} {V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ}
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hV : ∀ t ∈ P.support, 0 < α t → 0 < V t.1 t.2.1 t.2.2) (hα : P.IsDist α) :
    0 < P.alphaV V α := Finset.prod_pos fun t ht ↦ by
  rcases eq_or_lt_of_le (hα.nonneg t) with hzero | hpos
  · rw [← hzero, Real.rpow_zero]; exact zero_lt_one
  · exact Real.rpow_pos_of_pos (hV t ht hpos) _

/-- Continuity of `P.alphaN`. -/
theorem continuous_alphaN (P : PPartitionedTensor F) : Continuous P.alphaN :=
  continuous_finset_prod_real _ fun t _ ↦ continuous_entTerm.comp (continuous_apply t)

/-- Continuity of `P.alphaB`. -/
theorem continuous_alphaB (P : PPartitionedTensor F) : Continuous P.alphaB := by
  have hX := continuous_finset_prod_real Finset.univ fun i _ ↦
    continuous_entTerm.comp ((continuous_apply i).comp P.continuous_xMarginal)
  have hY := continuous_finset_prod_real Finset.univ fun j _ ↦
    continuous_entTerm.comp ((continuous_apply j).comp P.continuous_yMarginal)
  have hZ := continuous_finset_prod_real Finset.univ fun k _ ↦
    continuous_entTerm.comp ((continuous_apply k).comp P.continuous_zMarginal)
  exact ((hX.rpow_const fun _ ↦ Or.inl (Finset.prod_pos fun _ _ ↦ entTerm_pos _).ne').mul
    (hY.rpow_const fun _ ↦ Or.inl (Finset.prod_pos fun _ _ ↦ entTerm_pos _).ne')).mul
    (hZ.rpow_const fun _ ↦ Or.inl (Finset.prod_pos fun _ _ ↦ entTerm_pos _).ne')

/-- The fixed-marginal polytope `D_α = {β ∈ D | β_X = α_X, β_Y = α_Y, β_Z = α_Z}`. -/
def sameMarginals (P : PPartitionedTensor F) (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    Set (Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :=
  {β | P.IsDist β ∧ P.xMarginal β = P.xMarginal α ∧
    P.yMarginal β = P.yMarginal α ∧ P.zMarginal β = P.zMarginal α}

@[simp]
theorem mem_sameMarginals_iff (P : PPartitionedTensor F)
    (α β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    β ∈ P.sameMarginals α ↔ P.IsDist β ∧ P.xMarginal β = P.xMarginal α ∧
      P.yMarginal β = P.yMarginal α ∧ P.zMarginal β = P.zMarginal α := by rfl

/-- Reflexivity `α ∈ P.sameMarginals α` for any distribution `α`. -/
theorem self_mem_sameMarginals {P : PPartitionedTensor F}
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : P.IsDist α) :
    α ∈ P.sameMarginals α := ⟨hα, rfl, rfl, rfl⟩

/-- Compactness of the distribution simplex `D = {β | P.IsDist β}`. -/
theorem isCompact_distSet (P : PPartitionedTensor F) :
    IsCompact {β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ | P.IsDist β} := by
  have hsub : {β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ | P.IsDist β} ⊆
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun _ hβ t _ ↦ ⟨hβ.nonneg t, hβ.le_one t⟩
  have hclosed : IsClosed {β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ | P.IsDist β} := by
    have heq : {β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ | P.IsDist β} =
        ((⋂ t, {β | 0 ≤ β t}) ∩ (⋂ (t) (_ : t ∉ P.support), {β | β t = 0})) ∩
        {β | ∑ t ∈ P.support, β t = 1} := by ext β; simp [IsDist, and_assoc]
    rw [heq]
    exact ((isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_apply t)).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply t) continuous_const)).inter
      (isClosed_eq (continuous_finset_sum_real _ fun t _ ↦ continuous_apply t) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Compactness of the fixed-marginal polytope `D_α`. -/
theorem isCompact_sameMarginals (P : PPartitionedTensor F)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : IsCompact (P.sameMarginals α) := by
  have heq : P.sameMarginals α = {β | P.IsDist β} ∩
      (({β | P.xMarginal β = P.xMarginal α} ∩ {β | P.yMarginal β = P.yMarginal α}) ∩
        {β | P.zMarginal β = P.zMarginal α}) := by ext β; simp [sameMarginals, and_assoc]
  rw [heq]
  exact P.isCompact_distSet.inter_right
    (((isClosed_eq P.continuous_xMarginal continuous_const).inter
      (isClosed_eq P.continuous_yMarginal continuous_const)).inter
      (isClosed_eq P.continuous_zMarginal continuous_const))

/-- Maximum entropy factor `max_{β ∈ D_α} β_N`. -/
noncomputable def maxBetaN (P : PPartitionedTensor F)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ := sSup (P.alphaN '' P.sameMarginals α)

/-- Boundedness above of `P.alphaN '' P.sameMarginals α`. -/
theorem bddAbove_alphaN_image_sameMarginals (P : PPartitionedTensor F)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : BddAbove (P.alphaN '' P.sameMarginals α) :=
  ⟨Real.exp (Real.exp (-1)) ^ P.support.card, fun _ ⟨_, hβ, h⟩ ↦ h ▸ alphaN_le_exp hβ.1⟩

section MaxBetaAPI

variable {P : PPartitionedTensor F} {α β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}

/-- `maxBetaN α` is attained by some `β ∈ D_α` whenever `α ∈ D`. -/
theorem exists_maxBetaN_attained (hα : P.IsDist α) :
    ∃ β ∈ P.sameMarginals α, P.alphaN β = P.maxBetaN α := by
  obtain ⟨β, hβ, hmax⟩ := (P.isCompact_sameMarginals α).exists_isMaxOn
    ⟨α, self_mem_sameMarginals hα⟩ P.continuous_alphaN.continuousOn
  refine ⟨β, hβ, le_antisymm (le_csSup (P.bddAbove_alphaN_image_sameMarginals α) ⟨β, hβ, rfl⟩)
    (csSup_le ⟨P.alphaN β, ⟨β, hβ, rfl⟩⟩ fun _ ⟨_, hγ, hγeq⟩ ↦ hγeq ▸ hmax hγ)⟩

/-- Upper bound `P.alphaN β ≤ P.maxBetaN α` for every `β ∈ P.sameMarginals α`. -/
theorem alphaN_le_maxBetaN (hβ : β ∈ P.sameMarginals α) : P.alphaN β ≤ P.maxBetaN α :=
  le_csSup (P.bddAbove_alphaN_image_sameMarginals α) ⟨β, hβ, rfl⟩

/-- Self-bound `P.alphaN α ≤ P.maxBetaN α` for every distribution `α`. -/
theorem alphaN_le_maxBetaN_self (hα : P.IsDist α) : P.alphaN α ≤ P.maxBetaN α :=
  alphaN_le_maxBetaN (self_mem_sameMarginals hα)

/-- Lower bound `1 ≤ P.maxBetaN α` for every distribution `α`. -/
theorem one_le_maxBetaN (hα : P.IsDist α) : 1 ≤ P.maxBetaN α :=
  (one_le_alphaN hα).trans (alphaN_le_maxBetaN_self hα)

/-- Strict positivity `0 < P.maxBetaN α` for every distribution `α`. -/
theorem maxBetaN_pos (hα : P.IsDist α) : 0 < P.maxBetaN α :=
  lt_of_lt_of_le zero_lt_one (one_le_maxBetaN hα)

/-- Invariance of `maxBetaN` on `P.sameMarginals α`. -/
theorem maxBetaN_eq_of_mem_sameMarginals (hβ : β ∈ P.sameMarginals α) :
    P.maxBetaN β = P.maxBetaN α := by
  have hset : P.sameMarginals β = P.sameMarginals α := by
    ext γ; simp [mem_sameMarginals_iff, hβ.2.1, hβ.2.2.1, hβ.2.2.2]
  simp only [maxBetaN, hset]

end MaxBetaAPI

end PPartitionedTensor

end PartitionedTensor

/-! ### Appendix B: Power-mean averaging lemma (`lem:apppowermean`) -/

section AppendixB

/-- Generalized zero-safe version of Lemma B.1 (Appendix B): over any finite nonempty index
type `ι`, if `a, b : ι → ℝ` are nonnegative with `b i = 0 → a i = 0`, `A > 0`, `B > 0`,
`∑ i, a i ≥ |ι| * A`, and `∑ i, b i ≤ |ι| * B`, then there exists `i : ι` with `a i > 0`,
`b i > 0`, and `a i ^ (3 / 2) / b i ^ (1 / 2) ≥ A ^ (3 / 2) / B ^ (1 / 2)`. -/
theorem exists_ratio_rpow_ge_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, b i = 0 → a i = 0)
    (hsa : (Fintype.card ι : ℝ) * A ≤ ∑ i : ι, a i)
    (hsb : ∑ i : ι, b i ≤ (Fintype.card ι : ℝ) * B) :
    ∃ i : ι, 0 < a i ∧ 0 < b i ∧
      A ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2) ≤
        a i ^ ((3 : ℝ) / 2) / b i ^ ((1 : ℝ) / 2) := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcube : (Fintype.card ι : ℝ) * A ^ 3 ≤ ∑ i : ι, a i ^ 3 := by
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
      (w := fun _ : ι ↦ (1 : ℝ) / (Fintype.card ι : ℝ)) (z := a)
      (fun _ _ ↦ by positivity) (by simp [hc_pos.ne']) (fun i _ ↦ ha i) (p := (3 : ℝ))
      (by norm_num)
    have h1 : (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * a i) =
        (∑ i : ι, a i) / (Fintype.card ι : ℝ) := by
      rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
    have h2 : (∑ i : ι, (1 : ℝ) / (Fintype.card ι : ℝ) * a i ^ (3 : ℝ)) =
        (∑ i : ι, a i ^ 3) / (Fintype.card ι : ℝ) := by
      rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Real.rpow_natCast (a i) 3)
    rw [h1, h2] at hmean
    have hle : A ^ (3 : ℕ) ≤ (∑ i : ι, a i ^ 3) / (Fintype.card ι : ℝ) := by
      rw [← Real.rpow_natCast A 3]
      exact (Real.rpow_le_rpow hA.le ((le_div_iff₀ hc_pos).mpr (by linarith)) (by norm_num)).trans
        hmean
    linarith [(le_div_iff₀ hc_pos).mp hle]
  have hex_pos : ∃ i : ι, 0 < a i := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ i : ι, a i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (ha i)
    nlinarith [mul_pos hc_pos hA]
  have hex_poly : ∃ i : ι, 0 < a i ∧ A ^ 3 * b i ≤ a i ^ 3 * B := by
    by_contra hnone; push Not at hnone
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hstrict : ∑ i : ι, a i ^ 3 * B < ∑ i : ι, A ^ 3 * b i := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hnone i₀ hi₀⟩
      rcases eq_or_lt_of_le (ha i) with hz | hp
      · rw [← hz]; simpa using mul_nonneg (pow_nonneg hA.le 3) (hb i)
      · exact (hnone i hp).le
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hstrict
    linarith [mul_le_mul_of_nonneg_left hsb (pow_nonneg hA.le 3),
      mul_le_mul_of_nonneg_right hcube hB.le]
  obtain ⟨i, hai, hpoly⟩ := hex_poly
  have hbi : 0 < b i :=
    (eq_or_lt_of_le (hb i)).elim (fun hz ↦ absurd (hab i hz.symm) hai.ne') id
  refine ⟨i, hai, hbi, ?_⟩
  have hpow3 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = x ^ 3 := fun {x} hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hpow1 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = x := fun {x} hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hsq_le : (A ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2)) ^ 2 ≤
      (a i ^ ((3 : ℝ) / 2) / b i ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [div_pow, div_pow, hpow3 hA.le, hpow1 hB.le, hpow3 hai.le, hpow1 hbi.le,
      div_le_div_iff₀ hB hbi]
    exact hpoly
  have hnonneg : 0 ≤ a i ^ ((3 : ℝ) / 2) / b i ^ ((1 : ℝ) / 2) := by positivity
  nlinarith [sq_nonneg (a i ^ ((3 : ℝ) / 2) / b i ^ ((1 : ℝ) / 2) -
    A ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2))]

/-- Lemma B.1 (`lem:apppowermean`, Appendix B): if `c > 0` and `a_i, b_i, A, B > 0` satisfy
`∑ i, a i = c * A` and `∑ i, b i = c * B`, then some `i : Fin c` satisfies
`a i ^ (3 / 2) / b i ^ (1 / 2) ≥ A ^ (3 / 2) / B ^ (1 / 2)`. -/
theorem exists_ratio_rpow_ge_of_sum_eq {c : ℕ} (hc : 0 < c) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {a b : Fin c → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsa : ∑ i : Fin c, a i = c * A) (hsb : ∑ i : Fin c, b i = c * B) :
    ∃ i : Fin c, A ^ ((3 : ℝ) / 2) / B ^ ((1 : ℝ) / 2) ≤
      a i ^ ((3 : ℝ) / 2) / b i ^ ((1 : ℝ) / 2) := by
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨i, _, _, hle⟩ := exists_ratio_rpow_ge_of_sum_le hA hB
    (fun i ↦ (ha i).le) (fun i ↦ (hb i).le) (fun i h0 ↦ absurd h0 (hb i).ne')
    (by simp [hsa]) (by simp [hsb])
  exact ⟨i, hle⟩

end AppendixB

/-! ### Appendix A: Rounding `α` and continuity / subexponential ratio bounds -/

section AppendixA

/-- Lemma A.1 (Appendix A): Any probability distribution `α` on a finite set `S` can be rounded
to a probability distribution `α'` supported on `S` whose values are integer multiples of `1 / n`,
satisfying `|α t - α' t| < 1 / n` for all `t ∈ S`, and preserving every entry already equal to
an integer multiple of `1 / n` (in particular, preserving zeros). -/
theorem exists_grid_rounding {ι : Type*} (S : Finset ι) (α : ι → ℝ)
    (hα_nonneg : ∀ t ∈ S, 0 ≤ α t) (hα_sum : ∑ t ∈ S, α t = 1) (n : ℕ) (hn : 0 < n) :
    ∃ α' : ι → ℝ,
      (∀ t ∉ S, α' t = 0) ∧ (∀ t ∈ S, ∃ m : ℕ, α' t = (m : ℝ) / n) ∧ (∑ t ∈ S, α' t = 1) ∧
      (∀ t ∈ S, |α t - α' t| < 1 / (n : ℝ)) ∧
      (∀ t ∈ S, (∃ m : ℕ, α t = (m : ℝ) / n) → α' t = α t) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Pnot : ι → Prop := fun t ↦ ¬ ∃ m : ℕ, α t = (m : ℝ) / n
  let S' : Finset ι := S.filter Pnot
  let base : ι → ℕ := fun t ↦ ⌊(n : ℝ) * α t⌋₊
  have hbase_le : ∀ t ∈ S, (base t : ℝ) ≤ (n : ℝ) * α t := fun t ht ↦
    Nat.floor_le (mul_nonneg hn_pos.le (hα_nonneg t ht))
  have hbase_lt : ∀ t ∈ S, (n : ℝ) * α t < (base t : ℝ) + 1 := fun _ _ ↦ Nat.lt_floor_add_one _
  have hbase_eq : ∀ t ∈ S, (∃ m : ℕ, α t = (m : ℝ) / n) → (base t : ℝ) = (n : ℝ) * α t := by
    rintro t _ ⟨m, hm⟩
    have hmul : (n : ℝ) * α t = (m : ℝ) := by rw [hm]; field_simp [hn_pos.ne']
    have hfl : base t = m := by change ⌊(n : ℝ) * α t⌋₊ = m; rw [hmul, Nat.floor_natCast]
    rw [hfl, hmul]
  have hbase_lt_S' : ∀ t ∈ S', (base t : ℝ) < (n : ℝ) * α t := fun t ht ↦
    lt_of_le_of_ne (hbase_le t (Finset.mem_filter.mp ht).1) fun heq ↦
      (Finset.mem_filter.mp ht).2 ⟨base t, (eq_div_iff hn_pos.ne').mpr (by linarith)⟩
  have hsum_base_le : ∑ t ∈ S, base t ≤ n := Nat.cast_le.mp <| by
    calc ((∑ t ∈ S, base t : ℕ) : ℝ) = ∑ t ∈ S, (base t : ℝ) := by push_cast; rfl
      _ ≤ ∑ t ∈ S, (n : ℝ) * α t := Finset.sum_le_sum hbase_le
      _ = (n : ℝ) := by rw [← Finset.mul_sum, hα_sum, mul_one]
  let K : ℕ := n - ∑ t ∈ S, base t
  have hK_le : K ≤ S'.card := (Nat.cast_le (α := ℝ)).mp <| by
    have hK_real : (K : ℝ) = ∑ t ∈ S', ((n : ℝ) * α t - (base t : ℝ)) := by
      calc (K : ℝ) = (n : ℝ) - ∑ t ∈ S, (base t : ℝ) := by
            rw [Nat.cast_sub hsum_base_le, Nat.cast_sum]
        _ = ∑ t ∈ S, (n : ℝ) * α t - ∑ t ∈ S, (base t : ℝ) := by
            rw [← Finset.mul_sum, hα_sum, mul_one]
        _ = ∑ t ∈ S, ((n : ℝ) * α t - (base t : ℝ)) := by rw [Finset.sum_sub_distrib]
        _ = ∑ t ∈ S', ((n : ℝ) * α t - (base t : ℝ)) := by
            refine (Finset.sum_subset (Finset.filter_subset Pnot S) fun t htS htS' ↦ ?_).symm
            have hgrid : ∃ m : ℕ, α t = (m : ℝ) / n := by
              by_contra hnot; exact htS' (Finset.mem_filter.mpr ⟨htS, hnot⟩)
            rw [hbase_eq t htS hgrid, sub_self]
    rw [hK_real]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
      linarith [hbase_lt t (Finset.mem_filter.mp ht).1]).trans_eq (by simp)
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hK_le
  have hU_sub_S : U ⊆ S := hU_sub.trans (Finset.filter_subset Pnot S)
  let α' : ι → ℝ := fun t ↦
    if t ∈ S then ((base t + if t ∈ U then 1 else 0 : ℕ) : ℝ) / (n : ℝ) else 0
  have hpres : ∀ t ∈ S, (∃ m : ℕ, α t = (m : ℝ) / n) → α' t = α t := fun t ht hgrid ↦ by
    have htU : t ∉ U := fun h ↦ (by simp [S', Pnot, ht, hgrid] : t ∉ S') (hU_sub h)
    simp only [α', ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      ite_eq_right_iff.mpr fun h ↦ absurd h htU, add_zero]
    rw [hbase_eq t ht hgrid, mul_div_cancel_left₀ _ hn_pos.ne']
  refine ⟨α', fun t ht ↦ by simp [α', ht],
    fun t ht ↦ ⟨base t + if t ∈ U then 1 else 0, by simp [α', ht]⟩, ?_, ?_, hpres⟩
  · have hsum_U : ∑ t ∈ S, (if t ∈ U then (1 : ℕ) else 0) = K := by
      have hfilt : S.filter (fun t ↦ t ∈ U) = U := Finset.ext fun t ↦ by
        simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hU_sub_S h
      rw [← Finset.card_filter, hfilt, hU_card]
    have hsum_nat : ∑ t ∈ S, (base t + if t ∈ U then 1 else 0) = n := by
      rw [Finset.sum_add_distrib, hsum_U]; exact Nat.add_sub_of_le hsum_base_le
    calc ∑ t ∈ S, α' t = (∑ t ∈ S, ((base t + if t ∈ U then 1 else 0 : ℕ) : ℝ)) / (n : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t ht ↦ by simp [α', ht]
      _ = ((∑ t ∈ S, (base t + if t ∈ U then 1 else 0) : ℕ) : ℝ) / (n : ℝ) := by push_cast; rfl
      _ = 1 := by rw [hsum_nat, div_self hn_pos.ne']
  · intro t ht; by_cases htS' : t ∈ S'
    · have hlt1 : (base t : ℝ) / (n : ℝ) < α t :=
        (div_lt_iff₀ hn_pos).mpr (by linarith [hbase_lt_S' t htS'])
      have hlt2 : α t < ((base t : ℝ) + 1) / (n : ℝ) :=
        (lt_div_iff₀ hn_pos).mpr (by linarith [hbase_lt t ht])
      have hsplit : ((base t : ℝ) + 1) / (n : ℝ) = (base t : ℝ) / (n : ℝ) + 1 / (n : ℝ) :=
        add_div _ _ _
      by_cases htU : t ∈ U
      · rw [show α' t = ((base t : ℝ) + 1) / (n : ℝ) by simp [α', ht, htU], abs_lt]
        constructor <;> linarith [one_div_pos.mpr hn_pos]
      · rw [show α' t = (base t : ℝ) / (n : ℝ) by simp [α', ht, htU], abs_lt]
        constructor <;> linarith [one_div_pos.mpr hn_pos]
    · have hgrid : ∃ m : ℕ, α t = (m : ℝ) / n := by
        by_contra hnot; exact htS' (Finset.mem_filter.mpr ⟨ht, hnot⟩)
      rw [hpres t ht hgrid, sub_self, abs_zero]; exact one_div_pos.mpr hn_pos

/-- Any sequence tending to `1` eventually lies between `2 ^ (-ε * n)` and `2 ^ (ε * n)` for
every `ε > 0`. -/
theorem subexp_bounds_of_tendsto_one {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ f n ∧ f n ≤ (2 : ℝ) ^ (ε * (n : ℝ)) := by
  intro ε hε
  have hband : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / 2 ≤ f n ∧ f n ≤ 2 :=
    (hf.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 2))).mono
      fun _ hn ↦ ⟨hn.1.le, hn.2.le⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [hband, eventually_ge_atTop N] with n hfn hn
  have hen : (1 : ℝ) ≤ ε * (n : ℝ) := by
    linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))]
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
    (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hen)
  have hinv : (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ (1 : ℝ) / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : -(ε * (n : ℝ)) ≤ -(1 : ℝ))).trans (by rw [Real.rpow_neg_one]; norm_num)
  exact ⟨hinv.trans hfn.1, hfn.2.trans htwo⟩

private lemma subexp_ratio_of_tendsto {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (nhds c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ c / f n ∧ c / f n ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
  subexp_bounds_of_tendsto_one <| by
    have h := (tendsto_const_nhds (x := c)).div hf hc.ne'; rw [div_self hc.ne'] at h; exact h

namespace PPartitionedTensor

variable {F : Type*} [Field F]

/-- Lemma A.1 specialized to a `P`-partitioned tensor: any `α ∈ D` can be rounded to `α' ∈ D`
taking values in `(1 / n) ℕ` with `|α t - α' t| < 1 / n` and preserving zeros. -/
theorem exists_grid_rounding (P : PPartitionedTensor F)
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : P.IsDist α) (n : ℕ) (hn : 0 < n) :
    ∃ α' : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ,
      P.IsDist α' ∧ (∀ t ∈ P.support, ∃ m : ℕ, α' t = (m : ℝ) / n) ∧
      (∀ t ∈ P.support, |α t - α' t| < 1 / (n : ℝ)) ∧ (∀ t ∈ P.support, α t = 0 → α' t = 0) := by
  obtain ⟨α', hout, hgrid, hsum, hclose, hpres⟩ :=
    Papers.arxiv_2010_05846.exists_grid_rounding P.support α
      (fun t _ ↦ hα.nonneg t) hα.sum_support_eq_one n hn
  have hnonneg : ∀ t, 0 ≤ α' t := fun t ↦ by
    by_cases ht : t ∈ P.support
    · obtain ⟨m, hm⟩ := hgrid t ht; rw [hm]; positivity
    · rw [hout t ht]
  exact ⟨α', ⟨hnonneg, hout, hsum⟩, hgrid, hclose, fun t ht h0 ↦ by
    rw [hpres t ht ⟨0, by simp [h0]⟩, h0]⟩

section ApproxBounds

variable (P : PPartitionedTensor F) {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}

/-- Lemma A.2 (quantitative `O(1 / n)` form, Appendix A): if `α' n` satisfies
`|α t - α' n t| < 1 / n` for all `t ∈ S` and preserves zeros (`α t = 0 → α' n t = 0`),
then there exists `C ≥ 0` such that eventually `exp (-C / n) ≤ α_N / (α'_n)_N ≤ exp (C / n)`. -/
theorem alphaN_ratio_bound_of_approx (hα : P.IsDist α)
    (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ))
    (hzero : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α' n t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C / (n : ℝ)) ≤ P.alphaN α / P.alphaN (α' n) ∧
      P.alphaN α / P.alphaN (α' n) ≤ Real.exp (C / (n : ℝ)) := by
  classical
  let cTerm : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ := fun t ↦
    if 0 < α t then 2 + max |Real.log (α t / 2)| |Real.log (2 * α t)| else 0
  let C : ℝ := ∑ t ∈ P.support, cTerm t
  have hc_nn : ∀ t, 0 ≤ cTerm t := fun t ↦ by
    by_cases hp : 0 < α t
    · simp only [cTerm, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      linarith [le_trans (abs_nonneg _) (le_max_left |Real.log (α t / 2)| |Real.log (2 * α t)|)]
    · simp [cTerm, hp]
  refine ⟨C, Finset.sum_nonneg fun t _ ↦ hc_nn t, ?_⟩
  have hbound_each : ∀ t ∈ P.support, ∀ᶠ n : ℕ in atTop,
      Real.exp (-cTerm t / (n : ℝ)) ≤ entTerm (α t) / entTerm (α' n t) ∧
      entTerm (α t) / entTerm (α' n t) ≤ Real.exp (cTerm t / (n : ℝ)) := by
    intro t ht; rcases eq_or_lt_of_le (hα.nonneg t) with hz | hpos
    · filter_upwards [hzero] with n hn
      rw [← hz, hn t ht hz.symm, entTerm_zero, div_one, show cTerm t = 0 by simp [cTerm, ← hz]]
      simp
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 / α t)
      filter_upwards [hclose, eventually_ge_atTop (max N 1)] with n hcl hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hn)
      have hsm : 1 / (n : ℝ) ≤ α t / 2 := by
        rw [div_le_div_iff₀ (by linarith) zero_lt_two]
        linarith [(div_lt_iff₀ hpos).mp
          (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))]
      have hlt : |α' n t - α t| < 1 / (n : ℝ) := by rw [abs_sub_comm]; exact hcl t ht
      have hbd := entTerm_div_bounds (q := α' n t) hpos (by linarith [(abs_lt.mp hlt).1])
        (by linarith [(abs_lt.mp hlt).2])
      have hc_eq : cTerm t = 2 + max |Real.log (α t / 2)| |Real.log (2 * α t)| := by
        simp [cTerm, hpos]
      have hmul_le : cTerm t * |α' n t - α t| ≤ cTerm t / (n : ℝ) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlt.le (hc_nn t)
      refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hbd.1, le_trans hbd.2 (Real.exp_le_exp.mpr ?_)⟩
      · rw [← hc_eq, neg_div, neg_mul]; exact neg_le_neg hmul_le
      · rw [← hc_eq]; exact hmul_le
  filter_upwards [(Filter.eventually_all_finset P.support).mpr hbound_each] with n hn
  rw [alphaN_apply, alphaN_apply, ← Finset.prod_div_distrib]
  refine ⟨?_, ?_⟩
  · calc Real.exp (-C / (n : ℝ)) = ∏ t ∈ P.support, Real.exp (-cTerm t / (n : ℝ)) := by
          rw [← Real.exp_sum]; congr 1
          simp only [C, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
      _ ≤ ∏ t ∈ P.support, (entTerm (α t) / entTerm (α' n t)) :=
          finset_prod_le_prod_real P.support (fun _ _ ↦ (Real.exp_pos _).le) fun t ht ↦ (hn t ht).1
  · calc ∏ t ∈ P.support, (entTerm (α t) / entTerm (α' n t))
        ≤ ∏ t ∈ P.support, Real.exp (cTerm t / (n : ℝ)) :=
          finset_prod_le_prod_real P.support
            (fun _ _ ↦ div_nonneg (entTerm_pos _).le (entTerm_pos _).le) fun t ht ↦ (hn t ht).2
      _ = Real.exp (C / (n : ℝ)) := by rw [← Real.exp_sum]; congr 1; simp only [C, Finset.sum_div]

/-- Convergence of approximating distributions `α' n → α` in the product topology. -/
theorem tendsto_dist_of_approx (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ)) :
    Tendsto α' atTop (nhds α) := by
  rw [tendsto_pi_nhds]; intro t
  by_cases ht : t ∈ P.support
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hclose, eventually_ge_atTop (max N 1)] with n hcl hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right _ _) hn)
    have hlt : 1 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      linarith [(div_lt_iff₀ hε).mp
        (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))]
    rw [Real.dist_eq, abs_sub_comm]; exact (hcl t ht).trans hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdist] with n hn
    rw [hα.eq_zero_of_not_mem ht, hn.eq_zero_of_not_mem ht]

/-- Convergence `(α'_n)_N → α_N`. -/
theorem tendsto_alphaN_of_approx (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ)) :
    Tendsto (fun n ↦ P.alphaN (α' n)) atTop (nhds (P.alphaN α)) :=
  P.continuous_alphaN.continuousAt.tendsto.comp (P.tendsto_dist_of_approx hα α' hdist hclose)

/-- Lemma A.2 (Appendix A): `2^{-o(n)} ≤ α_N / (α'_n)_N ≤ 2^{o(n)}`. -/
theorem alphaN_ratio_subexp (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ P.alphaN α / P.alphaN (α' n) ∧
      P.alphaN α / P.alphaN (α' n) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
  subexp_ratio_of_tendsto (P.alphaN_pos α) (P.tendsto_alphaN_of_approx hα α' hdist hclose)

/-- Convergence `(α'_n)_B → α_B`. -/
theorem tendsto_alphaB_of_approx (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ)) :
    Tendsto (fun n ↦ P.alphaB (α' n)) atTop (nhds (P.alphaB α)) :=
  P.continuous_alphaB.continuousAt.tendsto.comp (P.tendsto_dist_of_approx hα α' hdist hclose)

/-- Appendix A: `2^{-o(n)} ≤ α_B / (α'_n)_B ≤ 2^{o(n)}`. -/
theorem alphaB_ratio_subexp (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ P.alphaB α / P.alphaB (α' n) ∧
      P.alphaB α / P.alphaB (α' n) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
  subexp_ratio_of_tendsto (P.alphaB_pos α) (P.tendsto_alphaB_of_approx hα α' hdist hclose)

/-- Convergence `(α'_n)_V → α_V` for any nonnegative subtensor valuation `V`. -/
theorem tendsto_alphaV_of_approx (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (hV : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2) (hα : P.IsDist α)
    (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ))
    (hzero : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α' n t = 0) :
    Tendsto (fun n ↦ P.alphaV V (α' n)) atTop (nhds (P.alphaV V α)) := by
  have hpi := tendsto_pi_nhds.mp (P.tendsto_dist_of_approx hα α' hdist hclose)
  simp only [alphaV_apply]
  refine tendsto_finset_prod_real P.support fun t ht ↦ ?_
  rcases eq_or_lt_of_le (hα.nonneg t) with hz | hpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hzero] with n hn; rw [hn t ht hz.symm, ← hz]
  · rcases eq_or_lt_of_le (hV t ht) with hv0 | hvpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hpi t).eventually (Ioi_mem_nhds hpos)] with n hn
      rw [← hv0, Real.zero_rpow hpos.ne', Real.zero_rpow hn.ne']
    · exact (Real.continuousAt_const_rpow hvpos.ne').tendsto.comp (hpi t)

/-- Appendix A: `2^{-o(n)} ≤ α_V / (α'_n)_V ≤ 2^{o(n)}` whenever `α_V > 0`. -/
theorem alphaV_ratio_subexp (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (hV : ∀ t ∈ P.support, 0 ≤ V t.1 t.2.1 t.2.2) (hα : P.IsDist α) (hVpos : 0 < P.alphaV V α)
    (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ))
    (hzero : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α' n t = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ P.alphaV V α / P.alphaV V (α' n) ∧
      P.alphaV V α / P.alphaV V (α' n) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
  subexp_ratio_of_tendsto hVpos (P.tendsto_alphaV_of_approx V hV hα α' hdist hclose hzero)

private lemma tendsto_eq_of_congr {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {u v : ℕ → α} {x y : α} {f : α → β} (hf : Continuous f)
    (hu : Tendsto u atTop (nhds x)) (hv : Tendsto v atTop (nhds y))
    (heq : ∀ k, f (u k) = f (v k)) : f x = f y :=
  tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu)
    ((hf.continuousAt.tendsto.comp hv).congr fun k ↦ (heq k).symm)

/-- Convergence `max_{β ∈ D_{α'_n}} β_N → max_{β ∈ D_α} β_N` (Appendix A). -/
theorem tendsto_maxBetaN_of_approx (hα : P.IsDist α)
    (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ))
    (hzero : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α' n t = 0) :
    Tendsto (fun n ↦ P.maxBetaN (α' n)) atTop (nhds (P.maxBetaN α)) := by
  classical
  have hα'_tendsto : Tendsto α' atTop (nhds α) := P.tendsto_dist_of_approx hα α' hdist hclose
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlower : ∀ᶠ n : ℕ in atTop, P.maxBetaN α - ε < P.maxBetaN (α' n) := by
    obtain ⟨βstar, hβstar_mem, hβstar_eq⟩ := exists_maxBetaN_attained hα
    let Spos : Finset (Fin P.kX × Fin P.kY × Fin P.kZ) := P.support.filter fun t ↦ 0 < α t
    have hSpos_ne : Spos.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ t ∈ P.support, α t = 0 := Finset.sum_eq_zero fun t ht ↦ by
        by_contra hne
        have hmem : t ∈ Spos := Finset.mem_filter.mpr
          ⟨ht, lt_of_le_of_ne (hα.nonneg t) (Ne.symm hne)⟩
        rw [hempty] at hmem; exact Finset.notMem_empty t hmem
      linarith [hα.sum_support_eq_one]
    let m₀ : ℝ := Spos.inf' hSpos_ne α
    have hm₀_pos : 0 < m₀ :=
      (Finset.lt_inf'_iff hSpos_ne).mpr fun _ ht ↦ (Finset.mem_filter.mp ht).2
    let δ : ℕ → ℝ := fun n ↦ ∑ t ∈ P.support, |α' n t - α t|
    have hδ_tendsto : Tendsto δ atTop (nhds 0) := by
      have hpi := tendsto_pi_nhds.mp hα'_tendsto
      simpa [δ] using tendsto_finset_sum_real P.support (b := fun _ ↦ (0 : ℝ)) fun t _ ↦ by
        simpa using ((hpi t).sub (tendsto_const_nhds (x := α t))).abs
    let θ : ℕ → ℝ := fun n ↦ min 1 (δ n / m₀)
    have hθ_tendsto : Tendsto θ atTop (nhds 0) := by
      have hdiv : Tendsto (fun n ↦ δ n / m₀) atTop (nhds 0) := by
        simpa using hδ_tendsto.div_const m₀
      simpa [θ, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using
        (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
    let β' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ := fun n t ↦
      (1 - θ n) * βstar t + θ n * α t + (α' n t - α t)
    have hβ'_tendsto : Tendsto β' atTop (nhds βstar) := by
      rw [tendsto_pi_nhds]; intro t
      simpa [β'] using (((((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_tendsto).mul
        (tendsto_const_nhds (x := βstar t))).add
        (hθ_tendsto.mul (tendsto_const_nhds (x := α t)))).add
        ((tendsto_pi_nhds.mp hα'_tendsto t).sub (tendsto_const_nhds (x := α t))))
    have hαN_β'_tendsto : Tendsto (fun n ↦ P.alphaN (β' n)) atTop (nhds (P.maxBetaN α)) := by
      rw [← hβstar_eq]; exact P.continuous_alphaN.continuousAt.tendsto.comp hβ'_tendsto
    have hβ'_mem : ∀ᶠ n : ℕ in atTop, β' n ∈ P.sameMarginals (α' n) := by
      filter_upwards [hdist, hzero, hδ_tendsto.eventually (Iic_mem_nhds hm₀_pos)]
        with n hdn hzn hsm
      have hθ_eq : θ n = δ n / m₀ := min_eq_right ((div_le_one hm₀_pos).mpr hsm)
      have hθ_le1 : θ n ≤ 1 := min_le_left _ _
      have hδ_nn : 0 ≤ δ n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hβ'_nn : ∀ t, 0 ≤ β' n t := fun t ↦ by
        by_cases ht : t ∈ P.support
        · rcases eq_or_lt_of_le (hα.nonneg t) with hz | hpos
          · simp only [β', ← hz, hzn t ht hz.symm, sub_self, mul_zero, add_zero]
            exact mul_nonneg (by linarith) (hβstar_mem.1.nonneg t)
          · have hm₀_le : m₀ ≤ α t := Finset.inf'_le α (Finset.mem_filter.mpr ⟨ht, hpos⟩)
            have habs_le : |α' n t - α t| ≤ δ n :=
              Finset.single_le_sum (f := fun s ↦ |α' n s - α s|) (fun _ _ ↦ abs_nonneg _) ht
            have hθa : δ n ≤ θ n * α t := by
              rw [hθ_eq, div_mul_eq_mul_div, le_div_iff₀ hm₀_pos]
              exact mul_le_mul_of_nonneg_left hm₀_le hδ_nn
            have hterm1 : 0 ≤ (1 - θ n) * βstar t :=
              mul_nonneg (by linarith) (hβstar_mem.1.nonneg t)
            dsimp only [β']; linarith [neg_le_abs (α' n t - α t)]
        · simp [β', hβstar_mem.1.eq_zero_of_not_mem ht, hα.eq_zero_of_not_mem ht,
            hdn.eq_zero_of_not_mem ht]
      have hβ'_out : ∀ t, t ∉ P.support → β' n t = 0 := fun t ht ↦ by
        simp [β', hβstar_mem.1.eq_zero_of_not_mem ht, hα.eq_zero_of_not_mem ht,
          hdn.eq_zero_of_not_mem ht]
      have hβ'_sum : ∑ t ∈ P.support, β' n t = 1 := by
        simp only [β', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hβstar_mem.1.sum_support_eq_one, hα.sum_support_eq_one, hdn.sum_support_eq_one]; ring
      refine ⟨⟨hβ'_nn, hβ'_out, hβ'_sum⟩, ?_, ?_, ?_⟩
      · ext i; simp only [xMarginal_apply, β', Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hx := congrFun hβstar_mem.2.1 i; simp only [xMarginal_apply] at hx; rw [hx]; ring
      · ext j; simp only [yMarginal_apply, β', Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hy := congrFun hβstar_mem.2.2.1 j; simp only [yMarginal_apply] at hy; rw [hy]; ring
      · ext k; simp only [zMarginal_apply, β', Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hz := congrFun hβstar_mem.2.2.2 k; simp only [zMarginal_apply] at hz; rw [hz]; ring
    filter_upwards [hβ'_mem,
      hαN_β'_tendsto.eventually (Ioi_mem_nhds (by linarith : P.maxBetaN α - ε < P.maxBetaN α))]
      with n hmem hlt
    exact lt_of_lt_of_le hlt (alphaN_le_maxBetaN hmem)
  have hupper : ∀ᶠ n : ℕ in atTop, P.maxBetaN (α' n) < P.maxBetaN α + ε := by
    by_contra hnot
    have hfreq' : ∃ᶠ n : ℕ in atTop,
        P.IsDist (α' n) ∧ P.maxBetaN α + ε ≤ P.maxBetaN (α' n) :=
      ((Filter.not_eventually.mp hnot).and_eventually hdist).mono fun _ ⟨hge, hdn⟩ ↦
        ⟨hdn, le_of_not_gt hge⟩
    obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq'
    choose β hβ_mem hβ_eq using fun k ↦ exists_maxBetaN_attained (hφ k).1
    obtain ⟨βstar, hβstar_dist, ψ, hψ_mono, hψ_tendsto⟩ :=
      P.isCompact_distSet.tendsto_subseq (fun k ↦ (hβ_mem k).1)
    have hcomp := hα'_tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hβstar_le : P.alphaN βstar ≤ P.maxBetaN α :=
      alphaN_le_maxBetaN ⟨hβstar_dist,
        tendsto_eq_of_congr P.continuous_xMarginal hψ_tendsto hcomp fun k ↦ (hβ_mem (ψ k)).2.1,
        tendsto_eq_of_congr P.continuous_yMarginal hψ_tendsto hcomp fun k ↦ (hβ_mem (ψ k)).2.2.1,
        tendsto_eq_of_congr P.continuous_zMarginal hψ_tendsto hcomp fun k ↦ (hβ_mem (ψ k)).2.2.2⟩
    have hge_lim : P.maxBetaN α + ε ≤ P.alphaN βstar :=
      ge_of_tendsto (P.continuous_alphaN.continuousAt.tendsto.comp hψ_tendsto)
        (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_apply]; rw [hβ_eq (ψ k)]; exact (hφ (ψ k)).2)
    linarith
  filter_upwards [hlower, hupper] with n hl hu
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Appendix A: `2^{-o(n)} ≤ max_{β ∈ D_α} β_N / max_{β ∈ D_{α'_n}} β_N ≤ 2^{o(n)}`. -/
theorem maxBetaN_ratio_subexp (hα : P.IsDist α) (α' : ℕ → Fin P.kX × Fin P.kY × Fin P.kZ → ℝ)
    (hdist : ∀ᶠ n : ℕ in atTop, P.IsDist (α' n))
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, |α t - α' n t| < 1 / (n : ℝ))
    (hzero : ∀ᶠ n : ℕ in atTop, ∀ t ∈ P.support, α t = 0 → α' n t = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(ε * (n : ℝ))) ≤ P.maxBetaN α / P.maxBetaN (α' n) ∧
      P.maxBetaN α / P.maxBetaN (α' n) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
  subexp_ratio_of_tendsto (maxBetaN_pos hα)
    (P.tendsto_maxBetaN_of_approx hα α' hdist hclose hzero)

end ApproxBounds

end PPartitionedTensor

end AppendixA

/-! ### Section 2.1: Multinomial coefficient entropy bounds and histogram counts -/

section MultinomialBounds

private lemma factorial_add_le_pow_mul_factorial (f d : ℕ) :
    (f + d).factorial ≤ (f + d) ^ d * f.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc (f + (d + 1)).factorial = (f + d + 1) * (f + d).factorial := by
          rw [← Nat.add_assoc, Nat.factorial_succ]
      _ ≤ (f + d + 1) * ((f + d) ^ d * f.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (f + d + 1) * ((f + d + 1) ^ d * f.factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) d))
      _ = (f + (d + 1)) ^ (d + 1) * f.factorial := by rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]

private lemma pow_mul_factorial_le_factorial_add (k d : ℕ) :
    k ^ d * k.factorial ≤ (k + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc k ^ (d + 1) * k.factorial = k * (k ^ d * k.factorial) := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ (k + d + 1) * (k + d).factorial := Nat.mul_le_mul (by omega) ih
      _ = (k + (d + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ]

private lemma pow_mul_factorial_le (k f : ℕ) : k ^ f * k.factorial ≤ k ^ k * f.factorial := by
  rcases le_total f k with hfk | hkf
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hfk
    exact (Nat.mul_le_mul_left _ (factorial_add_le_pow_mul_factorial f d)).trans_eq
      (by rw [← Nat.mul_assoc, ← pow_add])
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkf
    rw [pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (pow_mul_factorial_le_factorial_add k d)

/-- Cardinality upper bound `(Finset.piAntidiag s n).card ≤ (n + 1) ^ s.card`. -/
theorem card_piAntidiag_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (Finset.piAntidiag s n).card ≤ (n + 1) ^ s.card := by
  let emb : (Finset.piAntidiag s n) → (s → Fin (n + 1)) := fun f i ↦
    ⟨f.1 i.1, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) i.2).trans_eq
        (Finset.mem_piAntidiag.mp f.2).1⟩
  have hinj : Function.Injective emb := fun f g hfg ↦ Subtype.ext <| funext fun x ↦ by
    by_cases hx : x ∈ s
    · exact congrArg Fin.val (congrFun hfg ⟨x, hx⟩)
    · have hf0 : f.1 x = 0 := by by_contra hne; exact hx ((Finset.mem_piAntidiag.mp f.2).2 x hne)
      have hg0 : g.1 x = 0 := by by_contra hne; exact hx ((Finset.mem_piAntidiag.mp g.2).2 x hne)
      rw [hf0, hg0]
  calc (Finset.piAntidiag s n).card = Fintype.card (Finset.piAntidiag s n) :=
        (Fintype.card_coe _).symm
    _ ≤ Fintype.card (s → Fin (n + 1)) := Fintype.card_le_of_injective emb hinj
    _ = (n + 1) ^ s.card := by simp

/-- Cancellation identity `(∏ i ∈ s, (k i / n) ^ k i) * (∏ i ∈ s, entTerm (k i / n)) ^ n = 1`. -/
theorem prod_pow_mul_prod_entTerm_pow {ι : Type*} (s : Finset ι) {n : ℕ} (hn : 0 < n)
    (k : ι → ℕ) :
    (∏ i ∈ s, ((k i : ℝ) / (n : ℝ)) ^ k i) *
      (∏ i ∈ s, entTerm ((k i : ℝ) / (n : ℝ))) ^ n = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases hki : k i = 0
  · simp [hki]
  · have hp_pos : (0 : ℝ) < (k i : ℝ) / (n : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hki)) hn_pos
    rw [entTerm_of_pos hp_pos, ← Real.rpow_natCast (((k i : ℝ) / (n : ℝ)) ^ _),
      ← Real.rpow_mul hp_pos.le,
      show -((k i : ℝ) / (n : ℝ)) * (n : ℝ) = -(k i : ℝ) by field_simp [hn_pos.ne'],
      Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    exact mul_inv_cancel₀ (pow_pos hp_pos _).ne'

/-- Section 2.1 upper bound on multinomial coefficients:
`multinomial s k ≤ (∏ i ∈ s, entTerm (k i / n)) ^ n`. -/
theorem multinomial_le_prod_entTerm_pow {ι : Type*} (s : Finset ι)
    {n : ℕ} (hn : 0 < n) (k : ι → ℕ) (hk : ∑ i ∈ s, k i = n) :
    (Nat.multinomial s k : ℝ) ≤ (∏ i ∈ s, entTerm ((k i : ℝ) / (n : ℝ))) ^ n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let p : ι → ℝ := fun i ↦ (k i : ℝ) / (n : ℝ)
  have hp_sum : ∑ i ∈ s, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [show ∑ i ∈ s, (k i : ℝ) = (n : ℝ) by exact_mod_cast hk, div_self hn_pos.ne']
  let k' : ι → ℕ := fun i ↦ if i ∈ s then k i else 0
  have hk'_mem : k' ∈ Finset.piAntidiag s n := Finset.mem_piAntidiag.mpr
    ⟨(Finset.sum_congr rfl fun i hi ↦ by simp [k', hi]).trans hk, fun i hi ↦ by
      by_contra hne; exact hi (by simp [k', hne])⟩
  have hexpand : (1 : ℝ) =
      ∑ g ∈ Finset.piAntidiag s n, (Nat.multinomial s g : ℝ) * ∏ i ∈ s, p i ^ g i := by
    have h := Finset.sum_pow_eq_sum_piAntidiag s p n; rw [hp_sum, one_pow] at h; exact h
  have hterm_le : (Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i ≤ 1 := by
    rw [hexpand, ← Nat.multinomial_congr (f := k') (g := k) fun i hi ↦ by simp [k', hi],
      ← Finset.prod_congr rfl (fun i hi ↦ by simp [k', hi] :
        ∀ i ∈ s, p i ^ k' i = p i ^ k i)]
    exact Finset.single_le_sum (f := fun g ↦ (Nat.multinomial s g : ℝ) * ∏ i ∈ s, p i ^ g i)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) _))
      hk'_mem
  have hent_pos : 0 < (∏ i ∈ s, entTerm (p i)) ^ n :=
    pow_pos (Finset.prod_pos fun _ _ ↦ entTerm_pos _) n
  calc (Nat.multinomial s k : ℝ)
      = ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i) * (∏ i ∈ s, entTerm (p i)) ^ n := by
        rw [mul_assoc, prod_pow_mul_prod_entTerm_pow s hn k, mul_one]
    _ ≤ (∏ i ∈ s, entTerm (p i)) ^ n :=
        (mul_le_mul_of_nonneg_right hterm_le hent_pos.le).trans_eq (one_mul _)

/-- Section 2.1 lower bound on multinomial coefficients (Stirling-free):
`(∏ i ∈ s, entTerm (k i / n)) ^ n / (n + 1) ^ |s| ≤ multinomial s k`. -/
theorem prod_entTerm_pow_div_le_multinomial {ι : Type*} (s : Finset ι)
    {n : ℕ} (hn : 0 < n) (k : ι → ℕ) (hk : ∑ i ∈ s, k i = n) :
    (∏ i ∈ s, entTerm ((k i : ℝ) / (n : ℝ))) ^ n / ((n : ℝ) + 1) ^ s.card ≤
      (Nat.multinomial s k : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let p : ι → ℝ := fun i ↦ (k i : ℝ) / (n : ℝ)
  have hp_sum : ∑ i ∈ s, p i = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [show ∑ i ∈ s, (k i : ℝ) = (n : ℝ) by exact_mod_cast hk, div_self hn_pos.ne']
  have hmult_formula : ∀ f : ι → ℕ, ∑ i ∈ s, f i = n →
      (Nat.multinomial s f : ℝ) * ∏ i ∈ s, p i ^ f i =
        ((n.factorial : ℝ) / (n : ℝ) ^ n) *
          ∏ i ∈ s, ((k i : ℝ) ^ f i / ((f i).factorial : ℝ)) := fun f hf ↦ by
    have hspec : ((∏ i ∈ s, (f i).factorial : ℕ) : ℝ) * (Nat.multinomial s f : ℝ) =
        (n.factorial : ℝ) := by
      have h := Nat.multinomial_spec s f; rw [hf] at h; exact_mod_cast h
    have hfac_ne : (∏ i ∈ s, ((f i).factorial : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hmult_div : (Nat.multinomial s f : ℝ) =
        (n.factorial : ℝ) / ∏ i ∈ s, ((f i).factorial : ℝ) := by
      rw [eq_div_iff hfac_ne, mul_comm]; simpa [Nat.cast_prod] using hspec
    have hprod_p : ∏ i ∈ s, p i ^ f i = (∏ i ∈ s, (k i : ℝ) ^ f i) / (n : ℝ) ^ n := by
      simp only [p, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hf]
    rw [hmult_div, hprod_p, Finset.prod_div_distrib]; ring
  have hmax : ∀ g ∈ Finset.piAntidiag s n,
      (Nat.multinomial s g : ℝ) * ∏ i ∈ s, p i ^ g i ≤
        (Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i := fun g hg ↦ by
    rw [hmult_formula g (Finset.mem_piAntidiag.mp hg).1, hmult_formula k hk]
    refine mul_le_mul_of_nonneg_left
      (finset_prod_le_prod_real s (fun _ _ ↦ by positivity) fun i _ ↦ ?_) (by positivity)
    exact (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
      (by exact_mod_cast pow_mul_factorial_le (k i) (g i))
  have hsum_le : (1 : ℝ) ≤
      ((n : ℝ) + 1) ^ s.card * ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i) := by
    have hexpand : (1 : ℝ) =
        ∑ g ∈ Finset.piAntidiag s n, (Nat.multinomial s g : ℝ) * ∏ i ∈ s, p i ^ g i := by
      have h := Finset.sum_pow_eq_sum_piAntidiag s p n; rw [hp_sum, one_pow] at h; exact h
    have hcard : ((Finset.piAntidiag s n).card : ℝ) ≤ ((n : ℝ) + 1) ^ s.card := by
      exact_mod_cast card_piAntidiag_le s n
    calc (1 : ℝ) = ∑ g ∈ Finset.piAntidiag s n, (Nat.multinomial s g : ℝ) * ∏ i ∈ s, p i ^ g i :=
          hexpand
      _ ≤ ((Finset.piAntidiag s n).card : ℝ) * ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i) :=
          (Finset.sum_le_sum hmax).trans_eq (by simp)
      _ ≤ ((n : ℝ) + 1) ^ s.card * ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hent_pos : 0 < (∏ i ∈ s, entTerm (p i)) ^ n :=
    pow_pos (Finset.prod_pos fun _ _ ↦ entTerm_pos _) n
  rw [div_le_iff₀ (by positivity)]
  calc (∏ i ∈ s, entTerm (p i)) ^ n = 1 * (∏ i ∈ s, entTerm (p i)) ^ n := (one_mul _).symm
    _ ≤ (((n : ℝ) + 1) ^ s.card * ((Nat.multinomial s k : ℝ) * ∏ i ∈ s, p i ^ k i)) *
          (∏ i ∈ s, entTerm (p i)) ^ n := mul_le_mul_of_nonneg_right hsum_le hent_pos.le
    _ = (Nat.multinomial s k : ℝ) * ((n : ℝ) + 1) ^ s.card *
          ((∏ i ∈ s, p i ^ k i) * (∏ i ∈ s, entTerm (p i)) ^ n) := by ring
    _ = (Nat.multinomial s k : ℝ) * ((n : ℝ) + 1) ^ s.card := by
          rw [prod_pow_mul_prod_entTerm_pow s hn k, mul_one]

/-- Combined Section 2.1 two-sided entropy bound on multinomial coefficients for a probability
vector `p` with `k i = p i * n`. -/
theorem multinomial_entTerm_bounds {ι : Type*} (s : Finset ι)
    {n : ℕ} (hn : 0 < n) {p : ι → ℝ} {k : ι → ℕ}
    (hp : ∀ i ∈ s, (k i : ℝ) = p i * (n : ℝ)) (hsum : ∑ i ∈ s, p i = 1) :
    (∏ i ∈ s, entTerm (p i)) ^ n / ((n : ℝ) + 1) ^ s.card ≤ (Nat.multinomial s k : ℝ) ∧
      (Nat.multinomial s k : ℝ) ≤ (∏ i ∈ s, entTerm (p i)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_sum : ∑ i ∈ s, k i = n := Nat.cast_injective <| by
    calc ((∑ i ∈ s, k i : ℕ) : ℝ) = ∑ i ∈ s, (k i : ℝ) := by push_cast; rfl
      _ = ∑ i ∈ s, p i * (n : ℝ) := Finset.sum_congr rfl hp
      _ = (n : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
  have hprod_eq : ∏ i ∈ s, entTerm (p i) = ∏ i ∈ s, entTerm ((k i : ℝ) / (n : ℝ)) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hp i hi, mul_div_cancel_right₀ _ hn_pos.ne']
  rw [hprod_eq]
  exact ⟨prod_entTerm_pow_div_le_multinomial s hn k hk_sum,
    multinomial_le_prod_entTerm_pow s hn k hk_sum⟩

private theorem card_piFinset_hist_eq_multinomial {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ℕ) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = ∑ i ∈ s, k i →
      ((Fintype.piFinset fun _ : α ↦ s).filter fun f ↦
        ∀ i ∈ s, (Finset.univ.filter fun l : α ↦ f l = i).card = k i).card =
      Nat.multinomial s k := by
  induction s using Finset.induction_on with
  | empty =>
    intro α _ _ hcard
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have huniv : ((Fintype.piFinset fun _ : α ↦ (∅ : Finset ι)).filter fun f ↦
        ∀ i ∈ (∅ : Finset ι), (Finset.univ.filter fun l : α ↦ f l = i).card = k i) =
        {isEmptyElim} := by
      ext f; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty,
        Finset.mem_singleton, false_implies, implies_true, and_true]
      exact ⟨fun _ ↦ funext isEmptyElim, fun _ x ↦ isEmptyElim x⟩
    rw [huniv, Finset.card_singleton, Nat.multinomial_empty]
  | insert a s ha ih =>
    intro α _ _ hcard
    rw [Finset.sum_insert ha] at hcard; rw [Nat.multinomial_insert ha k]
    let S_all : Finset (α → ι) :=
      (Fintype.piFinset fun _ : α ↦ insert a s).filter fun f ↦
        ∀ i ∈ insert a s, (Finset.univ.filter fun l : α ↦ f l = i).card = k i
    let fiber : Finset α → Finset (α → ι) := fun A ↦
      S_all.filter fun f ↦ Finset.univ.filter (fun l : α ↦ f l = a) = A
    have hdisj : S_all =
        (Finset.powersetCard (k a) (Finset.univ : Finset α)).biUnion fiber := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        fiber, Finset.mem_filter]
      exact ⟨fun hf ↦ ⟨_, (Finset.mem_filter.mp hf).2 a (Finset.mem_insert_self a s), hf, rfl⟩,
        fun ⟨_, _, hf, _⟩ ↦ hf⟩
    have hpair : Set.PairwiseDisjoint
        (Finset.powersetCard (k a) (Finset.univ : Finset α) : Set (Finset α)) fiber :=
      fun _ _ _ _ hAB ↦ Finset.disjoint_left.mpr fun _ hfA hfB ↦
        hAB ((Finset.mem_filter.mp hfA).2.symm.trans (Finset.mem_filter.mp hfB).2)
    have hfiber_card : ∀ A ∈ Finset.powersetCard (k a) (Finset.univ : Finset α),
        (fiber A).card = Nat.multinomial s k := fun A hA ↦ by
      have hA_card : A.card = k a := (Finset.mem_powersetCard.mp hA).2
      let β := {l : α // l ∉ A}
      have hβ_card : Fintype.card β = ∑ i ∈ s, k i := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hA_card, Nat.add_sub_cancel_left]
      rw [← ih hβ_card]
      refine Finset.card_bij (fun f _ ↦ fun l : β ↦ f l.1) ?_ ?_ ?_
      · intro f hf
        have hfS := (Finset.mem_filter.mp hf).1
        have hfA : Finset.univ.filter (fun l : α ↦ f l = a) = A := (Finset.mem_filter.mp hf).2
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun l ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Finset.mem_insert.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hfS).1) l.1)
            with hfa | hfs
          · exact absurd (Eq.mp (congrArg (fun S ↦ l.1 ∈ S) hfA)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩)) l.2
          · exact hfs
        · have hia : i ≠ a := fun heq ↦ ha (heq ▸ hi)
          have hcard_eq : (Finset.univ.filter fun l : β ↦ f l.1 = i).card =
              (Finset.univ.filter fun l : α ↦ f l = i).card :=
            Finset.card_bij (fun l _ ↦ l.1)
              (fun _ hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun l hl ↦ by
                have hfl : f l = i := (Finset.mem_filter.mp hl).2
                have hlA : l ∉ A := fun hmA ↦ hia (hfl.symm.trans (Finset.mem_filter.mp
                  (Eq.mp (congrArg (fun S ↦ l ∈ S) hfA.symm) hmA)).2)
                exact ⟨⟨l, hlA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl⟩, rfl⟩)
          rw [hcard_eq]; exact (Finset.mem_filter.mp hfS).2 i (Finset.mem_insert_of_mem hi)
      · intro f₁ hf₁ f₂ hf₂ heq; ext l
        by_cases hl : l ∈ A
        · have h1 : l ∈ Finset.univ.filter (fun l : α ↦ f₁ l = a) :=
            (Finset.mem_filter.mp hf₁).2.symm ▸ hl
          have h2 : l ∈ Finset.univ.filter (fun l : α ↦ f₂ l = a) :=
            (Finset.mem_filter.mp hf₂).2.symm ▸ hl
          rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · exact congrFun heq ⟨l, hl⟩
      · intro g hg
        have hg_mem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1
        have hg_cnt := (Finset.mem_filter.mp hg).2
        let f : α → ι := fun l ↦ if hl : l ∈ A then a else g ⟨l, hl⟩
        have hfA : Finset.univ.filter (fun l : α ↦ f l = a) = A := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          by_cases hl : l ∈ A
          · simp [hl]
          · simp only [hl, ↓reduceDIte, iff_false]; exact fun heq ↦ ha (heq ▸ hg_mem ⟨l, hl⟩)
        refine ⟨f, ?_, funext fun ⟨l, hl⟩ ↦ by simp [f, hl]⟩
        simp only [fiber, Finset.mem_filter, S_all, Fintype.mem_piFinset]
        refine ⟨⟨fun l ↦ ?_, fun i hi ↦ ?_⟩, hfA⟩
        · by_cases hl : l ∈ A
          · simp [f, hl]
          · simp only [f, hl, ↓reduceDIte]; exact Finset.mem_insert_of_mem (hg_mem ⟨l, hl⟩)
        · rcases Finset.mem_insert.mp hi with rfl | his
          · rw [hfA, hA_card]
          · have hia : i ≠ a := fun heq ↦ ha (heq ▸ his)
            have hcard_eq : (Finset.univ.filter fun l : α ↦ f l = i).card =
                (Finset.univ.filter fun l : β ↦ g l = i).card :=
              Finset.card_bij
                (fun l hl ↦ ⟨l, fun hlA ↦ hia (by
                  have hfl := (Finset.mem_filter.mp hl).2; simpa [f, hlA] using hfl.symm)⟩)
                (fun l hl ↦ by
                  have hfl := (Finset.mem_filter.mp hl).2
                  have hlA : l ∉ A := fun h ↦ hia (by simpa [f, h] using hfl.symm)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [f, hlA] using hfl)
                (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun l hl ↦ ⟨l.1, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, l.2, ↓reduceDIte]
                  exact (Finset.mem_filter.mp hl).2, by ext; rfl⟩)
            rw [hcard_eq]; exact hg_cnt i his
    change S_all.card = _
    rw [hdisj, Finset.card_biUnion hpair, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
      smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, hcard]

/-- Exact multinomial count of sequences `f : Fin n → ι` taking values in `s` with prescribed
histogram `k : ι → ℕ` summing to `n`. -/
theorem card_fun_hist_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (k : ι → ℕ) {n : ℕ} (hk : ∑ i ∈ s, k i = n) :
    (Finset.univ.filter fun f : Fin n → ι ↦
      (∀ l : Fin n, f l ∈ s) ∧
      ∀ i ∈ s, (Finset.univ.filter fun l : Fin n ↦ f l = i).card = k i).card =
    Nat.multinomial s k := by
  have hset : (Finset.univ.filter fun f : Fin n → ι ↦
      (∀ l : Fin n, f l ∈ s) ∧
      ∀ i ∈ s, (Finset.univ.filter fun l : Fin n ↦ f l = i).card = k i) =
      (Fintype.piFinset fun _ : Fin n ↦ s).filter fun f ↦
        ∀ i ∈ s, (Finset.univ.filter fun l : Fin n ↦ f l = i).card = k i := by
    ext f; simp [Fintype.mem_piFinset]
  rw [hset]
  convert card_piFinset_hist_eq_multinomial s k (α := Fin n) (by simpa using hk.symm)

end MultinomialBounds

end Papers.arxiv_2010_05846
