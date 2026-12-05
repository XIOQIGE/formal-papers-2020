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
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Topology on $\mathbb{R}^{Z_<}$ (Section 4)

This module formalizes Section 4 of the paper on ordered metrics, balls, openness,
distinguishability, and the three topologies $\tau_{\mathrm{St}}$, $\tau_e$, and $\tau_\psi$ on
$\mathbb{R}^{Z_<}$, together with counterexamples and repairs for the errata in Section 4:

- Section 4.1: Ordered metrics and pseudo-metrics, `distRzl`, `distPsi` (counterexample to
  nonnegativity and triangle inequality on infinite elements, repair on finite elements and global
  repair `distPsiGlobal`).
- Section 4.2: Balls, `psiBall`, Remark 4.5, `IsStOpen`, `IsEOpen`, genuine `St`-open interior
  balls `stIntBall`, Examples 4.8 and 4.9, Theorem 4.10 (and its corrected direction), and
  `St`- and `e`-distinguishability.
- Section 4.3: Explicit constructions of `stTopology`, `eTopology` (identified with both the order
  topology and the valued topology on `LaurentSeries ℝ`), and `psiTopology`; Theorems 4.16, 4.17,
  Example 4.19, and Theorem 4.23 (including non-second-countability of `stTopology` on all of
  `Rzl` and second-countability on the finite subring).
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

open scoped Topology

/-! ### Helper Arithmetic Lemmas -/

private theorem one_div_pnat_eq_single (n : ℕ+) :
    (1 : Rzl) / (n : Rzl) = single 0 (1 / (n : ℝ)) := by
  rw [← ofReal_def, map_div₀, map_one, ofReal_natCast]

private theorem one_div_pnat_pos (n : ℕ+) : (0 : Rzl) < (1 : Rzl) / (n : Rzl) :=
  div_pos one_pos (Nat.cast_pos.mpr n.pos)

private theorem one_div_pnat_le_of_le {m n : ℕ+} (h : m ≤ n) :
    (1 : Rzl) / (n : Rzl) ≤ (1 : Rzl) / (m : Rzl) := by
  have hm : (0 : Rzl) < (m : Rzl) := Nat.cast_pos.mpr m.pos
  have hle : (m : Rzl) ≤ (n : Rzl) := by exact_mod_cast (show (m : ℕ) ≤ (n : ℕ) from h)
  exact one_div_le_one_div_of_le hm hle

private theorem one_div_two_mul_add (n : ℕ+) :
    (1 : Rzl) / ((2 * n : ℕ+) : Rzl) + (1 : Rzl) / ((2 * n : ℕ+) : Rzl) =
      (1 : Rzl) / (n : Rzl) := by
  have hn : (n : Rzl) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  push_cast
  field_simp [hn]
  ring

private theorem one_div_sub_one_div_two_mul (n : ℕ+) :
    (1 : Rzl) / (n : Rzl) - (1 : Rzl) / ((2 * n : ℕ+) : Rzl) =
      (1 : Rzl) / ((2 * n : ℕ+) : Rzl) := by
  have h := one_div_two_mul_add n
  linarith

private theorem ofReal_one_div_pnat (n : ℕ+) :
    ofReal (1 / (n : ℝ)) = (1 : Rzl) / (n : Rzl) := by
  rw [map_div₀, map_one, ofReal_natCast]

private theorem isInfinitesimal_lt {R : Type*} [Field R] [LinearOrder R] {x : R}
    (hx : IsInfinitesimal x) (n : ℕ+) : |x| < (1 : R) / (n : R) := by
  rw [isInfinitesimal_def] at hx
  exact hx n

private theorem isInfinitesimal_of_forall {R : Type*} [Field R] [LinearOrder R] {x : R}
    (h : ∀ n : ℕ+, |x| < (1 : R) / (n : R)) : IsInfinitesimal x := by
  rw [isInfinitesimal_def]
  exact h

/-! ### Section 4.1: Metrics and Pseudo-metrics -/

/-- A metric taking values in a linearly ordered abelian group `R` (Definition 4.1). -/
def IsOrderedMetric {X R : Type*} [AddCommGroup R] [LinearOrder R] (ρ : X → X → R) : Prop :=
  (∀ x y, 0 ≤ ρ x y) ∧
  (∀ x y, ρ x y = 0 ↔ x = y) ∧
  (∀ x y, ρ x y = ρ y x) ∧
  (∀ x y z, ρ x z ≤ ρ x y + ρ y z)

theorem isOrderedMetric_def {X R : Type*} [AddCommGroup R] [LinearOrder R] (ρ : X → X → R) :
    IsOrderedMetric ρ =
      ((∀ x y, 0 ≤ ρ x y) ∧
       (∀ x y, ρ x y = 0 ↔ x = y) ∧
       (∀ x y, ρ x y = ρ y x) ∧
       (∀ x y z, ρ x z ≤ ρ x y + ρ y z)) := by rfl

/-- A pseudo-metric taking values in a linearly ordered abelian group `R` (Definition 4.1). -/
def IsOrderedPseudoMetric {X R : Type*} [AddCommGroup R] [LinearOrder R]
    (ρ : X → X → R) : Prop :=
  (∀ x y, 0 ≤ ρ x y) ∧
  (∀ x, ρ x x = 0) ∧
  (∀ x y, ρ x y = ρ y x) ∧
  (∀ x y z, ρ x z ≤ ρ x y + ρ y z)

theorem isOrderedPseudoMetric_def {X R : Type*} [AddCommGroup R] [LinearOrder R]
    (ρ : X → X → R) :
    IsOrderedPseudoMetric ρ =
      ((∀ x y, 0 ≤ ρ x y) ∧
       (∀ x, ρ x x = 0) ∧
       (∀ x y, ρ x y = ρ y x) ∧
       (∀ x y z, ρ x z ≤ ρ x y + ρ y z)) := by rfl

theorem isOrderedPseudoMetric_of_isOrderedMetric {X R : Type*} [AddCommGroup R] [LinearOrder R]
    {ρ : X → X → R} (h : IsOrderedMetric ρ) : IsOrderedPseudoMetric ρ :=
  ⟨h.1, fun x => (h.2.1 x x).mpr rfl, h.2.2.1, h.2.2.2⟩

/-- The `Rzl`-valued metric $d_{\mathrm{R}}(\mathbf{x}, \mathbf{y}) = |\mathbf{y} - \mathbf{x}|$
(Definition 4.2). -/
def distRzl (x y : Rzl) : Rzl := |y - x|

theorem distRzl_def (x y : Rzl) : distRzl x y = |y - x| := by rfl

@[simp] theorem distRzl_self (x : Rzl) : distRzl x x = 0 := by simp [distRzl]

theorem distRzl_comm (x y : Rzl) : distRzl x y = distRzl y x := abs_sub_comm y x

theorem isOrderedMetric_distRzl : IsOrderedMetric distRzl := by
  refine ⟨fun x y => abs_nonneg _, fun x y => ?_, fun x y => abs_sub_comm y x, fun x y z => ?_⟩
  · rw [distRzl_def, abs_eq_zero, sub_eq_zero, eq_comm]
  · rw [distRzl_def, distRzl_def, distRzl_def, add_comm]
    exact abs_sub_le z y x

/-- The paper's literal formula $d_\psi(\mathbf{x}, \mathbf{y}) = \mathrm{St}(|\mathbf{y} -
\mathbf{x}|)$ (Definition 4.2). -/
def distPsi (x y : Rzl) : ℝ := st |y - x|

theorem distPsi_def (x y : Rzl) : distPsi x y = st |y - x| := by rfl

private theorem one_lt_omega : (1 : Rzl) < omega := by
  rw [← single_one_zero, omega_def]
  exact single_lt_single_of_gt (by omega) one_pos

theorem distPsi_zero_omega_sub_one : distPsi 0 (omega - 1) = -1 := by
  have hpos : (0 : Rzl) < omega - 1 := sub_pos.mpr one_lt_omega
  rw [distPsi_def, sub_zero, abs_of_pos hpos, st_sub, st_omega, st_one]
  ring

/-- Counterexample showing the paper's literal `distPsi` violates nonnegativity on infinite
elements. -/
theorem distPsi_not_nonneg : distPsi 0 (omega - 1) < 0 := by
  rw [distPsi_zero_omega_sub_one]
  norm_num

/-- Counterexample showing the paper's literal `distPsi` violates the triangle inequality on
infinite elements. -/
theorem distPsi_triangle_fails : distPsi 0 omega + distPsi omega 1 < distPsi 0 1 := by
  have h01 : distPsi 0 1 = 1 := by simp [distPsi_def]
  have h0w : distPsi 0 omega = 0 := by
    rw [distPsi_def, sub_zero, abs_of_pos omega_pos, st_omega]
  have hw1 : distPsi omega 1 = -1 := by
    have hneg : (1 : Rzl) - omega < 0 := sub_neg.mpr one_lt_omega
    rw [distPsi_def, abs_of_neg hneg, neg_sub, st_sub, st_omega, st_one]
    ring
  rw [h01, h0w, hw1]
  norm_num

/-- The paper's literal `distPsi` is not a pseudo-metric on all of `Rzl`. -/
theorem not_isOrderedPseudoMetric_distPsi : ¬ IsOrderedPseudoMetric distPsi := fun h =>
  not_lt_of_ge (h.1 0 (omega - 1)) distPsi_not_nonneg

/-- On finite elements, `distPsi x y` agrees with `|st y - st x|`. -/
theorem distPsi_eq_abs_st_sub_of_isFinite {x y : Rzl} (hx : IsFinite x) (hy : IsFinite y) :
    distPsi x y = |st y - st x| := by
  rw [distPsi_def, st_abs_of_isFinite (isFinite_sub hy hx), st_sub]

/-- Restricted to finite elements, `distPsi` is a genuine pseudo-metric. -/
theorem isOrderedPseudoMetric_distPsi_finite :
    IsOrderedPseudoMetric (fun x y : {x : Rzl // IsFinite x} => distPsi x.1 y.1) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
  · dsimp only
    rw [distPsi_eq_abs_st_sub_of_isFinite x.2 y.2]
    exact abs_nonneg _
  · simp [distPsi_def]
  · dsimp only
    rw [distPsi_def, distPsi_def, abs_sub_comm]
  · dsimp only
    rw [distPsi_eq_abs_st_sub_of_isFinite x.2 z.2, distPsi_eq_abs_st_sub_of_isFinite x.2 y.2,
      distPsi_eq_abs_st_sub_of_isFinite y.2 z.2, add_comm]
    exact abs_sub_le (st z.1) (st y.1) (st x.1)

/-- The globally repaired pseudo-metric `|st y - st x|` on `Rzl`. -/
def distPsiGlobal (x y : Rzl) : ℝ := |st y - st x|

theorem distPsiGlobal_def (x y : Rzl) : distPsiGlobal x y = |st y - st x| := by rfl

theorem isOrderedPseudoMetric_distPsiGlobal : IsOrderedPseudoMetric distPsiGlobal := by
  refine ⟨fun _ _ => abs_nonneg _, fun _ => by simp [distPsiGlobal_def],
    fun _ _ => abs_sub_comm _ _, fun x y z => ?_⟩
  rw [distPsiGlobal_def, distPsiGlobal_def, distPsiGlobal_def, add_comm]
  exact abs_sub_le (st z) (st y) (st x)

/-! ### Section 4.2: Balls and Open Sets -/

/-- Open ball $B_{\mathbf{x}}(\mathbf{r}) = \{\mathbf{z} \in \mathbb{R}^{Z_<} \mid
d_{\mathrm{R}}(\mathbf{x}, \mathbf{z}) < \mathbf{r}\}$ (Definition 4.3). -/
def ball (x r : Rzl) : Set Rzl := {z | distRzl x z < r}

theorem ball_def (x r : Rzl) : ball x r = {z | distRzl x z < r} := by rfl

@[simp] theorem mem_ball_iff {x r z : Rzl} : z ∈ ball x r ↔ |z - x| < r := by rfl

theorem mem_ball_self {x r : Rzl} (hr : 0 < r) : x ∈ ball x r := by
  simpa [mem_ball_iff] using hr

theorem ball_subset_ball {x r₁ r₂ : Rzl} (h : r₁ ≤ r₂) : ball x r₁ ⊆ ball x r₂ :=
  fun _ hz => lt_of_lt_of_le hz h

theorem ball_eq_Ioo (x r : Rzl) : ball x r = Set.Ioo (x - r) (x + r) := by
  ext z
  simp only [mem_ball_iff, abs_lt, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The `1/n`-ball for the repaired global pseudo-metric `distPsiGlobal` (Table 1). -/
def psiBall (x : Rzl) (n : ℕ+) : Set Rzl := {z | distPsiGlobal x z < 1 / (n : ℝ)}

theorem psiBall_def (x : Rzl) (n : ℕ+) :
    psiBall x n = {z | distPsiGlobal x z < 1 / (n : ℝ)} := by rfl

@[simp] theorem mem_psiBall_iff {x z : Rzl} {n : ℕ+} :
    z ∈ psiBall x n ↔ |st z - st x| < 1 / (n : ℝ) := by rfl

theorem psiBall_eq (x : Rzl) (n : ℕ+) :
    psiBall x n = {z | st z ∈ Set.Ioo (st x - 1 / (n : ℝ)) (st x + 1 / (n : ℝ))} := by
  ext z
  simp only [mem_psiBall_iff, abs_lt, Set.mem_Ioo, Set.mem_ofPred_eq]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Remark 4.5 (real part): `ℝ` contains no positive infinitesimal radii. -/
theorem no_pos_infinitesimal_real : ¬ ∃ e : ℝ, IsInfinitesimal e ∧ 0 < e := by
  rintro ⟨e, he, hpos⟩
  exact hpos.ne' (isInfinitesimal_real_iff.mp he)

/-- Remark 4.5 (`Rzl` part): the powers `eps ^ (m + n)` yield pairwise distinct `e`-balls around
every `x : Rzl`. -/
theorem eBall_family_injective (x : Rzl) (m : ℕ) :
    Function.Injective (fun n : ℕ => ball x (eps ^ (m + n))) := by
  intro n₁ n₂ heq
  by_contra hne
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hpow : eps ^ (m + n₂) < eps ^ (m + n₁) :=
    delta_pos_lt_of_lt (by omega) (eps_pow_mem_delta _) (eps_pow_pos _)
      (eps_pow_mem_delta _) (eps_pow_pos _)
  have hmem : x + eps ^ (m + n₂) ∈ ball x (eps ^ (m + n₁)) := by
    rw [mem_ball_iff, add_sub_cancel_left, abs_of_pos (eps_pow_pos _)]
    exact hpow
  dsimp only at heq
  rw [heq, mem_ball_iff, add_sub_cancel_left, abs_of_pos (eps_pow_pos _)] at hmem
  exact lt_irrefl _ hmem

/-- Remark 4.5: around every `x : Rzl` and for every stratum `m`, there are infinitely many
distinct `e`-balls with radius in `DeltaDown m`. -/
theorem infinite_eBalls_around (x : Rzl) (m : ℕ) :
    {s : Set Rzl | ∃ e ∈ DeltaDown m, 0 < e ∧ s = ball x e}.Infinite :=
  Set.infinite_of_injective_forall_mem (eBall_family_injective x m) fun n =>
    ⟨eps ^ (m + n), mem_deltaDown_iff.mpr ⟨m + n, Nat.le_add_right m n, eps_pow_mem_delta _⟩,
      eps_pow_pos _, rfl⟩

/-- A subset `O ⊆ Rzl` is `St`-open iff every point admits a `1/n`-ball inside `O`
(Definition 4.6). -/
def IsStOpen (O : Set Rzl) : Prop :=
  ∀ x ∈ O, ∃ n : ℕ+, ball x ((1 : Rzl) / (n : Rzl)) ⊆ O

theorem isStOpen_def (O : Set Rzl) :
    IsStOpen O = ∀ x ∈ O, ∃ n : ℕ+, ball x ((1 : Rzl) / (n : Rzl)) ⊆ O := by rfl

/-- A subset `O ⊆ Rzl` is `e`-open iff every point admits a positive `DeltaDown 0`-ball inside `O`
(Definition 4.7). -/
def IsEOpen (O : Set Rzl) : Prop :=
  ∀ x ∈ O, ∃ e ∈ DeltaDown 0, 0 < e ∧ ball x e ⊆ O

theorem isEOpen_def (O : Set Rzl) :
    IsEOpen O = ∀ x ∈ O, ∃ e ∈ DeltaDown 0, 0 < e ∧ ball x e ⊆ O := by rfl

/-- `IsEOpen` is equivalent to using any positive radius `r : Rzl`. -/
theorem isEOpen_iff_pos_ball {O : Set Rzl} :
    IsEOpen O ↔ ∀ x ∈ O, ∃ r : Rzl, 0 < r ∧ ball x r ⊆ O := by
  constructor
  · intro h x hx
    rcases h x hx with ⟨e, _, he0, hsub⟩
    exact ⟨e, he0, hsub⟩
  · intro h x hx
    rcases h x hx with ⟨r, hr, hsub⟩
    rcases exists_eps_pow_lt hr with ⟨k, hk⟩
    exact ⟨eps ^ k, mem_deltaDown_iff.mpr ⟨k, Nat.zero_le k, eps_pow_mem_delta k⟩,
      eps_pow_pos k, (ball_subset_ball hk.le).trans hsub⟩

/-- `IsEOpen` is independent of the choice of stratum index `m : ℕ` in `DeltaDown m`. -/
theorem isEOpen_iff_deltaDown (m : ℕ) {O : Set Rzl} :
    IsEOpen O ↔ ∀ x ∈ O, ∃ e ∈ DeltaDown m, 0 < e ∧ ball x e ⊆ O := by
  rw [isEOpen_iff_pos_ball]
  constructor
  · intro h x hx
    rcases h x hx with ⟨r, hr, hsub⟩
    rcases exists_eps_pow_lt hr with ⟨k, hk⟩
    set l : ℕ := max m k
    have hle : eps ^ l ≤ eps ^ k := by
      rcases lt_or_eq_of_le (le_max_right m k) with hlt | heq
      · exact (delta_pos_lt_of_lt hlt (eps_pow_mem_delta k) (eps_pow_pos k)
          (eps_pow_mem_delta l) (eps_pow_pos l)).le
      · rw [show l = k from heq.symm]
    exact ⟨eps ^ l, mem_deltaDown_iff.mpr ⟨l, le_max_left m k, eps_pow_mem_delta l⟩,
      eps_pow_pos l, (ball_subset_ball (hle.trans hk.le)).trans hsub⟩
  · intro h x hx
    rcases h x hx with ⟨e, _, he0, hsub⟩
    exact ⟨e, he0, hsub⟩

/-- Genuine `St`-open interior ball around `x` of radius `1/n`: points at distance strictly below
`1/n - 1/m` for some `m : ℕ+`. -/
def stIntBall (x : Rzl) (n : ℕ+) : Set Rzl :=
  {z | ∃ m : ℕ+, distRzl x z < (1 : Rzl) / (n : Rzl) - (1 : Rzl) / (m : Rzl)}

theorem stIntBall_def (x : Rzl) (n : ℕ+) :
    stIntBall x n =
      {z | ∃ m : ℕ+, distRzl x z < (1 : Rzl) / (n : Rzl) - (1 : Rzl) / (m : Rzl)} := by rfl

theorem mem_stIntBall_self (x : Rzl) (n : ℕ+) : x ∈ stIntBall x n := by
  refine ⟨2 * n, ?_⟩
  rw [distRzl_self, one_div_sub_one_div_two_mul]
  exact one_div_pnat_pos (2 * n)

theorem ball_two_mul_subset_stIntBall (x : Rzl) (n : ℕ+) :
    ball x ((1 : Rzl) / ((2 * n : ℕ+) : Rzl)) ⊆ stIntBall x n := by
  intro z hz
  refine ⟨2 * n, ?_⟩
  rw [one_div_sub_one_div_two_mul]
  exact hz

theorem stIntBall_subset_ball (x : Rzl) (n : ℕ+) :
    stIntBall x n ⊆ ball x ((1 : Rzl) / (n : Rzl)) := by
  rintro z ⟨m, hm⟩
  have hpos : (0 : Rzl) < (1 : Rzl) / (m : Rzl) := one_div_pnat_pos m
  change |z - x| < (1 : Rzl) / (n : Rzl)
  change |z - x| < (1 : Rzl) / (n : Rzl) - (1 : Rzl) / (m : Rzl) at hm
  linarith

theorem isStOpen_stIntBall (x : Rzl) (n : ℕ+) : IsStOpen (stIntBall x n) := by
  rintro z ⟨m, hm⟩
  refine ⟨2 * m, fun w hw => ⟨2 * m, ?_⟩⟩
  have htri : distRzl x w ≤ distRzl x z + distRzl z w := isOrderedMetric_distRzl.2.2.2 x z w
  have hhalf := one_div_sub_one_div_two_mul m
  change distRzl z w < (1 : Rzl) / ((2 * m : ℕ+) : Rzl) at hw
  linarith

theorem isEOpen_Ioo (a b : Rzl) : IsEOpen (Set.Ioo a b) := by
  rw [isEOpen_iff_pos_ball]
  rintro x ⟨hax, hxb⟩
  refine ⟨min (x - a) (b - x), lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb), fun z hz => ?_⟩
  rw [ball_eq_Ioo] at hz
  have h1 : min (x - a) (b - x) ≤ x - a := min_le_left _ _
  have h2 : min (x - a) (b - x) ≤ b - x := min_le_right _ _
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Example 4.8 (`e`-open half): `(2, 3)` is `e`-open in `Rzl`. -/
theorem isEOpen_Ioo_two_three : IsEOpen (Set.Ioo (ofReal 2) (ofReal 3)) :=
  isEOpen_Ioo _ _

/-- Example 4.8 counterexample: `(2, 3)` is NOT `St`-open in `Rzl` (witness `2 + ε`). -/
theorem not_isStOpen_Ioo_two_three : ¬ IsStOpen (Set.Ioo (ofReal 2) (ofReal 3)) := by
  intro hopen
  have hmem : ofReal 2 + eps ∈ Set.Ioo (ofReal 2) (ofReal 3) := by
    refine ⟨lt_add_of_pos_right _ eps_pos, ?_⟩
    have heps : eps < ofReal 1 := by
      simpa [abs_of_pos eps_pos] using isInfinitesimal_lt isInfinitesimal_eps 1
    have hsum : ofReal 2 + ofReal 1 = ofReal 3 := by
      rw [← map_add]; norm_num
    linarith
  rcases hopen _ hmem with ⟨n, hn⟩
  have h2in : ofReal 2 ∈ ball (ofReal 2 + eps) ((1 : Rzl) / (n : Rzl)) := by
    rw [mem_ball_iff]
    have hsub : ofReal 2 - (ofReal 2 + eps) = -eps := by ring
    rw [hsub, abs_neg]
    exact isInfinitesimal_lt isInfinitesimal_eps n
  exact lt_irrefl (ofReal 2) (hn h2in).1

/-- Erratum 2b: the `St`-ball `ball 0 1` is itself not `St`-open (witness `1 - ε`). -/
theorem not_isStOpen_ball_zero_one : ¬ IsStOpen (ball 0 1) := by
  intro hopen
  have h1eps_pos : (0 : Rzl) < 1 - eps := by
    have heps : eps < 1 := by
      simpa [abs_of_pos eps_pos] using isInfinitesimal_lt isInfinitesimal_eps 1
    linarith
  have hmem : 1 - eps ∈ ball 0 1 := by
    rw [mem_ball_iff, sub_zero, abs_of_pos h1eps_pos]
    linarith [eps_pos]
  rcases hopen _ hmem with ⟨n, hn⟩
  have h1in : (1 : Rzl) ∈ ball (1 - eps) ((1 : Rzl) / (n : Rzl)) := by
    rw [mem_ball_iff]
    have hsub : (1 : Rzl) - (1 - eps) = eps := by ring
    rw [hsub]
    exact isInfinitesimal_lt isInfinitesimal_eps n
  have hlt := hn h1in
  rw [mem_ball_iff, sub_zero, abs_one] at hlt
  exact lt_irrefl (1 : Rzl) hlt

/-- Erratum 2b: the intersection of two unit `St`-balls can be `(0, ε)`, which is not `St`-open. -/
theorem ball_inter_ball_eq_Ioo_zero_eps :
    ball 1 1 ∩ ball (-1 + eps) 1 = Set.Ioo 0 eps := by
  rw [ball_eq_Ioo, ball_eq_Ioo]
  ext z
  have heps : eps < 1 := by
    simpa [abs_of_pos eps_pos] using isInfinitesimal_lt isInfinitesimal_eps 1
  simp only [Set.mem_inter_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Example 4.9 (`e`-open half): `(0, ε)` is `e`-open in `Rzl`. -/
theorem isEOpen_Ioo_zero_eps : IsEOpen (Set.Ioo 0 eps) := isEOpen_Ioo 0 eps

/-- Example 4.9 (generalized to any positive infinitesimal): `(0, e)` is not `St`-open. -/
theorem not_isStOpen_Ioo_zero_of_isInfinitesimal {e : Rzl}
    (he : IsInfinitesimal e) (he0 : 0 < e) : ¬ IsStOpen (Set.Ioo 0 e) := by
  intro hopen
  have hhalf_pos : (0 : Rzl) < e / 2 := half_pos he0
  have hmem : e / 2 ∈ Set.Ioo 0 e := ⟨hhalf_pos, half_lt_self he0⟩
  rcases hopen _ hmem with ⟨n, hn⟩
  have h0in : (0 : Rzl) ∈ ball (e / 2) ((1 : Rzl) / (n : Rzl)) := by
    rw [mem_ball_iff, zero_sub, abs_neg, abs_of_pos hhalf_pos]
    have hlt : e < (1 : Rzl) / (n : Rzl) := by
      simpa [abs_of_pos he0] using isInfinitesimal_lt he n
    linarith [half_lt_self he0]
  exact lt_irrefl (0 : Rzl) (hn h0in).1

/-- Example 4.9: `(0, ε)` is not `St`-open in `Rzl`. -/
theorem not_isStOpen_Ioo_zero_eps : ¬ IsStOpen (Set.Ioo 0 eps) :=
  not_isStOpen_Ioo_zero_of_isInfinitesimal isInfinitesimal_eps eps_pos

/-- Theorem 4.10 (Erratum 2a): every `St`-open set IS `e`-open (disproving the paper's inverted
statement). -/
theorem isEOpen_of_isStOpen {U : Set Rzl} (hU : IsStOpen U) : IsEOpen U := by
  rw [isEOpen_iff_pos_ball]
  intro x hx
  rcases hU x hx with ⟨n, hn⟩
  exact ⟨(1 : Rzl) / (n : Rzl), one_div_pnat_pos n, hn⟩

/-- Theorem 4.10 (repaired non-equivalence): there exists an `e`-open set that is not `St`-open. -/
theorem exists_isEOpen_not_isStOpen : ∃ U : Set Rzl, IsEOpen U ∧ ¬ IsStOpen U :=
  ⟨Set.Ioo 0 eps, isEOpen_Ioo_zero_eps, not_isStOpen_Ioo_zero_eps⟩

/-- Two points are `St`-distinguishable iff some `St`-open set contains precisely one of them
(Definition 4.11). -/
def StDistinguishable (x y : Rzl) : Prop :=
  ∃ U : Set Rzl, IsStOpen U ∧ Xor (x ∈ U) (y ∈ U)

theorem stDistinguishable_def (x y : Rzl) :
    StDistinguishable x y = ∃ U : Set Rzl, IsStOpen U ∧ Xor (x ∈ U) (y ∈ U) := by rfl

/-- Two points are `e`-distinguishable iff some `e`-open set contains precisely one of them
(Definition 4.12). -/
def EDistinguishable (x y : Rzl) : Prop :=
  ∃ U : Set Rzl, IsEOpen U ∧ Xor (x ∈ U) (y ∈ U)

theorem eDistinguishable_def (x y : Rzl) :
    EDistinguishable x y = ∃ U : Set Rzl, IsEOpen U ∧ Xor (x ∈ U) (y ∈ U) := by rfl

private theorem mem_iff_of_isStOpen_of_isInfinitesimal {U : Set Rzl} (hU : IsStOpen U)
    {x y : Rzl} (hxy : IsInfinitesimal (x - y)) : x ∈ U ↔ y ∈ U := by
  constructor
  · intro hx
    rcases hU x hx with ⟨n, hn⟩
    apply hn
    rw [mem_ball_iff, abs_sub_comm]
    exact isInfinitesimal_lt hxy n
  · intro hy
    rcases hU y hy with ⟨n, hn⟩
    apply hn
    rw [mem_ball_iff]
    exact isInfinitesimal_lt hxy n

theorem stDistinguishable_iff (x y : Rzl) :
    StDistinguishable x y ↔ ¬ IsInfinitesimal (x - y) := by
  constructor
  · rintro ⟨U, hU, hxor⟩ hinf
    have hiff := mem_iff_of_isStOpen_of_isInfinitesimal hU hinf
    rcases hxor with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact hy (hiff.mp hx)
    · exact hx (hiff.mpr hy)
  · intro hnot
    rw [isInfinitesimal_def] at hnot
    push Not at hnot
    rcases hnot with ⟨n, hn⟩
    refine ⟨stIntBall x n, isStOpen_stIntBall x n, Or.inl ⟨mem_stIntBall_self x n, fun hy => ?_⟩⟩
    have hyb : y ∈ ball x ((1 : Rzl) / (n : Rzl)) := stIntBall_subset_ball x n hy
    rw [mem_ball_iff, abs_sub_comm] at hyb
    exact not_lt_of_ge hn hyb

theorem eDistinguishable_iff (x y : Rzl) : EDistinguishable x y ↔ x ≠ y := by
  constructor
  · rintro ⟨U, _, hxor⟩ rfl
    rcases hxor with ⟨hx, hnx⟩ | ⟨hx, hnx⟩ <;> exact hnx hx
  · intro hne
    have hpos : (0 : Rzl) < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    refine ⟨ball x |y - x|, ?_, Or.inl ⟨mem_ball_self hpos, fun hy => ?_⟩⟩
    · rw [ball_eq_Ioo]; exact isEOpen_Ioo _ _
    · rw [mem_ball_iff] at hy; exact lt_irrefl _ hy

/-! ### Section 4.3: Topological Spaces on `Rzl` -/

/-- The standard topology $\tau_{\mathrm{St}}$ on `Rzl` whose open sets are the `St`-open sets
(Definitions 4.13–4.14). Defined explicitly as a `def` rather than a global `instance`. -/
@[instance_reducible]
def stTopology : TopologicalSpace Rzl where
  IsOpen := IsStOpen
  isOpen_univ := fun x _ => ⟨1, Set.subset_univ _⟩
  isOpen_inter s t hs ht := fun x ⟨hxs, hxt⟩ => by
    rcases hs x hxs with ⟨n₁, hn₁⟩
    rcases ht x hxt with ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, fun z hz => ⟨hn₁ ?_, hn₂ ?_⟩⟩
    · exact ball_subset_ball (one_div_pnat_le_of_le (le_max_left n₁ n₂)) hz
    · exact ball_subset_ball (one_div_pnat_le_of_le (le_max_right n₁ n₂)) hz
  isOpen_sUnion S hS := fun x ⟨s, hsS, hxs⟩ => by
    rcases hS s hsS x hxs with ⟨n, hn⟩
    exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hsS)⟩

@[simp] theorem isOpen_stTopology_iff (U : Set Rzl) :
    @IsOpen Rzl stTopology U ↔ IsStOpen U := by rfl

/-- The `e`-topology $\tau_e$ on `Rzl` whose open sets are the `e`-open sets
(Definitions 4.13–4.14). Defined explicitly as a `def` rather than a global `instance`. -/
@[instance_reducible]
def eTopology : TopologicalSpace Rzl where
  IsOpen := IsEOpen
  isOpen_univ := isEOpen_iff_pos_ball.mpr fun _ _ => ⟨1, one_pos, Set.subset_univ _⟩
  isOpen_inter s t hs ht := isEOpen_iff_pos_ball.mpr fun x ⟨hxs, hxt⟩ => by
    rcases isEOpen_iff_pos_ball.mp hs x hxs with ⟨r₁, hr₁, hsub₁⟩
    rcases isEOpen_iff_pos_ball.mp ht x hxt with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz =>
      ⟨hsub₁ (ball_subset_ball (min_le_left _ _) hz),
       hsub₂ (ball_subset_ball (min_le_right _ _) hz)⟩⟩
  isOpen_sUnion S hS := isEOpen_iff_pos_ball.mpr fun x ⟨s, hsS, hxs⟩ => by
    rcases isEOpen_iff_pos_ball.mp (hS s hsS) x hxs with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (Set.subset_sUnion_of_mem hsS)⟩

@[simp] theorem isOpen_eTopology_iff (U : Set Rzl) :
    @IsOpen Rzl eTopology U ↔ IsEOpen U := by rfl

/-- The `e`-topology coincides with the order topology on `Rzl`. -/
theorem orderTopology_eTopology : @OrderTopology Rzl eTopology _ := by
  let _ : TopologicalSpace Rzl := eTopology
  refine ⟨le_antisymm ?_ ?_⟩
  · refine le_generateFrom fun s hs => ?_
    rcases hs with ⟨a, rfl | rfl⟩
    · exact isEOpen_iff_pos_ball.mpr fun x hx =>
        ⟨x - a, sub_pos.mpr hx, fun z hz => by
          rw [ball_eq_Ioo] at hz; exact show a < z by linarith [hz.1]⟩
    · exact isEOpen_iff_pos_ball.mpr fun x hx =>
        ⟨a - x, sub_pos.mpr hx, fun z hz => by
          rw [ball_eq_Ioo] at hz; exact show z < a by linarith [hz.2]⟩
  · intro U hU
    have hEq : U = ⋃ x : {x // x ∈ U},
        ball x.1 (Classical.choose (isEOpen_iff_pos_ball.mp hU x.1 x.2)) := by
      ext z
      simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hz
        exact ⟨z, hz, mem_ball_self (Classical.choose_spec (isEOpen_iff_pos_ball.mp hU z hz)).1⟩
      · rintro ⟨x, hx, hzx⟩
        exact (Classical.choose_spec (isEOpen_iff_pos_ball.mp hU x hx)).2 hzx
    rw [hEq]
    let _ : TopologicalSpace Rzl :=
      TopologicalSpace.generateFrom {s : Set Rzl | ∃ a, s = Set.Ioi a ∨ s = Set.Iio a}
    refine isOpen_iUnion fun x => ?_
    rw [ball_eq_Ioo, ← Set.Ioi_inter_Iio]
    exact IsOpen.inter
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, Or.inl rfl⟩)
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, Or.inr rfl⟩)

/-- The `e`-topology coincides with the valued topology on `LaurentSeries ℝ` pulled back along
`ofLex`. -/
theorem eTopology_eq_laurentSeries :
    eTopology = TopologicalSpace.induced ofLex
      (inferInstance : TopologicalSpace (LaurentSeries ℝ)) := by
  ext U
  have hval : @IsOpen Rzl
      (TopologicalSpace.induced ofLex (inferInstance : TopologicalSpace (LaurentSeries ℝ))) U ↔
      ∀ x ∈ U, ∃ k : ℤ, {z : Rzl | ∀ j ≤ k, coeff (z - x) j = 0} ⊆ U := by
    let _ : TopologicalSpace Rzl :=
      TopologicalSpace.induced ofLex (inferInstance : TopologicalSpace (LaurentSeries ℝ))
    rw [isOpen_iff_mem_nhds]
    constructor
    · intro hU x hx
      have hmem : U ∈ 𝓝 x := hU x hx
      rw [nhds_induced, Filter.mem_comap] at hmem
      rcases hmem with ⟨t, ht, hsub⟩
      rw [Valued.mem_nhds] at ht
      rcases ht with ⟨γ, hγ⟩
      set D : WithZero (Multiplicative ℤ) :=
        MonoidWithZeroHom.ValueGroup₀.embedding γ.1
      have hD_ne : D ≠ 0 := by simp [D]
      refine ⟨-WithZero.log D, fun z hz => hsub (hγ ?_)⟩
      change Valued.v.restrict (ofLex z - ofLex x) < (γ : _)
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hle : Valued.v (ofLex z - ofLex x) ≤ WithZero.exp (-(-WithZero.log D + 1)) := by
        rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
        intro j hj
        have hzj := hz j (by omega)
        rw [coeff_def] at hzj
        exact hzj
      refine lt_of_le_of_lt hle ?_
      change WithZero.exp (-(-WithZero.log D + 1)) < D
      conv_rhs => rw [← WithZero.exp_log hD_ne]
      rw [WithZero.exp_lt_exp]
      omega
    · intro hU x hx
      rw [nhds_induced, Filter.mem_comap]
      rcases hU x hx with ⟨k, hk⟩
      set s : LaurentSeries ℝ := HahnSeries.single k (1 : ℝ)
      have hvs : (Valued.v : Valuation (LaurentSeries ℝ) _).restrict s ≠ 0 := by
        rw [ne_eq, Valuation.restrict_eq_zero_iff, LaurentSeries.valuation_single_zpow]
        exact WithZero.exp_ne_zero
      set γ := Units.mk0 ((Valued.v : Valuation (LaurentSeries ℝ) _).restrict s) hvs
      refine ⟨{y : LaurentSeries ℝ | Valued.v.restrict (y - ofLex x) < (γ : _)},
        ?_, fun z hz => hk fun j hj => ?_⟩
      · rw [Valued.mem_nhds]
        exact ⟨γ, subset_rfl⟩
      · have hv_lt : Valued.v (ofLex z - ofLex x) < WithZero.exp (-k) := by
          have hz' : Valued.v.restrict (ofLex z - ofLex x) < Valued.v.restrict s := hz
          rw [Valuation.restrict_lt_iff, LaurentSeries.valuation_single_zpow] at hz'
          exact hz'
        have hv_le : Valued.v (ofLex z - ofLex x) ≤ WithZero.exp (-(k + 1)) := by
          by_cases hv0 : Valued.v (ofLex z - ofLex x) = 0
          · rw [hv0]; exact zero_le
          · rw [← WithZero.exp_log hv0] at hv_lt ⊢
            rw [WithZero.exp_lt_exp] at hv_lt
            rw [WithZero.exp_le_exp]
            omega
        rw [coeff_def]
        exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℝ).mp hv_le j (by omega)
  rw [hval, isOpen_eTopology_iff, isEOpen_iff_pos_ball]
  constructor
  · intro hU x hx
    rcases hU x hx with ⟨r, hr, hsub⟩
    rcases exists_eps_pow_lt hr with ⟨n, hn⟩
    refine ⟨(n : ℤ), fun z hz => hsub (ball_subset_ball hn.le ?_)⟩
    rw [mem_ball_iff, eps_pow]
    exact abs_lt_single_of_coeff_zero_le hz one_pos
  · intro hU x hx
    rcases hU x hx with ⟨k, hk⟩
    set n : ℕ := (max 0 (k + 1)).toNat
    refine ⟨eps ^ n, eps_pow_pos n, fun z hz => hk fun j hj => ?_⟩
    rw [mem_ball_iff, eps_pow] at hz
    exact (coeff_eq_zero_of_abs_lt_single hz).1 j (by omega)

/-- The pseudo-topology $\tau_\psi$ on `Rzl` induced by `st : Rzl → ℝ` (Definition 4.14). -/
@[instance_reducible]
def psiTopology : TopologicalSpace Rzl :=
  TopologicalSpace.induced st inferInstance

theorem psiTopology_def : psiTopology = TopologicalSpace.induced st inferInstance := by rfl

theorem isOpen_psiTopology_iff (U : Set Rzl) :
    @IsOpen Rzl psiTopology U ↔ ∀ x ∈ U, ∃ n : ℕ+, psiBall x n ⊆ U := by
  constructor
  · rintro ⟨V, hV, rfl⟩ x hx
    rcases Metric.isOpen_iff.mp hV (st x) hx with ⟨r, hr, hsub⟩
    rcases exists_nat_one_div_lt hr with ⟨k, hk⟩
    refine ⟨⟨k + 1, Nat.succ_pos k⟩, fun z hz => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hz' : |st z - st x| < 1 / ((⟨k + 1, Nat.succ_pos k⟩ : ℕ+) : ℝ) := hz
    exact lt_trans hz' (by simpa using hk)
  · intro hU
    refine ⟨⋃ x, ⋃ (hx : x ∈ U), Set.Ioo (st x - 1 / ((Classical.choose (hU x hx) : ℕ+) : ℝ))
        (st x + 1 / ((Classical.choose (hU x hx) : ℕ+) : ℝ)),
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo, ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hz⟩
      have hmem : z ∈ psiBall x (Classical.choose (hU x hx)) := by
        rw [psiBall_eq]; exact hz
      exact Classical.choose_spec (hU x hx) hmem
    · intro hz
      refine ⟨z, hz, ?_⟩
      have hpos : (0 : ℝ) < 1 / ((Classical.choose (hU z hz) : ℕ+) : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩

theorem isTopologicalBasis_psiBall :
    @TopologicalSpace.IsTopologicalBasis Rzl psiTopology {s | ∃ x n, s = psiBall x n} := by
  let _ : TopologicalSpace Rzl := psiTopology
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨x, n, rfl⟩
    rw [psiBall_eq]
    exact ⟨Set.Ioo (st x - 1 / (n : ℝ)) (st x + 1 / (n : ℝ)), isOpen_Ioo, rfl⟩
  · intro x U hx hU
    rcases (isOpen_psiTopology_iff U).mp hU x hx with ⟨n, hn⟩
    refine ⟨psiBall x n, ⟨x, n, rfl⟩, ?_, hn⟩
    rw [mem_psiBall_iff, sub_self, abs_zero]
    positivity

/-- Theorem 4.16 (Hausdorff failure): `(Rzl, stTopology)` is not Hausdorff (witness `0` and `ε`).
-/
theorem not_t2Space_stTopology : ¬ @T2Space Rzl stTopology := by
  intro hT2
  let _ : TopologicalSpace Rzl := stTopology
  rcases t2_separation (x := (0 : Rzl)) (y := eps) eps_ne_zero.symm with
    ⟨U, V, hU, hV, h0U, heV, hdisj⟩
  have heU : eps ∈ U := by
    have hinf : IsInfinitesimal ((0 : Rzl) - eps) := by
      simpa using isInfinitesimal_neg isInfinitesimal_eps
    exact (mem_iff_of_isStOpen_of_isInfinitesimal hU hinf).mp h0U
  exact Set.disjoint_left.mp hdisj heU heV

/-- Erratum 2c: the paper's proof pair `ε` and `ε + 1` IS separated by disjoint `St`-open
neighborhoods (`stIntBall eps 2` and `stIntBall (eps + 1) 2`). -/
theorem stTopology_separates_eps_and_eps_add_one :
    ∃ U V : Set Rzl, @IsOpen Rzl stTopology U ∧ @IsOpen Rzl stTopology V ∧
      eps ∈ U ∧ eps + 1 ∈ V ∧ Disjoint U V := by
  refine ⟨stIntBall eps 2, stIntBall (eps + 1) 2, isStOpen_stIntBall eps 2,
    isStOpen_stIntBall (eps + 1) 2, mem_stIntBall_self eps 2, mem_stIntBall_self (eps + 1) 2,
    Set.disjoint_left.mpr fun z hzU hzV => ?_⟩
  have h1 : |z - eps| < (1 : Rzl) / ((2 : ℕ+) : Rzl) := stIntBall_subset_ball eps 2 hzU
  have h2 : |z - (eps + 1)| < (1 : Rzl) / ((2 : ℕ+) : Rzl) :=
    stIntBall_subset_ball (eps + 1) 2 hzV
  have htri : |(eps + 1) - eps| ≤ |(eps + 1) - z| + |z - eps| := by
    simpa [abs_sub_comm] using abs_sub_le (eps + 1) z eps
  have hsum : (1 : Rzl) / ((2 : ℕ+) : Rzl) + (1 : Rzl) / ((2 : ℕ+) : Rzl) = 1 := by
    simpa using one_div_two_mul_add 1
  rw [add_sub_cancel_left, abs_one, abs_sub_comm (eps + 1) z] at htri
  linarith

/-- Theorem 4.16 (preregularity): `(Rzl, stTopology)` is an `R1Space`. -/
theorem r1Space_stTopology : @R1Space Rzl stTopology := by
  let _ : TopologicalSpace Rzl := stTopology
  rw [r1Space_iff_inseparable_or_disjoint_nhds]
  intro x y
  by_cases hinf : IsInfinitesimal (x - y)
  · left
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    exact mem_iff_of_isStOpen_of_isInfinitesimal hU hinf
  · right
    rw [isInfinitesimal_def] at hinf
    push Not at hinf
    rcases hinf with ⟨n, hn⟩
    refine Filter.disjoint_iff.mpr ⟨stIntBall x (2 * n),
      IsOpen.mem_nhds (isStOpen_stIntBall x (2 * n)) (mem_stIntBall_self x (2 * n)),
      stIntBall y (2 * n),
      IsOpen.mem_nhds (isStOpen_stIntBall y (2 * n)) (mem_stIntBall_self y (2 * n)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : |z - x| < (1 : Rzl) / ((2 * n : ℕ+) : Rzl) := stIntBall_subset_ball x (2 * n) hzx
    have h2 : |z - y| < (1 : Rzl) / ((2 * n : ℕ+) : Rzl) := stIntBall_subset_ball y (2 * n) hzy
    have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
    rw [abs_sub_comm x z] at htri
    have hsum := one_div_two_mul_add n
    linarith

/-- Theorem 4.17 (disconnectedness): `(Rzl, eTopology)` is not connected, via the clopen
partition `{x | x < 0 ∨ IsInfinitesimal x}` and its complement. -/
theorem not_connectedSpace_eTopology : ¬ @ConnectedSpace Rzl eTopology := by
  intro hconn
  let _ : TopologicalSpace Rzl := eTopology
  let S₁ : Set Rzl := {x | x < 0 ∨ IsInfinitesimal x}
  let S₂ : Set Rzl := S₁ᶜ
  have heps_lt : ∀ n : ℕ+, eps < (1 : Rzl) / (n : Rzl) := fun n => by
    have h := (isInfinitesimal_def eps).mp isInfinitesimal_eps n
    rwa [abs_of_pos eps_pos] at h
  have hS₁_open : IsOpen S₁ := isEOpen_iff_pos_ball.mpr fun x hx => by
    rcases hx with hneg | hinf
    · refine ⟨-x, neg_pos.mpr hneg, fun z hz => Or.inl ?_⟩
      rw [ball_eq_Ioo] at hz
      linarith [hz.2]
    · refine ⟨eps, eps_pos, fun z hz => Or.inr ?_⟩
      have hzx : IsInfinitesimal (z - x) := (isInfinitesimal_def (z - x)).mpr fun n =>
        lt_trans hz (heps_lt n)
      have hsum : z = x + (z - x) := by ring
      rw [hsum]
      exact isInfinitesimal_add hinf hzx
  have hS₂_open : IsOpen S₂ := isEOpen_iff_pos_ball.mpr fun x hx => by
    have hx_nonneg : 0 ≤ x := not_lt.mp fun hlt => hx (Or.inl hlt)
    have hx_not_inf : ¬ IsInfinitesimal x := fun hinf => hx (Or.inr hinf)
    rw [isInfinitesimal_def] at hx_not_inf
    push Not at hx_not_inf
    rcases hx_not_inf with ⟨n, hn⟩
    rw [abs_of_nonneg hx_nonneg] at hn
    refine ⟨eps, eps_pos, fun z hz hzS₁ => ?_⟩
    have hzx_inf : IsInfinitesimal (z - x) := (isInfinitesimal_def (z - x)).mpr fun m =>
      lt_trans hz (heps_lt m)
    rcases hzS₁ with hzneg | hzinf
    · have hlt : |z - x| < eps := hz
      have heps := heps_lt n
      rw [abs_of_neg (by linarith)] at hlt
      linarith
    · have hx_eq : x = z - (z - x) := by ring
      exact hx (Or.inr (hx_eq ▸ isInfinitesimal_sub hzinf hzx_inf))
  have hpre : IsPreconnected (Set.univ : Set Rzl) := hconn.isPreconnected_univ
  have hne := hpre S₁ S₂ hS₁_open hS₂_open (fun x _ => by by_cases hx : x ∈ S₁ <;> simp [S₂])
    ⟨0, Set.mem_univ 0, Or.inr isInfinitesimal_zero⟩
    ⟨1, Set.mem_univ 1, fun h1 => by
      rcases h1 with hlt | hinf
      · exact not_lt_of_ge zero_le_one hlt
      · have := (isInfinitesimal_def (1 : Rzl)).mp hinf 1; simp at this⟩
  rcases hne with ⟨x, _, hx1, hx2⟩
  exact hx2 hx1

/-- Theorem 4.17 (Hausdorff): `(Rzl, eTopology)` is Hausdorff. -/
theorem t2Space_eTopology : @T2Space Rzl eTopology := by
  let _ : TopologicalSpace Rzl := eTopology
  refine ⟨fun x y hne => ?_⟩
  have hr : (0 : Rzl) < distRzl x y / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  refine ⟨ball x (distRzl x y / 2), ball y (distRzl x y / 2),
    by rw [isOpen_eTopology_iff, ball_eq_Ioo]; exact isEOpen_Ioo _ _,
    by rw [isOpen_eTopology_iff, ball_eq_Ioo]; exact isEOpen_Ioo _ _,
    mem_ball_self hr, mem_ball_self hr, Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
  have h1 : |z - x| < |y - x| / 2 := hzx
  have h2 : |z - y| < |y - x| / 2 := hzy
  have htri : |y - x| ≤ |y - z| + |z - x| := abs_sub_le y z x
  rw [abs_sub_comm y z] at htri
  linarith

/-- Example 4.19: open intervals `(a, b)` with `a < b` form a topological basis for `ℝ`. -/
theorem isTopologicalBasis_Ioo_real :
    TopologicalSpace.IsTopologicalBasis {s : Set ℝ | ∃ a b : ℝ, a < b ∧ s = Set.Ioo a b} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact isOpen_Ioo
  · intro x U hx hU
    rcases Metric.isOpen_iff.mp hU x hx with ⟨r, hr, hsub⟩
    refine ⟨Set.Ioo (x - r) (x + r), ⟨x - r, x + r, by linarith, rfl⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    simpa [Real.ball_eq_Ioo] using hsub

/-- Theorem 4.23 (first-countability): `(Rzl, eTopology)` is first-countable with local basis
`{ball x (eps ^ n) | n : ℕ}` at every `x`. -/
theorem firstCountable_eTopology : @FirstCountableTopology Rzl eTopology := by
  let _ : TopologicalSpace Rzl := eTopology
  refine ⟨fun x => ?_⟩
  have hbasis : (𝓝 x).HasBasis (fun _ : ℕ => True) (fun n => ball x (eps ^ n)) := by
    refine ⟨fun s => ?_⟩
    rw [mem_nhds_iff]
    constructor
    · rintro ⟨U, hUs, hU, hxU⟩
      rcases isEOpen_iff_pos_ball.mp hU x hxU with ⟨r, hr, hsub⟩
      rcases exists_eps_pow_lt hr with ⟨n, hn⟩
      exact ⟨n, trivial, (ball_subset_ball hn.le).trans (hsub.trans hUs)⟩
    · rintro ⟨n, -, hsub⟩
      refine ⟨ball x (eps ^ n), hsub, ?_, mem_ball_self (eps_pow_pos n)⟩
      rw [isOpen_eTopology_iff, ball_eq_Ioo]
      exact isEOpen_Ioo _ _
  exact hbasis.isCountablyGenerated

private theorem not_secondCountable_of_uncountable_disjoint_open
    (t : TopologicalSpace Rzl) (U : ℝ → Set Rzl) (p : ℝ → Rzl)
    (hopen : ∀ r, @IsOpen Rzl t (U r)) (hmem : ∀ r, p r ∈ U r)
    (hdisj : Pairwise (fun r₁ r₂ => Disjoint (U r₁) (U r₂))) :
    ¬ @SecondCountableTopology Rzl t := by
  intro hsc
  let _ : TopologicalSpace Rzl := t
  rcases TopologicalSpace.exists_countable_basis Rzl with ⟨B, hB_count, -, hB_basis⟩
  have hex : ∀ r : ℝ, ∃ b ∈ B, p r ∈ b ∧ b ⊆ U r := fun r =>
    hB_basis.exists_subset_of_mem_open (hmem r) (hopen r)
  choose b hbB hpb hbU using hex
  have hinj : Function.Injective b := by
    intro r₁ r₂ heq
    by_contra hne
    have hp1 : p r₁ ∈ U r₂ := hbU r₂ (heq ▸ hpb r₁)
    exact Set.disjoint_left.mp (hdisj hne) (hmem r₁) hp1
  have hcount : (Set.univ : Set ℝ).Countable := by
    rw [← Set.countable_coe_iff]
    have : Countable B := Set.countable_coe_iff.mpr hB_count
    have hinj' : Function.Injective (fun r : Set.univ => (⟨b r.1, hbB r.1⟩ : B)) := by
      intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    exact Function.Injective.countable hinj'
  exact Cardinal.not_countable_real hcount

/-- Theorem 4.23 (non-second-countability): `(Rzl, eTopology)` is not second-countable, via the
uncountably many pairwise disjoint nonempty `e`-open balls `ball (ofReal r) eps`. -/
theorem not_secondCountable_eTopology :
    ¬ @SecondCountableTopology Rzl eTopology := by
  refine not_secondCountable_of_uncountable_disjoint_open eTopology
    (fun r => ball (ofReal r) eps) ofReal
    (fun r => by rw [isOpen_eTopology_iff, ball_eq_Ioo]; exact isEOpen_Ioo _ _)
    (fun r => mem_ball_self eps_pos)
    (fun r₁ r₂ hne => Set.disjoint_left.mpr fun z hz1 hz2 => ?_)
  have h1 : |z - ofReal r₁| < eps := hz1
  have h2 : |z - ofReal r₂| < eps := hz2
  have htri : |ofReal r₁ - ofReal r₂| ≤ |ofReal r₁ - z| + |z - ofReal r₂| :=
    abs_sub_le _ _ _
  rw [abs_sub_comm (ofReal r₁) z] at htri
  have hinf : IsInfinitesimal (ofReal (r₁ - r₂)) := by
    have hlt : |ofReal (r₁ - r₂)| < eps + eps := by
      rw [map_sub]; linarith
    rw [isInfinitesimal_def]
    intro n
    have h2e : eps + eps < (1 : Rzl) / (n : Rzl) := by
      have h := (isInfinitesimal_def (eps + eps)).mp
        (isInfinitesimal_add isInfinitesimal_eps isInfinitesimal_eps) n
      rw [abs_of_pos (add_pos eps_pos eps_pos)] at h
      exact h
    exact lt_trans hlt h2e
  have h0 : r₁ - r₂ = 0 := by
    have := isInfinitesimal_iff_coeff.mp hinf 0 le_rfl
    simpa using this
  exact hne (sub_eq_zero.mp h0)

/-- Erratum 2d (footnote to Theorem 4.23): `(Rzl, stTopology)` is NOT second-countable on all of
`Rzl`, via the uncountably many pairwise disjoint nonempty `St`-open sets
`stIntBall (ofReal r * omega) 1`. -/
theorem not_secondCountable_stTopology :
    ¬ @SecondCountableTopology Rzl stTopology := by
  refine not_secondCountable_of_uncountable_disjoint_open stTopology
    (fun r => stIntBall (ofReal r * omega) 1) (fun r => ofReal r * omega)
    (fun r => isStOpen_stIntBall _ 1)
    (fun r => mem_stIntBall_self _ 1)
    (fun r₁ r₂ hne => Set.disjoint_left.mpr fun z hz1 hz2 => ?_)
  have h1 : |z - ofReal r₁ * omega| < (1 : Rzl) := by
    simpa using stIntBall_subset_ball (ofReal r₁ * omega) 1 hz1
  have h2 : |z - ofReal r₂ * omega| < (1 : Rzl) := by
    simpa using stIntBall_subset_ball (ofReal r₂ * omega) 1 hz2
  have htri : |ofReal r₁ * omega - ofReal r₂ * omega| < single 0 2 := by
    have hle : |ofReal r₁ * omega - ofReal r₂ * omega| ≤
        |ofReal r₁ * omega - z| + |z - ofReal r₂ * omega| := abs_sub_le _ _ _
    rw [abs_sub_comm (ofReal r₁ * omega) z] at hle
    have h2s : (2 : Rzl) = single 0 2 := by rw [← ofReal_def, map_ofNat]
    linarith
  have hc := (coeff_eq_zero_of_abs_lt_single htri).1 (-1) (by omega)
  simp only [coeff_sub, coeff_ofReal_mul, coeff_omega, ite_true, mul_one] at hc
  exact hne (sub_eq_zero.mp hc)

/-- Erratum 2d repair: restricted to the finite subring `{x : Rzl // IsFinite x}`, the subspace
topology induced by `stTopology` IS second-countable, with countable basis
`{ {x // x.1 ∈ stIntBall (ofReal q) n} | q : ℚ, n : ℕ+ }`. -/
theorem secondCountable_stTopology_finite :
    @SecondCountableTopology {x : Rzl // IsFinite x}
      (TopologicalSpace.induced Subtype.val stTopology) := by
  let _ : TopologicalSpace {x : Rzl // IsFinite x} :=
    TopologicalSpace.induced Subtype.val stTopology
  let F := {x : Rzl // IsFinite x}
  let B : Set (Set F) :=
    Set.range (fun p : ℚ × ℕ+ => {x : F | x.1 ∈ stIntBall (ofReal (p.1 : ℝ)) p.2})
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨⟨q, n⟩, rfl⟩
      exact ⟨stIntBall (ofReal (q : ℝ)) n, isStOpen_stIntBall _ n, rfl⟩
    · intro x U hx hU
      rcases hU with ⟨V, hV, rfl⟩
      rcases hV x.1 hx with ⟨n, hn⟩
      have hpos4 : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
      rcases exists_rat_btwn (sub_lt_self (st x.1) hpos4) with ⟨q, hq1, hq2⟩
      have hq_abs : |st x.1 - (q : ℝ)| < 1 / (4 * (n : ℝ)) := by
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hdiff_lt : |x.1 - ofReal (q : ℝ)| < (1 : Rzl) / ((4 * n : ℕ+) : Rzl) := by
        have hfin : IsFinite (x.1 - ofReal (q : ℝ)) := isFinite_sub x.2 (isFinite_ofReal _)
        have h4 : (1 : Rzl) / ((4 * n : ℕ+) : Rzl) = single 0 (1 / (4 * (n : ℝ))) := by
          rw [one_div_pnat_eq_single]; push_cast; rfl
        rw [h4]
        refine abs_lt_single_of_coeff_zero (isFinite_iff_coeff.mp hfin) ?_
        rw [coeff_sub, coeff_ofReal]
        simpa [st_def] using hq_abs
      refine ⟨{y : F | y.1 ∈ stIntBall (ofReal (q : ℝ)) (2 * n)}, ⟨(q, 2 * n), rfl⟩, ?_, ?_⟩
      · refine ⟨4 * n, ?_⟩
        change |x.1 - ofReal (q : ℝ)| <
          (1 : Rzl) / ((2 * n : ℕ+) : Rzl) - (1 : Rzl) / ((4 * n : ℕ+) : Rzl)
        have h4n : (4 * n : ℕ+) = 2 * (2 * n) :=
          PNat.eq (by change 4 * (n : ℕ) = 2 * (2 * (n : ℕ)); ring)
        have hsub : (1 : Rzl) / ((2 * n : ℕ+) : Rzl) - (1 : Rzl) / ((4 * n : ℕ+) : Rzl) =
            (1 : Rzl) / ((4 * n : ℕ+) : Rzl) := by
          rw [h4n]
          exact one_div_sub_one_div_two_mul (2 * n)
        rw [hsub]
        exact hdiff_lt
      · intro y hy
        apply hn
        rw [mem_ball_iff]
        have hy1 : |y.1 - ofReal (q : ℝ)| < (1 : Rzl) / ((2 * n : ℕ+) : Rzl) :=
          stIntBall_subset_ball (ofReal (q : ℝ)) (2 * n) hy
        have htri : |y.1 - x.1| ≤ |y.1 - ofReal (q : ℝ)| + |ofReal (q : ℝ) - x.1| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (ofReal (q : ℝ)) x.1] at htri
        have h4le : (1 : Rzl) / ((4 * n : ℕ+) : Rzl) ≤ (1 : Rzl) / ((2 * n : ℕ+) : Rzl) :=
          one_div_pnat_le_of_le (by change 2 * (n : ℕ) ≤ 4 * (n : ℕ); omega)
        have hsum := one_div_two_mul_add n
        linarith
  exact ⟨⟨B, Set.countable_range _, hB.eq_generateFrom⟩⟩

end

end Papers.arxiv_2009_11424
