module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Relations among Open-loop
   Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time
   Systems", arXiv:2004.05619 (v1), https://arxiv.org/abs/2004.05619v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_05619.Defs
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Join

/-!
# Zonotope Geometry of Controllability Regions and Control Ability (§4)

Formalization of Section 4 of Mingwang Zhao, *"Relations among Open-loop Control Ability,
Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems"*
(`arXiv:2004.05619v1`), under standard Lean axioms:

1. **Canonical Zonotope Bridge** (`paper03v3.tex:300, 307`): identifies $R(N) = R_{a,\infty}(N)$
   as a translate of `Convex.zonotope Finset.univ` with generators $2 A^k B e_j$, yielding
   polytopality, compactness, closedness, and boundedness for $R(N)$ and $R^c_{a,\infty}(N)$.
2. **Vertex Characterization (Property 1)** (`pr:p0301`, `eq:a0222`): characterizes
   `Set.extremePoints ℝ (unitControllabilityRegion sys N)` via `zonotopeSignVertex sys N d` over
   generic directions `IsGenericDirection sys N d`, with a 2D non-generic counterexample.
3. **Dimension and Monotonic Expansion (Property 2)** (`pr:p0302`, `eq:a0223`, `eq:a0224`):
   proves affine-span and controllability-index dimension formulas for $N \ge \mathrm{card}(n)$,
   the uncontrollable expansion property (`eq:a0224`), disproofs of literal `eq:a0223` (universal
   single-input $N \to N + 1$ obstruction plus 2D nonsingular and nilpotent witnesses), and the
   sharp repair under nonsingular $A$ and $N_1 + \mathrm{card}(n) \le N_2$.
4. **Control Ability Comparisons (Definitions 1 & 2)** (`de:d0301`, `de:d0302`, `eq:a0225`,
   `eq:a0226`): defines pointwise, global, and threshold control-ability relations, proves interior
   characterization, transitivity, the single-input $N = 1$ obstruction in dimension $\ge 2$, and
   a controllable 2D non-vacuity witness for `StrongerControlAbilityFrom (Fintype.card (Fin 2))`.
-/

public section

namespace Papers.arxiv_2004_05619

open Matrix BigOperators Set
open scoped Pointwise

/-! ## §4.1 Canonical Zonotope Representation and Topological Properties -/

section Generators

variable {n r : Type*} [Fintype n] [DecidableEq n]

/-- The $(k, j)$-th generator column vector $A^k B e_j \in \mathbb{R}^n$ of the controllability
zonotope $R(N)$ (`paper03v3.tex:300, 307`). -/
def LDTSystem.generator (sys : LDTSystem n r) (k : ℕ) (j : r) : n → ℝ :=
  fun i ↦ (sys.A ^ k * sys.B) i j

theorem LDTSystem.generator_def (sys : LDTSystem n r) (k : ℕ) (j : r) :
    sys.generator k j = fun i ↦ (sys.A ^ k * sys.B) i j := by rfl

@[simp]
theorem LDTSystem.generator_apply (sys : LDTSystem n r) (k : ℕ) (j : r) (i : n) :
    sys.generator k j i = (sys.A ^ k * sys.B) i j := by rfl

/-- A direction $d \in \mathbb{R}^n$ is **generic** for $(A, B, N)$ if it is not orthogonal to any
nonzero generator $A^k B e_j$ ($0 \le k < N$). -/
def IsGenericDirection (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) : Prop :=
  ∀ (k : Fin N) (j : r), sys.generator (k : ℕ) j ≠ 0 →
    dotProduct d (sys.generator (k : ℕ) j) ≠ 0

@[simp]
theorem isGenericDirection_iff (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) :
    IsGenericDirection sys N d ↔
      ∀ (k : Fin N) (j : r), sys.generator (k : ℕ) j ≠ 0 →
        dotProduct d (sys.generator (k : ℕ) j) ≠ 0 := Iff.rfl

end Generators

section ZonotopeBridge

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]

private lemma mulVec_eq_sum_smul_generator (sys : LDTSystem n r) (k : ℕ) (v : r → ℝ) :
    ((sys.A ^ k) * sys.B) *ᵥ v = ∑ j : r, v j • sys.generator k j := by
  ext i
  simp [Matrix.mulVec, dotProduct, LDTSystem.generator_apply, Finset.sum_apply, mul_comm]

private lemma sum_mulVec_eq_sum_prod_generator (sys : LDTSystem n r) (N : ℕ)
    (z : Fin N → r → ℝ) :
    (∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k) =
      ∑ p : Fin N × r, z p.1 p.2 • sys.generator (p.1 : ℕ) p.2 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ mulVec_eq_sum_smul_generator sys (k : ℕ) (z k)

/-- **Canonical zonotope bridge** (`paper03v3.tex:300, 307`): $R(N) = R_{a,\infty}(N)$ equals the
translate of `Convex.zonotope Finset.univ` with generators $2 A^k B e_j$ by
$-\sum_{k, j} A^k B e_j$. -/
theorem unitControllabilityRegion_eq_translate_zonotope (sys : LDTSystem n r) (N : ℕ) :
    unitControllabilityRegion sys N =
      (fun x ↦ x + (-∑ p : Fin N × r, sys.generator (p.1 : ℕ) p.2)) ''
        Convex.zonotope (Finset.univ : Finset (Fin N × r))
          (fun p : Fin N × r ↦ (2 : ℝ) • sys.generator (p.1 : ℕ) p.2) := by
  ext x
  simp only [mem_unitControllabilityRegion_iff, Set.mem_image, Convex.mem_zonotope_iff,
    Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨∑ p : Fin N × r, ((z p.1 p.2 + 1) / 2) • ((2 : ℝ) • sys.generator (p.1 : ℕ) p.2),
      ⟨fun p ↦ (z p.1 p.2 + 1) / 2, fun p ↦ ?_, rfl⟩, ?_⟩
    · have habs := abs_le.mp (hz p.1 p.2); constructor <;> linarith
    · rw [sum_mulVec_eq_sum_prod_generator, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun k j ↦ 2 * c (k, j) - 1, fun k j ↦ ?_, ?_⟩
    · have ⟨h0, h1⟩ := hc (k, j); rw [abs_le]; constructor <;> linarith
    · rw [sum_mulVec_eq_sum_prod_generator, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The unit-input controllability region $R(N)$ is a convex polytope (`paper03v3.tex:300, 307`). -/
theorem isPolytope_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ) :
    Convex.IsPolytope (unitControllabilityRegion sys N) := by
  rw [unitControllabilityRegion_eq_translate_zonotope]
  exact (Convex.isPolytope_zonotope _ _).translate _

/-- The unit-input controllability region $R(N)$ is compact. -/
theorem isCompact_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ) :
    IsCompact (unitControllabilityRegion sys N) :=
  (isPolytope_unitControllabilityRegion sys N).isCompact

/-- The unit-input controllability region $R(N)$ is closed. -/
theorem isClosed_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ) :
    IsClosed (unitControllabilityRegion sys N) :=
  (isCompact_unitControllabilityRegion sys N).isClosed

/-- The unit-input controllability region $R(N)$ is bounded. -/
theorem isBounded_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ) :
    Bornology.IsBounded (unitControllabilityRegion sys N) :=
  (isPolytope_unitControllabilityRegion sys N).isBounded

private lemma narrowControllabilityRegion_unit_eq_linearImage (sys : LDTSystem n r) (N : ℕ) :
    narrowControllabilityRegion sys N (unitInputConstraint N) =
      sys.A⁻¹.mulVecLin '' unitControllabilityRegion ⟨sys.A⁻¹, sys.B⟩ N := by
  have hneg : ∀ u : Fin N → r → ℝ,
      u ∈ unitInputConstraint N ↔ -u ∈ unitInputConstraint N := fun u ↦ by
    simp only [mem_unitInputConstraint_iff, Pi.neg_apply, abs_neg]
  rw [narrowControllabilityRegion_eq_image_inv_controllabilityRegion sys N hneg,
    unitControllabilityRegion_def]
  rfl

/-- The narrow unit-input controllability region $R^c_{a,\infty}(N)$ is a convex polytope. -/
theorem isPolytope_narrowControllabilityRegion_unit (sys : LDTSystem n r) (N : ℕ) :
    Convex.IsPolytope (narrowControllabilityRegion sys N (unitInputConstraint N)) := by
  rw [narrowControllabilityRegion_unit_eq_linearImage]
  exact (isPolytope_unitControllabilityRegion ⟨sys.A⁻¹, sys.B⟩ N).image_linearMap sys.A⁻¹.mulVecLin

/-- The narrow unit-input controllability region $R^c_{a,\infty}(N)$ is compact. -/
theorem isCompact_narrowControllabilityRegion_unit (sys : LDTSystem n r) (N : ℕ) :
    IsCompact (narrowControllabilityRegion sys N (unitInputConstraint N)) :=
  (isPolytope_narrowControllabilityRegion_unit sys N).isCompact

/-- The narrow unit-input controllability region $R^c_{a,\infty}(N)$ is closed. -/
theorem isClosed_narrowControllabilityRegion_unit (sys : LDTSystem n r) (N : ℕ) :
    IsClosed (narrowControllabilityRegion sys N (unitInputConstraint N)) :=
  (isCompact_narrowControllabilityRegion_unit sys N).isClosed

/-- The narrow unit-input controllability region $R^c_{a,\infty}(N)$ is bounded. -/
theorem isBounded_narrowControllabilityRegion_unit (sys : LDTSystem n r) (N : ℕ) :
    Bornology.IsBounded (narrowControllabilityRegion sys N (unitInputConstraint N)) :=
  (isPolytope_narrowControllabilityRegion_unit sys N).isBounded

/-! ## §4.2 Property 1: Vertices of the Controllability Zonotope -/

/-- The sign-maximizing vector $\sum_{k=0}^{N-1} \sum_j \mathrm{sgn}(d^T A^k B e_j) A^k B e_j$
in direction $d \in \mathbb{R}^n$ (`pr:p0301`, `eq:a0222`, `paper03v3.tex:316`). -/
noncomputable def zonotopeSignVertex (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) : n → ℝ :=
  ∑ k : Fin N, ∑ j : r, Real.sign (dotProduct d (sys.generator (k : ℕ) j)) •
    sys.generator (k : ℕ) j

theorem zonotopeSignVertex_def (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) :
    zonotopeSignVertex sys N d =
      ∑ k : Fin N, ∑ j : r, Real.sign (dotProduct d (sys.generator (k : ℕ) j)) •
        sys.generator (k : ℕ) j := by rfl

/-- Matrix-vector form of `zonotopeSignVertex` matching `eq:a0222`. -/
theorem zonotopeSignVertex_eq_sum_mulVec (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) :
    zonotopeSignVertex sys N d =
      ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ
        (fun j ↦ Real.sign (dotProduct d (sys.generator (k : ℕ) j))) := by
  rw [zonotopeSignVertex_def]
  exact Finset.sum_congr rfl fun k _ ↦ (mulVec_eq_sum_smul_generator sys (k : ℕ) _).symm

private lemma abs_sign_le_one (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · simp
  · rw [Real.sign_of_pos h]; norm_num

private lemma sign_mul_self_eq_abs (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma mul_dot_le_abs {c a : ℝ} (hc : |c| ≤ 1) : c * a ≤ |a| :=
  calc
    c * a ≤ |c * a| := le_abs_self _
    _ = |c| * |a| := abs_mul c a
    _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right hc (abs_nonneg a)
    _ = |a| := one_mul _

/-- For every direction $d \in \mathbb{R}^n$, `zonotopeSignVertex sys N d` lies in $R(N)$. -/
theorem zonotopeSignVertex_mem_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ)
    (d : n → ℝ) :
    zonotopeSignVertex sys N d ∈ unitControllabilityRegion sys N := by
  rw [mem_unitControllabilityRegion_iff]
  exact ⟨fun k j ↦ Real.sign (dotProduct d (sys.generator (k : ℕ) j)),
    fun _ _ ↦ abs_sign_le_one _, zonotopeSignVertex_eq_sum_mulVec sys N d⟩

private lemma dotProduct_zonotopeSignVertex (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) :
    dotProduct d (zonotopeSignVertex sys N d) =
      ∑ k : Fin N, ∑ j : r, |dotProduct d (sys.generator (k : ℕ) j)| := by
  rw [zonotopeSignVertex_def, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul, sign_mul_self_eq_abs]

/-- For every direction $d \in \mathbb{R}^n$ and every $x \in R(N)$,
$d^T x \le d^T \mathrm{zonotopeSignVertex}(\Sigma, N, d)$. -/
theorem dotProduct_le_zonotopeSignVertex (sys : LDTSystem n r) (N : ℕ) (d : n → ℝ) {x : n → ℝ}
    (hx : x ∈ unitControllabilityRegion sys N) :
    dotProduct d x ≤ dotProduct d (zonotopeSignVertex sys N d) := by
  rw [mem_unitControllabilityRegion_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  rw [dotProduct_zonotopeSignVertex, dotProduct_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mulVec_eq_sum_smul_generator, dotProduct_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [dotProduct_smul, smul_eq_mul]; exact mul_dot_le_abs (hz k j)

/-- For a generic direction $d$, `zonotopeSignVertex sys N d` is the unique maximizer of
$x \mapsto d^T x$ on $R(N)$. -/
theorem eq_zonotopeSignVertex_of_dotProduct_eq (sys : LDTSystem n r) (N : ℕ) {d : n → ℝ}
    (hd : IsGenericDirection sys N d) {x : n → ℝ} (hx : x ∈ unitControllabilityRegion sys N)
    (hmax : dotProduct d x = dotProduct d (zonotopeSignVertex sys N d)) :
    x = zonotopeSignVertex sys N d := by
  rw [mem_unitControllabilityRegion_iff] at hx
  rcases hx with ⟨z, hz, rfl⟩
  rw [dotProduct_zonotopeSignVertex] at hmax
  have hsum_k : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      (∑ j : r, z k j * dotProduct d (sys.generator (k : ℕ) j)) =
        ∑ j : r, |dotProduct d (sys.generator (k : ℕ) j)| :=
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_dot_le_abs (hz k j)).mp (by
        simpa only [dotProduct_sum, mulVec_eq_sum_smul_generator, dotProduct_smul,
          smul_eq_mul] using hmax)
  have hsum_kj : ∀ (k : Fin N) (j : r),
      z k j * dotProduct d (sys.generator (k : ℕ) j) =
        |dotProduct d (sys.generator (k : ℕ) j)| := fun k j ↦
    (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ mul_dot_le_abs (hz k j')).mp
      (hsum_k k (Finset.mem_univ k)) j (Finset.mem_univ j)
  rw [zonotopeSignVertex_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_eq_sum_smul_generator]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hg : sys.generator (k : ℕ) j = 0
  · simp [hg]
  · have heq := hsum_kj k j
    rcases lt_or_gt_of_ne (hd k j hg) with hneg | hpos
    · rw [abs_of_neg hneg] at heq
      rw [mul_right_cancel₀ hneg.ne (by linarith : z k j * _ = (-1) * _), Real.sign_of_neg hneg]
    · rw [abs_of_pos hpos] at heq
      rw [mul_right_cancel₀ hpos.ne' (by linarith : z k j * _ = 1 * _), Real.sign_of_pos hpos]

/-- **Property 1 (sufficiency)** (`pr:p0301`, `eq:a0222`): for any generic direction $d$,
`zonotopeSignVertex sys N d` is an extreme point (vertex) of $R(N)$. -/
theorem zonotopeSignVertex_mem_extremePoints_of_isGeneric (sys : LDTSystem n r) (N : ℕ)
    {d : n → ℝ} (hd : IsGenericDirection sys N d) :
    zonotopeSignVertex sys N d ∈ Set.extremePoints ℝ (unitControllabilityRegion sys N) := by
  refine ⟨zonotopeSignVertex_mem_unitControllabilityRegion sys N d, ?_⟩
  intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have h1 := dotProduct_le_zonotopeSignVertex sys N d hx₁
  have h2 := dotProduct_le_zonotopeSignVertex sys N d hx₂
  have hdot : a * dotProduct d x₁ + b * dotProduct d x₂ =
      dotProduct d (zonotopeSignVertex sys N d) := by
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using congrArg (dotProduct d) hcomb
  have heq1 : dotProduct d x₁ = dotProduct d (zonotopeSignVertex sys N d) := by
    by_contra hne
    have hlt1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) ha
    have hle2 := mul_le_mul_of_nonneg_left h2 hb.le
    have hsum : a * dotProduct d (zonotopeSignVertex sys N d) +
        b * dotProduct d (zonotopeSignVertex sys N d) =
        dotProduct d (zonotopeSignVertex sys N d) := by rw [← add_mul, hab, one_mul]
    linarith
  exact eq_zonotopeSignVertex_of_dotProduct_eq sys N hd hx₁ heq1

private lemma not_mem_convexHull_of_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x : E} (hx : x ∈ Set.extremePoints ℝ K)
    {T : Finset E} (hTK : (T : Set E) ⊆ K) (hxT : x ∉ T) :
    x ∉ convexHull ℝ (T : Set E) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T₀ _ ih =>
    intro hmem
    have hyK : y ∈ K := hTK (by simp)
    have hT₀K : (T₀ : Set E) ⊆ K := fun z hz ↦ hTK (by simp [hz])
    have hx_ne_y : x ≠ y := fun h ↦ hxT (by simp [h])
    have hxT₀ : x ∉ T₀ := fun h ↦ hxT (by simp [h])
    rw [Finset.coe_insert, TauCeti.mem_convexHull_insert] at hmem
    rcases hmem with rfl | ⟨z, hz, a, b, ha, hb, hab, hcomb⟩
    · exact hx_ne_y rfl
    · have hzK : z ∈ K := convexHull_min hT₀K hK hz
      rcases eq_or_ne x z with rfl | hx_ne_z
      · exact ih hT₀K hxT₀ hz
      · have hopen : x ∈ openSegment ℝ y z :=
          ⟨a, b,
            lt_of_le_of_ne ha fun ha0 ↦ hx_ne_z (by
              have hb1 : b = 1 := by linarith
              rw [← ha0, hb1, zero_smul, one_smul, zero_add] at hcomb; exact hcomb.symm),
            lt_of_le_of_ne hb fun hb0 ↦ hx_ne_y (by
              have ha1 : a = 1 := by linarith
              rw [← hb0, ha1, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm),
            hab, hcomb⟩
        exact hx_ne_y (hx.2 hyK hzK hopen).symm

/-- **Property 1 (exact characterization)** (`pr:p0301`, `eq:a0222`): the set of extreme points
(vertices) of $R(N)$ equals the set of sign-maximizing vectors `zonotopeSignVertex sys N d`
over generic directions $d \in \mathbb{R}^n$. -/
theorem extremePoints_unitControllabilityRegion_eq (sys : LDTSystem n r) (N : ℕ) :
    Set.extremePoints ℝ (unitControllabilityRegion sys N) =
      {x : n → ℝ | ∃ d : n → ℝ, IsGenericDirection sys N d ∧ x = zonotopeSignVertex sys N d} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨S, hS⟩ := isPolytope_unitControllabilityRegion sys N
    have hK_conv := convex_unitControllabilityRegion sys N
    have hSK : (S : Set (n → ℝ)) ⊆ unitControllabilityRegion sys N := by
      rw [← hS]; exact subset_convexHull ℝ _
    have hxS : x ∈ S := by
      by_contra hx_not
      exact not_mem_convexHull_of_mem_extremePoints hK_conv hx hSK hx_not (hS.symm ▸ hx.1)
    let S' : Finset (n → ℝ) := S.erase x
    by_cases hS'_empty : S' = ∅
    · have hK_sub : unitControllabilityRegion sys N ⊆ {x} := by
        rw [← hS]
        refine convexHull_min (fun y hy ↦ ?_) (convex_singleton x)
        by_contra hne
        have : y ∈ S' := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hy⟩
        rw [hS'_empty] at this; exact Finset.notMem_empty y this
      refine ⟨0, fun k j hg ↦ False.elim ?_, ?_⟩
      · have hpos : sys.generator (k : ℕ) j ∈ unitControllabilityRegion sys N := by
          rw [mem_unitControllabilityRegion_iff]
          refine ⟨fun k' j' ↦ if k' = k ∧ j' = j then 1 else 0,
            fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
          rw [sum_mulVec_eq_sum_prod_generator, Finset.sum_eq_single ((k, j) : Fin N × r)]
          · simp
          · intro p _ hp
            have hnot : ¬ (p.1 = k ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 : sys.generator (k : ℕ) j = x := hK_sub hpos
        have h2 : sys.generator (k : ℕ) j = -x :=
          neg_eq_iff_eq_neg.mp (hK_sub (neg_mem_unitControllabilityRegion sys N hpos))
        have h3 : (2 : ℝ) • sys.generator (k : ℕ) j = 0 := by
          rw [two_smul]
          calc
            sys.generator (k : ℕ) j + sys.generator (k : ℕ) j = x + (-x) :=
              congrArg₂ (· + ·) h1 h2
            _ = 0 := add_neg_cancel x
        exact hg ((smul_eq_zero.mp h3).resolve_left (by norm_num))
      · have h0 : (0 : n → ℝ) = x := hK_sub (zero_mem_unitControllabilityRegion sys N)
        rw [← h0, zonotopeSignVertex_def]; simp
    · have hxC : x ∉ convexHull ℝ (S' : Set (n → ℝ)) :=
        not_mem_convexHull_of_mem_extremePoints hK_conv hx
          (fun y hy ↦ hSK (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hy)))
          (Finset.notMem_erase x S)
      obtain ⟨f, u, hfu_x, hfu_C⟩ := geometric_hahn_banach_point_closed
        (convex_convexHull ℝ _) (S'.finite_toSet.isCompact_convexHull ℝ).isClosed hxC
      let d : n → ℝ := fun i ↦ -f (Pi.single i 1)
      have hdot_eq : ∀ v : n → ℝ, dotProduct d v = -f v := fun v ↦ by
        have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        rw [map_sum, ← Finset.sum_neg_distrib]
        simp only [dotProduct, d, map_smul, smul_eq_mul, neg_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hstrict : ∀ y ∈ unitControllabilityRegion sys N, y ≠ x →
          dotProduct d y < dotProduct d x := by
        intro y hy hy_ne
        have hy_hull : y ∈ convexHull ℝ ((insert x S' : Finset (n → ℝ)) : Set (n → ℝ)) := by
          rw [Finset.insert_erase hxS, hS]; exact hy
        rw [Finset.coe_insert, TauCeti.mem_convexHull_insert] at hy_hull
        rcases hy_hull with rfl | ⟨z, hzC, a, b, ha, hb, hab, hcomb⟩
        · exact (hy_ne rfl).elim
        · have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ hy_ne (by
            have ha1 : a = 1 := by linarith
            rw [← hb0, ha1, zero_smul, one_smul, add_zero] at hcomb; exact hcomb.symm)
          have hfz : dotProduct d z < dotProduct d x := by
            rw [hdot_eq z, hdot_eq x]; linarith [hfu_C z hzC]
          rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have h2 : b * dotProduct d z < b * dotProduct d x := mul_lt_mul_of_pos_left hfz hb_pos
          have hsum : a * dotProduct d x + b * dotProduct d x = dotProduct d x := by
            rw [← add_mul, hab, one_mul]
          linarith
      have hx_eq : x = zonotopeSignVertex sys N d := by
        by_contra hne
        linarith [hstrict (zonotopeSignVertex sys N d)
          (zonotopeSignVertex_mem_unitControllabilityRegion sys N d) (Ne.symm hne),
          dotProduct_le_zonotopeSignVertex sys N d hx.1]
      refine ⟨d, ?_, hx_eq⟩
      intro k₀ j₀ hg₀ hdot₀
      let z' : Fin N → r → ℝ := fun k j ↦
        if k = k₀ ∧ j = j₀ then 1 else Real.sign (dotProduct d (sys.generator (k : ℕ) j))
      let y : n → ℝ := ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z' k
      have hy_mem : y ∈ unitControllabilityRegion sys N :=
        (mem_unitControllabilityRegion_iff sys N y).mpr
          ⟨z', fun _ _ ↦ by dsimp only [z']; split_ifs <;> [norm_num; exact abs_sign_le_one _],
            rfl⟩
      have hy_sub : y - x = sys.generator (k₀ : ℕ) j₀ := by
        rw [hx_eq, zonotopeSignVertex_eq_sum_mulVec]
        dsimp only [y]
        rw [sum_mulVec_eq_sum_prod_generator, sum_mulVec_eq_sum_prod_generator,
          ← Finset.sum_sub_distrib, Finset.sum_eq_single ((k₀, j₀) : Fin N × r)]
        · simp [z', hdot₀]
        · intro p _ hp
          have hnot : ¬ (p.1 = k₀ ∧ p.2 = j₀) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
          simp [z', hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hy_ne : y ≠ x := fun h ↦ hg₀ (by rw [h, sub_self] at hy_sub; exact hy_sub.symm)
      have hdot_eq_xy : dotProduct d y = dotProduct d x := by
        have h := congrArg (dotProduct d) hy_sub; rw [dotProduct_sub, hdot₀] at h; linarith
      linarith [hstrict y hy_mem hy_ne]
  · rintro ⟨d, hd, rfl⟩
    exact zonotopeSignVertex_mem_extremePoints_of_isGeneric sys N hd

end ZonotopeBridge

/-- Concrete 2D counterexample showing that `IsGenericDirection` in Property 1 (`pr:p0301`,
`eq:a0222`) is essential: for $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $N = 3$, and $d = (0, 1)^T$, any tie-breaking
value $s_0 \in \mathbb{R}$ for $\mathrm{sgn}(0)$ yields $(0, 1)^T$, the midpoint of $(-2, 1)^T$
and $(2, 1)^T$ in $R(3)$, which is not an extreme point. -/
theorem not_mem_extremePoints_nonGeneric_counterexample :
    let sys : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, -1; 1, 0], !![1; 0]⟩
    let d : Fin 2 → ℝ := ![0, 1]
    sys.IsControllable ∧ IsUnit sys.A.det ∧ d ≠ 0 ∧ (¬ IsGenericDirection sys 3 d) ∧
      (∀ s₀ : ℝ,
        (∑ k : Fin 3, ∑ j : Fin 1,
          (if dotProduct d (sys.generator (k : ℕ) j) = 0 then s₀
            else Real.sign (dotProduct d (sys.generator (k : ℕ) j))) •
          sys.generator (k : ℕ) j) = ![0, 1]) ∧
      zonotopeSignVertex sys 3 d = ![0, 1] ∧
      ![(0 : ℝ), 1] ∉ Set.extremePoints ℝ (unitControllabilityRegion sys 3) := by
  let sys : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, -1; 1, 0], !![1; 0]⟩
  let d : Fin 2 → ℝ := ![0, 1]
  have hg0 : sys.generator 0 0 = ![1, 0] := by
    ext i; fin_cases i <;> simp [sys, LDTSystem.generator_apply]
  have hg1 : sys.generator 1 0 = ![0, 1] := by
    ext i; fin_cases i <;> simp [sys, LDTSystem.generator_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hg2 : sys.generator 2 0 = ![-1, 0] := by
    ext i; fin_cases i <;>
      simp [sys, LDTSystem.generator_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hctrl : sys.IsControllable := by
    rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
      Submodule.eq_top_iff']
    intro x
    rw [← range_horizonControllabilityLinearMap]
    refine ⟨fun k _ ↦ if k = 0 then x 0 else x 1, ?_⟩
    rw [horizonControllabilityLinearMap_apply]
    change (∑ k : Fin 2, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ fun _ ↦ if k = 0 then x 0 else x 1) = x
    rw [Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [sys, dotProduct]
  have hdet : IsUnit sys.A.det := by
    have h : sys.A.det = 1 := by simp [sys, Matrix.det_fin_two]
    rw [h]; exact isUnit_one
  have hd_ne : d ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; simp [d] at h1
  have hd0 : dotProduct d (sys.generator 0 0) = 0 := by
    rw [hg0]; simp [d, dotProduct, Fin.sum_univ_two]
  have hd1 : dotProduct d (sys.generator 1 0) = 1 := by
    rw [hg1]; simp [d, dotProduct, Fin.sum_univ_two]
  have hd2 : dotProduct d (sys.generator 2 0) = 0 := by
    rw [hg2]; simp [d, dotProduct, Fin.sum_univ_two]
  have hnot_gen : ¬ IsGenericDirection sys 3 d := fun hgen ↦
    hgen 0 0 (fun h ↦ by
      simp only [Fin.val_zero] at h; rw [hg0] at h
      have h0 := congrFun h 0; norm_num at h0) hd0
  have htie : ∀ s₀ : ℝ,
      (∑ k : Fin 3, ∑ j : Fin 1,
        (if dotProduct d (sys.generator (k : ℕ) j) = 0 then s₀
          else Real.sign (dotProduct d (sys.generator (k : ℕ) j))) •
        sys.generator (k : ℕ) j) = ![0, 1] := fun s₀ ↦ by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Fin.val_two, hd0, hd1, hd2,
      ↓reduceIte, one_ne_zero, Real.sign_one, one_smul]
    rw [hg0, hg1, hg2]; ext i; fin_cases i <;> simp [Pi.add_apply]
  have hvert : zonotopeSignVertex sys 3 d = ![0, 1] := by
    rw [zonotopeSignVertex_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Fin.val_two, hd0, hd1, hd2,
      Real.sign_zero, Real.sign_one, zero_smul, one_smul, zero_add, add_zero]
    exact hg1
  have hnot_ext : ![(0 : ℝ), 1] ∉ Set.extremePoints ℝ (unitControllabilityRegion sys 3) := by
    intro hext
    have hleft : ![-2, 1] ∈ unitControllabilityRegion sys 3 := by
      rw [mem_unitControllabilityRegion_iff]
      refine ⟨fun k _ ↦ if k = 0 then -1 else 1,
        fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Fin.sum_univ_three]
      simp only [mulVec_eq_sum_smul_generator, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
        Fin.val_two, hg0, hg1, hg2]
      ext i; fin_cases i <;> simp; norm_num
    have hright : ![2, 1] ∈ unitControllabilityRegion sys 3 := by
      rw [mem_unitControllabilityRegion_iff]
      refine ⟨fun k _ ↦ if k = 2 then -1 else 1,
        fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Fin.sum_univ_three]
      simp only [mulVec_eq_sum_smul_generator, Fin.sum_univ_one, Fin.val_zero, Fin.val_one,
        Fin.val_two, hg0, hg1, hg2]
      ext i; fin_cases i <;> simp; norm_num
    have hmid : ![(0 : ℝ), 1] ∈ openSegment ℝ ![-2, 1] ![2, 1] :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num,
        by ext i; fin_cases i <;> norm_num⟩
    have h0 := congrFun (hext.2 hleft hright hmid) 0
    norm_num at h0
  exact ⟨hctrl, hdet, hd_ne, hnot_gen, htie, hvert, hnot_ext⟩

/-! ## §4.3 Property 2: Dimension, Monotonic Expansion, Disproof, and Sharp Repair -/

section Property2

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]

/-- Horizon monotonicity of $R(N)$: if $N_1 \le N_2$, then $R(N_1) \subseteq R(N_2)$. -/
theorem unitControllabilityRegion_mono (sys : LDTSystem n r) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    unitControllabilityRegion sys N₁ ⊆ unitControllabilityRegion sys N₂ := by
  rcases Nat.exists_eq_add_of_le hN with ⟨d, rfl⟩
  intro x hx
  rw [mem_unitControllabilityRegion_iff] at hx ⊢
  rcases hx with ⟨z, hz, rfl⟩
  refine ⟨Fin.addCases z 0, fun k j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simpa using hz i j
    · simp
  · rw [Fin.sum_univ_add]; simp

/-- The linear span of $R(N)$ equals `Matrix.reachableSubmoduleUpTo sys.A sys.B N`. -/
theorem span_unitControllabilityRegion (sys : LDTSystem n r) (N : ℕ) :
    Submodule.span ℝ (unitControllabilityRegion sys N) =
      Matrix.reachableSubmoduleUpTo sys.A sys.B N := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [← range_horizonControllabilityLinearMap]
    rw [unitControllabilityRegion_def, controllabilityRegion_eq_image] at hx
    rcases hx with ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  · intro x hx
    rw [← range_horizonControllabilityLinearMap] at hx
    rcases hx with ⟨z, rfl⟩
    let M : ℝ := 1 + ∑ k : Fin N, ∑ j : r, |z k j|
    have hM_pos : 0 < M := by
      have hsum : 0 ≤ ∑ k : Fin N, ∑ j : r, |z k j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hmem : M⁻¹ • horizonControllabilityLinearMap sys N z ∈
        unitControllabilityRegion sys N := by
      rw [← map_smul, unitControllabilityRegion_def, controllabilityRegion_eq_image]
      refine ⟨M⁻¹ • z, ?_, rfl⟩
      rw [mem_unitInputConstraint_iff]
      intro k j
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hM_pos]
      have hle_sum : |z k j| ≤ ∑ k' : Fin N, ∑ j' : r, |z k' j'| :=
        (Finset.single_le_sum (f := fun j' ↦ |z k j'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun k' ↦ ∑ j' : r, |z k' j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k))
      rw [inv_mul_le_iff₀ hM_pos, mul_one]; linarith
    have hspan := Submodule.smul_mem _ M (Submodule.subset_span hmem)
    rwa [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul] at hspan

/-- The direction of `affineSpan ℝ (R(N))` equals `Matrix.reachableSubmoduleUpTo sys.A sys.B N`. -/
theorem direction_affineSpan_unitControllabilityRegion_eq_upTo (sys : LDTSystem n r) (N : ℕ) :
    (affineSpan ℝ (unitControllabilityRegion sys N)).direction =
      Matrix.reachableSubmoduleUpTo sys.A sys.B N := by
  rw [direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ (zero_mem_unitControllabilityRegion sys N)]
  have hset : (fun x : n → ℝ ↦ x -ᵥ (0 : n → ℝ)) '' unitControllabilityRegion sys N =
      unitControllabilityRegion sys N := by ext x; simp
  rw [hset, span_unitControllabilityRegion]

/-- **Property 2 (affine-span identity)** (`pr:p0302`, `paper03v3.tex:324, 330`):
for $N \ge \mathrm{card}(n)$, the direction of `affineSpan ℝ (R(N))` equals
`Matrix.reachableSubmodule sys.A sys.B`. -/
theorem direction_affineSpan_unitControllabilityRegion (sys : LDTSystem n r) {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    (affineSpan ℝ (unitControllabilityRegion sys N)).direction =
      Matrix.reachableSubmodule sys.A sys.B := by
  rw [direction_affineSpan_unitControllabilityRegion_eq_upTo,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hN]

/-- **Property 2 (dimension formula)** (`pr:p0302`, `paper03v3.tex:324, 330, 334`):
for $N \ge \mathrm{card}(n)$, the affine dimension of $R(N)$ equals `sys.controllabilityIndex`. -/
theorem finrank_direction_affineSpan_unitControllabilityRegion (sys : LDTSystem n r) {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    Module.finrank ℝ (affineSpan ℝ (unitControllabilityRegion sys N)).direction =
      sys.controllabilityIndex := by
  rw [direction_affineSpan_unitControllabilityRegion sys hN, LDTSystem.controllabilityIndex_def,
    Matrix.controllabilityRank_def, Matrix.controllabilitySubspace_eq_reachableSubmodule]

/-- When $\Sigma(A, B)$ is controllable and $N \ge \mathrm{card}(n)$, the affine dimension of
$R(N)$ equals $\mathrm{card}(n)$ (`pr:p0302`, `paper03v3.tex:324`). -/
theorem finrank_direction_affineSpan_unitControllabilityRegion_of_isControllable
    (sys : LDTSystem n r) (hctrl : sys.IsControllable) {N : ℕ} (hN : Fintype.card n ≤ N) :
    Module.finrank ℝ (affineSpan ℝ (unitControllabilityRegion sys N)).direction =
      Fintype.card n := by
  rw [finrank_direction_affineSpan_unitControllabilityRegion sys hN]
  exact (sys.isControllable_iff_rank_and_posDef_gramian hN).1.mpr hctrl

/-- When $\Sigma(A, B)$ is controllable and $N \ge \mathrm{card}(n)$, the origin lies in the
topological interior of $R(N)$. -/
theorem zero_mem_interior_unitControllabilityRegion (sys : LDTSystem n r)
    (hctrl : sys.IsControllable) {N : ℕ} (hN : Fintype.card n ≤ N) :
    (0 : n → ℝ) ∈ interior (unitControllabilityRegion sys N) := by
  let f : (Fin N → r → ℝ) →L[ℝ] (n → ℝ) :=
    (horizonControllabilityLinearMap sys N).toContinuousLinearMap
  have hopen : IsOpenMap f :=
    f.isOpenMap (surjective_horizonControllabilityLinearMap_of_isControllable sys hctrl hN)
  have hball_sub : Metric.ball (0 : Fin N → r → ℝ) 1 ⊆ unitInputConstraint N := by
    intro z hz
    rw [mem_unitInputConstraint_iff]
    intro k j
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hkj : ‖z k j‖ ≤ ‖z‖ := (norm_le_pi_norm (z k) j).trans (norm_le_pi_norm z k)
    rw [Real.norm_eq_abs] at hkj
    exact hkj.trans hz.le
  refine mem_interior.mpr ⟨f '' Metric.ball (0 : Fin N → r → ℝ) 1, ?_,
    hopen _ Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one, map_zero f⟩⟩
  rw [unitControllabilityRegion_def, controllabilityRegion_eq_image]
  exact Set.image_mono hball_sub

end Property2

private lemma interior_submodule_eq_empty_of_ne_top {n : Type*}
    {S : Submodule ℝ (n → ℝ)} (hS : S ≠ ⊤) :
    interior (S : Set (n → ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  apply hS
  rw [Submodule.eq_top_iff']
  intro v
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun t : ℝ ↦ x + t • v) ⁻¹' (S : Set (n → ℝ)) ∈ nhds (0 : ℝ) := by
    have hU : (S : Set (n → ℝ)) ∈ nhds ((fun t : ℝ ↦ x + t • v) 0) := by
      simpa using mem_interior_iff_mem_nhds.mp hx
    exact hcont.continuousAt.preimage_mem_nhds hU
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  have hxv : x + (ε / 2) • v ∈ S := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
  have htv : (ε / 2) • v ∈ S := by
    simpa [add_sub_cancel_left] using S.sub_mem hxv (interior_subset hx)
  have hv := S.smul_mem ((ε / 2)⁻¹) htv
  rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at hv

/-- **Property 2 (uncontrollable case)** (`pr:p0302`, `eq:a0224`, `paper03v3.tex:330–334`):
if $\Sigma(A, B)$ is not controllable, then for all $N_1 \le N_2$, $R(N_1) \subseteq R(N_2)$ and
$\partial R(N_1) \cap \partial R(N_2)$ is nonempty (containing $0$). -/
theorem uncontrollable_monotonic_expansion {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hnot : ¬ sys.IsControllable) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    unitControllabilityRegion sys N₁ ⊆ unitControllabilityRegion sys N₂ ∧
      (frontier (unitControllabilityRegion sys N₁) ∩
        frontier (unitControllabilityRegion sys N₂)).Nonempty := by
  have hne_top : Matrix.reachableSubmodule sys.A sys.B ≠ ⊤ := by
    rwa [LDTSystem.isControllable_iff, Matrix.isControllable_iff] at hnot
  have hzero_fr : ∀ N : ℕ, (0 : n → ℝ) ∈ frontier (unitControllabilityRegion sys N) := fun N ↦ by
    have hsub : unitControllabilityRegion sys N ⊆
        (Matrix.reachableSubmodule sys.A sys.B : Set (n → ℝ)) := by
      intro x hx
      rw [unitControllabilityRegion_def, controllabilityRegion_eq_image] at hx
      rcases hx with ⟨z, -, rfl⟩
      exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule sys.A sys.B N
        ((range_horizonControllabilityLinearMap sys N) ▸ ⟨z, rfl⟩)
    have hint : interior (unitControllabilityRegion sys N) = ∅ :=
      Set.eq_empty_of_subset (interior_mono hsub) (interior_submodule_eq_empty_of_ne_top hne_top)
    exact ⟨subset_closure (zero_mem_unitControllabilityRegion sys N), by rw [hint]; exact id⟩
  exact ⟨unitControllabilityRegion_mono sys hN, ⟨0, hzero_fr N₁, hzero_fr N₂⟩⟩

/-- **Universal single-input $N \to N + 1$ obstruction**: for any single-input system in dimension
$\mathrm{card}(n) \ge 2$ and any horizon $N$, $\partial R(N) \cap \partial R(N + 1)$ is nonempty. -/
theorem singleInput_frontier_inter_succ_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (sys : LDTSystem n (Fin 1)) (N : ℕ) :
    (frontier (unitControllabilityRegion sys N) ∩
      frontier (unitControllabilityRegion sys (N + 1))).Nonempty := by
  let v : n → ℝ := sys.generator N 0
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun d ↦ dotProduct d v
      map_add' := fun d₁ d₂ ↦ add_dotProduct d₁ d₂ v
      map_smul' := fun c d ↦ by simp [smul_dotProduct] }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hle; omega
  obtain ⟨d, hdv, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let x : n → ℝ := zonotopeSignVertex sys N d
  have hxN : x ∈ unitControllabilityRegion sys N :=
    zonotopeSignVertex_mem_unitControllabilityRegion sys N d
  have hxN1 : x ∈ unitControllabilityRegion sys (N + 1) :=
    unitControllabilityRegion_mono sys (Nat.le_succ N) hxN
  have hmax : ∀ y ∈ unitControllabilityRegion sys (N + 1), dotProduct d y ≤ dotProduct d x := by
    intro y hy
    calc
      dotProduct d y ≤ dotProduct d (zonotopeSignVertex sys (N + 1) d) :=
        dotProduct_le_zonotopeSignVertex sys (N + 1) d hy
      _ = ∑ k : Fin (N + 1), ∑ j : Fin 1, |dotProduct d (sys.generator (k : ℕ) j)| :=
        dotProduct_zonotopeSignVertex sys (N + 1) d
      _ = (∑ k : Fin N, ∑ j : Fin 1, |dotProduct d (sys.generator (k : ℕ) j)|) +
            ∑ j : Fin 1, |dotProduct d (sys.generator N j)| := Fin.sum_univ_castSucc _
      _ = dotProduct d x := by
        rw [dotProduct_zonotopeSignVertex]
        have hlast : dotProduct d (sys.generator N 0) = 0 := hdv
        simp [hlast]
  have hdd_pos : 0 < dotProduct d d :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun heq ↦ hd_ne (by
      ext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_self_nonneg _).mp heq.symm i (Finset.mem_univ i)))
  have hx_not_int : x ∉ interior (unitControllabilityRegion sys (N + 1)) := by
    intro hx_int
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • d) ⁻¹' unitControllabilityRegion sys (N + 1) ∈
        nhds (0 : ℝ) := by
      have hU : unitControllabilityRegion sys (N + 1) ∈ nhds ((fun t : ℝ ↦ x + t • d) 0) := by
        simpa using mem_interior_iff_mem_nhds.mp hx_int
      exact hcont.continuousAt.preimage_mem_nhds hU
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hy_mem := hball (show (ε / 2) ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith)
    have hle := hmax _ hy_mem
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
    linarith [mul_pos (half_pos hε) hdd_pos]
  exact ⟨x,
    ⟨subset_closure hxN,
      fun h ↦ hx_not_int (interior_mono (unitControllabilityRegion_mono sys (Nat.le_succ N)) h)⟩,
    ⟨subset_closure hxN1, hx_not_int⟩⟩

private lemma swap2D_isControllable :
    (LDTSystem.mk !![(0 : ℝ), 1; 1, 0] !![(1 : ℝ); 0]).IsControllable := by
  let sys : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, 1; 1, 0], !![1; 0]⟩
  rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
    Submodule.eq_top_iff']
  intro x
  rw [← range_horizonControllabilityLinearMap]
  refine ⟨fun k _ ↦ if k = 0 then x 0 else x 1, ?_⟩
  rw [horizonControllabilityLinearMap_apply]
  change (∑ k : Fin 2, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ fun _ ↦ if k = 0 then x 0 else x 1) = x
  rw [Fin.sum_univ_two]
  ext i; fin_cases i <;> simp [sys, dotProduct]

/-- **Disproof of literal Property 2 (`eq:a0223`)** (`pr:p0302`, `paper03v3.tex:324–327`):
even for a controllable 2D system with nonsingular $A = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix}$, $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, and $N_1 = 2 < N_2 = 3$, the
boundaries $\partial R(2)$ and $\partial R(3)$ intersect. -/
theorem not_controllable_disjoint_frontier_literal :
    ¬ ∀ (sys : LDTSystem (Fin 2) (Fin 1)) (N₁ N₂ : ℕ),
      sys.IsControllable → IsUnit sys.A.det → Fintype.card (Fin 2) ≤ N₁ → N₁ < N₂ →
      frontier (unitControllabilityRegion sys N₁) ∩
        frontier (unitControllabilityRegion sys N₂) = ∅ := by
  intro hall
  let sys : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, 1; 1, 0], !![1; 0]⟩
  have hdet : IsUnit sys.A.det := by
    have h : sys.A.det = -1 := by simp [sys, Matrix.det_fin_two]
    rw [h]; exact isUnit_one.neg
  have hne := singleInput_frontier_inter_succ_nonempty (n := Fin 2) (by decide) sys 2
  rw [hall sys 2 3 swap2D_isControllable hdet (by decide) (by decide)] at hne
  exact Set.not_nonempty_empty hne

/-- Concrete 2D controllable nilpotent witness showing nonsingularity of $A$ is required even for
strict inclusion $R(N_1) \subset R(N_2)$: for $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
and $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$, the system is controllable yet $R(2) = R(3)$. -/
theorem exists_controllable_singular_eq_region :
    ∃ sys : LDTSystem (Fin 2) (Fin 1),
      sys.IsControllable ∧
      unitControllabilityRegion sys 2 = unitControllabilityRegion sys 3 := by
  let sys : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, 1; 0, 0], !![0; 1]⟩
  refine ⟨sys, ?_, ?_⟩
  · rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
      Submodule.eq_top_iff']
    intro x
    rw [← range_horizonControllabilityLinearMap]
    refine ⟨fun k _ ↦ if k = 0 then x 1 else x 0, ?_⟩
    rw [horizonControllabilityLinearMap_apply]
    change (∑ k : Fin 2, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ fun _ ↦ if k = 0 then x 1 else x 0) = x
    rw [Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [sys, dotProduct]
  · refine Set.Subset.antisymm (unitControllabilityRegion_mono sys (by decide)) ?_
    intro x hx
    rw [mem_unitControllabilityRegion_iff] at hx ⊢
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨fun k ↦ z ⟨k, lt_trans k.isLt (by decide)⟩, fun k j ↦ hz _ j, ?_⟩
    have hA2 : sys.A ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sys, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hA2, Matrix.zero_mul, Matrix.zero_mulVec,
      add_zero]
    rfl

private lemma unitControllabilityRegion_add_subset {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (sys : LDTSystem n r) (N₁ N₂ : ℕ) :
    unitControllabilityRegion sys N₁ +
        (sys.A ^ N₁).mulVec '' unitControllabilityRegion sys N₂ ⊆
      unitControllabilityRegion sys (N₁ + N₂) := by
  rintro _ ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_unitControllabilityRegion_iff] at hx hy ⊢
  rcases hx with ⟨z₁, hz₁, rfl⟩
  rcases hy with ⟨z₂, hz₂, rfl⟩
  refine ⟨Fin.addCases z₁ z₂, fun k j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simpa using hz₁ i j
    · simpa using hz₂ i j
  · rw [Fin.sum_univ_add, Matrix.mulVec_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_natAdd, Fin.addCases_right]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, pow_add]

private lemma ssubset_and_disjoint_frontier_of_subset_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {S₁ S₂ : Set E} (hpoly : Convex.IsPolytope S₂) (hne : S₂.Nonempty)
    (hint : S₂ ⊆ interior S₁) :
    S₂ ⊂ S₁ ∧ frontier S₁ ∩ frontier S₂ = ∅ := by
  have hsub : S₂ ⊆ S₁ := hint.trans interior_subset
  have hcl : IsClosed S₂ := hpoly.isCompact.isClosed
  refine ⟨⟨hsub, fun hrev ↦ ?_⟩, ?_⟩
  · have heq : S₂ = S₁ := Set.Subset.antisymm hsub hrev
    have hopen : IsOpen S₂ :=
      interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset (heq ▸ hint))
    have huniv : S₂ = Set.univ :=
      (isClopen_iff.mp ⟨hcl, hopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp hne)
    rw [huniv] at hpoly
    exact Convex.not_isPolytope_univ hpoly
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x ⟨hx1, hx2⟩
    exact hx1.2 (hint (hcl.closure_eq ▸ hx2.1))

/-- **Sharp repair of Property 2 (`eq:a0223`) — interior inclusion**:
if $\Sigma(A, B)$ is controllable, $A$ is nonsingular, and $N_1 + \mathrm{card}(n) \le N_2$,
then $R(N_1) \subseteq \mathrm{int}(R(N_2))$. -/
theorem unitControllabilityRegion_subset_interior_of_card_add_le {n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hctrl : sys.IsControllable) (hA : IsUnit sys.A.det)
    {N₁ N₂ : ℕ} (hN : N₁ + Fintype.card n ≤ N₂) :
    unitControllabilityRegion sys N₁ ⊆ interior (unitControllabilityRegion sys N₂) := by
  have hsum_sub := (unitControllabilityRegion_add_subset sys N₁ (Fintype.card n)).trans
    (unitControllabilityRegion_mono sys hN)
  have hdet_pow : IsUnit (sys.A ^ N₁).det := by rw [Matrix.det_pow]; exact hA.pow N₁
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (sys.A ^ N₁).mulVecLin.toContinuousLinearMap
  have hL_surj : Function.Surjective L := fun y ↦ ⟨(sys.A ^ N₁)⁻¹ *ᵥ y, by
    change (sys.A ^ N₁) *ᵥ ((sys.A ^ N₁)⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_pow, Matrix.one_mulVec]⟩
  let V : Set (n → ℝ) := L '' interior (unitControllabilityRegion sys (Fintype.card n))
  have hV_open : IsOpen V := (L.isOpenMap hL_surj) _ isOpen_interior
  have h0V : (0 : n → ℝ) ∈ V :=
    ⟨0, zero_mem_interior_unitControllabilityRegion sys hctrl le_rfl, map_zero L⟩
  have hV_sub : V ⊆ (sys.A ^ N₁).mulVec '' unitControllabilityRegion sys (Fintype.card n) :=
    Set.image_mono interior_subset
  intro x hx
  refine mem_interior.mpr ⟨(fun v ↦ x + v) '' V, ?_, (Homeomorph.addLeft x).isOpenMap V hV_open,
    ⟨0, h0V, add_zero x⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hsum_sub ⟨x, hx, v, hV_sub hv, rfl⟩

/-- **Sharp repair of Property 2 (`eq:a0223`)**:
if `Nonempty n`, $\Sigma(A, B)$ is controllable, $A$ is nonsingular, and
$N_1 + \mathrm{card}(n) \le N_2$, then $R(N_1) \subset R(N_2)$ strictly and
$\partial R(N_1) \cap \partial R(N_2) = \emptyset$. -/
theorem controllable_strict_expansion_of_card_add_le {n r : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype r]
    (sys : LDTSystem n r) (hctrl : sys.IsControllable) (hA : IsUnit sys.A.det)
    {N₁ N₂ : ℕ} (hN : N₁ + Fintype.card n ≤ N₂) :
    unitControllabilityRegion sys N₁ ⊂ unitControllabilityRegion sys N₂ ∧
      frontier (unitControllabilityRegion sys N₁) ∩
        frontier (unitControllabilityRegion sys N₂) = ∅ := by
  have h := ssubset_and_disjoint_frontier_of_subset_interior
    (isPolytope_unitControllabilityRegion sys N₁)
    ⟨0, zero_mem_unitControllabilityRegion sys N₁⟩
    (unitControllabilityRegion_subset_interior_of_card_add_le sys hctrl hA hN)
  exact ⟨h.1, by rw [Set.inter_comm]; exact h.2⟩

/-! ## §4.4 Definitions 1 and 2: Control Ability Comparisons -/

section ControlAbility

variable {n r₁ r₂ r₃ : Type*} [Fintype n] [DecidableEq n] [Fintype r₁] [Fintype r₂] [Fintype r₃]

/-- **Definition 1 (pointwise)** (`de:d0301`, `paper03v3.tex:369–370`):
$x_0 \in \partial R^{(1)}(N_1) \cap \partial R^{(2)}(N_2)$ for some $N_1 < N_2$. -/
def StrongerControlAbilityAt (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) (x₀ : n → ℝ) :
    Prop :=
  ∃ N₁ N₂ : ℕ, N₁ < N₂ ∧
    x₀ ∈ frontier (unitControllabilityRegion sys₁ N₁) ∩
      frontier (unitControllabilityRegion sys₂ N₂)

@[simp]
theorem strongerControlAbilityAt_iff (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂)
    (x₀ : n → ℝ) :
    StrongerControlAbilityAt sys₁ sys₂ x₀ ↔
      ∃ N₁ N₂ : ℕ, N₁ < N₂ ∧
        x₀ ∈ frontier (unitControllabilityRegion sys₁ N₁) ∩
          frontier (unitControllabilityRegion sys₂ N₂) := Iff.rfl

/-- **Definition 1 (global)** (`de:d0301`, `paper03v3.tex:370–371`):
for all $N > 0$ and $x_0 \in \partial R^{(1)}(N) \cap \partial R^{(2)}(N)$,
`StrongerControlAbilityAt sys₁ sys₂ x₀`. -/
def StrongerControlAbilityDef1 (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ x₀ ∈ frontier (unitControllabilityRegion sys₁ N) ∩
      frontier (unitControllabilityRegion sys₂ N),
      StrongerControlAbilityAt sys₁ sys₂ x₀

@[simp]
theorem strongerControlAbilityDef1_iff (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) :
    StrongerControlAbilityDef1 sys₁ sys₂ ↔
      ∀ N : ℕ, 0 < N →
        ∀ x₀ ∈ frontier (unitControllabilityRegion sys₁ N) ∩
          frontier (unitControllabilityRegion sys₂ N),
          StrongerControlAbilityAt sys₁ sys₂ x₀ := Iff.rfl

/-- **Definition 2 (stronger control ability)** (`de:d0302`, `eq:a0225`):
for all $N > 0$, $R^{(2)}(N) \subset R^{(1)}(N)$ and
$\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$. -/
def StrongerControlAbility (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) : Prop :=
  ∀ N : ℕ, 0 < N →
    unitControllabilityRegion sys₂ N ⊂ unitControllabilityRegion sys₁ N ∧
      frontier (unitControllabilityRegion sys₁ N) ∩
        frontier (unitControllabilityRegion sys₂ N) = ∅

@[simp]
theorem strongerControlAbility_iff (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) :
    StrongerControlAbility sys₁ sys₂ ↔
      ∀ N : ℕ, 0 < N →
        unitControllabilityRegion sys₂ N ⊂ unitControllabilityRegion sys₁ N ∧
          frontier (unitControllabilityRegion sys₁ N) ∩
            frontier (unitControllabilityRegion sys₂ N) = ∅ := Iff.rfl

/-- **Definition 2 (not weaker control ability)** (`de:d0302`, `eq:a0226`):
for all $N > 0$, $R^{(2)}(N) \subseteq R^{(1)}(N)$ and
$\partial R^{(1)}(N) \cap \partial R^{(2)}(N) \neq \emptyset$. -/
def NotWeakerControlAbility (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) : Prop :=
  ∀ N : ℕ, 0 < N →
    unitControllabilityRegion sys₂ N ⊆ unitControllabilityRegion sys₁ N ∧
      (frontier (unitControllabilityRegion sys₁ N) ∩
        frontier (unitControllabilityRegion sys₂ N)).Nonempty

@[simp]
theorem notWeakerControlAbility_iff (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) :
    NotWeakerControlAbility sys₁ sys₂ ↔
      ∀ N : ℕ, 0 < N →
        unitControllabilityRegion sys₂ N ⊆ unitControllabilityRegion sys₁ N ∧
          (frontier (unitControllabilityRegion sys₁ N) ∩
            frontier (unitControllabilityRegion sys₂ N)).Nonempty := Iff.rfl

/-- **Horizon-threshold stronger control ability**: $R^{(2)}(N) \subset R^{(1)}(N)$ and
$\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ for all $N \ge N_0$. -/
def StrongerControlAbilityFrom (N₀ : ℕ) (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    unitControllabilityRegion sys₂ N ⊂ unitControllabilityRegion sys₁ N ∧
      frontier (unitControllabilityRegion sys₁ N) ∩
        frontier (unitControllabilityRegion sys₂ N) = ∅

@[simp]
theorem strongerControlAbilityFrom_iff (N₀ : ℕ) (sys₁ : LDTSystem n r₁) (sys₂ : LDTSystem n r₂) :
    StrongerControlAbilityFrom N₀ sys₁ sys₂ ↔
      ∀ N : ℕ, N₀ ≤ N →
        unitControllabilityRegion sys₂ N ⊂ unitControllabilityRegion sys₁ N ∧
          frontier (unitControllabilityRegion sys₁ N) ∩
            frontier (unitControllabilityRegion sys₂ N) = ∅ := Iff.rfl

/-- Topological interior characterization: if $S_2 \subseteq S_1$ and
$\partial S_1 \cap \partial S_2 = \emptyset$, then $S_2 \subseteq \mathrm{int}(S_1)$. -/
theorem subset_interior_of_subset_and_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S₁ S₂ : Set X} (hsub : S₂ ⊆ S₁) (hdisj : frontier S₁ ∩ frontier S₂ = ∅) :
    S₂ ⊆ interior S₁ := by
  intro x hx
  by_contra hx_not_int
  exact Set.eq_empty_iff_forall_notMem.mp hdisj x
    ⟨⟨subset_closure (hsub hx), hx_not_int⟩,
      ⟨subset_closure hx, fun h ↦ hx_not_int (interior_mono hsub h)⟩⟩

/-- `StrongerControlAbility` implies `StrongerControlAbilityDef1`. -/
theorem StrongerControlAbility.to_def1 {sys₁ : LDTSystem n r₁} {sys₂ : LDTSystem n r₂}
    (h : StrongerControlAbility sys₁ sys₂) :
    StrongerControlAbilityDef1 sys₁ sys₂ := fun N hN x₀ hx₀ ↦ by
  rw [(h N hN).2] at hx₀; exact (Set.notMem_empty x₀ hx₀).elim

/-- Transitivity of `StrongerControlAbility` (`de:d0302`, `eq:a0225`). -/
theorem StrongerControlAbility.trans {sys₁ : LDTSystem n r₁} {sys₂ : LDTSystem n r₂}
    {sys₃ : LDTSystem n r₃} (h₁₂ : StrongerControlAbility sys₁ sys₂)
    (h₂₃ : StrongerControlAbility sys₂ sys₃) :
    StrongerControlAbility sys₁ sys₃ := fun N hN ↦ by
  obtain ⟨hsub12, hdisj12⟩ := h₁₂ N hN
  obtain ⟨hsub23, _⟩ := h₂₃ N hN
  have hint12 := subset_interior_of_subset_and_disjoint_frontier hsub12.1 hdisj12
  refine ⟨hsub23.trans hsub12, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx3⟩ ↦ ?_⟩
  exact hx1.2 (hint12 (hsub23.1 ((isClosed_unitControllabilityRegion sys₃ N).closure_eq ▸ hx3.1)))

/-- Transitivity of `StrongerControlAbilityFrom`. -/
theorem StrongerControlAbilityFrom.trans {N₀ : ℕ} {sys₁ : LDTSystem n r₁} {sys₂ : LDTSystem n r₂}
    {sys₃ : LDTSystem n r₃} (h₁₂ : StrongerControlAbilityFrom N₀ sys₁ sys₂)
    (h₂₃ : StrongerControlAbilityFrom N₀ sys₂ sys₃) :
    StrongerControlAbilityFrom N₀ sys₁ sys₃ := fun N hN ↦ by
  obtain ⟨hsub12, hdisj12⟩ := h₁₂ N hN
  obtain ⟨hsub23, _⟩ := h₂₃ N hN
  have hint12 := subset_interior_of_subset_and_disjoint_frontier hsub12.1 hdisj12
  refine ⟨hsub23.trans hsub12, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx3⟩ ↦ ?_⟩
  exact hx1.2 (hint12 (hsub23.1 ((isClosed_unitControllabilityRegion sys₃ N).closure_eq ▸ hx3.1)))

end ControlAbility

private lemma unitControllabilityRegion_normalizeInputModel {n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] (sys : LDTSystem n r) (c : ℝ) (N : ℕ) :
    unitControllabilityRegion (sys.normalizeInputModel c) N =
      (fun x : n → ℝ ↦ c • x) '' unitControllabilityRegion sys N := by
  ext x
  simp only [mem_unitControllabilityRegion_iff, Set.mem_image, LDTSystem.normalizeInputModel_A,
    LDTSystem.normalizeInputModel_B]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k, ⟨z, hz, rfl⟩, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mulVec]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mulVec]

/-- Scaling the input matrix of any controllable system by $c > 1$ yields strictly stronger
control ability from horizon $N_0 = \mathrm{card}(n)$ onward. -/
theorem strongerControlAbilityFrom_normalizeInputModel {n r : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype r] (sys : LDTSystem n r) (hctrl : sys.IsControllable) {c : ℝ}
    (hc : 1 < c) :
    StrongerControlAbilityFrom (Fintype.card n) (sys.normalizeInputModel c) sys := by
  intro N hN
  have hc_pos : 0 < c := by linarith
  have hsub_int : unitControllabilityRegion sys N ⊆
      interior (unitControllabilityRegion (sys.normalizeInputModel c) N) := by
    rw [unitControllabilityRegion_normalizeInputModel]
    intro x hx
    let t : ℝ := c⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hc_pos
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
    let g : (n → ℝ) ≃ₜ (n → ℝ) :=
      (Homeomorph.smulOfNeZero (1 - t) h1mt_pos.ne').trans (Homeomorph.addLeft (t • x))
    have htx_int : t • x ∈ interior (unitControllabilityRegion sys N) :=
      mem_interior.mpr ⟨g '' interior (unitControllabilityRegion sys N),
        by rintro _ ⟨u, hu, rfl⟩
           exact convex_unitControllabilityRegion sys N hx (interior_subset hu)
             ht_pos.le h1mt_pos.le (add_sub_cancel t 1),
        g.isOpenMap _ isOpen_interior,
        ⟨0, zero_mem_interior_unitControllabilityRegion sys hctrl hN, by simp [g]⟩⟩
    let s : (n → ℝ) ≃ₜ (n → ℝ) := Homeomorph.smulOfNeZero c hc_pos.ne'
    refine mem_interior.mpr ⟨s '' interior (unitControllabilityRegion sys N),
      Set.image_mono interior_subset, s.isOpenMap _ isOpen_interior,
      ⟨t • x, htx_int, ?_⟩⟩
    change c • (c⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  exact ssubset_and_disjoint_frontier_of_subset_interior
    (isPolytope_unitControllabilityRegion sys N)
    ⟨0, zero_mem_unitControllabilityRegion sys N⟩ hsub_int

/-- Non-vacuity witness for `StrongerControlAbilityFrom (Fintype.card (Fin 2))` on controllable
2D systems: $\Sigma_1 = (A, 2B)$ dominates $\Sigma_2 = (A, B)$ for all $N \ge 2$ with
$A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and
$B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$. -/
theorem exists_strongerControlAbilityFrom_fin_two :
    ∃ sys₁ sys₂ : LDTSystem (Fin 2) (Fin 1),
      sys₁.IsControllable ∧ sys₂.IsControllable ∧
      StrongerControlAbilityFrom (Fintype.card (Fin 2)) sys₁ sys₂ := by
  let sys₂ : LDTSystem (Fin 2) (Fin 1) := ⟨!![0, 1; 1, 0], !![1; 0]⟩
  exact ⟨sys₂.normalizeInputModel 2, sys₂,
    (sys₂.isControllable_normalizeInputModel (by norm_num)).mpr swap2D_isControllable,
    swap2D_isControllable,
    strongerControlAbilityFrom_normalizeInputModel sys₂ swap2D_isControllable (by norm_num)⟩

/-- **Single-input horizon-$1$ obstruction**: for any two single-input systems in dimension
$\mathrm{card}(n) \ge 2$, the origin lies in $\partial R^{(1)}(1) \cap \partial R^{(2)}(1)$;
thus full-dimensional horizons $N \ge \mathrm{card}(n)$ (`StrongerControlAbilityFrom`) form the
non-vacuous regime for single-input comparisons. -/
theorem zero_mem_frontier_inter_one_singleInput {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (sys₁ sys₂ : LDTSystem n (Fin 1)) :
    (0 : n → ℝ) ∈
      frontier (unitControllabilityRegion sys₁ 1) ∩
        frontier (unitControllabilityRegion sys₂ 1) := by
  have hzero_fr : ∀ sys : LDTSystem n (Fin 1),
      (0 : n → ℝ) ∈ frontier (unitControllabilityRegion sys 1) := fun sys ↦ by
    let S : Submodule ℝ (n → ℝ) := Matrix.reachableSubmoduleUpTo sys.A sys.B 1
    have hS_ne : S ≠ ⊤ := fun htop ↦ by
      have hsurj : Function.Surjective (horizonControllabilityLinearMap sys 1) := by
        rw [← LinearMap.range_eq_top, range_horizonControllabilityLinearMap]; exact htop
      have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one] at hle
      omega
    have hsub : unitControllabilityRegion sys 1 ⊆ (S : Set (n → ℝ)) := by
      intro x hx
      rw [unitControllabilityRegion_def, controllabilityRegion_eq_image] at hx
      rcases hx with ⟨z, -, rfl⟩
      change horizonControllabilityLinearMap sys 1 z ∈ Matrix.reachableSubmoduleUpTo sys.A sys.B 1
      rw [← range_horizonControllabilityLinearMap]
      exact ⟨z, rfl⟩
    have hint : interior (unitControllabilityRegion sys 1) = ∅ :=
      Set.eq_empty_of_subset (interior_mono hsub) (interior_submodule_eq_empty_of_ne_top hS_ne)
    exact ⟨subset_closure (zero_mem_unitControllabilityRegion sys 1), by rw [hint]; exact id⟩
  exact ⟨hzero_fr sys₁, hzero_fr sys₂⟩

/-- No two single-input systems in dimension $\ge 2$ satisfy literal `StrongerControlAbility`
(`eq:a0225` for all $N > 0$). -/
theorem not_strongerControlAbility_singleInput {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) (sys₁ sys₂ : LDTSystem n (Fin 1)) :
    ¬ StrongerControlAbility sys₁ sys₂ := fun h ↦ by
  have h0 := zero_mem_frontier_inter_one_singleInput hn sys₁ sys₂
  rw [(h 1 zero_lt_one).2] at h0
  exact Set.notMem_empty 0 h0

/-- Literal `StrongerControlAbilityDef1` (`de:d0301`) is not equivalent to `StrongerControlAbility`
(`de:d0302`, `paper03v3.tex:366`): on controllable, nonsingular 1D systems $\Sigma_1 = (1, 1)$ and
$\Sigma_2 = (1, 2)$, $\Sigma_2$ is strictly stronger than $\Sigma_1$ under Definition 2, yet
$\partial R^{(1)}(N) \cap \partial R^{(2)}(N) = \emptyset$ for all $N > 0$, so
`StrongerControlAbilityDef1 sys₁ sys₂` holds vacuously while
`¬ StrongerControlAbility sys₁ sys₂`. -/
theorem exists_def1_and_not_strongerControlAbility :
    ∃ sys₁ sys₂ : LDTSystem (Fin 1) (Fin 1),
      sys₁.IsControllable ∧ sys₂.IsControllable ∧
      IsUnit sys₁.A.det ∧ IsUnit sys₂.A.det ∧
      StrongerControlAbility sys₂ sys₁ ∧
      StrongerControlAbilityDef1 sys₁ sys₂ ∧
      ¬ StrongerControlAbility sys₁ sys₂ := by
  let sys₁ : LDTSystem (Fin 1) (Fin 1) := ⟨1, 1⟩
  let sys₂ : LDTSystem (Fin 1) (Fin 1) := sys₁.normalizeInputModel 2
  have hctrl₁ : sys₁.IsControllable := by
    rw [LDTSystem.isControllable_iff, Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
      Submodule.eq_top_iff']
    intro x
    rw [← range_horizonControllabilityLinearMap]
    refine ⟨fun _ _ ↦ x 0, ?_⟩
    rw [horizonControllabilityLinearMap_apply]
    change (∑ k : Fin 1, ((sys₁.A ^ (k : ℕ)) * sys₁.B) *ᵥ fun _ ↦ x 0) = x
    rw [Fin.sum_univ_one]
    ext i; fin_cases i; simp [sys₁]
  have hctrl₂ : sys₂.IsControllable :=
    (sys₁.isControllable_normalizeInputModel (by norm_num)).mpr hctrl₁
  have hdet₁ : IsUnit sys₁.A.det := by simp [sys₁]
  have hdet₂ : IsUnit sys₂.A.det := by simp [sys₂, sys₁]
  have h21 : StrongerControlAbility sys₂ sys₁ := fun N hN ↦
    strongerControlAbilityFrom_normalizeInputModel sys₁ hctrl₁ (by norm_num) N hN
  refine ⟨sys₁, sys₂, hctrl₁, hctrl₂, hdet₁, hdet₂, h21, fun N hN x₀ hx₀ ↦ ?_, fun h12 ↦ ?_⟩
  · have hdisj := (h21 N hN).2
    rw [Set.inter_comm] at hdisj
    rw [hdisj] at hx₀
    exact (Set.notMem_empty x₀ hx₀).elim
  · exact (h21 1 zero_lt_one).1.2 (h12 1 zero_lt_one).1.1

end Papers.arxiv_2004_05619
