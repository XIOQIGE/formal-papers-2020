module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.IntervalSubdivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Field.TransferInstance
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Fractal Real Numbers and Local Fractional Calculus

Formalization of the preliminaries on Yang's $\alpha$-type fractal real numbers
$\mathbb{R}^\alpha$ and local fractional continuity, differentiation, and integration from
Section 1 of Zaroni Robles, José E. Sanabria, and Rainier V. Sánchez C., *On a Generalization of
Strongly $\eta$-Convex Functions via Fractal Sets* (`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.FractalReal`: the $\alpha$-type fractal real numbers
  $\mathbb{R}^\alpha$, endowed with its ordered field, real-normed vector space, and order-topology
  instances induced by the canonical isomorphism `ofReal α : ℝ ≃+*o FractalReal α`.
- `Papers.arxiv_2004_06852.Zalpha`, `Papers.arxiv_2004_06852.Qalpha`,
  `Papers.arxiv_2004_06852.Jalpha`, `Papers.arxiv_2004_06852.RalphaNonneg`: the $\alpha$-type
  integer, rational, irrational, and nonnegative subsets, together with algebraic axioms (1)–(7).
- `Papers.arxiv_2004_06852.IsLocalFracContAt`,
  `Papers.arxiv_2004_06852.IsLocalFracContWithinAt`,
  `Papers.arxiv_2004_06852.IsLocalFracContOn`: local fractional continuity $C_\alpha(I)$ and
  exact equivalence with classical real continuity.
- `Papers.arxiv_2004_06852.HasLocalFracDerivWithinAt`,
  `Papers.arxiv_2004_06852.HasLocalFracDerivAt`,
  `Papers.arxiv_2004_06852.localFracDerivWithin`,
  `Papers.arxiv_2004_06852.localFracDeriv`,
  `Papers.arxiv_2004_06852.IsLocalFracDiffOn`: local fractional derivatives
  $D_{(k+1)\alpha}(I)$ and exact equivalence with classical derivatives for $\alpha > 0$.
- `Papers.arxiv_2004_06852.localFracLeftSum`,
  `Papers.arxiv_2004_06852.HasLocalFracIntegral`,
  `Papers.arxiv_2004_06852.localFracIntegral`,
  `Papers.arxiv_2004_06852.IsLocalFracIntegrable`,
  `Papers.arxiv_2004_06852.IsLocalFracIntegrableOn`: local fractional integration
  ${}_a I_b^{(\alpha)} f$ via mesh-limit left Riemann sums over `IntervalSubdivision`, together with
  linearity, monotonicity, symmetry, and agreement with `intervalIntegral` for bounded functions
  continuous on $(a, b)$.

## Source correspondence

- `main.tex` (`arXiv:2004.06852v1`), Section 1 (lines 111–160):
  - $\alpha$-type sets and arithmetic properties (1)–(7) (lines 111–137)
  - Local fractional continuity $C_\alpha(I)$ (lines 139–145)
  - Local fractional derivative $D_{(k+1)\alpha}(I)$ (lines 147–153)
  - Local fractional integral ${}_a I_b^{(\alpha)} f$ and $I_x^{(\alpha)}[a, b]$ (lines 154–160)

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`), `HermiteHadamard.lean`,
`Fejer.lean`, and `Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2004_06852

/-! ### $\alpha$-type fractal real numbers -/

/-- The $\alpha$-type fractal real numbers $\mathbb{R}^\alpha$ for exponent parameter `α : ℝ`,
consisting of formal $\alpha$-type elements `ofReal α a` ($a^\alpha$) for $a \in \mathbb{R}$,
with addition $a^\alpha + b^\alpha = (a + b)^\alpha$, multiplication $a^\alpha b^\alpha =
(ab)^\alpha$, and order $a^\alpha \le b^\alpha \iff a \le b$. -/
@[ext]
structure FractalReal (α : ℝ) : Type where
  /-- Underlying real coordinate $a$ of $a^\alpha \in \mathbb{R}^\alpha$. -/
  val : ℝ

namespace FractalReal

section BasicOps

variable (α : ℝ)

/-- Canonical embedding $a \mapsto a^\alpha$ from $\mathbb{R}$ to $\mathbb{R}^\alpha$. -/
def ofReal (a : ℝ) : FractalReal α := ⟨a⟩

/-- Equivalence `FractalReal α ≃ ℝ` extracting the underlying coordinate `val`. -/
def equivReal : FractalReal α ≃ ℝ where
  toFun := val
  invFun := ofReal α
  left_inv _ := rfl
  right_inv _ := rfl

end BasicOps

section Instances

variable {α : ℝ}

instance : Inhabited (FractalReal α) := ⟨⟨0⟩⟩

instance : NormedField (FractalReal α) :=
  fast_instance% (equivReal α).normedField

instance : LinearOrder (FractalReal α) :=
  fast_instance% LinearOrder.lift' val (equivReal α).injective

instance : IsStrictOrderedRing (FractalReal α) where
  add_le_add_left a b h c := by
    change a.val + c.val ≤ b.val + c.val
    linarith [show a.val ≤ b.val from h]
  le_of_add_le_add_left a b c h := by
    change b.val ≤ c.val
    linarith [show a.val + b.val ≤ a.val + c.val from h]
  zero_le_one := by change (0 : ℝ) ≤ 1; norm_num
  mul_lt_mul_of_pos_left a ha b c hbc := by
    change a.val * b.val < a.val * c.val
    exact mul_lt_mul_of_pos_left (show b.val < c.val from hbc) (show (0 : ℝ) < a.val from ha)
  mul_lt_mul_of_pos_right a ha b c hbc := by
    change b.val * a.val < c.val * a.val
    exact mul_lt_mul_of_pos_right (show b.val < c.val from hbc) (show (0 : ℝ) < a.val from ha)

instance : SMul ℝ (FractalReal α) := ⟨fun r x ↦ ⟨r * x.val⟩⟩

instance : NormedSpace ℝ (FractalReal α) where
  one_smul x := by ext; exact one_mul x.val
  mul_smul r s x := by ext; exact mul_assoc r s x.val
  smul_zero r := by ext; exact mul_zero r
  smul_add r x y := by ext; exact mul_add r x.val y.val
  add_smul r s x := by ext; exact add_mul r s x.val
  zero_smul x := by ext; exact zero_mul x.val
  norm_smul_le r x := by
    change ‖r * x.val‖ ≤ ‖r‖ * ‖x.val‖
    rw [norm_mul]

end Instances

section BridgeAPI

variable {α : ℝ}

@[simp, grind =] theorem val_ofReal (α a : ℝ) : (ofReal α a).val = a := rfl
@[simp, grind =] theorem ofReal_val (x : FractalReal α) : ofReal α x.val = x := rfl
@[simp, grind =] theorem val_zero : (0 : FractalReal α).val = 0 := rfl
@[simp, grind =] theorem val_one : (1 : FractalReal α).val = 1 := rfl
@[simp, grind =] theorem val_add (x y : FractalReal α) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : FractalReal α) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : FractalReal α) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_mul (x y : FractalReal α) : (x * y).val = x.val * y.val := rfl
@[simp, grind =] theorem val_inv (x : FractalReal α) : x⁻¹.val = x.val⁻¹ := rfl
@[simp, grind =] theorem val_div (x y : FractalReal α) : (x / y).val = x.val / y.val := rfl
@[simp, grind =] theorem val_smul (r : ℝ) (x : FractalReal α) : (r • x).val = r * x.val := rfl
@[simp, grind =] theorem val_pow (x : FractalReal α) (n : ℕ) : (x ^ n).val = x.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp, grind =] theorem val_natCast (n : ℕ) : (n : FractalReal α).val = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp, grind =] theorem val_intCast (n : ℤ) : (n : FractalReal α).val = n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.cast_negSucc]

@[simp, grind =] theorem val_ratCast (q : ℚ) : (q : FractalReal α).val = q := by
  rw [Rat.cast_def, val_div, val_intCast, val_natCast, Rat.cast_def]

@[simp, grind =] theorem val_abs (x : FractalReal α) : |x|.val = |x.val| := by
  rcases le_total 0 x.val with hx | hx
  · have hx' : (0 : FractalReal α) ≤ x := hx
    simp [abs_of_nonneg hx', abs_of_nonneg hx]
  · have hx' : x ≤ (0 : FractalReal α) := hx
    simp [abs_of_nonpos hx', abs_of_nonpos hx]

@[simp, grind =] theorem norm_eq_abs_val (x : FractalReal α) : ‖x‖ = |x.val| := by
  change ‖x.val‖ = |x.val|
  exact Real.norm_eq_abs x.val

@[simp, grind =] theorem dist_eq_abs_val (x y : FractalReal α) : dist x y = |x.val - y.val| := by
  change dist x.val y.val = |x.val - y.val|
  exact Real.dist_eq x.val y.val

@[simp, grind =] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → FractalReal α) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

@[simp, grind =] theorem ofReal_zero (α : ℝ) : ofReal α 0 = 0 := rfl
@[simp, grind =] theorem ofReal_one (α : ℝ) : ofReal α 1 = 1 := rfl
@[simp, grind =] theorem ofReal_add (α a b : ℝ) :
    ofReal α (a + b) = ofReal α a + ofReal α b := rfl
@[simp, grind =] theorem ofReal_neg (α a : ℝ) : ofReal α (-a) = -ofReal α a := rfl
@[simp, grind =] theorem ofReal_sub (α a b : ℝ) :
    ofReal α (a - b) = ofReal α a - ofReal α b := rfl
@[simp, grind =] theorem ofReal_mul (α a b : ℝ) :
    ofReal α (a * b) = ofReal α a * ofReal α b := rfl
@[simp, grind =] theorem ofReal_inv (α a : ℝ) : ofReal α a⁻¹ = (ofReal α a)⁻¹ := rfl
@[simp, grind =] theorem ofReal_div (α a b : ℝ) :
    ofReal α (a / b) = ofReal α a / ofReal α b := rfl
@[simp, grind =] theorem ofReal_pow (α a : ℝ) (n : ℕ) :
    ofReal α (a ^ n) = (ofReal α a) ^ n := by ext; simp
@[simp, grind =] theorem ofReal_abs (α a : ℝ) : ofReal α |a| = |ofReal α a| := by ext; simp
@[grind =] theorem ofReal_le_ofReal {α a b : ℝ} :
    ofReal α a ≤ ofReal α b ↔ a ≤ b := Iff.rfl
@[grind =] theorem ofReal_lt_ofReal {α a b : ℝ} :
    ofReal α a < ofReal α b ↔ a < b := Iff.rfl
@[simp, grind =] theorem ofReal_inj {α a b : ℝ} : ofReal α a = ofReal α b ↔ a = b := by
  constructor
  · intro h; exact congrArg val h
  · intro h; exact congrArg (ofReal α) h
@[simp, grind =] theorem le_iff_val_le {x y : FractalReal α} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem lt_iff_val_lt {x y : FractalReal α} : x < y ↔ x.val < y.val := Iff.rfl

/-- Real scalar multiplication `r • x` equals `ofReal α r * x`. -/
theorem smul_eq_ofReal_mul (r : ℝ) (x : FractalReal α) : r • x = ofReal α r * x := by
  ext; simp

/-- `r • ofReal α a` equals `ofReal α (r * a)`. -/
theorem smul_ofReal (α r a : ℝ) : r • ofReal α a = ofReal α (r * a) := rfl

/-- Canonical ordered ring isomorphism `ℝ ≃+*o FractalReal α` sending `a ↦ a^α`. -/
def orderRingIso (α : ℝ) : ℝ ≃+*o FractalReal α where
  toFun := ofReal α
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_le_map_iff' := Iff.rfl

@[simp] theorem orderRingIso_apply (α a : ℝ) : orderRingIso α a = ofReal α a := rfl
@[simp] theorem orderRingIso_symm_apply (α : ℝ) (x : FractalReal α) :
    (orderRingIso α).symm x = x.val := rfl

/-- `val : FractalReal α → ℝ` is an isometric linear equivalence over `ℝ`. -/
def toRealLinearIsometry (α : ℝ) : FractalReal α ≃ₗᵢ[ℝ] ℝ where
  toFun := val
  invFun := ofReal α
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by change ‖x.val‖ = ‖x‖; rfl

@[simp] theorem toRealLinearIsometry_apply (α : ℝ) (x : FractalReal α) :
    toRealLinearIsometry α x = x.val := rfl
@[simp] theorem toRealLinearIsometry_symm_apply (α a : ℝ) :
    (toRealLinearIsometry α).symm a = ofReal α a := rfl

/-- `FractalReal α` carries the order topology. -/
instance instOrderTopology : OrderTopology (FractalReal α) :=
  orderTopology_of_nhds_abs fun x ↦ by
    rw [Metric.nhds_basis_ball.eq_biInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun (r : FractalReal α) (hr : 0 < r) ↦ ?_
      refine iInf₂_le_of_le r.val hr ?_
      simp only [Metric.ball, dist_eq_abs_val, abs_sub_comm, lt_iff_val_lt, val_abs, val_sub]
      rfl
    · refine le_iInf₂ fun (r : ℝ) (hr : 0 < r) ↦ ?_
      refine iInf₂_le_of_le (ofReal α r) hr ?_
      simp only [Metric.ball, dist_eq_abs_val, abs_sub_comm, lt_iff_val_lt, val_abs, val_sub,
        val_ofReal, le_rfl]

/-- `ofReal α` is continuous as a map `ℝ → FractalReal α`. -/
theorem continuous_ofReal (α : ℝ) : Continuous (ofReal α) :=
  (toRealLinearIsometry α).symm.continuous

/-- `val` is continuous as a map `FractalReal α → ℝ`. -/
theorem continuous_val (α : ℝ) : Continuous (val (α := α)) :=
  (toRealLinearIsometry α).continuous

end BridgeAPI

end FractalReal

/-! ### $\alpha$-type sets and axioms (1)–(7) -/

section AlphaSetsAndAxioms

/-- $\alpha$-type integers $\mathbb{Z}^\alpha = \{n^\alpha : n \in \mathbb{Z}\}$. -/
def Zalpha (α : ℝ) : Set (FractalReal α) := { x | ∃ n : ℤ, x = FractalReal.ofReal α n }

/-- $\alpha$-type rationals
$\mathbb{Q}^\alpha = \{(p/q)^\alpha : p, q \in \mathbb{Z}, q \ne 0\}$. -/
def Qalpha (α : ℝ) : Set (FractalReal α) :=
  { x | ∃ p q : ℤ, q ≠ 0 ∧ x = FractalReal.ofReal α ((p : ℝ) / (q : ℝ)) }

/-- $\alpha$-type irrationals
$\mathbb{J}^\alpha = \mathbb{R}^\alpha \setminus \mathbb{Q}^\alpha$. -/
def Jalpha (α : ℝ) : Set (FractalReal α) := (Qalpha α)ᶜ

/-- Nonnegative $\alpha$-type fractal real numbers $\mathbb{R}_+^\alpha = [0^\alpha, \infty)$. -/
def RalphaNonneg (α : ℝ) : Set (FractalReal α) := Ici (0 : FractalReal α)

theorem Zalpha_def (α : ℝ) :
    Zalpha α = { x | ∃ n : ℤ, x = FractalReal.ofReal α n } := rfl

theorem Qalpha_def (α : ℝ) :
    Qalpha α = { x | ∃ p q : ℤ, q ≠ 0 ∧ x = FractalReal.ofReal α ((p : ℝ) / (q : ℝ)) } := rfl

theorem Jalpha_def (α : ℝ) : Jalpha α = (Qalpha α)ᶜ := rfl

theorem RalphaNonneg_def (α : ℝ) : RalphaNonneg α = Ici (0 : FractalReal α) := rfl

@[simp, grind =] theorem mem_Zalpha_iff {α : ℝ} {x : FractalReal α} :
    x ∈ Zalpha α ↔ ∃ n : ℤ, x = FractalReal.ofReal α n := Iff.rfl

@[simp, grind =] theorem mem_Qalpha_iff {α : ℝ} {x : FractalReal α} :
    x ∈ Qalpha α ↔ ∃ p q : ℤ, q ≠ 0 ∧ x = FractalReal.ofReal α ((p : ℝ) / (q : ℝ)) := Iff.rfl

@[simp, grind =] theorem mem_Jalpha_iff {α : ℝ} {x : FractalReal α} :
    x ∈ Jalpha α ↔ x ∉ Qalpha α := Iff.rfl

@[simp, grind =] theorem mem_RalphaNonneg_iff {α : ℝ} {x : FractalReal α} :
    x ∈ RalphaNonneg α ↔ 0 ≤ x := Iff.rfl

/-- Every $\alpha$-type integer belongs to $\mathbb{Q}^\alpha$. -/
theorem Zalpha_subset_Qalpha (α : ℝ) : Zalpha α ⊆ Qalpha α := by
  rintro x ⟨n, rfl⟩
  exact ⟨n, 1, one_ne_zero, by simp⟩

/-- Characterization of $\mathbb{Q}^\alpha$ via `ℚ`. -/
theorem mem_Qalpha_iff_rat {α : ℝ} {x : FractalReal α} :
    x ∈ Qalpha α ↔ ∃ q : ℚ, x = FractalReal.ofReal α q := by
  constructor
  · rintro ⟨p, q, hq, rfl⟩
    exact ⟨(p : ℚ) / (q : ℚ), by simp⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.num, q.den, Int.ofNat_ne_zero.mpr q.den_nz, by
      congr 1; exact_mod_cast (Rat.num_div_den q).symm⟩

/-- $\mathbb{R}^\alpha = \mathbb{Q}^\alpha \cup \mathbb{J}^\alpha$. -/
theorem Qalpha_union_Jalpha (α : ℝ) : Qalpha α ∪ Jalpha α = univ :=
  union_compl_self (Qalpha α)

/-- $\mathbb{Q}^\alpha$ and $\mathbb{J}^\alpha$ are disjoint. -/
theorem Qalpha_disjoint_Jalpha (α : ℝ) : Disjoint (Qalpha α) (Jalpha α) :=
  disjoint_compl_right

/-- $\alpha$-type arithmetic axioms (1)–(7) on $\mathbb{R}^\alpha$. -/
theorem fractalReal_axioms (α a b c : ℝ) :
    (FractalReal.ofReal α a + FractalReal.ofReal α b =
        FractalReal.ofReal α b + FractalReal.ofReal α a ∧
      FractalReal.ofReal α a + FractalReal.ofReal α b = FractalReal.ofReal α (a + b)) ∧
    (FractalReal.ofReal α a + (FractalReal.ofReal α b + FractalReal.ofReal α c) =
      (FractalReal.ofReal α a + FractalReal.ofReal α b) + FractalReal.ofReal α c) ∧
    (FractalReal.ofReal α a * FractalReal.ofReal α b =
        FractalReal.ofReal α b * FractalReal.ofReal α a ∧
      FractalReal.ofReal α a * FractalReal.ofReal α b = FractalReal.ofReal α (a * b)) ∧
    (FractalReal.ofReal α a * (FractalReal.ofReal α b * FractalReal.ofReal α c) =
      (FractalReal.ofReal α a * FractalReal.ofReal α b) * FractalReal.ofReal α c) ∧
    (FractalReal.ofReal α a * (FractalReal.ofReal α b + FractalReal.ofReal α c) =
      FractalReal.ofReal α a * FractalReal.ofReal α b +
        FractalReal.ofReal α a * FractalReal.ofReal α c) ∧
    (FractalReal.ofReal α a + FractalReal.ofReal α 0 = FractalReal.ofReal α a ∧
      FractalReal.ofReal α a * FractalReal.ofReal α 1 = FractalReal.ofReal α a) ∧
    (FractalReal.ofReal α (a ^ 2) = (FractalReal.ofReal α a) ^ 2) := by
  refine ⟨⟨?_, rfl⟩, ?_, ⟨?_, rfl⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> ext <;> simp <;> ring

end AlphaSetsAndAxioms

/-! ### Local fractional continuity $C_\alpha(I)$ -/

section LocalFracContinuity

/-- Local fractional continuity of $f : \mathbb{R} \to \mathbb{R}^\alpha$ at $x_0$:
for every $\varepsilon > 0$ ($\varepsilon \in \mathbb{R}$) there exists $\delta > 0$ such that
$|f(x) - f(x_0)| < \varepsilon^\alpha$ whenever $|x - x_0| < \delta$. -/
def IsLocalFracContAt (α : ℝ) (f : ℝ → FractalReal α) (x₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, |x - x₀| < δ → |f x - f x₀| < FractalReal.ofReal α ε

/-- Local fractional continuity of $f : \mathbb{R} \to \mathbb{R}^\alpha$ at $x_0$ within $I$. -/
def IsLocalFracContWithinAt (α : ℝ) (f : ℝ → FractalReal α) (I : Set ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ I, |x - x₀| < δ → |f x - f x₀| < FractalReal.ofReal α ε

/-- Local fractional continuity $f \in C_\alpha(I)$ on a subset $I \subseteq \mathbb{R}$. -/
def IsLocalFracContOn (α : ℝ) (f : ℝ → FractalReal α) (I : Set ℝ) : Prop :=
  ∀ x₀ ∈ I, IsLocalFracContWithinAt α f I x₀

theorem isLocalFracContAt_def (α : ℝ) (f : ℝ → FractalReal α) (x₀ : ℝ) :
    IsLocalFracContAt α f x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, |x - x₀| < δ → |f x - f x₀| < FractalReal.ofReal α ε := Iff.rfl

theorem isLocalFracContWithinAt_def (α : ℝ) (f : ℝ → FractalReal α) (I : Set ℝ) (x₀ : ℝ) :
    IsLocalFracContWithinAt α f I x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ I, |x - x₀| < δ → |f x - f x₀| < FractalReal.ofReal α ε := Iff.rfl

theorem isLocalFracContOn_def (α : ℝ) (f : ℝ → FractalReal α) (I : Set ℝ) :
    IsLocalFracContOn α f I ↔ ∀ x₀ ∈ I, IsLocalFracContWithinAt α f I x₀ := Iff.rfl

/-- Local fractional continuity at $x_0$ is equivalent to `ContinuousAt`. -/
@[simp, grind =]
theorem isLocalFracContAt_iff_continuousAt {α : ℝ} {f : ℝ → FractalReal α} {x₀ : ℝ} :
    IsLocalFracContAt α f x₀ ↔ ContinuousAt f x₀ := by
  rw [Metric.continuousAt_iff, isLocalFracContAt_def]
  simp only [Real.dist_eq, FractalReal.dist_eq_abs_val, FractalReal.lt_iff_val_lt,
    FractalReal.val_abs, FractalReal.val_sub, FractalReal.val_ofReal]

/-- Local fractional continuity at $x_0$ within $I$ is equivalent to `ContinuousWithinAt`. -/
@[simp, grind =]
theorem isLocalFracContWithinAt_iff_continuousWithinAt {α : ℝ} {f : ℝ → FractalReal α}
    {I : Set ℝ} {x₀ : ℝ} :
    IsLocalFracContWithinAt α f I x₀ ↔ ContinuousWithinAt f I x₀ := by
  rw [Metric.continuousWithinAt_iff, isLocalFracContWithinAt_def]
  simp only [Real.dist_eq, FractalReal.dist_eq_abs_val, FractalReal.lt_iff_val_lt,
    FractalReal.val_abs, FractalReal.val_sub, FractalReal.val_ofReal]

/-- $f \in C_\alpha(I)$ is equivalent to `ContinuousOn f I`. -/
@[simp, grind =]
theorem isLocalFracContOn_iff_continuousOn {α : ℝ} {f : ℝ → FractalReal α} {I : Set ℝ} :
    IsLocalFracContOn α f I ↔ ContinuousOn f I := by
  simp only [IsLocalFracContOn, isLocalFracContWithinAt_iff_continuousWithinAt, ContinuousOn]

end LocalFracContinuity

/-! ### Local fractional derivative $D_{(k+1)\alpha}(I)$ -/

section LocalFracDerivative

/-- Local fractional difference quotient
$\frac{\Gamma(1 + \alpha)(f(x) - f(x_0))}{(x - x_0)^\alpha}$ for order $\alpha$. -/
def localFracSlope (α : ℝ) (f : ℝ → FractalReal α) (x₀ x : ℝ) : FractalReal α :=
  (Real.Gamma (1 + α) • (f x - f x₀)) / FractalReal.ofReal α (x - x₀)

theorem localFracSlope_def (α : ℝ) (f : ℝ → FractalReal α) (x₀ x : ℝ) :
    localFracSlope α f x₀ x =
      (Real.Gamma (1 + α) • (f x - f x₀)) / FractalReal.ofReal α (x - x₀) := rfl

/-- `f` has local fractional derivative `f'` of order `α` at `x₀` within `I`. -/
def HasLocalFracDerivWithinAt (α : ℝ) (f : ℝ → FractalReal α) (f' : FractalReal α)
    (I : Set ℝ) (x₀ : ℝ) : Prop :=
  Tendsto (localFracSlope α f x₀) (𝓝[I \ {x₀}] x₀) (𝓝 f')

/-- `f` has local fractional derivative `f'` of order `α` at `x₀`. -/
def HasLocalFracDerivAt (α : ℝ) (f : ℝ → FractalReal α) (f' : FractalReal α) (x₀ : ℝ) : Prop :=
  Tendsto (localFracSlope α f x₀) (𝓝[≠] x₀) (𝓝 f')

/-- Value of the local fractional derivative of `f` of order `α` at `x₀` within `I`
(totalized to `0` if none exists). -/
def localFracDerivWithin (α : ℝ) (f : ℝ → FractalReal α) (I : Set ℝ) (x₀ : ℝ) :
    FractalReal α :=
  @dite _ (∃ L, HasLocalFracDerivWithinAt α f L I x₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Value of the local fractional derivative of `f` of order `α` at `x₀`
(totalized to `0` if none exists). -/
def localFracDeriv (α : ℝ) (f : ℝ → FractalReal α) (x₀ : ℝ) : FractalReal α :=
  @dite _ (∃ L, HasLocalFracDerivAt α f L x₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- $f \in D_{(k+1)\alpha}(I)$: iterated local fractional differentiability of order $(k+1)\alpha$
on $I$ (with $k = 0$ corresponding to $D_\alpha(I)$). -/
def IsLocalFracDiffOn (α : ℝ) : ℕ → (ℝ → FractalReal α) → Set ℝ → Prop
  | 0, f, I => ∀ x ∈ I, ∃ L, HasLocalFracDerivWithinAt α f L I x
  | k + 1, f, I =>
      (∀ x ∈ I, ∃ L, HasLocalFracDerivWithinAt α f L I x) ∧
        IsLocalFracDiffOn α k (localFracDerivWithin α f I) I

theorem hasLocalFracDerivWithinAt_def (α : ℝ) (f : ℝ → FractalReal α) (f' : FractalReal α)
    (I : Set ℝ) (x₀ : ℝ) :
    HasLocalFracDerivWithinAt α f f' I x₀ ↔
      Tendsto (localFracSlope α f x₀) (𝓝[I \ {x₀}] x₀) (𝓝 f') := Iff.rfl

theorem hasLocalFracDerivAt_def (α : ℝ) (f : ℝ → FractalReal α) (f' : FractalReal α) (x₀ : ℝ) :
    HasLocalFracDerivAt α f f' x₀ ↔
      Tendsto (localFracSlope α f x₀) (𝓝[≠] x₀) (𝓝 f') := Iff.rfl

private lemma localFracSlope_eq_smul_slope (α : ℝ) (f : ℝ → FractalReal α) (x₀ : ℝ) :
    localFracSlope α f x₀ = fun x ↦ Real.Gamma (1 + α) • slope f x₀ x := by
  funext x
  ext
  simp [localFracSlope_def, slope_def_module, div_eq_inv_mul]
  ring

/-- For `α > 0`, `HasLocalFracDerivWithinAt` is equivalent to `HasDerivWithinAt` scaled by
`Γ(1 + α)⁻¹`. -/
theorem hasLocalFracDerivWithinAt_iff_hasDerivWithinAt {α : ℝ} (hα : 0 < α)
    {f : ℝ → FractalReal α} {f' : FractalReal α} {I : Set ℝ} {x₀ : ℝ} :
    HasLocalFracDerivWithinAt α f f' I x₀ ↔
      HasDerivWithinAt f ((Real.Gamma (1 + α))⁻¹ • f') I x₀ := by
  have hΓ : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hasLocalFracDerivWithinAt_def, localFracSlope_eq_smul_slope,
    hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro h
    have h1 := (continuous_const_smul (Real.Gamma (1 + α))⁻¹).continuousAt.tendsto.comp h
    refine h1.congr fun x ↦ ?_
    dsimp
    exact inv_smul_smul₀ hΓ (slope f x₀ x)
  · intro h
    have h1 := (continuous_const_smul (Real.Gamma (1 + α))).continuousAt.tendsto.comp h
    rw [smul_inv_smul₀ hΓ] at h1
    exact h1

/-- For `α > 0`, `HasLocalFracDerivAt` is equivalent to `HasDerivAt` scaled by `Γ(1 + α)⁻¹`. -/
theorem hasLocalFracDerivAt_iff_hasDerivAt {α : ℝ} (hα : 0 < α) {f : ℝ → FractalReal α}
    {f' : FractalReal α} {x₀ : ℝ} :
    HasLocalFracDerivAt α f f' x₀ ↔ HasDerivAt f ((Real.Gamma (1 + α))⁻¹ • f') x₀ := by
  have hΓ : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hasLocalFracDerivAt_def, localFracSlope_eq_smul_slope, hasDerivAt_iff_tendsto_slope]
  constructor
  · intro h
    have h1 := (continuous_const_smul (Real.Gamma (1 + α))⁻¹).continuousAt.tendsto.comp h
    refine h1.congr fun x ↦ ?_
    dsimp
    exact inv_smul_smul₀ hΓ (slope f x₀ x)
  · intro h
    have h1 := (continuous_const_smul (Real.Gamma (1 + α))).continuousAt.tendsto.comp h
    rw [smul_inv_smul₀ hΓ] at h1
    exact h1

/-- Local fractional differentiability within `I` implies local fractional continuity within `I`
for `α > 0`. -/
theorem HasLocalFracDerivWithinAt.isLocalFracContWithinAt {α : ℝ} (hα : 0 < α)
    {f : ℝ → FractalReal α} {f' : FractalReal α} {I : Set ℝ} {x₀ : ℝ}
    (h : HasLocalFracDerivWithinAt α f f' I x₀) :
    IsLocalFracContWithinAt α f I x₀ :=
  isLocalFracContWithinAt_iff_continuousWithinAt.mpr
    ((hasLocalFracDerivWithinAt_iff_hasDerivWithinAt hα).mp h).continuousWithinAt

/-- Uniqueness of `HasLocalFracDerivWithinAt` when `𝓝[I \ {x₀}] x₀` is nontrivial. -/
theorem HasLocalFracDerivWithinAt.unique {α : ℝ} {f : ℝ → FractalReal α} {f₁' f₂' : FractalReal α}
    {I : Set ℝ} {x₀ : ℝ} (hne : NeBot (𝓝[I \ {x₀}] x₀))
    (h₁ : HasLocalFracDerivWithinAt α f f₁' I x₀)
    (h₂ : HasLocalFracDerivWithinAt α f f₂' I x₀) : f₁' = f₂' :=
  tendsto_nhds_unique' hne h₁ h₂

/-- Uniqueness of `HasLocalFracDerivAt`. -/
theorem HasLocalFracDerivAt.unique {α : ℝ} {f : ℝ → FractalReal α} {f₁' f₂' : FractalReal α}
    {x₀ : ℝ} (h₁ : HasLocalFracDerivAt α f f₁' x₀) (h₂ : HasLocalFracDerivAt α f f₂' x₀) :
    f₁' = f₂' :=
  tendsto_nhds_unique h₁ h₂

/-- `localFracDerivWithin` recovers any `HasLocalFracDerivWithinAt` value when `𝓝[I \ {x₀}] x₀`
is nontrivial. -/
theorem HasLocalFracDerivWithinAt.localFracDerivWithin {α : ℝ} {f : ℝ → FractalReal α}
    {f' : FractalReal α} {I : Set ℝ} {x₀ : ℝ} (hne : NeBot (𝓝[I \ {x₀}] x₀))
    (h : HasLocalFracDerivWithinAt α f f' I x₀) :
    localFracDerivWithin α f I x₀ = f' := by
  have hex : ∃ L, HasLocalFracDerivWithinAt α f L I x₀ := ⟨f', h⟩
  simp only [Papers.arxiv_2004_06852.localFracDerivWithin, hex, ↓reduceDIte]
  exact hex.choose_spec.unique hne h

/-- `localFracDeriv` recovers any `HasLocalFracDerivAt` value. -/
theorem HasLocalFracDerivAt.localFracDeriv {α : ℝ} {f : ℝ → FractalReal α} {f' : FractalReal α}
    {x₀ : ℝ} (h : HasLocalFracDerivAt α f f' x₀) :
    localFracDeriv α f x₀ = f' := by
  have hex : ∃ L, HasLocalFracDerivAt α f L x₀ := ⟨f', h⟩
  simp only [Papers.arxiv_2004_06852.localFracDeriv, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

/-- Base case $k = 0$ of `IsLocalFracDiffOn` ($f \in D_\alpha(I)$). -/
@[simp, grind =]
theorem isLocalFracDiffOn_zero_iff {α : ℝ} {f : ℝ → FractalReal α} {I : Set ℝ} :
    IsLocalFracDiffOn α 0 f I ↔ ∀ x ∈ I, ∃ L, HasLocalFracDerivWithinAt α f L I x :=
  Iff.rfl

end LocalFracDerivative

/-! ### Local fractional integral ${}_a I_b^{(\alpha)} f$ -/

section LocalFracIntegral

/-- Left-endpoint local fractional Riemann sum
$\frac{1}{\Gamma(1 + \alpha)} \sum_{j=0}^{N-1} f(t_j)(\Delta t_j)^\alpha$ over a finite
subdivision `P : IntervalSubdivision a b`. -/
def localFracLeftSum (α : ℝ) (f : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) : FractalReal α :=
  (Real.Gamma (1 + α))⁻¹ •
    ∑ i : Fin P.n, f (P.pts i.castSucc) * FractalReal.ofReal α (P.pts i.succ - P.pts i.castSucc)

theorem localFracLeftSum_def (α : ℝ) (f : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    localFracLeftSum α f P =
      (Real.Gamma (1 + α))⁻¹ •
        ∑ i : Fin P.n,
          f (P.pts i.castSucc) * FractalReal.ofReal α (P.pts i.succ - P.pts i.castSucc) := rfl

/-- `f : ℝ → FractalReal α` has local fractional integral `L` from `a` to `b` of order `α`:
when `a ≤ b`, `localFracLeftSum α f P → L` as `P.mesh → 0`; when `b < a`,
`localFracLeftSum α f P → -L` on `[b, a]` as `P.mesh → 0`. -/
def HasLocalFracIntegral (α : ℝ) (f : ℝ → FractalReal α) (L : FractalReal α) (a b : ℝ) : Prop :=
  if a ≤ b then
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P : IntervalSubdivision a b, P.mesh < δ → ‖localFracLeftSum α f P - L‖ < ε
  else
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P : IntervalSubdivision b a, P.mesh < δ → ‖localFracLeftSum α f P - (-L)‖ < ε

/-- Local fractional integrability of `f` on `[a, b]` (`∃ L, HasLocalFracIntegral α f L a b`). -/
def IsLocalFracIntegrable (α : ℝ) (f : ℝ → FractalReal α) (a b : ℝ) : Prop :=
  ∃ L, HasLocalFracIntegral α f L a b

/-- Local fractional integrability $f \in I_x^{(\alpha)}[a, b]$: ${}_a I_x^{(\alpha)} f$ exists for
every $x \in [a, b]$. -/
def IsLocalFracIntegrableOn (α : ℝ) (f : ℝ → FractalReal α) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, IsLocalFracIntegrable α f a x

/-- The local fractional integral ${}_a I_b^{(\alpha)} f$ (totalized to `0` when `f` is not
locally fractionally integrable from `a` to `b`). -/
def localFracIntegral (α : ℝ) (f : ℝ → FractalReal α) (a b : ℝ) : FractalReal α :=
  @dite _ (∃ L, HasLocalFracIntegral α f L a b) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

theorem localFracIntegral_def (α : ℝ) (f : ℝ → FractalReal α) (a b : ℝ) :
    localFracIntegral α f a b =
      @dite _ (∃ L, HasLocalFracIntegral α f L a b) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

theorem localFracIntegral_of_not_integrable {α : ℝ} {f : ℝ → FractalReal α} {a b : ℝ}
    (h : ¬ IsLocalFracIntegrable α f a b) : localFracIntegral α f a b = 0 := by
  have h' : ¬ ∃ L, HasLocalFracIntegral α f L a b := h
  simp only [localFracIntegral_def, h', ↓reduceDIte]

theorem hasLocalFracIntegral_of_le {α : ℝ} {f : ℝ → FractalReal α} {L : FractalReal α}
    {a b : ℝ} (hab : a ≤ b) :
    HasLocalFracIntegral α f L a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalSubdivision a b, P.mesh < δ → ‖localFracLeftSum α f P - L‖ < ε := by
  simp [HasLocalFracIntegral, hab]

theorem hasLocalFracIntegral_of_lt {α : ℝ} {f : ℝ → FractalReal α} {L : FractalReal α}
    {a b : ℝ} (hba : b < a) :
    HasLocalFracIntegral α f L a b ↔ HasLocalFracIntegral α f (-L) b a := by
  have h1 : ¬ a ≤ b := not_le.mpr hba
  simp [HasLocalFracIntegral, h1, hba.le]

/-- Every `P : IntervalSubdivision a a` has `localFracLeftSum α f P = 0`. -/
private lemma localFracLeftSum_self (α : ℝ) (f : ℝ → FractalReal α) {a : ℝ}
    (P : IntervalSubdivision a a) : localFracLeftSum α f P = 0 := by
  have hpts : ∀ i : Fin (P.n + 1), P.pts i = a := fun i ↦ by
    have hm := P.pts_mem_Icc i
    exact le_antisymm hm.2 hm.1
  simp [localFracLeftSum, hpts]

/-- ${}_a I_a^{(\alpha)} f = 0$ for all `α`, `f`, `a`. -/
theorem hasLocalFracIntegral_self (α : ℝ) (f : ℝ → FractalReal α) (a : ℝ) :
    HasLocalFracIntegral α f 0 a a := by
  rw [hasLocalFracIntegral_of_le le_rfl]
  intro ε hε
  refine ⟨1, one_pos, fun P _ ↦ ?_⟩
  simpa [localFracLeftSum_self] using hε

/-- Uniqueness of the local fractional integral `HasLocalFracIntegral`. -/
theorem HasLocalFracIntegral.unique {α : ℝ} {f : ℝ → FractalReal α} {L₁ L₂ : FractalReal α}
    {a b : ℝ} (h₁ : HasLocalFracIntegral α f L₁ a b)
    (h₂ : HasLocalFracIntegral α f L₂ a b) : L₁ = L₂ := by
  suffices H : ∀ {x y : ℝ} {u v : FractalReal α}, x ≤ y →
      HasLocalFracIntegral α f u x y → HasLocalFracIntegral α f v x y → u = v by
    rcases le_total a b with hab | hba
    · exact H hab h₁ h₂
    · rcases eq_or_lt_of_le hba with rfl | hlt
      · exact H le_rfl h₁ h₂
      · rw [hasLocalFracIntegral_of_lt hlt] at h₁ h₂
        exact neg_inj.mp (H hlt.le h₁ h₂)
  intro x y u v hxy hu hv
  rw [hasLocalFracIntegral_of_le hxy] at hu hv
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := hv (ε / 2) (half_pos hε)
  have htend := IntervalSubdivision.tendsto_mesh_uniform hxy
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  let P := IntervalSubdivision.uniform hxy (K + 1) (Nat.succ_pos K)
  have hmesh : P.mesh < min δ₁ δ₂ := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg P.mesh_nonneg] at this
  have hd1 := hP₁ P (hmesh.trans_le (min_le_left _ _))
  have hd2 := hP₂ P (hmesh.trans_le (min_le_right _ _))
  calc
    dist u v = ‖u - v‖ := dist_eq_norm u v
    _ = ‖(localFracLeftSum α f P - v) - (localFracLeftSum α f P - u)‖ := by
      congr 1; abel
    _ ≤ ‖localFracLeftSum α f P - v‖ + ‖localFracLeftSum α f P - u‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hd2.le hd1.le
    _ = ε := add_halves ε

/-- Symmetry of `HasLocalFracIntegral` under swapping endpoints `a` and `b`. -/
theorem HasLocalFracIntegral.symm {α : ℝ} {f : ℝ → FractalReal α} {L : FractalReal α}
    {a b : ℝ} (h : HasLocalFracIntegral α f L a b) :
    HasLocalFracIntegral α f (-L) b a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hasLocalFracIntegral_of_lt hab, neg_neg]
    exact h
  · have h0 : L = 0 := h.unique (hasLocalFracIntegral_self α f a)
    subst h0
    simpa using hasLocalFracIntegral_self α f a
  · rw [hasLocalFracIntegral_of_lt hba] at h
    exact h

/-- `localFracIntegral` equals `L` whenever `HasLocalFracIntegral α f L a b`. -/
theorem HasLocalFracIntegral.localFracIntegral_eq {α : ℝ} {f : ℝ → FractalReal α}
    {L : FractalReal α} {a b : ℝ} (h : HasLocalFracIntegral α f L a b) :
    localFracIntegral α f a b = L := by
  have hex : ∃ L', HasLocalFracIntegral α f L' a b := ⟨L, h⟩
  simp only [localFracIntegral, hex, ↓reduceDIte]
  exact hex.choose_spec.unique h

/-- `IsLocalFracIntegrable` yields `HasLocalFracIntegral` for `localFracIntegral`. -/
theorem IsLocalFracIntegrable.hasLocalFracIntegral {α : ℝ} {f : ℝ → FractalReal α} {a b : ℝ}
    (h : IsLocalFracIntegrable α f a b) :
    HasLocalFracIntegral α f (localFracIntegral α f a b) a b := by
  have hex : ∃ L, HasLocalFracIntegral α f L a b := h
  simp only [localFracIntegral, hex, ↓reduceDIte]
  exact hex.choose_spec

@[simp]
theorem localFracIntegral_self (α : ℝ) (f : ℝ → FractalReal α) (a : ℝ) :
    localFracIntegral α f a a = 0 :=
  (hasLocalFracIntegral_self α f a).localFracIntegral_eq

/-- Antisymmetry ${}_a I_b^{(\alpha)} f = - {}_b I_a^{(\alpha)} f$ for all `a, b : ℝ`. -/
theorem localFracIntegral_symm (α : ℝ) (f : ℝ → FractalReal α) (a b : ℝ) :
    localFracIntegral α f a b = -localFracIntegral α f b a := by
  by_cases hab : IsLocalFracIntegrable α f a b
  · obtain ⟨L, hL⟩ := hab
    rw [hL.localFracIntegral_eq, hL.symm.localFracIntegral_eq, neg_neg]
  · have hba : ¬ IsLocalFracIntegrable α f b a := by
      rintro ⟨L, hL⟩
      exact hab ⟨-L, hL.symm⟩
    have hab' : ¬ ∃ L, HasLocalFracIntegral α f L a b := hab
    have hba' : ¬ ∃ L, HasLocalFracIntegral α f L b a := hba
    simp only [localFracIntegral, hab', hba', ↓reduceDIte, neg_zero]

/-- If `f ∈ I_x^{(α)}[a, b]`, then `f` is locally fractionally integrable on `[a, b]`. -/
theorem IsLocalFracIntegrableOn.isLocalFracIntegrable {α : ℝ} {f : ℝ → FractalReal α}
    {a b : ℝ} (hab : a ≤ b) (h : IsLocalFracIntegrableOn α f a b) :
    IsLocalFracIntegrable α f a b :=
  h b ⟨hab, le_rfl⟩

/-! #### Algebraic properties of `HasLocalFracIntegral` and `localFracIntegral` -/

private lemma localFracLeftSum_add (α : ℝ) (f g : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    localFracLeftSum α (fun x ↦ f x + g x) P =
      localFracLeftSum α f P + localFracLeftSum α g P := by
  simp only [localFracLeftSum, add_mul, Finset.sum_add_distrib, smul_add]

private lemma localFracLeftSum_neg (α : ℝ) (f : ℝ → FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    localFracLeftSum α (fun x ↦ -f x) P = -localFracLeftSum α f P := by
  simp only [localFracLeftSum, neg_mul, Finset.sum_neg_distrib, smul_neg]

private lemma localFracLeftSum_mul_left (α : ℝ) (c : FractalReal α) (f : ℝ → FractalReal α)
    {a b : ℝ} (P : IntervalSubdivision a b) :
    localFracLeftSum α (fun x ↦ c * f x) P = c * localFracLeftSum α f P := by
  simp only [localFracLeftSum, mul_assoc, ← Finset.mul_sum]
  ext; simp; ring

private lemma localFracLeftSum_const (α : ℝ) (c : FractalReal α) {a b : ℝ}
    (P : IntervalSubdivision a b) :
    localFracLeftSum α (fun _ ↦ c) P =
      (Real.Gamma (1 + α))⁻¹ • (c * FractalReal.ofReal α (b - a)) := by
  have hsum : (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) = b - a := by
    have hgen : ∀ (n : ℕ) (pts : Fin (n + 1) → ℝ),
        (∑ i : Fin n, (pts i.succ - pts i.castSucc)) = pts (Fin.last n) - pts 0 := by
      intro n pts
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        have hrec := ih (fun j ↦ pts j.castSucc)
        simp_rw [← Fin.succ_castSucc] at hrec
        rw [hrec]
        change pts (Fin.castSucc (Fin.last n)) - pts 0 +
            (pts (Fin.last (n + 1)) - pts (Fin.castSucc (Fin.last n))) =
          pts (Fin.last (n + 1)) - pts 0
        ring
    simpa [P.pts_zero, P.pts_last] using hgen P.n P.pts
  ext
  simp only [localFracLeftSum, FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
    FractalReal.val_ofReal, ← Finset.mul_sum, hsum]

theorem HasLocalFracIntegral.add {α : ℝ} {f g : ℝ → FractalReal α} {Lf Lg : FractalReal α}
    {a b : ℝ} (hf : HasLocalFracIntegral α f Lf a b)
    (hg : HasLocalFracIntegral α g Lg a b) :
    HasLocalFracIntegral α (fun x ↦ f x + g x) (Lf + Lg) a b := by
  suffices H : ∀ {x y : ℝ} {u v : FractalReal α}, x ≤ y →
      HasLocalFracIntegral α f u x y → HasLocalFracIntegral α g v x y →
      HasLocalFracIntegral α (fun t ↦ f t + g t) (u + v) x y by
    rcases le_total a b with hab | hba
    · exact H hab hf hg
    · exact neg_neg (Lf + Lg) ▸ (neg_add Lf Lg ▸ H hba hf.symm hg.symm).symm
  intro x y u v hxy hu hv
  rw [hasLocalFracIntegral_of_le hxy] at hu hv ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP ↦ ?_⟩
  rw [localFracLeftSum_add, show localFracLeftSum α f P + localFracLeftSum α g P - (u + v) =
    (localFracLeftSum α f P - u) + (localFracLeftSum α g P - v) by abel]
  calc
    ‖(localFracLeftSum α f P - u) + (localFracLeftSum α g P - v)‖
      ≤ ‖localFracLeftSum α f P - u‖ + ‖localFracLeftSum α g P - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add
      (hP₁ P (hP.trans_le (min_le_left _ _))) (hP₂ P (hP.trans_le (min_le_right _ _)))
    _ = ε := add_halves ε

theorem HasLocalFracIntegral.neg {α : ℝ} {f : ℝ → FractalReal α} {L : FractalReal α}
    {a b : ℝ} (hf : HasLocalFracIntegral α f L a b) :
    HasLocalFracIntegral α (fun x ↦ -f x) (-L) a b := by
  suffices H : ∀ {x y : ℝ} {u : FractalReal α}, x ≤ y →
      HasLocalFracIntegral α f u x y → HasLocalFracIntegral α (fun t ↦ -f t) (-u) x y by
    rcases le_total a b with hab | hba
    · exact H hab hf
    · exact neg_neg (-L) ▸ (H hba hf.symm).symm
  intro x y u hxy hu
  rw [hasLocalFracIntegral_of_le hxy] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hP⟩ := hu ε hε
  refine ⟨δ, hδ, fun P hPm ↦ ?_⟩
  rw [localFracLeftSum_neg, show -localFracLeftSum α f P - (-u) =
    -(localFracLeftSum α f P - u) by abel, norm_neg]
  exact hP P hPm

theorem HasLocalFracIntegral.sub {α : ℝ} {f g : ℝ → FractalReal α} {Lf Lg : FractalReal α}
    {a b : ℝ} (hf : HasLocalFracIntegral α f Lf a b)
    (hg : HasLocalFracIntegral α g Lg a b) :
    HasLocalFracIntegral α (fun x ↦ f x - g x) (Lf - Lg) a b := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasLocalFracIntegral.mul_left {α : ℝ} (c : FractalReal α) {f : ℝ → FractalReal α}
    {L : FractalReal α} {a b : ℝ} (hf : HasLocalFracIntegral α f L a b) :
    HasLocalFracIntegral α (fun x ↦ c * f x) (c * L) a b := by
  suffices H : ∀ {x y : ℝ} {u : FractalReal α}, x ≤ y →
      HasLocalFracIntegral α f u x y →
      HasLocalFracIntegral α (fun t ↦ c * f t) (c * u) x y by
    rcases le_total a b with hab | hba
    · exact H hab hf
    · simpa only [mul_neg, neg_neg] using (H hba hf.symm).symm
  intro x y u hxy hu
  rw [hasLocalFracIntegral_of_le hxy] at hu ⊢
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, one_pos, fun P _ ↦ ?_⟩
    rw [localFracLeftSum_mul_left, zero_mul, zero_mul, sub_self, norm_zero]
    exact hε
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨δ, hδ, hP⟩ := hu (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun P hPm ↦ ?_⟩
    rw [localFracLeftSum_mul_left, ← mul_sub, norm_mul]
    exact (mul_lt_mul_of_pos_left (hP P hPm) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

theorem HasLocalFracIntegral.mul_right {α : ℝ} (c : FractalReal α) {f : ℝ → FractalReal α}
    {L : FractalReal α} {a b : ℝ} (hf : HasLocalFracIntegral α f L a b) :
    HasLocalFracIntegral α (fun x ↦ f x * c) (L * c) a b := by
  simpa only [mul_comm] using hf.mul_left c

theorem HasLocalFracIntegral.smul {α : ℝ} (r : ℝ) {f : ℝ → FractalReal α} {L : FractalReal α}
    {a b : ℝ} (hf : HasLocalFracIntegral α f L a b) :
    HasLocalFracIntegral α (fun x ↦ r • f x) (r • L) a b := by
  simpa only [FractalReal.smul_eq_ofReal_mul] using hf.mul_left (FractalReal.ofReal α r)

/-- Constant functions are locally fractionally integrable on every `[a, b]`. -/
theorem hasLocalFracIntegral_const (α : ℝ) (c : FractalReal α) (a b : ℝ) :
    HasLocalFracIntegral α (fun _ ↦ c)
      ((Real.Gamma (1 + α))⁻¹ • (c * FractalReal.ofReal α (b - a))) a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [hasLocalFracIntegral_of_le hab.le]
    intro ε hε
    refine ⟨1, one_pos, fun P _ ↦ ?_⟩
    rw [localFracLeftSum_const, sub_self, norm_zero]
    exact hε
  · simpa using hasLocalFracIntegral_self α (fun _ ↦ c) a
  · rw [hasLocalFracIntegral_of_lt hba, hasLocalFracIntegral_of_le hba.le]
    intro ε hε
    refine ⟨1, one_pos, fun P _ ↦ ?_⟩
    have heq : (Real.Gamma (1 + α))⁻¹ • (c * FractalReal.ofReal α (a - b)) =
        -((Real.Gamma (1 + α))⁻¹ • (c * FractalReal.ofReal α (b - a))) := by
      ext; simp; ring
    rw [localFracLeftSum_const, heq, sub_self, norm_zero]
    exact hε

/-- Monotonicity of `HasLocalFracIntegral` when `-1 < α` and `a ≤ b`. -/
theorem HasLocalFracIntegral.mono_on {α : ℝ} (hα : -1 < α) {f g : ℝ → FractalReal α}
    {Lf Lg : FractalReal α} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x)
    (hf : HasLocalFracIntegral α f Lf a b) (hg : HasLocalFracIntegral α g Lg a b) :
    Lf ≤ Lg := by
  have hΓ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hle_sum : ∀ P : IntervalSubdivision a b,
      localFracLeftSum α f P ≤ localFracLeftSum α g P := by
    intro P
    rw [localFracLeftSum_def, localFracLeftSum_def, FractalReal.le_iff_val_le]
    simp only [FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
      FractalReal.val_ofReal]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΓ.le)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (show (f (P.pts i.castSucc)).val ≤ (g (P.pts i.castSucc)).val from
        hfg (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc))
      (P.sub_nonneg_pts i)
  refine le_of_forall_pos_lt_add fun (ε : FractalReal α) hε ↦ ?_
  have hεR : (0 : ℝ) < ε.val := hε
  rw [hasLocalFracIntegral_of_le hab] at hf hg
  obtain ⟨δ₁, hδ₁, hP₁⟩ := hf (ε.val / 2) (half_pos hεR)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := hg (ε.val / 2) (half_pos hεR)
  have htend := IntervalSubdivision.tendsto_mesh_uniform hab
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  let P := IntervalSubdivision.uniform hab (K + 1) (Nat.succ_pos K)
  have hmesh : P.mesh < min δ₁ δ₂ := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg P.mesh_nonneg] at this
  have hd1 := hP₁ P (hmesh.trans_le (min_le_left _ _))
  have hd2 := hP₂ P (hmesh.trans_le (min_le_right _ _))
  have h1 : Lf.val - (localFracLeftSum α f P).val < ε.val / 2 := by
    have hnorm : |((localFracLeftSum α f P - Lf).val)| < ε.val / 2 := hd1
    exact (abs_sub_lt_iff.mp (by simpa [FractalReal.val_sub, abs_sub_comm] using hnorm)).2
  have h2 : (localFracLeftSum α g P).val - Lg.val < ε.val / 2 := by
    have hnorm : |((localFracLeftSum α g P - Lg).val)| < ε.val / 2 := hd2
    exact (abs_sub_lt_iff.mp (by simpa [FractalReal.val_sub] using hnorm)).1
  have h3 : (localFracLeftSum α f P).val ≤ (localFracLeftSum α g P).val := hle_sum P
  change Lf.val < Lg.val + ε.val
  linarith

theorem localFracIntegral_mono_on {α : ℝ} (hα : -1 < α) {f g : ℝ → FractalReal α} {a b : ℝ}
    (hab : a ≤ b) (hfg : ∀ x ∈ Icc a b, f x ≤ g x)
    (hf : IsLocalFracIntegrable α f a b) (hg : IsLocalFracIntegrable α g a b) :
    localFracIntegral α f a b ≤ localFracIntegral α g a b :=
  hf.hasLocalFracIntegral.mono_on hα hab hfg hg.hasLocalFracIntegral

theorem localFracIntegral_nonneg {α : ℝ} (hα : -1 < α) {f : ℝ → FractalReal α} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ localFracIntegral α f a b := by
  by_cases hint : IsLocalFracIntegrable α f a b
  · have hz : HasLocalFracIntegral α (fun _ ↦ (0 : FractalReal α)) 0 a b := by
      simpa using hasLocalFracIntegral_const α 0 a b
    exact hz.mono_on hα hab hf hint.hasLocalFracIntegral
  · have hnot : ¬ ∃ L, HasLocalFracIntegral α f L a b := hint
    simp only [localFracIntegral, hnot, ↓reduceDIte, le_refl]

theorem localFracIntegral_add {α : ℝ} {f g : ℝ → FractalReal α} {a b : ℝ}
    (hf : IsLocalFracIntegrable α f a b) (hg : IsLocalFracIntegrable α g a b) :
    localFracIntegral α (fun x ↦ f x + g x) a b =
      localFracIntegral α f a b + localFracIntegral α g a b :=
  (hf.hasLocalFracIntegral.add hg.hasLocalFracIntegral).localFracIntegral_eq

theorem localFracIntegral_neg {α : ℝ} {f : ℝ → FractalReal α} {a b : ℝ}
    (hf : IsLocalFracIntegrable α f a b) :
    localFracIntegral α (fun x ↦ -f x) a b = -localFracIntegral α f a b :=
  hf.hasLocalFracIntegral.neg.localFracIntegral_eq

theorem localFracIntegral_sub {α : ℝ} {f g : ℝ → FractalReal α} {a b : ℝ}
    (hf : IsLocalFracIntegrable α f a b) (hg : IsLocalFracIntegrable α g a b) :
    localFracIntegral α (fun x ↦ f x - g x) a b =
      localFracIntegral α f a b - localFracIntegral α g a b :=
  (hf.hasLocalFracIntegral.sub hg.hasLocalFracIntegral).localFracIntegral_eq

theorem localFracIntegral_mul_left {α : ℝ} (c : FractalReal α) {f : ℝ → FractalReal α} {a b : ℝ}
    (hf : IsLocalFracIntegrable α f a b) :
    localFracIntegral α (fun x ↦ c * f x) a b = c * localFracIntegral α f a b :=
  (hf.hasLocalFracIntegral.mul_left c).localFracIntegral_eq

theorem localFracIntegral_mul_right {α : ℝ} (c : FractalReal α) {f : ℝ → FractalReal α}
    {a b : ℝ} (hf : IsLocalFracIntegrable α f a b) :
    localFracIntegral α (fun x ↦ f x * c) a b = localFracIntegral α f a b * c :=
  (hf.hasLocalFracIntegral.mul_right c).localFracIntegral_eq

theorem localFracIntegral_smul {α : ℝ} (r : ℝ) {f : ℝ → FractalReal α} {a b : ℝ}
    (hf : IsLocalFracIntegrable α f a b) :
    localFracIntegral α (fun x ↦ r • f x) a b = r • localFracIntegral α f a b :=
  (hf.hasLocalFracIntegral.smul r).localFracIntegral_eq

theorem localFracIntegral_const (α : ℝ) (c : FractalReal α) (a b : ℝ) :
    localFracIntegral α (fun _ ↦ c) a b =
      (Real.Gamma (1 + α))⁻¹ • (c * FractalReal.ofReal α (b - a)) :=
  (hasLocalFracIntegral_const α c a b).localFracIntegral_eq

/-! #### Comparison with Lebesgue interval integral for bounded open-continuous functions -/

private lemma localFracLeftSum_val_eq {α : ℝ} {f : ℝ → FractalReal α}
    {a b : ℝ} (P : IntervalSubdivision a b) :
    (localFracLeftSum α f P).val =
      (Real.Gamma (1 + α))⁻¹ *
        ∑ i : Fin P.n, ∫ _ in P.pts i.castSucc..P.pts i.succ, (f (P.pts i.castSucc)).val := by
  have hsum : ∀ i : Fin P.n,
      ∫ _ in P.pts i.castSucc..P.pts i.succ, (f (P.pts i.castSucc)).val =
        (f (P.pts i.castSucc)).val * (P.pts i.succ - P.pts i.castSucc) := fun i ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simp only [localFracLeftSum, FractalReal.val_smul, FractalReal.val_sum, FractalReal.val_mul,
    FractalReal.val_ofReal, hsum]

private lemma sum_intervalIntegral_subdivision {g : ℝ → ℝ} {a b : ℝ} (P : IntervalSubdivision a b)
    (hg : IntervalIntegrable g volume a b) :
    ∑ i : Fin P.n, ∫ x in P.pts i.castSucc..P.pts i.succ, g x = ∫ x in a..b, g x := by
  let q : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
  have hq_mem : ∀ k, q k ∈ Icc a b := fun k ↦ by
    by_cases hk : k ≤ P.n
    · simpa [q, hk] using P.pts_mem_Icc ⟨k, Nat.lt_succ_of_le hk⟩
    · simp only [q, hk, ↓reduceDIte]
      exact ⟨P.hab, le_rfl⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := q) (n := P.n) fun k _ ↦
    hg.mono_set (uIcc_subset_Icc (hq_mem k) (hq_mem (k + 1)) |>.trans_eq (uIcc_of_le P.hab).symm)
  have hq0 : q 0 = a := by simp [q, P.pts_zero]
  have hqn : q P.n = b := by
    simp only [q, le_rfl, ↓reduceDIte]
    exact P.pts_last
  rw [hq0, hqn] at hsum
  rw [← Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦ ∫ x in q k..q (k + 1), g x)] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (i : ℕ) ≤ P.n := i.isLt.le
  have h2 : (i : ℕ) + 1 ≤ P.n := i.isLt
  simp [q, h1, h2]
  rfl

/-- Any bounded function `f : ℝ → FractalReal α` that is continuous on `(a, b)` is locally
fractionally integrable on `[a, b]` with value `(Γ(1 + α))⁻¹ • ofReal α (∫ x in a..b, (f x).val)`.
-/
theorem hasLocalFracIntegral_of_bdd_continuousOn_Ioo {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {a b : ℝ} (hab : a ≤ b)
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |(f x).val| ≤ M)
    (hf_cont : ContinuousOn f (Ioo a b)) :
    HasLocalFracIntegral α f
      ((Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α (∫ x in a..b, (f x).val)) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, FractalReal.ofReal_zero, smul_zero]
    exact hasLocalFracIntegral_self α f a
  obtain ⟨M, hM⟩ := hf_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨le_rfl, hab⟩)
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_ne : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
  have hfv_cont : ContinuousOn (fun x ↦ (f x).val) (Ioo a b) :=
    (FractalReal.continuous_val α).comp_continuousOn hf_cont
  have hfv_int : IntervalIntegrable (fun x ↦ (f x).val) volume a b := by
    have haem : AEStronglyMeasurable (fun x ↦ (f x).val) (volume.restrict (Ioo a b)) :=
      hfv_cont.aestronglyMeasurable measurableSet_Ioo
    have hint_Ioo : IntegrableOn (fun x ↦ (f x).val) (Ioo a b) volume := by
      refine MeasureTheory.IntegrableOn.of_bound (s := Ioo a b)
        (by simp [Real.volume_Ioo]) haem M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      exact hM x (Ioo_subset_Icc_self hx)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact hint_Ioo
  rw [hasLocalFracIntegral_of_le hab]
  intro ε hε
  let γ : ℝ := ε * Real.Gamma (1 + α)
  have hγ : 0 < γ := mul_pos hε hΓ_pos
  have hsub : ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      4 * (M + 1) * ((c - a) + (b - d)) < γ / 2 := by
    let η : ℝ := min ((b - a) / 4) (γ / (32 * (M + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hγ (by positivity))
    refine ⟨a + η, b - η, by linarith, ?_, by linarith, ?_⟩
    · have : η ≤ (b - a) / 4 := min_le_left _ _
      linarith
    · have h1 : η ≤ γ / (32 * (M + 1)) := min_le_right _ _
      have hcalc : (a + η - a) + (b - (b - η)) = 2 * η := by ring
      rw [hcalc]
      calc
        4 * (M + 1) * (2 * η) = 8 * (M + 1) * η := by ring
        _ ≤ 8 * (M + 1) * (γ / (32 * (M + 1))) := by gcongr
        _ = γ / 4 := by field_simp; ring
        _ < γ / 2 := by linarith
  obtain ⟨c, d, hac, hcd, hdb, hcd_small⟩ := hsub
  have hIcc_sub : Icc c d ⊆ Ioo a b := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have huc : UniformContinuousOn (fun x ↦ (f x).val) (Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hfv_cont.mono hIcc_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  have hε0 : 0 < γ / (2 * (b - a)) := div_pos hγ (by linarith)
  obtain ⟨δ₀, hδ₀, huc_bound⟩ := huc (γ / (2 * (b - a))) hε0
  let δ := min δ₀ (min (c - a) (b - d))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb))
  refine ⟨δ, hδ_pos, fun P hPm ↦ ?_⟩
  have hint_P : ∀ i : Fin P.n,
      IntervalIntegrable (fun x ↦ (f x).val) volume (P.pts i.castSucc) (P.pts i.succ) :=
    fun i ↦ hfv_int.mono_set (uIcc_subset_Icc (P.pts_mem_Icc i.castSucc)
      (P.pts_mem_Icc i.succ) |>.trans_eq (uIcc_of_le hab).symm)
  have hsum_int := sum_intervalIntegral_subdivision P hfv_int
  have hdiff : (localFracLeftSum α f P -
      ((Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α (∫ x in a..b, (f x).val))).val =
      (Real.Gamma (1 + α))⁻¹ * ∑ i : Fin P.n,
        ∫ x in P.pts i.castSucc..P.pts i.succ, ((f (P.pts i.castSucc)).val - (f x).val) := by
    rw [FractalReal.val_sub, localFracLeftSum_val_eq P, FractalReal.val_smul,
      FractalReal.val_ofReal, ← hsum_int, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_P i)]
  let err : Fin P.n → ℝ := fun i ↦
    ∫ x in P.pts i.castSucc..P.pts i.succ, ((f (P.pts i.castSucc)).val - (f x).val)
  have herr_bound : ∀ i : Fin P.n,
      |err i| ≤ (if P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d then
        (γ / (2 * (b - a))) * (P.pts i.succ - P.pts i.castSucc)
      else 2 * (M + 1) * (P.pts i.succ - P.pts i.castSucc)) := by
    intro i
    have hi_le : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
    have hint_diff : IntervalIntegrable (fun x ↦ (f (P.pts i.castSucc)).val - (f x).val)
        volume (P.pts i.castSucc) (P.pts i.succ) :=
      intervalIntegrable_const.sub (hint_P i)
    have hnorm_le : |err i| ≤ ∫ x in P.pts i.castSucc..P.pts i.succ,
        |(f (P.pts i.castSucc)).val - (f x).val| := by
      simpa only [err, Real.norm_eq_abs] using
        intervalIntegral.abs_integral_le_integral_abs hi_le
    split_ifs with hcd_cell
    · have hpt_le : ∀ x ∈ Icc (P.pts i.castSucc) (P.pts i.succ),
          |(f (P.pts i.castSucc)).val - (f x).val| ≤ γ / (2 * (b - a)) := by
        intro x hx
        have hx_cd : x ∈ Icc c d := ⟨hcd_cell.1.1.trans hx.1, hx.2.trans hcd_cell.2.2⟩
        have hdist : dist x (P.pts i.castSucc) < δ₀ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact ((sub_le_sub_right hx.2 _).trans (P.sub_le_mesh i)).trans_lt
            (hPm.trans_le (min_le_left _ _))
        rw [← Real.dist_eq, dist_comm]
        exact (huc_bound x hx_cd (P.pts i.castSucc) hcd_cell.1 hdist).le
      have hconst_int := intervalIntegral.integral_mono_on hi_le hint_diff.abs
        intervalIntegrable_const hpt_le
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        hnorm_le.trans hconst_int
    · have hpt_le : ∀ x ∈ Icc (P.pts i.castSucc) (P.pts i.succ),
          |(f (P.pts i.castSucc)).val - (f x).val| ≤ 2 * (M + 1) := by
        intro x hx
        have h1 : |(f (P.pts i.castSucc)).val| ≤ M := hM _ (P.pts_mem_Icc i.castSucc)
        have hx_ab : x ∈ Icc a b :=
          ⟨(P.pts_mem_Icc i.castSucc).1.trans hx.1, hx.2.trans (P.pts_mem_Icc i.succ).2⟩
        have h2 : |(f x).val| ≤ M := hM _ hx_ab
        have habs := abs_sub ((f (P.pts i.castSucc)).val) ((f x).val)
        linarith
      have hconst_int := intervalIntegral.integral_mono_on hi_le hint_diff.abs
        intervalIntegrable_const hpt_le
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        hnorm_le.trans hconst_int
  have hsum_noncd :
      ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
          (P.pts i.succ - P.pts i.castSucc) else 0) ≤ 2 * ((c - a) + (b - d)) := by
    have hsplit : ∀ i : Fin P.n,
        (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
            (P.pts i.succ - P.pts i.castSucc) else 0) ≤
          (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) +
          (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) := by
      intro i
      have hsub_nn := P.sub_nonneg_pts i
      by_cases hc_i : P.pts i.castSucc < c
      · simp [not_le.mpr hc_i, hc_i]
        split_ifs <;> linarith
      · have hc_le : c ≤ P.pts i.castSucc := not_lt.mp hc_i
        have hc_s : c ≤ P.pts i.succ := hc_le.trans (P.pts_castSucc_le_succ i)
        by_cases hd_s : d < P.pts i.succ
        · simp [hc_i, hd_s, not_le.mpr hd_s]
        · have hd_le : P.pts i.succ ≤ d := not_lt.mp hd_s
          have hd_i : P.pts i.castSucc ≤ d := (P.pts_castSucc_le_succ i).trans hd_le
          have hin : P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d :=
            ⟨⟨hc_le, hd_i⟩, ⟨hc_s, hd_le⟩⟩
          simp [hin, hc_i, hd_s]
    have hleft_sum :
        ∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) ≤
          2 * (c - a) := by
      have hcell_le : ∀ i : Fin P.n,
          (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) ≤
            (min c (P.pts i.succ) - min c (P.pts i.castSucc)) +
            (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) := by
        intro i
        split_ifs with hlt hboth
        · have hle : P.pts i.succ - P.pts i.castSucc ≤ P.mesh := P.sub_le_mesh i
          have hc1 : min c (P.pts i.succ) = c := min_eq_left hboth.2.le
          have hc2 : min c (P.pts i.castSucc) = P.pts i.castSucc := min_eq_right hlt.le
          linarith [P.sub_nonneg_pts i]
        · have hs_le : P.pts i.succ ≤ c := by
            by_contra h
            exact hboth ⟨hlt, not_le.mp h⟩
          rw [min_eq_right hs_le, min_eq_right hlt.le]
          linarith
        · exact add_nonneg (sub_nonneg.mpr (min_le_min_left c (P.pts_castSucc_le_succ i)))
            P.mesh_nonneg
        · exact add_nonneg (sub_nonneg.mpr (min_le_min_left c (P.pts_castSucc_le_succ i)))
            le_rfl
      have htele :
          ∑ i : Fin P.n, (min c (P.pts i.succ) - min c (P.pts i.castSucc)) = c - a := by
        have hgen : ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ),
            (∑ i : Fin m, (pts i.succ - pts i.castSucc)) = pts (Fin.last m) - pts 0 := by
          intro m pts
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            have hrec := ih (fun j ↦ pts j.castSucc)
            simp_rw [← Fin.succ_castSucc] at hrec
            rw [hrec]
            change pts (Fin.castSucc (Fin.last m)) - pts 0 +
                (pts (Fin.last (m + 1)) - pts (Fin.castSucc (Fin.last m))) =
              pts (Fin.last (m + 1)) - pts 0
            ring
        have ht := hgen P.n (fun j ↦ min c (P.pts j))
        have hcb : min c b = c := min_eq_left (hcd.le.trans hdb.le)
        have hca : min c a = a := min_eq_right hac.le
        simpa [P.pts_zero, P.pts_last, hcb, hca] using ht
      have hcross_le :
          ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) ≤
            P.mesh := by
        let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc < c ∧ c < P.pts i.succ
        have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · have h1 : P.pts i.succ ≤ P.pts j.castSucc :=
              P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
            linarith
          · have h1 : P.pts j.succ ≤ P.pts i.castSucc :=
              P.monotone (Fin.succ_le_castSucc_iff.mpr hji)
            linarith
        calc
          ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0)
            = ∑ i ∈ S, P.mesh := by rw [Finset.sum_filter]
          _ = (S.card : ℝ) * P.mesh := by simp
          _ ≤ 1 * P.mesh := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) P.mesh_nonneg
          _ = P.mesh := one_mul _
      have hmesh_ca : P.mesh ≤ c - a :=
        (hPm.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
      calc
        ∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0)
          ≤ ∑ i : Fin P.n, ((min c (P.pts i.succ) - min c (P.pts i.castSucc)) +
              (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hcell_le i
        _ = (∑ i : Fin P.n, (min c (P.pts i.succ) - min c (P.pts i.castSucc))) +
            ∑ i : Fin P.n, (if P.pts i.castSucc < c ∧ c < P.pts i.succ then P.mesh else 0) :=
          Finset.sum_add_distrib
        _ ≤ (c - a) + P.mesh := by rw [htele]; exact add_le_add_right hcross_le _
        _ ≤ (c - a) + (c - a) := add_le_add_right hmesh_ca _
        _ = 2 * (c - a) := by ring
    have hright_sum :
        ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) ≤
          2 * (b - d) := by
      have hcell_le : ∀ i : Fin P.n,
          (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) ≤
            (max d (P.pts i.succ) - max d (P.pts i.castSucc)) +
            (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) := by
        intro i
        split_ifs with hlt hboth
        · have hle : P.pts i.succ - P.pts i.castSucc ≤ P.mesh := P.sub_le_mesh i
          have hd1 : max d (P.pts i.succ) = P.pts i.succ := max_eq_right hlt.le
          have hd2 : max d (P.pts i.castSucc) = d := max_eq_left hboth.1.le
          linarith [P.sub_nonneg_pts i]
        · have hd_le : d ≤ P.pts i.castSucc := by
            by_contra h
            exact hboth ⟨not_le.mp h, hlt⟩
          rw [max_eq_right hlt.le, max_eq_right hd_le]
          linarith
        · exact add_nonneg (sub_nonneg.mpr (max_le_max_left d (P.pts_castSucc_le_succ i)))
            P.mesh_nonneg
        · exact add_nonneg (sub_nonneg.mpr (max_le_max_left d (P.pts_castSucc_le_succ i)))
            le_rfl
      have htele :
          ∑ i : Fin P.n, (max d (P.pts i.succ) - max d (P.pts i.castSucc)) = b - d := by
        have hgen : ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ),
            (∑ i : Fin m, (pts i.succ - pts i.castSucc)) = pts (Fin.last m) - pts 0 := by
          intro m pts
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            have hrec := ih (fun j ↦ pts j.castSucc)
            simp_rw [← Fin.succ_castSucc] at hrec
            rw [hrec]
            change pts (Fin.castSucc (Fin.last m)) - pts 0 +
                (pts (Fin.last (m + 1)) - pts (Fin.castSucc (Fin.last m))) =
              pts (Fin.last (m + 1)) - pts 0
            ring
        have ht := hgen P.n (fun j ↦ max d (P.pts j))
        have hda : max d a = d := max_eq_left (hac.le.trans hcd.le)
        have hdb' : max d b = b := max_eq_right hdb.le
        simpa [P.pts_zero, P.pts_last, hda, hdb'] using ht
      have hcross_le :
          ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) ≤
            P.mesh := by
        let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc < d ∧ d < P.pts i.succ
        have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · have h1 : P.pts i.succ ≤ P.pts j.castSucc :=
              P.monotone (Fin.succ_le_castSucc_iff.mpr hij)
            linarith
          · have h1 : P.pts j.succ ≤ P.pts i.castSucc :=
              P.monotone (Fin.succ_le_castSucc_iff.mpr hji)
            linarith
        calc
          ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0)
            = ∑ i ∈ S, P.mesh := by rw [Finset.sum_filter]
          _ = (S.card : ℝ) * P.mesh := by simp
          _ ≤ 1 * P.mesh := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) P.mesh_nonneg
          _ = P.mesh := one_mul _
      have hmesh_bd : P.mesh ≤ b - d :=
        (hPm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
      calc
        ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0)
          ≤ ∑ i : Fin P.n, ((max d (P.pts i.succ) - max d (P.pts i.castSucc)) +
              (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hcell_le i
        _ = (∑ i : Fin P.n, (max d (P.pts i.succ) - max d (P.pts i.castSucc))) +
            ∑ i : Fin P.n, (if P.pts i.castSucc < d ∧ d < P.pts i.succ then P.mesh else 0) :=
          Finset.sum_add_distrib
        _ ≤ (b - d) + P.mesh := by rw [htele]; exact add_le_add_right hcross_le _
        _ ≤ (b - d) + (b - d) := add_le_add_right hmesh_bd _
        _ = 2 * (b - d) := by ring
    calc
      ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d) then
          (P.pts i.succ - P.pts i.castSucc) else 0)
        ≤ ∑ i : Fin P.n, ((if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0) +
            (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hsplit i
      _ = (∑ i : Fin P.n, (if P.pts i.castSucc < c then P.pts i.succ - P.pts i.castSucc else 0)) +
          ∑ i : Fin P.n, (if d < P.pts i.succ then P.pts i.succ - P.pts i.castSucc else 0) :=
        Finset.sum_add_distrib
      _ ≤ 2 * (c - a) + 2 * (b - d) := add_le_add hleft_sum hright_sum
      _ = 2 * ((c - a) + (b - d)) := by ring
  have hsum_len : (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) = b - a := by
    have hgen : ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ),
        (∑ i : Fin m, (pts i.succ - pts i.castSucc)) = pts (Fin.last m) - pts 0 := by
      intro m pts
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        have hrec := ih (fun j ↦ pts j.castSucc)
        simp_rw [← Fin.succ_castSucc] at hrec
        rw [hrec]
        change pts (Fin.castSucc (Fin.last m)) - pts 0 +
            (pts (Fin.last (m + 1)) - pts (Fin.castSucc (Fin.last m))) =
          pts (Fin.last (m + 1)) - pts 0
        ring
    simpa [P.pts_zero, P.pts_last] using hgen P.n P.pts
  have hnorm_sum : |∑ i : Fin P.n, err i| < γ := by
    have h1 : |∑ i : Fin P.n, err i| ≤ ∑ i : Fin P.n, |err i| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i : Fin P.n, |err i| ≤
        (γ / (2 * (b - a))) * (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) +
        2 * (M + 1) * ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d)
          then (P.pts i.succ - P.pts i.castSucc) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (herr_bound i).trans ?_
      split_ifs with hcd_cell
      · simp only [mul_zero, add_zero, le_refl]
      · have : 0 ≤ γ / (2 * (b - a)) * (P.pts i.succ - P.pts i.castSucc) :=
          mul_nonneg hε0.le (P.sub_nonneg_pts i)
        linarith
    have h3 : (γ / (2 * (b - a))) * (b - a) = γ / 2 := by field_simp
    have h4 : 2 * (M + 1) * (2 * ((c - a) + (b - d))) = 4 * (M + 1) * ((c - a) + (b - d)) := by
      ring
    calc
      |∑ i : Fin P.n, err i| ≤ ∑ i : Fin P.n, |err i| := h1
      _ ≤ (γ / (2 * (b - a))) * (b - a) +
          2 * (M + 1) * ∑ i : Fin P.n, (if ¬ (P.pts i.castSucc ∈ Icc c d ∧ P.pts i.succ ∈ Icc c d)
            then (P.pts i.succ - P.pts i.castSucc) else 0) := by
          simpa only [hsum_len] using h2
      _ ≤ γ / 2 + 2 * (M + 1) * (2 * ((c - a) + (b - d))) := by
          rw [h3]
          gcongr
      _ = γ / 2 + 4 * (M + 1) * ((c - a) + (b - d)) := by rw [h4]
      _ < γ / 2 + γ / 2 := by linarith
      _ = γ := add_halves γ
  rw [FractalReal.norm_eq_abs_val, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
  calc
    (Real.Gamma (1 + α))⁻¹ * |∑ i : Fin P.n, err i|
      < (Real.Gamma (1 + α))⁻¹ * γ := mul_lt_mul_of_pos_left hnorm_sum (inv_pos.mpr hΓ_pos)
    _ = ε := by simp only [γ]; field_simp

/-- Explicit formula for `localFracIntegral` of a bounded function continuous on `(a, b)`. -/
theorem localFracIntegral_eq_intervalIntegral {α : ℝ} (hα : -1 < α)
    {f : ℝ → FractalReal α} {a b : ℝ} (hab : a ≤ b)
    (hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |(f x).val| ≤ M)
    (hf_cont : ContinuousOn f (Ioo a b)) :
    localFracIntegral α f a b =
      (Real.Gamma (1 + α))⁻¹ • FractalReal.ofReal α (∫ x in a..b, (f x).val) :=
  (hasLocalFracIntegral_of_bdd_continuousOn_Ioo hα hab hf_bdd hf_cont).localFracIntegral_eq

end LocalFracIntegral

end Papers.arxiv_2004_06852
