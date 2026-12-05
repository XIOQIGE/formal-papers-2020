module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Crass, "Solving the octic by
   iteration in six dimensions", arXiv:2003.01528v1, https://arxiv.org/abs/2003.01528v1.
   Original paper copyright (c) 2020 Scott Crass, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Complex

/-!
# General-Degree Critical 4-Maps and Line Dynamics (n ≥ 5)

Formalization of Section 5 (`beyond.tex:1-559`) of Scott Crass, *Solving the octic by iteration
in six dimensions* (`arXiv:2003.01528v1`), constructing the unique normalized
$\mathcal{S}_n$-equivariant degree-$4$ map $g_\alpha$ on $\mathcal{H}^{n-1} \subset \mathbb{C}^n$
($n \ge 5$) critical in all off-line directions along $\binom{n}{2}$-lines, its $v$-coordinate
form $\gamma(v)$ with $Z_n$-equivariance, and its attracting dynamics on $\binom{n}{2}$-lines,
under standard Lean axioms.

## Source correspondence
* `beyond.tex:5-83` (Queries 5.1–5.2, Definition 5.1): `traceZeroHyperplane`, `permAct`,
  `GeneralDegreeAttractingFourMapQuery`, `GeneralDegreeLineRestrictionQuery`, `line1Affine`,
  `line1Perp`, `remark_pointAtInfinity_orbit`.
* `beyond.tex:99-206` (Lemmas 5.1–5.2, Proposition 5.1): `euler_homogeneous_fderiv`,
  `lemma_fderiv_equivariant`, `lemma_line1Perp_invariant`, `prop_psiDeriv_eigenspace`.
* `beyond.tex:211-415` (Proposition 5.2, Equation (5.15)): `fourMapFamily`, `fourMapCrit`,
  `prop_g4Crit`, `fourMapCrit_params_unique`.
* `beyond.tex:416-548` (Equation (5.16)): `lineRestrictionGeneral`,
  `fourMapCrit_line1_restriction`, `lineRestrictionGeneral_tendsto_zero`,
  `lineRestrictionGeneral_tendsto_atTop`, `matrixP`, `matrixQ`, `gammaV`, `involutionZ`,
  `matrixQ_fourMapCrit_matrixP`, `gammaV_permAct`, `gammaV_involutionZ`.

## Formalization Notes
* `beyond.tex:428` omits $z^3$ in $-z^3\frac{(n-1)z-4}{4z-(n-1)}$
  (`erratum_beyond_lineRestriction_zero`).
* Query 5.2 (`beyond.tex:34-41`) requires $|b| < |a|$, which holds for $n \ge 6$ (`a = n - 1`,
  `b = -4`) and fails at $n = 5$ (where $|b| = 4 = |a|$ and the restriction reduces to
  $z \mapsto -z^3$), whereas Query 5.1 holds for all $n \ge 5$ (`fourMapCrit_answers_queries`).
* `beyond.tex:448` calls $Q$ the projective inverse of $P$
  ($Q P = n I_{n-1}$, $P Q|_{\mathcal{H}^{n-1}} = n\,\mathrm{id}$).
-/

namespace Papers.arxiv_2003_01528

open Matrix
open scoped Matrix

public section

noncomputable section

private lemma sum_fin_last {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℂ) :
    (∑ i : Fin n, f i) = f ⟨n - 1, by omega⟩ + ∑ k : Fin (n - 1), f ⟨k.1, by omega⟩ := by
  rcases n with _ | m; · omega
  · rw [Fin.sum_univ_castSucc, add_comm]; rfl

private lemma sum_fin_last2 {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℂ) :
    (∑ i : Fin n, f i) =
      f ⟨n - 1, by omega⟩ + f ⟨n - 2, by omega⟩ + ∑ k : Fin (n - 2), f ⟨k.1, by omega⟩ := by
  rw [sum_fin_last (by omega : 1 ≤ n), sum_fin_last (by omega : 1 ≤ n - 1), ← add_assoc]; congr 1

private lemma sum_fin_first {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℂ) :
    (∑ i : Fin m, f i) = f ⟨0, hm⟩ + ∑ k : Fin (m - 1), f ⟨k.1 + 1, by omega⟩ := by
  rcases m with _ | k; · omega
  · rw [Fin.sum_univ_succ]; rfl

private lemma natCast_sub_ne_zero {n k : ℕ} (hk : k < n) : ((n : ℂ) - k) ≠ 0 := by
  intro h; exact absurd (Nat.cast_injective (sub_eq_zero.mp h)) (by omega)

private lemma hn_ne_zeros {n : ℕ} (hn : 5 ≤ n) :
    (n : ℂ) ≠ 0 ∧ ((n : ℂ) - 1) ≠ 0 ∧ ((n : ℂ) - 2) ≠ 0 ∧ ((n : ℂ) - 4) ≠ 0 :=
  ⟨Nat.cast_ne_zero.mpr (by omega), by simpa using natCast_sub_ne_zero (by omega : 1 < n),
    by simpa using natCast_sub_ne_zero (by omega : 2 < n),
    by simpa using natCast_sub_ne_zero (by omega : 4 < n)⟩

/-! ### 1. Trace-zero hyperplane, permutation action, and general-degree queries -/

/-- The $\mathcal{S}_n$-invariant hyperplane $\mathcal{H}^{n-1} = \{x \in \mathbb{C}^n \mid
\sum_{k=1}^n x_k = 0\}$ (`beyond.tex:8`). -/
def traceZeroHyperplane (n : ℕ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *; rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [← Finset.mul_sum, hx, mul_zero]

theorem traceZeroHyperplane_def (n : ℕ) :
    (traceZeroHyperplane n : Set (Fin n → ℂ)) = {x | ∑ i, x i = 0} := by
  ext x; simp [traceZeroHyperplane]

@[simp]
theorem mem_traceZeroHyperplane_iff (n : ℕ) (x : Fin n → ℂ) :
    x ∈ traceZeroHyperplane n ↔ ∑ i, x i = 0 := Iff.rfl

/-- Coordinate-permutation representation of $\mathcal{S}_n$ on $\mathbb{C}^n$
(`beyond.tex:5-10`). -/
def permAct (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := x (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permAct_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAct n σ : (Fin n → ℂ) → (Fin n → ℂ)) = fun x i ↦ x (σ.symm i) := by
  ext x i; simp [permAct]

@[simp]
theorem permAct_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) (i : Fin n) :
    permAct n σ x i = x (σ.symm i) := by simp [permAct]

@[simp]
theorem permAct_one (n : ℕ) : permAct n 1 = LinearMap.id := LinearMap.ext fun _ ↦ rfl

theorem permAct_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    permAct n (σ * τ) = (permAct n σ).comp (permAct n τ) := LinearMap.ext fun _ ↦ rfl

theorem permAct_mapsTo_traceZeroHyperplane (n : ℕ) (σ : Equiv.Perm (Fin n))
    {x : Fin n → ℂ} (hx : x ∈ traceZeroHyperplane n) :
    permAct n σ x ∈ traceZeroHyperplane n := by
  rw [mem_traceZeroHyperplane_iff] at hx ⊢
  simpa [permAct_apply] using (Equiv.sum_comp σ.symm x).trans hx

/-- Lifted $\binom{n}{2}$-plane $(x+y, \dots, x+y, (1-n)x+y, x+(1-n)y)$ in $\mathcal{H}^{n-1}$
(Equation (5.8), `beyond.tex:226-228`). -/
def L1Lift (n : ℕ) (x y : ℂ) : Fin n → ℂ :=
  fun i ↦ if i.1 = n - 2 then (1 - (n : ℂ)) * x + y
    else if i.1 = n - 1 then x + (1 - (n : ℂ)) * y else x + y

theorem L1Lift_def (n : ℕ) (x y : ℂ) :
    L1Lift n x y = fun i ↦ if i.1 = n - 2 then (1 - (n : ℂ)) * x + y
      else if i.1 = n - 1 then x + (1 - (n : ℂ)) * y else x + y := by ext i; simp [L1Lift]

@[simp]
theorem L1Lift_apply (n : ℕ) (x y : ℂ) (i : Fin n) :
    L1Lift n x y i = if i.1 = n - 2 then (1 - (n : ℂ)) * x + y
      else if i.1 = n - 1 then x + (1 - (n : ℂ)) * y else x + y := by simp [L1Lift]

theorem L1Lift_mem_traceZeroHyperplane {n : ℕ} (hn : 3 ≤ n) (x y : ℂ) :
    L1Lift n x y ∈ traceZeroHyperplane n := by
  have hn2 : 2 ≤ n := by omega
  rw [mem_traceZeroHyperplane_iff, sum_fin_last2 hn2]
  have h1 : L1Lift n x y ⟨n - 2, by omega⟩ = (1 - (n : ℂ)) * x + y := by simp
  have h2 : L1Lift n x y ⟨n - 1, by omega⟩ = x + (1 - (n : ℂ)) * y := by
    simp [Nat.ne_of_gt (show n - 2 < n - 1 by omega)]
  have hsub : ∑ k : Fin (n - 2), L1Lift n x y ⟨k.1, by omega⟩ = ∑ _k : Fin (n - 2), (x + y) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [Nat.ne_of_lt k.2, Nat.ne_of_lt (show k.1 < n - 1 by omega)]
  rw [h1, h2, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn2, Nat.cast_ofNat]; ring

/-- Rational map $z \mapsto -z^3 \frac{(n-1)z - 4}{4z - (n-1)}$ on an invariant $\binom{n}{2}$-line
(`beyond.tex:428`, corrected for the omitted $z^3$ factor). -/
def lineRestrictionGeneral (n : ℕ) (z : ℂ) : ℂ :=
  -z ^ 3 * (((n - 1 : ℂ) * z - 4) / (4 * z - (n - 1 : ℂ)))

theorem lineRestrictionGeneral_def (n : ℕ) :
    lineRestrictionGeneral n =
      fun z ↦ -z ^ 3 * (((n - 1 : ℂ) * z - 4) / (4 * z - (n - 1 : ℂ))) := by
  ext z; simp [lineRestrictionGeneral]

@[simp]
theorem lineRestrictionGeneral_apply (n : ℕ) (z : ℂ) :
    lineRestrictionGeneral n z =
      -z ^ 3 * (((n - 1 : ℂ) * z - 4) / (4 * z - (n - 1 : ℂ))) := by simp [lineRestrictionGeneral]

/-- First general-degree query (`beyond.tex:17-32`): existence of an $\mathcal{S}_n$-equivariant
degree-$4$ map on $\mathcal{H}^{n-1}$ superattracting in off-line directions along
$\binom{n}{2}$-lines whose line restriction has the pair of $n$-points as its attractor. -/
def GeneralDegreeAttractingFourMapQuery (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ g : (Fin n → ℂ) → (Fin n → ℂ),
    (∀ x, DifferentiableAt ℂ g x) ∧ (∀ t : ℂ, ∀ x, g (t • x) = t ^ 4 • g x) ∧
    (∀ σ : Equiv.Perm (Fin n), ∀ x, g (permAct n σ x) = permAct n σ (g x)) ∧
    (∀ x ∈ traceZeroHyperplane n, g x ∈ traceZeroHyperplane n) ∧
    (∀ x y : ℂ, ∀ w : Fin n → ℂ, (∑ k : Fin (n - 2), w ⟨k.1, by omega⟩) = 0 →
      (∀ h2 : n - 2 < n, w ⟨n - 2, h2⟩ = 0) → (∀ h1 : n - 1 < n, w ⟨n - 1, h1⟩ = 0) →
      fderiv ℂ g (L1Lift n x y) w = 0) ∧
    (g (L1Lift n 0 1) = L1Lift n 0 1 ∧ g (L1Lift n 1 0) = L1Lift n 1 0) ∧
    (∀ h0 : 0 < n, ∀ h2 : n - 2 < n, ∀ h1 : n - 1 < n,
      let R : ℂ → ℂ := fun z ↦
        (g (L1Lift n z 1) ⟨0, h0⟩ - g (L1Lift n z 1) ⟨n - 2, h2⟩) /
          (g (L1Lift n z 1) ⟨0, h0⟩ - g (L1Lift n z 1) ⟨n - 1, h1⟩)
      (∀ z : ℂ, ‖z‖ < 1 → Filter.Tendsto (fun k ↦ R^[k] z) Filter.atTop (nhds 0)) ∧
      (∀ z : ℂ, 1 < ‖z‖ →
        (∀ k, g (L1Lift n (R^[k] z) 1) ⟨0, h0⟩ ≠ g (L1Lift n (R^[k] z) 1) ⟨n - 1, h1⟩) →
        Filter.Tendsto (fun k ↦ ‖R^[k] z‖) Filter.atTop Filter.atTop))

/-- Second general-degree query (`beyond.tex:34-41`): whether the restriction to $\mathcal{L}^1$
has the form $z \mapsto z^3 \frac{a z + b}{b z + c}$ with $a, b, c \in \mathbb{R}$ and
$|b| < |a|$. -/
def GeneralDegreeLineRestrictionQuery (n : ℕ) : Prop :=
  ∃ a b c : ℝ, |b| < |a| ∧ ∀ z : ℂ,
    lineRestrictionGeneral n z = z ^ 3 * (((a : ℂ) * z + (b : ℂ)) / ((b : ℂ) * z + (c : ℂ)))

/-! ### 2. Affine chart of $\binom{n}{2}$-line, $\mathcal{L}^1_\perp$, and point at infinity -/

/-- Affine chart parametrization $[\zeta, \dots, \zeta, (2-n)\zeta - 1, 1]$ of $\mathcal{L}^1$
in $\{x_n \neq 0\}$ (`beyond.tex:47`). -/
def line1Affine (n : ℕ) (ζ : ℂ) : Fin n → ℂ :=
  fun i ↦ if i.1 = n - 2 then (2 - (n : ℂ)) * ζ - 1 else if i.1 = n - 1 then 1 else ζ

theorem line1Affine_def (n : ℕ) (ζ : ℂ) :
    line1Affine n ζ = fun i ↦
      if i.1 = n - 2 then (2 - (n : ℂ)) * ζ - 1 else if i.1 = n - 1 then 1 else ζ := by
  ext i; simp [line1Affine]

@[simp]
theorem line1Affine_apply (n : ℕ) (ζ : ℂ) (i : Fin n) :
    line1Affine n ζ i =
      if i.1 = n - 2 then (2 - (n : ℂ)) * ζ - 1 else if i.1 = n - 1 then 1 else ζ := by
  simp [line1Affine]

theorem line1Affine_mem_traceZeroHyperplane {n : ℕ} (hn : 3 ≤ n) (ζ : ℂ) :
    line1Affine n ζ ∈ traceZeroHyperplane n := by
  have hn2 : 2 ≤ n := by omega
  rw [mem_traceZeroHyperplane_iff, sum_fin_last2 hn2]
  have h1 : line1Affine n ζ ⟨n - 2, by omega⟩ = (2 - (n : ℂ)) * ζ - 1 := by simp
  have h2 : line1Affine n ζ ⟨n - 1, by omega⟩ = 1 := by
    simp [Nat.ne_of_gt (show n - 2 < n - 1 by omega)]
  have hsub : ∑ k : Fin (n - 2), line1Affine n ζ ⟨k.1, by omega⟩ = ∑ _k : Fin (n - 2), ζ :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [Nat.ne_of_lt k.2, Nat.ne_of_lt (show k.1 < n - 1 by omega)]
  rw [h1, h2, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn2, Nat.cast_ofNat]; ring

/-- Orthogonal complement $\mathcal{L}^1_\perp = \{\sum_{k=1}^{n-2} x_k = 0\}$
(`beyond.tex:59-64`). -/
def line1Perp (n : ℕ) : Submodule ℂ (Fin (n - 2) → ℂ) := traceZeroHyperplane (n - 2)

theorem line1Perp_def (n : ℕ) :
    (line1Perp n : Set (Fin (n - 2) → ℂ)) = {x | ∑ i, x i = 0} := by
  ext x; simp [line1Perp, traceZeroHyperplane_def]

@[simp]
theorem mem_line1Perp_iff (n : ℕ) (x : Fin (n - 2) → ℂ) :
    x ∈ line1Perp n ↔ ∑ i, x i = 0 := by simp [line1Perp, mem_traceZeroHyperplane_iff]

/-- Homogeneous representative $[1, \dots, 1, 2-n, 0]$ of the point at infinity
(`beyond.tex:77`). -/
def pointAtInfinityVec (n : ℕ) : Fin n → ℂ :=
  fun i ↦ if i.1 = n - 2 then 2 - (n : ℂ) else if i.1 = n - 1 then 0 else 1

@[simp]
theorem pointAtInfinityVec_apply (n : ℕ) (i : Fin n) :
    pointAtInfinityVec n i =
      if i.1 = n - 2 then 2 - (n : ℂ) else if i.1 = n - 1 then 0 else 1 := by
  simp [pointAtInfinityVec]

/-- Homogeneous representative $[1, \dots, 1, 0, 2-n]$ in $\{x_n \neq 0\}$ (`beyond.tex:79`). -/
def affineInfinityPointVec (n : ℕ) : Fin n → ℂ :=
  fun i ↦ if i.1 = n - 2 then 0 else if i.1 = n - 1 then 2 - (n : ℂ) else 1

@[simp]
theorem affineInfinityPointVec_apply (n : ℕ) (i : Fin n) :
    affineInfinityPointVec n i =
      if i.1 = n - 2 then 0 else if i.1 = n - 1 then 2 - (n : ℂ) else 1 := by
  simp [affineInfinityPointVec]

/-- Remark (`beyond.tex:73-83`): $[1, \dots, 1, 2-n, 0]$ lies in the $\mathcal{S}_n$-orbit of
$[1, \dots, 1, 0, 2-n]$, whose affine coordinate ($x_{n-1} = 1$) is $\frac{1}{2-n}(1, \dots, 1)$. -/
theorem remark_pointAtInfinity_orbit {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n),
      permAct n σ (pointAtInfinityVec n) = affineInfinityPointVec n ∧
      (1 / (2 - (n : ℂ))) • affineInfinityPointVec n = line1Affine n (1 / (2 - (n : ℂ))) := by
  let i0 : Fin n := ⟨n - 2, by omega⟩; let i1 : Fin n := ⟨n - 1, by omega⟩
  have hne : (2 - (n : ℂ)) ≠ 0 := fun h ↦
    natCast_sub_ne_zero (by omega : 2 < n) (by linear_combination -h)
  refine ⟨Equiv.swap i0 i1, ?_, ?_⟩
  · ext j; rw [permAct_apply, Equiv.symm_swap]
    simp only [pointAtInfinityVec_apply, affineInfinityPointVec_apply]
    by_cases hj0 : j = i0
    · rw [hj0, Equiv.swap_apply_left]; simp [i0, i1, Nat.ne_of_gt (show n - 2 < n - 1 by omega)]
    · by_cases hj1 : j = i1
      · rw [hj1, Equiv.swap_apply_right]; simp [i0, i1, Nat.ne_of_gt (show n - 2 < n - 1 by omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        simp [show j.1 ≠ n - 2 from fun h ↦ hj0 (Fin.ext h),
          show j.1 ≠ n - 1 from fun h ↦ hj1 (Fin.ext h)]
  · ext j; simp only [Pi.smul_apply, affineInfinityPointVec_apply, line1Affine_apply, smul_eq_mul]
    split_ifs <;> field_simp [hne]; ring

/-! ### 3. Jacobian equivariance, invariance of $\mathcal{L}^1_\perp$, and eigenspace theorem -/

private lemma permAct_single {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permAct m σ (Pi.single i (1 : ℂ)) = Pi.single (σ i) 1 := by
  ext k; simp only [permAct_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Euler's homogeneous derivative identity $r f(x) = f'(x) x$ (`beyond.tex:128-133`). -/
theorem euler_homogeneous_fderiv {m r : ℕ} {f : (Fin m → ℂ) → (Fin m → ℂ)}
    {x : Fin m → ℂ} (hf : DifferentiableAt ℂ f x) (hhom : ∀ t : ℂ, f (t • x) = t ^ r • f x) :
    (r : ℂ) • f x = fderiv ℂ f x x := by
  have h1 : HasDerivAt (fun t : ℂ ↦ f (t • x)) (fderiv ℂ f x x) 1 := by
    have hf1 : HasFDerivAt f (fderiv ℂ f x) ((1 : ℂ) • x) := by simpa using hf.hasFDerivAt
    simpa [Function.comp_def] using
      (hf1.comp (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).smul_const x).hasFDerivAt).hasDerivAt
  have h2 : HasDerivAt (fun t : ℂ ↦ t ^ r • f x) ((r : ℂ) • f x) 1 := by
    simpa using (hasDerivAt_pow r (1 : ℂ)).smul_const (f x)
  rw [show (fun t : ℂ ↦ f (t • x)) = (fun t : ℂ ↦ t ^ r • f x) from funext hhom] at h1
  exact (h1.unique h2).symm

/-- Jacobian equivariance (Lemma 5.1, `beyond.tex:99-150`): $f'(T a) \circ T = T \circ f'(a)$
when
$f \circ T = T \circ f$. -/
theorem lemma_fderiv_equivariant {m : ℕ} {f : (Fin m → ℂ) → (Fin m → ℂ)}
    (T : Matrix (Fin m) (Fin m) ℂ) {a : Fin m → ℂ}
    (hf : DifferentiableAt ℂ f a) (hfTa : DifferentiableAt ℂ f (T.mulVec a))
    (hcomm : ∀ x, f (T.mulVec x) = T.mulVec (f x)) :
    fderiv ℂ f (T.mulVec a) ∘ₗ T.mulVecLin = T.mulVecLin ∘ₗ fderiv ℂ f a ∧
      (T.mulVec a = a → fderiv ℂ f a ∘ₗ T.mulVecLin = T.mulVecLin ∘ₗ fderiv ℂ f a) := by
  let Tclm : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := T.mulVecLin.toContinuousLinearMap
  have hmain : fderiv ℂ f (T.mulVec a) ∘ₗ T.mulVecLin = T.mulVecLin ∘ₗ fderiv ℂ f a := by
    have hL : HasFDerivAt (fun x ↦ f (Tclm x)) ((fderiv ℂ f (T.mulVec a)).comp Tclm) a :=
      hfTa.hasFDerivAt.comp a Tclm.hasFDerivAt
    have hR : HasFDerivAt (fun x ↦ Tclm (f x)) (Tclm.comp (fderiv ℂ f a)) a :=
      Tclm.hasFDerivAt.comp a hf.hasFDerivAt
    rw [show (fun x ↦ f (Tclm x)) = (fun x ↦ Tclm (f x)) from funext hcomm] at hL
    exact LinearMap.ext fun v ↦ congr_arg (fun L ↦ L v) (hL.unique hR)
  exact ⟨hmain, fun hfix ↦ by simpa [hfix] using hmain⟩

/-- Invariance of $\mathcal{L}^1_\perp$ under $\mathcal{S}_m$-equivariant linear maps
(Lemma 5.2, `beyond.tex:152-183`). -/
theorem lemma_line1Perp_invariant {m : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hcomm : ∀ σ : Equiv.Perm (Fin m), T ∘ₗ permAct m σ = permAct m σ ∘ₗ T)
    {v : Fin m → ℂ} (hv : v ∈ line1Perp (m + 2)) :
    T v ∈ line1Perp (m + 2) := by
  rw [mem_line1Perp_iff] at hv ⊢
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  let e : Fin m → (Fin m → ℂ) := fun i ↦ Pi.single i 1
  let i0 : Fin m := ⟨0, hm⟩; let u : Fin m → (Fin m → ℂ) := fun i ↦ e i - e i0
  have hv_decomp : v = ∑ i : Fin m, v i • u i := by
    ext k; simp only [u, e, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hk0 : k = i0
    · rw [hk0]; simp only [↓reduceIte]; exact (sub_eq_self.mpr hv).symm
    · simp [hk0]
  have hu_sum : ∀ i : Fin m, ∑ j : Fin m, T (u i) j = 0 := fun i ↦ by
    let τ : Equiv.Perm (Fin m) := Equiv.swap i i0
    have hτu : permAct m τ (u i) = -u i := by
      simp only [u, e, map_sub, permAct_single, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        neg_sub]
    have hTτ : permAct m τ (T (u i)) = -T (u i) := by
      have hc := LinearMap.congr_fun (hcomm τ) (u i)
      simp only [LinearMap.comp_apply, hτu, map_neg] at hc; exact hc.symm
    have hsum_eq : -∑ x, T (u i) x = ∑ x, T (u i) x := by
      simpa [← permAct_apply, hTτ, Finset.sum_neg_distrib] using Equiv.sum_comp τ.symm (T (u i))
    have htwo : (∑ j, T (u i) j) * 2 = 0 := by linear_combination -hsum_eq
    exact (mul_eq_zero.mp htwo).resolve_right (by norm_num)
  rw [hv_decomp, map_sum]
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hu_sum i)

/-- Single-eigenspace theorem (Proposition 5.1, `beyond.tex:185-206`): for $n \ge 5$, any
$\mathcal{S}_{n-2}$-equivariant linear map $L$ on $\mathbb{C}^{n-2}$ acts as a scalar on
$\mathcal{L}^1_\perp$ (and has $\mathcal{L}^1_\perp$ as that exact eigenspace when non-scalar). -/
theorem prop_psiDeriv_eigenspace {n : ℕ} (hn : 5 ≤ n)
    (L : (Fin (n - 2) → ℂ) →ₗ[ℂ] (Fin (n - 2) → ℂ))
    (hcomm : ∀ σ : Equiv.Perm (Fin (n - 2)), L ∘ₗ permAct (n - 2) σ = permAct (n - 2) σ ∘ₗ L) :
    ∃ lam : ℂ, (∀ v ∈ line1Perp n, L v = lam • v) ∧
      ((∀ c : ℂ, L ≠ c • LinearMap.id) → ∀ v, L v = lam • v ↔ v ∈ line1Perp n) := by
  let e : Fin (n - 2) → (Fin (n - 2) → ℂ) := fun i ↦ Pi.single i 1
  let i0 : Fin (n - 2) := ⟨0, by omega⟩; let i1 : Fin (n - 2) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have he_perm : ∀ i j : Fin (n - 2), permAct (n - 2) (Equiv.swap i j) (e i) = e j :=
    fun i j ↦ by simp only [e, permAct_single, Equiv.swap_apply_left]
  have hconst_off : ∀ j : Fin (n - 2), j ≠ i0 → L (e i0) j = L (e i0) i1 := fun j hj ↦ by
    by_cases hj1 : j = i1; · rw [hj1]
    have hfix : permAct (n - 2) (Equiv.swap i1 j) (e i0) = e i0 := by
      simp only [e, permAct_single, Equiv.swap_apply_of_ne_of_ne hi01 (Ne.symm hj)]
    have hLσ := LinearMap.congr_fun (hcomm (Equiv.swap i1 j)) (e i0)
    rw [LinearMap.comp_apply, hfix, LinearMap.comp_apply] at hLσ
    simpa [permAct_apply, Equiv.symm_swap, Equiv.swap_apply_right] using congr_fun hLσ j
  let a : ℂ := L (e i0) i0; let b : ℂ := L (e i0) i1; let oneVec : Fin (n - 2) → ℂ := fun _ ↦ 1
  have hLei : ∀ i : Fin (n - 2), L (e i) = (a - b) • e i + b • oneVec := by
    have hLe0 : L (e i0) = (a - b) • e i0 + b • oneVec := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, oneVec]
      by_cases hk : k = i0; · subst hk; simp only [↓reduceIte, mul_one]; ring
      · simp only [hk, ↓reduceIte, mul_zero, zero_add, mul_one]; exact hconst_off k hk
    intro i; have hsw := LinearMap.congr_fun (hcomm (Equiv.swap i0 i)) (e i0)
    rw [LinearMap.comp_apply, he_perm i0 i, LinearMap.comp_apply] at hsw
    rw [hsw, hLe0, map_add, map_smul, map_smul, he_perm i0 i]; exact congrArg _ rfl
  have hLv : ∀ v : Fin (n - 2) → ℂ,
      L v = (a - b) • v + ((∑ i : Fin (n - 2), v i) * b) • oneVec := fun v ↦ by
    conv_lhs => rw [show v = ∑ i : Fin (n - 2), v i • e i by ext k; simp [e, Pi.single_apply]]
    rw [map_sum]; simp only [map_smul, hLei, smul_add, Finset.sum_add_distrib, smul_smul]
    congr 1; · ext k; simp [e, Pi.single_apply, mul_comm]
    · ext k; simp [oneVec, Finset.sum_mul]
  refine ⟨a - b, fun v hv ↦ by rw [mem_line1Perp_iff] at hv; rw [hLv v, hv]; simp, ?_⟩
  intro hnot_scalar v; constructor
  · intro hL
    have hb_ne : b ≠ 0 := fun hb0 ↦ hnot_scalar (a - b)
      (LinearMap.ext fun w ↦ by rw [LinearMap.smul_apply, LinearMap.id_apply, hLv w, hb0]; simp)
    rw [hLv v] at hL
    have h0 := congr_fun (by simpa using congr_arg (fun u ↦ u - (a - b) • v) hL :
      ((∑ i : Fin (n - 2), v i) * b) • oneVec = 0) i0
    simp only [Pi.smul_apply, smul_eq_mul, oneVec, mul_one, Pi.zero_apply, mul_eq_zero] at h0
    exact h0.resolve_right hb_ne
  · intro hv; rw [mem_line1Perp_iff] at hv; rw [hLv v, hv]; simp

/-! ### 4. General 4-map family $g_\alpha$, unique critical choice, and off-line criticality -/

/-- Power-sum invariant $F_k(x) = \sum_{i=1}^n x_i^k$ (`beyond.tex:90, 310`). -/
def powerSum (n k : ℕ) (x : Fin n → ℂ) : ℂ := ∑ i, x i ^ k

theorem powerSum_def (n k : ℕ) : powerSum n k = fun x ↦ ∑ i, x i ^ k := by ext x; simp [powerSum]

@[simp]
theorem powerSum_apply (n k : ℕ) (x : Fin n → ℂ) :
    powerSum n k x = ∑ i, x i ^ k := by simp [powerSum]

/-- Basic $\mathcal{S}_n$-equivariant map $(f_k)_\ell(x) = F_k(x) - n x_\ell^k$
(Equation (5.11), `beyond.tex:315-318`). -/
def basicEquivariant (n k : ℕ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  powerSum n k x - (n : ℂ) * x i ^ k

theorem basicEquivariant_def (n k : ℕ) :
    basicEquivariant n k = fun x i ↦ powerSum n k x - (n : ℂ) * x i ^ k := by
  ext x i; simp [basicEquivariant]

@[simp]
theorem basicEquivariant_apply (n k : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    basicEquivariant n k x i = powerSum n k x - (n : ℂ) * x i ^ k := by simp [basicEquivariant]

/-- Three-parameter family $g_\alpha = \alpha_1 f_4 + \alpha_2 F_2 f_2 + \alpha_3 F_3 f_1$
(`beyond.tex:88`). -/
def fourMapFamily (n : ℕ) (α₁ α₂ α₃ : ℂ) (x : Fin n → ℂ) : Fin n → ℂ :=
  α₁ • basicEquivariant n 4 x + α₂ • (powerSum n 2 x • basicEquivariant n 2 x) +
    α₃ • (powerSum n 3 x • basicEquivariant n 1 x)

theorem fourMapFamily_def (n : ℕ) (α₁ α₂ α₃ : ℂ) :
    fourMapFamily n α₁ α₂ α₃ = fun x ↦
      α₁ • basicEquivariant n 4 x + α₂ • (powerSum n 2 x • basicEquivariant n 2 x) +
      α₃ • (powerSum n 3 x • basicEquivariant n 1 x) := by ext x; simp [fourMapFamily]

@[simp]
theorem fourMapFamily_apply (n : ℕ) (α₁ α₂ α₃ : ℂ) (x : Fin n → ℂ) (i : Fin n) :
    fourMapFamily n α₁ α₂ α₃ x i =
      α₁ * (powerSum n 4 x - (n : ℂ) * x i ^ 4) +
      α₂ * powerSum n 2 x * (powerSum n 2 x - (n : ℂ) * x i ^ 2) +
      α₃ * powerSum n 3 x * (powerSum n 1 x - (n : ℂ) * x i ^ 1) := by
  simp [fourMapFamily, mul_assoc]

/-- Critical parameter $\alpha_1 = \frac{1}{(n-4)n^3}$ (Equation (5.15), `beyond.tex:411`). -/
def alpha1Crit (n : ℕ) : ℂ := 1 / (((n : ℂ) - 4) * (n : ℂ) ^ 3)

/-- Critical parameter $\alpha_2 = \frac{-6}{(n-4)(n-1)n^4}$
(Equation (5.15), `beyond.tex:412`). -/
def alpha2Crit (n : ℕ) : ℂ := -6 / (((n : ℂ) - 4) * ((n : ℂ) - 1) * (n : ℂ) ^ 4)

/-- Critical parameter $\alpha_3 = \frac{-8}{(n-4)(n-2)(n-1)n^4}$
(Equation (5.15), `beyond.tex:413`). -/
def alpha3Crit (n : ℕ) : ℂ :=
  -8 / (((n : ℂ) - 4) * ((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) ^ 4)

/-- The unique normalized critical $4$-map $g = g_\alpha$ (`beyond.tex:408-414`). -/
def fourMapCrit (n : ℕ) : (Fin n → ℂ) → (Fin n → ℂ) :=
  fourMapFamily n (alpha1Crit n) (alpha2Crit n) (alpha3Crit n)

theorem fourMapCrit_def (n : ℕ) :
    fourMapCrit n = fourMapFamily n (alpha1Crit n) (alpha2Crit n) (alpha3Crit n) := by
  simp [fourMapCrit]

/-- Representative $n$-point $[1, \dots, 1, 1-n]$ on $\mathcal{L}^1$ (`beyond.tex:307, 365`). -/
def nPointVec (n : ℕ) : Fin n → ℂ := fun i ↦ if i.1 = n - 1 then 1 - (n : ℂ) else 1

@[simp]
theorem nPointVec_apply (n : ℕ) (i : Fin n) :
    nPointVec n i = if i.1 = n - 1 then 1 - (n : ℂ) else 1 := by simp [nPointVec]

theorem fourMapFamily_permAct (n : ℕ) (α₁ α₂ α₃ : ℂ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    fourMapFamily n α₁ α₂ α₃ (permAct n σ x) = permAct n σ (fourMapFamily n α₁ α₂ α₃ x) := by
  have hF : ∀ k, powerSum n k (permAct n σ x) = powerSum n k x := fun k ↦ by
    simpa [powerSum_apply, permAct_apply] using Equiv.sum_comp σ.symm (fun i ↦ x i ^ k)
  ext i; simp only [fourMapFamily_apply, permAct_apply, hF]

theorem fourMapFamily_mem_traceZeroHyperplane (n : ℕ) (α₁ α₂ α₃ : ℂ) (x : Fin n → ℂ) :
    fourMapFamily n α₁ α₂ α₃ x ∈ traceZeroHyperplane n := by
  have hbasic : ∀ k, ∑ i : Fin n, basicEquivariant n k x i = 0 := fun k ↦ by
    simp [basicEquivariant_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [mem_traceZeroHyperplane_iff]
  simp only [fourMapFamily, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hbasic 4, hbasic 2, hbasic 1]; ring

theorem fourMapFamily_homog (n : ℕ) (α₁ α₂ α₃ t : ℂ) (x : Fin n → ℂ) :
    fourMapFamily n α₁ α₂ α₃ (t • x) = t ^ 4 • fourMapFamily n α₁ α₂ α₃ x := by
  have hF : ∀ k, powerSum n k (t • x) = t ^ k * powerSum n k x := fun k ↦ by
    simp [powerSum_apply, mul_pow, Finset.mul_sum]
  ext i; simp only [fourMapFamily_apply, Pi.smul_apply, smul_eq_mul, hF, mul_pow, pow_one]; ring

private lemma hasFDerivAt_powerSum (n k : ℕ) (p : Fin n → ℂ) :
    HasFDerivAt (powerSum n k)
      (∑ j : Fin n, ((k : ℂ) * p j ^ (k - 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j) p := by
  have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (x := p) fun j _ ↦ by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt (x := p)).pow k
  simpa [powerSum_def] using h

theorem fourMapFamily_differentiableAt (n : ℕ) (α₁ α₂ α₃ : ℂ) (p : Fin n → ℂ) :
    DifferentiableAt ℂ (fourMapFamily n α₁ α₂ α₃) p := by
  rw [differentiableAt_pi]; intro i
  have hF : ∀ k, DifferentiableAt ℂ (powerSum n k) p :=
    fun k ↦ (hasFDerivAt_powerSum n k p).differentiableAt
  have hb : ∀ k, DifferentiableAt ℂ (fun x ↦ basicEquivariant n k x i) p := fun k ↦ by
    simp only [basicEquivariant_apply]
    exact (hF k).sub (((differentiableAt_pi.mp differentiableAt_id i).pow k).const_mul (n : ℂ))
  simp only [fourMapFamily, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((hb 4).const_mul α₁).add (((hF 2).mul (hb 2)).const_mul α₂)).add
    (((hF 3).mul (hb 1)).const_mul α₃)

private lemma fderiv_fourMapFamily_apply (n : ℕ) (α₁ α₂ α₃ : ℂ) (p w : Fin n → ℂ) (i : Fin n) :
    fderiv ℂ (fourMapFamily n α₁ α₂ α₃) p w i =
      α₁ * (4 * (∑ j, p j ^ 3 * w j) - 4 * (n : ℂ) * p i ^ 3 * w i) +
      α₂ * ((2 * (∑ j, p j * w j)) * (powerSum n 2 p - (n : ℂ) * p i ^ 2) +
        powerSum n 2 p * (2 * (∑ j, p j * w j) - 2 * (n : ℂ) * p i * w i)) +
      α₃ * ((3 * (∑ j, p j ^ 2 * w j)) * (powerSum n 1 p - (n : ℂ) * p i) +
        powerSum n 3 p * ((∑ j, w j) - (n : ℂ) * w i)) := by
  have hdF : ∀ k, DifferentiableAt ℂ (powerSum n k) p :=
    fun k ↦ (hasFDerivAt_powerSum n k p).differentiableAt
  have hfF : ∀ k : ℕ, fderiv ℂ (powerSum n k) p w = (k : ℂ) * ∑ j, p j ^ (k - 1) * w j :=
    fun k ↦ by
      rw [(hasFDerivAt_powerSum n k p).fderiv, Finset.mul_sum]
      simp [sum_apply, smul_apply, smul_eq_mul, mul_assoc]
  have hdpow : ∀ k : ℕ, DifferentiableAt ℂ (fun x : Fin n → ℂ ↦ x i ^ k) p :=
    fun k ↦ (differentiableAt_pi.mp differentiableAt_id i).pow k
  have hfpow : ∀ k : ℕ, fderiv ℂ (fun x : Fin n → ℂ ↦ x i ^ k) p w =
      (k : ℂ) * p i ^ (k - 1) * w i := fun k ↦ by
    have hp := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt
      (x := p)).pow k).fderiv
    change fderiv ℂ (fun x : Fin n → ℂ ↦ x i ^ k) p = _ at hp; rw [hp]; simp [smul_eq_mul]
  have hdb : ∀ k : ℕ, DifferentiableAt ℂ (fun x ↦ basicEquivariant n k x i) p := fun k ↦ by
    simp only [basicEquivariant_apply]; exact (hdF k).sub ((hdpow k).const_mul (n : ℂ))
  have hfb : ∀ k : ℕ, fderiv ℂ (fun x ↦ basicEquivariant n k x i) p w =
      (k : ℂ) * (∑ j, p j ^ (k - 1) * w j) - (n : ℂ) * ((k : ℂ) * p i ^ (k - 1) * w i) :=
    fun k ↦ by
      rw [show (fun x ↦ basicEquivariant n k x i) = fun x ↦ powerSum n k x - (n : ℂ) * x i ^ k
          from funext fun x ↦ basicEquivariant_apply n k x i,
        fderiv_fun_sub (hdF k) ((hdpow k).const_mul (n : ℂ)), fderiv_const_mul (hdpow k) (n : ℂ)]
      simp only [sub_apply, smul_apply, smul_eq_mul, hfF k, hfpow k]
  rw [show fderiv ℂ (fourMapFamily n α₁ α₂ α₃) p w i =
      fderiv ℂ (fun x ↦ fourMapFamily n α₁ α₂ α₃ x i) p w from by
    have hpi := fderiv_pi (𝕜 := ℂ) (φ := fun j x ↦ fourMapFamily n α₁ α₂ α₃ x j) (x := p)
      (fun j ↦ (differentiableAt_pi.mp (fourMapFamily_differentiableAt n α₁ α₂ α₃ p)) j)
    change (fderiv ℂ (fun x j ↦ fourMapFamily n α₁ α₂ α₃ x j) p w) i = _; rw [hpi]; rfl]
  let t1 : (Fin n → ℂ) → ℂ := fun x ↦ α₁ * basicEquivariant n 4 x i
  let t2 : (Fin n → ℂ) → ℂ := fun x ↦ α₂ * (powerSum n 2 x * basicEquivariant n 2 x i)
  let t3 : (Fin n → ℂ) → ℂ := fun x ↦ α₃ * (powerSum n 3 x * basicEquivariant n 1 x i)
  have ht1 : DifferentiableAt ℂ t1 p := (hdb 4).const_mul α₁
  have ht2 : DifferentiableAt ℂ t2 p := ((hdF 2).mul (hdb 2)).const_mul α₂
  have ht3 : DifferentiableAt ℂ t3 p := ((hdF 3).mul (hdb 1)).const_mul α₃
  have hfn : (fun x ↦ fourMapFamily n α₁ α₂ α₃ x i) = t1 + t2 + t3 :=
    funext fun x ↦ by simp [fourMapFamily, t1, t2, t3]
  have hm2 := fderiv_const_mul ((hdF 2).mul (hdb 2)) α₂
  have hm3 := fderiv_const_mul ((hdF 3).mul (hdb 1)) α₃
  have hmul2 := fderiv_mul (hdF 2) (hdb 2); have hmul3 := fderiv_mul (hdF 3) (hdb 1)
  dsimp only [Pi.mul_apply] at hm2 hm3 hmul2 hmul3
  rw [hfn, fderiv_add (ht1.add ht2) ht3, fderiv_add ht1 ht2]
  dsimp only [t1, t2, t3]
  rw [fderiv_const_mul (hdb 4) α₁, hm2, hm3, hmul2, hmul3]
  simp only [add_apply, smul_apply, smul_eq_mul, hfF, hfb]
  simp only [basicEquivariant_apply]; norm_num; ring

private lemma powerSum_nPointVec {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    powerSum n k (nPointVec n) = ((n : ℂ) - 1) + (1 - (n : ℂ)) ^ k := by
  rw [powerSum_apply, sum_fin_last hn]
  have h1 : nPointVec n ⟨n - 1, by omega⟩ = 1 - (n : ℂ) := by simp
  have hsub : ∑ j : Fin (n - 1), nPointVec n ⟨j.1, by omega⟩ ^ k = ∑ _j : Fin (n - 1), (1 : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Nat.ne_of_lt j.2]
  rw [h1, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]; ring

private lemma powerSum_L1Lift {n : ℕ} (hn : 3 ≤ n) (x y : ℂ) (k : ℕ) :
    powerSum n k (L1Lift n x y) =
      ((n : ℂ) - 2) * (x + y) ^ k + ((1 - (n : ℂ)) * x + y) ^ k + (x + (1 - (n : ℂ)) * y) ^ k := by
  have hn2 : 2 ≤ n := by omega
  rw [powerSum_apply, sum_fin_last2 hn2]
  have h1 : L1Lift n x y ⟨n - 2, by omega⟩ = (1 - (n : ℂ)) * x + y := by simp
  have h2 : L1Lift n x y ⟨n - 1, by omega⟩ = x + (1 - (n : ℂ)) * y := by
    simp [Nat.ne_of_gt (show n - 2 < n - 1 by omega)]
  have hsub : ∑ j : Fin (n - 2), L1Lift n x y ⟨j.1, by omega⟩ ^ k =
      ∑ _j : Fin (n - 2), (x + y) ^ k :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp [Nat.ne_of_lt j.2, Nat.ne_of_lt (show j.1 < n - 1 by omega)]
  rw [h1, h2, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn2, Nat.cast_ofNat]; ring

/-- Proposition 5.2 (`beyond.tex:211-415`): for $n \ge 5$, `fourMapCrit n` is
$\mathcal{S}_n$-equivariant, preserves $\mathcal{H}^{n-1}$, fixes `nPointVec n`, is critical in
every projective tangent direction $\{w \in \mathcal{H}^{n-1} \mid w_{n-1} = 0\}$ at `nPointVec n`,
and vanishes along all off-line directions on `L1Lift n x y` for all $x, y \in \mathbb{C}$. -/
theorem prop_g4Crit {n : ℕ} (hn : 5 ≤ n) :
    (∀ σ : Equiv.Perm (Fin n), ∀ x,
      fourMapCrit n (permAct n σ x) = permAct n σ (fourMapCrit n x)) ∧
    (∀ x ∈ traceZeroHyperplane n, fourMapCrit n x ∈ traceZeroHyperplane n) ∧
    fourMapCrit n (nPointVec n) = nPointVec n ∧
    (∀ w ∈ traceZeroHyperplane n, w ⟨n - 1, by omega⟩ = 0 →
      fderiv ℂ (fourMapCrit n) (nPointVec n) w = 0) ∧
    (∀ x y : ℂ, ∀ w : Fin n → ℂ, (∑ k : Fin (n - 2), w ⟨k.1, by omega⟩) = 0 →
      w ⟨n - 2, by omega⟩ = 0 → w ⟨n - 1, by omega⟩ = 0 →
      fderiv ℂ (fourMapCrit n) (L1Lift n x y) w = 0) := by
  obtain ⟨hn0, hn1, hn2, hn4⟩ := hn_ne_zeros hn
  refine ⟨fourMapFamily_permAct n _ _ _,
    fun x _ ↦ fourMapFamily_mem_traceZeroHyperplane n _ _ _ x, ?_, ?_, ?_⟩
  · ext i; simp only [fourMapCrit, fourMapFamily_apply, powerSum_nPointVec (by omega : 1 ≤ n),
      alpha1Crit, alpha2Crit, alpha3Crit, nPointVec_apply]
    split_ifs <;> field_simp [hn0, hn1, hn2, hn4] <;> ring
  · intro w hw hw_last
    rw [mem_traceZeroHyperplane_iff, sum_fin_last (by omega : 1 ≤ n)] at hw
    have hw_sum : ∀ k : ℕ, ∑ j : Fin n, nPointVec n j ^ k * w j = 0 := fun k ↦ by
      rw [sum_fin_last (by omega : 1 ≤ n), hw_last, mul_zero, zero_add]
      have hsub : ∑ j : Fin (n - 1), nPointVec n ⟨j.1, by omega⟩ ^ k * w ⟨j.1, by omega⟩ =
          ∑ j : Fin (n - 1), w ⟨j.1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Nat.ne_of_lt j.2]
      rw [hsub]; linear_combination hw - hw_last
    ext i; simp only [fourMapCrit, fderiv_fourMapFamily_apply, Pi.zero_apply]
    rw [show ∑ j, nPointVec n j * w j = 0 by simpa only [pow_one] using hw_sum 1,
      hw_sum 2, hw_sum 3, show ∑ j, w j = 0 by simpa only [pow_zero, one_mul] using hw_sum 0]
    simp only [powerSum_nPointVec (by omega : 1 ≤ n), alpha1Crit, alpha2Crit, alpha3Crit,
      nPointVec_apply]
    split_ifs with hi
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi, hw_last]; ring
    · field_simp [hn0, hn1, hn2, hn4]; ring
  · intro x y w hw_lt hw_n2 hw_n1
    have hw_sum : ∀ k : ℕ, ∑ j : Fin n, L1Lift n x y j ^ k * w j = 0 := fun k ↦ by
      rw [sum_fin_last2 (by omega : 2 ≤ n), hw_n1, hw_n2, mul_zero, mul_zero, zero_add, zero_add]
      have hsub : ∑ j : Fin (n - 2), L1Lift n x y ⟨j.1, by omega⟩ ^ k * w ⟨j.1, by omega⟩ =
          (x + y) ^ k * ∑ j : Fin (n - 2), w ⟨j.1, by omega⟩ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp [Nat.ne_of_lt j.2, Nat.ne_of_lt (show j.1 < n - 1 by omega)]
      rw [hsub, hw_lt, mul_zero]
    ext i; simp only [fourMapCrit, fderiv_fourMapFamily_apply, Pi.zero_apply]
    rw [show ∑ j, L1Lift n x y j * w j = 0 by simpa only [pow_one] using hw_sum 1,
      hw_sum 2, hw_sum 3, show ∑ j, w j = 0 by simpa only [pow_zero, one_mul] using hw_sum 0]
    simp only [powerSum_L1Lift (by omega : 3 ≤ n), alpha1Crit, alpha2Crit, alpha3Crit]
    by_cases hi2 : i.1 = n - 2
    · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext hi2, hw_n2]; ring
    · by_cases hi1 : i.1 = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi1, hw_n1]; ring
      · simp only [L1Lift_apply, hi2, hi1, ↓reduceIte]; field_simp [hn0, hn1, hn2, hn4]; ring

/-- Uniqueness of the normalized critical parameters (Equations (5.12)–(5.14),
`beyond.tex:365-414`) for $n \ge 5$, derived directly from normalization at `nPointVec n`,
criticality at `nPointVec n`, and off-line criticality along `L1Lift`. -/
theorem fourMapCrit_params_unique {n : ℕ} (hn : 5 ≤ n) (α₁ α₂ α₃ : ℂ)
    (hnorm : fourMapFamily n α₁ α₂ α₃ (nPointVec n) ⟨0, by omega⟩ = 1)
    (hPn : ∀ w ∈ traceZeroHyperplane n, w ⟨n - 1, by omega⟩ = 0 →
      fderiv ℂ (fourMapFamily n α₁ α₂ α₃) (nPointVec n) w = 0)
    (hL1 : ∀ x y : ℂ, ∀ w : Fin n → ℂ, (∑ k : Fin (n - 2), w ⟨k.1, by omega⟩) = 0 →
      w ⟨n - 2, by omega⟩ = 0 → w ⟨n - 1, by omega⟩ = 0 →
      fderiv ℂ (fourMapFamily n α₁ α₂ α₃) (L1Lift n x y) w = 0) :
    α₁ = alpha1Crit n ∧ α₂ = alpha2Crit n ∧ α₃ = alpha3Crit n := by
  obtain ⟨hn0, hn1, hn2, hn4⟩ := hn_ne_zeros hn
  let v : Fin n → ℂ := fun j ↦ if j.1 = 0 then 1 else if j.1 = 1 then -1 else 0
  have hv_sum : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j * v j = f ⟨0, by omega⟩ - f ⟨1, by omega⟩ :=
    fun f ↦ by
      rw [sum_fin_first (by omega : 1 ≤ n), sum_fin_first (by omega : 1 ≤ n - 1)]
      have h0 : ∑ k : Fin (n - 1 - 1), f ⟨k.1 + 1 + 1, by omega⟩ * v ⟨k.1 + 1 + 1, by omega⟩ =
          0 := Finset.sum_eq_zero fun k _ ↦ by simp [v]
      rw [h0]; simp [v, sub_eq_add_neg]
  have hv_lt : ∑ k : Fin (n - 2), v ⟨k.1, by omega⟩ = 0 := by
    rw [sum_fin_first (by omega : 1 ≤ n - 2), sum_fin_first (by omega : 1 ≤ n - 2 - 1)]
    have h0 : ∑ k : Fin (n - 2 - 1 - 1), v ⟨k.1 + 1 + 1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [v]
    rw [h0]; simp [v]
  have heq1 : fderiv ℂ (fourMapFamily n α₁ α₂ α₃) (nPointVec n) v ⟨0, by omega⟩ = 0 :=
    congrFun (hPn v (by rw [mem_traceZeroHyperplane_iff]; simpa using hv_sum (fun _ ↦ 1))
      (by simp [v, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega])) ⟨0, by omega⟩
  have heq2 : fderiv ℂ (fourMapFamily n α₁ α₂ α₃) (L1Lift n 1 1) v ⟨0, by omega⟩ = 0 :=
    congrFun (hL1 1 1 v hv_lt (by simp [v, show n - 2 ≠ 0 by omega, show n - 2 ≠ 1 by omega])
      (by simp [v, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega])) ⟨0, by omega⟩
  have hsumP : ∀ k : ℕ, ∑ j : Fin n, nPointVec n j ^ k * v j = 0 := fun k ↦ by
    rw [hv_sum]; simp [show (0 : ℕ) ≠ n - 1 by omega, show (1 : ℕ) ≠ n - 1 by omega]
  have hsumL : ∀ k : ℕ, ∑ j : Fin n, L1Lift n 1 1 j ^ k * v j = 0 := fun k ↦ by
    rw [hv_sum]; simp [show (0 : ℕ) ≠ n - 2 by omega, show (0 : ℕ) ≠ n - 1 by omega,
      show (1 : ℕ) ≠ n - 2 by omega, show (1 : ℕ) ≠ n - 1 by omega]
  rw [fderiv_fourMapFamily_apply, show ∑ j, nPointVec n j * v j = 0 by simpa using hsumP 1,
    hsumP 2, hsumP 3, show ∑ j, v j = 0 by simpa using hsumP 0,
    powerSum_nPointVec (by omega : 1 ≤ n), powerSum_nPointVec (by omega : 1 ≤ n),
    powerSum_nPointVec (by omega : 1 ≤ n)] at heq1
  rw [fderiv_fourMapFamily_apply, show ∑ j, L1Lift n 1 1 j * v j = 0 by simpa using hsumL 1,
    hsumL 2, hsumL 3, show ∑ j, v j = 0 by simpa using hsumL 0,
    powerSum_L1Lift (by omega : 3 ≤ n), powerSum_L1Lift (by omega : 3 ≤ n),
    powerSum_L1Lift (by omega : 3 ≤ n)] at heq2
  simp only [nPointVec_apply, L1Lift_apply, v, ↓reduceIte, show (0 : ℕ) ≠ n - 2 by omega,
    show (0 : ℕ) ≠ n - 1 by omega] at heq1 heq2
  simp only [fourMapFamily_apply, powerSum_nPointVec (by omega : 1 ≤ n), nPointVec_apply,
    show (0 : ℕ) ≠ n - 1 by omega, ↓reduceIte] at hnorm
  have hPn' : -4 * α₁ - 2 * ((n : ℂ) - 1) * (n : ℂ) * α₂ +
      ((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) * α₃ = 0 :=
    (mul_eq_zero.mp (by linear_combination heq1 : (n : ℂ) * (-4 * α₁ -
      2 * ((n : ℂ) - 1) * (n : ℂ) * α₂ + ((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) * α₃) =
      0)).resolve_left hn0
  have hL1' : -16 * α₁ - 4 * (n : ℂ) * ((n : ℂ) - 2) * α₂ +
      (n : ℂ) * ((n : ℂ) - 2) * ((n : ℂ) - 4) * α₃ = 0 :=
    (mul_eq_zero.mp (by linear_combination heq2 : 2 * (n : ℂ) * (-16 * α₁ -
      4 * (n : ℂ) * ((n : ℂ) - 2) * α₂ + (n : ℂ) * ((n : ℂ) - 2) * ((n : ℂ) - 4) * α₃) =
      0)).resolve_left (mul_ne_zero two_ne_zero hn0)
  have ha2 : 4 * α₂ = 3 * ((n : ℂ) - 2) * α₃ := by
    have hfac : -(n : ℂ) ^ 2 * (4 * α₂ - 3 * ((n : ℂ) - 2) * α₃) = 0 := by
      linear_combination 4 * hPn' - hL1'
    linear_combination (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hn0))
  have ha1 : 8 * α₁ = -((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) * α₃ := by
    linear_combination -2 * hPn' - (n : ℂ) * ((n : ℂ) - 1) * ha2
  have ha3 : α₃ = alpha3Crit n := by
    simp only [alpha3Crit]; field_simp [hn0, hn1, hn2, hn4]
    linear_combination -8 * hnorm +
      ((n : ℂ) - 2) * (n : ℂ) * ((n : ℂ) ^ 2 - 2 * (n : ℂ) + 2) * ha1 +
      2 * ((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) ^ 2 * ha2
  rw [ha3] at ha1 ha2; refine ⟨?_, ?_, ha3⟩
  · simp only [alpha1Crit, alpha3Crit] at ha1 ⊢; field_simp [hn0, hn1, hn2, hn4] at ha1 ⊢
    linear_combination ha1
  · simp only [alpha2Crit]
    have ha2' : 4 * α₂ = 3 * ((n : ℂ) - 2) * (-8 / (((n : ℂ) - 4) * ((n : ℂ) - 2) *
        ((n : ℂ) - 1) * (n : ℂ) ^ 4)) := by simpa [alpha3Crit] using ha2
    have hfac : ((n : ℂ) - 2) *
        (4 * α₂ * ((n : ℂ) - 4) * ((n : ℂ) - 1) * (n : ℂ) ^ 4 + 24) = 0 := by
      have hmul : 4 * α₂ * (((n : ℂ) - 4) * ((n : ℂ) - 2) * ((n : ℂ) - 1) * (n : ℂ) ^ 4) =
          3 * ((n : ℂ) - 2) * (-8) := by rw [ha2']; field_simp [hn0, hn1, hn2, hn4]
      linear_combination hmul
    have hlin := (mul_eq_zero.mp hfac).resolve_left hn2
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hn4 hn1) (pow_ne_zero 4 hn0))]
    linear_combination (1 / 4 : ℂ) * hlin

/-! ### 5. $P/Q$ coordinates, $v$-coordinate map $\gamma(v)$, and $Z_n$-equivariance -/

/-- Coordinate-change matrix $P \in \mathbb{C}^{n \times (n-1)}$ (`beyond.tex:444-447`). -/
def matrixP (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 - (n : ℂ) else 1

@[simp]
theorem matrixP_apply (n : ℕ) (i : Fin n) (j : Fin (n - 1)) :
    matrixP n i j = if i.1 = j.1 then 1 - (n : ℂ) else 1 := by
  simp [matrixP]

/-- Projective inverse matrix $Q \in \mathbb{C}^{(n-1) \times n}$ (`beyond.tex:450-453`). -/
def matrixQ (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then -1 else if j.1 = n - 1 then 1 else 0

@[simp]
theorem matrixQ_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    matrixQ n i j = if i.1 = j.1 then -1 else if j.1 = n - 1 then 1 else 0 := by
  simp [matrixQ]

theorem matrixQ_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (k : Fin (n - 1)) :
    (matrixQ n *ᵥ x) k = x ⟨n - 1, by omega⟩ - x ⟨k.1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, matrixQ, Matrix.of_apply, sum_fin_last (by omega : 1 ≤ n),
    Nat.ne_of_lt k.2, ↓reduceIte, one_mul]
  have hterm : ∀ j : Fin (n - 1),
      (if k.1 = j.1 then (-1 : ℂ) else if j.1 = n - 1 then 1 else 0) * x ⟨j.1, by omega⟩ =
      if j = k then -x ⟨k.1, by omega⟩ else 0 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, show k.1 ≠ j.1 from fun h ↦ hjk (Fin.ext h.symm), Nat.ne_of_lt j.2]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp only [↓reduceIte]; ring

theorem matrixP_mulVec_apply {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℂ) (i : Fin n) :
    (matrixP n *ᵥ v) i =
      if hi : i.1 = n - 1 then ∑ j, v j
      else (∑ j, v j) - (n : ℂ) * v ⟨i.1, by have := i.2; omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, matrixP, Matrix.of_apply]
  by_cases hi : i.1 = n - 1
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ by omega), one_mul]
  · simp only [hi, ↓reduceDIte]; let k0 : Fin (n - 1) := ⟨i.1, by have := i.2; omega⟩
    have hterm : ∀ j : Fin (n - 1), (if i.1 = j.1 then 1 - (n : ℂ) else 1) * v j =
        v j - (if j = k0 then (n : ℂ) * v k0 else 0) := fun j ↦ by
      by_cases hj : j = k0
      · subst hj; simp [k0]; ring
      · simp [hj, show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]; rfl

/-- $Q P = n I_{n-1}$ (`beyond.tex:448`). -/
theorem matrixQ_mul_matrixP {n : ℕ} (hn : 2 ≤ n) :
    matrixQ n * matrixP n = (n : ℂ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) := by
  ext i k; change (matrixQ n *ᵥ (fun j : Fin n ↦ matrixP n j k)) i = _
  rw [matrixQ_mulVec_apply hn]
  simp only [matrixP, Matrix.of_apply, Nat.ne_of_gt (show k.1 < n - 1 by omega), ↓reduceIte,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, show i.1 ≠ k.1 from fun h ↦ hik (Fin.ext h)]

/-- $P (Q x) = n x$ for every $x \in \mathcal{H}^{n-1}$ (`beyond.tex:441, 448`). -/
theorem matrixP_mulVec_matrixQ {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℂ}
    (hx : x ∈ traceZeroHyperplane n) :
    matrixP n *ᵥ (matrixQ n *ᵥ x) = (n : ℂ) • x := by
  rw [mem_traceZeroHyperplane_iff, sum_fin_last (by omega : 1 ≤ n)] at hx
  have hsumQ : ∑ j : Fin (n - 1), (matrixQ n *ᵥ x) j = (n : ℂ) * x ⟨n - 1, by omega⟩ := by
    simp_rw [matrixQ_mulVec_apply hn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linear_combination -hx
  ext i; rw [matrixP_mulVec_apply hn, hsumQ]; simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi]
  · rw [matrixQ_mulVec_apply hn]; ring

/-- The $v$-coordinate degree-$4$ map $\gamma(v) = [v_1 T_1(v), \dots, v_{n-1} T_{n-1}(v)]$
(Equation (5.16), `beyond.tex:532-544`). -/
def gammaV (n : ℕ) (v : Fin (n - 1) → ℂ) (k : Fin (n - 1)) : ℂ :=
  let u : ℂ := ∑ j, v j; let p2 : ℂ := ∑ j, v j ^ 2; let p3 : ℂ := ∑ j, v j ^ 3
  let s1 : ℂ := u - v k
  let s2 : ℂ := ((u - v k) ^ 2 - (p2 - v k ^ 2)) / 2
  let s3 : ℂ := ((u - v k) ^ 3 - 3 * (u - v k) * (p2 - v k ^ 2) + 2 * (p3 - v k ^ 3)) / 6
  v k * (v k ^ 3 - (4 / ((n : ℂ) - 1)) * v k ^ 2 * s1 +
    (12 / (((n : ℂ) - 1) * ((n : ℂ) - 2))) * v k * s2 -
    (24 / (((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 4))) * s3)

theorem gammaV_apply (n : ℕ) (v : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    gammaV n v k =
      let u : ℂ := ∑ j, v j; let p2 : ℂ := ∑ j, v j ^ 2; let p3 : ℂ := ∑ j, v j ^ 3
      let s1 : ℂ := u - v k
      let s2 : ℂ := ((u - v k) ^ 2 - (p2 - v k ^ 2)) / 2
      let s3 : ℂ := ((u - v k) ^ 3 - 3 * (u - v k) * (p2 - v k ^ 2) + 2 * (p3 - v k ^ 3)) / 6
      v k * (v k ^ 3 - (4 / ((n : ℂ) - 1)) * v k ^ 2 * s1 +
        (12 / (((n : ℂ) - 1) * ((n : ℂ) - 2))) * v k * s2 -
        (24 / (((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) - 4))) * s3) := by
  unfold gammaV; rfl

private lemma powerSum_matrixP_mulVec {n : ℕ} (hn : 2 ≤ n) (v : Fin (n - 1) → ℂ) (m : ℕ) :
    powerSum n m (matrixP n *ᵥ v) = (∑ j : Fin (n - 1), v j) ^ m +
      ∑ j : Fin (n - 1), ((∑ l : Fin (n - 1), v l) - (n : ℂ) * v j) ^ m := by
  rw [powerSum_apply, sum_fin_last (by omega : 1 ≤ n)]
  simp only [matrixP_mulVec_apply hn, ↓reduceDIte]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.ne_of_lt j.2]

/-- $v$-coordinate transformation theorem (Equation (5.16), `beyond.tex:490-535`):
$Q g_\alpha(P v) =
n\,\gamma(v)$ for $n \ge 5$. -/
theorem matrixQ_fourMapCrit_matrixP {n : ℕ} (hn : 5 ≤ n) (v : Fin (n - 1) → ℂ) :
    matrixQ n *ᵥ fourMapCrit n (matrixP n *ᵥ v) = (n : ℂ) • gammaV n v := by
  obtain ⟨hn0, hn1, hn2, hn4⟩ := hn_ne_zeros hn
  let u : ℂ := ∑ j, v j; let p2 : ℂ := ∑ j, v j ^ 2; let p3 : ℂ := ∑ j, v j ^ 3
  have hF1 : powerSum n 1 (matrixP n *ᵥ v) = 0 := by
    rw [powerSum_matrixP_mulVec (by omega : 2 ≤ n)]
    simp only [pow_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]; ring
  have hF2 : powerSum n 2 (matrixP n *ᵥ v) = (n : ℂ) ^ 2 * p2 - (n : ℂ) * u ^ 2 := by
    rw [powerSum_matrixP_mulVec (by omega : 2 ≤ n)]; dsimp only [u, p2]
    simp_rw [show ∀ j : Fin (n - 1), ((∑ l : Fin (n - 1), v l) - (n : ℂ) * v j) ^ 2 =
      (∑ l : Fin (n - 1), v l) ^ 2 - 2 * (n : ℂ) * (∑ l : Fin (n - 1), v l) * v j +
        (n : ℂ) ^ 2 * v j ^ 2 from fun _ ↦ by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]; ring
  have hF3 : powerSum n 3 (matrixP n *ᵥ v) =
      -2 * (n : ℂ) * u ^ 3 + 3 * (n : ℂ) ^ 2 * u * p2 - (n : ℂ) ^ 3 * p3 := by
    rw [powerSum_matrixP_mulVec (by omega : 2 ≤ n)]; dsimp only [u, p2, p3]
    simp_rw [show ∀ j : Fin (n - 1), ((∑ l : Fin (n - 1), v l) - (n : ℂ) * v j) ^ 3 =
      (∑ l : Fin (n - 1), v l) ^ 3 - 3 * (n : ℂ) * (∑ l : Fin (n - 1), v l) ^ 2 * v j +
        3 * (n : ℂ) ^ 2 * (∑ l : Fin (n - 1), v l) * v j ^ 2 - (n : ℂ) ^ 3 * v j ^ 3
      from fun _ ↦ by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]; ring
  ext k; rw [matrixQ_mulVec_apply (by omega : 2 ≤ n)]
  simp only [fourMapCrit, fourMapFamily_apply, hF1, hF2, hF3,
    matrixP_mulVec_apply (by omega : 2 ≤ n), ↓reduceDIte, Nat.ne_of_lt k.2, alpha1Crit,
    alpha2Crit, alpha3Crit, Pi.smul_apply, smul_eq_mul, gammaV]
  dsimp only [u, p2, p3]; field_simp [hn0, hn1, hn2, hn4]; ring

/-- $\mathcal{S}_{n-1}$-equivariance of $\gamma(v)$ (`beyond.tex:545-546`). -/
theorem gammaV_permAct (n : ℕ) (σ : Equiv.Perm (Fin (n - 1))) (v : Fin (n - 1) → ℂ) :
    gammaV n (permAct (n - 1) σ v) = permAct (n - 1) σ (gammaV n v) := by
  have hsum : ∀ m : ℕ, ∑ j : Fin (n - 1), permAct (n - 1) σ v j ^ m = ∑ j : Fin (n - 1), v j ^ m :=
    fun m ↦ by simpa [permAct_apply] using Equiv.sum_comp σ.symm (fun j ↦ v j ^ m)
  ext k; rw [permAct_apply]; dsimp only [gammaV]
  rw [show ∑ j, permAct (n - 1) σ v j = ∑ j, v j by simpa only [pow_one] using hsum 1,
    hsum 2, hsum 3, permAct_apply]

/-- Involution $Z_n$ in $v$-coordinates exchanging $p_1$ and $p_n$ (`beyond.tex:460-462`). -/
def involutionZ (n : ℕ) (v : Fin (n - 1) → ℂ) : Fin (n - 1) → ℂ :=
  fun k ↦ if k.1 = 0 then -v k else v k - v ⟨0, k.pos⟩

@[simp]
theorem involutionZ_apply (n : ℕ) (v : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    involutionZ n v k = if k.1 = 0 then -v k else v k - v ⟨0, k.pos⟩ := by simp [involutionZ]

theorem involutionZ_involutive {n : ℕ} (_hn : 2 ≤ n) (v : Fin (n - 1) → ℂ) :
    involutionZ n (involutionZ n v) = v := by
  ext k; simp only [involutionZ_apply]
  by_cases hk : k.1 = 0
  · rw [show k = ⟨0, k.pos⟩ from Fin.ext hk]; simp
  · simp [hk]

/-- $Z_n$-equivariance $Z_n \circ \gamma = \gamma \circ Z_n$ for $n \ge 5$ (`beyond.tex:547`). -/
theorem gammaV_involutionZ {n : ℕ} (hn : 5 ≤ n) (v : Fin (n - 1) → ℂ) :
    gammaV n (involutionZ n v) = involutionZ n (gammaV n v) := by
  obtain ⟨hn0, _, _, _⟩ := hn_ne_zeros hn
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hPZ : matrixP n *ᵥ involutionZ n v = permAct n τ (matrixP n *ᵥ v) := by
    have hsumZ : ∑ j : Fin (n - 1), involutionZ n v j =
        (∑ j : Fin (n - 1), v j) - (n : ℂ) * v ⟨0, by omega⟩ := by
      rw [sum_fin_first (by omega : 1 ≤ n - 1) (involutionZ n v),
        sum_fin_first (by omega : 1 ≤ n - 1) v]
      simp only [involutionZ_apply, ↓reduceIte, show ∀ k : Fin (n - 1 - 1),
          (if k.1 + 1 = 0 then -v ⟨k.1 + 1, by omega⟩
            else v ⟨k.1 + 1, by omega⟩ - v ⟨0, by omega⟩) =
          v ⟨k.1 + 1, by omega⟩ - v ⟨0, by omega⟩ from fun _ ↦ by simp,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    ext i; simp only [permAct_apply, Equiv.symm_swap, matrixP_mulVec_apply (by omega : 2 ≤ n),
      hsumZ, τ]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp [show (0 : ℕ) ≠ n - 1 by omega]
    · by_cases hi1 : i = ⟨n - 1, by omega⟩
      · subst hi1; simp [show (0 : ℕ) ≠ n - 1 by omega]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        simp [show i.1 ≠ n - 1 from fun h ↦ hi1 (Fin.ext h),
          show i.1 ≠ 0 from fun h ↦ hi0 (Fin.ext h)]; ring
  have hQτ : ∀ w : Fin n → ℂ,
      matrixQ n *ᵥ permAct n τ w = involutionZ n (matrixQ n *ᵥ w) := fun w ↦ by
    ext k; simp only [matrixQ_mulVec_apply (by omega : 2 ≤ n), permAct_apply, Equiv.symm_swap,
      Equiv.swap_apply_right, involutionZ_apply, τ]
    by_cases hk0 : k.1 = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk0 (congr_arg Fin.val h))
        (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega)]; simp [hk0]
  have h1 : (n : ℂ) • gammaV n (involutionZ n v) = (n : ℂ) • involutionZ n (gammaV n v) := by
    rw [← matrixQ_fourMapCrit_matrixP hn, hPZ, fourMapCrit, fourMapFamily_permAct,
      ← fourMapCrit, hQτ, matrixQ_fourMapCrit_matrixP hn]
    ext k; simp only [involutionZ_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  exact smul_right_injective (Fin (n - 1) → ℂ) hn0 h1

/-! ### 6. Line restriction dynamics and query resolution -/

/-- Exact derivation of `lineRestrictionGeneral` (`beyond.tex:416-428`) from `fourMapCrit n` on
`L1Lift n (z * y) y`. -/
theorem fourMapCrit_line1_restriction {n : ℕ} (hn : 5 ≤ n) (y z : ℂ) (hy : y ≠ 0) :
    ((fourMapCrit n (L1Lift n (z * y) y) ⟨0, by omega⟩ -
        fourMapCrit n (L1Lift n (z * y) y) ⟨n - 2, by omega⟩) /
      (fourMapCrit n (L1Lift n (z * y) y) ⟨0, by omega⟩ -
        fourMapCrit n (L1Lift n (z * y) y) ⟨n - 1, by omega⟩)) =
      lineRestrictionGeneral n z ∧
    ((fourMapCrit n (L1Lift n (z * y) y) ⟨0, by omega⟩ -
        fourMapCrit n (L1Lift n (z * y) y) ⟨n - 1, by omega⟩ = 0) ↔
      4 * z - ((n : ℂ) - 1) = 0) := by
  obtain ⟨hn0, hn1, hn2, hn4⟩ := hn_ne_zeros hn
  have h1n : (1 - (n : ℂ)) ≠ 0 := fun h ↦ hn1 (by linear_combination -h)
  have hnum : fourMapCrit n (L1Lift n (z * y) y) ⟨0, by omega⟩ -
      fourMapCrit n (L1Lift n (z * y) y) ⟨n - 2, by omega⟩ =
      ((n : ℂ) / (1 - (n : ℂ))) * (-z ^ 3 * (((n : ℂ) - 1) * z - 4)) * y ^ 4 := by
    simp only [fourMapCrit, fourMapFamily_apply, powerSum_L1Lift (by omega : 3 ≤ n), L1Lift_apply,
      show (0 : ℕ) ≠ n - 2 by omega, show (0 : ℕ) ≠ n - 1 by omega, ↓reduceIte, alpha1Crit,
      alpha2Crit, alpha3Crit]; field_simp [hn0, hn1, hn2, hn4, h1n]; ring
  have hdenom : fourMapCrit n (L1Lift n (z * y) y) ⟨0, by omega⟩ -
      fourMapCrit n (L1Lift n (z * y) y) ⟨n - 1, by omega⟩ =
      ((n : ℂ) / (1 - (n : ℂ))) * (4 * z - ((n : ℂ) - 1)) * y ^ 4 := by
    simp only [fourMapCrit, fourMapFamily_apply, powerSum_L1Lift (by omega : 3 ≤ n), L1Lift_apply,
      show (0 : ℕ) ≠ n - 2 by omega, show (0 : ℕ) ≠ n - 1 by omega,
      Nat.ne_of_gt (show n - 2 < n - 1 by omega), ↓reduceIte, alpha1Crit, alpha2Crit, alpha3Crit]
    field_simp [hn0, hn1, hn2, hn4, h1n]; ring
  rw [hnum, hdenom, lineRestrictionGeneral_apply]; refine ⟨?_, ?_⟩
  · have hc : (n : ℂ) / (1 - (n : ℂ)) ≠ 0 := div_ne_zero hn0 h1n
    have hy4 : y ^ 4 ≠ 0 := pow_ne_zero 4 hy
    by_cases hden : 4 * z - ((n : ℂ) - 1) = 0
    · simp [hden]
    · field_simp [hc, hy4, hden]
  · simp [mul_eq_zero, hn0, h1n, pow_ne_zero 4 hy]

/-- Source discrepancy verification (`beyond.tex:428`): $-\frac{(n-1)z - 4}{4z - (n-1)}$ does not
fix $0$ for $n \ge 5$, whereas `lineRestrictionGeneral n 0 = 0`. -/
theorem erratum_beyond_lineRestriction_zero {n : ℕ} (hn : 5 ≤ n) :
    -(((n - 1 : ℂ) * 0 - 4) / (4 * 0 - (n - 1 : ℂ))) ≠ 0 ∧
      lineRestrictionGeneral n 0 = 0 := by
  obtain ⟨_, hn1, _, _⟩ := hn_ne_zeros hn
  refine ⟨?_, by simp [lineRestrictionGeneral]⟩
  simp only [mul_zero, zero_sub, neg_div_neg_eq, neg_ne_zero, div_ne_zero_iff]
  exact ⟨by norm_num, hn1⟩

private lemma lineRestrictionGeneral_norm_le_cube {n : ℕ} (hn : 5 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖lineRestrictionGeneral n z‖ ≤ ‖z‖ ^ 3 := by
  let m : ℝ := (n : ℝ) - 1
  have hm4 : (4 : ℝ) ≤ m := by have : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; dsimp [m]; linarith
  have hden_ne : 4 * z - (m : ℂ) ≠ 0 := fun h0 ↦ by
    have hnorm := congr_arg norm (sub_eq_zero.mp h0)
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
    linarith
  have hnormSq_diff :
      Complex.normSq ((m : ℂ) * z - 4) ≤ Complex.normSq (4 * z - (m : ℂ)) := by
    have hsub : Complex.normSq (4 * z - (m : ℂ)) - Complex.normSq ((m : ℂ) * z - 4) =
        (m ^ 2 - 16) * (1 - Complex.normSq z) := by simp [Complex.normSq_apply]; ring
    have hzsq : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    nlinarith [show 0 ≤ m ^ 2 - 16 by nlinarith]
  have hblaschke : ‖((m : ℂ) * z - 4) / (4 * z - (m : ℂ))‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
    have hsq : ‖(m : ℂ) * z - 4‖ ^ 2 ≤ ‖4 * z - (m : ℂ)‖ ^ 2 := by
      simpa only [Complex.normSq_eq_norm_sq] using hnormSq_diff
    nlinarith [norm_nonneg ((m : ℂ) * z - 4), norm_nonneg (4 * z - (m : ℂ))]
  rw [lineRestrictionGeneral_apply, show ((n : ℂ) - 1) = (m : ℂ) by simp [m], norm_mul, norm_neg,
    norm_pow]
  simpa using mul_le_mul_of_nonneg_left hblaschke (pow_nonneg (norm_nonneg z) 3)

/-- Basin of $0$ (`beyond.tex:430-432`): for $n \ge 5$ and $|z| < 1$, $(R_n)^k(z) \to 0$. -/
theorem lineRestrictionGeneral_tendsto_zero {n : ℕ} (hn : 5 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    Filter.Tendsto (fun k ↦ (lineRestrictionGeneral n)^[k] z) Filter.atTop (nhds 0) := by
  have hiter : ∀ k : ℕ, ‖(lineRestrictionGeneral n)^[k] z‖ ≤ ‖z‖ ^ (3 ^ k) ∧
      ‖(lineRestrictionGeneral n)^[k] z‖ < 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨by simp, hz⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hpow : ‖(lineRestrictionGeneral n)^[k] z‖ ^ 3 ≤ (‖z‖ ^ (3 ^ k)) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) ih.1 3
      rw [← pow_mul, ← pow_succ] at hpow
      have hle := (lineRestrictionGeneral_norm_le_cube hn ih.2).trans hpow
      exact ⟨hle, lt_of_le_of_lt hle (pow_lt_one₀ (norm_nonneg z) hz (by positivity))⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hiter k).1.trans
    (pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.le_of_lt (Nat.lt_pow_self (by omega)))))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)

private lemma lineRestrictionGeneral_inv {n : ℕ} (hn : 5 ≤ n) {z : ℂ}
    (hz0 : z ≠ 0) (hz_pole : z ≠ ((n : ℂ) - 1) / 4) (hz_zero : z ≠ 4 / ((n : ℂ) - 1)) :
    lineRestrictionGeneral n z ≠ 0 ∧
      (lineRestrictionGeneral n z)⁻¹ = lineRestrictionGeneral n z⁻¹ := by
  obtain ⟨_, hn1, _, _⟩ := hn_ne_zeros hn
  have h1 : 4 * z - ((n : ℂ) - 1) ≠ 0 := fun h ↦ hz_pole (by linear_combination (1 / 4 : ℂ) * h)
  have h2 : ((n : ℂ) - 1) * z - 4 ≠ 0 := fun h ↦ hz_zero
    (by rw [← sub_eq_zero.mp h, mul_div_cancel_left₀ _ hn1])
  have h3 : 4 * z⁻¹ - ((n : ℂ) - 1) ≠ 0 := fun h ↦ h2 (by
    have hmul : -4 * (z * z⁻¹) + ((n : ℂ) - 1) * z = 0 := by
      have : -z * (4 * z⁻¹ - ((n : ℂ) - 1)) = 0 := by rw [h, mul_zero]
      linear_combination this
    rw [mul_inv_cancel₀ hz0] at hmul; linear_combination hmul)
  refine ⟨by simp [lineRestrictionGeneral_apply, pow_ne_zero 3 hz0, h2, h1], ?_⟩
  simp only [lineRestrictionGeneral_apply]; field_simp [hz0, h1, h2, h3]
  rw [show z * 4 - ((n : ℂ) - 1) = -(((n : ℂ) - 1) - z * 4) by ring,
    show z * ((n : ℂ) - 1) - 4 = -(4 - z * ((n : ℂ) - 1)) by ring, neg_div_neg_eq]

/-- Basin of $\infty$ (`beyond.tex:430-432`): for $n \ge 5$, if $|z| > 1$ and the orbit avoids
$(n-1)/4$, then $\|(R_n)^k(z)\| \to \infty$. -/
theorem lineRestrictionGeneral_tendsto_atTop {n : ℕ} (hn : 5 ≤ n) {z : ℂ} (hz : 1 < ‖z‖)
    (havoid : ∀ k : ℕ, (lineRestrictionGeneral n)^[k] z ≠ ((n : ℂ) - 1) / 4) :
    Filter.Tendsto (fun k ↦ ‖(lineRestrictionGeneral n)^[k] z‖) Filter.atTop Filter.atTop := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hinv_iter_lt : ∀ k : ℕ, ‖(lineRestrictionGeneral n)^[k] z⁻¹‖ < 1 := fun k ↦ by
    induction k with
    | zero => exact hinv_lt
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact lt_of_le_of_lt (lineRestrictionGeneral_norm_le_cube hn ih)
        (pow_lt_one₀ (norm_nonneg _) ih (by positivity))
  have hiter_inv : ∀ k : ℕ, (lineRestrictionGeneral n)^[k] z ≠ 0 ∧
      ((lineRestrictionGeneral n)^[k] z)⁻¹ = (lineRestrictionGeneral n)^[k] z⁻¹ := fun k ↦ by
    induction k with
    | zero => exact ⟨hz0, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hzk_gt : 1 < ‖(lineRestrictionGeneral n)^[k] z‖ := by
        have hpos : 0 < ‖(lineRestrictionGeneral n)^[k] z⁻¹‖ := by
          rw [← ih.2, norm_inv]; exact inv_pos.mpr (norm_pos_iff.mpr ih.1)
        rw [show ‖(lineRestrictionGeneral n)^[k] z‖ = ‖(lineRestrictionGeneral n)^[k] z⁻¹‖⁻¹ by
          rw [← ih.2, norm_inv, inv_inv]]
        exact (one_lt_inv₀ hpos).mpr (hinv_iter_lt k)
      have hzero_ne : (lineRestrictionGeneral n)^[k] z ≠ 4 / ((n : ℂ) - 1) := fun heq ↦ by
        have hnorm := congr_arg norm heq
        have hn5 : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hm_ge : (4 : ℝ) ≤ ‖(n : ℂ) - 1‖ := by
          rw [show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by simp, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]; linarith
        rw [norm_div, Complex.norm_ofNat] at hnorm
        have hle1 : (4 : ℝ) / ‖(n : ℂ) - 1‖ ≤ 1 := (div_le_one (by linarith)).mpr hm_ge
        linarith
      obtain ⟨hne, hinv⟩ := lineRestrictionGeneral_inv hn ih.1 (havoid k) hzero_ne
      exact ⟨hne, by rw [hinv, ih.2]⟩
  rw [show (fun k ↦ ‖(lineRestrictionGeneral n)^[k] z‖) =
      (fun k ↦ ‖(lineRestrictionGeneral n)^[k] z⁻¹‖)⁻¹ by
    ext k; simp only [Pi.inv_apply]; rw [← (hiter_inv k).2, norm_inv, inv_inv]]
  refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨
    tendsto_zero_iff_norm_tendsto_zero.mp (lineRestrictionGeneral_tendsto_zero hn hinv_lt),
    Filter.Eventually.of_forall fun k ↦ by
      simp only [Set.mem_Ioi]; rw [← (hiter_inv k).2, norm_inv]
      exact inv_pos.mpr (norm_pos_iff.mpr (hiter_inv k).1)⟩)

/-- Resolution of Queries 5.1 ($n \ge 5$) and 5.2 ($n \ge 6$) (`beyond.tex:17-41`). -/
theorem fourMapCrit_answers_queries {n : ℕ} (hn : 5 ≤ n) :
    GeneralDegreeAttractingFourMapQuery n ∧
      (6 ≤ n → GeneralDegreeLineRestrictionQuery n) := by
  obtain ⟨heq, hinv, hfix0, _, hoff⟩ := prop_g4Crit hn
  have hL01 : L1Lift n 0 1 = nPointVec n := by
    ext i; simp only [L1Lift_apply, nPointVec_apply, mul_zero, zero_add, mul_one]
    by_cases h2 : i.1 = n - 2
    · simp [h2, show n - 2 ≠ n - 1 by omega]
    · simp [h2]
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  have hL10 : L1Lift n 1 0 = permAct n τ (nPointVec n) := by
    ext i; rw [permAct_apply, Equiv.symm_swap]
    simp only [L1Lift_apply, nPointVec_apply, mul_one, add_zero, mul_zero]
    by_cases h2 : i.1 = n - 2
    · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext h2, Equiv.swap_apply_left]; simp
    · by_cases h1 : i.1 = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext h1, Equiv.swap_apply_right]
        simp [show n - 1 ≠ n - 2 by omega, show n - 2 ≠ n - 1 by omega]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h2 (congr_arg Fin.val h))
          (fun h ↦ h1 (congr_arg Fin.val h))]; simp [h2, h1]
  have hfix10 : fourMapCrit n (L1Lift n 1 0) = L1Lift n 1 0 := by rw [hL10, heq, hfix0]
  have hReq : (fun z : ℂ ↦
      (fourMapCrit n (L1Lift n z 1) ⟨0, by omega⟩ -
          fourMapCrit n (L1Lift n z 1) ⟨n - 2, by omega⟩) /
        (fourMapCrit n (L1Lift n z 1) ⟨0, by omega⟩ -
          fourMapCrit n (L1Lift n z 1) ⟨n - 1, by omega⟩)) =
      lineRestrictionGeneral n := by
    ext z; simpa using (fourMapCrit_line1_restriction hn 1 z one_ne_zero).1
  refine ⟨⟨by omega, fourMapCrit n, fourMapFamily_differentiableAt n _ _ _,
      fourMapFamily_homog n _ _ _, heq, hinv,
      fun x y w hw_lt hw2 hw1 ↦ hoff x y w hw_lt (hw2 (by omega)) (hw1 (by omega)),
      ⟨by rw [hL01, hfix0], hfix10⟩, fun _ _ _ ↦ ?_⟩, ?_⟩
  · dsimp only; rw [show (fun z : ℂ ↦
      (fourMapCrit n (L1Lift n z 1) ⟨0, _⟩ - fourMapCrit n (L1Lift n z 1) ⟨n - 2, _⟩) /
        (fourMapCrit n (L1Lift n z 1) ⟨0, _⟩ - fourMapCrit n (L1Lift n z 1) ⟨n - 1, _⟩)) =
      lineRestrictionGeneral n from hReq]
    refine ⟨fun _ hz ↦ lineRestrictionGeneral_tendsto_zero hn hz, fun z hz ha ↦ ?_⟩
    refine lineRestrictionGeneral_tendsto_atTop hn hz fun k heq0 ↦ ?_
    have hiff :=
      (fourMapCrit_line1_restriction hn 1 ((lineRestrictionGeneral n)^[k] z) one_ne_zero).2
    simp only [mul_one] at hiff
    exact ha k (sub_eq_zero.mp (hiff.mpr (by linear_combination 4 * heq0)))
  · intro hn6; refine ⟨(n : ℝ) - 1, -4, (n : ℝ) - 1, ?_, fun z ↦ ?_⟩
    · have hn6' : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
      rw [abs_of_neg (by norm_num), abs_of_pos (by linarith)]; linarith
    · simp only [lineRestrictionGeneral_apply, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_ofNat]
      have hden : 4 * z - ((n : ℂ) - 1) = -(-4 * z + ((n : ℂ) - 1)) := by ring
      calc -z ^ 3 * ((((n : ℂ) - 1) * z - 4) / (4 * z - ((n : ℂ) - 1)))
          = z ^ 3 * (-(((n : ℂ) - 1) * z - 4) / -(-4 * z + ((n : ℂ) - 1))) := by rw [← hden]; ring
        _ = z ^ 3 * ((((n : ℂ) - 1) * z + -4) / (-4 * z + ((n : ℂ) - 1))) := by
            rw [neg_div_neg_eq]; ring

/-- Specialization to $n = 8$, matching the octic parameters $\alpha_1 = 1/2048$,
$\alpha_2 = -3/57344$, $\alpha_3 = -1/86016$ and $v$-coefficients $a_2 = 4/7$, $a_3 = 2/7$,
$a_4 = 1/7$. -/
theorem fourMapCrit_eight_params :
    alpha1Crit 8 = 1 / 2048 ∧ alpha2Crit 8 = -3 / 57344 ∧ alpha3Crit 8 = -1 / 86016 ∧
    (4 / ((8 : ℂ) - 1) = 4 / 7) ∧ (12 / (((8 : ℂ) - 1) * ((8 : ℂ) - 2)) = 2 / 7) ∧
    (24 / (((8 : ℂ) - 1) * ((8 : ℂ) - 2) * ((8 : ℂ) - 4)) = 1 / 7) := by
  simp only [alpha1Crit, alpha2Crit, alpha3Crit, Nat.cast_ofNat]; norm_num

end

end

end Papers.arxiv_2003_01528
