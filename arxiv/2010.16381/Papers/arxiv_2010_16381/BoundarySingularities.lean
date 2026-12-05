module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Energy Minimization and Optimal Boundary Singularity Conditions

This module formalizes the piecewise-smooth boundary singular energy model, global minimizer
existence, the three main optimality theorems, and discrete-convexity sufficiency conditions of
Macq, Reberol, Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen, *Ginzburg-Landau energy
and placement of singularities in generated cross fields* (`arXiv:2010.16381`, Section 3.2 and
Appendix Section 5.1).

On a planar domain with Euler–Poincaré characteristic $\chi$ and piecewise-$C^1$ boundary corners
having interior angles $\alpha_1, \dots, \alpha_m \in (0, 2\pi)$, a cross-field singularity
configuration assigns quarter-integer boundary indices $k_1, \dots, k_m \in \frac{1}{4}\mathbb{Z}$
and a finite list of quarter-integer interior indices $l_1, \dots, l_n \in \frac{1}{4}\mathbb{Z}$
satisfying the Poincaré–Hopf constraint $\sum_{i=1}^m k_i + \sum_{j=1}^n l_j = \chi$. With the
consistent kinetic-energy factor $\frac{1}{2}$ on both boundary sectors (angle $\alpha_i$) and
full interior circles (angle $2\pi$), the total singular energy is
$$
E_{\mathrm{sing}}(\alpha, k, l)
  = \sum_{i=1}^m \frac{(\pi - \alpha_i - 2\pi k_i)^2}{2\alpha_i}
    + \frac{1}{4\pi}\sum_{j=1}^n (2\pi |l_j|)^2
  = \pi \left[
      \sum_{i=1}^m \frac{\left(\frac{1}{2} - \frac{\alpha_i}{2\pi} - k_i\right)^2}
                        {\frac{\alpha_i}{2\pi}}
      + \sum_{j=1}^n |l_j|^2
    \right],
$$
which agrees up to the overall factor $\pi$ with the normalized objective used in Appendix
Section 5.1 to derive Theorems 3.2.1, 3.2.2, and 3.2.3.

## Main declarations

- `Papers.arxiv_2010_16381.IsQuarterInt`: predicate characterizing quarter-integer cross-field
  singularity indices in $\frac{1}{4}\mathbb{Z}$.
- `Papers.arxiv_2010_16381.cornerSingularEnergy`,
  `Papers.arxiv_2010_16381.boundarySingularEnergy`,
  `Papers.arxiv_2010_16381.interiorSingularEnergy`,
  `Papers.arxiv_2010_16381.printedInteriorSingularEnergy`,
  `Papers.arxiv_2010_16381.totalSingularEnergy`,
  `Papers.arxiv_2010_16381.reducedSingularEnergy`: piecewise-smooth boundary, interior, total,
  and reduced singular energy functionals, together with exact unit-index benchmarks (Table 1) and
  the exact interior splitting lower bound $(\pi / 4) |l.\mathrm{sum}| \le E_{\mathrm{int}}(l)$.
- `Papers.arxiv_2010_16381.IsOptimalSingularConfig`: global optimality of a quarter-integer
  configuration $(k, l)$ subject to $\sum_i k_i + \sum_j l_j = \chi$.
- `Papers.arxiv_2010_16381.optimal_balanced_bounds`: **Theorem 3.2.1** (Balanced boundary
  singularities, $\sum_i k_i = \chi$).
- `Papers.arxiv_2010_16381.optimal_scarce_bounds`: **Theorem 3.2.2** (Scarce boundary
  singularities, $\sum_i k_i < \chi$), together with global sufficiency
  `Papers.arxiv_2010_16381.isOptimalSingularConfig_of_scarce_bounds`.
- `Papers.arxiv_2010_16381.optimal_excess_bounds`: **Theorem 3.2.3** (Excess of boundary
  singularities, $\sum_i k_i > \chi$), together with global sufficiency
  `Papers.arxiv_2010_16381.isOptimalSingularConfig_of_excess_bounds`.
- `Papers.arxiv_2010_16381.exists_isOptimalSingularConfig`: global existence of an optimal
  quarter-integer singularity configuration for any quarter-integer $\chi$ and positive corner
  angles $\alpha_i > 0$.

## Source correspondence

- `plos_latex_template.tex` (`arXiv:2010.16381`):
  - Section 3.2 (, Table 1 ): `cornerSingularEnergy`,
    `cornerSingularEnergy_pi_zero`, `cornerSingularEnergy_half_pi_quarter`,
    `cornerSingularEnergy_three_half_pi_neg_quarter`, `cornerSingularEnergy_two_pi_neg_half`,
    `boundarySingularEnergy`, `interiorSingularEnergy`, `printedInteriorSingularEnergy`,
    `totalSingularEnergy`, `IsOptimalSingularConfig`, `exists_isOptimalSingularConfig`.
  - Theorem 3.2.1 and Appendix Section 5.1.1:
    `optimal_balanced_bounds`.
  - Theorem 3.2.2 and Appendix Section 5.1.2:
    `optimal_scarce_bounds`, `isOptimalSingularConfig_of_scarce_bounds`.
  - Theorem 3.2.3 and Appendix Section 5.1.3:
    `optimal_excess_bounds`, `isOptimalSingularConfig_of_excess_bounds`.
-/

public section

noncomputable section

open Real Finset

namespace Papers.arxiv_2010_16381

/-! ### Section 1: Quarter-integer cross-field singularity indices -/

/-- A real number `x` is a quarter-integer (`x ∈ (1/4)ℤ`), the admissible set of singularity
indices for a 4-symmetry cross field (`SO(2)/C₄`). -/
def IsQuarterInt (x : ℝ) : Prop :=
  ∃ q : ℤ, x = (q : ℝ) / 4

/-- Definitional unfolding of `IsQuarterInt`. -/
theorem isQuarterInt_def (x : ℝ) : IsQuarterInt x ↔ ∃ q : ℤ, x = (q : ℝ) / 4 := by rfl

@[simp, grind =]
theorem isQuarterInt_iff (x : ℝ) : IsQuarterInt x ↔ ∃ q : ℤ, x = (q : ℝ) / 4 := by rfl

theorem isQuarterInt_zero : IsQuarterInt 0 := ⟨0, by norm_num⟩

theorem isQuarterInt_intCast (n : ℤ) : IsQuarterInt (n : ℝ) := ⟨4 * n, by push_cast; ring⟩

theorem isQuarterInt_one : IsQuarterInt 1 := by simpa using isQuarterInt_intCast 1

theorem isQuarterInt_quarter : IsQuarterInt (1 / 4) := ⟨1, by norm_num⟩

theorem isQuarterInt_neg_quarter : IsQuarterInt (-(1 / 4)) := ⟨-1, by norm_num⟩

theorem isQuarterInt_half : IsQuarterInt (1 / 2) := ⟨2, by norm_num⟩

theorem isQuarterInt_neg_half : IsQuarterInt (-(1 / 2)) := ⟨-2, by norm_num⟩

theorem IsQuarterInt.neg {x : ℝ} (hx : IsQuarterInt x) : IsQuarterInt (-x) := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨-q, by push_cast; ring⟩

theorem IsQuarterInt.add {x y : ℝ} (hx : IsQuarterInt x) (hy : IsQuarterInt y) :
    IsQuarterInt (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  exact ⟨p + q, by push_cast; ring⟩

theorem IsQuarterInt.sub {x y : ℝ} (hx : IsQuarterInt x) (hy : IsQuarterInt y) :
    IsQuarterInt (x - y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  exact ⟨p - q, by push_cast; ring⟩

theorem isQuarterInt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, IsQuarterInt (f i)) : IsQuarterInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuarterInt_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isQuarterInt_list_sum {l : List ℝ} (hl : ∀ x ∈ l, IsQuarterInt x) :
    IsQuarterInt l.sum := by
  induction l with
  | nil => simpa using isQuarterInt_zero
  | cons a t ih =>
    rw [List.sum_cons]
    exact (hl a List.mem_cons_self).add
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- If `x < y` are both quarter-integers, then `y - x ≥ 1 / 4`. -/
theorem IsQuarterInt.quarter_le_sub_of_lt {x y : ℝ} (hx : IsQuarterInt x)
    (hy : IsQuarterInt y) (hxy : x < y) : (1 / 4 : ℝ) ≤ y - x := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  have hpq : p < q := by exact_mod_cast (by linarith : (p : ℝ) < (q : ℝ))
  have hle' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hpq
  linarith

/-- Every quarter-integer `x` satisfies `|x| / 4 ≤ x ^ 2`. -/
theorem IsQuarterInt.abs_div_four_le_sq {x : ℝ} (hx : IsQuarterInt x) :
    |x| / 4 ≤ x ^ 2 := by
  obtain ⟨q, rfl⟩ := hx
  have hq_int : (|q| : ℤ) ≤ q ^ 2 := by
    rcases le_total 0 q with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have hq : (|q| : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hq_int
  have habs : |(q : ℝ) / 4| = (|q| : ℝ) / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [habs]
  nlinarith

/-! ### Section 2: Boundary, interior, and total singular energies -/

/-- Singular energy of a single boundary corner with interior angle `α` and assigned boundary
singularity index `k`, given by `(π - α - 2π k)² / (2α)`. -/
def cornerSingularEnergy (α k : ℝ) : ℝ :=
  (Real.pi - α - k * (2 * Real.pi)) ^ 2 / (2 * α)

/-- Definitional unfolding of `cornerSingularEnergy`. -/
theorem cornerSingularEnergy_def (α k : ℝ) :
    cornerSingularEnergy α k = (Real.pi - α - k * (2 * Real.pi)) ^ 2 / (2 * α) := by rfl

/-- Normalized form of `cornerSingularEnergy`:
`(π - α - 2π k)² / (2α) = π · ((1/2 - α/(2π) - k)² / (α/(2π)))`. -/
theorem cornerSingularEnergy_eq_pi_mul {α : ℝ} (hα : α ≠ 0) (k : ℝ) :
    cornerSingularEnergy α k =
      Real.pi * ((1 / 2 - α / (2 * Real.pi) - k) ^ 2 / (α / (2 * Real.pi))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cornerSingularEnergy_def]
  field_simp [hα, hpi]

theorem cornerSingularEnergy_nonneg {α : ℝ} (hα : 0 < α) (k : ℝ) :
    0 ≤ cornerSingularEnergy α k := by
  rw [cornerSingularEnergy_def]
  positivity

/-- Zero-energy canonical boundary corners: flat edge (`α = π, k = 0`), right corner
(`α = π/2, k = 1/4`), re-entrant `3π/2` corner (`α = 3π/2, k = -1/4`), and slit tip
(`α = 2π, k = -1/2`). -/
@[simp]
theorem cornerSingularEnergy_pi_zero : cornerSingularEnergy Real.pi 0 = 0 := by
  simp [cornerSingularEnergy_def]

theorem cornerSingularEnergy_half_pi_quarter :
    cornerSingularEnergy (Real.pi / 2) (1 / 4) = 0 := by
  rw [cornerSingularEnergy_def]; ring_nf

theorem cornerSingularEnergy_three_half_pi_neg_quarter :
    cornerSingularEnergy (3 * Real.pi / 2) (-(1 / 4)) = 0 := by
  rw [cornerSingularEnergy_def]; ring_nf

theorem cornerSingularEnergy_two_pi_neg_half :
    cornerSingularEnergy (2 * Real.pi) (-(1 / 2)) = 0 := by
  rw [cornerSingularEnergy_def]; ring_nf

/-- Placing a `1/4` boundary singularity on a flat edge (`α = π`) costs `π / 8`. -/
theorem cornerSingularEnergy_pi_quarter :
    cornerSingularEnergy Real.pi (1 / 4) = Real.pi / 8 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cornerSingularEnergy_def]
  field_simp [hpi]
  ring

/-- Total boundary singular energy summed over `m` boundary corners. -/
def boundarySingularEnergy {m : ℕ} (α k : Fin m → ℝ) : ℝ :=
  ∑ i, cornerSingularEnergy (α i) (k i)

/-- Definitional unfolding of `boundarySingularEnergy`. -/
theorem boundarySingularEnergy_def {m : ℕ} (α k : Fin m → ℝ) :
    boundarySingularEnergy α k = ∑ i, cornerSingularEnergy (α i) (k i) := by rfl

theorem boundarySingularEnergy_nonneg {m : ℕ} {α : Fin m → ℝ} (hα : ∀ i, 0 < α i)
    (k : Fin m → ℝ) : 0 ≤ boundarySingularEnergy α k :=
  Finset.sum_nonneg fun i _ ↦ cornerSingularEnergy_nonneg (hα i) (k i)

/-- Updating a function at a single coordinate `f` changes a sum over `Fin m` only at `f`. -/
private theorem sum_update_fn {m : ℕ} (g : Fin m → ℝ → ℝ) (k : Fin m → ℝ) (f : Fin m) (v : ℝ) :
    ∑ i, g i (Function.update k f v i) = (∑ i, g i (k i)) - g f (k f) + g f v := by
  classical
  have h1 : ∑ i, g i (Function.update k f v i) =
      g f v + ∑ i ∈ Finset.univ.erase f, g i (k i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 := (Finset.add_sum_erase _ (fun i ↦ g i (k i)) (Finset.mem_univ f)).symm
  linarith

/-- Updating the boundary index at a single corner `f` changes `boundarySingularEnergy` only at
corner `f`. -/
theorem boundarySingularEnergy_update {m : ℕ} (α k : Fin m → ℝ) (f : Fin m) (v : ℝ) :
    boundarySingularEnergy α (Function.update k f v) =
      boundarySingularEnergy α k - cornerSingularEnergy (α f) (k f) +
        cornerSingularEnergy (α f) v :=
  sum_update_fn (fun i x ↦ cornerSingularEnergy (α i) x) k f v

/-- Total interior singular energy `(1 / (4π)) ∑_j (2π |l_j|)² = π ∑_j l_j²` with the kinetic
energy factor `1/2` applied consistently to full-circle sectors (`α = 2π`), so that dividing by
`π` yields the normalized objective `∑ ((1/2 - α_i/(2π) - k_i)² / (α_i/(2π))) + ∑ |l_j|²`. -/
def interiorSingularEnergy (l : List ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (l.map fun x ↦ (2 * Real.pi * |x|) ^ 2).sum

/-- Definitional unfolding of `interiorSingularEnergy`. -/
theorem interiorSingularEnergy_def (l : List ℝ) :
    interiorSingularEnergy l =
      (1 / (4 * Real.pi)) * (l.map fun x ↦ (2 * Real.pi * |x|) ^ 2).sum := by rfl

/-- Unhalved interior singular energy formula `(1 / (2π)) ∑_j (2π |l_j|)²` without the kinetic
energy factor `1/2` (equal to `2 * interiorSingularEnergy l`). -/
def printedInteriorSingularEnergy (l : List ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (l.map fun x ↦ (2 * Real.pi * |x|) ^ 2).sum

/-- Definitional unfolding of `printedInteriorSingularEnergy`. -/
theorem printedInteriorSingularEnergy_def (l : List ℝ) :
    printedInteriorSingularEnergy l =
      (1 / (2 * Real.pi)) * (l.map fun x ↦ (2 * Real.pi * |x|) ^ 2).sum := by rfl

/-- Simplified form `interiorSingularEnergy l = π ∑_j l_j²`. -/
theorem interiorSingularEnergy_eq_pi_mul_sum_sq (l : List ℝ) :
    interiorSingularEnergy l = Real.pi * (l.map fun x ↦ x ^ 2).sum := by
  have hmap : (l.map fun x ↦ (2 * Real.pi * |x|) ^ 2).sum =
      (2 * Real.pi) ^ 2 * (l.map fun x ↦ x ^ 2).sum := by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; rw [mul_pow, sq_abs]; ring
  rw [interiorSingularEnergy_def, hmap]
  field_simp [Real.pi_ne_zero]; ring

theorem printedInteriorSingularEnergy_eq_two_mul (l : List ℝ) :
    printedInteriorSingularEnergy l = 2 * interiorSingularEnergy l := by
  rw [printedInteriorSingularEnergy_def, interiorSingularEnergy_def]
  field_simp [Real.pi_ne_zero]; ring

@[simp]
theorem interiorSingularEnergy_nil : interiorSingularEnergy [] = 0 := by
  simp [interiorSingularEnergy_def]

@[simp]
theorem interiorSingularEnergy_cons (x : ℝ) (l : List ℝ) :
    interiorSingularEnergy (x :: l) = Real.pi * x ^ 2 + interiorSingularEnergy l := by
  rw [interiorSingularEnergy_eq_pi_mul_sum_sq, interiorSingularEnergy_eq_pi_mul_sum_sq]
  simp [mul_add]

theorem interiorSingularEnergy_nonneg (l : List ℝ) : 0 ≤ interiorSingularEnergy l := by
  rw [interiorSingularEnergy_eq_pi_mul_sum_sq]
  have hsum : 0 ≤ (l.map fun x ↦ x ^ 2).sum := by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; positivity
  positivity

/-- A single interior `±1/4` singularity costs `π / 16` under the consistent kinetic-energy factor
`1/2` (giving `(1/4)²` after dividing by `π`). -/
theorem interiorSingularEnergy_singleton_quarter :
    interiorSingularEnergy [1 / 4] = Real.pi / 16 := by
  rw [interiorSingularEnergy_cons, interiorSingularEnergy_nil]; ring

theorem interiorSingularEnergy_singleton_neg_quarter :
    interiorSingularEnergy [-(1 / 4)] = Real.pi / 16 := by
  rw [interiorSingularEnergy_cons, interiorSingularEnergy_nil]; ring

/-- **Exact interior splitting lower bound**: every list `l` of quarter-integer interior
singularities satisfies `(π / 4) |l.sum| ≤ interiorSingularEnergy l`. -/
theorem quarter_pi_mul_abs_sum_le_interiorSingularEnergy {l : List ℝ}
    (hl : ∀ x ∈ l, IsQuarterInt x) :
    (Real.pi / 4) * |l.sum| ≤ interiorSingularEnergy l := by
  rw [interiorSingularEnergy_eq_pi_mul_sum_sq]
  have h1 : |l.sum| / 4 ≤ (l.map fun x ↦ x ^ 2).sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha_sq := (hl a List.mem_cons_self).abs_div_four_le_sq
      have ht_sq := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      have htri := abs_add_le a t.sum
      simp only [List.sum_cons, List.map_cons]; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **Attainment of the interior lower bound**: every quarter-integer total interior index `L` is
realized by a list of `|4L|` unit singularities `±1/4` achieving `interiorSingularEnergy l =
(π / 4) |L|`. -/
theorem exists_minimal_interior_list {L : ℝ} (hL : IsQuarterInt L) :
    ∃ l : List ℝ, (∀ x ∈ l, IsQuarterInt x) ∧ l.sum = L ∧
      interiorSingularEnergy l = (Real.pi / 4) * |L| := by
  obtain ⟨q, rfl⟩ := hL
  let u : ℝ := if 0 ≤ q then 1 / 4 else -(1 / 4)
  refine ⟨List.replicate q.natAbs u, ?_, ?_, ?_⟩
  · intro x hx
    rw [(List.mem_replicate.mp hx).2]
    dsimp only [u]; split_ifs
    · exact isQuarterInt_quarter
    · exact isQuarterInt_neg_quarter
  · rw [List.sum_replicate, nsmul_eq_mul]
    dsimp only [u]; split_ifs with hq
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hq]; ring
    · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg]; ring
  · rw [interiorSingularEnergy_eq_pi_mul_sum_sq, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast,
      show u ^ 2 = 1 / 16 by dsimp only [u]; split_ifs <;> norm_num]
    ring

/-- Total singular energy combining boundary corner energy and interior singularity energy. -/
def totalSingularEnergy {m : ℕ} (α k : Fin m → ℝ) (l : List ℝ) : ℝ :=
  boundarySingularEnergy α k + interiorSingularEnergy l

/-- Definitional unfolding of `totalSingularEnergy`. -/
theorem totalSingularEnergy_def {m : ℕ} (α k : Fin m → ℝ) (l : List ℝ) :
    totalSingularEnergy α k l = boundarySingularEnergy α k + interiorSingularEnergy l := by rfl

/-- Exact equality with `π` times the normalized boundary-plus-interior objective:
`totalSingularEnergy α k l = π · (∑_i (1/2 - α_i/(2π) - k_i)² / (α_i/(2π)) + ∑_j l_j²)`. -/
theorem totalSingularEnergy_eq_pi_mul_appendix {m : ℕ} {α : Fin m → ℝ}
    (hα : ∀ i, α i ≠ 0) (k : Fin m → ℝ) (l : List ℝ) :
    totalSingularEnergy α k l =
      Real.pi *
        ((∑ i, (1 / 2 - α i / (2 * Real.pi) - k i) ^ 2 / (α i / (2 * Real.pi))) +
          (l.map fun x ↦ x ^ 2).sum) := by
  rw [totalSingularEnergy_def, boundarySingularEnergy_def,
    interiorSingularEnergy_eq_pi_mul_sum_sq, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ cornerSingularEnergy_eq_pi_mul (hα i) (k i)

/-- Reduced singular energy obtained by minimizing the interior singularity energy analytically
over all quarter-integer lists with sum `χ - ∑ i, k i`. -/
def reducedSingularEnergy {m : ℕ} (χ : ℝ) (α k : Fin m → ℝ) : ℝ :=
  boundarySingularEnergy α k + (Real.pi / 4) * |χ - ∑ i, k i|

/-- Definitional unfolding of `reducedSingularEnergy`. -/
theorem reducedSingularEnergy_def {m : ℕ} (χ : ℝ) (α k : Fin m → ℝ) :
    reducedSingularEnergy χ α k =
      boundarySingularEnergy α k + (Real.pi / 4) * |χ - ∑ i, k i| := by rfl

/-! ### Section 3: Global optimality and single-corner difference identities -/

/-- A quarter-integer configuration `(k, l)` is globally optimal for Euler characteristic `χ` and
corner angles `α` if it satisfies the Poincaré–Hopf sum `∑ i, k i + l.sum = χ` and achieves the
minimum `totalSingularEnergy` among all admissible quarter-integer configurations. -/
def IsOptimalSingularConfig {m : ℕ} (χ : ℝ) (α k : Fin m → ℝ) (l : List ℝ) : Prop :=
  (∀ i, IsQuarterInt (k i)) ∧
  (∀ x ∈ l, IsQuarterInt x) ∧
  (∑ i, k i + l.sum = χ) ∧
  ∀ (k' : Fin m → ℝ) (l' : List ℝ),
    (∀ i, IsQuarterInt (k' i)) →
    (∀ x ∈ l', IsQuarterInt x) →
    (∑ i, k' i + l'.sum = χ) →
    totalSingularEnergy α k l ≤ totalSingularEnergy α k' l'

/-- Definitional unfolding of `IsOptimalSingularConfig`. -/
theorem isOptimalSingularConfig_def {m : ℕ} (χ : ℝ) (α k : Fin m → ℝ) (l : List ℝ) :
    IsOptimalSingularConfig χ α k l ↔
      (∀ i, IsQuarterInt (k i)) ∧
      (∀ x ∈ l, IsQuarterInt x) ∧
      (∑ i, k i + l.sum = χ) ∧
      ∀ (k' : Fin m → ℝ) (l' : List ℝ),
        (∀ i, IsQuarterInt (k' i)) →
        (∀ x ∈ l', IsQuarterInt x) →
        (∑ i, k' i + l'.sum = χ) →
        totalSingularEnergy α k l ≤ totalSingularEnergy α k' l' := by rfl

private theorem IsOptimalSingularConfig.isQuarterInt_chi {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ}
    {l : List ℝ} (hopt : IsOptimalSingularConfig χ α k l) : IsQuarterInt χ := by
  rw [← hopt.2.2.1]
  exact (isQuarterInt_sum Finset.univ fun i _ ↦ hopt.1 i).add (isQuarterInt_list_sum hopt.2.1)

/-- An optimal configuration automatically attains the exact interior splitting lower bound and
minimizes `reducedSingularEnergy` over all quarter-integer boundary assignments `k'`. -/
theorem IsOptimalSingularConfig.reduced_le {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hopt : IsOptimalSingularConfig χ α k l) :
    interiorSingularEnergy l = (Real.pi / 4) * |χ - ∑ i, k i| ∧
      ∀ k' : Fin m → ℝ, (∀ i, IsQuarterInt (k' i)) →
        reducedSingularEnergy χ α k ≤ reducedSingularEnergy χ α k' := by
  have hχ := hopt.isQuarterInt_chi
  obtain ⟨hk, hl, hsum, hmin⟩ := hopt
  have hlb : (Real.pi / 4) * |χ - ∑ i, k i| ≤ interiorSingularEnergy l := by
    rw [show χ - ∑ i, k i = l.sum by linarith]
    exact quarter_pi_mul_abs_sum_le_interiorSingularEnergy hl
  obtain ⟨l₀, hl₀_qi, hl₀_sum, hl₀_en⟩ :=
    exists_minimal_interior_list (hχ.sub (isQuarterInt_sum Finset.univ fun i _ ↦ hk i))
  have hub : interiorSingularEnergy l ≤ (Real.pi / 4) * |χ - ∑ i, k i| := by
    have hcomp := hmin k l₀ hk hl₀_qi (by linarith)
    rw [totalSingularEnergy_def, totalSingularEnergy_def] at hcomp; linarith
  have hint_eq := le_antisymm hub hlb
  refine ⟨hint_eq, fun k' hk' ↦ ?_⟩
  obtain ⟨l', hl'_qi, hl'_sum, hl'_en⟩ :=
    exists_minimal_interior_list (hχ.sub (isQuarterInt_sum Finset.univ fun i _ ↦ hk' i))
  have hcomp := hmin k' l' hk' hl'_qi (by linarith)
  rw [totalSingularEnergy_def, totalSingularEnergy_def] at hcomp
  rw [reducedSingularEnergy_def, reducedSingularEnergy_def]; linarith

/-- Exact algebraic expansion of the single-corner energy difference under a `±1/4` shift. -/
private theorem cornerSingularEnergy_sub_step {α : ℝ} (hα : 0 < α) (k s : ℝ) :
    cornerSingularEnergy α (k + s / 4) - cornerSingularEnergy α k =
      (Real.pi / (2 * α)) * (Real.pi * s ^ 2 / 4 - s * (Real.pi - α - 2 * Real.pi * k)) := by
  rw [cornerSingularEnergy_def, cornerSingularEnergy_def]
  field_simp [ne_of_gt hα]; ring

/-- Single-corner optimality equivalence for increasing `k` by `1/4` with penalty `c · π/16`. -/
private theorem corner_step_pos_iff {α : ℝ} (hα : 0 < α) (k c : ℝ) :
    cornerSingularEnergy α k ≤ cornerSingularEnergy α (k + 1 / 4) + c * (Real.pi / 16) ↔
      (1 - 1 / 4) / 2 - (1 + c / 8) * (α / (2 * Real.pi)) ≤ k := by
  have hrew : (cornerSingularEnergy α (k + 1 / 4) - cornerSingularEnergy α k) +
      c * (Real.pi / 16) =
      (Real.pi ^ 2 / α) * (k - ((1 - 1 / 4) / 2 - (1 + c / 8) * (α / (2 * Real.pi)))) := by
    rw [cornerSingularEnergy_sub_step hα k 1]; field_simp [ne_of_gt hα, Real.pi_ne_zero]; ring
  rw [← sub_nonneg, show cornerSingularEnergy α (k + 1 / 4) + c * (Real.pi / 16) -
      cornerSingularEnergy α k =
      (cornerSingularEnergy α (k + 1 / 4) - cornerSingularEnergy α k) + c * (Real.pi / 16) by
    ring, hrew, mul_nonneg_iff_of_pos_left (by positivity : 0 < Real.pi ^ 2 / α), sub_nonneg]

/-- Single-corner optimality equivalence for decreasing `k` by `1/4` with penalty `c · π/16`. -/
private theorem corner_step_neg_iff {α : ℝ} (hα : 0 < α) (k c : ℝ) :
    cornerSingularEnergy α k ≤ cornerSingularEnergy α (k - 1 / 4) + c * (Real.pi / 16) ↔
      k ≤ (1 + 1 / 4) / 2 - (1 - c / 8) * (α / (2 * Real.pi)) := by
  have hdiff := cornerSingularEnergy_sub_step hα k (-1)
  rw [show k + (-1 : ℝ) / 4 = k - 1 / 4 by ring] at hdiff
  have hrew : (cornerSingularEnergy α (k - 1 / 4) - cornerSingularEnergy α k) +
      c * (Real.pi / 16) =
      (Real.pi ^ 2 / α) * (((1 + 1 / 4) / 2 - (1 - c / 8) * (α / (2 * Real.pi))) - k) := by
    rw [hdiff]; field_simp [ne_of_gt hα, Real.pi_ne_zero]; ring
  rw [← sub_nonneg, show cornerSingularEnergy α (k - 1 / 4) + c * (Real.pi / 16) -
      cornerSingularEnergy α k =
      (cornerSingularEnergy α (k - 1 / 4) - cornerSingularEnergy α k) + c * (Real.pi / 16) by
    ring, hrew, mul_nonneg_iff_of_pos_left (by positivity : 0 < Real.pi ^ 2 / α), sub_nonneg]

/-- Discrete convexity of `cornerSingularEnergy α` on quarter-integer grids: for any integer
step `s`, `E(k + s/4) - E(k) ≥ s · (E(k + 1/4) - E(k))` and
`E(k + s/4) - E(k) ≥ (-s) · (E(k - 1/4) - E(k))`. -/
private theorem cornerSingularEnergy_step_ge_linear {α : ℝ} (hα : 0 < α) (k : ℝ) (s : ℤ) :
    (s : ℝ) * (cornerSingularEnergy α (k + 1 / 4) - cornerSingularEnergy α k) ≤
        cornerSingularEnergy α (k + (s : ℝ) / 4) - cornerSingularEnergy α k ∧
      (-(s : ℝ)) * (cornerSingularEnergy α (k - 1 / 4) - cornerSingularEnergy α k) ≤
        cornerSingularEnergy α (k + (s : ℝ) / 4) - cornerSingularEnergy α k := by
  have hs := cornerSingularEnergy_sub_step hα k (s : ℝ)
  have hp := cornerSingularEnergy_sub_step hα k 1
  have hm := cornerSingularEnergy_sub_step hα k (-1)
  rw [show k + (-1 : ℝ) / 4 = k - 1 / 4 by ring] at hm
  have hprod1 : (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) := by
    exact_mod_cast (by rcases le_or_gt s 0 with h | h <;> nlinarith : (0 : ℤ) ≤ s * (s - 1))
  have hprod2 : (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) := by
    exact_mod_cast (by rcases lt_or_ge s 0 with h | h <;> nlinarith : (0 : ℤ) ≤ s * (s + 1))
  have hcoef : 0 < Real.pi ^ 2 / (8 * α) := by positivity
  refine ⟨?_, ?_⟩
  · have : (cornerSingularEnergy α (k + (s : ℝ) / 4) - cornerSingularEnergy α k) -
        (s : ℝ) * (cornerSingularEnergy α (k + 1 / 4) - cornerSingularEnergy α k) =
        (Real.pi ^ 2 / (8 * α)) * ((s : ℝ) * ((s : ℝ) - 1)) := by rw [hs, hp]; ring
    nlinarith
  · have : (cornerSingularEnergy α (k + (s : ℝ) / 4) - cornerSingularEnergy α k) -
        (-(s : ℝ)) * (cornerSingularEnergy α (k - 1 / 4) - cornerSingularEnergy α k) =
        (Real.pi ^ 2 / (8 * α)) * ((s : ℝ) * ((s : ℝ) + 1)) := by rw [hs, hm]; ring
    nlinarith

/-- Discrete convexity linear lower bound at a single corner: if `E(k ± 1/4) - E(k) ≥ ±(c·π/16)`,
then `E(k') - E(k) ≥ (c · π/4) · (k' - k)` for every quarter-integer `k'`. -/
private theorem cornerSingularEnergy_sub_ge_mul_of_step {α k k' c : ℝ}
    (hα : 0 < α) (hk : IsQuarterInt k) (hk' : IsQuarterInt k')
    (hpos : c * (Real.pi / 16) ≤ cornerSingularEnergy α (k + 1 / 4) - cornerSingularEnergy α k)
    (hneg : -(c * (Real.pi / 16)) ≤
      cornerSingularEnergy α (k - 1 / 4) - cornerSingularEnergy α k) :
    (c * (Real.pi / 4)) * (k' - k) ≤
      cornerSingularEnergy α k' - cornerSingularEnergy α k := by
  obtain ⟨p, hp⟩ := hk; obtain ⟨q, hq⟩ := hk'
  set s : ℤ := q - p
  have hk'_eq : k' = k + (s : ℝ) / 4 := by rw [hp, hq]; simp only [s]; push_cast; ring
  have hconv := cornerSingularEnergy_step_ge_linear hα k s
  rw [show k' - k = (s : ℝ) / 4 by linarith, hk'_eq]
  rcases le_total (0 : ℤ) s with hs0 | hs0
  · have : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
    nlinarith [hconv.1]
  · have : (s : ℝ) ≤ 0 := by exact_mod_cast hs0
    nlinarith [hconv.2]

/-- Sum of an updated function on `Fin m`: `∑ i, update k f (k f + δ) i = (∑ i, k i) + δ`. -/
private theorem sum_update_add {m : ℕ} (k : Fin m → ℝ) (f : Fin m) (δ : ℝ) :
    ∑ i, Function.update k f (k f + δ) i = (∑ i, k i) + δ := by
  linarith [sum_update_fn (fun _ x ↦ x) k f (k f + δ)]

/-- Single-corner optimality inequality obtained by perturbing `k f` by a quarter-integer step `δ`
in `reducedSingularEnergy`. -/
private theorem cornerSingularEnergy_le_update_step {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ}
    {l : List ℝ} (hopt : IsOptimalSingularConfig χ α k l) (f : Fin m) {δ : ℝ}
    (hδ : IsQuarterInt δ) :
    cornerSingularEnergy (α f) (k f) ≤
      cornerSingularEnergy (α f) (k f + δ) +
        (Real.pi / 4) * (|χ - ((∑ i, k i) + δ)| - |χ - ∑ i, k i|) := by
  classical
  have hupd : ∀ i, IsQuarterInt (Function.update k f (k f + δ) i) := fun i ↦ by
    by_cases hi : i = f
    · subst hi; rw [Function.update_self]; exact (hopt.1 i).add hδ
    · rw [Function.update_of_ne hi]; exact hopt.1 i
  have hle := hopt.reduced_le.2 (Function.update k f (k f + δ)) hupd
  rw [reducedSingularEnergy_def, reducedSingularEnergy_def, boundarySingularEnergy_update,
    sum_update_add] at hle
  linarith

/-! ### Section 4: Theorems 3.2.1, 3.2.2, and 3.2.3 -/

/-- **Balanced boundary singularities optimality bounds.**
For an optimal quarter-integer configuration `(k, l)` with `∑ i, k i = χ`, every boundary corner
`f` with interior angle `α f > 0` satisfies
`(1 - 1/4)/2 - (1 + 1/8)(α_f / (2π)) ≤ k_f ≤ (1 + 1/4)/2 - (1 - 1/8)(α_f / (2π))`. -/
theorem optimal_balanced_bounds {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hα : ∀ i, 0 < α i) (hopt : IsOptimalSingularConfig χ α k l)
    (hbal : ∑ i, k i = χ) (f : Fin m) :
    (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α f / (2 * Real.pi)) ≤ k f ∧
      k f ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α f / (2 * Real.pi)) := by
  have hpos := cornerSingularEnergy_le_update_step hopt f isQuarterInt_quarter
  have hneg := cornerSingularEnergy_le_update_step hopt f isQuarterInt_neg_quarter
  rw [hbal, sub_self, abs_zero, show χ - (χ + 1 / 4) = -(1 / 4 : ℝ) by ring, abs_neg,
    abs_of_pos (by norm_num)] at hpos
  rw [hbal, sub_self, abs_zero, show k f + -(1 / 4) = k f - 1 / 4 by ring,
    show χ - (χ + -(1 / 4)) = (1 / 4 : ℝ) by ring, abs_of_pos (by norm_num)] at hneg
  exact ⟨(corner_step_pos_iff (hα f) (k f) 1).1 (by linarith),
    (corner_step_neg_iff (hα f) (k f) 1).1 (by linarith)⟩

/-- **Scarce boundary singularities optimality bounds.**
For an optimal quarter-integer configuration `(k, l)` with `∑ i, k i < χ`, every boundary corner
`f` with interior angle `α f > 0` satisfies
`(1 - 1/4)/2 - (1 - 1/8)(α_f / (2π)) ≤ k_f ≤ (1 + 1/4)/2 - (1 - 1/8)(α_f / (2π))`. -/
theorem optimal_scarce_bounds {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hα : ∀ i, 0 < α i) (hopt : IsOptimalSingularConfig χ α k l)
    (hscarce : ∑ i, k i < χ) (f : Fin m) :
    (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α f / (2 * Real.pi)) ≤ k f ∧
      k f ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α f / (2 * Real.pi)) := by
  have hgap : (1 / 4 : ℝ) ≤ χ - ∑ i, k i :=
    (isQuarterInt_sum Finset.univ fun i _ ↦ hopt.1 i).quarter_le_sub_of_lt
      hopt.isQuarterInt_chi hscarce
  have habs0 : |χ - ∑ i, k i| = χ - ∑ i, k i := abs_of_pos (by linarith)
  have hpos := cornerSingularEnergy_le_update_step hopt f isQuarterInt_quarter
  have hneg := cornerSingularEnergy_le_update_step hopt f isQuarterInt_neg_quarter
  rw [habs0, show χ - ((∑ i, k i) + 1 / 4) = χ - ∑ i, k i - 1 / 4 by ring,
    abs_of_nonneg (by linarith)] at hpos
  rw [habs0, show k f + -(1 / 4) = k f - 1 / 4 by ring,
    show χ - ((∑ i, k i) + -(1 / 4)) = χ - ∑ i, k i + 1 / 4 by ring,
    abs_of_pos (by linarith)] at hneg
  have hlo := (corner_step_pos_iff (hα f) (k f) (-1)).1 (by linarith)
  have hhi := (corner_step_neg_iff (hα f) (k f) 1).1 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Excess boundary singularities optimality bounds.**
For an optimal quarter-integer configuration `(k, l)` with `∑ i, k i > χ`, every boundary corner
`f` with interior angle `α f > 0` satisfies
`(1 - 1/4)/2 - (1 + 1/8)(α_f / (2π)) ≤ k_f ≤ (1 + 1/4)/2 - (1 + 1/8)(α_f / (2π))`. -/
theorem optimal_excess_bounds {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hα : ∀ i, 0 < α i) (hopt : IsOptimalSingularConfig χ α k l)
    (hexcess : χ < ∑ i, k i) (f : Fin m) :
    (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α f / (2 * Real.pi)) ≤ k f ∧
      k f ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α f / (2 * Real.pi)) := by
  have hgap : (1 / 4 : ℝ) ≤ (∑ i, k i) - χ :=
    hopt.isQuarterInt_chi.quarter_le_sub_of_lt
      (isQuarterInt_sum Finset.univ fun i _ ↦ hopt.1 i) hexcess
  have habs0 : |χ - ∑ i, k i| = (∑ i, k i) - χ := by rw [abs_of_neg (by linarith)]; ring
  have hpos := cornerSingularEnergy_le_update_step hopt f isQuarterInt_quarter
  have hneg := cornerSingularEnergy_le_update_step hopt f isQuarterInt_neg_quarter
  rw [habs0, abs_of_neg (by linarith : χ - ((∑ i, k i) + 1 / 4) < 0)] at hpos
  rw [habs0, show k f + -(1 / 4) = k f - 1 / 4 by ring,
    abs_of_nonpos (by linarith : χ - ((∑ i, k i) + -(1 / 4)) ≤ 0)] at hneg
  have hlo := (corner_step_pos_iff (hα f) (k f) 1).1 (by linarith)
  have hhi := (corner_step_neg_iff (hα f) (k f) (-1)).1 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-! ### Section 5: Global minimizer existence and discrete-convexity sufficiency -/

/-- **Global existence of an optimal singular configuration**: for any quarter-integer Euler
characteristic `χ` and positive boundary corner angles `α`, there exists a quarter-integer
configuration `(k, l)` minimizing `totalSingularEnergy α k l` subject to
`∑ i, k i + l.sum = χ`. -/
theorem exists_isOptimalSingularConfig {m : ℕ} {χ : ℝ} (hχ : IsQuarterInt χ)
    {α : Fin m → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ (k : Fin m → ℝ) (l : List ℝ), IsOptimalSingularConfig χ α k l := by
  classical
  set B : ℝ := reducedSingularEnergy χ α (fun _ ↦ 0)
  have hB_nonneg : 0 ≤ B := by
    rw [show B = boundarySingularEnergy α (fun _ ↦ 0) +
        (Real.pi / 4) * |χ - ∑ _ : Fin m, (0 : ℝ)| from reducedSingularEnergy_def _ _ _]
    have := boundarySingularEnergy_nonneg hα (fun _ ↦ 0); have := Real.pi_pos; positivity
  let term : Fin m → ℝ := fun i ↦ (|Real.pi - α i| + 2 * α i * B + 1) / (Real.pi / 2)
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ i, term i)
  let S : Finset (Fin m → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hzero_mem : (fun _ : Fin m ↦ (0 : ℤ)) ∈ S :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr (by omega)
  let obj : (Fin m → ℤ) → ℝ := fun q ↦ reducedSingularEnergy χ α (fun i ↦ (q i : ℝ) / 4)
  obtain ⟨qStar, _, hqStar_min⟩ := Finset.exists_min_image S obj ⟨fun _ ↦ 0, hzero_mem⟩
  let kStar : Fin m → ℝ := fun i ↦ (qStar i : ℝ) / 4
  have hkStar_qi : ∀ i, IsQuarterInt (kStar i) := fun i ↦ ⟨qStar i, rfl⟩
  have hqStar_le_B : reducedSingularEnergy χ α kStar ≤ B := by
    have hzero_eq : (fun _ : Fin m ↦ ((0 : ℤ) : ℝ) / 4) = fun _ ↦ (0 : ℝ) := by ext _; simp
    simpa only [obj, kStar, hzero_eq, B] using hqStar_min (fun _ ↦ 0) hzero_mem
  have hred_min : ∀ k' : Fin m → ℝ, (∀ i, IsQuarterInt (k' i)) →
      reducedSingularEnergy χ α kStar ≤ reducedSingularEnergy χ α k' := by
    intro k' hk'
    by_cases hle : reducedSingularEnergy χ α k' ≤ B
    · choose q' hq' using hk'
      have hq'_mem : q' ∈ S := Fintype.mem_piFinset.mpr fun i ↦ by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hαi : 0 < α i := hα i
        have hcorner_le_B : cornerSingularEnergy (α i) (k' i) ≤ B := by
          have h1 : cornerSingularEnergy (α i) (k' i) ≤ boundarySingularEnergy α k' :=
            Finset.single_le_sum (fun j _ ↦ cornerSingularEnergy_nonneg (hα j) (k' j))
              (Finset.mem_univ i)
          rw [reducedSingularEnergy_def] at hle
          have : 0 ≤ (Real.pi / 4) * |χ - ∑ j, k' j| := by positivity
          linarith
        set u : ℝ := Real.pi - α i - (Real.pi / 2) * (q' i : ℝ)
        have hsq : u ^ 2 ≤ 2 * α i * B := by
          rw [cornerSingularEnergy_def, hq' i] at hcorner_le_B
          have hmul := (div_le_iff₀ (by linarith : 0 < 2 * α i)).mp hcorner_le_B
          rw [show Real.pi - α i - (q' i : ℝ) / 4 * (2 * Real.pi) = u by dsimp [u]; ring] at hmul
          linarith
        have hu : |u| ≤ u ^ 2 + 1 := abs_le.mpr
          ⟨by nlinarith [sq_nonneg (u + 1 / 2)], by nlinarith [sq_nonneg (u - 1 / 2)]⟩
        have hq_le_term : |(q' i : ℝ)| ≤ term i := by
          have h2 : |(Real.pi / 2) * (q' i : ℝ)| ≤ |Real.pi - α i| + |u| := by
            rw [show (Real.pi / 2) * (q' i : ℝ) = (Real.pi - α i) - u by dsimp [u]; ring]
            exact abs_sub (Real.pi - α i) u
          rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)] at h2
          exact (le_div_iff₀ (by positivity : 0 < Real.pi / 2)).mpr (by linarith)
        have hterm_le_sum : term i ≤ ∑ j, term j :=
          Finset.single_le_sum (fun j _ ↦ by have := hα j; dsimp [term]; positivity)
            (Finset.mem_univ i)
        have hbounds := abs_le.mp (le_trans (le_trans hq_le_term hterm_le_sum) hM)
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast (by push_cast; exact hbounds.1 : ((-(M : ℤ) : ℤ) : ℝ) ≤ (q' i : ℝ))
        · exact_mod_cast (by push_cast; exact hbounds.2 : (q' i : ℝ) ≤ ((M : ℤ) : ℝ))
      have hk'_eq : (fun i ↦ (q' i : ℝ) / 4) = k' := funext fun i ↦ (hq' i).symm
      simpa only [obj, kStar, hk'_eq] using hqStar_min q' hq'_mem
    · push Not at hle; exact le_trans hqStar_le_B hle.le
  obtain ⟨lStar, hlStar_qi, hlStar_sum, hlStar_en⟩ :=
    exists_minimal_interior_list (hχ.sub (isQuarterInt_sum Finset.univ fun i _ ↦ hkStar_qi i))
  refine ⟨kStar, lStar, hkStar_qi, hlStar_qi, by linarith, fun k' l' hk' hl' hsum' ↦ ?_⟩
  have hred_le := hred_min k' hk'
  have hint' : (Real.pi / 4) * |χ - ∑ i, k' i| ≤ interiorSingularEnergy l' := by
    rw [show χ - ∑ i, k' i = l'.sum by linarith]
    exact quarter_pi_mul_abs_sum_le_interiorSingularEnergy hl'
  rw [totalSingularEnergy_def, totalSingularEnergy_def]
  rw [reducedSingularEnergy_def, reducedSingularEnergy_def] at hred_le
  linarith

/-- Shared subgradient global sufficiency lemma for the scarce (`c = 1`) and excess (`c = -1`)
regimes via discrete convexity. -/
private theorem isOptimalSingularConfig_of_step_bounds {m : ℕ} {χ c : ℝ} {α k : Fin m → ℝ}
    {l : List ℝ} (hα : ∀ i, 0 < α i) (hk : ∀ i, IsQuarterInt (k i))
    (hl : ∀ x ∈ l, IsQuarterInt x) (hsum : ∑ i, k i + l.sum = χ)
    (hlmin : interiorSingularEnergy l = (Real.pi / 4) * |l.sum|)
    (hc_abs : |c| = 1) (hsign : 0 ≤ c * l.sum)
    (hpos : ∀ i, c * (Real.pi / 16) ≤
      cornerSingularEnergy (α i) (k i + 1 / 4) - cornerSingularEnergy (α i) (k i))
    (hneg : ∀ i, -(c * (Real.pi / 16)) ≤
      cornerSingularEnergy (α i) (k i - 1 / 4) - cornerSingularEnergy (α i) (k i)) :
    IsOptimalSingularConfig χ α k l := by
  refine ⟨hk, hl, hsum, fun k' l' hk' hl' hsum' ↦ ?_⟩
  have hbdry : (c * (Real.pi / 4)) * (∑ i, k' i - ∑ i, k i) ≤
      boundarySingularEnergy α k' - boundarySingularEnergy α k := by
    have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      cornerSingularEnergy_sub_ge_mul_of_step (hα i) (hk i) (hk' i) (hpos i) (hneg i)
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_step
    simpa only [boundarySingularEnergy_def] using hsum_step
  have hint' := quarter_pi_mul_abs_sum_le_interiorSingularEnergy hl'
  have hl_abs : |l.sum| = c * l.sum := by
    rw [← one_mul |l.sum|, ← hc_abs, ← abs_mul, abs_of_nonneg hsign]
  have hl'_abs : c * l'.sum ≤ |l'.sum| := by
    simpa only [abs_mul, hc_abs, one_mul] using le_abs_self (c * l'.sum)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcomb : (c * (Real.pi / 4)) * (∑ i, k' i - ∑ i, k i) +
      (Real.pi / 4) * (c * l'.sum - c * l.sum) = 0 := by
    have hbal : (∑ i, k' i - ∑ i, k i) + (l'.sum - l.sum) = 0 := by linarith
    calc _ = (c * (Real.pi / 4)) * ((∑ i, k' i - ∑ i, k i) + (l'.sum - l.sum)) := by ring
      _ = 0 := by rw [hbal, mul_zero]
  rw [totalSingularEnergy_def, totalSingularEnergy_def]
  nlinarith

/-- **Global sufficiency in the scarce regime**: if `(k, l)` is admissible with `∑ i, k i ≤ χ`,
minimal interior energy `(π/4) |l.sum|`, and every corner satisfies the scarce optimality bounds,
then `(k, l)` is globally optimal. -/
theorem isOptimalSingularConfig_of_scarce_bounds {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hα : ∀ i, 0 < α i) (hk : ∀ i, IsQuarterInt (k i)) (hl : ∀ x ∈ l, IsQuarterInt x)
    (hsum : ∑ i, k i + l.sum = χ) (hlmin : interiorSingularEnergy l = (Real.pi / 4) * |l.sum|)
    (hle : ∑ i, k i ≤ χ)
    (hbnd : ∀ f,
      (1 - 1 / 4) / 2 - (1 - 1 / 8) * (α f / (2 * Real.pi)) ≤ k f ∧
        k f ≤ (1 + 1 / 4) / 2 - (1 - 1 / 8) * (α f / (2 * Real.pi))) :
    IsOptimalSingularConfig χ α k l :=
  isOptimalSingularConfig_of_step_bounds hα hk hl hsum hlmin
    (c := 1) (by norm_num) (by linarith)
    (fun i ↦ by
      have := (corner_step_pos_iff (hα i) (k i) (-1)).2 (by linarith [(hbnd i).1]); linarith)
    (fun i ↦ by
      have := (corner_step_neg_iff (hα i) (k i) 1).2 (by linarith [(hbnd i).2]); linarith)

/-- **Global sufficiency in the excess regime**: if `(k, l)` is admissible with `χ ≤ ∑ i, k i`,
minimal interior energy `(π/4) |l.sum|`, and every corner satisfies the excess optimality bounds,
then `(k, l)` is globally optimal. -/
theorem isOptimalSingularConfig_of_excess_bounds {m : ℕ} {χ : ℝ} {α k : Fin m → ℝ} {l : List ℝ}
    (hα : ∀ i, 0 < α i) (hk : ∀ i, IsQuarterInt (k i)) (hl : ∀ x ∈ l, IsQuarterInt x)
    (hsum : ∑ i, k i + l.sum = χ) (hlmin : interiorSingularEnergy l = (Real.pi / 4) * |l.sum|)
    (hge : χ ≤ ∑ i, k i)
    (hbnd : ∀ f,
      (1 - 1 / 4) / 2 - (1 + 1 / 8) * (α f / (2 * Real.pi)) ≤ k f ∧
        k f ≤ (1 + 1 / 4) / 2 - (1 + 1 / 8) * (α f / (2 * Real.pi))) :
    IsOptimalSingularConfig χ α k l :=
  isOptimalSingularConfig_of_step_bounds hα hk hl hsum hlmin
    (c := -1) (by norm_num) (by linarith)
    (fun i ↦ by
      have := (corner_step_pos_iff (hα i) (k i) 1).2 (by linarith [(hbnd i).1]); linarith)
    (fun i ↦ by
      have := (corner_step_neg_iff (hα i) (k i) (-1)).2 (by linarith [(hbnd i).2]); linarith)

end Papers.arxiv_2010_16381

end
