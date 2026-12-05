module

public import Papers.arxiv_2012_15121.GrassmannYangBaxter

/-!
# The Classical Rational Adler Map

This module formalizes the classical Adler map `R_{a,b}` (`\eqref{Adler map}`) from Section 3 of
P. Adamopoulou, S. Konstantinou-Rizos, and G. Papamikos, "Integrable
extensions of Adler's map via Grassmann algebras" (`arXiv:2012.15121v1`), together with its
involutivity, 2-periodicity, Casimir conservation, and parametric Yang--Baxter property.

## Main declarations

- `Papers.arxiv_2012_15121.classicalAdlerMap`: the rational Adler map
  `R_{a,b}(x, y) = (y + (a - b)/(x + y), x + (b - a)/(x + y))` on `F \times F`.
- `Papers.arxiv_2012_15121.classicalAdlerMap_sum`,
  `Papers.arxiv_2012_15121.classicalAdlerMap_involutive`,
  `Papers.arxiv_2012_15121.classicalAdlerMap_iterate`: conservation of `x + y`, involutivity,
  and closed-form 2-periodic `k`-th iterate on `x + y \neq 0`.
- `Papers.arxiv_2012_15121.classicalAdlerMap_casimir`: conservation of `a x + b y + x y (x + y)`.
- `Papers.arxiv_2012_15121.classicalAdlerYBDomain`,
  `Papers.arxiv_2012_15121.classicalAdlerMap_isParametricYangBaxter`: non-degeneracy domain and
  the parametric Yang--Baxter equation for `R_{a,b}`.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 3 `\label{Adler_map}`
  and Section 4 `\label{Adler-Int}`):
  - `\eqref{Adler map}`: `classicalAdlerMap`, `classicalAdlerMap_involutive`,
    `classicalAdlerMap_casimir`, `classicalAdlerMap_isParametricYangBaxter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15121

section ClassicalAdler

/-- The classical rational Adler map `R_{a,b}(x, y) = (y + (a - b)/(x + y), x + (b - a)/(x + y))`
on `F \times F`. -/
def classicalAdlerMap {F : Type*} [Field F] (a b : F) (p : F × F) : F × F :=
  (p.2 + (a - b) / (p.1 + p.2), p.1 + (b - a) / (p.1 + p.2))

/-- Definitional unfolding of `classicalAdlerMap`. -/
theorem classicalAdlerMap_def {F : Type*} [Field F] (a b : F) (p : F × F) :
    classicalAdlerMap a b p =
      (p.2 + (a - b) / (p.1 + p.2), p.1 + (b - a) / (p.1 + p.2)) := by
  rw [classicalAdlerMap]

/-- Componentwise evaluation of `classicalAdlerMap`. -/
@[simp]
theorem classicalAdlerMap_apply {F : Type*} [Field F] (a b x y : F) :
    classicalAdlerMap a b (x, y) =
      (y + (a - b) / (x + y), x + (b - a) / (x + y)) := by
  rw [classicalAdlerMap]

/-- Conservation of the coordinate sum `u + v = x + y` under `R_{a,b}`. -/
theorem classicalAdlerMap_sum {F : Type*} [Field F] (a b x y : F) :
    (classicalAdlerMap a b (x, y)).1 + (classicalAdlerMap a b (x, y)).2 = x + y := by
  simp only [classicalAdlerMap_apply]
  ring

/-- Involutivity `R_{a,b}(R_{a,b}(x, y)) = (x, y)` whenever `x + y \neq 0`. -/
theorem classicalAdlerMap_involutive {F : Type*} [Field F] {a b x y : F} (hxy : x + y ≠ 0) :
    classicalAdlerMap a b (classicalAdlerMap a b (x, y)) = (x, y) := by
  have hsum : (y + (a - b) / (x + y)) + (x + (b - a) / (x + y)) = x + y := by ring
  simp only [classicalAdlerMap_apply, hsum, Prod.mk.injEq]
  constructor <;> field_simp [hxy] <;> ring

/-- Explicit 2-periodic formula for the `k`-th iterate `R_{a,b}^k(x, y)` when `x + y \neq 0`. -/
theorem classicalAdlerMap_iterate {F : Type*} [Field F] {a b x y : F} (hxy : x + y ≠ 0) (k : ℕ) :
    (classicalAdlerMap a b)^[k] (x, y) =
      if Even k then (x, y) else classicalAdlerMap a b (x, y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hk : Even k
    · have hk1 : ¬Even (k + 1) := by
        rw [Nat.not_even_iff_odd]
        exact hk.add_one
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := by
        rw [Nat.not_even_iff_odd] at hk
        exact hk.add_one
      simp only [hk, hk1, ↓reduceIte]
      exact classicalAdlerMap_involutive hxy

/-- Conservation of the polynomial invariant `C_2(x, y) = a x + b y + x y (x + y)` under
`R_{a,b}` when `x + y \neq 0`. -/
theorem classicalAdlerMap_casimir {F : Type*} [Field F] {a b x y : F} (hxy : x + y ≠ 0) :
    let uv := classicalAdlerMap a b (x, y)
    a * uv.1 + b * uv.2 + uv.1 * uv.2 * (uv.1 + uv.2) = a * x + b * y + x * y * (x + y) := by
  dsimp only
  simp only [classicalAdlerMap_apply]
  field_simp [hxy]
  ring

/-- Non-degeneracy domain for the parametric Yang--Baxter equation of the classical Adler map. -/
def classicalAdlerYBDomain (F : Type*) [Field F] (a b c : F) : Set (F × F × F) :=
  {t | t.1 + t.2.1 ≠ 0 ∧ t.2.1 + t.2.2 ≠ 0 ∧
    (t.1 + t.2.1) * (t.2.1 + t.2.2) + (a - b) ≠ 0 ∧
    (t.1 + t.2.1) * (t.2.1 + t.2.2) - (b - c) ≠ 0}

/-- Membership characterization for `classicalAdlerYBDomain`. -/
@[simp]
theorem mem_classicalAdlerYBDomain_iff {F : Type*} [Field F] {a b c : F} {t : F × F × F} :
    t ∈ classicalAdlerYBDomain F a b c ↔
      t.1 + t.2.1 ≠ 0 ∧ t.2.1 + t.2.2 ≠ 0 ∧
        (t.1 + t.2.1) * (t.2.1 + t.2.2) + (a - b) ≠ 0 ∧
        (t.1 + t.2.1) * (t.2.1 + t.2.2) - (b - c) ≠ 0 := by
  rw [classicalAdlerYBDomain, Set.mem_ofPred_eq]

/-- The classical Adler map satisfies the parametric Yang--Baxter equation on
`classicalAdlerYBDomain F a b c`. -/
theorem classicalAdlerMap_isParametricYangBaxter (F : Type*) [Field F] :
    IsParametricYangBaxterOn (classicalAdlerMap (F := F)) (classicalAdlerYBDomain F) := by
  rw [isParametricYangBaxterOn_iff]
  rintro a b c ⟨x, y, z⟩ ht
  rw [mem_classicalAdlerYBDomain_iff] at ht
  rcases ht with ⟨hxy, hyz, hab, hbc⟩
  have h1_eq : x + (y + (c - b) / (y + z)) = ((x + y) * (y + z) - (b - c)) / (y + z) := by
    field_simp [hyz]
    ring
  have h2_eq : (y + (c - b) / (y + z) + (a - c) / (x + (y + (c - b) / (y + z)))) +
      (z + (b - c) / (y + z)) =
      (y + z) * ((x + y) * (y + z) + (a - b)) / ((x + y) * (y + z) - (b - c)) := by
    rw [h1_eq, div_div_eq_mul_div]
    apply mul_right_cancel₀ (mul_ne_zero hyz hbc)
    calc
      (y + (c - b) / (y + z) + (a - c) * (y + z) / ((x + y) * (y + z) - (b - c)) +
          (z + (b - c) / (y + z))) * ((y + z) * ((x + y) * (y + z) - (b - c)))
        = (y + z) * ((y + z) * ((x + y) * (y + z) - (b - c))) +
            ((c - b) / (y + z) * (y + z) + (b - c) / (y + z) * (y + z)) *
              ((x + y) * (y + z) - (b - c)) +
            (a - c) * (y + z) / ((x + y) * (y + z) - (b - c)) *
              ((x + y) * (y + z) - (b - c)) * (y + z) := by ring
      _ = (y + z) * ((y + z) * ((x + y) * (y + z) - (b - c))) + ((c - b) + (b - c)) *
            ((x + y) * (y + z) - (b - c)) + (a - c) * (y + z) * (y + z) := by
          rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hbc]
      _ = (y + z) * ((x + y) * (y + z) + (a - b)) * (y + z) := by ring
      _ = (y + z) * ((x + y) * (y + z) + (a - b)) / ((x + y) * (y + z) - (b - c)) *
            ((y + z) * ((x + y) * (y + z) - (b - c))) := by
          rw [mul_comm (y + z) ((x + y) * (y + z) - (b - c)), ← mul_assoc, div_mul_cancel₀ _ hbc]
  have h3_eq : y + (a - b) / (x + y) + z = ((x + y) * (y + z) + (a - b)) / (x + y) := by
    field_simp [hxy]
    ring
  have h4_eq : x + (b - a) / (x + y) +
      (y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z)) =
      (x + y) * ((x + y) * (y + z) - (b - c)) / ((x + y) * (y + z) + (a - b)) := by
    rw [h3_eq, div_div_eq_mul_div]
    field_simp [hxy, hab]
    ring
  simp only [map12_apply, map23_apply, map13_apply, classicalAdlerMap_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2_eq, h3_eq, div_div_eq_mul_div, div_div_eq_mul_div]
    set P := (x + y) * (y + z) - (b - c)
    set Q := (x + y) * (y + z) + (a - b)
    have hQ : Q ≠ 0 := hab
    apply mul_right_cancel₀ (mul_ne_zero hyz hQ)
    calc
      (z + (b - c) / (y + z) + (a - b) * P / ((y + z) * Q)) * ((y + z) * Q)
        = (z * (y + z) + (b - c) / (y + z) * (y + z)) * Q +
            (a - b) * P / ((y + z) * Q) * ((y + z) * Q) := by ring
      _ = (z * (y + z) + (b - c)) * Q + (a - b) * P := by
          rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ (mul_ne_zero hyz hQ)]
      _ = z * (y + z) * Q + (a - c) * (x + y) * (y + z) := by
          dsimp only [P, Q]; ring
      _ = (z + (a - c) * (x + y) / Q) * ((y + z) * Q) := by
          have : (z + (a - c) * (x + y) / Q) * ((y + z) * Q) =
              z * (y + z) * Q + (a - c) * (x + y) / Q * Q * (y + z) := by ring
          rw [this, div_mul_cancel₀ _ hQ]
  · rw [h2_eq, h4_eq, h1_eq, h3_eq, div_div_eq_mul_div, div_div_eq_mul_div,
      div_div_eq_mul_div, div_div_eq_mul_div]
    set P := (x + y) * (y + z) - (b - c)
    set Q := (x + y) * (y + z) + (a - b)
    have hP : P ≠ 0 := hbc
    have hQ : Q ≠ 0 := hab
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hxy hyz) hP) hQ)
    calc
      (y + (c - b) / (y + z) + (a - c) * (y + z) / P + (b - a) * P / ((y + z) * Q)) *
          ((x + y) * (y + z) * P * Q)
        = (((y * (y + z) + (c - b) / (y + z) * (y + z)) * P +
            (a - c) * (y + z) / P * P * (y + z)) * Q +
            (b - a) * P / ((y + z) * Q) * ((y + z) * Q) * P) * (x + y) := by ring
      _ = (((y * (y + z) + (c - b)) * P + (a - c) * (y + z) * (y + z)) * Q +
            (b - a) * P * P) * (x + y) := by
          rw [div_mul_cancel₀ _ hyz, div_mul_cancel₀ _ hP,
            div_mul_cancel₀ _ (mul_ne_zero hyz hQ)]
      _ = (((y * (x + y) + (a - b)) * Q + (c - a) * (x + y) * (x + y)) * P +
            (b - c) * Q * Q) * (y + z) := by
          dsimp only [P, Q]; ring
      _ = (y + (a - b) / (x + y) + (c - a) * (x + y) / Q + (b - c) * Q / ((x + y) * P)) *
            ((x + y) * (y + z) * P * Q) := by
          have : (y + (a - b) / (x + y) + (c - a) * (x + y) / Q + (b - c) * Q / ((x + y) * P)) *
              ((x + y) * (y + z) * P * Q) =
              (((y * (x + y) + (a - b) / (x + y) * (x + y)) * Q +
                (c - a) * (x + y) / Q * Q * (x + y)) * P +
                (b - c) * Q / ((x + y) * P) * ((x + y) * P) * Q) * (y + z) := by ring
          rw [this, div_mul_cancel₀ _ hxy, div_mul_cancel₀ _ hQ,
            div_mul_cancel₀ _ (mul_ne_zero hxy hP)]
  · have hlhs : x + (c - a) / (x + (y + (c - b) / (y + z))) =
        (x * ((x + y) * (y + z) - (b - c)) + (c - a) * (y + z)) /
          ((x + y) * (y + z) - (b - c)) := by
      rw [h1_eq]
      field_simp [hyz, hbc, div_ne_zero hbc hyz]
    have hrhs : x + (b - a) / (x + y) +
        (c - b) / (x + (b - a) / (x + y) +
          (y + (a - b) / (x + y) + (c - a) / (y + (a - b) / (x + y) + z))) =
        (x * ((x + y) * (y + z) - (b - c)) + (c - a) * (y + z)) /
          ((x + y) * (y + z) - (b - c)) := by
      rw [h4_eq, div_div_eq_mul_div]
      apply mul_right_cancel₀ (mul_ne_zero hxy hbc)
      calc
        (x + (b - a) / (x + y) +
            (c - b) * ((x + y) * (y + z) + (a - b)) / ((x + y) * ((x + y) * (y + z) - (b - c)))) *
            ((x + y) * ((x + y) * (y + z) - (b - c)))
          = (x * (x + y) + (b - a) / (x + y) * (x + y)) * ((x + y) * (y + z) - (b - c)) +
              (c - b) * ((x + y) * (y + z) + (a - b)) := by
            rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero hxy hbc)]; ring
        _ = (x * (x + y) + (b - a)) * ((x + y) * (y + z) - (b - c)) +
              (c - b) * ((x + y) * (y + z) + (a - b)) := by
            rw [div_mul_cancel₀ _ hxy]
        _ = (x * ((x + y) * (y + z) - (b - c)) + (c - a) * (y + z)) * (x + y) := by ring
        _ = (x * ((x + y) * (y + z) - (b - c)) + (c - a) * (y + z)) /
              ((x + y) * (y + z) - (b - c)) * ((x + y) * ((x + y) * (y + z) - (b - c))) := by
            rw [mul_comm (x + y) ((x + y) * (y + z) - (b - c)), ← mul_assoc, div_mul_cancel₀ _ hbc]
    rw [hlhs, hrhs]

end ClassicalAdler

end Papers.arxiv_2012_15121
