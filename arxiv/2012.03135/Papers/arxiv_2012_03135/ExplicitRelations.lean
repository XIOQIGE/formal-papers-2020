module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.WronskiRecurrence

/-!
# Explicit Determinant and Composition Relations Between $D_r$ and $H_l$

This module formalizes the explicit algebraic relations between the Ruijsenaars difference
operators $D_r$ and the higher-order Noumi--Sano difference operators $H_l$ inside the commutative
subalgebra $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$, together with concrete non-vacuity and
errata counterexample witnesses.

## Main declarations

* `Papers.arxiv_2012_03135.rescaledRuijsenaarsOp`: rescaled Ruijsenaars operator
  $D_r^{(l)} = \frac{[r\kappa + (l - r)\delta]}{[l\delta]} D_r$, with normalized Wronski
  recurrences `normalized_wronski_alt` and `higherRuijsenaarsOp_eq_sum_rescaled`.
* `Papers.arxiv_2012_03135.wronskiSystemMatrix` and
  `Papers.arxiv_2012_03135.wronskiSystemMatrix_mulVec`: unit-lower-triangular matrix form of the
  normalized Wronski recurrence over $\mathcal{R}$.
* `Papers.arxiv_2012_03135.ruijsenaarsCommRing`: exposed `CommRing` structure on
  `ruijsenaarsSubalgebra f n δ κ` definitionally extending its canonical `Ring` instance.
* `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_det`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_det_ite`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_det_rescaled`,
  `Papers.arxiv_2012_03135.ruijsenaarsOp_eq_det`, and
  `Papers.arxiv_2012_03135.ruijsenaarsOp_eq_det_ite`: forward and converse Hessenberg determinant
  formulas expressing $H_l$ in terms of $D_r$ and $D_l$ in terms of $H_r$.
* `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_sum_compositions`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_sum_rescaled_compositions`,
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_sum_chains`, and
  `Papers.arxiv_2012_03135.higherRuijsenaarsOp_eq_sum_chains_reverse`: explicit expansion of
  $H_l$ over compositions $r_1 + \cdots + r_d = l$ ($r_i \ge 1$) and strictly increasing chains
  $0 = l_0 < l_1 < \cdots < l_d = l$ in both ascending and descending factor orders.
* `Papers.arxiv_2012_03135.not_wronski_recurrence_three_literal_plus`,
  `Papers.arxiv_2012_03135.not_higherRuijsenaarsOp_three_literal_kappa_add_delta`,
  `Papers.arxiv_2012_03135.not_higherRuijsenaarsOp_two_eq_det_literal_bottom_left`, and
  `Papers.arxiv_2012_03135.jacobiOddTheta_higherRuijsenaarsOp_two_eq_det`: compiling rational
  errata counterexamples and elliptic Jacobi-theta non-vacuity witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 280--314 (equations (1.18)--(1.19)): low-order recurrences and expansions at $l = 3$.
* Lines 319--332 (, Proposition 1.3): forward and converse Hessenberg determinant
  formulas (1.20)--(1.21).
* Lines 334--346 (, Proposition 1.4): explicit composition formula (1.22).
* Lines 780--884 (Section 3, equations (3.1)--(3.8)): rescaled operators $D_r^{(l)}$, matrix
  system (3.3), Cramer / Hessenberg determinant proofs (3.4)--(3.6), and chain / composition
  derivations (3.7)--(3.8).

## Formalization Notes

* Line 287 (equation (1.18), $l = 3$): literal `+[3\kappa]D_3 = 0` is refuted on `f = id`,
  `n = 3`, `δ = 1`, `κ = 2` by `not_wronski_recurrence_three_literal_plus`.
* Line 302 (equation (1.19), $H_3$): literal `-\frac{[2\kappa][\kappa + \delta]}{[2\delta][3\delta]}
  D_2 D_1` is refuted on `f = id`, `n = 3`, `δ = 1`, `κ = 2` by
  `not_higherRuijsenaarsOp_three_literal_kappa_add_delta`.
* Line 831 (equation (3.4)): bottom-left entry prints $D_l^{(1)}$ instead of $D_l^{(l)}$ (matching
  $\det(D_{i - j + 1}^{(i)})_{i, j = 1}^l$ on line 835); refuted at $l = 2$, `f = id`, `n = 2`,
  `δ = 1`, `κ = 2` by `not_higherRuijsenaarsOp_two_eq_det_literal_bottom_left`.

## Domain assumptions

* Forward formulas for $H_l$ require $f(m\delta) \ne 0$ for $1 \le m \le l$, and the converse
  determinant formula for $D_l$ in terms of $H_r$ additionally requires $f(m\kappa) \ne 0$ for
  $1 \le m \le l$.
-/

public section

namespace Papers.arxiv_2012_03135

open Finset RuijsenaarsMacdonald
open scoped BigOperators UpperHalfPlane

/-! ### 1. Rescaled Ruijsenaars operators and normalized Wronski matrix system -/

/-- The rescaled Ruijsenaars difference operator
$D_r^{(l)} = \frac{[r\kappa + (l - r)\delta]}{[l\delta]} D_r$. -/
noncomputable def rescaledRuijsenaarsOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l r : ℕ) :
    DiffOp f n δ :=
  (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) / f ((l : ℂ) * δ)) • ruijsenaarsOp f n δ κ r

/-- Definitional expansion of `rescaledRuijsenaarsOp`. -/
theorem rescaledRuijsenaarsOp_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l r : ℕ) :
    rescaledRuijsenaarsOp f n δ κ l r =
      (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) / f ((l : ℂ) * δ)) • ruijsenaarsOp f n δ κ r := by
  rfl

/-- When $f(l\delta) \ne 0$, the degree-zero rescaled operator satisfies $D_0^{(l)} = 1$. -/
theorem rescaledRuijsenaarsOp_zero {f : ℂ → ℂ} (n : ℕ) (δ κ : ℂ) {l : ℕ}
    (hl : f ((l : ℂ) * δ) ≠ 0) :
    rescaledRuijsenaarsOp f n δ κ l 0 = 1 := by
  simp [rescaledRuijsenaarsOp_def, div_self hl]

/-- Every rescaled Ruijsenaars operator $D_r^{(l)}$ belongs to the subalgebra
$\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$. -/
theorem rescaledRuijsenaarsOp_mem_ruijsenaarsSubalgebra (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ)
    (l r : ℕ) :
    rescaledRuijsenaarsOp f n δ κ l r ∈ ruijsenaarsSubalgebra f n δ κ :=
  Subalgebra.smul_mem _ (ruijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ r) _

/-- Alternating normalized Wronski recurrence: for $l \ge 1$ with $f(m\delta) \ne 0$
($1 \le m \le l$), $\sum_{r=0}^{l-1} (-1)^{l - r} D_r^{(l)} H_{l - r} = -D_l^{(l)}$. -/
theorem normalized_wronski_alt {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    ∑ r ∈ Finset.range l,
        (-1 : ℂ) ^ (l - r) •
          (rescaledRuijsenaarsOp f n δ κ l r * higherRuijsenaarsOp f n δ κ (l - r)) =
      -rescaledRuijsenaarsOp f n δ κ l l := by
  have hrec := wronski_recurrence hf (n := n) δ κ hl hδ
  have hscaled :
      ((-1 : ℂ) ^ l * (f ((l : ℂ) * δ))⁻¹) •
        ∑ r ∈ Finset.range (l + 1),
          (-1 : ℂ) ^ r •
            (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) •
              (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ (l - r))) = 0 := by
    rw [hrec, smul_zero]
  rw [Finset.smul_sum] at hscaled
  have hcongr :
      (∑ r ∈ Finset.range (l + 1),
        ((-1 : ℂ) ^ l * (f ((l : ℂ) * δ))⁻¹) •
          ((-1 : ℂ) ^ r •
            (f ((r : ℂ) * κ + ((l - r : ℕ) : ℂ) * δ) •
              (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ (l - r))))) =
      ∑ r ∈ Finset.range (l + 1),
        (-1 : ℂ) ^ (l - r) •
          (rescaledRuijsenaarsOp f n δ κ l r * higherRuijsenaarsOp f n δ κ (l - r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hsign : (-1 : ℂ) ^ l * (-1 : ℂ) ^ r = (-1 : ℂ) ^ (l - r) := by
      have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℂ) ^ l * (-1 : ℂ) ^ r
            = (-1 : ℂ) ^ ((l - r) + r) * (-1 : ℂ) ^ r := by rw [Nat.sub_add_cancel hr_le]
        _ = (-1 : ℂ) ^ (l - r) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) := by rw [pow_add, mul_assoc]
        _ = (-1 : ℂ) ^ (l - r) := by rw [hsq, mul_one]
    rw [rescaledRuijsenaarsOp_def, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [← hsign]; ring
  rw [hcongr, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul,
    higherRuijsenaarsOp_zero, mul_one] at hscaled
  exact eq_neg_of_add_eq_zero_left hscaled

/-- Solved normalized Wronski recurrence expressing $H_l$ as
$\sum_{r=1}^l (-1)^{r - 1} D_r^{(l)} H_{l - r}$ for $l \ge 1$. -/
theorem higherRuijsenaarsOp_eq_sum_rescaled {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ r ∈ Finset.Icc 1 l,
        (-1 : ℂ) ^ (r - 1) •
          (rescaledRuijsenaarsOp f n δ κ l r * higherRuijsenaarsOp f n δ κ (l - r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hrec := wronski_recurrence hf (n := n) δ κ (l := m + 1) (Nat.succ_pos m) hδ
  rw [Finset.sum_range_succ'] at hrec
  simp only [Nat.sub_zero, pow_zero, one_smul, ruijsenaarsOp_zero, one_mul, Nat.cast_zero,
    zero_mul, zero_add] at hrec
  have hm1_ne : f (((m + 1 : ℕ) : ℂ) * δ) ≠ 0 := hδ (m + 1) (Nat.succ_pos m) le_rfl
  have hsolve : higherRuijsenaarsOp f n δ κ (m + 1) =
      (f (((m + 1 : ℕ) : ℂ) * δ))⁻¹ •
        -(∑ k ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ (k + 1) •
            (f (((k + 1 : ℕ) : ℂ) * κ + ((m + 1 - (k + 1) : ℕ) : ℂ) * δ) •
              (ruijsenaarsOp f n δ κ (k + 1) *
                higherRuijsenaarsOp f n δ κ (m + 1 - (k + 1))))) := by
    rw [← eq_neg_of_add_eq_zero_right hrec, smul_smul, inv_mul_cancel₀ hm1_ne, one_smul]
  rw [hsolve, ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun k _ ↦ ?_)
  rw [Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_smul, neg_neg,
    rescaledRuijsenaarsOp_def, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- Exposed commutative ring structure on $\mathcal{R} = \mathbb{C}[D_1, \ldots, D_n]$
definitionally extending its canonical `Ring` instance. -/
@[expose, instance_reducible]
noncomputable def ruijsenaarsCommRing {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) : CommRing (ruijsenaarsSubalgebra f n δ κ) :=
  { (inferInstance : Ring (ruijsenaarsSubalgebra f n δ κ)) with
    mul_comm := fun a b ↦ Subtype.ext (ruijsenaarsSubalgebra_mul_comm hf δ κ a.2 b.2) }

/-- The Ruijsenaars operator $D_r$ packaged as an element of $\mathcal{R}$. -/
noncomputable def ruijsenaarsSubOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    ruijsenaarsSubalgebra f n δ κ :=
  ⟨ruijsenaarsOp f n δ κ r, ruijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ r⟩

@[simp]
theorem coe_ruijsenaarsSubOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    (ruijsenaarsSubOp f n δ κ r : DiffOp f n δ) = ruijsenaarsOp f n δ κ r := by
  rfl

@[simp]
theorem ruijsenaarsSubOp_zero (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) :
    ruijsenaarsSubOp f n δ κ 0 = 1 :=
  Subtype.ext (ruijsenaarsOp_zero f n δ κ)

/-- The rescaled Ruijsenaars operator $D_r^{(l)}$ packaged as an element of $\mathcal{R}$. -/
noncomputable def rescaledRuijsenaarsSubOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l r : ℕ) :
    ruijsenaarsSubalgebra f n δ κ :=
  ⟨rescaledRuijsenaarsOp f n δ κ l r,
    rescaledRuijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ l r⟩

@[simp]
theorem coe_rescaledRuijsenaarsSubOp (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l r : ℕ) :
    (rescaledRuijsenaarsSubOp f n δ κ l r : DiffOp f n δ) =
      rescaledRuijsenaarsOp f n δ κ l r := by
  rfl

/-- The higher-order operator $H_l$ packaged as an element of $\mathcal{R}$ under the
nonvanishing denominator condition $f(m\delta) \ne 0$ for $1 \le m \le l$. -/
noncomputable def higherRuijsenaarsSubOp {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    ruijsenaarsSubalgebra f n δ κ :=
  ⟨higherRuijsenaarsOp f n δ κ l, higherRuijsenaarsOp_mem_ruijsenaarsSubalgebra hf δ κ l hδ⟩

@[simp]
theorem coe_higherRuijsenaarsSubOp {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    (higherRuijsenaarsSubOp hf n δ κ l hδ : DiffOp f n δ) = higherRuijsenaarsOp f n δ κ l := by
  rfl

/-- The $l \times l$ unit-lower-triangular matrix over $\mathcal{R}$ with $1$ on the diagonal,
$0$ strictly above, and $D_{i - j}^{(i + 1)}$ ($0$-indexed $j < i$) strictly below. -/
noncomputable def wronskiSystemMatrix (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ) :
    Matrix (Fin l) (Fin l) (ruijsenaarsSubalgebra f n δ κ) :=
  Matrix.of fun i j ↦
    if j.1 < i.1 then rescaledRuijsenaarsSubOp f n δ κ (i.1 + 1) (i.1 - j.1)
    else if i = j then 1
    else 0

/-- Definitional expansion of `wronskiSystemMatrix`. -/
theorem wronskiSystemMatrix_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (l : ℕ) :
    wronskiSystemMatrix f n δ κ l =
      Matrix.of fun i j ↦
        if j.1 < i.1 then rescaledRuijsenaarsSubOp f n δ κ (i.1 + 1) (i.1 - j.1)
        else if i = j then 1
        else 0 := by
  rfl

@[simp]
theorem wronskiSystemMatrix_apply (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) {l : ℕ} (i j : Fin l) :
    wronskiSystemMatrix f n δ κ l i j =
      if j.1 < i.1 then rescaledRuijsenaarsSubOp f n δ κ (i.1 + 1) (i.1 - j.1)
      else if i = j then 1
      else 0 := by
  rfl

private lemma val_sum_subalgebra {f : ℂ → ℂ} {n : ℕ} {δ κ : ℂ} {α : Type*}
    (S : Finset α) (g : α → ruijsenaarsSubalgebra f n δ κ) :
    (∑ a ∈ S, g a).1 = ∑ a ∈ S, (g a).1 :=
  map_sum (ruijsenaarsSubalgebra f n δ κ).val g S

/-- Matrix-vector formulation of the normalized Wronski system over $\mathcal{R}$: multiplying
`wronskiSystemMatrix` by $((-1)^{j+1} H_{j+1})_{j=0}^{l-1}$ yields
$(-D_{i+1}^{(i+1)})_{i=0}^{l-1}$. -/
theorem wronskiSystemMatrix_mulVec {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    (wronskiSystemMatrix f n δ κ l).mulVec
      (fun j : Fin l ↦ (-1 : ℂ) ^ (j.1 + 1) •
        higherRuijsenaarsSubOp hf n δ κ (j.1 + 1)
          (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans j.2))) =
      fun i : Fin l ↦ -rescaledRuijsenaarsSubOp f n δ κ (i.1 + 1) (i.1 + 1) := by
  funext i
  apply Subtype.ext
  have hmulVec :
      ((wronskiSystemMatrix f n δ κ l).mulVec
        (fun j : Fin l ↦ (-1 : ℂ) ^ (j.1 + 1) •
          higherRuijsenaarsSubOp hf n δ κ (j.1 + 1)
            (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans j.2))) i).1 =
      ∑ j : Fin l, (wronskiSystemMatrix f n δ κ l i j).1 *
        ((-1 : ℂ) ^ (j.1 + 1) • higherRuijsenaarsOp f n δ κ (j.1 + 1)) := by
    change (∑ j : Fin l, wronskiSystemMatrix f n δ κ l i j *
      ((-1 : ℂ) ^ (j.1 + 1) •
        higherRuijsenaarsSubOp hf n δ κ (j.1 + 1)
          (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans j.2)))).1 = _
    rw [val_sum_subalgebra]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul, coe_higherRuijsenaarsSubOp]
  rw [hmulVec, NegMemClass.coe_neg, coe_rescaledRuijsenaarsSubOp]
  have hi_ne : f (((i.1 + 1 : ℕ) : ℂ) * δ) ≠ 0 := hδ (i.1 + 1) (Nat.succ_pos i.1) i.2
  have hterm : ∀ j : Fin l,
      (wronskiSystemMatrix f n δ κ l i j).1 *
        ((-1 : ℂ) ^ (j.1 + 1) • higherRuijsenaarsOp f n δ κ (j.1 + 1)) =
      if j.1 ≤ i.1 then
        (-1 : ℂ) ^ (j.1 + 1) •
          (rescaledRuijsenaarsOp f n δ κ (i.1 + 1) (i.1 - j.1) *
            higherRuijsenaarsOp f n δ κ (j.1 + 1))
      else 0 := fun j ↦ by
    rw [wronskiSystemMatrix_apply]
    rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte, le_of_lt hlt, coe_rescaledRuijsenaarsSubOp, mul_smul_comm]
    · have hij : i = j := Fin.ext heq.symm
      subst hij
      simp only [lt_irrefl, ↓reduceIte, le_rfl, OneMemClass.coe_one, one_mul,
        Nat.sub_self, rescaledRuijsenaarsOp_zero n δ κ hi_ne]
    · have hne : i ≠ j := fun h ↦ (lt_irrefl j.1) (h ▸ hgt)
      simp only [not_lt.mpr (le_of_lt hgt), hne, ↓reduceIte, not_le.mpr hgt,
        ZeroMemClass.coe_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  have hbij :
      (∑ j ∈ (Finset.univ : Finset (Fin l)).filter (fun j : Fin l ↦ j.1 ≤ i.1),
        (-1 : ℂ) ^ (j.1 + 1) •
          (rescaledRuijsenaarsOp f n δ κ (i.1 + 1) (i.1 - j.1) *
            higherRuijsenaarsOp f n δ κ (j.1 + 1))) =
      ∑ r ∈ Finset.range (i.1 + 1),
        (-1 : ℂ) ^ (i.1 + 1 - r) •
          (rescaledRuijsenaarsOp f n δ κ (i.1 + 1) r *
            higherRuijsenaarsOp f n δ κ (i.1 + 1 - r)) := by
    refine Finset.sum_bij (fun j _ ↦ i.1 - j.1)
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        omega))
      (fun r hr ↦ ⟨⟨i.1 - r, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.sub_le _ _⟩,
        by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
      (fun j hj ↦ by
        have hle := (Finset.mem_filter.mp hj).2
        rw [show i.1 + 1 - (i.1 - j.1) = j.1 + 1 by omega])
  rw [hbij]
  exact normalized_wronski_alt hf δ κ (Nat.succ_pos i.1)
    (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans i.2))

/-! ### 2. Forward and converse Hessenberg determinant formulas -/

/-- Integer-indexed extension of `ruijsenaarsOp`, vanishing for negative indices $r < 0$. -/
noncomputable def ruijsenaarsOpInt (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) : DiffOp f n δ :=
  if r < 0 then 0 else ruijsenaarsOp f n δ κ r.toNat

/-- Definitional expansion of `ruijsenaarsOpInt`. -/
theorem ruijsenaarsOpInt_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) :
    ruijsenaarsOpInt f n δ κ r = if r < 0 then 0 else ruijsenaarsOp f n δ κ r.toNat := by
  rfl

@[simp]
theorem ruijsenaarsOpInt_natCast (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    ruijsenaarsOpInt f n δ κ (r : ℤ) = ruijsenaarsOp f n δ κ r := by
  simp [ruijsenaarsOpInt_def]

@[simp]
theorem ruijsenaarsOpInt_of_neg (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) {r : ℤ} (hr : r < 0) :
    ruijsenaarsOpInt f n δ κ r = 0 := by
  simp [ruijsenaarsOpInt_def, hr]

/-- Integer-indexed extension of `higherRuijsenaarsOp`, vanishing for negative indices $r < 0$. -/
noncomputable def higherRuijsenaarsOpInt (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) : DiffOp f n δ :=
  if r < 0 then 0 else higherRuijsenaarsOp f n δ κ r.toNat

/-- Definitional expansion of `higherRuijsenaarsOpInt`. -/
theorem higherRuijsenaarsOpInt_def (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) :
    higherRuijsenaarsOpInt f n δ κ r =
      if r < 0 then 0 else higherRuijsenaarsOp f n δ κ r.toNat := by
  rfl

@[simp]
theorem higherRuijsenaarsOpInt_natCast (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℕ) :
    higherRuijsenaarsOpInt f n δ κ (r : ℤ) = higherRuijsenaarsOp f n δ κ r := by
  simp [higherRuijsenaarsOpInt_def]

@[simp]
theorem higherRuijsenaarsOpInt_of_neg (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) {r : ℤ} (hr : r < 0) :
    higherRuijsenaarsOpInt f n δ κ r = 0 := by
  simp [higherRuijsenaarsOpInt_def, hr]

/-- Integer-indexed Ruijsenaars operator packaged in $\mathcal{R}$, vanishing for $r < 0$. -/
noncomputable def ruijsenaarsSubOpInt (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) :
    ruijsenaarsSubalgebra f n δ κ :=
  if r < 0 then 0 else ruijsenaarsSubOp f n δ κ r.toNat

@[simp]
theorem coe_ruijsenaarsSubOpInt (f : ℂ → ℂ) (n : ℕ) (δ κ : ℂ) (r : ℤ) :
    (ruijsenaarsSubOpInt f n δ κ r : DiffOp f n δ) = ruijsenaarsOpInt f n δ κ r := by
  by_cases hr : r < 0 <;> simp [ruijsenaarsSubOpInt, ruijsenaarsOpInt_def, hr]

/-- Integer-indexed higher-order operator packaged in $\mathcal{R}$, vanishing for $r < 0$. -/
noncomputable def higherRuijsenaarsSubOpInt {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (r : ℤ)
    (hδ : ∀ m : ℕ, 1 ≤ m → (m : ℤ) ≤ r → f ((m : ℂ) * δ) ≠ 0) :
    ruijsenaarsSubalgebra f n δ κ :=
  if hr : r < 0 then 0
  else higherRuijsenaarsSubOp hf n δ κ r.toNat (fun m hm1 hm2 ↦ hδ m hm1 (by omega))

@[simp]
theorem coe_higherRuijsenaarsSubOpInt {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (r : ℤ)
    (hδ : ∀ m : ℕ, 1 ≤ m → (m : ℤ) ≤ r → f ((m : ℂ) * δ) ≠ 0) :
    (higherRuijsenaarsSubOpInt hf n δ κ r hδ : DiffOp f n δ) =
      higherRuijsenaarsOpInt f n δ κ r := by
  by_cases hr : r < 0 <;> simp [higherRuijsenaarsSubOpInt, higherRuijsenaarsOpInt_def, hr]

private noncomputable def truncHigherSubOp {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) (s : ℕ) :
    ruijsenaarsSubalgebra f n δ κ :=
  if hs : s ≤ l then
    higherRuijsenaarsSubOp hf n δ κ s (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans hs))
  else 0

private lemma truncHigherSubOp_zero {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    truncHigherSubOp hf n δ κ l hδ 0 = 1 :=
  Subtype.ext (by simp [truncHigherSubOp])

private def truncWronskiScalar (f : ℂ → ℂ) (δ κ : ℂ) (l r s : ℕ) : ℂ :=
  if l < r + s then 0 else f ((r : ℂ) * κ + (s : ℂ) * δ)

private lemma truncWronski_rec {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    ∀ l' : ℕ, 1 ≤ l' →
      ∑ r ∈ Finset.range (l' + 1),
        (-1 : ℂ) ^ r •
          (truncWronskiScalar f δ κ l r (l' - r) •
            (ruijsenaarsSubOp f n δ κ r * truncHigherSubOp hf n δ κ l hδ (l' - r))) = 0 := by
  intro l' hl'
  by_cases hle : l' ≤ l
  · apply Subtype.ext
    rw [val_sum_subalgebra, ZeroMemClass.coe_zero]
    have hcongr : ∀ r ∈ Finset.range (l' + 1),
        ((-1 : ℂ) ^ r •
          (truncWronskiScalar f δ κ l r (l' - r) •
            (ruijsenaarsSubOp f n δ κ r * truncHigherSubOp hf n δ κ l hδ (l' - r)))).1 =
        (-1 : ℂ) ^ r •
          (f ((r : ℂ) * κ + ((l' - r : ℕ) : ℂ) * δ) •
            (ruijsenaarsOp f n δ κ r * higherRuijsenaarsOp f n δ κ (l' - r))) := fun r hr ↦ by
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, Subalgebra.coe_mul, coe_ruijsenaarsSubOp]
      have hr_le : r ≤ l' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hsum : ¬(l < r + (l' - r)) := by omega
      have hsub_le : l' - r ≤ l := by omega
      simp [truncWronskiScalar, truncHigherSubOp, hsum, hsub_le]
    rw [Finset.sum_congr rfl hcongr]
    exact wronski_recurrence hf δ κ hl' (fun m hm1 hm2 ↦ hδ m hm1 (hm2.trans hle))
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_le : r ≤ l' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hgt : l < r + (l' - r) := by omega
    simp [truncWronskiScalar, hgt]

/-- Forward Hessenberg determinant formula in piecewise form: for every $l \in \mathbb{N}$ with
$f(m\delta) \ne 0$ ($1 \le m \le l$), $H_l$ equals the determinant in $\mathcal{R}$ of the
$l \times l$ matrix with $(i, j)$ entry $\frac{[(i - j + 1)\kappa + j\delta]}{[(i + 1)\delta]}
D_{i + 1 - j}$ for $j \le i + 1$ and $0$ for $j > i + 1$. -/
theorem higherRuijsenaarsOp_eq_det_ite {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ((@Matrix.det (Fin l) _ _ (ruijsenaarsSubalgebra f n δ κ) (ruijsenaarsCommRing hf n δ κ)
        (Matrix.of fun i j : Fin l ↦
          if i.1 + 1 < j.1 then 0
          else (f (((i.1 + 1 - j.1 : ℕ) : ℂ) * κ + (j.1 : ℂ) * δ) /
              f (((i.1 + 1 : ℕ) : ℂ) * δ)) •
            ruijsenaarsSubOp f n δ κ (i.1 + 1 - j.1))) : DiffOp f n δ) := by
  have hdet := @RuijsenaarsMacdonald.wronski_det_eq ℂ (ruijsenaarsSubalgebra f n δ κ) _
    (ruijsenaarsCommRing hf n δ κ) inferInstance
    (ruijsenaarsSubOp f n δ κ) (truncHigherSubOp hf n δ κ l hδ)
    (truncWronskiScalar f δ κ l)
    (ruijsenaarsSubOp_zero f n δ κ)
    (truncHigherSubOp_zero hf n δ κ l hδ)
    (truncWronski_rec hf n δ κ l hδ) l
    (fun k hk1 hk2 ↦ by simp [truncWronskiScalar, show ¬(l < k) by omega, hδ k hk1 hk2])
  have hl_eq : (truncHigherSubOp hf n δ κ l hδ l : DiffOp f n δ) =
      higherRuijsenaarsOp f n δ κ l := by simp [truncHigherSubOp]
  rw [← hl_eq, hdet]
  congr 1
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i.1 + 1 < j.1
  · simp [hij]
  · have hsum1 : ¬(l < i.1 + 1 - j.1 + j.1) := by omega
    have hsum2 : ¬(l ≤ i.1) := not_le_of_gt i.2
    simp [hij, truncWronskiScalar, hsum1, hsum2]

/-- Forward Hessenberg determinant formula in terms of the rescaled operators $D_r^{(i)}$:
$H_l = \det(D_{i - j + 1}^{(i)})_{i, j = 1}^l$ inside $\mathcal{R}$. -/
theorem higherRuijsenaarsOp_eq_det_rescaled {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ((@Matrix.det (Fin l) _ _ (ruijsenaarsSubalgebra f n δ κ) (ruijsenaarsCommRing hf n δ κ)
        (Matrix.of fun i j : Fin l ↦
          if i.1 + 1 < j.1 then 0
          else rescaledRuijsenaarsSubOp f n δ κ (i.1 + 1) (i.1 + 1 - j.1))) : DiffOp f n δ) := by
  rw [higherRuijsenaarsOp_eq_det_ite hf δ κ l hδ]
  congr 1
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i.1 + 1 < j.1
  · simp [hij]
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    apply Subtype.ext
    rw [Subalgebra.coe_smul, coe_ruijsenaarsSubOp, coe_rescaledRuijsenaarsSubOp,
      rescaledRuijsenaarsOp_def, show i.1 + 1 - (i.1 + 1 - j.1) = j.1 by omega]

/-- **Forward Hessenberg determinant formula** expressing $H_l$ ($l \in \mathbb{N}$) in terms of
$D_r$: when $f(m\delta) \ne 0$ for $1 \le m \le l$,
$$H_l = \det\left(\frac{[(i - j + 1)\kappa + (j - 1)\delta]}{[i\delta]}
  D_{i - j + 1}\right)_{i, j = 1}^l.$$ -/
theorem higherRuijsenaarsOp_eq_det {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ((@Matrix.det (Fin l) _ _ (ruijsenaarsSubalgebra f n δ κ) (ruijsenaarsCommRing hf n δ κ)
        (Matrix.of fun i j : Fin l ↦
          (f ((((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) * κ + (j.1 : ℂ) * δ) /
              f (((i.1 + 1 : ℕ) : ℂ) * δ)) •
            ruijsenaarsSubOpInt f n δ κ ((i : ℤ) - (j : ℤ) + 1))) : DiffOp f n δ) := by
  rw [higherRuijsenaarsOp_eq_det_ite hf δ κ l hδ]
  congr 1
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, ruijsenaarsSubOpInt]
  by_cases hij : i.1 + 1 < j.1
  · have hneg : ((i : ℤ) - (j : ℤ) + 1) < 0 := by omega
    simp [hij, hneg]
  · have hnonneg : ¬(((i : ℤ) - (j : ℤ) + 1) < 0) := by omega
    have hnat : ((i : ℤ) - (j : ℤ) + 1).toNat = i.1 + 1 - j.1 := by omega
    have hcast : (((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) = ((i.1 + 1 - j.1 : ℕ) : ℂ) := by
      exact_mod_cast (show (i : ℤ) - (j : ℤ) + 1 = ((i.1 + 1 - j.1 : ℕ) : ℤ) by omega)
    simp [hij, hnonneg, hnat, hcast]

/-- Converse Hessenberg determinant formula in piecewise form: for every $l \in \mathbb{N}$ with
$f(m\delta) \ne 0$ and $f(m\kappa) \ne 0$ ($1 \le m \le l$), $D_l$ equals the determinant in
$\mathcal{R}$ exchanging $\delta$ and $\kappa$ and replacing $D$ by $H$. -/
theorem ruijsenaarsOp_eq_det_ite {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0)
    (hκ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * κ) ≠ 0) :
    ruijsenaarsOp f n δ κ l =
      ((@Matrix.det (Fin l) _ _ (ruijsenaarsSubalgebra f n δ κ) (ruijsenaarsCommRing hf n δ κ)
        (Matrix.of fun i j : Fin l ↦
          if i.1 + 1 < j.1 then 0
          else (f (((i.1 + 1 - j.1 : ℕ) : ℂ) * δ + (j.1 : ℂ) * κ) /
              f (((i.1 + 1 : ℕ) : ℂ) * κ)) •
            higherRuijsenaarsSubOp hf n δ κ (i.1 + 1 - j.1)
              (fun m hm1 hm2 ↦ hδ m hm1 (by omega)))) : DiffOp f n δ) := by
  have hdet := @RuijsenaarsMacdonald.wronski_det_eq_symm ℂ (ruijsenaarsSubalgebra f n δ κ) _
    (ruijsenaarsCommRing hf n δ κ) inferInstance
    (ruijsenaarsSubOp f n δ κ) (truncHigherSubOp hf n δ κ l hδ)
    (truncWronskiScalar f δ κ l)
    (ruijsenaarsSubOp_zero f n δ κ)
    (truncHigherSubOp_zero hf n δ κ l hδ)
    (truncWronski_rec hf n δ κ l hδ) l
    (fun k hk1 hk2 ↦ by simp [truncWronskiScalar, show ¬(l < k) by omega, hκ k hk1 hk2])
  have hl_eq : (ruijsenaarsSubOp f n δ κ l : DiffOp f n δ) = ruijsenaarsOp f n δ κ l :=
    coe_ruijsenaarsSubOp f n δ κ l
  rw [← hl_eq, hdet]
  congr 1
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i.1 + 1 < j.1
  · simp [hij]
  · have hsum1 : ¬(l < j.1 + (i.1 + 1 - j.1)) := by omega
    have hsum2 : ¬(l < i.1 + 1) := by omega
    have hsub_le : i.1 + 1 - j.1 ≤ l := by omega
    simp only [Matrix.of_apply, hij, ↓reduceIte, truncWronskiScalar, add_zero, hsum1, hsum2,
      Nat.cast_zero, zero_mul, truncHigherSubOp, hsub_le, ↓reduceDIte]
    rw [add_comm ((j.1 : ℂ) * κ)]

/-- **Converse Hessenberg determinant formula** expressing $D_l$ ($l \in \mathbb{N}$) in terms of
$H_r$: when $f(m\delta) \ne 0$ and $f(m\kappa) \ne 0$ for $1 \le m \le l$,
$$D_l = \det\left(\frac{[(i - j + 1)\delta + (j - 1)\kappa]}{[i\kappa]}
  H_{i - j + 1}\right)_{i, j = 1}^l.$$ -/
theorem ruijsenaarsOp_eq_det {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) (l : ℕ)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0)
    (hκ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * κ) ≠ 0) :
    ruijsenaarsOp f n δ κ l =
      ((@Matrix.det (Fin l) _ _ (ruijsenaarsSubalgebra f n δ κ) (ruijsenaarsCommRing hf n δ κ)
        (Matrix.of fun i j : Fin l ↦
          (f ((((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) * δ + (j.1 : ℂ) * κ) /
              f (((i.1 + 1 : ℕ) : ℂ) * κ)) •
            higherRuijsenaarsSubOpInt hf n δ κ ((i : ℤ) - (j : ℤ) + 1)
              (fun m hm1 hm2 ↦ hδ m hm1 (by omega)))) : DiffOp f n δ) := by
  rw [ruijsenaarsOp_eq_det_ite hf δ κ l hδ hκ]
  congr 1
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, higherRuijsenaarsSubOpInt]
  by_cases hij : i.1 + 1 < j.1
  · have hneg : ((i : ℤ) - (j : ℤ) + 1) < 0 := by omega
    simp [hij, hneg]
  · have hnonneg : ¬(((i : ℤ) - (j : ℤ) + 1) < 0) := by omega
    have hnat : ((i : ℤ) - (j : ℤ) + 1).toNat = i.1 + 1 - j.1 := by omega
    have hcast : (((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) = ((i.1 + 1 - j.1 : ℕ) : ℂ) := by
      exact_mod_cast (show (i : ℤ) - (j : ℤ) + 1 = ((i.1 + 1 - j.1 : ℕ) : ℤ) by omega)
    simp only [hij, hnonneg, ↓reduceDIte, ↓reduceIte, hcast]
    congr 1
    exact Subtype.ext (by rw [coe_higherRuijsenaarsSubOp, coe_higherRuijsenaarsSubOp, hnat])

/-! ### 3. Explicit composition and chain expansions of $H_l$ -/

private lemma coe_prod_ruijsenaarsSubalgebra {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n d : ℕ} {δ κ : ℂ} (g : Fin d → ruijsenaarsSubalgebra f n δ κ) :
    ((@Finset.prod (Fin d) (ruijsenaarsSubalgebra f n δ κ)
        (ruijsenaarsCommRing hf n δ κ).toCommSemiring.toCommMonoid
        Finset.univ g) : DiffOp f n δ) =
      (List.ofFn fun i : Fin d ↦ (g i : DiffOp f n δ)).prod := by
  let instC := (ruijsenaarsCommRing hf n δ κ).toCommSemiring.toCommMonoid
  have hdef : @Finset.prod (Fin d) (ruijsenaarsSubalgebra f n δ κ) instC Finset.univ g =
      (List.ofFn g).prod := by
    rw [@Fin.prod_univ_def (ruijsenaarsSubalgebra f n δ κ) instC d g, List.ofFn_eq_map]
  rw [hdef]
  change (ruijsenaarsSubalgebra f n δ κ).val (List.ofFn g).prod = _
  rw [map_list_prod, List.map_ofFn]
  rfl

/-- **Explicit composition expansion of $H_l$**: for $l \ge 1$ and $f(m\delta) \ne 0$
($1 \le m \le l$),
$$H_l = \sum_{d=1}^l (-1)^{l - d} \sum_{\substack{r_1 + \cdots + r_d = l \\ r_i \ge 1}}
  \left(\prod_{i=1}^d \frac{[(r_1 + \cdots + r_{i-1})\delta + r_i \kappa]}
    {[(r_1 + \cdots + r_i)\delta]}\right) D_{r_1} \cdots D_{r_d}.$$ -/
theorem higherRuijsenaarsOp_eq_sum_compositions {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ d ∈ Finset.Icc 1 l, (-1 : ℂ) ^ (l - d) •
        ∑ r ∈ (Finset.univ : Finset (Fin d → Fin (l + 1))).filter
            (fun r ↦ (∀ i : Fin d, 1 ≤ (r i : ℕ)) ∧ ∑ i : Fin d, (r i : ℕ) = l),
          (∏ i : Fin d,
              f ((∑ j ∈ Finset.Iio i, ((r j : ℕ) : ℂ)) * δ + ((r i : ℕ) : ℂ) * κ) /
                f ((∑ j ∈ Finset.Iic i, ((r j : ℕ) : ℂ)) * δ)) •
            (List.ofFn fun i : Fin d ↦ ruijsenaarsOp f n δ κ (r i : ℕ)).prod := by
  have hcomp := @RuijsenaarsMacdonald.wronski_composition_eq ℂ
    (ruijsenaarsSubalgebra f n δ κ) _ (ruijsenaarsCommRing hf n δ κ) inferInstance
    (ruijsenaarsSubOp f n δ κ) (truncHigherSubOp hf n δ κ l hδ)
    (truncWronskiScalar f δ κ l)
    (ruijsenaarsSubOp_zero f n δ κ)
    (truncHigherSubOp_zero hf n δ κ l hδ)
    (truncWronski_rec hf n δ κ l hδ) l hl
    (fun k hk1 hk2 ↦ by simp [truncWronskiScalar, show ¬(l < k) by omega, hδ k hk1 hk2])
  have hl_eq : (truncHigherSubOp hf n δ κ l hδ l).1 =
      higherRuijsenaarsOp f n δ κ l := by simp [truncHigherSubOp]
  rw [← hl_eq, hcomp, val_sum_subalgebra]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Subalgebra.coe_smul, val_sum_subalgebra]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_sum : ∑ i : Fin d, (r i : ℕ) = l := (Finset.mem_filter.mp hr).2.2
  rw [Subalgebra.coe_smul, coe_prod_ruijsenaarsSubalgebra hf]
  simp only [coe_ruijsenaarsSubOp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIic_le : ∑ j ∈ Finset.Iic i, (r j : ℕ) ≤ l :=
    calc
      ∑ j ∈ Finset.Iic i, (r j : ℕ) ≤ ∑ j : Fin d, (r j : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = l := hr_sum
  have hsplit : (r i : ℕ) + ∑ j ∈ Finset.Iio i, (r j : ℕ) =
      ∑ j ∈ Finset.Iic i, (r j : ℕ) := by
    have hins : Finset.Iic i = insert i (Finset.Iio i) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
    rw [hins, Finset.sum_insert (by simp)]
  have h1 : ¬(l < (r i : ℕ) + ∑ j ∈ Finset.Iio i, (r j : ℕ)) := by omega
  have h2 : ¬(l < ∑ j ∈ Finset.Iic i, (r j : ℕ)) := not_lt.mpr hIic_le
  simp only [truncWronskiScalar, zero_add, h1, h2, ↓reduceIte, Nat.cast_zero, zero_mul,
    Nat.cast_sum]
  rw [add_comm (((r i : ℕ) : ℂ) * κ)]

private lemma list_prod_smul_diffOp {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} :
    ∀ {d : ℕ} (a : Fin d → ℂ) (B : Fin d → DiffOp f n δ),
      (List.ofFn fun i : Fin d ↦ a i • B i).prod =
        (∏ i : Fin d, a i) • (List.ofFn B).prod
  | 0, _, _ => by simp
  | d + 1, a, B => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
        list_prod_smul_diffOp (fun i ↦ a i.succ) (fun i ↦ B i.succ),
        smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Composition expansion of $H_l$ in terms of products of rescaled Ruijsenaars operators
$\prod_{i=1}^d D_{r_i}^{(r_1 + \cdots + r_i)}$. -/
theorem higherRuijsenaarsOp_eq_sum_rescaled_compositions {f : ℂ → ℂ}
    (hf : Complex.IsHirotaEntire f) {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ d ∈ Finset.Icc 1 l, (-1 : ℂ) ^ (l - d) •
        ∑ r ∈ (Finset.univ : Finset (Fin d → Fin (l + 1))).filter
            (fun r ↦ (∀ i : Fin d, 1 ≤ (r i : ℕ)) ∧ ∑ i : Fin d, (r i : ℕ) = l),
          (List.ofFn fun i : Fin d ↦
            rescaledRuijsenaarsOp f n δ κ (∑ j ∈ Finset.Iic i, (r j : ℕ)) (r i : ℕ)).prod := by
  rw [higherRuijsenaarsOp_eq_sum_compositions hf δ κ hl hδ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hprod := list_prod_smul_diffOp
    (fun i : Fin d ↦
      f (((r i : ℕ) : ℂ) * κ + (((∑ j ∈ Finset.Iic i, (r j : ℕ)) - (r i : ℕ) : ℕ) : ℂ) * δ) /
        f (((∑ j ∈ Finset.Iic i, (r j : ℕ) : ℕ) : ℂ) * δ))
    (fun i : Fin d ↦ ruijsenaarsOp f n δ κ (r i : ℕ))
  simp_rw [← rescaledRuijsenaarsOp_def] at hprod
  rw [hprod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsplit : (∑ j ∈ Finset.Iic i, (r j : ℕ)) - (r i : ℕ) = ∑ j ∈ Finset.Iio i, (r j : ℕ) := by
    have hins : Finset.Iic i = insert i (Finset.Iio i) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
    rw [hins, Finset.sum_insert (by simp), Nat.add_sub_cancel_left]
  rw [hsplit, Nat.cast_sum, Nat.cast_sum, add_comm (((r i : ℕ) : ℂ) * κ)]

private lemma chain_telescope {d l : ℕ} (c : Fin (d + 1) → Fin (l + 1))
    (hc_mono : StrictMono c) (hc0 : (c 0 : ℕ) = 0) :
    ∀ k : Fin (d + 1),
      (∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < k.1),
        ((c j.succ : ℕ) - (c j.castSucc : ℕ))) = (c k : ℕ) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [Fin.val_zero]
    have hempty : (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < 0) = ∅ := by simp
    rw [hempty, Finset.sum_empty, hc0]
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    have hfilt :
        (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.succ.1) =
          insert i ((Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
        Fin.ext_iff]
      omega
    have hnotMem : i ∉ (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.1) := by
      simp
    have hle : (c i.castSucc : ℕ) ≤ (c i.succ : ℕ) := le_of_lt (hc_mono i.castSucc_lt_succ)
    rw [hfilt, Finset.sum_insert hnotMem, ih]
    omega

/-- **Explicit chain expansion of $H_l$**: for $l \ge 1$ and $f(m\delta) \ne 0$ ($1 \le m \le l$),
$$H_l = \sum_{d=1}^l (-1)^{l - d} \sum_{0 = l_0 < l_1 < \cdots < l_d = l}
  \prod_{i=0}^{d-1} D_{l_{i+1} - l_i}^{(l_{i+1})}.$$ -/
theorem higherRuijsenaarsOp_eq_sum_chains {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ d ∈ Finset.Icc 1 l, (-1 : ℂ) ^ (l - d) •
        ∑ c ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (l + 1))).filter
            (fun c : Fin (d + 1) → Fin (l + 1) ↦
              StrictMono c ∧ (c 0 : ℕ) = 0 ∧ (c (Fin.last d) : ℕ) = l),
          (List.ofFn fun i : Fin d ↦
            rescaledRuijsenaarsOp f n δ κ (c i.succ : ℕ)
              ((c i.succ : ℕ) - (c i.castSucc : ℕ))).prod := by
  classical
  rw [higherRuijsenaarsOp_eq_sum_rescaled_compositions hf δ κ hl hδ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  symm
  refine Finset.sum_bij
    (fun c _ ↦ fun i : Fin d ↦
      ⟨(c i.succ : ℕ) - (c i.castSucc : ℕ), Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
        (Nat.le_of_lt_succ (c i.succ).2))⟩)
    (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun c hc ↦ ?_)
  · rcases (Finset.mem_filter.mp hc).2 with ⟨hc_mono, hc0, hcl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i ↦ ?_, ?_⟩⟩
    · have hlt : (c i.castSucc : ℕ) < (c i.succ : ℕ) := hc_mono i.castSucc_lt_succ
      dsimp only; omega
    · have htel := chain_telescope c hc_mono hc0 (Fin.last d)
      have hfilt_univ :
          (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < (Fin.last d).1) =
            Finset.univ := by
        ext j; simp [Fin.val_last]
      rw [hfilt_univ, hcl] at htel
      exact htel
  · rcases (Finset.mem_filter.mp hc₁).2 with ⟨hm₁, h0₁, _⟩
    rcases (Finset.mem_filter.mp hc₂).2 with ⟨hm₂, h0₂, _⟩
    funext k
    apply Fin.ext
    rw [← chain_telescope c₁ hm₁ h0₁ k, ← chain_telescope c₂ hm₂ h0₂ k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using congrArg (fun r : Fin d → Fin (l + 1) ↦ (r j : ℕ)) heq
  · rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hrsum⟩
    let c : Fin (d + 1) → Fin (l + 1) := fun k ↦
      ⟨∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < k.1), (r j : ℕ), by
        have hle : (∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < k.1),
            (r j : ℕ)) ≤ ∑ j : Fin d, (r j : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega⟩
    have hc_step : ∀ i : Fin d, (c i.succ : ℕ) = (r i : ℕ) + (c i.castSucc : ℕ) := fun i ↦ by
      dsimp only [c]
      have hfilt :
          (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.succ.1) =
            insert i ((Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), Fin.val_castSucc]
    have hc_mono : StrictMono c := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      change (c i.castSucc : ℕ) < (c i.succ : ℕ)
      have := hr1 i
      rw [hc_step i]; omega
    have hc0 : (c 0 : ℕ) = 0 := by simp [c]
    have hcl : (c (Fin.last d) : ℕ) = l := by
      dsimp only [c]
      have hfilt_univ :
          (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < (Fin.last d).1) =
            Finset.univ := by
        ext j; simp [Fin.val_last]
      rw [hfilt_univ, hrsum]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_mono, hc0, hcl⟩, ?_⟩
    funext i
    apply Fin.ext
    simp [hc_step i]
  · rcases (Finset.mem_filter.mp hc).2 with ⟨hc_mono, hc0, _⟩
    congr 1
    congr 1
    funext i
    have htel := chain_telescope c hc_mono hc0 i.succ
    have hfilt_Iic :
        (Finset.univ : Finset (Fin d)).filter (fun j : Fin d ↦ j.1 < i.succ.1) =
          Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Finset.mem_Iic,
        Fin.le_def]
      omega
    rw [hfilt_Iic] at htel
    simp [htel]

private lemma list_prod_mem_ruijsenaarsSubalgebra {f : ℂ → ℂ} {n : ℕ} {δ κ : ℂ} :
    ∀ L : List (DiffOp f n δ),
      (∀ x ∈ L, x ∈ ruijsenaarsSubalgebra f n δ κ) → L.prod ∈ ruijsenaarsSubalgebra f n δ κ
  | [], _ => (ruijsenaarsSubalgebra f n δ κ).one_mem
  | a :: l, hL =>
      (ruijsenaarsSubalgebra f n δ κ).mul_mem (hL a List.mem_cons_self)
        (list_prod_mem_ruijsenaarsSubalgebra l fun x hx ↦ hL x (List.mem_cons_of_mem a hx))

private lemma list_prod_reverse_of_mem {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) :
    ∀ L : List (DiffOp f n δ),
      (∀ x ∈ L, x ∈ ruijsenaarsSubalgebra f n δ κ) → L.reverse.prod = L.prod
  | [], _ => rfl
  | a :: l, hL => by
      have ha : a ∈ ruijsenaarsSubalgebra f n δ κ := hL a List.mem_cons_self
      have hl : ∀ x ∈ l, x ∈ ruijsenaarsSubalgebra f n δ κ :=
        fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
      rw [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        list_prod_reverse_of_mem hf δ κ l hl,
        ruijsenaarsSubalgebra_mul_comm hf δ κ (list_prod_mem_ruijsenaarsSubalgebra l hl) ha,
        ← List.prod_cons]

/-- Descending-order chain expansion of $H_l$ with rescaled operator factors ordered from $d$
down to $1$: $D_{l_d - l_{d-1}}^{(l_d)} \cdots D_{l_1 - l_0}^{(l_1)}$. -/
theorem higherRuijsenaarsOp_eq_sum_chains_reverse {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (δ κ : ℂ) {l : ℕ} (hl : 1 ≤ l)
    (hδ : ∀ m : ℕ, 1 ≤ m → m ≤ l → f ((m : ℂ) * δ) ≠ 0) :
    higherRuijsenaarsOp f n δ κ l =
      ∑ d ∈ Finset.Icc 1 l, (-1 : ℂ) ^ (l - d) •
        ∑ c ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (l + 1))).filter
            (fun c : Fin (d + 1) → Fin (l + 1) ↦
              StrictMono c ∧ (c 0 : ℕ) = 0 ∧ (c (Fin.last d) : ℕ) = l),
          (List.ofFn fun i : Fin d ↦
            rescaledRuijsenaarsOp f n δ κ (c i.succ : ℕ)
              ((c i.succ : ℕ) - (c i.castSucc : ℕ))).reverse.prod := by
  classical
  rw [higherRuijsenaarsOp_eq_sum_chains hf δ κ hl hδ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine (list_prod_reverse_of_mem hf δ κ _ ?_).symm
  intro x hx
  rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
  exact rescaledRuijsenaarsOp_mem_ruijsenaarsSubalgebra f n δ κ _ _

/-! ### 4. Compiling errata counterexamples and elliptic non-vacuity witness -/

private lemma ruijsenaarsOp_self_ne_zero {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    (n : ℕ) (δ κ : ℂ) :
    ruijsenaarsOp f n δ κ n ≠ 0 := by
  intro hzero
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext I
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ Finset.eq_univ_of_card I (by simpa using h),
      fun h ↦ ⟨Finset.subset_univ _, by simp [h]⟩⟩
  rw [ruijsenaarsOp_def, hpow, Finset.sum_singleton, ruijsenaarsCoeff_univ,
    ShiftDiffOp.single_eq_zero] at hzero
  obtain ⟨y₀, hy₀⟩ := Complex.nonempty_regularShiftLocus hf.differentiable hf.exists_ne_zero n δ
  exact one_ne_zero (congrFun hzero ⟨y₀, hy₀⟩)

/-- Rational counterexample (`f = id`, `n = 3`, `δ = 1`, `κ = 2`) showing that replacing
`-[3\kappa] D_3` by `+[3\kappa] D_3` in the $l = 3$ Wronski recurrence produces a nonzero
difference operator. -/
theorem not_wronski_recurrence_three_literal_plus :
    (id : ℂ → ℂ) (3 * 1) • higherRuijsenaarsOp id 3 1 2 3 -
      (id : ℂ → ℂ) (2 + 2 * 1) • (ruijsenaarsOp id 3 1 2 1 * higherRuijsenaarsOp id 3 1 2 2) +
      (id : ℂ → ℂ) (2 * 2 + 1) • (ruijsenaarsOp id 3 1 2 2 * higherRuijsenaarsOp id 3 1 2 1) +
      (id : ℂ → ℂ) (3 * 2) • ruijsenaarsOp id 3 1 2 3 ≠ 0 := by
  intro hbad
  have htrue := wronski_recurrence_three Complex.isHirotaEntire_id (n := 3) 1 2
    (by norm_num) (by norm_num) (by norm_num)
  have hdiff : (12 : ℂ) • ruijsenaarsOp id 3 1 2 3 = 0 := by
    have hsub :
        ((id : ℂ → ℂ) (3 * 1) • higherRuijsenaarsOp id 3 1 2 3 -
          (id : ℂ → ℂ) (2 + 2 * 1) • (ruijsenaarsOp id 3 1 2 1 * higherRuijsenaarsOp id 3 1 2 2) +
          (id : ℂ → ℂ) (2 * 2 + 1) • (ruijsenaarsOp id 3 1 2 2 * higherRuijsenaarsOp id 3 1 2 1) +
          (id : ℂ → ℂ) (3 * 2) • ruijsenaarsOp id 3 1 2 3) -
        ((id : ℂ → ℂ) (3 * 1) • higherRuijsenaarsOp id 3 1 2 3 -
          (id : ℂ → ℂ) (2 + 2 * 1) • (ruijsenaarsOp id 3 1 2 1 * higherRuijsenaarsOp id 3 1 2 2) +
          (id : ℂ → ℂ) (2 * 2 + 1) • (ruijsenaarsOp id 3 1 2 2 * higherRuijsenaarsOp id 3 1 2 1) -
          (id : ℂ → ℂ) (3 * 2) • ruijsenaarsOp id 3 1 2 3) = 0 := by
      rw [hbad, htrue, sub_zero]
    simp only [id_eq] at hsub
    norm_num at hsub
    rw [← hsub]; module
  have hD3 : ruijsenaarsOp id 3 1 2 3 = 0 :=
    (smul_eq_zero.mp hdiff).resolve_left (by norm_num)
  exact ruijsenaarsOp_self_ne_zero Complex.isHirotaEntire_id 3 1 2 hD3

private lemma toFinsupp_finset_sum_apply {f : ℂ → ℂ} {n : ℕ} {δ : ℂ} {α : Type*}
    (S : Finset α) (g : α → DiffOp f n δ) (μ : Fin n → ℕ)
    (x : Complex.RegularShiftLocus f n δ) :
    (∑ a ∈ S, g a).toFinsupp μ x = ∑ a ∈ S, (g a).toFinsupp μ x := by
  classical
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a S hnot ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ShiftDiffOp.toFinsupp_add, Finsupp.add_apply,
      Pi.add_apply, ih]

private lemma ruijsenaarsOp_two_mul_one_id_ne_zero :
    ruijsenaarsOp id 3 1 2 2 * ruijsenaarsOp id 3 1 2 1 ≠ 0 := by
  classical
  intro hzero
  let y₀ : Fin 3 → ℂ := fun i ↦ (i.1 : ℂ) * Complex.I
  have hy₀_im_ne : ∀ {i j : Fin 3}, i ≠ j → ∀ r : ℝ, y₀ i - y₀ j + (r : ℂ) ≠ 0 :=
    fun {i j} hij r heq ↦ by
      have him := congrArg Complex.im heq
      simp only [y₀, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero,
        Complex.ofReal_im, Complex.zero_im] at him
      exact hij (Fin.ext (by exact_mod_cast sub_eq_zero.mp him))
  have hy₀_mem : y₀ ∈ Complex.RegularShiftLocus id 3 1 := fun i j hij k ↦ by
    simpa [id_eq] using hy₀_im_ne hij (k : ℝ)
  let x₀ : Complex.RegularShiftLocus id 3 1 := ⟨y₀, hy₀_mem⟩
  let μ₀ : Fin 3 → ℕ := fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 then 1 else 0
  let I₀ : Finset (Fin 3) := {0, 1}
  let J₀ : Finset (Fin 3) := {0}
  have hexp :
      ruijsenaarsOp id 3 1 2 2 * ruijsenaarsOp id 3 1 2 1 =
        ∑ IJ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
            (Finset.univ : Finset (Fin 3)).powersetCard 1,
          ShiftDiffOp.single (indicatorVec IJ.1 + indicatorVec IJ.2)
            (fun x ↦ ruijsenaarsCoeff id 1 2 IJ.1 x *
              ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x (indicatorVec IJ.1))) := by
    rw [ruijsenaarsOp_def, ruijsenaarsOp_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun IJ _ ↦ ?_
    rw [ShiftDiffOp.single_mul_single (k := ℂ) (act := Complex.shiftAct id 3 1)]
    congr 1; ext x; simp [shiftPoint_def]
  have hval0 : (ruijsenaarsOp id 3 1 2 2 * ruijsenaarsOp id 3 1 2 1).toFinsupp μ₀ x₀ = 0 := by
    simp [hzero]
  rw [hexp, toFinsupp_finset_sum_apply] at hval0
  have hsingle : ∀ IJ : Finset (Fin 3) × Finset (Fin 3),
      (ShiftDiffOp.single (indicatorVec IJ.1 + indicatorVec IJ.2)
        (fun x ↦ ruijsenaarsCoeff id 1 2 IJ.1 x *
          ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x (indicatorVec IJ.1))) :
            DiffOp id 3 1).toFinsupp μ₀ x₀ =
        if indicatorVec IJ.1 + indicatorVec IJ.2 = μ₀ then
          ruijsenaarsCoeff id 1 2 IJ.1 x₀ *
            ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x₀ (indicatorVec IJ.1))
        else 0 := fun IJ ↦ by
    rw [ShiftDiffOp.toFinsupp_single, Finsupp.single_apply]
    by_cases hμ : indicatorVec IJ.1 + indicatorVec IJ.2 = μ₀ <;> simp [hμ]
  simp_rw [hsingle] at hval0
  have huniq : ∀ IJ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
      (Finset.univ : Finset (Fin 3)).powersetCard 1,
      indicatorVec IJ.1 + indicatorVec IJ.2 = μ₀ ↔ IJ = (I₀, J₀) := by
    intro IJ hIJ
    rcases Finset.mem_product.mp hIJ with ⟨hI, hJ⟩
    have hI_card := (Finset.mem_powersetCard.mp hI).2
    have hJ_card := (Finset.mem_powersetCard.mp hJ).2
    refine ⟨fun hsum ↦ ?_, fun heq ↦ ?_⟩
    · have h0 : indicatorVec IJ.1 0 + indicatorVec IJ.2 0 = 2 := by
        simpa [μ₀] using congrFun hsum 0
      have h1 : indicatorVec IJ.1 1 + indicatorVec IJ.2 1 = 1 := by
        simpa [μ₀] using congrFun hsum 1
      have h2 : indicatorVec IJ.1 2 + indicatorVec IJ.2 2 = 0 := by
        simpa [μ₀, show ((2 : Fin 3) : ℕ) = 2 from rfl] using congrFun hsum 2
      simp only [indicatorVec_apply] at h0 h1 h2
      have h0I : (0 : Fin 3) ∈ IJ.1 := by
        by_cases h : (0 : Fin 3) ∈ IJ.1
        · exact h
        · by_cases h' : (0 : Fin 3) ∈ IJ.2 <;> simp only [h, h', ↓reduceIte] at h0 <;> omega
      have h0J : (0 : Fin 3) ∈ IJ.2 := by
        by_cases h' : (0 : Fin 3) ∈ IJ.2
        · exact h'
        · simp only [h0I, h', ↓reduceIte] at h0; omega
      have hJ_eq : IJ.2 = J₀ := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hJ_card
        rw [ha] at h0J ⊢
        rw [← Finset.mem_singleton.mp h0J]
      have h1I : (1 : Fin 3) ∈ IJ.1 := by
        have h1notJ : (1 : Fin 3) ∉ IJ.2 := by simp [hJ_eq, J₀]
        by_cases h : (1 : Fin 3) ∈ IJ.1
        · exact h
        · simp only [h, h1notJ, ↓reduceIte] at h1; omega
      have h2notI : (2 : Fin 3) ∉ IJ.1 := fun h ↦ by
        by_cases h' : (2 : Fin 3) ∈ IJ.2 <;> simp only [h, h', ↓reduceIte] at h2 <;> omega
      have hI_eq : IJ.1 = I₀ := by
        ext z
        fin_cases z <;> simp [I₀, h0I, h1I, h2notI]
      exact Prod.ext hI_eq hJ_eq
    · subst heq
      ext z
      fin_cases z <;> simp [indicatorVec_apply, I₀, J₀, μ₀]
  have hmem0 : (I₀, J₀) ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
      (Finset.univ : Finset (Fin 3)).powersetCard 1 := by decide
  have hcollapse :
      (∑ IJ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
          (Finset.univ : Finset (Fin 3)).powersetCard 1,
        if indicatorVec IJ.1 + indicatorVec IJ.2 = μ₀ then
          ruijsenaarsCoeff id 1 2 IJ.1 x₀ *
            ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x₀ (indicatorVec IJ.1))
        else 0) =
      ruijsenaarsCoeff id 1 2 I₀ x₀ *
        ruijsenaarsCoeff id 1 2 J₀ (shiftPoint x₀ (indicatorVec I₀)) := by
    have hrew : ∀ IJ ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 ×ˢ
        (Finset.univ : Finset (Fin 3)).powersetCard 1,
        (if indicatorVec IJ.1 + indicatorVec IJ.2 = μ₀ then
          ruijsenaarsCoeff id 1 2 IJ.1 x₀ *
            ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x₀ (indicatorVec IJ.1))
        else 0) =
        if IJ = (I₀, J₀) then
          ruijsenaarsCoeff id 1 2 IJ.1 x₀ *
            ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x₀ (indicatorVec IJ.1))
        else 0 := fun IJ hIJ ↦ if_congr (huniq IJ hIJ) rfl rfl
    rw [Finset.sum_congr rfl hrew,
      Finset.sum_ite_eq' _ (I₀, J₀) (fun IJ ↦ ruijsenaarsCoeff id 1 2 IJ.1 x₀ *
        ruijsenaarsCoeff id 1 2 IJ.2 (shiftPoint x₀ (indicatorVec IJ.1))),
      ite_eq_left hmem0]
  rw [hcollapse] at hval0
  have hI₀_ne : ruijsenaarsCoeff id 1 2 I₀ x₀ ≠ 0 := by
    rw [ruijsenaarsCoeff_apply]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    exact div_ne_zero (by simpa [x₀, id_eq] using hy₀_im_ne hij 2)
      (by simpa [x₀, id_eq] using hy₀_im_ne hij 0)
  have hJ₀_ne : ruijsenaarsCoeff id 1 2 J₀ (shiftPoint x₀ (indicatorVec I₀)) ≠ 0 := by
    rw [ruijsenaarsCoeff_apply]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    let m : ℤ := (indicatorVec I₀ i : ℤ) - (indicatorVec I₀ j : ℤ)
    have hnum : (shiftPoint x₀ (indicatorVec I₀)).1 i -
        (shiftPoint x₀ (indicatorVec I₀)).1 j + 2 = y₀ i - y₀ j + (((m + 2 : ℤ) : ℝ) : ℂ) := by
      simp only [coe_shiftPoint_apply, x₀, m, mul_one]
      push_cast; ring
    have hden : (shiftPoint x₀ (indicatorVec I₀)).1 i -
        (shiftPoint x₀ (indicatorVec I₀)).1 j = y₀ i - y₀ j + ((m : ℝ) : ℂ) := by
      simp only [coe_shiftPoint_apply, x₀, m, mul_one]
      push_cast; ring
    rw [id_eq, id_eq, hnum, hden]
    exact div_ne_zero (hy₀_im_ne hij (m + 2 : ℤ)) (hy₀_im_ne hij m)
  exact mul_ne_zero hI₀_ne hJ₀_ne hval0

/-- Rational counterexample (`f = id`, `n = 3`, `δ = 1`, `κ = 2`) showing that replacing
$[\kappa + 2\delta]$ by $[\kappa + \delta]$ in the $D_2 D_1$ coefficient of $H_3$ is false. -/
theorem not_higherRuijsenaarsOp_three_literal_kappa_add_delta :
    higherRuijsenaarsOp id 3 1 2 3 ≠
      (((id : ℂ → ℂ) 2 * (id : ℂ → ℂ) (2 + 1) * (id : ℂ → ℂ) (2 + 2 * 1)) /
          ((id : ℂ → ℂ) 1 * (id : ℂ → ℂ) (2 * 1) * (id : ℂ → ℂ) (3 * 1))) •
        (ruijsenaarsOp id 3 1 2 1 ^ 3) -
      (((id : ℂ → ℂ) (2 * 2) * (id : ℂ → ℂ) (2 + 1)) /
          ((id : ℂ → ℂ) (2 * 1) * (id : ℂ → ℂ) (3 * 1))) •
        (ruijsenaarsOp id 3 1 2 2 * ruijsenaarsOp id 3 1 2 1) -
      (((id : ℂ → ℂ) 2 * (id : ℂ → ℂ) (2 * 2 + 1)) /
          ((id : ℂ → ℂ) 1 * (id : ℂ → ℂ) (3 * 1))) •
        (ruijsenaarsOp id 3 1 2 1 * ruijsenaarsOp id 3 1 2 2) +
      ((id : ℂ → ℂ) (3 * 2) / (id : ℂ → ℂ) (3 * 1)) • ruijsenaarsOp id 3 1 2 3 := by
  intro hbad
  have htrue := higherRuijsenaarsOp_three Complex.isHirotaEntire_id (n := 3) 1 2
    (by norm_num) (by norm_num) (by norm_num)
  have hdiff : (-2 / 3 : ℂ) • (ruijsenaarsOp id 3 1 2 2 * ruijsenaarsOp id 3 1 2 1) = 0 := by
    have hsub : higherRuijsenaarsOp id 3 1 2 3 - higherRuijsenaarsOp id 3 1 2 3 = 0 := sub_self _
    nth_rw 1 [htrue] at hsub
    rw [hbad] at hsub
    simp only [id_eq] at hsub
    norm_num at hsub
    rw [← hsub]; module
  exact ruijsenaarsOp_two_mul_one_id_ne_zero
    ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))

/-- Rational counterexample (`f = id`, `n = 2`, `l = 2`, `δ = 1`, `κ = 2`) showing that replacing
the bottom-left entry $D_2^{(2)}$ of the $2 \times 2$ Hessenberg matrix by the literally printed
$D_2^{(1)}$ (with $l - r = 1 - 2 = -1$ in formula (3.1)) fails to equal $H_2$. -/
theorem not_higherRuijsenaarsOp_two_eq_det_literal_bottom_left :
    higherRuijsenaarsOp id 2 1 2 2 ≠
      ((@Matrix.det (Fin 2) _ _
        (ruijsenaarsSubalgebra id 2 1 2)
        (ruijsenaarsCommRing Complex.isHirotaEntire_id 2 1 2)
        (Matrix.of fun i j : Fin 2 ↦
          if i.1 = 1 ∧ j.1 = 0 then
            ((id : ℂ → ℂ) ((2 : ℂ) * 2 + (((1 : ℤ) - 2 : ℤ) : ℂ) * 1) /
              (id : ℂ → ℂ) ((1 : ℂ) * 1)) • ruijsenaarsSubOp id 2 1 2 2
          else
            (id ((((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) * 2 + (j.1 : ℂ) * 1) /
                id (((i.1 + 1 : ℕ) : ℂ) * 1)) •
              ruijsenaarsSubOpInt id 2 1 2 ((i : ℤ) - (j : ℤ) + 1))) :
        DiffOp id 2 1) := by
  intro hbad
  have htrue := higherRuijsenaarsOp_eq_det Complex.isHirotaEntire_id (n := 2) 1 2 2
    fun m hm1 hm2 ↦ by interval_cases m <;> norm_num
  have hsub : higherRuijsenaarsOp id 2 1 2 2 - higherRuijsenaarsOp id 2 1 2 2 = 0 := sub_self _
  nth_rw 1 [htrue] at hsub
  rw [hbad] at hsub
  let _ : CommRing (ruijsenaarsSubalgebra id 2 1 2) :=
    ruijsenaarsCommRing Complex.isHirotaEntire_id 2 1 2
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at hsub
  simp only [Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
    false_and, ↓reduceIte, and_true, and_self, id_eq, sub_zero, Nat.cast_zero, Nat.cast_one,
    Int.cast_one, Int.reduceSub, one_mul, zero_add] at hsub
  norm_num [ruijsenaarsSubOpInt, ruijsenaarsSubOp] at hsub
  have hD2 : ruijsenaarsOp id 2 1 2 2 = 0 := by rw [← hsub]; module
  exact ruijsenaarsOp_self_ne_zero Complex.isHirotaEntire_id 2 1 2 hD2

private lemma jacobiOddTheta_I_rat_ne_zero {m q : ℕ} (hm1 : 1 ≤ m) (hm2 : m < q) :
    UpperHalfPlane.I.jacobiOddTheta ((m : ℂ) * (1 / (q : ℂ))) ≠ 0 := by
  intro hz
  rw [UpperHalfPlane.jacobiOddTheta_eq_zero_iff, PeriodPair.mem_lattice] at hz
  obtain ⟨a, b, hab⟩ := hz
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
    UpperHalfPlane.coe_I, mul_one] at hab
  have hre := (congrArg Complex.re hab).symm
  have hdiv : (m : ℝ) * (q : ℝ)⁻¹ = (b : ℝ) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, one_div] using hre
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_eq : (m : ℝ) = (b : ℝ) * (q : ℝ) := by
    field_simp [hq_ne] at hdiv
    linarith
  have hm_int : (m : ℤ) = b * (q : ℤ) := by exact_mod_cast hm_eq
  rcases le_or_gt b 0 with hb0 | hb1
  · have hnonpos : b * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb0 (Nat.cast_nonneg q)
    omega
  · have hge : (q : ℤ) ≤ b * (q : ℤ) := by
      simpa using mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hb1) (Nat.cast_nonneg q)
    omega

/-- Concrete elliptic Jacobi-theta non-vacuity witness instantiating the $2 \times 2$ forward
Hessenberg determinant formula at $f = \theta_1(\cdot \mid i)$, $n = 2$, $l = 2$,
$\delta = 1 / 5$, and $\kappa = 1 / 7$, together with nonvanishing $D_2 \ne 0$. -/
theorem jacobiOddTheta_higherRuijsenaarsOp_two_eq_det :
    higherRuijsenaarsOp UpperHalfPlane.I.jacobiOddTheta 2 (1 / 5) (1 / 7) 2 =
      ((@Matrix.det (Fin 2) _ _
        (ruijsenaarsSubalgebra UpperHalfPlane.I.jacobiOddTheta 2 (1 / 5) (1 / 7))
        (ruijsenaarsCommRing (Complex.isHirotaEntire_jacobiOddTheta UpperHalfPlane.I)
          2 (1 / 5) (1 / 7))
        (Matrix.of fun i j : Fin 2 ↦
          (UpperHalfPlane.I.jacobiOddTheta
              ((((i : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) * (1 / 7) + (j.1 : ℂ) * (1 / 5)) /
            UpperHalfPlane.I.jacobiOddTheta (((i.1 + 1 : ℕ) : ℂ) * (1 / 5))) •
            ruijsenaarsSubOpInt UpperHalfPlane.I.jacobiOddTheta 2 (1 / 5) (1 / 7)
              ((i : ℤ) - (j : ℤ) + 1))) :
        DiffOp UpperHalfPlane.I.jacobiOddTheta 2 (1 / 5)) ∧
      ruijsenaarsOp UpperHalfPlane.I.jacobiOddTheta 2 (1 / 5) (1 / 7) 2 ≠ 0 :=
  ⟨higherRuijsenaarsOp_eq_det (Complex.isHirotaEntire_jacobiOddTheta UpperHalfPlane.I)
    (1 / 5) (1 / 7) 2
    (fun m hm1 hm2 ↦ by
      simpa using jacobiOddTheta_I_rat_ne_zero (m := m) (q := 5) hm1 (by omega)),
    ruijsenaarsOp_self_ne_zero (Complex.isHirotaEntire_jacobiOddTheta UpperHalfPlane.I)
      2 (1 / 5) (1 / 7)⟩

end Papers.arxiv_2012_03135
