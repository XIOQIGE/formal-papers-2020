module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjun Liu, Leroy Chew, Marijn Heule,
   "Avoiding Monochromatic Rectangles Using Shift Patterns", arXiv:2012.12582 (v1),
   https://arxiv.org/abs/2012.12582. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12582.GridConstructionsLarge
public import Papers.arxiv_2012_12582.GridSymmetries

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 5 Open Problems, `G_{26, 26}` Infeasibility Bounds, and Extensions

Formalization of Section 5 (`section:discussions`, `main.tex:4361-4363`, `4449-4469`) of
`arXiv:2012.12582v1` (*Avoiding Monochromatic Rectangles Using Shift Patterns* by Zhenjun Liu,
Leroy Chew, and Marijn Heule), proved under standard Lean axioms.

## Main declarations

- `no_shift_26_coloring_26_26`, `no_colorDist_2_2_5_13`, `no_singleShift_13_coloring_26_26`,
  `colorDist_13_13_5_2_bounds`: Section 5.1.1 bounds and impossibility results for full-grid
  shift partitions of $G_{26, 26}$ with $k = 5$ (`z = 26`, `z = 13`, `z = 2`).
- `IsRectFreeColoring.topTwoRows`, `rectFree_topTwoRows_iff_of_z3`: Section 5.1.3 completeness
  of two-row partial shift subgrids (`topTwoRows` from `GridSymmetries`) for $z = 3$.
- `BothShiftsImpliesOneShiftConjecture`, `bothShiftsImpliesOneShift_rightShift_equiv`:
  Section 5.2.1 Conjecture 1 and its row-reversal equivalence to right shifts.
- `HasBalancedSquareBothShift`, `HasBalancedSquareShift`,
  `exists_balancedSquareShift_iff_singleDir`, `PrimeGridBalancedShiftConjecture`,
  `extendWithBottomStripes`, `extendWithBottomStripes_isRectFree`,
  `isGridColorable_sq_add_of_balanced`, `isGridColorable_sq_add_of_primeGridConjecture`,
  `primeBalancedGrid`, `primeGridBalancedShift_of_prime`,
  `primeGridBalancedShiftConjecture_holds`, `isGridColorable_sq_add_of_prime`,
  `primeGridBalancedShift_2`, `primeGridBalancedShift_3`, `primeGridBalancedShift_5`:
  Section 5.2.2 Conjecture 2, the unconditional `G_{k^2 + k, k^2}` extension theorem, the
  unconditional algebraic proof of Conjecture 2 for all primes `k`, and verified instances
  `k ∈ {2, 3, 5}`.
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. Section 5.1.1: Shift-pattern bounds on `G_{26, 26}` with `k = 5` -/

/-- No rectangle-free 5-coloring of $G_{26, 26}$ has a `26`-subgrid shift pattern
(`main.tex:4362`, via `no_shift_coloring_between_sq_and_add`). -/
theorem no_shift_26_coloring_26_26 :
    ¬ ∃ χ : GridColoring 26 26 5, IsRectFreeColoring χ ∧ HasGridBothShift 26 χ := by
  rintro ⟨χ, hrect, hboth⟩
  have hsingle := (hasSingleSubgridShift_iff χ).mpr ((hasGridBothShift_iff 26 χ).mp hboth 0 0)
  exact no_shift_coloring_between_sq_and_add (n := 26) (k := 5)
    (by omega) (by omega) (by omega) ⟨χ, hrect, hsingle⟩

private lemma fin5_quad_sum_le_ten :
    ∀ a b p d : Fin 5,
      a.1 ^ 2 - a.1 + (p.1 ^ 2 - p.1) ≤ 12 → b.1 ^ 2 - b.1 + (d.1 ^ 2 - d.1) ≤ 12 →
      a.1 ^ 2 - a.1 + (b.1 ^ 2 - b.1) ≤ 12 → p.1 ^ 2 - p.1 + (d.1 ^ 2 - d.1) ≤ 12 →
      a.1 * b.1 + p.1 * d.1 ≤ 13 → a.1 * p.1 + b.1 * d.1 ≤ 13 →
      a.1 + b.1 + p.1 + d.1 ≤ 10 := by
  decide

/-- There is no valid `2 × 2` color distribution solution for $k = 5$ colors and subgrid size
$z = 13$ (`main.tex:4362`). -/
theorem no_colorDist_2_2_5_13 :
    ∀ v : Fin 5 → Fin 2 → Fin 2 → ℕ, ¬ IsColorDistributionSolution 2 2 5 13 v := by
  intro v hv
  rcases (isColorDistributionSolution_iff 2 2 5 13 v).mp hv with
    ⟨hsum, hoddCol, _, hdotCol, hoddRow, _, hdotRow⟩
  have hle4 : ∀ x : ℕ, x ^ 2 - x ≤ 12 → x ≤ 4 := fun x hx ↦ by
    by_contra hgt; have : 5 ≤ x := by omega
    have : 5 * x ≤ x ^ 2 := by nlinarith
    omega
  have hcolor_le : ∀ c : Fin 5, ∑ i : Fin 2, ∑ j : Fin 2, v c i j ≤ 10 := fun c ↦ by
    have hc0 := hoddCol ⟨6, rfl⟩ c 0; have hc1 := hoddCol ⟨6, rfl⟩ c 1
    have hr0 := hoddRow ⟨6, rfl⟩ c 0; have hr1 := hoddRow ⟨6, rfl⟩ c 1
    have hdc := hdotCol c (show (0 : Fin 2) ≠ 1 by decide)
    have hdr := hdotRow c (show (0 : Fin 2) ≠ 1 by decide)
    simp only [Fin.sum_univ_two] at hc0 hc1 hr0 hr1 hdc hdr ⊢
    have hfin := fin5_quad_sum_le_ten
      ⟨v c 0 0, Nat.lt_succ_of_le (hle4 _ (by omega))⟩
      ⟨v c 0 1, Nat.lt_succ_of_le (hle4 _ (by omega))⟩
      ⟨v c 1 0, Nat.lt_succ_of_le (hle4 _ (by omega))⟩
      ⟨v c 1 1, Nat.lt_succ_of_le (hle4 _ (by omega))⟩ hc0 hc1 hr0 hr1 hdc hdr
    simpa only [add_assoc] using hfin
  have hle50 : ∑ c : Fin 5, ∑ i : Fin 2, ∑ j : Fin 2, v c i j ≤ 50 := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hcolor_le c
  have heq52 : ∑ c : Fin 5, ∑ i : Fin 2, ∑ j : Fin 2, v c i j = 52 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (f := fun c j ↦ v c _ j), hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- No rectangle-free 5-coloring of $G_{26, 26}$ admits a single-direction `13`-subgrid shift
pattern (`main.tex:4362`). -/
theorem no_singleShift_13_coloring_26_26 :
    ¬ ∃ χ : GridColoring 26 26 5, IsRectFreeColoring χ ∧
      (HasGridRightShift 13 χ ∨ HasGridLeftShift 13 χ) := by
  rintro ⟨χ, hrect, hshift⟩
  exact no_colorDist_2_2_5_13 (subgridFirstRowCount (x := 2) (y := 2) (z := 13) χ)
    (isColorDistributionSolution_of_shift (x := 2) (y := 2) (z := 13) (k := 5) hrect hshift)

private lemma colorDist_13_13_5_2_rowSum_sq_sub_le
    {v : Fin 5 → Fin 13 → Fin 13 → ℕ}
    (hv_le : ∀ (c : Fin 5) (i j : Fin 13), v c i j ≤ 1)
    (hdotCol : ∀ (c : Fin 5) {j₁ j₂ : Fin 13}, j₁ ≠ j₂ → ∑ i : Fin 13, v c i j₁ * v c i j₂ ≤ 2)
    (c : Fin 5) :
    ∑ i : Fin 13, ((∑ j : Fin 13, v c i j) ^ 2 - ∑ j : Fin 13, v c i j) ≤ 312 := by
  let r : Fin 13 → ℕ := fun i ↦ ∑ j : Fin 13, v c i j
  have hrow : ∀ i : Fin 13,
      r i ^ 2 - r i =
        ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, v c i p.1 * v c i p.2 := fun i ↦ by
    have hdiag_eq : ∑ j : Fin 13, v c i j * v c i j = r i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hv_le c i j
      rcases (show v c i j = 0 ∨ v c i j = 1 by omega) with h | h <;> simp [h]
    have hsq : r i ^ 2 =
        r i + ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, v c i p.1 * v c i p.2 := by
      calc
        r i ^ 2 = (∑ j : Fin 13, v c i j) * (∑ j : Fin 13, v c i j) := sq (r i)
        _ = ∑ p ∈ (Finset.univ : Finset (Fin 13)) ×ˢ (Finset.univ : Finset (Fin 13)),
              v c i p.1 * v c i p.2 := by rw [Finset.sum_mul_sum, ← Finset.sum_product']
        _ = (∑ p ∈ (Finset.univ : Finset (Fin 13)).diag, v c i p.1 * v c i p.2) +
              ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, v c i p.1 * v c i p.2 := by
            rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
        _ = r i + ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, v c i p.1 * v c i p.2 := by
            rw [Finset.sum_diag, hdiag_eq]
    rw [hsq, Nat.add_sub_cancel_left]
  calc
    ∑ i : Fin 13, (r i ^ 2 - r i)
      = ∑ i : Fin 13, ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, v c i p.1 * v c i p.2 :=
        Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = ∑ p ∈ (Finset.univ : Finset (Fin 13)).offDiag, ∑ i : Fin 13, v c i p.1 * v c i p.2 :=
        Finset.sum_comm
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 13)).offDiag, 2 :=
        Finset.sum_le_sum fun p hp ↦ hdotCol c (Finset.mem_offDiag.mp hp).2.2
    _ = 312 := by
        rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

/-- Structural bounds on any `13 × 13` color distribution solution for `k = 5`, `z = 2`
(`main.tex:4362`): every entry is `≤ 1`, total sum is `338`, and each color sums to `≤ 70`. -/
theorem colorDist_13_13_5_2_bounds {v : Fin 5 → Fin 13 → Fin 13 → ℕ}
    (hv : IsColorDistributionSolution 13 13 5 2 v) :
    (∀ c i j, v c i j ≤ 1) ∧
    (∑ c : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13, v c i j = 338) ∧
    (∀ c : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13, v c i j ≤ 70) := by
  rcases (isColorDistributionSolution_iff 13 13 5 2 v).mp hv with
    ⟨hsum, _, hevenCol, hdotCol, _, _, _⟩
  have hv_le : ∀ (c : Fin 5) (i j : Fin 13), v c i j ≤ 1 := fun c i j ↦ by
    have hcol := hevenCol ⟨1, rfl⟩ (by decide) c j
    have hsingle := Finset.single_le_sum
      (f := fun i' : Fin 13 ↦ (v c i' j) ^ 2 - v c i' j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    by_contra hgt
    have hsq : 2 * v c i j ≤ (v c i j) ^ 2 := by nlinarith [show 2 ≤ v c i j by omega]
    omega
  have htot : ∑ c : Fin 5, ∑ i : Fin 13, ∑ j : Fin 13, v c i j = 338 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (f := fun c j ↦ v c _ j), hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨hv_le, htot, fun c ↦ ?_⟩
  let r : Fin 13 → ℕ := fun i ↦ ∑ j : Fin 13, v c i j
  let e : ℕ := ∑ i : Fin 13, r i
  have hsub : ∑ i : Fin 13, (r i ^ 2 - r i) ≤ 312 :=
    colorDist_13_13_5_2_rowSum_sq_sub_le hv_le hdotCol c
  have hsq_le : ∑ i : Fin 13, r i ^ 2 ≤ e + 312 := by
    have hsplit : ∑ i : Fin 13, r i ^ 2 = (∑ i : Fin 13, (r i ^ 2 - r i)) + e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle_sq : r i ≤ r i ^ 2 := by nlinarith
      omega
    omega
  have hcs : e ^ 2 ≤ 13 * ∑ i : Fin 13, r i ^ 2 := by
    have hcs_int : (∑ i : Fin 13, (r i : ℤ)) ^ 2 ≤ (13 : ℤ) * ∑ i : Fin 13, (r i : ℤ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin 13 ↦ (1 : ℤ)) (fun i ↦ (r i : ℤ))
    exact_mod_cast hcs_int
  have hquad : e ^ 2 ≤ 13 * (e + 312) := hcs.trans (Nat.mul_le_mul_left 13 hsq_le)
  change e ≤ 70
  by_contra h71
  have hquad_z : (e : ℤ) ^ 2 ≤ 13 * ((e : ℤ) + 312) := by exact_mod_cast hquad
  have he_z : (71 : ℤ) ≤ (e : ℤ) := by exact_mod_cast (show 71 ≤ e by omega)
  nlinarith

/-! ### 2. Section 5.1.3: Positive two-row partial shift completeness for `z = 3` -/

/-- Rectangle-freeness of `χ` implies rectangle-freeness of `topTwoRows hm χ`
(`main.tex:4450`). -/
theorem IsRectFreeColoring.topTwoRows {m n k : ℕ} (hm : 2 ≤ m) {χ : GridColoring m n k}
    (h : IsRectFreeColoring χ) : IsRectFreeColoring (topTwoRows hm χ) := by
  rw [isRectFreeColoring_iff] at h ⊢
  intro a c b d hac hbd h1 h2 h3
  simp only [topTwoRows_apply] at h1 h2 h3
  exact h (fun heq ↦ hac (Fin.ext (Fin.mk.inj heq))) hbd h1 h2 h3

private lemma rectFree_topTwoRows_step_z3 {k : ℕ} {χ : GridColoring 3 3 k}
    (hshift : HasSingleSubgridShift χ)
    (htop : IsRectFreeColoring (topTwoRows (by omega) χ))
    {a c b d : Fin 3} (hc : c = a + 1) (hbd : b ≠ d)
    (h1 : χ (a, b) = χ (a, d)) (h2 : χ (a, b) = χ (c, b)) (h3 : χ (a, b) = χ (c, d)) :
    False := by
  have h00 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
  have h01 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
  have h0m : ∀ x : Fin 3, (⟨0 * 3 + x.1, by have := x.isLt; omega⟩ : Fin 3) = x :=
    fun _ ↦ Fin.ext (by simp)
  have h0z : (⟨0 * 3, by omega⟩ : Fin 3) = 0 := Fin.ext (by simp)
  rw [hasSingleSubgridShift_iff] at hshift
  rcases hshift with hleft | hright
  · have hL : ∀ r s : Fin 3, χ (r, s) = χ (0, s + r) := fun r s ↦ by
      have hs := (hasSubgridLeftShiftAt_iff 3 0 0 χ).mp hleft (by omega) (by omega) r s
      rwa [h0m r, h0m s, h0z, h0m (s + r)] at hs
    have hbd' : b + a ≠ d + a := fun heq ↦ hbd (add_right_cancel heq)
    have htop' := (isRectFreeColoring_iff (topTwoRows (by omega) χ)).mp htop
      (show (0 : Fin 2) ≠ 1 by decide) hbd'
    simp only [topTwoRows_apply, h00, h01] at htop'
    exact htop' ((hL a b).symm.trans (h1.trans (hL a d)))
      (by rw [← hL a b, h2, hc, hL (a + 1) b, ← add_assoc, ← hL 1 (b + a)])
      (by rw [← hL a b, h3, hc, hL (a + 1) d, ← add_assoc, ← hL 1 (d + a)])
  · have hR : ∀ r s : Fin 3, χ (r, s) = χ (0, s - r) := fun r s ↦ by
      have hs := (hasSubgridRightShiftAt_iff 3 0 0 χ).mp hright (by omega) (by omega) r s
      rwa [h0m r, h0m s, h0z, h0m (s - r)] at hs
    have hbd' : b - a ≠ d - a := fun heq ↦ hbd (sub_left_inj.mp heq)
    have htop' := (isRectFreeColoring_iff (topTwoRows (by omega) χ)).mp htop
      (show (0 : Fin 2) ≠ 1 by decide) hbd'
    simp only [topTwoRows_apply, h00, h01] at htop'
    exact htop' ((hR a b).symm.trans (h1.trans (hR a d)))
      (by rw [← hR a b, h2, hc, hR (a + 1) b, sub_add_eq_sub_sub, ← hR 1 (b - a)])
      (by rw [← hR a b, h3, hc, hR (a + 1) d, sub_add_eq_sub_sub, ← hR 1 (d - a)])

/-- For $z = 3$, any single-subgrid shift coloring `χ` is rectangle-free iff its first two rows
`topTwoRows (by omega) χ` are rectangle-free (`main.tex:4450`). -/
theorem rectFree_topTwoRows_iff_of_z3 {k : ℕ} {χ : GridColoring 3 3 k}
    (hshift : HasSingleSubgridShift χ) :
    IsRectFreeColoring χ ↔ IsRectFreeColoring (topTwoRows (by omega) χ) := by
  refine ⟨IsRectFreeColoring.topTwoRows (by omega), fun htop ↦ ?_⟩
  rw [isRectFreeColoring_iff]
  intro a c b d hac hbd h1 h2 h3
  have hstep : c = a + 1 ∨ a = c + 1 := by
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | decide
  rcases hstep with hc | ha
  · exact rectFree_topTwoRows_step_z3 hshift htop hc hbd h1 h2 h3
  · exact rectFree_topTwoRows_step_z3 hshift htop ha hbd
      (h2.symm.trans h3) h2.symm (h2.symm.trans h1)

/-! ### 3. Section 5.2.1: Conjecture 1 (`BothShiftsImpliesOneShiftConjecture`) -/

/-- Conjecture 1 (`main.tex:4457-4459`): for all positive $m, n, k, z$, if $G_{m, n}$ has a
rectangle-free $k$-coloring with `z`-subgrid shifts in both directions, then it has one with
all `z`-subgrids shifted in the left direction. -/
def BothShiftsImpliesOneShiftConjecture : Prop :=
  ∀ (m n k z : ℕ), 0 < m → 0 < n → 0 < k → 0 < z →
    (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridBothShift z χ) →
    (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridLeftShift z χ)

/-- Definitional unfolding of `BothShiftsImpliesOneShiftConjecture`. -/
@[simp]
theorem bothShiftsImpliesOneShiftConjecture_def :
    BothShiftsImpliesOneShiftConjecture =
      (∀ (m n k z : ℕ), 0 < m → 0 < n → 0 < k → 0 < z →
        (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridBothShift z χ) →
        (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridLeftShift z χ)) := by
  rfl

/-- Existence of a rectangle-free `k`-coloring with left-shift `z`-subgrids is equivalent to
existence with right-shift `z`-subgrids via block-wise row reversal `blockRowNegPerm`. -/
theorem exists_rectFree_leftShift_iff_rightShift (m n k z : ℕ) :
    (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridLeftShift z χ) ↔
    (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridRightShift z χ) := by
  constructor
  · rintro ⟨χ, hrect, hleft⟩
    exact ⟨rowPerm (blockRowNegPerm m z) χ, isRectFreeColoring_rowPerm _ hrect,
      (hasGridLeftShift_iff_rowPerm_rightShift z χ).mp hleft⟩
  · rintro ⟨χ', hrect', hright'⟩
    let ρ := blockRowNegPerm m z
    let χ := rowPerm ρ⁻¹ χ'
    have hcomp : rowPerm ρ χ = χ' := by
      funext ⟨i, j⟩
      rw [rowPerm_apply]; dsimp only [χ]; rw [rowPerm_apply]; simp
    refine ⟨χ, isRectFreeColoring_rowPerm _ hrect', ?_⟩
    rw [hasGridLeftShift_iff_rowPerm_rightShift z χ, hcomp]
    exact hright'

/-- Equivalence between Conjecture 1 stated with `HasGridLeftShift` and with
`HasGridRightShift`. -/
theorem bothShiftsImpliesOneShift_rightShift_equiv :
    BothShiftsImpliesOneShiftConjecture ↔
      ∀ (m n k z : ℕ), 0 < m → 0 < n → 0 < k → 0 < z →
        (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridBothShift z χ) →
        (∃ χ : GridColoring m n k, IsRectFreeColoring χ ∧ HasGridRightShift z χ) := by
  rw [bothShiftsImpliesOneShiftConjecture_def]
  exact ⟨fun h m n k z hm hn hk hz hex ↦
      (exists_rectFree_leftShift_iff_rightShift m n k z).mp (h m n k z hm hn hk hz hex),
    fun h m n k z hm hn hk hz hex ↦
      (exists_rectFree_leftShift_iff_rightShift m n k z).mpr (h m n k z hm hn hk hz hex)⟩

/-! ### 4. Section 5.2.2: Conjecture 2 and the `G_{k^2 + k, k^2}` extension theorem -/

/-- A `k`-coloring of $G_{k^2, k^2}$ has a balanced square both-shift if it is rectangle-free,
has `k`-subgrid shifts in either direction (`HasGridBothShift`), and every color occurs `k` times in
each `k × k` subgrid. -/
def HasBalancedSquareBothShift (k : ℕ) (χ : GridColoring (k * k) (k * k) k) : Prop :=
  IsRectFreeColoring χ ∧ HasGridBothShift k χ ∧
    ∀ (c i j : Fin k), subgridColorCount (x := k) (y := k) (z := k) χ c i j = k

/-- Characterization of `HasBalancedSquareBothShift`. -/
theorem hasBalancedSquareBothShift_iff (k : ℕ) (χ : GridColoring (k * k) (k * k) k) :
    HasBalancedSquareBothShift k χ ↔
      IsRectFreeColoring χ ∧ HasGridBothShift k χ ∧
        ∀ (c i j : Fin k), subgridColorCount (x := k) (y := k) (z := k) χ c i j = k := by
  rfl

/-- A `k`-coloring of $G_{k^2, k^2}$ has a balanced square shift pattern (`main.tex:771, 4467`)
if it is rectangle-free, has single-direction `k`-subgrid left shifts, and every color occurs `k`
times in each `k × k` subgrid. -/
def HasBalancedSquareShift (k : ℕ) (χ : GridColoring (k * k) (k * k) k) : Prop :=
  IsRectFreeColoring χ ∧ HasGridLeftShift k χ ∧
    ∀ (c i j : Fin k), subgridColorCount (x := k) (y := k) (z := k) χ c i j = k

/-- Characterization of `HasBalancedSquareShift`. -/
theorem hasBalancedSquareShift_iff (k : ℕ) (χ : GridColoring (k * k) (k * k) k) :
    HasBalancedSquareShift k χ ↔
      IsRectFreeColoring χ ∧ HasGridLeftShift k χ ∧
        ∀ (c i j : Fin k), subgridColorCount (x := k) (y := k) (z := k) χ c i j = k := by
  rfl

/-- Every `HasBalancedSquareShift` coloring satisfies `HasBalancedSquareBothShift`. -/
theorem HasBalancedSquareShift.toBoth {k : ℕ} {χ : GridColoring (k * k) (k * k) k}
    (h : HasBalancedSquareShift k χ) : HasBalancedSquareBothShift k χ := by
  rcases (hasBalancedSquareShift_iff k χ).mp h with ⟨hrect, hleft, hcnt⟩
  exact (hasBalancedSquareBothShift_iff k χ).mpr
    ⟨hrect, (hasGridBothShift_iff k χ).mpr
      (fun br bc ↦ Or.inl ((hasGridLeftShift_iff k χ).mp hleft br bc)), hcnt⟩

private def sqRowPairNeg (k : ℕ) : Equiv.Perm (Fin k × Fin k) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp

private def sqBlockRowNegPerm (k : ℕ) : Equiv.Perm (Fin (k * k)) :=
  (finProdFinEquiv (m := k) (n := k)).symm.trans
    ((sqRowPairNeg k).trans (finProdFinEquiv (m := k) (n := k)))

private lemma sqBlockRowNegPerm_apply {k : ℕ} (i r : Fin k) :
    sqBlockRowNegPerm k
      ⟨i.1 * k + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩ =
      ⟨i.1 * k + (-r : Fin k).1, by have := i.isLt; have := (-r).isLt; nlinarith⟩ := by
  have hL : (⟨i.1 * k + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩ : Fin (k * k)) =
      finProdFinEquiv (i, r) := by
    ext; simp; ring
  have hR : (⟨i.1 * k + (-r : Fin k).1,
      by have := i.isLt; have := (-r).isLt; nlinarith⟩ : Fin (k * k)) =
      finProdFinEquiv (i, -r) := by
    ext; simp; ring
  rw [hL, hR]
  simp [sqBlockRowNegPerm, sqRowPairNeg]

private lemma subgridColorCount_rowPerm_sqBlockRowNegPerm {k : ℕ}
    (χ : GridColoring (k * k) (k * k) k) (c i j : Fin k) :
    subgridColorCount (x := k) (y := k) (z := k)
      (rowPerm (sqBlockRowNegPerm k) χ) c i j =
      subgridColorCount (x := k) (y := k) (z := k) χ c i j := by
  rw [subgridColorCount_eq, subgridColorCount_eq]
  refine Finset.card_bij (fun p _ ↦ (-p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨r, s⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPerm_apply] at hp ⊢
    rwa [sqBlockRowNegPerm_apply] at hp
  · rintro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ heq
    rcases Prod.ext_iff.mp heq with ⟨hr, hs⟩
    exact Prod.ext (neg_inj.mp hr) hs
  · rintro ⟨r, s⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(-r, s), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowPerm_apply,
      sqBlockRowNegPerm_apply, neg_neg, hp]

private lemma hasGridLeftShift_rowPerm_sqBlockRowNegPerm {k : ℕ}
    {χ : GridColoring (k * k) (k * k) k} (hright : HasGridRightShift k χ) :
    HasGridLeftShift k (rowPerm (sqBlockRowNegPerm k) χ) := by
  rw [hasGridLeftShift_iff]
  intro br bc
  rw [hasSubgridLeftShiftAt_iff]
  intro hr hc r c
  have hk : 0 < k := Fin.pos r
  have : NeZero k := ⟨hk.ne'⟩
  have hbr : br < k := by nlinarith
  have hbc : bc < k := by nlinarith
  let bri : Fin k := ⟨br, hbr⟩
  rw [rowPerm_apply, rowPerm_apply]
  have heq1 : (⟨br * k + r.1, by have := r.isLt; omega⟩ : Fin (k * k)) =
      ⟨bri.1 * k + r.1, by have := bri.isLt; have := r.isLt; nlinarith⟩ := rfl
  have heq0 : (⟨br * k, by have := r.isLt; omega⟩ : Fin (k * k)) =
      ⟨bri.1 * k + (0 : Fin k).1,
        by have := bri.isLt; have := (0 : Fin k).isLt; nlinarith⟩ :=
    Fin.ext (by simp [bri])
  rw [heq1, sqBlockRowNegPerm_apply bri r, heq0, sqBlockRowNegPerm_apply bri 0, neg_zero]
  have hspec := (hasSubgridRightShiftAt_iff k br bc χ).mp
    ((hasGridRightShift_iff k χ).mp hright br bc) hr hc (-r) c
  have hsub : c - (-r) = c + r := by abel
  have hcol : (⟨bc * k + (c - -r).1, by have := (c - -r).isLt; omega⟩ : Fin (k * k)) =
      ⟨bc * k + (c + r).1, by have := (c + r).isLt; omega⟩ := by
    ext; dsimp; rw [hsub]
  simpa [bri, hcol] using hspec

/-- Existence of a balanced shifted `k`-coloring of $G_{k^2, k^2}$ is unchanged whether "shift
pattern" requires left shifts (`HasGridLeftShift`) or any uniform single direction
(`HasGridLeftShift k χ ∨ HasGridRightShift k χ`). -/
theorem exists_balancedSquareShift_iff_singleDir (k : ℕ) :
    (∃ χ : GridColoring (k * k) (k * k) k, HasBalancedSquareShift k χ) ↔
    (∃ χ : GridColoring (k * k) (k * k) k, IsRectFreeColoring χ ∧
      (HasGridLeftShift k χ ∨ HasGridRightShift k χ) ∧
      ∀ (c i j : Fin k), subgridColorCount (x := k) (y := k) (z := k) χ c i j = k) := by
  constructor
  · rintro ⟨χ, hbal⟩
    rcases (hasBalancedSquareShift_iff k χ).mp hbal with ⟨hrect, hleft, hcnt⟩
    exact ⟨χ, hrect, Or.inl hleft, hcnt⟩
  · rintro ⟨χ, hrect, hleft | hright, hcnt⟩
    · exact ⟨χ, (hasBalancedSquareShift_iff k χ).mpr ⟨hrect, hleft, hcnt⟩⟩
    · exact ⟨rowPerm (sqBlockRowNegPerm k) χ, (hasBalancedSquareShift_iff k _).mpr
        ⟨isRectFreeColoring_rowPerm _ hrect, hasGridLeftShift_rowPerm_sqBlockRowNegPerm hright,
         fun c i j ↦ by rw [subgridColorCount_rowPerm_sqBlockRowNegPerm]; exact hcnt c i j⟩⟩

/-- Conjecture 2 (`main.tex:4466-4469`): for every prime $k$, there exists a rectangle-free
$k$-coloring of $G_{k^2, k^2}$ with single-direction shifted $k$-subgrids and each color occurring
$k$ times per subgrid. -/
def PrimeGridBalancedShiftConjecture : Prop :=
  ∀ k : ℕ, Nat.Prime k → ∃ χ : GridColoring (k * k) (k * k) k, HasBalancedSquareShift k χ

/-- Definitional unfolding of `PrimeGridBalancedShiftConjecture`. -/
@[simp]
theorem primeGridBalancedShiftConjecture_def :
    PrimeGridBalancedShiftConjecture =
      (∀ k : ℕ, Nat.Prime k →
        ∃ χ : GridColoring (k * k) (k * k) k, HasBalancedSquareShift k χ) := by
  rfl

/-- Extension of a $k$-coloring `χ₀` of $G_{k^2, k^2}$ to $G_{k^2 + k, k^2}$ by appending $k$
rows of cyclic monochromatic $1 \times k$ stripes (`main.tex:4463-4469`, `figure: k2`). -/
def extendWithBottomStripes {k : ℕ} (χ₀ : GridColoring (k * k) (k * k) k) :
    GridColoring (k * k + k) (k * k) k :=
  fun p ↦
    if hi : p.1.1 < k * k then χ₀ (⟨p.1.1, hi⟩, p.2)
    else (⟨p.1.1 - k * k, by omega⟩ : Fin k) + ⟨p.2.1 / k, Nat.div_lt_of_lt_mul p.2.isLt⟩

/-- Evaluation of `extendWithBottomStripes` on the upper $k^2 \times k^2$ rows. -/
@[simp]
theorem extendWithBottomStripes_top {k : ℕ} (χ₀ : GridColoring (k * k) (k * k) k)
    (i : Fin (k * k + k)) (col : Fin (k * k)) (hi : i.1 < k * k) :
    extendWithBottomStripes χ₀ (i, col) = χ₀ (⟨i.1, hi⟩, col) := by
  dsimp only [extendWithBottomStripes]; split_ifs; rfl

/-- Evaluation of `extendWithBottomStripes` on the lower $k$ rows. -/
theorem extendWithBottomStripes_ge {k : ℕ} (χ₀ : GridColoring (k * k) (k * k) k)
    (i : Fin (k * k + k)) (col : Fin (k * k)) (hi : k * k ≤ i.1) :
    extendWithBottomStripes χ₀ (i, col) =
      (⟨i.1 - k * k, by omega⟩ : Fin k) + ⟨col.1 / k, Nat.div_lt_of_lt_mul col.isLt⟩ := by
  dsimp only [extendWithBottomStripes]
  split_ifs
  · omega
  · rfl

/-- Evaluation of `extendWithBottomStripes` on block coordinates in the lower $k$ rows. -/
@[simp]
theorem extendWithBottomStripes_bottom {k : ℕ} (χ₀ : GridColoring (k * k) (k * k) k)
    (r j s : Fin k) :
    extendWithBottomStripes χ₀
      (⟨k * k + r.1, by omega⟩,
       ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = r + j := by
  have hk : 0 < k := Fin.pos r
  rw [extendWithBottomStripes_ge _ _ _ (by dsimp; omega)]
  have h1 : (⟨(k * k + r.1) - k * k, by omega⟩ : Fin k) = r := by ext; simp
  have h2 : (⟨(j.1 * k + s.1) / k,
      Nat.div_lt_of_lt_mul (by nlinarith [j.isLt, s.isLt])⟩ : Fin k) = j := by
    ext; dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  rw [h1, h2]

/-- The upper $k^2 \times k^2$ subgrid of `extendWithBottomStripes χ₀` equals `χ₀`. -/
@[simp]
theorem topSquarePart_extendWithBottomStripes {k : ℕ}
    (χ₀ : GridColoring (k * k) (k * k) k) :
    topSquarePart (extendWithBottomStripes χ₀) = χ₀ := by
  funext ⟨i, col⟩
  rw [topSquarePart_apply, extendWithBottomStripes_top _ _ _ i.isLt]

/-- The lower $k$ rows of `extendWithBottomStripes χ₀` form monochromatic stripes. -/
theorem hasMonochromaticBottomStripes_extendWithBottomStripes {k : ℕ}
    (χ₀ : GridColoring (k * k) (k * k) k) :
    HasMonochromaticBottomStripes (extendWithBottomStripes χ₀) := by
  rw [hasMonochromaticBottomStripes_iff]
  exact ⟨1, fun r j s ↦ by simp⟩

private lemma subgridFirstRowCount_ge_two_of_same_row {k : ℕ}
    {χ₀ : GridColoring (k * k) (k * k) k} {col₀ i j r₀ s₁ s₂ : Fin k}
    (hsh : HasSubgridLeftShiftAt k i.1 j.1 χ₀ ∨ HasSubgridRightShiftAt k i.1 j.1 χ₀)
    (hs : s₁ ≠ s₂)
    (hs₁ : χ₀ (⟨i.1 * k + r₀.1, by have := i.isLt; have := r₀.isLt; nlinarith⟩,
               ⟨j.1 * k + s₁.1, by have := j.isLt; have := s₁.isLt; nlinarith⟩) = col₀)
    (hs₂ : χ₀ (⟨i.1 * k + r₀.1, by have := i.isLt; have := r₀.isLt; nlinarith⟩,
               ⟨j.1 * k + s₂.1, by have := j.isLt; have := s₂.isLt; nlinarith⟩) = col₀) :
    2 ≤ subgridFirstRowCount (x := k) (y := k) (z := k) χ₀ col₀ i j := by
  have : NeZero k := ⟨(Fin.pos r₀).ne'⟩
  have hri : i.1 * k + k ≤ k * k := by have := i.isLt; nlinarith
  have hcj : j.1 * k + k ≤ k * k := by have := j.isLt; nlinarith
  rw [subgridFirstRowCount_eq]
  let F : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦
    χ₀ (⟨i.1 * k, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
        ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = col₀
  change 2 ≤ F.card
  rcases hsh with hleft | hright
  · have h1 := (hasSubgridLeftShiftAt_iff k i.1 j.1 χ₀).mp hleft hri hcj r₀ s₁
    have h2 := (hasSubgridLeftShiftAt_iff k i.1 j.1 χ₀).mp hleft hri hcj r₀ s₂
    exact Finset.one_lt_card.mpr
      ⟨s₁ + r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm.trans hs₁⟩,
       s₂ + r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm.trans hs₂⟩,
       fun heq ↦ hs (add_right_cancel heq)⟩
  · have h1 := (hasSubgridRightShiftAt_iff k i.1 j.1 χ₀).mp hright hri hcj r₀ s₁
    have h2 := (hasSubgridRightShiftAt_iff k i.1 j.1 χ₀).mp hright hri hcj r₀ s₂
    exact Finset.one_lt_card.mpr
      ⟨s₁ - r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm.trans hs₁⟩,
       s₂ - r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm.trans hs₂⟩,
       fun heq ↦ hs (sub_left_inj.mp heq)⟩

private lemma extendWithBottomStripes_mixed_absurd {k : ℕ}
    {χ₀ : GridColoring (k * k) (k * k) k} (hbal : HasBalancedSquareBothShift k χ₀)
    {a c : Fin (k * k + k)} {b d : Fin (k * k)} (ha : a.1 < k * k) (hc : k * k ≤ c.1)
    (hbd : b ≠ d)
    (h1 : extendWithBottomStripes χ₀ (a, b) = extendWithBottomStripes χ₀ (a, d))
    (h2 : extendWithBottomStripes χ₀ (a, b) = extendWithBottomStripes χ₀ (c, b))
    (h3 : extendWithBottomStripes χ₀ (a, b) = extendWithBottomStripes χ₀ (c, d)) :
    False := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left (Fin.pos b)
  have hcb_cd := h2.symm.trans h3
  rw [extendWithBottomStripes_ge _ _ _ hc, extendWithBottomStripes_ge _ _ _ hc] at hcb_cd
  have hdiv_eq : b.1 / k = d.1 / k := Fin.mk.inj (add_left_cancel hcb_cd)
  let i : Fin k := ⟨a.1 / k, Nat.div_lt_of_lt_mul ha⟩
  let r₀ : Fin k := ⟨a.1 % k, Nat.mod_lt _ hk⟩
  let j : Fin k := ⟨b.1 / k, Nat.div_lt_of_lt_mul b.isLt⟩
  let s₁ : Fin k := ⟨b.1 % k, Nat.mod_lt _ hk⟩
  let s₂ : Fin k := ⟨d.1 % k, Nat.mod_lt _ hk⟩
  have hs_ne : s₁ ≠ s₂ := fun heq ↦ hbd (Fin.ext (by
    rw [← Nat.div_add_mod b.1 k, ← Nat.div_add_mod d.1 k, hdiv_eq, Fin.mk.inj heq]))
  have ha_eq : (⟨a.1, ha⟩ : Fin (k * k)) =
      ⟨i.1 * k + r₀.1, by have := i.isLt; have := r₀.isLt; nlinarith⟩ := by
    ext; have := Nat.div_add_mod a.1 k; dsimp [i, r₀]; linarith
  have hb_eq : b = ⟨j.1 * k + s₁.1, by have := j.isLt; have := s₁.isLt; nlinarith⟩ := by
    ext; have := Nat.div_add_mod b.1 k; dsimp [j, s₁]; linarith
  have hd_eq : d = ⟨j.1 * k + s₂.1, by have := j.isLt; have := s₂.isLt; nlinarith⟩ := by
    ext; have hdm := Nat.div_add_mod d.1 k; dsimp [j, s₂]; rw [← hdiv_eq] at hdm; linarith
  let col₀ : Fin k := χ₀ (⟨a.1, ha⟩, b)
  have hχb : χ₀ (⟨i.1 * k + r₀.1, by have := i.isLt; have := r₀.isLt; nlinarith⟩,
      ⟨j.1 * k + s₁.1, by have := j.isLt; have := s₁.isLt; nlinarith⟩) = col₀ := by
    rw [← ha_eq, ← hb_eq]
  have hχd : χ₀ (⟨i.1 * k + r₀.1, by have := i.isLt; have := r₀.isLt; nlinarith⟩,
      ⟨j.1 * k + s₂.1, by have := j.isLt; have := s₂.isLt; nlinarith⟩) = col₀ := by
    have hcol_top : extendWithBottomStripes χ₀ (a, b) = col₀ :=
      extendWithBottomStripes_top χ₀ a b ha
    have hd_top : extendWithBottomStripes χ₀ (a, d) = χ₀ (⟨a.1, ha⟩, d) :=
      extendWithBottomStripes_top χ₀ a d ha
    rw [← ha_eq, ← hd_eq, ← hd_top, ← h1, hcol_top]
  rcases (hasBalancedSquareBothShift_iff k χ₀).mp hbal with ⟨_, hboth, hcount⟩
  have hsh := (hasGridBothShift_iff k χ₀).mp hboth i.1 j.1
  have hcnt := hcount col₀ i j
  rw [subgridColorCount_eq_mul_subgridFirstRowCount hsh] at hcnt
  have hfirst1 : subgridFirstRowCount (x := k) (y := k) (z := k) χ₀ col₀ i j = 1 :=
    Nat.eq_of_mul_eq_mul_left hk (by simpa using hcnt)
  have hge2 := subgridFirstRowCount_ge_two_of_same_row hsh hs_ne hχb hχd
  omega

/-- Unconditional extension theorem (`main.tex:4463-4469`): for any `k` and any balanced
both-shift square coloring `χ₀` of $G_{k^2, k^2}$, `extendWithBottomStripes χ₀` is a
rectangle-free $k$-coloring of $G_{k^2 + k, k^2}$. -/
theorem extendWithBottomStripes_isRectFree {k : ℕ} {χ₀ : GridColoring (k * k) (k * k) k}
    (hbal : HasBalancedSquareBothShift k χ₀) :
    IsRectFreeColoring (extendWithBottomStripes χ₀) := by
  rw [isRectFreeColoring_iff]
  intro a c b d hac hbd h1 h2 h3
  rcases lt_or_ge a.1 (k * k) with ha | ha <;> rcases lt_or_ge c.1 (k * k) with hc | hc
  · rw [extendWithBottomStripes_top _ _ _ ha, extendWithBottomStripes_top _ _ _ ha] at h1
    rw [extendWithBottomStripes_top _ _ _ ha, extendWithBottomStripes_top _ _ _ hc] at h2 h3
    exact (isRectFreeColoring_iff χ₀).mp ((hasBalancedSquareBothShift_iff k χ₀).mp hbal).1
      (fun heq ↦ hac (Fin.ext (Fin.mk.inj heq))) hbd h1 h2 h3
  · exact extendWithBottomStripes_mixed_absurd hbal ha hc hbd h1 h2 h3
  · exact extendWithBottomStripes_mixed_absurd hbal hc ha hbd
      (h2.symm.trans h3) h2.symm (h2.symm.trans h1)
  · rw [extendWithBottomStripes_ge _ _ _ ha, extendWithBottomStripes_ge _ _ _ hc] at h2
    exact hac (Fin.ext (by have := Fin.mk.inj (add_right_cancel h2); omega))

/-- Unconditional $G_{k^2 + k, k^2}$ extension theorem (`main.tex:4468`, generalized to
`HasBalancedSquareBothShift`): any balanced shifted $k$-coloring of $G_{k^2, k^2}$ extends to a
rectangle-free $k$-coloring of $G_{k^2 + k, k^2}$ whose upper $k^2 \times k^2$ subgrid equals
`χ₀` and whose bottom $k$ rows form monochromatic stripes. -/
theorem isGridColorable_sq_add_of_balanced {k : ℕ} {χ₀ : GridColoring (k * k) (k * k) k}
    (hbal : HasBalancedSquareBothShift k χ₀) :
    ∃ χ : GridColoring (k * k + k) (k * k) k,
      IsRectFreeColoring χ ∧ HasGridBothShift k (topSquarePart χ) ∧
        HasMonochromaticBottomStripes χ ∧ topSquarePart χ = χ₀ :=
  ⟨extendWithBottomStripes χ₀, extendWithBottomStripes_isRectFree hbal,
    by
      rw [topSquarePart_extendWithBottomStripes]
      exact ((hasBalancedSquareBothShift_iff k χ₀).mp hbal).2.1,
    hasMonochromaticBottomStripes_extendWithBottomStripes χ₀,
    topSquarePart_extendWithBottomStripes χ₀⟩

/-- Conditional implication of Conjecture 2 (`main.tex:4466-4469`): for every prime $k$,
$G_{k^2 + k, k^2}$ admits a rectangle-free $k$-coloring with left-shifted $k$-subgrids on its
upper $k^2 \times k^2$ part and monochromatic stripes on its bottom $k$ rows. -/
theorem isGridColorable_sq_add_of_primeGridConjecture
    (hconj : PrimeGridBalancedShiftConjecture) :
    ∀ k : ℕ, Nat.Prime k →
      ∃ χ : GridColoring (k * k + k) (k * k) k,
        IsRectFreeColoring χ ∧ HasGridLeftShift k (topSquarePart χ) ∧
          HasMonochromaticBottomStripes χ := by
  intro k hk
  obtain ⟨χ₀, hbal⟩ := (primeGridBalancedShiftConjecture_def ▸ hconj) k hk
  rcases isGridColorable_sq_add_of_balanced hbal.toBoth with ⟨χ, hrect, _, hstripes, htop⟩
  refine ⟨χ, hrect, ?_, hstripes⟩
  rw [htop]
  exact ((hasBalancedSquareShift_iff k χ₀).mp hbal).2.1

private lemma hasBalancedSquareShift_topSquarePart_of_leftShift {k : ℕ}
    {χ : GridColoring (k * k + k) (k * k) k}
    (hrect : IsRectFreeColoring χ) (hleft : HasGridLeftShift k (topSquarePart χ))
    (hfirst : ∀ c i j : Fin k,
      subgridFirstRowCount (x := k) (y := k) (z := k) (topSquarePart χ) c i j = 1) :
    HasBalancedSquareShift k (topSquarePart χ) := by
  rw [hasBalancedSquareShift_iff]
  refine ⟨?_, hleft, ?_⟩
  · rw [isRectFreeColoring_iff]
    intro a c b d hac hbd h1 h2 h3
    rw [topSquarePart_apply, topSquarePart_apply] at h1 h2 h3
    exact (isRectFreeColoring_iff χ).mp hrect
      (fun heq ↦ hac (Fin.ext (Fin.mk.inj heq))) hbd h1 h2 h3
  · intro c i j
    have hsh : HasSubgridLeftShiftAt k i.1 j.1 (topSquarePart χ) ∨
        HasSubgridRightShiftAt k i.1 j.1 (topSquarePart χ) :=
      Or.inl ((hasGridLeftShift_iff k (topSquarePart χ)).mp hleft i.1 j.1)
    rw [subgridColorCount_eq_mul_subgridFirstRowCount hsh, hfirst c i j, mul_one]

/-- Unconditional verification of Conjecture 2 for $k = 2$ via `grid6x4` (`main.tex:4463`). -/
theorem primeGridBalancedShift_2 :
    HasBalancedSquareShift 2 (topSquarePart (k := 2) grid6x4) :=
  hasBalancedSquareShift_topSquarePart_of_leftShift isRectFreeColoring_grid6x4
    hasGridLeftShift_topSquarePart_grid6x4 subgridFirstRowCount_topSquarePart_grid6x4

/-- Unconditional verification of Conjecture 2 for $k = 3$ via `grid12x9` (`main.tex:4463`). -/
theorem primeGridBalancedShift_3 :
    HasBalancedSquareShift 3 (topSquarePart (k := 3) grid12x9) :=
  hasBalancedSquareShift_topSquarePart_of_leftShift isRectFreeColoring_grid12x9
    hasGridLeftShift_topSquarePart_grid12x9 subgridFirstRowCount_topSquarePart_grid12x9

/-- Unconditional verification of Conjecture 2 for $k = 5$ via `grid30x25` (`main.tex:4463`). -/
theorem primeGridBalancedShift_5 :
    HasBalancedSquareShift 5 (topSquarePart (k := 5) grid30x25) :=
  hasBalancedSquareShift_topSquarePart_of_leftShift isRectFreeColoring_grid30x25
    hasGridLeftShift_topSquarePart_grid30x25 subgridFirstRowCount_topSquarePart_grid30x25

/-! ### 5. Unconditional proof of Conjecture 2 for all primes `k` -/

/-- Explicit balanced $k$-coloring of $G_{k^2, k^2}$ (`main.tex:4466-4469`): cell $((i, r), (j, s))$
in $\mathrm{Fin}\,k^2 \times \mathrm{Fin}\,k^2$ receives color $s + r + i \cdot j \pmod{k}$. -/
def primeBalancedGrid (k : ℕ) : GridColoring (k * k) (k * k) k :=
  fun p ↦ p.2.modNat + p.1.modNat + p.1.divNat * p.2.divNat

/-- Definitional unfolding of `primeBalancedGrid`. -/
theorem primeBalancedGrid_def (k : ℕ) :
    primeBalancedGrid k = fun p ↦ p.2.modNat + p.1.modNat + p.1.divNat * p.2.divNat := by
  rfl

/-- Evaluation of `primeBalancedGrid`. -/
@[simp]
theorem primeBalancedGrid_apply (k : ℕ) (p : Fin (k * k) × Fin (k * k)) :
    primeBalancedGrid k p = p.2.modNat + p.1.modNat + p.1.divNat * p.2.divNat := by
  rfl

private lemma fin_divNat_mul_add {k : ℕ} (i r : Fin k) (h : i.1 * k + r.1 < k * k) :
    (⟨i.1 * k + r.1, h⟩ : Fin (k * k)).divNat = i := by
  have hprod : (⟨i.1 * k + r.1, h⟩ : Fin (k * k)) = finProdFinEquiv (i, r) := by
    ext; simp; ring
  rw [hprod]
  exact congrArg Prod.fst ((finProdFinEquiv (m := k) (n := k)).left_inv (i, r))

private lemma fin_modNat_mul_add {k : ℕ} (i r : Fin k) (h : i.1 * k + r.1 < k * k) :
    (⟨i.1 * k + r.1, h⟩ : Fin (k * k)).modNat = r := by
  have hprod : (⟨i.1 * k + r.1, h⟩ : Fin (k * k)) = finProdFinEquiv (i, r) := by
    ext; simp; ring
  rw [hprod]
  exact congrArg Prod.snd ((finProdFinEquiv (m := k) (n := k)).left_inv (i, r))

private lemma fin_eq_of_divNat_modNat {k : ℕ} {x y : Fin (k * k)}
    (hdiv : x.divNat = y.divNat) (hmod : x.modNat = y.modNat) : x = y := by
  have hx : finProdFinEquiv (x.divNat, x.modNat) = x :=
    (finProdFinEquiv (m := k) (n := k)).right_inv x
  have hy : finProdFinEquiv (y.divNat, y.modNat) = y :=
    (finProdFinEquiv (m := k) (n := k)).right_inv y
  rw [← hx, ← hy, hdiv, hmod]

/-- Evaluation of `primeBalancedGrid` on block coordinates `(i, r)` and `(j, s)`. -/
theorem primeBalancedGrid_block {k : ℕ} (i r j s : Fin k) :
    primeBalancedGrid k
      (⟨i.1 * k + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
       ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) =
      s + r + i * j := by
  rw [primeBalancedGrid_apply, fin_modNat_mul_add j s _, fin_modNat_mul_add i r _,
    fin_divNat_mul_add i r _, fin_divNat_mul_add j s _]

private lemma hasGridLeftShift_primeBalancedGrid (k : ℕ) :
    HasGridLeftShift k (primeBalancedGrid k) := by
  rw [hasGridLeftShift_iff]
  intro br bc
  rw [hasSubgridLeftShiftAt_iff]
  intro hr hc r c
  have hk : 0 < k := Fin.pos r
  have : NeZero k := ⟨hk.ne'⟩
  have hbr : br < k := by nlinarith
  have hbc : bc < k := by nlinarith
  let i : Fin k := ⟨br, hbr⟩
  let j : Fin k := ⟨bc, hbc⟩
  have h1 : (⟨br * k + r.1, by have := r.isLt; omega⟩ : Fin (k * k)) =
      ⟨i.1 * k + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩ := rfl
  have h2 : (⟨bc * k + c.1, by have := c.isLt; omega⟩ : Fin (k * k)) =
      ⟨j.1 * k + c.1, by have := j.isLt; have := c.isLt; nlinarith⟩ := rfl
  have h3 : (⟨br * k, by omega⟩ : Fin (k * k)) =
      ⟨i.1 * k + (0 : Fin k).1, by have := i.isLt; have := (0 : Fin k).isLt; nlinarith⟩ := by
    ext; simp [i]
  have h4 : (⟨bc * k + (c + r).1, by have := (c + r).isLt; omega⟩ : Fin (k * k)) =
      ⟨j.1 * k + (c + r).1, by have := j.isLt; have := (c + r).isLt; nlinarith⟩ := rfl
  rw [h1, h2, h3, h4, primeBalancedGrid_block, primeBalancedGrid_block, add_zero]

private lemma subgridFirstRowCount_primeBalancedGrid {k : ℕ} (c i j : Fin k) :
    subgridFirstRowCount (x := k) (y := k) (z := k) (primeBalancedGrid k) c i j = 1 := by
  have hk : 0 < k := Fin.pos c
  have : NeZero k := ⟨hk.ne'⟩
  rw [subgridFirstRowCount_eq]
  have hfilter : (Finset.univ.filter fun s : Fin k ↦
      primeBalancedGrid k
        (⟨i.1 * k, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
         ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c) =
      {c - i * j} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have h0 : (⟨i.1 * k, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩ : Fin (k * k)) =
        ⟨i.1 * k + (0 : Fin k).1, by have := i.isLt; have := (0 : Fin k).isLt; nlinarith⟩ := by
      ext; simp
    rw [h0, primeBalancedGrid_block, add_zero]
    exact eq_sub_iff_add_eq.symm
  rw [hfilter, Finset.card_singleton]

private lemma subgridColorCount_primeBalancedGrid {k : ℕ} (c i j : Fin k) :
    subgridColorCount (x := k) (y := k) (z := k) (primeBalancedGrid k) c i j = k := by
  have hsh : HasSubgridLeftShiftAt k i.1 j.1 (primeBalancedGrid k) ∨
      HasSubgridRightShiftAt k i.1 j.1 (primeBalancedGrid k) :=
    Or.inl ((hasGridLeftShift_iff k (primeBalancedGrid k)).mp
      (hasGridLeftShift_primeBalancedGrid k) i.1 j.1)
  rw [subgridColorCount_eq_mul_subgridFirstRowCount hsh,
    subgridFirstRowCount_primeBalancedGrid c i j, mul_one]

private lemma isRectFreeColoring_primeBalancedGrid {k : ℕ} (hk : Nat.Prime k) :
    IsRectFreeColoring (primeBalancedGrid k) := by
  have : Fact k.Prime := ⟨hk⟩
  have : NeZero k := ⟨hk.ne_zero⟩
  rw [isRectFreeColoring_iff]
  intro a c b d hac hbd h1 h2 h3
  let φ : Fin k ≃+* ZMod k := ZMod.finEquiv k
  let I₁ : ZMod k := φ a.divNat
  let R₁ : ZMod k := φ a.modNat
  let I₂ : ZMod k := φ c.divNat
  let R₂ : ZMod k := φ c.modNat
  let J₁ : ZMod k := φ b.divNat
  let S₁ : ZMod k := φ b.modNat
  let J₂ : ZMod k := φ d.divNat
  let S₂ : ZMod k := φ d.modNat
  have h1' : S₁ + R₁ + I₁ * J₁ = S₂ + R₁ + I₁ * J₂ := by
    simpa only [primeBalancedGrid_apply, map_add, map_mul] using congrArg φ h1
  have h2' : S₁ + R₁ + I₁ * J₁ = S₁ + R₂ + I₂ * J₁ := by
    simpa only [primeBalancedGrid_apply, map_add, map_mul] using congrArg φ h2
  have h3' : S₁ + R₁ + I₁ * J₁ = S₂ + R₂ + I₂ * J₂ := by
    simpa only [primeBalancedGrid_apply, map_add, map_mul] using congrArg φ h3
  have h4' : S₁ + R₂ + I₂ * J₁ = S₂ + R₂ + I₂ * J₂ := h2'.symm.trans h3'
  have hmul : (I₁ - I₂) * (J₂ - J₁) = 0 := by
    calc
      (I₁ - I₂) * (J₂ - J₁)
        = ((S₂ + R₁ + I₁ * J₂) - (S₁ + R₁ + I₁ * J₁)) -
            ((S₂ + R₂ + I₂ * J₂) - (S₁ + R₂ + I₂ * J₁)) := by ring
      _ = 0 := by rw [← h1', ← h4', sub_self, sub_self, sub_zero]
  rcases mul_eq_zero.mp hmul with hI | hJ
  · have hIeq : I₁ = I₂ := sub_eq_zero.mp hI
    have hR : R₁ = R₂ := by
      rw [hIeq] at h2'
      calc
        R₁ = (S₁ + R₁ + I₂ * J₁) - (S₁ + I₂ * J₁) := by ring
        _ = (S₁ + R₂ + I₂ * J₁) - (S₁ + I₂ * J₁) := by rw [h2']
        _ = R₂ := by ring
    exact hac (fin_eq_of_divNat_modNat (φ.injective hIeq) (φ.injective hR))
  · have hJeq : J₂ = J₁ := sub_eq_zero.mp hJ
    have hS : S₁ = S₂ := by
      rw [hJeq] at h1'
      calc
        S₁ = (S₁ + R₁ + I₁ * J₁) - (R₁ + I₁ * J₁) := by ring
        _ = (S₂ + R₁ + I₁ * J₁) - (R₁ + I₁ * J₁) := by rw [h1']
        _ = S₂ := by ring
    exact hbd (fin_eq_of_divNat_modNat (φ.injective hJeq).symm (φ.injective hS))

/-- For every prime $k$, `primeBalancedGrid k` is a balanced square shift $k$-coloring of
$G_{k^2, k^2}$ (`main.tex:4466-4469`). -/
theorem primeGridBalancedShift_of_prime {k : ℕ} (hk : Nat.Prime k) :
    HasBalancedSquareShift k (primeBalancedGrid k) :=
  (hasBalancedSquareShift_iff k (primeBalancedGrid k)).mpr
    ⟨isRectFreeColoring_primeBalancedGrid hk, hasGridLeftShift_primeBalancedGrid k,
      fun c i j ↦ subgridColorCount_primeBalancedGrid c i j⟩

/-- Unconditional proof of Conjecture 2 (`main.tex:4466-4469`): for every prime $k$, there exists a
rectangle-free $k$-coloring of $G_{k^2, k^2}$ with single-direction shifted $k$-subgrids and each
color occurring $k$ times per subgrid. -/
theorem primeGridBalancedShiftConjecture_holds : PrimeGridBalancedShiftConjecture :=
  fun k hk ↦ ⟨primeBalancedGrid k, primeGridBalancedShift_of_prime hk⟩

/-- Unconditional $G_{k^2 + k, k^2}$ coloring theorem for primes (`main.tex:4466-4469`): for every
prime $k$, $G_{k^2 + k, k^2}$ admits a rectangle-free $k$-coloring with left-shifted $k$-subgrids on
its upper $k^2 \times k^2$ part and monochromatic stripes on its bottom $k$ rows. -/
theorem isGridColorable_sq_add_of_prime {k : ℕ} (hk : Nat.Prime k) :
    ∃ χ : GridColoring (k * k + k) (k * k) k,
      IsRectFreeColoring χ ∧ HasGridLeftShift k (topSquarePart χ) ∧
        HasMonochromaticBottomStripes χ :=
  isGridColorable_sq_add_of_primeGridConjecture primeGridBalancedShiftConjecture_holds k hk

end

end Papers.arxiv_2012_12582
