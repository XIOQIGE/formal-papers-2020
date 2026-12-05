module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.Inequality
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sharpness over the Phase Hyperfield and Krasner Hyperfield

This module formalizes Sections 2.3 and 2.4 of Ziqi Liu's preprint *Examples on the sharpness of
an inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`) under standard Lean
axioms:

1. **Phase homomorphism and cubic sharpness (`ℂ → ℙ`)**: `complexPhaseHom` (Example 2.3.2), cubic
   sharpness at multiplicities `0, 1, 3`
   (`HyperPoly.exists_corresponding_eq_mult_phase_deg_three`, Proposition 2.3.3), and strict
   non-sharpness at multiplicity `2` (`HyperPoly.example_2_3_4`,
   `HyperPoly.not_sin_ratio_le_four_thirds_cos_pi_div_24`, Example 2.3.4 & Remark 2.3.5).
2. **Canonical homomorphisms to the Krasner hyperfield (`𝕃 → 𝕂`)**: existence, uniqueness, and
   non-initiality of `krasnerTwoHom F : F → KrasnerTwo` (Proposition 2.4.1 & Remark 2.4.2),
   `p.deg = mult 0 p + mult 1 p` (`HyperPoly.deg_eq_mult_zero_add_mult_one_krasnerTwo`,
   Proposition 2.4.3), and sharpness over arbitrary and algebraically closed fields (Corollary
   2.4.4).

## Main declarations

- `Papers.arxiv_2010_09492.complexPhaseHom`, `Papers.arxiv_2010_09492.expPhase`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_phase_deg_three`
- `Papers.arxiv_2010_09492.HyperPoly.example_2_3_4`,
  `Papers.arxiv_2010_09492.HyperPoly.not_sin_ratio_le_four_thirds_cos_pi_div_24`
- `Papers.arxiv_2010_09492.krasnerTwoHom`, `Papers.arxiv_2010_09492.krasnerTwoHom_unique`,
  `Papers.arxiv_2010_09492.existsUnique_hyperfieldHom_krasnerTwo`,
  `Papers.arxiv_2010_09492.isEmpty_hyperfieldHom_krasnerTwo_sign`
- `Papers.arxiv_2010_09492.HyperPoly.deg_eq_mult_zero_add_mult_one_krasnerTwo`,
  `Papers.arxiv_2010_09492.HyperPoly.sum_rootMultiplicity_eq_mult_krasnerTwo_of_splits`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_poly_eq_mult_krasnerTwo`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_krasnerTwo_of_isAlgClosed`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_krasnerTwo_complex`

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 2.3: `PhaseHyperfield.hadd_self` (Proposition 2.3.1, in `Defs.lean`),
    `complexPhaseHom` (Example 2.3.2), `HyperPoly.exists_corresponding_eq_mult_phase_deg_three`
    (Proposition 2.3.3), `HyperPoly.example_2_3_4` and
    `HyperPoly.not_sin_ratio_le_four_thirds_cos_pi_div_24` (Example 2.3.4 & Remark 2.3.5).
  - Section 2.4: `krasnerTwoHom` (Proposition 2.4.1), `krasnerTwoHom_unique`,
    `existsUnique_hyperfieldHom_krasnerTwo`, and `isEmpty_hyperfieldHom_krasnerTwo_sign`
    (Remark 2.4.2), `HyperPoly.deg_eq_mult_zero_add_mult_one_krasnerTwo` (Proposition 2.4.3),
    `HyperPoly.sum_rootMultiplicity_eq_mult_krasnerTwo_of_splits`,
    `HyperPoly.exists_poly_eq_mult_krasnerTwo`,
    `HyperPoly.exists_corresponding_eq_mult_krasnerTwo_of_isAlgClosed`, and
    `HyperPoly.exists_corresponding_eq_mult_krasnerTwo_complex` (Corollary 2.4.4).

## Formalization notes

- Remark 2.4.2 (`main.tex`, lines 612–614) calls
  `𝕂` an "initial object" in categories of hyperfields, whereas a unique canonical morphism
  `F → 𝕂` out of every hyperfield `F` makes `𝕂` a **terminal** object (`krasnerTwoHom_unique`,
  `existsUnique_hyperfieldHom_krasnerTwo`), and no homomorphism `𝕂 → 𝕊` exists
  (`isEmpty_hyperfieldHom_krasnerTwo_sign`).
- Example 2.3.4 (`main.tex`, lines 579, 583, and 595) has minor
  intermediate display typos: `e^{iπ/24} ∈ e^{iπ/2} ⊞ e^{iπ/16}` at line 579 for
  `e^{iπ/24} ∈ 1 ⊞ e^{iπ/16}`, `ze^{iπ/24}` at line 583 for `ze^{i23π/24}` (corrected at line
  585), and `sin(i·22π/24)` at line 595 for `sin(22π/24)` (corrected on the same line); the
  claimed multiplicity `2` and strict inequality `< 2` hold as stated.
-/

public section

namespace Papers.arxiv_2010_09492

/-! ### 1. Natural Phase Homomorphism `ℂ → ℙ` and Phase Exponential Helpers (Example 2.3.2) -/

/-- The natural radial phase homomorphism `ℂ → ℙ` sending `0 ↦ 0` and `z ≠ 0 ↦ z / ‖z‖`. -/
noncomputable def complexPhaseHom : HyperfieldHom (DiscreteHyper ℂ) PhaseHyperfield where
  toFun z := PhaseHyperfield.ofComplex z.val
  map_zero' := PhaseHyperfield.ofComplex_zero
  map_one' := PhaseHyperfield.ofComplex_one
  map_mul' z w := PhaseHyperfield.ofComplex_mul z.val w.val
  image_hadd_subset' z w := by
    rintro _ ⟨u, hu, rfl⟩
    rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hu; subst hu
    change PhaseHyperfield.ofComplex (z.val + w.val) ∈
      HyperAdd.hadd (PhaseHyperfield.ofComplex z.val) (PhaseHyperfield.ofComplex w.val)
    by_cases hz : z.val = 0
    · rw [hz, zero_add, PhaseHyperfield.ofComplex_zero, Polygroup.zero_hadd]
      exact Set.mem_singleton _
    by_cases hw : w.val = 0
    · rw [hw, add_zero, PhaseHyperfield.ofComplex_zero, Polygroup.hadd_zero]
      exact Set.mem_singleton _
    refine PhaseHyperfield.mem_hadd_iff.mpr
      ⟨‖z.val‖, ‖w.val‖, norm_pos_iff.mpr hz, norm_pos_iff.mpr hw, ?_⟩
    rw [← PhaseHyperfield.eq_norm_mul_toComplex_ofComplex z.val,
      ← PhaseHyperfield.eq_norm_mul_toComplex_ofComplex w.val]

/-- Evaluation of `complexPhaseHom` via `PhaseHyperfield.ofComplex`. -/
@[simp, grind =] theorem complexPhaseHom_apply (z : DiscreteHyper ℂ) :
    complexPhaseHom z = PhaseHyperfield.ofComplex z.val := by rfl

/-- Unit-circle phase element `e^{iθ} ∈ ℙ` associated with an angle `θ : ℝ`. -/
noncomputable def expPhase (θ : ℝ) : PhaseHyperfield := PhaseHyperfield.ofCircle (Circle.exp θ)

/-- Phase at angle `0` equals `1`. -/
@[simp] theorem expPhase_zero : expPhase 0 = 1 := by simp [expPhase]

/-- Every unit-circle phase `expPhase θ` is nonzero. -/
@[simp] theorem expPhase_ne_zero (θ : ℝ) : expPhase θ ≠ 0 :=
  PhaseHyperfield.ofCircle_ne_zero (Circle.exp θ)

/-- Embedding `expPhase θ` into `ℂ` gives `Complex.exp (θ * I)`. -/
@[simp] theorem toComplex_expPhase (θ : ℝ) :
    PhaseHyperfield.toComplex (expPhase θ) = Complex.exp (θ * Complex.I) := by simp [expPhase]

/-- Radial phase projection of `Complex.exp (θ * I)` equals `expPhase θ`. -/
@[simp] theorem ofComplex_exp_mul_I (θ : ℝ) :
    PhaseHyperfield.ofComplex (Complex.exp (θ * Complex.I)) = expPhase θ := by
  rw [← toComplex_expPhase, PhaseHyperfield.ofComplex_toComplex]

namespace HyperPoly

/-! ### 2. Cubic Sharpness over `ℙ` at Multiplicities `0`, `1`, and `3` (Proposition 2.3.3) -/

private noncomputable def cubicPoly (z2 z1 z0 : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ 3 + Polynomial.C z2 * Polynomial.X ^ 2 +
    Polynomial.C z1 * Polynomial.X + Polynomial.C z0

private lemma coeff_cubicPoly_zero (z2 z1 z0 : ℂ) : (cubicPoly z2 z1 z0).coeff 0 = z0 := by
  simp [cubicPoly]
private lemma coeff_cubicPoly_one (z2 z1 z0 : ℂ) : (cubicPoly z2 z1 z0).coeff 1 = z1 := by
  simp [cubicPoly]
private lemma coeff_cubicPoly_two (z2 z1 z0 : ℂ) : (cubicPoly z2 z1 z0).coeff 2 = z2 := by
  simp [cubicPoly]
private lemma coeff_cubicPoly_three (z2 z1 z0 : ℂ) : (cubicPoly z2 z1 z0).coeff 3 = 1 := by
  simp [cubicPoly]

private lemma coeff_cubicPoly_of_gt (z2 z1 z0 : ℂ) {i : ℕ} (hi : 3 < i) :
    (cubicPoly z2 z1 z0).coeff i = 0 := by
  rcases i with _ | _ | _ | _ | i <;> simp [cubicPoly] at hi ⊢

private lemma cubicPoly_ne_zero (z2 z1 z0 : ℂ) : cubicPoly z2 z1 z0 ≠ 0 := fun h ↦
  (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa [coeff_cubicPoly_three] using congrArg (fun P : Polynomial ℂ ↦ P.coeff 3) h)

private lemma natDegree_cubicPoly (z2 z1 z0 : ℂ) : (cubicPoly z2 z1 z0).natDegree = 3 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
    coeff_cubicPoly_of_gt z2 z1 z0 hi) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_cubicPoly_three]; exact one_ne_zero

private lemma isCorrespondingPoly_of_eq_cubicPoly {p_bar : HyperPoly PhaseHyperfield}
    (hdeg : p_bar.deg = 3) (hmonic : p_bar.coeff 3 = 1) {P : Polynomial ℂ} {hP : P ≠ 0}
    {z2 z1 z0 : ℂ} (hP_eq : P = cubicPoly z2 z1 z0)
    (hz2 : PhaseHyperfield.ofComplex z2 = p_bar.coeff 2)
    (hz1 : PhaseHyperfield.ofComplex z1 = p_bar.coeff 1)
    (hz0 : PhaseHyperfield.ofComplex z0 = p_bar.coeff 0) :
    IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P hP) := by
  rw [isCorrespondingPoly_iff]; ext i
  · rw [deg_mapPoly, deg_ofPoly, hP_eq, natDegree_cubicPoly, hdeg]
  · rw [coeff_mapPoly, coeff_ofPoly, complexPhaseHom_apply, hP_eq]
    rcases i with _ | _ | _ | _ | j
    · rw [coeff_cubicPoly_zero, hz0]
    · rw [coeff_cubicPoly_one, hz1]
    · rw [coeff_cubicPoly_two, hz2]
    · rw [coeff_cubicPoly_three, PhaseHyperfield.ofComplex_one, hmonic]
    · rw [coeff_cubicPoly_of_gt z2 z1 z0 (by omega), PhaseHyperfield.ofComplex_zero,
        p_bar.coeff_eq_zero_of_gt (by omega)]

private lemma ofComplex_pos_comb3_mem_eval_deg_two {q : HyperPoly PhaseHyperfield}
    (hqdeg : q.deg = 2) (a : PhaseHyperfield) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    PhaseHyperfield.ofComplex
      ((A : ℂ) * PhaseHyperfield.toComplex (q.coeff 2 * a ^ 2) +
        (B : ℂ) * PhaseHyperfield.toComplex (q.coeff 1 * a) +
        (C : ℂ) * PhaseHyperfield.toComplex (q.coeff 0)) ∈ q.eval a := by
  rw [eval_def, hqdeg, show (List.range 3).reverse = [2, 1, 0] from rfl]
  simp only [List.map_cons, List.map_nil, pow_one, pow_zero, mul_one,
    haddList_cons_cons, haddList_singleton, haddLeft_singleton, mem_haddLeft_iff]
  set v : ℂ := (B : ℂ) * PhaseHyperfield.toComplex (q.coeff 1 * a) +
    (C : ℂ) * PhaseHyperfield.toComplex (q.coeff 0)
  have hv_mem : PhaseHyperfield.ofComplex v ∈ HyperAdd.hadd (q.coeff 1 * a) (q.coeff 0) :=
    PhaseHyperfield.mem_hadd_iff.mpr ⟨B, C, hB, hC, rfl⟩
  by_cases hv : v = 0
  · refine ⟨PhaseHyperfield.ofComplex v, hv_mem,
      PhaseHyperfield.mem_hadd_iff.mpr ⟨A, 1, hA, zero_lt_one, ?_⟩⟩
    congr 1; rw [hv, PhaseHyperfield.ofComplex_zero, PhaseHyperfield.toComplex_zero,
      MulZeroClass.mul_zero, add_zero]; dsimp [v] at hv; linear_combination hv
  · refine ⟨PhaseHyperfield.ofComplex v, hv_mem,
      PhaseHyperfield.mem_hadd_iff.mpr ⟨A, ‖v‖, hA, norm_pos_iff.mpr hv, ?_⟩⟩
    rw [← PhaseHyperfield.eq_norm_mul_toComplex_ofComplex v, ← add_assoc]

private lemma exists_corresponding_eq_mult_one_phase_deg_three {p_bar : HyperPoly PhaseHyperfield}
    (hdeg : p_bar.deg = 3) (hmonic : p_bar.coeff 3 = 1) {a : PhaseHyperfield} (ha0 : a ≠ 0)
    (hm1 : mult a p_bar = 1) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = a}, P.rootMultiplicity b) = 1 := by
  set α : ℂ := PhaseHyperfield.toComplex a
  have hα_phase : PhaseHyperfield.ofComplex α = a := PhaseHyperfield.ofComplex_toComplex a
  obtain ⟨q_bar, hq, hmq⟩ := exists_hmul_mult_eq ((one_le_mult_iff a p_bar).mp (by omega))
  have hq_not_root : (0 : PhaseHyperfield) ∉ q_bar.eval a := fun h ↦ by
    have := (one_le_mult_iff a q_bar).mpr h; omega
  rcases (mem_hmul_X_sub_C_iff a p_bar q_bar).mp hq with ⟨hpdeg, hc0_eq, hmid, htop⟩
  have hqdeg : q_bar.deg = 2 := by omega
  have hq2 : q_bar.coeff 2 = 1 := (hqdeg ▸ htop).symm.trans hmonic
  rcases PhaseHyperfield.mem_hadd_iff.mp (hmid 1 le_rfl (by omega)) with ⟨x, y, hx, hy, hc1⟩
  have hc2_mem : p_bar.coeff 2 ∈ HyperAdd.hadd (-a) (q_bar.coeff 1) := by
    simpa [hq2] using hmid 2 (by omega) (by omega)
  rcases PhaseHyperfield.mem_hadd_iff.mp hc2_mem with ⟨z, w, hz, hw, hc2⟩
  set δ1 : ℂ := PhaseHyperfield.toComplex (q_bar.coeff 1)
  set δ0 : ℂ := PhaseHyperfield.toComplex (q_bar.coeff 0)
  let Q : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C ((w : ℂ) * δ1) * Polynomial.X +
    Polynomial.C (((w * y * z / x : ℝ) : ℂ) * δ0)
  let b0 : ℂ := (z : ℂ) * α
  let P : Polynomial ℂ := (Polynomial.X - Polynomial.C b0) * Q
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hP_cubic : P = cubicPoly (-(z : ℂ) * α + (w : ℂ) * δ1)
      (((w * z / x : ℝ) : ℂ) * ((x : ℂ) * (-α * δ1) + (y : ℂ) * δ0))
      (((w * y * z ^ 2 / x : ℝ) : ℂ) * (-α * δ0)) := by
    dsimp [P, Q, cubicPoly, b0]
    have hcoef1 : ((w * y * z / x : ℝ) : ℂ) * δ0 - (z : ℂ) * α * ((w : ℂ) * δ1) =
        ((w * z / x : ℝ) : ℂ) * ((x : ℂ) * (-α * δ1) + (y : ℂ) * δ0) := by
      push_cast; field_simp [hxc]; ring
    have hcoef0 : -((z : ℂ) * α * (((w * y * z / x : ℝ) : ℂ) * δ0)) =
        ((w * y * z ^ 2 / x : ℝ) : ℂ) * (-α * δ0) := by push_cast; field_simp [hxc]
    rw [← hcoef1, ← hcoef0]; simp only [map_add, map_sub, map_mul, map_neg]; ring
  have hP : P ≠ 0 := hP_cubic ▸ cubicPoly_ne_zero _ _ _
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  have hz2 : PhaseHyperfield.ofComplex (-(z : ℂ) * α + (w : ℂ) * δ1) = p_bar.coeff 2 := by
    rw [hc2, PhaseHyperfield.toComplex_neg]; congr 1; ring
  have hz1 : PhaseHyperfield.ofComplex
      (((w * z / x : ℝ) : ℂ) * ((x : ℂ) * (-α * δ1) + (y : ℂ) * δ0)) = p_bar.coeff 1 := by
    rw [PhaseHyperfield.ofComplex_real_mul (div_pos (mul_pos hw hz) hx), hc1,
      PhaseHyperfield.toComplex_mul, PhaseHyperfield.toComplex_neg]
  have hz0 : PhaseHyperfield.ofComplex
      (((w * y * z ^ 2 / x : ℝ) : ℂ) * (-α * δ0)) = p_bar.coeff 0 := by
    rw [PhaseHyperfield.ofComplex_real_mul
      (div_pos (mul_pos (mul_pos hw hy) (sq_pos_of_pos hz)) hx), hc0_eq,
      ← PhaseHyperfield.ofComplex_toComplex (-a * q_bar.coeff 0),
      PhaseHyperfield.toComplex_mul, PhaseHyperfield.toComplex_neg]
  have hcorr := isCorrespondingPoly_of_eq_cubicPoly hdeg hmonic hP_cubic hz2 hz1 hz0 (hP := hP)
  refine ⟨P, hP, hcorr, ?_⟩
  classical
  rw [finsum_rootMultiplicity_preimage_eq_card_filter]
  have hb0_phase : complexPhaseHom ⟨b0⟩ = a := by
    rw [complexPhaseHom_apply]; dsimp [b0]; rw [PhaseHyperfield.ofComplex_real_mul hz, hα_phase]
  have hQ_no_root : Q.roots.filter (fun b ↦ complexPhaseHom ⟨b⟩ = a) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro b hb_mem
    rcases Multiset.mem_filter.mp hb_mem with ⟨hb_root, hb_phase⟩
    have hb_eval : Q.eval b = 0 := (Polynomial.mem_roots hQ).mp hb_root
    rw [complexPhaseHom_apply] at hb_phase
    have hb_ne : b ≠ 0 := fun hb0' ↦ ha0
      (by rw [← hb_phase, hb0', PhaseHyperfield.ofComplex_zero])
    set r : ℝ := ‖b‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hb_ne
    have hb_eq : b = (r : ℂ) * α := by
      simpa [hb_phase] using PhaseHyperfield.eq_norm_mul_toComplex_ofComplex b
    have hcomb_zero :
        ((r ^ 2 : ℝ) : ℂ) * PhaseHyperfield.toComplex (q_bar.coeff 2 * a ^ 2) +
          ((w * r : ℝ) : ℂ) * PhaseHyperfield.toComplex (q_bar.coeff 1 * a) +
          ((w * y * z / x : ℝ) : ℂ) * PhaseHyperfield.toComplex (q_bar.coeff 0) = 0 := by
      have hev : b ^ 2 + (w : ℂ) * δ1 * b + ((w * y * z / x : ℝ) : ℂ) * δ0 = 0 := by
        simpa [Q] using hb_eval
      rw [hb_eq] at hev
      rw [hq2, one_mul, pow_two a, PhaseHyperfield.toComplex_mul, PhaseHyperfield.toComplex_mul]
      dsimp [α, δ1, δ0] at hev ⊢; push_cast at hev ⊢; linear_combination hev
    have hmem_eval := ofComplex_pos_comb3_mem_eval_deg_two hqdeg a (sq_pos_of_pos hr_pos)
      (mul_pos hw hr_pos) (div_pos (mul_pos (mul_pos hw hy) hz) hx)
    rw [hcomb_zero, PhaseHyperfield.ofComplex_zero] at hmem_eval; exact hq_not_root hmem_eval
  rw [Polynomial.roots_mul hP, Polynomial.roots_X_sub_C, Multiset.filter_add, hQ_no_root,
    add_zero, Multiset.filter_singleton, ite_eq_left_iff.mpr (fun hn ↦ absurd hb0_phase hn),
    Multiset.card_singleton]

/-- For every monic cubic polynomial `p_bar(T) = T^3 + c_2 T^2 + c_1 T + c_0` over the phase
hyperfield `ℙ` and any `a : PhaseHyperfield` with `mult a p_bar ∈ {0, 1, 3}`, there exists a
nonzero corresponding complex polynomial `P : Polynomial ℂ` achieving equality
`(∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar`. -/
theorem exists_corresponding_eq_mult_phase_deg_three (p_bar : HyperPoly PhaseHyperfield)
    (hdeg : p_bar.deg = 3) (hmonic : p_bar.coeff 3 = 1) (a : PhaseHyperfield)
    (hmult : mult a p_bar = 0 ∨ mult a p_bar = 1 ∨ mult a p_bar = 3) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar := by
  let P0 := cubicPoly (PhaseHyperfield.toComplex (p_bar.coeff 2))
    (PhaseHyperfield.toComplex (p_bar.coeff 1)) (PhaseHyperfield.toComplex (p_bar.coeff 0))
  have hP0 : P0 ≠ 0 := cubicPoly_ne_zero _ _ _
  have hcorr0 : IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P0 hP0) :=
    isCorrespondingPoly_of_eq_cubicPoly hdeg hmonic rfl (PhaseHyperfield.ofComplex_toComplex _)
      (PhaseHyperfield.ofComplex_toComplex _) (PhaseHyperfield.ofComplex_toComplex _)
  by_cases ha0 : a = 0
  · subst ha0; refine ⟨P0, hP0, hcorr0, ?_⟩
    have hset : {b : ℂ | complexPhaseHom ⟨b⟩ = 0} = {0} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, HyperfieldHom.map_eq_zero_iff]
      exact ⟨congrArg DiscreteHyper.val, DiscreteHyper.ext⟩
    rw [hset, finsum_mem_singleton, ← mult_ofPoly_eq_rootMultiplicity P0 hP0 0]
    have h0eq : (⟨(0 : ℂ)⟩ : DiscreteHyper ℂ) = 0 := rfl
    rw [h0eq, ← mult_zero_mapPoly complexPhaseHom (ofPoly P0 hP0),
      (isCorrespondingPoly_iff _ _ _).mp hcorr0]
  · rcases hmult with hm0 | hm1 | hm3
    · refine ⟨P0, hP0, hcorr0, ?_⟩
      have hle := sum_rootMultiplicity_le_mult_mapPoly complexPhaseHom hP0 hcorr0 a; omega
    · rw [hm1]; exact exists_corresponding_eq_mult_one_phase_deg_three hdeg hmonic ha0 hm1
    · set α : ℂ := PhaseHyperfield.toComplex a
      have hα_phase : PhaseHyperfield.ofComplex α = a := PhaseHyperfield.ofComplex_toComplex a
      have hcoeff_all := (eq_of_mult_eq_deg_of_hadd_self_singleton PhaseHyperfield.hadd_self
        p_bar (hdeg ▸ hmonic) a).mp (hm3.trans hdeg.symm)
      have hc2 : p_bar.coeff 2 = -a := by simpa [hdeg] using hcoeff_all 1 le_rfl (by omega)
      have hc1 : p_bar.coeff 1 = (-a) ^ 2 := by
        simpa [hdeg] using hcoeff_all 2 (by omega) (by omega)
      have hc0 : p_bar.coeff 0 = (-a) ^ 3 := by
        simpa [hdeg] using hcoeff_all 3 (by omega) (by omega)
      let P : Polynomial ℂ := (Polynomial.X - Polynomial.C α) ^ 3
      have hP_cubic : P = cubicPoly (((3 : ℝ) : ℂ) * (-α))
          (((3 : ℝ) : ℂ) * (-α) ^ 2) ((-α) ^ 3) := by
        dsimp [P, cubicPoly]; simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
      have hP : P ≠ 0 := hP_cubic ▸ cubicPoly_ne_zero _ _ _
      have hz2 : PhaseHyperfield.ofComplex (((3 : ℝ) : ℂ) * (-α)) = p_bar.coeff 2 := by
        rw [PhaseHyperfield.ofComplex_real_mul (by norm_num : (0 : ℝ) < 3),
          PhaseHyperfield.ofComplex_neg, hα_phase, hc2]
      have hz1 : PhaseHyperfield.ofComplex (((3 : ℝ) : ℂ) * (-α) ^ 2) = p_bar.coeff 1 := by
        rw [PhaseHyperfield.ofComplex_real_mul (by norm_num : (0 : ℝ) < 3), pow_two,
          PhaseHyperfield.ofComplex_mul, PhaseHyperfield.ofComplex_neg, hα_phase, ← pow_two, hc1]
      have hz0 : PhaseHyperfield.ofComplex ((-α) ^ 3) = p_bar.coeff 0 := by
        rw [pow_three, PhaseHyperfield.ofComplex_mul, PhaseHyperfield.ofComplex_mul,
          PhaseHyperfield.ofComplex_neg, hα_phase, ← pow_three, hc0]
      refine ⟨P, hP, isCorrespondingPoly_of_eq_cubicPoly hdeg hmonic hP_cubic hz2 hz1 hz0, ?_⟩
      classical
      rw [finsum_rootMultiplicity_preimage_eq_card_filter, hm3]
      have hα_mem : complexPhaseHom ⟨α⟩ = a := by rw [complexPhaseHom_apply, hα_phase]
      have h1 : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
      have hpow : P = (Polynomial.X - Polynomial.C α) *
          ((Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α)) := by
        dsimp [P]; ring
      rw [hpow, Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero h1 h1)),
        Polynomial.roots_mul (mul_ne_zero h1 h1), Polynomial.roots_X_sub_C,
        Multiset.filter_add, Multiset.filter_add, Multiset.filter_singleton,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hα_mem hn)]
      simp

/-! ### 3. Non-Sharpness at Multiplicity `2` over `ℙ` (Example 2.3.4 & Remark 2.3.5) -/

private lemma expPhase_mem_one_hadd_of_lt {θ φ : ℝ} (h0 : 0 < θ) (hθφ : θ < φ)
    (hφ : φ < Real.pi) : expPhase θ ∈ HyperAdd.hadd 1 (expPhase φ) := by
  have hsub_pos : 0 < Real.sin (φ - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hφ
  refine PhaseHyperfield.mem_hadd_iff.mpr ⟨Real.sin (φ - θ), Real.sin θ, hsub_pos, hθ_pos, ?_⟩
  rw [PhaseHyperfield.toComplex_one, toComplex_expPhase]
  have htrig : (Real.sin (φ - θ) : ℂ) * 1 + (Real.sin θ : ℂ) * Complex.exp (φ * Complex.I) =
      (Real.sin φ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_sub]; push_cast; ring
  rw [htrig, PhaseHyperfield.ofComplex_real_mul hφ_pos, ofComplex_exp_mul_I]

private lemma expPhase_pi_div_two_mem_hadd :
    expPhase (Real.pi / 2) ∈
      HyperAdd.hadd (expPhase (Real.pi / 16)) (expPhase (23 * Real.pi / 24)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos24 : 0 < Real.cos (Real.pi / 24) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos16 : 0 < Real.cos (Real.pi / 16) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_sum : 0 < Real.sin (Real.pi / 16 + Real.pi / 24) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine PhaseHyperfield.mem_hadd_iff.mpr
    ⟨Real.cos (Real.pi / 24), Real.cos (Real.pi / 16), hcos24, hcos16, ?_⟩
  rw [toComplex_expPhase, toComplex_expPhase]
  have h23 : (23 * Real.pi / 24 : ℝ) = Real.pi - Real.pi / 24 := by ring
  have htrig : (Real.cos (Real.pi / 24) : ℂ) * Complex.exp ((Real.pi / 16 : ℝ) * Complex.I) +
      (Real.cos (Real.pi / 16) : ℂ) * Complex.exp ((23 * Real.pi / 24 : ℝ) * Complex.I) =
      (Real.sin (Real.pi / 16 + Real.pi / 24) : ℂ) *
        Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, h23,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  rw [htrig, PhaseHyperfield.ofComplex_real_mul hsin_sum, ofComplex_exp_mul_I]

private lemma sum_neg_roots_lt_two_of_corresponding_example {p_bar : HyperPoly PhaseHyperfield}
    (hdeg : p_bar.deg = 3) (hc3 : p_bar.coeff 3 = 1)
    (hc2 : p_bar.coeff 2 = expPhase (Real.pi / 24))
    (hc1 : p_bar.coeff 1 = expPhase (Real.pi / 2))
    (hc0 : p_bar.coeff 0 = expPhase (23 * Real.pi / 24))
    {P : Polynomial ℂ} (hP : P ≠ 0)
    (hcorr : IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P hP)) :
    (∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = -1}, P.rootMultiplicity b) < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  classical
  rw [finsum_rootMultiplicity_preimage_eq_card_filter]
  by_contra hge2; push Not at hge2
  have hcard1 : 1 ≤ (P.roots.filter (fun b ↦ complexPhaseHom ⟨b⟩ = -1)).card := by omega
  obtain ⟨b1, hb1_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard1)
  rcases Multiset.mem_filter.mp hb1_mem with ⟨hb1_root, hb1_pred⟩
  obtain ⟨Q1, hPQ1⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP).mp hb1_root)
  have hQ1 : Q1 ≠ 0 := right_ne_zero_of_mul (hPQ1 ▸ hP)
  have hcard_Q1 : 1 ≤ (Q1.roots.filter (fun b ↦ complexPhaseHom ⟨b⟩ = -1)).card := by
    rw [hPQ1, Polynomial.roots_mul (hPQ1 ▸ hP), Polynomial.roots_X_sub_C, Multiset.filter_add,
      Multiset.filter_singleton, ite_eq_left_iff.mpr (fun hn ↦ absurd hb1_pred hn),
      Multiset.card_add, Multiset.card_singleton] at hge2; omega
  obtain ⟨b2, hb2_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcard_Q1)
  rcases Multiset.mem_filter.mp hb2_mem with ⟨hb2_root, hb2_pred⟩
  obtain ⟨Q2, hQ1Q2⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hQ1).mp hb2_root)
  have hQ2 : Q2 ≠ 0 := right_ne_zero_of_mul (hQ1Q2 ▸ hQ1)
  have hP_deg : P.natDegree = 3 := by
    simpa [hdeg] using congrArg HyperPoly.deg ((isCorrespondingPoly_iff _ _ _).mp hcorr)
  have hQ2_deg : Q2.natDegree = 1 := by
    have hd1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b1) hQ1
    have hd2 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero b2) hQ2
    rw [← hPQ1, hP_deg, Polynomial.natDegree_X_sub_C] at hd1
    rw [← hQ1Q2, Polynomial.natDegree_X_sub_C] at hd2; omega
  set c3 : ℂ := Q2.coeff 1
  have hc3_ne : c3 ≠ 0 := by
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ2
    rwa [Polynomial.leadingCoeff, hQ2_deg] at hlc
  set w : ℂ := Q2.coeff 0 / c3
  have hQ2_eq : Q2 = Polynomial.C c3 * (Polynomial.X + Polynomial.C w) := by
    ext (_ | _ | i)
    · simp [w, mul_div_cancel₀ (Q2.coeff 0) hc3_ne]
    · simp [c3]
    · rw [Q2.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X]
  have hneg_real : ∀ b : ℂ, complexPhaseHom ⟨b⟩ = -1 → 0 < ‖b‖ ∧ b = -(‖b‖ : ℂ) := fun b hb ↦ by
    rw [complexPhaseHom_apply] at hb
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      have ht := congrArg PhaseHyperfield.toComplex (h0 ▸ hb); norm_num at ht
    have hpol := PhaseHyperfield.eq_norm_mul_toComplex_ofComplex b
    rw [hb, PhaseHyperfield.toComplex_neg, PhaseHyperfield.toComplex_one] at hpol
    exact ⟨norm_pos_iff.mpr hb_ne, by linear_combination hpol⟩
  obtain ⟨hx_pos, hb1_eq⟩ := hneg_real b1 hb1_pred
  obtain ⟨hy_pos, hb2_eq⟩ := hneg_real b2 hb2_pred
  set x : ℝ := ‖b1‖; set y : ℝ := ‖b2‖
  have hP_fac : P = Polynomial.C c3 * cubicPoly ((x : ℂ) + (y : ℂ) + w)
      ((x : ℂ) * (y : ℂ) + ((x : ℂ) + (y : ℂ)) * w) ((x : ℂ) * (y : ℂ) * w) := by
    rw [hPQ1, hQ1Q2, hQ2_eq, hb1_eq, hb2_eq]; dsimp [cubicPoly]
    simp only [map_add, map_mul, map_neg]; ring
  have hcorr_coeff (k : ℕ) : PhaseHyperfield.ofComplex (P.coeff k) = p_bar.coeff k := by
    simpa using congrArg (fun r : HyperPoly PhaseHyperfield ↦ r.coeff k)
      ((isCorrespondingPoly_iff _ _ _).mp hcorr)
  have hc3_phase : PhaseHyperfield.ofComplex c3 = 1 := by
    simpa [hP_fac, coeff_cubicPoly_three, hc3] using hcorr_coeff 3
  set c_norm : ℝ := ‖c3‖
  have hc_pos : 0 < c_norm := norm_pos_iff.mpr hc3_ne
  have hc3_real : c3 = (c_norm : ℂ) := by
    simpa [hc3_phase] using PhaseHyperfield.eq_norm_mul_toComplex_ofComplex c3
  have hu0_phase : PhaseHyperfield.ofComplex w = expPhase (23 * Real.pi / 24) := by
    have h0 := hcorr_coeff 0
    rw [hP_fac, Polynomial.coeff_C_mul, coeff_cubicPoly_zero, hc3_real, hc0] at h0
    have hmul : (c_norm : ℂ) * ((x : ℂ) * (y : ℂ) * w) =
        ((c_norm * (x * y) : ℝ) : ℂ) * w := by push_cast; ring
    rwa [hmul, PhaseHyperfield.ofComplex_real_mul (mul_pos hc_pos (mul_pos hx_pos hy_pos))] at h0
  have hw_ne : w ≠ 0 := fun hw0 ↦ expPhase_ne_zero (23 * Real.pi / 24)
    (by rw [← hu0_phase, hw0, PhaseHyperfield.ofComplex_zero])
  set z : ℝ := ‖w‖; set θ : ℝ := Real.pi / 24
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hw_eq : w = (z : ℂ) * (-(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    have hpol := PhaseHyperfield.eq_norm_mul_toComplex_ofComplex w
    have h23 : (23 * Real.pi / 24 : ℝ) = Real.pi - θ := by dsimp [θ]; ring
    rw [hu0_phase, toComplex_expPhase, Complex.exp_ofReal_mul_I, h23,
      Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg] at hpol; exact hpol
  set u2 : ℂ := (x : ℂ) + (y : ℂ) + w
  have hu2_phase : PhaseHyperfield.ofComplex u2 = expPhase θ := by
    have h2 := hcorr_coeff 2; rwa [hP_fac, Polynomial.coeff_C_mul, coeff_cubicPoly_two,
      hc3_real, PhaseHyperfield.ofComplex_real_mul hc_pos, hc2] at h2
  have hu2_ne : u2 ≠ 0 := fun hu0 ↦ expPhase_ne_zero θ
    (by rw [← hu2_phase, hu0, PhaseHyperfield.ofComplex_zero])
  set m : ℝ := ‖u2‖
  have hm_pos : 0 < m := norm_pos_iff.mpr hu2_ne
  have hu2_eq : u2 = (m : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    simpa [hu2_phase, Complex.exp_ofReal_mul_I] using
      PhaseHyperfield.eq_norm_mul_toComplex_ofComplex u2
  have hzm : z = m := by
    have him := congrArg Complex.im hu2_eq; dsimp [u2] at him; rw [hw_eq] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.neg_im, Complex.I_im, Complex.I_re] at him
    exact mul_right_cancel₀ hsin_pos.ne' (by linarith)
  have hxy_sum : x + y = 2 * m * Real.cos θ := by
    have hre := congrArg Complex.re hu2_eq; dsimp [u2] at hre; rw [hw_eq, hzm] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.neg_re, Complex.I_re, Complex.I_im] at hre; linarith
  set u1 : ℂ := (x : ℂ) * (y : ℂ) + ((x : ℂ) + (y : ℂ)) * w
  have hu1_phase : PhaseHyperfield.ofComplex u1 = expPhase (Real.pi / 2) := by
    have h1 := hcorr_coeff 1; rwa [hP_fac, Polynomial.coeff_C_mul, coeff_cubicPoly_one,
      hc3_real, PhaseHyperfield.ofComplex_real_mul hc_pos, hc1] at h1
  set n : ℝ := ‖u1‖
  have hu1_eq : u1 = (n : ℂ) * Complex.I := by
    have hpol := PhaseHyperfield.eq_norm_mul_toComplex_ofComplex u1
    rw [hu1_phase, toComplex_expPhase, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one] at hpol; simpa using hpol
  have hxy_prod : x * y = 2 * m ^ 2 * Real.cos θ ^ 2 := by
    have hre := congrArg Complex.re hu1_eq; dsimp [u1] at hre; rw [hw_eq, hzm] at hre
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im] at hre; nlinarith [hxy_sum]
  nlinarith [sq_nonneg (x - y), mul_pos hm_pos hcos_pos, hxy_sum, hxy_prod]

/-- Refutation of the trigonometric inequality
`sin(22π/24) / sin(23π/24) ≤ (4/3) cos(π/24)`. -/
theorem not_sin_ratio_le_four_thirds_cos_pi_div_24 :
    ¬ (Real.sin (22 * Real.pi / 24) / Real.sin (23 * Real.pi / 24) ≤
      4 / 3 * Real.cos (Real.pi / 24)) := by
  set θ : ℝ := Real.pi / 24
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have h23 : Real.sin (23 * Real.pi / 24) = Real.sin θ := by
    rw [show 23 * Real.pi / 24 = Real.pi - θ by dsimp [θ]; ring, Real.sin_pi_sub]
  have h22 : Real.sin (22 * Real.pi / 24) = 2 * Real.sin θ * Real.cos θ := by
    rw [show 22 * Real.pi / 24 = Real.pi - 2 * θ by dsimp [θ]; ring, Real.sin_pi_sub,
      Real.sin_two_mul]
  rw [h22, h23, mul_right_comm, mul_div_cancel_right₀ _ hsin_pos.ne']; linarith

/-- For the monic cubic `p_bar(T) = T^3 + e^{iπ/24} T^2 + e^{iπ/2} T + e^{i23π/24}` over `ℙ`,
`-1` has multiplicity `2`, whereas every nonzero corresponding polynomial `P : Polynomial ℂ`
satisfies `(∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = -1}, P.rootMultiplicity b) < 2`. -/
theorem example_2_3_4 :
    ∃ p_bar : HyperPoly PhaseHyperfield,
      p_bar.deg = 3 ∧ p_bar.coeff 3 = 1 ∧ p_bar.coeff 2 = expPhase (Real.pi / 24) ∧
      p_bar.coeff 1 = expPhase (Real.pi / 2) ∧ p_bar.coeff 0 = expPhase (23 * Real.pi / 24) ∧
      mult (-1 : PhaseHyperfield) p_bar = 2 ∧
      ∀ (P : Polynomial ℂ) (hP : P ≠ 0),
        IsCorrespondingPoly complexPhaseHom p_bar (ofPoly P hP) →
        (∑ᶠ b ∈ {b : ℂ | complexPhaseHom ⟨b⟩ = -1}, P.rootMultiplicity b) < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let c : Fin 4 → PhaseHyperfield :=
    ![expPhase (23 * Real.pi / 24), expPhase (Real.pi / 2), expPhase (Real.pi / 24), 1]
  have hc : c (Fin.last 3) ≠ 0 := one_ne_zero
  let p_bar := ofFn 3 c hc
  have hc0 : p_bar.coeff 0 = expPhase (23 * Real.pi / 24) := by
    simpa [p_bar, c] using coeff_ofFn_of_le 3 c hc (i := 0) (by omega)
  have hc1 : p_bar.coeff 1 = expPhase (Real.pi / 2) := by
    simpa [p_bar, c] using coeff_ofFn_of_le 3 c hc (i := 1) (by omega)
  have hc2 : p_bar.coeff 2 = expPhase (Real.pi / 24) := by
    simpa [p_bar, c] using coeff_ofFn_of_le 3 c hc (i := 2) (by omega)
  have hc3 : p_bar.coeff 3 = 1 := by simpa [p_bar, c] using coeff_ofFn_of_le 3 c hc le_rfl
  let cq : Fin 3 → PhaseHyperfield := ![expPhase (23 * Real.pi / 24), expPhase (Real.pi / 16), 1]
  have hcq : cq (Fin.last 2) ≠ 0 := one_ne_zero
  let q_bar := ofFn 2 cq hcq
  have hq0 : q_bar.coeff 0 = expPhase (23 * Real.pi / 24) := by
    simpa [q_bar, cq] using coeff_ofFn_of_le 2 cq hcq (i := 0) (by omega)
  have hq1 : q_bar.coeff 1 = expPhase (Real.pi / 16) := by
    simpa [q_bar, cq] using coeff_ofFn_of_le 2 cq hcq (i := 1) (by omega)
  have hq2 : q_bar.coeff 2 = 1 := by simpa [q_bar, cq] using coeff_ofFn_of_le 2 cq hcq le_rfl
  let r_bar := X_sub_C (-expPhase (23 * Real.pi / 24))
  have hneg_neg_one : -(-1 : PhaseHyperfield) = 1 := neg_neg 1
  have hqr_mem : q_bar ∈ (X_sub_C (-1 : PhaseHyperfield)).hmul r_bar := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨rfl, by rw [hq0, hneg_neg_one, one_mul]; exact (neg_neg _).symm, ?_,
      by change q_bar.coeff 2 = r_bar.coeff 1; rw [hq2]; rfl⟩
    intro i hi1 hi2; obtain rfl : i = 1 := by dsimp [r_bar] at hi2; omega
    rw [hq1, hneg_neg_one, Nat.sub_self]; dsimp [r_bar]; rw [mul_one, neg_neg]
    exact expPhase_mem_one_hadd_of_lt (by linarith) (by linarith) (by linarith)
  have hpq_mem : p_bar ∈ (X_sub_C (-1 : PhaseHyperfield)).hmul q_bar := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨rfl, by rw [hc0, hq0, hneg_neg_one, one_mul], ?_,
      by change p_bar.coeff 3 = q_bar.coeff 2; rw [hc3, hq2]⟩
    intro i hi1 hi2; rcases (by dsimp [q_bar] at hi2; omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [hc1, hneg_neg_one, one_mul, Nat.sub_self, hq1, hq0]; exact expPhase_pi_div_two_mem_hadd
    · rw [hc2, hneg_neg_one, hq2, mul_one, hq1]
      exact expPhase_mem_one_hadd_of_lt (by linarith) (by linarith) (by linarith)
  have hmult_ge2 : 2 ≤ mult (-1 : PhaseHyperfield) p_bar := by
    have hq_ge1 := succ_mult_le_of_hmul hqr_mem
    have hp_ge2 := succ_mult_le_of_hmul hpq_mem; omega
  have hmult_le2 : mult (-1 : PhaseHyperfield) p_bar ≤ 2 := by
    by_contra hgt
    have heq3 : mult (-1 : PhaseHyperfield) p_bar = p_bar.deg := by
      have := mult_le_deg (-1) p_bar; change mult (-1 : PhaseHyperfield) p_bar ≤ 3 at this
      change mult (-1 : PhaseHyperfield) p_bar = 3; omega
    have hc0_one : expPhase (23 * Real.pi / 24) = 1 := by
      have h := coeff_zero_of_mult_eq_deg (p := p_bar) hc3 heq3
      change p_bar.coeff 0 = (-(-1 : PhaseHyperfield)) ^ 3 at h
      rwa [hc0, hneg_neg_one, one_pow] at h
    have him := congrArg (fun u : PhaseHyperfield ↦ (PhaseHyperfield.toComplex u).im) hc0_one
    rw [toComplex_expPhase, PhaseHyperfield.toComplex_one, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.one_im] at him
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := 23 * Real.pi / 24) (by linarith) (by linarith)]
  exact ⟨p_bar, rfl, hc3, hc2, hc1, hc0, le_antisymm hmult_le2 hmult_ge2, fun P hP hcorr ↦
    sum_neg_roots_lt_two_of_corresponding_example rfl hc3 hc2 hc1 hc0 hP hcorr⟩

end HyperPoly

/-! ### 4. Canonical Homomorphism to the Krasner Hyperfield `𝕂` (Prop 2.4.1 & Remark 2.4.2) -/

private noncomputable def krasnerTwoFun (F : Type*) [Zero F] (x : F) : KrasnerTwo := by
  classical exact if x = 0 then 0 else 1

private lemma krasnerTwoFun_zero (F : Type*) [Zero F] : krasnerTwoFun F 0 = 0 := by
  unfold krasnerTwoFun; simp
private lemma krasnerTwoFun_of_ne_zero {F : Type*} [Zero F] {x : F} (hx : x ≠ 0) :
    krasnerTwoFun F x = 1 := by unfold krasnerTwoFun; simp [hx]

/-- Canonical hyperfield homomorphism `F → KrasnerTwo` from any Krasner hyperfield `F`, sending
`0 ↦ 0` and every nonzero element `x ≠ 0 ↦ 1`. -/
noncomputable def krasnerTwoHom (F : Type*) [KrasnerHyperfield F] :
    HyperfieldHom F KrasnerTwo where
  toFun := krasnerTwoFun F
  map_zero' := krasnerTwoFun_zero F
  map_one' := krasnerTwoFun_of_ne_zero one_ne_zero
  map_mul' x y := by
    by_cases hx : x = 0
    · subst hx; rw [MulZeroClass.zero_mul, krasnerTwoFun_zero, MulZeroClass.zero_mul]
    by_cases hy : y = 0
    · subst hy; rw [MulZeroClass.mul_zero, krasnerTwoFun_zero, MulZeroClass.mul_zero]
    rw [krasnerTwoFun_of_ne_zero hx, krasnerTwoFun_of_ne_zero hy,
      krasnerTwoFun_of_ne_zero (mul_ne_zero hx hy), mul_one]
  image_hadd_subset' x y := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hx : x = 0
    · subst hx; rw [Polygroup.zero_hadd, Set.mem_singleton_iff] at hz; subst hz
      rw [krasnerTwoFun_zero, Polygroup.zero_hadd]; exact Set.mem_singleton _
    by_cases hy : y = 0
    · subst hy; rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at hz; subst hz
      rw [krasnerTwoFun_zero, Polygroup.hadd_zero]; exact Set.mem_singleton _
    rw [krasnerTwoFun_of_ne_zero hx, krasnerTwoFun_of_ne_zero hy, KrasnerTwo.hadd_one_one]
    cases krasnerTwoFun F z <;> decide

/-- Evaluation of `krasnerTwoHom F` at `0`. -/
theorem krasnerTwoHom_zero (F : Type*) [KrasnerHyperfield F] : krasnerTwoHom F 0 = 0 :=
  (krasnerTwoHom F).map_zero

/-- Evaluation of `krasnerTwoHom F` on nonzero elements. -/
@[simp] theorem krasnerTwoHom_of_ne_zero {F : Type*} [KrasnerHyperfield F] {x : F}
    (hx : x ≠ 0) : krasnerTwoHom F x = 1 := krasnerTwoFun_of_ne_zero hx

/-- Characterization `krasnerTwoHom F x = 1 ↔ x ≠ 0`. -/
@[simp] theorem krasnerTwoHom_eq_one_iff {F : Type*} [KrasnerHyperfield F] {x : F} :
    krasnerTwoHom F x = 1 ↔ x ≠ 0 := by by_cases hx : x = 0 <;> simp [hx]

/-- Every hyperfield homomorphism `F → KrasnerTwo` equals `krasnerTwoHom F`, establishing that
`KrasnerTwo` is a terminal object among Krasner hyperfields. -/
theorem krasnerTwoHom_unique {F : Type*} [KrasnerHyperfield F]
    (f : HyperfieldHom F KrasnerTwo) : f = krasnerTwoHom F := by
  ext x; change f x = krasnerTwoHom F x
  by_cases hx : x = 0
  · subst hx; simp
  · rw [krasnerTwoHom_of_ne_zero hx]
    cases h : f x with | zero => exact absurd h (mt f.map_eq_zero_iff.mp hx) | one => rfl

/-- Unique existence of a hyperfield homomorphism `F → KrasnerTwo` for any Krasner hyperfield
`F`. -/
theorem existsUnique_hyperfieldHom_krasnerTwo (F : Type*) [KrasnerHyperfield F] :
    ∃! _ : HyperfieldHom F KrasnerTwo, True :=
  ⟨krasnerTwoHom F, trivial, fun f _ ↦ krasnerTwoHom_unique f⟩

/-- There is no hyperfield homomorphism `KrasnerTwo → SignHyperfield`, showing that `KrasnerTwo`
is not an initial object in the category of Krasner hyperfields. -/
theorem isEmpty_hyperfieldHom_krasnerTwo_sign :
    IsEmpty (HyperfieldHom KrasnerTwo SignHyperfield) := by
  refine ⟨fun g ↦ ?_⟩
  have himg := g.mem_hadd_map (show (0 : KrasnerTwo) ∈ HyperAdd.hadd (1 : KrasnerTwo) 1 by simp)
  rw [g.map_zero, g.map_one] at himg
  change SignHyperfield.zero ∈ ({SignHyperfield.one} : Set SignHyperfield) at himg; simp at himg

namespace HyperPoly

/-! ### 5. Exact Multiplicity Decomposition and Sharpness over `𝕂` (Prop 2.4.3 & Cor 2.4.4) -/

private lemma eq_one_of_ne_zero_krasnerTwo {x : KrasnerTwo} (hx : x ≠ 0) : x = 1 := by
  cases x with | zero => exact absurd rfl hx | one => rfl

/-- For every polynomial `p` over `KrasnerTwo`, `p.deg = mult 0 p + mult 1 p`. -/
theorem deg_eq_mult_zero_add_mult_one_krasnerTwo (p : HyperPoly KrasnerTwo) :
    p.deg = mult 0 p + mult 1 p := by
  induction hn : p.deg generalizing p with
  | zero => have h0 := mult_le_deg 0 p; have h1 := mult_le_deg 1 p; omega
  | succ n ih =>
    have hdeg : 1 ≤ p.deg := by omega
    by_cases hc0 : p.coeff 0 = 0
    · rw [mult_zero_eq_one_add_mult_divX hdeg hc0, mult_divX_eq_of_ne_zero hdeg hc0 one_ne_zero]
      have hih := ih (p.divX hdeg) (by simp [hn]); omega
    · have hc0_one : p.coeff 0 = 1 := eq_one_of_ne_zero_krasnerTwo hc0
      have hc_top : p.coeff (n + 1) = 1 := eq_one_of_ne_zero_krasnerTwo (hn ▸ p.leading_ne_zero)
      have hm0 : mult 0 p = 0 :=
        mult_eq_zero_of_not_mem_eval (mt (zero_mem_eval_zero_iff p).mp hc0)
      let q : HyperPoly KrasnerTwo := ofFn n (fun _ ↦ 1) one_ne_zero
      have hq0 : q.coeff 0 = 1 := coeff_ofFn_of_le n (fun _ ↦ 1) one_ne_zero (Nat.zero_le n)
      have hqm0 : mult 0 q = 0 :=
        mult_eq_zero_of_not_mem_eval (mt (zero_mem_eval_zero_iff q).mp (hq0 ▸ one_ne_zero))
      have hqm1 : mult 1 q = n := by have hih := ih q rfl; omega
      have hpq : p ∈ (X_sub_C (1 : KrasnerTwo)).hmul q := by
        rw [mem_hmul_X_sub_C_iff]
        refine ⟨by simp [q, hn], by rw [hc0_one, hq0]; rfl, ?_, ?_⟩
        · intro i hi1 hi2; rw [deg_ofFn] at hi2; dsimp [q]
          rw [coeff_ofFn_of_le n (fun _ ↦ 1) one_ne_zero hi2,
            coeff_ofFn_of_le n (fun _ ↦ 1) one_ne_zero (by omega)]
          simp only [mul_one, KrasnerTwo.hadd_one_one, Set.mem_insert_iff, Set.mem_singleton_iff]
          cases p.coeff i <;> decide
        · change p.coeff (n + 1) = q.coeff n; dsimp [q]
          rw [hc_top, coeff_ofFn_of_le n (fun _ ↦ 1) one_ne_zero le_rfl]
      have hge := succ_mult_le_of_hmul hpq
      have hle : mult 1 p ≤ n + 1 := hn ▸ mult_le_deg 1 p; omega

/-- For any polynomial `p` over `KrasnerTwo` and any finite subset `S : Finset KrasnerTwo`,
`∑ b ∈ S, mult b p ≤ p.deg`. -/
theorem sum_mult_le_deg_krasnerTwo (p : HyperPoly KrasnerTwo) (S : Finset KrasnerTwo) :
    ∑ b ∈ S, mult b p ≤ p.deg := by
  have hsub : S ⊆ ({0, 1} : Finset KrasnerTwo) := fun b _ ↦ by cases b <;> decide
  calc ∑ b ∈ S, mult b p
      ≤ ∑ b ∈ ({0, 1} : Finset KrasnerTwo), mult b p := Finset.sum_le_sum_of_subset hsub
    _ = mult 0 p + mult 1 p := Finset.sum_pair zero_ne_one
    _ = p.deg := (deg_eq_mult_zero_add_mult_one_krasnerTwo p).symm

/-- Over any field `L`, every nonzero splitting polynomial `P : Polynomial L` achieves equality
in the multiplicity inequality for all `b : KrasnerTwo` with respect to
`krasnerTwoHom (DiscreteHyper L)`. -/
theorem sum_rootMultiplicity_eq_mult_krasnerTwo_of_splits {L : Type*} [Field L]
    {p_bar : HyperPoly KrasnerTwo} {P : Polynomial L} (hP : P ≠ 0)
    (hcorr : IsCorrespondingPoly (krasnerTwoHom (DiscreteHyper L)) p_bar (ofPoly P hP))
    (hsplits : P.Splits) (b : KrasnerTwo) :
    (∑ᶠ a ∈ {a : L | krasnerTwoHom (DiscreteHyper L) ⟨a⟩ = b}, P.rootMultiplicity a) =
      mult b p_bar :=
  sum_rootMultiplicity_eq_mult_mapPoly_of_splits (krasnerTwoHom (DiscreteHyper L)) hP hcorr
    (sum_mult_le_deg_krasnerTwo p_bar) hsplits b

/-- Over any field `L` and for any `k, m : ℕ`, the polynomial `P(T) = T^k (T - 1)^m ∈ L[T]` is
nonzero of degree `k + m` and achieves equality in the multiplicity inequality for all
`b : KrasnerTwo` with respect to `krasnerTwoHom (DiscreteHyper L)`. -/
theorem exists_poly_eq_mult_krasnerTwo (L : Type*) [Field L] (k m : ℕ) :
    let P : Polynomial L := Polynomial.X ^ k * (Polynomial.X - 1) ^ m
    have hP : P ≠ 0 := mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero)
      (pow_ne_zero m (Polynomial.X_sub_C_ne_zero 1))
    P.natDegree = k + m ∧
      ∀ b : KrasnerTwo,
        (∑ᶠ a ∈ {a : L | krasnerTwoHom (DiscreteHyper L) ⟨a⟩ = b}, P.rootMultiplicity a) =
          mult b ((ofPoly P hP).mapPoly (krasnerTwoHom (DiscreteHyper L))) := by
  intro P hP
  have hX1 : (Polynomial.X - 1 : Polynomial L) = Polynomial.X - Polynomial.C 1 := by simp
  have hdeg : P.natDegree = k + m := by
    dsimp [P]; rw [hX1, Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero)
      (pow_ne_zero m (Polynomial.X_sub_C_ne_zero 1)), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsplits : P.Splits := by
    dsimp [P]; rw [hX1]; exact Polynomial.Splits.mul (Polynomial.Splits.X_pow k)
      (Polynomial.Splits.pow (Polynomial.Splits.X_sub_C 1) m)
  exact ⟨hdeg, fun b ↦ sum_rootMultiplicity_eq_mult_krasnerTwo_of_splits hP
    ((isCorrespondingPoly_iff _ _ _).mpr rfl) hsplits b⟩

/-- Over any algebraically closed field `L`, every polynomial `p_bar : HyperPoly KrasnerTwo`
admits a corresponding polynomial `P : Polynomial L` (`P ≠ 0`) achieving equality in the
multiplicity inequality for all `b : KrasnerTwo`. -/
theorem exists_corresponding_eq_mult_krasnerTwo_of_isAlgClosed (L : Type*) [Field L]
    [IsAlgClosed L] (p_bar : HyperPoly KrasnerTwo) :
    ∃ (P : Polynomial L) (hP : P ≠ 0),
      IsCorrespondingPoly (krasnerTwoHom (DiscreteHyper L)) p_bar (ofPoly P hP) ∧
      ∀ b : KrasnerTwo,
        (∑ᶠ a ∈ {a : L | krasnerTwoHom (DiscreteHyper L) ⟨a⟩ = b}, P.rootMultiplicity a) =
          mult b p_bar := by
  let c : Fin (p_bar.deg + 1) → DiscreteHyper L := fun j ↦
    match p_bar.coeff j.1 with | .zero => 0 | .one => 1
  have hc : c (Fin.last p_bar.deg) ≠ 0 := by
    dsimp [c]; rw [eq_one_of_ne_zero_krasnerTwo p_bar.leading_ne_zero]; exact one_ne_zero
  let p_disc : HyperPoly (DiscreteHyper L) := ofFn p_bar.deg c hc
  let P : Polynomial L := toPoly p_disc
  have hP : P ≠ 0 := toPoly_ne_zero p_disc
  have hcorr : IsCorrespondingPoly (krasnerTwoHom (DiscreteHyper L)) p_bar (ofPoly P hP) := by
    rw [isCorrespondingPoly_iff, ofPoly_toPoly]; ext i
    · simp [p_disc]
    · rw [coeff_mapPoly]; by_cases hi : i ≤ p_bar.deg
      · dsimp [p_disc]; rw [coeff_ofFn_of_le p_bar.deg c hc hi]; dsimp [c]
        cases p_bar.coeff i with
        | zero => exact (krasnerTwoHom (DiscreteHyper L)).map_zero
        | one => exact (krasnerTwoHom (DiscreteHyper L)).map_one
      · push Not at hi; dsimp [p_disc]
        rw [coeff_ofFn_of_gt p_bar.deg c hc hi, (krasnerTwoHom (DiscreteHyper L)).map_zero,
          p_bar.coeff_eq_zero_of_gt hi]
  exact ⟨P, hP, hcorr, fun b ↦
    sum_rootMultiplicity_eq_mult_krasnerTwo_of_splits hP hcorr (IsAlgClosed.splits P) b⟩

/-- Every polynomial `p_bar : HyperPoly KrasnerTwo` admits a corresponding complex polynomial
`P : Polynomial ℂ` (`P ≠ 0`) achieving equality in the multiplicity inequality for all
`b : KrasnerTwo`. -/
theorem exists_corresponding_eq_mult_krasnerTwo_complex (p_bar : HyperPoly KrasnerTwo) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly (krasnerTwoHom (DiscreteHyper ℂ)) p_bar (ofPoly P hP) ∧
      ∀ b : KrasnerTwo,
        (∑ᶠ a ∈ {a : ℂ | krasnerTwoHom (DiscreteHyper ℂ) ⟨a⟩ = b}, P.rootMultiplicity a) =
          mult b p_bar :=
  exists_corresponding_eq_mult_krasnerTwo_of_isAlgClosed ℂ p_bar

end HyperPoly

end Papers.arxiv_2010_09492
