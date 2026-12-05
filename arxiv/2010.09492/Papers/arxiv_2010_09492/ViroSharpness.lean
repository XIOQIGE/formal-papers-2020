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
import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Sharpness and Non-Sharpness under the Modulus Homomorphism `ℂ → 𝕍`

This module formalizes Section 2.2 of Ziqi Liu's preprint *Examples on the sharpness of an
inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`) under standard Lean
axioms: zero-sum and quadratic double-root criteria over the Viro hyperfield `𝕍`, sharpness of
the multiplicity inequality under `complexViroHom : ℂ → 𝕍` in degree `2`, non-sharpness in
degree `3` via Pellet's root-separation theorem, and coefficient-dominance multiplicity bounds
over `𝕍` together with their degree-`3` sharpness counterexample.

## Main declarations

- `Papers.arxiv_2010_09492.ViroHyperfield.zero_mem_hadd_iff`: `0 ∈ x + y ↔ x = y` in `𝕍`.
- `Papers.arxiv_2010_09492.HyperPoly.mult_eq_two_viro_iff`: double-root criterion for monic
  quadratics over `𝕍`.
- `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_viro_deg_two`: sharpness of
  the multiplicity inequality under `complexViroHom : ℂ → 𝕍` in degree `2`.
- `Papers.arxiv_2010_09492.HyperPoly.example_2_2_4`: non-sharpness in degree `3` for
  `T^3 + 1.6 T^2 + 0.512`.
- `Papers.arxiv_2010_09492.HyperPoly.one_not_mem_roots_viro_of_dominant_coeff`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_ne_deg_viro_of_dominant_subleading`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_lt_two_viro_of_dominant_subleading`: multiplicity
  bounds under coefficient dominance over `𝕍`.
- `Papers.arxiv_2010_09492.HyperPoly.example_2_2_9`: counterexample `T^3 + 5.1 T + 4.096` with
  `1 + c_2 + c_0 < c_1` and `mult_{1.6}(p) = 3`.

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`), Section 2.2:
  - `ViroHyperfield.zero_mem_hadd_iff` (Proposition 2.2.1).
  - `HyperPoly.mult_eq_two_viro_iff` (Proposition 2.2.2).
  - `HyperPoly.exists_corresponding_eq_mult_viro_deg_two` (Proposition 2.2.3).
  - `HyperPoly.example_2_2_4` (Example 2.2.4).
  - `HyperPoly.one_not_mem_roots_viro_of_dominant_coeff` (Proposition 2.2.6).
  - `HyperPoly.mult_ne_deg_viro_of_dominant_subleading` (Proposition 2.2.7).
  - `HyperPoly.mult_lt_two_viro_of_dominant_subleading` (Proposition 2.2.8).
  - `HyperPoly.example_2_2_9` (Example 2.2.9).

## Formalization notes

- Minor proof-text slips in Section 2.2 (`arXiv:2010.09492v1`, all statements hold unchanged):
  Proposition 2.2.2 (line 403) cites Proposition 2.1.4 for Proposition 2.1.3 and divides by `√c_0`
  (handled uniformly for all `a ∈ 𝕍` via quotient extraction); Proposition 2.2.8 (line 497) prints
  `1 + a d_{n-2} + ⋯` where telescoping gives `1 + d_{n-2} + (a - 1)(d_{n-2} + ⋯ + d_0)` (matching
  line 494); and Example 2.2.9 (line 517) prints `mult_{1.6}(q) = 3` for `mult_{1.6}(p) = 3`.
-/

public section

namespace Papers.arxiv_2010_09492

/-! ### 1. Zero-Sum Characterization and Triangle Bounds in `𝕍` (Proposition 2.2.1) -/

namespace ViroHyperfield

/-- In the Viro hyperfield `𝕍`, `0` belongs to `x + y` if and only if `x = y`. -/
theorem zero_mem_hadd_iff {x y : ViroHyperfield} :
    (0 : ViroHyperfield) ∈ HyperAdd.hadd x y ↔ x = y := by
  rw [Polygroup.zero_mem_hadd_iff, neg_eq_self, eq_comm]

private lemma val_pow (x : ViroHyperfield) (n : ℕ) : (x ^ n).val = x.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, val_mul, ih, pow_succ]

private lemma val_le_sum_of_mem_haddList {l : List ViroHyperfield} {z : ViroHyperfield}
    (hz : z ∈ haddList l) :
    (z.val : ℝ) ≤ (l.map (fun u ↦ (u.val : ℝ))).sum := by
  induction l generalizing z with
  | nil =>
    rw [haddList_nil, Set.mem_singleton_iff] at hz
    subst hz; simp
  | cons x xs ih =>
    rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hz
    rcases hz with ⟨u, hu, hzu⟩
    simp only [List.map_cons, List.sum_cons]
    linarith [(mem_hadd_iff.mp hzu).2, ih hu]

private lemma val_le_sum_of_zero_mem_haddList_cons {x : ViroHyperfield} {xs : List ViroHyperfield}
    (h0 : (0 : ViroHyperfield) ∈ haddList (x :: xs)) :
    (x.val : ℝ) ≤ (xs.map (fun u ↦ (u.val : ℝ))).sum := by
  rw [Polygroup.haddList_cons, mem_haddLeft_iff] at h0
  rcases h0 with ⟨u, hu, h0u⟩
  rw [zero_mem_hadd_iff.mp h0u]
  exact val_le_sum_of_mem_haddList hu

end ViroHyperfield

namespace HyperPoly

/-! ### 2. Quadratic Double Roots and Sharpness in Degree `2` (Propositions 2.2.2 & 2.2.3) -/

/-- A monic quadratic polynomial `p(T) = T^2 + c_1 T + c_0` over the Viro hyperfield `𝕍` has `a`
as a root of multiplicity `2` if and only if `c_0 = a ^ 2` and `c_1 ^ 2 ≤ 4 * c_0`. -/
theorem mult_eq_two_viro_iff {p : HyperPoly ViroHyperfield} (hdeg : p.deg = 2)
    (hmonic : p.coeff 2 = 1) (a : ViroHyperfield) :
    mult a p = 2 ↔ p.coeff 0 = a ^ 2 ∧ p.coeff 1 ^ 2 ≤ ⟨4⟩ * p.coeff 0 := by
  constructor
  · intro hmult
    have hroot : (0 : ViroHyperfield) ∈ p.eval a := (one_le_mult_iff a p).mp (by omega)
    obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot
    rcases (mem_hmul_X_sub_C_iff a p q).mp hq with ⟨hpdeg, hc0, hmid, htop⟩
    have hqdeg : q.deg = 1 := by omega
    have hqlead : q.coeff 1 = 1 := (hqdeg ▸ htop).symm.trans hmonic
    have hqroot : (0 : ViroHyperfield) ∈ q.eval a := (one_le_mult_iff a q).mp (by omega)
    rw [eval_def, hqdeg] at hqroot
    have hr2 : (List.range 2).reverse = [1, 0] := rfl
    rw [hr2] at hqroot
    simp only [List.map_cons, List.map_nil, hqlead, one_mul, pow_one, pow_zero, mul_one,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      ViroHyperfield.zero_mem_hadd_iff] at hqroot
    have hp0 : p.coeff 0 = a ^ 2 := by rw [hc0, ViroHyperfield.neg_eq_self, ← hqroot, sq]
    refine ⟨hp0, ?_⟩
    have hc1 := hmid 1 le_rfl (by omega)
    rw [ViroHyperfield.neg_eq_self, Nat.sub_self, hqlead, ← hqroot, mul_one,
      ViroHyperfield.mem_hadd_iff] at hc1
    have hc1_nn : (0 : ℝ) ≤ (p.coeff 1).val := NNReal.coe_nonneg (p.coeff 1).val
    rw [hp0, ViroHyperfield.le_iff_val_le, ← NNReal.coe_le_coe]
    simp only [ViroHyperfield.val_pow, ViroHyperfield.val_mul, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_ofNat]
    nlinarith [hc1.2]
  · rintro ⟨hc0, hc1⟩
    let q := X_sub_C a
    have hmem : p ∈ (X_sub_C a).hmul q := by
      rw [mem_hmul_X_sub_C_iff]
      refine ⟨by simp [q, hdeg], by simp [q, hc0, sq], fun i hi1 hi2 ↦ ?_, by simp [q, hmonic]⟩
      have hi_eq : i = 1 := by simp [q] at hi2; omega
      subst hi_eq
      simp only [q, ViroHyperfield.neg_eq_self, coeff_X_sub_C_one, mul_one, Nat.sub_self,
        coeff_X_sub_C_zero, ViroHyperfield.mem_hadd_iff, sub_self, abs_zero]
      have hsq : ((p.coeff 1).val : ℝ) ^ 2 ≤ 4 * (a.val : ℝ) ^ 2 := by
        rw [hc0, ViroHyperfield.le_iff_val_le, ← NNReal.coe_le_coe] at hc1
        simpa only [ViroHyperfield.val_pow, ViroHyperfield.val_mul, NNReal.coe_pow,
          NNReal.coe_mul, NNReal.coe_ofNat] using hc1
      exact ⟨NNReal.coe_nonneg (p.coeff 1).val, by nlinarith [NNReal.coe_nonneg a.val]⟩
    have hq_root : (0 : ViroHyperfield) ∈ q.eval a := by
      rw [eval_def]
      have hr2 : (List.range 2).reverse = [1, 0] := rfl
      change (0 : ViroHyperfield) ∈
        haddList ((List.range 2).reverse.map (fun i ↦ q.coeff i * a ^ i))
      rw [hr2]; simp [q, haddList_cons_cons, haddList_singleton, haddLeft_singleton]
    have hq_mult : 1 ≤ mult a q := (one_le_mult_iff a q).mpr hq_root
    have hge := succ_mult_le_of_hmul hmem
    have hle : mult a p ≤ 2 := hdeg ▸ mult_le_deg a p
    omega

private lemma complexViroHom_ofReal_val (v : ViroHyperfield) :
    complexViroHom ⟨((v.val : ℝ) : ℂ)⟩ = v := by
  apply ViroHyperfield.ext; apply NNReal.eq
  rw [val_complexViroHom, coe_nnNorm, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg v.val)]

private noncomputable def liftRealHyperPoly (p_bar : HyperPoly ViroHyperfield) :
    HyperPoly (DiscreteHyper ℂ) where
  deg := p_bar.deg
  coeff i := ⟨(((p_bar.coeff i).val : ℝ) : ℂ)⟩
  coeff_eq_zero_of_gt hi := by
    rw [p_bar.coeff_eq_zero_of_gt hi]
    exact DiscreteHyper.ext (by simp [ViroHyperfield.val_zero])
  leading_ne_zero h := p_bar.leading_ne_zero <| ViroHyperfield.ext <| NNReal.eq <| by
    simpa using congrArg DiscreteHyper.val h

private lemma isCorresponding_liftRealHyperPoly (p_bar : HyperPoly ViroHyperfield) :
    let q := liftRealHyperPoly p_bar
    IsCorrespondingPoly complexViroHom p_bar (ofPoly (toPoly q) (toPoly_ne_zero q)) := by
  intro q
  rw [isCorrespondingPoly_iff, ofPoly_toPoly]
  refine HyperPoly.ext (by rw [deg_mapPoly]; rfl) (funext fun i ↦ ?_)
  rw [coeff_mapPoly]
  exact complexViroHom_ofReal_val (p_bar.coeff i)

private lemma exists_real_corresponding (p_bar : HyperPoly ViroHyperfield) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) :=
  ⟨toPoly (liftRealHyperPoly p_bar), toPoly_ne_zero _, isCorresponding_liftRealHyperPoly p_bar⟩

private noncomputable def scalePoly {F : Type*} [KrasnerHyperfield F] (u : F) (hu : u ≠ 0)
    (p : HyperPoly F) : HyperPoly F where
  deg := p.deg
  coeff i := u * p.coeff i
  coeff_eq_zero_of_gt hi := by rw [p.coeff_eq_zero_of_gt hi, MulZeroClass.mul_zero]
  leading_ne_zero := mul_ne_zero hu p.leading_ne_zero

private lemma scalePoly_mem_hmul_X_sub_C {F : Type*} [KrasnerHyperfield F] {u : F} (hu : u ≠ 0)
    {a : F} {p q : HyperPoly F} (h : p ∈ (X_sub_C a).hmul q) :
    scalePoly u hu p ∈ (X_sub_C a).hmul (scalePoly u hu q) := by
  rcases (mem_hmul_X_sub_C_iff a p q).mp h with ⟨hdeg, h0, hmid, htop⟩
  rw [mem_hmul_X_sub_C_iff]
  refine ⟨hdeg, by dsimp [scalePoly]; rw [h0, mul_left_comm], fun i hi1 hi2 ↦ ?_,
    by dsimp [scalePoly]; rw [htop]⟩
  dsimp [scalePoly] at hi2 ⊢
  rw [mul_left_comm (-a) u (q.coeff i), ← NonUnitalKrasnerHyperring.mul_hadd]
  exact ⟨p.coeff i, hmid i hi1 hi2, rfl⟩

private lemma mult_scalePoly_le {F : Type*} [KrasnerHyperfield F] {u : F} (hu : u ≠ 0)
    (a : F) (p : HyperPoly F) :
    mult a p ≤ mult a (scalePoly u hu p) := by
  induction hn : p.deg generalizing p with
  | zero => have h0 := mult_le_deg a p; omega
  | succ n ih =>
    by_cases ha : (0 : F) ∈ p.eval a
    · obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq ha
      have hqdeg : q.deg = n := by have hd := ((mem_hmul_X_sub_C_iff a p q).mp hq).1; omega
      have hle := succ_mult_le_of_hmul (scalePoly_mem_hmul_X_sub_C hu hq)
      have hih := ih q hqdeg
      omega
    · rw [mult_eq_zero_of_not_mem_eval ha]; exact Nat.zero_le _

private lemma mult_scalePoly {F : Type*} [KrasnerHyperfield F] {u : F} (hu : u ≠ 0)
    (a : F) (p : HyperPoly F) :
    mult a (scalePoly u hu p) = mult a p := by
  refine le_antisymm ?_ (mult_scalePoly_le hu a p)
  have hinv : scalePoly u⁻¹ (inv_ne_zero hu) (scalePoly u hu p) = p :=
    HyperPoly.ext rfl (funext fun i ↦ inv_mul_cancel_left₀ hu (p.coeff i))
  have hle := mult_scalePoly_le (inv_ne_zero hu) a (scalePoly u hu p)
  rwa [hinv] at hle

private lemma exists_unit_complex_norm_add_eq {α β c₁ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hc₁_nn : 0 ≤ c₁) (hlow : |α - β| ≤ c₁) (hhigh : c₁ ≤ α + β) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖(α : ℂ) + (β : ℂ) * u‖ = c₁ := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · refine ⟨1, norm_one, ?_⟩
    rw [sub_zero, abs_of_pos hα] at hlow
    have hc_eq : c₁ = α := by linarith
    simp [Complex.norm_real, Real.norm_of_nonneg hα.le, hc_eq]
  · let x : ℝ := (c₁ ^ 2 - α ^ 2 - β ^ 2) / (2 * α * β)
    have hden : 2 * α * β ≠ 0 := by positivity
    have hx_le : x ^ 2 ≤ 1 := by
      rw [abs_le] at hlow
      have hprod : 0 ≤ (c₁ ^ 2 - (α - β) ^ 2) * ((α + β) ^ 2 - c₁ ^ 2) :=
        mul_nonneg (by nlinarith) (by nlinarith)
      have hid : (2 * α * β) ^ 2 - (c₁ ^ 2 - α ^ 2 - β ^ 2) ^ 2 =
          (c₁ ^ 2 - (α - β) ^ 2) * ((α + β) ^ 2 - c₁ ^ 2) := by ring
      dsimp [x]; rw [div_pow, div_le_one (by positivity)]; linarith
    let y : ℝ := Real.sqrt (1 - x ^ 2)
    have hxy : x ^ 2 + y ^ 2 = 1 := by dsimp [y]; rw [Real.sq_sqrt (by linarith)]; ring
    let u : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    refine ⟨u, by dsimp [u]; rw [Complex.norm_add_mul_I, hxy, Real.sqrt_one], ?_⟩
    have hlin : (α : ℂ) + (β : ℂ) * u =
        ((α + β * x : ℝ) : ℂ) + ((β * y : ℝ) : ℂ) * Complex.I := by
      dsimp [u]; push_cast; ring
    have hsq_sum : (α + β * x) ^ 2 + (β * y) ^ 2 = c₁ ^ 2 := by
      have h2x : 2 * α * β * x = c₁ ^ 2 - α ^ 2 - β ^ 2 := by dsimp [x]; field_simp [hden]
      calc (α + β * x) ^ 2 + (β * y) ^ 2
          = α ^ 2 + 2 * α * β * x + β ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = α ^ 2 + (c₁ ^ 2 - α ^ 2 - β ^ 2) + β ^ 2 * 1 := by rw [h2x, hxy]
        _ = c₁ ^ 2 := by ring
    rw [hlin, Complex.norm_add_mul_I, hsq_sum, Real.sqrt_sq hc₁_nn]

private lemma exists_corresponding_viro_deg_two_mult_one {p_bar : HyperPoly ViroHyperfield}
    (hdeg : p_bar.deg = 2) (hmonic : p_bar.coeff 2 = 1) {a : ViroHyperfield} (ha0 : a ≠ 0)
    (hm1 : mult a p_bar = 1) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar := by
  classical
  have hroot : (0 : ViroHyperfield) ∈ p_bar.eval a := (one_le_mult_iff a p_bar).mp (by omega)
  obtain ⟨q, hq⟩ := (zero_mem_eval_iff_exists_hmul p_bar a).mp hroot
  rcases (mem_hmul_X_sub_C_iff a p_bar q).mp hq with ⟨hpdeg, hc0_eq, hmid, htop⟩
  have hqdeg : q.deg = 1 := by omega
  have hqlead : q.coeff 1 = 1 := (hqdeg ▸ htop).symm.trans hmonic
  let b : ViroHyperfield := q.coeff 0
  have hp0 : p_bar.coeff 0 = a * b := by simpa [b, ViroHyperfield.neg_eq_self] using hc0_eq
  have hc1_mem : p_bar.coeff 1 ∈ HyperAdd.hadd a b := by
    simpa [b, ViroHyperfield.neg_eq_self, hqlead] using hmid 1 le_rfl (by omega)
  have hba : b ≠ a := by
    intro hba_eq
    have hp0_sq : p_bar.coeff 0 = a ^ 2 := by rw [hp0, hba_eq, sq]
    have hc1_le : ((p_bar.coeff 1).val : ℝ) ≤ 2 * (a.val : ℝ) := by
      rw [hba_eq, ViroHyperfield.mem_hadd_iff] at hc1_mem; linarith [hc1_mem.2]
    have hc1_sq : p_bar.coeff 1 ^ 2 ≤ ⟨4⟩ * p_bar.coeff 0 := by
      rw [hp0_sq, ViroHyperfield.le_iff_val_le, ← NNReal.coe_le_coe]
      simp only [ViroHyperfield.val_pow, ViroHyperfield.val_mul, NNReal.coe_pow,
        NNReal.coe_mul, NNReal.coe_ofNat]
      nlinarith [NNReal.coe_nonneg (p_bar.coeff 1).val]
    have hm2 := (mult_eq_two_viro_iff hdeg hmonic a).mpr ⟨hp0_sq, hc1_sq⟩
    omega
  have hα_pos : (0 : ℝ) < a.val :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (fun h ↦ ha0 (ViroHyperfield.ext h)))
  rcases ViroHyperfield.mem_hadd_iff.mp hc1_mem with ⟨hlow, hhigh⟩
  obtain ⟨u, hu_norm, hu_c1⟩ :=
    exists_unit_complex_norm_add_eq hα_pos (NNReal.coe_nonneg b.val)
      (NNReal.coe_nonneg (p_bar.coeff 1).val) hlow hhigh
  let z₁ : ℂ := ((a.val : ℝ) : ℂ)
  let z₂ : ℂ := ((b.val : ℝ) : ℂ) * u
  let P : Polynomial ℂ := (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)
  have hP : P ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero z₁) (Polynomial.X_sub_C_ne_zero z₂)
  have hP_expand : P = Polynomial.X ^ 2 - Polynomial.C (z₁ + z₂) * Polynomial.X +
      Polynomial.C (z₁ * z₂) := by dsimp [P]; simp only [map_add, map_mul]; ring
  have hPdeg : P.natDegree = 2 := by
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₁) (Polynomial.X_sub_C_ne_zero z₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hcorr : IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) := by
    rw [isCorrespondingPoly_iff]
    refine HyperPoly.ext (by simp [hPdeg, hdeg]) (funext fun i ↦ ?_)
    rw [coeff_mapPoly, coeff_ofPoly]
    rcases i with _ | _ | _ | i
    · rw [show P.coeff 0 = z₁ * z₂ by rw [hP_expand]; simp, hp0]
      apply ViroHyperfield.ext; apply NNReal.eq
      rw [val_complexViroHom, ViroHyperfield.val_mul, coe_nnNorm, NNReal.coe_mul]
      dsimp [z₁, z₂]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hu_norm, mul_one,
        Real.norm_of_nonneg (NNReal.coe_nonneg a.val),
        Real.norm_of_nonneg (NNReal.coe_nonneg b.val)]
    · rw [show P.coeff 1 = -(z₁ + z₂) by rw [hP_expand]; simp]
      apply ViroHyperfield.ext; apply NNReal.eq
      rw [val_complexViroHom, coe_nnNorm, norm_neg]; exact hu_c1
    · rw [show P.coeff 2 = 1 by rw [hP_expand]; simp, hmonic]; exact complexViroHom.map_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        p_bar.coeff_eq_zero_of_gt (by omega)]
      exact complexViroHom.map_zero
  have hz₁_hom : complexViroHom ⟨z₁⟩ = a := complexViroHom_ofReal_val a
  have hz₂_hom : complexViroHom ⟨z₂⟩ = b := by
    apply ViroHyperfield.ext; apply NNReal.eq
    rw [val_complexViroHom, coe_nnNorm]; dsimp [z₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg b.val),
      hu_norm, mul_one]
  have hz₂_ne : complexViroHom ⟨z₂⟩ ≠ a := hz₂_hom ▸ hba
  refine ⟨P, hP, hcorr, ?_⟩
  rw [finsum_rootMultiplicity_preimage_eq_card_filter, hm1]
  have hroots : P.roots = {z₁} + {z₂} := by
    rw [show P = (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) from rfl,
      Polynomial.roots_mul hP, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [hroots]; simp [hz₁_hom, hz₂_ne]

private lemma exists_corresponding_viro_deg_two_mult_two {p_bar : HyperPoly ViroHyperfield}
    (hdeg : p_bar.deg = 2) (hmonic : p_bar.coeff 2 = 1) (a : ViroHyperfield)
    (hm2 : mult a p_bar = 2) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar := by
  classical
  let c₁ : ℝ := ((p_bar.coeff 1).val : ℝ)
  let c₀ : ℝ := ((p_bar.coeff 0).val : ℝ)
  rcases (mult_eq_two_viro_iff hdeg hmonic a).mp hm2 with ⟨hc0_eq, hc1_le⟩
  have hc0_val : c₀ = (a.val : ℝ) ^ 2 := by
    simpa only [ViroHyperfield.val_pow, NNReal.coe_pow] using
      congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hc0_eq
  have hc1_sq : c₁ ^ 2 ≤ 4 * c₀ := by
    rw [ViroHyperfield.le_iff_val_le, ← NNReal.coe_le_coe] at hc1_le
    simpa only [ViroHyperfield.val_pow, ViroHyperfield.val_mul, NNReal.coe_pow,
      NNReal.coe_mul, NNReal.coe_ofNat] using hc1_le
  let d : ℝ := Real.sqrt (4 * c₀ - c₁ ^ 2)
  have hd_sq : d ^ 2 = 4 * c₀ - c₁ ^ 2 := Real.sq_sqrt (by linarith)
  let z₁ : ℂ := ((-c₁ / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I
  let z₂ : ℂ := ((-c₁ / 2 : ℝ) : ℂ) + ((-d / 2 : ℝ) : ℂ) * Complex.I
  let q := liftRealHyperPoly p_bar
  let P : Polynomial ℂ := toPoly q
  have hP : P ≠ 0 := toPoly_ne_zero q
  have hcorr : IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) :=
    isCorresponding_liftRealHyperPoly p_bar
  have hfac : P = (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
    have hsum : z₁ + z₂ = -(c₁ : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
    have hprod : z₁ * z₂ = (c₀ : ℂ) := by
      have hcd : c₁ ^ 2 + d ^ 2 = 4 * c₀ := by linarith
      calc z₁ * z₂
          = (((c₁ ^ 2 : ℝ) : ℂ) - ((d ^ 2 : ℝ) : ℂ) * Complex.I ^ 2) / 4 := by
            dsimp [z₁, z₂]; push_cast; ring
        _ = ((c₁ ^ 2 + d ^ 2 : ℝ) : ℂ) / 4 := by rw [Complex.I_sq]; push_cast; ring
        _ = (c₀ : ℂ) := by rw [hcd]; push_cast; ring
    have hquad : P =
        Polynomial.X ^ 2 + Polynomial.C (c₁ : ℂ) * Polynomial.X + Polynomial.C (c₀ : ℂ) := by
      ext i; rw [coeff_toPoly]; rcases i with _ | _ | _ | i
      · simp [q, liftRealHyperPoly, c₀]
      · simp [q, liftRealHyperPoly, c₁]
      · simp [q, liftRealHyperPoly, hmonic, ViroHyperfield.val_one]
      · have hgt := (liftRealHyperPoly p_bar).coeff_eq_zero_of_gt (i := i + 3)
          (by dsimp [liftRealHyperPoly]; omega)
        simp [q, hgt]
    rw [hquad, show (c₁ : ℂ) = -(z₁ + z₂) by rw [hsum, neg_neg], ← hprod]
    simp only [map_neg, map_add, map_mul]; ring
  have hz_hom : ∀ s : ℝ, s ^ 2 = d ^ 2 →
      complexViroHom ⟨((-c₁ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I⟩ = a := fun s hs ↦ by
    apply ViroHyperfield.ext; apply NNReal.eq
    rw [val_complexViroHom, coe_nnNorm, Complex.norm_add_mul_I,
      show (-c₁ / 2) ^ 2 + (s / 2) ^ 2 = (a.val : ℝ) ^ 2 by linarith,
      Real.sqrt_sq (NNReal.coe_nonneg a.val)]
  refine ⟨P, hP, hcorr, ?_⟩
  rw [finsum_rootMultiplicity_preimage_eq_card_filter, hm2]
  have hroots : P.roots = {z₁} + {z₂} := by
    rw [hfac, Polynomial.roots_mul (hfac ▸ hP),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hz₁_hom : complexViroHom ⟨z₁⟩ = a := hz_hom d rfl
  have hz₂_hom : complexViroHom ⟨z₂⟩ = a := hz_hom (-d) (by ring)
  rw [hroots, Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton]
  simp [hz₁_hom, hz₂_hom]

private lemma exists_corresponding_eq_mult_viro_deg_two_monic {p_bar : HyperPoly ViroHyperfield}
    (hdeg : p_bar.deg = 2) (hmonic : p_bar.coeff 2 = 1) (a : ViroHyperfield) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar := by
  classical
  obtain ⟨P_r, hP_r, hcorr_r⟩ := exists_real_corresponding p_bar
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨P_r, hP_r, hcorr_r, ?_⟩
    rw [finsum_rootMultiplicity_preimage_eq_card_filter]
    have hfilt : P_r.roots.filter (fun b : ℂ ↦ complexViroHom ⟨b⟩ = 0) =
        P_r.roots.filter (fun b : ℂ ↦ b = 0) := by
      refine Multiset.filter_congr fun b _ ↦ ?_
      rw [complexViroHom.map_eq_zero_iff]
      exact ⟨fun h ↦ congrArg DiscreteHyper.val h, fun h ↦ DiscreteHyper.ext h⟩
    have hcard_zero : (P_r.roots.filter (fun b : ℂ ↦ b = 0)).card = P_r.rootMultiplicity 0 := by
      have hcnt : P_r.roots.count 0 = (P_r.roots.filter (fun b : ℂ ↦ 0 = b)).card :=
        Multiset.count_eq_card_filter_eq P_r.roots 0
      have hfl : P_r.roots.filter (fun b : ℂ ↦ b = 0) = P_r.roots.filter (fun b : ℂ ↦ 0 = b) :=
        Multiset.filter_congr fun _ _ ↦ eq_comm
      rw [hfl, ← hcnt, Polynomial.count_roots]
    rw [hfilt, hcard_zero, ← mult_ofPoly_eq_rootMultiplicity P_r hP_r 0]
    have hmz := mult_zero_mapPoly complexViroHom (ofPoly P_r hP_r)
    rw [(isCorrespondingPoly_iff _ _ _).mp hcorr_r] at hmz
    exact hmz.symm
  · have hm_le : mult a p_bar ≤ 2 := hdeg ▸ mult_le_deg a p_bar
    have hcases : mult a p_bar = 0 ∨ mult a p_bar = 1 ∨ mult a p_bar = 2 := by omega
    rcases hcases with hm0 | hm1 | hm2
    · refine ⟨P_r, hP_r, hcorr_r, ?_⟩
      have hle := sum_rootMultiplicity_le_mult_mapPoly complexViroHom hP_r hcorr_r a
      omega
    · exact exists_corresponding_viro_deg_two_mult_one hdeg hmonic ha0 hm1
    · exact exists_corresponding_viro_deg_two_mult_two hdeg hmonic a hm2

/-- Sharpness of the multiplicity inequality under `complexViroHom : ℂ → 𝕍` in degree `2`: for
every degree-`2` polynomial `p_bar` over `𝕍` and every `a : 𝕍`, there exists a nonzero complex
polynomial `P ∈ ℂ[X]` corresponding to `p_bar` whose root multiplicities over the fiber
`{b ∈ ℂ | |b| = a}` sum to `mult a p_bar`. -/
theorem exists_corresponding_eq_mult_viro_deg_two {p_bar : HyperPoly ViroHyperfield}
    (hdeg : p_bar.deg = 2) (a : ViroHyperfield) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) ∧
      (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = a}, P.rootMultiplicity b) = mult a p_bar := by
  classical
  let c₂ : ViroHyperfield := p_bar.coeff 2
  have hc₂ : c₂ ≠ 0 := by dsimp [c₂]; rw [← hdeg]; exact p_bar.leading_ne_zero
  let p₀ := scalePoly c₂⁻¹ (inv_ne_zero hc₂) p_bar
  obtain ⟨P₀, hP₀, hcorr₀, hsum₀⟩ :=
    exists_corresponding_eq_mult_viro_deg_two_monic (p_bar := p₀) hdeg (inv_mul_cancel₀ hc₂) a
  let γ : ℂ := ((c₂.val : ℝ) : ℂ)
  have hγ : γ ≠ 0 := Complex.ofReal_ne_zero.mpr
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (fun h ↦ hc₂ (ViroHyperfield.ext h)))).ne'
  let P : Polynomial ℂ := Polynomial.C γ * P₀
  have hP : P ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hγ) hP₀
  refine ⟨P, hP, ?_, ?_⟩
  · rw [isCorrespondingPoly_iff] at hcorr₀ ⊢
    have hdeg_P : ((ofPoly P hP).mapPoly complexViroHom).deg = p_bar.deg := by
      have hd := congrArg HyperPoly.deg hcorr₀
      rw [deg_mapPoly, deg_ofPoly] at hd ⊢
      rw [show P = Polynomial.C γ * P₀ from rfl, Polynomial.natDegree_C_mul hγ, hd]
      rfl
    refine HyperPoly.ext hdeg_P (funext fun i ↦ ?_)
    rw [coeff_mapPoly, coeff_ofPoly]
    have hmul_disc : (⟨P.coeff i⟩ : DiscreteHyper ℂ) = ⟨γ⟩ * ⟨P₀.coeff i⟩ :=
      DiscreteHyper.ext (by simp [P])
    have hhom_P₀ : complexViroHom ⟨P₀.coeff i⟩ = p₀.coeff i := by
      simpa [coeff_mapPoly, coeff_ofPoly] using
        congrArg (fun q : HyperPoly ViroHyperfield ↦ q.coeff i) hcorr₀
    rw [hmul_disc, complexViroHom.map_mul, complexViroHom_ofReal_val c₂, hhom_P₀]
    exact mul_inv_cancel_left₀ hc₂ (p_bar.coeff i)
  · rw [finsum_rootMultiplicity_preimage_eq_card_filter, Polynomial.roots_C_mul P₀ hγ,
      ← finsum_rootMultiplicity_preimage_eq_card_filter, hsum₀,
      mult_scalePoly (inv_ne_zero hc₂) a p_bar]

/-! ### 3. Failure of Sharpness in Degree `3` (Example 2.2.4) -/

private lemma exists_monicCubicViro (c₀ c₁ c₂ : ViroHyperfield) :
    ∃ p : HyperPoly ViroHyperfield,
      p.deg = 3 ∧ p.coeff 3 = 1 ∧ p.coeff 2 = c₂ ∧ p.coeff 1 = c₁ ∧ p.coeff 0 = c₀ := by
  let c : Fin 4 → ViroHyperfield := ![c₀, c₁, c₂, 1]
  have hc : c (Fin.last 3) ≠ 0 := one_ne_zero
  refine ⟨ofFn 3 c hc, rfl, ?_, ?_, ?_, ?_⟩ <;>
    (rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl)

private lemma mult_eq_three_monic_cubic_viro {p : HyperPoly ViroHyperfield}
    (hdeg : p.deg = 3) (hc3 : p.coeff 3 = 1) (a : ViroHyperfield)
    (hc0 : p.coeff 0 = a ^ 3)
    (hc1 : ((p.coeff 1).val : ℝ) ≤ 2 * (a.val : ℝ) ^ 2)
    (hc2 : ((p.coeff 2).val : ℝ) ≤ 2 * (a.val : ℝ)) :
    mult a p = 3 := by
  let cq : Fin 3 → ViroHyperfield := ![a ^ 2, a, 1]
  have hcq : cq (Fin.last 2) ≠ 0 := one_ne_zero
  let q := ofFn 2 cq hcq
  have hq0 : q.coeff 0 = a ^ 2 := by dsimp [q]; rw [coeff_ofFn_of_le 2 cq hcq (by omega)]; rfl
  have hq1 : q.coeff 1 = a := by dsimp [q]; rw [coeff_ofFn_of_le 2 cq hcq (by omega)]; rfl
  have hq2 : q.coeff 2 = 1 := by dsimp [q]; rw [coeff_ofFn_of_le 2 cq hcq (by omega)]; rfl
  have hmult_q : mult a q = 2 := by
    rw [mult_eq_two_viro_iff rfl hq2]
    refine ⟨hq0, ?_⟩
    rw [hq1, hq0, ViroHyperfield.le_iff_val_le, ← NNReal.coe_le_coe]
    simp only [ViroHyperfield.val_pow, ViroHyperfield.val_mul, NNReal.coe_pow, NNReal.coe_mul,
      NNReal.coe_ofNat]
    nlinarith [NNReal.coe_nonneg a.val]
  have hp_mem : p ∈ (X_sub_C a).hmul q := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp [q, hdeg], ?_, fun i hi1 hi2 ↦ ?_,
      by change p.coeff 3 = q.coeff 2; rw [hc3, hq2]⟩
    · rw [hc0, ViroHyperfield.neg_eq_self, hq0, pow_succ' a 2]
    · rcases (by simp [q] at hi2; omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [ViroHyperfield.neg_eq_self, Nat.sub_self, hq1, hq0, ← sq, ViroHyperfield.mem_hadd_iff,
          sub_self, abs_zero, ViroHyperfield.val_pow, NNReal.coe_pow]
        exact ⟨NNReal.coe_nonneg (p.coeff 1).val, by linarith⟩
      · rw [ViroHyperfield.neg_eq_self, hq2, hq1, mul_one, ViroHyperfield.mem_hadd_iff,
          sub_self, abs_zero]
        exact ⟨NNReal.coe_nonneg (p.coeff 2).val, by linarith⟩
  have hge := succ_mult_le_of_hmul hp_mem
  have hle : mult a p ≤ 3 := hdeg ▸ mult_le_deg a p
  omega

/-- Non-sharpness of the multiplicity inequality under `complexViroHom : ℂ → 𝕍` in degree `3`:
the polynomial `p_bar(T) = T^3 + (8/5) T^2 + 64/125` over `𝕍` satisfies
`mult (4/5) p_bar = 3`, whereas every corresponding polynomial `P ∈ ℂ[X]` has `2` roots inside
the open unit disk `{|z| < 1}`, `1` root in `{|z| > 1}`, and at most `2` roots (counted with
multiplicity) of modulus `4/5`. -/
theorem example_2_2_4 :
    ∃ p_bar : HyperPoly ViroHyperfield,
      p_bar.deg = 3 ∧ p_bar.coeff 3 = 1 ∧ p_bar.coeff 2 = ⟨8 / 5⟩ ∧
      p_bar.coeff 1 = 0 ∧ p_bar.coeff 0 = ⟨64 / 125⟩ ∧
      mult (⟨4 / 5⟩ : ViroHyperfield) p_bar = 3 ∧
      (∃ (P : Polynomial ℂ) (hP : P ≠ 0),
        IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP)) ∧
      ∀ (P : Polynomial ℂ) (hP : P ≠ 0),
        IsCorrespondingPoly complexViroHom p_bar (ofPoly P hP) →
          (P.roots.filter (fun z ↦ ‖z‖ < 1)).card = 2 ∧
          (P.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 ∧
          (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = ⟨4 / 5⟩}, P.rootMultiplicity b) ≤ 2 := by
  classical
  obtain ⟨p_bar, hpdeg, hc3, hc2, hc1, hc0⟩ :=
    exists_monicCubicViro ⟨64 / 125⟩ 0 ⟨8 / 5⟩
  have hmult_p : mult (⟨4 / 5⟩ : ViroHyperfield) p_bar = 3 := by
    refine mult_eq_three_monic_cubic_viro hpdeg hc3 ⟨4 / 5⟩ ?_ ?_ ?_
    · apply ViroHyperfield.ext; apply NNReal.eq
      rw [hc0, ViroHyperfield.val_pow]
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · rw [hc1, ViroHyperfield.val_zero]
      simp only [NNReal.coe_zero, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · rw [hc2]; simp only [NNReal.coe_div, NNReal.coe_ofNat]; norm_num
  refine ⟨p_bar, hpdeg, hc3, hc2, hc1, hc0, hmult_p, exists_real_corresponding p_bar,
    fun P hP hcorr ↦ ?_⟩
  rw [isCorrespondingPoly_iff] at hcorr
  have hP_deg : P.natDegree = 3 := by
    have hd := congrArg HyperPoly.deg hcorr
    rwa [deg_mapPoly, deg_ofPoly, hpdeg] at hd
  have hP_vanish : ∀ j > 3, P.coeff j = 0 :=
    fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hj)
  have hnorm_coeff : ∀ j : ℕ, ‖P.coeff j‖ = ((p_bar.coeff j).val : ℝ) := fun j ↦ by
    simpa [coeff_mapPoly, coeff_ofPoly, val_complexViroHom] using
      congrArg (fun q : HyperPoly ViroHyperfield ↦ ((q.coeff j).val : ℝ)) hcorr
  have hdom : ∑ j ∈ (Finset.range 4).erase 2, ‖P.coeff j‖ * (1 : ℝ) ^ j <
      ‖P.coeff 2‖ * (1 : ℝ) ^ 2 := by
    have herase : (Finset.range 4).erase 2 = {0, 1, 3} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, zero_ne_one,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      one_pow, mul_one, hnorm_coeff, hc0, hc1, hc2, hc3, ViroHyperfield.val_zero,
      ViroHyperfield.val_one, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_zero, NNReal.coe_one]
    norm_num
  have hlt1 : (P.roots.filter (fun z ↦ ‖z‖ < 1)).card = 2 :=
    Polynomial.card_roots_lt_eq_of_pellet hP_vanish (by omega) zero_lt_one hdom
  have hgt1 : (P.roots.filter (fun z ↦ 1 < ‖z‖)).card = 1 := by
    have htotal : P.roots.card = 3 := by rw [IsAlgClosed.card_roots_eq_natDegree, hP_deg]
    have hcongr : P.roots.filter (fun z ↦ 1 < ‖z‖) = P.roots.filter (fun z ↦ ¬ ‖z‖ < 1) := by
      refine Multiset.filter_congr fun z hz ↦ ⟨fun hgt ↦ by linarith, fun hnot ↦ ?_⟩
      have hev : P.eval z = 0 := (Polynomial.mem_roots hP).mp hz
      have hne1 : ‖z‖ ≠ 1 := fun h1 ↦
        Polynomial.eval_ne_zero_of_pellet hP_vanish (by omega) hdom h1 hev
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · exact absurd h hnot
      · exact absurd h hne1
      · exact h
    have hpart := congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ < 1) P.roots)
    rw [Multiset.card_add, hlt1, htotal] at hpart
    rw [hcongr]; omega
  have hsum_le :
      (∑ᶠ b ∈ {b : ℂ | complexViroHom ⟨b⟩ = ⟨4 / 5⟩}, P.rootMultiplicity b) ≤ 2 := by
    rw [finsum_rootMultiplicity_preimage_eq_card_filter]
    have hsub : P.roots.filter (fun b : ℂ ↦ complexViroHom ⟨b⟩ = ⟨4 / 5⟩) ≤
        P.roots.filter (fun z : ℂ ↦ ‖z‖ < 1) := by
      rw [Multiset.le_iff_count]; intro b
      by_cases hb : complexViroHom ⟨b⟩ = ⟨4 / 5⟩
      · have hbn : ‖b‖ < 1 := by
          have hv := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hb
          simp only [val_complexViroHom, coe_nnNorm, NNReal.coe_div, NNReal.coe_ofNat] at hv
          linarith
        rw [Multiset.count_filter_of_pos (p := fun x : ℂ ↦ complexViroHom ⟨x⟩ = ⟨4 / 5⟩) hb,
          Multiset.count_filter_of_pos (p := fun z : ℂ ↦ ‖z‖ < 1) hbn]
      · rw [Multiset.count_filter_of_neg (p := fun x : ℂ ↦ complexViroHom ⟨x⟩ = ⟨4 / 5⟩) hb]
        exact Nat.zero_le _
    exact (Multiset.card_le_card hsub).trans hlt1.le
  exact ⟨hlt1, hgt1, hsum_le⟩

/-! ### 4. Coefficient-Dominance Multiplicity Bounds over `𝕍` (Props 2.2.6–2.2.8 & Ex 2.2.9) -/

private lemma exists_perm_cons {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l' : List α, l.Perm (a :: l') := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hxs
    · exact ⟨xs, List.Perm.refl _⟩
    · obtain ⟨l', hl'⟩ := ih hxs
      exact ⟨x :: l', (List.Perm.cons x hl').trans (List.Perm.swap a x l')⟩

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma not_zero_mem_eval_viro_of_gt {p : HyperPoly ViroHyperfield} {a : ViroHyperfield}
    {m : ℕ} (hm : m ≤ p.deg)
    (hdom : ∑ j ∈ (Finset.range (p.deg + 1)).erase m, ((p.coeff j * a ^ j).val : ℝ) <
      ((p.coeff m * a ^ m).val : ℝ)) :
    (0 : ViroHyperfield) ∉ p.eval a := by
  intro hroot
  rw [eval_eq_haddList_range] at hroot
  let term : ℕ → ViroHyperfield := fun j ↦ p.coeff j * a ^ j
  let valTerm : ℕ → ℝ := fun j ↦ ((term j).val : ℝ)
  obtain ⟨l', hl'⟩ := exists_perm_cons (List.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hroot' : (0 : ViroHyperfield) ∈ haddList (term m :: l'.map term) :=
    (haddList_perm (hl'.map term)) ▸ hroot
  have hle : valTerm m ≤ (l'.map valTerm).sum := by
    have hv := ViroHyperfield.val_le_sum_of_zero_mem_haddList_cons hroot'
    rwa [List.map_map] at hv
  have hsum_perm : ((List.range (p.deg + 1)).map valTerm).sum =
      valTerm m + (l'.map valTerm).sum := by
    simpa [List.map_cons, List.sum_cons] using (hl'.map valTerm).sum_eq
  have hsum_finset : ((List.range (p.deg + 1)).map valTerm).sum =
      valTerm m + ∑ j ∈ (Finset.range (p.deg + 1)).erase m, valTerm j := by
    rw [list_sum_map_range,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
  linarith

/-- For a monic polynomial `p` over `𝕍` and `1 ≤ k ≤ p.deg`, if the `(p.deg - k)`-th coefficient
strictly exceeds `1` plus the sum of all other non-leading coefficients, then `1` is not a root
of `p`. -/
theorem one_not_mem_roots_viro_of_dominant_coeff {p : HyperPoly ViroHyperfield}
    (hmonic : p.coeff p.deg = 1) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ p.deg)
    (hdom : 1 + ∑ j ∈ (Finset.range p.deg).erase (p.deg - k), ((p.coeff j).val : ℝ) <
      ((p.coeff (p.deg - k)).val : ℝ)) :
    (0 : ViroHyperfield) ∉ p.eval 1 := by
  let m := p.deg - k
  have hm_lt : m < p.deg := by omega
  refine not_zero_mem_eval_viro_of_gt hm_lt.le ?_
  have herase : (Finset.range (p.deg + 1)).erase m =
      insert p.deg ((Finset.range p.deg).erase m) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
  rw [herase, Finset.sum_insert]
  · simpa only [one_pow, mul_one, hmonic, ViroHyperfield.val_one, NNReal.coe_one] using hdom
  · simp only [Finset.mem_erase, Finset.mem_range]; omega

/-- For a monic polynomial `p` over `𝕍` of degree `p.deg ≥ 1`, if the subleading coefficient
`c_{n-1}` strictly exceeds `1 + ∑_{i < n-1} c_i`, then every element `a ≥ 1` in `𝕍` has root
multiplicity strictly less than `2`. -/
theorem mult_lt_two_viro_of_dominant_subleading {p : HyperPoly ViroHyperfield}
    (hmonic : p.coeff p.deg = 1) (hdeg : 1 ≤ p.deg)
    (hdom : 1 + ∑ i ∈ Finset.range (p.deg - 1), ((p.coeff i).val : ℝ) <
      ((p.coeff (p.deg - 1)).val : ℝ))
    {a : ViroHyperfield} (ha : 1 ≤ a) :
    mult a p < 2 := by
  rcases eq_or_lt_of_le hdeg with hp1 | hp2
  · have hle := mult_le_deg a p; omega
  · rcases eq_or_lt_of_le ha with rfl | ha_gt1
    · have hnot1 : (0 : ViroHyperfield) ∉ p.eval 1 := by
        refine one_not_mem_roots_viro_of_dominant_coeff hmonic le_rfl hdeg ?_
        have herase : (Finset.range p.deg).erase (p.deg - 1) = Finset.range (p.deg - 1) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rwa [herase]
      rw [mult_eq_zero_of_not_mem_eval hnot1]; omega
    · by_contra hge2
      push Not at hge2
      have hroot_p : (0 : ViroHyperfield) ∈ p.eval a := (one_le_mult_iff a p).mp (by omega)
      obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot_p
      have hroot_q : (0 : ViroHyperfield) ∈ q.eval a := (one_le_mult_iff a q).mp (by omega)
      obtain ⟨m, hm_deg⟩ : ∃ m : ℕ, p.deg = m + 2 := ⟨p.deg - 2, by omega⟩
      rcases (mem_hmul_X_sub_C_iff a p q).mp hq with ⟨hpq_deg, hc0_eq, hmid, htop⟩
      have hq_deg : q.deg = m + 1 := by omega
      have hq_monic : q.coeff (m + 1) = 1 := (hq_deg ▸ htop).symm.trans (hm_deg ▸ hmonic)
      let c : ℕ → ℝ := fun i ↦ ((p.coeff i).val : ℝ)
      let d : ℕ → ℝ := fun i ↦ ((q.coeff i).val : ℝ)
      let α : ℝ := (a.val : ℝ)
      have hα_gt1 : 1 < α := by
        exact_mod_cast (ViroHyperfield.lt_iff_val_lt.mp ha_gt1 : (1 : ViroHyperfield).val < a.val)
      have hc0 : c 0 = α * d 0 := by
        simpa only [ViroHyperfield.neg_eq_self, ViroHyperfield.val_mul, NNReal.coe_mul] using
          congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hc0_eq
      have hcm1 : c (m + 1) ≤ α + d m := by
        have hm1 := hmid (m + 1) (by omega) (by omega)
        rw [ViroHyperfield.neg_eq_self, hq_monic, mul_one, Nat.add_sub_cancel,
          ViroHyperfield.mem_hadd_iff] at hm1
        exact hm1.2
      have hstep : ∀ j < m, α * d (j + 1) - d j ≤ c (j + 1) := fun j hj ↦ by
        have hmj := hmid (j + 1) (by omega) (by omega)
        rw [ViroHyperfield.neg_eq_self, Nat.add_sub_cancel, ViroHyperfield.mem_hadd_iff,
          ViroHyperfield.val_mul, NNReal.coe_mul] at hmj
        exact (le_abs_self _).trans hmj.1
      have htel : ∀ k ≤ m, d k + (α - 1) * ∑ j ∈ Finset.range (k + 1), d j ≤
          ∑ i ∈ Finset.range (k + 1), c i := fun k hk ↦ by
        induction k with
        | zero =>
          rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton, hc0]
          linarith
        | succ k ih =>
          rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1)]
          have hdist : (α - 1) * (∑ j ∈ Finset.range (k + 1), d j + d (k + 1)) =
              (α - 1) * ∑ j ∈ Finset.range (k + 1), d j + α * d (k + 1) - d (k + 1) := by ring
          linarith [ih (by omega), hstep k (by omega)]
      have hdom' : 1 + ∑ i ∈ Finset.range (m + 1), c i < c (m + 1) := by
        simpa only [show p.deg - 1 = m + 1 by omega] using hdom
      have hsum_d_lt1 : ∑ j ∈ Finset.range (m + 1), d j < 1 :=
        lt_of_mul_lt_mul_left (a := α - 1) (by linarith [htel m le_rfl]) (by linarith)
      refine not_zero_mem_eval_viro_of_gt (m := q.deg) le_rfl ?_ hroot_q
      have herase : (Finset.range (q.deg + 1)).erase q.deg = Finset.range (m + 1) := by
        rw [hq_deg]; ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [herase, show ((q.coeff q.deg * a ^ q.deg).val : ℝ) = α ^ (m + 1) by
        rw [hq_deg, hq_monic, one_mul, ViroHyperfield.val_pow, NNReal.coe_pow]]
      have hterm_le : ∀ j ∈ Finset.range (m + 1),
          ((q.coeff j * a ^ j).val : ℝ) ≤ d j * α ^ (m + 1) := fun j hj ↦ by
        rw [ViroHyperfield.val_mul, ViroHyperfield.val_pow, NNReal.coe_mul, NNReal.coe_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hα_gt1.le (Nat.le_of_lt (Finset.mem_range.mp hj)))
          (NNReal.coe_nonneg (q.coeff j).val)
      calc ∑ j ∈ Finset.range (m + 1), ((q.coeff j * a ^ j).val : ℝ)
          ≤ ∑ j ∈ Finset.range (m + 1), d j * α ^ (m + 1) := Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range (m + 1), d j) * α ^ (m + 1) := (Finset.sum_mul _ _ _).symm
        _ < 1 * α ^ (m + 1) :=
            mul_lt_mul_of_pos_right hsum_d_lt1 (pow_pos (by linarith) (m + 1))
        _ = α ^ (m + 1) := one_mul _

/-- For a monic polynomial `p` over `𝕍` of degree `p.deg ≥ 2`, if the subleading coefficient
`c_{n-1}` strictly exceeds `1 + ∑_{i < n-1} c_i`, then `p` has no root in `{0} ∪ [1, +∞)` of
multiplicity `p.deg`. -/
theorem mult_ne_deg_viro_of_dominant_subleading {p : HyperPoly ViroHyperfield}
    (hmonic : p.coeff p.deg = 1) (hdeg : 2 ≤ p.deg)
    (hdom : 1 + ∑ i ∈ Finset.range (p.deg - 1), ((p.coeff i).val : ℝ) <
      ((p.coeff (p.deg - 1)).val : ℝ))
    {a : ViroHyperfield} (ha : a = 0 ∨ 1 ≤ a) :
    mult a p ≠ p.deg := by
  classical
  rcases ha with rfl | ha1
  · have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (p.deg - 1), ((p.coeff i).val : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ NNReal.coe_nonneg (p.coeff i).val
    have hsub_ne : p.coeff (p.deg - 1) ≠ 0 := fun h0 ↦ by
      rw [h0, ViroHyperfield.val_zero, NNReal.coe_zero] at hdom; linarith
    have hex : ∃ i : ℕ, p.coeff i ≠ 0 := ⟨p.deg - 1, hsub_ne⟩
    let k := Nat.find hex
    have hk_ne : p.coeff k ≠ 0 := Nat.find_spec hex
    have hk_low : ∀ j < k, p.coeff j = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
    have hk_le : k ≤ p.deg - 1 := Nat.find_min' hex hsub_ne
    rw [mult_zero_eq_of_trailing_coeff p hk_low hk_ne]; omega
  · have hlt2 := mult_lt_two_viro_of_dominant_subleading hmonic (by omega) hdom ha1; omega

/-- Failure of the subleading-dominance bound when `c_{n-2}` dominates instead of `c_{n-1}`:
the polynomial `p(T) = T^3 + (51/10) T + 512/125` over `𝕍` satisfies `1 + c_2 + c_0 < c_1`
yet `mult (8/5) p = 3` at `8/5 ≥ 1`. -/
theorem example_2_2_9 :
    ∃ p : HyperPoly ViroHyperfield,
      p.deg = 3 ∧ p.coeff 3 = 1 ∧ p.coeff 2 = 0 ∧
      p.coeff 1 = ⟨51 / 10⟩ ∧ p.coeff 0 = ⟨512 / 125⟩ ∧
      1 + ((p.coeff 2).val : ℝ) + ((p.coeff 0).val : ℝ) < ((p.coeff 1).val : ℝ) ∧
      mult (⟨8 / 5⟩ : ViroHyperfield) p = 3 := by
  obtain ⟨p, hpdeg, hc3, hc2, hc1, hc0⟩ := exists_monicCubicViro ⟨512 / 125⟩ ⟨51 / 10⟩ 0
  have hmult_p : mult (⟨8 / 5⟩ : ViroHyperfield) p = 3 := by
    refine mult_eq_three_monic_cubic_viro hpdeg hc3 ⟨8 / 5⟩ ?_ ?_ ?_
    · apply ViroHyperfield.ext; apply NNReal.eq; rw [hc0, ViroHyperfield.val_pow]
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · rw [hc1]; simp only [NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · rw [hc2, ViroHyperfield.val_zero]
      simp only [NNReal.coe_zero, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
  have hdom : 1 + ((p.coeff 2).val : ℝ) + ((p.coeff 0).val : ℝ) < ((p.coeff 1).val : ℝ) := by
    rw [hc2, hc0, hc1, ViroHyperfield.val_zero]
    simp only [NNReal.coe_zero, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
  exact ⟨p, hpdeg, hc3, hc2, hc1, hc0, hdom, hmult_p⟩

end HyperPoly

end Papers.arxiv_2010_09492
