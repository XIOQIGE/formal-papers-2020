module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Hyde, "Euler characteristic of the
   space of real multivariate irreducible polynomials", Proc. Amer. Math. Soc. (2022-03-07),
   arXiv:2011.05572v1, https://arxiv.org/abs/2011.05572, https://doi.org/10.1090/proc/15849.
   Original paper copyright (c) 2020 Trevor Hyde, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Singular.CompactSupport.Semialgebraic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2011_05572.PolySpace

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Univariate Real Irreducible Polynomials (Example 1.3)

This module formalizes **Example 1.3** (`main.tex`, lines 137–149) of
Trevor Hyde, *Euler characteristic of the space of real multivariate irreducible polynomials*
(`arXiv:2011.05572v1`):

* `irrOneOneRealHomeomorph`: explicit cell homeomorphism `Irr 1 1 ℝ ≃ₜ ℝ` identifying monic
  degree-`1` real polynomials `{x + a : a ∈ ℝ}` with `ℝ`.
* `irrTwoOneRealHomeomorph`: explicit cell homeomorphism `Irr 2 1 ℝ ≃ₜ (Fin 2 → ℝ)` identifying
  monic irreducible quadratic real polynomials `{x^2 + b x + c : b^2 < 4c}` with `ℝ^2`.
* `irr_gt_two_one_real_eq_empty`: vanishing `Irr d 1 ℝ = ∅` for all `d > 2`, via the fundamental
  theorem of algebra over `ℂ` (`Irreducible.natDegree_le_two`).
* `compactSupportEulerChar_irr_one_var_real`: explicit computation
  `χ_c(Irr d 1 ℝ) = -1` for `d = 1`, `1` for `d = 2`, and `0` otherwise.
-/

public section

open PaperLib

namespace Papers.arxiv_2011_05572

/-! ### 1. Univariate polynomial equivalence and degree `> 2` vanishing -/

private theorem totalDegree_eq_natDegree_uniqueAlgEquiv (f : MvPolynomial (Fin 1) ℝ) :
    f.totalDegree = (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f).natDegree := by
  let p : Polynomial ℝ := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f
  apply le_antisymm
  · refine Finset.sup_le fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff] at hm
    have hm' : f.coeff (Finsupp.single (0 : Fin 1) (m 0)) ≠ 0 := by
      have heq : Finsupp.single (0 : Fin 1) (m 0) = m := by
        ext
        simp
      rwa [heq]
    have hpcoeff : p.coeff (m 0) ≠ 0 := by
      dsimp only [p]
      rw [MvPolynomial.coeff_uniqueAlgEquiv]
      exact hm'
    have hsum : m.sum (fun _ k ↦ k) = m 0 := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      simp
    rw [hsum]
    exact Polynomial.le_natDegree_of_ne_zero hpcoeff
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    refine MvPolynomial.notMem_support_iff.mp fun hmem ↦ ?_
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : (Finsupp.single (default : Fin 1) k).sum (fun _ r ↦ r) = k :=
      Finsupp.sum_single_index rfl
    omega

private theorem uniqueAlgEquiv_irreducible_iff (f : MvPolynomial (Fin 1) ℝ) :
    Irreducible (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f) ↔ Irreducible f :=
  MulEquiv.irreducible_iff (f := (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toMulEquiv)

private theorem mk_mem_irr_one_var_iff {d : ℕ} {f : MvPolyLe d 1 ℝ} (hf : f ≠ 0) :
    Projectivization.mk ℝ f hf ∈ Irr d 1 ℝ ↔
      (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f.1).natDegree = d ∧
        Irreducible (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f.1) := by
  rw [mk_mem_irr_iff, totalDegree_eq_natDegree_uniqueAlgEquiv, uniqueAlgEquiv_irreducible_iff]

/-- Every univariate real polynomial of degree `d > 2` is reducible over `ℝ`, so `Irr d 1 ℝ = ∅`. -/
theorem irr_gt_two_one_real_eq_empty {d : ℕ} (hd : 2 < d) :
    Irr d 1 ℝ = ∅ := by
  ext p
  simp only [mem_irr_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hdeg hirr
  have hirr' : Irreducible (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.rep.1) :=
    (uniqueAlgEquiv_irreducible_iff p.rep.1).mpr hirr
  have hle : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.rep.1).natDegree ≤ 2 :=
    hirr'.natDegree_le_two
  rw [← totalDegree_eq_natDegree_uniqueAlgEquiv, hdeg] at hle
  omega

/-! ### 2. Degree `1` univariate cell `Irr 1 1 ℝ ≃ₜ ℝ` -/

private theorem uniqueAlgEquiv_monicLinear (a : ℝ) :
    MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) (MvPolynomial.C a + MvPolynomial.X 0) =
      Polynomial.C a + Polynomial.X := by
  have hC : (MvPolynomial.C a : MvPolynomial (Fin 1) ℝ) =
      algebraMap ℝ (MvPolynomial (Fin 1) ℝ) a := rfl
  have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  rw [map_add, hC, AlgEquiv.commutes, hX, MvPolynomial.uniqueAlgEquiv_monomial]
  simp [Polynomial.algebraMap_eq, Polynomial.monomial_one_one_eq_X]

private theorem monicLinear_natDegree (a : ℝ) :
    (Polynomial.C a + Polynomial.X : Polynomial ℝ).natDegree = 1 := by
  rw [add_comm]
  exact Polynomial.natDegree_X_add_C a

/-- The monic degree-`1` polynomial `a + x` in `MvPolyLe 1 1 ℝ`. -/
noncomputable def monicLinearMvPoly (a : ℝ) : MvPolyLe 1 1 ℝ :=
  ⟨MvPolynomial.C a + MvPolynomial.X 0, by
    rw [mem_mvPolyLe_iff, totalDegree_eq_natDegree_uniqueAlgEquiv, uniqueAlgEquiv_monicLinear,
      monicLinear_natDegree]⟩

theorem monicLinearMvPoly_ne_zero (a : ℝ) : monicLinearMvPoly a ≠ 0 := by
  intro h0
  have h1 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) (monicLinearMvPoly a).1 = 0 := by
    have hval : (monicLinearMvPoly a).1 = 0 := congrArg Subtype.val h0
    rw [hval, map_zero]
  rw [monicLinearMvPoly, uniqueAlgEquiv_monicLinear] at h1
  have hdeg : (Polynomial.C a + Polynomial.X : Polynomial ℝ).natDegree = 0 := by
    rw [h1, Polynomial.natDegree_zero]
  rw [monicLinear_natDegree] at hdeg
  omega

private theorem mk_monicLinearMvPoly_mem_irr (a : ℝ) :
    Projectivization.mk ℝ (monicLinearMvPoly a) (monicLinearMvPoly_ne_zero a) ∈ Irr 1 1 ℝ := by
  rw [mk_mem_irr_one_var_iff]
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) (MvPolynomial.C a + MvPolynomial.X 0)).natDegree =
      1 ∧ Irreducible (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) (MvPolynomial.C a + MvPolynomial.X 0))
  rw [uniqueAlgEquiv_monicLinear, monicLinear_natDegree]
  refine ⟨rfl, Polynomial.irreducible_of_degree_eq_one ?_⟩
  rw [add_comm]
  exact Polynomial.degree_X_add_C a

private theorem poly_eq_C_add_C_mul_X_of_natDegree_le_one {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hgt : p.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private theorem coeff_one_ne_zero_of_mem_irr_one {f : MvPolyLe 1 1 ℝ} {hf : f ≠ 0}
    (hmem : Projectivization.mk ℝ f hf ∈ Irr 1 1 ℝ) :
    f.1.coeff (Finsupp.single 0 1) ≠ 0 := by
  rw [mk_mem_irr_one_var_iff] at hmem
  intro h0
  let p := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f.1
  have hp1 : p.coeff 1 = 0 := by
    dsimp only [p]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    exact h0
  have hple : p.natDegree ≤ 1 := by
    rw [← totalDegree_eq_natDegree_uniqueAlgEquiv]
    exact f.2
  have hpC : p = Polynomial.C (p.coeff 0) := by
    calc
      p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X :=
          poly_eq_C_add_C_mul_X_of_natDegree_le_one hple
      _ = Polynomial.C (p.coeff 0) := by
          rw [hp1, Polynomial.C_0, zero_mul, add_zero]
  have hdeg0 : p.natDegree = 0 := by
    rw [hpC, Polynomial.natDegree_C]
  exact absurd (hmem.1.symm.trans hdeg0) (by decide)

private theorem coeff_linear_ratio_eq_of_mk_eq {f g : MvPolyLe 1 1 ℝ} {hf : f ≠ 0} {hg : g ≠ 0}
    (heq : Projectivization.mk ℝ f hf = Projectivization.mk ℝ g hg) :
    f.1.coeff 0 / f.1.coeff (Finsupp.single 0 1) =
      g.1.coeff 0 / g.1.coeff (Finsupp.single 0 1) := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℝ f g hf hg).mp heq
  have hval : (u : ℝ) • g.1 = f.1 := congrArg Subtype.val hu
  rw [← hval]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ u.ne_zero

private noncomputable def irrOneOneToReal (p : Irr 1 1 ℝ) : ℝ :=
  p.1.rep.1.coeff 0 / p.1.rep.1.coeff (Finsupp.single 0 1)

private theorem irrOneOneToReal_mk {f : MvPolyLe 1 1 ℝ} {hf : f ≠ 0}
    (hmem : Projectivization.mk ℝ f hf ∈ Irr 1 1 ℝ) :
    irrOneOneToReal ⟨Projectivization.mk ℝ f hf, hmem⟩ =
      f.1.coeff 0 / f.1.coeff (Finsupp.single 0 1) :=
  coeff_linear_ratio_eq_of_mk_eq (Projectivization.mk_rep (Projectivization.mk ℝ f hf))

private noncomputable def realToIrrOneOne (a : ℝ) : Irr 1 1 ℝ :=
  ⟨Projectivization.mk ℝ (monicLinearMvPoly a) (monicLinearMvPoly_ne_zero a),
    mk_monicLinearMvPoly_mem_irr a⟩

private theorem irrOneOneToReal_left_inv (p : Irr 1 1 ℝ) :
    realToIrrOneOne (irrOneOneToReal p) = p := by
  apply Subtype.ext
  have hp_mk : p.1 = Projectivization.mk ℝ p.1.rep p.1.rep_ne_zero :=
    (Projectivization.mk_rep p.1).symm
  have hmem : Projectivization.mk ℝ p.1.rep p.1.rep_ne_zero ∈ Irr 1 1 ℝ := hp_mk ▸ p.2
  have hc1 : p.1.rep.1.coeff (Finsupp.single 0 1) ≠ 0 :=
    coeff_one_ne_zero_of_mem_irr_one hmem
  let c₀ : ℝ := p.1.rep.1.coeff 0
  let c₁ : ℝ := p.1.rep.1.coeff (Finsupp.single 0 1)
  change Projectivization.mk ℝ (monicLinearMvPoly (c₀ / c₁)) (monicLinearMvPoly_ne_zero _) = p.1
  rw [hp_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨(Units.mk0 c₁ hc1)⁻¹, Subtype.ext ?_⟩
  apply (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective
  have hsmul : (((Units.mk0 c₁ hc1)⁻¹ : ℝˣ) • p.1.rep).1 = c₁⁻¹ • p.1.rep.1 := rfl
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1))
      (((Units.mk0 c₁ hc1)⁻¹ : ℝˣ) • p.1.rep).1 =
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) (monicLinearMvPoly (c₀ / c₁)).1
  rw [hsmul, map_smul, monicLinearMvPoly, uniqueAlgEquiv_monicLinear]
  have hple : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).natDegree ≤ 1 := by
    rw [← totalDegree_eq_natDegree_uniqueAlgEquiv]
    exact p.1.rep.2
  have hq0 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).coeff 0 = c₀ := by
    dsimp only [c₀]
    rw [MvPolynomial.coeff_uniqueAlgEquiv, Finsupp.single_zero]
  have hq1 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).coeff 1 = c₁ := by
    dsimp only [c₁]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    rfl
  calc
    c₁⁻¹ • MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1
      = Polynomial.C c₁⁻¹ * (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X) := by
          rw [poly_eq_C_add_C_mul_X_of_natDegree_le_one hple, hq0, hq1,
            Algebra.smul_def, Polynomial.algebraMap_eq]
    _ = Polynomial.C (c₀ / c₁) + Polynomial.X := by
          rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, Polynomial.C_1,
            one_mul, inv_mul_eq_div]

private theorem irrOneOneToReal_right_inv (a : ℝ) :
    irrOneOneToReal (realToIrrOneOne a) = a := by
  rw [realToIrrOneOne, irrOneOneToReal_mk]
  have h0 : (monicLinearMvPoly a).1.coeff 0 = a := by
    rw [← Finsupp.single_zero, ← MvPolynomial.coeff_uniqueAlgEquiv]
    change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
      (MvPolynomial.C a + MvPolynomial.X 0)).coeff 0 = a
    rw [uniqueAlgEquiv_monicLinear]
    simp
  have h1 : (monicLinearMvPoly a).1.coeff (Finsupp.single 0 1) = 1 := by
    change (monicLinearMvPoly a).1.coeff (Finsupp.single default 1) = 1
    rw [← MvPolynomial.coeff_uniqueAlgEquiv]
    change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
      (MvPolynomial.C a + MvPolynomial.X 0)).coeff 1 = 1
    rw [uniqueAlgEquiv_monicLinear]
    simp
  rw [h0, h1, div_one]

private theorem continuous_irrOneOneToReal : Continuous irrOneOneToReal := by
  let q := (Irr 1 1 ℝ).restrictPreimage (Projectivization.mk' ℝ)
  have hq : Topology.IsQuotientMap q :=
    (Projectivization.isOpenQuotientMap_mk'.restrictPreimage (Irr 1 1 ℝ)).isQuotientMap
  rw [hq.continuous_iff]
  have hcomp : irrOneOneToReal ∘ q = fun x : Projectivization.mk' ℝ ⁻¹' (Irr 1 1 ℝ) ↦
      x.1.1.1.coeff 0 / x.1.1.1.coeff (Finsupp.single 0 1) := by
    ext x
    exact irrOneOneToReal_mk x.2
  rw [hcomp]
  let m0 : FinMonomLe 1 1 := ⟨0, by simp⟩
  let m1 : FinMonomLe 1 1 := ⟨Finsupp.single 0 1, by simp⟩
  have hcont0 : Continuous fun x : Projectivization.mk' ℝ ⁻¹' (Irr 1 1 ℝ) ↦ x.1.1.1.coeff 0 :=
    (continuous_apply m0).comp ((mvPolyLeHomeomorph 1 1 ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hcont1 : Continuous fun x : Projectivization.mk' ℝ ⁻¹' (Irr 1 1 ℝ) ↦
      x.1.1.1.coeff (Finsupp.single 0 1) :=
    (continuous_apply m1).comp ((mvPolyLeHomeomorph 1 1 ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  refine hcont0.div hcont1 fun x ↦ ?_
  have hx : Projectivization.mk ℝ x.1.1 x.1.2 ∈ Irr 1 1 ℝ := x.2
  exact coeff_one_ne_zero_of_mem_irr_one hx

private theorem continuous_realToIrrOneOne : Continuous realToIrrOneOne := by
  refine Continuous.subtype_mk ?_ _
  have hcont_poly : Continuous monicLinearMvPoly := by
    rw [continuous_induced_rng]
    refine continuous_pi fun m ↦ ?_
    have hcoeff : (fun a : ℝ ↦ (monicLinearMvPoly a).1.coeff m.1) =
        fun a : ℝ ↦ (if (0 : Fin 1 →₀ ℕ) = m.1 then a else 0) +
          (if Finsupp.single (0 : Fin 1) 1 = m.1 then 1 else 0) := by
      ext a
      have hm : m.1 = Finsupp.single 0 (m.1 0) := by
        ext
        simp
      have hcoeff_m : (monicLinearMvPoly a).1.coeff m.1 =
          (Polynomial.C a + Polynomial.X).coeff (m.1 0) := by
        conv_lhs => rw [hm]
        change (monicLinearMvPoly a).1.coeff (Finsupp.single default (m.1 0)) = _
        rw [← MvPolynomial.coeff_uniqueAlgEquiv]
        exact congrArg (fun p : Polynomial ℝ ↦ p.coeff (m.1 0)) (uniqueAlgEquiv_monicLinear a)
      rw [hcoeff_m]
      rcases h : m.1 0 with _ | _ | k
      · have hm0 : (0 : Fin 1 →₀ ℕ) = m.1 := by
          rw [hm, h, Finsupp.single_zero]
        have hm1 : Finsupp.single (0 : Fin 1) 1 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        simp [hm0, hm1]
      · have hm0 : (0 : Fin 1 →₀ ℕ) ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm1 : Finsupp.single (0 : Fin 1) 1 = m.1 := by
          rw [hm, h]
        simp [hm0, hm1]
      · have hm0 : (0 : Fin 1 →₀ ℕ) ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm1 : Finsupp.single (0 : Fin 1) 1 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        simp [hm0, hm1, Polynomial.coeff_X_of_ne_one]
    change Continuous fun a : ℝ ↦ (monicLinearMvPoly a).1.coeff m.1
    rw [hcoeff]
    by_cases hm0 : (0 : Fin 1 →₀ ℕ) = m.1 <;> simp only [hm0, ↓reduceIte] <;> fun_prop
  exact Projectivization.continuous_mk hcont_poly monicLinearMvPoly_ne_zero

/-- **Example 1.3 (`d = 1`)**: the space `Irr 1 1 ℝ = {x + a : a ∈ ℝ}` is homeomorphic to `ℝ`,
sending `[c_0 + c_1 x] ↦ c_0 / c_1` with inverse `a ↦ [a + x]`. -/
noncomputable def irrOneOneRealHomeomorph : Irr 1 1 ℝ ≃ₜ ℝ where
  toFun := irrOneOneToReal
  invFun := realToIrrOneOne
  left_inv := irrOneOneToReal_left_inv
  right_inv := irrOneOneToReal_right_inv
  continuous_toFun := continuous_irrOneOneToReal
  continuous_invFun := continuous_realToIrrOneOne

@[simp]
theorem irrOneOneRealHomeomorph_apply (p : Irr 1 1 ℝ) :
    irrOneOneRealHomeomorph p = p.1.rep.1.coeff 0 / p.1.rep.1.coeff (Finsupp.single 0 1) := by
  simp [irrOneOneRealHomeomorph, irrOneOneToReal]

theorem irrOneOneRealHomeomorph_mk {f : MvPolyLe 1 1 ℝ} {hf : f ≠ 0}
    (hmem : Projectivization.mk ℝ f hf ∈ Irr 1 1 ℝ) :
    irrOneOneRealHomeomorph ⟨Projectivization.mk ℝ f hf, hmem⟩ =
      f.1.coeff 0 / f.1.coeff (Finsupp.single 0 1) :=
  irrOneOneToReal_mk hmem

@[simp]
theorem irrOneOneRealHomeomorph_symm_apply (a : ℝ) :
    (irrOneOneRealHomeomorph.symm a : PolyLe 1 1 ℝ) =
      Projectivization.mk ℝ (monicLinearMvPoly a) (monicLinearMvPoly_ne_zero a) := by
  simp [irrOneOneRealHomeomorph, realToIrrOneOne]

/-! ### 3. Degree `2` univariate cell `Irr 2 1 ℝ ≃ₜ (Fin 2 → ℝ)` -/

private theorem natDegree_C_mul_X_le_one (b : ℝ) :
    (Polynomial.C b * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le b Polynomial.X).trans_eq Polynomial.natDegree_X

private theorem monicQuadratic_natDegree (b c : ℝ) :
    (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ).natDegree =
      2 := by
  have hlin : (Polynomial.C c + Polynomial.C b * Polynomial.X : Polynomial ℝ).natDegree <
      (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
    simp only [Polynomial.natDegree_C, zero_max]
    exact (natDegree_C_mul_X_le_one b).trans_lt (by decide)
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlin, Polynomial.natDegree_X_pow]

/-- Over `ℝ`, a monic quadratic polynomial `x^2 + b x + c` is irreducible if and only if its
discriminant is negative (`b^2 < 4c`). -/
theorem irreducible_quadratic_real_iff (b c : ℝ) :
    Irreducible (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2) ↔
      b ^ 2 < 4 * c := by
  let P : Polynomial ℝ := Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2
  have hdeg : P.natDegree = 2 := monicQuadratic_natDegree b c
  refine ⟨fun hirr ↦ ?_, fun hdisc ↦ ?_⟩
  · by_contra hle
    push Not at hle
    let s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
    have hs : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
    let r : ℝ := (-b + s) / 2
    have hroot : P.IsRoot r := by
      rw [Polynomial.IsRoot]
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow]
      have hsq : 4 * (c + b * r + r ^ 2) = 4 * c - b ^ 2 + s ^ 2 := by
        dsimp only [r]
        ring
      linarith
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hirr.isUnit_or_isUnit hQ with hu | hu
    · have hdeg1 : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
      have hdeg0 : (Polynomial.X - Polynomial.C r).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hQ0 : Q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hQ
        exact hirr.ne_zero hQ
      have hdegQ : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hPdeg : P.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0]
      rw [hdeg, Polynomial.natDegree_X_sub_C, hdegQ] at hPdeg
      omega
  · refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
    · rw [hdeg]
      decide
    · rw [Polynomial.IsRoot] at hr
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow] at hr
      nlinarith [sq_nonneg (2 * r + b)]

private theorem uniqueAlgEquiv_monicQuad (b c : ℝ) :
    MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
        (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2) =
      Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 := by
  have hCc : (MvPolynomial.C c : MvPolynomial (Fin 1) ℝ) =
      algebraMap ℝ (MvPolynomial (Fin 1) ℝ) c := rfl
  have hCb : (MvPolynomial.C b : MvPolynomial (Fin 1) ℝ) =
      algebraMap ℝ (MvPolynomial (Fin 1) ℝ) b := rfl
  have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  rw [map_add, map_add, map_mul, map_pow, hCc, hCb, AlgEquiv.commutes, AlgEquiv.commutes, hX,
    MvPolynomial.uniqueAlgEquiv_monomial]
  simp [Polynomial.algebraMap_eq, Polynomial.monomial_one_one_eq_X]

private noncomputable def monicQuadMvPoly (b c : ℝ) : MvPolyLe 2 1 ℝ :=
  ⟨MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2, by
    rw [mem_mvPolyLe_iff, totalDegree_eq_natDegree_uniqueAlgEquiv, uniqueAlgEquiv_monicQuad,
      monicQuadratic_natDegree]⟩

private theorem monicQuadMvPoly_ne_zero (b c : ℝ) : monicQuadMvPoly b c ≠ 0 := by
  intro h0
  have h1 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) (monicQuadMvPoly b c).1 = 0 := by
    have hval : (monicQuadMvPoly b c).1 = 0 := congrArg Subtype.val h0
    rw [hval, map_zero]
  rw [monicQuadMvPoly, uniqueAlgEquiv_monicQuad] at h1
  have hdeg : (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.X ^ 2 :
      Polynomial ℝ).natDegree = 0 := by
    rw [h1, Polynomial.natDegree_zero]
  rw [monicQuadratic_natDegree] at hdeg
  omega

private theorem mk_monicQuadMvPoly_mem_irr {b c : ℝ} (hdisc : b ^ 2 < 4 * c) :
    Projectivization.mk ℝ (monicQuadMvPoly b c) (monicQuadMvPoly_ne_zero b c) ∈ Irr 2 1 ℝ := by
  rw [mk_mem_irr_one_var_iff]
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
      (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)).natDegree =
      2 ∧ Irreducible (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
      (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2))
  rw [uniqueAlgEquiv_monicQuad, monicQuadratic_natDegree, irreducible_quadratic_real_iff]
  exact ⟨rfl, hdisc⟩

private theorem poly_eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two
    {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_X_pow]
  · have hgt : p.natDegree < n + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private theorem coeff_two_ne_zero_and_disc_of_mem_irr_two {f : MvPolyLe 2 1 ℝ} {hf : f ≠ 0}
    (hmem : Projectivization.mk ℝ f hf ∈ Irr 2 1 ℝ) :
    f.1.coeff (Finsupp.single 0 2) ≠ 0 ∧
      (f.1.coeff (Finsupp.single 0 1) / f.1.coeff (Finsupp.single 0 2)) ^ 2 <
        4 * (f.1.coeff 0 / f.1.coeff (Finsupp.single 0 2)) := by
  rw [mk_mem_irr_one_var_iff] at hmem
  let p := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) f.1
  have hple : p.natDegree ≤ 2 := by
    rw [← totalDegree_eq_natDegree_uniqueAlgEquiv]
    exact f.2
  have hc2 : f.1.coeff (Finsupp.single 0 2) ≠ 0 := by
    intro h0
    have hp2 : p.coeff 2 = 0 := by
      dsimp only [p]
      rw [MvPolynomial.coeff_uniqueAlgEquiv]
      exact h0
    have hp1 : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
      calc
        p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
              Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 :=
            poly_eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two hple
        _ = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
            rw [hp2, Polynomial.C_0, zero_mul, add_zero]
    have hdeg1 : p.natDegree ≤ 1 := by
      rw [hp1]
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, zero_max]
      exact natDegree_C_mul_X_le_one (p.coeff 1)
    have hdeg2 : p.natDegree = 2 := hmem.1
    omega
  refine ⟨hc2, ?_⟩
  let c₀ : ℝ := f.1.coeff 0
  let c₁ : ℝ := f.1.coeff (Finsupp.single 0 1)
  let c₂ : ℝ := f.1.coeff (Finsupp.single 0 2)
  have hq0 : p.coeff 0 = c₀ := by
    dsimp only [p, c₀]
    rw [MvPolynomial.coeff_uniqueAlgEquiv, Finsupp.single_zero]
  have hq1 : p.coeff 1 = c₁ := by
    dsimp only [p, c₁]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    rfl
  have hq2 : p.coeff 2 = c₂ := by
    dsimp only [p, c₂]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    rfl
  have hpq : p = Polynomial.C c₂ *
      (Polynomial.C (c₀ / c₂) + Polynomial.C (c₁ / c₂) * Polynomial.X + Polynomial.X ^ 2) := by
    calc
      p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
            Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 :=
          poly_eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two hple
      _ = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
            Polynomial.C c₂ * Polynomial.X ^ 2 := by
          rw [hq0, hq1, hq2]
      _ = Polynomial.C c₂ *
            (Polynomial.C (c₀ / c₂) + Polynomial.C (c₁ / c₂) * Polynomial.X +
              Polynomial.X ^ 2) := by
          rw [mul_add, mul_add, ← map_mul, ← mul_assoc, ← map_mul,
            mul_div_cancel₀ c₀ hc2, mul_div_cancel₀ c₁ hc2]
  have hirr_monic : Irreducible
      (Polynomial.C (c₀ / c₂) + Polynomial.C (c₁ / c₂) * Polynomial.X + Polynomial.X ^ 2) := by
    have hirrp : Irreducible p := hmem.2
    rw [hpq] at hirrp
    exact (irreducible_isUnit_mul ((IsUnit.mk0 c₂ hc2).map Polynomial.C)).mp hirrp
  exact (irreducible_quadratic_real_iff (c₁ / c₂) (c₀ / c₂)).mp hirr_monic

private theorem coeff_quad_ratios_eq_of_mk_eq {f g : MvPolyLe 2 1 ℝ} {hf : f ≠ 0} {hg : g ≠ 0}
    (heq : Projectivization.mk ℝ f hf = Projectivization.mk ℝ g hg) :
    f.1.coeff 0 / f.1.coeff (Finsupp.single 0 2) =
      g.1.coeff 0 / g.1.coeff (Finsupp.single 0 2) ∧
    f.1.coeff (Finsupp.single 0 1) / f.1.coeff (Finsupp.single 0 2) =
      g.1.coeff (Finsupp.single 0 1) / g.1.coeff (Finsupp.single 0 2) := by
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℝ f g hf hg).mp heq
  have hval : (u : ℝ) • g.1 = f.1 := congrArg Subtype.val hu
  rw [← hval]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  exact ⟨mul_div_mul_left _ _ u.ne_zero, mul_div_mul_left _ _ u.ne_zero⟩

private noncomputable def irrTwoOneToPi (p : Irr 2 1 ℝ) : Fin 2 → ℝ :=
  let c₀ := p.1.rep.1.coeff 0
  let c₁ := p.1.rep.1.coeff (Finsupp.single 0 1)
  let c₂ := p.1.rep.1.coeff (Finsupp.single 0 2)
  ![c₁ / c₂, Real.log (c₀ / c₂ - (c₁ / c₂) ^ 2 / 4)]

private theorem irrTwoOneToPi_mk {f : MvPolyLe 2 1 ℝ} {hf : f ≠ 0}
    (hmem : Projectivization.mk ℝ f hf ∈ Irr 2 1 ℝ) :
    irrTwoOneToPi ⟨Projectivization.mk ℝ f hf, hmem⟩ =
      ![f.1.coeff (Finsupp.single 0 1) / f.1.coeff (Finsupp.single 0 2),
        Real.log (f.1.coeff 0 / f.1.coeff (Finsupp.single 0 2) -
          (f.1.coeff (Finsupp.single 0 1) / f.1.coeff (Finsupp.single 0 2)) ^ 2 / 4)] := by
  obtain ⟨h0, h1⟩ := coeff_quad_ratios_eq_of_mk_eq
    (Projectivization.mk_rep (Projectivization.mk ℝ f hf))
  dsimp only [irrTwoOneToPi]
  rw [h0, h1]

private noncomputable def piToIrrTwoOne (v : Fin 2 → ℝ) : Irr 2 1 ℝ :=
  ⟨Projectivization.mk ℝ (monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1)))
      (monicQuadMvPoly_ne_zero _ _),
    mk_monicQuadMvPoly_mem_irr (by linarith [Real.exp_pos (v 1)])⟩

private theorem irrTwoOneToPi_left_inv (p : Irr 2 1 ℝ) :
    piToIrrTwoOne (irrTwoOneToPi p) = p := by
  apply Subtype.ext
  have hp_mk : p.1 = Projectivization.mk ℝ p.1.rep p.1.rep_ne_zero :=
    (Projectivization.mk_rep p.1).symm
  have hmem : Projectivization.mk ℝ p.1.rep p.1.rep_ne_zero ∈ Irr 2 1 ℝ := hp_mk ▸ p.2
  obtain ⟨hc2, hdisc⟩ := coeff_two_ne_zero_and_disc_of_mem_irr_two hmem
  let c₀ : ℝ := p.1.rep.1.coeff 0
  let c₁ : ℝ := p.1.rep.1.coeff (Finsupp.single 0 1)
  let c₂ : ℝ := p.1.rep.1.coeff (Finsupp.single 0 2)
  let b : ℝ := c₁ / c₂
  let c : ℝ := c₀ / c₂
  have hpos : 0 < c - b ^ 2 / 4 := by
    change 0 < c₀ / c₂ - (c₁ / c₂) ^ 2 / 4
    linarith
  have hc_eq : b ^ 2 / 4 + Real.exp (Real.log (c - b ^ 2 / 4)) = c := by
    rw [Real.exp_log hpos]
    ring
  change Projectivization.mk ℝ
      (monicQuadMvPoly b (b ^ 2 / 4 + Real.exp (Real.log (c - b ^ 2 / 4))))
      (monicQuadMvPoly_ne_zero _ _) = p.1
  rw [hc_eq, hp_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨(Units.mk0 c₂ hc2)⁻¹, Subtype.ext ?_⟩
  apply (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective
  have hsmul : (((Units.mk0 c₂ hc2)⁻¹ : ℝˣ) • p.1.rep).1 = c₂⁻¹ • p.1.rep.1 := rfl
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1))
      (((Units.mk0 c₂ hc2)⁻¹ : ℝˣ) • p.1.rep).1 =
    (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) (monicQuadMvPoly b c).1
  rw [hsmul, map_smul, monicQuadMvPoly, uniqueAlgEquiv_monicQuad]
  have hple : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).natDegree ≤ 2 := by
    rw [← totalDegree_eq_natDegree_uniqueAlgEquiv]
    exact p.1.rep.2
  have hq0 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).coeff 0 = c₀ := by
    dsimp only [c₀]
    rw [MvPolynomial.coeff_uniqueAlgEquiv, Finsupp.single_zero]
  have hq1 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).coeff 1 = c₁ := by
    dsimp only [c₁]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    rfl
  have hq2 : (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1).coeff 2 = c₂ := by
    dsimp only [c₂]
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    rfl
  calc
    c₂⁻¹ • MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) p.1.rep.1
      = Polynomial.C c₂⁻¹ *
          (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
            Polynomial.C c₂ * Polynomial.X ^ 2) := by
          rw [poly_eq_C_add_C_mul_X_add_C_mul_X_sq_of_natDegree_le_two hple, hq0, hq1, hq2,
            Algebra.smul_def, Polynomial.algebraMap_eq]
    _ = Polynomial.C (c₀ / c₂) + Polynomial.C (c₁ / c₂) * Polynomial.X + Polynomial.X ^ 2 := by
          rw [mul_add, mul_add, ← map_mul, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hc2, Polynomial.C_1, one_mul, inv_mul_eq_div, inv_mul_eq_div]

private theorem coeff_monicQuadMvPoly_zero (b c : ℝ) :
    (monicQuadMvPoly b c).1.coeff 0 = c := by
  rw [← Finsupp.single_zero, ← MvPolynomial.coeff_uniqueAlgEquiv]
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
    (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)).coeff 0 = c
  rw [uniqueAlgEquiv_monicQuad]
  simp

private theorem coeff_monicQuadMvPoly_one (b c : ℝ) :
    (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 1) = b := by
  change (monicQuadMvPoly b c).1.coeff (Finsupp.single default 1) = b
  rw [← MvPolynomial.coeff_uniqueAlgEquiv]
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
    (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)).coeff 1 = b
  rw [uniqueAlgEquiv_monicQuad]
  simp

private theorem coeff_monicQuadMvPoly_two (b c : ℝ) :
    (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 2) = 1 := by
  change (monicQuadMvPoly b c).1.coeff (Finsupp.single default 2) = 1
  rw [← MvPolynomial.coeff_uniqueAlgEquiv]
  change (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
    (MvPolynomial.C c + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)).coeff 2 = 1
  rw [uniqueAlgEquiv_monicQuad]
  simp

private theorem irrTwoOneToPi_right_inv (v : Fin 2 → ℝ) :
    irrTwoOneToPi (piToIrrTwoOne v) = v := by
  rw [piToIrrTwoOne, irrTwoOneToPi_mk]
  let b := v 0
  let c := v 0 ^ 2 / 4 + Real.exp (v 1)
  have h0 : (monicQuadMvPoly b c).1.coeff 0 = c := coeff_monicQuadMvPoly_zero b c
  have h1 : (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 1) = b :=
    coeff_monicQuadMvPoly_one b c
  have h2 : (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 2) = 1 :=
    coeff_monicQuadMvPoly_two b c
  ext i
  fin_cases i
  · change (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 1) /
        (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 2) = v 0
    rw [h1, h2, div_one]
  · change Real.log ((monicQuadMvPoly b c).1.coeff 0 /
        (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 2) -
        ((monicQuadMvPoly b c).1.coeff (Finsupp.single 0 1) /
          (monicQuadMvPoly b c).1.coeff (Finsupp.single 0 2)) ^ 2 / 4) = v 1
    rw [h0, h1, h2, div_one, div_one]
    have hsub : c - b ^ 2 / 4 = Real.exp (v 1) := by
      dsimp only [b, c]
      ring
    rw [hsub, Real.log_exp]

private theorem continuous_irrTwoOneToPi : Continuous irrTwoOneToPi := by
  let q := (Irr 2 1 ℝ).restrictPreimage (Projectivization.mk' ℝ)
  have hq : Topology.IsQuotientMap q :=
    (Projectivization.isOpenQuotientMap_mk'.restrictPreimage (Irr 2 1 ℝ)).isQuotientMap
  rw [hq.continuous_iff]
  have hcomp : irrTwoOneToPi ∘ q = fun x : Projectivization.mk' ℝ ⁻¹' (Irr 2 1 ℝ) ↦
      ![x.1.1.1.coeff (Finsupp.single 0 1) / x.1.1.1.coeff (Finsupp.single 0 2),
        Real.log (x.1.1.1.coeff 0 / x.1.1.1.coeff (Finsupp.single 0 2) -
          (x.1.1.1.coeff (Finsupp.single 0 1) / x.1.1.1.coeff (Finsupp.single 0 2)) ^ 2 / 4)] := by
    ext x : 1
    exact irrTwoOneToPi_mk x.2
  rw [hcomp]
  let m0 : FinMonomLe 2 1 := ⟨0, by simp⟩
  let m1 : FinMonomLe 2 1 := ⟨Finsupp.single 0 1, by simp⟩
  let m2 : FinMonomLe 2 1 := ⟨Finsupp.single 0 2, by simp⟩
  have hcont0 : Continuous fun x : Projectivization.mk' ℝ ⁻¹' (Irr 2 1 ℝ) ↦ x.1.1.1.coeff 0 :=
    (continuous_apply m0).comp ((mvPolyLeHomeomorph 2 1 ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hcont1 : Continuous fun x : Projectivization.mk' ℝ ⁻¹' (Irr 2 1 ℝ) ↦
      x.1.1.1.coeff (Finsupp.single 0 1) :=
    (continuous_apply m1).comp ((mvPolyLeHomeomorph 2 1 ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hcont2 : Continuous fun x : Projectivization.mk' ℝ ⁻¹' (Irr 2 1 ℝ) ↦
      x.1.1.1.coeff (Finsupp.single 0 2) :=
    (continuous_apply m2).comp ((mvPolyLeHomeomorph 2 1 ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hc2_ne : ∀ x : Projectivization.mk' ℝ ⁻¹' (Irr 2 1 ℝ),
      x.1.1.1.coeff (Finsupp.single 0 2) ≠ 0 :=
    fun x ↦ (coeff_two_ne_zero_and_disc_of_mem_irr_two x.2).1
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact hcont1.div hcont2 hc2_ne
  · refine ((hcont0.div hcont2 hc2_ne).sub
      (((hcont1.div hcont2 hc2_ne).pow 2).div_const 4)).log fun x ↦ ?_
    change x.1.1.1.coeff 0 / x.1.1.1.coeff (Finsupp.single 0 2) -
      (x.1.1.1.coeff (Finsupp.single 0 1) / x.1.1.1.coeff (Finsupp.single 0 2)) ^ 2 / 4 ≠ 0
    have hdisc := (coeff_two_ne_zero_and_disc_of_mem_irr_two x.2).2
    linarith

private theorem continuous_piToIrrTwoOne : Continuous piToIrrTwoOne := by
  refine Continuous.subtype_mk ?_ _
  have hcont_poly : Continuous fun v : Fin 2 → ℝ ↦
      monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1)) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun m ↦ ?_
    have hcoeff : (fun v : Fin 2 → ℝ ↦
        (monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1))).1.coeff m.1) =
        fun v : Fin 2 → ℝ ↦
          (if (0 : Fin 1 →₀ ℕ) = m.1 then v 0 ^ 2 / 4 + Real.exp (v 1) else 0) +
          (if Finsupp.single (0 : Fin 1) 1 = m.1 then v 0 else 0) +
          (if Finsupp.single (0 : Fin 1) 2 = m.1 then 1 else 0) := by
      ext v
      have hm : m.1 = Finsupp.single 0 (m.1 0) := by
        ext
        simp
      have hcoeff_m : (monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1))).1.coeff m.1 =
          (Polynomial.C (v 0 ^ 2 / 4 + Real.exp (v 1)) +
            Polynomial.C (v 0) * Polynomial.X + Polynomial.X ^ 2).coeff (m.1 0) := by
        conv_lhs => rw [hm]
        change (monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1))).1.coeff
          (Finsupp.single default (m.1 0)) = _
        rw [← MvPolynomial.coeff_uniqueAlgEquiv]
        exact congrArg (fun p : Polynomial ℝ ↦ p.coeff (m.1 0))
          (uniqueAlgEquiv_monicQuad (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1)))
      rw [hcoeff_m]
      rcases h : m.1 0 with _ | _ | _ | k
      · have hm0 : (0 : Fin 1 →₀ ℕ) = m.1 := by
          rw [hm, h, Finsupp.single_zero]
        have hm1 : Finsupp.single (0 : Fin 1) 1 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm2 : Finsupp.single (0 : Fin 1) 2 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        simp [hm0, hm1, hm2]
      · have hm0 : (0 : Fin 1 →₀ ℕ) ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm1 : Finsupp.single (0 : Fin 1) 1 = m.1 := by
          rw [hm, h]
        have hm2 : Finsupp.single (0 : Fin 1) 2 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        simp [hm0, hm1, hm2]
      · have hm0 : (0 : Fin 1 →₀ ℕ) ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm1 : Finsupp.single (0 : Fin 1) 1 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm2 : Finsupp.single (0 : Fin 1) 2 = m.1 := by
          rw [hm, h]
        simp [hm0, hm1, hm2]
      · have hm0 : (0 : Fin 1 →₀ ℕ) ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm1 : Finsupp.single (0 : Fin 1) 1 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        have hm2 : Finsupp.single (0 : Fin 1) 2 ≠ m.1 := by
          intro heq
          have := congrArg (fun s : Fin 1 →₀ ℕ ↦ s 0) heq
          simp [h] at this
        simp [hm0, hm1, hm2, Polynomial.coeff_X_pow]
    change Continuous fun v : Fin 2 → ℝ ↦
      (monicQuadMvPoly (v 0) (v 0 ^ 2 / 4 + Real.exp (v 1))).1.coeff m.1
    rw [hcoeff]
    by_cases hm0 : (0 : Fin 1 →₀ ℕ) = m.1 <;>
      by_cases hm1 : Finsupp.single (0 : Fin 1) 1 = m.1 <;>
      by_cases hm2 : Finsupp.single (0 : Fin 1) 2 = m.1 <;>
      simp only [hm0, hm1, hm2, ↓reduceIte] <;> fun_prop
  exact Projectivization.continuous_mk hcont_poly fun v ↦ monicQuadMvPoly_ne_zero _ _

/-- **Example 1.3 (`d = 2`)**: the space `Irr 2 1 ℝ = {x^2 + b x + c : b^2 < 4c}` is
homeomorphic to `ℝ^2` (`Fin 2 → ℝ`), via `[c_0 + c_1 x + c_2 x^2] ↦
(c_1 / c_2, log(c_0 / c_2 - (c_1 / c_2)^2 / 4))`. -/
noncomputable def irrTwoOneRealHomeomorph : Irr 2 1 ℝ ≃ₜ (Fin 2 → ℝ) where
  toFun := irrTwoOneToPi
  invFun := piToIrrTwoOne
  left_inv := irrTwoOneToPi_left_inv
  right_inv := irrTwoOneToPi_right_inv
  continuous_toFun := continuous_irrTwoOneToPi
  continuous_invFun := continuous_piToIrrTwoOne

@[simp]
theorem irrTwoOneRealHomeomorph_apply_zero (p : Irr 2 1 ℝ) :
    irrTwoOneRealHomeomorph p 0 =
      p.1.rep.1.coeff (Finsupp.single 0 1) / p.1.rep.1.coeff (Finsupp.single 0 2) := by
  simp [irrTwoOneRealHomeomorph, irrTwoOneToPi]

@[simp]
theorem irrTwoOneRealHomeomorph_apply_one (p : Irr 2 1 ℝ) :
    irrTwoOneRealHomeomorph p 1 =
      Real.log (p.1.rep.1.coeff 0 / p.1.rep.1.coeff (Finsupp.single 0 2) -
        (p.1.rep.1.coeff (Finsupp.single 0 1) / p.1.rep.1.coeff (Finsupp.single 0 2)) ^ 2 / 4) := by
  simp [irrTwoOneRealHomeomorph, irrTwoOneToPi]

/-! ### 4. Compactly supported Euler characteristic of `Irr d 1 ℝ` -/

/-- **Example 1.3**: for all `d : ℕ`, the compactly supported Euler characteristic of the space
`Irr d 1 ℝ` of univariate real monic irreducible polynomials of degree `d` is `-1` for `d = 1`,
`1` for `d = 2`, and `0` otherwise. -/
theorem compactSupportEulerChar_irr_one_var_real (d : ℕ) :
    TopCat.compactSupportEulerChar (Irr d 1 ℝ) =
      if d = 1 then -1 else if d = 2 then 1 else 0 := by
  match d with
  | 0 =>
    have : IsEmpty (Irr 0 1 ℝ) := Set.isEmpty_coe_sort.mpr (irr_zero_eq_empty 1 ℝ)
    rw [TopCat.compactSupportEulerChar_of_isEmpty]
    rfl
  | 1 =>
    rw [Homeomorph.compactSupportEulerChar_eq irrOneOneRealHomeomorph,
      TopCat.compactSupportEulerChar_real]
    rfl
  | 2 =>
    rw [Homeomorph.compactSupportEulerChar_eq irrTwoOneRealHomeomorph,
      TopCat.compactSupportEulerChar_pi_real 2]
    rfl
  | d + 3 =>
    have : IsEmpty (Irr (d + 3) 1 ℝ) :=
      Set.isEmpty_coe_sort.mpr (irr_gt_two_one_real_eq_empty (by omega))
    rw [TopCat.compactSupportEulerChar_of_isEmpty]
    rfl

end Papers.arxiv_2011_05572
