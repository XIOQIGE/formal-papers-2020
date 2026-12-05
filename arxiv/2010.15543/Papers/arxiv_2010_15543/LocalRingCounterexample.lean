module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.Basic
public import Papers.arxiv_2010_15543.EllipticCurveRing
public import Papers.arxiv_2010_15543.StrongRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Local-Ring Counterexample over $\mathbb{F}_5[x]/(x^4)$ (Remark 19 and Erratum 5)

This module formalizes Remark 19 (`main.tex` lines 812–826) of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), proved entirely under standard Lean axioms.

Over the finite local ring $R = \mathbb{F}_5[x]/(x^4)$ with maximal ideal generator
$\varepsilon = \bar{x}$ and canonical projection $\pi_R : R \to \mathbb{F}_5$, every elliptic
short Weierstrass curve $E_{A,B}(R)$ has non-cyclic infinity subgroup
$E_{A,B}^\infty(R) \simeq (\mathbb{Z}/5\mathbb{Z})^{\oplus 3}$, demonstrating that the cyclicity
of $E^\infty(\mathbb{Z}/p^e\mathbb{Z})$ fails over general finite local rings of characteristic
$p$.

## Main declarations

* `F5TruncPoly`, `f5TruncMk`, `eps`, `f5TruncProj`, `f5TruncCoords`, `eps_pow_four`,
  `natCard_f5TruncPoly`, `isUnit_f5TruncPoly_iff`, `instIsLocalRingF5TruncPoly`:
  the local ring $R = \mathbb{F}_5[x]/(x^4)$ and its coordinate/unit structure.
* `f5TruncInfAddEquiv`, `mem_ker_f5TruncProj_iff_isInfinity`, `not_isAddCyclic_f5Trunc_inf`,
  `f5TruncProj_surjective`, `natCard_shortCurve_f5Trunc`: exact group isomorphism
  $(\mathbb{Z}/5\mathbb{Z})^3 \simeq^+ E_{A,B}^\infty(R)$, non-cyclicity, Hensel surjectivity of
  the reduction homomorphism, and cardinality formula
  $|E_{A,B}(R)| = 125 \cdot |E_{A,B}(\mathbb{F}_5)|$.
* `isElliptic_e12_f5Trunc`, `natCard_e12_f5`, `natCard_e12_f5Trunc`,
  `e12_f5Trunc_not_addEquiv_paper_group`, `paper_P3_not_on_e12_f5Trunc`,
  `e12_f5Trunc_inf_addEquiv`: formal disproof of the paper's full-group claim on $E_{1,2}(R)$
  together with verification of its infinity-part claim.
* `isElliptic_e21_f5Trunc`, `natCard_e21_f5`, `natCard_e21_f5Trunc`, `e21Gen1`, `e21Gen2`,
  `e21Gen3`, `addOrderOf_e21Gen1`, `addOrderOf_e21Gen2`, `addOrderOf_e21Gen3`,
  `e21_f5Trunc_addEquiv`, `e21_f5Trunc_inf_addEquiv`: full repaired Remark 19 on $E_{2,1}(R)$,
  establishing $E_{2,1}(R) = \langle P_1 \rangle \oplus \langle P_2 \rangle \oplus \langle P_3
  \rangle \simeq \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus
  \mathbb{Z}/35\mathbb{Z}$ with $E_{2,1}^\infty(R) \simeq (\mathbb{Z}/5\mathbb{Z})^{\oplus 3}$.

## Source correspondence

* Remark 19 (`main.tex` lines 812–826): `F5TruncPoly`, `eps`,
  `f5TruncProj`, `f5TruncInfAddEquiv`, `not_isAddCyclic_f5Trunc_inf`, `e12_f5Trunc_inf_addEquiv`,
  and the repaired curve $E_{2,1}(R)$ (`e21Gen1`, `e21Gen2`, `e21Gen3`, `e21_f5Trunc_addEquiv`,
  `e21_f5Trunc_inf_addEquiv`).

## Formalization Notes

* Remark 19 (`main.tex` lines 819–825) writes $E_{1,2}(R)$ ($A = 1, B = 2$) while listing
  generators and group structure for the swapped curve $E_{2,1}(R)$ ($A = 2, B = 1$):
  1. Over $\mathbb{F}_5$, $|E_{1,2}(\mathbb{F}_5)| = 4$ (`natCard_e12_f5`), so
     $|E_{1,2}(R)| = 500 \neq 875$ (`natCard_e12_f5Trunc`), making
     $E_{1,2}(R) \not\simeq \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus
     \mathbb{Z}/35\mathbb{Z}$ (`e12_f5Trunc_not_addEquiv_paper_group`).
  2. The third listed point $P_3 = (\varepsilon^3 + \varepsilon + 3 : \varepsilon^3 + 3\varepsilon^2
     + 4\varepsilon + 3 : 1)$ does not lie on $E_{1,2}(R)$ (`paper_P3_not_on_e12_f5Trunc`).
  3. The infinity-part claim $E_{1,2}^\infty(R) \simeq (\mathbb{Z}/5\mathbb{Z})^{\oplus 3}$ holds
     (`e12_f5Trunc_inf_addEquiv`), and all three generators together with the full direct-sum
     decomposition hold verbatim for $E_{2,1}(R)$ (`e21_f5Trunc_addEquiv`).
-/

public section

noncomputable section

namespace Papers.arxiv_2010_15543

open scoped Polynomial

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. The finite local ring $\mathbb{F}_5[x]/(x^4)$ -/

/-- The ideal $(x^4) \subseteq \mathbb{F}_5[x]$. -/
private abbrev xFourIdeal : Ideal (Polynomial (ZMod 5)) :=
  Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) ^ 4}

/-- The finite local ring $R = \mathbb{F}_5[x]/(x^4)$ from Remark 19. -/
abbrev F5TruncPoly : Type :=
  Polynomial (ZMod 5) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) ^ 4}

/-- Explicit identification of `F5TruncPoly` with `Polynomial (ZMod 5) ⧸ Ideal.span {X ^ 4}`. -/
def f5TruncPolyEquivQuotient :
    F5TruncPoly ≃+* (Polynomial (ZMod 5) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) ^ 4}) :=
  RingEquiv.refl _

/-- Quotient ring homomorphism `Polynomial (ZMod 5) →+* F5TruncPoly`. -/
def f5TruncMk : Polynomial (ZMod 5) →+* F5TruncPoly :=
  Ideal.Quotient.mk xFourIdeal

/-- The maximal ideal generator $\varepsilon = \bar{x} \in \mathbb{F}_5[x]/(x^4)$. -/
def eps : F5TruncPoly :=
  f5TruncMk Polynomial.X

/-- In `F5TruncPoly`, $\varepsilon^4 = 0$. -/
@[simp] theorem eps_pow_four : eps ^ 4 = 0 := by
  change Ideal.Quotient.mk xFourIdeal Polynomial.X ^ 4 = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The canonical projection $\pi_R : \mathbb{F}_5[x]/(x^4) \to \mathbb{F}_5$ evaluating at `0`. -/
def f5TruncProj : F5TruncPoly →+* ZMod 5 :=
  Ideal.Quotient.lift xFourIdeal (Polynomial.evalRingHom 0) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp

@[simp] theorem f5TruncProj_mk (p : Polynomial (ZMod 5)) :
    f5TruncProj (f5TruncMk p) = p.eval 0 := by
  rfl

@[simp] theorem f5TruncProj_eps : f5TruncProj eps = 0 := by
  simp [eps]

@[simp] theorem f5TruncProj_algebraMap (c : ZMod 5) :
    f5TruncProj (algebraMap (ZMod 5) F5TruncPoly c) = c := by
  change f5TruncProj (f5TruncMk (Polynomial.C c)) = c
  simp

private lemma f5TruncMk_surjective : Function.Surjective f5TruncMk :=
  Ideal.Quotient.mk_surjective

private lemma coeff_eq_zero_of_mem_xFourIdeal {p : Polynomial (ZMod 5)}
    (hp : p ∈ xFourIdeal) (i : Fin 4) : p.coeff i.1 = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (fun h ↦ (not_le.mpr i.2 h).elim)

private lemma algebraMap_eq_mk_C (c : ZMod 5) :
    algebraMap (ZMod 5) F5TruncPoly c = f5TruncMk (Polynomial.C c) := rfl

private lemma smul_eq_algebraMap_mul (c : ZMod 5) (r : F5TruncPoly) :
    c • r = algebraMap (ZMod 5) F5TruncPoly c * r :=
  Algebra.smul_def c r

/-- Explicit `ZMod 5`-linear coordinate isomorphism `F5TruncPoly ≃ₗ[ZMod 5] (Fin 4 → ZMod 5)`
sending $c_0 + c_1 \varepsilon + c_2 \varepsilon^2 + c_3 \varepsilon^3$ to `![c₀, c₁, c₂, c₃]`. -/
def f5TruncCoords : F5TruncPoly ≃ₗ[ZMod 5] (Fin 4 → ZMod 5) :=
  LinearEquiv.ofLinearMap
    { toFun := Quotient.lift (fun (p : Polynomial (ZMod 5)) (i : Fin 4) ↦ p.coeff i.1)
        (fun p q h ↦ funext fun i ↦ by
          have hmem : p - q ∈ xFourIdeal := by
            simpa [Submodule.quotientRel_def] using h
          have hsub := coeff_eq_zero_of_mem_xFourIdeal hmem i
          rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
          exact hsub)
      map_add' := fun x y ↦ by
        obtain ⟨p, rfl⟩ := f5TruncMk_surjective x
        obtain ⟨q, rfl⟩ := f5TruncMk_surjective y
        funext i
        change (p + q).coeff i.1 = p.coeff i.1 + q.coeff i.1
        exact Polynomial.coeff_add p q i.1
      map_smul' := fun c x ↦ by
        obtain ⟨p, rfl⟩ := f5TruncMk_surjective x
        funext i
        rw [smul_eq_algebraMap_mul, algebraMap_eq_mk_C, ← map_mul]
        change (Polynomial.C c * p).coeff i.1 = c * p.coeff i.1
        exact Polynomial.coeff_C_mul p }
    { toFun := fun c ↦ c 0 • 1 + c 1 • eps + c 2 • eps ^ 2 + c 3 • eps ^ 3
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_add, smul_smul, RingHom.id_apply, smul_eq_mul] }
    (by
      apply LinearMap.ext
      intro c
      funext i
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      have hmk : c 0 • (1 : F5TruncPoly) + c 1 • eps + c 2 • eps ^ 2 + c 3 • eps ^ 3 =
          f5TruncMk (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
            Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3) := by
        simp only [smul_eq_algebraMap_mul, algebraMap_eq_mk_C, eps, map_add, map_mul, map_pow,
          mul_one]
      rw [hmk]
      change (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3).coeff i.1 =
        c i
      fin_cases i <;>
        simp [Polynomial.coeff_C, Polynomial.coeff_X])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨p, rfl⟩ := f5TruncMk_surjective x
      change p.coeff 0 • (1 : F5TruncPoly) + p.coeff 1 • eps + p.coeff 2 • eps ^ 2 +
          p.coeff 3 • eps ^ 3 = f5TruncMk p
      have hmk : p.coeff 0 • (1 : F5TruncPoly) + p.coeff 1 • eps + p.coeff 2 • eps ^ 2 +
          p.coeff 3 • eps ^ 3 =
          f5TruncMk (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
            Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
            Polynomial.C (p.coeff 3) * Polynomial.X ^ 3) := by
        simp only [smul_eq_algebraMap_mul, algebraMap_eq_mk_C, eps, map_add, map_mul, map_pow,
          mul_one]
      rw [hmk]
      change Ideal.Quotient.mk xFourIdeal _ = Ideal.Quotient.mk xFourIdeal p
      rw [Ideal.Quotient.eq]
      let r := p %ₘ ((Polynomial.X : Polynomial (ZMod 5)) ^ 4)
      let q := p /ₘ ((Polynomial.X : Polynomial (ZMod 5)) ^ 4)
      have hmon : ((Polynomial.X : Polynomial (ZMod 5)) ^ 4).Monic := Polynomial.monic_X_pow 4
      have hdiv : r + Polynomial.X ^ 4 * q = p := Polynomial.modByMonic_add_div p _
      have hdeg : r.degree < ((Polynomial.X : Polynomial (ZMod 5)) ^ 4).degree :=
        Polynomial.degree_modByMonic_lt p hmon
      have hr_eq : Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
          Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
          Polynomial.C (p.coeff 3) * Polynomial.X ^ 3 = r := by
        ext n
        have hcoeff_lt (k : ℕ) (hk : k < 4) : p.coeff k = r.coeff k := by
          rw [← hdiv, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
            ite_eq_right (fun h ↦ (not_le.mpr hk h).elim), add_zero]
        by_cases hn : n < 4
        · interval_cases n <;>
            simp [hcoeff_lt, Polynomial.coeff_C, Polynomial.coeff_X]
        · have hge : 4 ≤ n := not_lt.mp hn
          have hrn : r.coeff n = 0 := by
            refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg ?_)
            rw [Polynomial.degree_X_pow]
            exact_mod_cast hge
          rw [hrn]
          simp [Polynomial.coeff_C, Polynomial.coeff_X,
            show n ≠ 0 by omega, show 1 ≠ n by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
      rw [hr_eq, show r - p = Polynomial.X ^ 4 * (-q) by linear_combination hdiv]
      exact Ideal.mem_span_singleton.mpr ⟨-q, rfl⟩)

@[simp] theorem f5TruncCoords_mk (p : Polynomial (ZMod 5)) (i : Fin 4) :
    f5TruncCoords (f5TruncMk p) i = p.coeff i.1 := by
  rfl

@[simp] theorem f5TruncCoords_symm_apply (c : Fin 4 → ZMod 5) :
    f5TruncCoords.symm c = c 0 • 1 + c 1 • eps + c 2 • eps ^ 2 + c 3 • eps ^ 3 := by
  rfl

/-- Every element of `F5TruncPoly` is uniquely a `ZMod 5`-linear combination of `1, ε, ε², ε³`. -/
theorem f5Trunc_decomp (r : F5TruncPoly) :
    r = f5TruncCoords r 0 • 1 + f5TruncCoords r 1 • eps +
      f5TruncCoords r 2 • eps ^ 2 + f5TruncCoords r 3 • eps ^ 3 :=
  (f5TruncCoords.symm_apply_apply r).symm

/-- The canonical projection `f5TruncProj` extracts the constant coordinate `f5TruncCoords r 0`. -/
theorem f5TruncProj_eq_coords_zero (r : F5TruncPoly) :
    f5TruncProj r = f5TruncCoords r 0 := by
  obtain ⟨p, rfl⟩ := f5TruncMk_surjective r
  change p.eval 0 = p.coeff 0
  exact (Polynomial.coeff_zero_eq_eval_zero p).symm

@[simp] theorem f5TruncProj_decomp (c₀ c₁ c₂ c₃ : ZMod 5) :
    f5TruncProj (c₀ • 1 + c₁ • eps + c₂ • eps ^ 2 + c₃ • eps ^ 3) = c₀ := by
  rw [f5TruncProj_eq_coords_zero]
  change f5TruncCoords (f5TruncCoords.symm ![c₀, c₁, c₂, c₃]) 0 = c₀
  rw [f5TruncCoords.apply_symm_apply]
  rfl

/-- `F5TruncPoly` is finite. -/
scoped instance instFiniteF5TruncPoly : Finite F5TruncPoly :=
  Finite.of_equiv (Fin 4 → ZMod 5) f5TruncCoords.toEquiv.symm

/-- The cardinality of `F5TruncPoly = 𝔽₅[x]/(x⁴)` is `5 ^ 4 = 625`. -/
theorem natCard_f5TruncPoly : Nat.card F5TruncPoly = 5 ^ 4 := by
  rw [Nat.card_congr f5TruncCoords.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  decide

/-- An element of `F5TruncPoly` lies in `ker f5TruncProj` iff it is divisible by `eps`. -/
theorem f5TruncProj_eq_zero_iff_dvd_eps (r : F5TruncPoly) :
    f5TruncProj r = 0 ↔ eps ∣ r := by
  constructor
  · intro hr
    refine ⟨f5TruncCoords r 1 • 1 + f5TruncCoords r 2 • eps + f5TruncCoords r 3 • eps ^ 2, ?_⟩
    have h0 : f5TruncCoords r 0 = 0 := by rwa [← f5TruncProj_eq_coords_zero]
    conv_lhs => rw [f5Trunc_decomp r, h0, zero_smul, zero_add]
    simp only [smul_eq_algebraMap_mul]
    ring
  · rintro ⟨q, rfl⟩
    simp

/-- Any element in the maximal ideal `(eps)` of `F5TruncPoly` satisfies `n ^ 4 = 0`. -/
theorem pow_four_eq_zero_of_f5TruncProj_eq_zero {n : F5TruncPoly} (hn : f5TruncProj n = 0) :
    n ^ 4 = 0 := by
  obtain ⟨q, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps n).mp hn
  rw [mul_pow, eps_pow_four, zero_mul]

/-- An element `r : F5TruncPoly` is a unit if and only if its constant term `f5TruncProj r` is
nonzero in `ZMod 5`. -/
theorem isUnit_f5TruncPoly_iff (r : F5TruncPoly) : IsUnit r ↔ f5TruncProj r ≠ 0 := by
  constructor
  · intro hu hzero
    have h1 : IsUnit (f5TruncProj r) := hu.map f5TruncProj
    rw [hzero] at h1
    exact not_isUnit_zero h1
  · intro hne
    let c : ZMod 5 := f5TruncProj r
    let cInv : F5TruncPoly := algebraMap (ZMod 5) F5TruncPoly c⁻¹
    let n : F5TruncPoly := 1 - cInv * r
    have hn : f5TruncProj n = 0 := by
      simp [n, cInv, c, inv_mul_cancel₀ hne]
    have hn4 : n ^ 4 = 0 := pow_four_eq_zero_of_f5TruncProj_eq_zero hn
    have hmul : r * (cInv * (1 + n + n ^ 2 + n ^ 3)) = 1 := by
      have hcr : cInv * r = 1 - n := by simp [n]
      calc
        r * (cInv * (1 + n + n ^ 2 + n ^ 3))
            = (cInv * r) * (1 + n + n ^ 2 + n ^ 3) := by ring
        _ = (1 - n) * (1 + n + n ^ 2 + n ^ 3) := by rw [hcr]
        _ = 1 - n ^ 4 := by ring
        _ = 1 := by rw [hn4, sub_zero]
    exact isUnit_iff_exists_inv.mpr ⟨cInv * (1 + n + n ^ 2 + n ^ 3), hmul⟩

/-- `F5TruncPoly` is nontrivial. -/
scoped instance instNontrivialF5TruncPoly : Nontrivial F5TruncPoly :=
  ⟨⟨1, 0, fun h ↦ by
    have := congrArg f5TruncProj h
    simp only [map_one, map_zero] at this
    exact (by decide : (1 : ZMod 5) ≠ 0) this⟩⟩

/-- `F5TruncPoly = 𝔽₅[x]/(x⁴)` is a local ring. -/
scoped instance instIsLocalRingF5TruncPoly : IsLocalRing F5TruncPoly :=
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    rw [mem_nonunits_iff, isUnit_f5TruncPoly_iff, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]

/-! ### 1b. Coordinate arithmetic helpers for exact computations in `F5TruncPoly` -/

/-- Multiplication in `Fin 4 → ZMod 5` corresponding to polynomial multiplication modulo `x^4`. -/
private def mul4 (a b : Fin 4 → ZMod 5) : Fin 4 → ZMod 5 :=
  ![a 0 * b 0,
    a 0 * b 1 + a 1 * b 0,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0]

/-- Power in `Fin 4 → ZMod 5` modulo `x^4`. -/
private def pow4 (a : Fin 4 → ZMod 5) : ℕ → Fin 4 → ZMod 5
  | 0 => ![1, 0, 0, 0]
  | n + 1 => mul4 (pow4 a n) a

private lemma f5TruncCoords_zero : f5TruncCoords 0 = ![0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp

private lemma f5TruncCoords_one : f5TruncCoords 1 = ![1, 0, 0, 0] := by
  ext i
  change f5TruncCoords (f5TruncMk 1) i = ![1, 0, 0, 0] i
  rw [f5TruncCoords_mk]
  fin_cases i <;> simp [Polynomial.coeff_one]

private lemma f5TruncCoords_eps : f5TruncCoords eps = ![0, 1, 0, 0] := by
  ext i
  change f5TruncCoords (f5TruncMk Polynomial.X) i = ![0, 1, 0, 0] i
  rw [f5TruncCoords_mk]
  fin_cases i <;> simp [Polynomial.coeff_X]

private lemma f5TruncCoords_natCast (n : ℕ) :
    f5TruncCoords (n : F5TruncPoly) = ![(n : ZMod 5), 0, 0, 0] := by
  have h : (n : F5TruncPoly) = (n : ZMod 5) • 1 := by
    rw [smul_eq_algebraMap_mul, mul_one, map_natCast]
  rw [h, map_smul, f5TruncCoords_one]
  ext i; fin_cases i <;> simp

private lemma f5TruncCoords_ofNat (n : ℕ) [n.AtLeastTwo] :
    f5TruncCoords (no_index (OfNat.ofNat n) : F5TruncPoly) =
      ![(OfNat.ofNat n : ZMod 5), 0, 0, 0] := by
  simpa only [Nat.cast_ofNat] using f5TruncCoords_natCast (OfNat.ofNat n)

private lemma f5TruncCoords_mul (x y : F5TruncPoly) :
    f5TruncCoords (x * y) = mul4 (f5TruncCoords x) (f5TruncCoords y) := by
  obtain ⟨p, rfl⟩ := f5TruncMk_surjective x
  obtain ⟨q, rfl⟩ := f5TruncMk_surjective y
  ext i
  rw [← map_mul f5TruncMk, f5TruncCoords_mk]
  fin_cases i <;>
    simp [mul4, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

private lemma f5TruncCoords_pow (x : F5TruncPoly) (n : ℕ) :
    f5TruncCoords (x ^ n) = pow4 (f5TruncCoords x) n := by
  induction n with
  | zero => simpa [pow4] using f5TruncCoords_one
  | succ k ih => rw [pow_succ x k, f5TruncCoords_mul, ih, pow4]

/-! ### 2. Infinity group and Hensel surjectivity for short Weierstrass curves over `F5TruncPoly` -/

private lemma finite_ringPoint_f5Trunc (W : WeierstrassCurve F5TruncPoly) :
    Finite (RingPoint W) := by
  have h1 : Finite (ProjectiveSpace 2 F5TruncPoly) := by
    refine Finite.of_surjective
      (fun (v : {w : Fin 3 → F5TruncPoly // Module.IsUnimodular F5TruncPoly w}) ↦
        ProjectiveSpace.mk v.1 v.2) ?_
    intro p
    induction p using ProjectiveSpace.ind with
    | hmk v hv => exact ⟨⟨v, hv⟩, rfl⟩
  exact Finite.of_injective RingPoint.val RingPoint.val_injective

private lemma f5Trunc_inf_equation (A B X : F5TruncPoly) (hX : f5TruncProj X = 0) :
    (shortCurve A B).toProjective.Equation ![X, 1, X ^ 3] := by
  obtain ⟨u, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps X).mp hX
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h4 : eps ^ 4 = 0 := eps_pow_four
  linear_combination
    -(A * u ^ 7 * eps ^ 3 + B * u ^ 9 * eps ^ 5) * h4

private lemma f5Trunc_inf_eq_cube {A B X Z : F5TruncPoly}
    (hX : f5TruncProj X = 0) (hZ : f5TruncProj Z = 0)
    (heq : (shortCurve A B).toProjective.Equation ![X, 1, Z]) :
    Z = X ^ 3 := by
  obtain ⟨u, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps X).mp hX
  obtain ⟨w, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps Z).mp hZ
  rw [WeierstrassCurve.Projective.equation_iff] at heq
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
  have hZ_eq : eps * w = eps ^ 3 * (u ^ 3 + A * u * w ^ 2 + B * w ^ 3) := by
    linear_combination heq
  have hZ_sq : (eps * w) ^ 2 = 0 := by
    rw [hZ_eq]
    linear_combination eps ^ 2 * (u ^ 3 + A * u * w ^ 2 + B * w ^ 3) ^ 2 * eps_pow_four
  linear_combination heq + (A * eps * u + B * eps * w) * hZ_sq

/-- Every element of `ker (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj)` coincides with
an infinity point `P.IsInfinity`. -/
theorem mem_ker_f5TruncProj_iff_isInfinity (A B : F5TruncPoly) [(shortCurve A B).IsElliptic]
    (P : RingPoint (shortCurve A B)) :
    P ∈ (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker ↔ P.IsInfinity := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    rw [AddMonoidHom.mem_ker, RingPoint.mapAddMonoidHom_mk, RingPoint.zero_def,
      RingPoint.mk_eq_mk_iff, RingPoint.isInfinity_mk_iff, isUnit_f5TruncPoly_iff, not_not]
    constructor
    · rintro ⟨u, hu⟩
      have h2 := congrFun hu 2
      simpa [Units.smul_def] using h2.symm
    · intro hv2
      have hproj_eq := equation_map_comp f5TruncProj heq
      rw [WeierstrassCurve.Projective.equation_iff] at hproj_eq
      simp only [WeierstrassCurve.map, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
        shortCurve_a₄, shortCurve_a₆, Function.comp_apply, hv2] at hproj_eq
      have hv0 : f5TruncProj (v 0) = 0 := by
        have hcube : (f5TruncProj (v 0)) ^ 3 = 0 := by linear_combination -hproj_eq
        exact eq_zero_of_pow_eq_zero hcube
      obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hv
      have hv1_unit : IsUnit (v 1) := by
        fin_cases i
        · exact ((isUnit_f5TruncPoly_iff (v 0)).mp hi hv0).elim
        · exact hi
        · exact ((isUnit_f5TruncPoly_iff (v 2)).mp hi hv2).elim
      have hv1_ne : f5TruncProj (v 1) ≠ 0 := (isUnit_f5TruncPoly_iff (v 1)).mp hv1_unit
      refine ⟨Units.mk0 (f5TruncProj (v 1)) hv1_ne, ?_⟩
      ext j
      fin_cases j
      · simp [hv0]
      · simp [Units.smul_def]
      · simp [hv2]

private lemma bosmaLenstraT_f5Trunc_inf (A B X₁ X₂ : F5TruncPoly)
    (hX₁ : f5TruncProj X₁ = 0) (hX₂ : f5TruncProj X₂ = 0) :
    bosmaLenstraT A B ![X₁, 1, X₁ ^ 3] ![X₂, 1, X₂ ^ 3] = ![X₁ + X₂, 1, (X₁ + X₂) ^ 3] := by
  obtain ⟨u, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps X₁).mp hX₁
  obtain ⟨v, rfl⟩ := (f5TruncProj_eq_zero_iff_dvd_eps X₂).mp hX₂
  have h4 : eps ^ 4 = 0 := eps_pow_four
  ext i
  match i with
  | 0 =>
    simp only [bosmaLenstraT_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (-A * u * v * (u ^ 3 + v ^ 3) * eps
        - A * (u + v) * (u * v ^ 3 + v * u ^ 3) * eps
        - 3 * B * (u + v) * u ^ 3 * v ^ 3 * eps ^ 3
        - 3 * B * (u * v ^ 3 + v * u ^ 3) * (u ^ 3 + v ^ 3) * eps ^ 3
        + A ^ 2 * (u ^ 3 + v ^ 3) * u ^ 3 * v ^ 3 * eps ^ 5) * h4
  | 1 =>
    simp only [bosmaLenstraT_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (3 * A * u ^ 2 * v ^ 2
        + 9 * B * u * v * (u * v ^ 3 + v * u ^ 3) * eps ^ 2
        - A ^ 2 * u * v ^ 3 * (u * v ^ 3 + 2 * v * u ^ 3) * eps ^ 4
        - A ^ 2 * v * u ^ 3 * (2 * u * v ^ 3 + v * u ^ 3) * eps ^ 4
        - 3 * A * B * u ^ 3 * v ^ 3 * (u * v ^ 3 + v * u ^ 3) * eps ^ 6
        - (A ^ 3 + 9 * B ^ 2) * u ^ 6 * v ^ 6 * eps ^ 8) * h4
  | 2 =>
    simp only [bosmaLenstraT_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination
      (A * (u + v) * u ^ 3 * v ^ 3 * eps ^ 3
        + A * (u * v ^ 3 + v * u ^ 3) * (u ^ 3 + v ^ 3) * eps ^ 3
        + 3 * B * (u ^ 3 + v ^ 3) * u ^ 3 * v ^ 3 * eps ^ 5) * h4

/-- Map a triple `(c₁, c₂, c₃) : ZMod 5 × ZMod 5 × ZMod 5` to the infinity point
`[c₁ ε + c₂ ε² + c₃ ε³ : 1 : (c₁ ε)³]` on `shortCurve A B` over `F5TruncPoly`. -/
def f5TruncInfPoint (A B : F5TruncPoly) (c : ZMod 5 × ZMod 5 × ZMod 5) :
    RingPoint (shortCurve A B) :=
  let X : F5TruncPoly := c.1 • eps + c.2.1 • eps ^ 2 + c.2.2 • eps ^ 3
  RingPoint.mk (v := ![X, 1, X ^ 3])
    (IsUnit.isUnimodular_pi (i := 1) (by simp))
    (f5Trunc_inf_equation A B X (by simp [X, smul_eq_algebraMap_mul]))

theorem f5TruncInfPoint_eq_mk (A B : F5TruncPoly) (c : ZMod 5 × ZMod 5 × ZMod 5) :
    f5TruncInfPoint A B c =
      RingPoint.mk
        (v := ![c.1 • eps + c.2.1 • eps ^ 2 + c.2.2 • eps ^ 3, 1, (c.1 • eps) ^ 3])
        (IsUnit.isUnimodular_pi (i := 1) (by simp))
        (by
          have hcube : (c.1 • eps + c.2.1 • eps ^ 2 + c.2.2 • eps ^ 3) ^ 3 = (c.1 • eps) ^ 3 := by
            simp only [smul_eq_algebraMap_mul]
            linear_combination
              (3 * (algebraMap (ZMod 5) F5TruncPoly c.1) ^ 2 *
                  (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
                    algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps)
                + 3 * algebraMap (ZMod 5) F5TruncPoly c.1 *
                  (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
                    algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps) ^ 2 * eps
                + (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
                    algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps) ^ 3 * eps ^ 2) * eps_pow_four
          rw [← hcube]
          exact f5Trunc_inf_equation A B _ (by simp [smul_eq_algebraMap_mul])) := by
  rw [f5TruncInfPoint, RingPoint.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 =>
    simp only [one_smul, Matrix.cons_val, smul_eq_algebraMap_mul]
    linear_combination
      -(3 * (algebraMap (ZMod 5) F5TruncPoly c.1) ^ 2 *
          (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
            algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps)
        + 3 * algebraMap (ZMod 5) F5TruncPoly c.1 *
          (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
            algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps) ^ 2 * eps
        + (algebraMap (ZMod 5) F5TruncPoly c.2.1 +
            algebraMap (ZMod 5) F5TruncPoly c.2.2 * eps) ^ 3 * eps ^ 2) * eps_pow_four

/-- Exact additive group isomorphism
$(\mathbb{Z}/5\mathbb{Z})^3 \simeq^+ E_{A,B}^\infty(\mathbb{F}_5[x]/(x^4))$ for every elliptic
short Weierstrass curve over `F5TruncPoly`. -/
noncomputable def f5TruncInfAddEquiv (A B : F5TruncPoly) [(shortCurve A B).IsElliptic] :
    (ZMod 5 × ZMod 5 × ZMod 5) ≃+
      (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker :=
  AddEquiv.ofBijective
    ({ toFun := fun c ↦
        ⟨f5TruncInfPoint A B c,
          (mem_ker_f5TruncProj_iff_isInfinity A B _).mpr (by
            rw [f5TruncInfPoint, RingPoint.isInfinity_mk_iff, isUnit_f5TruncPoly_iff]
            simp [smul_eq_algebraMap_mul])⟩
       map_zero' := by
        apply Subtype.ext
        change f5TruncInfPoint A B 0 = 0
        rw [f5TruncInfPoint, RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
        exact ⟨1, by ext i; fin_cases i <;> simp⟩
       map_add' := fun c d ↦ by
        apply Subtype.ext
        change f5TruncInfPoint A B (c + d) = f5TruncInfPoint A B c + f5TruncInfPoint A B d
        let X₁ : F5TruncPoly := c.1 • eps + c.2.1 • eps ^ 2 + c.2.2 • eps ^ 3
        let X₂ : F5TruncPoly := d.1 • eps + d.2.1 • eps ^ 2 + d.2.2 • eps ^ 3
        let X₃ : F5TruncPoly := (c + d).1 • eps + (c + d).2.1 • eps ^ 2 + (c + d).2.2 • eps ^ 3
        have hX₁ : f5TruncProj X₁ = 0 := by simp [X₁, smul_eq_algebraMap_mul]
        have hX₂ : f5TruncProj X₂ = 0 := by simp [X₂, smul_eq_algebraMap_mul]
        have hsum : X₃ = X₁ + X₂ := by
          dsimp only [X₃, X₁, X₂, Prod.fst_add, Prod.snd_add]
          simp only [add_smul]; abel
        have hT := bosmaLenstraT_f5Trunc_inf A B X₁ X₂ hX₁ hX₂
        have hadd := RingPoint.add_eq_mk_of_bosmaLenstra (A := A) (B := B)
          (P := ![X₁, 1, X₁ ^ 3]) (Q := ![X₂, 1, X₂ ^ 3])
          (V := ![X₁ + X₂, 1, (X₁ + X₂) ^ 3])
          (IsUnit.isUnimodular_pi (i := 1) (by simp))
          (f5Trunc_inf_equation A B X₁ hX₁)
          (IsUnit.isUnimodular_pi (i := 1) (by simp))
          (f5Trunc_inf_equation A B X₂ hX₂)
          0 1 (by simp [hT])
          (IsUnit.isUnimodular_pi (i := 1) (by simp))
          (f5Trunc_inf_equation A B (X₁ + X₂) (by rw [map_add, hX₁, hX₂, add_zero]))
        symm
        change RingPoint.mk (v := ![X₁, 1, X₁ ^ 3]) _ _ +
            RingPoint.mk (v := ![X₂, 1, X₂ ^ 3]) _ _ =
          RingPoint.mk (v := ![X₃, 1, X₃ ^ 3]) _ _
        rw [hadd, RingPoint.mk_eq_mk_iff]
        exact ⟨1, by rw [one_smul, hsum]⟩ } :
      (ZMod 5 × ZMod 5 × ZMod 5) →+
        (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker)
    (by
      constructor
      · intro c d h
        have hval := congrArg Subtype.val h
        change f5TruncInfPoint A B c = f5TruncInfPoint A B d at hval
        rw [f5TruncInfPoint, f5TruncInfPoint, RingPoint.mk_eq_mk_iff] at hval
        obtain ⟨u, hu⟩ := hval
        have hu1 : (u : F5TruncPoly) = 1 := by simpa [Units.smul_def] using congrFun hu 1
        have hX : c.1 • eps + c.2.1 • eps ^ 2 + c.2.2 • eps ^ 3 =
            d.1 • eps + d.2.1 • eps ^ 2 + d.2.2 • eps ^ 3 := by
          simpa [Units.smul_def, hu1] using (congrFun hu 0).symm
        have hcoords : f5TruncCoords.symm ![0, c.1, c.2.1, c.2.2] =
            f5TruncCoords.symm ![0, d.1, d.2.1, d.2.2] := by
          simpa [f5TruncCoords_symm_apply] using hX
        have hvec := f5TruncCoords.symm.injective hcoords
        exact Prod.ext (congrFun hvec 1) (Prod.ext (congrFun hvec 2) (congrFun hvec 3))
      · rintro ⟨P, hP⟩
        have hinf : P.IsInfinity := (mem_ker_f5TruncProj_iff_isInfinity A B P).mp hP
        induction P using RingPoint.ind with
        | hmk v hv heq =>
          have hmem : RingPoint.mk hv heq ∈
              (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker := hP
          rw [AddMonoidHom.mem_ker, RingPoint.mapAddMonoidHom_mk, RingPoint.zero_def,
            RingPoint.mk_eq_mk_iff] at hmem
          obtain ⟨u₀, hu₀⟩ := hmem
          have hv0 : f5TruncProj (v 0) = 0 := by
            simpa [Units.smul_def] using (congrFun hu₀ 0).symm
          have hv1_ne : f5TruncProj (v 1) ≠ 0 := by
            have h1 : (u₀ : ZMod 5) = f5TruncProj (v 1) := by
              simpa [Units.smul_def] using congrFun hu₀ 1
            rw [← h1]
            exact u₀.ne_zero
          have hv2 : f5TruncProj (v 2) = 0 := by
            simpa [Units.smul_def] using (congrFun hu₀ 2).symm
          obtain ⟨u, hu_eq⟩ := (isUnit_f5TruncPoly_iff (v 1)).mpr hv1_ne
          let X : F5TruncPoly := (u⁻¹ : F5TruncPolyˣ) * v 0
          let Z : F5TruncPoly := (u⁻¹ : F5TruncPolyˣ) * v 2
          have hscaled : (u⁻¹ : F5TruncPolyˣ) • v = ![X, 1, Z] := by
            ext i; fin_cases i <;> simp [X, Z, Units.smul_def, ← hu_eq]
          have hscaled_eq : (shortCurve A B).toProjective.Equation ![X, 1, Z] := by
            rw [← hscaled]
            exact (shortCurve A B).toProjective.equation_smul v u⁻¹.isUnit |>.mpr heq
          have hX0 : f5TruncProj X = 0 := by simp [X, hv0]
          have hZ0 : f5TruncProj Z = 0 := by simp [Z, hv2]
          have hZ_cube : Z = X ^ 3 := f5Trunc_inf_eq_cube hX0 hZ0 hscaled_eq
          refine ⟨(f5TruncCoords X 1, f5TruncCoords X 2, f5TruncCoords X 3), ?_⟩
          apply Subtype.ext
          change f5TruncInfPoint A B (f5TruncCoords X 1, f5TruncCoords X 2, f5TruncCoords X 3) =
            RingPoint.mk hv heq
          have hX_decomp : f5TruncCoords X 1 • eps + f5TruncCoords X 2 • eps ^ 2 +
              f5TruncCoords X 3 • eps ^ 3 = X := by
            have hc0 : f5TruncCoords X 0 = 0 := by rwa [← f5TruncProj_eq_coords_zero]
            conv_rhs => rw [f5Trunc_decomp X, hc0, zero_smul, zero_add]
          rw [f5TruncInfPoint, RingPoint.mk_eq_mk_iff]
          refine ⟨u⁻¹, ?_⟩
          rw [hscaled, hZ_cube, hX_decomp])

@[simp] theorem f5TruncInfAddEquiv_apply (A B : F5TruncPoly) [(shortCurve A B).IsElliptic]
    (c : ZMod 5 × ZMod 5 × ZMod 5) :
    (f5TruncInfAddEquiv A B c : RingPoint (shortCurve A B)) = f5TruncInfPoint A B c := by
  rfl

/-- For every elliptic short Weierstrass curve over `F5TruncPoly`, the infinity subgroup is NOT
cyclic, witnessing the failure of the $\mathbb{Z}/p^e\mathbb{Z}$ cyclicity theorem over general
finite local rings of characteristic `p`. -/
theorem not_isAddCyclic_f5Trunc_inf (A B : F5TruncPoly) [(shortCurve A B).IsElliptic] :
    ¬ IsAddCyclic (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have h5g : 5 • g = 0 := by
    apply (f5TruncInfAddEquiv A B).symm.injective
    rw [map_nsmul, map_zero]
    rcases (f5TruncInfAddEquiv A B).symm g with ⟨a, b, c⟩
    have h5 : (5 : ZMod 5) = 0 := rfl
    ext <;> simp [h5]
  have hsurj : Function.Surjective (fun k : Fin 5 ↦ k.1 • g) := by
    intro x
    obtain ⟨m, rfl⟩ := hg x
    refine ⟨⟨(m % 5).toNat, by omega⟩, ?_⟩
    have hm : m = (m / 5) * 5 + ((m % 5).toNat : ℤ) := by omega
    have h5z : (5 : ℤ) • g = 0 := by
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, natCast_zsmul]
      exact h5g
    dsimp only
    conv_rhs => rw [hm, add_zsmul, mul_zsmul, h5z, zsmul_zero, zero_add, natCast_zsmul]
  have hle : Nat.card (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker ≤
      Nat.card (Fin 5) := Nat.card_le_card_of_surjective _ hsurj
  have hcard : Nat.card (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj).ker = 125 := by
    rw [Nat.card_congr (f5TruncInfAddEquiv A B).symm.toEquiv, Nat.card_eq_fintype_card]
    simp [Fintype.card_prod, ZMod.card]
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- Two-step Newton lift of a square root in `F5TruncPoly`: given `y₀ ≠ 0` in `ZMod 5` with
`y₀² = f5TruncProj r`, there exists `y : F5TruncPoly` with `f5TruncProj y = y₀` and `y² = r`. -/
private lemma hensel_lift_sq {r : F5TruncPoly} {y₀ : ZMod 5} (hy₀ : y₀ ≠ 0)
    (hmod : y₀ ^ 2 = f5TruncProj r) :
    ∃ y : F5TruncPoly, f5TruncProj y = y₀ ∧ y ^ 2 = r := by
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  let u : F5TruncPoly := algebraMap (ZMod 5) F5TruncPoly y₀
  have hu_proj : f5TruncProj u = y₀ := f5TruncProj_algebraMap y₀
  have hu2_unit : IsUnit (2 * u) := by
    rw [isUnit_f5TruncPoly_iff, map_mul, map_ofNat, hu_proj]
    exact mul_ne_zero h2ne hy₀
  obtain ⟨d₁, hd₁⟩ := (f5TruncProj_eq_zero_iff_dvd_eps (u ^ 2 - r)).mp (by
    rw [map_sub, map_pow, hu_proj, hmod, sub_self])
  let inv₁ : F5TruncPoly := (hu2_unit.unit⁻¹ : F5TruncPolyˣ)
  have hinv₁ : 2 * u * inv₁ = 1 := by
    simp [inv₁]
  let v : F5TruncPoly := u - inv₁ * (u ^ 2 - r)
  have hv_proj : f5TruncProj v = y₀ := by
    simp [v, hu_proj, hd₁]
  have hv_sq : v ^ 2 - r = eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2) := by
    calc
      v ^ 2 - r = (u ^ 2 - r) * (1 - 2 * u * inv₁) + inv₁ ^ 2 * (u ^ 2 - r) ^ 2 := by
        dsimp [v]; ring
      _ = inv₁ ^ 2 * (eps * d₁) ^ 2 := by rw [hinv₁, sub_self, mul_zero, zero_add, hd₁]
      _ = eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2) := by ring
  have hv2_unit : IsUnit (2 * v) := by
    rw [isUnit_f5TruncPoly_iff, map_mul, map_ofNat, hv_proj]
    exact mul_ne_zero h2ne hy₀
  let inv₂ : F5TruncPoly := (hv2_unit.unit⁻¹ : F5TruncPolyˣ)
  have hinv₂ : 2 * v * inv₂ = 1 := by
    simp [inv₂]
  let w : F5TruncPoly := v - inv₂ * (v ^ 2 - r)
  refine ⟨w, ?_, ?_⟩
  · simp [w, hv_proj, hv_sq]
  · rw [← sub_eq_zero]
    calc
      w ^ 2 - r = (v ^ 2 - r) * (1 - 2 * v * inv₂) + inv₂ ^ 2 * (v ^ 2 - r) ^ 2 := by
        dsimp [w]; ring
      _ = inv₂ ^ 2 * (eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2)) ^ 2 := by
        rw [hinv₂, sub_self, mul_zero, zero_add, hv_sq]
      _ = eps ^ 4 * (inv₂ ^ 2 * (inv₁ ^ 2 * d₁ ^ 2) ^ 2) := by ring
      _ = 0 := by rw [eps_pow_four, zero_mul]

/-- Two-step Newton lift of a simple root of the depressed cubic `x³ + A x + C = 0` in
`F5TruncPoly`. -/
private lemma hensel_lift_cubic {A C : F5TruncPoly} {x₀ : ZMod 5}
    (hderiv : 3 * x₀ ^ 2 + f5TruncProj A ≠ 0)
    (hmod : x₀ ^ 3 + f5TruncProj A * x₀ + f5TruncProj C = 0) :
    ∃ x : F5TruncPoly, f5TruncProj x = x₀ ∧ x ^ 3 + A * x + C = 0 := by
  let g : F5TruncPoly → F5TruncPoly := fun t ↦ t ^ 3 + A * t + C
  let g' : F5TruncPoly → F5TruncPoly := fun t ↦ 3 * t ^ 2 + A
  let x₁ : F5TruncPoly := algebraMap (ZMod 5) F5TruncPoly x₀
  have hx₁_proj : f5TruncProj x₁ = x₀ := f5TruncProj_algebraMap x₀
  have hg₁_unit : IsUnit (g' x₁) := by
    rw [isUnit_f5TruncPoly_iff]
    simpa [g', hx₁_proj, map_ofNat] using hderiv
  obtain ⟨d₁, hd₁⟩ := (f5TruncProj_eq_zero_iff_dvd_eps (g x₁)).mp (by
    simpa [g, hx₁_proj] using hmod)
  let inv₁ : F5TruncPoly := (hg₁_unit.unit⁻¹ : F5TruncPolyˣ)
  have hinv₁ : g' x₁ * inv₁ = 1 := by
    simp [inv₁]
  let h₁ : F5TruncPoly := -inv₁ * g x₁
  let x₂ : F5TruncPoly := x₁ + h₁
  have hx₂_proj : f5TruncProj x₂ = x₀ := by
    simp [x₂, h₁, hx₁_proj, hd₁]
  have hg₂_eq : g x₂ = eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2 * (3 * x₁ + h₁)) := by
    calc
      g x₂ = g x₁ * (1 - g' x₁ * inv₁) + h₁ ^ 2 * (3 * x₁ + h₁) := by
        dsimp [x₂, h₁, g, g']; ring
      _ = (-inv₁ * (eps * d₁)) ^ 2 * (3 * x₁ + h₁) := by
        rw [hinv₁, sub_self, mul_zero, zero_add]; simp [h₁, hd₁]
      _ = eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2 * (3 * x₁ + h₁)) := by ring
  have hg₂_unit : IsUnit (g' x₂) := by
    rw [isUnit_f5TruncPoly_iff]
    simpa [g', hx₂_proj, map_ofNat] using hderiv
  let inv₂ : F5TruncPoly := (hg₂_unit.unit⁻¹ : F5TruncPolyˣ)
  have hinv₂ : g' x₂ * inv₂ = 1 := by
    simp [inv₂]
  let h₂ : F5TruncPoly := -inv₂ * g x₂
  let x₃ : F5TruncPoly := x₂ + h₂
  refine ⟨x₃, ?_, ?_⟩
  · simp [x₃, h₂, hx₂_proj, hg₂_eq]
  · change g x₃ = 0
    calc
      g x₃ = g x₂ * (1 - g' x₂ * inv₂) + h₂ ^ 2 * (3 * x₂ + h₂) := by
        dsimp [x₃, h₂, g, g']; ring
      _ = (-inv₂ * (eps ^ 2 * (inv₁ ^ 2 * d₁ ^ 2 * (3 * x₁ + h₁)))) ^ 2 * (3 * x₂ + h₂) := by
        rw [hinv₂, sub_self, mul_zero, zero_add]; simp [h₂, hg₂_eq]
      _ = eps ^ 4 * ((inv₂ * (inv₁ ^ 2 * d₁ ^ 2 * (3 * x₁ + h₁))) ^ 2 * (3 * x₂ + h₂)) := by ring
      _ = 0 := by rw [eps_pow_four, zero_mul]

/-- The reduction homomorphism `RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj` is
surjective for every elliptic short Weierstrass curve over `F5TruncPoly`. -/
theorem f5TruncProj_surjective (A B : F5TruncPoly) [(shortCurve A B).IsElliptic] :
    Function.Surjective (RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj) := by
  intro Q
  rcases Q.isAffine_or_isInfinity with haff | hinf
  · obtain ⟨x₀, y₀, hQeq, rfl⟩ := (RingPoint.isAffine_iff_exists_some Q).mp haff
    have hns : ((shortCurve A B).map f5TruncProj).toAffine.Nonsingular x₀ y₀ :=
      (((shortCurve A B).map f5TruncProj).toAffine.equation_iff_nonsingular).mp hQeq
    have hEq0 : y₀ ^ 2 = x₀ ^ 3 + f5TruncProj A * x₀ + f5TruncProj B := by
      rw [map_shortCurve, WeierstrassCurve.Affine.equation_iff] at hQeq
      simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using hQeq
    by_cases hy₀ : y₀ ≠ 0
    · let x : F5TruncPoly := algebraMap (ZMod 5) F5TruncPoly x₀
      obtain ⟨y, hy_proj, hy_sq⟩ := hensel_lift_sq (r := x ^ 3 + A * x + B) hy₀ (by
        simp [x, hEq0])
      have hlift : (shortCurve A B).toAffine.Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆]
          using hy_sq
      refine ⟨RingPoint.some hlift, ?_⟩
      rw [RingPoint.mapAddMonoidHom_some, RingPoint.some_inj]
      exact ⟨f5TruncProj_algebraMap x₀, hy_proj⟩
    · have hy₀_eq : y₀ = 0 := not_ne_iff.mp hy₀
      have hderiv : 3 * x₀ ^ 2 + f5TruncProj A ≠ 0 := by
        rw [map_shortCurve, WeierstrassCurve.Affine.nonsingular_iff'] at hns
        rcases hns.2 with hX | hY
        · intro hzero
          apply hX
          simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₄]
          linear_combination -hzero
        · exfalso
          simp [shortCurve_a₁, shortCurve_a₃, hy₀_eq] at hY
      let y : F5TruncPoly := algebraMap (ZMod 5) F5TruncPoly y₀
      obtain ⟨x, hx_proj, hx_eq⟩ := hensel_lift_cubic (A := A) (C := B - y ^ 2) hderiv (by
        simp only [y, map_sub, map_pow, f5TruncProj_algebraMap]
        linear_combination -hEq0)
      have hlift : (shortCurve A B).toAffine.Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
          zero_mul, add_zero]
        linear_combination -hx_eq
      refine ⟨RingPoint.some hlift, ?_⟩
      rw [RingPoint.mapAddMonoidHom_some, RingPoint.some_inj]
      exact ⟨hx_proj, f5TruncProj_algebraMap y₀⟩
  · refine ⟨0, ?_⟩
    rw [map_zero]
    induction Q using RingPoint.ind with
    | hmk v hv heq =>
      rw [RingPoint.isInfinity_mk_iff] at hinf
      have hv2 : v 2 = 0 := by
        by_contra hne
        exact hinf (isUnit_iff_ne_zero.mpr hne)
      rw [WeierstrassCurve.Projective.equation_iff] at heq
      simp only [WeierstrassCurve.map, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
        shortCurve_a₄, shortCurve_a₆, hv2] at heq
      have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -heq : v 0 ^ 3 = 0)
      obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hv
      have hv1 : IsUnit (v 1) := by
        fin_cases i
        · exact (not_isUnit_zero (hv0 ▸ hi)).elim
        · exact hi
        · exact (not_isUnit_zero (hv2 ▸ hi)).elim
      obtain ⟨u, hu⟩ := hv1
      rw [RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
      refine ⟨u⁻¹, ?_⟩
      ext j
      match j with
      | 0 => simp [hv0]
      | 1 =>
        simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Units.smul_def,
          smul_eq_mul, ← hu, Units.inv_mul]
      | 2 => simp [hv2]

/-- Cardinality formula for every elliptic short Weierstrass curve over `F5TruncPoly`:
$|E_{A,B}(\mathbb{F}_5[x]/(x^4))| = 125 \cdot |E_{A_0,B_0}(\mathbb{F}_5)|$. -/
theorem natCard_shortCurve_f5Trunc (A B : F5TruncPoly) [(shortCurve A B).IsElliptic] :
    Nat.card (RingPoint (shortCurve A B)) =
      125 * Nat.card (shortCurve (f5TruncProj A) (f5TruncProj B)).toAffine.Point := by
  have hfin : Finite (RingPoint (shortCurve A B)) := finite_ringPoint_f5Trunc (shortCurve A B)
  let φ := RingPoint.mapAddMonoidHom (shortCurve A B) f5TruncProj
  have hsurj : Function.Surjective φ := f5TruncProj_surjective A B
  have hquot :
      (RingPoint (shortCurve A B) ⧸ φ.ker) ≃+
        RingPoint ((shortCurve A B).map f5TruncProj) :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  have hcard_mul : Nat.card φ.ker * Nat.card (RingPoint (shortCurve A B) ⧸ φ.ker) =
      Nat.card (RingPoint (shortCurve A B)) := by
    rw [← AddSubgroup.card_mul_index φ.ker, AddSubgroup.index]
  have hker : Nat.card φ.ker = 125 := by
    rw [Nat.card_congr (f5TruncInfAddEquiv A B).symm.toEquiv, Nat.card_eq_fintype_card]
    simp [Fintype.card_prod, ZMod.card]
  have hcod : Nat.card (RingPoint ((shortCurve A B).map f5TruncProj)) =
      Nat.card (shortCurve (f5TruncProj A) (f5TruncProj B)).toAffine.Point := by
    have hcast : ((shortCurve A B).map f5TruncProj) =
        shortCurve (f5TruncProj A) (f5TruncProj B) := map_shortCurve f5TruncProj A B
    have : (shortCurve (f5TruncProj A) (f5TruncProj B)).IsElliptic := hcast ▸ inferInstance
    let e := (RingPoint.castAddEquiv hcast).trans
      (RingPoint.toAffineAddEquiv (shortCurve (f5TruncProj A) (f5TruncProj B)))
    exact Nat.card_congr e.toEquiv
  rw [← hcard_mul, hker, Nat.card_congr hquot.toEquiv, hcod]

/-- Explicit equivalence between `(shortCurve A B).toAffine.Point` over `ZMod 5` and
`Option {p : ZMod 5 × ZMod 5 // p.2 ^ 2 = p.1 ^ 3 + A * p.1 + B}` for fast exact point counts. -/
private noncomputable def shortCurvePointEquivF5 (A B : ZMod 5)
    [(shortCurve A B).IsElliptic] :
    (shortCurve A B).toAffine.Point ≃
      Option {p : ZMod 5 × ZMod 5 // p.2 ^ 2 = p.1 ^ 3 + A * p.1 + B} where
  toFun
    | .zero => none
    | .some x y h =>
      some ⟨(x, y), by
        have heq := h.1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆]
          using heq⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ =>
      .some x y ((shortCurve A B).toAffine.equation_iff_nonsingular.mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        simpa [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆] using h))
  left_inv p := by cases p <;> rfl
  right_inv o := by
    rcases o with _ | ⟨⟨x, y⟩, h⟩
    · rfl
    · rfl

/-! ### 3. Erratum 5 on $E_{1,2}(R)$ (`A = 1, B = 2`) -/

/-- The curve $E_{1,2}$ (`Y²Z = X³ + XZ² + 2Z³`) is elliptic over `F5TruncPoly`. -/
scoped instance isElliptic_e12_f5Trunc : (shortCurve (1 : F5TruncPoly) 2).IsElliptic := by
  rw [isElliptic_shortCurve_iff]
  refine ⟨(isUnit_f5TruncPoly_iff 2).mpr (by rw [map_ofNat]; decide),
    (isUnit_f5TruncPoly_iff (paperDiscriminant 1 2)).mpr ?_⟩
  rw [map_paperDiscriminant, paperDiscriminant_def, map_one, map_ofNat]
  decide

/-- Over $\mathbb{F}_5$, the curve $E_{1,2}(\mathbb{F}_5)$ has exact cardinality `4` (namely
$\mathcal{O}, (1,2), (1,3), (4,0)$), not `7`. -/
theorem natCard_e12_f5 : Nat.card (shortCurve (1 : ZMod 5) 2).toAffine.Point = 4 := by
  have h12 : (shortCurve (1 : ZMod 5) 2).IsElliptic := by
    rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
    exact ⟨isUnit_iff_ne_zero.mpr (by decide), isUnit_iff_ne_zero.mpr (by decide)⟩
  rw [Nat.card_congr (shortCurvePointEquivF5 1 2), Nat.card_eq_fintype_card]
  decide

/-- Over `F5TruncPoly = 𝔽₅[x]/(x⁴)`, $|E_{1,2}(R)| = 125 \cdot 4 = 500$. -/
theorem natCard_e12_f5Trunc : Nat.card (RingPoint (shortCurve (1 : F5TruncPoly) 2)) = 500 := by
  rw [natCard_shortCurve_f5Trunc]
  have h1 : f5TruncProj (1 : F5TruncPoly) = 1 := map_one f5TruncProj
  have h2 : f5TruncProj (2 : F5TruncPoly) = 2 := map_ofNat f5TruncProj 2
  rw [h1, h2, natCard_e12_f5]

/-- **Erratum 5 (group-structure counterexample).** Because $|E_{1,2}(R)| = 500 \neq 875$,
$E_{1,2}(R)$ is NOT isomorphic to $\mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus
\mathbb{Z}/35\mathbb{Z}$. -/
theorem e12_f5Trunc_not_addEquiv_paper_group :
    IsEmpty (RingPoint (shortCurve (1 : F5TruncPoly) 2) ≃+ ZMod 5 × ZMod 5 × ZMod 35) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_e12_f5Trunc, Nat.card_eq_fintype_card] at hcard
  have h875 : Fintype.card (ZMod 5 × ZMod 5 × ZMod 35) = 875 := by
    simp [Fintype.card_prod, ZMod.card]
  omega

/-- **Erratum 5 (point-membership counterexample).** The third listed point
$(\varepsilon^3 + \varepsilon + 3 : \varepsilon^3 + 3\varepsilon^2 + 4\varepsilon + 3 : 1)$ does
not lie on $E_{1,2}(R)$. -/
theorem paper_P3_not_on_e12_f5Trunc :
    ¬ (shortCurve (1 : F5TruncPoly) 2).toProjective.Equation
        ![eps ^ 3 + eps + 3, eps ^ 3 + 3 * eps ^ 2 + 4 * eps + 3, 1] := by
  intro heq
  have hmod := equation_map_comp f5TruncProj heq
  rw [map_shortCurve, WeierstrassCurve.Projective.equation_iff] at hmod
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_mul, map_pow, map_one, map_ofNat, f5TruncProj_eps] at hmod
  revert hmod
  decide

/-- The infinity-part claim for $E_{1,2}(R)$ holds:
$E_{1,2}^\infty(R) \simeq^+ (\mathbb{Z}/5\mathbb{Z})^3$. -/
noncomputable def e12_f5Trunc_inf_addEquiv :
    (RingPoint.mapAddMonoidHom (shortCurve (1 : F5TruncPoly) 2) f5TruncProj).ker ≃+
      ZMod 5 × ZMod 5 × ZMod 5 :=
  (f5TruncInfAddEquiv 1 2).symm

/-! ### 4. Repaired Remark 19 on $E_{2,1}(R)$ (`A = 2, B = 1`) -/

/-- The curve $E_{2,1}$ (`Y²Z = X³ + 2XZ² + Z³`) is elliptic over `F5TruncPoly`. -/
scoped instance isElliptic_e21_f5Trunc : (shortCurve (2 : F5TruncPoly) 1).IsElliptic := by
  rw [isElliptic_shortCurve_iff]
  refine ⟨(isUnit_f5TruncPoly_iff 2).mpr (by rw [map_ofNat]; decide),
    (isUnit_f5TruncPoly_iff (paperDiscriminant 2 1)).mpr ?_⟩
  rw [map_paperDiscriminant, paperDiscriminant_def, map_one, map_ofNat]
  decide

/-- Over $\mathbb{F}_5$, the curve $E_{2,1}(\mathbb{F}_5)$ has exact cardinality `7`. -/
theorem natCard_e21_f5 : Nat.card (shortCurve (2 : ZMod 5) 1).toAffine.Point = 7 := by
  have h21 : (shortCurve (2 : ZMod 5) 1).IsElliptic := by
    rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
    exact ⟨isUnit_iff_ne_zero.mpr (by decide), isUnit_iff_ne_zero.mpr (by decide)⟩
  rw [Nat.card_congr (shortCurvePointEquivF5 2 1), Nat.card_eq_fintype_card]
  decide

/-- Over `F5TruncPoly = 𝔽₅[x]/(x⁴)`, $|E_{2,1}(R)| = 125 \cdot 7 = 875$. -/
theorem natCard_e21_f5Trunc : Nat.card (RingPoint (shortCurve (2 : F5TruncPoly) 1)) = 875 := by
  rw [natCard_shortCurve_f5Trunc]
  have h2 : f5TruncProj (2 : F5TruncPoly) = 2 := map_ofNat f5TruncProj 2
  have h1 : f5TruncProj (1 : F5TruncPoly) = 1 := map_one f5TruncProj
  rw [h2, h1, natCard_e21_f5]

/-- Coordinate-check helper proving equality in `F5TruncPoly` from `f5TruncCoords`. -/
private lemma eq_of_coords_eq {x y : F5TruncPoly} (h : f5TruncCoords x = f5TruncCoords y) :
    x = y :=
  f5TruncCoords.injective h

/-- Helper proving `(shortCurve 2 1).toProjective.Equation ![X, Y, Z]` via `f5TruncCoords`. -/
private lemma e21_proj_eq_of_coords {X Y Z : F5TruncPoly}
    (h : f5TruncCoords (Y ^ 2 * Z - (X ^ 3 + 2 * X * Z ^ 2 + Z ^ 3)) = ![0, 0, 0, 0]) :
    (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation ![X, Y, Z] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : Y ^ 2 * Z - (X ^ 3 + 2 * X * Z ^ 2 + Z ^ 3) = 0 :=
    eq_of_coords_eq (h.trans f5TruncCoords_zero.symm)
  linear_combination h0

/-- First generator $P_1 = (2\varepsilon^3 + \varepsilon : 1 : \varepsilon^3)$ on $E_{2,1}(R)$. -/
def e21Gen1 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![2 * eps ^ 3 + eps, 1, eps ^ 3])
    (IsUnit.isUnimodular_pi (i := 1) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

/-- Second generator $P_2 = (3\varepsilon^3 + 3\varepsilon^2 + 2\varepsilon : 1 : 3\varepsilon^3)$
on $E_{2,1}(R)$. -/
def e21Gen2 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![3 * eps ^ 3 + 3 * eps ^ 2 + 2 * eps, 1, 3 * eps ^ 3])
    (IsUnit.isUnimodular_pi (i := 1) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

/-- Third generator $P_3 = (\varepsilon^3 + \varepsilon + 3 : \varepsilon^3 + 3\varepsilon^2 +
4\varepsilon + 3 : 1)$ on $E_{2,1}(R)$. -/
def e21Gen3 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![eps ^ 3 + eps + 3, eps ^ 3 + 3 * eps ^ 2 + 4 * eps + 3, 1])
    (IsUnit.isUnimodular_pi (i := 2) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

private lemma e21Gen1_eq_inf : e21Gen1 = (f5TruncInfAddEquiv 2 1 (1, 0, 2)).1 := by
  rw [f5TruncInfAddEquiv_apply, f5TruncInfPoint_eq_mk, e21Gen1, RingPoint.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [Pi.smul_apply, one_smul, Matrix.cons_val_zero, map_add, map_smul,
      f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 1 => simp
  | 2 =>
    apply eq_of_coords_eq
    simp only [Pi.smul_apply, one_smul, Matrix.cons_val, f5TruncCoords_pow, f5TruncCoords_eps]

private lemma e21Gen2_eq_inf : e21Gen2 = (f5TruncInfAddEquiv 2 1 (2, 3, 3)).1 := by
  rw [f5TruncInfAddEquiv_apply, f5TruncInfPoint_eq_mk, e21Gen2, RingPoint.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [Pi.smul_apply, one_smul, Matrix.cons_val_zero, map_add, map_smul,
      f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 1 => simp
  | 2 =>
    apply eq_of_coords_eq
    simp only [Pi.smul_apply, one_smul, Matrix.cons_val, f5TruncCoords_mul, f5TruncCoords_pow,
      map_smul, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide

private lemma addOrderOf_zmod5_triple {c : ZMod 5 × ZMod 5 × ZMod 5} (hc : c ≠ 0) :
    addOrderOf c = 5 := by
  have h5 : 5 • c = 0 := by
    rcases c with ⟨a, b, d⟩
    have h5z : (5 : ZMod 5) = 0 := rfl
    ext <;> simp [h5z]
  have hdvd : addOrderOf c ∣ 5 := addOrderOf_dvd_of_nsmul_eq_zero h5
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5'
  · exfalso
    exact hc (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  · exact h5'

/-- `e21Gen1` has exact additive order `5` in $E_{2,1}(R)$. -/
theorem addOrderOf_e21Gen1 : addOrderOf e21Gen1 = 5 := by
  rw [e21Gen1_eq_inf, AddSubgroup.addOrderOf_coe,
    AddEquiv.addOrderOf_eq (f5TruncInfAddEquiv 2 1)]
  exact addOrderOf_zmod5_triple (by decide)

/-- `e21Gen2` has exact additive order `5` in $E_{2,1}(R)$. -/
theorem addOrderOf_e21Gen2 : addOrderOf e21Gen2 = 5 := by
  rw [e21Gen2_eq_inf, AddSubgroup.addOrderOf_coe,
    AddEquiv.addOrderOf_eq (f5TruncInfAddEquiv 2 1)]
  exact addOrderOf_zmod5_triple (by decide)

/-- Intermediate multiple $2 P_3$ on $E_{2,1}(R)$. -/
private def e21Gen3x2 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![eps + 4 * eps ^ 2 + 3 * eps ^ 3, 4 + 4 * eps + 4 * eps ^ 2, 1])
    (IsUnit.isUnimodular_pi (i := 2) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

/-- Intermediate multiple $3 P_3$ on $E_{2,1}(R)$. -/
private def e21Gen3x3 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![1 + 3 * eps + 3 * eps ^ 2, 3 + 2 * eps ^ 2 + eps ^ 3, 1])
    (IsUnit.isUnimodular_pi (i := 2) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

/-- Intermediate multiple $4 P_3$ on $E_{2,1}(R)$. -/
private def e21Gen3x4 : RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  RingPoint.mk
    (v := ![1 + eps + eps ^ 2 + 4 * eps ^ 3, 2 + 2 * eps ^ 2 + 3 * eps ^ 3, 1])
    (IsUnit.isUnimodular_pi (i := 2) (by simp))
    (e21_proj_eq_of_coords (by
      simp only [map_sub, map_add, f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one,
        f5TruncCoords_ofNat, f5TruncCoords_eps]
      decide))

/-- Helper: if `bosmaLenstraT 2 1 P Q = u • V` with `u` a unit, then `mk P + mk Q = mk V`. -/
private lemma add_eq_of_bosmaLenstraT_smul {P Q V : Fin 3 → F5TruncPoly}
    (hvP : Module.IsUnimodular F5TruncPoly P)
    (hP : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation P)
    (hvQ : Module.IsUnimodular F5TruncPoly Q)
    (hQ : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation Q)
    (hvV : Module.IsUnimodular F5TruncPoly V)
    (hV : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation V)
    {u : F5TruncPoly} (hu : IsUnit u) (heq : bosmaLenstraT 2 1 P Q = u • V) :
    RingPoint.mk hvP hP + RingPoint.mk hvQ hQ = RingPoint.mk hvV hV := by
  obtain ⟨u', rfl⟩ := hu
  have huni : Module.IsUnimodular F5TruncPoly (bosmaLenstraT 2 1 P Q) := by
    rw [heq]; exact (Units.isUnimodular_smul_iff u').mpr hvV
  have hT_eq : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation (bosmaLenstraT 2 1 P Q) := by
    rw [heq]
    exact ((shortCurve (2 : F5TruncPoly) 1).toProjective.equation_smul V u'.isUnit).mpr hV
  have hadd := RingPoint.add_eq_mk_of_bosmaLenstra (A := (2 : F5TruncPoly)) (B := 1)
    hvP hP hvQ hQ 0 1 (by simp) huni hT_eq
  rw [hadd, RingPoint.mk_eq_mk_iff]
  exact ⟨u', heq.symm⟩

/-- Helper: if `bosmaLenstraS 2 1 P Q = u • V` with `u` a unit, then `mk P + mk Q = mk V`. -/
private lemma add_eq_of_bosmaLenstraS_smul {P Q V : Fin 3 → F5TruncPoly}
    (hvP : Module.IsUnimodular F5TruncPoly P)
    (hP : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation P)
    (hvQ : Module.IsUnimodular F5TruncPoly Q)
    (hQ : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation Q)
    (hvV : Module.IsUnimodular F5TruncPoly V)
    (hV : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation V)
    {u : F5TruncPoly} (hu : IsUnit u) (heq : bosmaLenstraS 2 1 P Q = u • V) :
    RingPoint.mk hvP hP + RingPoint.mk hvQ hQ = RingPoint.mk hvV hV := by
  obtain ⟨u', rfl⟩ := hu
  have huni : Module.IsUnimodular F5TruncPoly (bosmaLenstraS 2 1 P Q) := by
    rw [heq]; exact (Units.isUnimodular_smul_iff u').mpr hvV
  have hS_eq : (shortCurve (2 : F5TruncPoly) 1).toProjective.Equation (bosmaLenstraS 2 1 P Q) := by
    rw [heq]
    exact ((shortCurve (2 : F5TruncPoly) 1).toProjective.equation_smul V u'.isUnit).mpr hV
  have hadd := RingPoint.add_eq_mk_of_bosmaLenstra (A := (2 : F5TruncPoly)) (B := 1)
    hvP hP hvQ hQ 1 0 (by simp) huni hS_eq
  rw [hadd, RingPoint.mk_eq_mk_iff]
  exact ⟨u', heq.symm⟩

private lemma e21Gen3_add_self : e21Gen3 + e21Gen3 = e21Gen3x2 := by
  refine add_eq_of_bosmaLenstraT_smul _ _ _ _ _ _ (u := 1 + 4 * eps + eps ^ 3)
    ((isUnit_f5TruncPoly_iff _).mpr (by simp)) ?_
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_zero, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 1 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 2 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide

private lemma e21Gen3x2_add_self_gen : e21Gen3x2 + e21Gen3 = e21Gen3x3 := by
  refine add_eq_of_bosmaLenstraS_smul _ _ _ _ _ _ (u := 2 + 2 * eps ^ 2 + eps ^ 3)
    ((isUnit_f5TruncPoly_iff _).mpr (by
      rw [show f5TruncProj (2 + 2 * eps ^ 2 + eps ^ 3) = 2 by simp [map_ofNat]]
      decide)) ?_
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_zero, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 1 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_neg, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 2 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide

private lemma e21Gen3x2_add_self : e21Gen3x2 + e21Gen3x2 = e21Gen3x4 := by
  refine add_eq_of_bosmaLenstraT_smul _ _ _ _ _ _ (u := 2 + eps + 2 * eps ^ 2 + 4 * eps ^ 3)
    ((isUnit_f5TruncPoly_iff _).mpr (by
      rw [show f5TruncProj (2 + eps + 2 * eps ^ 2 + 4 * eps ^ 3) = 2 by simp [map_ofNat]]
      decide)) ?_
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_zero, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 1 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide
  | 2 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraT_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, f5TruncCoords_mul,
      f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat, f5TruncCoords_eps]
    decide

private lemma e21Gen3x3_add_x4 :
    e21Gen3x3 + e21Gen3x4 = (f5TruncInfAddEquiv 2 1 (3, 3, 1)).1 := by
  rw [f5TruncInfAddEquiv_apply, f5TruncInfPoint_eq_mk]
  refine add_eq_of_bosmaLenstraS_smul _ _ _ _ _ _ (u := 1 + 3 * eps ^ 2 + eps ^ 3)
    ((isUnit_f5TruncPoly_iff _).mpr (by simp)) ?_
  ext i
  match i with
  | 0 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_zero, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_smul,
      f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat,
      f5TruncCoords_eps]
    decide
  | 1 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_neg,
      f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat,
      f5TruncCoords_eps]
    decide
  | 2 =>
    apply eq_of_coords_eq
    simp only [bosmaLenstraS_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_smul,
      f5TruncCoords_mul, f5TruncCoords_pow, f5TruncCoords_one, f5TruncCoords_ofNat,
      f5TruncCoords_eps]
    decide

/-- Explicit formula for $7 P_3$ in $E_{2,1}^\infty(R)$:
$7 P_3 = (\varepsilon^3 + 3\varepsilon^2 + 3\varepsilon : 1 : 2\varepsilon^3)$. -/
theorem seven_smul_e21Gen3 :
    7 • e21Gen3 = (f5TruncInfAddEquiv 2 1 (3, 3, 1)).1 := by
  have h2 : 2 • e21Gen3 = e21Gen3x2 := by rw [two_nsmul, e21Gen3_add_self]
  have h3 : 3 • e21Gen3 = e21Gen3x3 := by
    rw [show 3 • e21Gen3 = 2 • e21Gen3 + e21Gen3 from by
      simpa [one_nsmul] using add_nsmul e21Gen3 2 1, h2, e21Gen3x2_add_self_gen]
  have h4 : 4 • e21Gen3 = e21Gen3x4 := by
    rw [show 4 • e21Gen3 = 2 • e21Gen3 + 2 • e21Gen3 from add_nsmul e21Gen3 2 2, h2,
      e21Gen3x2_add_self]
  rw [show 7 • e21Gen3 = 3 • e21Gen3 + 4 • e21Gen3 from add_nsmul e21Gen3 3 4, h3, h4,
    e21Gen3x3_add_x4]

private lemma addOrderOf_proj_e21Gen3 :
    addOrderOf (RingPoint.mapAddMonoidHom (shortCurve (2 : F5TruncPoly) 1) f5TruncProj e21Gen3) =
      7 := by
  let φ := RingPoint.mapAddMonoidHom (shortCurve (2 : F5TruncPoly) 1) f5TruncProj
  have hcast : (shortCurve (2 : F5TruncPoly) 1).map f5TruncProj = shortCurve (2 : ZMod 5) 1 := by
    rw [map_shortCurve, map_ofNat, map_one]
  have : (shortCurve (2 : ZMod 5) 1).IsElliptic := hcast ▸ inferInstance
  let e := (RingPoint.castAddEquiv hcast).trans
    (RingPoint.toAffineAddEquiv (shortCurve (2 : ZMod 5) 1))
  have hcard : Nat.card (RingPoint ((shortCurve (2 : F5TruncPoly) 1).map f5TruncProj)) = 7 := by
    rw [Nat.card_congr e.toEquiv, natCard_e21_f5]
  have hfin_aff : Finite (shortCurve (2 : ZMod 5) 1).toAffine.Point :=
    Finite.of_equiv _ (shortCurvePointEquivF5 2 1).symm
  have hfin : Finite (RingPoint ((shortCurve (2 : F5TruncPoly) 1).map f5TruncProj)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have : Fintype (RingPoint ((shortCurve (2 : F5TruncPoly) 1).map f5TruncProj)) :=
    Fintype.ofFinite _
  have hdvd : addOrderOf (φ e21Gen3) ∣ 7 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_card
  have hne : φ e21Gen3 ≠ 0 := by
    intro h0
    have hinf : e21Gen3.IsInfinity :=
      (mem_ker_f5TruncProj_iff_isInfinity 2 1 e21Gen3).mp h0
    rw [e21Gen3, RingPoint.isInfinity_mk_iff] at hinf
    exact hinf isUnit_one
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h1 | h7
  · exact (hne (AddMonoid.addOrderOf_eq_one_iff.mp h1)).elim
  · exact h7

/-- `e21Gen3` has exact additive order `35` in $E_{2,1}(R)$. -/
theorem addOrderOf_e21Gen3 : addOrderOf e21Gen3 = 35 := by
  have h35 : 35 • e21Gen3 = 0 := by
    rw [show 35 • e21Gen3 = 5 • (7 • e21Gen3) from by simpa using mul_nsmul' e21Gen3 5 7,
      seven_smul_e21Gen3]
    change (5 • f5TruncInfAddEquiv 2 1 (3, 3, 1)).1 = 0
    rw [← map_nsmul]
    have h5z : (5 : ZMod 5) = 0 := rfl
    have h0 : 5 • ((3 : ZMod 5), (3 : ZMod 5), (1 : ZMod 5)) = 0 := by ext <;> simp [h5z]
    rw [h0, map_zero, ZeroMemClass.coe_zero]
  have hdvd35 : addOrderOf e21Gen3 ∣ 35 := addOrderOf_dvd_of_nsmul_eq_zero h35
  let φ := RingPoint.mapAddMonoidHom (shortCurve (2 : F5TruncPoly) 1) f5TruncProj
  have hdvd7 : 7 ∣ addOrderOf e21Gen3 := by
    rw [← addOrderOf_proj_e21Gen3]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have h7ne : 7 • e21Gen3 ≠ 0 := by
    rw [seven_smul_e21Gen3]
    intro h0
    have hsub : f5TruncInfAddEquiv 2 1 (3, 3, 1) = 0 := Subtype.ext h0
    have h331 : ((3 : ZMod 5), (3 : ZMod 5), (1 : ZMod 5)) = 0 :=
      (f5TruncInfAddEquiv 2 1).injective (hsub.trans (map_zero _).symm)
    exact (by decide : ((3 : ZMod 5), (3 : ZMod 5), (1 : ZMod 5)) ≠ 0) h331
  obtain ⟨k, hk⟩ := hdvd7
  have hk_dvd : k ∣ 5 := by
    rw [hk] at hdvd35
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp hdvd35
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hk_dvd with rfl | rfl
  · exfalso
    rw [mul_one] at hk
    have := addOrderOf_nsmul_eq_zero (x := e21Gen3)
    rw [hk] at this
    exact h7ne this
  · exact hk

private lemma zmod_val_add_nsmul {G : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]
    {x : G} (hx : n • x = 0) (a b : ZMod n) :
    (a + b).val • x = a.val • x + b.val • x := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : n * ((a.val + b.val) / n) + (a.val + b.val) % n = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) n
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hx, smul_zero, zero_add]

/-- **Repaired Remark 19.** Exact group isomorphism
$\mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/5\mathbb{Z} \oplus \mathbb{Z}/35\mathbb{Z}
\simeq^+ E_{2,1}(\mathbb{F}_5[x]/(x^4))$ sending $(a, b, c) \mapsto a P_1 + b P_2 + c P_3$. -/
noncomputable def e21_f5Trunc_addEquiv :
    (ZMod 5 × ZMod 5 × ZMod 35) ≃+ RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
  let f : (ZMod 5 × ZMod 5 × ZMod 35) →+ RingPoint (shortCurve (2 : F5TruncPoly) 1) :=
    { toFun := fun t ↦ t.1.val • e21Gen1 + t.2.1.val • e21Gen2 + t.2.2.val • e21Gen3
      map_zero' := by simp
      map_add' := fun s t ↦ by
        have h1 : 5 • e21Gen1 = 0 := by
          have h := addOrderOf_nsmul_eq_zero (x := e21Gen1)
          rwa [addOrderOf_e21Gen1] at h
        have h2 : 5 • e21Gen2 = 0 := by
          have h := addOrderOf_nsmul_eq_zero (x := e21Gen2)
          rwa [addOrderOf_e21Gen2] at h
        have h3 : 35 • e21Gen3 = 0 := by
          have h := addOrderOf_nsmul_eq_zero (x := e21Gen3)
          rwa [addOrderOf_e21Gen3] at h
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [zmod_val_add_nsmul h1, zmod_val_add_nsmul h2, zmod_val_add_nsmul h3]
        abel }
  AddEquiv.ofBijective f (by
      have hinj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, b, c⟩ hzero
        let φ := RingPoint.mapAddMonoidHom (shortCurve (2 : F5TruncPoly) 1) f5TruncProj
        have hproj : c.val • φ e21Gen3 = 0 := by
          have hφ := congrArg φ hzero
          simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_nsmul, map_zero] at hφ
          have hφ1 : φ e21Gen1 = 0 := by rw [e21Gen1_eq_inf]; exact (f5TruncInfAddEquiv 2 1 _).2
          have hφ2 : φ e21Gen2 = 0 := by rw [e21Gen2_eq_inf]; exact (f5TruncInfAddEquiv 2 1 _).2
          simpa [hφ1, hφ2] using hφ
        have hdvd7 : 7 ∣ c.val := by
          rw [← addOrderOf_proj_e21Gen3]
          exact addOrderOf_dvd_of_nsmul_eq_zero hproj
        obtain ⟨k, hk⟩ := hdvd7
        have hk_lt : k < 5 := by
          have hc_lt : c.val < 35 := c.val_lt
          omega
        let c' : ZMod 5 := (k : ZMod 5)
        have hc'_val : c'.val = k := ZMod.val_natCast_of_lt hk_lt
        have hinf : f5TruncInfAddEquiv 2 1
            (a.val • ((1 : ZMod 5), 0, 2) + b.val • ((2 : ZMod 5), 3, 3) +
              c'.val • ((3 : ZMod 5), 3, 1)) = 0 := by
          apply Subtype.ext
          rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul]
          change a.val • (f5TruncInfAddEquiv 2 1 (1, 0, 2)).1 +
              b.val • (f5TruncInfAddEquiv 2 1 (2, 3, 3)).1 +
              c'.val • (f5TruncInfAddEquiv 2 1 (3, 3, 1)).1 = 0
          rw [← e21Gen1_eq_inf, ← e21Gen2_eq_inf, ← seven_smul_e21Gen3, ← mul_nsmul, hc'_val,
            ← hk]
          exact hzero
        have hvec : a.val • ((1 : ZMod 5), (0 : ZMod 5), (2 : ZMod 5)) +
            b.val • ((2 : ZMod 5), (3 : ZMod 5), (3 : ZMod 5)) +
            c'.val • ((3 : ZMod 5), (3 : ZMod 5), (1 : ZMod 5)) = 0 :=
          (f5TruncInfAddEquiv 2 1).injective (hinf.trans (map_zero _).symm)
        have ha_cast : (a.val : ZMod 5) = a := ZMod.natCast_zmod_val a
        have hb_cast : (b.val : ZMod 5) = b := ZMod.natCast_zmod_val b
        have hc'_cast : (c'.val : ZMod 5) = c' := ZMod.natCast_zmod_val c'
        have heq1 : a + 2 * b + 3 * c' = 0 := by
          have := congrArg Prod.fst hvec
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at this
          simp only [nsmul_eq_mul, ha_cast, hb_cast, hc'_cast] at this
          linear_combination this
        have heq2 : 3 * b + 3 * c' = 0 := by
          have := congrArg (fun p ↦ p.2.1) hvec
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_zero,
            Prod.fst_zero] at this
          simp only [nsmul_eq_mul, ha_cast, hb_cast, hc'_cast] at this
          linear_combination this
        have heq3 : 2 * a + 3 * b + c' = 0 := by
          have := congrArg (fun p ↦ p.2.2) hvec
          simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at this
          simp only [nsmul_eq_mul, ha_cast, hb_cast, hc'_cast] at this
          linear_combination this
        have hsol : ∀ x y z : ZMod 5,
            x + 2 * y + 3 * z = 0 → 3 * y + 3 * z = 0 → 2 * x + 3 * y + z = 0 →
            x = 0 ∧ y = 0 ∧ z = 0 := by decide
        obtain ⟨ha0, hb0, hc'0⟩ := hsol a b c' heq1 heq2 heq3
        have hk0 : k = 0 := by
          rw [← hc'_val, hc'0]
          rfl
        have hc0 : c = 0 := by
          apply ZMod.val_injective 35
          simp [hk, hk0]
        exact Prod.ext ha0 (Prod.ext hb0 hc0)
      have hfin : Finite (RingPoint (shortCurve (2 : F5TruncPoly) 1)) :=
        finite_ringPoint_f5Trunc _
      have : Fintype (RingPoint (shortCurve (2 : F5TruncPoly) 1)) := Fintype.ofFinite _
      refine ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩ |>.2⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_e21_f5Trunc,
        Nat.card_eq_fintype_card]
      simp [Fintype.card_prod, ZMod.card])

@[simp] theorem e21_f5Trunc_addEquiv_apply (t : ZMod 5 × ZMod 5 × ZMod 35) :
    e21_f5Trunc_addEquiv t =
      t.1.val • e21Gen1 + t.2.1.val • e21Gen2 + t.2.2.val • e21Gen3 := by
  rfl

/-- The infinity subgroup of $E_{2,1}(R)$ is isomorphic to $(\mathbb{Z}/5\mathbb{Z})^3$. -/
noncomputable def e21_f5Trunc_inf_addEquiv :
    (RingPoint.mapAddMonoidHom (shortCurve (2 : F5TruncPoly) 1) f5TruncProj).ker ≃+
      ZMod 5 × ZMod 5 × ZMod 5 :=
  (f5TruncInfAddEquiv 2 1).symm

end Papers.arxiv_2010_15543
