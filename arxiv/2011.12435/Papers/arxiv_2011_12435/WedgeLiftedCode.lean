module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Amy Kanne, Ray Li, Mary
   Wootters, "Wedge-Lifted Codes", arXiv:2011.12435 (v1), https://arxiv.org/abs/2011.12435v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12435.Preliminaries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Wedge-Lifted Codes and Coset Bad-Monomial Characterization

This module formalizes Sections 3.1 and 3.2 of *Wedge-Lifted Codes* (Hastings, Kanne, Li, and
Wootters, `arXiv:2011.12435v1`, `wedge.tex` and `cosets.tex` lines 1–60) under standard Lean
axioms:

1. **Wedges and wedge restrictions (Definitions 3.2 and 3.3)**:
   the parameterized affine line $L_{\vec{p}, \alpha}(T) = (T, \alpha(T - x) + y)$, the point set
   $W_{H, \vec{p}}$ of a wedge through $\vec{p} = (x, y)$ with slopes $H \subseteq \mathbb{F}_q$,
   the wedge restriction $P|_{W_{H, \vec{p}}} = \sum_{\alpha \in H} \sum_{T \in \mathbb{F}_q}
   P(T, \alpha(T - x) + y)$, its linearity, and its equivalence with the point-sum
   $\sum_{\vec{q} \in W_{H, \vec{p}}} P(\vec{q})$ when $|H|$ is odd and
   $\mathrm{char}(\mathbb{F}_q) = 2$.
2. **Wedge-lifted codes, rate bound, and disjoint repair groups (Definitions 3.4–3.5,
   Observation 3.6, Proposition 3.7)**:
   the $(\mathcal{H}, q)$ wedge-lifted code $\mathcal{C} \subseteq \mathbb{F}_q^{\mathbb{F}_q^2}$,
   $(\mathcal{H}, q)$-good and $(\mathcal{H}, q)$-bad bivariate monomials $X^a Y^b$, the redundancy
   upper bound $K^\perp(\mathcal{C}) \le |\mathrm{Bad}(\mathcal{H}, q)|$, and the
   $|\mathcal{H}|$-disjoint repair group property via pairwise disjoint additive repair groups
   $W_{H, \vec{p}} \setminus \{\vec{p}\}$.
3. **Multiplicative coset collections and bad-monomial characterization (Fact 3.8, Lemma 3.9,
   Lemma 3.10, Corollary 3.11)**:
   the partition $\mathcal{H} = \{gH : g \in \mathbb{F}_q^\times\}$ of $\mathbb{F}_q^\times$ into
   $(q - 1) / |H|$ cosets of odd size $|H|$ in characteristic $2$, the subgroup power-sum identity
   $\sum_{\alpha \in H} \alpha^n$, and the complete characterization of $(\mathcal{H}, q)$-bad
   monomials $X^a Y^b$ ($0 \le a, b \le q - 1$) by $a \vee b = q - 1$ and the existence of
   $i \equiv b \pmod{|H|}$ with $i \le_2 (a \wedge b)$.

## Main declarations

* `Papers.arxiv_2011_12435.wedgeLine`, `Papers.arxiv_2011_12435.wedgePoints`,
  `Papers.arxiv_2011_12435.wedgeRestriction`,
  `Papers.arxiv_2011_12435.wedgeRestriction_eq_sum_wedgePoints`.
* `Papers.arxiv_2011_12435.wedgeLiftedCode`,
  `Papers.arxiv_2011_12435.mem_wedgeLiftedCode_iff`,
  `Papers.arxiv_2011_12435.mem_wedgeLiftedCode_iff_reduced`.
* `Papers.arxiv_2011_12435.bivarMonomial`,
  `Papers.arxiv_2011_12435.IsWedgeGoodMonomial`,
  `Papers.arxiv_2011_12435.IsWedgeBadMonomial`,
  `Papers.arxiv_2011_12435.badMonomialSet`,
  `Papers.arxiv_2011_12435.codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet`.
* `Papers.arxiv_2011_12435.wedgeLiftedCode_finset_sum_repair`,
  `Papers.arxiv_2011_12435.hasDisjointRepairGroupProperty_wedgeLiftedCode`.
* `Papers.arxiv_2011_12435.unitCosets`,
  `Papers.arxiv_2011_12435.card_unitCosets`,
  `Papers.arxiv_2011_12435.pairwiseDisjoint_unitCosets`,
  `Papers.arxiv_2011_12435.odd_card_subgroup_units`,
  `Papers.arxiv_2011_12435.sum_subgroup_pow_eq`.
* `Papers.arxiv_2011_12435.isWedgeBadMonomial_unitCosets_iff_of_pos_of_sum_lt`,
  `Papers.arxiv_2011_12435.isWedgeBadMonomial_unitCosets_top`,
  `Papers.arxiv_2011_12435.isWedgeBadMonomial_unitCosets_iff`.
-/

public section

noncomputable section

open Finset MvPolynomial Polynomial Submodule
open scoped BigOperators

namespace Papers.arxiv_2011_12435

/-! ### 1. Wedges and Wedge Restrictions (Definitions 3.2 and 3.3) -/

section Wedges

/-- The parameterized affine line $T \mapsto (T, \alpha (T - x) + y)$ passing through
$\vec{p} = (x, y) \in F^2$ with slope $\alpha \in F$. -/
def wedgeLine {F : Type*} [Ring F] (p : F × F) (α : F) : F → F × F :=
  fun T ↦ (T, α * (T - p.1) + p.2)

/-- Evaluation formula for `wedgeLine`. -/
@[simp, grind =]
theorem wedgeLine_apply {F : Type*} [Ring F] (p : F × F) (α T : F) :
    wedgeLine p α T = (T, α * (T - p.1) + p.2) :=
  (rfl)

/-- Every line `wedgeLine p α` passes through `p` at `T = p.1`. -/
theorem wedgeLine_self {F : Type*} [Ring F] (p : F × F) (α : F) :
    wedgeLine p α p.1 = p := by
  simp [wedgeLine]

/-- Each parameterized line `wedgeLine p α` is injective. -/
theorem wedgeLine_injective {F : Type*} [Ring F] (p : F × F) (α : F) :
    Function.Injective (wedgeLine p α) := by
  intro T₁ T₂ h
  exact congrArg Prod.fst h

/-- Over a field, two wedge lines through `p` with distinct slopes intersect only at `p`. -/
theorem wedgeLine_eq_iff_of_ne {F : Type*} [Field F] {p : F × F} {α₁ α₂ : F}
    (hα : α₁ ≠ α₂) (T₁ T₂ : F) :
    wedgeLine p α₁ T₁ = wedgeLine p α₂ T₂ ↔ T₁ = p.1 ∧ T₂ = p.1 := by
  constructor
  · intro h
    have hT : T₁ = T₂ := congrArg Prod.fst h
    subst hT
    have hy : α₁ * (T₁ - p.1) + p.2 = α₂ * (T₁ - p.1) + p.2 := congrArg Prod.snd h
    have hmul : (α₁ - α₂) * (T₁ - p.1) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact absurd (sub_eq_zero.mp h0) hα
    · exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h1⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The finite set of points $W_{H, \vec{p}} \subseteq F^2$ lying on the affine lines through
$\vec{p}$ with slope in $H \subseteq F$. -/
def wedgePoints {F : Type*} [Ring F] [Fintype F] (H : Finset F) (p : F × F) : Finset (F × F) := by
  classical
  exact H.biUnion fun α ↦ Finset.univ.image (wedgeLine p α)

/-- Membership characterization for `wedgePoints`. -/
@[simp, grind =]
theorem mem_wedgePoints_iff {F : Type*} [Ring F] [Fintype F] {H : Finset F} {p q : F × F} :
    q ∈ wedgePoints H p ↔ ∃ α ∈ H, ∃ T : F, wedgeLine p α T = q := by
  classical
  simp [wedgePoints]

/-- If $H$ is nonempty, the basepoint $\vec{p}$ belongs to $W_{H, \vec{p}}$. -/
theorem self_mem_wedgePoints {F : Type*} [Ring F] [Fintype F]
    {H : Finset F} (hH : H.Nonempty) (p : F × F) :
    p ∈ wedgePoints H p := by
  obtain ⟨α, hα⟩ := hH
  exact mem_wedgePoints_iff.mpr ⟨α, hα, p.1, wedgeLine_self p α⟩

/-- **Definition 3.3 (Wedge restriction)**: for a bivariate polynomial $P \in F[X_0, X_1]$,
slope set $H \subseteq F$, and basepoint $\vec{p} = (x, y) \in F^2$, the wedge restriction
$P|_{W_{H, \vec{p}}} = \sum_{\alpha \in H} \sum_{T \in F} P(T, \alpha(T - x) + y)$. -/
def wedgeRestriction {F : Type*} [CommRing F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) : F :=
  ∑ α ∈ H, ∑ T : F, evalBivar F P (wedgeLine p α T)

/-- Definitional formula for `wedgeRestriction`. -/
theorem wedgeRestriction_def {F : Type*} [CommRing F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction P H p = ∑ α ∈ H, ∑ T : F, evalBivar F P (wedgeLine p α T) :=
  (rfl)

/-- Over a finite field, the inner sum in `wedgeRestriction` equals the sum of evaluations of the
univariate line restriction $P|_{L_{\vec{p}, \alpha}}$. -/
theorem wedgeRestriction_eq_sum_polyLineRestriction {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction P H p =
      ∑ α ∈ H, ∑ T : F, (polyLineRestriction P (wedgeLine p α)).eval T := by
  simp [wedgeRestriction_def]

@[simp]
theorem wedgeRestriction_zero {F : Type*} [CommRing F] [Fintype F]
    (H : Finset F) (p : F × F) :
    wedgeRestriction (0 : MvPolynomial (Fin 2) F) H p = 0 := by
  simp [wedgeRestriction_def]

@[simp]
theorem wedgeRestriction_add {F : Type*} [CommRing F] [Fintype F]
    (P Q : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction (P + Q) H p = wedgeRestriction P H p + wedgeRestriction Q H p := by
  simp [wedgeRestriction_def, Finset.sum_add_distrib]

@[simp]
theorem wedgeRestriction_smul {F : Type*} [CommRing F] [Fintype F]
    (c : F) (P : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction (c • P) H p = c * wedgeRestriction P H p := by
  simp [wedgeRestriction_def, Finset.mul_sum]

@[simp]
theorem wedgeRestriction_sub {F : Type*} [CommRing F] [Fintype F]
    (P Q : MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction (P - Q) H p = wedgeRestriction P H p - wedgeRestriction Q H p := by
  simp [wedgeRestriction_def, Finset.sum_sub_distrib]

theorem wedgeRestriction_sum {F ι : Type*} [CommRing F] [Fintype F]
    (s : Finset ι) (P : ι → MvPolynomial (Fin 2) F) (H : Finset F) (p : F × F) :
    wedgeRestriction (∑ i ∈ s, P i) H p = ∑ i ∈ s, wedgeRestriction (P i) H p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- When $|H|$ is odd and $\mathrm{char}(F) = 2$, the wedge restriction $P|_{W_{H, \vec{p}}}$
equals the sum of $P(\vec{q})$ over all points $\vec{q} \in W_{H, \vec{p}}$. -/
theorem wedgeRestriction_eq_sum_wedgePoints {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (P : MvPolynomial (Fin 2) F) {H : Finset F} (hodd : Odd #H) (p : F × F) :
    wedgeRestriction P H p = ∑ q ∈ wedgePoints H p, evalBivar F P q := by
  classical
  have hH_ne : H.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hodd.pos.ne')
  have hp_mem : p ∈ wedgePoints H p := self_mem_wedgePoints hH_ne p
  have hsplit :
      wedgeRestriction P H p =
        (∑ α ∈ H, evalBivar F P (wedgeLine p α p.1)) +
          ∑ α ∈ H, ∑ T ∈ Finset.univ.erase p.1, evalBivar F P (wedgeLine p α T) := by
    rw [wedgeRestriction_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact (Finset.add_sum_erase Finset.univ
      (fun T ↦ evalBivar F P (wedgeLine p α T)) (Finset.mem_univ p.1)).symm
  have hcenter : (∑ α ∈ H, evalBivar F P (wedgeLine p α p.1)) = evalBivar F P p := by
    simp only [wedgeLine_self, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := hodd
    have hcard : (#H : F) = 1 := by
      rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2]
      ring
    rw [hcard, one_mul]
  have hrest :
      (∑ α ∈ H, ∑ T ∈ Finset.univ.erase p.1, evalBivar F P (wedgeLine p α T)) =
        ∑ q ∈ (wedgePoints H p).erase p, evalBivar F P q := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun x : F × F ↦ wedgeLine p x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rw [Finset.mem_product, Finset.mem_erase] at hx
      rw [Finset.mem_erase]
      refine ⟨fun hEq ↦ hx.2.1 (congrArg Prod.fst hEq), ?_⟩
      exact mem_wedgePoints_iff.mpr ⟨x.1, hx.1, x.2, rfl⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_erase] at hx₁ hx₂
      have hT : x₁.2 = x₂.2 := congrArg Prod.fst hEq
      have hy : x₁.1 * (x₁.2 - p.1) + p.2 = x₂.1 * (x₂.2 - p.1) + p.2 := congrArg Prod.snd hEq
      rw [← hT] at hy
      have hmul : (x₁.1 - x₂.1) * (x₁.2 - p.1) = 0 := by linear_combination hy
      have hα : x₁.1 = x₂.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx₁.2.1))
      exact Prod.ext hα hT
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_erase, mem_wedgePoints_iff] at hq
      obtain ⟨hq_ne, α, hα, T, rfl⟩ := hq
      have hT_ne : T ≠ p.1 := by
        rintro rfl
        exact hq_ne (wedgeLine_self p α)
      refine ⟨(α, T), ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨hα, Finset.mem_erase.mpr ⟨hT_ne, Finset.mem_univ T⟩⟩
  rw [hsplit, hcenter, hrest, Finset.add_sum_erase _ _ hp_mem]

end Wedges

/-! ### 2. Wedge-Lifted Codes, Rate Bound, and Disjoint Repair Groups
(Definitions 3.4–3.5, Observation 3.6, Proposition 3.7) -/

section WedgeLiftedCode

/-- The submodule of bivariate polynomials $P \in F[X_0, X_1]$ whose wedge restriction vanishes on
every wedge $W_{H, \vec{p}}$ with $H \in \mathcal{H}$ and $\vec{p} \in F^2$. -/
private def wedgeVanishingSubmodule (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) : Submodule F (MvPolynomial (Fin 2) F) where
  carrier := {P | ∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction P H p = 0}
  zero_mem' _ _ _ := wedgeRestriction_zero _ _
  add_mem' {P Q} hP hQ H hH p := by rw [wedgeRestriction_add, hP H hH p, hQ H hH p, add_zero]
  smul_mem' c {P} hP H hH p := by rw [wedgeRestriction_smul, hP H hH p, mul_zero]

/-- **Definition 3.4 (Wedge-lifted code)**: for a collection $\mathcal{H}$ of subsets of a finite
field $F$, the $(\mathcal{H}, |F|)$ wedge-lifted code is the linear code
$\mathcal{C} \subseteq F^{F^2}$ of evaluations $\mathrm{eval}_F(P)$ of polynomials
$P \in F[X_0, X_1]$ whose wedge restriction vanishes on every $W_{H, \vec{p}}$ with
$H \in \mathcal{H}$ and $\vec{p} \in F^2$. -/
def wedgeLiftedCode (F : Type*) [Field F] [Fintype F]
    (𝓗 : Finset (Finset F)) : TauCeti.LinearCode F (F × F) :=
  (wedgeVanishingSubmodule F 𝓗).map (evalBivar F)

/-- Membership characterization for `wedgeLiftedCode`. -/
theorem mem_wedgeLiftedCode_iff {F : Type*} [Field F] [Fintype F]
    {𝓗 : Finset (Finset F)} {c : (F × F) → F} :
    c ∈ wedgeLiftedCode F 𝓗 ↔
      ∃ P : MvPolynomial (Fin 2) F,
        (∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction P H p = 0) ∧
        evalBivar F P = c :=
  Submodule.mem_map

/-- Over a finite field $F$, membership in `wedgeLiftedCode F 𝓗` can be witnessed by a reduced
bivariate polynomial of individual degree at most $|F| - 1$ in each variable. -/
theorem mem_wedgeLiftedCode_iff_reduced {F : Type*} [Field F] [Fintype F]
    {𝓗 : Finset (Finset F)} {c : (F × F) → F} :
    c ∈ wedgeLiftedCode F 𝓗 ↔
      ∃ P ∈ TauCeti.reducedMvPolySubmodule F 2,
        (∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction P H p = 0) ∧
        evalBivar F P = c := by
  rw [mem_wedgeLiftedCode_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    let Q := (reducedBivarEvalEquiv F).symm (evalBivar F P)
    have heval : evalBivar F Q.1 = evalBivar F P := by
      ext p
      simp [Q]
    refine ⟨Q.1, Q.2, ?_, heval⟩
    intro H hH p
    have hres : wedgeRestriction Q.1 H p = wedgeRestriction P H p := by
      simp only [wedgeRestriction_def, heval]
    rw [hres, hP H hH p]
  · rintro ⟨P, _, hP, rfl⟩
    exact ⟨P, hP, rfl⟩

/-- The bivariate monomial $X^a Y^b \in F[X_0, X_1]$. -/
def bivarMonomial (F : Type*) [CommSemiring F] (a b : ℕ) : MvPolynomial (Fin 2) F :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b

/-- Definitional formula for `bivarMonomial`. -/
theorem bivarMonomial_def (F : Type*) [CommSemiring F] (a b : ℕ) :
    bivarMonomial F a b = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :=
  (rfl)

/-- Evaluating `bivarMonomial F a b` at `(x, y)` yields `x ^ a * y ^ b`. -/
@[grind =]
theorem evalBivar_bivarMonomial (F : Type*) [CommSemiring F] (a b : ℕ) (p : F × F) :
    evalBivar F (bivarMonomial F a b) p = p.1 ^ a * p.2 ^ b := by
  simp [bivarMonomial]

/-- Expression of `bivarMonomial F a b` as a single monic `MvPolynomial.monomial`. -/
theorem bivarMonomial_eq_monomial (F : Type*) [CommSemiring F] (a b : ℕ) :
    bivarMonomial F a b =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b]) (1 : F) := by
  have hexp :
      Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b =
        Finsupp.equivFunOnFinite.symm ![a, b] := by
    refine Finsupp.ext fun j ↦ ?_
    fin_cases j <;> simp
  simp only [bivarMonomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, hexp]

/-- A bivariate monomial $X^a Y^b$ with $a, b < |F|$ lies in
`TauCeti.reducedMvPolySubmodule F 2`. -/
theorem bivarMonomial_mem_reducedMvPolySubmodule {F : Type*} [Field F] [Fintype F]
    {a b : ℕ} (ha : a < Fintype.card F) (hb : b < Fintype.card F) :
    bivarMonomial F a b ∈ TauCeti.reducedMvPolySubmodule F 2 := by
  rw [bivarMonomial_eq_monomial, TauCeti.mem_reducedMvPolySubmodule_iff]
  intro d hd j
  have hd' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hd'
  fin_cases j <;> simpa

/-- **Definition 3.5 ($(\mathcal{H}, q)$-good monomials)**: a monomial $X^a Y^b$ is
$(\mathcal{H}, q)$-good if its wedge restriction vanishes on every $W_{H, \vec{p}}$ with
$H \in \mathcal{H}$ and $\vec{p} \in F^2$. -/
def IsWedgeGoodMonomial (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) (a b : ℕ) : Prop :=
  ∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction (bivarMonomial F a b) H p = 0

/-- Definitional formula for `IsWedgeGoodMonomial`. -/
theorem isWedgeGoodMonomial_def (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) (a b : ℕ) :
    IsWedgeGoodMonomial F 𝓗 a b =
      ∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction (bivarMonomial F a b) H p = 0 :=
  (rfl)

/-- Unfolding equivalence for `IsWedgeGoodMonomial`. -/
@[simp, grind =]
theorem isWedgeGoodMonomial_iff {F : Type*} [CommRing F] [Fintype F]
    {𝓗 : Finset (Finset F)} {a b : ℕ} :
    IsWedgeGoodMonomial F 𝓗 a b ↔
      ∀ H ∈ 𝓗, ∀ p : F × F, wedgeRestriction (bivarMonomial F a b) H p = 0 :=
  Iff.rfl

/-- **Definition 3.5 ($(\mathcal{H}, q)$-bad monomials)**: a monomial $X^a Y^b$ is
$(\mathcal{H}, q)$-bad if it is not $(\mathcal{H}, q)$-good. -/
def IsWedgeBadMonomial (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) (a b : ℕ) : Prop :=
  ¬ IsWedgeGoodMonomial F 𝓗 a b

/-- Definitional formula for `IsWedgeBadMonomial`. -/
theorem isWedgeBadMonomial_def (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) (a b : ℕ) :
    IsWedgeBadMonomial F 𝓗 a b = ¬ IsWedgeGoodMonomial F 𝓗 a b :=
  (rfl)

/-- Existential characterization of `IsWedgeBadMonomial`. -/
@[simp, grind =]
theorem isWedgeBadMonomial_iff {F : Type*} [CommRing F] [Fintype F]
    {𝓗 : Finset (Finset F)} {a b : ℕ} :
    IsWedgeBadMonomial F 𝓗 a b ↔
      ∃ H ∈ 𝓗, ∃ p : F × F, wedgeRestriction (bivarMonomial F a b) H p ≠ 0 := by
  unfold IsWedgeBadMonomial IsWedgeGoodMonomial
  push Not
  rfl

/-- The evaluation of every $(\mathcal{H}, q)$-good monomial belongs to the $(\mathcal{H}, q)$
wedge-lifted code. -/
theorem evalBivar_bivarMonomial_mem_wedgeLiftedCode {F : Type*} [Field F] [Fintype F]
    {𝓗 : Finset (Finset F)} {a b : ℕ} (h : IsWedgeGoodMonomial F 𝓗 a b) :
    evalBivar F (bivarMonomial F a b) ∈ wedgeLiftedCode F 𝓗 :=
  mem_wedgeLiftedCode_iff.mpr ⟨bivarMonomial F a b, h, rfl⟩

/-- The finite set of exponent pairs $(a, b) \in \{0, \dots, |F| - 1\}^2$ for which the monomial
$X^a Y^b$ is $(\mathcal{H}, |F|)$-bad. -/
def badMonomialSet (F : Type*) [CommRing F] [Fintype F]
    (𝓗 : Finset (Finset F)) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range (Fintype.card F) ×ˢ Finset.range (Fintype.card F)).filter
    fun ab ↦ IsWedgeBadMonomial F 𝓗 ab.1 ab.2

/-- Membership characterization for `badMonomialSet`. -/
@[simp, grind =]
theorem mem_badMonomialSet_iff {F : Type*} [CommRing F] [Fintype F]
    {𝓗 : Finset (Finset F)} {ab : ℕ × ℕ} :
    ab ∈ badMonomialSet F 𝓗 ↔
      ab.1 < Fintype.card F ∧ ab.2 < Fintype.card F ∧ IsWedgeBadMonomial F 𝓗 ab.1 ab.2 := by
  classical
  simp [badMonomialSet, and_assoc]

/-- **Observation 3.6 (`lem:rate`)**: for any $(\mathcal{H}, q)$ wedge-lifted code $\mathcal{C}$,
the redundancy of $\mathcal{C}$ is at most the number of $(\mathcal{H}, q)$-bad monomials. -/
theorem codeRedundancy_wedgeLiftedCode_le_card_badMonomialSet
    (F : Type*) [Field F] [Fintype F] (𝓗 : Finset (Finset F)) :
    codeRedundancy (wedgeLiftedCode F 𝓗) ≤ #(badMonomialSet F 𝓗) := by
  classical
  let univBox := Finset.range (Fintype.card F) ×ˢ Finset.range (Fintype.card F)
  let goodSet := univBox.filter fun ab ↦ ¬ IsWedgeBadMonomial F 𝓗 ab.1 ab.2
  have hsum_card : #(badMonomialSet F 𝓗) + #goodSet = Fintype.card (F × F) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := univBox) (p := fun ab : ℕ × ℕ ↦ IsWedgeBadMonomial F 𝓗 ab.1 ab.2)
    have huniv_card : #univBox = Fintype.card (F × F) := by
      simp [univBox, Fintype.card_prod]
    simpa [badMonomialSet, goodSet, huniv_card] using hpart
  let idxMap : goodSet → {i // i ∈ TauCeti.reducedExponents (Fintype.card F) 2} := fun ab ↦
    ⟨![ab.1.1, ab.1.2], by
      have hab := (Finset.mem_filter.mp ab.2).1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      rw [TauCeti.mem_reducedExponents_iff]
      intro j
      fin_cases j <;> simp [hab]⟩
  have hidx_inj : Function.Injective idxMap := by
    intro ab₁ ab₂ h
    have hval := congrArg Subtype.val h
    have h1 : ab₁.1.1 = ab₂.1.1 := congrFun hval 0
    have h2 : ab₁.1.2 = ab₂.1.2 := congrFun hval 1
    exact Subtype.ext (Prod.ext h1 h2)
  let b : Module.Basis {i // i ∈ TauCeti.reducedExponents (Fintype.card F) 2} F ((F × F) → F) :=
    (TauCeti.reducedMvPolyBasis F 2).map (reducedBivarEvalEquiv F)
  have hb_apply :
      ∀ ab : goodSet, b (idxMap ab) = evalBivar F (bivarMonomial F ab.1.1 ab.1.2) := by
    intro ab
    ext p
    simp [b, idxMap, bivarMonomial_eq_monomial]
  let v : goodSet → ((F × F) → F) := fun ab ↦ evalBivar F (bivarMonomial F ab.1.1 ab.1.2)
  have hli : LinearIndependent F v := by
    have hli' : LinearIndependent F (b ∘ idxMap) := b.linearIndependent.comp idxMap hidx_inj
    simpa only [v, Function.comp_def, hb_apply] using hli'
  have hspan_le : Submodule.span F (Set.range v) ≤ wedgeLiftedCode F 𝓗 := by
    rw [Submodule.span_le]
    rintro _ ⟨ab, rfl⟩
    have hgood : IsWedgeGoodMonomial F 𝓗 ab.1.1 ab.1.2 := by
      have hnot := (Finset.mem_filter.mp ab.2).2
      simpa [IsWedgeBadMonomial] using hnot
    exact evalBivar_bivarMonomial_mem_wedgeLiftedCode hgood
  have hcard_le : #goodSet ≤ Module.finrank F (wedgeLiftedCode F 𝓗) := by
    have hspan_rank : Module.finrank F (Submodule.span F (Set.range v)) = #goodSet := by
      rw [finrank_span_eq_card hli, Fintype.card_coe]
    rw [← hspan_rank]
    exact Submodule.finrank_mono hspan_le
  refine codeRedundancy_le_of_le_finrank ?_
  omega

/-- **Proposition 3.7 (`prop:repaircount`, additive repair-group form)**: over a finite field $F$
of characteristic $2$, if $\mathcal{H}$ is a collection of pairwise disjoint subsets of $F$ each of
odd cardinality, then every coordinate $\vec{p} \in F^2$ is recovered as the sum over each of the
pairwise disjoint sets $W_{H, \vec{p}} \setminus \{\vec{p}\}$ ($H \in \mathcal{H}$). -/
theorem wedgeLiftedCode_finset_sum_repair {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {𝓗 : Finset (Finset F)}
    (hdisj : (𝓗 : Set (Finset F)).PairwiseDisjoint id)
    (hodd : ∀ H ∈ 𝓗, Odd #H) :
    ∀ p : F × F, ∃ S : Finset F → Finset (F × F),
      (∀ H ∈ 𝓗, p ∉ S H) ∧
      (𝓗 : Set (Finset F)).PairwiseDisjoint S ∧
      ∀ c ∈ wedgeLiftedCode F 𝓗, ∀ H ∈ 𝓗, ∑ q ∈ S H, c q = c p := by
  classical
  intro p
  refine ⟨fun H ↦ (wedgePoints H p).erase p, fun _ _ ↦ Finset.notMem_erase p _, ?_, ?_⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [Finset.mem_erase, mem_wedgePoints_iff] at hq₁ hq₂
    obtain ⟨hq_ne, α₁, hα₁, T₁, rfl⟩ := hq₁
    obtain ⟨_, α₂, hα₂, T₂, hEq⟩ := hq₂
    by_cases hα_eq : α₁ = α₂
    · subst hα_eq
      exact Finset.disjoint_left.mp (hdisj hH₁ hH₂ hne) hα₁ hα₂
    · have hT₁ : T₁ = p.1 := ((wedgeLine_eq_iff_of_ne hα_eq T₁ T₂).mp hEq.symm).1
      subst hT₁
      exact hq_ne (wedgeLine_self p α₁)
  · intro c hc H hH
    obtain ⟨P, hP, rfl⟩ := mem_wedgeLiftedCode_iff.mp hc
    have hH_odd : Odd #H := hodd H hH
    have hp_mem : p ∈ wedgePoints H p :=
      self_mem_wedgePoints (Finset.card_pos.mp (Nat.pos_of_ne_zero hH_odd.pos.ne')) p
    have hsum_zero : evalBivar F P p + ∑ q ∈ (wedgePoints H p).erase p, evalBivar F P q = 0 := by
      rw [Finset.add_sum_erase _ _ hp_mem, ← wedgeRestriction_eq_sum_wedgePoints P hH_odd p]
      exact hP H hH p
    have hchar2 : evalBivar F P p + evalBivar F P p = 0 := CharTwo.add_self_eq_zero _
    linear_combination hsum_zero - hchar2

/-- **Proposition 3.7 (`prop:repaircount`)**: any $(\mathcal{H}, q)$ wedge-lifted code over a
finite field of characteristic $2$ has the $|\mathcal{H}|$-disjoint repair group property. -/
theorem hasDisjointRepairGroupProperty_wedgeLiftedCode {F : Type*} [Field F] [Fintype F]
    [CharP F 2] {𝓗 : Finset (Finset F)}
    (hdisj : (𝓗 : Set (Finset F)).PairwiseDisjoint id)
    (hodd : ∀ H ∈ 𝓗, Odd #H) :
    HasDisjointRepairGroupProperty (wedgeLiftedCode F 𝓗 : Set ((F × F) → F)) #𝓗 :=
  hasDisjointRepairGroupProperty_of_finset_sum_repair rfl
    (wedgeLiftedCode_finset_sum_repair hdisj hodd)

end WedgeLiftedCode

/-! ### 3. Coset Collections and Fact 3.8 (`cosets.tex`, lines 1–6) -/

section Cosets

/-- The embedded multiplicative coset $g H \subseteq F$ of a subgroup $H \le F^\times$ represented
by $g \in F^\times$. -/
def unitCoset (F : Type*) [Field F] (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) :
    Finset F := by
  let _ : DecidableEq F := Classical.decEq F
  exact (Finset.univ : Finset H).image fun α ↦ ((g * α.1 : Fˣ) : F)

/-- Membership characterization for `unitCoset`. -/
@[simp, grind =]
theorem mem_unitCoset_iff {F : Type*} [Field F]
    {H : Subgroup Fˣ} [Fintype H] {g : Fˣ} {x : F} :
    x ∈ unitCoset F H g ↔ ∃ α ∈ H, ((g * α : Fˣ) : F) = x := by
  let _ : DecidableEq F := Classical.decEq F
  simp [unitCoset]

/-- Every element of `unitCoset F H g` is nonzero. -/
theorem zero_notMem_unitCoset {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) :
    (0 : F) ∉ unitCoset F H g := by
  rw [mem_unitCoset_iff]
  rintro ⟨α, _, h0⟩
  exact (g * α).ne_zero h0

/-- Each coset `unitCoset F H g` has cardinality $|H|$. -/
@[simp]
theorem card_unitCoset (F : Type*) [Field F]
    (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) :
    #(unitCoset F H g) = Fintype.card H := by
  let _ : DecidableEq F := Classical.decEq F
  rw [unitCoset, Finset.card_image_of_injective, Finset.card_univ]
  intro α₁ α₂ h
  exact Subtype.ext (mul_left_cancel (Units.ext h))

private theorem unitCoset_eq_of_inv_mul_mem {F : Type*} [Field F]
    {H : Subgroup Fˣ} [Fintype H] {g₁ g₂ : Fˣ} (h : g₁⁻¹ * g₂ ∈ H) :
    unitCoset F H g₁ = unitCoset F H g₂ := by
  ext x
  simp only [mem_unitCoset_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(g₁⁻¹ * g₂)⁻¹ * α, H.mul_mem (H.inv_mem h) hα, ?_⟩
    congr 1
    group
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(g₁⁻¹ * g₂) * α, H.mul_mem h hα, ?_⟩
    congr 1
    group

private theorem disjoint_unitCoset_of_inv_mul_notMem {F : Type*} [Field F]
    {H : Subgroup Fˣ} [Fintype H] {g₁ g₂ : Fˣ} (h : g₁⁻¹ * g₂ ∉ H) :
    Disjoint (unitCoset F H g₁) (unitCoset F H g₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_unitCoset_iff] at hx₁ hx₂
  obtain ⟨α₁, hα₁, rfl⟩ := hx₁
  obtain ⟨α₂, hα₂, hEq⟩ := hx₂
  have hu : g₁ * α₁ = g₂ * α₂ := Units.ext hEq.symm
  have hmem : g₁⁻¹ * g₂ ∈ H := by
    have heq' : g₁⁻¹ * g₂ = α₁ * α₂⁻¹ := by
      calc
        g₁⁻¹ * g₂ = g₁⁻¹ * (g₂ * α₂) * α₂⁻¹ := by group
        _ = g₁⁻¹ * (g₁ * α₁) * α₂⁻¹ := by rw [hu]
        _ = α₁ * α₂⁻¹ := by group
    rw [heq']
    exact H.mul_mem hα₁ (H.inv_mem hα₂)
  exact h hmem

/-- The collection $\mathcal{H} = \{g H : g \in F^\times\}$ of all cosets of a subgroup
$H \le F^\times$ inside $F$. -/
def unitCosets (F : Type*) [Field F] [Fintype F] (H : Subgroup Fˣ) [Fintype H] :
    Finset (Finset F) := by
  let _ : DecidableEq F := Classical.decEq F
  exact (Finset.univ : Finset Fˣ).image (unitCoset F H)

/-- Membership characterization for `unitCosets`. -/
@[simp, grind =]
theorem mem_unitCosets_iff {F : Type*} [Field F] [Fintype F]
    {H : Subgroup Fˣ} [Fintype H] {C : Finset F} :
    C ∈ unitCosets F H ↔ ∃ g : Fˣ, unitCoset F H g = C := by
  let _ : DecidableEq F := Classical.decEq F
  simp [unitCosets]

/-- `unitCosets F H` is always nonempty (it contains `unitCoset F H 1`). -/
theorem unitCosets_nonempty (F : Type*) [Field F] [Fintype F] (H : Subgroup Fˣ) [Fintype H] :
    (unitCosets F H).Nonempty :=
  ⟨unitCoset F H 1, mem_unitCosets_iff.mpr ⟨1, rfl⟩⟩

/-- Every coset in `unitCosets F H` has cardinality $|H|$. -/
theorem card_mem_unitCosets {F : Type*} [Field F] [Fintype F]
    {H : Subgroup Fˣ} [Fintype H] {C : Finset F} (hC : C ∈ unitCosets F H) :
    #C = Fintype.card H := by
  obtain ⟨g, rfl⟩ := mem_unitCosets_iff.mp hC
  exact card_unitCoset F H g

/-- Distinct cosets in `unitCosets F H` are pairwise disjoint. -/
theorem pairwiseDisjoint_unitCosets (F : Type*) [Field F] [Fintype F]
    (H : Subgroup Fˣ) [Fintype H] :
    ((unitCosets F H : Finset (Finset F)) : Set (Finset F)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨g₁, rfl⟩ := mem_unitCosets_iff.mp hC₁
  obtain ⟨g₂, rfl⟩ := mem_unitCosets_iff.mp hC₂
  refine disjoint_unitCoset_of_inv_mul_notMem fun hmem ↦ ?_
  exact hne (unitCoset_eq_of_inv_mul_mem hmem)

/-- The number of cosets of $H \le F^\times$ is $(|F| - 1) / |H|$. -/
theorem card_unitCosets (F : Type*) [Field F] [Fintype F] (H : Subgroup Fˣ) [Fintype H] :
    #(unitCosets F H) = (Fintype.card F - 1) / Fintype.card H := by
  let _ : DecidableEq F := Classical.decEq F
  have hbiUnion : (unitCosets F H).biUnion id = (Finset.univ : Finset F).erase 0 := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, mem_unitCosets_iff, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, hx⟩ h0
      exact zero_notMem_unitCoset H g (h0 ▸ hx)
    · intro hx
      refine ⟨unitCoset F H (Units.mk0 x hx), ⟨Units.mk0 x hx, rfl⟩, ?_⟩
      exact mem_unitCoset_iff.mpr ⟨1, H.one_mem, by simp⟩
  have hcard_union :
      #((unitCosets F H).biUnion id) = #(unitCosets F H) * Fintype.card H := by
    rw [Finset.card_biUnion (pairwiseDisjoint_unitCosets F H)]
    simp only [id_eq]
    rw [Finset.sum_congr rfl fun C hC ↦ card_mem_unitCosets hC, Finset.sum_const, smul_eq_mul]
  rw [hbiUnion, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ] at hcard_union
  exact (Nat.div_eq_of_eq_mul_left Fintype.card_pos hcard_union).symm

/-- Over a finite field $F$ of characteristic $2$, every subgroup $H \le F^\times$ has odd
cardinality. -/
theorem odd_card_subgroup_units (F : Type*) [Field F] [Finite F] [CharP F 2]
    (H : Subgroup Fˣ) [Fintype H] :
    Odd (Fintype.card H) := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  have heven : Even (Fintype.card F) := by
    rw [hn]
    exact Even.pow_of_ne_zero even_two (Nat.pos_iff_ne_zero.mp n.2)
  have hodd_units : Odd (Fintype.card Fˣ) := by
    rw [Fintype.card_units]
    obtain ⟨k, hk⟩ := heven
    have hk_pos : 1 ≤ k := by
      have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
      omega
    refine ⟨k - 1, ?_⟩
    omega
  have hdvd : Fintype.card H ∣ Fintype.card Fˣ := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  exact hodd_units.of_dvd_nat hdvd

/-- Over a finite field $F$ of characteristic $2$, every coset $C \in \mathcal{H}$ of a subgroup
$H \le F^\times$ has odd cardinality. -/
theorem odd_card_mem_unitCosets {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {H : Subgroup Fˣ} [Fintype H] {C : Finset F} (hC : C ∈ unitCosets F H) :
    Odd #C := by
  rw [card_mem_unitCosets hC]
  exact odd_card_subgroup_units F H

/-- **Fact 3.8 (`fact:sum`)**: for a subgroup $H \le F^\times$ and a nonnegative integer $n$,
$\sum_{\alpha \in H} \alpha^n$ equals $|H|$ (cast to $F$) if $|H| \mid n$, and $0$ otherwise. -/
theorem sum_subgroup_pow_eq {F : Type*} [Field F]
    (H : Subgroup Fˣ) [Fintype H] (n : ℕ) :
    (∑ α : H, ((α.1 : Fˣ) : F) ^ n) =
      if Fintype.card H ∣ n then (Fintype.card H : F) else 0 := by
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ α : H, ((α.1 : Fˣ) : F) ^ (Fintype.card H * k) = 1 := by
      intro α
      have hpow : (((α ^ Fintype.card H : H) : Fˣ) : F) = 1 := by
        rw [pow_card_eq_one]
        rfl
      calc
        ((α.1 : Fˣ) : F) ^ (Fintype.card H * k)
            = (((α ^ Fintype.card H : H) : Fˣ) : F) ^ k := by
                rw [pow_mul]
                push_cast
                rfl
        _ = 1 ^ k := by rw [hpow]
        _ = 1 := one_pow k
    simp [hterm]
  · obtain ⟨β, hβ⟩ := IsCyclic.exists_generator (α := H)
    have hord : orderOf β = Fintype.card H := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hβ, Nat.card_eq_fintype_card]
    have hβ_pow_ne : ((β.1 : Fˣ) : F) ^ n ≠ 1 := by
      intro heq
      have hpowH : β ^ n = 1 := Subtype.ext (Units.ext (by simpa using heq))
      exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one hpowH)
    have hshift :
        ((β.1 : Fˣ) : F) ^ n * (∑ α : H, ((α.1 : Fˣ) : F) ^ n) =
          ∑ α : H, ((α.1 : Fˣ) : F) ^ n := by
      rw [Finset.mul_sum]
      refine Fintype.sum_bijective (fun α : H ↦ β * α)
        (Group.mulLeft_bijective β) _ _ fun α ↦ ?_
      simp [mul_pow]
    have hmul : (((β.1 : Fˣ) : F) ^ n - 1) * (∑ α : H, ((α.1 : Fˣ) : F) ^ n) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hβ_pow_ne)

end Cosets

/-! ### 4. Bad-Monomial Characterization for Coset Collections
(Lemma 3.9, Lemma 3.10, and Corollary 3.11) -/

section BadMonomialCharacterization

/-- Over any finite field $F$, $\sum_{T \in F} T^m = -1$ if $m > 0$ and $(|F| - 1) \mid m$, and
$0$ otherwise. -/
private lemma sum_univ_pow_eq (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (∑ T : F, T ^ m) = if m ≠ 0 ∧ (Fintype.card F - 1) ∣ m then (-1 : F) else 0 := by
  classical
  have hcard_zero : (Fintype.card F : F) = 0 := by
    have hnsmul : Fintype.card F • (1 : F) = 0 := card_nsmul_eq_zero
    rwa [nsmul_eq_mul, mul_one] at hnsmul
  split_ifs with hm
  · obtain ⟨hm_ne, k, rfl⟩ := hm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_pow hm_ne, zero_add]
    have hterm : ∀ T ∈ (Finset.univ : Finset F).erase 0, T ^ ((Fintype.card F - 1) * k) = 1 := by
      intro T hT
      have hT_ne : T ≠ 0 := (Finset.mem_erase.mp hT).1
      rw [pow_mul, FiniteField.pow_card_sub_one_eq_one T hT_ne, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hcard_pos, hcard_zero, Nat.cast_one, zero_sub]
  · by_cases hm0 : m = 0
    · subst hm0
      simp [hcard_zero]
    · have hnot_dvd : ¬ ((Fintype.card F - 1) ∣ m) := fun hd ↦ hm ⟨hm0, hd⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hg_ne : (g : F) ^ m ≠ 1 := by
        intro heq
        have hpow : g ^ m = 1 := Units.ext (by simpa using heq)
        exact hnot_dvd (hord ▸ orderOf_dvd_of_pow_eq_one hpow)
      have hshift : (g : F) ^ m * (∑ T : F, T ^ m) = ∑ T : F, T ^ m := by
        rw [Finset.mul_sum]
        refine Fintype.sum_bijective (fun T : F ↦ (g : F) * T)
          (MulAction.bijective g) _ _ fun T ↦ ?_
        rw [mul_pow]
      have hmul : ((g : F) ^ m - 1) * (∑ T : F, T ^ m) = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg_ne)

/-- Over a finite field $F$ of characteristic $2$, $\sum_{T \in F} T^m = 1$ if $m > 0$ and
$(|F| - 1) \mid m$, and $0$ otherwise. -/
private lemma sum_univ_pow_eq_charTwo (F : Type*) [Field F] [Fintype F] [CharP F 2] (m : ℕ) :
    (∑ T : F, T ^ m) = if m ≠ 0 ∧ (Fintype.card F - 1) ∣ m then (1 : F) else 0 := by
  rw [sum_univ_pow_eq]
  split_ifs
  · exact CharTwo.neg_eq (1 : F)
  · rfl

/-- In characteristic $2$, $|F| = 2^\ell$ for some $\ell \ge 1$. -/
private lemma exists_card_eq_two_pow (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ Fintype.card F = 2 ^ ℓ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  exact ⟨n, n.2, hn⟩

/-- Equation (`eq:expansion`) of `cosets.tex` in characteristic $2$: expanding
$(X^a Y^b)|_{W_{gH, (x, y)}}$ as a triple sum over $\alpha \in H$, $i \in \{0, \dots, b\}$, and
$T \in F$. -/
private lemma wedgeRestriction_bivarMonomial_unitCoset_expansion
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) (a b : ℕ) (p : F × F) :
    wedgeRestriction (bivarMonomial F a b) (unitCoset F H g) p =
      ∑ α : H, ∑ i ∈ Finset.range (b + 1),
        (b.choose i : F) * (((g * α.1 : Fˣ) : F) ^ i) *
          (p.2 + ((g * α.1 : Fˣ) : F) * p.1) ^ (b - i) *
          (∑ T : F, T ^ (a + i)) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [wedgeRestriction_def, unitCoset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hinner :
        ∀ T : F,
          evalBivar F (bivarMonomial F a b) (wedgeLine p ((g * α.1 : Fˣ) : F) T) =
            ∑ i ∈ Finset.range (b + 1),
              (b.choose i : F) * (((g * α.1 : Fˣ) : F) ^ i) *
                (p.2 + ((g * α.1 : Fˣ) : F) * p.1) ^ (b - i) * T ^ (a + i) := by
      intro T
      rw [evalBivar_bivarMonomial, wedgeLine_apply]
      have hlin :
          ((g * α.1 : Fˣ) : F) * (T - p.1) + p.2 =
            ((g * α.1 : Fˣ) : F) * T + (p.2 + ((g * α.1 : Fˣ) : F) * p.1) := by
        rw [CharTwo.sub_eq_add]
        ring
      rw [hlin, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, pow_add]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  · intro α₁ _ α₂ _ h
    exact Subtype.ext (mul_left_cancel (Units.ext h))

/-- Simplified formula for $(X^a Y^b)|_{W_{gH, (x, y)}}$ when $0 < a, b \le q - 1$ and
$a + b < 2(q - 1)$, matching `cosets.tex` line 32. -/
private lemma wedgeRestriction_bivarMonomial_unitCoset_of_pos_of_sum_lt
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (H : Subgroup Fˣ) [Fintype H] (g : Fˣ) {a b : ℕ}
    (ha0 : 0 < a) (ha : a ≤ Fintype.card F - 1) (hb : b ≤ Fintype.card F - 1)
    (hab : a + b < 2 * (Fintype.card F - 1)) (p : F × F) :
    wedgeRestriction (bivarMonomial F a b) (unitCoset F H g) p =
      (b.choose (Fintype.card F - 1 - a) : F) *
        ∑ i ∈ Finset.range (a + b - (Fintype.card F - 1) + 1),
          (((a + b - (Fintype.card F - 1)).choose i : F) *
            p.2 ^ i * p.1 ^ (a + b - (Fintype.card F - 1) - i) *
            ((g : F) ^ (b - i)) *
            if Fintype.card H ∣ (b - i) then (Fintype.card H : F) else 0) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [wedgeRestriction_bivarMonomial_unitCoset_expansion]
  have hT_single :
      ∀ i ∈ Finset.range (b + 1),
        (∑ T : F, T ^ (a + i)) = if i = Fintype.card F - 1 - a then (1 : F) else 0 := by
    intro i hi
    rw [sum_univ_pow_eq_charTwo]
    have hi_le : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with hcond heq heq
    · rfl
    · obtain ⟨_, hdvd⟩ := hcond
      obtain ⟨k, hk⟩ := hdvd
      rcases k with _ | _ | k
      · omega
      · omega
      · have hge : 2 * (Fintype.card F - 1) ≤ (Fintype.card F - 1) * (k + 1 + 1) := by
          rw [mul_comm 2]
          exact Nat.mul_le_mul_left (Fintype.card F - 1) (by omega)
        omega
    · exact False.elim (hcond ⟨by omega, ⟨1, by omega⟩⟩)
    · rfl
  have hcollapse :
      ∀ α : H,
        (∑ i ∈ Finset.range (b + 1),
          (b.choose i : F) * (((g * α.1 : Fˣ) : F) ^ i) *
            (p.2 + ((g * α.1 : Fˣ) : F) * p.1) ^ (b - i) *
            (∑ T : F, T ^ (a + i))) =
        (b.choose (Fintype.card F - 1 - a) : F) *
          (((g * α.1 : Fˣ) : F) ^ (Fintype.card F - 1 - a)) *
          (p.2 + ((g * α.1 : Fˣ) : F) * p.1) ^ (b - (Fintype.card F - 1 - a)) := by
    intro α
    by_cases hmem : Fintype.card F - 1 - a ∈ Finset.range (b + 1)
    · rw [Finset.sum_eq_single (Fintype.card F - 1 - a)]
      · rw [hT_single (Fintype.card F - 1 - a) hmem]
        simp
      · intro i hi hne
        rw [hT_single i hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · intro hnotMem
        exact absurd hmem hnotMem
    · have hgt : b < Fintype.card F - 1 - a := by
        rw [Finset.mem_range] at hmem
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ Fintype.card F - 1 - a := by
        rw [Finset.mem_range] at hi
        omega
      rw [hT_single i hi, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  simp_rw [hcollapse]
  by_cases hq1_le : Fintype.card F - 1 ≤ a + b
  · have hb_sub : b - (Fintype.card F - 1 - a) = a + b - (Fintype.card F - 1) := by omega
    simp_rw [hb_sub]
    have hexpand :
        ∀ α : H,
          (((g * α.1 : Fˣ) : F) ^ (Fintype.card F - 1 - a)) *
            (p.2 + ((g * α.1 : Fˣ) : F) * p.1) ^ (a + b - (Fintype.card F - 1)) =
          ∑ i ∈ Finset.range (a + b - (Fintype.card F - 1) + 1),
            ((a + b - (Fintype.card F - 1)).choose i : F) * p.2 ^ i *
              p.1 ^ (a + b - (Fintype.card F - 1) - i) *
              ((g : F) ^ (b - i)) * (((α.1 : Fˣ) : F) ^ (b - i)) := by
      intro α
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ a + b - (Fintype.card F - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hexp :
          (Fintype.card F - 1 - a) + (a + b - (Fintype.card F - 1) - i) = b - i := by omega
      calc
        (((g * α.1 : Fˣ) : F) ^ (Fintype.card F - 1 - a)) *
            (p.2 ^ i * (((g * α.1 : Fˣ) : F) * p.1) ^ (a + b - (Fintype.card F - 1) - i) *
              ((a + b - (Fintype.card F - 1)).choose i : F))
            = ((a + b - (Fintype.card F - 1)).choose i : F) * p.2 ^ i *
                p.1 ^ (a + b - (Fintype.card F - 1) - i) *
                (((g * α.1 : Fˣ) : F) ^
                  ((Fintype.card F - 1 - a) + (a + b - (Fintype.card F - 1) - i))) := by
                  rw [mul_pow, pow_add]
                  ring
        _ = ((a + b - (Fintype.card F - 1)).choose i : F) * p.2 ^ i *
              p.1 ^ (a + b - (Fintype.card F - 1) - i) *
              ((g : F) ^ (b - i)) * (((α.1 : Fˣ) : F) ^ (b - i)) := by
                rw [hexp]
                push_cast
                rw [mul_pow]
                ring
    simp_rw [mul_assoc, ← Finset.mul_sum, hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum, sum_subgroup_pow_eq]
    ring
  · have hlt : b < Fintype.card F - 1 - a := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- **Lemma 3.9 (`lem:bad-characterization`)**: let $H \le \mathbb{F}_q^\times$ be a subgroup,
$\mathcal{H} = \{g H : g \in \mathbb{F}_q^\times\}$, and $0 < a, b \le q - 1$ with
$a + b < 2(q - 1)$. Then $X^a Y^b$ is $(\mathcal{H}, q)$-bad if and only if
$a \vee b = q - 1$ and there exists $i \equiv b \pmod{|H|}$ with $i \le_2 (a \wedge b)$. -/
theorem isWedgeBadMonomial_unitCosets_iff_of_pos_of_sum_lt
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (H : Subgroup Fˣ) [Fintype H] {a b : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a ≤ Fintype.card F - 1) (hb : b ≤ Fintype.card F - 1)
    (hab : a + b < 2 * (Fintype.card F - 1)) :
    IsWedgeBadMonomial F (unitCosets F H) a b ↔
      (a ||| b = Fintype.card F - 1) ∧
      ∃ i : ℕ, i ≡ b [MOD Fintype.card H] ∧ InTwoShadow i (a &&& b) := by
  let _ : DecidableEq F := Classical.decEq F
  obtain ⟨ℓ, _, hcard⟩ := exists_card_eq_two_pow F
  have hlor_iff :
      (b.choose (Fintype.card F - 1 - a) : F) = 1 ↔ a ||| b = Fintype.card F - 1 := by
    rw [cast_choose_eq_one_iff_inTwoShadow, hcard]
    exact inTwoShadow_two_pow_sub_one_sub_iff_lor_eq (by omega) (by omega)
  have hchoose_zero_iff :
      (b.choose (Fintype.card F - 1 - a) : F) = 0 ↔ a ||| b ≠ Fintype.card F - 1 := by
    rw [cast_choose_eq_zero_iff_not_inTwoShadow, not_iff_not,
      ← cast_choose_eq_one_iff_inTwoShadow (F := F), hlor_iff]
  have hoddH : Odd (Fintype.card H) := odd_card_subgroup_units F H
  have hcardH_cast : (Fintype.card H : F) = 1 := by
    obtain ⟨k, hk⟩ := hoddH
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2]
    ring
  by_cases hlor : a ||| b = Fintype.card F - 1
  · have hchoose1 : (b.choose (Fintype.card F - 1 - a) : F) = 1 := hlor_iff.mpr hlor
    have hand_eq : a + b - (Fintype.card F - 1) = a &&& b := by
      have hsum := lor_add_land a b
      rw [hlor] at hsum
      omega
    have hm_lt : a &&& b < Fintype.card F := by omega
    simp only [hlor, true_and, isWedgeBadMonomial_iff, mem_unitCosets_iff, exists_exists_eq_and]
    constructor
    · rintro ⟨g, p, hne⟩
      rw [wedgeRestriction_bivarMonomial_unitCoset_of_pos_of_sum_lt H g ha0 ha hb hab p,
        hchoose1, one_mul, hand_eq] at hne
      obtain ⟨i, hi_mem, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hi_le : i ≤ a &&& b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      split_ifs at hi_ne with hdvd
      · rw [hcardH_cast, mul_one] at hi_ne
        have hchoose_ne : ((a &&& b).choose i : F) ≠ 0 := by
          intro h0
          simp [h0] at hi_ne
        have hshadow : InTwoShadow i (a &&& b) :=
          not_not.mp ((cast_choose_eq_zero_iff_not_inTwoShadow (F := F)).not.mp hchoose_ne)
        have hmod : i ≡ b [MOD Fintype.card H] := by
          rw [Nat.modEq_iff_dvd' (hi_le.trans (by omega))]
          exact hdvd
        exact ⟨i, hmod, hshadow⟩
      · simp at hi_ne
    · rintro ⟨i, hmod, hshadow⟩
      refine ⟨1, ?_⟩
      let coeff : ℕ → F := fun j ↦
        ((a &&& b).choose j : F) * ((1 : Fˣ) : F) ^ (b - j) *
          if Fintype.card H ∣ (b - j) then (Fintype.card H : F) else 0
      let Q : MvPolynomial (Fin 2) F :=
        ∑ j ∈ Finset.range ((a &&& b) + 1),
          coeff j • bivarMonomial F ((a &&& b) - j) j
      have hQ_red : Q ∈ TauCeti.reducedMvPolySubmodule F 2 := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hj_le : j ≤ a &&& b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact bivarMonomial_mem_reducedMvPolySubmodule (by omega) (by omega)
      have hQ_eval :
          ∀ p : F × F,
            evalBivar F Q p =
              wedgeRestriction (bivarMonomial F a b) (unitCoset F H 1) p := by
        intro p
        rw [wedgeRestriction_bivarMonomial_unitCoset_of_pos_of_sum_lt H 1 ha0 ha hb hab p,
          hchoose1, one_mul, hand_eq]
        dsimp only [Q, coeff]
        rw [map_sum (evalBivar F), Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, evalBivar_bivarMonomial]
        ring
      have hi_le : i ≤ a &&& b := hshadow.le
      have hi_mem : i ∈ Finset.range ((a &&& b) + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
      have hdvd : Fintype.card H ∣ (b - i) :=
        (Nat.modEq_iff_dvd' (hi_le.trans (by omega))).mp hmod
      have hcoeff_i_ne : coeff i ≠ 0 := by
        have hchoose_one : ((a &&& b).choose i : F) = 1 :=
          cast_choose_eq_one_iff_inTwoShadow.mpr hshadow
        simp [coeff, hchoose_one, hdvd, hcardH_cast]
      have hQ_ne : Q ≠ 0 := by
        intro hQ0
        have hcoeff0 :
            Q.coeff (Finsupp.equivFunOnFinite.symm ![(a &&& b) - i, i]) = 0 := by
          simp [hQ0]
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, bivarMonomial_eq_monomial,
          MvPolynomial.coeff_monomial, smul_eq_mul] at hcoeff0
        rw [Finset.sum_eq_single i] at hcoeff0
        · simp [hcoeff_i_ne] at hcoeff0
        · intro j hj hne
          have hneq :
              Finsupp.equivFunOnFinite.symm ![(a &&& b) - j, j] ≠
                Finsupp.equivFunOnFinite.symm ![(a &&& b) - i, i] := by
            intro heq
            have h1 := congrFun (congrArg DFunLike.coe heq) 1
            exact hne (by simpa using h1)
          simp [hneq]
        · intro hnotMem
          exact absurd hi_mem hnotMem
      have heval_ne : (⟨Q, hQ_red⟩ : TauCeti.reducedMvPolySubmodule F 2) ≠ 0 := by
        intro h0
        exact hQ_ne (congrArg Subtype.val h0)
      have hmap_ne : reducedBivarEvalEquiv F ⟨Q, hQ_red⟩ ≠ 0 := by
        intro h0
        exact heval_ne ((reducedBivarEvalEquiv F).injective (h0.trans (map_zero _).symm))
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hmap_ne
      refine ⟨p, ?_⟩
      rw [← hQ_eval p]
      simpa [reducedBivarEvalEquiv_apply] using hp
  · have hchoose0 : (b.choose (Fintype.card F - 1 - a) : F) = 0 := hchoose_zero_iff.mpr hlor
    simp only [hlor, false_and, iff_false, isWedgeBadMonomial_iff, mem_unitCosets_iff,
      exists_exists_eq_and, not_exists]
    intro g p
    rw [wedgeRestriction_bivarMonomial_unitCoset_of_pos_of_sum_lt H g ha0 ha hb hab p,
      hchoose0, zero_mul]
    simp

/-- **Lemma 3.10 (`rem:bad-special-case`)**: for
$\mathcal{H} = \{g H : g \in \mathbb{F}_q^\times\}$, the top monomial $X^{q-1} Y^{q-1}$ is
$(\mathcal{H}, q)$-bad. -/
theorem isWedgeBadMonomial_unitCosets_top
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (H : Subgroup Fˣ) [Fintype H] :
    IsWedgeBadMonomial F (unitCosets F H) (Fintype.card F - 1) (Fintype.card F - 1) := by
  let _ : DecidableEq F := Classical.decEq F
  rw [isWedgeBadMonomial_iff]
  refine ⟨unitCoset F H 1, mem_unitCosets_iff.mpr ⟨1, rfl⟩, (0, 0), ?_⟩
  have hq1_pos : 0 < Fintype.card F - 1 := by
    obtain ⟨ℓ, hℓ, hcard⟩ := exists_card_eq_two_pow F
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  rw [wedgeRestriction_bivarMonomial_unitCoset_expansion]
  have hT_two :
      ∀ i ∈ Finset.range (Fintype.card F - 1 + 1),
        (∑ T : F, T ^ (Fintype.card F - 1 + i)) =
          if i = 0 ∨ i = Fintype.card F - 1 then (1 : F) else 0 := by
    intro i hi
    rw [sum_univ_pow_eq_charTwo]
    have hi_le : i ≤ Fintype.card F - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with hcond hor hor
    · rfl
    · obtain ⟨_, hdvd⟩ := hcond
      obtain ⟨k, hk⟩ := hdvd
      rcases k with _ | _ | k
      · omega
      · omega
      · have hge : 2 * (Fintype.card F - 1) ≤ (Fintype.card F - 1) * (k + 1 + 1) := by
          rw [mul_comm 2]
          exact Nat.mul_le_mul_left (Fintype.card F - 1) (by omega)
        omega
    · rcases hor with rfl | rfl
      · exact False.elim (hcond ⟨by omega, dvd_rfl⟩)
      · exact False.elim (hcond ⟨by omega, ⟨2, by omega⟩⟩)
    · rfl
  have hterm_α :
      ∀ α : H,
        (∑ i ∈ Finset.range (Fintype.card F - 1 + 1),
          ((Fintype.card F - 1).choose i : F) * (((1 * α.1 : Fˣ) : F) ^ i) *
            ((0 : F) + ((1 * α.1 : Fˣ) : F) * (0 : F)) ^ (Fintype.card F - 1 - i) *
            (∑ T : F, T ^ (Fintype.card F - 1 + i))) = 1 := by
    intro α
    rw [Finset.sum_eq_single (Fintype.card F - 1)]
    · rw [hT_two (Fintype.card F - 1)
        (Finset.mem_range.mpr (Nat.lt_succ_self (Fintype.card F - 1))),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Or.inr rfl)))]
      have hα_pow : ((α.1 : Fˣ) : F) ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one _ α.1.ne_zero
      simp [hα_pow]
    · intro i hi hi_ne
      have hi_le : i ≤ Fintype.card F - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub_ne : Fintype.card F - 1 - i ≠ 0 := by omega
      simp [zero_pow hsub_ne]
    · intro hnotMem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (Fintype.card F - 1))) hnotMem
  simp_rw [hterm_α, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  obtain ⟨k, hk⟩ := odd_card_subgroup_units F H
  rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2]
  simp

/-- **Corollary 3.11 (`cor:bad-char-first-half`)**: let $H \le \mathbb{F}_q^\times$ be a
subgroup and $\mathcal{H} = \{g H : g \in \mathbb{F}_q^\times\}$. For all $0 \le a, b \le q - 1$,
the monomial $X^a Y^b$ is $(\mathcal{H}, q)$-bad if and only if $a \vee b = q - 1$ and there
exists $i \equiv b \pmod{|H|}$ such that $i \le_2 (a \wedge b)$. -/
theorem isWedgeBadMonomial_unitCosets_iff
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (H : Subgroup Fˣ) [Fintype H] {a b : ℕ}
    (ha : a ≤ Fintype.card F - 1) (hb : b ≤ Fintype.card F - 1) :
    IsWedgeBadMonomial F (unitCosets F H) a b ↔
      (a ||| b = Fintype.card F - 1) ∧
      ∃ i : ℕ, i ≡ b [MOD Fintype.card H] ∧ InTwoShadow i (a &&& b) := by
  let _ : DecidableEq F := Classical.decEq F
  have hoddH : Odd (Fintype.card H) := odd_card_subgroup_units F H
  have hcardH_cast : (Fintype.card H : F) = 1 := by
    obtain ⟨k, hk⟩ := hoddH
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2]
    ring
  have hdvd_q1 : Fintype.card H ∣ (Fintype.card F - 1) := by
    rw [← Fintype.card_units F]
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have hq1_pos : Fintype.card F - 1 ≠ 0 := by
    obtain ⟨ℓ, hℓ, hcard⟩ := exists_card_eq_two_pow F
    have : 2 ≤ 2 ^ ℓ := Nat.le_self_pow (by omega) 2
    omega
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp only [Nat.zero_or, Nat.zero_and]
    constructor
    · intro hbad
      rw [isWedgeBadMonomial_iff] at hbad
      obtain ⟨C, hC, p, hne⟩ := hbad
      obtain ⟨g, rfl⟩ := mem_unitCosets_iff.mp hC
      have hres :
          wedgeRestriction (bivarMonomial F 0 b) (unitCoset F H g) p =
            (Fintype.card H : F) * ∑ S : F, S ^ b := by
        rw [wedgeRestriction_def, unitCoset, Finset.sum_image]
        · have hinner :
              ∀ α : H,
                (∑ T : F, evalBivar F (bivarMonomial F 0 b)
                  (wedgeLine p ((g * α.1 : Fˣ) : F) T)) = ∑ S : F, S ^ b := by
            intro α
            simp only [evalBivar_bivarMonomial, pow_zero, one_mul, wedgeLine_apply]
            let e : F ≃ F :=
              (Equiv.mulLeft₀ ((g * α.1 : Fˣ) : F) (g * α.1).ne_zero).trans
                (Equiv.addRight (p.2 - ((g * α.1 : Fˣ) : F) * p.1))
            refine Fintype.sum_bijective e e.bijective _ _ fun T ↦ ?_
            dsimp [e]
            simp only [Equiv.mulLeft₀_apply]
            congr 1
            ring
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        · intro α₁ _ α₂ _ h
          exact Subtype.ext (mul_left_cancel (Units.ext h))
      rw [hres, sum_univ_pow_eq_charTwo] at hne
      split_ifs at hne with hcond
      · obtain ⟨hb0, hdvd_b⟩ := hcond
        have hle_q1 : Fintype.card F - 1 ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd_b
        have hb_eq : b = Fintype.card F - 1 := by omega
        exact ⟨hb_eq, 0, hb_eq ▸ (Nat.modEq_zero_iff_dvd.mpr hdvd_q1).symm, zero_inTwoShadow 0⟩
      · simp at hne
    · rintro ⟨rfl, _⟩
      rw [isWedgeBadMonomial_iff]
      refine ⟨unitCoset F H 1, mem_unitCosets_iff.mpr ⟨1, rfl⟩, (0, 0), ?_⟩
      rw [wedgeRestriction_def, unitCoset, Finset.sum_image]
      · have hinner :
            ∀ α : H,
              (∑ T : F, evalBivar F (bivarMonomial F 0 (Fintype.card F - 1))
                (wedgeLine (0, 0) ((1 * α.1 : Fˣ) : F) T)) = 1 := by
          intro α
          simp only [evalBivar_bivarMonomial, pow_zero, one_mul, wedgeLine_apply, sub_zero,
            add_zero]
          have hbij :
              (∑ T : F, (((α.1 : Fˣ) : F) * T) ^ (Fintype.card F - 1)) =
                ∑ S : F, S ^ (Fintype.card F - 1) :=
            Fintype.sum_bijective (fun T : F ↦ ((α.1 : Fˣ) : F) * T)
              (MulAction.bijective α.1) _ _ fun _ ↦ rfl
          rw [hbij, sum_univ_pow_eq_charTwo,
            ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨hq1_pos, dvd_rfl⟩))]
        simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardH_cast, mul_one,
          ne_eq, one_ne_zero, not_false_eq_true]
      · intro α₁ _ α₂ _ h
        exact Subtype.ext (mul_left_cancel (Units.ext h))
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · simp only [Nat.or_zero, Nat.and_zero]
      constructor
      · intro hbad
        rw [isWedgeBadMonomial_iff] at hbad
        obtain ⟨C, hC, p, hne⟩ := hbad
        obtain ⟨g, rfl⟩ := mem_unitCosets_iff.mp hC
        have hres :
            wedgeRestriction (bivarMonomial F a 0) (unitCoset F H g) p =
              (Fintype.card H : F) * ∑ T : F, T ^ a := by
          rw [wedgeRestriction_def, unitCoset, Finset.sum_image]
          · simp only [evalBivar_bivarMonomial, pow_zero, mul_one, wedgeLine_apply,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          · intro α₁ _ α₂ _ h
            exact Subtype.ext (mul_left_cancel (Units.ext h))
        rw [hres, sum_univ_pow_eq_charTwo] at hne
        split_ifs at hne with hcond
        · obtain ⟨_, hdvd_a⟩ := hcond
          have hle_q1 : Fintype.card F - 1 ≤ a := Nat.le_of_dvd ha0 hdvd_a
          have ha_eq : a = Fintype.card F - 1 := by omega
          exact ⟨ha_eq, 0, Nat.ModEq.rfl, zero_inTwoShadow 0⟩
        · simp at hne
      · rintro ⟨rfl, _⟩
        rw [isWedgeBadMonomial_iff]
        refine ⟨unitCoset F H 1, mem_unitCosets_iff.mpr ⟨1, rfl⟩, (0, 0), ?_⟩
        rw [wedgeRestriction_def, unitCoset, Finset.sum_image]
        · simp only [evalBivar_bivarMonomial, pow_zero, mul_one, wedgeLine_apply,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_univ_pow_eq_charTwo,
            hcardH_cast, one_mul]
          split_ifs with hcond
          · exact one_ne_zero
          · exact absurd ⟨hq1_pos, dvd_rfl⟩ hcond
        · intro α₁ _ α₂ _ h
          exact Subtype.ext (mul_left_cancel (Units.ext h))
    · by_cases hab : a + b < 2 * (Fintype.card F - 1)
      · exact isWedgeBadMonomial_unitCosets_iff_of_pos_of_sum_lt H ha0 hb0 ha hb hab
      · have ha_eq : a = Fintype.card F - 1 := by omega
        have hb_eq : b = Fintype.card F - 1 := by omega
        subst ha_eq hb_eq
        refine ⟨fun _ ↦ ⟨by simp, ⟨Fintype.card F - 1, Nat.ModEq.rfl, by simp⟩⟩, fun _ ↦ ?_⟩
        exact isWedgeBadMonomial_unitCosets_top H

end BadMonomialCharacterization

end Papers.arxiv_2011_12435
