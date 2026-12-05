module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Core Definitions for Linearized Trinomials with Maximum Kernel

This file defines the canonical algebraic objects used throughout the formalization of
Santonastaso and Zullo (*Linearized trinomials with maximum kernel*, `arXiv:2012.14861`):

* `IsGalGenerator`: predicate asserting that an `F`-automorphism `σ : E ≃ₐ[F] E` generates
  `Gal(E/F)`, together with its finite-field characterizations (`orderOf σ = Module.finrank F E`,
  `σ x = x ^ q ^ s` with `Nat.Coprime s n`, fixed field `F`, and norm product formulas).
* `sigmaPolyEval`, `sigmaTrinomial`: $\sigma$-linearized polynomials and trinomials
  $ax + bx^\sigma - x^{\sigma^d}$ as `F`-linear endomorphisms of `E`.
* `sigmaCompanion`, `trinomialCompanion`, `companionProd`: the $\sigma$-companion matrix $C_f$
  and Frobenius product $A_m = C_f C_f^\sigma \cdots C_f^{\sigma^{m-1}}$.
* `trinomialM`, `trinomialC`, `trinomialZ`, `trinomialClosedSum`: the recursive entries $M_{l,k}$,
  expansion coefficients $c_{j,t}^k$, Pascal-form coefficients $z_{j,i}^k$, and closed-form
  multi-index sum from Theorem 1.4.
* `geoSigmaProd`, `subNorm`: finite-field norm/geometric-sum products along powers of `σ`.
-/

public section

namespace Papers.arxiv_2012_14861

section GaloisGenerator

/-- An `F`-automorphism `σ : E ≃ₐ[F] E` generates `Gal(E/F)` when its cyclic subgroup is `⊤`. -/
def IsGalGenerator (F E : Type*) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) : Prop :=
  Subgroup.zpowers σ = ⊤

/-- The `F`-Frobenius automorphism `x ↦ x ^ |F|` on a finite field extension `E / F`. -/
noncomputable def frobeniusAlgEquiv (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] : E ≃ₐ[F] E :=
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F E)
    ((Finite.injective_iff_bijective.mp (FiniteField.frobeniusAlgHom F E).injective))

/-- The `s`-th power of the `F`-Frobenius automorphism `x ↦ x ^ q ^ s`. -/
noncomputable def powFrobeniusAlgEquiv (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (s : ℕ) : E ≃ₐ[F] E :=
  (frobeniusAlgEquiv F E) ^ s

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

lemma isGalGenerator_def (σ : E ≃ₐ[F] E) :
    IsGalGenerator F E σ = (Subgroup.zpowers σ = ⊤) := by rfl

@[simp]
lemma isGalGenerator_iff {σ : E ≃ₐ[F] E} :
    IsGalGenerator F E σ ↔ ∀ τ : E ≃ₐ[F] E, ∃ m : ℤ, σ ^ m = τ := by
  rw [isGalGenerator_def, Subgroup.eq_top_iff']
  simp [Subgroup.mem_zpowers_iff]

@[simp]
lemma frobeniusAlgEquiv_apply [Fintype F] [Fintype E] (x : E) :
    frobeniusAlgEquiv F E x = x ^ Fintype.card F :=
  FiniteField.frobeniusAlgHom_apply F E x

lemma frobeniusAlgEquiv_toAlgHom [Fintype F] [Fintype E] :
    (frobeniusAlgEquiv F E : E →ₐ[F] E) = FiniteField.frobeniusAlgHom F E := by rfl

lemma frobeniusAlgEquiv_pow_apply [Fintype F] [Fintype E] (m : ℕ) (x : E) :
    ((frobeniusAlgEquiv F E) ^ m) x = x ^ (Fintype.card F) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, frobeniusAlgEquiv_apply, ih, ← pow_mul, ← pow_succ]

lemma orderOf_frobeniusAlgEquiv [Fintype F] [Fintype E] :
    orderOf (frobeniusAlgEquiv F E) = Module.finrank F E := by
  have h1 : orderOf (FiniteField.frobeniusAlgHom F E) = Module.finrank F E :=
    FiniteField.orderOf_frobeniusAlgHom F E
  have hinj : Function.Injective (AlgEquiv.toAlgHom : (E ≃ₐ[F] E) → E →ₐ[F] E) :=
    fun f g h => AlgEquiv.ext fun x => AlgHom.congr_fun h x
  have hhom : ∀ k : ℕ, ((frobeniusAlgEquiv F E ^ k : E ≃ₐ[F] E) : E →ₐ[F] E) =
      FiniteField.frobeniusAlgHom F E ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext x
      change (frobeniusAlgEquiv F E ^ k) (frobeniusAlgEquiv F E x) = _
      rw [pow_succ]
      change ((frobeniusAlgEquiv F E ^ k : E ≃ₐ[F] E) : E →ₐ[F] E)
        (FiniteField.frobeniusAlgHom F E x) = _
      rw [ih]
      rfl
  rw [← h1]
  refine orderOf_eq_orderOf_iff.mpr fun n => ?_
  constructor
  · intro hn
    have := congrArg AlgEquiv.toAlgHom hn
    rwa [hhom n] at this
  · intro hn
    apply hinj
    rw [hhom n, hn]
    rfl

lemma isGalGenerator_frobeniusAlgEquiv [Fintype F] [Fintype E] :
    IsGalGenerator F E (frobeniusAlgEquiv F E) := by
  have hcard : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  have hord : orderOf (frobeniusAlgEquiv F E) = Nat.card (E ≃ₐ[F] E) := by
    rw [orderOf_frobeniusAlgEquiv, hcard]
  rw [isGalGenerator_def]
  have hfin : Nat.card (Subgroup.zpowers (frobeniusAlgEquiv F E)) = Nat.card (E ≃ₐ[F] E) := by
    rw [Nat.card_zpowers, hord]
  exact Subgroup.eq_top_of_card_eq _ hfin

lemma isGalGenerator_iff_orderOf [Finite E] {σ : E ≃ₐ[F] E} :
    IsGalGenerator F E σ ↔ orderOf σ = Module.finrank F E := by
  have hcard : Nat.card (E ≃ₐ[F] E) = Module.finrank F E := IsGalois.card_aut_eq_finrank F E
  rw [isGalGenerator_def]
  constructor
  · intro h
    have hc : Nat.card (Subgroup.zpowers σ) = Nat.card (E ≃ₐ[F] E) := by
      rw [h]; exact Subgroup.card_top
    rwa [Nat.card_zpowers, hcard] at hc
  · intro h
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, h, hcard]

lemma isGalGenerator_pow_iff [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (s : ℕ) :
    IsGalGenerator F E (σ ^ s) ↔ Nat.Coprime s (Module.finrank F E) := by
  rw [isGalGenerator_iff_orderOf] at hσ ⊢
  rw [orderOf_pow, hσ]
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  constructor
  · intro h
    have hdvd : Nat.gcd (Module.finrank F E) s ∣ Module.finrank F E := Nat.gcd_dvd_left _ _
    have hmul : Module.finrank F E * Nat.gcd (Module.finrank F E) s = Module.finrank F E := by
      nth_rw 1 [← h]
      exact Nat.div_mul_cancel hdvd
    have hg : Nat.gcd (Module.finrank F E) s = 1 := by
      have : Module.finrank F E * Nat.gcd (Module.finrank F E) s = Module.finrank F E * 1 := by
        simpa using hmul
      exact Nat.eq_of_mul_eq_mul_left hpos this
    rwa [Nat.Coprime, Nat.gcd_comm]
  · intro h
    rw [Nat.gcd_comm, h.gcd_eq_one, Nat.div_one]

@[simp]
lemma powFrobeniusAlgEquiv_apply [Fintype F] [Fintype E] (s : ℕ) (x : E) :
    powFrobeniusAlgEquiv F E s x = x ^ (Fintype.card F) ^ s :=
  frobeniusAlgEquiv_pow_apply s x

lemma isGalGenerator_powFrobeniusAlgEquiv_iff [Fintype F] [Fintype E] (s : ℕ) :
    IsGalGenerator F E (powFrobeniusAlgEquiv F E s) ↔ Nat.Coprime s (Module.finrank F E) :=
  isGalGenerator_pow_iff isGalGenerator_frobeniusAlgEquiv s

lemma isGalGenerator_iff_exists_coprime [Fintype F] [Finite E] {σ : E ≃ₐ[F] E} :
    IsGalGenerator F E σ ↔
      ∃ s : ℕ, 0 < s ∧ Nat.Coprime s (Module.finrank F E) ∧
        ∀ x : E, σ x = x ^ (Fintype.card F) ^ s := by
  have := Fintype.ofFinite E
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  constructor
  · intro hσ
    have hmem : σ ∈ Subgroup.zpowers (frobeniusAlgEquiv F E) := by
      rw [isGalGenerator_frobeniusAlgEquiv]; trivial
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord : orderOf (frobeniusAlgEquiv F E) = Module.finrank F E :=
      orderOf_frobeniusAlgEquiv
    set n := Module.finrank F E
    set r : ℕ := (m % (n : ℤ)).toNat
    have hpow : (frobeniusAlgEquiv F E) ^ r = σ := by
      rw [← hm]
      have hrm : (r : ℤ) = m % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
      rw [← zpow_natCast, hrm, ← hord]
      exact zpow_mod_orderOf (frobeniusAlgEquiv F E) m
    have hcop : Nat.Coprime r n := by
      rw [← isGalGenerator_pow_iff isGalGenerator_frobeniusAlgEquiv r, hpow]
      exact hσ
    refine ⟨r + n, by omega, by simpa [Nat.coprime_add_self_left] using hcop, fun x => ?_⟩
    rw [← powFrobeniusAlgEquiv_apply, powFrobeniusAlgEquiv, pow_add,
      show (frobeniusAlgEquiv F E) ^ n = 1 by rw [← hord]; exact pow_orderOf_eq_one _,
      mul_one, hpow]
  · rintro ⟨s, _, hcop, hfun⟩
    have heq : σ = powFrobeniusAlgEquiv F E s := by
      ext x; rw [hfun x, powFrobeniusAlgEquiv_apply]
    rw [heq, isGalGenerator_powFrobeniusAlgEquiv_iff]
    exact hcop

private lemma pow_eq_pow_iff_of_lt_orderOf {G : Type*} [Group G] {g : G} {i j : ℕ}
    (hi : i < orderOf g) (hj : j < orderOf g) (h : g ^ i = g ^ j) : i = j := by
  rcases le_total i j with hij | hji
  · have h1 : g ^ (j - i) = 1 := by
      have : g ^ (j - i) * g ^ i = 1 * g ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hij, h, one_mul]
      exact mul_right_cancel this
    have hdvd : orderOf g ∣ j - i := orderOf_dvd_of_pow_eq_one h1
    rcases Nat.eq_zero_or_pos (j - i) with hz | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd
      omega
  · have h1 : g ^ (i - j) = 1 := by
      have : g ^ (i - j) * g ^ j = 1 * g ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hji, h, one_mul]
      exact mul_right_cancel this
    have hdvd : orderOf g ∣ i - j := orderOf_dvd_of_pow_eq_one h1
    rcases Nat.eq_zero_or_pos (i - j) with hz | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd
      omega

namespace IsGalGenerator

lemma pow_finrank_eq_one [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) : σ ^ Module.finrank F E = 1 := by
  rw [← isGalGenerator_iff_orderOf.mp hσ]
  exact pow_orderOf_eq_one σ

lemma zpow_finrank_eq_one [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) : σ ^ (Module.finrank F E : ℤ) = 1 := by
  rw [zpow_natCast]
  exact hσ.pow_finrank_eq_one

lemma pow_eq_pow_mod [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (m : ℕ) :
    σ ^ m = σ ^ (m % Module.finrank F E) := by
  rw [← isGalGenerator_iff_orderOf.mp hσ]
  exact (pow_mod_orderOf σ m).symm

lemma zpow_eq_zpow_emod [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (m : ℤ) :
    σ ^ m = σ ^ (m % (Module.finrank F E : ℤ)) := by
  rw [← isGalGenerator_iff_orderOf.mp hσ]
  exact (zpow_mod_orderOf σ m).symm

lemma pow_injective_fin [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) :
    Function.Injective (fun i : Fin (Module.finrank F E) => σ ^ (i : ℕ)) := by
  intro i j hij
  have hord := isGalGenerator_iff_orderOf.mp hσ
  ext
  exact pow_eq_pow_iff_of_lt_orderOf (by omega) (by omega) hij

lemma pow_bijective_fin [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) :
    Function.Bijective (fun i : Fin (Module.finrank F E) => σ ^ (i : ℕ)) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ.pow_injective_fin, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F E]

lemma fixed_iff [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {x : E} :
    σ x = x ↔ x ∈ Set.range (algebraMap F E) := by
  constructor
  · intro hx
    have hall : ∀ τ : E ≃ₐ[F] E, τ x = x := by
      intro τ
      obtain ⟨m, rfl⟩ := isGalGenerator_iff.mp hσ τ
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hx, ih]
      | pred n ih =>
        have hinv : σ⁻¹ x = x := by
          apply σ.injective
          change (σ * σ⁻¹) x = σ x
          rw [mul_inv_cancel, AlgEquiv.one_apply, hx]
        rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) := by
      intro ⟨τ, _⟩
      exact hall τ
    rw [IsGalois.fixedField_top] at hmem
    exact IntermediateField.mem_bot.mp hmem
  · rintro ⟨c, rfl⟩
    exact σ.commutes c

lemma norm_eq_prod_fin [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (x : E) :
    algebraMap F E (Algebra.norm F x) =
      ∏ i : Fin (Module.finrank F E), (σ ^ (i : ℕ)) x := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  rw [Algebra.norm_eq_prod_automorphisms]
  exact (Fintype.prod_bijective (fun i : Fin (Module.finrank F E) => σ ^ (i : ℕ))
    hσ.pow_bijective_fin _ _ fun _ => rfl).symm

lemma norm_eq_prod_range [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (x : E) :
    algebraMap F E (Algebra.norm F x) =
      ∏ i ∈ Finset.range (Module.finrank F E), (σ ^ i) x := by
  rw [hσ.norm_eq_prod_fin]
  exact Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) x) (Module.finrank F E)

lemma norm_apply_self [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (x : E) :
    Algebra.norm F (σ x) = Algebra.norm F x := by
  apply (algebraMap F E).injective
  rw [hσ.norm_eq_prod_range, hσ.norm_eq_prod_range]
  set n := Module.finrank F E
  have hpos : 0 < n := Module.finrank_pos
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∏ i ∈ Finset.range n, (σ ^ i) (σ x) =
      ∏ i ∈ Finset.range n, (σ ^ (i + 1)) x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ, AlgEquiv.mul_apply]
  rw [h1, hm, Finset.prod_range_succ, Finset.prod_range_succ']
  rw [← hm, hσ.pow_finrank_eq_one, AlgEquiv.one_apply, pow_zero, AlgEquiv.one_apply, mul_comm]

end IsGalGenerator

end GaloisGenerator

section GeoAndNorms

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The geometric-sum $\sigma$-power product $\prod_{r=0}^{m-1} x^{\sigma^r}$,
corresponding to $x^{(\sigma^m - 1)/(\sigma - 1)}$. -/
def geoSigmaProd (σ : E ≃ₐ[F] E) (x : E) (m : ℕ) : E :=
  ∏ r ∈ Finset.range m, (σ ^ r) x

lemma geoSigmaProd_def (σ : E ≃ₐ[F] E) (x : E) (m : ℕ) :
    geoSigmaProd σ x m = ∏ r ∈ Finset.range m, (σ ^ r) x := by rfl

@[simp]
lemma geoSigmaProd_zero (σ : E ≃ₐ[F] E) (x : E) : geoSigmaProd σ x 0 = 1 := by
  simp [geoSigmaProd]

@[simp]
lemma geoSigmaProd_one (σ : E ≃ₐ[F] E) (x : E) : geoSigmaProd σ x 1 = x := by
  simp [geoSigmaProd]

lemma geoSigmaProd_succ (σ : E ≃ₐ[F] E) (x : E) (m : ℕ) :
    geoSigmaProd σ x (m + 1) = geoSigmaProd σ x m * (σ ^ m) x := by
  simp [geoSigmaProd, Finset.prod_range_succ]

lemma geoSigmaProd_mul (σ : E ≃ₐ[F] E) (x y : E) (m : ℕ) :
    geoSigmaProd σ (x * y) m = geoSigmaProd σ x m * geoSigmaProd σ y m := by
  simp [geoSigmaProd, map_mul, Finset.prod_mul_distrib]

lemma geoSigmaProd_inv (σ : E ≃ₐ[F] E) (x : E) (m : ℕ) :
    geoSigmaProd σ x⁻¹ m = (geoSigmaProd σ x m)⁻¹ := by
  simp [geoSigmaProd, map_inv₀, Finset.prod_inv_distrib]

lemma geoSigmaProd_ne_zero (σ : E ≃ₐ[F] E) {x : E} (hx : x ≠ 0) (m : ℕ) :
    geoSigmaProd σ x m ≠ 0 := by
  rw [geoSigmaProd_def]
  exact Finset.prod_ne_zero_iff.mpr fun r _ => (map_ne_zero (σ ^ r)).mpr hx

lemma geoSigmaProd_finrank [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) (x : E) :
    geoSigmaProd σ x (Module.finrank F E) = algebraMap F E (Algebra.norm F x) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  exact (hσ.norm_eq_prod_range x).symm

/-- The step-`d` $\sigma$-norm product $\prod_{i=0}^{r-1} x^{\sigma^{id}}$,
corresponding to $x^{(\sigma^{rd} - 1)/(\sigma^d - 1)}$. -/
def subNorm (σ : E ≃ₐ[F] E) (d r : ℕ) (x : E) : E :=
  ∏ i ∈ Finset.range r, (σ ^ (i * d)) x

lemma subNorm_def (σ : E ≃ₐ[F] E) (d r : ℕ) (x : E) :
    subNorm σ d r x = ∏ i ∈ Finset.range r, (σ ^ (i * d)) x := by rfl

@[simp]
lemma subNorm_zero (σ : E ≃ₐ[F] E) (d : ℕ) (x : E) : subNorm σ d 0 x = 1 := by
  simp [subNorm]

@[simp]
lemma subNorm_one (σ : E ≃ₐ[F] E) (d : ℕ) (x : E) : subNorm σ d 1 x = x := by
  simp [subNorm]

lemma subNorm_succ (σ : E ≃ₐ[F] E) (d r : ℕ) (x : E) :
    subNorm σ d (r + 1) x = subNorm σ d r x * (σ ^ (r * d)) x := by
  simp [subNorm, Finset.prod_range_succ]

lemma subNorm_mul (σ : E ≃ₐ[F] E) (d r : ℕ) (x y : E) :
    subNorm σ d r (x * y) = subNorm σ d r x * subNorm σ d r y := by
  simp [subNorm, map_mul, Finset.prod_mul_distrib]

lemma subNorm_inv (σ : E ≃ₐ[F] E) (d r : ℕ) (x : E) :
    subNorm σ d r x⁻¹ = (subNorm σ d r x)⁻¹ := by
  simp [subNorm, map_inv₀, Finset.prod_inv_distrib]

lemma subNorm_ne_zero (σ : E ≃ₐ[F] E) (d r : ℕ) {x : E} (hx : x ≠ 0) :
    subNorm σ d r x ≠ 0 := by
  rw [subNorm_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero (σ ^ (i * d))).mpr hx

lemma map_subNorm (σ : E ≃ₐ[F] E) (d r : ℕ) (m : ℕ) (x : E) :
    (σ ^ m) (subNorm σ d r x) = ∏ i ∈ Finset.range r, (σ ^ (i * d + m)) x := by
  rw [subNorm_def, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← AlgEquiv.mul_apply, ← pow_add, add_comm]

/-- The intermediate subfield of degree `d` over `F` fixed by `σ ^ d`, when `d ∣ [E : F]`. -/
def fixedSubfield (σ : E ≃ₐ[F] E) (d : ℕ) : IntermediateField F E :=
  IntermediateField.fixedField (Subgroup.zpowers (σ ^ d))

lemma mem_fixedSubfield_iff (σ : E ≃ₐ[F] E) (d : ℕ) {x : E} :
    x ∈ fixedSubfield σ d ↔ (σ ^ d) x = x := by
  constructor
  · intro hx
    exact hx ⟨σ ^ d, Subgroup.mem_zpowers (σ ^ d)⟩
  · intro hx ⟨τ, hτ⟩
    change τ x = x
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    clear hτ
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hx, ih]
    | pred k ih =>
      have hinv : (σ ^ d)⁻¹ x = x := by
        apply (σ ^ d).injective
        change ((σ ^ d) * (σ ^ d)⁻¹) x = (σ ^ d) x
        rw [mul_inv_cancel, AlgEquiv.one_apply, hx]
      rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]

lemma subNorm_eq_norm_fixedSubfield [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hdn : d ∣ Module.finrank F E) (x : E) :
    subNorm σ d (Module.finrank F E / d) x =
      algebraMap (fixedSubfield σ d) E (Algebra.norm (fixedSubfield σ d) x) := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  set n := Module.finrank F E
  set H := Subgroup.zpowers (σ ^ d)
  have hord_σ : orderOf σ = n := isGalGenerator_iff_orderOf.mp hσ
  have hord_d : orderOf (σ ^ d) = n / d := by
    rw [orderOf_pow, hord_σ, Nat.gcd_eq_right hdn]
  have hcardH : Fintype.card H = n / d := by
    rw [Fintype.card_zpowers, hord_d]
  have hfix : (fixedSubfield σ d).fixingSubgroup = H := by
    have hle : H ≤ (fixedSubfield σ d).fixingSubgroup := by
      intro τ hτ y
      exact y.2 ⟨τ, hτ⟩
    have hcard_eq : Nat.card (fixedSubfield σ d).fixingSubgroup = Nat.card H := by
      have h1 : Nat.card (fixedSubfield σ d).fixingSubgroup =
          Module.finrank (fixedSubfield σ d) E := by
        rw [← IsGalois.card_aut_eq_finrank (fixedSubfield σ d) E]
        exact Nat.card_congr (IntermediateField.fixingSubgroupEquiv (fixedSubfield σ d)).toEquiv
      have h2 : Module.finrank (fixedSubfield σ d) E = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      exact h1.trans h2
    exact (Subgroup.eq_of_le_of_card_ge hle hcard_eq.le).symm
  let e : (E ≃ₐ[fixedSubfield σ d] E) ≃* H :=
    (IntermediateField.fixingSubgroupEquiv (fixedSubfield σ d)).symm.trans
      (MulEquiv.subgroupCongr hfix)
  have he_apply : ∀ τ : E ≃ₐ[fixedSubfield σ d] E, ∀ y : E, (e τ : E ≃ₐ[F] E) y = τ y :=
    fun _ _ => rfl
  rw [Algebra.norm_eq_prod_automorphisms]
  have hprod1 : ∏ τ : E ≃ₐ[fixedSubfield σ d] E, τ x = ∏ τ : H, (τ : E ≃ₐ[F] E) x := by
    refine Fintype.prod_equiv e.toEquiv _ _ fun τ => ?_
    exact (he_apply τ x).symm
  rw [hprod1]
  let f : Fin (n / d) → H :=
    fun i => ⟨(σ ^ d) ^ (i : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, hcardH]⟩
    intro i j hij
    have hval : (σ ^ d) ^ (i : ℕ) = (σ ^ d) ^ (j : ℕ) := congrArg Subtype.val hij
    ext
    exact pow_eq_pow_iff_of_lt_orderOf (by rw [hord_d]; exact i.isLt)
      (by rw [hord_d]; exact j.isLt) hval
  rw [← Fintype.prod_bijective f hbij _ _ (fun _ => rfl),
    Fin.prod_univ_eq_prod_range (fun i => ((σ ^ d) ^ i) x), subNorm_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

lemma natCard_fixedSubfield [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 0 < d) (hdn : d ∣ Module.finrank F E) :
    Nat.card (fixedSubfield σ d) = Nat.card F ^ d := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  set n := Module.finrank F E
  set H := Subgroup.zpowers (σ ^ d)
  have hord_σ : orderOf σ = n := isGalGenerator_iff_orderOf.mp hσ
  have hord_d : orderOf (σ ^ d) = n / d := by
    rw [orderOf_pow, hord_σ, Nat.gcd_eq_right hdn]
  have hcardH : Nat.card H = n / d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hord_d]
  have hfin : Module.finrank (fixedSubfield σ d) E = n / d := by
    change Module.finrank (IntermediateField.fixedField H) E = n / d
    rw [IntermediateField.finrank_fixedField_eq_card H, hcardH]
  have hmul := Module.finrank_mul_finrank F (fixedSubfield σ d) E
  have hfinF : Module.finrank F (fixedSubfield σ d) = d := by
    have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdn) hd
    have h1 : Module.finrank F (fixedSubfield σ d) * (n / d) = d * (n / d) := by
      calc Module.finrank F (fixedSubfield σ d) * (n / d)
          = Module.finrank F (fixedSubfield σ d) * Module.finrank (fixedSubfield σ d) E := by
            rw [hfin]
        _ = n := hmul
        _ = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    exact Nat.eq_of_mul_eq_mul_right hnd h1
  have := Fintype.ofFinite (fixedSubfield σ d)
  have hcard_eq := Module.card_eq_pow_finrank (K := F) (V := fixedSubfield σ d)
  rw [hfinF, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcard_eq
  exact hcard_eq

lemma card_norm_eq [Fintype F] [Fintype E] [DecidableEq F] {c : F} (hc : c ≠ 0) :
    Fintype.card {a : E // Algebra.norm F a = c} =
      (Fintype.card E - 1) / (Fintype.card F - 1) := by
  classical
  let φ : Eˣ →* Fˣ := Units.map (Algebra.norm F)
  have hsurj : Function.Surjective φ := FiniteField.unitsMap_norm_surjective F E
  let u : Fˣ := Units.mk0 c hc
  obtain ⟨v, hv⟩ := hsurj u
  have hbij : Fintype.card {a : E // Algebra.norm F a = c} =
      Fintype.card (MonoidHom.ker φ) := by
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ =>
          have ha0 : a ≠ 0 := by
            intro h0
            have hnorm0 : Algebra.norm F (0 : E) = 0 := Algebra.norm_zero
            exact hc (by rw [← ha, h0, hnorm0])
          ⟨Units.mk0 a ha0 * v⁻¹, by
            simp only [MonoidHom.mem_ker, map_mul, map_inv, hv]
            ext
            change Algebra.norm F a * c⁻¹ = 1
            rw [ha, mul_inv_cancel₀ hc]⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨((w * v : Eˣ) : E), by
            have h1 : φ (w * v) = u := by
              rw [map_mul, MonoidHom.mem_ker.mp hw, one_mul, hv]
            have h2 := congrArg Units.val h1
            exact h2⟩
        left_inv := fun ⟨a, ha⟩ => by ext; simp
        right_inv := fun ⟨w, hw⟩ => by ext; simp }
  rw [hbij]
  have hquot : Fintype.card (Eˣ ⧸ MonoidHom.ker φ) = Fintype.card Fˣ :=
    Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (MonoidHom.ker φ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hquot] at hlag
  rw [Fintype.card_units, Fintype.card_units] at hlag
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hlag.symm

lemma card_subNorm_eq_one [Fintype F] [Fintype E] [DecidableEq E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {d : ℕ} (hd : 0 < d) (hdn : d ∣ Module.finrank F E) :
    Fintype.card {a : E // subNorm σ d (Module.finrank F E / d) a = 1} =
      (Fintype.card F ^ Module.finrank F E - 1) / (Fintype.card F ^ d - 1) := by
  classical
  have : Fintype (fixedSubfield σ d) := Fintype.ofFinite _
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    have h := Module.card_eq_pow_finrank (K := F) (V := E)
    simpa only [Nat.card_eq_fintype_card] using h
  have hcardK : Fintype.card (fixedSubfield σ d) = Fintype.card F ^ d := by
    have h := natCard_fixedSubfield hσ hd hdn
    simpa only [Nat.card_eq_fintype_card] using h
  rw [← hcardE, ← hcardK, ← card_norm_eq (F := fixedSubfield σ d) (E := E) one_ne_zero]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  rw [subNorm_eq_norm_fixedSubfield hσ hdn, ← map_one (algebraMap (fixedSubfield σ d) E),
    (algebraMap (fixedSubfield σ d) E).injective.eq_iff]

end GeoAndNorms

section LinearizedObjects

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Evaluation of a $\sigma$-linearized polynomial $\sum_{i=0}^k c_i x^{\sigma^i}$
as an `F`-linear endomorphism of `E`. -/
def sigmaPolyEval (σ : E ≃ₐ[F] E) (k : ℕ) (c : Fin (k + 1) → E) : E →ₗ[F] E :=
  ∑ i : Fin (k + 1), (LinearMap.mulLeft F (c i)).comp (σ ^ (i : ℕ)).toLinearMap

lemma sigmaPolyEval_def (σ : E ≃ₐ[F] E) (k : ℕ) (c : Fin (k + 1) → E) :
    sigmaPolyEval σ k c =
      ∑ i : Fin (k + 1), (LinearMap.mulLeft F (c i)).comp (σ ^ (i : ℕ)).toLinearMap := by rfl

@[simp]
lemma sigmaPolyEval_apply (σ : E ≃ₐ[F] E) (k : ℕ) (c : Fin (k + 1) → E) (x : E) :
    sigmaPolyEval σ k c x = ∑ i : Fin (k + 1), c i * (σ ^ (i : ℕ)) x := by
  simp [sigmaPolyEval]

/-- The $\sigma$-linearized trinomial $L(x) = a x + b x^\sigma - x^{\sigma^d}$
as an `F`-linear endomorphism of `E`. -/
def sigmaTrinomial (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) : E →ₗ[F] E :=
  LinearMap.mulLeft F a + (LinearMap.mulLeft F b).comp σ.toLinearMap - (σ ^ d).toLinearMap

lemma sigmaTrinomial_def (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) :
    sigmaTrinomial σ d a b =
      LinearMap.mulLeft F a + (LinearMap.mulLeft F b).comp σ.toLinearMap -
        (σ ^ d).toLinearMap := by rfl

@[simp]
lemma sigmaTrinomial_apply (σ : E ≃ₐ[F] E) (d : ℕ) (a b x : E) :
    sigmaTrinomial σ d a b x = a * x + b * σ x - (σ ^ d) x := by
  simp [sigmaTrinomial]

lemma sigmaTrinomial_eq_sigmaPolyEval (σ : E ≃ₐ[F] E) {d : ℕ} (hd : 2 ≤ d) (a b : E) :
    sigmaTrinomial σ d a b =
      sigmaPolyEval σ d (fun i => if i.1 = 0 then a else if i.1 = 1 then b
        else if i.1 = d then -1 else 0) := by
  ext x
  rw [sigmaTrinomial_apply, sigmaPolyEval_apply, Fin.sum_univ_eq_sum_range
    (fun i => (if i = 0 then a else if i = 1 then b else if i = d then -1 else 0) * (σ ^ i) x)]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range d',
      (if k + 1 + 1 = 0 then a else if k + 1 + 1 = 1 then b
        else if k + 1 + 1 = d' + 2 then -1 else 0) * (σ ^ (k + 1 + 1)) x = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < d' := Finset.mem_range.mp hk
    have h1 : k + 1 + 1 ≠ 0 := by omega
    have h2 : k + 1 + 1 ≠ 1 := by omega
    have h3 : k + 1 + 1 ≠ d' + 2 := by omega
    simp only [h1, h2, h3, ↓reduceIte, zero_mul]
  rw [hzero]
  have h0d : (0 : ℕ) ≠ d' + 2 := by omega
  have h1d : (1 : ℕ) ≠ d' + 2 := by omega
  simp only [Nat.succ_ne_zero, ↓reduceIte, h0d.symm, h1d.symm, pow_zero, AlgEquiv.one_apply,
    zero_add, pow_one, neg_one_mul]
  ring

/-- The $\sigma$-companion matrix $C_f \in E^{k \times k}$ of
$f(x) = c_0 x + c_1 x^\sigma + \cdots + c_{k-1} x^{\sigma^{k-1}} - x^{\sigma^k}$
from Theorem 1.2 (`th:maxker`). -/
def sigmaCompanion (k : ℕ) (c : Fin k → E) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun i j => if j.1 + 1 = k then c i else if j.1 + 1 = i.1 then 1 else 0

lemma sigmaCompanion_apply (k : ℕ) (c : Fin k → E) (i j : Fin k) :
    sigmaCompanion k c i j = if j.1 + 1 = k then c i else if j.1 + 1 = i.1 then 1 else 0 := by
  rfl

/-- The $\sigma$-companion matrix $C_L \in E^{d \times d}$ of the trinomial
$L(x) = a x + b x^\sigma - x^{\sigma^d}$. -/
def trinomialCompanion (d : ℕ) (a b : E) : Matrix (Fin d) (Fin d) E :=
  sigmaCompanion d (fun i => if i.1 = 0 then a else if i.1 = 1 then b else 0)

lemma trinomialCompanion_def (d : ℕ) (a b : E) :
    trinomialCompanion d a b =
      sigmaCompanion d (fun i => if i.1 = 0 then a else if i.1 = 1 then b else 0) := by rfl

lemma trinomialCompanion_apply (d : ℕ) (a b : E) (i j : Fin d) :
    trinomialCompanion d a b i j =
      if j.1 + 1 = d then (if i.1 = 0 then a else if i.1 = 1 then b else 0)
      else if j.1 + 1 = i.1 then 1 else 0 := by rfl

/-- The Frobenius companion matrix product $A_m = C C^\sigma \cdots C^{\sigma^{m-1}}$
(with $A_0 = I_k$). -/
def companionProd (σ : E ≃ₐ[F] E) {k : ℕ} (C : Matrix (Fin k) (Fin k) E) :
    ℕ → Matrix (Fin k) (Fin k) E
  | 0 => 1
  | m + 1 => companionProd σ C m * C.map (σ ^ m)

@[simp]
lemma companionProd_zero (σ : E ≃ₐ[F] E) {k : ℕ} (C : Matrix (Fin k) (Fin k) E) :
    companionProd σ C 0 = 1 := by rfl

@[simp]
lemma companionProd_succ (σ : E ≃ₐ[F] E) {k : ℕ} (C : Matrix (Fin k) (Fin k) E) (m : ℕ) :
    companionProd σ C (m + 1) = companionProd σ C m * C.map (σ ^ m) := by rfl

lemma companionProd_one (σ : E ≃ₐ[F] E) {k : ℕ} (C : Matrix (Fin k) (Fin k) E) :
    companionProd σ C 1 = C := by
  ext i j
  simp [companionProd]

/-- The entries $M_{l, k}$ of Section 3 (with 0-indexed row `l : Fin d` corresponding to
$l_{\mathrm{paper}} = l + 1 \in \{1, \dots, d\}$): for $k \le 0$, $M_{l, k} = 1$ iff
$k = (l + 1) - d$ and $0$ otherwise; for $k \ge 1$, $M_{l, k} = (A_k)_{l, d-1}$. -/
def trinomialM (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (l : Fin d) (k : ℤ) : E :=
  if k ≤ 0 then
    if k = (l.1 : ℤ) + 1 - d then 1 else 0
  else
    companionProd σ (trinomialCompanion d a b) k.toNat l ⟨d - 1, Nat.sub_lt l.pos Nat.one_pos⟩

lemma trinomialM_of_nonpos (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (l : Fin d) {k : ℤ} (hk : k ≤ 0) :
    trinomialM σ d a b l k = if k = (l.1 : ℤ) + 1 - d then 1 else 0 := by
  simp [trinomialM, hk]

lemma trinomialM_of_pos (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (l : Fin d) {k : ℤ} (hk : 0 < k) :
    trinomialM σ d a b l k =
      companionProd σ (trinomialCompanion d a b) k.toNat l
        ⟨d - 1, Nat.sub_lt l.pos Nat.one_pos⟩ := by
  simp [trinomialM, not_le.mpr hk]

/-- The expansion coefficients $c_{j, t}^k$ from Section 3 (`expressionMk`, `eqckjt`),
defined recursively on the number of expansion steps `j` (and proved in `Recursion.lean`
to agree with the explicit multi-index sum in Eq. (6)). -/
def trinomialC (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) : ℕ → ℕ → E
  | 0, t => if t = 0 then 1 else 0
  | j + 1, 0 => trinomialC σ d a b k j 0 * (σ ^ (k - (j : ℤ) * d - 1)) a
  | j + 1, t + 1 =>
      trinomialC σ d a b k j (t + 1) * (σ ^ (k - (j : ℤ) * d + t)) a +
        trinomialC σ d a b k j t * (σ ^ (k - (j : ℤ) * d + t - 1)) b

@[simp]
lemma trinomialC_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (t : ℕ) :
    trinomialC σ d a b k 0 t = if t = 0 then 1 else 0 := by rfl

lemma trinomialC_succ_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j : ℕ) :
    trinomialC σ d a b k (j + 1) 0 =
      trinomialC σ d a b k j 0 * (σ ^ (k - (j : ℤ) * d - 1)) a := by rfl

lemma trinomialC_succ_succ (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j t : ℕ) :
    trinomialC σ d a b k (j + 1) (t + 1) =
      trinomialC σ d a b k j (t + 1) * (σ ^ (k - (j : ℤ) * d + t)) a +
        trinomialC σ d a b k j t * (σ ^ (k - (j : ℤ) * d + t - 1)) b := by rfl

/-- The Pascal-form coefficients $z_{j, i}^k$ from Lemma 3.5 (`trianglepascal`). -/
def trinomialZ (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) : ℕ → ℕ → E
  | 0, i => if i = 0 then 1 else 0
  | j + 1, i =>
      if i = 0 then trinomialZ σ d a b k j 0 * (σ ^ (k - (j : ℤ) * d - 1)) a
      else if i < j + 1 then trinomialZ σ d a b k j i * (σ ^ (k - (j : ℤ) * d + i - 1)) a
      else if i = j + 1 then trinomialZ σ d a b k j j * (σ ^ (k - (j : ℤ) * d + j - 1)) b
      else 0

@[simp]
lemma trinomialZ_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (i : ℕ) :
    trinomialZ σ d a b k 0 i = if i = 0 then 1 else 0 := by rfl

lemma trinomialZ_succ_zero (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j : ℕ) :
    trinomialZ σ d a b k (j + 1) 0 =
      trinomialZ σ d a b k j 0 * (σ ^ (k - (j : ℤ) * d - 1)) a := by rfl

lemma trinomialZ_succ_of_lt (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) {j i : ℕ}
    (hi0 : 0 < i) (hij : i < j + 1) :
    trinomialZ σ d a b k (j + 1) i =
      trinomialZ σ d a b k j i * (σ ^ (k - (j : ℤ) * d + i - 1)) a := by
  simp [trinomialZ, hi0.ne', hij]

lemma trinomialZ_succ_self (σ : E ≃ₐ[F] E) (d : ℕ) (a b : E) (k : ℤ) (j : ℕ) :
    trinomialZ σ d a b k (j + 1) (j + 1) =
      trinomialZ σ d a b k j j * (σ ^ (k - (j : ℤ) * d + j - 1)) b := by
  simp [trinomialZ]

/-- The explicit multi-index sum appearing on the left-hand side of Theorem 1.4 (`th:main`,
`main.tex:204-205`) for $n = d(d-1) + g$ and index $t \in \{0, \dots, d-1\}$. -/
def trinomialClosedSum (σ : E ≃ₐ[F] E) (d g : ℕ) (a b : E) (t : ℕ) : E :=
  ∑ i ∈ (Fintype.piFinset fun _ : Fin (t + 1) => Finset.range (d - t)).filter
      (fun i => ∑ u, i u = d - 1 - t),
    (∏ u : Fin (t + 1),
      ∏ j ∈ Finset.Icc 1 (i u),
        (σ ^ (d * (d - 1 - (∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) => r.1 < u.1), i r) -
          j - u.1) + g + u.1)) a) *
    (∏ u : Fin t,
      (σ ^ (d * (d - 2 - (∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) => r.1 ≤ u.1), i r) -
        u.1) + u.1 + g)) b)

lemma trinomialClosedSum_def (σ : E ≃ₐ[F] E) (d g : ℕ) (a b : E) (t : ℕ) :
    trinomialClosedSum σ d g a b t =
      ∑ i ∈ (Fintype.piFinset fun _ : Fin (t + 1) => Finset.range (d - t)).filter
          (fun i => ∑ u, i u = d - 1 - t),
        (∏ u : Fin (t + 1),
          ∏ j ∈ Finset.Icc 1 (i u),
            (σ ^ (d * (d - 1 - (∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) => r.1 < u.1), i r) -
              j - u.1) + g + u.1)) a) *
        (∏ u : Fin t,
          (σ ^ (d * (d - 2 - (∑ r ∈ Finset.univ.filter (fun r : Fin (t + 1) => r.1 ≤ u.1), i r) -
            u.1) + u.1 + g)) b) := by rfl

end LinearizedObjects

end Papers.arxiv_2012_14861
