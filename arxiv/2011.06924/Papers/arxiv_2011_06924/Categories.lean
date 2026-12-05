module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elton Pasku, "On a connection between fuzzy
   subgroups and $F$-inverse covers of inverse monoids", arXiv:2011.06924 (v1),
   https://arxiv.org/abs/2011.06924. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2011_06924.PetrichCover

/-!
# The Categories $\mathfrak{F}\mathfrak{G}$ and $\mathfrak{F}\mathfrak{C}$

This module formalizes Section 2 (and the fuzzy-subgroup preliminaries of Section 1) of Elton
Pasku, *On a connection between fuzzy subgroups and $F$-inverse covers of inverse monoids*
(`arXiv:2011.06924v1`):

1. **Fuzzy subgroups (`IsFuzzySubgroup` and `FuzzySubgroupObj`)**: Rosenfeld's axioms for fuzzy
   subgroups $\mu : G \to [0, 1]$, the derived identities $\mu(x^{-1}) = \mu(x)$ and
   $\mu(x) \le \mu(1)$, the triple representation $(G, \mu, U)$ with surjective $\mu : G \to U$
   for $U \subseteq [0, 1]$, and the induced commutative idempotent inverse monoid structure on
   $(U, \wedge, \mu(1))$ making $\mu : G \to U$ a covering dual premorphism.
2. **The category $\mathfrak{F}\mathfrak{G}$ (`FuzzySubgroupObj`, `FuzzySubgroupHom`)**: objects
   $(G, \mu, U)$ and morphisms $(f, \lambda)$ where $f : G \to^* H$ is a group homomorphism,
   $\lambda : U \to V$ is order-preserving with $\lambda(\sup U) = \sup V$, and
   $\mu_2 \circ f = \lambda \circ \mu_1$, together with the bijection (`fuzzyValHomEquivMonoidHom`)
   between order-preserving top-preserving maps $U \to V$ and monoid homomorphisms
   $(U, \wedge) \to^* (V, \wedge)$.
3. **The category $\mathfrak{F}\mathfrak{C}$ (`FInverseCoverObj`, `FInverseCoverHom`)**: objects
   $(T, M, \varphi)$ consisting of an $F$-inverse monoid $T$, an inverse monoid $M$, and a
   surjective idempotent-separating monoid homomorphism $\varphi : T \to^* M$, and morphisms
   $(f_*, \lambda)$ of monoid homomorphisms preserving $\sigma$-class greatest elements
   (`IsSigmaMaxPreserving`) and satisfying $\varphi' \circ f_* = \lambda \circ \varphi$.

## Main declarations

- `IsFuzzySubgroup`, `IsFuzzySubgroup.inv_eq`, `IsFuzzySubgroup.le_one`.
- `FuzzySubgroupObj`, `FuzzySubgroupObj.le_one`, `FuzzySubgroupObj.le_μ_one`,
  `FuzzySubgroupObj.isGreatest_μ_one`, `FuzzySubgroupObj.sSup_U_eq`,
  `FuzzySubgroupObj.instInverseMonoidVal`, `FuzzySubgroupObj.naturalLE_val_iff`,
  `FuzzySubgroupObj.isDualPremorphism_μ`, `FuzzySubgroupObj.covering_μ`.
- `FuzzySubgroupHom`, `FuzzySubgroupObj.instCategory`, `fuzzyValHomEquivMonoidHom`.
- `IsSigmaMaxPreserving`, `isSigmaMaxPreserving_iff_sigmaMax`,
  `isSigmaMaxPreserving_monoidHom_iff_sigmaMax`, `FInverseCoverObj`,
  `FInverseCoverHom`, `FInverseCoverObj.instCategory`.

## Source correspondence

- `arXiv:2011.06924v1` (`main.tex`):
  - Section 1 (`main.tex:61-73`): `IsFuzzySubgroup`, `IsFuzzySubgroup.inv_eq`,
    `IsFuzzySubgroup.le_one`, `FuzzySubgroupObj.instInverseMonoidVal`,
    `FuzzySubgroupObj.isDualPremorphism_μ`.
  - Section 2 (`main.tex:84-103`): `FuzzySubgroupObj`, `FuzzySubgroupHom`,
    `FuzzySubgroupObj.instCategory`, `fuzzyValHomEquivMonoidHom`.
  - Section 2 (`main.tex:105-112`): `IsSigmaMaxPreserving`, `FInverseCoverObj`,
    `FInverseCoverHom`, `FInverseCoverObj.instCategory`.
-/

namespace Papers.arxiv_2011_06924

open CategoryTheory InverseSemigroup

universe u v

@[expose] public section

section FuzzySubgroups

/-- Rosenfeld's definition of a *fuzzy subgroup* of a group $G$: a function $\mu : G \to \mathbb{R}$
taking values in $[0, 1]$ such that $\min\{\mu(x), \mu(y)\} \le \mu(x y)$ and
$\mu(x) \le \mu(x^{-1})$ for all $x, y \in G$. -/
def IsFuzzySubgroup {G : Type*} [Group G] (μ : G → ℝ) : Prop :=
  (∀ x : G, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)) ∧
    (∀ x : G, μ x ≤ μ x⁻¹)

/-- Definitional unfolding of `IsFuzzySubgroup`. -/
lemma isFuzzySubgroup_def {G : Type*} [Group G] (μ : G → ℝ) :
    IsFuzzySubgroup μ =
      ((∀ x : G, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)) ∧
        (∀ x : G, μ x ≤ μ x⁻¹)) := rfl

/-- Characterization of `IsFuzzySubgroup`. -/
@[simp, grind =]
theorem isFuzzySubgroup_iff {G : Type*} [Group G] {μ : G → ℝ} :
    IsFuzzySubgroup μ ↔
      (∀ x : G, μ x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)) ∧
        (∀ x : G, μ x ≤ μ x⁻¹) := Iff.rfl

/-- In any fuzzy subgroup $\mu$ of $G$, $\mu(x^{-1}) = \mu(x)$ for all $x \in G$. -/
theorem IsFuzzySubgroup.inv_eq {G : Type*} [Group G] {μ : G → ℝ} (hμ : IsFuzzySubgroup μ)
    (x : G) : μ x⁻¹ = μ x :=
  le_antisymm (by simpa only [inv_inv] using hμ.2.2 x⁻¹) (hμ.2.2 x)

/-- In any fuzzy subgroup $\mu$ of $G$, $\mu(x) \le \mu(1)$ for all $x \in G$. -/
theorem IsFuzzySubgroup.le_one {G : Type*} [Group G] {μ : G → ℝ} (hμ : IsFuzzySubgroup μ)
    (x : G) : μ x ≤ μ 1 := by
  have h1 := hμ.2.1 x x⁻¹
  rw [hμ.inv_eq x, min_self, mul_inv_cancel] at h1
  exact h1

/-- An object $(G, \mu, U)$ of the category $\mathfrak{F}\mathfrak{G}$ of fuzzy subgroups:
a group $G$, a subset $U \subseteq [0, 1]$, and a surjective map $\mu : G \to U$ satisfying
$\min\{\mu(x), \mu(y)\} \le \mu(x y)$ and $\mu(x^{-1}) = \mu(x)$. -/
structure FuzzySubgroupObj where
  /-- Underlying group $G$. -/
  G : Type u
  /-- Group structure on $G$. -/
  [group : Group G]
  /-- Image subset $U \subseteq [0, 1]$ of truth values. -/
  U : Set ℝ
  /-- Containment $U \subseteq [0, 1]$. -/
  subset_Icc : U ⊆ Set.Icc (0 : ℝ) 1
  /-- Surjective membership map $\mu : G \to U$. -/
  μ : G → U
  /-- Surjectivity of $\mu$ onto $U$. -/
  surjective : Function.Surjective μ
  /-- Fuzzy multiplication axiom $\min\{\mu(x), \mu(y)\} \le \mu(x y)$. -/
  mul_ge_min : ∀ x y : G, min (μ x) (μ y) ≤ μ (x * y)
  /-- Fuzzy inversion axiom $\mu(x^{-1}) = \mu(x)$. -/
  inv_eq : ∀ x : G, μ x⁻¹ = μ x

/-- Canonical `Group` instance on the underlying group `F.G` of a fuzzy subgroup object. -/
instance FuzzySubgroupObj.instGroup (F : FuzzySubgroupObj.{u}) : Group F.G :=
  F.group

namespace FuzzySubgroupObj

/-- Every value $\mu(x)$ is bounded above by $\mu(1)$ in `F.U`. -/
theorem le_one (F : FuzzySubgroupObj.{u}) (x : F.G) : F.μ x ≤ F.μ 1 := by
  have h1 := F.mul_ge_min x x⁻¹
  rw [F.inv_eq x, min_self, mul_inv_cancel] at h1
  exact h1

/-- Every element $u \in U$ is bounded above by $\mu(1)$ in `F.U`. -/
theorem le_μ_one (F : FuzzySubgroupObj.{u}) (u : F.U) : u ≤ F.μ 1 := by
  obtain ⟨x, rfl⟩ := F.surjective u
  exact F.le_one x

/-- `(F.μ 1 : ℝ)` is the greatest element of `F.U`. -/
theorem isGreatest_μ_one (F : FuzzySubgroupObj.{u}) : IsGreatest F.U (F.μ 1 : ℝ) :=
  ⟨(F.μ 1).2, fun v hv ↦ F.le_μ_one ⟨v, hv⟩⟩

/-- The supremum $\sup U$ in $\mathbb{R}$ equals `(F.μ 1 : ℝ)`. -/
theorem sSup_U_eq (F : FuzzySubgroupObj.{u}) : sSup F.U = (F.μ 1 : ℝ) :=
  F.isGreatest_μ_one.csSup_eq

/-- Viewing `F.U` as a commutative idempotent inverse monoid under $u \wedge v = \min\{u, v\}$
with unit $\mu(1)$ and `star u = u`. -/
instance instInverseMonoidVal (F : FuzzySubgroupObj.{u}) : InverseMonoid F.U where
  mul u v := min u v
  mul_assoc := min_assoc
  one := F.μ 1
  one_mul u := min_eq_right (F.le_μ_one u)
  mul_one u := min_eq_left (F.le_μ_one u)
  star u := u
  star_involutive _ := rfl
  star_mul u v := min_comm u v
  mul_star_mul_self u := by
    change min (min u u) u = u
    rw [min_self, min_self]
  comm_of_idempotent {u v} _ _ := min_comm u v

/-- Multiplication in `F.U` is `min`. -/
@[simp, grind =]
lemma val_mul_eq_min (F : FuzzySubgroupObj.{u}) (u v : F.U) : u * v = min u v := rfl

/-- The multiplicative identity in `F.U` is `F.μ 1`. -/
lemma val_one_eq (F : FuzzySubgroupObj.{u}) : (1 : F.U) = F.μ 1 := rfl

/-- Involution in `F.U` is the identity. -/
@[simp, grind =]
lemma val_star_eq (F : FuzzySubgroupObj.{u}) (u : F.U) : star u = u := rfl

/-- On `(F.U, ∧)`, the natural partial order `NaturalLE` coincides with the subtype order from
$[0, 1]$. -/
theorem naturalLE_val_iff (F : FuzzySubgroupObj.{u}) {u v : F.U} :
    NaturalLE u v ↔ u ≤ v := by
  rw [InverseSemigroup.naturalLE_iff]
  change u = min (min v u) u ↔ u ≤ v
  rw [min_assoc, min_self, eq_comm, min_eq_right_iff]

/-- Every element of `F.U` is an idempotent in `(F.U, ∧)`. -/
theorem mem_idempotents_val (F : FuzzySubgroupObj.{u}) (u : F.U) : u ∈ idempotents F.U :=
  min_self u

/-- Any two elements of `F.U` are related by `minGroupCon F.U`. -/
theorem minGroupCon_val (F : FuzzySubgroupObj.{u}) (u v : F.U) : minGroupCon F.U u v :=
  minGroupCon_of_mem_idempotents (F.mem_idempotents_val u) (F.mem_idempotents_val v)

/-- The greatest element of the single $\sigma$-class of `(F.U, ∧)` is `1 = F.μ 1`. -/
theorem sigmaMax_val_eq_one (F : FuzzySubgroupObj.{u}) (m : F.U)
    (hmax : ∀ y : F.U, minGroupCon F.U y m → NaturalLE y m) : m = 1 :=
  le_antisymm (F.le_μ_one m) ((F.naturalLE_val_iff).mp (hmax 1 (F.minGroupCon_val 1 m)))

/-- Regarded as a map into the inverse monoid `(F.U, ∧)`, $\mu : G \to U$ is a dual
premorphism. -/
theorem isDualPremorphism_μ (F : FuzzySubgroupObj.{u}) : IsDualPremorphism F.μ :=
  ⟨fun x ↦ F.inv_eq x, fun x y ↦ F.naturalLE_val_iff.mpr (F.mul_ge_min x y)⟩

/-- Surjectivity of $\mu : G \to U$ yields the covering property
$\forall u \in U,\; \exists x \in G,\; u \le \mu(x)$ in `(F.U, ∧)`. -/
theorem covering_μ (F : FuzzySubgroupObj.{u}) : ∀ u : F.U, ∃ x : F.G, NaturalLE u (F.μ x) :=
  fun u ↦ let ⟨x, hx⟩ := F.surjective u; ⟨x, hx ▸ NaturalLE.refl _⟩

end FuzzySubgroupObj

/-- A morphism $(f, \lambda) : (G, \mu_1, U) \to (H, \mu_2, V)$ in $\mathfrak{F}\mathfrak{G}$:
a group homomorphism $f : G \to^* H$ and an order-preserving map $\lambda : U \to V$ preserving
the greatest element ($\lambda(\sup U) = \sup V$) with $\mu_2 \circ f = \lambda \circ \mu_1$. -/
@[ext]
structure FuzzySubgroupHom (X Y : FuzzySubgroupObj.{u}) where
  /-- Group homomorphism $f : X.G \to^* Y.G$. -/
  f : X.G →* Y.G
  /-- Order-preserving truth-value map $\lambda : X.U \to Y.U$. -/
  mapVal : X.U → Y.U
  /-- Monotonicity of $\lambda$. -/
  monotone_mapVal : Monotone mapVal
  /-- Preservation of the top element $\lambda(\mu_1(1)) = \mu_2(1)$. -/
  mapVal_top : mapVal (X.μ 1) = Y.μ 1
  /-- Compatibility $\mu_2(f(x)) = \lambda(\mu_1(x))$ for all $x \in X.G$. -/
  comm : ∀ x : X.G, Y.μ (f x) = mapVal (X.μ x)

namespace FuzzySubgroupHom

/-- Preservation of `sSup` in $\mathbb{R}$ by `h.mapVal`. -/
theorem mapVal_sSup {X Y : FuzzySubgroupObj.{u}} (h : FuzzySubgroupHom X Y) :
    (h.mapVal ⟨sSup X.U, X.sSup_U_eq ▸ (X.μ 1).2⟩ : ℝ) = sSup Y.U := by
  have htop : (⟨sSup X.U, X.sSup_U_eq ▸ (X.μ 1).2⟩ : X.U) = X.μ 1 :=
    Subtype.ext X.sSup_U_eq
  rw [htop, h.mapVal_top, Y.sSup_U_eq]

/-- Viewing `h.mapVal : X.U → Y.U` as a monoid homomorphism $(X.U, \wedge) \to^* (Y.U, \wedge)$. -/
def mapValMonoidHom {X Y : FuzzySubgroupObj.{u}} (h : FuzzySubgroupHom X Y) : X.U →* Y.U where
  toFun := h.mapVal
  map_one' := h.mapVal_top
  map_mul' u v := by
    change h.mapVal (min u v) = min (h.mapVal u) (h.mapVal v)
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, min_eq_left (h.monotone_mapVal huv)]
    · rw [min_eq_right hvu, min_eq_right (h.monotone_mapVal hvu)]

/-- Evaluation of `mapValMonoidHom`. -/
@[simp, grind =]
lemma mapValMonoidHom_apply {X Y : FuzzySubgroupObj.{u}} (h : FuzzySubgroupHom X Y) (u : X.U) :
    h.mapValMonoidHom u = h.mapVal u := rfl

end FuzzySubgroupHom

/-- Bijection (`main.tex:93-103`) between order-preserving top-preserving maps $U \to V$ and
monoid homomorphisms $(U, \wedge) \to^* (V, \wedge)$. -/
def fuzzyValHomEquivMonoidHom (X Y : FuzzySubgroupObj.{u}) :
    {lam : X.U → Y.U // Monotone lam ∧ lam (X.μ 1) = Y.μ 1} ≃ (X.U →* Y.U) where
  toFun p :=
    { toFun := p.1
      map_one' := p.2.2
      map_mul' := fun u v ↦ by
        change p.1 (min u v) = min (p.1 u) (p.1 v)
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv, min_eq_left (p.2.1 huv)]
        · rw [min_eq_right hvu, min_eq_right (p.2.1 hvu)] }
  invFun φ :=
    ⟨φ, fun u v huv ↦ by
      have hmin : min u v = u := min_eq_left huv
      have hφ : φ u = min (φ u) (φ v) := by
        calc
          φ u = φ (u * v) := congrArg φ hmin.symm
          _ = φ u * φ v := map_mul φ u v
      exact min_eq_left_iff.mp hφ.symm,
      map_one φ⟩
  left_inv _ := rfl
  right_inv _ := MonoidHom.ext fun _ ↦ rfl

/-- Category instance on `FuzzySubgroupObj.{u}` ($\mathfrak{F}\mathfrak{G}$). -/
instance FuzzySubgroupObj.instCategory : Category.{u, u + 1} FuzzySubgroupObj.{u} where
  Hom X Y := FuzzySubgroupHom X Y
  id X :=
    { f := MonoidHom.id X.G
      mapVal := id
      monotone_mapVal := monotone_id
      mapVal_top := rfl
      comm := fun _ ↦ rfl }
  comp h₁ h₂ :=
    { f := h₂.f.comp h₁.f
      mapVal := h₂.mapVal ∘ h₁.mapVal
      monotone_mapVal := h₂.monotone_mapVal.comp h₁.monotone_mapVal
      mapVal_top := by simp only [Function.comp_apply, h₁.mapVal_top, h₂.mapVal_top]
      comm := fun x ↦ by simp only [MonoidHom.comp_apply, Function.comp_apply, h₂.comm, h₁.comm] }
  id_comp _ := FuzzySubgroupHom.ext (MonoidHom.id_comp _) rfl
  comp_id _ := FuzzySubgroupHom.ext (MonoidHom.comp_id _) rfl
  assoc _ _ _ := FuzzySubgroupHom.ext (MonoidHom.comp_assoc _ _ _) rfl

/-- Component `f` of the identity morphism in `FuzzySubgroupObj`. -/
@[simp, grind =]
lemma FuzzySubgroupObj.id_f (X : FuzzySubgroupObj.{u}) :
    (𝟙 X : FuzzySubgroupHom X X).f = MonoidHom.id X.G := rfl

/-- Component `mapVal` of the identity morphism in `FuzzySubgroupObj`. -/
@[simp, grind =]
lemma FuzzySubgroupObj.id_mapVal (X : FuzzySubgroupObj.{u}) :
    (𝟙 X : FuzzySubgroupHom X X).mapVal = id := rfl

/-- Component `f` of composition in `FuzzySubgroupObj`. -/
@[simp, grind =]
lemma FuzzySubgroupObj.comp_f {X Y Z : FuzzySubgroupObj.{u}}
    (h₁ : X ⟶ Y) (h₂ : Y ⟶ Z) : (h₁ ≫ h₂).f = h₂.f.comp h₁.f := rfl

/-- Component `mapVal` of composition in `FuzzySubgroupObj`. -/
@[simp, grind =]
lemma FuzzySubgroupObj.comp_mapVal {X Y Z : FuzzySubgroupObj.{u}}
    (h₁ : X ⟶ Y) (h₂ : Y ⟶ Z) : (h₁ ≫ h₂).mapVal = h₂.mapVal ∘ h₁.mapVal := rfl

end FuzzySubgroups

section FInverseCovers

/-- A map $f : S \to T$ between inverse semigroups *preserves $\sigma$-class greatest elements*
if whenever $m \in S$ is the greatest element of its $\sigma_S$-class under `NaturalLE`, $f(m)$
is the greatest element of its $\sigma_T$-class under `NaturalLE`. -/
def IsSigmaMaxPreserving {S : Type*} {T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (f : S → T) : Prop :=
  ∀ m : S, (∀ y : S, minGroupCon S y m → NaturalLE y m) →
    ∀ z : T, minGroupCon T z (f m) → NaturalLE z (f m)

/-- Definitional unfolding of `IsSigmaMaxPreserving`. -/
lemma isSigmaMaxPreserving_def {S : Type*} {T : Type*} [InverseSemigroup S] [InverseSemigroup T]
    (f : S → T) :
    IsSigmaMaxPreserving f =
      ∀ m : S, (∀ y : S, minGroupCon S y m → NaturalLE y m) →
        ∀ z : T, minGroupCon T z (f m) → NaturalLE z (f m) := rfl

/-- The identity map satisfies `IsSigmaMaxPreserving`. -/
theorem isSigmaMaxPreserving_id {S : Type*} [InverseSemigroup S] :
    IsSigmaMaxPreserving (id : S → S) :=
  fun _ hm _ hz ↦ hm _ hz

/-- `IsSigmaMaxPreserving` is closed under function composition. -/
theorem IsSigmaMaxPreserving.comp {S : Type*} {T : Type*} {W : Type*}
    [InverseSemigroup S] [InverseSemigroup T] [InverseSemigroup W]
    {g : T → W} {f : S → T} (hg : IsSigmaMaxPreserving g) (hf : IsSigmaMaxPreserving f) :
    IsSigmaMaxPreserving (g ∘ f) :=
  fun m hm ↦ hg (f m) (hf m hm)

/-- Between $F$-inverse semigroups, `IsSigmaMaxPreserving f` is equivalent to `f (hS.sigmaMax s)`
being the $\sigma_T$-maximum of its own class for every $s \in S$. -/
theorem isSigmaMaxPreserving_iff_sigmaMax {S : Type*} {T : Type*}
    [InverseSemigroup S] [InverseSemigroup T] (hS : IsFInverse S) (hT : IsFInverse T)
    {f : S → T} :
    IsSigmaMaxPreserving f ↔ ∀ s : S, f (hS.sigmaMax s) = hT.sigmaMax (f (hS.sigmaMax s)) := by
  refine ⟨fun hf s ↦ ?_, fun hf m hm z hz ↦ ?_⟩
  · exact hT.sigmaMax_unique ((minGroupCon T).refl (f (hS.sigmaMax s)))
      (hf (hS.sigmaMax s) fun y hy ↦
        hS.naturalLE_sigmaMax ((minGroupCon S).trans hy (hS.sigmaMax_rel s)))
  · have hm_eq : m = hS.sigmaMax m := hS.sigmaMax_unique ((minGroupCon S).refl m) hm
    rw [hm_eq] at hz ⊢
    rw [hf m]
    exact hT.naturalLE_sigmaMax hz

/-- For a monoid homomorphism $f : S \to^* T$ between $F$-inverse monoids, `IsSigmaMaxPreserving f`
is equivalent to commuting with `sigmaMax`. -/
theorem isSigmaMaxPreserving_monoidHom_iff_sigmaMax {S : Type*} {T : Type*}
    [InverseMonoid S] [InverseMonoid T] (hS : IsFInverse S) (hT : IsFInverse T)
    {f : S →* T} :
    IsSigmaMaxPreserving f ↔ ∀ s : S, f (hS.sigmaMax s) = hT.sigmaMax (f s) := by
  rw [isSigmaMaxPreserving_iff_sigmaMax hS hT]
  refine ⟨fun hf s ↦ (hf s).trans (hT.sigmaMax_eq_of_minGroupCon ?_), fun hf s ↦ ?_⟩
  · obtain ⟨e, he, hse⟩ := InverseSemigroup.minGroupCon_iff.mp (hS.sigmaMax_rel s)
    refine InverseSemigroup.minGroupCon_iff.mpr ⟨f e, ?_, ?_⟩
    · rw [InverseSemigroup.mem_idempotents_iff] at he ⊢
      rw [← map_mul, he]
    · rw [← map_mul, ← map_mul, hse]
  · rw [hf s, hT.sigmaMax_eq_of_minGroupCon (hT.sigmaMax_rel (f s))]

/-- Any monoid homomorphism $\lambda : X.U \to^* Y.U$ preserves $\sigma$-class greatest
elements. -/
theorem isSigmaMaxPreserving_valMonoidHom (X Y : FuzzySubgroupObj.{u}) (lam : X.U →* Y.U) :
    IsSigmaMaxPreserving lam := by
  intro m hm z _
  have hm1 : m = 1 := X.sigmaMax_val_eq_one m hm
  rw [hm1, map_one]
  exact Y.naturalLE_val_iff.mpr (Y.le_μ_one z)

/-- An object $(T, M, \varphi)$ of the category $\mathfrak{F}\mathfrak{C}$ of $F$-inverse
covers of inverse monoids: an $F$-inverse monoid $T$, an inverse monoid $M$, and a surjective
idempotent-separating monoid homomorphism $\varphi : T \to^* M$. -/
structure FInverseCoverObj where
  /-- Covering $F$-inverse monoid $T$. -/
  T : Type u
  /-- Inverse monoid structure on $T$. -/
  [inverseMonoidT : InverseMonoid T]
  /-- Witness that $T$ is an $F$-inverse monoid. -/
  isFInverse : IsFInverse T
  /-- Base inverse monoid $M$. -/
  M : Type v
  /-- Inverse monoid structure on $M$. -/
  [inverseMonoidM : InverseMonoid M]
  /-- Covering homomorphism $\varphi : T \to^* M$. -/
  φ : T →* M
  /-- Surjectivity of $\varphi$. -/
  surjective : Function.Surjective φ
  /-- Idempotent separation of $\varphi$. -/
  idempotent_separating : IsIdempotentSeparatingHom φ.toMulHom

/-- Canonical `InverseMonoid` instance on the covering monoid `X.T`. -/
instance FInverseCoverObj.instInverseMonoidT (X : FInverseCoverObj.{u, v}) :
    InverseMonoid X.T :=
  X.inverseMonoidT

/-- Canonical `InverseMonoid` instance on the base inverse monoid `X.M`. -/
instance FInverseCoverObj.instInverseMonoidM (X : FInverseCoverObj.{u, v}) :
    InverseMonoid X.M :=
  X.inverseMonoidM

/-- A morphism $(f_*, \lambda) : (T, M, \varphi) \to (T', M', \varphi')$ in
$\mathfrak{F}\mathfrak{C}$: monoid homomorphisms $f_* : T \to^* T'$ and $\lambda : M \to^* M'$
preserving $\sigma$-class greatest elements and satisfying
$\varphi' \circ f_* = \lambda \circ \varphi$. -/
@[ext]
structure FInverseCoverHom (X Y : FInverseCoverObj.{u, v}) where
  /-- Monoid homomorphism $f_* : X.T \to^* Y.T$. -/
  fStar : X.T →* Y.T
  /-- Monoid homomorphism $\lambda : X.M \to^* Y.M$. -/
  lam : X.M →* Y.M
  /-- $f_*$ maps $\sigma$-class greatest elements to $\sigma$-class greatest elements. -/
  sigmaMax_fStar : IsSigmaMaxPreserving fStar
  /-- $\lambda$ maps $\sigma$-class greatest elements to $\sigma$-class greatest elements. -/
  sigmaMax_lam : IsSigmaMaxPreserving lam
  /-- Square commutativity $\varphi' \circ f_* = \lambda \circ \varphi$. -/
  comm : ∀ t : X.T, Y.φ (fStar t) = lam (X.φ t)

/-- Category instance on `FInverseCoverObj.{u, v}` ($\mathfrak{F}\mathfrak{C}$). -/
instance FInverseCoverObj.instCategory :
    Category.{max u v, max (u + 1) (v + 1)} FInverseCoverObj.{u, v} where
  Hom X Y := FInverseCoverHom X Y
  id X :=
    { fStar := MonoidHom.id X.T
      lam := MonoidHom.id X.M
      sigmaMax_fStar := isSigmaMaxPreserving_id
      sigmaMax_lam := isSigmaMaxPreserving_id
      comm := fun _ ↦ rfl }
  comp h₁ h₂ :=
    { fStar := h₂.fStar.comp h₁.fStar
      lam := h₂.lam.comp h₁.lam
      sigmaMax_fStar := h₂.sigmaMax_fStar.comp h₁.sigmaMax_fStar
      sigmaMax_lam := h₂.sigmaMax_lam.comp h₁.sigmaMax_lam
      comm := fun t ↦ by
        simp only [MonoidHom.comp_apply, h₂.comm, h₁.comm] }
  id_comp _ := FInverseCoverHom.ext (MonoidHom.id_comp _) (MonoidHom.id_comp _)
  comp_id _ := FInverseCoverHom.ext (MonoidHom.comp_id _) (MonoidHom.comp_id _)
  assoc _ _ _ := FInverseCoverHom.ext (MonoidHom.comp_assoc _ _ _) (MonoidHom.comp_assoc _ _ _)

/-- Component `fStar` of the identity morphism in `FInverseCoverObj`. -/
@[simp, grind =]
lemma FInverseCoverObj.id_fStar (X : FInverseCoverObj.{u, v}) :
    (𝟙 X : FInverseCoverHom X X).fStar = MonoidHom.id X.T := rfl

/-- Component `lam` of the identity morphism in `FInverseCoverObj`. -/
@[simp, grind =]
lemma FInverseCoverObj.id_lam (X : FInverseCoverObj.{u, v}) :
    (𝟙 X : FInverseCoverHom X X).lam = MonoidHom.id X.M := rfl

/-- Component `fStar` of composition in `FInverseCoverObj`. -/
@[simp, grind =]
lemma FInverseCoverObj.comp_fStar {X Y Z : FInverseCoverObj.{u, v}}
    (h₁ : X ⟶ Y) (h₂ : Y ⟶ Z) : (h₁ ≫ h₂).fStar = h₂.fStar.comp h₁.fStar := rfl

/-- Component `lam` of composition in `FInverseCoverObj`. -/
@[simp, grind =]
lemma FInverseCoverObj.comp_lam {X Y Z : FInverseCoverObj.{u, v}}
    (h₁ : X ⟶ Y) (h₂ : Y ⟶ Z) : (h₁ ≫ h₂).lam = h₂.lam.comp h₁.lam := rfl

end FInverseCovers

end

end Papers.arxiv_2011_06924
