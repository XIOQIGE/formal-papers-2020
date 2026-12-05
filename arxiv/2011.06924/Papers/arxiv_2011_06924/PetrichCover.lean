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

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.InverseStructure

/-!
# Inverse Monoids, Dual Premorphisms, and Petrich's Construction of $F$-Inverse Covers

This module formalizes Section 1 of Elton Pasku, *On a connection between fuzzy subgroups and
$F$-inverse covers of inverse monoids* (`arXiv:2011.06924v1`):

1. **Inverse monoids (`InverseMonoid`)**: diamond-free mixin extending
   `InverseSemigroup M` and `One M` with two-sided identity laws (`InverseMonoid.toMonoid`).
2. **Dual premorphisms (`IsDualPremorphism`)**: maps $\psi : H \to M$ from a group $H$ to an
   inverse monoid $M$ satisfying $\psi(h^{-1}) = \psi(h)^*$ and $\psi(h_1)\psi(h_2) \le
   \psi(h_1 h_2)$, together with automatic identity preservation (`IsDualPremorphism.map_one`)
   under the covering condition $\forall u \in M,\; \exists h \in H,\; u \le \psi(h)$.
3. **Idempotent-separating homomorphisms (`IsIdempotentSeparatingHom`)**, bridged to congruence
   idempotent separation (`Con.IsIdempotentSeparating`).
4. **Petrich's construction (`PetrichCover ψ`)**: for a dual premorphism $\psi : H \to M$
   satisfying the covering condition, the set $F = \{(u, h) \in M \times H \mid u \le \psi(h)\}$
   carries a canonical inverse monoid structure, is an $F$-inverse monoid with $\sigma$-maxima
   $(\psi(h), h)$, admits a group isomorphism $F/\sigma \simeq^* H$, and projects onto $M$ via a
   surjective idempotent-separating monoid homomorphism (`petrichCover_isFInverseCover`).
5. **Converse of Petrich's theorem (`exists_dualPremorphism_mulEquiv_petrichCover`)**: every
   $F$-inverse cover $(T, M, \varphi)$ with $T/\sigma \simeq^* H$ arises up to isomorphism from a
   dual premorphism $\psi : H \to M$ via `PetrichCover ψ`.

## Main declarations

- `InverseMonoid`, `InverseMonoid.toMonoid`, `monoidHom_map_star`.
- `IsDualPremorphism`, `IsDualPremorphism.map_one`.
- `IsIdempotentSeparatingHom`, `isIdempotentSeparatingHom_iff_ker`.
- `PetrichCover`, `PetrichCover.inverseSemigroup`, `PetrichCover.inverseMonoid`,
  `PetrichCover.mem_idempotents_iff`, `PetrichCover.naturalLE_iff`,
  `PetrichCover.minGroupCon_iff`, `PetrichCover.isFInverse`, `PetrichCover.sigmaMax_eq`,
  `PetrichCover.proj`, `PetrichCover.proj_surjective`, `PetrichCover.proj_idempotentSeparating`,
  `PetrichCover.maxGroupQuotientMulEquiv`, `petrichCover_isFInverseCover`.
- `exists_dualPremorphism_mulEquiv_petrichCover`.

## Source correspondence

- `arXiv:2011.06924v1` (`main.tex`):
  - Section 1 (`main.tex:61-78`): `InverseMonoid`, `IsDualPremorphism`,
    `IsIdempotentSeparatingHom`.
  - Theorem 1.1 (`main.tex:74-78`): `PetrichCover`, `petrichCover_isFInverseCover`,
    `exists_dualPremorphism_mulEquiv_petrichCover`.
-/

namespace Papers.arxiv_2011_06924

open InverseSemigroup

@[expose] public section

section InverseMonoids

/-- An *inverse monoid* is an `InverseSemigroup` equipped with a two-sided multiplicative identity
$1$, sharing its underlying multiplication with `InverseSemigroup`. -/
class InverseMonoid (M : Type*) extends InverseSemigroup M, One M where
  /-- Left identity law $1 \cdot x = x$. -/
  one_mul : ∀ x : M, 1 * x = x
  /-- Right identity law $x \cdot 1 = x$. -/
  mul_one : ∀ x : M, x * 1 = x

/-- Every `InverseMonoid` is canonically a `Monoid` sharing the same `Semigroup` and `One`
instances. -/
instance (priority := 100) InverseMonoid.toMonoid (M : Type*) [InverseMonoid M] : Monoid M where
  one_mul := InverseMonoid.one_mul
  mul_one := InverseMonoid.mul_one

/-- In any inverse monoid $M$, $1 \in E(M)$. -/
theorem one_mem_idempotents (M : Type*) [InverseMonoid M] : (1 : M) ∈ idempotents M :=
  mem_idempotents_iff.mpr (mul_one (1 : M))

/-- In any inverse monoid $M$, $1^* = 1$. -/
theorem star_one_eq_one (M : Type*) [InverseMonoid M] : star (1 : M) = 1 :=
  star_eq_self_of_mem_idempotents (one_mem_idempotents M)

/-- Any monoid homomorphism between inverse monoids preserves `star`. -/
@[simp]
theorem monoidHom_map_star {S : Type*} {T : Type*} [InverseMonoid S] [InverseMonoid T]
    (φ : S →* T) (x : S) : φ (star x) = star (φ x) :=
  InverseSemigroup.map_star φ.toMulHom x

/-- In an inverse monoid $M$, any element above $1_M$ in the natural partial order equals $1_M$. -/
theorem eq_one_of_one_naturalLE {M : Type*} [InverseMonoid M] {x : M}
    (hx : NaturalLE (1 : M) x) : x = 1 := by
  have h1 : (1 : M) = x * star (1 : M) * 1 := naturalLE_iff.mp hx
  rw [star_one_eq_one, mul_one, mul_one] at h1
  exact h1.symm

end InverseMonoids

section DualPremorphism

/-- A map $\psi : H \to M$ from a group $H$ to an inverse monoid $M$ is a *dual premorphism* if
$\psi(h^{-1}) = \psi(h)^*$ and $\psi(h_1)\psi(h_2) \le \psi(h_1 h_2)$ in the natural partial
order for all $h, h_1, h_2 \in H$. -/
def IsDualPremorphism {H : Type*} {M : Type*} [Group H] [InverseMonoid M]
    (ψ : H → M) : Prop :=
  (∀ h : H, ψ h⁻¹ = star (ψ h)) ∧
    ∀ h₁ h₂ : H, NaturalLE (ψ h₁ * ψ h₂) (ψ (h₁ * h₂))

/-- Definitional unfolding of `IsDualPremorphism`. -/
lemma isDualPremorphism_def {H : Type*} {M : Type*} [Group H] [InverseMonoid M]
    (ψ : H → M) :
    IsDualPremorphism ψ =
      ((∀ h : H, ψ h⁻¹ = star (ψ h)) ∧
        ∀ h₁ h₂ : H, NaturalLE (ψ h₁ * ψ h₂) (ψ (h₁ * h₂))) := rfl

/-- Characterization of `IsDualPremorphism`. -/
@[simp, grind =]
theorem isDualPremorphism_iff {H : Type*} {M : Type*} [Group H] [InverseMonoid M]
    {ψ : H → M} :
    IsDualPremorphism ψ ↔
      (∀ h : H, ψ h⁻¹ = star (ψ h)) ∧
        ∀ h₁ h₂ : H, NaturalLE (ψ h₁ * ψ h₂) (ψ (h₁ * h₂)) := Iff.rfl

/-- If $\psi : H \to M$ is a dual premorphism covering $M$ ($\forall u \in M,\; \exists h \in H,\;
u \le \psi(h)$), then $\psi(1_H) = 1_M$. -/
theorem IsDualPremorphism.map_one {H : Type*} {M : Type*} [Group H] [InverseMonoid M]
    {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) : ψ 1 = 1 := by
  obtain ⟨h, hh⟩ := hcov 1
  have h1 : ψ h = 1 := eq_one_of_one_naturalLE hh
  have h2 : ψ h⁻¹ = 1 := by
    rw [hψ.1 h, h1, star_one_eq_one]
  have hle : NaturalLE (1 : M) (ψ 1) := by
    have hmul := hψ.2 h h⁻¹
    rwa [h1, h2, mul_one, mul_inv_cancel] at hmul
  exact eq_one_of_one_naturalLE hle

/-- A semigroup homomorphism $\varphi : S \to_{\mathrm{n}*} T$ is *idempotent separating* if it
is injective on idempotents. -/
def IsIdempotentSeparatingHom {S : Type*} {T : Type*} [Semigroup S] [Semigroup T]
    (φ : S →ₙ* T) : Prop :=
  ∀ ⦃e f : S⦄, e ∈ idempotents S → f ∈ idempotents S → φ e = φ f → e = f

/-- Definitional unfolding of `IsIdempotentSeparatingHom`. -/
lemma isIdempotentSeparatingHom_def {S : Type*} {T : Type*} [Semigroup S] [Semigroup T]
    (φ : S →ₙ* T) :
    IsIdempotentSeparatingHom φ =
      ∀ ⦃e f : S⦄, e ∈ idempotents S → f ∈ idempotents S → φ e = φ f → e = f := rfl

/-- Characterization of `IsIdempotentSeparatingHom` in terms of `Con.IsIdempotentSeparating` on
the kernel congruence `Con.ker φ`. -/
theorem isIdempotentSeparatingHom_iff_ker {S : Type*} {T : Type*} [Semigroup S] [Semigroup T]
    {φ : S →ₙ* T} :
    IsIdempotentSeparatingHom φ ↔ (Con.ker φ).IsIdempotentSeparating := by
  rw [Con.isIdempotentSeparating_iff]
  rfl

end DualPremorphism

section PetrichConstruction

/-- **Petrich's $F$-inverse cover carrier**: given a map $\psi : H \to M$, the subset
$F = \{(u, h) \in M \times H \mid u \le \psi(h)\}$. -/
@[ext]
structure PetrichCover {H : Type*} {M : Type*} [InverseSemigroup M] (ψ : H → M) where
  /-- First coordinate in the base inverse monoid $M$. -/
  fst : M
  /-- Second coordinate in the covering group $H$. -/
  snd : H
  /-- Compatibility condition $u \le \psi(h)$ in the natural partial order of $M$. -/
  le_map : NaturalLE fst (ψ snd)

namespace PetrichCover

/-- Canonical $\sigma$-class maximum $(\psi(h), h)$ for each $h \in H$. -/
def topOfGroup {H : Type*} {M : Type*} [InverseSemigroup M] {ψ : H → M} (h : H) :
    PetrichCover ψ where
  fst := ψ h
  snd := h
  le_map := NaturalLE.refl (ψ h)

/-- First coordinate of `topOfGroup h`. -/
@[simp, grind =]
lemma topOfGroup_fst {H : Type*} {M : Type*} [InverseSemigroup M] {ψ : H → M} (h : H) :
    (topOfGroup (ψ := ψ) h).fst = ψ h := rfl

/-- Second coordinate of `topOfGroup h`. -/
@[simp, grind =]
lemma topOfGroup_snd {H : Type*} {M : Type*} [InverseSemigroup M] {ψ : H → M} (h : H) :
    (topOfGroup (ψ := ψ) h).snd = h := rfl

variable {H : Type*} {M : Type*} [Group H] [InverseMonoid M]

/-- Multiplication on `PetrichCover ψ` given componentwise by $(u, h)(v, k) = (u v, h k)$. -/
def mul {ψ : H → M} (hψ : IsDualPremorphism ψ) (a b : PetrichCover ψ) : PetrichCover ψ where
  fst := a.fst * b.fst
  snd := a.snd * b.snd
  le_map := (a.le_map.mul_mono b.le_map).trans (hψ.2 a.snd b.snd)

/-- Involution on `PetrichCover ψ` given by $(u, h)^* = (u^*, h^{-1})$. -/
def starElem {ψ : H → M} (hψ : IsDualPremorphism ψ) (a : PetrichCover ψ) : PetrichCover ψ where
  fst := star a.fst
  snd := a.snd⁻¹
  le_map := by
    rw [hψ.1]
    exact a.le_map.star_mono

/-- Identity element $(1_M, 1_H)$ of `PetrichCover ψ` when $\psi$ covers $M$. -/
def oneElem {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) : PetrichCover ψ where
  fst := 1
  snd := 1
  le_map := by rw [hψ.map_one hcov]

/-- `InverseSemigroup` structure on `PetrichCover ψ` for any dual premorphism $\psi : H \to M$. -/
@[instance_reducible]
def inverseSemigroup {ψ : H → M} (hψ : IsDualPremorphism ψ) :
    InverseSemigroup (PetrichCover ψ) where
  mul := mul hψ
  mul_assoc a b c := PetrichCover.ext (mul_assoc a.fst b.fst c.fst) (mul_assoc a.snd b.snd c.snd)
  star := starElem hψ
  star_involutive a := PetrichCover.ext (star_star a.fst) (inv_inv a.snd)
  star_mul a b := PetrichCover.ext (star_mul a.fst b.fst) (mul_inv_rev a.snd b.snd)
  mul_star_mul_self a :=
    PetrichCover.ext (InverseSemigroup.mul_star_mul_self a.fst)
      (by
        change a.snd * a.snd⁻¹ * a.snd = a.snd
        rw [mul_inv_cancel, one_mul])
  comm_of_idempotent {e f} he hf := by
    have he1 : e.fst * e.fst = e.fst := congrArg PetrichCover.fst he
    have hf1 : f.fst * f.fst = f.fst := congrArg PetrichCover.fst hf
    have he2 : e.snd = 1 :=
      mul_left_cancel ((congrArg PetrichCover.snd he).trans (mul_one e.snd).symm)
    have hf2 : f.snd = 1 :=
      mul_left_cancel ((congrArg PetrichCover.snd hf).trans (mul_one f.snd).symm)
    refine PetrichCover.ext (InverseSemigroup.comm_of_idempotent he1 hf1) ?_
    change e.snd * f.snd = f.snd * e.snd
    rw [he2, hf2]

/-- `InverseMonoid` structure on `PetrichCover ψ` when $\psi : H \to M$ is a covering dual
premorphism. -/
@[instance_reducible]
def inverseMonoid {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) : InverseMonoid (PetrichCover ψ) where
  toInverseSemigroup := inverseSemigroup hψ
  one := oneElem hψ hcov
  one_mul a :=
    PetrichCover.ext (one_mul a.fst) (one_mul a.snd)
  mul_one a :=
    PetrichCover.ext (mul_one a.fst) (mul_one a.snd)

/-- First coordinate of a product in `PetrichCover ψ`. -/
@[simp, grind =]
lemma mul_fst {ψ : H → M} (hψ : IsDualPremorphism ψ) (a b : PetrichCover ψ) :
    (mul hψ a b).fst = a.fst * b.fst := rfl

/-- Second coordinate of a product in `PetrichCover ψ`. -/
@[simp, grind =]
lemma mul_snd {ψ : H → M} (hψ : IsDualPremorphism ψ) (a b : PetrichCover ψ) :
    (mul hψ a b).snd = a.snd * b.snd := rfl

/-- First coordinate of `starElem` in `PetrichCover ψ`. -/
@[simp, grind =]
lemma starElem_fst {ψ : H → M} (hψ : IsDualPremorphism ψ) (a : PetrichCover ψ) :
    (starElem hψ a).fst = star a.fst := rfl

/-- Second coordinate of `starElem` in `PetrichCover ψ`. -/
@[simp, grind =]
lemma starElem_snd {ψ : H → M} (hψ : IsDualPremorphism ψ) (a : PetrichCover ψ) :
    (starElem hψ a).snd = a.snd⁻¹ := rfl

/-- First coordinate of `oneElem` in `PetrichCover ψ`. -/
@[simp, grind =]
lemma oneElem_fst {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    (oneElem hψ hcov).fst = 1 := rfl

/-- Second coordinate of `oneElem` in `PetrichCover ψ`. -/
@[simp, grind =]
lemma oneElem_snd {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    (oneElem hψ hcov).snd = 1 := rfl

/-- Characterization of idempotents in `PetrichCover ψ`: $(u, h) \in E(F) \iff u \in E(M) \land
h = 1$. -/
theorem mem_idempotents_iff {ψ : H → M} (hψ : IsDualPremorphism ψ) {a : PetrichCover ψ} :
    @Membership.mem (PetrichCover ψ) (Set (PetrichCover ψ)) _
        (@idempotents (PetrichCover ψ) (inverseSemigroup hψ).toSemigroup) a ↔
      a.fst ∈ idempotents M ∧ a.snd = 1 := by
  let _ : InverseSemigroup (PetrichCover ψ) := inverseSemigroup hψ
  refine ⟨fun ha ↦ ?_, fun ⟨hfst, hsnd⟩ ↦ ?_⟩
  · have hmul : a * a = a := ha
    exact ⟨congrArg PetrichCover.fst hmul,
      mul_left_cancel ((congrArg PetrichCover.snd hmul).trans (mul_one a.snd).symm)⟩
  · exact PetrichCover.ext hfst (by change a.snd * a.snd = a.snd; rw [hsnd, mul_one])

/-- Characterization of the natural partial order in `PetrichCover ψ`: $(u, h) \le (v, k) \iff
h = k \land u \le v$. -/
theorem naturalLE_iff {ψ : H → M} (hψ : IsDualPremorphism ψ) {a b : PetrichCover ψ} :
    @NaturalLE (PetrichCover ψ) (inverseSemigroup hψ) a b ↔
      a.snd = b.snd ∧ NaturalLE a.fst b.fst := by
  let _ : InverseSemigroup (PetrichCover ψ) := inverseSemigroup hψ
  rw [InverseSemigroup.naturalLE_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hsnd, hfst⟩ ↦ ?_⟩
  · have hs : a.snd = b.snd * a.snd⁻¹ * a.snd := congrArg PetrichCover.snd h
    rw [mul_assoc, inv_mul_cancel, mul_one] at hs
    exact ⟨hs, InverseSemigroup.naturalLE_iff.mpr (congrArg PetrichCover.fst h)⟩
  · refine PetrichCover.ext (InverseSemigroup.naturalLE_iff.mp hfst) ?_
    change a.snd = b.snd * a.snd⁻¹ * a.snd
    rw [mul_assoc, inv_mul_cancel, mul_one, hsnd]

/-- Characterization of the minimum group congruence $\sigma$ on `PetrichCover ψ`:
$(u, h) \mathrel{\sigma} (v, k) \iff h = k$. -/
theorem minGroupCon_iff {ψ : H → M} (hψ : IsDualPremorphism ψ) {a b : PetrichCover ψ} :
    @minGroupCon (PetrichCover ψ) (inverseSemigroup hψ) a b ↔ a.snd = b.snd := by
  let _ : InverseSemigroup (PetrichCover ψ) := inverseSemigroup hψ
  refine ⟨fun h ↦ ?_, fun hsnd ↦ ?_⟩
  · obtain ⟨e, he, hab⟩ := InverseSemigroup.minGroupCon_iff.mp h
    have he2 : e.snd = 1 := ((mem_idempotents_iff hψ).mp he).2
    have hs : a.snd * e.snd = b.snd * e.snd := congrArg PetrichCover.snd hab
    rwa [he2, mul_one, mul_one] at hs
  · have hle_a : NaturalLE (a.fst * (star b.fst * b.fst)) a.fst :=
      (exists_mul_idempotent_iff _ a.fst).mp
        ⟨star b.fst * b.fst, star_mul_self_mem_idempotents b.fst, rfl⟩
    have hcomm_eq : a.fst * (star b.fst * b.fst) = b.fst * (star a.fst * a.fst) := by
      have ha1 : a.fst = ψ a.snd * (star a.fst * a.fst) :=
        (InverseSemigroup.naturalLE_iff.mp a.le_map).trans (mul_assoc _ _ _)
      have hb1 : b.fst = ψ a.snd * (star b.fst * b.fst) :=
        (InverseSemigroup.naturalLE_iff.mp (hsnd ▸ b.le_map)).trans (mul_assoc _ _ _)
      calc
        a.fst * (star b.fst * b.fst) =
            (ψ a.snd * (star a.fst * a.fst)) * (star b.fst * b.fst) := by rw [← ha1]
        _ = ψ a.snd * ((star a.fst * a.fst) * (star b.fst * b.fst)) := mul_assoc _ _ _
        _ = ψ a.snd * ((star b.fst * b.fst) * (star a.fst * a.fst)) := by
          rw [InverseSemigroup.comm_of_idempotent
            (star_mul_self_mem_idempotents a.fst) (star_mul_self_mem_idempotents b.fst)]
        _ = (ψ a.snd * (star b.fst * b.fst)) * (star a.fst * a.fst) := (mul_assoc _ _ _).symm
        _ = b.fst * (star a.fst * a.fst) := by rw [← hb1]
    have hle_b : NaturalLE (a.fst * (star b.fst * b.fst)) b.fst := by
      rw [hcomm_eq]
      exact (exists_mul_idempotent_iff _ b.fst).mp
        ⟨star a.fst * a.fst, star_mul_self_mem_idempotents a.fst, rfl⟩
    let u : PetrichCover ψ := ⟨a.fst * (star b.fst * b.fst), a.snd, hle_a.trans a.le_map⟩
    exact InverseSemigroup.minGroupCon_iff_exists_naturalLE.mpr
      ⟨u, (naturalLE_iff hψ).mpr ⟨rfl, hle_a⟩, (naturalLE_iff hψ).mpr ⟨hsnd, hle_b⟩⟩

/-- `PetrichCover ψ` is an $F$-inverse semigroup with $\sigma$-maximum $(\psi(a.\mathrm{snd}),
a.\mathrm{snd})$. -/
theorem isFInverse {ψ : H → M} (hψ : IsDualPremorphism ψ) :
    @IsFInverse (PetrichCover ψ) (inverseSemigroup hψ) := fun a ↦
  ⟨topOfGroup a.snd, (minGroupCon_iff hψ).mpr rfl, fun t ht ↦ by
    have hsnd : t.snd = a.snd := (minGroupCon_iff hψ).mp ht
    exact (naturalLE_iff hψ).mpr ⟨hsnd, hsnd ▸ t.le_map⟩⟩

/-- Explicit formula for `sigmaMax` on `PetrichCover ψ`. -/
theorem sigmaMax_eq {ψ : H → M} (hψ : IsDualPremorphism ψ) (a : PetrichCover ψ) :
    @IsFInverse.sigmaMax (PetrichCover ψ) (inverseSemigroup hψ) (isFInverse hψ) a =
      topOfGroup a.snd := by
  let _ : InverseSemigroup (PetrichCover ψ) := inverseSemigroup hψ
  symm
  exact (isFInverse hψ).sigmaMax_unique ((minGroupCon_iff hψ).mpr rfl) fun t ht ↦ by
    have hsnd : t.snd = a.snd := (minGroupCon_iff hψ).mp ht
    exact (naturalLE_iff hψ).mpr ⟨hsnd, hsnd ▸ t.le_map⟩

omit [Group H] in
/-- First-coordinate projection $\varphi : \mathrm{PetrichCover}(\psi) \to M$,
$(u, h) \mapsto u$. -/
def proj {ψ : H → M} (a : PetrichCover ψ) : M := a.fst

omit [Group H] in
/-- Definitional unfolding of `PetrichCover.proj`. -/
lemma proj_def {ψ : H → M} (a : PetrichCover ψ) : proj a = a.fst := rfl

/-- First-coordinate projection bundled as a monoid homomorphism $\varphi :
\mathrm{PetrichCover}(\psi) \to^* M$. -/
def projHom {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    @MonoidHom (PetrichCover ψ) M
      (inverseMonoid hψ hcov).toMonoid.toMulOneClass.toMulOne
      (InverseMonoid.toMonoid M).toMulOneClass.toMulOne :=
  @MonoidHom.mk (PetrichCover ψ) M
    (inverseMonoid hψ hcov).toMonoid.toMulOneClass.toMulOne
    (InverseMonoid.toMonoid M).toMulOneClass.toMulOne
    (@OneHom.mk (PetrichCover ψ) M (inverseMonoid hψ hcov).toOne _ proj rfl)
    (fun _ _ ↦ rfl)

omit [Group H] in
/-- `PetrichCover.proj` is surjective whenever $\forall u \in M,\; \exists h \in H,\;
u \le \psi(h)$. -/
theorem proj_surjective {ψ : H → M}
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    Function.Surjective (proj (ψ := ψ)) := fun u ↦ by
  obtain ⟨h, hh⟩ := hcov u
  exact ⟨⟨u, h, hh⟩, rfl⟩

/-- `PetrichCover.proj` is idempotent separating. -/
theorem proj_idempotentSeparating {ψ : H → M} (hψ : IsDualPremorphism ψ) :
    @IsIdempotentSeparatingHom (PetrichCover ψ) M
      (inverseSemigroup hψ).toSemigroup _
      (@MulHom.mk (PetrichCover ψ) M (inverseSemigroup hψ).toSemigroup.toMul _
        proj (fun _ _ ↦ rfl)) := by
  intro e f he hf hproj
  have he2 : e.snd = 1 := ((mem_idempotents_iff hψ).mp he).2
  have hf2 : f.snd = 1 := ((mem_idempotents_iff hψ).mp hf).2
  exact PetrichCover.ext hproj (he2.trans hf2.symm)

/-- Canonical group isomorphism $F/\sigma \simeq^* H$ for $F = \mathrm{PetrichCover}(\psi)$. -/
noncomputable def maxGroupQuotientMulEquiv {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    @MaxGroupQuotient (PetrichCover ψ) (inverseSemigroup hψ) ≃* H := by
  let _ : InverseMonoid (PetrichCover ψ) := inverseMonoid hψ hcov
  have : Nonempty (PetrichCover ψ) := ⟨1⟩
  refine
    { toFun := Quotient.lift PetrichCover.snd fun _ _ h ↦ (minGroupCon_iff hψ).mp h
      invFun := fun h ↦ mkMaxGroupQuotient (topOfGroup h)
      left_inv := fun q ↦ Quotient.inductionOn' q fun a ↦ by
        change mkMaxGroupQuotient (topOfGroup a.snd) = mkMaxGroupQuotient a
        exact mkMaxGroupQuotient_eq_iff.mpr ((minGroupCon_iff hψ).mpr rfl)
      right_inv := fun _ ↦ rfl
      map_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }

end PetrichCover

variable {H : Type*} {M : Type*} [Group H] [InverseMonoid M]

/-- **Petrich's Theorem VII.6.11 (forward direction)**: for any dual premorphism $\psi : H \to M$
satisfying $\forall u \in M,\; \exists h \in H,\; u \le \psi(h)$, `PetrichCover ψ` is an
$F$-inverse monoid whose maximal group quotient is isomorphic to $H$ and whose projection onto $M$
is a surjective idempotent-separating monoid homomorphism. -/
theorem petrichCover_isFInverseCover {ψ : H → M} (hψ : IsDualPremorphism ψ)
    (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h)) :
    @IsFInverse (PetrichCover ψ) (PetrichCover.inverseSemigroup hψ) ∧
      Function.Surjective (PetrichCover.proj (ψ := ψ)) ∧
      @IsIdempotentSeparatingHom (PetrichCover ψ) M
        (PetrichCover.inverseSemigroup hψ).toSemigroup _
        (@MulHom.mk (PetrichCover ψ) M
          (PetrichCover.inverseSemigroup hψ).toSemigroup.toMul _
          PetrichCover.proj (fun _ _ ↦ rfl)) ∧
      Nonempty (@MaxGroupQuotient (PetrichCover ψ) (PetrichCover.inverseSemigroup hψ) ≃* H) :=
  ⟨PetrichCover.isFInverse hψ, PetrichCover.proj_surjective hcov,
    PetrichCover.proj_idempotentSeparating hψ,
    ⟨PetrichCover.maxGroupQuotientMulEquiv hψ hcov⟩⟩

/-- **Petrich's Theorem VII.6.11 (converse direction)**: every $F$-inverse cover $(T, M, \varphi)$
over $H$ (with $T/\sigma \simeq^* H$) is isomorphic to `PetrichCover ψ` for a dual premorphism
$\psi : H \to M$ satisfying $\forall u \in M,\; \exists h \in H,\; u \le \psi(h)$, compatibly
with $\varphi$ and the projection onto $H$. -/
theorem exists_dualPremorphism_mulEquiv_petrichCover {T : Type*} [InverseMonoid T]
    (hT : IsFInverse T) (φ : T →* M) (hφ_surj : Function.Surjective φ)
    (hφ_idem : IsIdempotentSeparatingHom φ.toMulHom)
    (α : MaxGroupQuotient T ≃* H) :
    ∃ (ψ : H → M) (hψ : IsDualPremorphism ψ) (hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h))
      (Φ : @MulEquiv T (PetrichCover ψ) _ (PetrichCover.inverseMonoid hψ hcov).toMul),
      (∀ t : T, (Φ t).fst = φ t) ∧
      (∀ t : T, (Φ t).snd = α (mkMaxGroupQuotient t)) := by
  let secT : H → T := fun h ↦
    Quotient.lift hT.sigmaMax (fun _ _ hab ↦ hT.sigmaMax_eq_of_minGroupCon hab) (α.symm h)
  have hsecT_mk : ∀ t : T, secT (α (mkMaxGroupQuotient t)) = hT.sigmaMax t := fun t ↦ by
    simp only [secT, MulEquiv.symm_apply_apply]
    rfl
  have hα_secT : ∀ h : H, α (mkMaxGroupQuotient (secT h)) = h := fun h ↦ by
    obtain ⟨q, rfl⟩ := α.surjective h
    refine Quotient.inductionOn' q fun t ↦ ?_
    change α (mkMaxGroupQuotient (secT (α (mkMaxGroupQuotient t)))) = α (mkMaxGroupQuotient t)
    rw [hsecT_mk, mkMaxGroupQuotient_eq_iff.mpr (hT.sigmaMax_rel t)]
  let ψ : H → M := fun h ↦ φ (secT h)
  have hnat_φ : ∀ {x y : T}, NaturalLE x y → NaturalLE (φ x) (φ y) := fun {x y} hxy ↦ by
    rw [InverseSemigroup.naturalLE_iff] at hxy ⊢
    calc
      φ x = φ (y * star x * x) := congrArg φ hxy
      _ = φ y * φ (star x) * φ x := by rw [map_mul, map_mul]
      _ = φ y * star (φ x) * φ x := by rw [monoidHom_map_star φ x]
  have hψ : IsDualPremorphism ψ := by
    refine ⟨fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := α.surjective h
      refine Quotient.inductionOn' q fun t ↦ ?_
      change ψ (α (mkMaxGroupQuotient t))⁻¹ = star (ψ (α (mkMaxGroupQuotient t)))
      have hinv : α.symm ((α (mkMaxGroupQuotient t))⁻¹) = mkMaxGroupQuotient (star t) := by
        rw [← map_inv, MulEquiv.symm_apply_apply]
        rfl
      have hsec_inv : secT ((α (mkMaxGroupQuotient t))⁻¹) = hT.sigmaMax (star t) := by
        simp only [secT, hinv]
        rfl
      dsimp only [ψ]
      rw [hsec_inv, hsecT_mk, hT.sigmaMax_star, monoidHom_map_star φ]
    · have hrel : minGroupCon T (secT h₁ * secT h₂) (secT (h₁ * h₂)) := by
        rw [InverseSemigroup.minGroupCon_iff, ← mkMaxGroupQuotient_eq_iff]
        apply α.injective
        rw [map_mul, map_mul α (mkMaxGroupQuotient (secT h₁)) (mkMaxGroupQuotient (secT h₂)),
          hα_secT, hα_secT, hα_secT]
      have hle : NaturalLE (secT h₁ * secT h₂) (secT (h₁ * h₂)) := by
        have hsec_eq : secT (h₁ * h₂) = hT.sigmaMax (secT (h₁ * h₂)) := by
          conv_lhs => rw [← hα_secT (h₁ * h₂), hsecT_mk]
        rw [hsec_eq]
        exact hT.naturalLE_sigmaMax hrel
      dsimp only [ψ]
      rw [← map_mul]
      exact hnat_φ hle
  have hcov : ∀ u : M, ∃ h : H, NaturalLE u (ψ h) := fun u ↦ by
    obtain ⟨t, rfl⟩ := hφ_surj u
    refine ⟨α (mkMaxGroupQuotient t), ?_⟩
    dsimp only [ψ]
    rw [hsecT_mk]
    exact hnat_φ (hT.self_naturalLE_sigmaMax t)
  let _ : InverseMonoid (PetrichCover ψ) := PetrichCover.inverseMonoid hψ hcov
  have hΦ_inj : ∀ {x y : T}, φ x = φ y → α (mkMaxGroupQuotient x) = α (mkMaxGroupQuotient y) →
      x = y := fun {x y} hφxy hαxy ↦ by
    have hxx : φ (star x * x) = φ (star y * y) := by
      rw [map_mul, map_mul, monoidHom_map_star φ, monoidHom_map_star φ, hφxy]
    have hL : star x * x = star y * y :=
      hφ_idem (star_mul_self_mem_idempotents x) (star_mul_self_mem_idempotents y) hxx
    have hxy_rel : minGroupCon T x y := mkMaxGroupQuotient_eq_iff.mp (α.injective hαxy)
    have hcompat : AreCompatible x y :=
      (isIdempotentPure_iff_le_areCompatible.mp hT.isIdempotentPure_minGroupCon) hxy_rel
    exact eq_of_greenL_of_areCompatible (greenL_iff_star_mul_eq.mpr hL) hcompat
  have hΦ_surj : ∀ p : PetrichCover ψ, ∃ x : T,
      φ x = p.fst ∧ α (mkMaxGroupQuotient x) = p.snd := fun p ↦ by
    obtain ⟨e, he, hp⟩ := (exists_mul_idempotent_iff p.fst (ψ p.snd)).mpr p.le_map
    obtain ⟨y, hy⟩ := hφ_surj e
    let f : T := star y * y
    have hf : f ∈ idempotents T := star_mul_self_mem_idempotents y
    have hφf : φ f = e := by
      dsimp only [f]
      rw [map_mul, monoidHom_map_star φ, hy,
        star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]
    refine ⟨secT p.snd * f, ?_, ?_⟩
    · rw [map_mul, hφf, ← hp]
    · have hf_one : mkMaxGroupQuotient f = 1 :=
        mkMaxGroupQuotient_eq_iff.mpr
          (minGroupCon_of_mem_idempotents hf
            (star_mul_self_mem_idempotents (Classical.arbitrary T)))
      rw [map_mul, map_mul α (mkMaxGroupQuotient (secT p.snd)) (mkMaxGroupQuotient f),
        hα_secT, hf_one, map_one, mul_one]
  let invFun : PetrichCover ψ → T := fun p ↦ Classical.choose (hΦ_surj p)
  have hinv_spec : ∀ p : PetrichCover ψ,
      φ (invFun p) = p.fst ∧ α (mkMaxGroupQuotient (invFun p)) = p.snd :=
    fun p ↦ Classical.choose_spec (hΦ_surj p)
  refine ⟨ψ, hψ, hcov,
    { toFun := fun t ↦
        ⟨φ t, α (mkMaxGroupQuotient t), by
          dsimp only [ψ]
          rw [hsecT_mk]
          exact hnat_φ (hT.self_naturalLE_sigmaMax t)⟩
      invFun := invFun
      left_inv := fun t ↦ by
        have hs := hinv_spec ⟨φ t, α (mkMaxGroupQuotient t), by
          dsimp only [ψ]; rw [hsecT_mk]; exact hnat_φ (hT.self_naturalLE_sigmaMax t)⟩
        exact hΦ_inj hs.1 hs.2
      right_inv := fun p ↦ PetrichCover.ext (hinv_spec p).1 (hinv_spec p).2
      map_mul' := fun x y ↦ PetrichCover.ext (map_mul φ x y)
        (map_mul α (mkMaxGroupQuotient x) (mkMaxGroupQuotient y)) },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end PetrichConstruction

end

end Papers.arxiv_2011_06924
