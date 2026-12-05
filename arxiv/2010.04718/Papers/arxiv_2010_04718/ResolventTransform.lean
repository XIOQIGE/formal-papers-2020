module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Knight, "Translation of
   Tschebotarow's \"The Resolvent Problem\"", arXiv:2010.04718 (v1),
   https://arxiv.org/abs/2010.04718v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Tschirnhaus Transformations, Bring–Jerrard Scaling, and Galois Transitivity

Formalizes the polynomial transformation and Galois-theoretic preliminaries from the exposition
of N. G. Tschebotaröw's *The Resolvent Problem* (`arXiv:2010.04718v1`, lines 112–154).

## Main declarations

- `tschirnhausPoly`: the Tschirnhaus-transformed monic polynomial
  $F(Y) = \prod_{i \in \iota} (Y - \varphi(\alpha_i))$ associated to roots $\alpha_i$ and a
  polynomial map $\varphi$.
- `tschirnhausPoly_monic`, `tschirnhausPoly_natDegree`, `tschirnhausPoly_eval_root`:
  $F$ is monic of the same degree as the original splitting polynomial and vanishes at each
  $\varphi(\alpha_i)$.
- `bringJerrard_scaling_identity`, `bringJerrard_root_iff`: scaling $y = r z$ with $r^5 = q \ne 0$
  reduces the two-parameter Bring–Jerrard quintic $y^5 + p y + q = 0$ to the single-parameter
  quintic $z^5 + (p / r^4) z + 1 = 0$.
- `card_alternatingGroup_fin_five`: $|A_5| = 60$ (rotation group of the regular icosahedron).
- `irreducible_gal_isPretransitive`: the Galois group of an irreducible polynomial acts
  transitively on its roots in any splitting extension.

## Source correspondence

- `Translation_of_Tschebotarow_Resolvent_Problem.tex`,
  equations `(1)`–`(6)` and lines 112–154 (`arXiv:2010.04718v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_04718

open Polynomial

section Tschirnhaus

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The Tschirnhaus-transformed polynomial $F(Y) = \prod_{i \in s} (Y - \varphi(\alpha_i))$
associated to a finite root family $\alpha : \iota \to R$ and a polynomial transformation
$\varphi \in R[X]$. -/
noncomputable def tschirnhausPoly (s : Finset ι) (α : ι → R) (φ : R[X]) : R[X] :=
  ∏ i ∈ s, (X - C (φ.eval (α i)))

/-- Defining equation for `tschirnhausPoly`. -/
theorem tschirnhausPoly_def (s : Finset ι) (α : ι → R) (φ : R[X]) :
    tschirnhausPoly s α φ = ∏ i ∈ s, (X - C (φ.eval (α i))) := by
  unfold tschirnhausPoly
  rfl

/-- Evaluation of `tschirnhausPoly` at an element $y \in R$. -/
@[simp]
theorem eval_tschirnhausPoly (s : Finset ι) (α : ι → R) (φ : R[X]) (y : R) :
    (tschirnhausPoly s α φ).eval y = ∏ i ∈ s, (y - φ.eval (α i)) := by
  simp [tschirnhausPoly, eval_prod]

/-- The Tschirnhaus-transformed polynomial is monic. -/
theorem tschirnhausPoly_monic (s : Finset ι) (α : ι → R) (φ : R[X]) :
    (tschirnhausPoly s α φ).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The Tschirnhaus-transformed polynomial has degree equal to the cardinality of the root set,
matching the degree of $\prod_{i \in s} (X - \alpha_i)$. -/
theorem tschirnhausPoly_natDegree [Nontrivial R] (s : Finset ι) (α : ι → R) (φ : R[X]) :
    (tschirnhausPoly s α φ).natDegree = s.card := by
  rw [tschirnhausPoly, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp

/-- Each transformed value $y_i = \varphi(\alpha_i)$ is a root of the Tschirnhaus-transformed
polynomial $F(Y) = 0$. -/
theorem tschirnhausPoly_eval_root (s : Finset ι) (α : ι → R) (φ : R[X]) {i : ι} (hi : i ∈ s) :
    (tschirnhausPoly s α φ).eval (φ.eval (α i)) = 0 := by
  rw [eval_tschirnhausPoly]
  exact Finset.prod_eq_zero hi (sub_self _)

/-- Iterating two Tschirnhaus transformations $\varphi$ and $\psi$ on the root family $\alpha$
yields the Tschirnhaus transformation for the composite polynomial $\psi \circ \varphi$. -/
theorem tschirnhausPoly_comp (s : Finset ι) (α : ι → R) (φ ψ : R[X]) :
    tschirnhausPoly s (fun i ↦ φ.eval (α i)) ψ = tschirnhausPoly s α (ψ.comp φ) := by
  simp [tschirnhausPoly, eval_comp]

end Tschirnhaus

section BringJerrard

variable {K : Type*} [Field K]

/-- The two-parameter Bring–Jerrard quintic polynomial $Y^5 + p Y + q$. -/
noncomputable def bringJerrardPoly (p q : K) : K[X] :=
  X ^ 5 + C p * X + C q

/-- Evaluation of the Bring–Jerrard quintic at $y$. -/
@[simp]
theorem eval_bringJerrardPoly (p q y : K) :
    (bringJerrardPoly p q).eval y = y ^ 5 + p * y + q := by
  simp [bringJerrardPoly]

/-- The normalized single-parameter quintic polynomial $Z^5 + \lambda Z + 1$. -/
noncomputable def reducedQuinticPoly (lam : K) : K[X] :=
  X ^ 5 + C lam * X + 1

/-- Evaluation of the normalized single-parameter quintic at $z$. -/
@[simp]
theorem eval_reducedQuinticPoly (lam z : K) :
    (reducedQuinticPoly lam).eval z = z ^ 5 + lam * z + 1 := by
  simp [reducedQuinticPoly]

/-- Scaling identity reducing the two-parameter Bring–Jerrard quintic $y^5 + p y + q$ via
$y = r z$ ($r^5 = q \ne 0$) to the one-parameter quintic $z^5 + (p / r^4) z + 1$. -/
theorem bringJerrard_scaling_identity {p q r : K} (hq : q ≠ 0) (hr : r ^ 5 = q) (z : K) :
    (bringJerrardPoly p q).eval (r * z) = q * (reducedQuinticPoly (p / r ^ 4)).eval z := by
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 5 ≠ 0)] at hr
    exact hq hr.symm
  have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
  simp only [eval_bringJerrardPoly, eval_reducedQuinticPoly]
  rw [← hr]
  field_simp [hr4_ne]

/-- Under $y = r z$ with $r^5 = q \ne 0$, $y$ is a root of $y^5 + p y + q = 0$ if and only if $z$
is a root of the single-parameter equation $z^5 + (p / r^4) z + 1 = 0$. -/
theorem bringJerrard_root_iff {p q r : K} (hq : q ≠ 0) (hr : r ^ 5 = q) (z : K) :
    (bringJerrardPoly p q).IsRoot (r * z) ↔ (reducedQuinticPoly (p / r ^ 4)).IsRoot z := by
  simp only [IsRoot, bringJerrard_scaling_identity hq hr z, mul_eq_zero, hq, false_or]

end BringJerrard

section GaloisPreliminaries

/-- The alternating group $A_5$ (isomorphic to the rotation group of the regular icosahedron)
has order $60$. -/
theorem card_alternatingGroup_fin_five :
    Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- The Galois group of an irreducible polynomial $f \in F[X]$ acts transitively on its root set
in any field extension $E / F$ over which $f$ splits. -/
theorem irreducible_gal_isPretransitive {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : F[X]) [Fact ((f.map (algebraMap F E)).Splits)] (hf : Irreducible f) :
    MulAction.IsPretransitive f.Gal (f.rootSet E) :=
  Polynomial.Gal.galAction_isPretransitive f E hf

end GaloisPreliminaries

end Papers.arxiv_2010_04718
