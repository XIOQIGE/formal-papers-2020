module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import Mathlib.Algebra.Lie.Solvable
public import Papers.arxiv_2002_02745.LocallyNilpotentSet

/-!
# The Triangular Lie Subalgebra of Locally Nilpotent Derivations

Theory of the triangular Lie subalgebra
$\mathfrak{T}_n = \mathbb{K}\partial x_1 \oplus \dots \oplus
\mathbb{K}[x_1, \dots, x_{n-1}]\partial x_n$
of locally nilpotent derivations on multivariate polynomial rings, colexicographic monomial
descent, local nilpotency of $\mathfrak{T}_n$ as an operator set, solvability and exact derived
length of $\mathfrak{T}_n$, and the structure of locally nilpotent derivations whose
kernel-multiple abelian Lie subalgebra $(\ker D)D$ lies inside $\mathfrak{T}_n$, for A. Skutin,
*Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`, Sections 1–4).

## Main declarations

- `Derivation.IsTriangular.mapsTo_adjoin_lt`, `Derivation.IsTriangular.lie`,
  `Derivation.isTriangular_pderiv`, `Derivation.triangularLieSubalgebra`,
  `Derivation.mem_triangularLieSubalgebra_iff`, `LieSubalgebra.isLND_triangularLieSubalgebra`.
- `Derivation.eq_sum_smul_pderiv`, `Derivation.triangularCoordEquiv`,
  `Derivation.triangularCoordEquiv_apply`, `Derivation.triangularCoordEquiv_symm_apply`,
  `MvPolynomial.kerSubalgebra_pderiv`,
  `Derivation.forall_mem_triangularLieSubalgebra_apply_eq_zero_iff`.
- `MvPolynomial.colexLt`, `MvPolynomial.colexLe`, `MvPolynomial.wellFounded_colexLt`,
  `MvPolynomial.colexLead`, `MvPolynomial.colexLead_mem_support`,
  `MvPolynomial.le_colexLead_of_mem_support`, `MvPolynomial.colexLead_mul`.
- `Derivation.IsTriangular.colexLt_colexLead`,
  `Derivation.isLocallyNilpotentSet_triangularLieSubalgebra`.
- `Derivation.apply_eq_zero_of_mem_adjoin_lt`, `Derivation.triangularTailLieSubalgebra`,
  `Derivation.derivedSeries_triangularLieSubalgebra_map_incl_le`,
  `Derivation.derivedSeries_triangularLieSubalgebra_eq_bot`,
  `Derivation.instIsSolvableTriangularLieSubalgebra`,
  `Derivation.apply_X_zero_eq_zero_of_mem_derivedSeries_one`,
  `Derivation.adjoin_X_zero_le_kerSubalgebra_of_mem_derivedSeries_one`,
  `Derivation.derivedSeries_triangularLieSubalgebra_map_incl_eq`,
  `Derivation.derivedLength_triangularLieSubalgebra`.
- `Derivation.lie_smul_self_of_mem_kerSubalgebra`, `Derivation.kerSmulLieSubalgebra`,
  `Derivation.instIsLieAbelianKerSmulLieSubalgebra`, `LieSubalgebra.isLND_kerSmulLieSubalgebra`,
  `Derivation.map_conjLieEquiv_kerSmulLieSubalgebra`,
  `Derivation.kerSmulLieSubalgebra_le_triangular_iff`,
  `Derivation.kerSubalgebra_eq_and_exists_smul_pderiv_last`.

## Source correspondence

- Section 1 (`main.tex`, lines 66–80, 98–116):
  definition of the triangular Lie subalgebra
  $\mathfrak{T} = \mathbb{K}\partial x_1 \oplus \dots \oplus
  \mathbb{K}[x_1, \dots, x_{n-1}]\partial x_n$,
  its direct-sum decomposition, inclusion in $\mathrm{LND}(\mathbb{K}[x_1, \dots, x_n])$, and
  triviality of $\ker \mathfrak{T} = \mathbb{K}$ via `Derivation.triangularLieSubalgebra`,
  `Derivation.triangularCoordEquiv`, `LieSubalgebra.isLND_triangularLieSubalgebra`, and
  `Derivation.forall_mem_triangularLieSubalgebra_apply_eq_zero_iff`.
- Lemma 3 (`main.tex`, lines 167–175) and Section 4 (`main.tex`, line 285):
  colexicographic monomial order $x_1 \prec \dots \prec x_n$, strict decrease of leading monomials
  under nonzero evaluations of triangular derivations, and local nilpotency of $\mathfrak{T}_n$ as
  a set of derivations via `MvPolynomial.colexLt`, `MvPolynomial.wellFounded_colexLt`,
  `MvPolynomial.colexLead`, `Derivation.IsTriangular.colexLt_colexLead`, and
  `Derivation.isLocallyNilpotentSet_triangularLieSubalgebra`.
- Theorem 2 (`main.tex`, lines 213–219):
  characterization of locally nilpotent derivations $D$ on $\mathbb{K}[x_1, \dots, x_n]$ satisfying
  $(\ker D)D \subseteq \mathfrak{T}_n$ via `Derivation.kerSmulLieSubalgebra`,
  `Derivation.kerSmulLieSubalgebra_le_triangular_iff`, and
  `Derivation.kerSubalgebra_eq_and_exists_smul_pderiv_last`.
- Section 4 (`main.tex`, lines 261, 274):
  solvability of $\mathfrak{T}_n$, exact derived length $d(\mathfrak{T}_n) = n$, and vanishing of
  the commutator subalgebra $\mathfrak{T}_n^{(1)}$ on $\mathbb{K}[x_1]$ via
  `Derivation.instIsSolvableTriangularLieSubalgebra`,
  `Derivation.derivedLength_triangularLieSubalgebra`,
  `Derivation.apply_X_zero_eq_zero_of_mem_derivedSeries_one`, and
  `Derivation.adjoin_X_zero_le_kerSubalgebra_of_mem_derivedSeries_one`.

## Formalization Notes

- In Theorem 2 (`main.tex`, lines 213–215), the conclusion
  $\ker D = \mathbb{K}[x_1, \dots, x_{n-1}]$ implicitly assumes $D \neq 0$ (used on line 218 when
  choosing the first nonzero coefficient $f_i \neq 0$); for $D = 0$ with $n \ge 1$,
  $(\ker D)D = \{0\} \subseteq \mathfrak{T}_n$ and $D = 0 \cdot \partial x_n$ hold, whereas
  $\ker D = \mathbb{K}[x_1, \dots, x_n]$. Both the unconditional inclusion equivalence
  `Derivation.kerSmulLieSubalgebra_le_triangular_iff` and the nonzero kernel-and-normal-form
  theorem `Derivation.kerSubalgebra_eq_and_exists_smul_pderiv_last` (assuming `D ≠ 0`) are
  formalized.
-/

public section

namespace Papers.arxiv_2002_02745

/-! ### 1. The triangular Lie subalgebra and coordinate direct-sum decomposition -/

namespace Derivation

open _root_.Derivation

section SemiringPreorder
variable {R ι : Type*} [CommSemiring R] [Preorder ι]

/-- Every triangular `R`-derivation on `R[X_ι]` preserves the initial-segment subalgebra
`Algebra.adjoin R (X '' {j | j < i})` for each index `i : ι`. -/
theorem IsTriangular.mapsTo_adjoin_lt
    {D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)} (hD : D.IsTriangular) (i : ι)
    {p : MvPolynomial ι R} (hp : p ∈ Algebra.adjoin R (MvPolynomial.X '' {j : ι | j < i})) :
    D p ∈ Algebra.adjoin R (MvPolynomial.X '' {j : ι | j < i}) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    have hsub : ({k : ι | k < j} : Set ι) ⊆ {k : ι | k < i} := fun _ hk ↦ lt_trans hk hj
    exact Algebra.adjoin_mono (Set.image_mono hsub) ((D.isTriangular_iff).mp hD j)
  | algebraMap r => rw [D.map_algebraMap]; exact Subalgebra.zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact Subalgebra.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx ihy) (Subalgebra.mul_mem _ hy ihx)

variable (R) in
/-- Every formal partial derivative `MvPolynomial.pderiv i` on `R[X_ι]` is triangular with respect
to any preorder on `ι`. -/
theorem isTriangular_pderiv (i : ι) :
    (MvPolynomial.pderiv i :
      Derivation R (MvPolynomial ι R) (MvPolynomial ι R)).IsTriangular := by
  rw [isTriangular_iff]
  intro j
  by_cases hji : j = i
  · subst hji; rw [MvPolynomial.pderiv_X_self]; exact Subalgebra.one_mem _
  · rw [MvPolynomial.pderiv_X_of_ne hji]; exact Subalgebra.zero_mem _

end SemiringPreorder

section RingPreorder
variable {R ι : Type*} [CommRing R] [Preorder ι]

/-- Triangular `R`-derivations on `R[X_ι]` are closed under the Lie bracket of derivations. -/
theorem IsTriangular.lie
    {D₁ D₂ : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)}
    (h₁ : D₁.IsTriangular) (h₂ : D₂.IsTriangular) : (⁅D₁, D₂⁆).IsTriangular := by
  rw [isTriangular_iff]
  intro i
  rw [commutator_apply]
  exact Subalgebra.sub_mem _
    (IsTriangular.mapsTo_adjoin_lt h₁ i ((D₂.isTriangular_iff).mp h₂ i))
    (IsTriangular.mapsTo_adjoin_lt h₂ i ((D₁.isTriangular_iff).mp h₁ i))

variable (R ι) in
/-- The Lie subalgebra $\mathfrak{T}$ of triangular `R`-derivations on `R[X_ι]`, consisting of
all derivations `D` such that $D(X_i) \in R[X_j : j < i]$ for every $i \in \iota$. -/
def triangularLieSubalgebra :
    LieSubalgebra R (Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) where
  carrier := {D | D.IsTriangular}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isTriangular_zero
  smul_mem' r _ hD := hD.smul r
  lie_mem' h₁ h₂ := IsTriangular.lie h₁ h₂

variable (R ι) in
theorem triangularLieSubalgebra_def :
    (triangularLieSubalgebra R ι :
      Set (Derivation R (MvPolynomial ι R) (MvPolynomial ι R))) = {D | D.IsTriangular} := by rfl

@[simp, grind =]
theorem mem_triangularLieSubalgebra_iff
    {D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)} :
    D ∈ triangularLieSubalgebra R ι ↔ D.IsTriangular := by rfl

/-- Every formal partial derivative `MvPolynomial.pderiv i` lies in
`Derivation.triangularLieSubalgebra R ι`. -/
theorem pderiv_mem_triangularLieSubalgebra (i : ι) :
    MvPolynomial.pderiv i ∈ triangularLieSubalgebra R ι :=
  isTriangular_pderiv R i

end RingPreorder

end Derivation

namespace LieSubalgebra

/-- Over any commutative ring `R` and preordered index type `ι` with well-founded `<`, every
derivation in `Derivation.triangularLieSubalgebra R ι` is locally nilpotent. -/
theorem isLND_triangularLieSubalgebra (R ι : Type*) [CommRing R] [Preorder ι] [WellFoundedLT ι] :
    LieSubalgebra.IsLND (Derivation.triangularLieSubalgebra R ι) := by
  rw [LieSubalgebra.isLND_iff]
  exact fun _ hD ↦ (Derivation.mem_triangularLieSubalgebra_iff.mp hD).isLocallyNilpotent

end LieSubalgebra

namespace MvPolynomial

open _root_.MvPolynomial

/-- Over any characteristic-zero integral domain `R`, the kernel subalgebra of
`MvPolynomial.pderiv i` on `R[X_ι]` is the subalgebra generated by `{X j | j ≠ i}`. -/
theorem kerSubalgebra_pderiv {R ι : Type*} [CommRing R] [IsDomain R] [CharZero R] (i : ι) :
    (MvPolynomial.pderiv i :
      Derivation R (MvPolynomial ι R) (MvPolynomial ι R)).kerSubalgebra =
      Algebra.adjoin R (X '' ({i}ᶜ : Set ι)) := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) (Algebra.adjoin_le fun _ ⟨j, hj, hX⟩ ↦ hX ▸ pderiv_X_of_ne hj)
  rw [Derivation.mem_kerSubalgebra_iff] at hf
  rw [mem_adjoin_image_X_iff]
  intro d hd j hj
  change j ≠ i
  rintro rfl
  have hdj : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  let d' : ι →₀ ℕ := d - Finsupp.single j 1
  have hd'_add : d' + Finsupp.single j 1 = d := by
    ext m
    by_cases hmj : m = j
    · subst hmj
      simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · simp [d', hmj]
  have hd'_nat : d' j + 1 = d j := by
    simp only [d', Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]; omega
  have hd'_cast : (d' j : R) + 1 = (d j : R) := by rw [← hd'_nat, Nat.cast_add, Nat.cast_one]
  have hcoeff : (pderiv j f).coeff d' ≠ 0 := by
    rw [coeff_pderiv, hd'_add, hd'_cast]
    exact mul_ne_zero (mem_support_iff.mp hd) (Nat.cast_ne_zero.mpr hdj)
  rw [hf] at hcoeff
  simp at hcoeff

end MvPolynomial

namespace Derivation

open _root_.Derivation

section CoordinateDecomposition

private theorem finset_sum_apply_derivation {R A M α : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M] (s : Finset α)
    (f : α → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih => rw [Finset.sum_insert hxt, Finset.sum_insert hxt, add_apply, ih]

private theorem sum_smul_pderiv_apply_X {R : Type*} [CommSemiring R] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R) (j : Fin n) :
    (∑ i : Fin n, g i • MvPolynomial.pderiv i :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (MvPolynomial.X j) = g j := by
  rw [finset_sum_apply_derivation, Finset.sum_eq_single j]
  · rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
  · intro i _ hij; rw [smul_apply, MvPolynomial.pderiv_X_of_ne hij.symm, smul_zero]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

/-- Coordinate expansion of an `R`-derivation on `R[X_0, ..., X_{n-1}]` in the partial-derivative
basis: $D = \sum_{i=0}^{n-1} D(X_i)\, \partial / \partial X_i$. -/
theorem eq_sum_smul_pderiv {R : Type*} [CommSemiring R] {n : ℕ}
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D = ∑ i : Fin n, D (MvPolynomial.X i) • MvPolynomial.pderiv i := by
  refine ext_of_adjoin_eq_top (Set.range MvPolynomial.X) MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨j, rfl⟩
  exact (sum_smul_pderiv_apply_X (fun i ↦ D (MvPolynomial.X i)) j).symm

/-- Direct-sum `R`-linear equivalence identifying the coordinate product
$\bigoplus_{i=0}^{n-1} R[X_0, \dots, X_{i-1}]$ with the triangular Lie subalgebra
$\mathfrak{T}_n = R\partial X_0 \oplus \dots \oplus R[X_0, \dots, X_{n-2}]\partial X_{n-1}$ via
$(f_i)_i \mapsto \sum_i f_i \partial X_i$. -/
noncomputable def triangularCoordEquiv (R : Type*) [CommRing R] (n : ℕ) :
    (Π i : Fin n,
      (Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i}) :
        Subalgebra R (MvPolynomial (Fin n) R))) ≃ₗ[R]
      triangularLieSubalgebra R (Fin n) where
  toFun f :=
    ⟨∑ i : Fin n, (f i : MvPolynomial (Fin n) R) • MvPolynomial.pderiv i, by
      rw [mem_triangularLieSubalgebra_iff, isTriangular_iff]
      intro j; rw [sum_smul_pderiv_apply_X]; exact (f j).2⟩
  invFun D i :=
    ⟨(D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (MvPolynomial.X i),
      ((D.1.isTriangular_iff).mp (mem_triangularLieSubalgebra_iff.mp D.2)) i⟩
  left_inv f := funext fun i ↦ Subtype.ext
    (sum_smul_pderiv_apply_X (fun k ↦ (f k : MvPolynomial (Fin n) R)) i)
  right_inv D := Subtype.ext (eq_sum_smul_pderiv D.1).symm
  map_add' f₁ f₂ := by
    apply Subtype.ext
    change (∑ i : Fin n, ((f₁ i : MvPolynomial (Fin n) R) + (f₂ i : MvPolynomial (Fin n) R)) •
        MvPolynomial.pderiv i) =
      (∑ i : Fin n, (f₁ i : MvPolynomial (Fin n) R) • MvPolynomial.pderiv i) +
        (∑ i : Fin n, (f₂ i : MvPolynomial (Fin n) R) • MvPolynomial.pderiv i)
    simp_rw [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    apply Subtype.ext
    change (∑ i : Fin n, (r • (f i : MvPolynomial (Fin n) R)) • MvPolynomial.pderiv i) =
      r • ∑ i : Fin n, (f i : MvPolynomial (Fin n) R) • MvPolynomial.pderiv i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext p; simp [Algebra.smul_def, mul_assoc]

@[simp, grind =]
theorem triangularCoordEquiv_apply (R : Type*) [CommRing R] (n : ℕ)
    (f : Π i : Fin n,
      (Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i}) :
        Subalgebra R (MvPolynomial (Fin n) R))) :
    (triangularCoordEquiv R n f :
      Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) =
      ∑ i : Fin n, (f i : MvPolynomial (Fin n) R) • MvPolynomial.pderiv i := by rfl

@[simp, grind =]
theorem triangularCoordEquiv_symm_apply (R : Type*) [CommRing R] (n : ℕ)
    (D : triangularLieSubalgebra R (Fin n)) (i : Fin n) :
    ((triangularCoordEquiv R n).symm D i : MvPolynomial (Fin n) R) =
      (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) (MvPolynomial.X i) := by
  rfl

/-- Over a characteristic-zero field `K`, a polynomial `p ∈ K[X_0, ..., X_{n-1}]` is annihilated by
every derivation in `Derivation.triangularLieSubalgebra K (Fin n)` if and only if `p` is constant
(`p ∈ ⊥`). -/
theorem forall_mem_triangularLieSubalgebra_apply_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (p : MvPolynomial (Fin n) K) :
    (∀ D ∈ triangularLieSubalgebra K (Fin n), D p = 0) ↔
      p ∈ (⊥ : Subalgebra K (MvPolynomial (Fin n) K)) := by
  refine ⟨fun h ↦ ?_, fun hp D _ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp hp; hc ▸ D.map_algebraMap c⟩
  have hp_supp : ∀ d ∈ p.support, d = 0 := by
    intro d hd
    ext i
    by_contra hdi
    have hker : p ∈ (MvPolynomial.pderiv i :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).kerSubalgebra :=
      (mem_kerSubalgebra_iff _ p).mpr (h _ (pderiv_mem_triangularLieSubalgebra i))
    rw [MvPolynomial.kerSubalgebra_pderiv, MvPolynomial.mem_adjoin_image_X_iff] at hker
    exact hker d hd i (Finsupp.mem_support_iff.mpr hdi) rfl
  rw [MvPolynomial.eq_monomial_of_support_subset_singleton hp_supp, ← MvPolynomial.C_apply,
    ← MvPolynomial.algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ _

end CoordinateDecomposition

end Derivation

/-! ### 2. Colexicographic monomial order and local nilpotency of $\mathfrak{T}_n$ -/

namespace MvPolynomial

open _root_.MvPolynomial

section ColexOrder

/-- Strict colexicographic order on multi-indices `Fin n →₀ ℕ` corresponding to variable order
$X_0 \prec \dots \prec X_{n-1}$: `colexLt e d` holds when `e` is strictly smaller than `d` at the
largest coordinate where `e` and `d` differ. -/
def colexLt {n : ℕ} (e d : Fin n →₀ ℕ) : Prop :=
  ∃ i : Fin n, e i < d i ∧ ∀ j : Fin n, i < j → e j = d j

theorem colexLt_def {n : ℕ} (e d : Fin n →₀ ℕ) :
    colexLt e d = (∃ i : Fin n, e i < d i ∧ ∀ j : Fin n, i < j → e j = d j) := by rfl

@[grind =]
theorem colexLt_iff {n : ℕ} {e d : Fin n →₀ ℕ} :
    colexLt e d ↔ ∃ i : Fin n, e i < d i ∧ ∀ j : Fin n, i < j → e j = d j := by rfl

/-- Reflexive closure `e = d ∨ colexLt e d` of `MvPolynomial.colexLt`. -/
def colexLe {n : ℕ} (e d : Fin n →₀ ℕ) : Prop := e = d ∨ colexLt e d

theorem colexLe_def {n : ℕ} (e d : Fin n →₀ ℕ) : colexLe e d = (e = d ∨ colexLt e d) := by rfl

@[grind =]
theorem colexLe_iff {n : ℕ} {e d : Fin n →₀ ℕ} : colexLe e d ↔ e = d ∨ colexLt e d := by rfl

/-- `MvPolynomial.colexLt` is irreflexive. -/
theorem colexLt_irrefl {n : ℕ} (d : Fin n →₀ ℕ) : ¬ colexLt d d :=
  fun ⟨_, hi, _⟩ ↦ lt_irrefl _ hi

/-- `MvPolynomial.colexLt` is asymmetric. -/
theorem colexLt.asymm {n : ℕ} {e d : Fin n →₀ ℕ} (h : colexLt e d) : ¬ colexLt d e := by
  rcases h with ⟨i, hi, hji⟩
  rintro ⟨k, hk, hjk⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact lt_irrefl _ ((hji k hik) ▸ hk)
  · exact lt_asymm hi hk
  · exact lt_irrefl _ ((hjk i hki) ▸ hi)

/-- `MvPolynomial.colexLt` is transitive. -/
theorem colexLt.trans {n : ℕ} {a b c : Fin n →₀ ℕ} (h₁ : colexLt a b) (h₂ : colexLt b c) :
    colexLt a c := by
  rcases h₁ with ⟨i, hi, hji⟩
  rcases h₂ with ⟨k, hk, hjk⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact ⟨k, by rwa [hji k hik], fun j hkj ↦ (hji j (lt_trans hik hkj)).trans (hjk j hkj)⟩
  · exact ⟨i, lt_trans hi hk, fun j hij ↦ (hji j hij).trans (hjk j hij)⟩
  · exact ⟨i, by rwa [← hjk i hki], fun j hij ↦ (hji j hij).trans (hjk j (lt_trans hki hij))⟩

/-- Trichotomy of `MvPolynomial.colexLt`: any two multi-indices `e, d : Fin n →₀ ℕ` satisfy
`colexLt e d`, `e = d`, or `colexLt d e`. -/
theorem colexLt_trichotomous {n : ℕ} (e d : Fin n →₀ ℕ) :
    colexLt e d ∨ e = d ∨ colexLt d e := by
  by_cases hed : e = d
  · exact Or.inr (Or.inl hed)
  · let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ e i ≠ d i
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      refine hed (Finsupp.ext fun i ↦ by_contra fun hne ↦ ?_)
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact Finset.notMem_empty i (hempty ▸ hi)
    let i : Fin n := S.max' hS_ne
    have hi_ne : e i ≠ d i := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hgt : ∀ j : Fin n, i < j → e j = d j := fun j hij ↦ by_contra fun hj_ne ↦
      not_le_of_gt hij (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
    rcases lt_or_gt_of_ne hi_ne with hlt | hlt
    · exact Or.inl ⟨i, hlt, hgt⟩
    · exact Or.inr (Or.inr ⟨i, hlt, fun j hij ↦ (hgt j hij).symm⟩)

/-- `MvPolynomial.colexLt` is a strict total order on `Fin n →₀ ℕ`. -/
instance instIsStrictTotalOrderColexLt (n : ℕ) : IsStrictTotalOrder (Fin n →₀ ℕ) colexLt where
  irrefl := colexLt_irrefl
  trans _ _ _ := colexLt.trans
  trichotomous a b hab hba :=
    (colexLt_trichotomous a b).elim (fun h ↦ False.elim (hab h))
      (fun h ↦ h.elim id fun h' ↦ False.elim (hba h'))

@[simp] theorem colexLe_refl {n : ℕ} (d : Fin n →₀ ℕ) : colexLe d d := Or.inl rfl

/-- `MvPolynomial.colexLe` is transitive. -/
theorem colexLe.trans {n : ℕ} {a b c : Fin n →₀ ℕ} (h₁ : colexLe a b) (h₂ : colexLe b c) :
    colexLe a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact h₂.elim (fun h ↦ Or.inr (h ▸ h₁)) fun h₂ ↦ Or.inr (h₁.trans h₂)

/-- `MvPolynomial.colexLe` is antisymmetric. -/
theorem colexLe_antisymm {n : ℕ} {a b : Fin n →₀ ℕ} (h₁ : colexLe a b) (h₂ : colexLe b a) :
    a = b := by
  rcases h₁ with rfl | h₁
  · rfl
  · exact h₂.elim Eq.symm fun h₂ ↦ False.elim (h₁.asymm h₂)

/-- Combining `colexLe a b` and `colexLt b c` yields `colexLt a c`. -/
theorem colexLt_of_colexLe_of_colexLt {n : ℕ} {a b c : Fin n →₀ ℕ}
    (h₁ : colexLe a b) (h₂ : colexLt b c) : colexLt a c :=
  h₁.elim (fun h ↦ h ▸ h₂) fun h₁ ↦ h₁.trans h₂

/-- Combining `colexLt a b` and `colexLe b c` yields `colexLt a c`. -/
theorem colexLt_of_colexLt_of_colexLe {n : ℕ} {a b c : Fin n →₀ ℕ}
    (h₁ : colexLt a b) (h₂ : colexLe b c) : colexLt a c :=
  h₂.elim (fun h ↦ h ▸ h₁) fun h₂ ↦ h₁.trans h₂

/-- Translation invariance of `MvPolynomial.colexLt` on the right. -/
theorem colexLt_add_right {n : ℕ} {e₁ e₂ : Fin n →₀ ℕ} (h : colexLt e₁ e₂) (d : Fin n →₀ ℕ) :
    colexLt (e₁ + d) (e₂ + d) := by
  rcases h with ⟨i, hi, hji⟩
  refine ⟨i, Nat.add_lt_add_right hi (d i), fun j hij ↦ ?_⟩
  simp only [Finsupp.coe_add, Pi.add_apply, hji j hij]

/-- Translation invariance of `MvPolynomial.colexLt` on the left. -/
theorem colexLt_add_left {n : ℕ} (d : Fin n →₀ ℕ) {e₁ e₂ : Fin n →₀ ℕ} (h : colexLt e₁ e₂) :
    colexLt (d + e₁) (d + e₂) := by
  rw [add_comm d e₁, add_comm d e₂]; exact colexLt_add_right h d

/-- Well-foundedness of the colexicographic order `MvPolynomial.colexLt` on `Fin n →₀ ℕ`. -/
theorem wellFounded_colexLt (n : ℕ) : WellFounded (@colexLt n) := by
  induction n with
  | zero => exact ⟨fun d ↦ ⟨d, fun _ ⟨i, _, _⟩ ↦ i.elim0⟩⟩
  | succ n ih =>
    let φ : (Fin (n + 1) →₀ ℕ) → ℕ × (Fin n →₀ ℕ) := fun d ↦
      (d (Fin.last n), d.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn)
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (@colexLt n)) φ)
      (fun {e d} hed ↦ ?_) (InvImage.wf φ (WellFounded.prod_lex wellFounded_lt ih))
    rcases hed with ⟨i, hi, hji⟩
    cases i using Fin.lastCases with
    | last => exact Prod.Lex.left _ _ hi
    | cast i₀ =>
      have hlast : e (Fin.last n) = d (Fin.last n) := hji (Fin.last n) (Fin.castSucc_lt_last i₀)
      change Prod.Lex (· < ·) (@colexLt n) (e (Fin.last n), (φ e).2) (d (Fin.last n), (φ d).2)
      rw [hlast]
      refine Prod.Lex.right _ ⟨i₀, by simpa [φ] using hi, fun j₀ hj₀ ↦ ?_⟩
      simpa [φ] using hji j₀.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj₀)

end ColexOrder

section ColexLead
variable {R : Type*} [CommSemiring R] {n : ℕ}

private theorem exists_colexMax {s : Finset (Fin n →₀ ℕ)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ d ∈ s, colexLe d m := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun _ hd ↦ Or.inl (Finset.mem_singleton.mp hd)⟩
  | cons a t _ _ ih =>
    obtain ⟨m, hm, hmax⟩ := ih
    rcases colexLt_trichotomous a m with ham | rfl | hma
    · refine ⟨m, Finset.mem_cons_of_mem hm, fun d hd ↦ ?_⟩
      exact (Finset.mem_cons.mp hd).elim (fun h ↦ h ▸ Or.inr ham) (hmax d)
    · refine ⟨a, Finset.mem_cons_self a t, fun d hd ↦ ?_⟩
      exact (Finset.mem_cons.mp hd).elim Or.inl (hmax d)
    · refine ⟨a, Finset.mem_cons_self a t, fun d hd ↦ ?_⟩
      exact (Finset.mem_cons.mp hd).elim Or.inl
        fun hdt ↦ Or.inr (colexLt_of_colexLe_of_colexLt (hmax d hdt) hma)

/-- The `MvPolynomial.colexLt`-greatest exponent vector in the support of a nonzero polynomial
`p : MvPolynomial (Fin n) R`. -/
noncomputable def colexLead (p : MvPolynomial (Fin n) R) (hp : p ≠ 0) : Fin n →₀ ℕ :=
  (exists_colexMax (MvPolynomial.support_nonempty.mpr hp)).choose

/-- `MvPolynomial.colexLead p hp` belongs to `p.support`. -/
theorem colexLead_mem_support {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    colexLead p hp ∈ p.support :=
  (exists_colexMax (MvPolynomial.support_nonempty.mpr hp)).choose_spec.1

/-- Every exponent `d ∈ p.support` satisfies `colexLe d (colexLead p hp)`. -/
theorem le_colexLead_of_mem_support {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) {d : Fin n →₀ ℕ}
    (hd : d ∈ p.support) : colexLe d (colexLead p hp) :=
  (exists_colexMax (MvPolynomial.support_nonempty.mpr hp)).choose_spec.2 d hd

/-- Every exponent `d ∈ p.support` distinct from `colexLead p hp` is strictly smaller in
`MvPolynomial.colexLt`. -/
theorem colexLt_colexLead_of_mem_support_of_ne {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    {d : Fin n →₀ ℕ} (hd : d ∈ p.support) (hne : d ≠ colexLead p hp) :
    colexLt d (colexLead p hp) :=
  (le_colexLead_of_mem_support hp hd).resolve_left hne

/-- Uniqueness characterization of `MvPolynomial.colexLead`. -/
theorem colexLead_eq_iff {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (m : Fin n →₀ ℕ) :
    colexLead p hp = m ↔ m ∈ p.support ∧ ∀ d ∈ p.support, colexLe d m :=
  ⟨fun h ↦ h ▸ ⟨colexLead_mem_support hp, fun _ hd ↦ le_colexLead_of_mem_support hp hd⟩,
    fun ⟨hm, hmax⟩ ↦
      colexLe_antisymm (hmax _ (colexLead_mem_support hp)) (le_colexLead_of_mem_support hp hm)⟩

/-- Over a commutative semiring without zero divisors, `MvPolynomial.colexLead` converts products of
nonzero polynomials into sums of exponent vectors. -/
theorem colexLead_mul [NoZeroDivisors R] {p q : MvPolynomial (Fin n) R} (hp : p ≠ 0) (hq : q ≠ 0) :
    colexLead (p * q) (mul_ne_zero hp hq) = colexLead p hp + colexLead q hq := by
  classical
  rw [colexLead_eq_iff (mul_ne_zero hp hq)]
  let mp := colexLead p hp
  let mq := colexLead q hq
  have hlt_other : ∀ x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
      x.1 ∈ p.support → x.2 ∈ q.support → x ≠ (mp, mq) → colexLt (x.1 + x.2) (mp + mq) := by
    intro x hx₁ hx₂ hne
    by_cases h1 : x.1 = mp
    · rw [h1]
      exact colexLt_add_left mp
        (colexLt_colexLead_of_mem_support_of_ne hq hx₂ fun h2 ↦ hne (Prod.ext h1 h2))
    · have hlt₁ := colexLt_add_right (colexLt_colexLead_of_mem_support_of_ne hp hx₁ h1) x.2
      rcases le_colexLead_of_mem_support hq hx₂ with h2 | h2
      · change colexLt (x.1 + x.2) (mp + colexLead q hq); rwa [← h2]
      · exact hlt₁.trans (colexLt_add_left mp h2)
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [mem_support_iff, coeff_mul, Finset.sum_eq_single (mp, mq)]
    · exact mul_ne_zero (mem_support_iff.mp (colexLead_mem_support hp))
        (mem_support_iff.mp (colexLead_mem_support hq))
    · intro x hx hne
      by_cases hp0 : p.coeff x.1 = 0
      · rw [hp0, zero_mul]
      · by_cases hq0 : q.coeff x.2 = 0
        · rw [hq0, mul_zero]
        · have hlt := hlt_other x (mem_support_iff.mpr hp0) (mem_support_iff.mpr hq0) hne
          exact False.elim (colexLt_irrefl _ (Finset.mem_antidiagonal.mp hx ▸ hlt))
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · rw [mem_support_iff, coeff_mul] at hd
    obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [← Finset.mem_antidiagonal.mp hx_anti]
    by_cases hxeq : x = (mp, mq)
    · exact hxeq ▸ Or.inl rfl
    · exact Or.inr (hlt_other x (mem_support_iff.mpr (left_ne_zero_of_mul hx_ne))
        (mem_support_iff.mpr (right_ne_zero_of_mul hx_ne)) hxeq)

end ColexLead

end MvPolynomial

namespace Derivation

open _root_.Derivation

/-- Whenever a triangular `R`-derivation `D` on `R[X_0, ..., X_{n-1}]` does not annihilate `p`,
the colexicographic leading monomial of `D p` is strictly smaller than that of `p`. -/
theorem IsTriangular.colexLt_colexLead {R : Type*} [CommSemiring R] {n : ℕ}
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} (hD : D.IsTriangular)
    {p : MvPolynomial (Fin n) R} (hDp : D p ≠ 0) :
    MvPolynomial.colexLt (MvPolynomial.colexLead (D p) hDp)
      (MvPolynomial.colexLead p (by rintro rfl; exact hDp (map_zero D))) := by
  classical
  have hp : p ≠ 0 := by rintro rfl; exact hDp (map_zero D)
  let e := MvPolynomial.colexLead (D p) hDp
  have hDp_sum : D p = ∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i p := by
    conv_lhs => rw [eq_sum_smul_pderiv D]
    rw [finset_sum_apply_derivation]; rfl
  have he_coeff : (∑ i : Fin n, D (MvPolynomial.X i) * MvPolynomial.pderiv i p).coeff e ≠ 0 :=
    hDp_sum ▸ MvPolynomial.mem_support_iff.mp (MvPolynomial.colexLead_mem_support hDp)
  rw [MvPolynomial.coeff_sum] at he_coeff
  obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he_coeff
  rw [MvPolynomial.coeff_mul] at hi_ne
  obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
  have hx1_supp : x.1 ∈ (D (MvPolynomial.X i)).support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx_ne)
  have hx1_lt : ∀ j : Fin n, i ≤ j → x.1 j = 0 := fun j hij ↦ by_contra fun hj0 ↦
    not_lt_of_ge hij ((MvPolynomial.mem_adjoin_image_X_iff _ _).mp
      ((D.isTriangular_iff).mp hD i) x.1 hx1_supp j (Finsupp.mem_support_iff.mpr hj0))
  have hpderiv_ne : (MvPolynomial.pderiv i p).coeff x.2 ≠ 0 := right_ne_zero_of_mul hx_ne
  rw [MvPolynomial.coeff_pderiv] at hpderiv_ne
  let d : Fin n →₀ ℕ := x.2 + Finsupp.single i 1
  have hd_supp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hpderiv_ne)
  have hed : MvPolynomial.colexLt e d := by
    rw [← Finset.mem_antidiagonal.mp hx_anti]
    refine ⟨i, by simp [d, hx1_lt i le_rfl], fun j hij ↦ ?_⟩
    simp [d, hx1_lt j (le_of_lt hij), ne_of_lt hij]
  exact MvPolynomial.colexLt_of_colexLt_of_colexLe hed
    (MvPolynomial.le_colexLead_of_mem_support hp hd_supp)

/-- Over any commutative ring `R`, the triangular Lie subalgebra
`Derivation.triangularLieSubalgebra R (Fin n)` is a locally nilpotent set of derivations of
`R[X_0, ..., X_{n-1}]`. -/
theorem isLocallyNilpotentSet_triangularLieSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    IsLocallyNilpotentSet
      (triangularLieSubalgebra R (Fin n) :
        Set (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) := by
  rw [isLocallyNilpotentSet_iff_seq]
  intro D hD p
  by_contra h_contra
  push Not at h_contra
  let q : ℕ → MvPolynomial (Fin n) R :=
    fun k ↦ Module.End.seqProd (fun i ↦ (D i).toLinearMap) k p
  have hq_ne : ∀ k : ℕ, q k ≠ 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · intro hp0
      refine h_contra 1 Nat.zero_lt_one ?_
      change D 0 p = 0
      exact (show p = 0 from hp0) ▸ map_zero (D 0)
    · exact h_contra k hk_pos
  let f : ℕ → (Fin n →₀ ℕ) := fun k ↦ MvPolynomial.colexLead (q k) (hq_ne k)
  have hdesc : ∀ k : ℕ, MvPolynomial.colexLt (f (k + 1)) (f k) := fun k ↦
    IsTriangular.colexLt_colexLead (mem_triangularLieSubalgebra_iff.mp (hD k)) (hq_ne (k + 1))
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
    (MvPolynomial.wellFounded_colexLt n).has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact hmin (f (k + 1)) ⟨k + 1, rfl⟩ (hdesc k)

end Derivation

/-! ### 3. Derived series, solvability, and exact derived length of $\mathfrak{T}_n$ -/

namespace Derivation

open _root_.Derivation

/-- If an `R`-derivation `D` on `R[X_0, ..., X_{n-1}]` vanishes on `X j` for every `(j : ℕ) < k`,
then `D` vanishes on `Algebra.adjoin R (X '' {j : Fin n | (j : ℕ) < k})`. -/
theorem apply_eq_zero_of_mem_adjoin_lt {R : Type*} [CommSemiring R] {n k : ℕ}
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (hvan : ∀ j : Fin n, (j : ℕ) < k → D (MvPolynomial.X j) = 0) {p : MvPolynomial (Fin n) R}
    (hp : p ∈ Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | (j : ℕ) < k})) :
    D p = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem _ hx => rcases hx with ⟨j, hj, rfl⟩; exact hvan j hj
  | algebraMap r => exact D.map_algebraMap r
  | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | mul _ _ _ _ ihx ihy => rw [D.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]

section DerivedSeriesRing
variable {R : Type*} [CommRing R]

private theorem commutator_apply_X_eq_zero_of_vanish {n k : ℕ}
    {D₁ D₂ : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (h₁ : D₁.IsTriangular) (h₂ : D₂.IsTriangular)
    (hv₁ : ∀ j : Fin n, (j : ℕ) < k → D₁ (MvPolynomial.X j) = 0)
    (hv₂ : ∀ j : Fin n, (j : ℕ) < k → D₂ (MvPolynomial.X j) = 0)
    {i : Fin n} (hi : (i : ℕ) < k + 1) :
    ⁅D₁, D₂⁆ (MvPolynomial.X i) = 0 := by
  have hset : ({j : Fin n | j < i} : Set (Fin n)) ⊆ {j : Fin n | (j : ℕ) < k} :=
    fun j hj ↦ by rw [Set.mem_ofPred_eq, Fin.lt_def] at hj; rw [Set.mem_ofPred_eq]; omega
  have hsub :
      (Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i}) :
        Subalgebra R (MvPolynomial (Fin n) R)) ≤
      Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | (j : ℕ) < k}) :=
    Algebra.adjoin_mono (Set.image_mono hset)
  rw [commutator_apply,
    apply_eq_zero_of_mem_adjoin_lt hv₁ (hsub ((D₂.isTriangular_iff).mp h₂ i)),
    apply_eq_zero_of_mem_adjoin_lt hv₂ (hsub ((D₁.isTriangular_iff).mp h₁ i)), sub_self]

variable (R) in
/-- The tail Lie subalgebra of `Derivation.triangularLieSubalgebra R (Fin n)` consisting of
triangular derivations that annihilate the first `k` variables `X_0, ..., X_{min(k, n) - 1}`. -/
def triangularTailLieSubalgebra (n k : ℕ) :
    LieSubalgebra R (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) where
  carrier := {D | D.IsTriangular ∧ ∀ i : Fin n, (i : ℕ) < k → D (MvPolynomial.X i) = 0}
  add_mem' h₁ h₂ :=
    ⟨h₁.1.add h₂.1, fun i hi ↦ by rw [add_apply, h₁.2 i hi, h₂.2 i hi, add_zero]⟩
  zero_mem' := ⟨isTriangular_zero, fun _ _ ↦ rfl⟩
  smul_mem' r _ hD :=
    ⟨hD.1.smul r, fun i hi ↦ by rw [smul_apply, hD.2 i hi, smul_zero]⟩
  lie_mem' h₁ h₂ :=
    ⟨IsTriangular.lie h₁.1 h₂.1, fun i hi ↦
      commutator_apply_X_eq_zero_of_vanish h₁.1 h₂.1 h₁.2 h₂.2 (Nat.lt_succ_of_lt hi)⟩

variable (R) in
theorem triangularTailLieSubalgebra_def (n k : ℕ) :
    (triangularTailLieSubalgebra R n k :
      Set (Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))) =
      {D | D.IsTriangular ∧ ∀ i : Fin n, (i : ℕ) < k → D (MvPolynomial.X i) = 0} := by rfl

@[simp, grind =]
theorem mem_triangularTailLieSubalgebra_iff {n k : ℕ}
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)} :
    D ∈ triangularTailLieSubalgebra R n k ↔
      D.IsTriangular ∧ ∀ i : Fin n, (i : ℕ) < k → D (MvPolynomial.X i) = 0 := by rfl

variable (R) in
@[simp]
theorem triangularTailLieSubalgebra_zero (n : ℕ) :
    triangularTailLieSubalgebra R n 0 = triangularLieSubalgebra R (Fin n) := by ext D; simp

variable (R) in
/-- Once `n ≤ k`, `Derivation.triangularTailLieSubalgebra R n k` is the trivial Lie subalgebra
`⊥`. -/
theorem triangularTailLieSubalgebra_eq_bot_of_le {n k : ℕ} (hnk : n ≤ k) :
    triangularTailLieSubalgebra R n k = ⊥ := by
  ext D
  rw [mem_triangularTailLieSubalgebra_iff, LieSubalgebra.mem_bot]
  refine ⟨fun ⟨_, hvan⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨isTriangular_zero, fun _ _ ↦ rfl⟩⟩
  rw [eq_sum_smul_pderiv D]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hvan i (lt_of_lt_of_le i.2 hnk), zero_smul]

variable (R) in
private def triangularTailLieIdeal (n k : ℕ) :
    LieIdeal R (triangularLieSubalgebra R (Fin n)) where
  carrier := {x | x.1 ∈ triangularTailLieSubalgebra R n k}
  add_mem' {x y} hx hy := (triangularTailLieSubalgebra R n k).add_mem hx hy
  zero_mem' := (triangularTailLieSubalgebra R n k).zero_mem
  smul_mem' r {x} hx := (triangularTailLieSubalgebra R n k).smul_mem r hx
  lie_mem {x y} hy := by
    obtain ⟨hy₁, hy₂⟩ := mem_triangularTailLieSubalgebra_iff.mp hy
    refine mem_triangularTailLieSubalgebra_iff.mpr
      ⟨IsTriangular.lie (mem_triangularLieSubalgebra_iff.mp x.2) hy₁, fun i hi ↦ ?_⟩
    change ⁅x.1, y.1⁆ (MvPolynomial.X i) = 0
    rw [commutator_apply, hy₂ i hi, map_zero, zero_sub, neg_eq_zero]
    have hset : ({j : Fin n | j < i} : Set (Fin n)) ⊆ {j : Fin n | (j : ℕ) < k} :=
      fun _ hj ↦ lt_trans (Fin.lt_def.mp hj) hi
    have hsub :
        (Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i}) :
          Subalgebra R (MvPolynomial (Fin n) R)) ≤
        Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | (j : ℕ) < k}) :=
      Algebra.adjoin_mono (Set.image_mono hset)
    exact apply_eq_zero_of_mem_adjoin_lt hy₂
      (hsub ((x.1.isTriangular_iff).mp (mem_triangularLieSubalgebra_iff.mp x.2) i))

variable (R) in
private theorem derivedSeries_le_triangularTailLieIdeal (n k : ℕ) :
    LieAlgebra.derivedSeries R (triangularLieSubalgebra R (Fin n)) k ≤
      triangularTailLieIdeal R n k := by
  induction k with
  | zero =>
    intro x _
    change x.1 ∈ triangularTailLieSubalgebra R n 0
    rw [triangularTailLieSubalgebra_zero]; exact x.2
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lie_le_iff]
    intro x hx y hy
    have hx' := mem_triangularTailLieSubalgebra_iff.mp (ih hx)
    have hy' := mem_triangularTailLieSubalgebra_iff.mp (ih hy)
    exact mem_triangularTailLieSubalgebra_iff.mpr
      ⟨IsTriangular.lie hx'.1 hy'.1, fun _ hi ↦
        commutator_apply_X_eq_zero_of_vanish hx'.1 hy'.1 hx'.2 hy'.2 hi⟩

variable (R) in
/-- Over any commutative ring `R`, the `k`-th term of the derived series of
`Derivation.triangularLieSubalgebra R (Fin n)` maps into
`Derivation.triangularTailLieSubalgebra R n k`. -/
theorem derivedSeries_triangularLieSubalgebra_map_incl_le (n k : ℕ) :
    ((LieAlgebra.derivedSeries R (triangularLieSubalgebra R (Fin n)) k).toLieSubalgebra).map
        (triangularLieSubalgebra R (Fin n)).incl ≤
      triangularTailLieSubalgebra R n k := by
  rintro _ ⟨x, hx, rfl⟩; exact derivedSeries_le_triangularTailLieIdeal R n k hx

variable (R) in
/-- Over any commutative ring `R`, the `n`-th derived ideal of
`Derivation.triangularLieSubalgebra R (Fin n)` vanishes. -/
theorem derivedSeries_triangularLieSubalgebra_eq_bot (n : ℕ) :
    LieAlgebra.derivedSeries R (triangularLieSubalgebra R (Fin n)) n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hmem : x.1 ∈ triangularTailLieSubalgebra R n n :=
    derivedSeries_le_triangularTailLieIdeal R n n hx
  rw [triangularTailLieSubalgebra_eq_bot_of_le R le_rfl, LieSubalgebra.mem_bot] at hmem
  exact Subtype.ext hmem

variable (R) in
/-- Over any commutative ring `R`, the triangular Lie subalgebra
`Derivation.triangularLieSubalgebra R (Fin n)` is solvable. -/
instance instIsSolvableTriangularLieSubalgebra (n : ℕ) :
    LieAlgebra.IsSolvable (triangularLieSubalgebra R (Fin n)) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_triangularLieSubalgebra_eq_bot R n)

/-- Every derivation in the commutator subalgebra $\mathfrak{T}_n^{(1)}$ annihilates the first
variable `X ⟨0, hn⟩` (`0 < n`). -/
theorem apply_X_zero_eq_zero_of_mem_derivedSeries_one {n : ℕ} (hn : 0 < n)
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (hD : D ∈ ((LieAlgebra.derivedSeries R
      (triangularLieSubalgebra R (Fin n)) 1).toLieSubalgebra).map
      (triangularLieSubalgebra R (Fin n)).incl) :
    D (MvPolynomial.X ⟨0, hn⟩) = 0 :=
  (mem_triangularTailLieSubalgebra_iff.mp
    (derivedSeries_triangularLieSubalgebra_map_incl_le R n 1 hD)).2 ⟨0, hn⟩ Nat.zero_lt_one

/-- For every derivation `D` in the commutator subalgebra $\mathfrak{T}_n^{(1)}$ (`0 < n`), the
univariate subalgebra $R[X_0]$ is contained in `D.kerSubalgebra`. -/
theorem adjoin_X_zero_le_kerSubalgebra_of_mem_derivedSeries_one {n : ℕ} (hn : 0 < n)
    {D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)}
    (hD : D ∈ ((LieAlgebra.derivedSeries R
      (triangularLieSubalgebra R (Fin n)) 1).toLieSubalgebra).map
      (triangularLieSubalgebra R (Fin n)).incl) :
    Algebra.adjoin R ({MvPolynomial.X ⟨0, hn⟩} : Set (MvPolynomial (Fin n) R)) ≤
      D.kerSubalgebra := by
  rw [Algebra.adjoin_le_iff]
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact (D.mem_kerSubalgebra_iff _).mpr (apply_X_zero_eq_zero_of_mem_derivedSeries_one hn hD)

private theorem lie_pderiv_smul_pderiv {ι : Type*} (i j : ι) (G : MvPolynomial ι R) :
    ⁅(MvPolynomial.pderiv i : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)),
      G • (MvPolynomial.pderiv j : Derivation R (MvPolynomial ι R) (MvPolynomial ι R))⁆ =
      (MvPolynomial.pderiv i G) •
        (MvPolynomial.pderiv j : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) := by
  refine Derivation.ext fun p ↦ ?_
  rw [commutator_apply, smul_apply, smul_apply, smul_eq_mul, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_comm (R := R) i j p, smul_eq_mul, add_sub_cancel_right, smul_apply,
    smul_eq_mul]

end DerivedSeriesRing

section DerivedSeriesField
variable {K : Type*} [Field K] [CharZero K]

private theorem exists_pderiv_antideriv_mem_adjoin_lt {n : ℕ} {i₀ j : Fin n} (hij : i₀ < j)
    {g : MvPolynomial (Fin n) K}
    (hg : g ∈ Algebra.adjoin K (MvPolynomial.X '' {m : Fin n | m < j})) :
    ∃ G ∈ Algebra.adjoin K (MvPolynomial.X '' {m : Fin n | m < j}),
      MvPolynomial.pderiv i₀ G = g := by
  classical
  let G : MvPolynomial (Fin n) K :=
    ∑ d ∈ g.support,
      MvPolynomial.monomial (d + Finsupp.single i₀ 1) (g.coeff d / ((d i₀ + 1 : ℕ) : K))
  refine ⟨G, ?_, ?_⟩
  · rw [MvPolynomial.mem_adjoin_image_X_iff] at hg ⊢
    intro e he m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
    obtain ⟨d, hd_supp, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at hd_ne
    have hde : d + Finsupp.single i₀ 1 = e := by_contra fun hne ↦ hd_ne (ite_eq_right hne)
    rw [← hde] at hm
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with hmd | hms
    · exact hg d hd_supp m hmd
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hms)) ▸ hij
  · simp only [G, map_sum, MvPolynomial.pderiv_monomial]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsub : d + Finsupp.single i₀ 1 - Finsupp.single i₀ 1 = d := add_tsub_cancel_right _ _
    have hdeg : (((d + Finsupp.single i₀ 1 : Fin n →₀ ℕ) i₀ : ℕ) : K) =
        ((d i₀ + 1 : ℕ) : K) := by simp
    rw [hsub, hdeg, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

variable (K) in
/-- Over a characteristic-zero field `K`, the `k`-th derived subalgebra of
`Derivation.triangularLieSubalgebra K (Fin n)` coincides with
`Derivation.triangularTailLieSubalgebra K n k` for every `k : ℕ`. -/
theorem derivedSeries_triangularLieSubalgebra_map_incl_eq (n k : ℕ) :
    ((LieAlgebra.derivedSeries K (triangularLieSubalgebra K (Fin n)) k).toLieSubalgebra).map
        (triangularLieSubalgebra K (Fin n)).incl =
      triangularTailLieSubalgebra K n k := by
  induction k with
  | zero =>
    refine le_antisymm (derivedSeries_triangularLieSubalgebra_map_incl_le K n 0) fun D hD ↦ ?_
    rw [triangularTailLieSubalgebra_zero] at hD
    exact ⟨⟨D, hD⟩, trivial, rfl⟩
  | succ k ih =>
    refine le_antisymm (derivedSeries_triangularLieSubalgebra_map_incl_le K n (k + 1)) ?_
    by_cases hkn : n ≤ k
    · rw [triangularTailLieSubalgebra_eq_bot_of_le K (Nat.le_succ_of_le hkn)]; exact bot_le
    · push Not at hkn
      let i₀ : Fin n := ⟨k, hkn⟩
      have hpderiv_tail : MvPolynomial.pderiv i₀ ∈ triangularTailLieSubalgebra K n k :=
        mem_triangularTailLieSubalgebra_iff.mpr ⟨isTriangular_pderiv K i₀, fun i hi ↦
          MvPolynomial.pderiv_X_of_ne (by intro heq; rw [heq] at hi; exact lt_irrefl k hi)⟩
      rw [← ih] at hpderiv_tail
      rcases hpderiv_tail with ⟨x₀, hx₀, hx₀_eq⟩
      intro D hD
      obtain ⟨hD_tri, hD_van⟩ := mem_triangularTailLieSubalgebra_iff.mp hD
      let L := triangularLieSubalgebra K (Fin n)
      let I_succ := LieAlgebra.derivedSeries K L (k + 1)
      have hterm_mem : ∀ j : Fin n,
          D (MvPolynomial.X j) • MvPolynomial.pderiv j ∈
            (I_succ.toLieSubalgebra).map L.incl := by
        intro j
        by_cases hj_le : (j : ℕ) < k + 1
        · rw [hD_van j hj_le, zero_smul]; exact ((I_succ.toLieSubalgebra).map L.incl).zero_mem
        · have hij : i₀ < j := Fin.lt_def.mpr (show k < (j : ℕ) by omega)
          obtain ⟨G, hG_mem, hG_pderiv⟩ :=
            exists_pderiv_antideriv_mem_adjoin_lt hij ((D.isTriangular_iff).mp hD_tri j)
          have hEj_tail : G • MvPolynomial.pderiv j ∈ triangularTailLieSubalgebra K n k := by
            rw [mem_triangularTailLieSubalgebra_iff]
            refine ⟨(isTriangular_iff _).mpr fun m ↦ ?_, fun m hm ↦ ?_⟩
            · by_cases hmj : m = j
              · subst hmj; rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
                exact hG_mem
              · rw [smul_apply, MvPolynomial.pderiv_X_of_ne hmj, smul_zero]
                exact Subalgebra.zero_mem _
            · rw [smul_apply, MvPolynomial.pderiv_X_of_ne (fun heq ↦ by rw [heq] at hm; omega),
                smul_zero]
          rw [← ih] at hEj_tail
          rcases hEj_tail with ⟨y, hy, hy_eq⟩
          have hlie_mem : ⁅x₀, y⁆ ∈ I_succ := by
            change ⁅x₀, y⁆ ∈ LieAlgebra.derivedSeriesOfIdeal K L (k + 1) ⊤
            rw [LieAlgebra.derivedSeriesOfIdeal_succ]
            exact LieSubmodule.lie_mem_lie hx₀ hy
          have hx₀' : x₀.1 = MvPolynomial.pderiv i₀ := hx₀_eq
          have hy' : y.1 = G • MvPolynomial.pderiv j := hy_eq
          refine ⟨⁅x₀, y⁆, hlie_mem, ?_⟩
          change ⁅x₀.1, y.1⁆ = D (MvPolynomial.X j) • MvPolynomial.pderiv j
          rw [hx₀', hy', lie_pderiv_smul_pderiv, hG_pderiv]
      rw [eq_sum_smul_pderiv D]
      exact ((I_succ.toLieSubalgebra).map L.incl).toSubmodule.sum_mem fun j _ ↦ hterm_mem j

variable (K) in
/-- Over a characteristic-zero field `K`, the derived length of
`Derivation.triangularLieSubalgebra K (Fin n)` is equal to `n`. -/
theorem derivedLength_triangularLieSubalgebra (n : ℕ) :
    LieAlgebra.derivedLength K (triangularLieSubalgebra K (Fin n)) = n := by
  let L := triangularLieSubalgebra K (Fin n)
  rcases n with _ | m
  · refine (LieAlgebra.derivedLength_zero (R := K) (L := L) (⊤ : LieIdeal K L)).mpr ?_
    rw [eq_bot_iff]
    intro x _
    have hx := derivedSeries_triangularLieSubalgebra_eq_bot K 0
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero] at hx
    exact hx ▸ trivial
  · rw [LieAlgebra.derivedLength, LieAlgebra.derivedSeries_of_derivedLength_succ]
    refine ⟨(LieAlgebra.abelian_iff_derived_succ_eq_bot _ _).mpr
      (derivedSeries_triangularLieSubalgebra_eq_bot K (m + 1)), fun hbot ↦ ?_⟩
    have hmap_eq := derivedSeries_triangularLieSubalgebra_map_incl_eq K (m + 1) m
    change ((LieAlgebra.derivedSeriesOfIdeal K L m ⊤).toLieSubalgebra).map L.incl =
      triangularTailLieSubalgebra K (m + 1) m at hmap_eq
    rw [hbot] at hmap_eq
    have hpderiv_mem :
        (MvPolynomial.pderiv (Fin.last m) :
          Derivation K (MvPolynomial (Fin (m + 1)) K) (MvPolynomial (Fin (m + 1)) K)) ∈
          triangularTailLieSubalgebra K (m + 1) m :=
      mem_triangularTailLieSubalgebra_iff.mpr ⟨isTriangular_pderiv K (Fin.last m),
        fun _ hi ↦ MvPolynomial.pderiv_X_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hi))⟩
    rw [← hmap_eq] at hpderiv_mem
    rcases hpderiv_mem with ⟨x, hx, hx_eq⟩
    rw [(show x = 0 from hx), map_zero] at hx_eq
    have h10 := DFunLike.congr_fun hx_eq.symm (MvPolynomial.X (Fin.last m))
    rw [MvPolynomial.pderiv_X_self, zero_apply] at h10
    exact one_ne_zero h10

end DerivedSeriesField

end Derivation

/-! ### 4. Abelian kernel-multiple subalgebras $(\ker D)D$ and triangular inclusions -/

namespace Derivation

open _root_.Derivation

section KerSmulLieSubalgebra
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Any two `D.kerSubalgebra`-multiples `a • D` and `b • D` of a derivation `D` commute in the Lie
algebra of derivations (`⁅a • D, b • D⁆ = 0`). -/
theorem lie_smul_self_of_mem_kerSubalgebra {D : Derivation R B B} {a b : B}
    (ha : a ∈ D.kerSubalgebra) (hb : b ∈ D.kerSubalgebra) :
    ⁅a • D, b • D⁆ = 0 := by
  ext x
  simp only [commutator_apply, zero_apply, smul_apply, smul_eq_mul,
    D.map_mul_of_mem_kerSubalgebra_left ha, D.map_mul_of_mem_kerSubalgebra_left hb]
  ring

/-- The abelian Lie subalgebra $(\ker D)D = \{a D \mid a \in \ker D\}$ of `Derivation R B B`
associated with a derivation `D`. -/
def kerSmulLieSubalgebra (D : Derivation R B B) : LieSubalgebra R (Derivation R B B) where
  carrier := {E : Derivation R B B | ∃ a ∈ D.kerSubalgebra, E = a • D}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, D.kerSubalgebra.add_mem ha hb, (add_smul a b D).symm⟩
  zero_mem' := ⟨0, D.kerSubalgebra.zero_mem, (zero_smul B D).symm⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    refine ⟨r • a, D.kerSubalgebra.smul_mem ha r, ?_⟩
    ext x; simp [Algebra.smul_def, mul_assoc]
  lie_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [lie_smul_self_of_mem_kerSubalgebra ha hb]
    exact ⟨0, D.kerSubalgebra.zero_mem, (zero_smul B D).symm⟩

theorem kerSmulLieSubalgebra_def (D : Derivation R B B) :
    (kerSmulLieSubalgebra D : Set (Derivation R B B)) =
      {E : Derivation R B B | ∃ a ∈ D.kerSubalgebra, E = a • D} := by rfl

@[simp, grind =]
theorem mem_kerSmulLieSubalgebra_iff {D E : Derivation R B B} :
    E ∈ kerSmulLieSubalgebra D ↔ ∃ a ∈ D.kerSubalgebra, E = a • D := by rfl

/-- Every derivation `D` belongs to its own kernel-multiple Lie subalgebra
`D.kerSmulLieSubalgebra`. -/
theorem self_mem_kerSmulLieSubalgebra (D : Derivation R B B) :
    D ∈ kerSmulLieSubalgebra D :=
  ⟨1, D.kerSubalgebra.one_mem, (one_smul B D).symm⟩

/-- For every derivation `D`, `D.kerSmulLieSubalgebra` is an abelian Lie algebra. -/
instance instIsLieAbelianKerSmulLieSubalgebra (D : Derivation R B B) :
    IsLieAbelian (kerSmulLieSubalgebra D) where
  trivial x y := by
    rcases x.2 with ⟨a, ha, hxa⟩
    rcases y.2 with ⟨b, hb, hyb⟩
    apply Subtype.ext
    change ⁅x.1, y.1⁆ = 0
    rw [hxa, hyb]; exact lie_smul_self_of_mem_kerSubalgebra ha hb

/-- Conjugating `D.kerSmulLieSubalgebra` along an `R`-algebra equivalence `e : B ≃ₐ[R] C` yields
`(conjAlgEquivOfEquiv e D).kerSmulLieSubalgebra`. -/
theorem map_conjLieEquiv_kerSmulLieSubalgebra {C : Type*} [CommRing C] [Algebra R C]
    (e : B ≃ₐ[R] C) (D : Derivation R B B) :
    (kerSmulLieSubalgebra D).map (conjLieEquiv e).toLieHom =
      kerSmulLieSubalgebra (conjAlgEquivOfEquiv e D) := by
  ext E
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, conjLieEquiv_apply,
    mem_kerSmulLieSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨e a, ?_, by ext c; simp⟩
    rw [mem_kerSubalgebra_iff, conjAlgEquivOfEquiv_apply, e.symm_apply_apply,
      (D.mem_kerSubalgebra_iff a).mp ha, map_zero]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(e.symm c) • D, ⟨e.symm c, ?_, rfl⟩, by ext x; simp⟩
    rw [mem_kerSubalgebra_iff] at hc ⊢
    rw [conjAlgEquivOfEquiv_apply] at hc
    exact e.injective (hc.trans (map_zero e).symm)

end KerSmulLieSubalgebra

end Derivation

namespace LieSubalgebra

/-- Over a characteristic-zero integral domain `B`, if `D` is a locally nilpotent `R`-derivation of
`B`, then every derivation in `D.kerSmulLieSubalgebra` is locally nilpotent. -/
theorem isLND_kerSmulLieSubalgebra {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
    [CharZero B] [Algebra R B] {D : Derivation R B B} (hD : D.IsLocallyNilpotent) :
    LieSubalgebra.IsLND (Derivation.kerSmulLieSubalgebra D) := by
  rw [LieSubalgebra.isLND_iff]
  rintro E ⟨a, ha, rfl⟩
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_smul, ← Derivation.isLocallyNilpotent_toLinearMap_iff, Derivation.coe_zero_linearMap]
    exact Module.End.isLocallyNilpotent_zero
  · exact (D.smul_isLocallyNilpotent_iff ha0).mpr ⟨ha, hD⟩

end LieSubalgebra

namespace Derivation

open _root_.Derivation

section KerSmulTriangular

private theorem mem_adjoin_lt_of_mul_mem_adjoin_lt {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {n : ℕ} {i : Fin n} {a f : MvPolynomial (Fin n) R} (hf : f ≠ 0)
    (hmul : a * f ∈ Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i})) :
    a ∈ Algebra.adjoin R (MvPolynomial.X '' {j : Fin n | j < i}) := by
  by_cases ha : a = 0
  · exact ha ▸ Subalgebra.zero_mem _
  · have hlead_supp := MvPolynomial.colexLead_mem_support (mul_ne_zero ha hf)
    have hlead_zero : ∀ j : Fin n, i ≤ j → (MvPolynomial.colexLead a ha) j = 0 := by
      intro j hij
      by_contra hj_ne
      have hsum_ne : (MvPolynomial.colexLead a ha + MvPolynomial.colexLead f hf) j ≠ 0 := by
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      rw [← MvPolynomial.colexLead_mul ha hf] at hsum_ne
      exact not_lt_of_ge hij ((MvPolynomial.mem_adjoin_image_X_iff _ _).mp hmul _ hlead_supp j
        (Finsupp.mem_support_iff.mpr hsum_ne))
    rw [MvPolynomial.mem_adjoin_image_X_iff]
    intro d hd j hj
    by_contra hij_not
    have hij : i ≤ j := le_of_not_gt hij_not
    have hdj_ne : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
    rcases MvPolynomial.le_colexLead_of_mem_support ha hd with heq | ⟨k, hk_lt, hk_eq⟩
    · exact hdj_ne (heq ▸ hlead_zero j hij)
    · have hk_lt_i : k < i := by_contra fun hki ↦
        Nat.not_lt_zero _ (hlead_zero k (le_of_not_gt hki) ▸ hk_lt)
      exact hdj_ne ((hk_eq j (lt_of_lt_of_le hk_lt_i hij)).trans (hlead_zero j hij))

private theorem dixmier_mem_kerSubalgebra {K A : Type*} [Field K] [CharZero K] [CommRing A]
    [Algebra K A] {D : Derivation K A A} {x f : A} (hx : D x = f) (hf : f ∈ D.kerSubalgebra)
    (y : A) {M : ℕ} (hy : (⇑D)^[M + 1] y = 0) :
    (∑ k ∈ Finset.range (M + 1),
      ((-1 : K) ^ k / (Nat.factorial k : K)) • (f ^ (M - k) * x ^ k * (⇑D)^[k] y)) ∈
        D.kerSubalgebra := by
  let term : ℕ → A := fun k ↦
    ((-1 : K) ^ k / (Nat.factorial k : K)) • (f ^ (M - k) * x ^ k * (⇑D)^[k] y)
  let rem : ℕ → A := fun k ↦
    ((-1 : K) ^ k / (Nat.factorial k : K)) • (f ^ (M - k) * x ^ k * (⇑D)^[k + 1] y)
  have hstep : ∀ m < M, D (term (m + 1)) = rem (m + 1) - rem m := by
    intro m hm
    have hsub_m : M - (m + 1) + 1 = M - m := by omega
    have hf_pow : f ^ (M - (m + 1)) ∈ D.kerSubalgebra := Subalgebra.pow_mem _ hf _
    have hDx_pow : D (x ^ (m + 1)) = ((m + 1 : ℕ) : K) • (x ^ m * f) := by
      rw [D.leibniz_pow, Nat.add_sub_cancel, hx, smul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
    have hD_prod :
        D (f ^ (M - (m + 1)) * x ^ (m + 1) * (⇑D)^[m + 1] y) =
          f ^ (M - (m + 1)) * x ^ (m + 1) * (⇑D)^[m + 2] y +
            ((m + 1 : ℕ) : K) • (f ^ (M - m) * x ^ m * (⇑D)^[m + 1] y) := by
      rw [mul_assoc, D.map_mul_of_mem_kerSubalgebra_left hf_pow, D.leibniz, smul_eq_mul,
        smul_eq_mul, Function.iterate_succ_apply' (⇑D) (m + 1) y, hDx_pow, mul_add, ← mul_assoc,
        mul_smul_comm, mul_smul_comm]
      congr 2
      calc
        f ^ (M - (m + 1)) * ((⇑D)^[m + 1] y * (x ^ m * f))
          = (f ^ (M - (m + 1)) * f) * x ^ m * (⇑D)^[m + 1] y := by ring
        _ = f ^ (M - m) * x ^ m * (⇑D)^[m + 1] y := by rw [← pow_succ, hsub_m]
    have hscalar :
        ((-1 : K) ^ (m + 1) / (Nat.factorial (m + 1) : K)) * ((m + 1 : ℕ) : K) =
          -((-1 : K) ^ m / (Nat.factorial m : K)) := by
      have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_neg, mul_one, neg_div, neg_mul,
        div_mul_eq_mul_div, mul_comm ((-1 : K) ^ m), mul_div_mul_left _ _ hm1_ne]
    dsimp only [term, rem]
    rw [Derivation.map_smul, hD_prod, smul_add, smul_smul, hscalar, neg_smul, sub_eq_add_neg]
  have htele : ∀ r ≤ M, D (∑ k ∈ Finset.range (r + 1), term k) = rem r := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Finset.sum_range_one]
      dsimp only [term, rem]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Nat.sub_zero,
        mul_one, Function.iterate_zero, id_eq]
      exact D.map_mul_of_mem_kerSubalgebra_left (Subalgebra.pow_mem _ hf M) y
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, map_add, ih (Nat.le_of_succ_le hr),
        hstep r (Nat.lt_of_succ_le hr), add_sub_cancel]
  rw [mem_kerSubalgebra_iff]
  change D (∑ k ∈ Finset.range (M + 1), term k) = 0
  rw [htele M le_rfl]; dsimp only [rem]; rw [hy, mul_zero, smul_zero]

section FieldCharZero
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Over a characteristic-zero field `K`, for any nonzero locally nilpotent derivation `D` on
`K[X_0, ..., X_n]` satisfying
`kerSmulLieSubalgebra D ≤ Derivation.triangularLieSubalgebra K (Fin (n + 1))`, `D.kerSubalgebra`
equals `K[X_0, ..., X_{n-1}]` and `D = f • MvPolynomial.pderiv (Fin.last n)` for some nonzero
`f ∈ K[X_0, ..., X_{n-1}]`. -/
theorem kerSubalgebra_eq_and_exists_smul_pderiv_last
    {D : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hD : D.IsLocallyNilpotent) (hne : D ≠ 0)
    (hle : kerSmulLieSubalgebra D ≤ triangularLieSubalgebra K (Fin (n + 1))) :
    D.kerSubalgebra =
        Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < Fin.last n}) ∧
      ∃ f ∈ (Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < Fin.last n}) :
          Subalgebra K (MvPolynomial (Fin (n + 1)) K)),
        f ≠ 0 ∧ D = f • MvPolynomial.pderiv (Fin.last n) := by
  classical
  have hD_tri : D.IsTriangular :=
    mem_triangularLieSubalgebra_iff.mp (hle (self_mem_kerSmulLieSubalgebra D))
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun i : Fin (n + 1) ↦ D (MvPolynomial.X i) ≠ 0
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    refine hne (eq_sum_smul_pderiv D ▸ Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi0 : D (MvPolynomial.X i) = 0 := by_contra fun hne_i ↦
      Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
    rw [hi0, zero_smul]
  let i : Fin (n + 1) := S.min' hS_ne
  let f : MvPolynomial (Fin (n + 1)) K := D (MvPolynomial.X i)
  have hf_ne : f ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hf_mem : f ∈ Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < i}) :=
    (D.isTriangular_iff).mp hD_tri i
  have hvan_lt : ∀ j : Fin (n + 1), j < i → D (MvPolynomial.X j) = 0 := fun j hji ↦
    by_contra fun hj_ne ↦
      not_le_of_gt hji (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  have hadj_le_ker :
      Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < i}) ≤ D.kerSubalgebra :=
    Algebra.adjoin_le fun _ ⟨j, hj, hX⟩ ↦ hX ▸ (D.mem_kerSubalgebra_iff _).mpr (hvan_lt j hj)
  have hker_le_adj :
      D.kerSubalgebra ≤ Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < i}) := by
    intro a ha
    have haD_mem := hle (mem_kerSmulLieSubalgebra_iff.mpr ⟨a, ha, rfl⟩)
    have haf : a * f ∈ Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < i}) := by
      have htri := ((a • D).isTriangular_iff).mp (mem_triangularLieSubalgebra_iff.mp haD_mem) i
      rwa [smul_apply, smul_eq_mul] at htri
    exact mem_adjoin_lt_of_mul_mem_adjoin_lt hf_ne haf
  have hker_eq := le_antisymm hker_le_adj hadj_le_ker
  have hi_last : i = Fin.last n := by
    by_contra hi_ne
    have hi_lt : (i : ℕ) < n := Fin.lt_def.mp (Fin.lt_last_iff_ne_last.mpr hi_ne)
    let j₁ : Fin (n + 1) := ⟨(i : ℕ) + 1, Nat.add_lt_add_right hi_lt 1⟩
    have hij₁ : i < j₁ := Fin.lt_def.mpr (Nat.lt_succ_self _)
    obtain ⟨M, hM0⟩ := (D.isLocallyNilpotent_iff.mp hD) (MvPolynomial.X j₁)
    have hM : (⇑D)^[M + 1] (MvPolynomial.X j₁) = 0 := by
      rw [Function.iterate_succ_apply', hM0, map_zero]
    let term : ℕ → MvPolynomial (Fin (n + 1)) K := fun k ↦
      ((-1 : K) ^ k / (Nat.factorial k : K)) •
        (f ^ (M - k) * MvPolynomial.X i ^ k * (⇑D)^[k] (MvPolynomial.X j₁))
    let P : MvPolynomial (Fin (n + 1)) K := ∑ k ∈ Finset.range (M + 1), term k
    have hP_ker : P ∈ D.kerSubalgebra :=
      dixmier_mem_kerSubalgebra rfl (hadj_le_ker hf_mem) (MvPolynomial.X j₁) hM
    have hset_ij₁ : ({j : Fin (n + 1) | j < i} : Set (Fin (n + 1))) ⊆
        {j : Fin (n + 1) | j < j₁} := fun _ hj ↦ lt_trans hj hij₁
    have hsub_ij₁ :
        (Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < i}) :
          Subalgebra K (MvPolynomial (Fin (n + 1)) K)) ≤
          Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < j₁}) :=
      Algebra.adjoin_mono (Set.image_mono hset_ij₁)
    have hset_compl : ({j : Fin (n + 1) | j < j₁} : Set (Fin (n + 1))) ⊆
        ({j₁}ᶜ : Set (Fin (n + 1))) := fun _ hj hjeq ↦ lt_irrefl j₁ (hjeq ▸ hj)
    have hsub_compl :
        Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < j₁}) ≤
          (MvPolynomial.pderiv j₁ :
            Derivation K (MvPolynomial (Fin (n + 1)) K)
              (MvPolynomial (Fin (n + 1)) K)).kerSubalgebra := by
      rw [MvPolynomial.kerSubalgebra_pderiv]
      exact Algebra.adjoin_mono (Set.image_mono hset_compl)
    have hpderiv_P_zero : MvPolynomial.pderiv j₁ P = 0 :=
      (mem_kerSubalgebra_iff _ P).mp (hsub_compl (hsub_ij₁ (hker_eq ▸ hP_ker)))
    have hiter_mem : ∀ m : ℕ,
        (⇑D)^[m + 1] (MvPolynomial.X j₁) ∈
          Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < j₁}) := fun m ↦ by
      induction m with
      | zero => exact (D.isTriangular_iff).mp hD_tri j₁
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact IsTriangular.mapsTo_adjoin_lt hD_tri j₁ ih
    have hpderiv_succ_zero : ∀ m : ℕ, MvPolynomial.pderiv j₁ (term (m + 1)) = 0 := fun m ↦ by
      refine (mem_kerSubalgebra_iff _ _).mp (hsub_compl ?_)
      dsimp only [term]
      exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (hsub_ij₁ hf_mem) _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem MvPolynomial.X hij₁)) _))
        (hiter_mem m)) _
    have hpderiv_zero_term : MvPolynomial.pderiv j₁ (term 0) = f ^ M := by
      dsimp only [term]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Nat.sub_zero,
        mul_one, Function.iterate_zero, id_eq]
      rw [(MvPolynomial.pderiv j₁).map_mul_of_mem_kerSubalgebra_left
          (hsub_compl (hsub_ij₁ (Subalgebra.pow_mem _ hf_mem M))),
        MvPolynomial.pderiv_X_self, mul_one]
    have hpderiv_P_eq : MvPolynomial.pderiv j₁ P = f ^ M := by
      dsimp only [P]
      rw [Finset.sum_range_succ', map_add, map_sum,
        Finset.sum_eq_zero fun m _ ↦ hpderiv_succ_zero m, zero_add, hpderiv_zero_term]
    exact pow_ne_zero M hf_ne (hpderiv_P_eq.symm.trans hpderiv_P_zero)
  refine ⟨hi_last ▸ hker_eq, f, hi_last ▸ hf_mem, hf_ne, ?_⟩
  conv_lhs => rw [eq_sum_smul_pderiv D]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [← hi_last]
  · intro j _ hj_ne; rw [hvan_lt j (hi_last.symm ▸ Fin.lt_last_iff_ne_last.mpr hj_ne), zero_smul]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ (Fin.last n)))

/-- Over a characteristic-zero field `K`, for any locally nilpotent derivation `D` on
`K[X_0, ..., X_n]`, the abelian Lie subalgebra `D.kerSmulLieSubalgebra` lies inside
`Derivation.triangularLieSubalgebra K (Fin (n + 1))` if and only if
`D = f • MvPolynomial.pderiv (Fin.last n)` for some `f ∈ K[X_0, ..., X_{n-1}]`. -/
theorem kerSmulLieSubalgebra_le_triangular_iff
    {D : Derivation K (MvPolynomial (Fin (n + 1)) K) (MvPolynomial (Fin (n + 1)) K)}
    (hD : D.IsLocallyNilpotent) :
    kerSmulLieSubalgebra D ≤ triangularLieSubalgebra K (Fin (n + 1)) ↔
      ∃ f ∈ (Algebra.adjoin K (MvPolynomial.X '' {j : Fin (n + 1) | j < Fin.last n}) :
          Subalgebra K (MvPolynomial (Fin (n + 1)) K)),
        D = f • MvPolynomial.pderiv (Fin.last n) := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · by_cases hne : D = 0
    · exact hne ▸ ⟨0, Subalgebra.zero_mem _, (zero_smul _ _).symm⟩
    · obtain ⟨_, f, hf_mem, _, hDf⟩ := kerSubalgebra_eq_and_exists_smul_pderiv_last hD hne hle
      exact ⟨f, hf_mem, hDf⟩
  · rintro ⟨f, _, rfl⟩ E hE
    have hE_lnp : E.IsLocallyNilpotent :=
      (LieSubalgebra.isLND_iff _).mp (LieSubalgebra.isLND_kerSmulLieSubalgebra hD) E hE
    rcases mem_kerSmulLieSubalgebra_iff.mp hE with ⟨a, _, rfl⟩
    rw [smul_smul]
    by_cases hag : a * f = 0
    · rw [hag, zero_smul]; exact (triangularLieSubalgebra K (Fin (n + 1))).zero_mem
    · rw [smul_smul] at hE_lnp
      have haf_ker := (((MvPolynomial.pderiv (Fin.last n)).smul_isLocallyNilpotent_iff hag).mp
        hE_lnp).1
      rw [MvPolynomial.kerSubalgebra_pderiv] at haf_ker
      have hset_eq : ({Fin.last n}ᶜ : Set (Fin (n + 1))) =
          {j : Fin (n + 1) | j < Fin.last n} := by ext j; simp [Fin.lt_last_iff_ne_last]
      rw [hset_eq] at haf_ker
      rw [mem_triangularLieSubalgebra_iff, isTriangular_iff]
      intro j
      by_cases hj : j = Fin.last n
      · subst hj; rw [smul_apply, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]; exact haf_ker
      · rw [smul_apply, MvPolynomial.pderiv_X_of_ne hj, smul_zero]; exact Subalgebra.zero_mem _

end FieldCharZero

end KerSmulTriangular

end Derivation

end Papers.arxiv_2002_02745
