module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian
public import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Grassmann Algebras, Supermatrices, and Parametric Yang--Baxter Maps

This module formalizes Section 2 of P. Adamopoulou,
S. Konstantinou-Rizos, and G. Papamikos, "Integrable extensions of Adler's map via Grassmann
algebras" (`arXiv:2012.15121v1`).

## Main declarations

- `Papers.arxiv_2012_15121.grassmannGrading`, `Papers.arxiv_2012_15121.GrassmannEven`,
  `Papers.arxiv_2012_15121.GrassmannOdd`, `Papers.arxiv_2012_15121.grassmannTheta`:
  the Grassmann algebra `\Gamma(n)` over a field of characteristic zero, its `\mathbb{Z}_2`-grading
  into bosonic (`\Gamma(n)_0`) and fermionic (`\Gamma(n)_1`) subspaces, ordered exterior-product
  expansion `\eqref{eq:graselem}`, and canonical anticommuting generators
  `\theta_1, \dots, \theta_n`.
- `Papers.arxiv_2012_15121.grassmannTheta_anticomm`,
  `Papers.arxiv_2012_15121.grassmannTheta_sq`,
  `Papers.arxiv_2012_15121.isUnit_sub_grassmannOddMul_iff`: generator anticommutation relations
  and invertibility of nilpotent shifts in `\Gamma(n)_0`.
- `Papers.arxiv_2012_15121.GrassmannBlockMatrix`,
  `Papers.arxiv_2012_15121.grassmannSupertrace`,
  `Papers.arxiv_2012_15121.grassmannSuperdet`,
  `Papers.arxiv_2012_15121.grassmannSuperdet_eq_dual_schur`,
  `Papers.arxiv_2012_15121.grassmannSuperdet_dual_schur_counterexample`: supertrace and
  superdeterminant (Berezinian) for block supermatrices over `\Gamma(n)`, the sharp dual Schur
  complement formula, and a counterexample to the paper's reciprocal dual Schur formula.
- `Papers.arxiv_2012_15121.GrassmannPhaseSpace`, `Papers.arxiv_2012_15121.GrassmannState12`,
  `Papers.arxiv_2012_15121.grassmannState12Equiv`: phase spaces `V_n^{k,l}` and `V_n^{1,2}`.
- `Papers.arxiv_2012_15121.swap12`, `Papers.arxiv_2012_15121.map12`,
  `Papers.arxiv_2012_15121.map23`, `Papers.arxiv_2012_15121.map13`,
  `Papers.arxiv_2012_15121.IsParametricYangBaxterOn`: the parametric set-theoretic Yang--Baxter
  equation.
- `Papers.arxiv_2012_15121.IsLaxRefactorizationOn`,
  `Papers.arxiv_2012_15121.supertrace_mul_invariant_of_lax`,
  `Papers.arxiv_2012_15121.IsInvariantOn`, `Papers.arxiv_2012_15121.IsAntiInvariantOn`:
  matrix refactorization problems, supertrace generating invariants, and anti-invariants.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 2):
  - `\eqref{eq:defrelat}`, `\eqref{eq:graselem}`: `grassmannGrading`, `grassmannTheta`,
    `grassmannTheta_anticomm`, `grassmannTheta_sq`, `grassmann_eq_even_add_odd`,
    `grassmann_ordered_basis_expansion`.
  - Superdeterminant and supertrace formulas: `grassmannSupertrace`, `grassmannSuperdet`,
    `grassmannSuperdet_eq_dual_schur`, `grassmannSuperdet_dual_schur_counterexample`.
  - `\eqref{SYB_eq1}`, `\eqref{Vn}`: `GrassmannPhaseSpace`, `swap12`, `map12`, `map23`, `map13`,
    `IsParametricYangBaxterOn`.
  - `\eqref{eqLax}`: `IsLaxRefactorizationOn`, `supertrace_mul_invariant_of_lax`,
    `IsInvariantOn`, `IsAntiInvariantOn`, `IsAntiInvariantOn.mul`, `IsAntiInvariantOn.sq`.

## Formalization Notes

- Section 2 (`main.tex`, lines 135--137 of `arXiv:2012.15121v1`):
  the displayed identity `\sdet(M) = \det(P - \Pi L^{-1} \Lambda) \det(L^{-1}) =`
  `\det(P^{-1}) \det(L - \Lambda P^{-1} \Pi)` has an inverted right-hand side; the true dual
  Schur formula is `\det(P) \det(L - \Lambda P^{-1} \Pi)^{-1}`. Formalized in sharp corrected form
  in `grassmannSuperdet_eq_dual_schur` with counterexample
  `grassmannSuperdet_dual_schur_counterexample`.
-/

public section

namespace Papers.arxiv_2012_15121

open PaperLib

/-! ### Grassmann algebra `\Gamma(n)` and its `\mathbb{Z}_2`-gradation -/

section GrassmannAlgebra

/-- The canonical `\mathbb{Z}_2`-grading `\Gamma(n) = \Gamma(n)_0 \oplus \Gamma(n)_1` on the
exterior algebra `\Gamma(n) = \bigwedge(F^n)`. -/
abbrev grassmannGrading (F : Type*) [CommRing F] (n : ℕ) :
    ZMod 2 → Submodule F (ExteriorAlgebra F (Fin n → F)) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm F (Fin n → F))

/-- The bosonic (even) subalgebra `\Gamma(n)_0` of the Grassmann algebra `\Gamma(n)`. -/
abbrev GrassmannEven (F : Type*) [CommRing F] (n : ℕ) : Type _ :=
  ↥(grassmannGrading F n 0)

/-- The fermionic (odd) submodule `\Gamma(n)_1` of the Grassmann algebra `\Gamma(n)`. -/
abbrev GrassmannOdd (F : Type*) [CommRing F] (n : ℕ) : Type _ :=
  ↥(grassmannGrading F n 1)

/-- The `i`-th canonical Grassmann generator `\theta_i \in \Gamma(n)_1`. -/
def grassmannTheta (F : Type*) [CommRing F] {n : ℕ} (i : Fin n) : GrassmannOdd F n :=
  ⟨ExteriorAlgebra.ι F (Pi.single i 1), CliffordAlgebra.ι_mem_evenOdd_one _ _⟩

/-- Definitional unfolding of `grassmannTheta`. -/
theorem grassmannTheta_def (F : Type*) [CommRing F] {n : ℕ} (i : Fin n) :
    (grassmannTheta F i : ExteriorAlgebra F (Fin n → F)) =
      ExteriorAlgebra.ι F (Pi.single i 1) := by
  rw [grassmannTheta]

/-- Ordered product `\theta_{i_1} \cdots \theta_{i_s}` for an increasing index subset
`s \subseteq \mathrm{Fin}\, n`. -/
def grassmannThetaProd (F : Type*) [CommRing F] {n : ℕ} (s : Finset (Fin n)) :
    ExteriorAlgebra F (Fin n → F) :=
  ((s.sort (· ≤ ·)).map fun i ↦ (grassmannTheta F i : ExteriorAlgebra F (Fin n → F))).prod

/-- Definitional unfolding of `grassmannThetaProd`. -/
theorem grassmannThetaProd_def (F : Type*) [CommRing F] {n : ℕ} (s : Finset (Fin n)) :
    grassmannThetaProd F s =
      ((s.sort (· ≤ ·)).map fun i ↦ (grassmannTheta F i : ExteriorAlgebra F (Fin n → F))).prod := by
  rw [grassmannThetaProd]

private theorem iotaMulti_eq_grassmannThetaProd {F : Type*} [CommRing F] {n : ℕ}
    (s : Finset (Fin n)) :
    ExteriorAlgebra.ιMulti F s.card
        (fun j : Fin s.card ↦
          Pi.basisFun F (Fin n)
            (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : s.card = s.card))
              j)) =
      grassmannThetaProd F s := by
  rw [ExteriorAlgebra.ιMulti_apply, grassmannThetaProd_def]
  have hlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort (· ≤ ·)
  have hlist :
      (List.ofFn fun j : Fin s.card ↦
          ExteriorAlgebra.ι F
            (Pi.basisFun F (Fin n)
              (Set.powersetCard.ofFinEmbEquiv.symm
                (Set.powersetCard.ofCard (rfl : s.card = s.card)) j))) =
        (s.sort (· ≤ ·)).map fun i ↦
          (grassmannTheta F i : ExteriorAlgebra F (Fin n → F)) := by
    apply List.ext_get (by simp [hlen])
    intro k hk₁ hk₂
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, Pi.basisFun_apply,
      grassmannTheta_def]
    congr 2
  rw [hlist]

/-- Every element of `\Gamma(n)` expands uniquely as a linear combination of ordered monomials
`\theta_{i_1} \cdots \theta_{i_s}` (`\eqref{eq:graselem}`). -/
theorem grassmann_ordered_basis_expansion {F : Type*} [CommRing F] {n : ℕ}
    (f : ExteriorAlgebra F (Fin n → F)) :
    ∃ c : Finset (Fin n) → F,
      f = ∑ s : Finset (Fin n), c s • grassmannThetaProd F s := by
  let b := (Pi.basisFun F (Fin n)).ExteriorAlgebra
  refine ⟨fun s ↦ b.repr f s, ?_⟩
  conv_lhs => rw [← b.sum_repr f]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  dsimp only [b]
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun F (Fin n)) (rfl : s.card = s.card),
    ExteriorAlgebra.ιMulti_family]
  exact iotaMulti_eq_grassmannThetaProd s

/-- Every element `f \in \Gamma(n)` decomposes uniquely as `f = f_0 + f_1` with
`f_0 \in \Gamma(n)_0` and `f_1 \in \Gamma(n)_1`. -/
theorem grassmann_eq_even_add_odd {F : Type*} [CommRing F] {n : ℕ}
    (f : ExteriorAlgebra F (Fin n → F)) :
    ∃! p : GrassmannEven F n × GrassmannOdd F n,
      f = (p.1 : ExteriorAlgebra F (Fin n → F)) + p.2 := by
  refine ⟨⟨Superalgebra.evenProj (grassmannGrading F n) f,
      ⟨Superalgebra.proj (grassmannGrading F n) 1 f,
        Superalgebra.proj_mem (grassmannGrading F n) 1 f⟩⟩, ?_, ?_⟩
  · exact (Superalgebra.proj_zero_add_proj_one (grassmannGrading F n) f).symm
  · rintro ⟨a, b⟩ h
    have hproj0 := congrArg (Superalgebra.proj (grassmannGrading F n) 0) h
    have hproj1 := congrArg (Superalgebra.proj (grassmannGrading F n) 1) h
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [map_add, Superalgebra.proj_of_mem_same _ a.2, Superalgebra.proj_of_mem_same _ b.2,
      Superalgebra.proj_of_mem_ne _ b.2 h10, Superalgebra.proj_of_mem_ne _ a.2 h01,
      add_zero, zero_add] at hproj0 hproj1
    ext <;> [exact hproj0.symm; exact hproj1.symm]

/-- Any two odd elements of `\Gamma(n)` anticommute in the ambient Grassmann algebra. -/
theorem grassmannOdd_anticomm {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    (χ : ExteriorAlgebra F (Fin n → F)) * (ψ : ExteriorAlgebra F (Fin n → F)) =
      -((ψ : ExteriorAlgebra F (Fin n → F)) * (χ : ExteriorAlgebra F (Fin n → F))) :=
  Superalgebra.odd_mul_odd_comm χ.2 ψ.2

/-- The canonical Grassmann generators satisfy `\theta_i \theta_j + \theta_j \theta_i = 0`. -/
theorem grassmannTheta_anticomm (F : Type*) [CommRing F] {n : ℕ} (i j : Fin n) :
    (grassmannTheta F i : ExteriorAlgebra F (Fin n → F)) * grassmannTheta F j +
      (grassmannTheta F j : ExteriorAlgebra F (Fin n → F)) * grassmannTheta F i = 0 := by
  rw [grassmannOdd_anticomm (grassmannTheta F i) (grassmannTheta F j), neg_add_cancel]

/-- Every canonical Grassmann generator satisfies `\theta_i^2 = 0`. -/
@[simp]
theorem grassmannTheta_sq (F : Type*) [CommRing F] {n : ℕ} (i : Fin n) :
    (grassmannTheta F i : ExteriorAlgebra F (Fin n → F)) ^ 2 = 0 := by
  rw [sq, grassmannTheta_def]
  exact ExteriorAlgebra.ι_sq_zero _

/-- Even elements of `\Gamma(n)` commute with every element of `\Gamma(n)`. -/
theorem grassmannEven_comm {F : Type*} [CommRing F] {n : ℕ} (a : GrassmannEven F n)
    (z : ExteriorAlgebra F (Fin n → F)) :
    (a : ExteriorAlgebra F (Fin n → F)) * z = z * (a : ExteriorAlgebra F (Fin n → F)) :=
  (Superalgebra.commute_of_mem_zero a.2 z).eq

/-- Over a field of characteristic zero, every odd element satisfies `\chi^2 = 0`. -/
@[simp]
theorem grassmannOdd_sq {F : Type*} [Field F] [CharZero F] {n : ℕ} (χ : GrassmannOdd F n) :
    (χ : ExteriorAlgebra F (Fin n → F)) ^ 2 = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact Superalgebra.sq_eq_zero_of_mem_one χ.2

/-- Over a field of characteristic zero, every odd element satisfies `\chi * \chi = 0`. -/
@[simp]
theorem grassmannOdd_mul_self {F : Type*} [Field F] [CharZero F] {n : ℕ} (χ : GrassmannOdd F n) :
    (χ : ExteriorAlgebra F (Fin n → F)) * χ = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact Superalgebra.mul_self_eq_zero_of_mem_one χ.2

/-- The product of two odd elements in `\Gamma(n)` lies in the even subalgebra `\Gamma(n)_0`. -/
def grassmannOddMul {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    GrassmannEven F n :=
  ⟨(χ : ExteriorAlgebra F (Fin n → F)) * ψ, Superalgebra.odd_mul_odd_mem_zero χ.2 ψ.2⟩

/-- Definitional unfolding of `grassmannOddMul`. -/
theorem grassmannOddMul_def {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    (grassmannOddMul χ ψ : ExteriorAlgebra F (Fin n → F)) =
      (χ : ExteriorAlgebra F (Fin n → F)) * ψ := by
  rw [grassmannOddMul]

/-- Over a field of characteristic zero, the product of two odd elements squares to zero in
`\Gamma(n)_0`. -/
@[simp]
theorem grassmannOddMul_sq {F : Type*} [Field F] [CharZero F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    grassmannOddMul χ ψ ^ 2 = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  exact Subtype.ext (Superalgebra.mul_odd_sq_eq_zero χ.2 ψ.2)

/-- Anticommutation of `grassmannOddMul`: `\chi \psi = -(\psi \chi)` in `\Gamma(n)_0`. -/
theorem grassmannOddMul_comm {F : Type*} [CommRing F] {n : ℕ} (χ ψ : GrassmannOdd F n) :
    grassmannOddMul χ ψ = -grassmannOddMul ψ χ :=
  Subtype.ext (grassmannOdd_anticomm χ ψ)

/-- Vanishing of self-product `grassmannOddMul \chi \chi = 0` over characteristic zero. -/
@[simp]
theorem grassmannOddMul_self {F : Type*} [Field F] [CharZero F] {n : ℕ} (χ : GrassmannOdd F n) :
    grassmannOddMul χ χ = 0 :=
  Subtype.ext (grassmannOdd_mul_self χ)

/-- Generic nilpotent shift inverse in a commutative ring: if `u` is a unit and `N ^ 3 = 0`, then
`u - N` is a unit with inverse `u^{-1} + u^{-2} N + u^{-3} N^2`. -/
theorem isUnit_sub_of_pow_three_eq_zero {R : Type*} [CommRing R] {u N : R}
    (hu : IsUnit u) (hN : N ^ 3 = 0) :
    IsUnit (u - N) ∧
      Ring.inverse (u - N) =
        Ring.inverse u + Ring.inverse u ^ 2 * N + Ring.inverse u ^ 3 * N ^ 2 := by
  rcases hu with ⟨v, rfl⟩
  have hr : ((v : R) - N) * (v.inv + v.inv ^ 2 * N + v.inv ^ 3 * N ^ 2) = 1 := by
    calc ((v : R) - N) * (v.inv + v.inv ^ 2 * N + v.inv ^ 3 * N ^ 2)
        = ((v : R) * v.inv) * (1 + v.inv * N + v.inv ^ 2 * N ^ 2) -
            v.inv * N - v.inv ^ 2 * N ^ 2 - v.inv ^ 3 * N ^ 3 := by ring
      _ = 1 := by rw [v.val_inv, hN]; ring
  let w : Rˣ :=
    ⟨(v : R) - N, v.inv + v.inv ^ 2 * N + v.inv ^ 3 * N ^ 2, hr, (mul_comm _ _).trans hr⟩
  have hw : IsUnit ((v : R) - N) := ⟨w, rfl⟩
  refine ⟨hw, ?_⟩
  rw [Ring.inverse_unit v, show (v : R) - N = (w : R) from rfl, Ring.inverse_unit w]
  rfl

/-- Square-zero shift inverse in a commutative ring: if `u` is a unit and `N ^ 2 = 0`, then
`u - N` is a unit with inverse `u^{-1} + u^{-2} N`. -/
theorem isUnit_sub_of_sq_eq_zero {R : Type*} [CommRing R] {u N : R}
    (hu : IsUnit u) (hN : N ^ 2 = 0) :
    IsUnit (u - N) ∧ Ring.inverse (u - N) = Ring.inverse u + Ring.inverse u ^ 2 * N := by
  have h3 : N ^ 3 = 0 := by rw [pow_succ, hN, zero_mul]
  obtain ⟨hu', hinv⟩ := isUnit_sub_of_pow_three_eq_zero hu h3
  refine ⟨hu', ?_⟩
  rw [hinv, hN, mul_zero, add_zero]

/-- Over a field of characteristic zero, if `s \in \Gamma(n)_0` is invertible, then
`s - \chi \psi` is invertible in `\Gamma(n)_0`. -/
theorem isUnit_sub_grassmannOddMul {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {s : GrassmannEven F n} (hs : IsUnit s) (χ ψ : GrassmannOdd F n) :
    IsUnit (s - grassmannOddMul χ ψ) :=
  (isUnit_sub_of_sq_eq_zero hs (grassmannOddMul_sq χ ψ)).1

/-- `s - \chi \psi` is invertible in `\Gamma(n)_0` if and only if `s` is invertible. -/
theorem isUnit_sub_grassmannOddMul_iff {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {s : GrassmannEven F n} (χ ψ : GrassmannOdd F n) :
    IsUnit (s - grassmannOddMul χ ψ) ↔ IsUnit s := by
  constructor
  · intro hsub
    have hsq : (-grassmannOddMul χ ψ) ^ 2 = 0 := by rw [neg_sq]; exact grassmannOddMul_sq χ ψ
    simpa [sub_eq_add_neg] using (isUnit_sub_of_sq_eq_zero hsub hsq).1
  · exact fun hs ↦ isUnit_sub_grassmannOddMul hs χ ψ

/-- Explicit inverse formula `(s - \chi \psi)^{-1} = s^{-1} + s^{-2} \chi \psi` for an invertible
even element `s \in \Gamma(n)_0`. -/
theorem inv_sub_grassmannOddMul {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {s : GrassmannEven F n} (hs : IsUnit s) (χ ψ : GrassmannOdd F n) :
    (isUnit_sub_grassmannOddMul hs χ ψ).unit.inv =
      hs.unit.inv + hs.unit.inv ^ 2 * grassmannOddMul χ ψ := by
  have h := (isUnit_sub_of_sq_eq_zero hs (grassmannOddMul_sq χ ψ)).2
  have hsub :
      s - grassmannOddMul χ ψ =
        ((isUnit_sub_grassmannOddMul hs χ ψ).unit : GrassmannEven F n) :=
    (isUnit_sub_grassmannOddMul hs χ ψ).unit_spec.symm
  have hs' : s = (hs.unit : GrassmannEven F n) := hs.unit_spec.symm
  rw [hsub, Ring.inverse_unit] at h
  conv_rhs at h => rw [hs', Ring.inverse_unit]
  exact h

end GrassmannAlgebra

/-! ### Supertrace and superdeterminant of Grassmann block supermatrices -/

section Supermatrices

/-- Block supermatrix `M = \begin{pmatrix} P & \Pi \\ \Lambda & L \end{pmatrix}` with even
diagonal blocks `P, L` in `\Gamma(n)_0` and odd off-diagonal blocks `\Pi, \Lambda` in
`\Gamma(n)_1`. -/
abbrev GrassmannBlockMatrix (F : Type*) [CommRing F] (n p q : ℕ) : Type _ :=
  Superalgebra.EvenSupermatrix (grassmannGrading F n) (Fin p) (Fin q)

/-- The supertrace `\mathrm{str}(M) = \mathrm{tr}(P) - \mathrm{tr}(L) \in \Gamma(n)_0`. -/
def grassmannSupertrace {F : Type*} [CommRing F] {n p q : ℕ}
    (M : GrassmannBlockMatrix F n p q) : GrassmannEven F n :=
  M.supertrace

/-- Definitional unfolding of `grassmannSupertrace`. -/
theorem grassmannSupertrace_def {F : Type*} [CommRing F] {n p q : ℕ}
    (M : GrassmannBlockMatrix F n p q) :
    grassmannSupertrace M = M.P.trace - M.S.trace := by
  rw [grassmannSupertrace, Superalgebra.EvenSupermatrix.supertrace_def]

/-- Supertrace commutes on products of even Grassmann block supermatrices. -/
theorem grassmannSupertrace_mul_comm {F : Type*} [CommRing F] {n p q : ℕ}
    (M₁ M₂ : GrassmannBlockMatrix F n p q) :
    grassmannSupertrace (M₁ * M₂) = grassmannSupertrace (M₂ * M₁) := by
  rw [grassmannSupertrace, grassmannSupertrace]
  exact Superalgebra.EvenSupermatrix.supertrace_mul_comm M₁ M₂

/-- The superdeterminant `\mathrm{sdet}(M) = \det(P - \Pi L^{-1} \Lambda) \det(L^{-1})` in
`\Gamma(n)_0`. -/
noncomputable def grassmannSuperdet {F : Type*} [CommRing F] {n p q : ℕ}
    (M : GrassmannBlockMatrix F n p q) : GrassmannEven F n :=
  M.berezinian

/-- Definitional unfolding of `grassmannSuperdet`. -/
theorem grassmannSuperdet_def {F : Type*} [CommRing F] {n p q : ℕ}
    (M : GrassmannBlockMatrix F n p q) :
    grassmannSuperdet M =
      (M.P - Superalgebra.oddMulOdd (Superalgebra.evenOddMulRight M.Q M.S⁻¹) M.R).det *
        Ring.inverse M.S.det := by
  rw [grassmannSuperdet, Superalgebra.EvenSupermatrix.berezinian_def]

/-- Sharp dual Schur complement formula for the superdeterminant: when `P` and `L` are invertible,
`\mathrm{sdet}(M) = \det(P) \det(L - \Lambda P^{-1} \Pi)^{-1}` (correcting the inverted right-hand
side `\det(P^{-1}) \det(L - \Lambda P^{-1} \Pi)` stated in Section 2 of `arXiv:2012.15121v1`). -/
theorem grassmannSuperdet_eq_dual_schur {F : Type*} [Field F] [CharZero F] {n p q : ℕ}
    (M : GrassmannBlockMatrix F n p q) (hP : IsUnit M.P) (hL : IsUnit M.S) :
    grassmannSuperdet M =
      M.P.det * Ring.inverse
        (M.S - Superalgebra.oddMulOdd M.R (Superalgebra.evenOddMulLeft M.P⁻¹ M.Q)).det := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  rw [grassmannSuperdet]
  exact M.berezinian_eq_det_mul_inverse_schur hP hL

/-- Explicit counterexample to the Section 2 dual Schur formula
`\det(P^{-1}) \det(L - \Lambda P^{-1} \Pi)` from `arXiv:2012.15121v1`: for the `(1 \mid 1)`
block-diagonal supermatrix `M = \mathrm{diag}(2, 3)` over `\Gamma(1)` with `F = \mathbb{Q}`,
both `P` and `L` are invertible, `\mathrm{sdet}(M) = 2/3`, whereas
`\det(P^{-1}) \det(L - \Lambda P^{-1} \Pi) = 3/2 \neq 2/3`. -/
theorem grassmannSuperdet_dual_schur_counterexample :
    ∃ M : GrassmannBlockMatrix ℚ 1 1 1,
      IsUnit M.P ∧ IsUnit M.S ∧
        grassmannSuperdet M = algebraMap ℚ (GrassmannEven ℚ 1) (2 / 3) ∧
        M.P⁻¹.det *
            (M.S - Superalgebra.oddMulOdd M.R (Superalgebra.evenOddMulLeft M.P⁻¹ M.Q)).det =
          algebraMap ℚ (GrassmannEven ℚ 1) (3 / 2) ∧
        grassmannSuperdet M ≠
          M.P⁻¹.det *
            (M.S - Superalgebra.oddMulOdd M.R (Superalgebra.evenOddMulLeft M.P⁻¹ M.Q)).det := by
  let P : Matrix (Fin 1) (Fin 1) (GrassmannEven ℚ 1) :=
    Matrix.of fun _ _ ↦ algebraMap ℚ (GrassmannEven ℚ 1) 2
  let S : Matrix (Fin 1) (Fin 1) (GrassmannEven ℚ 1) :=
    Matrix.of fun _ _ ↦ algebraMap ℚ (GrassmannEven ℚ 1) 3
  let PInv : Matrix (Fin 1) (Fin 1) (GrassmannEven ℚ 1) :=
    Matrix.of fun _ _ ↦ algebraMap ℚ (GrassmannEven ℚ 1) (1 / 2)
  let SInv : Matrix (Fin 1) (Fin 1) (GrassmannEven ℚ 1) :=
    Matrix.of fun _ _ ↦ algebraMap ℚ (GrassmannEven ℚ 1) (1 / 3)
  let M : GrassmannBlockMatrix ℚ 1 1 1 := ⟨P, 0, 0, S⟩
  have hPPInv : P * PInv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [P, PInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      ← map_mul]
    norm_num
  have hPInvP : PInv * P = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [P, PInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      ← map_mul]
    norm_num
  have hSSInv : S * SInv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [S, SInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      ← map_mul]
    norm_num
  have hSInvS : SInv * S = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [S, SInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      ← map_mul]
    norm_num
  have hP : IsUnit P := ⟨⟨P, PInv, hPPInv, hPInvP⟩, rfl⟩
  have hS : IsUnit S := ⟨⟨S, SInv, hSSInv, hSInvS⟩, rfl⟩
  have hP_inv : P⁻¹ = PInv := Matrix.inv_eq_right_inv hPPInv
  have hS_det_inv : Ring.inverse S.det = algebraMap ℚ (GrassmannEven ℚ 1) (1 / 3) := by
    have hdet : S.det = algebraMap ℚ (GrassmannEven ℚ 1) 3 := by
      simp [S, Matrix.det_unique]
    have hunit : IsUnit (algebraMap ℚ (GrassmannEven ℚ 1) 3) :=
      (IsUnit.mk0 (3 : ℚ) (by norm_num)).map (algebraMap ℚ (GrassmannEven ℚ 1))
    rw [hdet]
    apply hunit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hunit, ← map_mul]
    norm_num
  have hsdet : grassmannSuperdet M = algebraMap ℚ (GrassmannEven ℚ 1) (2 / 3) := by
    rw [grassmannSuperdet_def]
    dsimp only [M]
    rw [Superalgebra.oddMulOdd_zero_right, sub_zero, hS_det_inv]
    simp only [Matrix.det_unique, P, Matrix.of_apply, ← map_mul]
    norm_num
  have hpaper :
      M.P⁻¹.det *
          (M.S - Superalgebra.oddMulOdd M.R (Superalgebra.evenOddMulLeft M.P⁻¹ M.Q)).det =
        algebraMap ℚ (GrassmannEven ℚ 1) (3 / 2) := by
    simp only [M, hP_inv, PInv, S, Superalgebra.oddMulOdd_zero_left, sub_zero, Matrix.det_unique,
      Matrix.of_apply, ← map_mul]
    norm_num
  refine ⟨M, hP, hS, hsdet, hpaper, ?_⟩
  rw [hsdet, hpaper]
  intro h
  have haug := congrArg (fun x : GrassmannEven ℚ 1 ↦
    Superalgebra.exteriorAugmentation ℚ (Fin 1 → ℚ) (x : ExteriorAlgebra ℚ (Fin 1 → ℚ))) h
  have ha1 : Superalgebra.exteriorAugmentation ℚ (Fin 1 → ℚ)
      ((algebraMap ℚ (GrassmannEven ℚ 1) (2 / 3) : GrassmannEven ℚ 1) :
        ExteriorAlgebra ℚ (Fin 1 → ℚ)) = (2 / 3 : ℚ) :=
    AlgHom.commutes (Superalgebra.exteriorAugmentation ℚ (Fin 1 → ℚ)) (2 / 3)
  have ha2 : Superalgebra.exteriorAugmentation ℚ (Fin 1 → ℚ)
      ((algebraMap ℚ (GrassmannEven ℚ 1) (3 / 2) : GrassmannEven ℚ 1) :
        ExteriorAlgebra ℚ (Fin 1 → ℚ)) = (3 / 2 : ℚ) :=
    AlgHom.commutes (Superalgebra.exteriorAugmentation ℚ (Fin 1 → ℚ)) (3 / 2)
  rw [ha1, ha2] at haug
  norm_num at haug

end Supermatrices

/-! ### Phase spaces `V_n^{k,l}`, parametric Yang--Baxter equation, and Lax matrices -/

section YangBaxterAndLax

/-- The Grassmann phase space `V_n^{k,l} = \Gamma(n)_0^k \times \Gamma(n)_1^l`. -/
abbrev GrassmannPhaseSpace (F : Type*) [CommRing F] (n k l : ℕ) : Type _ :=
  (Fin k → GrassmannEven F n) × (Fin l → GrassmannOdd F n)

/-- Convenient `(1 | 2)`-state carrier `(x, \chi_1, \chi_2) \in \Gamma(n)_0 \times \Gamma(n)_1^2`
for `V_n^{1,2}`. -/
abbrev GrassmannState12 (F : Type*) [CommRing F] (n : ℕ) : Type _ :=
  GrassmannEven F n × GrassmannOdd F n × GrassmannOdd F n

/-- Canonical equivalence between `GrassmannState12 F n` and `GrassmannPhaseSpace F n 1 2`. -/
def grassmannState12Equiv (F : Type*) [CommRing F] (n : ℕ) :
    GrassmannState12 F n ≃ GrassmannPhaseSpace F n 1 2 where
  toFun s := (fun _ ↦ s.1, ![s.2.1, s.2.2])
  invFun p := (p.1 0, p.2 0, p.2 1)
  left_inv s := by rcases s with ⟨x, χ₁, χ₂⟩; rfl
  right_inv p := by
    rcases p with ⟨x, χ⟩
    ext i
    · fin_cases i; rfl
    · fin_cases i <;> rfl

/-- Evaluation of `grassmannState12Equiv`. -/
@[simp]
theorem grassmannState12Equiv_apply (F : Type*) [CommRing F] (n : ℕ)
    (s : GrassmannState12 F n) :
    grassmannState12Equiv F n s = (fun _ ↦ s.1, ![s.2.1, s.2.2]) := by
  rw [grassmannState12Equiv]; rfl

/-- Evaluation of `(grassmannState12Equiv F n).symm`. -/
@[simp]
theorem grassmannState12Equiv_symm_apply (F : Type*) [CommRing F] (n : ℕ)
    (p : GrassmannPhaseSpace F n 1 2) :
    (grassmannState12Equiv F n).symm p = (p.1 0, p.2 0, p.2 1) := by
  rw [grassmannState12Equiv]; rfl

/-- The transposition `\pi^{12}(p_1, p_2, p_3) = (p_2, p_1, p_3)` swapping the first two factors. -/
def swap12 {X : Type*} (t : X × X × X) : X × X × X :=
  (t.2.1, t.1, t.2.2)

/-- Evaluation of `swap12`. -/
@[simp]
theorem swap12_apply {X : Type*} (p₁ p₂ p₃ : X) :
    swap12 (p₁, p₂, p₃) = (p₂, p₁, p₃) := by
  rw [swap12]

/-- `swap12` is an involution. -/
@[simp]
theorem swap12_swap12 {X : Type*} (t : X × X × X) :
    swap12 (swap12 t) = t := by
  rcases t with ⟨p₁, p₂, p₃⟩
  simp

/-- Action `S_{a,b}^{12} = S_{a,b} \times \mathrm{id}` on the first two factors. -/
def map12 {X : Type*} (S : X × X → X × X) (t : X × X × X) : X × X × X :=
  let uv := S (t.1, t.2.1)
  (uv.1, uv.2, t.2.2)

/-- Action `S_{b,c}^{23} = \mathrm{id} \times S_{b,c}` on the last two factors. -/
def map23 {X : Type*} (S : X × X → X × X) (t : X × X × X) : X × X × X :=
  let vw := S (t.2.1, t.2.2)
  (t.1, vw.1, vw.2)

/-- Action `S_{a,c}^{13} = \pi^{12} \circ S_{a,c}^{23} \circ \pi^{12}` on the outer factors. -/
def map13 {X : Type*} (S : X × X → X × X) : X × X × X → X × X × X :=
  swap12 ∘ map23 S ∘ swap12

/-- Explicit coordinate formula for `map12 S (p_1, p_2, p_3)`. -/
@[simp]
theorem map12_apply {X : Type*} (S : X × X → X × X) (p₁ p₂ p₃ : X) :
    map12 S (p₁, p₂, p₃) = ((S (p₁, p₂)).1, (S (p₁, p₂)).2, p₃) := by
  rw [map12]

/-- Explicit coordinate formula for `map23 S (p_1, p_2, p_3)`. -/
@[simp]
theorem map23_apply {X : Type*} (S : X × X → X × X) (p₁ p₂ p₃ : X) :
    map23 S (p₁, p₂, p₃) = (p₁, (S (p₂, p₃)).1, (S (p₂, p₃)).2) := by
  rw [map23]

/-- Explicit coordinate formula for `map13 S (p_1, p_2, p_3)`. -/
@[simp]
theorem map13_apply {X : Type*} (S : X × X → X × X) (p₁ p₂ p₃ : X) :
    map13 S (p₁, p₂, p₃) = ((S (p₁, p₃)).1, p₂, (S (p₁, p₃)).2) := by
  rw [map13, Function.comp_apply, Function.comp_apply, swap12_apply, map23_apply, swap12_apply]

/-- Parametric Yang--Baxter equation `S_{a,b}^{12} \circ S_{a,c}^{13} \circ S_{b,c}^{23} =
S_{b,c}^{23} \circ S_{a,c}^{13} \circ S_{a,b}^{12}` on a parameter-dependent domain `D a b c`. -/
def IsParametricYangBaxterOn {F X : Type*} (S : F → F → X × X → X × X)
    (D : F → F → F → Set (X × X × X)) : Prop :=
  ∀ (a b c : F) (t : X × X × X), t ∈ D a b c →
    map12 (S a b) (map13 (S a c) (map23 (S b c) t)) =
      map23 (S b c) (map13 (S a c) (map12 (S a b) t))

/-- Definitional unfolding of `IsParametricYangBaxterOn`. -/
theorem isParametricYangBaxterOn_iff {F X : Type*} (S : F → F → X × X → X × X)
    (D : F → F → F → Set (X × X × X)) :
    IsParametricYangBaxterOn S D ↔
      ∀ (a b c : F) (t : X × X × X), t ∈ D a b c →
        map12 (S a b) (map13 (S a c) (map23 (S b c) t)) =
          map23 (S b c) (map13 (S a c) (map12 (S a b) t)) := Iff.rfl

/-- Matrix refactorization condition `\mathcal{L}_a(u) \mathcal{L}_b(v) =
\mathcal{L}_b(y) \mathcal{L}_a(x)` for `(u, v) = S_{a,b}(x, y)`. -/
def IsLaxRefactorizationOn {F X : Type*} {n p q : ℕ} [CommRing F]
    (S : F → F → X × X → X × X) (L : F → X → GrassmannBlockMatrix F n p q)
    (D : F → F → Set (X × X)) : Prop :=
  ∀ (a b : F) (x y : X), (x, y) ∈ D a b →
    L a (S a b (x, y)).1 * L b (S a b (x, y)).2 = L b y * L a x

/-- Definitional unfolding of `IsLaxRefactorizationOn`. -/
theorem isLaxRefactorizationOn_iff {F X : Type*} {n p q : ℕ} [CommRing F]
    (S : F → F → X × X → X × X) (L : F → X → GrassmannBlockMatrix F n p q)
    (D : F → F → Set (X × X)) :
    IsLaxRefactorizationOn S L D ↔
      ∀ (a b : F) (x y : X), (x, y) ∈ D a b →
        L a (S a b (x, y)).1 * L b (S a b (x, y)).2 = L b y * L a x := Iff.rfl

/-- Supertrace generating invariant: if `S_{a,b}` solves the matrix refactorization problem for
`\mathcal{L}`, then `\mathrm{str}(\mathcal{L}_b(y)\mathcal{L}_a(x))` is invariant under
`S_{a,b}`. -/
theorem supertrace_mul_invariant_of_lax {F X : Type*} {n p q : ℕ} [CommRing F]
    {S : F → F → X × X → X × X} {L : F → X → GrassmannBlockMatrix F n p q}
    {D : F → F → Set (X × X)} (hLax : IsLaxRefactorizationOn S L D)
    {a b : F} {x y : X} (hxy : (x, y) ∈ D a b) :
    grassmannSupertrace (L b (S a b (x, y)).2 * L a (S a b (x, y)).1) =
      grassmannSupertrace (L b y * L a x) := by
  rw [grassmannSupertrace_mul_comm, hLax a b x y hxy]

/-- A function `I` is an invariant of `S` on domain `D` if `I (S z) = I z` for all `z \in D`. -/
def IsInvariantOn {X α : Type*} (S : X × X → X × X) (D : Set (X × X)) (I : X × X → α) : Prop :=
  ∀ z ∈ D, I (S z) = I z

/-- Definitional unfolding of `IsInvariantOn`. -/
theorem isInvariantOn_iff {X α : Type*} (S : X × X → X × X) (D : Set (X × X))
    (I : X × X → α) :
    IsInvariantOn S D I ↔ ∀ z ∈ D, I (S z) = I z := Iff.rfl

/-- A function `J` is an anti-invariant of `S` on domain `D` if `J (S z) = -J z` for all
`z \in D`. -/
def IsAntiInvariantOn {X α : Type*} [Neg α] (S : X × X → X × X) (D : Set (X × X))
    (J : X × X → α) : Prop :=
  ∀ z ∈ D, J (S z) = -J z

/-- Definitional unfolding of `IsAntiInvariantOn`. -/
theorem isAntiInvariantOn_iff {X α : Type*} [Neg α] (S : X × X → X × X) (D : Set (X × X))
    (J : X × X → α) :
    IsAntiInvariantOn S D J ↔ ∀ z ∈ D, J (S z) = -J z := Iff.rfl

/-- The pointwise product of two anti-invariants is an invariant. -/
theorem IsAntiInvariantOn.mul {X α : Type*} [Ring α] {S : X × X → X × X} {D : Set (X × X)}
    {J₁ J₂ : X × X → α} (h₁ : IsAntiInvariantOn S D J₁) (h₂ : IsAntiInvariantOn S D J₂) :
    IsInvariantOn S D (fun z ↦ J₁ z * J₂ z) := by
  intro z hz
  simp [h₁ z hz, h₂ z hz]

/-- The square of an anti-invariant is an invariant. -/
theorem IsAntiInvariantOn.sq {X α : Type*} [Ring α] {S : X × X → X × X} {D : Set (X × X)}
    {J : X × X → α} (h : IsAntiInvariantOn S D J) :
    IsInvariantOn S D (fun z ↦ J z ^ 2) := by
  intro z hz
  simp [h z hz]

end YangBaxterAndLax

end Papers.arxiv_2012_15121
