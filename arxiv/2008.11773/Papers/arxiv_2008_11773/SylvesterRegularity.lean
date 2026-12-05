module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import Mathlib.Algebra.Group.Commutator
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Sylvester Operator Surjectivity and Unitriangular Commutator Surjectivity

This module establishes in Lean with standard Lean axioms the Sylvester operator surjectivity and
upper/lower unitriangular commutator surjectivity criteria (Egorchenkova–Gordeev $D$-regularity)
used in the upper-bound arguments of Pavel Gvozdevsky, *Commutator lengths in general linear group
over a skew-field* (`arXiv:2008.11773v3`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2008_11773`:

* **Sylvester operator and non-conjugacy criteria**:
  * `sylvesterMap`, `sylvesterMap_def`, `sylvesterMap_apply`: the `K`-linear Sylvester operator
    `x ↦ x * d₂ - d₁ * x` on a `K`-algebra `D`.
  * `ker_sylvesterMap_eq_bot_of_forall_conj_ne`, `injective_sylvesterMap_of_forall_conj_ne`,
    `surjective_sylvesterMap_of_forall_conj_ne`: injectivity and surjectivity for non-conjugate
    units in a finite-dimensional division `K`-algebra `D`.
  * `forall_conj_ne_of_reducedNorm_ne`, `surjective_sylvesterMap_of_reducedNorm_ne`,
    `injective_reducedNorm_conj_inv`: reduced-norm criteria preventing conjugacy in `Dˣ`.
* **Unitriangular commutator surjectivity**:
  * `exists_mem_upperUnitriangularGroup_commutator_eq`,
    `exists_upperUnitriangular_commutator_of_injective_reducedNorm`: surjectivity of
    `u' ↦ ⁅(TauCeti.diagGL d)⁻¹, u'⁆` on `TauCeti.upperUnitriangularGroup (Fin n) D`.
  * `exists_lowerUnitriangularGroup_commutator_eq`,
    `exists_lowerUnitriangularGroup_commutator_of_injective_reducedNorm`: surjectivity of
    `v' ↦ ⁅v', TauCeti.diagGL d⁆` on `Matrix.lowerUnitriangularGroup (Fin n) D`.

## Source correspondence

* Lemma 11 (`main.tex`, `arXiv:2008.11773v3`, lines 558–566): Egorchenkova–Gordeev
  $D$-regularity and unitriangular commutator surjectivity
  (`surjective_sylvesterMap_of_forall_conj_ne`,
  `exists_mem_upperUnitriangularGroup_commutator_eq`,
  `exists_lowerUnitriangularGroup_commutator_eq`).
-/

public section

namespace Papers.arxiv_2008_11773

open Matrix
open scoped commutatorElement

/-! ### 1. Sylvester operator and non-conjugacy criteria -/

section Sylvester

/-- The `K`-linear Sylvester operator `x ↦ x * d₂ - d₁ * x` on a `K`-algebra `D`. -/
def sylvesterMap (K : Type*) [CommSemiring K] {D : Type*} [Ring D] [Algebra K D]
    (d₁ d₂ : D) : D →ₗ[K] D :=
  LinearMap.mulRight K d₂ - LinearMap.mulLeft K d₁

/-- Definitional formula for `sylvesterMap`. -/
theorem sylvesterMap_def (K : Type*) [CommSemiring K] {D : Type*} [Ring D] [Algebra K D]
    (d₁ d₂ : D) :
    sylvesterMap K d₁ d₂ = LinearMap.mulRight K d₂ - LinearMap.mulLeft K d₁ := by
  rfl

/-- Pointwise evaluation of `sylvesterMap`: `x * d₂ - d₁ * x`. -/
@[simp, grind =]
theorem sylvesterMap_apply (K : Type*) [CommSemiring K] {D : Type*} [Ring D] [Algebra K D]
    (d₁ d₂ x : D) :
    sylvesterMap K d₁ d₂ x = x * d₂ - d₁ * x := by
  rfl

/-- If two units `d₁, d₂ : Dˣ` of a division `K`-algebra `D` are not conjugate in `Dˣ`, then the
Sylvester map `x ↦ x * d₂ - d₁ * x` has trivial kernel. -/
theorem ker_sylvesterMap_eq_bot_of_forall_conj_ne (K : Type*) [CommSemiring K] {D : Type*}
    [DivisionRing D] [Algebra K D] {d₁ d₂ : Dˣ} (hnc : ∀ x : Dˣ, x * d₁ * x⁻¹ ≠ d₂) :
    LinearMap.ker (sylvesterMap K (d₁ : D) (d₂ : D)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, sylvesterMap_apply, sub_eq_zero] at hx
  by_contra hx0
  let u : Dˣ := Units.mk0 x hx0
  apply hnc u⁻¹
  apply Units.ext
  calc
    ((u⁻¹ * d₁ * (u⁻¹)⁻¹ : Dˣ) : D) = (↑u⁻¹ : D) * ((d₁ : D) * x) := by
      simp [u, mul_assoc]
    _ = (↑u⁻¹ : D) * (x * (d₂ : D)) := by rw [← hx]
    _ = ((↑u⁻¹ : D) * (u : D)) * (d₂ : D) := by simp [u, mul_assoc]
    _ = (d₂ : D) := by rw [u.inv_mul, one_mul]

/-- If `d₁, d₂ : Dˣ` are not conjugate in `Dˣ`, then `sylvesterMap K (d₁ : D) (d₂ : D)` is
injective. -/
theorem injective_sylvesterMap_of_forall_conj_ne (K : Type*) [CommSemiring K] {D : Type*}
    [DivisionRing D] [Algebra K D] {d₁ d₂ : Dˣ} (hnc : ∀ x : Dˣ, x * d₁ * x⁻¹ ≠ d₂) :
    Function.Injective (sylvesterMap K (d₁ : D) (d₂ : D)) := by
  have hker : LinearMap.ker (sylvesterMap K (d₁ : D) (d₂ : D)) = ⊥ :=
    ker_sylvesterMap_eq_bot_of_forall_conj_ne K hnc
  exact (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (Submodule.eq_bot_iff _).mp hker x (LinearMap.mem_ker.mpr hx)

/-- Over a finite-dimensional division `K`-algebra `D`, if `d₁, d₂ : Dˣ` are not conjugate in
`Dˣ`, then the Sylvester operator `x ↦ x * d₂ - d₁ * x` is surjective. -/
theorem surjective_sylvesterMap_of_forall_conj_ne (K : Type*) [Field K] {D : Type*}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] {d₁ d₂ : Dˣ}
    (hnc : ∀ x : Dˣ, x * d₁ * x⁻¹ ≠ d₂) :
    Function.Surjective (sylvesterMap K (d₁ : D) (d₂ : D)) :=
  LinearMap.injective_iff_surjective.mp (injective_sylvesterMap_of_forall_conj_ne K hnc)

/-- Units with distinct reduced norms in a finite-dimensional central division `K`-algebra cannot
be conjugate in `Dˣ`. -/
theorem forall_conj_ne_of_reducedNorm_ne {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {d₁ d₂ : Dˣ}
    (hne : TauCeti.Algebra.reducedNorm K D (d₁ : D) ≠ TauCeti.Algebra.reducedNorm K D (d₂ : D))
    (x : Dˣ) :
    x * d₁ * x⁻¹ ≠ d₂ := by
  intro hconj
  apply hne
  have hval : (x : D) * (d₁ : D) * (↑x⁻¹ : D) = (d₂ : D) := by
    simpa [Units.val_mul] using congrArg Units.val hconj
  rw [← hval, TauCeti.Algebra.reducedNorm_conj]

/-- If `d₁, d₂ : Dˣ` have distinct reduced norms over `K`, then `sylvesterMap K (d₁ : D) (d₂ : D)`
is surjective. -/
theorem surjective_sylvesterMap_of_reducedNorm_ne {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {d₁ d₂ : Dˣ}
    (hne : TauCeti.Algebra.reducedNorm K D (d₁ : D) ≠ TauCeti.Algebra.reducedNorm K D (d₂ : D)) :
    Function.Surjective (sylvesterMap K (d₁ : D) (d₂ : D)) :=
  surjective_sylvesterMap_of_forall_conj_ne K (forall_conj_ne_of_reducedNorm_ne hne)

/-- If `i ↦ reducedNorm K D (a i : D)` is injective, then for any `b : Fin n → Dˣ` the conjugated
inverse family `i ↦ b i * (a i)⁻¹ * (b i)⁻¹` also has injective reduced norms. -/
theorem injective_reducedNorm_conj_inv {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {n : ℕ}
    {a : Fin n → Dˣ} (b : Fin n → Dˣ)
    (hinj : Function.Injective (fun i : Fin n ↦ TauCeti.Algebra.reducedNorm K D (a i : D))) :
    Function.Injective (fun i : Fin n ↦
      TauCeti.Algebra.reducedNorm K D ((b i * (a i)⁻¹ * (b i)⁻¹ : Dˣ) : D)) := by
  intro i j hij
  dsimp only at hij
  simp only [Units.val_mul] at hij
  rw [TauCeti.Algebra.reducedNorm_conj, Units.val_inv_eq_inv_val, map_inv₀,
    TauCeti.Algebra.reducedNorm_conj, Units.val_inv_eq_inv_val, map_inv₀] at hij
  exact hinj (inv_injective hij)

end Sylvester

/-! ### 2. Upper and lower unitriangular commutator surjectivity -/

section UnitriangularCommutator

private lemma mul_apply_of_isUpperUnitriangular {D : Type*} [Ring D] {n : ℕ}
    {U M : Matrix (Fin n) (Fin n) D} (hU : U.IsUpperUnitriangular) (hM : M.IsUpperUnitriangular)
    {i j : Fin n} (hij : i < j) :
    (U * M) i j = M i j +
      (U i j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), U i k * M k j) := by
  rw [Matrix.mul_apply]
  have hsplit1 : ∑ k : Fin n, U i k * M k j =
      U i i * M i j + ∑ k ∈ Finset.univ.erase i, U i k * M k j :=
    (Finset.add_sum_erase Finset.univ (fun k ↦ U i k * M k j) (Finset.mem_univ i)).symm
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
  have hsplit2 : ∑ k ∈ Finset.univ.erase i, U i k * M k j =
      U i j * M j j + ∑ k ∈ (Finset.univ.erase i).erase j, U i k * M k j :=
    (Finset.add_sum_erase _ (fun k ↦ U i k * M k j) hj_mem).symm
  rw [hsplit1, hsplit2, hU.apply_diag i, one_mul, hM.apply_diag j, mul_one]
  congr 2
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Finset.mem_erase.mpr ⟨hk.2.2.ne, Finset.mem_erase.mpr ⟨hk.2.1.ne', Finset.mem_univ k⟩⟩
  · intro k hk hnot
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [Finset.mem_filter, not_and, not_and] at hnot
    by_cases hik : i < k
    · have hkj : j ≤ k := not_lt.mp (hnot (Finset.mem_univ k) hik)
      rw [hM.isUpperTriangular (lt_of_le_of_ne hkj hk.1.symm), mul_zero]
    · have hki : k ≤ i := not_lt.mp hik
      rw [hU.isUpperTriangular (lt_of_le_of_ne hki hk.2.1), zero_mul]

private lemma exists_upperUnitriangular_sylvester_band (K : Type*) [Field K] {D : Type*}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] {n : ℕ} (d : Fin n → Dˣ)
    (hd : ∀ i j : Fin n, i ≠ j → ∀ x : Dˣ, x * d i * x⁻¹ ≠ d j)
    {U : Matrix (Fin n) (Fin n) D} :
    ∀ m : ℕ, ∃ M : Matrix (Fin n) (Fin n) D, M.IsUpperUnitriangular ∧
      ∀ i j : Fin n, i < j → j.1 - i.1 ≤ m →
        M i j * (d j : D) - (d i : D) * M i j =
          (d i : D) *
            (U i j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), U i k * M k j)
  | 0 =>
    ⟨1, Matrix.isUpperUnitriangular_one, fun i j hij hle ↦ absurd hle (by have := hij; omega)⟩
  | m + 1 => by
    obtain ⟨M, hM, ih⟩ := exists_upperUnitriangular_sylvester_band K d hd (U := U) m
    let rhs : Fin n → Fin n → D := fun i j ↦
      (d i : D) *
        (U i j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), U i k * M k j)
    let sol : ∀ (i j : Fin n), i < j → D := fun i j hij ↦
      (surjective_sylvesterMap_of_forall_conj_ne K (hd i j hij.ne) (rhs i j)).choose
    have hsol : ∀ (i j : Fin n) (hij : i < j),
        sol i j hij * (d j : D) - (d i : D) * sol i j hij = rhs i j := fun i j hij ↦
      (surjective_sylvesterMap_of_forall_conj_ne K
        (hd i j hij.ne) (rhs i j)).choose_spec
    let M' : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦
      if hij : i < j then (if j.1 - i.1 = m + 1 then sol i j hij else M i j) else M i j
    have hM'_uu : M'.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
      · have hnot : ¬ i < j := not_lt_of_gt hji
        change (if hij : i < j then _ else M i j) = 0
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        exact hM.isUpperTriangular hji
      · change (if hij : i < i then _ else M i i) = 1
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i)]
        exact hM.apply_diag i
    refine ⟨M', hM'_uu, fun i j hij hle ↦ ?_⟩
    have hsum_eq :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), U i k * M' k j =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < j), U i k * M k j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hdiff_ne : j.1 - k.1 ≠ m + 1 := by
        have h1 : i.1 < k.1 := hk.1
        have h2 : k.1 < j.1 := hk.2
        omega
      simp [M', hk.2, hdiff_ne]
    rw [hsum_eq]
    by_cases heq : j.1 - i.1 = m + 1
    · simp only [M', Matrix.of_apply, hij, ↓reduceDIte, heq, ↓reduceIte]
      exact hsol i j hij
    · simp only [M', Matrix.of_apply, hij, ↓reduceDIte, heq, ↓reduceIte]
      exact ih i j hij (by omega)

/-- **Upper unitriangular commutator surjectivity.**
Over a finite-dimensional division `K`-algebra `D`, if `d : Fin n → Dˣ` has pairwise non-conjugate
entries in `Dˣ`, then for every `u ∈ TauCeti.upperUnitriangularGroup (Fin n) D` there exists
`u' ∈ TauCeti.upperUnitriangularGroup (Fin n) D` such that `⁅(TauCeti.diagGL d)⁻¹, u'⁆ = u`. -/
theorem exists_mem_upperUnitriangularGroup_commutator_eq (K : Type*) [Field K] {D : Type*}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] {n : ℕ} (d : Fin n → Dˣ)
    (hd : ∀ i j : Fin n, i ≠ j → ∀ x : Dˣ, x * d i * x⁻¹ ≠ d j)
    {u : GL (Fin n) D} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D) :
    ∃ u' ∈ TauCeti.upperUnitriangularGroup (Fin n) D, ⁅(TauCeti.diagGL d)⁻¹, u'⁆ = u := by
  have hU : (u : Matrix (Fin n) (Fin n) D).IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  obtain ⟨M, hM, hMeq⟩ :=
    exists_upperUnitriangular_sylvester_band K d hd (U := (u : Matrix (Fin n) (Fin n) D)) n
  let u' : GL (Fin n) D := hM.toGL
  refine ⟨u', TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM, ?_⟩
  have hintertwine : u' * TauCeti.diagGL d = TauCeti.diagGL d * u * u' := by
    apply Units.ext
    have hmul_eq :
        ((u' : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) *
          ((TauCeti.diagGL d : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) =
        ((TauCeti.diagGL d : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) *
          (((u : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) *
            ((u' : GL (Fin n) D) : Matrix (Fin n) (Fin n) D)) := by
      rw [show ((u' : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) = M from hM.coe_toGL,
        TauCeti.diagGL_coe]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [mul_apply_of_isUpperUnitriangular hU hM hij, mul_add]
        exact eq_add_of_sub_eq' (hMeq i j hij (by omega))
      · rw [hM.apply_diag i, one_mul,
          Matrix.mul_apply_diag_of_isUpperTriangular hU.isUpperTriangular hM.isUpperTriangular,
          hU.apply_diag i, hM.apply_diag i, mul_one, mul_one]
      · rw [hM.isUpperTriangular hji, zero_mul,
          (hU.isUpperTriangular.mul hM.isUpperTriangular) hji, mul_zero]
    simpa [Units.val_mul, Matrix.mul_assoc] using hmul_eq
  calc
    ⁅(TauCeti.diagGL d)⁻¹, u'⁆ = (TauCeti.diagGL d)⁻¹ * (u' * TauCeti.diagGL d) * u'⁻¹ := by group
    _ = (TauCeti.diagGL d)⁻¹ * (TauCeti.diagGL d * u * u') * u'⁻¹ := by rw [hintertwine]
    _ = u := by group

/-- Specialization of `exists_mem_upperUnitriangularGroup_commutator_eq` when the entries of `d`
have pairwise distinct reduced norms over `K`. -/
theorem exists_upperUnitriangular_commutator_of_injective_reducedNorm {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {n : ℕ}
    {d : Fin n → Dˣ}
    (hinj : Function.Injective (fun i : Fin n ↦ TauCeti.Algebra.reducedNorm K D (d i : D)))
    {u : GL (Fin n) D} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D) :
    ∃ u' ∈ TauCeti.upperUnitriangularGroup (Fin n) D, ⁅(TauCeti.diagGL d)⁻¹, u'⁆ = u :=
  exists_mem_upperUnitriangularGroup_commutator_eq K d
    (fun _ _ hij ↦ forall_conj_ne_of_reducedNorm_ne (hinj.ne hij)) hu

/-- **Lower unitriangular commutator surjectivity.**
Over a finite-dimensional division `K`-algebra `D`, if `d : Fin n → Dˣ` has pairwise non-conjugate
entries in `Dˣ`, then for every `v ∈ Matrix.lowerUnitriangularGroup (Fin n) D` there exists
`v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D` such that `⁅v', TauCeti.diagGL d⁆ = v`. -/
theorem exists_lowerUnitriangularGroup_commutator_eq (K : Type*) [Field K] {D : Type*}
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] {n : ℕ} (d : Fin n → Dˣ)
    (hd : ∀ i j : Fin n, i ≠ j → ∀ x : Dˣ, x * d i * x⁻¹ ≠ d j)
    {v : GL (Fin n) D} (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D) :
    ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D, ⁅v', TauCeti.diagGL d⁆ = v := by
  have hv_lu : (v : Matrix (Fin n) (Fin n) D).IsLowerUnitriangular :=
    Matrix.LowerUnitriangularGroup.mem_iff.mp hv
  let Φ : GL (Fin n) D ≃* GL (Fin n) D :=
    Units.mapEquiv (Matrix.reindexRingEquiv D Fin.revPerm).toMulEquiv
  have hΦ_apply : ∀ (g : GL (Fin n) D) (i j : Fin n),
      (Φ g : Matrix (Fin n) (Fin n) D) i j = (g : Matrix (Fin n) (Fin n) D) i.rev j.rev :=
    fun _ _ _ ↦ rfl
  have hΦ_symm_apply : ∀ (g : GL (Fin n) D) (i j : Fin n),
      (Φ.symm g : Matrix (Fin n) (Fin n) D) i j = (g : Matrix (Fin n) (Fin n) D) i.rev j.rev :=
    fun _ _ _ ↦ rfl
  have hΦv_mem : Φ v ∈ TauCeti.upperUnitriangularGroup (Fin n) D := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [hΦ_apply]
      exact hv_lu.isLowerTriangular (Fin.rev_lt_rev.mpr hji)
    · rw [hΦ_apply]
      exact hv_lu.apply_diag i.rev
  let d' : Fin n → Dˣ := fun i ↦ (d i.rev)⁻¹
  have hd' : ∀ i j : Fin n, i ≠ j → ∀ x : Dˣ, x * d' i * x⁻¹ ≠ d' j := by
    intro i j hij x hconj
    apply hd i.rev j.rev (Fin.rev_injective.ne hij) x
    have hinv : (x * d i.rev * x⁻¹)⁻¹ = (d j.rev)⁻¹ := by
      calc
        (x * d i.rev * x⁻¹)⁻¹ = x * (d i.rev)⁻¹ * x⁻¹ := by group
        _ = (d j.rev)⁻¹ := hconj
    exact inv_injective hinv
  obtain ⟨u', hu'_mem, hu'_comm⟩ := exists_mem_upperUnitriangularGroup_commutator_eq K d' hd'
    ((TauCeti.upperUnitriangularGroup (Fin n) D).inv_mem hΦv_mem)
  have hu'_uu : (u' : Matrix (Fin n) (Fin n) D).IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.mem_iff.mp hu'_mem
  have hdiag_eq : (TauCeti.diagGL d')⁻¹ = Φ (TauCeti.diagGL d) := by
    rw [← map_inv]
    apply Units.ext
    ext i j
    rw [hΦ_apply, TauCeti.diagGL_apply, TauCeti.diagGL_apply, Pi.inv_apply]
    by_cases hij : i = j
    · subst hij
      simp [d']
    · have hrev : i.rev ≠ j.rev := Fin.rev_injective.ne hij
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrev]
  refine ⟨Φ.symm u', ?_, ?_⟩
  · rw [Matrix.LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [hΦ_symm_apply]
      exact hu'_uu.isUpperTriangular (Fin.rev_lt_rev.mpr hij)
    · rw [hΦ_symm_apply]
      exact hu'_uu.apply_diag i.rev
  · apply Φ.injective
    rw [map_commutatorElement, Φ.apply_symm_apply, ← hdiag_eq, ← commutatorElement_inv,
      hu'_comm, inv_inv]

/-- Specialization of `exists_lowerUnitriangularGroup_commutator_eq` when the entries of `d` have
pairwise distinct reduced norms over `K`. -/
theorem exists_lowerUnitriangularGroup_commutator_of_injective_reducedNorm {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {n : ℕ}
    {d : Fin n → Dˣ}
    (hinj : Function.Injective (fun i : Fin n ↦ TauCeti.Algebra.reducedNorm K D (d i : D)))
    {v : GL (Fin n) D} (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D) :
    ∃ v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D, ⁅v', TauCeti.diagGL d⁆ = v :=
  exists_lowerUnitriangularGroup_commutator_eq K d
    (fun _ _ hij ↦ forall_conj_ne_of_reducedNorm_ne (hinj.ne hij)) hv

end UnitriangularCommutator

end Papers.arxiv_2008_11773
