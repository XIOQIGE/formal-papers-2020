module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.KrawitzDuality
public import PaperLib.AlgebraicGeometry.Singularity.ChainMilnorBasis
public import PaperLib.AlgebraicGeometry.Singularity.LoopMilnorBasis
import Mathlib.LinearAlgebra.DFinsupp
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Chiral Rings, Graded Direct-Sum Decomposition, and Poincaré Duality

Chiral ring grading, $H$-invariant weighted Jacobian pieces, canonical chiral exponent finsets, and
unquotiented Poincaré duality / chiral ring dimension formulas for five-variable Calabi–Yau
Fermat, loop, transpose-loop, chain, and transpose-chain polynomials, formalized from
`arXiv:2012.03320v2` (`revised_version.tex`, Section 3) under
standard Lean axioms.

## Main declarations

- **Chiral ring submodules and graded direct sum decomposition**:
  - `chiralRingSubmodule`, `expSymmetryFixedSubmodule`, `invariantWeightedJacobianPiece`,
    `invariantChiralRingSubmodule`, `iSupIndep_weightedJacobianPiece`,
    `iSupIndep_weightedJacobianPiece_mul`, `finrank_chiralRingSubmodule_eq_sum`,
    `iSupIndep_invariantWeightedJacobianPiece_mul`, `finrank_invariantChiralRingSubmodule_eq_sum`,
    `invariantWeightedJacobianPiece_eq_span_of_monomialBasis`,
    `invariantMonomialWeightedJacobianBasis`,
    `finrank_invariantWeightedJacobianPiece_of_monomialBasis`.
- **Canonical chiral exponent finsets and unquotiented Poincaré duality**:
  - `fermatChiralExponents`, `loopChiralExponents`, `chainChiralExponents`,
    `chainTransposeChiralExponents`, `invariantExponents`, `finrank_weightedJacobianPiece_fermat`,
    `finrank_weightedJacobianPiece_loop`, `finrank_weightedJacobianPiece_loopTranspose_card`,
    `finrank_weightedJacobianPiece_chain`, `finrank_weightedJacobianPiece_chainTranspose_card`,
    `finrank_weightedJacobianPiece_fermat_zero`, `finrank_weightedJacobianPiece_fermat_symm`,
    `finrank_chiralRingSubmodule_fermat`, `finrank_chiralRingSubmodule_loop`,
    `finrank_chiralRingSubmodule_loopTranspose`, `finrank_chiralRingSubmodule_chain`,
    `finrank_chiralRingSubmodule_chainTranspose`.

## Source correspondence

Specification file: `revised_version.tex`, Section 3.

- Section 3 (`\label{basis}`, eqs. L397–L431):
  `chiralRingSubmodule`, `invariantChiralRingSubmodule`, `fermatChiralExponents`,
  `loopChiralExponents`, `chainChiralExponents`, `chainTransposeChiralExponents`,
  `invariantExponents`, `finrank_weightedJacobianPiece_*`, `finrank_chiralRingSubmodule_*`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial

section ChiralRingSubmodule

/-- The chiral ring submodule $R(W) = \bigoplus_{m = 0}^{n - 2} R^{m d}(W)$ inside the Milnor
algebra of $W \in K[X_0, \dots, X_{n-1}]$ with weights $k$ and degree step $d$. For $n = 5$, the
summands have degrees $0, d, 2d, 3d$. -/
noncomputable def chiralRingSubmodule {K : Type*} [Field K] {n : ℕ}
    (k : Fin n → ℕ) (d : ℕ) (W : MvPolynomial (Fin n) K) :
    Submodule K (MilnorAlgebra W) :=
  ⨆ m : Fin (n - 1), weightedJacobianPiece k W (m.1 * d)

theorem chiralRingSubmodule_def {K : Type*} [Field K] {n : ℕ}
    (k : Fin n → ℕ) (d : ℕ) (W : MvPolynomial (Fin n) K) :
    chiralRingSubmodule k d W =
      ⨆ m : Fin (n - 1), weightedJacobianPiece k W (m.1 * d) := by
  rfl

/-- The $\mathbb{C}$-subspace of `MilnorAlgebra (invertiblePoly ℂ M)` fixed pointwise by every
diagonal phase automorphism $g \in H \le G_M$. -/
noncomputable def expSymmetryFixedSubmodule {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup) :
    Submodule ℂ (MilnorAlgebra (invertiblePoly ℂ M)) where
  carrier := {x | ∀ g ∈ H, expSymmetryMilnorAut hM g x = x}
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  zero_mem' g _ := map_zero _
  smul_mem' c {x} hx g hg := by rw [map_smul, hx g hg]

@[simp, grind =]
theorem mem_expSymmetryFixedSubmodule_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (x : MilnorAlgebra (invertiblePoly ℂ M)) :
    x ∈ expSymmetryFixedSubmodule hM H ↔ ∀ g ∈ H, expSymmetryMilnorAut hM g x = x :=
  Iff.rfl

/-- The $H$-invariant weighted Jacobian piece $R_H^m(M) = R^m(M) \cap M(W_M^0)^H$. -/
noncomputable def invariantWeightedJacobianPiece {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (k : Fin n → ℕ) (m : ℕ) : Submodule ℂ (MilnorAlgebra (invertiblePoly ℂ M)) :=
  weightedJacobianPiece k (invertiblePoly ℂ M) m ⊓ expSymmetryFixedSubmodule hM H

theorem invariantWeightedJacobianPiece_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (k : Fin n → ℕ) (m : ℕ) :
    invariantWeightedJacobianPiece hM H k m =
      weightedJacobianPiece k (invertiblePoly ℂ M) m ⊓ expSymmetryFixedSubmodule hM H := by
  rfl

@[simp, grind =]
theorem mem_invariantWeightedJacobianPiece_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (k : Fin n → ℕ) (m : ℕ) (x : MilnorAlgebra (invertiblePoly ℂ M)) :
    x ∈ invariantWeightedJacobianPiece hM H k m ↔
      x ∈ weightedJacobianPiece k (invertiblePoly ℂ M) m ∧
        ∀ g ∈ H, expSymmetryMilnorAut hM g x = x :=
  Iff.rfl

/-- The $H$-invariant chiral ring submodule
$R_H(M) = \bigoplus_{m = 0}^{n - 2} R_H^{m d}(M)$ inside `MilnorAlgebra (invertiblePoly ℂ M)`. -/
noncomputable def invariantChiralRingSubmodule {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (k : Fin n → ℕ) (d : ℕ) : Submodule ℂ (MilnorAlgebra (invertiblePoly ℂ M)) :=
  ⨆ m : Fin (n - 1), invariantWeightedJacobianPiece hM H k (m.1 * d)

theorem invariantChiralRingSubmodule_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    (k : Fin n → ℕ) (d : ℕ) :
    invariantChiralRingSubmodule hM H k d =
      ⨆ m : Fin (n - 1), invariantWeightedJacobianPiece hM H k (m.1 * d) := by
  rfl

/-- Weighted Jacobian pieces of distinct degrees are mutually independent in the Milnor algebra
of any weighted homogeneous polynomial. -/
theorem iSupIndep_weightedJacobianPiece {K σ : Type*} [Field K]
    {k : σ → ℕ} {D : ℕ} {W : MvPolynomial σ K} (hW : W.IsWeightedHomogeneous k D) :
    iSupIndep (fun m : ℕ ↦ weightedJacobianPiece k W m) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum m hm
  classical
  choose p hp_hom hp_mk using fun r : s ↦ mem_weightedJacobianPiece_iff.mp (hf r r.2)
  let P : MvPolynomial σ K := ∑ r ∈ s.attach, p r
  have hP_mem : P ∈ jacobianIdeal W := by
    rw [← RingTheory.mkMilnor_eq_zero_iff, map_sum]
    calc
      ∑ r ∈ s.attach, mkMilnor W (p r) = ∑ r ∈ s.attach, f r.1 :=
        Finset.sum_congr rfl fun r _ ↦ hp_mk r
      _ = ∑ r ∈ s, f r := Finset.sum_attach s f
      _ = 0 := hsum
  have hcomp := weightedHomogeneousComponent_mem_jacobianIdeal_of_mem hW hP_mem m
  have hP_comp : weightedHomogeneousComponent k m P = p ⟨m, hm⟩ := by
    rw [map_sum]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · exact weightedHomogeneousComponent_eq_self (hp_hom ⟨m, hm⟩)
    · intro r _ hr
      have hne : r.1 ≠ m := fun h ↦ hr (Subtype.ext h)
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hd
      · by_contra hc
        exact hne ((hp_hom r hc).symm.trans hd)
      · rfl
    · intro hnot; exact False.elim (hnot (Finset.mem_attach s ⟨m, hm⟩))
  rw [hP_comp] at hcomp
  rw [← hp_mk ⟨m, hm⟩]
  exact RingTheory.mkMilnor_eq_zero_iff.mpr hcomp

/-- The chiral ring summands `weightedJacobianPiece k W (m * d)` for `m : Fin (n - 1)` are
mutually independent whenever $W$ is $k$-weighted homogeneous and $d > 0$. -/
theorem iSupIndep_weightedJacobianPiece_mul {K : Type*} [Field K] {n : ℕ}
    {k : Fin n → ℕ} {D d : ℕ} {W : MvPolynomial (Fin n) K}
    (hW : W.IsWeightedHomogeneous k D) (hd : 0 < d) :
    iSupIndep (fun m : Fin (n - 1) ↦ weightedJacobianPiece k W (m.1 * d)) := by
  have hinj : Function.Injective (fun m : Fin (n - 1) ↦ m.1 * d) := fun m₁ m₂ h ↦
    Fin.ext (Nat.mul_right_cancel hd h)
  exact (iSupIndep_weightedJacobianPiece hW).comp hinj

/-- The $H$-invariant chiral ring summands `invariantWeightedJacobianPiece hM H k (m * d)` are
mutually independent whenever $W_M^0$ is $k$-weighted homogeneous and $d > 0$. -/
theorem iSupIndep_invariantWeightedJacobianPiece_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    {k : Fin n → ℕ} {D d : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D) (hd : 0 < d) :
    iSupIndep (fun m : Fin (n - 1) ↦ invariantWeightedJacobianPiece hM H k (m.1 * d)) :=
  (iSupIndep_weightedJacobianPiece_mul hW hd).mono fun _ ↦ inf_le_left

/-- Graded dimension sum formula $\dim_K R(W) = \sum_{m = 0}^{n - 2} \dim_K R^{m d}(W)$. -/
theorem finrank_chiralRingSubmodule_eq_sum {K : Type*} [Field K] {n : ℕ}
    {k : Fin n → ℕ} {D d : ℕ} {W : MvPolynomial (Fin n) K}
    (hW : W.IsWeightedHomogeneous k D) (hk : ∀ i, k i ≠ 0) (hd : 0 < d) :
    Module.finrank K (chiralRingSubmodule k d W) =
      ∑ m : Fin (n - 1), Module.finrank K (weightedJacobianPiece k W (m.1 * d)) := by
  have : ∀ m : Fin (n - 1), Module.Finite K (weightedJacobianPiece k W (m.1 * d)) := fun m ↦
    finite_weightedJacobianPiece hk W (m.1 * d)
  exact TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    (iSupIndep_weightedJacobianPiece_mul hW hd)

/-- Graded dimension sum formula for the $H$-invariant chiral ring:
$\dim_{\mathbb{C}} R_H(M) = \sum_{m = 0}^{n - 2} \dim_{\mathbb{C}} R_H^{m d}(M)$. -/
theorem finrank_invariantChiralRingSubmodule_eq_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (H : AddSubgroup M.expSymmetryGroup)
    {k : Fin n → ℕ} {D d : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D) (hk : ∀ i, k i ≠ 0) (hd : 0 < d) :
    Module.finrank ℂ (invariantChiralRingSubmodule hM H k d) =
      ∑ m : Fin (n - 1), Module.finrank ℂ (invariantWeightedJacobianPiece hM H k (m.1 * d)) := by
  have : ∀ m : Fin (n - 1),
      Module.Finite ℂ (invariantWeightedJacobianPiece hM H k (m.1 * d)) := fun m ↦ by
    have := finite_weightedJacobianPiece hk (invertiblePoly ℂ M) (m.1 * d)
    exact Module.Finite.of_injective
      (Submodule.inclusion (inf_le_left :
        invariantWeightedJacobianPiece hM H k (m.1 * d) ≤
          weightedJacobianPiece k (invertiblePoly ℂ M) (m.1 * d)))
      (Submodule.inclusion_injective inf_le_left)
  exact TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    (iSupIndep_invariantWeightedJacobianPiece_mul hM H hW hd)

private lemma expSymmetryMilnorAut_mkMilnor_monomialProd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsNonsingularExponent) (g : M.expSymmetryGroup) (μ : Fin n → ℕ) :
    expSymmetryMilnorAut hM g (mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ i)) =
      (∏ j : Fin n, (complexPhaseFactor M g j : ℂ) ^ μ j) •
        mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ i) := by
  rw [← monomialProd_def ℂ μ, expSymmetryMilnorAut_mkMilnor, expSymmetryPolyAut_monomialProd,
    map_smul]

/-- Span characterization of `invariantWeightedJacobianPiece` from any monomial Milnor basis. -/
theorem invariantWeightedJacobianPiece_eq_span_of_monomialBasis {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (H : AddSubgroup M.expSymmetryGroup) {P : (Fin n → ℕ) → Prop} {k : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D)
    (B : Module.Basis { μ : Fin n → ℕ // P μ } ℂ (MilnorAlgebra (invertiblePoly ℂ M)))
    (hB : ∀ μ : { μ : Fin n → ℕ // P μ },
      B μ = mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ.1 i))
    (m : ℕ) :
    invariantWeightedJacobianPiece hM H k m =
      Submodule.span ℂ (Set.range fun μ : { μ : Fin n → ℕ //
        P μ ∧ ∑ i : Fin n, k i * μ i = m ∧
          ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ } ↦
        B ⟨μ.1, μ.2.1⟩) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rcases (mem_invariantWeightedJacobianPiece_iff hM H k m x).mp hx with ⟨hxw, hxf⟩
    let Bm := monomialWeightedJacobianBasis hW B hB m
    let c := Bm.repr ⟨x, hxw⟩
    have hx_eq : x = ∑ μ ∈ c.support, c μ • B ⟨μ.1, μ.2.1⟩ := by
      have hlin := Bm.linearCombination_repr ⟨x, hxw⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      have hsum := congrArg (weightedJacobianPiece k (invertiblePoly ℂ M) m).subtype hlin.symm
      rw [map_sum] at hsum
      refine hsum.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
      rw [map_smul, Submodule.coe_subtype, coe_monomialWeightedJacobianBasis_apply, hB ⟨μ.1, μ.2.1⟩]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun μ hμ ↦ Submodule.smul_mem _ (c μ) ?_
    have hinv : ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ.1) = monomialProd ℂ μ.1 := by
      intro g hg
      have hact : expSymmetryMilnorAut hM g x =
          ∑ ν ∈ c.support,
            (c ν * ∏ j : Fin n, (complexPhaseFactor M g j : ℂ) ^ ν.1 j) • B ⟨ν.1, ν.2.1⟩ := by
        conv_lhs => rw [hx_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [map_smul, hB ⟨ν.1, ν.2.1⟩, expSymmetryMilnorAut_mkMilnor_monomialProd, smul_smul]
      have hrepr_eq := congrArg (B.coord ⟨μ.1, μ.2.1⟩) ((hxf g hg).symm.trans hact)
      conv_lhs at hrepr_eq => rw [hx_eq]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply] at hrepr_eq
      have hcoeff_eq : c μ = c μ * ∏ j : Fin n, (complexPhaseFactor M g j : ℂ) ^ μ.1 j := by
        rw [Finset.sum_eq_single μ, Finset.sum_eq_single μ] at hrepr_eq
        · simpa using hrepr_eq
        · intro ν _ hν
          have hne : (⟨ν.1, ν.2.1⟩ : { μ : Fin n → ℕ // P μ }) ≠ ⟨μ.1, μ.2.1⟩ := fun h ↦
            hν (Subtype.ext (Subtype.mk.inj h))
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
        · intro hnot; exact False.elim (hnot hμ)
        · intro ν _ hν
          have hne : (⟨ν.1, ν.2.1⟩ : { μ : Fin n → ℕ // P μ }) ≠ ⟨μ.1, μ.2.1⟩ := fun h ↦
            hν (Subtype.ext (Subtype.mk.inj h))
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
        · intro hnot; exact False.elim (hnot hμ)
      have hc_ne : c μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
      have hprod_one : ∏ j : Fin n, (complexPhaseFactor M g j : ℂ) ^ μ.1 j = 1 :=
        mul_left_cancel₀ hc_ne (by rw [mul_one]; exact hcoeff_eq.symm)
      rw [expSymmetryPolyAut_monomialProd, hprod_one, one_smul]
    exact Submodule.subset_span ⟨⟨μ.1, μ.2.1, μ.2.2, hinv⟩, rfl⟩
  · rintro _ ⟨⟨μ, hP, hwm, hinv⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, mem_invariantWeightedJacobianPiece_iff, hB ⟨μ, hP⟩]
    refine ⟨mkMilnor_mem_weightedJacobianPiece (by
        rw [← monomialProd_def ℂ μ]
        exact isWeightedHomogeneous_monomialProd ℂ (by simpa [mul_comm] using hwm)),
      fun g hg ↦ ?_⟩
    rw [← monomialProd_def ℂ μ, expSymmetryMilnorAut_mkMilnor, hinv g hg]

/-- Canonical monomial basis of `invariantWeightedJacobianPiece hM H k m` induced by a monomial
basis of `MilnorAlgebra (invertiblePoly ℂ M)`. -/
noncomputable def invariantMonomialWeightedJacobianBasis {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (H : AddSubgroup M.expSymmetryGroup) {P : (Fin n → ℕ) → Prop} {k : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D)
    (B : Module.Basis { μ : Fin n → ℕ // P μ } ℂ (MilnorAlgebra (invertiblePoly ℂ M)))
    (hB : ∀ μ : { μ : Fin n → ℕ // P μ },
      B μ = mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ.1 i))
    (m : ℕ) :
    Module.Basis { μ : Fin n → ℕ //
        P μ ∧ ∑ i : Fin n, k i * μ i = m ∧
          ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ } ℂ
      (invariantWeightedJacobianPiece hM H k m) :=
  (Module.Basis.span (B.linearIndependent.comp
    (fun μ : { μ : Fin n → ℕ //
      P μ ∧ ∑ i : Fin n, k i * μ i = m ∧
        ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ } ↦ ⟨μ.1, μ.2.1⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : { μ : Fin n → ℕ // P μ } → _) h))).map
    (LinearEquiv.ofEq _ _
      (invariantWeightedJacobianPiece_eq_span_of_monomialBasis hM H hW B hB m).symm)

/-- Dimension formula for `invariantWeightedJacobianPiece hM H k m` from a monomial basis of
`MilnorAlgebra (invertiblePoly ℂ M)`. -/
theorem finrank_invariantWeightedJacobianPiece_of_monomialBasis {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (H : AddSubgroup M.expSymmetryGroup) {P : (Fin n → ℕ) → Prop} {k : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly ℂ M).IsWeightedHomogeneous k D)
    (B : Module.Basis { μ : Fin n → ℕ // P μ } ℂ (MilnorAlgebra (invertiblePoly ℂ M)))
    (hB : ∀ μ : { μ : Fin n → ℕ // P μ },
      B μ = mkMilnor (invertiblePoly ℂ M) (∏ i : Fin n, X i ^ μ.1 i))
    (m : ℕ) :
    Module.finrank ℂ (invariantWeightedJacobianPiece hM H k m) =
      Nat.card { μ : Fin n → ℕ //
        P μ ∧ ∑ i : Fin n, k i * μ i = m ∧
          ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ } :=
  Module.finrank_eq_nat_card_basis (invariantMonomialWeightedJacobianBasis hM H hW B hB m)

end ChiralRingSubmodule

section ChiralExponentsAndPoincareDuality

/-- Canonical Fermat chiral exponent finset of weighted degree `deg`:
$\{\mu \in \mathbb{N}^n \mid (\forall i,\, \mu_i + 1 < a_i) \wedge
\sum_i k_i \mu_i = \mathrm{deg}\}$. -/
def fermatChiralExponents {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (a i)).filter fun μ ↦
    (∀ i : Fin n, μ i + 1 < a i) ∧ ∑ i : Fin n, k i * μ i = deg

@[simp, grind =]
theorem mem_fermatChiralExponents_iff {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) (μ : Fin n → ℕ) :
    μ ∈ fermatChiralExponents a k deg ↔
      (∀ i : Fin n, μ i + 1 < a i) ∧ ∑ i : Fin n, k i * μ i = deg := by
  simp only [fermatChiralExponents, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have := h.1 i
  omega

/-- Canonical loop chiral exponent finset of weighted degree `deg`:
$\{\mu \in \mathbb{N}^n \mid (\forall i,\, \mu_i < a_i) \wedge
\sum_i k_i \mu_i = \mathrm{deg}\}$. -/
def loopChiralExponents {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (a i)).filter fun μ ↦
    ∑ i : Fin n, k i * μ i = deg

@[simp, grind =]
theorem mem_loopChiralExponents_iff {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) (μ : Fin n → ℕ) :
    μ ∈ loopChiralExponents a k deg ↔
      (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, k i * μ i = deg := by
  simp [loopChiralExponents]

/-- Canonical chain chiral exponent finset of weighted degree `deg`:
$\{\mu \in \mathbb{N}^n \mid \mathrm{IsChainMilnorExponent}\, a\, \mu \wedge
\sum_i k_i \mu_i = \mathrm{deg}\}$. -/
def chainChiralExponents {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (a i)).filter fun μ ↦
    IsChainMilnorExponent a μ ∧ ∑ i : Fin n, k i * μ i = deg

@[simp, grind =]
theorem mem_chainChiralExponents_iff {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) (μ : Fin n → ℕ) :
    μ ∈ chainChiralExponents a k deg ↔
      IsChainMilnorExponent a μ ∧ ∑ i : Fin n, k i * μ i = deg := by
  simp only [chainChiralExponents, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1.lt

/-- Canonical transpose-chain chiral exponent finset of weighted degree `deg`:
$\{\mu \in \mathbb{N}^n \mid \mathrm{IsChainMilnorExponent}\, (a \circ \mathrm{rev})\,
(\mu \circ \mathrm{rev}) \wedge \sum_i k_i \mu_i = \mathrm{deg}\}$. -/
def chainTransposeChiralExponents {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (a i)).filter fun μ ↦
    IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i : Fin n, k i * μ i = deg

@[simp, grind =]
theorem mem_chainTransposeChiralExponents_iff {n : ℕ} (a k : Fin n → ℕ) (deg : ℕ)
    (μ : Fin n → ℕ) :
    μ ∈ chainTransposeChiralExponents a k deg ↔
      IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i : Fin n, k i * μ i = deg := by
  simp only [chainTransposeChiralExponents, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  simpa using h.1.lt i.rev

/-- The sub-finset of exponents in `S` whose monomials `monomialProd ℂ μ` are fixed by every
symmetry $g \in H \le G_M$. -/
noncomputable def invariantExponents {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (H : AddSubgroup M.expSymmetryGroup) (S : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) := by
  classical
  exact S.filter fun μ ↦ ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ

@[simp, grind =]
theorem mem_invariantExponents_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (H : AddSubgroup M.expSymmetryGroup) (S : Finset (Fin n → ℕ)) (μ : Fin n → ℕ) :
    μ ∈ invariantExponents M H S ↔
      μ ∈ S ∧ ∀ g ∈ H, expSymmetryPolyAut M g (monomialProd ℂ μ) = monomialProd ℂ μ := by
  classical
  simp [invariantExponents]

/-- Dimension of a weighted Jacobian piece of a Fermat polynomial equals the cardinality of
`fermatChiralExponents`. -/
theorem finrank_weightedJacobianPiece_fermat {K : Type*} [Field K] {n : ℕ}
    {a k : Fin n → ℕ} (haK : ∀ i, (a i : K) ≠ 0) (m : ℕ) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (Matrix.diagonal a)) m) =
      (fermatChiralExponents a k m).card := by
  rw [invertiblePoly_diagonal, finrank_weightedJacobianPiece_brieskornPham k a haK m]
  let e : { μ : ∀ i : Fin n, Fin (a i - 1) // ∑ i : Fin n, k i * (μ i : ℕ) = m } ≃
      fermatChiralExponents a k m :=
    { toFun := fun μ ↦ ⟨fun i ↦ (μ.1 i).1, (mem_fermatChiralExponents_iff a k m _).mpr
        ⟨fun i ↦ by have := (μ.1 i).2; omega, μ.2⟩⟩
      invFun := fun μ ↦ ⟨fun i ↦ ⟨μ.1 i, by
        have := ((mem_fermatChiralExponents_iff a k m μ.1).mp μ.2).1 i; omega⟩,
        ((mem_fermatChiralExponents_iff a k m μ.1).mp μ.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Dimension of a weighted Jacobian piece of a loop polynomial equals the cardinality of
`loopChiralExponents`. -/
theorem finrank_weightedJacobianPiece_loop {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {D : ℕ}
    (hW : (invertiblePoly K (loopExponentMatrix a)).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (loopExponentMatrix a)) m) =
      (loopChiralExponents a k m).card := by
  rw [finrank_weightedJacobianPiece_loopExponentMatrix hn ha hW m]
  let e : { μ : Fin n → ℕ // (∀ i, μ i < a i) ∧ ∑ i, k i * μ i = m } ≃
      loopChiralExponents a k m :=
    Equiv.subtypeEquivRight fun μ ↦ (mem_loopChiralExponents_iff a k m μ).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Dimension of a weighted Jacobian piece of a transpose loop polynomial equals the cardinality of
`loopChiralExponents`. -/
theorem finrank_weightedJacobianPiece_loopTranspose_card {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {D : ℕ}
    (hW : (invertiblePoly K (loopExponentMatrix a)ᵀ).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (loopExponentMatrix a)ᵀ) m) =
      (loopChiralExponents a k m).card := by
  rw [finrank_weightedJacobianPiece_loopTranspose hn ha hW m]
  let e : { μ : Fin n → ℕ // (∀ i, μ i < a i) ∧ ∑ i, k i * μ i = m } ≃
      loopChiralExponents a k m :=
    Equiv.subtypeEquivRight fun μ ↦ (mem_loopChiralExponents_iff a k m μ).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Dimension of a weighted Jacobian piece of a chain polynomial equals the cardinality of
`chainChiralExponents`. -/
theorem finrank_weightedJacobianPiece_chain {K : Type*} [Field K] {n : ℕ}
    {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {D : ℕ}
    (hW : (invertiblePoly K (chainExponentMatrix a)).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (chainExponentMatrix a)) m) =
      (chainChiralExponents a k m).card := by
  rw [finrank_weightedJacobianPiece_chainExponentMatrix ha haK hW m]
  let e : { μ : Fin n → ℕ // IsChainMilnorExponent a μ ∧ ∑ i, k i * μ i = m } ≃
      chainChiralExponents a k m :=
    Equiv.subtypeEquivRight fun μ ↦ (mem_chainChiralExponents_iff a k m μ).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Dimension of a weighted Jacobian piece of a transpose chain polynomial equals the cardinality
of `chainTransposeChiralExponents`. -/
theorem finrank_weightedJacobianPiece_chainTranspose_card {K : Type*} [Field K] {n : ℕ}
    {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0) {D : ℕ}
    (hW : (invertiblePoly K (chainExponentMatrix a)ᵀ).IsWeightedHomogeneous k D) (m : ℕ) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (chainExponentMatrix a)ᵀ) m) =
      (chainTransposeChiralExponents a k m).card := by
  rw [finrank_weightedJacobianPiece_chainTranspose ha haK hW m]
  let e : { μ : Fin n → ℕ //
      IsChainMilnorExponent (a ∘ Fin.rev) (μ ∘ Fin.rev) ∧ ∑ i, k i * μ i = m } ≃
      chainTransposeChiralExponents a k m :=
    Equiv.subtypeEquivRight fun μ ↦ (mem_chainTransposeChiralExponents_iff a k m μ).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma finrank_chiralRing_fin5_aux (f : ℕ → ℕ) (d : ℕ)
    (h0 : f 0 = 1) (h3 : f (3 * d) = 1) (h2 : f (2 * d) = f d) :
    ∑ m : Fin 4, f (m.1 * d) = 2 * f d + 2 := by
  rw [Fin.sum_univ_four]
  have hval3 : (3 : Fin 4).1 = 3 := rfl
  simp only [Fin.val_zero, zero_mul, Fin.val_one, one_mul, Fin.val_two, hval3, h0, h2, h3]
  omega

/-- Degree-$0$ dimension for a canonical Fermat polynomial with positive weights. -/
theorem finrank_weightedJacobianPiece_fermat_zero {K : Type*} [Field K] {n : ℕ}
    {a k : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (hk : ∀ i, 0 < k i) :
    Module.finrank K (weightedJacobianPiece k (invertiblePoly K (Matrix.diagonal a)) 0) = 1 := by
  rw [finrank_weightedJacobianPiece_fermat haK 0]
  have hsing : fermatChiralExponents a k 0 = {0} := by
    ext μ
    rw [mem_fermatChiralExponents_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
    · have h0 := (Finset.sum_eq_zero_iff.mp h.2) i (Finset.mem_univ i)
      exact (mul_eq_zero.mp h0).resolve_left (hk i).ne'
    · rintro rfl
      exact ⟨fun i ↦ by have := ha i; simp; omega, by simp⟩
  rw [hsing, Finset.card_singleton]

/-- Poincaré duality symmetry for weighted Jacobian pieces of a Fermat polynomial:
$\dim_K R^{n D - 2 \sum_i k_i - m}(W_{\mathrm{diag}(a)}) = \dim_K R^m(W_{\mathrm{diag}(a)})$. -/
theorem finrank_weightedJacobianPiece_fermat_symm {K : Type*} [Field K] {n : ℕ}
    {a k : Fin n → ℕ} {D : ℕ} (haK : ∀ i, (a i : K) ≠ 0)
    (hw : ∀ i, a i * k i = D) {m : ℕ} (hm : m + 2 * ∑ i : Fin n, k i ≤ n * D) :
    Module.finrank K
        (weightedJacobianPiece k (invertiblePoly K (Matrix.diagonal a))
          (n * D - 2 * ∑ i : Fin n, k i - m)) =
      Module.finrank K (weightedJacobianPiece k (invertiblePoly K (Matrix.diagonal a)) m) := by
  rw [finrank_weightedJacobianPiece_fermat haK, finrank_weightedJacobianPiece_fermat haK]
  have hsum_ak : ∑ i : Fin n, k i * a i = n * D := by
    calc
      ∑ i : Fin n, k i * a i = ∑ _i : Fin n, D :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hw i]
      _ = n * D := by simp
  have hdual_sum : ∀ μ : Fin n → ℕ, (∀ i, μ i + 1 < a i) →
      ∑ i : Fin n, k i * μ i + ∑ i : Fin n, k i * (a i - 2 - μ i) + 2 * ∑ i : Fin n, k i =
        n * D := by
    intro μ hμ
    rw [← hsum_ak, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hμ i
    have hsub : μ i + (a i - 2 - μ i) + 2 = a i := by omega
    calc
      k i * μ i + k i * (a i - 2 - μ i) + 2 * k i = k i * (μ i + (a i - 2 - μ i) + 2) := by ring
      _ = k i * a i := by rw [hsub]
  refine Finset.card_bij (fun μ _ ↦ fun i ↦ a i - 2 - μ i) ?_ ?_ ?_
  · intro μ hμ
    rw [mem_fermatChiralExponents_iff] at hμ ⊢
    have hs := hdual_sum μ hμ.1
    exact ⟨fun i ↦ by have := hμ.1 i; omega, by omega⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ h
    rw [mem_fermatChiralExponents_iff] at hμ₁ hμ₂
    ext i
    have hi₁ := hμ₁.1 i; have hi₂ := hμ₂.1 i
    have hi := congrFun h i
    omega
  · intro ν hν
    rw [mem_fermatChiralExponents_iff] at hν
    refine ⟨fun i ↦ a i - 2 - ν i, ?_, ?_⟩
    · rw [mem_fermatChiralExponents_iff]
      have hs := hdual_sum ν hν.1
      exact ⟨fun i ↦ by have := hν.1 i; omega, by omega⟩
    · ext i; dsimp only; have := hν.1 i; omega

private lemma finrank_chiralRingSubmodule_fin5_of_symm {K : Type*} [Field K]
    {k : Fin 5 → ℕ} {d : ℕ} {W : MvPolynomial (Fin 5) K}
    (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i) (hW : W.IsWeightedHomogeneous k d)
    (h0 : Module.finrank K (weightedJacobianPiece k W 0) = 1)
    (hsym : ∀ m, m + 2 * ∑ i : Fin 5, k i ≤ 5 * d →
      Module.finrank K (weightedJacobianPiece k W (5 * d - 2 * ∑ i : Fin 5, k i - m)) =
        Module.finrank K (weightedJacobianPiece k W m)) :
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 := by
  have hd_pos : 0 < d := by
    rw [hd]; exact Finset.sum_pos (fun i _ ↦ hk i) Finset.univ_nonempty
  rw [finrank_chiralRingSubmodule_eq_sum hW (fun i ↦ (hk i).ne') hd_pos]
  have h3 : Module.finrank K (weightedJacobianPiece k W (3 * d)) = 1 := by
    have h := hsym 0 (by omega)
    rwa [show 5 * d - 2 * ∑ i : Fin 5, k i - 0 = 3 * d by omega, h0] at h
  have h2 : Module.finrank K (weightedJacobianPiece k W (2 * d)) =
      Module.finrank K (weightedJacobianPiece k W d) := by
    have h := hsym d (by omega)
    rwa [show 5 * d - 2 * ∑ i : Fin 5, k i - d = 2 * d by omega] at h
  exact finrank_chiralRing_fin5_aux (fun m ↦ Module.finrank K (weightedJacobianPiece k W m))
    d h0 h3 h2

/-- Chiral ring dimension formula $\dim_K R(W_{\mathrm{diag}(a)}) = 2 h + 2$ for a five-variable
Calabi–Yau Fermat polynomial. -/
theorem finrank_chiralRingSubmodule_fermat {K : Type*} [Field K]
    {a k : Fin 5 → ℕ} {d : ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i) (hw : ∀ i, a i * k i = d) :
    let W := invertiblePoly K (Matrix.diagonal a)
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 := by
  have hW : (invertiblePoly K (Matrix.diagonal a)).IsWeightedHomogeneous k d := by
    rw [invertiblePoly_def]
    refine Submodule.sum_mem (weightedHomogeneousSubmodule K k d) fun i _ ↦ ?_
    rw [← monomialProd_def K (fun j ↦ Matrix.diagonal a i j)]
    refine isWeightedHomogeneous_monomialProd K ?_
    simp [Matrix.diagonal_apply, hw i]
  exact finrank_chiralRingSubmodule_fin5_of_symm hk hd hW
    (finrank_weightedJacobianPiece_fermat_zero (K := K) ha haK hk)
    fun m hm ↦ finrank_weightedJacobianPiece_fermat_symm (K := K) haK hw hm

/-- Chiral ring dimension formula $\dim_K R(W_{L(a)}) = 2 h + 2$ for a five-variable Calabi–Yau
loop polynomial. -/
theorem finrank_chiralRingSubmodule_loop {K : Type*} [Field K] [CharZero K]
    {a k : Fin 5 → ℕ} {d : ℕ} (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i)
    (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly K (loopExponentMatrix a)).IsWeightedHomogeneous k d) :
    let W := invertiblePoly K (loopExponentMatrix a)
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 :=
  finrank_chiralRingSubmodule_fin5_of_symm hk hd hW
    (finrank_weightedJacobianPiece_loopExponentMatrix_zero (by decide : 2 ≤ 5) ha hW hk)
    fun m hm ↦ by
      rw [show 5 * d - 2 * ∑ i : Fin 5, k i - m = 5 * d - (m + 2 * ∑ i : Fin 5, k i) by omega]
      exact finrank_weightedJacobianPiece_loopExponentMatrix_symm (by decide : 2 ≤ 5) ha hW hm

/-- Chiral ring dimension formula $\dim_K R(W_{L(a)^{\mathsf{T}}}) = 2 h + 2$ for a five-variable
Calabi–Yau transpose loop polynomial. -/
theorem finrank_chiralRingSubmodule_loopTranspose {K : Type*} [Field K] [CharZero K]
    {a k : Fin 5 → ℕ} {d : ℕ} (ha : ∀ i, 2 ≤ a i) (hk : ∀ i, 0 < k i)
    (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly K (loopExponentMatrix a)ᵀ).IsWeightedHomogeneous k d) :
    let W := invertiblePoly K (loopExponentMatrix a)ᵀ
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 :=
  finrank_chiralRingSubmodule_fin5_of_symm hk hd hW
    (finrank_weightedJacobianPiece_loopTranspose_zero (by decide : 2 ≤ 5) ha hW hk)
    fun m hm ↦ by
      rw [show 5 * d - 2 * ∑ i : Fin 5, k i - m = 5 * d - (m + 2 * ∑ i : Fin 5, k i) by omega]
      exact finrank_weightedJacobianPiece_loopTranspose_symm (by decide : 2 ≤ 5) ha hW hm

/-- Chiral ring dimension formula $\dim_K R(W_{C(a)}) = 2 h + 2$ for a five-variable Calabi–Yau
chain polynomial. -/
theorem finrank_chiralRingSubmodule_chain {K : Type*} [Field K]
    {a k : Fin 5 → ℕ} {d : ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly K (chainExponentMatrix a)).IsWeightedHomogeneous k d) :
    let W := invertiblePoly K (chainExponentMatrix a)
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 :=
  finrank_chiralRingSubmodule_fin5_of_symm hk hd hW
    (finrank_weightedJacobianPiece_chainExponentMatrix_zero (K := K) ha hk)
    fun _ hm ↦ (finrank_weightedJacobianPiece_chainExponentMatrix_symm ha haK hW hm).symm

/-- Chiral ring dimension formula $\dim_K R(W_{C(a)^{\mathsf{T}}}) = 2 h + 2$ for a five-variable
Calabi–Yau transpose chain polynomial. -/
theorem finrank_chiralRingSubmodule_chainTranspose {K : Type*} [Field K]
    {a k : Fin 5 → ℕ} {d : ℕ} (ha : ∀ i, 2 ≤ a i) (haK : ∀ i, (a i : K) ≠ 0)
    (hk : ∀ i, 0 < k i) (hd : d = ∑ i : Fin 5, k i)
    (hW : (invertiblePoly K (chainExponentMatrix a)ᵀ).IsWeightedHomogeneous k d) :
    let W := invertiblePoly K (chainExponentMatrix a)ᵀ
    Module.finrank K (chiralRingSubmodule k d W) =
      2 * Module.finrank K (weightedJacobianPiece k W d) + 2 :=
  finrank_chiralRingSubmodule_fin5_of_symm hk hd hW
    (finrank_weightedJacobianPiece_chainTranspose_zero (K := K) ha hk)
    fun _ hm ↦ (finrank_weightedJacobianPiece_chainTranspose_symm ha haK hW hm).symm

end ChiralExponentsAndPoincareDuality

end Papers.arxiv_2012_03320
