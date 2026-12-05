module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.BasisSVD
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Parameter-Dependent Bases via K-Means, K-SVD, and Neural Classifiers

Sections 4 (`\label{sec:K-SVD}`, L430–680) and 6 (L1227–1236) of Alberto Bemporad and Gionata
Cimini, *"Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems"*,
`arXiv:2012.10423v1`: least-squares subspace projection loss (`subspaceProjLoss`), optimizer-space
$K$-means (`algo:K-means`) with finite convergence and collinearity counterexample, the $K$-SVD
algorithm (`algo:K-basis`) with monotone energy descent, finite termination `≤ K ^ M`, generalized
centroidal Voronoi tessellation (`IsIndexedGenCVT`) local optimality (`th:convergence`), tail
singular-value energy identity, variable-dimension bases (`rmk:k-svd-different-size`), explicit
piecewise-affine mpQP QR realization (`rmk:explicit`), and sigmoidal one-to-all neural network
classifiers (`ex:suboptimality-SVD` and Section 6).

## Main declarations & source correspondence

- Least-squares projection loss (`\eqref{eq:K-basis-reassignment}`, L524–527): `subspaceProjLoss`,
  `subspaceProjLoss_nonneg`, `norm_sub_mulVec_sub_sq_eq_subspaceProjLoss_add`,
  `subspaceProjLoss_le_recon`, `norm_sub_mulVec_sub_sq_eq_subspaceProjLoss`,
  `subspaceProjLoss_eq_iInf`.
- Algorithm 1 (`\label{algo:K-means}`, L437–496): `sqEuclidLoss`, `clusterMean`, `kmeansStep`,
  `isIndexedGenCentroid_clusterMean`, `kmeans_convergence`,
  `exists_collinear_kmeans_vs_subspaceProjLoss`.
- Algorithm 2 (`\label{algo:K-basis}`) & Theorem `\label{th:convergence}` (L498–645):
  `clusterSamples`, `ksvdClusterUpdate`, `ksvdClusterUpdate_isUnitaryCols`,
  `ksvdClusterUpdate_fst_eq_sampleMean`, `ksvdClusterUpdate_isIndexedGenCentroid`,
  `ksvdClusterUpdate_recon_le_any`, `sum_ksvd_loss_eq_sum_sq_singularValues`, `ksvdEnergy`,
  `ksvdClusterParams`, `ksvdAlgoStep`, `antitone_ksvdEnergy`, `ksvd_convergence`,
  `th_convergence`, `exists_counterexample_ksvd_svd_missing_transpose`.
- Remarks `\label{rmk:k-svd-different-size}` & `\label{rmk:explicit}` (L652–661):
  `heteroSubspaceProjLoss`, `heteroKsvdEnergy`, `heteroKsvdClusterParams`,
  `heteroKsvdAlgoStep`, `antitone_heteroKsvdEnergy`, `heteroKsvd_convergence`,
  `mpqpExplicitBasis`, `mpqpExplicitCoords`, `mpqpExplicit_reproduces_on_polyhedron`,
  `exists_counterexample_rmk_explicit_zero_pad_dims`.
- Neural classifiers (`\label{ex:suboptimality-SVD}` & Section 6, L646–670, L1227–1236):
  `binaryCrossEntropy`, `binaryCrossEntropy_nonneg`, `sigmoidANNClassifier`,
  `sigmoidANNClassifier_pos`, `sigmoidANNClassifier_lt_one`, `continuous_sigmoidANNClassifier`,
  `oneToAllArgmax`, `le_oneToAllArgmax`, `oneToAllArgmax_eq_of_strict`,
  `exSuboptimalitySVDClassifier`, `exSuboptimalitySVDClassifier_paramCount`,
  `cstrClassifier`, `cstrClassifier_paramCount`.

## Formalization Notes

1. **Missing transpose in `\eqref{eq:K-basis-SVD}` (`arXiv:2012.10423v1`, L514)**: Eq. `(18)`
   prints `S_j = [U_1^j U_2^j] diag(Σ_1^j, Σ_2^j) [Φ_j V_2^j]`, omitting the transpose on
   `[Φ_j V_2^j]` (`exists_counterexample_ksvd_svd_missing_transpose`).
2. **Reversed subscript `0_{p-m}` in Remark `\ref{rmk:explicit}` (`arXiv:2012.10423v1`, L655)**:
   under `m ≥ p`, the zero-padding blocks in `Φ_j = [Q_j 0_{m-p}]` and `v = [(R_j θ)' 0_{m-p}]'`
   have `m - p` columns/entries rather than `p - m`
   (`exists_counterexample_rmk_explicit_zero_pad_dims`).
3. **Classifier parameter count in Section 6 (`arXiv:2012.10423v1`, L1228–1229)**: a network
   with 5 inputs (`θ ∈ ℝ^5`) and hidden layers `[10, 10, 6]` has `243` parameters rather than
   the `281` parameters of the `[4, 10, 10, 10, 1]` network in Example `ex:suboptimality-SVD`
   (`cstrClassifier_paramCount`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Least-squares subspace projection loss -/

section SubspaceProjLoss

variable {n m : ℕ}

/-- Minimum squared Euclidean residual `‖(s - φ₀) - Φ *ᵥ (Φᵀ *ᵥ (s - φ₀))‖₂²` of approximating
`s : Fin n → ℝ` on the affine subspace `φ₀ + range Φ` (`\eqref{eq:K-basis-reassignment}`). -/
noncomputable def subspaceProjLoss (s : Fin n → ℝ)
    (pair : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((s - pair.1) - pair.2 *ᵥ (pair.2ᵀ *ᵥ (s - pair.1)))‖ ^ 2

/-- Definitional formula for `subspaceProjLoss`. -/
theorem subspaceProjLoss_def (s : Fin n → ℝ)
    (pair : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ) :
    subspaceProjLoss s pair =
      ‖WithLp.toLp 2 ((s - pair.1) - pair.2 *ᵥ (pair.2ᵀ *ᵥ (s - pair.1)))‖ ^ 2 := rfl

@[simp, grind =]
theorem subspaceProjLoss_apply (s : Fin n → ℝ) (φ₀ : Fin n → ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) :
    subspaceProjLoss s (φ₀, Φ) =
      ‖WithLp.toLp 2 ((s - φ₀) - Φ *ᵥ (Φᵀ *ᵥ (s - φ₀)))‖ ^ 2 := rfl

/-- `subspaceProjLoss` is everywhere nonnegative. -/
theorem subspaceProjLoss_nonneg (s : Fin n → ℝ)
    (pair : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ subspaceProjLoss s pair := sq_nonneg _

private lemma transpose_mul_eq_one_of_isUnitaryCols {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) : Φᵀ * Φ = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hΦ

private lemma inner_proj_perp_mulVec_eq_zero {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) (y : Fin n → ℝ) (d : Fin m → ℝ) :
    ⟪WithLp.toLp 2 (y - Φ *ᵥ (Φᵀ *ᵥ y)), WithLp.toLp 2 (Φ *ᵥ d)⟫_ℝ = 0 := by
  have horth : Φᵀ *ᵥ (y - Φ *ᵥ (Φᵀ *ᵥ y)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, transpose_mul_eq_one_of_isUnitaryCols hΦ,
      Matrix.one_mulVec, sub_self]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin n, (Φ *ᵥ d) i * (y - Φ *ᵥ (Φᵀ *ᵥ y)) i
      = ∑ i : Fin n, ∑ j : Fin m, d j * (Φᵀ j i * (y - Φ *ᵥ (Φᵀ *ᵥ y)) i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.transpose_apply]; ring
    _ = ∑ j : Fin m, d j * (Φᵀ *ᵥ (y - Φ *ᵥ (Φᵀ *ᵥ y))) j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = 0 := by simp only [horth, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma norm_mulVec_sq_eq_of_isUnitaryCols {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) (d : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Φ *ᵥ d)‖ ^ 2 = ‖WithLp.toLp 2 d‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  calc ∑ i : Fin n, (Φ *ᵥ d) i * (Φ *ᵥ d) i
      = ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m, d j * ((Φᵀ j i * Φ i k) * d k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
            Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin m, ∑ k : Fin m, d j * ((Φᵀ * Φ) j k * d k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ j : Fin m, d j * d j := by
          rw [transpose_mul_eq_one_of_isUnitaryCols hΦ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro k _ hk; simp [Ne.symm hk]

/-- **Pythagorean subspace projection identity.** When `Φ` has orthonormal columns, the squared
reconstruction error `‖s - Φ *ᵥ v - φ₀‖₂²` splits orthogonally into `subspaceProjLoss s (φ₀, Φ)`
plus `‖Φᵀ *ᵥ (s - φ₀) - v‖₂²`. -/
theorem norm_sub_mulVec_sub_sq_eq_subspaceProjLoss_add {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) (s φ₀ : Fin n → ℝ) (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (s - Φ *ᵥ v - φ₀)‖ ^ 2 =
      subspaceProjLoss s (φ₀, Φ) + ‖WithLp.toLp 2 (Φᵀ *ᵥ (s - φ₀) - v)‖ ^ 2 := by
  let r : Fin n → ℝ := (s - φ₀) - Φ *ᵥ (Φᵀ *ᵥ (s - φ₀))
  let d : Fin m → ℝ := Φᵀ *ᵥ (s - φ₀) - v
  have hdecomp : WithLp.toLp 2 (s - Φ *ᵥ v - φ₀) =
      WithLp.toLp 2 r + WithLp.toLp 2 (Φ *ᵥ d) := by
    ext i
    change s i - (Φ *ᵥ v) i - φ₀ i = r i + (Φ *ᵥ d) i
    dsimp only [r, d, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdecomp, norm_add_sq_real, inner_proj_perp_mulVec_eq_zero hΦ (s - φ₀) d,
    norm_mulVec_sq_eq_of_isUnitaryCols hΦ d]
  simp only [subspaceProjLoss_apply, r, d, mul_zero, add_zero]

/-- For orthonormal-column `Φ`, `subspaceProjLoss s (φ₀, Φ)` lower-bounds `‖s - Φ *ᵥ v - φ₀‖₂²`
for every coordinate vector `v : Fin m → ℝ`. -/
theorem subspaceProjLoss_le_recon {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) (s φ₀ : Fin n → ℝ) (v : Fin m → ℝ) :
    subspaceProjLoss s (φ₀, Φ) ≤ ‖WithLp.toLp 2 (s - Φ *ᵥ v - φ₀)‖ ^ 2 := by
  rw [norm_sub_mulVec_sub_sq_eq_subspaceProjLoss_add hΦ s φ₀ v]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The least-squares coordinate vector `v = Φᵀ *ᵥ (s - φ₀)` achieves `subspaceProjLoss`. -/
theorem norm_sub_mulVec_sub_sq_eq_subspaceProjLoss (s φ₀ : Fin n → ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) :
    ‖WithLp.toLp 2 (s - Φ *ᵥ (Φᵀ *ᵥ (s - φ₀)) - φ₀)‖ ^ 2 = subspaceProjLoss s (φ₀, Φ) := by
  rw [subspaceProjLoss_apply]
  congr 2; ext i; simp only [Pi.sub_apply]; ring

/-- **Variational characterization of `subspaceProjLoss`.** For orthonormal-column `Φ`,
`subspaceProjLoss s (φ₀, Φ)` equals the infimum of `‖s - Φ *ᵥ v - φ₀‖₂²` over `v : Fin m → ℝ`. -/
theorem subspaceProjLoss_eq_iInf {Φ : Matrix (Fin n) (Fin m) ℝ}
    (hΦ : Φ.IsUnitaryCols) (s φ₀ : Fin n → ℝ) :
    subspaceProjLoss s (φ₀, Φ) = ⨅ v : Fin m → ℝ, ‖WithLp.toLp 2 (s - Φ *ᵥ v - φ₀)‖ ^ 2 := by
  refine le_antisymm (le_ciInf fun v ↦ subspaceProjLoss_le_recon hΦ s φ₀ v) ?_
  have hbdd : BddBelow (Set.range fun v : Fin m → ℝ ↦ ‖WithLp.toLp 2 (s - Φ *ᵥ v - φ₀)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨v, rfl⟩; exact sq_nonneg _⟩
  exact (ciInf_le hbdd (Φᵀ *ᵥ (s - φ₀))).trans
    (norm_sub_mulVec_sub_sq_eq_subspaceProjLoss s φ₀ Φ).le

end SubspaceProjLoss

/-! ### 2. Shared finite-state generalized Lloyd convergence & Algorithm 1 (`algo:K-means`) -/

section LloydFiniteConvergence

private lemma lloydGenStep_iterate_snd_eq {U G : Type*} {M K : ℕ} [NeZero K]
    (loss : U → G → ℝ) (u : Fin M → U) (φ : Fin K → Finset (Fin M) → G)
    (state₀ : (Fin M → Fin K) × (Fin K → G)) (t : ℕ) :
    ((ProbabilityTheory.lloydGenStep loss u φ)^[t + 1] state₀).2 =
      fun k ↦ φ k (ProbabilityTheory.clusterFiber
        ((ProbabilityTheory.lloydGenStep loss u φ)^[t + 1] state₀).1 k) := by
  rw [Function.iterate_succ_apply']; rfl

private lemma lloydGenStep_terminates_and_cvt {U G : Type*} {M K : ℕ} [NeZero K]
    {loss : U → G → ℝ} {u : Fin M → U} {A : Fin K → Set G}
    {φ : Fin K → Finset (Fin M) → G} {state₀ : (Fin M → Fin K) × (Fin K → G)}
    (hg₀ : ∀ k : Fin K, state₀.2 k ∈ A k)
    (hcent : ∀ (k : Fin K) (s : Finset (Fin M)),
      ProbabilityTheory.IsIndexedGenCentroid loss u (A k) s (φ k s)) :
    let step := ProbabilityTheory.lloydGenStep loss u φ
    (∃ t ≤ K ^ M, step^[t + 1] state₀ = step^[t] state₀) ∧
      step^[K ^ M + 1] state₀ = step^[K ^ M] state₀ ∧
      ProbabilityTheory.IsGenCVTStopped loss u φ (step^[K ^ M] state₀) ∧
      ProbabilityTheory.IsIndexedGenCVT loss u A
        (step^[K ^ M] state₀).1 (step^[K ^ M] state₀).2 := by
  intro step
  let c : ℕ → Fin M → Fin K := fun t ↦ (step^[t] state₀).1
  let g : ℕ → Fin K → G := fun t ↦ (step^[t] state₀).2
  let E : ℕ → ℝ := fun t ↦ ProbabilityTheory.indexedGenCVTEnergy loss u (c t) (g t)
  have hanti : Antitone E := ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate hg₀ hcent
  have hadm : ∀ t : ℕ, ∀ k : Fin K, g t k ∈ A k := fun t ↦ by
    induction t with
    | zero => exact hg₀
    | succ t _ =>
      intro k
      change ((ProbabilityTheory.lloydGenStep loss u φ)^[t + 1] state₀).2 k ∈ A k
      rw [lloydGenStep_iterate_snd_eq]
      exact (hcent k _).1
  have hcard : Fintype.card (Fin M → Fin K) < Fintype.card (Fin (K ^ M + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨a, b, hab, hcab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (K ^ M + 1) ↦ c (r.1 + 1)) hcard
  have hlt_or : a.1 < b.1 ∨ b.1 < a.1 :=
    lt_or_gt_of_ne fun h ↦ hab (Fin.ext h)
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt, ht₂_le, hct⟩ :
      ∃ t₁ t₂ : ℕ, 1 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ K ^ M + 1 ∧ c t₁ = c t₂ := by
    rcases hlt_or with hlt | hgt
    · exact ⟨a.1 + 1, b.1 + 1, by omega, by omega, by omega, hcab⟩
    · exact ⟨b.1 + 1, a.1 + 1, by omega, by omega, by omega, hcab.symm⟩
  have hstate_eq_of_c_eq : ∀ {s₁ s₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ → c s₁ = c s₂ →
      step^[s₁] state₀ = step^[s₂] state₀ := by
    intro s₁ s₂ hs₁ hs₂ hcs
    obtain ⟨r₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₁ ≠ 0)
    obtain ⟨r₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s₂ ≠ 0)
    ext1
    · exact hcs
    · rw [lloydGenStep_iterate_snd_eq, lloydGenStep_iterate_snd_eq]
      dsimp only [c] at hcs; rw [hcs]
  have hEt : E t₁ = E t₂ := by
    dsimp only [E, c, g]; rw [hstate_eq_of_c_eq ht₁_pos (by omega) hct]
  have hstep_le : ∀ s : ℕ, t₁ ≤ s → s < t₂ → ∀ i : Fin M, c (s + 1) i ≤ c s i := by
    intro s hs₁ hs₂ i
    have hc_succ_eq : c (s + 1) = ProbabilityTheory.genVoronoiAssign loss (g s) ∘ u := by
      dsimp only [c, g]; rw [Function.iterate_succ_apply' step s state₀]; rfl
    have hEs : E (s + 1) = E s := by
      refine le_antisymm (hanti (Nat.le_succ s)) ?_
      calc E s ≤ E t₁ := hanti hs₁
        _ = E t₂ := hEt
        _ ≤ E (s + 1) := hanti (by omega)
    have hvor : ProbabilityTheory.indexedGenCVTEnergy loss u (c (s + 1)) (g s) ≤ E s := by
      rw [hc_succ_eq]
      exact ProbabilityTheory.indexedGenCVTEnergy_voronoi_le
        (ProbabilityTheory.isGenVoronoiAssignment_comp_genVoronoiAssign loss (g s) u)
    have hcent_s : E (s + 1) ≤
        ProbabilityTheory.indexedGenCVTEnergy loss u (c (s + 1)) (g s) := by
      change ProbabilityTheory.indexedGenCVTEnergy loss u (c (s + 1)) (g (s + 1)) ≤ _
      rw [show g (s + 1) = fun k ↦ φ k (ProbabilityTheory.clusterFiber (c (s + 1)) k) from
        lloydGenStep_iterate_snd_eq loss u φ state₀ s]
      exact ProbabilityTheory.indexedGenCVTEnergy_centroid_le (hadm s) fun k ↦ hcent k _
    have hsum_eq : ∑ j : Fin M, loss (u j) (g s (c (s + 1) j)) =
        ∑ j : Fin M, loss (u j) (g s (c s j)) := by
      rw [← ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign,
        ← ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign]
      linarith
    have hdiff_zero : ∑ j ∈ Finset.univ,
        (loss (u j) (g s (c s j)) - loss (u j) (g s (c (s + 1) j))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm_eq : loss (u i) (g s (c s i)) = loss (u i) (g s (c (s + 1) i)) := by
      rw [hc_succ_eq] at hdiff_zero ⊢
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
        (ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign loss (g s) (u j) (c s j))).mp
        hdiff_zero i (Finset.mem_univ i)
      exact sub_eq_zero.mp h0
    rw [hc_succ_eq] at hterm_eq ⊢
    have hcell : ProbabilityTheory.IsInGenVoronoiCell loss (g s) (c s i) (u i) := fun k ↦
      hterm_eq.trans_le
        (ProbabilityTheory.isInGenVoronoiCell_genVoronoiAssign loss (g s) (u i) k)
    exact ProbabilityTheory.genVoronoiAssign_le_of_isInGenVoronoiCell loss (g s) hcell
  have hmono : ∀ d : ℕ, t₁ + d ≤ t₂ → ∀ i : Fin M, c (t₁ + d) i ≤ c t₁ i := by
    intro d
    induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih =>
      intro hd i
      exact (hstep_le (t₁ + d) (by omega) (by omega) i).trans (ih (by omega) i)
  have hc_succ : c (t₁ + 1) = c t₁ := by
    ext i
    have h1 : c (t₁ + 1) i ≤ c t₁ i := hmono 1 (by omega) i
    have h2 : c t₂ i ≤ c (t₁ + 1) i := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : t₁ + 1 ≤ t₂)
      have hsub : ∀ r : ℕ, t₁ + 1 + r ≤ t₂ → ∀ j : Fin M, c (t₁ + 1 + r) j ≤ c (t₁ + 1) j := by
        intro r
        induction r with
        | zero => intro _ _; exact le_rfl
        | succ r ihr =>
          intro hr j
          exact (hstep_le (t₁ + 1 + r) (by omega) (by omega) j).trans (ihr (by omega) j)
      rw [hd]; exact hsub d (by omega) i
    rw [← hct] at h2
    exact le_antisymm h1 h2
  have hfix_t₁ : step^[t₁ + 1] state₀ = step^[t₁] state₀ :=
    hstate_eq_of_c_eq (by omega) ht₁_pos hc_succ
  have hfix_all : ∀ r : ℕ, step^[t₁ + r] state₀ = step^[t₁] state₀ := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' step t₁ state₀, hfix_t₁]
  have hfix_KM : step^[K ^ M + 1] state₀ = step^[K ^ M] state₀ := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : t₁ ≤ K ^ M)
    rw [show K ^ M + 1 = t₁ + (r + 1) by omega, hr, hfix_all (r + 1), hfix_all r]
  have hstop : ProbabilityTheory.IsGenCVTStopped loss u φ (step^[K ^ M] state₀) := by
    rw [ProbabilityTheory.isGenCVTStopped_iff]
    change step (step^[K ^ M] state₀) = step^[K ^ M] state₀
    rwa [← Function.iterate_succ_apply' step (K ^ M) state₀]
  exact ⟨⟨t₁, by omega, hfix_t₁⟩, hfix_KM, hstop,
    ProbabilityTheory.isIndexedGenCVT_of_isGenCVTStopped hstop hcent⟩

end LloydFiniteConvergence

section KMeansOptimizerSpace

variable {M n m K : ℕ}

/-- Squared Euclidean distance `‖s - φ₀‖₂²` in optimizer space (`\eqref{algo:K-means-reassignment}`,
L456). -/
noncomputable def sqEuclidLoss (s φ₀ : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (s - φ₀)‖ ^ 2

/-- Definitional formula for `sqEuclidLoss`. -/
theorem sqEuclidLoss_def (s φ₀ : Fin n → ℝ) :
    sqEuclidLoss s φ₀ = ‖WithLp.toLp 2 (s - φ₀)‖ ^ 2 := rfl

@[simp, grind =]
theorem sqEuclidLoss_apply (s φ₀ : Fin n → ℝ) :
    sqEuclidLoss s φ₀ = ‖WithLp.toLp 2 (s - φ₀)‖ ^ 2 := rfl

/-- Guarded cluster centroid `(I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i`, returning `0` when
`I_j = ∅` (Step 2.1.2 of Algorithm `\ref{algo:K-means}`, L450). -/
noncomputable def clusterMean (sStar : Fin M → Fin n → ℝ) (I_j : Finset (Fin M)) : Fin n → ℝ :=
  if I_j.Nonempty then (I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i else 0

/-- Definitional formula for `clusterMean`. -/
theorem clusterMean_def (sStar : Fin M → Fin n → ℝ) (I_j : Finset (Fin M)) :
    clusterMean sStar I_j =
      if I_j.Nonempty then (I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i else 0 := rfl

@[simp, grind =]
theorem clusterMean_empty (sStar : Fin M → Fin n → ℝ) :
    clusterMean sStar (∅ : Finset (Fin M)) = 0 := by simp [clusterMean_def]

theorem clusterMean_of_nonempty (sStar : Fin M → Fin n → ℝ) {I_j : Finset (Fin M)}
    (hI : I_j.Nonempty) :
    clusterMean sStar I_j = (I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i := ite_eq_left hI

/-- `clusterMean sStar I_j` is an indexed generalized centroid for `sqEuclidLoss` on `Set.univ`. -/
theorem isIndexedGenCentroid_clusterMean (sStar : Fin M → Fin n → ℝ) (I_j : Finset (Fin M)) :
    ProbabilityTheory.IsIndexedGenCentroid sqEuclidLoss sStar Set.univ I_j
      (clusterMean sStar I_j) := by
  refine ⟨Set.mem_univ _, fun μ _ ↦ ?_⟩
  by_cases hI : I_j.Nonempty
  · have hcent := I_j.centroid_vsub_eq_smul_sum_vsub ℝ
      (p := fun i : Fin M ↦ WithLp.toLp 2 (sStar i)) hI 0
    simp only [vsub_eq_sub, sub_zero] at hcent
    have hmean : WithLp.toLp 2 (clusterMean sStar I_j) =
        I_j.centroid ℝ (fun i : Fin M ↦ WithLp.toLp 2 (sStar i)) := by
      rw [clusterMean_of_nonempty sStar hI, hcent]
      ext j; simp [Finset.sum_apply]
    have hw := ProbabilityTheory.clusterWCSS_centroid_le I_j
      (fun i : Fin M ↦ WithLp.toLp 2 (sStar i)) (WithLp.toLp 2 μ)
    rw [← hmean] at hw
    have hnorm : ∀ a b : Fin n → ℝ,
        ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ‖WithLp.toLp 2 (a - b)‖ ^ 2 := fun _ _ ↦ rfl
    simpa only [ProbabilityTheory.indexedGenClusterLoss_apply, ProbabilityTheory.clusterWCSS_apply,
      sqEuclidLoss_apply, hnorm] using hw
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- One iteration of Algorithm `\ref{algo:K-means}` (L447–460) in optimizer space via
`ProbabilityTheory.lloydGenStep`. -/
noncomputable def kmeansStep [NeZero K] (sStar : Fin M → Fin n → ℝ)
    (state : (Fin M → Fin K) × (Fin K → Fin n → ℝ)) :
    (Fin M → Fin K) × (Fin K → Fin n → ℝ) :=
  ProbabilityTheory.lloydGenStep sqEuclidLoss sStar (fun _ I_j ↦ clusterMean sStar I_j) state

/-- **Convergence of Algorithm 1 (`algo:K-means`) and post-convergence SVD basis extraction.**
Starting from any `(c₀, φ₀Init)`, `kmeansStep` terminates in at most `K ^ M` steps at an indexed
generalized centroidal Voronoi tessellation `(c*, φ₀*)`, and extracting `pcaBasis` on each final
cluster yields `K` orthonormal-column `m`-bases (Step 4.1, L462–467). -/
theorem kmeans_convergence [NeZero K] (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (state₀ : (Fin M → Fin K) × (Fin K → Fin n → ℝ)) :
    (∃ t ≤ K ^ M, (kmeansStep sStar)^[t + 1] state₀ = (kmeansStep sStar)^[t] state₀) ∧
      (kmeansStep sStar)^[K ^ M + 1] state₀ = (kmeansStep sStar)^[K ^ M] state₀ ∧
      ProbabilityTheory.IsIndexedGenCVT sqEuclidLoss sStar (fun _ ↦ Set.univ)
        ((kmeansStep sStar)^[K ^ M] state₀).1 ((kmeansStep sStar)^[K ^ M] state₀).2 ∧
      ∀ j : Fin K,
        (pcaBasis (fun r : Fin (ProbabilityTheory.clusterFiber
          ((kmeansStep sStar)^[K ^ M] state₀).1 j).card ↦
            sStar (((ProbabilityTheory.clusterFiber
              ((kmeansStep sStar)^[K ^ M] state₀).1 j).orderIsoOfFin rfl).toEquiv r).1) hm
        ).IsUnitaryCols := by
  obtain ⟨ht, hKM, _, hcvt⟩ := lloydGenStep_terminates_and_cvt
    (state₀ := state₀)
    (fun _ ↦ Set.mem_univ _) (fun _ I_j ↦ isIndexedGenCentroid_clusterMean sStar I_j)
  exact ⟨ht, hKM, hcvt, fun _ ↦ isUnitaryCols_pcaBasis _ hm⟩

/-- **Collinearity counterexample motivating $K$-SVD over optimizer-space $K$-means (L494–496).**
For any `n ≥ 2`, the vectors `s_i* = 10 e₁`, `s_j* = 100 e₁`, and `s_h* = 10 e₁ + e₂` satisfy
`‖s_i* - s_h*‖₂² = 1 < 8100 = ‖s_i* - s_j*‖₂²`, yet `s_i*` and `s_j*` both have zero
subspace projection loss onto the 1-dimensional basis `[e₁]` while `s_h*` has loss `1`. -/
theorem exists_collinear_kmeans_vs_subspaceProjLoss (hn : 2 ≤ n) :
    ∃ (s_i s_j s_h : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin 1) ℝ),
      Φ.IsUnitaryCols ∧
      ‖WithLp.toLp 2 (s_i - s_h)‖ ^ 2 = 1 ∧
      ‖WithLp.toLp 2 (s_i - s_j)‖ ^ 2 = 8100 ∧
      ‖WithLp.toLp 2 (s_i - s_h)‖ ^ 2 < ‖WithLp.toLp 2 (s_i - s_j)‖ ^ 2 ∧
      subspaceProjLoss s_i (0, Φ) = 0 ∧
      subspaceProjLoss s_j (0, Φ) = 0 ∧
      subspaceProjLoss s_h (0, Φ) = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₁ : Fin n → ℝ := Pi.single i₀ 1
  let e₂ : Fin n → ℝ := Pi.single i₁ 1
  let Φ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun r _ ↦ e₁ r
  have hΦ : Φ.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Φ, Matrix.of_apply, e₁, Matrix.one_apply, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hnorm_single (c : ℝ) (idx : Fin n) :
      ‖WithLp.toLp 2 (Pi.single idx c : Fin n → ℝ)‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single idx]
    · simp [sq]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have h1 : ‖WithLp.toLp 2 ((10 : ℝ) • e₁ - ((10 : ℝ) • e₁ + e₂))‖ ^ 2 = 1 := by
    have hdiff : (10 : ℝ) • e₁ - ((10 : ℝ) • e₁ + e₂) = Pi.single i₁ (-1 : ℝ) := by
      ext r; by_cases hr : r = i₁ <;> simp [e₁, e₂, hr, hi_ne]
    rw [hdiff, hnorm_single]; norm_num
  have h2 : ‖WithLp.toLp 2 ((10 : ℝ) • e₁ - (100 : ℝ) • e₁)‖ ^ 2 = 8100 := by
    have hdiff : (10 : ℝ) • e₁ - (100 : ℝ) • e₁ = Pi.single i₀ (-90 : ℝ) := by
      ext r; by_cases hr : r = i₀ <;> simp [e₁, hr]
      norm_num
    rw [hdiff, hnorm_single]; norm_num
  refine ⟨(10 : ℝ) • e₁, (100 : ℝ) • e₁, (10 : ℝ) • e₁ + e₂, Φ, hΦ, h1, h2, by linarith, ?_, ?_, ?_⟩
  · have hproj : ((10 : ℝ) • e₁ - 0) - Φ *ᵥ (Φᵀ *ᵥ ((10 : ℝ) • e₁ - 0)) = 0 := by
      ext r; simp only [sub_zero, Matrix.mulVec, dotProduct, Φ, Matrix.of_apply,
        Matrix.transpose_apply, Pi.smul_apply, e₁, smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single i₀]
      · by_cases hr : r = i₀ <;> simp [hr]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [subspaceProjLoss_apply, hproj]; simp
  · have hproj : ((100 : ℝ) • e₁ - 0) - Φ *ᵥ (Φᵀ *ᵥ ((100 : ℝ) • e₁ - 0)) = 0 := by
      ext r; simp only [sub_zero, Matrix.mulVec, dotProduct, Φ, Matrix.of_apply,
        Matrix.transpose_apply, Pi.smul_apply, e₁, smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single i₀]
      · by_cases hr : r = i₀ <;> simp [hr]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [subspaceProjLoss_apply, hproj]; simp
  · have hproj : ((10 : ℝ) • e₁ + e₂ - 0) - Φ *ᵥ (Φᵀ *ᵥ ((10 : ℝ) • e₁ + e₂ - 0)) =
        Pi.single i₁ (1 : ℝ) := by
      ext r; simp only [sub_zero, Matrix.mulVec, dotProduct, Φ, Matrix.of_apply,
        Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, e₁, e₂, smul_eq_mul, Pi.sub_apply]
      rw [Finset.sum_eq_single i₀]
      · by_cases hr0 : r = i₀
        · subst hr0; simp [hi_ne]
        · by_cases hr1 : r = i₁ <;> simp [hr0, hr1, hi_ne]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [subspaceProjLoss_apply, hproj, hnorm_single]; norm_num

end KMeansOptimizerSpace

/-! ### 3. Algorithm 2 (`algo:K-basis`) and Theorem `th:convergence` -/

section KSVDAlgorithm

variable {M n m K : ℕ}

/-- Deterministic ordered sample slice `Fin I_j.card → Fin n → ℝ` of `sStar` restricted to cluster
`I_j : Finset (Fin M)` via `(I_j.orderIsoOfFin rfl).toEquiv`. -/
def clusterSamples (sStar : Fin M → Fin n → ℝ) (I_j : Finset (Fin M)) :
    Fin I_j.card → Fin n → ℝ :=
  fun r ↦ sStar ((I_j.orderIsoOfFin rfl).toEquiv r).1

private lemma sum_clusterSamples_eq {α : Type*} [AddCommMonoid α]
    (sStar : Fin M → Fin n → ℝ) (I_j : Finset (Fin M)) (f : (Fin n → ℝ) → α) :
    ∑ r : Fin I_j.card, f (clusterSamples sStar I_j r) = ∑ i ∈ I_j, f (sStar i) := by
  rw [← Finset.sum_attach I_j (fun i ↦ f (sStar i))]
  exact Fintype.sum_equiv (I_j.orderIsoOfFin rfl).toEquiv
    (fun r ↦ f (clusterSamples sStar I_j r)) (fun x : I_j ↦ f (sStar x.1)) fun _ ↦ rfl

/-- Guarded $K$-SVD cluster update (Steps 1.1.1–1.1.3 of Algorithm `\ref{algo:K-basis}`,
L509–519): for nonempty `I_j`, returns `(sampleMean, pcaBasis)` of `clusterSamples sStar I_j`;
for empty `I_j`, returns `(0, I_{n × m})`. -/
noncomputable def ksvdClusterUpdate (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (I_j : Finset (Fin M)) : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ :=
  if 0 < I_j.card then
    (sampleMean (clusterSamples sStar I_j), pcaBasis (clusterSamples sStar I_j) hm)
  else
    (0, (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hm))

/-- The basis returned by `ksvdClusterUpdate` always has orthonormal columns. -/
theorem ksvdClusterUpdate_isUnitaryCols (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (I_j : Finset (Fin M)) :
    (ksvdClusterUpdate hm sStar I_j).2.IsUnitaryCols := by
  unfold ksvdClusterUpdate
  split_ifs with hcard
  · exact isUnitaryCols_pcaBasis _ hm
  · rw [Matrix.isUnitaryCols_iff]; ext a b
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply,
      Fin.castLE_inj]

/-- On every nonempty cluster `I_j`, `(ksvdClusterUpdate hm sStar I_j).1` equals the empirical
cluster mean `(I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i` (`\eqref{eq:k-svd-constr}`). -/
theorem ksvdClusterUpdate_fst_eq_sampleMean (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    {I_j : Finset (Fin M)} (hcard : 0 < I_j.card) :
    (ksvdClusterUpdate hm sStar I_j).1 = (I_j.card : ℝ)⁻¹ • ∑ i ∈ I_j, sStar i := by
  simp only [ksvdClusterUpdate, ite_eq_left hcard, sampleMean_def]
  rw [sum_clusterSamples_eq sStar I_j (fun s ↦ s)]

/-- **Global joint optimality of `ksvdClusterUpdate` over all centers, `m`-bases, and coordinates
(`\eqref{eq:k-svd-cost-j}`, L585–615).** -/
theorem ksvdClusterUpdate_recon_le_any (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (I_j : Finset (Fin M)) (φ₀' : Fin n → ℝ) (Φ' : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin M → Fin m → ℝ) :
    ∑ i ∈ I_j, subspaceProjLoss (sStar i) (ksvdClusterUpdate hm sStar I_j) ≤
      ∑ i ∈ I_j, ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ v i)‖ ^ 2 := by
  by_cases hcard : 0 < I_j.card
  · let sCl := clusterSamples sStar I_j
    let vCl : Fin I_j.card → Fin m → ℝ :=
      fun r ↦ v ((I_j.orderIsoOfFin rfl).toEquiv r).1
    have hupd : ksvdClusterUpdate hm sStar I_j = (sampleMean sCl, pcaBasis sCl hm) := by
      rw [ksvdClusterUpdate, ite_eq_left hcard]
    rw [hupd, ← sum_clusterSamples_eq sStar I_j (fun s ↦ subspaceProjLoss s _)]
    have hlhs : ∑ r : Fin I_j.card,
        subspaceProjLoss (sCl r) (sampleMean sCl, pcaBasis sCl hm) =
        ∑ r : Fin I_j.card,
          ‖WithLp.toLp 2 (sCl r - sampleMean sCl - pcaBasis sCl hm *ᵥ pcaCoords sCl hm r)‖ ^ 2 := by
      simp only [subspaceProjLoss_apply, pcaCoords_def]
    have hrhs : ∑ i ∈ I_j, ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ v i)‖ ^ 2 =
        ∑ r : Fin I_j.card, ‖WithLp.toLp 2 (sCl r - φ₀' - Φ' *ᵥ vCl r)‖ ^ 2 := by
      rw [← Finset.sum_attach I_j]
      exact (Fintype.sum_equiv (I_j.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl).symm
    rw [hlhs, hrhs]
    exact pca_recon_le_of_any_basis_and_center hcard sCl hm φ₀' Φ' vCl
  · have hemp : I_j = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard)
    simp [hemp]

/-- `ksvdClusterUpdate hm sStar I_j` is an indexed generalized centroid for `subspaceProjLoss` on
the admissible manifold `{p | p.2.IsUnitaryCols}` of orthonormal `m`-frames. -/
theorem ksvdClusterUpdate_isIndexedGenCentroid (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (I_j : Finset (Fin M)) :
    ProbabilityTheory.IsIndexedGenCentroid subspaceProjLoss sStar
      {p : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ | p.2.IsUnitaryCols} I_j
      (ksvdClusterUpdate hm sStar I_j) := by
  refine ⟨ksvdClusterUpdate_isUnitaryCols hm sStar I_j, fun p' _ ↦ ?_⟩
  rcases p' with ⟨φ₀', Φ'⟩
  simpa only [ProbabilityTheory.indexedGenClusterLoss_apply, subspaceProjLoss_apply] using
    ksvdClusterUpdate_recon_le_any hm sStar I_j φ₀' Φ' (fun i ↦ Φ'ᵀ *ᵥ (sStar i - φ₀'))

/-- **Tail singular-value energy identity (L641–643).** For every cluster assignment
`c : Fin M → Fin K`, the total $K$-SVD projection loss equals the sum over clusters of the tail
squared singular values `∑_{h ≥ m} σ_h(S_j)^2` of each centered cluster sample matrix. -/
theorem sum_ksvd_loss_eq_sum_sq_singularValues (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c : Fin M → Fin K) :
    ∑ k : Fin K, ∑ i ∈ ProbabilityTheory.clusterFiber c k,
        subspaceProjLoss (sStar i)
          (ksvdClusterUpdate hm sStar (ProbabilityTheory.clusterFiber c k)) =
      ∑ k : Fin K, ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min n (ProbabilityTheory.clusterFiber c k).card) ↦ m ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (centeredSampleMatrix
          (clusterSamples sStar (ProbabilityTheory.clusterFiber c k)))).singularValues j) ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let I_k := ProbabilityTheory.clusterFiber c k
  by_cases hcard : 0 < I_k.card
  · let sCl := clusterSamples sStar I_k
    have hupd : ksvdClusterUpdate hm sStar I_k = (sampleMean sCl, pcaBasis sCl hm) := by
      rw [ksvdClusterUpdate, ite_eq_left hcard]
    rw [hupd, ← sum_clusterSamples_eq sStar I_k (fun s ↦ subspaceProjLoss s _)]
    have h1 : ∑ r : Fin I_k.card,
        subspaceProjLoss (sCl r) (sampleMean sCl, pcaBasis sCl hm) =
        ∑ r : Fin I_k.card,
          ‖WithLp.toLp 2 (sCl r - sampleMean sCl - pcaBasis sCl hm *ᵥ pcaCoords sCl hm r)‖ ^ 2 := by
      simp only [subspaceProjLoss_apply, pcaCoords_def]
    rw [h1]
    exact sum_norm_pca_recon_sq_eq_sum_sq_singularValues sCl hm
  · have hemp : I_k = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hcard)
    have hcard0 : I_k.card = 0 := Finset.card_eq_zero.mpr hemp
    simp only [I_k, hemp, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (j : ℕ) < 0 := by
      have h := j.2
      change (j : ℕ) < min n I_k.card at h
      simp [hcard0] at h
    omega

/-- Total $K$-SVD objective energy `\eqref{eq:k-svd-cost}` for cluster assignment `c` and
offset–basis pairs `g`. -/
noncomputable def ksvdEnergy (sStar : Fin M → Fin n → ℝ) (c : Fin M → Fin K)
    (g : Fin K → (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ProbabilityTheory.indexedGenCVTEnergy subspaceProjLoss sStar c g

/-- Cluster-wise optimal offsets and bases `g_k = ksvdClusterUpdate hm sStar (clusterFiber c k)`
induced by assignment `c : Fin M → Fin K` (Step 1.1 of Algorithm `\ref{algo:K-basis}`). -/
noncomputable def ksvdClusterParams (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c : Fin M → Fin K) : Fin K → (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ :=
  fun k ↦ ksvdClusterUpdate hm sStar (ProbabilityTheory.clusterFiber c k)

/-- One full iteration of Algorithm 2 (`\label{algo:K-basis}`, L505–529): first update
`(φ₀^j, Φ_j)` on each cluster fiber via `ksvdClusterParams`, then reassign each sample via
`genVoronoiAssign subspaceProjLoss`. -/
noncomputable def ksvdAlgoStep [NeZero K] (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c : Fin M → Fin K) : Fin M → Fin K :=
  ProbabilityTheory.genVoronoiAssign subspaceProjLoss (ksvdClusterParams hm sStar c) ∘ sStar

private lemma lloydGenStep_ksvd_iterate [NeZero K] (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c₀ : Fin M → Fin K) (t : ℕ) :
    (ProbabilityTheory.lloydGenStep subspaceProjLoss sStar
      (fun _ ↦ ksvdClusterUpdate hm sStar))^[t] (c₀, ksvdClusterParams hm sStar c₀) =
      ((ksvdAlgoStep hm sStar)^[t] c₀,
        ksvdClusterParams hm sStar ((ksvdAlgoStep hm sStar)^[t] c₀)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

/-- **Monotone nonincreasing energy descent of Algorithm 2 (`algo:K-basis`, L621–623).** -/
theorem antitone_ksvdEnergy [NeZero K] (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c₀ : Fin M → Fin K) :
    Antitone fun t : ℕ ↦
      ksvdEnergy sStar ((ksvdAlgoStep hm sStar)^[t] c₀)
        (ksvdClusterParams hm sStar ((ksvdAlgoStep hm sStar)^[t] c₀)) := by
  have hanti := ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate
    (φ := fun _ ↦ ksvdClusterUpdate hm sStar)
    (state := (c₀, ksvdClusterParams hm sStar c₀))
    (fun k ↦ ksvdClusterUpdate_isUnitaryCols hm sStar _)
    (fun _ I_j ↦ ksvdClusterUpdate_isIndexedGenCentroid hm sStar I_j)
  intro t₁ t₂ hle
  have h := hanti hle
  dsimp only at h ⊢
  rwa [lloydGenStep_ksvd_iterate, lloydGenStep_ksvd_iterate] at h

/-- **Finite convergence and local optimality of $K$-SVD (general `hm : m ≤ n`).** Starting from
any initial cluster assignment `c₀ : Fin M → Fin K`, `ksvdAlgoStep` reaches a fixed point in at
most `K ^ M` iterations, yielding an indexed generalized centroidal Voronoi tessellation
`IsIndexedGenCVT` satisfying the cluster mean constraint `\eqref{eq:k-svd-constr}` and
subspace optimality `\eqref{eq:k-svd-cost}`–`\eqref{eq:k-svd-cost-j}`. -/
theorem ksvd_convergence [NeZero K] (hm : m ≤ n) (sStar : Fin M → Fin n → ℝ)
    (c₀ : Fin M → Fin K) :
    (∃ t ≤ K ^ M, (ksvdAlgoStep hm sStar)^[t + 1] c₀ = (ksvdAlgoStep hm sStar)^[t] c₀) ∧
      (ksvdAlgoStep hm sStar)^[K ^ M + 1] c₀ = (ksvdAlgoStep hm sStar)^[K ^ M] c₀ ∧
      let cStar := (ksvdAlgoStep hm sStar)^[K ^ M] c₀
      let gStar := ksvdClusterParams hm sStar cStar
      ProbabilityTheory.IsGenCVTStopped subspaceProjLoss sStar
        (fun _ ↦ ksvdClusterUpdate hm sStar) (cStar, gStar) ∧
      ProbabilityTheory.IsIndexedGenCVT subspaceProjLoss sStar
        (fun _ ↦ {p : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ | p.2.IsUnitaryCols})
        cStar gStar ∧
      (∀ j : Fin K, 0 < (ProbabilityTheory.clusterFiber cStar j).card →
        (gStar j).1 = ((ProbabilityTheory.clusterFiber cStar j).card : ℝ)⁻¹ •
          ∑ i ∈ ProbabilityTheory.clusterFiber cStar j, sStar i) ∧
      ∀ (j : Fin K) (φ₀' : Fin n → ℝ) (Φ' : Matrix (Fin n) (Fin m) ℝ)
        (v : Fin M → Fin m → ℝ),
        ∑ i ∈ ProbabilityTheory.clusterFiber cStar j, subspaceProjLoss (sStar i) (gStar j) ≤
          ∑ i ∈ ProbabilityTheory.clusterFiber cStar j,
            ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ v i)‖ ^ 2 := by
  obtain ⟨⟨t, ht_le, hfix_t⟩, hfix_KM, hstop, hcvt⟩ := lloydGenStep_terminates_and_cvt
    (φ := fun _ ↦ ksvdClusterUpdate hm sStar)
    (state₀ := (c₀, ksvdClusterParams hm sStar c₀))
    (fun k ↦ ksvdClusterUpdate_isUnitaryCols hm sStar _)
    (fun _ I_j ↦ ksvdClusterUpdate_isIndexedGenCentroid hm sStar I_j)
  rw [lloydGenStep_ksvd_iterate, lloydGenStep_ksvd_iterate] at hfix_t hfix_KM
  rw [lloydGenStep_ksvd_iterate] at hstop hcvt
  exact ⟨⟨t, ht_le, congrArg Prod.fst hfix_t⟩, congrArg Prod.fst hfix_KM, hstop, hcvt,
    fun j hcard ↦ ksvdClusterUpdate_fst_eq_sampleMean hm sStar hcard,
    fun j φ₀' Φ' v ↦ ksvdClusterUpdate_recon_le_any hm sStar _ φ₀' Φ' v⟩

/-- **Theorem `\ref{th:convergence}` (`arXiv:2012.10423v1`, L549–565).** Under `m < n < M` and
`[NeZero K]`, $K$-SVD terminates in at most `K ^ M` steps at a local minimum of
`\eqref{eq:k-svd-problem}` satisfying `\eqref{eq:k-svd-constr}` and `\eqref{eq:k-svd-cost}`. -/
theorem th_convergence [NeZero K] (hm : m < n) (_hnM : n < M) (sStar : Fin M → Fin n → ℝ)
    (c₀ : Fin M → Fin K) :
    (∃ t ≤ K ^ M, (ksvdAlgoStep hm.le sStar)^[t + 1] c₀ = (ksvdAlgoStep hm.le sStar)^[t] c₀) ∧
      (ksvdAlgoStep hm.le sStar)^[K ^ M + 1] c₀ = (ksvdAlgoStep hm.le sStar)^[K ^ M] c₀ ∧
      let cStar := (ksvdAlgoStep hm.le sStar)^[K ^ M] c₀
      let gStar := ksvdClusterParams hm.le sStar cStar
      ProbabilityTheory.IsGenCVTStopped subspaceProjLoss sStar
        (fun _ ↦ ksvdClusterUpdate hm.le sStar) (cStar, gStar) ∧
      ProbabilityTheory.IsIndexedGenCVT subspaceProjLoss sStar
        (fun _ ↦ {p : (Fin n → ℝ) × Matrix (Fin n) (Fin m) ℝ | p.2.IsUnitaryCols})
        cStar gStar ∧
      (∀ j : Fin K, 0 < (ProbabilityTheory.clusterFiber cStar j).card →
        (gStar j).1 = ((ProbabilityTheory.clusterFiber cStar j).card : ℝ)⁻¹ •
          ∑ i ∈ ProbabilityTheory.clusterFiber cStar j, sStar i) ∧
      ∀ (j : Fin K) (φ₀' : Fin n → ℝ) (Φ' : Matrix (Fin n) (Fin m) ℝ)
        (v : Fin M → Fin m → ℝ),
        ∑ i ∈ ProbabilityTheory.clusterFiber cStar j, subspaceProjLoss (sStar i) (gStar j) ≤
          ∑ i ∈ ProbabilityTheory.clusterFiber cStar j,
            ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ v i)‖ ^ 2 :=
  ksvd_convergence hm.le sStar c₀

/-- **Counterexample to the missing transpose on `[Φ_j V_2^j]` in `\eqref{eq:K-basis-SVD}`
(L514).** On `ℝ^{2 × 2}`, `S = U * Σ * Vᵀ` with `U = I`, `Σ = diag(2, 1)`, and orthogonal `90°`
rotation `V` satisfies `S.IsUnitaryFullSVD U σ V`, whereas `U * Σ * V ≠ S`. -/
theorem exists_counterexample_ksvd_svd_missing_transpose :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (U V : Matrix.unitaryGroup (Fin 2) ℝ)
      (σ : Fin (min 2 2) → ℝ),
      S.IsUnitaryFullSVD U σ V ∧
      (U : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.rectDiagMatrix σ *
        (V : Matrix (Fin 2) (Fin 2) ℝ) ≠ S := by
  let Vmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  have hV_mem : Vmat ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two]
  let V : Matrix.unitaryGroup (Fin 2) ℝ := ⟨Vmat, hV_mem⟩
  let σ : Fin (min 2 2) → ℝ := fun i ↦ if (i : ℕ) = 0 then 2 else 1
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.rectDiagMatrix σ * Vmatᴴ
  have hSVD : S.IsUnitaryFullSVD 1 σ V := by
    rw [Matrix.isUnitaryFullSVD_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [σ], fun i j hij ↦ ?_, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [σ]
  refine ⟨S, 1, V, σ, hSVD, fun heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  simp [S, V, Vmat, σ, Matrix.mul_apply, Matrix.rectDiagMatrix_apply] at h01
  norm_num at h01

end KSVDAlgorithm

/-! ### 4. Remarks `rmk:k-svd-different-size` and `rmk:explicit` -/

section Remarks

variable {M n m p K : ℕ}

/-- Projection loss for variable-dimension cluster generators `(d, (φ₀, Φ))` where `Φ` has `d`
columns (`\label{rmk:k-svd-different-size}`, L658–661). -/
noncomputable def heteroSubspaceProjLoss (s : Fin n → ℝ)
    (g : Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  subspaceProjLoss s g.2

/-- Total energy for heterogeneous-rank $K$-SVD with per-cluster basis sizes `m : Fin K → ℕ`. -/
noncomputable def heteroKsvdEnergy (sStar : Fin M → Fin n → ℝ) (c : Fin M → Fin K)
    (g : Fin K → Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ProbabilityTheory.indexedGenCVTEnergy heteroSubspaceProjLoss sStar c g

/-- Cluster-wise updates `(m j, ksvdClusterUpdate (hm j) sStar (clusterFiber c j))` for
per-cluster basis sizes `m : Fin K → ℕ`. -/
noncomputable def heteroKsvdClusterParams {m : Fin K → ℕ} (hm : ∀ j : Fin K, m j ≤ n)
    (sStar : Fin M → Fin n → ℝ) (c : Fin M → Fin K) :
    Fin K → Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ :=
  fun j ↦ ⟨m j, ksvdClusterUpdate (hm j) sStar (ProbabilityTheory.clusterFiber c j)⟩

/-- One iteration of variable-dimension $K$-SVD (`\label{rmk:k-svd-different-size}`). -/
noncomputable def heteroKsvdAlgoStep [NeZero K] {m : Fin K → ℕ} (hm : ∀ j : Fin K, m j ≤ n)
    (sStar : Fin M → Fin n → ℝ) (c : Fin M → Fin K) : Fin M → Fin K :=
  ProbabilityTheory.genVoronoiAssign heteroSubspaceProjLoss
    (heteroKsvdClusterParams hm sStar c) ∘ sStar

private lemma lloydGenStep_heteroKsvd_iterate [NeZero K] {m : Fin K → ℕ}
    (hm : ∀ j : Fin K, m j ≤ n) (sStar : Fin M → Fin n → ℝ) (c₀ : Fin M → Fin K) (t : ℕ) :
    (ProbabilityTheory.lloydGenStep heteroSubspaceProjLoss sStar
      (fun j I_j ↦ ⟨m j, ksvdClusterUpdate (hm j) sStar I_j⟩))^[t]
        (c₀, heteroKsvdClusterParams hm sStar c₀) =
      ((heteroKsvdAlgoStep hm sStar)^[t] c₀,
        heteroKsvdClusterParams hm sStar ((heteroKsvdAlgoStep hm sStar)^[t] c₀)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

private lemma heteroKsvdClusterUpdate_isIndexedGenCentroid {M n K : ℕ} {m : Fin K → ℕ}
    (hm : ∀ j : Fin K, m j ≤ n) (sStar : Fin M → Fin n → ℝ) (j : Fin K)
    (I_j : Finset (Fin M)) :
    ProbabilityTheory.IsIndexedGenCentroid heteroSubspaceProjLoss sStar
      {g : Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ |
        g.1 = m j ∧ g.2.2.IsUnitaryCols} I_j
      ⟨m j, ksvdClusterUpdate (hm j) sStar I_j⟩ := by
  refine ⟨⟨rfl, ksvdClusterUpdate_isUnitaryCols (hm j) sStar I_j⟩, ?_⟩
  rintro ⟨d, p'⟩ ⟨rfl, hp'⟩
  exact (ksvdClusterUpdate_isIndexedGenCentroid (hm j) sStar I_j).2 p' hp'

/-- **Monotone energy descent for heterogeneous-rank $K$-SVD (`rmk:k-svd-different-size`).** -/
theorem antitone_heteroKsvdEnergy [NeZero K] {m : Fin K → ℕ} (hm : ∀ j : Fin K, m j ≤ n)
    (sStar : Fin M → Fin n → ℝ) (c₀ : Fin M → Fin K) :
    Antitone fun t : ℕ ↦
      heteroKsvdEnergy sStar ((heteroKsvdAlgoStep hm sStar)^[t] c₀)
        (heteroKsvdClusterParams hm sStar ((heteroKsvdAlgoStep hm sStar)^[t] c₀)) := by
  have hanti := ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate
    (loss := heteroSubspaceProjLoss) (u := sStar)
    (state := (c₀, heteroKsvdClusterParams hm sStar c₀))
    (A := fun j ↦ {g : Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ |
      g.1 = m j ∧ g.2.2.IsUnitaryCols})
    (fun j ↦ ⟨rfl, ksvdClusterUpdate_isUnitaryCols (hm j) sStar _⟩)
    (fun j I_j ↦ heteroKsvdClusterUpdate_isIndexedGenCentroid hm sStar j I_j)
  intro t₁ t₂ hle
  have h := hanti hle
  dsimp only at h ⊢
  rwa [lloydGenStep_heteroKsvd_iterate, lloydGenStep_heteroKsvd_iterate] at h

/-- **Finite convergence and local optimality for variable-dimension $K$-SVD
(`\label{rmk:k-svd-different-size}`, L658–661).** -/
theorem heteroKsvd_convergence [NeZero K] {m : Fin K → ℕ} (hm : ∀ j : Fin K, m j ≤ n)
    (sStar : Fin M → Fin n → ℝ) (c₀ : Fin M → Fin K) :
    (∃ t ≤ K ^ M, (heteroKsvdAlgoStep hm sStar)^[t + 1] c₀ =
        (heteroKsvdAlgoStep hm sStar)^[t] c₀) ∧
      (heteroKsvdAlgoStep hm sStar)^[K ^ M + 1] c₀ =
        (heteroKsvdAlgoStep hm sStar)^[K ^ M] c₀ ∧
      let cStar := (heteroKsvdAlgoStep hm sStar)^[K ^ M] c₀
      let gStar := heteroKsvdClusterParams hm sStar cStar
      ProbabilityTheory.IsGenCVTStopped heteroSubspaceProjLoss sStar
        (fun j I_j ↦ ⟨m j, ksvdClusterUpdate (hm j) sStar I_j⟩) (cStar, gStar) ∧
      ProbabilityTheory.IsIndexedGenCVT heteroSubspaceProjLoss sStar
        (fun j ↦ {g : Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ |
          g.1 = m j ∧ g.2.2.IsUnitaryCols}) cStar gStar ∧
      ∀ (j : Fin K) (φ₀' : Fin n → ℝ) (Φ' : Matrix (Fin n) (Fin (m j)) ℝ)
        (v : Fin M → Fin (m j) → ℝ),
        ∑ i ∈ ProbabilityTheory.clusterFiber cStar j,
            heteroSubspaceProjLoss (sStar i) (gStar j) ≤
          ∑ i ∈ ProbabilityTheory.clusterFiber cStar j,
            ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ v i)‖ ^ 2 := by
  obtain ⟨⟨t, ht_le, hfix_t⟩, hfix_KM, hstop, hcvt⟩ := lloydGenStep_terminates_and_cvt
    (loss := heteroSubspaceProjLoss) (u := sStar)
    (state₀ := (c₀, heteroKsvdClusterParams hm sStar c₀))
    (A := fun j ↦ {g : Σ d : ℕ, (Fin n → ℝ) × Matrix (Fin n) (Fin d) ℝ |
      g.1 = m j ∧ g.2.2.IsUnitaryCols})
    (fun j ↦ ⟨rfl, ksvdClusterUpdate_isUnitaryCols (hm j) sStar _⟩)
    (fun j I_j ↦ heteroKsvdClusterUpdate_isIndexedGenCentroid hm sStar j I_j)
  rw [lloydGenStep_heteroKsvd_iterate, lloydGenStep_heteroKsvd_iterate] at hfix_t hfix_KM
  rw [lloydGenStep_heteroKsvd_iterate] at hstop hcvt
  exact ⟨⟨t, ht_le, congrArg Prod.fst hfix_t⟩, congrArg Prod.fst hfix_KM, hstop, hcvt,
    fun j φ₀' Φ' v ↦ ksvdClusterUpdate_recon_le_any (hm j) sStar _ φ₀' Φ' v⟩

/-- Zero-padded `n × m` basis `[Q₁  0_{m - p}]` constructed from the leading `p` columns of an
orthogonal factor `Q` when `p ≤ n` and `p ≤ m` (`\label{rmk:explicit}`, L655). -/
def mpqpExplicitBasis (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (hpn : p ≤ n) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i (k : Fin m) ↦
    if hk : (k : ℕ) < p then Q i (Fin.castLE hpn ⟨k.1, hk⟩) else 0

/-- Zero-padded `m`-dimensional reduced coordinate vector `[(R₁ *ᵥ θ)'  0_{m - p}]'` constructed
from the upper-triangular `p × p` factor `R₁` (`\label{rmk:explicit}`, L655). -/
def mpqpExplicitCoords (m : ℕ) (R : Matrix (Fin n) (Fin p) ℝ) (hpn : p ≤ n)
    (θ : Fin p → ℝ) : Fin m → ℝ :=
  fun k : Fin m ↦
    if hk : (k : ℕ) < p then ((R.submatrix (Fin.castLE hpn) id) *ᵥ θ) ⟨k.1, hk⟩ else 0

/-- **Exact piecewise-affine mpQP realization on convex polyhedra (`\label{rmk:explicit}`,
L652–656).** When `p ≤ n`, `p ≤ m`, and `s(θ) = H_j *ᵥ θ + h_j` on a convex polyhedron `P`
(`TauCeti.IsConvexPolyhedron P`), the QR factorization `H_j = Q * R` produces an `m`-column basis
`Φ_j = mpqpExplicitBasis m Q hpn` and reduced coordinate map `v(θ) = mpqpExplicitCoords m R hpn θ`
satisfying `basisLift h_j Φ_j (v θ) = H_j *ᵥ θ + h_j` for all `θ ∈ P`. -/
theorem mpqpExplicit_reproduces_on_polyhedron {P : Set (Fin p → ℝ)}
    (_hP : TauCeti.IsConvexPolyhedron P) (hpn : p ≤ n) (hpm : p ≤ m)
    (H_j : Matrix (Fin n) (Fin p) ℝ) (h_j : Fin n → ℝ) :
    ∃ (Q : Matrix.unitaryGroup (Fin n) ℝ) (R : Matrix (Fin n) (Fin p) ℝ),
      R.IsUpperTrapezoidal ∧
      H_j = (Q : Matrix (Fin n) (Fin n) ℝ) * R ∧
      ∀ θ ∈ P,
        basisLift h_j (mpqpExplicitBasis m (Q : Matrix (Fin n) (Fin n) ℝ) hpn)
          (mpqpExplicitCoords m R hpn θ) = H_j *ᵥ θ + h_j := by
  obtain ⟨Q, hQ, R, hR_trap, _, hHR⟩ := Matrix.exists_qr_factorization H_j
  refine ⟨⟨Q, hQ⟩, R, hR_trap, hHR, fun θ _ ↦ ?_⟩
  ext i
  simp only [basisLift_apply, Pi.add_apply, mpqpExplicitBasis, mpqpExplicitCoords,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  rw [add_comm (h_j i)]
  congr 1
  have hlhs :
      (∑ k : Fin m,
        (if hk : (k : ℕ) < p then Q i (Fin.castLE hpn ⟨k.1, hk⟩) else 0) *
          (if hk : (k : ℕ) < p then
            (∑ c : Fin p, R (Fin.castLE hpn ⟨k.1, hk⟩) c * θ c) else 0)) =
      ∑ r : Fin p, Q i (Fin.castLE hpn r) * (∑ c : Fin p, R (Fin.castLE hpn r) c * θ c) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hpm)))
      fun k _ hk ↦ by
        have hge : ¬ (k : ℕ) < p := fun hlt ↦ hk (Finset.mem_image.mpr
          ⟨⟨k.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
        simp [hge]]
    rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hpm h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [r.2]
  rw [hlhs, hHR]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hpn)))
    fun r _ hr ↦ by
      have hge : ¬ (r : ℕ) < p := fun hlt ↦ hr (Finset.mem_image.mpr
        ⟨⟨r.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      have hzero : R r c = 0 := (Matrix.isUpperTrapezoidal_iff.mp hR_trap) r c (by omega)
      simp [hzero]]
  rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hpn h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- **Witness to the `0_{p - m}` zero-padding dimension erratum in Remark `\ref{rmk:explicit}`
(L655).** At `p = 2 < m = 3`, the required zero-padding width is `m - p = 1`, whereas `p - m`
truncates to `0` in `ℕ` (`p + (p - m) = 2 ≠ 3 = m`) and equals `-1 < 0` in `ℤ`. -/
theorem exists_counterexample_rmk_explicit_zero_pad_dims :
    let p := 2
    let m := 3
    p ≤ m ∧ m - p = 1 ∧ p + (p - m) ≠ m ∧ (p : ℤ) - (m : ℤ) < 0 := by
  decide

end Remarks

/-! ### 5. One-to-all sigmoidal neural classifiers (`ex:suboptimality-SVD` & Section 6) -/

section NeuralClassifiers

/-- Binary cross-entropy loss `-(y * log yHat + (1 - y) * log (1 - yHat))` used to train the
one-to-all neural classifiers (`\label{ex:suboptimality-SVD}`, L665). -/
noncomputable def binaryCrossEntropy (y yHat : ℝ) : ℝ :=
  -(y * Real.log yHat + (1 - y) * Real.log (1 - yHat))

@[simp, grind =]
theorem binaryCrossEntropy_apply (y yHat : ℝ) :
    binaryCrossEntropy y yHat = -(y * Real.log yHat + (1 - y) * Real.log (1 - yHat)) := rfl

/-- Nonnegativity of `binaryCrossEntropy` for `y ∈ [0, 1]` and `yHat ∈ (0, 1)`. -/
theorem binaryCrossEntropy_nonneg {y yHat : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 < yHat) (hh1 : yHat < 1) :
    0 ≤ binaryCrossEntropy y yHat := by
  have hlog1 : Real.log yHat ≤ 0 := Real.log_nonpos hh0.le hh1.le
  have hlog2 : Real.log (1 - yHat) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h1 : y * Real.log yHat ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0 hlog1
  have h2 : (1 - y) * Real.log (1 - yHat) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog2
  rw [binaryCrossEntropy_apply]; linarith

/-- Continuity of `Real.sigmoid` on `ℝ`. -/
theorem continuous_real_sigmoid : Continuous Real.sigmoid :=
  continuous_iff_continuousAt.mpr fun _ ↦ analyticAt_sigmoid.continuousAt

/-- Sigmoidal scalar output classifier `Real.sigmoid ((Φ.realize Real.sigmoid x) 0)` of a
feedforward neural network `Φ : NeuralNetwork.ANN` with `[NeZero Φ.outDim]` (L649, L665). -/
noncomputable def sigmoidANNClassifier (Φ : NeuralNetwork.ANN) [NeZero Φ.outDim]
    (x : Fin Φ.inDim → ℝ) : ℝ :=
  Real.sigmoid ((Φ.realize Real.sigmoid x) 0)

/-- `sigmoidANNClassifier Φ x` is strictly positive for all `x`. -/
theorem sigmoidANNClassifier_pos (Φ : NeuralNetwork.ANN) [NeZero Φ.outDim]
    (x : Fin Φ.inDim → ℝ) :
    0 < sigmoidANNClassifier Φ x := Real.sigmoid_pos _

/-- `sigmoidANNClassifier Φ x` is strictly less than `1` for all `x`. -/
theorem sigmoidANNClassifier_lt_one (Φ : NeuralNetwork.ANN) [NeZero Φ.outDim]
    (x : Fin Φ.inDim → ℝ) :
    sigmoidANNClassifier Φ x < 1 := Real.sigmoid_lt_one _

/-- `sigmoidANNClassifier Φ` is continuous on `Fin Φ.inDim → ℝ`. -/
theorem continuous_sigmoidANNClassifier (Φ : NeuralNetwork.ANN) [NeZero Φ.outDim] :
    Continuous (sigmoidANNClassifier Φ) :=
  continuous_real_sigmoid.comp
    ((continuous_apply 0).comp (Φ.continuous_realize continuous_real_sigmoid))

/-- Multiclass one-to-all decision rule `ψ(θ) = argmax_{j ∈ Fin K} ψ_j(θ)` with deterministic
smallest-index tie-breaking (L649–650). -/
noncomputable def oneToAllArgmax {p K : ℕ} [NeZero K]
    (ψ : Fin K → (Fin p → ℝ) → ℝ) (θ : Fin p → ℝ) : Fin K := by
  classical
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ ψ j θ)
  have hne : (Finset.univ.filter fun j : Fin K ↦ ψ j θ = m).Nonempty := by
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin K ↦ ψ j θ)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  exact (Finset.univ.filter fun j : Fin K ↦ ψ j θ = m).min' hne

/-- `oneToAllArgmax ψ θ` achieves the maximum score across all `j : Fin K`. -/
theorem le_oneToAllArgmax {p K : ℕ} [NeZero K] (ψ : Fin K → (Fin p → ℝ) → ℝ)
    (θ : Fin p → ℝ) (j : Fin K) :
    ψ j θ ≤ ψ (oneToAllArgmax ψ θ) θ := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦
    ψ k θ = Finset.univ.sup' Finset.univ_nonempty (fun l : Fin K ↦ ψ l θ)
  have hmem : oneToAllArgmax ψ θ ∈ s := by
    unfold oneToAllArgmax; exact Finset.min'_mem s _
  rw [(Finset.mem_filter.mp hmem).2]
  exact Finset.le_sup' (fun l : Fin K ↦ ψ l θ) (Finset.mem_univ j)

/-- If classifier `k` strictly dominates all other classifiers at `θ`, then
`oneToAllArgmax ψ θ = k`. -/
theorem oneToAllArgmax_eq_of_strict {p K : ℕ} [NeZero K] (ψ : Fin K → (Fin p → ℝ) → ℝ)
    (θ : Fin p → ℝ) {k : Fin K} (hstrict : ∀ j : Fin K, j ≠ k → ψ j θ < ψ k θ) :
    oneToAllArgmax ψ θ = k := by
  by_contra hne
  have h1 := hstrict (oneToAllArgmax ψ θ) hne
  have h2 := le_oneToAllArgmax ψ θ k
  linarith

/-- Concrete `[4, 10, 10, 10, 1]` neural classifier architecture from Example
`\ref{ex:suboptimality-SVD}` (L665). -/
def exSuboptimalitySVDClassifier : NeuralNetwork.ANN where
  inDim := 4
  outDim := 1
  chain := .cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 4 10)
    (.cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 10 10)
      (.cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 10 10)
        (.single ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } :
          NeuralNetwork.AffineLayer 10 1))))

/-- The `[4, 10, 10, 10, 1]` classifier of Example `\ref{ex:suboptimality-SVD}` has exactly
`281` scalar parameters (L665). -/
theorem exSuboptimalitySVDClassifier_paramCount :
    exSuboptimalitySVDClassifier.dims = [4, 10, 10, 10, 1] ∧
      exSuboptimalitySVDClassifier.paramCount = 281 := by
  simp [exSuboptimalitySVDClassifier]

/-- Concrete `[5, 10, 10, 6, 1]` neural classifier architecture from the CSTR MPC case study in
Section 6 (L1218, L1228–1229). -/
def cstrClassifier : NeuralNetwork.ANN where
  inDim := 5
  outDim := 1
  chain := .cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 5 10)
    (.cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 10 10)
      (.cons ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } : NeuralNetwork.AffineLayer 10 6)
        (.single ({ weight := Matrix.of fun _ _ ↦ 1, bias := 0 } :
          NeuralNetwork.AffineLayer 6 1))))

/-- **Witness to the parameter-count erratum in Section 6 (`arXiv:2012.10423v1`, L1228–1229).**
A classifier on `θ ∈ ℝ^5` with hidden layers `[10, 10, 6]` and `1` output has `243` parameters
(`≠ 281`). -/
theorem cstrClassifier_paramCount :
    cstrClassifier.dims = [5, 10, 10, 6, 1] ∧
      cstrClassifier.paramCount = 243 ∧
      cstrClassifier.paramCount ≠ 281 := by
  simp [cstrClassifier]

end NeuralClassifiers

end Papers.arxiv_2012_10423
