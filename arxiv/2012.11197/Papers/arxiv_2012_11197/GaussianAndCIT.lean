module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.Applications
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.InfinitePi

/-!
# Neural Joint Entropy Estimation: Multivariate Gaussian MI, Cubic Invariance, and Markov Blankets

Formalization of the mathematical theory underlying Sections V.B and V.C of
"Neural Joint Entropy Estimation" (`arXiv:2012.11197v1`):

1. **Multivariate block-equicorrelated Gaussian MI and cubic transformation invariance**
   (Section V.B): closed-form mutual information `-(d / 2) * log (1 - ρ ^ 2)` for `|ρ| < 1`
   (and `⊤` at `|ρ| = 1`, `0 < d`) under `multivariateGaussian 0 (pairedEquicorr d ρ)`,
   independence characterization `IndepFun ↔ ρ = 0` (`1 ≤ d`), and exact invariance of
   `mutualInfoRV` under invertible measurable equivalences and the cubic matrix transformation
   `y ↦ (W y)^3` (both for `|ρ| < 1` and `|ρ| = 1`).
2. **Markov blanket d-separation and CMI conditional independence testing** (Section V.C):
   definition and proof of Markov-blanket d-separation in finite acyclic digraphs, zero
   conditional mutual information for Bayesian-network distributions, asymptotic true-negative
   and true-positive consistency of CMI threshold tests, and joint non-vacuity / algorithmic CIT
   separation witnesses on a 4-node chain DAG and Bernstein's XOR collider network.

## Main declarations

- Multivariate Gaussian MI & cubic invariance: `pairedEquicorr`, `det_pairedEquicorr`,
  `posDef_pairedEquicorr_iff`, `marginals_multivariateGaussian_pairedEquicorr`,
  `indepFun_pairedEquicorr_iff`, `mutualInfo_multivariateGaussian_pairedEquicorr`,
  `toReal_mutualInfo_multivariateGaussian_pairedEquicorr`,
  `mutualInfo_multivariateGaussian_pairedEquicorr_eq_top`, `cubeHomeomorph`,
  `cubicTransform`, `cubicTransformEquiv`, `mutualInfoRV_comp_measurableEquiv`,
  `mutualInfoRV_cubicTransform_eq`, `mutualInfoRV_pairedEquicorr_cubicTransform`,
  `mutualInfoRV_pairedEquicorr_cubicTransform_eq_top`.
- Markov blankets & CIT: `markovBlanket`, `dSeparated_singleton_compl_markovBlanket`,
  `configCondIndep_markovBlanket`, `condMutualInfoRVReal_eq_zero_iff_configCondIndep`,
  `condMutualInfoRVReal_markovBlanket_eq_zero`, `ae_eventually_cit_accepts_of_zero`,
  `ae_eventually_cit_rejects_of_pos`, `chain4Digraph`, `isAcyclic_chain4Digraph`, `chain4CPT`,
  `isCondProbTableFamily_chain4CPT`, `exists_gaussianAndCIT_witnesses`,
  `exists_collider_cit_separation_witness`.

## Source correspondence (`main.tex`)

- Section V.B ( and cubic transformation `y ↦ (W y)^3`):
  `pairedEquicorr`, `indepFun_pairedEquicorr_iff`,
  `toReal_mutualInfo_multivariateGaussian_pairedEquicorr`,
  `mutualInfo_multivariateGaussian_pairedEquicorr_eq_top`, `cubicTransform`,
  `mutualInfoRV_cubicTransform_eq`, `mutualInfoRV_pairedEquicorr_cubicTransform`,
  `mutualInfoRV_pairedEquicorr_cubicTransform_eq_top`.
- Section V.C (Bayesian network Markov blankets & CMI independence test):
  `markovBlanket`, `dSeparated_singleton_compl_markovBlanket`,
  `condMutualInfoRVReal_markovBlanket_eq_zero`, `ae_eventually_cit_accepts_of_zero`,
  `ae_eventually_cit_rejects_of_pos`, `exists_collider_cit_separation_witness`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### 1. Multivariate Block-Equicorrelated Gaussian MI and Cubic Transformation Invariance -/

section MultivariateGaussianAndCubic

/-- Block covariance matrix `Σ_{XY} = [[I_d, ρ I_d], [ρ I_d, I_d]]` on `Fin d ⊕ Fin d` pairing
`X_i` and `Y_i` with correlation `ρ` and leaving all cross-index pairs `(X_i, Y_j)` (`i ≠ j`)
uncorrelated. -/
def pairedEquicorr (d : ℕ) (ρ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (ρ • 1) (ρ • 1) 1

lemma pairedEquicorr_def (d : ℕ) (ρ : ℝ) :
    pairedEquicorr d ρ = Matrix.fromBlocks 1 (ρ • 1) (ρ • 1) 1 := rfl

@[simp, grind =] lemma pairedEquicorr_apply_inl_inl (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    pairedEquicorr d ρ (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [pairedEquicorr, Matrix.one_apply]

@[simp, grind =] lemma pairedEquicorr_apply_inl_inr (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    pairedEquicorr d ρ (Sum.inl i) (Sum.inr j) = if i = j then ρ else 0 := by
  by_cases h : i = j <;> simp [pairedEquicorr, h]

@[simp, grind =] lemma pairedEquicorr_apply_inr_inl (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    pairedEquicorr d ρ (Sum.inr i) (Sum.inl j) = if i = j then ρ else 0 := by
  by_cases h : i = j <;> simp [pairedEquicorr, h]

@[simp, grind =] lemma pairedEquicorr_apply_inr_inr (d : ℕ) (ρ : ℝ) (i j : Fin d) :
    pairedEquicorr d ρ (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [pairedEquicorr, Matrix.one_apply]

/-- `pairedEquicorr d ρ` is Hermitian (symmetric). -/
theorem isHermitian_pairedEquicorr (d : ℕ) (ρ : ℝ) : (pairedEquicorr d ρ).IsHermitian := by
  ext (i | i) (j | j) <;> simp [eq_comm]

private def pairedEquivProdFinTwo (d : ℕ) : (Fin d ⊕ Fin d) ≃ (Fin 2 × Fin d) where
  toFun s := match s with | Sum.inl i => (0, i) | Sum.inr i => (1, i)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv s := by cases s <;> simp
  right_inv p := by rcases p with ⟨a, j⟩; fin_cases a <;> simp

/-- Exact determinant `(pairedEquicorr d ρ).det = (1 - ρ ^ 2) ^ d`. -/
theorem det_pairedEquicorr (d : ℕ) (ρ : ℝ) : (pairedEquicorr d ρ).det = (1 - ρ ^ 2) ^ d := by
  let e := pairedEquivProdFinTwo d
  have hre : (pairedEquicorr d ρ).reindex e e =
      Matrix.blockDiagonal (fun _ : Fin d ↦ Matrix.equicorr (Fin 2) ρ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;>
      simp [e, pairedEquivProdFinTwo, Matrix.blockDiagonal_apply, hij]
  rw [← Matrix.det_reindex_self e (pairedEquicorr d ρ), hre, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_fin]
  have hdet2 : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
    rw [Matrix.det_equicorr]
    simp only [Fintype.card_fin]
    ring
  rw [hdet2]

private lemma pairedEquicorr_quadForm (d : ℕ) (ρ : ℝ) (v : (Fin d ⊕ Fin d) → ℝ) :
    v ⬝ᵥ (pairedEquicorr d ρ *ᵥ v) =
      ∑ i : Fin d, (v (Sum.inl i) ^ 2 + 2 * ρ * v (Sum.inl i) * v (Sum.inr i) +
        v (Sum.inr i) ^ 2) := by
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pairedEquicorr_apply_inl_inl,
    pairedEquicorr_apply_inl_inr, pairedEquicorr_apply_inr_inl, pairedEquicorr_apply_inr_inr,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- `pairedEquicorr d ρ` is positive semidefinite whenever `|ρ| ≤ 1`. -/
theorem posSemidef_pairedEquicorr_of_abs_le_one (d : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (pairedEquicorr d ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_pairedEquicorr d ρ) fun v ↦ ?_
  rw [star_trivial, pairedEquicorr_quadForm]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 := abs_le.mp hρ
  have h_id : 2 * (v (Sum.inl i) ^ 2 + 2 * ρ * v (Sum.inl i) * v (Sum.inr i) +
      v (Sum.inr i) ^ 2) =
      (1 - ρ) * (v (Sum.inl i) - v (Sum.inr i)) ^ 2 +
        (1 + ρ) * (v (Sum.inl i) + v (Sum.inr i)) ^ 2 := by ring
  have hnn : 0 ≤ (1 - ρ) * (v (Sum.inl i) - v (Sum.inr i)) ^ 2 +
      (1 + ρ) * (v (Sum.inl i) + v (Sum.inr i)) ^ 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h1.2) (sq_nonneg _))
      (mul_nonneg (by linarith [h1.1]) (sq_nonneg _))
  linarith

/-- `pairedEquicorr d ρ` is positive definite iff `d = 0 ∨ |ρ| < 1`. -/
theorem posDef_pairedEquicorr_iff (d : ℕ) (ρ : ℝ) :
    (pairedEquicorr d ρ).PosDef ↔ d = 0 ∨ |ρ| < 1 := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      let v₁ : (Fin d ⊕ Fin d) → ℝ := fun s ↦
        if s = Sum.inl i₀ then 1 else if s = Sum.inr i₀ then -1 else 0
      have hv₁ : v₁ ≠ 0 := fun hz ↦ by
        have := congrFun hz (Sum.inl i₀)
        norm_num [v₁] at this
      have hq₁ := h.dotProduct_mulVec_pos hv₁
      rw [star_trivial, pairedEquicorr_quadForm] at hq₁
      have hsum₁ : ∑ i : Fin d, (v₁ (Sum.inl i) ^ 2 + 2 * ρ * v₁ (Sum.inl i) * v₁ (Sum.inr i) +
          v₁ (Sum.inr i) ^ 2) = 2 - 2 * ρ := by
        rw [Finset.sum_eq_single i₀]
        · simp [v₁]; ring
        · intro i _ hi
          simp [v₁, hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      rw [hsum₁] at hq₁
      let v₂ : (Fin d ⊕ Fin d) → ℝ := fun s ↦
        if s = Sum.inl i₀ then 1 else if s = Sum.inr i₀ then 1 else 0
      have hv₂ : v₂ ≠ 0 := fun hz ↦ by
        have := congrFun hz (Sum.inl i₀)
        norm_num [v₂] at this
      have hq₂ := h.dotProduct_mulVec_pos hv₂
      rw [star_trivial, pairedEquicorr_quadForm] at hq₂
      have hsum₂ : ∑ i : Fin d, (v₂ (Sum.inl i) ^ 2 + 2 * ρ * v₂ (Sum.inl i) * v₂ (Sum.inr i) +
          v₂ (Sum.inr i) ^ 2) = 2 + 2 * ρ := by
        rw [Finset.sum_eq_single i₀]
        · simp [v₂]; ring
        · intro i _ hi
          simp [v₂, hi]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      rw [hsum₂] at hq₂
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro (rfl | hρ)
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_pairedEquicorr 0 ρ) fun v hv ↦ ?_
      exfalso; apply hv; ext (i | i) <;> exact Fin.elim0 i
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_pairedEquicorr d ρ) fun v hv ↦ ?_
      rw [star_trivial, pairedEquicorr_quadForm]
      have h1 := abs_lt.mp hρ
      have hne : ∃ i : Fin d, v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext (i | i)
        · exact (hall i).1
        · exact (hall i).2
      obtain ⟨i₀, hi₀⟩ := hne
      have hterm_nn : ∀ i : Fin d, 0 ≤ v (Sum.inl i) ^ 2 + 2 * ρ * v (Sum.inl i) * v (Sum.inr i) +
          v (Sum.inr i) ^ 2 := fun i ↦ by
        have h_id : 2 * (v (Sum.inl i) ^ 2 + 2 * ρ * v (Sum.inl i) * v (Sum.inr i) +
            v (Sum.inr i) ^ 2) =
            (1 - ρ) * (v (Sum.inl i) - v (Sum.inr i)) ^ 2 +
              (1 + ρ) * (v (Sum.inl i) + v (Sum.inr i)) ^ 2 := by ring
        have hnn : 0 ≤ (1 - ρ) * (v (Sum.inl i) - v (Sum.inr i)) ^ 2 +
            (1 + ρ) * (v (Sum.inl i) + v (Sum.inr i)) ^ 2 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr h1.2.le) (sq_nonneg _))
            (mul_nonneg (by linarith [h1.1]) (sq_nonneg _))
        linarith
      have hterm_pos : 0 < v (Sum.inl i₀) ^ 2 + 2 * ρ * v (Sum.inl i₀) * v (Sum.inr i₀) +
          v (Sum.inr i₀) ^ 2 := by
        have h_id : 2 * (v (Sum.inl i₀) ^ 2 + 2 * ρ * v (Sum.inl i₀) * v (Sum.inr i₀) +
            v (Sum.inr i₀) ^ 2) =
            (1 - ρ) * (v (Sum.inl i₀) - v (Sum.inr i₀)) ^ 2 +
              (1 + ρ) * (v (Sum.inl i₀) + v (Sum.inr i₀)) ^ 2 := by ring
        have h1m : 0 < 1 - ρ := by linarith
        have h1p : 0 < 1 + ρ := by linarith
        have hsq_pos : 0 < (v (Sum.inl i₀) - v (Sum.inr i₀)) ^ 2 +
            (v (Sum.inl i₀) + v (Sum.inr i₀)) ^ 2 := by
          have hid2 : (v (Sum.inl i₀) - v (Sum.inr i₀)) ^ 2 +
              (v (Sum.inl i₀) + v (Sum.inr i₀)) ^ 2 =
              2 * (v (Sum.inl i₀) ^ 2 + v (Sum.inr i₀) ^ 2) := by ring
          rw [hid2]
          rcases hi₀ with h | h
          · exact mul_pos two_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))
          · exact mul_pos two_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
        have hpos2 : 0 < (1 - ρ) * (v (Sum.inl i₀) - v (Sum.inr i₀)) ^ 2 +
            (1 + ρ) * (v (Sum.inl i₀) + v (Sum.inr i₀)) ^ 2 := by
          by_cases hsub : v (Sum.inl i₀) - v (Sum.inr i₀) = 0
          · have hadd : 0 < (v (Sum.inl i₀) + v (Sum.inr i₀)) ^ 2 := by
              rw [hsub, zero_pow two_ne_zero, zero_add] at hsq_pos; exact hsq_pos
            exact add_pos_of_nonneg_of_pos (mul_nonneg h1m.le (sq_nonneg _)) (mul_pos h1p hadd)
          · exact add_pos_of_pos_of_nonneg (mul_pos h1m (sq_pos_of_ne_zero hsub))
              (mul_nonneg h1p.le (sq_nonneg _))
        linarith
      exact Finset.sum_pos' (fun i _ ↦ hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩

private lemma klDiv_map_measurableEquiv_app {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν :=
  le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) <| by
    have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
    simpa [Measure.map_map e.symm.measurable e.measurable] using h

private lemma map_sumEquivProd_fst_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl) := by
  simpa using TauCeti.Probability.map_comp_multivariateGaussian m hS (Sum.inl : ι → ι ⊕ κ)

private lemma map_sumEquivProd_snd_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) := by
  simpa using TauCeti.Probability.map_comp_multivariateGaussian m hS (Sum.inr : κ → ι ⊕ κ)

private lemma map_sumEquivProd_multivariateGaussian_one (d : ℕ) :
    (multivariateGaussian 0 (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).map
        EuclideanSpace.sumEquivProd =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hind : IndepFun (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
        (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 Matrix.PosSemidef.one]
    ext i j
    simp [Matrix.submatrix_apply]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      (EuclideanSpace.sumEquivProd x).1) _)
    (by fun_prop : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      (EuclideanSpace.sumEquivProd x).2) _)).mp hind
  have h1 : (multivariateGaussian 0 (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = multivariateGaussian 0 1 := by
    rw [map_sumEquivProd_fst_multivariateGaussian 0 Matrix.PosSemidef.one]
    have hm : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))).1 = 0 := by
      ext i; simp
    have hs : (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ).submatrix Sum.inl Sum.inl = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [hm, hs]
  have h2 : (multivariateGaussian 0 (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) = multivariateGaussian 0 1 := by
    rw [map_sumEquivProd_snd_multivariateGaussian 0 Matrix.PosSemidef.one]
    have hm : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))).2 = 0 := by
      ext i; simp
    have hs : (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ).submatrix Sum.inr Sum.inr = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [hm, hs]
  rwa [h1, h2] at hprod

private lemma pairedEquicorr_submatrix_inl (d : ℕ) (ρ : ℝ) :
    (pairedEquicorr d ρ).submatrix Sum.inl Sum.inl = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma pairedEquicorr_submatrix_inr (d : ℕ) (ρ : ℝ) :
    (pairedEquicorr d ρ).submatrix Sum.inr Sum.inr = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Both block marginals `(X, Y)` of
`(multivariateGaussian 0 (pairedEquicorr d ρ)).map sumEquivProd` follow `multivariateGaussian 0 1`
(`Cov(X) = Cov(Y) = I_d`). -/
theorem marginals_multivariateGaussian_pairedEquicorr (d : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    let P := (multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd
    P.fst = multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      P.snd = multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hS : (pairedEquicorr d ρ).PosSemidef := posSemidef_pairedEquicorr_of_abs_le_one d hρ
  have hm1 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))).1 = 0 := by
    ext i; simp
  have hm2 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))).2 = 0 := by
    ext i; simp
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    change (multivariateGaussian 0 (pairedEquicorr d ρ)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = _
    rw [map_sumEquivProd_fst_multivariateGaussian 0 hS, hm1, pairedEquicorr_submatrix_inl]
  · rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    change (multivariateGaussian 0 (pairedEquicorr d ρ)).map
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) = _
    rw [map_sumEquivProd_snd_multivariateGaussian 0 hS, hm2, pairedEquicorr_submatrix_inr]

/-- **Block independence characterization**: for `0 < d` and `|ρ| ≤ 1`,
the two coordinate blocks `(X, Y)` of `N(0, pairedEquicorr d ρ)` are independent if and only if
`ρ = 0`. -/
theorem indepFun_pairedEquicorr_iff {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IndepFun Prod.fst Prod.snd
      ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd) ↔
      ρ = 0 := by
  have hS : (pairedEquicorr d ρ).PosSemidef := posSemidef_pairedEquicorr_of_abs_le_one d hρ
  have hP_iff : IndepFun Prod.fst Prod.snd
        ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd) ↔
      IndepFun (fun x : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
        (multivariateGaussian 0 (pairedEquicorr d ρ)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable,
      indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
      Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_snd (by fun_prop)]
    have hid : ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2)) =
        (multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd :=
      Measure.map_id
    have hcomp : (multivariateGaussian 0 (pairedEquicorr d ρ)).map
        (fun x ↦ ((EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd x).2)) =
        (multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd := rfl
    rw [hid, hcomp]
    rfl
  rw [hP_iff, TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS]
  constructor
  · intro hzero
    have h00 := congrFun (congrFun hzero ⟨0, hd⟩) ⟨0, hd⟩
    simpa [Matrix.submatrix_apply] using h00
  · rintro rfl
    ext i j
    simp [Matrix.submatrix_apply]

/-- **Multivariate Gaussian mutual information formula**: for
`(X, Y) ~ N(0, [[I_d, ρ I_d], [ρ I_d, I_d]])` with `|ρ| < 1`,
`I(X; Y) = ENNReal.ofReal (-(d / 2) * log (1 - ρ ^ 2))`. -/
theorem mutualInfo_multivariateGaussian_pairedEquicorr (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    InformationTheory.mutualInfo
      ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd) =
      ENNReal.ofReal (-(d : ℝ) / 2 * Real.log (1 - ρ ^ 2)) := by
  have hmarg := marginals_multivariateGaussian_pairedEquicorr d hρ.le
  let e : EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv
  have he_eq : (e : EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = EuclideanSpace.sumEquivProd := rfl
  have hpd : (pairedEquicorr d ρ).PosDef := (posDef_pairedEquicorr_iff d ρ).mpr (Or.inr hρ)
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ
    nlinarith
  have htr : (pairedEquicorr d ρ).trace = 2 * (d : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, pairedEquicorr_apply_inl_inl,
      pairedEquicorr_apply_inr_inr, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  rw [InformationTheory.mutualInfo_def, hmarg.1, hmarg.2,
    ← map_sumEquivProd_multivariateGaussian_one d, ← he_eq,
    klDiv_map_measurableEquiv_app _ _ e,
    InformationTheory.klDiv_multivariateGaussian_same_mean 0 hpd Matrix.PosDef.one,
    Matrix.det_one, inv_one, Matrix.one_mul, det_pairedEquicorr, htr, Fintype.card_sum,
    Fintype.card_fin, Real.log_div one_ne_zero (pow_pos h1ρ d).ne', Real.log_one, Real.log_pow]
  congr 1
  push_cast
  ring

/-- **Real-valued multivariate Gaussian mutual information**:
`I(X; Y).toReal = -(d / 2) * log (1 - ρ ^ 2)` for `|ρ| < 1`. -/
theorem toReal_mutualInfo_multivariateGaussian_pairedEquicorr (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    (InformationTheory.mutualInfo
      ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd)).toReal =
      -(d : ℝ) / 2 * Real.log (1 - ρ ^ 2) := by
  rw [mutualInfo_multivariateGaussian_pairedEquicorr d hρ, ENNReal.toReal_ofReal]
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.mp hρ
    nlinarith
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hlog : Real.log (1 - ρ ^ 2) ≤ 0 := Real.log_nonpos h1ρ_pos.le h1ρ_le
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  nlinarith

/-- **Singular boundary at `|ρ| = 1`**: when `0 < d` and `|ρ| = 1`, the mutual information of
`(multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd` is infinite (`⊤`).
-/
theorem mutualInfo_multivariateGaussian_pairedEquicorr_eq_top {d : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ : |ρ| = 1) :
    InformationTheory.mutualInfo
      ((multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd) = ⊤ := by
  have hρ2 : ρ ^ 2 = 1 := by
    rw [← sq_abs, hρ, one_pow]
  have hmarg := marginals_multivariateGaussian_pairedEquicorr d hρ.le
  let e : EuclideanSpace ℝ (Fin d ⊕ Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv
  have he_eq : (e : EuclideanSpace ℝ (Fin d ⊕ Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = EuclideanSpace.sumEquivProd := rfl
  rw [InformationTheory.mutualInfo_def, hmarg.1, hmarg.2,
    ← map_sumEquivProd_multivariateGaussian_one d, ← he_eq, klDiv_map_measurableEquiv_app _ _ e]
  let i₀ : Fin d := ⟨0, hd⟩
  let v : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    EuclideanSpace.single (Sum.inr i₀) 1 - ρ • EuclideanSpace.single (Sum.inl i₀) 1
  let L : EuclideanSpace ℝ (Fin d ⊕ Fin d) →L[ℝ] ℝ := innerSL ℝ v
  have hv_norm : ‖L‖ ^ 2 = 2 := by
    have hL_norm : ‖L‖ = ‖v‖ := innerSL_apply_norm ℝ v
    rw [hL_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hinl : ∑ i : Fin d, ‖v (Sum.inl i)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [v, Real.norm_eq_abs, sq_abs, hρ2]
      · intro i _ hi
        simp [v, hi]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hinr : ∑ i : Fin d, ‖v (Sum.inr i)‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [v]
      · intro i _ hi
        simp [v, hi]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    rw [hinl, hinr]
    norm_num
  have hS : (pairedEquicorr d ρ).PosSemidef := posSemidef_pairedEquicorr_of_abs_le_one d hρ.le
  have hvar_S : Var[L; multivariateGaussian 0 (pairedEquicorr d ρ)] = 0 := by
    change Var[fun x ↦ ⟪v, x⟫; multivariateGaussian 0 (pairedEquicorr d ρ)] = 0
    have hcb : covarianceBilin (multivariateGaussian 0 (pairedEquicorr d ρ)) v v =
        cov[fun x ↦ ⟪v, x⟫, fun x ↦ ⟪v, x⟫; multivariateGaussian 0 (pairedEquicorr d ρ)] :=
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id v v
    rw [← covariance_self (by fun_prop), ← hcb, covarianceBilin_multivariateGaussian hS,
      pairedEquicorr_quadForm, Finset.sum_eq_single i₀]
    · simp only [v, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
        ↓reduceIte, reduceCtorEq, mul_one, mul_zero, sub_zero, zero_sub]
      ring_nf
      linarith [hρ2]
    · intro i _ hi
      simp [v, hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  have hmap_S : (multivariateGaussian 0 (pairedEquicorr d ρ)).map L = Measure.dirac 0 := by
    rw [IsGaussian.map_eq_gaussianReal]
    have hmean : (multivariateGaussian 0 (pairedEquicorr d ρ))[L] = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
        map_zero]
    simp only [hmean, hvar_S, Real.toNNReal_zero, gaussianReal_zero_var]
  have hmap_one : (multivariateGaussian 0
      (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)).map L = gaussianReal 0 2 := by
    rw [multivariateGaussian_zero_one, IsGaussian.map_eq_gaussianReal,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, hv_norm]
    norm_num
  have hnot_ac : ¬ multivariateGaussian 0 (pairedEquicorr d ρ) ≪
      multivariateGaussian 0 (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    intro hac
    have hnull : (multivariateGaussian 0
        (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)) (L ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap_one]
      exact gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton 0)
    have hone : (multivariateGaussian 0 (pairedEquicorr d ρ)) (L ⁻¹' {0}) = 1 := by
      rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap_S,
        Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    have hzero := hac hnull
    rw [hone] at hzero
    exact one_ne_zero hzero
  exact InformationTheory.klDiv_of_not_ac hnot_ac

/-- Homeomorphism `t ↦ t ^ 3` on `ℝ` with inverse `Real.signedCbrt`. -/
def cubeHomeomorph : ℝ ≃ₜ ℝ where
  toFun t := t ^ 3
  invFun := Real.signedCbrt
  left_inv := Real.signedCbrt_cube
  right_inv := Real.signedCbrt_pow_three
  continuous_toFun := by fun_prop
  continuous_invFun := Real.continuous_signedCbrt

@[simp, grind =] lemma cubeHomeomorph_apply (t : ℝ) : cubeHomeomorph t = t ^ 3 := rfl
@[simp, grind =] lemma cubeHomeomorph_symm_apply (t : ℝ) :
    cubeHomeomorph.symm t = Real.signedCbrt t := rfl

/-- Coordinatewise cubic matrix transformation `y ↦ (W y)^{\circ 3}` on `EuclideanSpace ℝ (Fin d)`.
-/
def cubicTransform {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((W.mulVec y.ofLp) i) ^ 3

lemma cubicTransform_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    cubicTransform W y = WithLp.toLp 2 fun i ↦ ((W.mulVec y.ofLp) i) ^ 3 := rfl

@[simp, grind =] lemma cubicTransform_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cubicTransform W y i = ((W.mulVec y.ofLp) i) ^ 3 := rfl

/-- Measurable equivalence induced by `cubicTransform W` when `W` is invertible (`IsUnit W.det`).
-/
def cubicTransformEquiv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : IsUnit W.det) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  let hmul : W.mulVecLin.comp W⁻¹.mulVecLin = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hW]
  let hmul' : W⁻¹.mulVecLin.comp W.mulVecLin = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hW]
  let leW : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap W.mulVecLin W⁻¹.mulVecLin hmul hmul'
  let heW : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans leW).trans
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm |>.toContinuousLinearEquiv
  let hLp : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    { toEquiv := WithLp.equiv 2 (Fin d → ℝ)
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ) }
  let heCube : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (hLp.trans (Homeomorph.piCongrRight fun _ : Fin d ↦ cubeHomeomorph)).trans hLp.symm
  (heW.toHomeomorph.trans heCube).toMeasurableEquiv

@[simp, grind =] lemma cubicTransformEquiv_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : IsUnit W.det) (y : EuclideanSpace ℝ (Fin d)) :
    cubicTransformEquiv W hW y = cubicTransform W y := by
  ext i
  rfl

/-- **Exact invariance of mutual information under measurable equivalences**:
`I(eX ∘ X; eY ∘ Y) = I(X; Y)`. -/
theorem mutualInfoRV_comp_measurableEquiv {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (eX : α ≃ᵐ γ) (eY : β ≃ᵐ δ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV (eX ∘ X) (eY ∘ Y) P =
      InformationTheory.mutualInfoRV X Y P := by
  refine le_antisymm
    (InformationTheory.mutualInfoRV_comp_le hX hY eX.measurable eY.measurable) ?_
  have hle := InformationTheory.mutualInfoRV_comp_le
    (eX.measurable.comp_aemeasurable hX) (eY.measurable.comp_aemeasurable hY)
    eX.symm.measurable eY.symm.measurable
  have hX' : (eX.symm ∘ (eX ∘ X)) = X := funext fun ω ↦ eX.left_inv (X ω)
  have hY' : (eY.symm ∘ (eY ∘ Y)) = Y := funext fun ω ↦ eY.left_inv (Y ω)
  rwa [hX', hY'] at hle

/-- **Cubic transformation invariance of mutual information** (`y ↦ (W y)^{\circ 3}`): for any
invertible `d × d` matrix `W`, `I(X; cubicTransform W ∘ Y) = I(X; Y)`. -/
theorem mutualInfoRV_cubicTransform_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (hW : IsUnit W.det)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV X (fun ω ↦ cubicTransform W (Y ω)) P =
      InformationTheory.mutualInfoRV X Y P := by
  have heq : (fun ω ↦ cubicTransform W (Y ω)) = cubicTransformEquiv W hW ∘ Y :=
    funext fun ω ↦ (cubicTransformEquiv_apply W hW (Y ω)).symm
  rw [heq]
  exact mutualInfoRV_comp_measurableEquiv (MeasurableEquiv.refl α)
    (cubicTransformEquiv W hW) hX hY

/-- **Invariance on the multivariate Gaussian benchmark** ( + cubic transform):
under `(X, Y) ~ N(0, pairedEquicorr d ρ)` (`|ρ| < 1`), applying any invertible cubic map
`y ↦ (W y)^{\circ 3}` preserves the exact mutual information `-(d / 2) * log (1 - ρ ^ 2)`. -/
theorem mutualInfoRV_pairedEquicorr_cubicTransform {d : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : IsUnit W.det) :
    let P := (multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd
    InformationTheory.mutualInfoRV Prod.fst (fun p ↦ cubicTransform W p.2) P =
      ENNReal.ofReal (-(d : ℝ) / 2 * Real.log (1 - ρ ^ 2)) := by
  intro P
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : AEMeasurable EuclideanSpace.sumEquivProd _)).mpr inferInstance
  rw [mutualInfoRV_cubicTransform_eq W hW measurable_fst.aemeasurable
    measurable_snd.aemeasurable, InformationTheory.mutualInfoRV_def]
  have hid : P.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2)) = P :=
    Measure.map_id
  change InformationTheory.mutualInfo
    (P.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2))) = _
  rw [hid]
  exact mutualInfo_multivariateGaussian_pairedEquicorr d hρ

/-- **Singular cubic-invariance boundary at `|ρ| = 1`**: for `0 < d`, `|ρ| = 1`, and any
invertible `d × d` matrix `W`, `y ↦ (W y)^{\circ 3}` preserves infinite mutual information. -/
theorem mutualInfoRV_pairedEquicorr_cubicTransform_eq_top {d : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ : |ρ| = 1) (W : Matrix (Fin d) (Fin d) ℝ) (hW : IsUnit W.det) :
    let P := (multivariateGaussian 0 (pairedEquicorr d ρ)).map EuclideanSpace.sumEquivProd
    InformationTheory.mutualInfoRV Prod.fst (fun p ↦ cubicTransform W p.2) P = ⊤ := by
  intro P
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : AEMeasurable EuclideanSpace.sumEquivProd _)).mpr inferInstance
  rw [mutualInfoRV_cubicTransform_eq W hW measurable_fst.aemeasurable
    measurable_snd.aemeasurable, InformationTheory.mutualInfoRV_def]
  have hid : P.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2)) = P :=
    Measure.map_id
  change InformationTheory.mutualInfo
    (P.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2))) = ⊤
  rw [hid]
  exact mutualInfo_multivariateGaussian_pairedEquicorr_eq_top hd hρ

end MultivariateGaussianAndCubic

/-! ### 2. Markov Blankets in Bayesian Networks and CMI Conditional Independence Testing -/

section MarkovBlanketAndCIT

/-- The **Markov blanket** of vertex `v` in a digraph `D`: its parents, its children, and the
other parents of its children (`(pa(v) ∪ ch(v)) ∪ ((⋃ c ∈ ch(v), pa(c)) \ {v})`). -/
def markovBlanket {V : Type*} (D : Digraph V) (v : V) : Set V :=
  D.inNeighborSet v ∪ D.outNeighborSet v ∪
    ((⋃ c ∈ D.outNeighborSet v, D.inNeighborSet c) \ {v})

lemma markovBlanket_def {V : Type*} (D : Digraph V) (v : V) :
    markovBlanket D v = D.inNeighborSet v ∪ D.outNeighborSet v ∪
      ((⋃ c ∈ D.outNeighborSet v, D.inNeighborSet c) \ {v}) := rfl

@[simp, grind =] lemma mem_markovBlanket_iff {V : Type*} {D : Digraph V} {v u : V} :
    u ∈ markovBlanket D v ↔ D.Adj u v ∨ D.Adj v u ∨
      ((∃ c, D.Adj v c ∧ D.Adj u c) ∧ u ≠ v) := by
  simp [markovBlanket, Digraph.mem_inNeighborSet_iff, Digraph.mem_outNeighborSet_iff,
    or_assoc]

lemma notMem_markovBlanket_self {V : Type*} {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    v ∉ markovBlanket D v := by
  rw [mem_markovBlanket_iff]
  rintro (h | h | ⟨_, hne⟩)
  · exact hD.not_adj_self v h
  · exact hD.not_adj_self v h
  · exact hne rfl

/-- **Markov blanket d-separation**: in any acyclic digraph `D`, every vertex `v` is d-separated
from all non-blanket vertices `(insert v (markovBlanket D v))ᶜ` given `markovBlanket D v`. -/
theorem dSeparated_singleton_compl_markovBlanket {V : Type*} {D : Digraph V} (hD : D.IsAcyclic)
    (v : V) :
    D.DSeparated {v} (insert v (markovBlanket D v))ᶜ (markovBlanket D v) := by
  rintro a ha b hb p hp
  have hav : a = v := Set.mem_singleton_iff.mp ha
  subst a
  cases p with
  | nil =>
    exact hb (Set.mem_insert v (markovBlanket D v))
  | @cons _ u₁ _ hadj₁ p₁ =>
    have hvu₁ : v ≠ u₁ ∧ (D.Adj v u₁ ∨ D.Adj u₁ v) := by
      simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj₁
    have hu₁_mb : u₁ ∈ markovBlanket D v := mem_markovBlanket_iff.mpr <| by
      rcases hvu₁.2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    cases p₁ with
    | nil =>
      exact hb (Set.mem_insert_of_mem v hu₁_mb)
    | @cons _ u₂ _ hadj₂ p₂ =>
      have hk0 := hp.1.2.2 0 (by simp)
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at hk0
      rcases hvu₁.2 with hvu | huv
      · have hcol : D.Adj v u₁ ∧ D.Adj u₂ u₁ := by
          by_contra hnc
          exact hk0.2 hnc hu₁_mb
        have hu₂_ne : u₂ ≠ v := by
          have hnodup : ([v, u₁, u₂] ++ p₂.support.tail).Nodup := by
            simpa [SimpleGraph.Walk.isPath_def] using hp.2
          intro heq
          subst heq
          simp at hnodup
        have hu₂_mb : u₂ ∈ markovBlanket D v :=
          mem_markovBlanket_iff.mpr (Or.inr (Or.inr ⟨⟨u₁, hvu, hcol.2⟩, hu₂_ne⟩))
        cases p₂ with
        | nil =>
          exact hb (Set.mem_insert_of_mem v hu₂_mb)
        | @cons _ u₃ _ hadj₃ p₃ =>
          have hk1 := hp.1.2.2 1 (by simp)
          simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at hk1
          have hnot_adj : ¬ D.Adj u₁ u₂ := hD.isOriented.not_adj_symm hcol.2
          exact hk1.2 (fun h ↦ hnot_adj h.1) hu₂_mb
      · have hnot_adj : ¬ D.Adj v u₁ := hD.isOriented.not_adj_symm huv
        exact hk0.2 (fun h ↦ hnot_adj h.1) hu₁_mb

/-- **Bayesian network Markov blanket conditional independence**: for every probability
distribution `p` admitting a Bayesian network factorization over a finite acyclic digraph `D`,
node `v` is conditionally independent of `(insert v (markovBlanket D v))ᶜ` given
`markovBlanket D v`. -/
theorem configCondIndep_markovBlanket {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) (v : V) :
    configCondIndep hp {v} (insert v (markovBlanket D v))ᶜ (markovBlanket D v) := by
  have hGM := hfac.isDirectedGlobalMarkov hp hD
  refine hGM ?_ ?_ ?_ (dSeparated_singleton_compl_markovBlanket hD v)
  · rw [Set.disjoint_singleton_left]
    intro hmem
    exact hmem (Set.mem_insert v (markovBlanket D v))
  · rw [Set.disjoint_singleton_left]
    exact notMem_markovBlanket_self hD.isLoopless v
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    exact hu1 (Set.mem_insert_of_mem v hu2)

/-- **Conditional mutual information equivalence for discrete graphical models**: for pairwise
disjoint blocks `{v}`, `B`, `C`, vanishing `condMutualInfoRVReal` of `x v` and `x|_B` given `x|_C`
under `hp.toPMF.toMeasure` holds if and only if `configCondIndep hp {v} B C`. -/
theorem condMutualInfoRVReal_eq_zero_iff_configCondIndep {V : Type*} [Fintype V]
    [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {v : V} {B C : Set V} [DecidablePred (· ∈ B)] [DecidablePred (· ∈ C)]
    (hvB : v ∉ B) (hvC : v ∉ C) (hBC : Disjoint B C) :
    InformationTheory.condMutualInfoRVReal (fun x : ∀ w, α w ↦ x v)
      (fun x (j : B) ↦ x j.1) (fun x (k : C) ↦ x k.1) hp.toPMF.toMeasure = 0 ↔
      configCondIndep hp {v} B C := by
  classical
  let μ : Measure (∀ w, α w) := hp.toPMF.toMeasure
  let U : (∀ w, α w) → α v := fun x ↦ x v
  let V_rv : (∀ w, α w) → ∀ j : B, α j.1 := fun x j ↦ x j.1
  let W : (∀ w, α w) → ∀ k : C, α k.1 := fun x k ↦ x k.1
  have hdisj : Disjoint ({v} : Set V) B := Set.disjoint_singleton_left.mpr hvB
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint hp hdisj]
  rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hreal_eq : ∀ S : Set (∀ w, α w),
      μ.real S = ∑ y : ∀ w, α w, if y ∈ S then p y else 0 := fun S ↦ by
    rw [Measure.real, PMF.toMeasure_apply_fintype hp.toPMF S]
    have hsum : (∑ y : ∀ w, α w, S.indicator hp.toPMF y).toReal =
        ∑ y : ∀ w, α w, (S.indicator hp.toPMF y).toReal :=
      ENNReal.toReal_sum fun y _ ↦ by
        by_cases hy : y ∈ S <;> simp [hy]
    rw [hsum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, hp.toReal_toPMF_apply, ite_eq_left hy]
    · simp [hy]
  have hW_eq : ∀ x : ∀ w, α w,
      μ.real (W ⁻¹' {W x}) = cylinderMarginal p C x := fun x ↦ by
    rw [hreal_eq, cylinderMarginal_eq_sum]
    refine (congrArg (fun i : Fintype (∀ w, α w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ _)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hcond : y ∈ W ⁻¹' {W x} ↔ ∀ w ∈ C, y w = x w := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, W, Subtype.forall]
    by_cases hy : y ∈ W ⁻¹' {W x}
    · rw [ite_eq_left hy, ite_eq_left (hcond.mp hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt hcond.mpr hy)]
  have hUW_eq : ∀ x : ∀ w, α w,
      μ.real (U ⁻¹' {U x} ∩ W ⁻¹' {W x}) = cylinderMarginal p ({v} ∪ C) x := fun x ↦ by
    rw [hreal_eq, cylinderMarginal_eq_sum]
    refine (congrArg (fun i : Fintype (∀ w, α w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ _)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hcond : y ∈ U ⁻¹' {U x} ∩ W ⁻¹' {W x} ↔ ∀ w ∈ ({v} ∪ C : Set V), y w = x w := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        funext_iff, U, W, Subtype.forall]
      constructor
      · rintro ⟨hv, hC⟩ w (rfl | hwC)
        · exact hv
        · exact hC w hwC
      · intro h
        exact ⟨h v (Or.inl rfl), fun w hwC ↦ h w (Or.inr hwC)⟩
    by_cases hy : y ∈ U ⁻¹' {U x} ∩ W ⁻¹' {W x}
    · rw [ite_eq_left hy, ite_eq_left (hcond.mp hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt hcond.mpr hy)]
  have hVW_eq : ∀ x : ∀ w, α w,
      μ.real (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x}) = cylinderMarginal p (B ∪ C) x := fun x ↦ by
    rw [hreal_eq, cylinderMarginal_eq_sum]
    refine (congrArg (fun i : Fintype (∀ w, α w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ _)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hcond : y ∈ V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x} ↔ ∀ w ∈ B ∪ C, y w = x w := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        funext_iff, V_rv, W, Subtype.forall]
      constructor
      · rintro ⟨hB, hC⟩ w (hwB | hwC)
        · exact hB w hwB
        · exact hC w hwC
      · intro h
        exact ⟨fun w hwB ↦ h w (Or.inl hwB), fun w hwC ↦ h w (Or.inr hwC)⟩
    by_cases hy : y ∈ V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x}
    · rw [ite_eq_left hy, ite_eq_left (hcond.mp hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt hcond.mpr hy)]
  have hUVW_eq : ∀ x : ∀ w, α w,
      μ.real (U ⁻¹' {U x} ∩ (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x})) =
        cylinderMarginal p ({v} ∪ B ∪ C) x := fun x ↦ by
    rw [hreal_eq, cylinderMarginal_eq_sum]
    refine (congrArg (fun i : Fintype (∀ w, α w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ _)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    have hcond : y ∈ U ⁻¹' {U x} ∩ (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x}) ↔
        ∀ w ∈ ({v} ∪ B ∪ C : Set V), y w = x w := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        funext_iff, U, V_rv, W, Subtype.forall]
      constructor
      · rintro ⟨hv, hB, hC⟩ w ((rfl | hwB) | hwC)
        · exact hv
        · exact hB w hwB
        · exact hC w hwC
      · intro h
        exact ⟨h v (Or.inl (Or.inl rfl)), fun w hwB ↦ h w (Or.inl (Or.inr hwB)),
          fun w hwC ↦ h w (Or.inr hwC)⟩
    by_cases hy : y ∈ U ⁻¹' {U x} ∩ (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x})
    · rw [ite_eq_left hy, ite_eq_left (hcond.mp hy)]
    · rw [ite_eq_right hy, ite_eq_right (mt hcond.mpr hy)]
  constructor
  · intro h x
    have hx := h (U x) (V_rv x) (W x)
    change μ.real (U ⁻¹' {U x} ∩ (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x})) * μ.real (W ⁻¹' {W x}) =
      μ.real (U ⁻¹' {U x} ∩ W ⁻¹' {W x}) * μ.real (V_rv ⁻¹' {V_rv x} ∩ W ⁻¹' {W x}) at hx
    rwa [hUVW_eq x, hW_eq x, hUW_eq x, hVW_eq x] at hx
  · intro h u b w
    let x₀ : ∀ z, α z := fun z ↦
      if hz : z = v then hz ▸ u
      else if hzB : z ∈ B then b ⟨z, hzB⟩
      else if hzC : z ∈ C then w ⟨z, hzC⟩
      else hp.nonempty.some z
    have hx₀U : U x₀ = u := by simp [U, x₀]
    have hx₀V : V_rv x₀ = b := funext fun ⟨z, hzB⟩ ↦ by
      have hzv : z ≠ v := fun heq ↦ hvB (heq ▸ hzB)
      simp [V_rv, x₀, hzv, hzB]
    have hx₀W : W x₀ = w := funext fun ⟨z, hzC⟩ ↦ by
      have hzv : z ≠ v := fun heq ↦ hvC (heq ▸ hzC)
      have hzB : z ∉ B := Set.disjoint_right.mp hBC hzC
      simp [W, x₀, hzv, hzB, hzC]
    change μ.real (U ⁻¹' {u} ∩ (V_rv ⁻¹' {b} ∩ W ⁻¹' {w})) * μ.real (W ⁻¹' {w}) =
      μ.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) * μ.real (V_rv ⁻¹' {b} ∩ W ⁻¹' {w})
    rw [← hx₀U, ← hx₀V, ← hx₀W, hUVW_eq x₀, hW_eq x₀, hUW_eq x₀, hVW_eq x₀]
    exact h x₀

/-- **Zero conditional mutual information given the Markov blanket**: under any Bayesian network
distribution `p` over a finite acyclic digraph `D`, `I(X_v; X_{(v ∪ mb(v))ᶜ} | X_{mb(v)}) = 0`.
-/
theorem condMutualInfoRVReal_markovBlanket_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, DiscreteMeasurableSpace (α v)]
    [Fintype (∀ v, α v)] {D : Digraph V} {p : (∀ v, α v) → ℝ}
    (hp : IsProbDist p) (hD : D.IsAcyclic) (hfac : HasBayesianFactorization D p) (v : V)
    [DecidablePred (· ∈ (insert v (markovBlanket D v))ᶜ)]
    [DecidablePred (· ∈ markovBlanket D v)] :
    InformationTheory.condMutualInfoRVReal (fun x : ∀ w, α w ↦ x v)
      (fun x (j : ↑(insert v (markovBlanket D v))ᶜ) ↦ x j.1)
      (fun x (k : ↑(markovBlanket D v)) ↦ x k.1) hp.toPMF.toMeasure = 0 := by
  let B : Set V := (insert v (markovBlanket D v))ᶜ
  let C : Set V := markovBlanket D v
  have hvB : v ∉ B := fun h ↦ h (Set.mem_insert v C)
  have hvC : v ∉ C := notMem_markovBlanket_self hD.isLoopless v
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun u huB huC ↦
    huB (Set.mem_insert_of_mem v huC)
  exact (condMutualInfoRVReal_eq_zero_iff_configCondIndep hp hvB hvC hBC).mpr
    (configCondIndep_markovBlanket hp hD hfac v)

/-- **CIT true-negative consistency**: when conditional mutual information vanishes (`CMI = 0`) and
a strongly consistent estimator satisfies `IsStronglyConsistentApprox μ est 0`, any positive
threshold `0 < τ` accepts conditional independence (`est κ n ω < τ`) eventually almost surely. -/
theorem ae_eventually_cit_accepts_of_zero {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {est : K → ℕ → Ω → ℝ} (hcons : IsStronglyConsistentApprox μ est 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ : K, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, est κ n ω < τ := by
  obtain ⟨κ, hκ⟩ := hcons (τ / 4) (by linarith) (τ / 4) (by linarith) 1 one_pos
  refine ⟨κ, ?_⟩
  filter_upwards [hκ] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := (abs_le.mp (hN n hn)).1
  linarith

/-- **CIT true-positive consistency**: when conditional mutual information is positive
(`τ < CMI`) and a strongly consistent estimator satisfies `IsStronglyConsistentApprox μ est CMI`,
any decision threshold `τ < CMI` rejects conditional independence (`τ ≤ est κ n ω`) eventually
almost surely. -/
theorem ae_eventually_cit_rejects_of_pos {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {est : K → ℕ → Ω → ℝ} {cmi : ℝ} (hcons : IsStronglyConsistentApprox μ est cmi)
    {τ : ℝ} (hτ : τ < cmi) :
    ∃ κ : K, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, τ ≤ est κ n ω := by
  let gap := cmi - τ
  have hgap : 0 < gap := sub_pos.mpr hτ
  obtain ⟨κ, hκ⟩ := hcons (gap / 4) (by linarith) (gap / 4) (by linarith) 1 one_pos
  refine ⟨κ, ?_⟩
  filter_upwards [hκ] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := (abs_le.mp (hN n hn)).2
  linarith

/-- Directed 4-node Markov chain `0 → 1 → 2 → 3` on `Fin 4`. -/
def chain4Digraph : Digraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1

lemma chain4Digraph_def : chain4Digraph = ⟨fun u v : Fin 4 ↦ u.1 + 1 = v.1⟩ := rfl

@[simp, grind =] lemma chain4Digraph_adj {u v : Fin 4} :
    chain4Digraph.Adj u v ↔ u.1 + 1 = v.1 := .rfl

/-- `chain4Digraph` is acyclic. -/
theorem isAcyclic_chain4Digraph : chain4Digraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by change _ + 1 = _ at h; omega)⟩

/-- Conditional probability table family on `chain4Digraph` with symmetric uniform root `0` and
`2/3` persistence along each directed step `0 → 1 → 2 → 3`. -/
def chain4CPT :
    ∀ v : Fin 4, (chain4Digraph.inNeighborSet v → Bool) → Bool → ℝ
  | 0, _, _ => 1 / 2
  | 1, u, a => if a = u ⟨0, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3
  | 2, u, a => if a = u ⟨1, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3
  | 3, u, a => if a = u ⟨2, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3

lemma chain4CPT_def : chain4CPT =
    fun v : Fin 4 ↦ match v with
      | 0 => fun _ _ ↦ 1 / 2
      | 1 => fun u a ↦ if a = u ⟨0, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3
      | 2 => fun u a ↦ if a = u ⟨1, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3
      | 3 => fun u a ↦
          if a = u ⟨2, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ then 2 / 3 else 1 / 3 := by
  funext v u a
  fin_cases v <;> rfl

/-- `chain4CPT` is a valid conditional probability table family on `chain4Digraph`. -/
theorem isCondProbTableFamily_chain4CPT :
    IsCondProbTableFamily (α := fun _ ↦ Bool) chain4Digraph chain4CPT := by
  intro v u
  rw [isProbDist_iff]
  fin_cases v
  · simp only [chain4CPT, Fintype.sum_bool]
    norm_num
  · dsimp only [chain4CPT]
    refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]
    cases u ⟨0, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ <;> simp <;> norm_num
  · dsimp only [chain4CPT]
    refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]
    cases u ⟨1, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ <;> simp <;> norm_num
  · dsimp only [chain4CPT]
    refine ⟨fun _ ↦ by split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]
    cases u ⟨2, Digraph.mem_inNeighborSet_iff.mpr rfl⟩ <;> simp <;> norm_num

/-- Comprehensive non-vacuity and separation witnesses for Gaussian MI, cubic transformation
invariance, and Markov blanket d-separation / CMI vanishing on both `colliderDigraph` and the
4-node chain `chain4Digraph` (`0 → 1 → 2 → 3`). -/
theorem exists_gaussianAndCIT_witnesses :
    let P_gauss := (multivariateGaussian 0 (pairedEquicorr 20 (1 / 2))).map
      EuclideanSpace.sumEquivProd
    let W : Matrix (Fin 20) (Fin 20) ℝ := (2 : ℝ) • 1
    let hp_xor := isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)
    let hp4 := isProbDist_bayesianJointDist isAcyclic_chain4Digraph
      isCondProbTableFamily_chain4CPT
    IsUnit W.det ∧
      (InformationTheory.mutualInfo P_gauss).toReal = -10 * Real.log (3 / 4) ∧
      InformationTheory.mutualInfoRV Prod.fst (fun p ↦ cubicTransform W p.2) P_gauss =
        ENNReal.ofReal (-10 * Real.log (3 / 4)) ∧
      InformationTheory.mutualInfo
        ((multivariateGaussian 0 (pairedEquicorr 20 1)).map EuclideanSpace.sumEquivProd) = ⊤ ∧
      markovBlanket Digraph.colliderDigraph 2 = ({0, 1} : Set (Fin 3)) ∧
      Digraph.colliderDigraph.DSeparated {2}
        (insert 2 (markovBlanket Digraph.colliderDigraph 2))ᶜ
        (markovBlanket Digraph.colliderDigraph 2) ∧
      (let B : Set (Fin 3) := (insert 2 (markovBlanket Digraph.colliderDigraph 2))ᶜ
       let C : Set (Fin 3) := markovBlanket Digraph.colliderDigraph 2
       let _ : DecidablePred (· ∈ B) := Classical.decPred _
       let _ : DecidablePred (· ∈ C) := Classical.decPred _
       InformationTheory.condMutualInfoRVReal (fun x : Fin 3 → Bool ↦ x 2)
         (fun x (j : B) ↦ x j.1) (fun x (k : C) ↦ x k.1) hp_xor.toPMF.toMeasure = 0) ∧
      markovBlanket chain4Digraph 0 = ({1} : Set (Fin 4)) ∧
      (insert (0 : Fin 4) (markovBlanket chain4Digraph 0))ᶜ = ({2, 3} : Set (Fin 4)) ∧
      ((insert (0 : Fin 4) (markovBlanket chain4Digraph 0))ᶜ : Set (Fin 4)).Nonempty ∧
      chain4Digraph.DSeparated {0} (insert 0 (markovBlanket chain4Digraph 0))ᶜ
        (markovBlanket chain4Digraph 0) ∧
      (let B4 : Set (Fin 4) := (insert 0 (markovBlanket chain4Digraph 0))ᶜ
       let C4 : Set (Fin 4) := markovBlanket chain4Digraph 0
       let _ : DecidablePred (· ∈ B4) := Classical.decPred _
       let _ : DecidablePred (· ∈ C4) := Classical.decPred _
       InformationTheory.condMutualInfoRVReal (fun x : Fin 4 → Bool ↦ x 0)
         (fun x (j : B4) ↦ x j.1) (fun x (k : C4) ↦ x k.1) hp4.toPMF.toMeasure = 0) := by
  intro P_gauss W hp_xor hp4
  have hW_det : W.det = (2 : ℝ) ^ 20 := by
    simp [W, Fintype.card_fin]
  have hW_unit : IsUnit W.det := isUnit_iff_ne_zero.mpr (by rw [hW_det]; positivity)
  have hρ_half : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hρ_one : |(1 : ℝ)| = 1 := by norm_num
  have hmi_real : (InformationTheory.mutualInfo P_gauss).toReal = -10 * Real.log (3 / 4) := by
    rw [show P_gauss = (multivariateGaussian 0 (pairedEquicorr 20 (1 / 2))).map
        EuclideanSpace.sumEquivProd from rfl,
      toReal_mutualInfo_multivariateGaussian_pairedEquicorr 20 hρ_half]
    norm_num
  have hmi_cubic : InformationTheory.mutualInfoRV Prod.fst (fun p ↦ cubicTransform W p.2) P_gauss =
      ENNReal.ofReal (-10 * Real.log (3 / 4)) := by
    rw [show P_gauss = (multivariateGaussian 0 (pairedEquicorr 20 (1 / 2))).map
        EuclideanSpace.sumEquivProd from rfl,
      mutualInfoRV_pairedEquicorr_cubicTransform hρ_half W hW_unit]
    norm_num
  have hmb : markovBlanket Digraph.colliderDigraph 2 = ({0, 1} : Set (Fin 3)) := by
    ext u
    rw [mem_markovBlanket_iff]
    fin_cases u <;> simp [Digraph.colliderDigraph_adj]
  have hmb4 : markovBlanket chain4Digraph 0 = ({1} : Set (Fin 4)) := by
    ext u
    rw [mem_markovBlanket_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | ⟨⟨c, hc1, hc2⟩, _⟩)
      · exfalso
        change u.1 + 1 = 0 at h
        omega
      · exact Fin.ext (by change (0 : Fin 4).1 + 1 = u.1 at h; omega)
      · exfalso
        change (0 : Fin 4).1 + 1 = c.1 at hc1
        change u.1 + 1 = c.1 at hc2
        omega
    · rintro rfl
      exact Or.inr (Or.inl rfl)
  have hcompl4 :
      (insert (0 : Fin 4) (markovBlanket chain4Digraph 0))ᶜ = ({2, 3} : Set (Fin 4)) := by
    rw [hmb4]
    ext u
    fin_cases u <;> simp
  have hne4 : ((insert (0 : Fin 4) (markovBlanket chain4Digraph 0))ᶜ : Set (Fin 4)).Nonempty := by
    rw [hcompl4]
    exact ⟨2, by simp⟩
  have hcmi3 :
      (let B : Set (Fin 3) := (insert 2 (markovBlanket Digraph.colliderDigraph 2))ᶜ
       let C : Set (Fin 3) := markovBlanket Digraph.colliderDigraph 2
       let _ : DecidablePred (· ∈ B) := Classical.decPred _
       let _ : DecidablePred (· ∈ C) := Classical.decPred _
       InformationTheory.condMutualInfoRVReal (fun x : Fin 3 → Bool ↦ x 2)
         (fun x (j : B) ↦ x j.1) (fun x (k : C) ↦ x k.1) hp_xor.toPMF.toMeasure = 0) := by
    let _ : DecidablePred (· ∈ (insert (2 : Fin 3) (markovBlanket Digraph.colliderDigraph 2))ᶜ) :=
      Classical.decPred _
    let _ : DecidablePred (· ∈ markovBlanket Digraph.colliderDigraph (2 : Fin 3)) :=
      Classical.decPred _
    exact condMutualInfoRVReal_markovBlanket_eq_zero hp_xor Digraph.isAcyclic_colliderDigraph
      hasBayesianFactorization_colliderDigraph_bernsteinXor 2
  have hcmi4 :
      (let B4 : Set (Fin 4) := (insert 0 (markovBlanket chain4Digraph 0))ᶜ
       let C4 : Set (Fin 4) := markovBlanket chain4Digraph 0
       let _ : DecidablePred (· ∈ B4) := Classical.decPred _
       let _ : DecidablePred (· ∈ C4) := Classical.decPred _
       InformationTheory.condMutualInfoRVReal (fun x : Fin 4 → Bool ↦ x 0)
         (fun x (j : B4) ↦ x j.1) (fun x (k : C4) ↦ x k.1) hp4.toPMF.toMeasure = 0) := by
    let _ : DecidablePred (· ∈ (insert (0 : Fin 4) (markovBlanket chain4Digraph 0))ᶜ) :=
      Classical.decPred _
    let _ : DecidablePred (· ∈ markovBlanket chain4Digraph (0 : Fin 4)) :=
      Classical.decPred _
    exact condMutualInfoRVReal_markovBlanket_eq_zero hp4 isAcyclic_chain4Digraph
      ⟨chain4CPT, isCondProbTableFamily_chain4CPT, rfl⟩ 0
  exact ⟨hW_unit, hmi_real, hmi_cubic,
    mutualInfo_multivariateGaussian_pairedEquicorr_eq_top (by norm_num) hρ_one, hmb,
    dSeparated_singleton_compl_markovBlanket Digraph.isAcyclic_colliderDigraph 2, hcmi3,
    hmb4, hcompl4, hne4, dSeparated_singleton_compl_markovBlanket isAcyclic_chain4Digraph 0, hcmi4⟩

private lemma noisyXor_map_real_singleton {β : Type*} [DecidableEq β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (g : (Fin 3 → Bool) → β) (v : β) :
    ((isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)).toPMF.toMeasure.map g).real {v} =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if g (finThreeBoolEquiv (a, b, c)) = v then
          noisyXorTripleDist 1 (finThreeBoolEquiv (a, b, c)) else 0 := by
  classical
  let hp_xor := isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton v),
    PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ g ⁻¹' {v} <;> simp [hx],
    sum_fin_three_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : g (finThreeBoolEquiv (a, b, c)) = v
  · have hmem : finThreeBoolEquiv (a, b, c) ∈ g ⁻¹' {v} := hc
    rw [ite_eq_left hc, Set.indicator_of_mem hmem, hp_xor.toReal_toPMF_apply]
  · have hnmem : finThreeBoolEquiv (a, b, c) ∉ g ⁻¹' {v} := hc
    rw [ite_eq_right hc, Set.indicator_of_notMem hnmem, ENNReal.toReal_zero]

private lemma condMutualInfoRVReal_map_eval0 {Ω α X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {e : Ω → α}
    (he : Measurable e) {U : α → X} {V : α → Y} {W : α → Z}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    InformationTheory.condMutualInfoRVReal (U ∘ e) (V ∘ e) (W ∘ e) P =
      InformationTheory.condMutualInfoRVReal U V W (P.map e) := by
  simp only [InformationTheory.condMutualInfoRVReal_def, InformationTheory.condEntropyRVReal_def]
  rw [show (P.map fun ω ↦ ((U ∘ e) ω, (W ∘ e) ω)) =
      (P.map e).map (fun a ↦ (U a, W a)) from (Measure.map_map (hU.prodMk hW) he).symm,
    show (P.map fun ω ↦ ((V ∘ e) ω, (W ∘ e) ω)) =
      (P.map e).map (fun a ↦ (V a, W a)) from (Measure.map_map (hV.prodMk hW) he).symm,
    show (P.map fun ω ↦ (((U ∘ e) ω, (V ∘ e) ω), (W ∘ e) ω)) =
      (P.map e).map (fun a ↦ ((U a, V a), W a)) from
        (Measure.map_map ((hU.prodMk hV).prodMk hW) he).symm]

/-- **Collider CIT separation witness** ( / Section V.C): on the i.i.d. process
`μ := Measure.infinitePi fun _ : ℕ ↦ hp_xor.toPMF.toMeasure` over Bernstein's XOR collider network
`0 → 2 ← 1` (`noisyXorTripleDist 1`), the non-collider triplet `(X_0, X_1, ∅)` has `CMI = 0`,
whereas the collider-conditioned triplet `(X_0, X_1, X_2)` has `CMI = log 2 > 0`; for every
threshold `0 < τ < log 2`, `cnjeeCMIAlgoEst` eventually almost surely accepts (`< τ`) on the
independent triplet and rejects (`≥ τ`) on the dependent collider triplet. -/
theorem exists_collider_cit_separation_witness :
    let hp_xor := isProbDist_noisyXorTripleDist (ε := 1) (by norm_num)
    let μ : Measure (ℕ → Fin 3 → Bool) := Measure.infinitePi fun _ : ℕ ↦ hp_xor.toPMF.toMeasure
    let X : ℕ → (ℕ → Fin 3 → Bool) → Fin 1 → Fin 2 := fun k ω _ ↦ if (ω k) 0 then 1 else 0
    let Y : ℕ → (ℕ → Fin 3 → Bool) → Bool := fun k ω ↦ (ω k) 1
    let Z_ind : ℕ → (ℕ → Fin 3 → Bool) → Unit := fun _ _ ↦ ()
    let Z_dep : ℕ → (ℕ → Fin 3 → Bool) → Bool := fun k ω ↦ (ω k) 2
    let φY : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    let φZ_ind : Unit → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φZ_dep : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else 0
    IsProbabilityMeasure μ ∧
      InformationTheory.condMutualInfoRVReal (X 0) (Y 0) (Z_ind 0) μ = 0 ∧
      InformationTheory.condMutualInfoRVReal (X 0) (Y 0) (Z_dep 0) μ = Real.log 2 ∧
      ∀ τ : ℝ, 0 < τ → τ < Real.log 2 →
        (∃ κ : (Fin 1 → ℕ × ℝ) × (Fin 1 → ℕ × ℝ), ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          cnjeeCMIAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (0 + m.1) (κ.1 m).1 2) (κ.1 m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (0 + m.1) (κ.1 m).1 2 Real.sigmoid)
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (0 + (1 + m.1)) (κ.2 m).1 2)
              (κ.2 m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (0 + (1 + m.1)) (κ.2 m).1 2 Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) (fun i ↦ φZ_ind (Z_ind i ω)) n < τ) ∧
        (∃ κ : (Fin 1 → ℕ × ℝ) × (Fin 1 → ℕ × ℝ), ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
          τ ≤ cnjeeCMIAlgoEst
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (1 + m.1) (κ.1 m).1 2) (κ.1 m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (1 + m.1) (κ.1 m).1 2 Real.sigmoid)
            (fun m ↦ paramBox (SoftmaxClassifierNet.paramDim (1 + (1 + m.1)) (κ.2 m).1 2)
              (κ.2 m).2)
            (fun m ↦ SoftmaxClassifierNet.paramProb (1 + (1 + m.1)) (κ.2 m).1 2 Real.sigmoid)
            (fun i ↦ X i ω) (fun i ↦ φY (Y i ω)) (fun i ↦ φZ_dep (Z_dep i ω)) n) := by
  intro hp_xor μ X Y Z_ind Z_dep φY φZ_ind φZ_dep
  let μ₀ : Measure (Fin 3 → Bool) := hp_xor.toPMF.toMeasure
  let U₀ : (Fin 3 → Bool) → Fin 1 → Fin 2 := fun x _ ↦ if x 0 then 1 else 0
  let V₀ : (Fin 3 → Bool) → Bool := fun x ↦ x 1
  let W_ind₀ : (Fin 3 → Bool) → Unit := fun _ ↦ ()
  let W_dep₀ : (Fin 3 → Bool) → Bool := fun x ↦ x 2
  have heval0 : μ.map (fun ω : ℕ → Fin 3 → Bool ↦ ω 0) = μ₀ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0
  let hbit_eqv : (Fin 1 → Fin 2) ≃ᵐ Bool :=
    ⟨⟨fun f ↦ decide (f 0 = 1), fun b _ ↦ if b then 1 else 0,
      fun f ↦ funext fun j ↦ by
        fin_cases j
        have hlt : (f 0).1 = 0 ∨ (f 0).1 = 1 := by omega
        rcases hlt with hlt | hlt
        · have hf0 : f 0 = 0 := Fin.ext hlt; simp [hf0]
        · have hf0 : f 0 = 1 := Fin.ext hlt; simp [hf0],
      fun b ↦ by cases b <;> rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hU_eq : hbit_eqv ∘ U₀ = fun x : Fin 3 → Bool ↦ x 0 := funext fun x ↦ by
    cases hx : x 0 <;> simp [hbit_eqv, U₀, hx]
  have hcmi_ind₀ : InformationTheory.condMutualInfoRVReal U₀ V₀ W_ind₀ μ₀ = 0 := by
    have _ : IsProbabilityMeasure μ₀ := PMF.toMeasure.isProbabilityMeasure hp_xor.toPMF
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro u v w
    cases w
    have hU_iff : ∀ x : Fin 3 → Bool, U₀ x = u ↔ x 0 = hbit_eqv u := fun x ↦ by
      rw [← EquivLike.apply_eq_iff_eq hbit_eqv]
      exact Eq.congr_left (congrFun hU_eq x)
    have hW_univ : W_ind₀ ⁻¹' {()} = Set.univ := by ext _; simp
    have hW : μ₀.real (W_ind₀ ⁻¹' {()}) = 1 := by
      rw [hW_univ, probReal_univ]
    have hVW : μ₀.real (V₀ ⁻¹' {v} ∩ W_ind₀ ⁻¹' {()}) = 1 / 2 := by
      rw [hW_univ, Set.inter_univ, Measure.real,
        ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton v),
        ← Measure.real, noisyXor_map_real_singleton V₀ v]
      simp_rw [Fintype.sum_bool]
      cases v <;> simp [V₀] <;> norm_num
    have hUW : μ₀.real (U₀ ⁻¹' {u} ∩ W_ind₀ ⁻¹' {()}) = 1 / 2 := by
      have hset : U₀ ⁻¹' {u} ∩ W_ind₀ ⁻¹' {()} = (fun x : Fin 3 → Bool ↦ x 0) ⁻¹' {hbit_eqv u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, W_ind₀, and_true]
        exact hU_iff x
      rw [hset, Measure.real,
        ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton (hbit_eqv u)),
        ← Measure.real, noisyXor_map_real_singleton (fun x : Fin 3 → Bool ↦ x 0) (hbit_eqv u)]
      simp_rw [Fintype.sum_bool]
      cases hbit_eqv u <;> simp <;> norm_num
    have hUVW : μ₀.real (U₀ ⁻¹' {u} ∩ (V₀ ⁻¹' {v} ∩ W_ind₀ ⁻¹' {()})) = 1 / 4 := by
      have hset : U₀ ⁻¹' {u} ∩ (V₀ ⁻¹' {v} ∩ W_ind₀ ⁻¹' {()}) =
          (fun x : Fin 3 → Bool ↦ (x 0, x 1)) ⁻¹' {(hbit_eqv u, v)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          W_ind₀, V₀, and_true]
        exact and_congr_left' (hU_iff x)
      rw [hset, Measure.real,
        ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton (hbit_eqv u, v)),
        ← Measure.real,
        noisyXor_map_real_singleton (fun x : Fin 3 → Bool ↦ (x 0, x 1)) (hbit_eqv u, v)]
      simp_rw [Fintype.sum_bool]
      cases hbit_eqv u <;> cases v <;> simp <;> norm_num
    rw [hUVW, hW, hUW, hVW]
    norm_num
  have hcmi_ind : InformationTheory.condMutualInfoRVReal (X 0) (Y 0) (Z_ind 0) μ = 0 := by
    change InformationTheory.condMutualInfoRVReal (U₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0)
      (V₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0) (W_ind₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0) μ = 0
    rw [condMutualInfoRVReal_map_eval0
        (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 3 → Bool) 0)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete, heval0]
    exact hcmi_ind₀
  have hcmi_dep₀ : InformationTheory.condMutualInfoRVReal U₀ V₀ W_dep₀ μ₀ = Real.log 2 := by
    have hsnd_base : ∀ w : Bool, (μ₀.map W_dep₀).real {w} = 1 / 2 := fun w ↦ by
      rw [noisyXor_map_real_singleton W_dep₀ w]
      simp_rw [Fintype.sum_bool]
      cases w <;> simp [W_dep₀] <;> norm_num
    rw [InformationTheory.condMutualInfoRVReal_def]
    have hH1 : InformationTheory.condEntropyRVReal U₀ W_dep₀ μ₀ = Real.log 2 := by
      rw [← InformationTheory.condEntropyRVReal_comp_equiv_left hbit_eqv
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        hU_eq, InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
      have hsnd : ∀ w : Bool,
          (μ₀.map fun x ↦ (x 0, W_dep₀ x)).snd.real {w} = 1 / 2 := fun w ↦ by
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable, hsnd_base w]
      have hpair : ∀ u w : Bool,
          (μ₀.map fun x ↦ (x 0, W_dep₀ x)).real {(u, w)} = 1 / 4 := fun u w ↦ by
        rw [noisyXor_map_real_singleton (fun x ↦ (x 0, W_dep₀ x)) (u, w)]
        simp_rw [Fintype.sum_bool]
        cases u <;> cases w <;> simp [W_dep₀] <;> norm_num
      simp only [hsnd, hpair, Fintype.sum_bool]
      rw [show ((1 / 2 : ℝ) / (1 / 4)) = 2 by norm_num]
      ring
    have hH2 : InformationTheory.condEntropyRVReal V₀ W_dep₀ μ₀ = Real.log 2 := by
      rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
      have hsnd : ∀ w : Bool,
          (μ₀.map fun x ↦ (V₀ x, W_dep₀ x)).snd.real {w} = 1 / 2 := fun w ↦ by
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable, hsnd_base w]
      have hpair : ∀ v w : Bool,
          (μ₀.map fun x ↦ (V₀ x, W_dep₀ x)).real {(v, w)} = 1 / 4 := fun v w ↦ by
        rw [noisyXor_map_real_singleton (fun x ↦ (V₀ x, W_dep₀ x)) (v, w)]
        simp_rw [Fintype.sum_bool]
        cases v <;> cases w <;> simp [V₀, W_dep₀] <;> norm_num
      simp only [hsnd, hpair, Fintype.sum_bool]
      rw [show ((1 / 2 : ℝ) / (1 / 4)) = 2 by norm_num]
      ring
    have hH12 : InformationTheory.condEntropyRVReal (fun x ↦ (U₀ x, V₀ x)) W_dep₀ μ₀ =
        Real.log 2 := by
      let eProd := hbit_eqv.prodCongr (MeasurableEquiv.refl Bool)
      have hcomp_eq : eProd ∘ (fun x : Fin 3 → Bool ↦ (U₀ x, V₀ x)) =
          fun x ↦ (x 0, x 1) := funext fun x ↦ Prod.ext (congrFun hU_eq x) rfl
      rw [← InformationTheory.condEntropyRVReal_comp_equiv_left eProd
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        hcomp_eq, InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
      have hsnd : ∀ w : Bool,
          (μ₀.map fun x ↦ ((x 0, x 1), W_dep₀ x)).snd.real {w} = 1 / 2 := fun w ↦ by
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aemeasurable, hsnd_base w]
      have htriple : ∀ u v w : Bool,
          (μ₀.map fun x ↦ ((x 0, x 1), W_dep₀ x)).real {((u, v), w)} =
            if xor u v = w then 1 / 4 else 0 := fun u v w ↦ by
        rw [noisyXor_map_real_singleton (fun x ↦ ((x 0, x 1), W_dep₀ x)) ((u, v), w)]
        simp_rw [Fintype.sum_bool]
        cases u <;> cases v <;> cases w <;> simp [W_dep₀] <;> norm_num
      have hterm : ∀ w : Bool,
          (∑ p : Bool × Bool, (if xor p.1 p.2 = w then (1 / 4 : ℝ) else 0) *
            Real.log ((1 / 2 : ℝ) / if xor p.1 p.2 = w then (1 / 4 : ℝ) else 0)) =
            (1 / 2 : ℝ) * Real.log 2 := fun w ↦ by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
        cases w <;> simp <;> norm_num <;> ring
      simp_rw [hsnd, htriple, hterm, Fintype.sum_bool]
      ring
    rw [hH1, hH2, hH12]
    ring
  have hcmi_dep : InformationTheory.condMutualInfoRVReal (X 0) (Y 0) (Z_dep 0) μ = Real.log 2 := by
    change InformationTheory.condMutualInfoRVReal (U₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0)
      (V₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0) (W_dep₀ ∘ fun ω : ℕ → Fin 3 → Bool ↦ ω 0) μ =
      Real.log 2
    rw [condMutualInfoRVReal_map_eval0
        (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 3 → Bool) 0)
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete, heval0]
    exact hcmi_dep₀
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    (Measurable.of_discrete : Measurable U₀).comp (measurable_pi_apply k)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
    (Measurable.of_discrete : Measurable V₀).comp (measurable_pi_apply k)
  have hZ_ind_meas : ∀ k, Measurable (Z_ind k) := fun _ ↦ measurable_const
  have hZ_dep_meas : ∀ k, Measurable (Z_dep k) := fun k ↦
    (Measurable.of_discrete : Measurable W_dep₀).comp (measurable_pi_apply k)
  have hindep_base : Pairwise fun i j ↦
      IndepFun (fun ω : ℕ → Fin 3 → Bool ↦ ω i) (fun ω ↦ ω j) μ :=
    fun i j hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).indepFun hij
  have hident_base : ∀ k,
      IdentDistrib (fun ω : ℕ → Fin 3 → Bool ↦ ω k) (fun ω ↦ ω 0) μ μ :=
    fun k ↦ Measure.identDistrib_eval_infinitePi μ₀ k 0
  have hindep_ind : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, (Y i ω, Z_ind i ω)))
        (fun ω ↦ (X j ω, (Y j ω, Z_ind j ω))) μ := fun i j hij ↦ by
    change ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_ind₀ x))) ∘ fun ω ↦ ω i) ⟂ᵢ[μ]
      ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_ind₀ x))) ∘ fun ω ↦ ω j)
    exact (hindep_base hij).comp Measurable.of_discrete Measurable.of_discrete
  have hident_ind : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, (Y k ω, Z_ind k ω)))
        (fun ω ↦ (X 0 ω, (Y 0 ω, Z_ind 0 ω))) μ μ := fun k ↦ by
    change IdentDistrib ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_ind₀ x))) ∘ fun ω ↦ ω k)
      ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_ind₀ x))) ∘ fun ω ↦ ω 0) μ μ
    exact (hident_base k).comp Measurable.of_discrete
  have hindep_dep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, (Y i ω, Z_dep i ω)))
        (fun ω ↦ (X j ω, (Y j ω, Z_dep j ω))) μ := fun i j hij ↦ by
    change ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_dep₀ x))) ∘ fun ω ↦ ω i) ⟂ᵢ[μ]
      ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_dep₀ x))) ∘ fun ω ↦ ω j)
    exact (hindep_base hij).comp Measurable.of_discrete Measurable.of_discrete
  have hident_dep : ∀ k,
      IdentDistrib (fun ω ↦ (X k ω, (Y k ω, Z_dep k ω)))
        (fun ω ↦ (X 0 ω, (Y 0 ω, Z_dep 0 ω))) μ μ := fun k ↦ by
    change IdentDistrib ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_dep₀ x))) ∘ fun ω ↦ ω k)
      ((fun x : Fin 3 → Bool ↦ (U₀ x, (V₀ x, W_dep₀ x))) ∘ fun ω ↦ ω 0) μ μ
    exact (hident_base k).comp Measurable.of_discrete
  have hφY : Function.Injective φY := fun b₁ b₂ h ↦ by
    have h0 := congrFun h 0
    cases b₁ <;> cases b₂ <;> simp [φY] at h0 ⊢
  have hφZ_ind : Function.Injective φZ_ind := fun _ _ _ ↦ rfl
  have hφZ_dep : Function.Injective φZ_dep := fun b₁ b₂ h ↦ by
    have h0 := congrFun h 0
    cases b₁ <;> cases b₂ <;> simp [φZ_dep] at h0 ⊢
  have hcons_ind := cnjeeCMIAlgoEst_stronglyConsistentApprox hX_meas hY_meas hZ_ind_meas
    hindep_ind hident_ind φY hφY φZ_ind hφZ_ind
  rw [hcmi_ind] at hcons_ind
  have hcons_dep := cnjeeCMIAlgoEst_stronglyConsistentApprox hX_meas hY_meas hZ_dep_meas
    hindep_dep hident_dep φY hφY φZ_dep hφZ_dep
  rw [hcmi_dep] at hcons_dep
  refine ⟨inferInstance, hcmi_ind, hcmi_dep, fun τ hτ0 hτlog ↦
    ⟨ae_eventually_cit_accepts_of_zero hcons_ind hτ0,
      ae_eventually_cit_rejects_of_pos hcons_dep hτlog⟩⟩

end MarkovBlanketAndCIT

end Papers.arxiv_2012_11197

end
