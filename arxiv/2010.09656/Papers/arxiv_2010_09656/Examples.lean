module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Concrete Graph Laplacian and Sparsification Models (`arXiv:2010.09656v5`, Section 12)

Intended-domain operator models and relative MSE / EMSE identities from Section 12 of Etter–Ying
(*Operator Shifting for Noisy Elliptic Systems*, `arXiv:2010.09656v5`):
1. Weighted incidence & Dirichlet graph Laplacians (`edgeResistorNetwork`,
   `edgeResistorNetwork_laplacianMatrix_eq`, `simpleGraphWeightedNetwork`, `dirichletLaplacian`,
   `posDef_dirichletLaplacian_of_reachable`, `posDef_dirichletLaplacian`) and shifted Laplacians
   `L + γ • 1` (`posDef_laplacianMatrix_add_smul_one`).
2. Independent binary edge-weight noise & sparsification (`edgeBernoulliMeasure`,
   `randomEdgeWeights`, unbiasedness, Loewner sandwiches, operator-norm contraction
   `l2_opNorm_one_sub_invSqrt_mul_le_of_sandwich`, and shifted-basepoint bound
   `posDef_inv_smul_sub_sparsifiedLaplacian`).
3. Concrete non-degenerate witnesses: `Fin 4` Dirichlet path with boundary `{0, 3}` and
   `U{0.5, 1.5}` noise (`path4DirichletA`, `path4Dirichlet_joint_satisfiability`), and `K₃`
   sparsified Laplacian with `p = 1/3, γ = 1` (`k3ShiftedA`, `k3Sparsified_joint_satisfiability`).
4. Standard Gaussian prior (`stdGaussianPi`, `secondMomentMatrix_stdGaussianPi`) and Relative MSE /
   EMSE identities (`relativeMSE`, `relativeEMSE`, `relative_mse_eq_frobenius_ratio`,
   `relative_mse_augmented_eq_frobenius_ratio`, `relative_emse_eq_trace_ratio`).

## Source correspondence

`ex_article.tex` (`arXiv:2010.09656v5`), Section 12 (`sec:numerics`, lines 1364–1638).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2010_09656

/-! ### 1. Weighted Incidence Laplacians, Simple-Graph Networks, and Dirichlet Submatrices -/

section GraphLaplacians

variable {V E : Type*}

/-- Undirected resistor network induced by edges `fromNode toNode : E → V` with nonnegative
weights `w : E → ℝ`. Self-loops contribute zero conductance. -/
noncomputable def edgeResistorNetwork [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ElectricalNetwork.ResistorNetwork V where
  conductance u v := ∑ e : E,
    if ((fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)) ∧
      fromNode e ≠ toNode e then w e else 0
  conductance_nonneg _ _ := Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact hw e; exact le_rfl]
  conductance_symm u v := Finset.sum_congr rfl fun e _ ↦ by
    by_cases h1 : ((fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)) ∧
        fromNode e ≠ toNode e
    · simp [h1, (⟨h1.1.symm, h1.2⟩ :
        ((fromNode e = v ∧ toNode e = u) ∨ (fromNode e = u ∧ toNode e = v)) ∧
          fromNode e ≠ toNode e)]
    · have h2 : ¬ (((fromNode e = v ∧ toNode e = u) ∨ (fromNode e = u ∧ toNode e = v)) ∧
          fromNode e ≠ toNode e) := fun h ↦ h1 ⟨h.1.symm, h.2⟩
      simp [h1, h2]
  conductance_self u := Finset.sum_eq_zero fun e _ ↦ by
    split_ifs with h
    · exfalso; rcases h with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩ <;> exact hne (h1.trans h2.symm)
    · rfl

@[simp, grind =]
theorem edgeResistorNetwork_conductance [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (u v : V) :
    (edgeResistorNetwork fromNode toNode w hw).conductance u v = ∑ e : E,
      if ((fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)) ∧
        fromNode e ≠ toNode e then w e else 0 := rfl

private lemma busSusceptanceMatrix_apply_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (w : E → ℝ) (i j : V) :
    ElectricalNetwork.busSusceptanceMatrix fromNode toNode w i j = ∑ e : E,
      ((if i = toNode e then (1 : ℝ) else 0) - if i = fromNode e then 1 else 0) * w e *
        ((if j = toNode e then (1 : ℝ) else 0) - if j = fromNode e then 1 else 0) := by
  rw [ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, ElectricalNetwork.directedIncidenceMatrix_apply,
    Matrix.transpose_apply]

/-- The matrix Laplacian of `edgeResistorNetwork` equals `E * diagonal w * Eᵀ`. -/
theorem edgeResistorNetwork_laplacianMatrix_eq [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (edgeResistorNetwork fromNode toNode w hw).laplacianMatrix =
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w := by
  ext i j
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply, busSusceptanceMatrix_apply_eq]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, edgeResistorNetwork_conductance]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hloop : fromNode e = toNode e
    · simp [hloop]
    · by_cases hi_to : i = toNode e
      · have hi_from : i ≠ fromNode e := fun h ↦ hloop (h.symm.trans hi_to)
        have hcond : ∀ k : V, (((fromNode e = i ∧ toNode e = k) ∨
            (fromNode e = k ∧ toNode e = i)) ∧ fromNode e ≠ toNode e) ↔ k = fromNode e := fun k ↦
          ⟨fun h ↦ by rcases h.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            [exact absurd h1.symm hi_from; exact h1.symm],
           fun hk ↦ ⟨Or.inr ⟨hk.symm, hi_to.symm⟩, hloop⟩⟩
        simp_rw [hcond]; simp [hi_to, Ne.symm hloop]
      · by_cases hi_from : i = fromNode e
        · have hcond : ∀ k : V, (((fromNode e = i ∧ toNode e = k) ∨
              (fromNode e = k ∧ toNode e = i)) ∧ fromNode e ≠ toNode e) ↔ k = toNode e := fun k ↦
            ⟨fun h ↦ by rcases h.1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              [exact h2.symm; exact absurd h2.symm hi_to],
             fun hk ↦ ⟨Or.inl ⟨hi_from.symm, hk.symm⟩, hloop⟩⟩
          simp_rw [hcond]; simp [hi_from, hloop]
        · simp [hi_to, hi_from, eq_comm]
  · simp only [hij, ↓reduceIte, edgeResistorNetwork_conductance, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hloop : fromNode e = toNode e
    · simp [hloop]
    · by_cases h1 : fromNode e = i ∧ toNode e = j
      · obtain ⟨rfl, rfl⟩ := h1; simp [hloop, Ne.symm hloop]
      · by_cases h2 : fromNode e = j ∧ toNode e = i
        · obtain ⟨rfl, rfl⟩ := h2; simp [hloop, Ne.symm hloop]
        · by_cases hit : i = toNode e
          · have hjt : j ≠ toNode e := fun h ↦ hij (hit.trans h.symm)
            have hjf : j ≠ fromNode e := fun h ↦ h2 ⟨h.symm, hit.symm⟩
            simp [h1, h2, hjt, hjf]
          · by_cases hif : i = fromNode e
            · have hjt : j ≠ toNode e := fun h ↦ h1 ⟨hif.symm, h.symm⟩
              have hjf : j ≠ fromNode e := fun h ↦ hij (hif.trans h.symm)
              simp [h1, h2, hjt, hjf]
            · simp [h1, h2, hit, hif]

/-- A weighted incidence Laplacian `E * diagonal w * Eᵀ` with nonnegative weights is PSD. -/
theorem posSemidef_busSusceptanceMatrix [Finite V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w).PosSemidef := by
  have := Fintype.ofFinite V
  rw [← edgeResistorNetwork_laplacianMatrix_eq fromNode toNode w hw]
  exact (edgeResistorNetwork fromNode toNode w hw).posSemidef_laplacianMatrix

theorem busSusceptanceMatrix_smul [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (c : ℝ) (w : E → ℝ) :
    ElectricalNetwork.busSusceptanceMatrix fromNode toNode (fun e ↦ c * w e) =
      c • ElectricalNetwork.busSusceptanceMatrix fromNode toNode w := by
  ext i j; simp only [busSusceptanceMatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem busSusceptanceMatrix_sub [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (w₁ w₂ : E → ℝ) :
    ElectricalNetwork.busSusceptanceMatrix fromNode toNode (fun e ↦ w₁ e - w₂ e) =
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w₁ -
        ElectricalNetwork.busSusceptanceMatrix fromNode toNode w₂ := by
  ext i j; simp only [busSusceptanceMatrix_apply_eq, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem busSusceptanceMatrix_mono [Finite V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) {w₁ w₂ : E → ℝ} (hle : ∀ e, w₁ e ≤ w₂ e) :
    ElectricalNetwork.busSusceptanceMatrix fromNode toNode w₁ ≤
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w₂ := by
  rw [Matrix.le_iff, ← busSusceptanceMatrix_sub]
  exact posSemidef_busSusceptanceMatrix fromNode toNode fun e ↦ sub_nonneg.mpr (hle e)
/-- Weighted `ResistorNetwork` attached to a `SimpleGraph V` with symmetric nonnegative edge
weights vanishing on non-edges. -/
def simpleGraphWeightedNetwork (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, ¬ G.Adj u v → w u v = 0) : ElectricalNetwork.ResistorNetwork V where
  conductance := w
  conductance_nonneg := hw_nonneg
  conductance_symm := hw_symm
  conductance_self u := hw_adj u u (G.loopless.irrefl u)
@[simp, grind =]
theorem simpleGraphWeightedNetwork_conductance (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, ¬ G.Adj u v → w u v = 0) (u v : V) :
    (simpleGraphWeightedNetwork G w hw_nonneg hw_symm hw_adj).conductance u v = w u v := rfl
theorem simpleGraphWeightedNetwork_supportGraph (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, ¬ G.Adj u v → w u v = 0) (hw_pos : ∀ u v, G.Adj u v → 0 < w u v) :
    (simpleGraphWeightedNetwork G w hw_nonneg hw_symm hw_adj).supportGraph = G := by
  ext u v; rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj,
    simpleGraphWeightedNetwork_conductance]
  exact ⟨fun h ↦ by_contra fun hna ↦ by linarith [hw_adj u v hna], hw_pos u v⟩

/-- The Dirichlet principal submatrix of `L : Matrix V V ℝ` restricted to `{v // ¬ boundary v}`. -/
def dirichletLaplacian (L : Matrix V V ℝ) (boundary : V → Prop) :
    Matrix {v : V // ¬ boundary v} {v : V // ¬ boundary v} ℝ := L.submatrix Subtype.val Subtype.val

theorem dirichletLaplacian_def (L : Matrix V V ℝ) (b : V → Prop) :
    dirichletLaplacian L b = L.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem dirichletLaplacian_apply (L : Matrix V V ℝ) (b : V → Prop) (i j : {v : V // ¬ b v}) :
    dirichletLaplacian L b i j = L i.1 j.1 := rfl

@[simp]
theorem dirichletLaplacian_sub (L₁ L₂ : Matrix V V ℝ) (b : V → Prop) :
    dirichletLaplacian (L₁ - L₂) b = dirichletLaplacian L₁ b - dirichletLaplacian L₂ b := rfl

@[simp]
theorem dirichletLaplacian_smul (c : ℝ) (L : Matrix V V ℝ) (b : V → Prop) :
    dirichletLaplacian (c • L) b = c • dirichletLaplacian L b := rfl

theorem isHermitian_dirichletLaplacian {L : Matrix V V ℝ} (hL : L.IsHermitian) (b : V → Prop) :
    (dirichletLaplacian L b).IsHermitian := hL.submatrix _

theorem posSemidef_dirichletLaplacian {L : Matrix V V ℝ} (hL : L.PosSemidef) (b : V → Prop) :
    (dirichletLaplacian L b).PosSemidef := hL.submatrix _

theorem dirichletLaplacian_mono {L₁ L₂ : Matrix V V ℝ} (hle : L₁ ≤ L₂) (b : V → Prop) :
    dirichletLaplacian L₁ b ≤ dirichletLaplacian L₂ b := by
  rw [Matrix.le_iff] at hle ⊢; rw [← dirichletLaplacian_sub]
  exact posSemidef_dirichletLaplacian hle b

/-- Quadratic form identity for `dirichletLaplacian` via zero-extension to `boundary`. -/
theorem dotProduct_dirichletLaplacian_mulVec [Fintype V] (L : Matrix V V ℝ)
    (boundary : V → Prop) [DecidablePred boundary] (x : {v : V // ¬ boundary v} → ℝ) :
    let φ : V → ℝ := fun v ↦ if hv : boundary v then 0 else x ⟨v, hv⟩
    x ⬝ᵥ (dirichletLaplacian L boundary).mulVec x = φ ⬝ᵥ L.mulVec φ := by
  intro φ
  have hsum : ∀ f : V → ℝ, (∀ v, boundary v → f v = 0) →
      ∑ v : {v : V // ¬ boundary v}, f v.1 = ∑ v : V, f v := fun f hf ↦ by
    have h0 : ∑ v : {v : V // boundary v}, f v.1 = 0 := Finset.sum_eq_zero fun v _ ↦ hf v.1 v.2
    have h := Fintype.sum_subtype_add_sum_subtype boundary f
    rw [h0, zero_add] at h; exact h
  simp only [dotProduct, Matrix.mulVec]
  rw [← hsum (fun v ↦ φ v * ∑ w : V, L v w * φ w) (fun v hv ↦ by simp [φ, hv])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show φ i.1 = x i from by simp [φ, i.2]]; congr 1
  rw [← hsum (fun w ↦ L i.1 w * φ w) (fun w hw ↦ by simp [φ, hw])]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show φ j.1 = x j from by simp [φ, j.2], dirichletLaplacian_apply]

/-- **Dirichlet positivity (reachability form).** If every interior vertex can reach some boundary
vertex in `N.supportGraph`, `dirichletLaplacian N.laplacianMatrix boundary` is `PosDef`. -/
theorem posDef_dirichletLaplacian_of_reachable [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) (boundary : V → Prop)
    (hreach : ∀ u, ¬ boundary u → ∃ v₀, boundary v₀ ∧ N.supportGraph.Reachable u v₀) :
    (dirichletLaplacian N.laplacianMatrix boundary).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_dirichletLaplacian N.isHermitian_laplacianMatrix boundary) fun x hx ↦ ?_
  let φ : V → ℝ := fun v ↦ if hv : boundary v then 0 else x ⟨v, hv⟩
  have hquad : star x ⬝ᵥ (dirichletLaplacian N.laplacianMatrix boundary).mulVec x =
      N.dirichletEnergy φ := by
    rw [star_trivial, dotProduct_dirichletLaplacian_mulVec, N.dotProduct_laplacianMatrix_mulVec]
  rw [hquad]
  rcases eq_or_lt_of_le (N.dirichletEnergy_nonneg φ) with h0 | hpos
  · exfalso; have hconst := (N.dirichletEnergy_eq_zero_iff_forall_reachable φ).mp h0.symm
    refine hx (funext fun u ↦ ?_); obtain ⟨v₀, hv₀, huv⟩ := hreach u.1 u.2
    have hφu : φ u.1 = x u := by simp [φ, u.2]
    have hφv : φ v₀ = 0 := by simp [φ, hv₀]
    change x u = 0; rw [← hφu, hconst u.1 v₀ huv, hφv]
  · exact hpos

/-- **Dirichlet positivity (connected network form).** For a connected resistor network with
nonempty boundary, `dirichletLaplacian N.laplacianMatrix boundary` is `PosDef`. -/
theorem posDef_dirichletLaplacian [Fintype V] [DecidableEq V]
    {N : ElectricalNetwork.ResistorNetwork V} (hconn : N.Connected)
    {boundary : V → Prop} (hb : ∃ v₀, boundary v₀) :
    (dirichletLaplacian N.laplacianMatrix boundary).PosDef :=
  have ⟨v₀, hv₀⟩ := hb
  posDef_dirichletLaplacian_of_reachable N boundary fun u _ ↦ ⟨v₀, hv₀, hconn.preconnected u v₀⟩

/-- **Shifted / sparsified graph Laplacian positivity.** For any finite resistor network (not
necessarily connected) and `γ > 0`, `N.laplacianMatrix + γ • 1` is `PosDef`. -/
theorem posDef_laplacianMatrix_add_smul_one [Fintype V] [DecidableEq V]
    (N : ElectricalNetwork.ResistorNetwork V) {γ : ℝ} (hγ : 0 < γ) :
    (N.laplacianMatrix + γ • (1 : Matrix V V ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add N.posSemidef_laplacianMatrix (Matrix.PosDef.one.smul hγ)

/-- For any finite weighted incidence graph with nonnegative weights and `γ > 0`,
`busSusceptanceMatrix fromNode toNode w + γ • 1` is `PosDef`. -/
theorem posDef_busSusceptanceMatrix_add_smul_one [Finite V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {γ : ℝ}
    (hγ : 0 < γ) :
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w + γ • (1 : Matrix V V ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_busSusceptanceMatrix fromNode toNode hw)
    (Matrix.PosDef.one.smul hγ)

end GraphLaplacians

/-! ### 2. Independent Binary Edge-Weight Perturbation and Sparsification Models -/

section RandomEdgeModels

open scoped unitInterval

/-- Product Bernoulli probability measure on `E → Bool` with parameter `p : I`. -/
noncomputable def edgeBernoulliMeasure (E : Type*) [Fintype E] (p : I) : Measure (E → Bool) :=
  Measure.pi fun _ : E ↦ bernoulliMeasure true false p
theorem edgeBernoulliMeasure_def (E : Type*) [Fintype E] (p : I) :
    edgeBernoulliMeasure E p = Measure.pi fun _ : E ↦ bernoulliMeasure true false p := rfl
instance instIsProbabilityMeasureEdgeBernoulliMeasure (E : Type*) [Fintype E] (p : I) :
    IsProbabilityMeasure (edgeBernoulliMeasure E p) := by
  rw [edgeBernoulliMeasure_def]; infer_instance

/-- Every singleton outcome has strictly positive probability under `edgeBernoulliMeasure E p`
when `0 < p < 1`. -/
theorem edgeBernoulliMeasure_singleton_pos (E : Type*) [Fintype E] {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ω : E → Bool) :
    0 < (edgeBernoulliMeasure E p).real {ω} := by
  rw [edgeBernoulliMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_pos fun e _ ↦ ?_
  rw [bernoulliMeasure_apply _ (MeasurableSet.singleton (ω e))]
  cases ω e
  · simpa using sub_pos.mpr hp1
  · simpa using hp0

/-- Random multiplicative edge weights `ŵ_e = z_e * w_e` with `z_e ∈ {a, b}`. -/
def randomEdgeWeights {E : Type*} (w : E → ℝ) (a b : ℝ) (ω : E → Bool) (e : E) : ℝ :=
  (if ω e then a else b) * w e
@[simp, grind =]
theorem randomEdgeWeights_apply {E : Type*} (w : E → ℝ) (a b : ℝ) (ω : E → Bool) (e : E) :
    randomEdgeWeights w a b ω e = (if ω e then a else b) * w e := rfl
theorem randomEdgeWeights_nonneg {E : Type*} {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : E → Bool) (e : E) :
    0 ≤ randomEdgeWeights w a b ω e := by
  rw [randomEdgeWeights_apply]; split_ifs
  · exact mul_nonneg ha (hw e)
  · exact mul_nonneg hb (hw e)
theorem integral_randomEdgeWeights {E : Type*} [Fintype E] (p : I) (w : E → ℝ) (a b : ℝ) (e : E) :
    ∫ ω : E → Bool, randomEdgeWeights w a b ω e ∂edgeBernoulliMeasure E p =
      ((p : ℝ) * a + (1 - p : ℝ) * b) * w e := by
  rw [edgeBernoulliMeasure_def]; simp_rw [randomEdgeWeights_apply, integral_mul_const]
  have hcomp : ∫ ω : E → Bool, (if ω e then a else b)
        ∂Measure.pi (fun _ : E ↦ bernoulliMeasure true false p) =
      ∫ z : Bool, (if z then a else b) ∂bernoulliMeasure true false p :=
    MeasureTheory.integral_comp_eval (μ := fun _ : E ↦ bernoulliMeasure true false p)
      (f := fun z : Bool ↦ if z then a else b) Measurable.of_discrete.aestronglyMeasurable
  rw [hcomp, integral_bernoulliMeasure]; simp

/-- Entrywise unbiasedness of the randomly reweighted incidence Laplacian. -/
theorem integral_busSusceptanceMatrix_randomEdgeWeights_apply {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (p : I) {a b : ℝ}
    (hmean : (p : ℝ) * a + (1 - p : ℝ) * b = 1) (i j : V) :
    ∫ ω : E → Bool,
        ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω) i j
        ∂edgeBernoulliMeasure E p =
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w i j := by
  simp_rw [busSusceptanceMatrix_apply_eq]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  set c₁ : ℝ := (if i = toNode e then 1 else 0) - if i = fromNode e then 1 else 0
  set c₂ : ℝ := (if j = toNode e then 1 else 0) - if j = fromNode e then 1 else 0
  have hpt : (fun ω : E → Bool ↦ c₁ * randomEdgeWeights w a b ω e * c₂) =
      fun ω ↦ (c₁ * c₂) * randomEdgeWeights w a b ω e := funext fun _ ↦ by ring
  rw [hpt, integral_const_mul, integral_randomEdgeWeights, hmean, one_mul]; ring

/-- Entrywise unbiasedness of the randomly reweighted Dirichlet Laplacian. -/
theorem integral_dirichletLaplacian_randomEdgeWeights_apply {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ)
    (boundary : V → Prop) (p : I) {a b : ℝ} (hmean : (p : ℝ) * a + (1 - p : ℝ) * b = 1)
    (i j : {v : V // ¬ boundary v}) :
    ∫ ω : E → Bool, dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω))
          boundary i j ∂edgeBernoulliMeasure E p =
      dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) boundary i j :=
  integral_busSusceptanceMatrix_randomEdgeWeights_apply fromNode toNode w p hmean i.1 j.1

section L2OpExpectation
open scoped Matrix.Norms.L2Operator
private lemma integral_matrix_apply_eq_of_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (M : Ω → Matrix ι ι ℝ) (i j : ι) :
    (∫ ω, M ω ∂μ) i j = ∫ ω, M ω i j ∂μ := by
  have := Fintype.ofFinite Ω
  rw [integral_fintype (Integrable.of_finite), integral_fintype (Integrable.of_finite)]
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Matrix Bochner expectation of the randomly reweighted incidence Laplacian (`L2Operator`). -/
theorem integral_busSusceptanceMatrix_randomEdgeWeights {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (p : I) {a b : ℝ}
    (hmean : (p : ℝ) * a + (1 - p : ℝ) * b = 1) :
    ∫ ω : E → Bool,
        ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω)
        ∂edgeBernoulliMeasure E p =
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w := by
  ext i j; rw [integral_matrix_apply_eq_of_fintype]
  exact integral_busSusceptanceMatrix_randomEdgeWeights_apply fromNode toNode w p hmean i j

/-- Matrix Bochner expectation of the randomly reweighted Dirichlet Laplacian (`L2Operator`). -/
theorem integral_dirichletLaplacian_randomEdgeWeights {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ)
    (boundary : V → Prop) [DecidablePred boundary] (p : I) {a b : ℝ}
    (hmean : (p : ℝ) * a + (1 - p : ℝ) * b = 1) :
    ∫ ω : E → Bool, dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω))
          boundary ∂edgeBernoulliMeasure E p =
      dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w)
        boundary := by
  ext i j; rw [integral_matrix_apply_eq_of_fintype]
  exact integral_dirichletLaplacian_randomEdgeWeights_apply fromNode toNode w boundary p hmean i j
end L2OpExpectation

/-- Uniform two-sided Loewner sandwich `(min a b) • L ≤ Lhat ω ≤ (max a b) • L`. -/
theorem busSusceptanceMatrix_randomEdgeWeights_sandwich {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (a b : ℝ) (ω : E → Bool) :
    min a b • ElectricalNetwork.busSusceptanceMatrix fromNode toNode w ≤
        ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω) ∧
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω) ≤
        max a b • ElectricalNetwork.busSusceptanceMatrix fromNode toNode w := by
  rw [← busSusceptanceMatrix_smul, ← busSusceptanceMatrix_smul]
  refine ⟨busSusceptanceMatrix_mono fromNode toNode fun e ↦ ?_,
      busSusceptanceMatrix_mono fromNode toNode fun e ↦ ?_⟩
  · rw [randomEdgeWeights_apply]; refine mul_le_mul_of_nonneg_right ?_ (hw e)
    split_ifs <;> [exact min_le_left a b; exact min_le_right a b]
  · rw [randomEdgeWeights_apply]; refine mul_le_mul_of_nonneg_right ?_ (hw e)
    split_ifs <;> [exact le_max_left a b; exact le_max_right a b]

/-- Uniform two-sided Loewner sandwich for the Dirichlet minor of binary edge perturbations. -/
theorem dirichletLaplacian_randomEdgeWeights_sandwich {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    (boundary : V → Prop) (a b : ℝ) (ω : E → Bool) :
    min a b • dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) boundary ≤
        dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω))
          boundary ∧
      dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode (randomEdgeWeights w a b ω))
          boundary ≤
        max a b • dirichletLaplacian
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w) boundary :=
  let ⟨hlo, hhi⟩ := busSusceptanceMatrix_randomEdgeWeights_sandwich fromNode toNode hw a b ω
  ⟨dirichletLaplacian_mono hlo boundary, dirichletLaplacian_mono hhi boundary⟩

theorem posDef_of_min_smul_le {ι : Type*} {A Ahat : Matrix ι ι ℝ}
    (hA : A.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : min a b • A ≤ Ahat) :
    Ahat.PosDef := by
  have hmin : (min a b • A).PosDef := hA.smul (lt_min ha hb)
  simpa only [add_sub_cancel] using hmin.add_posSemidef (Matrix.le_iff.mp hle)

theorem posDef_two_smul_sub_of_le_max_smul {ι : Type*} {A Ahat : Matrix ι ι ℝ}
    (hA : A.PosDef) {a b : ℝ} (ha : a < 2) (hb : b < 2) (hle : Ahat ≤ max a b • A) :
    ((2 : ℝ) • A - Ahat).PosDef := by
  have heq : (2 : ℝ) • A - Ahat = (2 - max a b) • A + (max a b • A - Ahat) := by
    rw [sub_smul]; abel
  rw [heq]; exact (hA.smul (sub_pos.mpr (max_lt ha hb))).add_posSemidef (Matrix.le_iff.mp hle)

section L2OperatorBounds
open scoped Matrix.Norms.L2Operator

private lemma inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).IsHermitian ∧ (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hsq_pos : (CFC.sqrt A).PosDef := by
    rw [hpsd.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hsq]; exact hA.det_pos.ne'.isUnit)
  let _ : Invertible (CFC.sqrt A) := hsq_pos.isUnit.invertible
  refine ⟨hpsd.isHermitian, ?_⟩
  calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]

private lemma l2_opNorm_le_of_neg_smul_one_le_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hlo : (-r) • (1 : Matrix ι ι ℝ) ≤ M) (hhi : M ≤ r • (1 : Matrix ι ι ℝ)) : ‖M‖ ≤ r := by
  rw [hM.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  let v := (hM.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
  have hMv : v ⬝ᵥ M.mulVec v = hM.eigenvalues i := by
    have heig := hM.mulVec_eigenvectorBasis i
    change M *ᵥ v = hM.eigenvalues i • v at heig
    rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have h1 := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
  have h2 := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hv_norm, mul_one, hMv, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

/-- Operator-norm bound on `1 - A⁻¹/² Ahat A⁻¹/²` from a two-sided Loewner sandwich
`c_min • A ≤ Ahat ≤ c_max • A`. -/
theorem l2_opNorm_one_sub_invSqrt_mul_le_of_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.IsHermitian) {cmin cmax : ℝ}
    (hlo : cmin • A ≤ Ahat) (hhi : Ahat ≤ cmax • A) :
    ‖(1 : Matrix ι ι ℝ) - (CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹‖ ≤
      max |1 - cmin| |1 - cmax| := by
  set S : Matrix ι ι ℝ := (CFC.sqrt A)⁻¹
  obtain ⟨hS_sqrt_herm, hSAS⟩ := inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt hA
  have hS_herm : S.IsHermitian := hS_sqrt_herm.inv
  have hconj_lo : cmin • (1 : Matrix ι ι ℝ) ≤ S * Ahat * S := by
    have h1 := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same S
    rw [show Sᴴ * (Ahat - cmin • A) * S = S * Ahat * S - cmin • (S * A * S) by
      rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul], hSAS] at h1
    exact Matrix.le_iff.mpr h1
  have hconj_hi : S * Ahat * S ≤ cmax • (1 : Matrix ι ι ℝ) := by
    have h1 := (Matrix.le_iff.mp hhi).conjTranspose_mul_mul_same S
    rw [show Sᴴ * (cmax • A - Ahat) * S = cmax • (S * A * S) - S * Ahat * S by
      rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul], hSAS] at h1
    exact Matrix.le_iff.mpr h1
  set M : Matrix ι ι ℝ := 1 - S * Ahat * S
  have hM_herm : M.IsHermitian := by
    have h1 : (Sᴴ * Ahat * S).IsHermitian := isHermitian_conjTranspose_mul_mul S hAhat
    rw [hS_herm.eq] at h1; exact Matrix.isHermitian_one.sub h1
  set r : ℝ := max |1 - cmin| |1 - cmax|
  have hM_lo : (-r) • (1 : Matrix ι ι ℝ) ≤ M := by
    have hstep2 : (1 - cmax) • (1 : Matrix ι ι ℝ) ≤ M := by
      rw [sub_smul, one_smul]; exact sub_le_sub_left hconj_hi 1
    have hrmax : -r ≤ 1 - cmax := by
      have h1 : |1 - cmax| ≤ r := le_max_right _ _; linarith [neg_abs_le (1 - cmax)]
    exact (Matrix.le_iff.mpr <| by
      rw [← sub_smul]; exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hrmax)).trans hstep2
  have hM_hi : M ≤ r • (1 : Matrix ι ι ℝ) := by
    have hstep : M ≤ (1 - cmin) • (1 : Matrix ι ι ℝ) := by
      rw [sub_smul, one_smul]; exact sub_le_sub_left hconj_lo 1
    exact hstep.trans (Matrix.le_iff.mpr <| by
      rw [← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ((le_abs_self _).trans (le_max_left _ _))))
  exact l2_opNorm_le_of_neg_smul_one_le_le_smul_one hM_herm
    (le_trans (abs_nonneg _) (le_max_left _ _)) hM_lo hM_hi
end L2OperatorBounds

/-- Entrywise unbiasedness of `Lhat + γ • 1` under `p⁻¹ * Ber(p)` edge dropping (`0 < p`). -/
theorem integral_sparsifiedLaplacian_apply {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (γ : ℝ) {p : I} (hp : 0 < (p : ℝ))
    (i j : V) :
    ∫ ω : E → Bool, (ElectricalNetwork.busSusceptanceMatrix fromNode toNode
        (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω) + γ • (1 : Matrix V V ℝ)) i j
        ∂edgeBernoulliMeasure E p =
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w + γ • (1 : Matrix V V ℝ)) i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_add (Integrable.of_finite) (integrable_const _)]
  have hmean : (p : ℝ) * (p : ℝ)⁻¹ + (1 - p : ℝ) * 0 = 1 := by
    rw [mul_inv_cancel₀ hp.ne', mul_zero, add_zero]
  rw [integral_busSusceptanceMatrix_randomEdgeWeights_apply fromNode toNode w p hmean i j,
    integral_const, probReal_univ, one_smul]

open scoped Matrix.Norms.L2Operator in
/-- Bochner unbiasedness of `Lhat + γ • 1` under `p⁻¹ * Ber(p)` edge dropping (`0 < p`). -/
theorem integral_sparsifiedLaplacian {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) (w : E → ℝ) (γ : ℝ) {p : I} (hp : 0 < (p : ℝ)) :
    ∫ ω : E → Bool, (ElectricalNetwork.busSusceptanceMatrix fromNode toNode
        (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω) + γ • (1 : Matrix V V ℝ)) ∂edgeBernoulliMeasure E p =
      ElectricalNetwork.busSusceptanceMatrix fromNode toNode w + γ • (1 : Matrix V V ℝ) := by
  ext i j; rw [integral_matrix_apply_eq_of_fintype]
  exact integral_sparsifiedLaplacian_apply fromNode toNode w γ hp i j

/-- Uniform shifted-basepoint strict dominance for sparsified graph Laplacians: for `p ∈ (0, 1)`
and `γ > 0`, every realization satisfies `Ahat ω ≺ p⁻¹ • (L + γ • 1)`. -/
theorem posDef_inv_smul_sub_sparsifiedLaplacian {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e)
    {γ : ℝ} (hγ : 0 < γ) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (ω : E → Bool) :
    ((p : ℝ)⁻¹ •
        (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w + γ • (1 : Matrix V V ℝ)) -
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode
        (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω) + γ • (1 : Matrix V V ℝ))).PosDef := by
  have h1_lt : 1 < (p : ℝ)⁻¹ := one_lt_inv₀ hp0 |>.mpr hp1
  have hL : ElectricalNetwork.busSusceptanceMatrix fromNode toNode
      (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω) ≤
      (p : ℝ)⁻¹ • ElectricalNetwork.busSusceptanceMatrix fromNode toNode w := by
    rw [← busSusceptanceMatrix_smul]; refine busSusceptanceMatrix_mono fromNode toNode fun e ↦ ?_
    rw [randomEdgeWeights_apply]; refine mul_le_mul_of_nonneg_right ?_ (hw e)
    split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr hp0.le]
  have heq : (p : ℝ)⁻¹ • (ElectricalNetwork.busSusceptanceMatrix fromNode toNode w +
        γ • (1 : Matrix V V ℝ)) - (ElectricalNetwork.busSusceptanceMatrix fromNode toNode
        (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω) + γ • (1 : Matrix V V ℝ)) =
      ((p : ℝ)⁻¹ • ElectricalNetwork.busSusceptanceMatrix fromNode toNode w -
        ElectricalNetwork.busSusceptanceMatrix fromNode toNode
          (randomEdgeWeights w (p : ℝ)⁻¹ 0 ω)) +
        (((p : ℝ)⁻¹ - 1) * γ) • (1 : Matrix V V ℝ) := by
    rw [smul_add, smul_smul, show (((p : ℝ)⁻¹ - 1) * γ) • (1 : Matrix V V ℝ) =
      ((p : ℝ)⁻¹ * γ) • (1 : Matrix V V ℝ) - γ • (1 : Matrix V V ℝ) by
        rw [sub_mul, one_mul, sub_smul]]; abel
  rw [heq]; exact Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hL)
    (Matrix.PosDef.one.smul (mul_pos (sub_pos.mpr h1_lt) hγ))

end RandomEdgeModels

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses (Section 10) -/

section ConcreteInstances

open scoped unitInterval

/-- Endpoint tail map for the 4-vertex 1D path graph (`0 — 1 — 2 — 3`). -/
def path4From : Fin 3 → Fin 4 := ![0, 1, 2]
/-- Endpoint head map for the 4-vertex 1D path graph (`0 — 1 — 2 — 3`). -/
def path4To : Fin 3 → Fin 4 := ![1, 2, 3]
/-- Dirichlet boundary `{0, 3}` on `Fin 4`, leaving the 2-vertex interior `{1, 2}`. -/
def path4Boundary : Fin 4 → Prop := fun v ↦ v = 0 ∨ v = 3
instance instDecidablePredPath4Boundary : DecidablePred path4Boundary :=
  fun v ↦ inferInstanceAs (Decidable (v = 0 ∨ v = 3))
/-- Unit edge weights on `path4`. -/
def path4UnitWeights : Fin 3 → ℝ := fun _ ↦ 1
/-- True Dirichlet Laplacian `A` on the interior `{1, 2}` of `path4` (`[[2, -1], [-1, 2]]`). -/
noncomputable def path4DirichletA :
    Matrix {v : Fin 4 // ¬ path4Boundary v} {v : Fin 4 // ¬ path4Boundary v} ℝ :=
  dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix path4From path4To path4UnitWeights)
    path4Boundary
/-- Noisy Dirichlet Laplacian `Ahat ω` on `path4` with `U{0.5, 1.5}` edge multipliers. -/
noncomputable def path4DirichletAhat (ω : Fin 3 → Bool) :
    Matrix {v : Fin 4 // ¬ path4Boundary v} {v : Fin 4 // ¬ path4Boundary v} ℝ :=
  dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix path4From path4To
    (randomEdgeWeights path4UnitWeights (1 / 2 : ℝ) (3 / 2 : ℝ) ω)) path4Boundary
/-- Fair independent Bernoulli measure (`p = 1/2`) on the 3 edges of `path4`. -/
noncomputable def path4NoiseMeasure : Measure (Fin 3 → Bool) :=
  edgeBernoulliMeasure (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩
theorem path4DirichletA_def : path4DirichletA =
    dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix path4From path4To path4UnitWeights)
      path4Boundary := rfl
theorem path4DirichletAhat_def (ω : Fin 3 → Bool) : path4DirichletAhat ω =
    dirichletLaplacian (ElectricalNetwork.busSusceptanceMatrix path4From path4To
      (randomEdgeWeights path4UnitWeights (1 / 2 : ℝ) (3 / 2 : ℝ) ω)) path4Boundary := rfl
theorem path4NoiseMeasure_def : path4NoiseMeasure =
    edgeBernoulliMeasure (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
instance instIsProbabilityMeasurePath4NoiseMeasure : IsProbabilityMeasure path4NoiseMeasure := by
  rw [path4NoiseMeasure_def]; infer_instance
theorem path4DirichletAhat_const_true :
    path4DirichletAhat (fun _ ↦ true) = (1 / 2 : ℝ) • path4DirichletA := by
  rw [path4DirichletAhat_def, path4DirichletA_def, ← dirichletLaplacian_smul,
    ← busSusceptanceMatrix_smul]; rfl
theorem path4DirichletAhat_const_false :
    path4DirichletAhat (fun _ ↦ false) = (3 / 2 : ℝ) • path4DirichletA := by
  rw [path4DirichletAhat_def, path4DirichletA_def, ← dirichletLaplacian_smul,
    ← busSusceptanceMatrix_smul]; rfl
theorem path4NoiseMeasure_singleton_pos (ω : Fin 3 → Bool) : 0 < path4NoiseMeasure.real {ω} := by
  rw [path4NoiseMeasure_def]
  exact edgeBernoulliMeasure_singleton_pos (Fin 3) (by norm_num) (by norm_num) ω
theorem path4Interior_card : Fintype.card {v : Fin 4 // ¬ path4Boundary v} = 2 := by decide
instance instNonemptyPath4Interior : Nonempty {v : Fin 4 // ¬ path4Boundary v} := ⟨⟨1, by decide⟩⟩

/-- `path4DirichletA` is strictly positive definite (`PosDef`). -/
theorem posDef_path4DirichletA : path4DirichletA.PosDef := by
  have hw : ∀ e : Fin 3, 0 ≤ path4UnitWeights e := fun _ ↦ zero_le_one
  let N := edgeResistorNetwork path4From path4To path4UnitWeights hw
  rw [show path4DirichletA = dirichletLaplacian N.laplacianMatrix path4Boundary by
    rw [path4DirichletA, edgeResistorNetwork_laplacianMatrix_eq]]
  refine posDef_dirichletLaplacian_of_reachable N path4Boundary fun u hu ↦ ⟨0, Or.inl rfl, ?_⟩
  have h01 : N.supportGraph.Adj 0 1 := by
    rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, edgeResistorNetwork_conductance]
    have : (∑ e : Fin 3, if ((path4From e = 0 ∧ path4To e = 1) ∨ (path4From e = 1 ∧
        path4To e = 0)) ∧ path4From e ≠ path4To e then path4UnitWeights e else 0) = 1 := by
      simp [Fin.sum_univ_three, path4From, path4To, path4UnitWeights]
    linarith
  have h12 : N.supportGraph.Adj 1 2 := by
    rw [ElectricalNetwork.ResistorNetwork.supportGraph_adj, edgeResistorNetwork_conductance]
    have : (∑ e : Fin 3, if ((path4From e = 1 ∧ path4To e = 2) ∨ (path4From e = 2 ∧
        path4To e = 1)) ∧ path4From e ≠ path4To e then path4UnitWeights e else 0) = 1 := by
      simp [Fin.sum_univ_three, path4From, path4To, path4UnitWeights]
    linarith
  fin_cases u
  · exact absurd (Or.inl rfl) hu
  · exact SimpleGraph.Adj.reachable h01.symm
  · exact (SimpleGraph.Adj.reachable h12.symm).trans (SimpleGraph.Adj.reachable h01.symm)
  · exact absurd (Or.inr rfl) hu

section Path4L2Op
open scoped Matrix.Norms.L2Operator

/-- Joint satisfiability witness for `path4DirichletA` under `U{0.5, 1.5}` edge noise: positive
definiteness of every sample, unbiasedness, `Ahat ω ≺ 2 • A`,
`‖1 - A⁻¹/² Ahat ω A⁻¹/²‖ ≤ 1 / 2`, and positive-probability non-degeneracy. -/
theorem path4Dirichlet_joint_satisfiability :
    path4DirichletA.PosDef ∧ (∀ ω, (path4DirichletAhat ω).PosDef) ∧
      (∀ ω, ((2 : ℝ) • path4DirichletA - path4DirichletAhat ω).PosDef) ∧
      (∀ ω, ‖(1 : Matrix {v : Fin 4 // ¬ path4Boundary v} {v : Fin 4 // ¬ path4Boundary v} ℝ) -
        (CFC.sqrt path4DirichletA)⁻¹ * path4DirichletAhat ω * (CFC.sqrt path4DirichletA)⁻¹‖ ≤
          1 / 2) ∧
      (∀ i j, ∫ ω, path4DirichletAhat ω i j ∂path4NoiseMeasure = path4DirichletA i j) ∧
      (path4DirichletAhat (fun _ ↦ true) ≠ path4DirichletA ∧
        0 < path4NoiseMeasure.real {fun _ : Fin 3 ↦ true}) := by
  have hA := posDef_path4DirichletA
  have hw : ∀ e : Fin 3, 0 ≤ path4UnitWeights e := fun _ ↦ zero_le_one
  have hs : ∀ ω, (1 / 2 : ℝ) • path4DirichletA ≤ path4DirichletAhat ω ∧
      path4DirichletAhat ω ≤ (3 / 2 : ℝ) • path4DirichletA := fun ω ↦ by
    have hraw := dirichletLaplacian_randomEdgeWeights_sandwich path4From path4To hw path4Boundary
      (1 / 2 : ℝ) (3 / 2 : ℝ) ω
    rw [show min (1 / 2 : ℝ) (3 / 2 : ℝ) = 1 / 2 by norm_num,
      show max (1 / 2 : ℝ) (3 / 2 : ℝ) = 3 / 2 by norm_num] at hraw; exact hraw
  have hAhat_pd : ∀ ω, (path4DirichletAhat ω).PosDef := fun ω ↦
    posDef_of_min_smul_le hA (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
      (by rw [show min (1 / 2 : ℝ) (3 / 2 : ℝ) = 1 / 2 by norm_num]; exact (hs ω).1)
  have h2A_pd : ∀ ω, ((2 : ℝ) • path4DirichletA - path4DirichletAhat ω).PosDef := fun ω ↦
    posDef_two_smul_sub_of_le_max_smul hA (by norm_num : (1 / 2 : ℝ) < 2)
      (by norm_num : (3 / 2 : ℝ) < 2)
      (by rw [show max (1 / 2 : ℝ) (3 / 2 : ℝ) = 3 / 2 by norm_num]; exact (hs ω).2)
  have hnorm : ∀ ω,
      ‖(1 : Matrix {v : Fin 4 // ¬ path4Boundary v} {v : Fin 4 // ¬ path4Boundary v} ℝ) -
        (CFC.sqrt path4DirichletA)⁻¹ * path4DirichletAhat ω * (CFC.sqrt path4DirichletA)⁻¹‖ ≤
          1 / 2 := fun ω ↦ by
    have hb := l2_opNorm_one_sub_invSqrt_mul_le_of_sandwich hA (hAhat_pd ω).isHermitian
      (hs ω).1 (hs ω).2
    rwa [show max |(1 : ℝ) - 1 / 2| |(1 : ℝ) - 3 / 2| = 1 / 2 by norm_num] at hb
  have hunb : ∀ i j, ∫ ω, path4DirichletAhat ω i j ∂path4NoiseMeasure = path4DirichletA i j :=
    fun i j ↦ integral_dirichletLaplacian_randomEdgeWeights_apply path4From path4To
      path4UnitWeights path4Boundary ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num) i j
  have hne : path4DirichletAhat (fun _ ↦ true) ≠ path4DirichletA := by
    intro heq; have h11 := congrFun (congrFun heq ⟨1, by decide⟩) ⟨1, by decide⟩
    simp only [path4DirichletAhat, path4DirichletA, dirichletLaplacian_apply,
      busSusceptanceMatrix_apply_eq, Fin.sum_univ_three, path4From, path4To, path4UnitWeights,
      randomEdgeWeights_apply, ↓reduceIte] at h11; norm_num at h11
  have hprob : 0 < path4NoiseMeasure.real {fun _ : Fin 3 ↦ true} :=
    path4NoiseMeasure_singleton_pos _
  exact ⟨hA, hAhat_pd, h2A_pd, hnorm, hunb, hne, hprob⟩

open scoped Matrix.Norms.L2Operator in
/-- Bochner expectation of `path4DirichletAhat` under `path4NoiseMeasure`. -/
theorem integral_path4DirichletAhat :
    ∫ ω, path4DirichletAhat ω ∂path4NoiseMeasure = path4DirichletA := by
  ext i j; rw [integral_matrix_apply_eq_of_fintype]
  exact path4Dirichlet_joint_satisfiability.2.2.2.2.1 i j

end Path4L2Op

/-- Endpoint tail map for `K₃` on `Fin 3` (`0 → 1 → 2 → 0`). -/
def k3From : Fin 3 → Fin 3 := ![0, 1, 2]
/-- Endpoint head map for `K₃` on `Fin 3` (`0 → 1 → 2 → 0`). -/
def k3To : Fin 3 → Fin 3 := ![1, 2, 0]
/-- Unit edge weights on `K₃`. -/
def k3UnitWeights : Fin 3 → ℝ := fun _ ↦ 1
/-- True shifted graph Laplacian `A = L_{K₃} + I` with heat decay `γ = 1`. -/
noncomputable def k3ShiftedA : Matrix (Fin 3) (Fin 3) ℝ :=
  ElectricalNetwork.busSusceptanceMatrix k3From k3To k3UnitWeights + (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Sparsified graph Laplacian `Ahat ω = Lhat(ω) + I` with `p = 1/3` and `γ = 1`. -/
noncomputable def k3ShiftedAhat (ω : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  ElectricalNetwork.busSusceptanceMatrix k3From k3To (randomEdgeWeights k3UnitWeights 3 0 ω) +
    (1 : Matrix (Fin 3) (Fin 3) ℝ)
/-- Independent `p = 1/3` edge-retention measure on the 3 edges of `K₃`. -/
noncomputable def k3SparsifyMeasure : Measure (Fin 3 → Bool) :=
  edgeBernoulliMeasure (Fin 3) ⟨1 / 3, by norm_num, by norm_num⟩
theorem k3ShiftedA_def : k3ShiftedA = ElectricalNetwork.busSusceptanceMatrix k3From k3To
    k3UnitWeights + (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
theorem k3ShiftedAhat_def (ω : Fin 3 → Bool) : k3ShiftedAhat ω =
    ElectricalNetwork.busSusceptanceMatrix k3From k3To (randomEdgeWeights k3UnitWeights 3 0 ω) +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
theorem k3SparsifyMeasure_def : k3SparsifyMeasure =
    edgeBernoulliMeasure (Fin 3) ⟨1 / 3, by norm_num, by norm_num⟩ := rfl
instance instIsProbabilityMeasureK3SparsifyMeasure : IsProbabilityMeasure k3SparsifyMeasure := by
  rw [k3SparsifyMeasure_def]; infer_instance
theorem k3ShiftedAhat_const_true : k3ShiftedAhat (fun _ ↦ true) =
    (3 : ℝ) • k3ShiftedA - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [k3ShiftedAhat_def, k3ShiftedA_def, show randomEdgeWeights k3UnitWeights 3 0
    (fun _ ↦ true) = fun e ↦ (3 : ℝ) * k3UnitWeights e from rfl, busSusceptanceMatrix_smul,
    smul_add, add_sub_assoc, ← sub_smul]
  norm_num
theorem k3ShiftedAhat_const_false :
    k3ShiftedAhat (fun _ ↦ false) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [k3ShiftedAhat_def, show randomEdgeWeights k3UnitWeights 3 0 (fun _ ↦ false) =
    fun e ↦ (0 : ℝ) * k3UnitWeights e from rfl, busSusceptanceMatrix_smul, zero_smul, zero_add]
theorem k3SparsifyMeasure_singleton_pos (ω : Fin 3 → Bool) :
    0 < k3SparsifyMeasure.real {ω} := by
  rw [k3SparsifyMeasure_def]
  exact edgeBernoulliMeasure_singleton_pos (Fin 3) (by norm_num) (by norm_num) ω

/-- Joint satisfiability & separation witness for the sparsified `K₃` Laplacian (`p = 1/3`,
`γ = 1`): satisfies shifted base-point augmentation with `α = 3`, while violating unshifted
`Ahat ≺ 2 • A` on the all-edges-retained event (`prob = 1/27`). -/
theorem k3Sparsified_joint_satisfiability :
    k3ShiftedA.PosDef ∧ (∀ ω, (k3ShiftedAhat ω).PosDef) ∧
      (∀ i j, ∫ ω, k3ShiftedAhat ω i j ∂k3SparsifyMeasure = k3ShiftedA i j) ∧
      (∀ ω, ((3 : ℝ) • k3ShiftedA - k3ShiftedAhat ω).PosDef) ∧
      ¬ ((2 : ℝ) • k3ShiftedA - k3ShiftedAhat (fun _ ↦ true)).PosSemidef ∧
      0 < k3SparsifyMeasure.real {fun _ : Fin 3 ↦ true} := by
  have hw : ∀ e : Fin 3, 0 ≤ k3UnitWeights e := fun _ ↦ zero_le_one
  have hA : k3ShiftedA.PosDef := by
    simpa [k3ShiftedA] using posDef_busSusceptanceMatrix_add_smul_one k3From k3To hw one_pos
  have hAhat : ∀ ω, (k3ShiftedAhat ω).PosDef := fun ω ↦ by
    simpa [k3ShiftedAhat] using posDef_busSusceptanceMatrix_add_smul_one k3From k3To
      (randomEdgeWeights_nonneg hw (by norm_num) le_rfl ω) one_pos
  have hunb : ∀ i j, ∫ ω, k3ShiftedAhat ω i j ∂k3SparsifyMeasure = k3ShiftedA i j := fun i j ↦ by
    simpa [k3ShiftedAhat, k3ShiftedA, k3SparsifyMeasure] using
      integral_sparsifiedLaplacian_apply k3From k3To k3UnitWeights 1
        (p := ⟨1 / 3, by norm_num, by norm_num⟩) (by norm_num) i j
  have h3A : ∀ ω, ((3 : ℝ) • k3ShiftedA - k3ShiftedAhat ω).PosDef := fun ω ↦ by
    have h := posDef_inv_smul_sub_sparsifiedLaplacian k3From k3To hw one_pos
      (p := ⟨1 / 3, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) ω
    simpa [k3ShiftedA, k3ShiftedAhat, show ((1 / 3 : ℝ)⁻¹) = 3 by norm_num] using h
  have hnot2A : ¬ ((2 : ℝ) • k3ShiftedA - k3ShiftedAhat (fun _ ↦ true)).PosSemidef := by
    intro hpsd; let v : Fin 3 → ℝ := ![1, -1, 0]; have hnn := hpsd.dotProduct_mulVec_nonneg v
    have hL : ElectricalNetwork.busSusceptanceMatrix k3From k3To k3UnitWeights =
        Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else -1 := by
      ext i j; rw [busSusceptanceMatrix_apply_eq]; fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, k3From, k3To, k3UnitWeights] <;> norm_num
    have hLhat : ElectricalNetwork.busSusceptanceMatrix k3From k3To
        (randomEdgeWeights k3UnitWeights 3 0 (fun _ ↦ true)) =
        (3 : ℝ) • ElectricalNetwork.busSusceptanceMatrix k3From k3To k3UnitWeights := by
      rw [← busSusceptanceMatrix_smul]; congr 1
    simp only [star_trivial, k3ShiftedA, k3ShiftedAhat, hLhat, hL, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_add, smul_eq_mul] at hnn
    have hvL : v ⬝ᵥ (Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else -1).mulVec v = 6 := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    have hvv : v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_three]; norm_num
    rw [hvL, hvv] at hnn; linarith
  have hprob : 0 < k3SparsifyMeasure.real {fun _ : Fin 3 ↦ true} :=
    k3SparsifyMeasure_singleton_pos _
  exact ⟨hA, hAhat, hunb, h3A, hnot2A, hprob⟩

open scoped Matrix.Norms.L2Operator in
/-- Bochner expectation of `k3ShiftedAhat` under `k3SparsifyMeasure`. -/
theorem integral_k3ShiftedAhat :
    ∫ ω, k3ShiftedAhat ω ∂k3SparsifyMeasure = k3ShiftedA := by
  ext i j; rw [integral_matrix_apply_eq_of_fintype]
  exact k3Sparsified_joint_satisfiability.2.2.1 i j
end ConcreteInstances

/-! ### 4. Standard Gaussian Prior, Relative MSE, and Relative EMSE Identities -/
section RelativeMSE

/-- Standard multivariate Gaussian prior on `ι → ℝ` as the finite product of `N(0, 1)`. -/
noncomputable def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1
theorem stdGaussianPi_def (ι : Type*) [Fintype ι] :
    stdGaussianPi ι = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := rfl
instance instIsProbabilityMeasureStdGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianPi ι) := by rw [stdGaussianPi_def]; infer_instance
/-- Pushing `stdGaussianPi ι` forward along `WithLp.toLp 2` yields `stdGaussian`. -/
@[simp]
theorem map_stdGaussianPi_toLp (ι : Type*) [Fintype ι] :
    (stdGaussianPi ι).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := by
  rw [stdGaussianPi_def, map_pi_eq_stdGaussian]
/-- Characterization of unit second-moment matrix `secondMomentMatrix P (toLp 2) = 1`. -/
theorem secondMomentMatrix_toLp_eq_one_iff {ι : Type*} [DecidableEq ι] (P : Measure (ι → ℝ)) :
    secondMomentMatrix P (WithLp.toLp 2) = 1 ↔
      ∀ i j : ι, ∫ b : ι → ℝ, b i * b j ∂P = (1 : Matrix ι ι ℝ) i j :=
  ⟨fun h i j ↦ by rw [← h]; rfl, fun h ↦ by ext i j; exact h i j⟩
/-- The standard multivariate Gaussian prior `stdGaussianPi ι` has autocorrelation matrix `1`. -/
theorem secondMomentMatrix_stdGaussianPi (ι : Type*) [Fintype ι] [DecidableEq ι] :
    secondMomentMatrix (stdGaussianPi ι) (WithLp.toLp 2) = 1 := by
  have hmap := map_stdGaussianPi_toLp ι
  have hmem : MemLp (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) 2 (stdGaussianPi ι) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id
      (Measurable.aemeasurable (by fun_prop))).mp ?_
    rw [hmap]; exact IsGaussian.memLp_two_id
  rw [secondMomentMatrix_eq_covMatrix_add_outer hmem, hmap]
  have hmean : ∫ b : ι → ℝ, WithLp.toLp 2 b ∂stdGaussianPi ι = 0 := by
    calc ∫ b : ι → ℝ, WithLp.toLp 2 b ∂stdGaussianPi ι
        = ∫ y : EuclideanSpace ℝ ι, y ∂(stdGaussianPi ι).map (WithLp.toLp 2) :=
          (integral_map (Measurable.aemeasurable (by fun_prop)) aestronglyMeasurable_id).symm
      _ = 0 := by rw [hmap]; exact integral_id_stdGaussian
  have hcov : TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
    rw [← multivariateGaussian_zero_one]; ext i j; rw [TauCeti.covMatrix_apply]
    exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j
  rw [hmean, hcov]; ext i j; simp
private lemma memLp_toLp_of_secondMomentMatrix_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → ℝ)} (hP : secondMomentMatrix P (WithLp.toLp 2) = 1) :
    MemLp (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) 2 P := by
  have hcoord : ∀ i : ι, MemLp (fun b : ι → ℝ ↦ b i) 2 P := fun i ↦ by
    have hdiag : ∫ b : ι → ℝ, b i * b i ∂P = 1 := by
      simpa [secondMomentMatrix_apply] using congrFun (congrFun hP i) i
    have hint_sq : Integrable (fun b : ι → ℝ ↦ ‖b i‖ ^ 2) P := by
      by_contra hnot
      have hnot' : ¬ Integrable (fun b : ι → ℝ ↦ b i * b i) P := by
        simpa [Real.norm_eq_abs, sq_abs, sq] using hnot
      rw [integral_undef hnot'] at hdiag; exact zero_ne_one hdiag
    exact (memLp_two_iff_integrable_sq_norm (measurable_pi_apply i).aestronglyMeasurable).mpr
      hint_sq
  have hint_norm : Integrable (fun b : ι → ℝ ↦ ‖WithLp.toLp 2 b‖ ^ 2) P := by
    have hpt : (fun b : ι → ℝ ↦ ‖WithLp.toLp 2 b‖ ^ 2) = fun b ↦ ∑ i : ι, b i ^ 2 := by
      funext b; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hpt]; exact integrable_finsetSum _ fun i _ ↦ (hcoord i).integrable_sq
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hint_norm
/-- Normalized semi-Bayesian `L²` relative mean squared error (`R. MSE`, lines 1234–1236). -/
noncomputable def relativeMSE {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (ι → ℝ)) (D : Measure Ω) (A : Matrix ι ι ℝ) (Mhat : Ω → Matrix ι ι ℝ) : ℝ :=
  (∫ b : ι → ℝ, ∫ ω : Ω, ‖WithLp.toLp 2 ((Mhat ω - A⁻¹) *ᵥ b)‖ ^ 2 ∂D ∂P) /
    (∫ b : ι → ℝ, ‖WithLp.toLp 2 (A⁻¹ *ᵥ b)‖ ^ 2 ∂P)
theorem relativeMSE_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (ι → ℝ)) (D : Measure Ω) (A : Matrix ι ι ℝ) (Mhat : Ω → Matrix ι ι ℝ) :
    relativeMSE P D A Mhat =
      (∫ b : ι → ℝ, ∫ ω : Ω, ‖WithLp.toLp 2 ((Mhat ω - A⁻¹) *ᵥ b)‖ ^ 2 ∂D ∂P) /
        (∫ b : ι → ℝ, ‖WithLp.toLp 2 (A⁻¹ *ᵥ b)‖ ^ 2 ∂P) := rfl
/-- Normalized semi-Bayesian relative energy-norm mean squared error (`Rel. EMSE`,
lines 1240–1242) with respect to the `A`-energy norm `‖x‖_A² = x ⬝ᵥ A *ᵥ x`. -/
noncomputable def relativeEMSE {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (ι → ℝ)) (D : Measure Ω) (A : Matrix ι ι ℝ) (Mhat : Ω → Matrix ι ι ℝ) : ℝ :=
  (∫ b : ι → ℝ, ∫ ω : Ω, ((Mhat ω - A⁻¹) *ᵥ b) ⬝ᵥ (A *ᵥ ((Mhat ω - A⁻¹) *ᵥ b)) ∂D ∂P) /
    (∫ b : ι → ℝ, (A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ b)) ∂P)
theorem relativeEMSE_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure (ι → ℝ)) (D : Measure Ω) (A : Matrix ι ι ℝ) (Mhat : Ω → Matrix ι ι ℝ) :
    relativeEMSE P D A Mhat =
      (∫ b : ι → ℝ, ∫ ω : Ω, ((Mhat ω - A⁻¹) *ᵥ b) ⬝ᵥ (A *ᵥ ((Mhat ω - A⁻¹) *ᵥ b)) ∂D ∂P) /
        (∫ b : ι → ℝ, (A⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ b)) ∂P) := rfl
section FrobeniusMSE
open scoped Matrix.Norms.Frobenius
private lemma norm_sq_frobenius_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℝ) : ‖N‖ ^ 2 = (Nᵀ * N).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
/-- Second moment of `‖N *ᵥ b‖ ^ 2` under unit autocorrelation equals `‖N‖_F ^ 2`. -/
theorem integral_norm_mulVec_sq_eq_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → ℝ)} (hP : secondMomentMatrix P (WithLp.toLp 2) = 1) (N : Matrix ι ι ℝ) :
    ∫ b : ι → ℝ, ‖WithLp.toLp 2 (N *ᵥ b)‖ ^ 2 ∂P = ‖N‖ ^ 2 := by
  have hmem := memLp_toLp_of_secondMomentMatrix_eq_one hP
  have hlin : (fun b : ι → ℝ ↦ ‖WithLp.toLp 2 (N *ᵥ b)‖ ^ 2) =
      fun b ↦ ‖N.toEuclideanLin (WithLp.toLp 2 b)‖ ^ 2 := funext fun _ ↦ rfl
  rw [hlin, integral_norm_mulVec_sq hmem N, hP, Matrix.mul_one, norm_sq_frobenius_eq_trace]
/-- Positivity of `‖A⁻¹‖_F ^ 2` when `ι` is nonempty and `A` is positive definite. -/
theorem frobenius_norm_sq_inv_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < ‖A⁻¹‖ ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›; have hpos : 0 < A⁻¹ i i := hA.inv.diag_pos
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hpos.ne' (by simp [h0]))
private lemma norm_toLp_mulVec_sq_le_frobenius_mul {ι : Type*} [Fintype ι]
    (N : Matrix ι ι ℝ) (b : ι → ℝ) :
    ‖WithLp.toLp 2 (N *ᵥ b)‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖WithLp.toLp 2 b‖ ^ 2 := by
  have hNsq : ‖N‖ ^ 2 = ∑ i : ι, ∑ j : ι, N i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  have hbsq : ‖WithLp.toLp 2 b‖ ^ 2 = ∑ j : ι, b j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_sq_eq, hNsq, hbsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ N i j) b
private lemma aestronglyMeasurable_prod_mulVec_sq {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure (ι → ℝ)} {D : Measure Ω} (B : Matrix ι ι ℝ)
    (Nhat : Ω → Matrix ι ι ℝ) (hN_meas : AEStronglyMeasurable Nhat D) :
    AEStronglyMeasurable
      (fun z : (ι → ℝ) × Ω ↦ ‖WithLp.toLp 2 ((Nhat z.2 - B) *ᵥ z.1)‖ ^ 2) (P.prod D) := by
  have hentry : ∀ i j : ι, AEStronglyMeasurable
      (fun z : (ι → ℝ) × Ω ↦ (Nhat z.2 i j - B i j) * z.1 j) (P.prod D) := fun i j ↦ by
    let entryCLM : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ (Matrix.norm_apply_le_frobenius_norm M i j).trans_eq (one_mul _).symm)
    have hm1 : AEStronglyMeasurable (fun ω : Ω ↦ Nhat ω i j) D :=
      entryCLM.continuous.comp_aestronglyMeasurable hN_meas
    exact ((hm1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      aestronglyMeasurable_const).mul
      ((measurable_pi_apply j).comp measurable_fst).aestronglyMeasurable
  have hpt : (fun z : (ι → ℝ) × Ω ↦ ‖WithLp.toLp 2 ((Nhat z.2 - B) *ᵥ z.1)‖ ^ 2) =
      fun z ↦ ∑ i : ι, (∑ j : ι, (Nhat z.2 i j - B i j) * z.1 j) ^ 2 := by
    funext z; rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hpt]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hentry i j).pow 2
/-- **Relative MSE Frobenius identity** (`arXiv:2010.09656`, lines 1234–1236): for any probability
prior `P` with `secondMomentMatrix P (toLp 2) = 1`, positive-definite `A`, and `Mhat` with finite
Frobenius second moment, `0 < ‖A⁻¹‖_F ^ 2` and
`relativeMSE P D A Mhat = (∫ ω, ‖Mhat ω - A⁻¹‖_F ^ 2 ∂D) / ‖A⁻¹‖_F ^ 2`. -/
theorem relative_mse_eq_frobenius_ratio {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {D : Measure Ω} [SFinite D] (A : Matrix ι ι ℝ) (hA : A.PosDef) (Mhat : Ω → Matrix ι ι ℝ)
    (hM_meas : AEStronglyMeasurable Mhat D) (hM_int : Integrable (fun ω ↦ ‖Mhat ω - A⁻¹‖ ^ 2) D)
    (hP : secondMomentMatrix P (WithLp.toLp 2) = 1) :
    0 < ‖A⁻¹‖ ^ 2 ∧
      relativeMSE P D A Mhat = (∫ ω : Ω, ‖Mhat ω - A⁻¹‖ ^ 2 ∂D) / ‖A⁻¹‖ ^ 2 := by
  refine ⟨frobenius_norm_sq_inv_pos hA, ?_⟩; rw [relativeMSE_def]
  have hP_mem := memLp_toLp_of_secondMomentMatrix_eq_one hP
  have hdom : Integrable (fun z : (ι → ℝ) × Ω ↦
      ‖Mhat z.2 - A⁻¹‖ ^ 2 * ‖WithLp.toLp 2 z.1‖ ^ 2) (P.prod D) := by
    simpa [mul_comm] using hP_mem.norm.integrable_sq.mul_prod hM_int
  have hf_int : Integrable (Function.uncurry fun (b : ι → ℝ) (ω : Ω) ↦
      ‖WithLp.toLp 2 ((Mhat ω - A⁻¹) *ᵥ b)‖ ^ 2) (P.prod D) := by
    refine hdom.mono' (aestronglyMeasurable_prod_mulVec_sq A⁻¹ Mhat hM_meas)
      (Eventually.of_forall fun ⟨b, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_toLp_mulVec_sq_le_frobenius_mul (Mhat ω - A⁻¹) b
  rw [integral_integral_swap hf_int]; simp_rw [integral_norm_mulVec_sq_eq_frobenius hP]

/-- Specialization of `relative_mse_eq_frobenius_ratio` to `(Ahat ω)⁻¹ - β • Khat ω`. -/
theorem relative_mse_augmented_eq_frobenius_ratio {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {D : Measure Ω} [SFinite D] (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (Ahat Khat : Ω → Matrix ι ι ℝ) (β : ℝ)
    (hM_meas : AEStronglyMeasurable (fun ω ↦ (Ahat ω)⁻¹ - β • Khat ω) D)
    (hM_int : Integrable (fun ω ↦ ‖((Ahat ω)⁻¹ - β • Khat ω) - A⁻¹‖ ^ 2) D)
    (hP : secondMomentMatrix P (WithLp.toLp 2) = 1) :
    0 < ‖A⁻¹‖ ^ 2 ∧ relativeMSE P D A (fun ω ↦ (Ahat ω)⁻¹ - β • Khat ω) =
        (∫ ω : Ω, ‖((Ahat ω)⁻¹ - β • Khat ω) - A⁻¹‖ ^ 2 ∂D) / ‖A⁻¹‖ ^ 2 :=
  relative_mse_eq_frobenius_ratio A hA (fun ω ↦ (Ahat ω)⁻¹ - β • Khat ω) hM_meas hM_int hP

/-- Relative MSE Frobenius identity under the standard Gaussian prior `stdGaussianPi ι`. -/
theorem relative_mse_stdGaussianPi_eq_frobenius_ratio {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mΩ : MeasurableSpace Ω} {D : Measure Ω} [SFinite D] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (Ahat Khat : Ω → Matrix ι ι ℝ) (β : ℝ)
    (hM_meas : AEStronglyMeasurable (fun ω ↦ (Ahat ω)⁻¹ - β • Khat ω) D)
    (hM_int : Integrable (fun ω ↦ ‖((Ahat ω)⁻¹ - β • Khat ω) - A⁻¹‖ ^ 2) D) :
    0 < ‖A⁻¹‖ ^ 2 ∧ relativeMSE (stdGaussianPi ι) D A (fun ω ↦ (Ahat ω)⁻¹ - β • Khat ω) =
        (∫ ω : Ω, ‖((Ahat ω)⁻¹ - β • Khat ω) - A⁻¹‖ ^ 2 ∂D) / ‖A⁻¹‖ ^ 2 :=
  relative_mse_augmented_eq_frobenius_ratio A hA Ahat Khat β hM_meas hM_int
    (secondMomentMatrix_stdGaussianPi ι)

/-- **Relative EMSE trace identity** (`arXiv:2010.09656`, lines 1240–1242): under the same
hypotheses, `0 < A⁻¹.trace` and
`relativeEMSE P D A Mhat = (∫ ω, ((Mhat ω - A⁻¹)ᵀ * A * (Mhat ω - A⁻¹)).trace ∂D) / A⁻¹.trace`.
-/
theorem relative_emse_eq_trace_ratio {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {D : Measure Ω} [SFinite D] (A : Matrix ι ι ℝ) (hA : A.PosDef) (Mhat : Ω → Matrix ι ι ℝ)
    (hM_meas : AEStronglyMeasurable Mhat D) (hM_int : Integrable (fun ω ↦ ‖Mhat ω - A⁻¹‖ ^ 2) D)
    (hP : secondMomentMatrix P (WithLp.toLp 2) = 1) :
    0 < A⁻¹.trace ∧ relativeEMSE P D A Mhat =
        (∫ ω : Ω, ((Mhat ω - A⁻¹)ᵀ * A * (Mhat ω - A⁻¹)).trace ∂D) / A⁻¹.trace := by
  refine ⟨hA.inv.trace_pos, ?_⟩; rw [relativeEMSE_def]
  set S : Matrix ι ι ℝ := CFC.sqrt A
  have hS_symm : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hquad : ∀ (N : Matrix ι ι ℝ) (b : ι → ℝ),
      (N *ᵥ b) ⬝ᵥ (A *ᵥ (N *ᵥ b)) = ‖WithLp.toLp 2 ((S * N) *ᵥ b)‖ ^ 2 := fun N b ↦ by
    have hnorm : ‖WithLp.toLp 2 ((S * N) *ᵥ b)‖ ^ 2 = ((S * N) *ᵥ b) ⬝ᵥ ((S * N) *ᵥ b) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hnorm, ← Matrix.mulVec_mulVec (v := b) S N, ← hSS,
      ← Matrix.mulVec_mulVec (v := N *ᵥ b) S S, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hS_symm]
  simp_rw [hquad]; have hP_mem := memLp_toLp_of_secondMomentMatrix_eq_one hP
  have hSM_meas : AEStronglyMeasurable (fun ω ↦ S * Mhat ω) D :=
    (continuous_const.mul continuous_id).comp_aestronglyMeasurable hM_meas
  have hdom : Integrable (fun z : (ι → ℝ) × Ω ↦
      (‖S‖ ^ 2 * ‖Mhat z.2 - A⁻¹‖ ^ 2) * ‖WithLp.toLp 2 z.1‖ ^ 2) (P.prod D) := by
    simpa [mul_comm] using hP_mem.norm.integrable_sq.mul_prod (hM_int.const_mul (‖S‖ ^ 2))
  have hf_meas : AEStronglyMeasurable (fun z : (ι → ℝ) × Ω ↦
      ‖WithLp.toLp 2 ((S * (Mhat z.2 - A⁻¹)) *ᵥ z.1)‖ ^ 2) (P.prod D) := by
    simpa [Matrix.mul_sub] using
      aestronglyMeasurable_prod_mulVec_sq (S * A⁻¹) (fun ω ↦ S * Mhat ω) hSM_meas
  have hf_int : Integrable (Function.uncurry fun (b : ι → ℝ) (ω : Ω) ↦
      ‖WithLp.toLp 2 ((S * (Mhat ω - A⁻¹)) *ᵥ b)‖ ^ 2) (P.prod D) := by
    refine hdom.mono' hf_meas (Eventually.of_forall fun ⟨b, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc ‖WithLp.toLp 2 ((S * (Mhat ω - A⁻¹)) *ᵥ b)‖ ^ 2
        ≤ ‖S * (Mhat ω - A⁻¹)‖ ^ 2 * ‖WithLp.toLp 2 b‖ ^ 2 :=
          norm_toLp_mulVec_sq_le_frobenius_mul _ b
      _ ≤ (‖S‖ * ‖Mhat ω - A⁻¹‖) ^ 2 * ‖WithLp.toLp 2 b‖ ^ 2 := by
          gcongr; exact Matrix.frobenius_norm_mul S (Mhat ω - A⁻¹)
      _ = (‖S‖ ^ 2 * ‖Mhat ω - A⁻¹‖ ^ 2) * ‖WithLp.toLp 2 b‖ ^ 2 := by ring
  rw [integral_integral_swap hf_int]
  simp_rw [integral_norm_mulVec_sq_eq_frobenius hP, norm_sq_frobenius_eq_trace]
  have htr : ∀ N : Matrix ι ι ℝ, ((S * N)ᵀ * (S * N)).trace = (Nᵀ * A * N).trace := fun N ↦ by
    rw [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc, ← Matrix.mul_assoc S S N, hSS,
      ← Matrix.mul_assoc]
  simp_rw [htr]; let _ : Invertible A := hA.isUnit.invertible
  rw [show (A⁻¹)ᵀ = A⁻¹ from hA.inv.isHermitian.isSymm, Matrix.inv_mul_of_invertible,
    Matrix.one_mul]
end FrobeniusMSE
end RelativeMSE
end Papers.arxiv_2010_09656
end
