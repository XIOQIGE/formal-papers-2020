module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.DropoutClasses
public import Papers.arxiv_2012_10351.FullDropoutTree
public import Papers.arxiv_2012_10351.PrecompositionDefs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# ReLU Architecture Realization Helpers for `co:dropconnect-relu-average`

Public ReLU architecture characterization (`IsReLUArch`) and expected filter calculations
(`expectedFilter`, `expectedFilter_dropconnect`), together with internal 3-layer ReLU
dropconnect realization and Bernoulli product-space helpers supporting
`Papers.«arxiv-2012.10351».DropconnectReLU`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2012_10351

/-! ### ReLU Architectures and Expected Filter Vectors -/

section PublicDefs

/-- A feedforward architecture `arch` is a ReLU neural network architecture when every hidden
layer (`j.1 + 1 < arch.L`) uses activation `relu` and the output layer (`j.1 + 1 = arch.L`) uses
the linear activation `id`. -/
def IsReLUArch {d : ℕ} (arch : FeedforwardArch d) : Prop :=
  ∀ j : Fin arch.L, if j.1 + 1 < arch.L then arch.σ j = relu else arch.σ j = id

theorem isReLUArch_iff {d : ℕ} (arch : FeedforwardArch d) :
    IsReLUArch arch ↔
      ∀ j : Fin arch.L, if j.1 + 1 < arch.L then arch.σ j = relu else arch.σ j = id :=
  Iff.rfl

/-- Expected filter vector `E[f]` with components `E[f_k] = ∫ ω, net.f ω k ∂net.P`. -/
@[expose] noncomputable def expectedFilter {d : ℕ}
    {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (net : DropoutNet d F) : Fin net.n → ℝ :=
  fun k ↦ ∫ ω, net.f ω k ∂net.P

theorem expectedFilter_def {d : ℕ} {F : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (net : DropoutNet d F) : expectedFilter net = fun k ↦ ∫ ω, net.f ω k ∂net.P := rfl

/-- Explicit expectation vector `E[f]` for `dropconnectNet arch p hp`: `(1 - p)` on all weight
entries and `1` on all bias entries. -/
theorem expectedFilter_dropconnect {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    expectedFilter (dropconnectNet arch p hp) =
      packNetParams arch.dims (fun _ ↦ Matrix.of fun _ _ ↦ 1 - (p : ℝ))
        (fun _ ↦ WithLp.toLp 2 1) := by
  ext k
  change ∫ ω, (dropconnectNet arch p hp).f ω k ∂(dropconnectNet arch p hp).P = _
  rcases h : finSigmaFinEquiv.symm k with ⟨j, idx⟩
  obtain rfl := (Equiv.symm_apply_eq finSigmaFinEquiv).mp h
  refine Fin.addCases (fun rc ↦ ?_) (fun r ↦ ?_) idx
  · let r := (finProdFinEquiv.symm rc).1
    let c := (finProdFinEquiv.symm rc).2
    have hidx : finSigmaFinEquiv ⟨j, Fin.castAdd (arch.dims j.succ) rc⟩ =
        netWeightIdx arch.dims j r c := by
      rw [netWeightIdx_def]
      dsimp only [r, c]
      rw [show ((finProdFinEquiv.symm rc).1, (finProdFinEquiv.symm rc).2) =
          finProdFinEquiv.symm rc from Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hidx, packNetParams_weightIdx, Matrix.of_apply]
    have hfun : (fun ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
        Fin (arch.dims j.castSucc)) → Bool ↦
        dropconnectFilter arch.dims ω (netWeightIdx arch.dims j r c)) =
        fun ω ↦ boolToReal (ω ⟨j, r, c⟩) := funext fun ω ↦ by
      rw [dropconnectFilter_def, packNetParams_weightIdx, dropconnectMat_apply]
    change ∫ ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
        Fin (arch.dims j.castSucc)) → Bool,
        dropconnectFilter arch.dims ω (netWeightIdx arch.dims j r c) ∂dropconnectMeasure arch p = _
    rw [hfun, dropconnectMeasure_def]
    let idx' : (j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc) :=
      ⟨j, r, c⟩
    exact integral_boolToReal_bernoulliPiMeasure (fun _ ↦ unitInterval.symm p) idx'
  · have hidx : finSigmaFinEquiv ⟨j, Fin.natAdd (arch.dims j.succ * arch.dims j.castSucc) r⟩ =
        netBiasIdx arch.dims j r := (netBiasIdx_def arch.dims j r).symm
    rw [hidx, packNetParams_biasIdx]
    have hfun : (fun ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
        Fin (arch.dims j.castSucc)) → Bool ↦
        dropconnectFilter arch.dims ω (netBiasIdx arch.dims j r)) = fun _ ↦ (1 : ℝ) :=
      funext fun ω ↦ by
        rw [dropconnectFilter_def, packNetParams_biasIdx]
        rfl
    change ∫ ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
        Fin (arch.dims j.castSucc)) → Bool,
        dropconnectFilter arch.dims ω (netBiasIdx arch.dims j r) ∂dropconnectMeasure arch p = _
    rw [hfun, integral_const (1 : ℝ), smul_eq_mul, mul_one, probReal_univ]
    rfl

end PublicDefs

/-! ### Realization Helpers on Product Bernoulli Spaces -/

section RealizationHelpers

lemma piLp_sum_apply {ι : Type*} {k : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin k)) (r : Fin k) :
    (∑ i ∈ s, f i).ofLp r = ∑ i ∈ s, (f i).ofLp r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma unitCube_subset_closedBall (d : ℕ) :
    unitCube d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) + 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnn : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  rw [← sq_le_sq₀ (norm_nonneg x) hnn, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (x.ofLp i) ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := hx i
        nlinarith [hi.1, hi.2]
    _ = (d : ℝ) := by simp
    _ ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith

lemma measurePreserving_pi_precomp_inj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : unitInterval) {φ : κ → ι} (hφ : Function.Injective φ) :
    MeasurePreserving (fun (ω : ι → Bool) (k : κ) ↦ ω (φ k))
      (bernoulliPiMeasure fun _ ↦ q) (bernoulliPiMeasure fun _ ↦ q) := by
  classical
  let f : (ι → Bool) → (κ → Bool) := fun ω k ↦ ω (φ k)
  have hf : Measurable f := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (φ k)
  refine ⟨hf, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let t : ι → Set Bool := fun i ↦ if hi : ∃ k : κ, φ k = i then s hi.choose else Set.univ
  have hpre : f ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, f, t]
    constructor
    · intro h i
      split_ifs with hi
      · have hω_eq : ω i = ω (φ hi.choose) := congrArg ω hi.choose_spec.symm
        rw [hω_eq]
        exact h hi.choose
      · exact Set.mem_univ _
    · intro h k
      have hk : ∃ k' : κ, φ k' = φ k := ⟨k, rfl⟩
      have hchoose : hk.choose = k := hφ hk.choose_spec
      have hi := h (φ k)
      simp only [hk, ↓reduceDIte, hchoose] at hi
      exact hi
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, bernoulliPiMeasure_def, Measure.pi_pi]
  have hsub : Finset.image φ (Finset.univ : Finset κ) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ i ∈ Finset.univ \ Finset.image φ Finset.univ,
      bernoulliBoolMeasure q (t i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hnot : ¬ ∃ k : κ, φ k = i := by
      rintro ⟨k, rfl⟩
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image_of_mem φ (Finset.mem_univ k))
    dsimp only [t]
    simp only [hnot, ↓reduceDIte]
    exact measure_univ
  rw [h1, one_mul, Finset.prod_image (fun k₁ _ k₂ _ heq ↦ hφ heq)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : ∃ k' : κ, φ k' = φ k := ⟨k, rfl⟩
  have hchoose : hk.choose = k := hφ hk.choose_spec
  dsimp only [t]
  simp only [hk, ↓reduceDIte, hchoose]

lemma measurePreserving_piProdCurry_bool {α : Type*} [MeasurableSpace α]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (ω : (ι₁ × ι₂) → α) (i : ι₁) (j : ι₂) ↦ ω (i, j))
      (Measure.pi fun _ : ι₁ × ι₂ ↦ μ)
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ) := by
  let e : ((ι₁ × ι₂) → α) ≃ᵐ (ι₁ → ι₂ → α) :=
    { toFun := fun ω i j ↦ ω (i, j), invFun := fun ω p ↦ ω p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hsymm : MeasurePreserving e.symm
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ μ)
      (Measure.pi fun _ : ι₁ × ι₂ ↦ μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : ι₁ ↦ Set.univ.pi fun j : ι₂ ↦ s (i, j)) := by
      ext ω
      exact ⟨fun h i _ j _ ↦ h (i, j) (Set.mem_univ _),
        fun h p _ ↦ h p.1 (Set.mem_univ _) p.2 (Set.mem_univ _)⟩
    change (Measure.map e.symm (Measure.pi _)) (Set.univ.pi s) = _
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : ι₁ × ι₂ ↦ μ (s p))).symm
  exact hsymm.symm

lemma isAlphaNLeafSample_of_mp {d₁ d N : ℕ} {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₁ : Measure α} {P₂ : Measure β}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Θ : Ω → (Fin (2 * N) → α) × (Fin (2 * N) → β)}
    (hΘ : MeasurePreserving Θ P
      ((Measure.pi fun _ : Fin (2 * N) ↦ P₁).prod (Measure.pi fun _ : Fin (2 * N) ↦ P₂)))
    {map₁ : α → Matrix (Fin d₁) (Fin d) ℝ} {map₂ : β → Matrix (Fin d) (Fin d) ℝ}
    (hmap₁ : Measurable map₁) (hmap₂ : Measurable map₂) :
    IsAlphaNLeafSample P (P₁.map map₁) (P₂.map map₂)
      (fun i ω ↦ map₁ ((Θ ω).1 i)) (fun i ω ↦ map₂ ((Θ ω).2 i)) := by
  let Q₁ : Measure (Fin (2 * N) → α) := Measure.pi fun _ ↦ P₁
  let Q₂ : Measure (Fin (2 * N) → β) := Measure.pi fun _ ↦ P₂
  have hmp₁ : MeasurePreserving (fun ω ↦ (Θ ω).1) P Q₁ := measurePreserving_fst.comp hΘ
  have hmp₂ : MeasurePreserving (fun ω ↦ (Θ ω).2) P Q₂ := measurePreserving_snd.comp hΘ
  have hF_meas : ∀ i, Measurable fun ω ↦ map₁ ((Θ ω).1 i) :=
    fun i ↦ hmap₁.comp ((measurable_pi_apply i).comp hmp₁.measurable)
  have hG_meas : ∀ i, Measurable fun ω ↦ map₂ ((Θ ω).2 i) :=
    fun i ↦ hmap₂.comp ((measurable_pi_apply i).comp hmp₂.measurable)
  refine
    { F_meas := hF_meas
      G_meas := hG_meas
      F_law := fun i ↦ ⟨(hF_meas i).aemeasurable, by
        have hmi := (measurePreserving_eval (fun _ : Fin (2 * N) ↦ P₁) i).comp hmp₁
        rw [show (fun ω ↦ map₁ ((Θ ω).1 i)) = map₁ ∘ (Function.eval i ∘ fun ω ↦ (Θ ω).1) from
            rfl,
          ← Measure.map_map hmap₁ hmi.measurable, hmi.map_eq]⟩
      G_law := fun i ↦ ⟨(hG_meas i).aemeasurable, by
        have hmi := (measurePreserving_eval (fun _ : Fin (2 * N) ↦ P₂) i).comp hmp₂
        rw [show (fun ω ↦ map₂ ((Θ ω).2 i)) = map₂ ∘ (Function.eval i ∘ fun ω ↦ (Θ ω).2) from
            rfl,
          ← Measure.map_map hmap₂ hmi.measurable, hmi.map_eq]⟩
      F_indep := (iIndepFun_measurePreserving_pullback
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable) hmp₁
        (fun i ↦ measurable_pi_apply i)).comp (fun _ ↦ map₁) (fun _ ↦ hmap₁)
      G_indep := (iIndepFun_measurePreserving_pullback
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable) hmp₂
        (fun i ↦ measurable_pi_apply i)).comp (fun _ ↦ map₂) (fun _ ↦ hmap₂)
      FG_indep := by
        have hind_raw : IndepFun (fun ω ↦ (Θ ω).1) (fun ω ↦ (Θ ω).2) P := by
          rw [indepFun_iff_map_prod_eq_prod_map_map hmp₁.measurable.aemeasurable
            hmp₂.measurable.aemeasurable, hmp₁.map_eq, hmp₂.map_eq]
          exact hΘ.map_eq
        let G₁ : (Fin (2 * N) → α) → Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ :=
          fun f i ↦ map₁ (f i)
        let G₂ : (Fin (2 * N) → β) → Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ :=
          fun g i ↦ map₂ (g i)
        have hG₁ : Measurable G₁ := measurable_pi_iff.mpr fun i ↦ hmap₁.comp (measurable_pi_apply i)
        have hG₂ : Measurable G₂ := measurable_pi_iff.mpr fun i ↦ hmap₂.comp (measurable_pi_apply i)
        exact hind_raw.comp hG₁ hG₂ }

/-- 3-layer (`L = 3`, ReLU hidden layers + linear output) feedforward architecture realizing a
2-level `AlphaNPrecomp` dropout-tree construction. -/
@[expose] noncomputable def reluArch3 (d N_tree N M₀ : ℕ) : FeedforwardArch d where
  L := 3
  hL := by decide
  dims j := match j.1 with
    | 0 => d
    | 1 => N_tree * (2 * N * d)
    | 2 => N_tree * M₀
    | _ => 1
  h_in := rfl
  h_out := rfl
  σ j := match j.1 with
    | 0 => relu
    | 1 => relu
    | _ => id
  hσ j := by
    fin_cases j
    · exact continuous_relu
    · exact continuous_relu
    · exact continuous_id

lemma isReLUArch_reluArch3 (d N_tree N M₀ : ℕ) :
    IsReLUArch (reluArch3 d N_tree N M₀) := fun j ↦ by
  fin_cases j <;> rfl

/-- Flattening equivalence `(Fin N_tree × Fin (2 * N) × Fin d) ≃ Fin (N_tree * (2 * N * d))`
indexing the first hidden layer of `reluArch3`. -/
@[expose] def idxEquiv3 (N_tree N d : ℕ) :
    (Fin N_tree × Fin (2 * N) × Fin d) ≃ Fin (N_tree * (2 * N * d)) :=
  ((Equiv.refl (Fin N_tree)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Flattening equivalence `(Fin N_tree × Fin M₀) ≃ Fin (N_tree * M₀)` indexing the second hidden
layer of `reluArch3`. -/
@[expose] def idxEquiv2 (N_tree M₀ : ℕ) : (Fin N_tree × Fin M₀) ≃ Fin (N_tree * M₀) :=
  finProdFinEquiv

lemma eval_reluArch3_with_filters {d N_tree N M₀ : ℕ}
    (W₁ : Matrix (Fin M₀) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin M₀))
    (α : ℝ) (EF : Fin N_tree → Matrix (Fin M₀) (Fin d) ℝ)
    (EG : Fin N_tree → Matrix (Fin d) (Fin d) ℝ)
    (V₂ : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ)
    (M₀_filt : Matrix (Fin (N_tree * (2 * N * d))) (Fin d) ℝ)
    (M₁_filt : Matrix (Fin (N_tree * M₀)) (Fin (N_tree * (2 * N * d))) ℝ)
    (M₂_filt : Matrix (Fin 1) (Fin (N_tree * M₀)) ℝ)
    (F_arr : Fin N_tree → Fin (2 * N) → Matrix (Fin M₀) (Fin d) ℝ)
    (G_arr : Fin N_tree → Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (H_arr : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ)
    (hF_eq : ∀ u i r c, F_arr u i r c = M₁_filt (idxEquiv2 N_tree M₀ (u, r))
      (idxEquiv3 N_tree N d (u, i, c)))
    (hG_eq : ∀ u i c, G_arr u i c c = M₀_filt (idxEquiv3 N_tree N d (u, i, c)) c)
    (hH_eq : ∀ u r, H_arr u 0 r = M₂_filt 0 (idxEquiv2 N_tree M₀ (u, r))) :
    let arch := reluArch3 d N_tree N M₀
    let W0 : Matrix (Fin (N_tree * (2 * N * d))) (Fin d) ℝ :=
      Matrix.of fun row col ↦
        let p := (idxEquiv3 N_tree N d).symm row
        if col = p.2.2 then (-1 : ℝ) ^ (p.2.1 : ℕ) * α else 0
    let W1 : Matrix (Fin (N_tree * M₀)) (Fin (N_tree * (2 * N * d))) ℝ :=
      Matrix.of fun row col ↦
        let p₂ := (idxEquiv2 N_tree M₀).symm row
        let p₃ := (idxEquiv3 N_tree N d).symm col
        if p₃.1 = p₂.1 then
          (N : ℝ)⁻¹ * (-1 : ℝ) ^ (p₃.2.1 : ℕ) *
            precompV W₁ 0 1 α (EF p₂.1) (EG p₂.1) p₂.2 p₃.2.2
        else 0
    let W2 : Matrix (Fin 1) (Fin (N_tree * M₀)) ℝ :=
      Matrix.of fun row col ↦
        let p₂ := (idxEquiv2 N_tree M₀).symm col
        (N_tree : ℝ)⁻¹ * V₂ p₂.1 row p₂.2
    let W_filt : (j : Fin arch.L) →
        Matrix (Fin (arch.dims j.succ)) (Fin (arch.dims j.castSucc)) ℝ := fun
      | ⟨0, _⟩ => W0 ⊙ M₀_filt
      | ⟨1, _⟩ => W1 ⊙ M₁_filt
      | ⟨2, _⟩ => W2 ⊙ M₂_filt
    let b_w : (j : Fin arch.L) → EuclideanSpace ℝ (Fin (arch.dims j.succ)) := fun
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => WithLp.toLp 2 fun row ↦ b₁.ofLp ((idxEquiv2 N_tree M₀).symm row).2
      | ⟨2, _⟩ => 0
    ∀ x : EuclideanSpace ℝ (Fin d),
      (arch.toNetWith W_filt b_w).eval x =
        ((N_tree : ℝ)⁻¹ • ∑ u : Fin N_tree,
          matVecMul (V₂ u ⊙ H_arr u)
            (alphaNLeafEval relu relu W₁ b₁ 0 1 α N (EF u) (EG u) (F_arr u) (G_arr u) x)).ofLp
          0 := by
  intro arch W0 W1 W2 W_filt b_w x
  let y₀ : EuclideanSpace ℝ (Fin (N_tree * (2 * N * d))) :=
    applyActivation relu (matVecMul (W0 ⊙ M₀_filt) x + 0)
  let y₁ : EuclideanSpace ℝ (Fin (N_tree * M₀)) :=
    applyActivation relu (matVecMul (W1 ⊙ M₁_filt) y₀ +
      WithLp.toLp 2 fun row ↦ b₁.ofLp ((idxEquiv2 N_tree M₀).symm row).2)
  let y₂ : EuclideanSpace ℝ (Fin 1) :=
    applyActivation id (matVecMul (W2 ⊙ M₂_filt) y₁ + 0)
  have hx0 : (arch.toNetWith W_filt b_w).evalPrefix 0 (Nat.zero_le 3) x = x := by
    ext i
    rfl
  have hy₀_eq : (arch.toNetWith W_filt b_w).evalPrefix 1
      (Nat.succ_le_succ (Nat.zero_le 2)) x = y₀ := by
    have hstep : (arch.toNetWith W_filt b_w).evalPrefix 1
        (Nat.succ_le_succ (Nat.zero_le 2)) x =
        (arch.toNetWith W_filt b_w).evalLayer ⟨0, Nat.zero_lt_succ 2⟩
          ((arch.toNetWith W_filt b_w).evalPrefix 0 (Nat.zero_le 3) x) := rfl
    rw [hstep, hx0]
    rfl
  have hy₁_eq : (arch.toNetWith W_filt b_w).evalPrefix 2
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) x = y₁ := by
    have hstep : (arch.toNetWith W_filt b_w).evalPrefix 2
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) x =
        (arch.toNetWith W_filt b_w).evalLayer ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
          ((arch.toNetWith W_filt b_w).evalPrefix 1
            (Nat.succ_le_succ (Nat.zero_le 2)) x) := rfl
    rw [hstep, hy₀_eq]
    rfl
  have hy₂_eq : (arch.toNetWith W_filt b_w).eval x = y₂.ofLp 0 := by
    have hstep : (arch.toNetWith W_filt b_w).eval x =
        ((arch.toNetWith W_filt b_w).evalLayer ⟨2, Nat.lt_succ_self 2⟩
          ((arch.toNetWith W_filt b_w).evalPrefix 2
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))) x)).ofLp
          ⟨0, Nat.zero_lt_one⟩ := rfl
    rw [hstep, hy₁_eq]
    rfl
  have hy₀_coord : ∀ u i c, y₀.ofLp (idxEquiv3 N_tree N d (u, i, c)) =
      (applyActivation relu (((-1 : ℝ) ^ (i : ℕ) * α) •
        matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr u i) x)).ofLp c := by
    intro u i c
    dsimp only [y₀]
    rw [applyActivation_apply, applyActivation_apply, PiLp.add_apply, PiLp.zero_apply, add_zero,
      matVecMul_apply]
    have hsum_single : (∑ col : Fin d,
        ((W0 ⊙ M₀_filt) (idxEquiv3 N_tree N d (u, i, c)) col) * x.ofLp col) =
        (-1 : ℝ) ^ (i : ℕ) * α * G_arr u i c c * x.ofLp c := by
      refine (Finset.sum_eq_single c (fun col _ hne ↦ ?_)
        (fun hc ↦ (hc (Finset.mem_univ c)).elim)).trans ?_
      · simp [W0, hne]
      · simp only [Matrix.hadamard_apply, W0, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte]
        rw [hG_eq u i c]
    have h1G : (matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr u i) x).ofLp c =
        G_arr u i c c * x.ofLp c := by
      rw [matVecMul_apply]
      refine (Finset.sum_eq_single c (fun j _ hj ↦ ?_)
        (fun hc ↦ (hc (Finset.mem_univ c)).elim)).trans ?_
      · simp [Matrix.hadamard_apply, hj.symm]
      · simp [Matrix.hadamard_apply]
    rw [hsum_single, PiLp.smul_apply, smul_eq_mul, h1G]
    congr 1
    ring
  have hy₁_coord : ∀ u r, y₁.ofLp (idxEquiv2 N_tree M₀ (u, r)) =
      (alphaNLeafEval relu relu W₁ b₁ 0 1 α N (EF u) (EG u) (F_arr u) (G_arr u) x).ofLp r := by
    intro u r
    dsimp only [y₁]
    rw [applyActivation_apply, PiLp.add_apply, alphaNLeafEval_def, applyActivation_apply,
      precompZ_def, PiLp.add_apply]
    congr 1
    rw [WithLp.ofLp_toLp]
    simp only [Equiv.symm_apply_apply]
    refine congrArg (· + b₁.ofLp r) ?_
    rw [matVecMul_apply, ← Equiv.sum_comp (idxEquiv3 N_tree N d) _]
    have hprod_sum :
        (∑ p : Fin N_tree × Fin (2 * N) × Fin d,
          (W1 ⊙ M₁_filt) (idxEquiv2 N_tree M₀ (u, r)) (idxEquiv3 N_tree N d p) *
            y₀.ofLp (idxEquiv3 N_tree N d p)) =
        ∑ i : Fin (2 * N), ∑ c : Fin d,
          (N : ℝ)⁻¹ * (-1 : ℝ) ^ (i : ℕ) *
            (precompV W₁ 0 1 α (EF u) (EG u) r c * F_arr u i r c) *
            y₀.ofLp (idxEquiv3 N_tree N d (u, i, c)) := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_eq_single u (fun u' _ hu' ↦ ?_)
        (fun hu ↦ (hu (Finset.mem_univ u)).elim)).trans ?_
      · refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp [W1, hu']
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.hadamard_apply, W1, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          hF_eq u i r c]; ring
    rw [hprod_sum]
    rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, matVecMul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.hadamard_apply, hy₀_coord u i c]
    ring
  rw [hy₂_eq]
  dsimp only [y₂]
  rw [applyActivation_apply, id_eq, PiLp.add_apply, PiLp.zero_apply, add_zero, matVecMul_apply,
    ← Equiv.sum_comp (idxEquiv2 N_tree M₀) _, Fintype.sum_prod_type]
  rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [matVecMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [W2, Matrix.hadamard_apply, Matrix.of_apply, Equiv.symm_apply_apply, hy₁_coord u r,
    hH_eq u r]
  ring

lemma dropconnectNet_evalRandom_eq {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) (w : Fin (netParamDim arch.dims) → ℝ)
    (ω : ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((dropconnectNet arch p hp).evalRandom (w : Fin (dropconnectNet arch p hp).n → ℝ) ω).1 x =
      arch.paramEval x (vecHadamard w (dropconnectFilter arch.dims ω)) := rfl

lemma dropconnectNet_toFunF_expectedFilter_eq {d : ℕ} (arch : FeedforwardArch d)
    (p : unitInterval) (hp : (p : ℝ) < 1) (w : Fin (netParamDim arch.dims) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((dropconnectNet arch p hp).toFunF
        (vecHadamard (w : Fin (dropconnectNet arch p hp).n → ℝ)
          (expectedFilter (dropconnectNet arch p hp)))).1 x =
      arch.paramEval x (vecHadamard w (packNetParams arch.dims
        (fun _ ↦ Matrix.of fun _ _ ↦ 1 - (p : ℝ)) (fun _ ↦ WithLp.toLp 2 1))) := by
  rw [DropoutNet.toFunF_apply, dropconnectNet_Psi]
  change arch.paramEval x (vecHadamard w (expectedFilter (dropconnectNet arch p hp))) = _
  rw [expectedFilter_dropconnect arch p hp]

/-- Filtered base network context built from a shallow ReLU network `P₀` with `R = d + 1`,
`β = (1 - p) / 2`, `Q = 5`, and moment exponent `q`. -/
@[expose] noncomputable def reluCtx {d M₀ : ℕ} (P₀ : ShallowNetwork.Params d M₀)
    (p : unitInterval) (hp : (p : ℝ) < 1) {q : ℝ} (hq : 1 ≤ q) : FilteredBaseNet d where
  net := FeedforwardNet.ofShallowParams relu continuous_relu P₀
  R := (d : ℝ) + 1
  hR := by positivity
  β := (1 - (p : ℝ)) / 2
  hβ_pos := half_pos (sub_pos.mpr hp)
  hβ_lt := by linarith [p.prop.1]
  Q := 5
  hQ := by norm_num
  q := q
  hq := hq

@[simp] theorem reluCtx_Q {d M₀ : ℕ} (P₀ : ShallowNetwork.Params d M₀)
    (p : unitInterval) (hp : (p : ℝ) < 1) {q : ℝ} (hq : 1 ≤ q) :
    (reluCtx P₀ p hp hq).Q = 5 := rfl

lemma ae_binary_of_bernoulliPi_map {ι : Type*} [Fintype ι] {m n : ℕ}
    (q : unitInterval) (f : (ι → Bool) → Matrix (Fin m) (Fin n) ℝ)
    (hf_meas : Measurable f) (hf_bin : ∀ ω r c, f ω r c = 0 ∨ f ω r c = 1) :
    ∀ᵐ A ∂((bernoulliPiMeasure fun _ : ι ↦ q).map f), ∀ r c, A r c = 0 ∨ A r c = 1 := by
  refine (ae_map_iff hf_meas.aemeasurable (by
    rw [show {A : Matrix (Fin m) (Fin n) ℝ | ∀ r c, A r c = 0 ∨ A r c = 1} =
      ⋂ r, ⋂ c, ({A | A r c = 0} ∪ {A | A r c = 1}) by ext; simp]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      ((measurableSet_singleton 0).preimage Matrix.measurable_apply).union
        ((measurableSet_singleton 1).preimage Matrix.measurable_apply))).mpr
    (Eventually.of_forall hf_bin)

lemma bernoulliPi_boolToReal_eq_one_ge {ι : Type*} [Fintype ι]
    (p : unitInterval) (hp : (p : ℝ) < 1) (k : ι) :
    (1 - (p : ℝ)) / 2 ≤
      (bernoulliPiMeasure fun _ : ι ↦ unitInterval.symm p).real {ω | boolToReal (ω k) = 1} := by
  let S : Set (ι → Bool) := {ω | boolToReal (ω k) = 1}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_boolToReal.comp (measurable_pi_apply k))
  have hind : (fun ω : ι → Bool ↦ boolToReal (ω k)) = S.indicator 1 := by
    ext ω
    cases hω : ω k <;> simp [S, hω]
  rw [← integral_indicator_one hS, ← hind, integral_boolToReal_bernoulliPiMeasure]
  change (1 - (p : ℝ)) / 2 ≤ 1 - (p : ℝ)
  linarith [hp.le]

lemma real_map_boolToReal_eq_one_ge {ι : Type*} [Fintype ι] {m n : ℕ}
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (f : (ι → Bool) → Matrix (Fin m) (Fin n) ℝ) (hf_meas : Measurable f)
    (idx : Fin m → Fin n → ι)
    (hf_eq : ∀ ω r c, f ω r c = boolToReal (ω (idx r c))) (r : Fin m) (c : Fin n) :
    (1 - (p : ℝ)) / 2 ≤ ((bernoulliPiMeasure fun _ : ι ↦ unitInterval.symm p).map f).real
      {A | A r c = 1} := by
  have hS : MeasurableSet {A : Matrix (Fin m) (Fin n) ℝ | A r c = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage Matrix.measurable_apply
  have hpre : f ⁻¹' {A : Matrix (Fin m) (Fin n) ℝ | A r c = 1} =
      {ω : ι → Bool | boolToReal (ω (idx r c)) = 1} := by
    ext ω
    simp [hf_eq]
  rw [measureReal_def, Measure.map_apply hf_meas hS, ← measureReal_def, hpre]
  exact bernoulliPi_boolToReal_eq_one_ge p hp (idx r c)

lemma matExpect_map_boolToReal {ι : Type*} [Fintype ι] {m n : ℕ}
    (p : unitInterval) (f : (ι → Bool) → Matrix (Fin m) (Fin n) ℝ) (hf_meas : Measurable f)
    (idx : Fin m → Fin n → ι)
    (hf_eq : ∀ ω r c, f ω r c = boolToReal (ω (idx r c))) (r : Fin m) (c : Fin n) :
    matExpect ((bernoulliPiMeasure fun _ : ι ↦ unitInterval.symm p).map f) r c =
      1 - (p : ℝ) := by
  rw [matExpect_apply]
  change ∫ A, A r c ∂((bernoulliPiMeasure fun _ : ι ↦ unitInterval.symm p).map f) = _
  rw [integral_map hf_meas.aemeasurable Matrix.measurable_apply.aestronglyMeasurable]
  simp_rw [hf_eq]
  exact (integral_boolToReal_bernoulliPiMeasure _ (idx r c)).trans rfl

lemma trivialTree_root_mem_leaves {d : ℕ} (ctx : FilteredBaseNet d) :
    (trivialTree ctx).root ∈ (trivialTree ctx).leaves := by
  rw [(trivialTree ctx).mem_leaves, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [(trivialTree ctx).mem_children] at hu
  exact hu.1

lemma one_lt_trivialTree_level_root {d : ℕ} (ctx : FilteredBaseNet d)
    (hL2 : ctx.net.L = 2) : 1 < (trivialTree ctx).level (trivialTree ctx).root := by
  rw [(trivialTree ctx).level_root, hL2]
  decide

/-- Map converting an `m × n` Boolean matrix into a `{0, 1}`-valued real matrix via `boolToReal`. -/
@[expose] noncomputable def bernoulliMatF (m n : ℕ) (ω : Fin m × Fin n → Bool) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ boolToReal (ω (r, c))

@[simp] theorem bernoulliMatF_apply (m n : ℕ) (ω : Fin m × Fin n → Bool)
    (r : Fin m) (c : Fin n) :
    bernoulliMatF m n ω r c = boolToReal (ω (r, c)) := rfl

lemma measurable_bernoulliMatF (m n : ℕ) : Measurable (bernoulliMatF m n) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
    measurable_boolToReal.comp (measurable_pi_apply (r, c))

lemma bernoulliMatF_bin (m n : ℕ) (ω : Fin m × Fin n → Bool) (r : Fin m) (c : Fin n) :
    bernoulliMatF m n ω r c = 0 ∨ bernoulliMatF m n ω r c = 1 :=
  boolToReal_zero_or_one (ω (r, c))

/-- 2-level dropout-tree obtained by attaching `N_tree` i.i.d. Bernoulli(`1 - p`) children to the
root of `trivialTree ctx`. -/
noncomputable abbrev attachBerTrivialTree {d : ℕ} (ctx : FilteredBaseNet d)
    (hL2 : ctx.net.L = 2) (N_tree : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1)
    (hβ : ctx.β ≤ (1 - (p : ℝ)) / 2) : DropoutTree ctx :=
  attachChildren (trivialTree ctx) (trivialTree ctx).root
    (trivialTree_root_mem_leaves ctx) (one_lt_trivialTree_level_root ctx hL2) N_tree
    (Fin (ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).succ) ×
      Fin (ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).castSucc) → Bool)
    (bernoulliPiMeasure fun _ ↦ unitInterval.symm p)
    (bernoulliMatF _ _) (measurable_bernoulliMatF _ _) (bernoulliMatF_bin _ _)
    (fun r c ↦ hβ.trans (bernoulliPi_boolToReal_eq_one_ge p hp (r, c)))

section AttachBerTree

variable {d : ℕ} {ctx : FilteredBaseNet d} (hL2 : ctx.net.L = 2) (N_tree : ℕ)
  (p : unitInterval) (hp : (p : ℝ) < 1) (hβ : ctx.β ≤ (1 - (p : ℝ)) / 2)

local notation "Γt" => attachBerTrivialTree ctx hL2 N_tree p hp hβ

lemma attachBerTrivialTree_not_leaf_root (hN_pos : 0 < N_tree) :
    (Γt).root ∉ (Γt).leaves := by
  intro hm
  have hm' := ((Γt).mem_leaves.mp hm).symm
  have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
  rw [hroot] at hm'
  have h_eq : Finset.univ.map (Function.Embedding.inr :
      Fin N_tree ↪ (trivialTree ctx).V ⊕ Fin N_tree) = ∅ :=
    attachChildren_children_inl_eq.symm.trans hm'.symm
  exact Finset.notMem_empty _
    (h_eq ▸ Finset.mem_map_of_mem _ (Finset.mem_univ (⟨0, hN_pos⟩ : Fin N_tree)))

lemma attachBerTrivialTree_child_mem (u : Fin N_tree) :
    (Sum.inr u : (Γt).V) ∈ (Γt).children (Γt).root := by
  have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
  rw [hroot, attachChildren_children_inl_eq]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ u)

lemma attachBerTrivialTree_isFull (hN_pos : 0 < N_tree) : (Γt).IsFull := by
  have hnot := attachBerTrivialTree_not_leaf_root hL2 N_tree p hp hβ hN_pos
  intro v hv
  rcases v with u_inl | u
  · have h_eq : u_inl = (trivialTree ctx).root := trivialTree_V_eq_root ctx u_inl
    have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
    rw [h_eq, ← hroot] at hv
    exact False.elim (hnot hv)
  · exact (attachChildren_level_inr (Γ := trivialTree ctx) u).trans
      (by rw [(trivialTree ctx).level_root, hL2])

lemma attachBerTrivialTree_child_leaf :
    ∀ v : (Γt).V, v ∈ (Γt).children (Γt).root → v ∈ (Γt).leaves := by
  intro v hv
  have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
  have hv' : v ∈ (Γt).children (Sum.inl (trivialTree ctx).root) := hroot ▸ hv
  rw [attachChildren_children_inl_eq] at hv'
  rcases Finset.mem_map.mp hv' with ⟨u, _, rfl⟩
  exact (Γt).mem_leaves.mpr (attachChildren_children_inr u)

/-- Equivalence between `Fin N_tree` and the leaf set of `attachBerTrivialTree`. -/
@[expose] def attachBerTrivialTreeLeafEquiv (hN_pos : 0 < N_tree) :
    Fin N_tree ≃ (Γt).leaves where
  toFun u := ⟨Sum.inr u, (Γt).mem_leaves.mpr (attachChildren_children_inr u)⟩
  invFun
    | ⟨Sum.inl u_inl, h⟩ =>
        False.elim (attachBerTrivialTree_not_leaf_root hL2 N_tree p hp hβ hN_pos (by
          have h_eq : u_inl = (trivialTree ctx).root := trivialTree_V_eq_root ctx u_inl
          have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
          rw [hroot, ← h_eq]
          exact h))
    | ⟨Sum.inr u, _⟩ => u
  left_inv _ := rfl
  right_inv
    | ⟨Sum.inl u_inl, h⟩ =>
        False.elim (attachBerTrivialTree_not_leaf_root hL2 N_tree p hp hβ hN_pos (by
          have h_eq : u_inl = (trivialTree ctx).root := trivialTree_V_eq_root ctx u_inl
          have hroot : (Γt).root = Sum.inl (trivialTree ctx).root := attachChildren_root
          rw [hroot, ← h_eq]
          exact h))
    | ⟨Sum.inr _, _⟩ => rfl

lemma attachBerTrivialTree_F_root_apply {m_out n_out : ℕ}
    (hm : ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).succ = m_out)
    (hn : ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).castSucc = n_out)
    (u : Fin N_tree)
    (h' : (Γt).graph.Adj (Sum.inr u) (Γt).root ∧
      (Γt).graph.dist (Γt).root (Γt).root + 1 = (Γt).graph.dist (Sum.inr u) (Γt).root)
    (ω_Γ : (Γt).Ω) (r₀ : Fin m_out) (c₀ : Fin n_out)
    {h_root_succ : ctx.net.dims ((Γt).nodeLayerFin (Γt).root).succ = m_out}
    {h_root_cast : ctx.net.dims ((Γt).nodeLayerFin (Γt).root).castSucc = n_out} :
    (Γt).F (Γt).root (Sum.inr u) h' ω_Γ
        (Fin.cast h_root_succ.symm r₀) (Fin.cast h_root_cast.symm c₀) =
      boolToReal (ω_Γ.2 u (Fin.cast hm.symm r₀, Fin.cast hn.symm c₀)) := by
  change bernoulliMatF _ _ (ω_Γ.2 u) _ _ = _
  simp only [bernoulliMatF, Matrix.of_apply]
  exact congrArg (fun q ↦ boolToReal (ω_Γ.2 u q)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))

lemma attachBerTrivialTree_expF_root {m_out n_out : ℕ}
    (hm : ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).succ = m_out)
    (hn : ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).castSucc = n_out)
    (u : Fin N_tree)
    (h' : (Γt).graph.Adj (Sum.inr u) (Γt).root ∧
      (Γt).graph.dist (Γt).root (Γt).root + 1 = (Γt).graph.dist (Sum.inr u) (Γt).root)
    (r₀ : Fin m_out) (c₀ : Fin n_out)
    {h_root_succ : ctx.net.dims ((Γt).nodeLayerFin (Γt).root).succ = m_out}
    {h_root_cast : ctx.net.dims ((Γt).nodeLayerFin (Γt).root).castSucc = n_out} :
    expF (Γt) (Γt).root (Sum.inr u) h'
        (Fin.cast h_root_succ.symm r₀) (Fin.cast h_root_cast.symm c₀) = 1 - (p : ℝ) := by
  let P_tree := bernoulliPiMeasure fun _ :
    Fin (ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).succ) ×
      Fin (ctx.net.dims ((trivialTree ctx).nodeLayerFin (trivialTree ctx).root).castSucc) ↦
    unitInterval.symm p
  have hmp_u : MeasurePreserving (fun ω_Γ : (Γt).Ω ↦ ω_Γ.2 u) (Γt).P P_tree :=
    (measurePreserving_eval (fun _ : Fin N_tree ↦ P_tree) u).comp measurePreserving_snd
  have hm_b : Measurable (fun ω : Fin _ × Fin _ → Bool ↦
      boolToReal (ω (Fin.cast hm.symm r₀, Fin.cast hn.symm c₀))) :=
    measurable_boolToReal.comp (measurable_pi_apply _)
  rw [show expF (Γt) (Γt).root (Sum.inr u) h' (Fin.cast h_root_succ.symm r₀)
      (Fin.cast h_root_cast.symm c₀) =
      ∫ ω_Γ : (Γt).Ω, boolToReal (ω_Γ.2 u (Fin.cast hm.symm r₀, Fin.cast hn.symm c₀)) ∂(Γt).P
    from integral_congr_ae (Eventually.of_forall fun ω_Γ ↦
      attachBerTrivialTree_F_root_apply hL2 N_tree p hp hβ hm hn u h' ω_Γ r₀ c₀
        (h_root_succ := h_root_succ) (h_root_cast := h_root_cast))]
  rw [← integral_map hmp_u.measurable.aemeasurable hm_b.aestronglyMeasurable, hmp_u.map_eq]
  exact (integral_boolToReal_bernoulliPiMeasure _ _).trans rfl

end AttachBerTree

/-- Layer index `0` in `reluArch3 d N_tree N M₀`. -/
@[expose] def reluArch3_a0 {d N_tree N M₀ : ℕ} : Fin (reluArch3 d N_tree N M₀).L :=
  ⟨0, Nat.zero_lt_succ 2⟩

/-- Layer index `1` in `reluArch3 d N_tree N M₀`. -/
@[expose] def reluArch3_a1 {d N_tree N M₀ : ℕ} : Fin (reluArch3 d N_tree N M₀).L :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩

/-- Layer index `2` (output layer) in `reluArch3 d N_tree N M₀`. -/
@[expose] def reluArch3_a2 {d N_tree N M₀ : ℕ} : Fin (reluArch3 d N_tree N M₀).L :=
  ⟨2, Nat.lt_succ_self 2⟩

lemma reluArch3_dim2_succ {d N_tree N M₀ : ℕ} :
    (reluArch3 d N_tree N M₀).dims reluArch3_a2.succ = 1 := rfl

lemma measurePreserving_dropconnectToTreeProj {d N_tree N M₀ m_triv n_triv : ℕ}
    (hm : m_triv = 1) (hn : n_triv = M₀) (p : unitInterval) :
    MeasurePreserving
      (fun (ω : ((j : Fin (reluArch3 d N_tree N M₀).L) ×
          Fin ((reluArch3 d N_tree N M₀).dims j.succ) ×
          Fin ((reluArch3 d N_tree N M₀).dims j.castSucc)) → Bool) ↦
        ((PUnit.unit : PUnit), fun (u : Fin N_tree) (rc : Fin m_triv × Fin n_triv) ↦
          ω ⟨reluArch3_a2, Fin.cast hm rc.1, idxEquiv2 N_tree M₀ (u, Fin.cast hn rc.2)⟩))
      (dropconnectMeasure (reluArch3 d N_tree N M₀) p)
      ((Measure.dirac PUnit.unit).prod (Measure.pi fun _ : Fin N_tree ↦
        bernoulliPiMeasure fun _ : Fin m_triv × Fin n_triv ↦ unitInterval.symm p)) := by
  let arch := reluArch3 d N_tree N M₀
  let p_symm : unitInterval := unitInterval.symm p
  let P_tree : Measure (Fin m_triv × Fin n_triv → Bool) := bernoulliPiMeasure fun _ ↦ p_symm
  let φ_Γ : Fin N_tree × (Fin m_triv × Fin n_triv) →
      ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) :=
    fun ⟨u, r, c⟩ ↦ ⟨reluArch3_a2, Fin.cast hm r, idxEquiv2 N_tree M₀ (u, Fin.cast hn c)⟩
  have hφ_Γ_inj : Function.Injective φ_Γ := by
    rintro ⟨u₁, r₁, c₁⟩ ⟨u₂, r₂, c₂⟩ heq
    simp only [φ_Γ, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
    have hr : r₁ = r₂ := Fin.cast_injective hm (congrArg Prod.fst heq)
    have hpair := (idxEquiv2 N_tree M₀).injective (congrArg Prod.snd heq)
    have hu : u₁ = u₂ := congrArg Prod.fst hpair
    have hc : c₁ = c₂ := Fin.cast_injective hn (congrArg Prod.snd hpair)
    subst hr hc hu
    rfl
  have hmp1 := measurePreserving_pi_precomp_inj p_symm hφ_Γ_inj
  have hmp2 := measurePreserving_piProdCurry_bool (bernoulliBoolMeasure p_symm)
    (ι₁ := Fin N_tree) (ι₂ := Fin m_triv × Fin n_triv)
  let constUnit : (Fin N_tree → (Fin m_triv × Fin n_triv → Bool)) →
      PUnit × (Fin N_tree → (Fin m_triv × Fin n_triv → Bool)) :=
    fun y ↦ (PUnit.unit, y)
  have hconst_mp : MeasurePreserving constUnit
      (Measure.pi fun _ : Fin N_tree ↦ P_tree)
      ((Measure.dirac PUnit.unit).prod (Measure.pi fun _ : Fin N_tree ↦ P_tree)) := by
    refine ⟨measurable_const.prodMk measurable_id, ?_⟩
    change (Measure.pi fun _ : Fin N_tree ↦ P_tree).map (Prod.mk PUnit.unit) =
      (Measure.dirac PUnit.unit).prod (Measure.pi fun _ : Fin N_tree ↦ P_tree)
    rw [← Measure.dirac_prod]
  exact hconst_mp.comp (hmp2.comp hmp1)

lemma isAlphaNLeafSample_dropconnect {d N_tree N M₀ m₁ : ℕ}
    (hm₁ : m₁ = M₀) (p : unitInterval) (u : Fin N_tree) :
    let arch := reluArch3 d N_tree N M₀
    let map_μ : (Fin m₁ × Fin d → Bool) → Matrix (Fin m₁) (Fin d) ℝ := bernoulliMatF m₁ d
    let map_ν : (Fin d → Bool) → Matrix (Fin d) (Fin d) ℝ :=
      fun b ↦ Matrix.of fun _ c ↦ boolToReal (b c)
    let P_μ := bernoulliPiMeasure fun _ : Fin m₁ × Fin d ↦ unitInterval.symm p
    let P_ν := bernoulliPiMeasure fun _ : Fin d ↦ unitInterval.symm p
    IsAlphaNLeafSample (dropconnectMeasure arch p) (P_μ.map map_μ) (P_ν.map map_ν)
      (fun i ω ↦ map_μ (fun rc ↦ ω ⟨reluArch3_a1,
        idxEquiv2 N_tree M₀ (u, Fin.cast hm₁ rc.1), idxEquiv3 N_tree N d (u, i, rc.2)⟩))
      (fun i ω ↦ map_ν (fun c ↦ ω ⟨reluArch3_a0, idxEquiv3 N_tree N d (u, i, c), c⟩)) := by
  intro arch map_μ map_ν P_μ P_ν
  let p_symm : unitInterval := unitInterval.symm p
  have hmap_μ : Measurable map_μ := measurable_bernoulliMatF m₁ d
  have hmap_ν : Measurable map_ν :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun c ↦
      measurable_boolToReal.comp (measurable_pi_apply c)
  let κ₁ := Fin (2 * N) × (Fin m₁ × Fin d)
  let κ₂ := Fin (2 * N) × Fin d
  let φ_leaf : κ₁ ⊕ κ₂ →
      ((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) := fun
    | Sum.inl (i, r, c) =>
        ⟨reluArch3_a1, idxEquiv2 N_tree M₀ (u, Fin.cast hm₁ r), idxEquiv3 N_tree N d (u, i, c)⟩
    | Sum.inr (i, c) =>
        ⟨reluArch3_a0, idxEquiv3 N_tree N d (u, i, c), c⟩
  have hφ_inj : Function.Injective φ_leaf := by
    rintro (⟨i₁, r₁, c₁⟩ | ⟨i₁, c₁⟩) (⟨i₂, r₂, c₂⟩ | ⟨i₂, c₂⟩) heq
    · simp only [φ_leaf, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      have h1 := (idxEquiv2 N_tree M₀).injective (congrArg Prod.fst heq)
      have h2 := (idxEquiv3 N_tree N d).injective (congrArg Prod.snd heq)
      have hr : r₁ = r₂ := Fin.cast_injective hm₁ (congrArg Prod.snd h1)
      have hi : i₁ = i₂ := congrArg (fun x ↦ x.2.1) h2
      have hc : c₁ = c₂ := congrArg (fun x ↦ x.2.2) h2
      rw [hi, hr, hc]
    · have hval : (1 : ℕ) = 0 := congrArg Fin.val (Sigma.mk.inj_iff.mp heq).1
      omega
    · have hval : (0 : ℕ) = 1 := congrArg Fin.val (Sigma.mk.inj_iff.mp heq).1
      omega
    · simp only [φ_leaf, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
      have h2 := (idxEquiv3 N_tree N d).injective (congrArg Prod.fst heq)
      have hi : i₁ = i₂ := congrArg (fun x ↦ x.2.1) h2
      have hc : c₁ = c₂ := congrArg Prod.snd heq
      rw [hi, hc]
  let mp_sub := measurePreserving_pi_precomp_inj p_symm hφ_inj
  let mp_sum := measurePreserving_sumPiEquivProdPi (fun _ : κ₁ ⊕ κ₂ ↦ bernoulliBoolMeasure p_symm)
  let mp_curry₁ := measurePreserving_piProdCurry_bool (bernoulliBoolMeasure p_symm)
    (ι₁ := Fin (2 * N)) (ι₂ := Fin m₁ × Fin d)
  let mp_curry₂ := measurePreserving_piProdCurry_bool (bernoulliBoolMeasure p_symm)
    (ι₁ := Fin (2 * N)) (ι₂ := Fin d)
  let Θ : (((j : Fin arch.L) × Fin (arch.dims j.succ) × Fin (arch.dims j.castSucc)) → Bool) →
      (Fin (2 * N) → (Fin m₁ × Fin d → Bool)) × (Fin (2 * N) → (Fin d → Bool)) :=
    fun ω ↦ (fun i rc ↦ ω (φ_leaf (Sum.inl (i, rc))), fun i c ↦ ω (φ_leaf (Sum.inr (i, c))))
  have hΘ : MeasurePreserving Θ (dropconnectMeasure arch p)
      ((Measure.pi fun _ : Fin (2 * N) ↦ P_μ).prod (Measure.pi fun _ : Fin (2 * N) ↦ P_ν)) :=
    (mp_curry₁.prod mp_curry₂).comp (mp_sum.comp mp_sub)
  exact isAlphaNLeafSample_of_mp hΘ hmap_μ hmap_ν

end RealizationHelpers

end Papers.arxiv_2012_10351
