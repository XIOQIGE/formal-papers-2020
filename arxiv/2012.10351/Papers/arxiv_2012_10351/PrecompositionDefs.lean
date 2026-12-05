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

public import Papers.arxiv_2012_10351.DropoutTreeDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Precompositions, Repaired Directional Derivatives, and $(\alpha, N)$-Layers

Formalization of the definitions, directional-derivative Calculus lemmas, and introductory examples
of Section 4.4 of *Universal Approximation in Dropout Neural Networks* (`arXiv:2012.10351v1`),
under standard Lean axioms:

* First-layer shortcuts `firstLayerIdx`, `firstLayerDim`, `firstLayerW`, `firstLayerB`,
  `firstLayerAct`, and `psiOne`, bridged to `FeedforwardNet.evalPrefix`.
* Full-tree leaf input embeddings `xiToInp`, recursive precomposed vertex evaluations
  `phiPrecompVertex` and `phiPrecompDetVertex`, induced root networks `nnGammaXi` and
  `nnGammaXiAvgFilt`, and the natural deterministic precomposition (`naturalPrecomp`,
  `nnGammaXiAvgFilt_naturalPrecomp`).
* Repaired one-sided derivatives at `0` via `HasDerivWithinAt` on `Set.Iic 0` and `Set.Ici 0`,
  their right-limit characterizations, the piecewise linear directional map `dirLinear`, small-step
  approximation `exists_abs_sub_dirLinear_le` and linear growth bound `exists_abs_act_le_two_mul`,
  and the zeroth-layer `id` and `relu` examples.
* Entrywise expectation `matExpect`, rescaled leaf weights `precompV`, pre-activation sum
  `precompZ`, stochastic and expectation-replaced leaf evaluations `alphaNLeafEval` and
  `alphaNLeafAvgFilt`, and mutually independent $(\alpha, N)$-precomposition sample bundles
  `IsAlphaNLeafSample` and `AlphaNPrecomp`.

## Main declarations

* `psiOne`, `xiToInp`, `phiPrecompVertex`, `phiPrecompDetVertex`, `nnGammaXi`,
  `nnGammaXiAvgFilt`, `naturalPrecomp`, `nnGammaXiAvgFilt_naturalPrecomp`
* `dirLinear`, `dirLinear_sub_neg`, `exists_abs_sub_dirLinear_le`, `exists_abs_act_le_two_mul`,
  `example_zeroth_layer_id`, `example_zeroth_layer_relu`
* `matExpect`, `precompV`, `precompZ`, `alphaNLeafEval`, `alphaNLeafAvgFilt`,
  `IsAlphaNLeafSample`, `AlphaNPrecomp`

## Source correspondence

* `UADNNs.tex` (`arXiv:2012.10351v1`):
  - Sec. 4.4 (`956–998`): `Precomposition`, `eqn:Seed_of_the_recursion`,
    `eqn:Recursion_inducing_a_NN_of_a_full_dropout_tree_and_a_precomposition`, natural
    precomposition example (`996–998`).
  - Sec. 4.4.1 (`1004–1065`): `eqn:Directional_derivative` (repaired left derivative),
    `eqn:Condition_on_the_directional_derivative`, zeroth-layer examples (`1031–1038`),
    `eqn:precomposition_associated_with_a_set_of_distributions`,
    `eqn:Definition_Vlrc_and_alr_component_wise`.

## Formalization notes

* Eq. (34) (`UADNNs.tex:1007`) omits the minus sign in the denominator of $\sigma_-$. We
  use the standard left derivative `HasDerivWithinAt σ₀ σ_minus (Set.Iic 0) 0`
  ($\lim_{\alpha \downarrow 0} (\sigma_0(-\alpha) - \sigma_0(0)) / (-\alpha)$); see
  `ErrataWitnesses.lean` and `README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

/-! ### First-Layer Shortcuts on `FilteredBaseNet` -/

section FirstLayer

variable {d : ℕ}

/-- Layer index `0 : Fin ctx.net.L` corresponding to the first layer `(W^{(1)}, b^{(1)}, σ_1)`. -/
abbrev firstLayerIdx (ctx : FilteredBaseNet d) : Fin ctx.net.L :=
  ⟨0, ctx.net.hL⟩

@[simp]
theorem firstLayerIdx_val (ctx : FilteredBaseNet d) : (firstLayerIdx ctx).1 = 0 := by rfl

/-- First hidden dimension `d_1 = ctx.net.dims 1`. -/
abbrev firstLayerDim (ctx : FilteredBaseNet d) : ℕ :=
  ctx.net.dims (firstLayerIdx ctx).succ

theorem firstLayerDim_def (ctx : FilteredBaseNet d) :
    firstLayerDim ctx = ctx.net.dims (firstLayerIdx ctx).succ := by rfl

private lemma norm_castMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) :
    ‖castMatrix hm hn A‖ = ‖A‖ := by
  subst hm hn
  simp

theorem firstLayer_in_eq (ctx : FilteredBaseNet d) :
    ctx.net.dims (firstLayerIdx ctx).castSucc = d :=
  ctx.net.h_in

/-- First-layer weight matrix `W^{(1)} ∈ ℝ^{d_1 × d}` cast along `ctx.net.h_in : dims 0 = d`. -/
def firstLayerW (ctx : FilteredBaseNet d) : Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ :=
  castMatrix rfl (firstLayer_in_eq ctx) (ctx.net.W (firstLayerIdx ctx))

theorem firstLayerW_def (ctx : FilteredBaseNet d) :
    firstLayerW ctx = castMatrix rfl (firstLayer_in_eq ctx) (ctx.net.W (firstLayerIdx ctx)) := by
  rfl

@[simp]
theorem firstLayerW_apply (ctx : FilteredBaseNet d) (r : Fin (firstLayerDim ctx)) (c : Fin d) :
    firstLayerW ctx r c =
      ctx.net.W (firstLayerIdx ctx) r (Fin.cast (firstLayer_in_eq ctx).symm c) := by
  rw [firstLayerW_def, castMatrix_apply]
  rfl

@[simp]
theorem norm_firstLayerW (ctx : FilteredBaseNet d) :
    ‖firstLayerW ctx‖ = ‖ctx.net.W (firstLayerIdx ctx)‖ := by
  rw [firstLayerW_def, norm_castMatrix]

/-- First-layer bias vector `b^{(1)} ∈ ℝ^{d_1}`. -/
noncomputable def firstLayerB (ctx : FilteredBaseNet d) :
    EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
  ctx.net.b (firstLayerIdx ctx)

theorem firstLayerB_def (ctx : FilteredBaseNet d) :
    firstLayerB ctx = ctx.net.b (firstLayerIdx ctx) := by rfl

/-- First-layer activation function `σ_1 : ℝ → ℝ`. -/
def firstLayerAct (ctx : FilteredBaseNet d) : ℝ → ℝ :=
  ctx.net.σ (firstLayerIdx ctx)

theorem firstLayerAct_def (ctx : FilteredBaseNet d) :
    firstLayerAct ctx = ctx.net.σ (firstLayerIdx ctx) := by rfl

theorem continuous_firstLayerAct (ctx : FilteredBaseNet d) : Continuous (firstLayerAct ctx) := by
  rw [firstLayerAct_def]
  exact ctx.net.hσ (firstLayerIdx ctx)

/-- Evaluation `Ψ_1(x; (W^{(1)}, b^{(1)})) = σ_1(W^{(1)} x + b^{(1)})` of the first base layer. -/
noncomputable def psiOne (ctx : FilteredBaseNet d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
  applyActivation (firstLayerAct ctx) (matVecMul (firstLayerW ctx) x + firstLayerB ctx)

theorem psiOne_def (ctx : FilteredBaseNet d) (x : EuclideanSpace ℝ (Fin d)) :
    psiOne ctx x =
      applyActivation (firstLayerAct ctx) (matVecMul (firstLayerW ctx) x + firstLayerB ctx) := by
  rfl

/-- `psiOne ctx x` agrees identically with `ctx.net.evalPrefix 1 ctx.net.hL x`. -/
theorem psiOne_eq_evalPrefix (ctx : FilteredBaseNet d) (x : EuclideanSpace ℝ (Fin d)) :
    psiOne ctx x = ctx.net.evalPrefix 1 ctx.net.hL x := by
  rw [psiOne_def, FeedforwardNet.evalPrefix_succ, FeedforwardNet.evalLayer_def,
    firstLayerAct_def, firstLayerB_def]
  congr 2
  ext r
  simp only [matVecMul_apply, firstLayerW_apply, FeedforwardNet.evalPrefix_zero]
  exact Finset.sum_bij (fun c _ ↦ Fin.cast (firstLayer_in_eq ctx).symm c)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
    (fun c _ ↦ ⟨Fin.cast (firstLayer_in_eq ctx) c, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

theorem continuous_psiOne (ctx : FilteredBaseNet d) : Continuous (psiOne ctx) := by
  rw [show psiOne ctx = fun x ↦
      applyActivation (firstLayerAct ctx) (matVecMul (firstLayerW ctx) x + firstLayerB ctx) from
    funext fun x ↦ psiOne_def ctx x]
  exact (continuous_applyActivation (continuous_firstLayerAct ctx) _).comp
    ((continuous_matVecMul _).add continuous_const)

end FirstLayer

/-! ### Full-Tree Precompositions and Induced Networks -/

section Precomposition

variable {d : ℕ} {ctx : FilteredBaseNet d}

/-- Equality `(firstLayerIdx ctx).succ = Γ.levelFin ℓ.1` for any leaf `ℓ` of a full tree `Γ`. -/
theorem leafLevelFin_eq {Γ : DropoutTree ctx} (hfull : Γ.IsFull) (ℓ : Γ.leaves) :
    (firstLayerIdx ctx).succ = Γ.levelFin ℓ.1 := by
  ext
  change 1 = Γ.level ℓ.1
  exact (Γ.isFull_iff.mp hfull ℓ.1 ℓ.2).symm

/-- Embed leaf outputs `g : Γ.leaves → ℝ^{d_1}` into `Inp Γ` along `leafLevelFin_eq hfull`. -/
noncomputable def xiToInp {Γ : DropoutTree ctx} (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx))) : Inp Γ :=
  fun ℓ ↦ castDimVec (leafLevelFin_eq hfull ℓ) (g ℓ)

@[simp]
theorem xiToInp_apply {Γ : DropoutTree ctx} (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx))) (ℓ : Γ.leaves) :
    xiToInp hfull g ℓ = castDimVec (leafLevelFin_eq hfull ℓ) (g ℓ) := by rfl

theorem norm_xiToInp_apply {Γ : DropoutTree ctx} (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx))) (ℓ : Γ.leaves) :
    ‖xiToInp hfull g ℓ‖ = ‖g ℓ‖ := by
  rw [xiToInp_apply, norm_castEuclid]

theorem dist_xiToInp_le_iff {Γ : DropoutTree ctx} (hfull : Γ.IsFull)
    {g₁ g₂ : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx))} {r : ℝ} (hr : 0 ≤ r) :
    dist (xiToInp hfull g₁) (xiToInp hfull g₂) ≤ r ↔
      ∀ ℓ : Γ.leaves, dist (g₁ ℓ) (g₂ ℓ) ≤ r := by
  rw [dist_inp_le_iff hr]
  refine forall_congr' fun ℓ ↦ ?_
  rw [xiToInp_apply, xiToInp_apply, dist_castEuclid]

theorem continuous_xiToInp {Γ : DropoutTree ctx} (hfull : Γ.IsFull) :
    Continuous (xiToInp hfull) := by
  simp_rw [show (xiToInp hfull :
      (Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx))) → Inp Γ) =
      fun g ℓ ↦ castDimVec (leafLevelFin_eq hfull ℓ) (g ℓ) from funext fun g ↦ funext fun ℓ ↦
        xiToInp_apply hfull g ℓ]
  exact continuous_pi fun ℓ ↦
    (continuous_castDimVec (leafLevelFin_eq hfull ℓ)).comp (continuous_apply ℓ)

/-- Embedding the constant leaf assignment `fun _ ↦ psiOne ctx x` into `Inp Γ` yields
`inGamma Γ x`. -/
theorem xiToInp_psiOne_eq_inGamma {Γ : DropoutTree ctx} (hfull : Γ.IsFull)
    (x : EuclideanSpace ℝ (Fin d)) :
    xiToInp hfull (fun _ ↦ psiOne ctx x) = inGamma Γ x := by
  ext ℓ i
  rw [xiToInp_apply, psiOne_eq_evalPrefix]
  change (castDimVec (leafLevelFin_eq hfull ℓ) (ctx.net.evalPrefix 1 ctx.net.hL x)).ofLp i =
    (ctx.net.evalPrefix (Γ.level ℓ.1) (Γ.level_le ℓ.1) x).ofLp i
  have h1 : 1 = Γ.level ℓ.1 := (Γ.isFull_iff.mp hfull ℓ.1 ℓ.2).symm
  exact congrArg (fun v ↦ v.ofLp i) (castEuclid_evalPrefix ctx.net.hL (Γ.level_le ℓ.1) h1 x)

/-- Recursive vertex evaluation `Φ^v_{Γ, g}` of a full dropout-tree `Γ` precomposed with leaf maps
`g : Γ.leaves → ℝ^d → ℝ^{d_1}`. -/
noncomputable def phiPrecompVertex (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (v : Γ.V) (ω : Γ.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin v))) :=
  if hv : v ∈ Γ.leaves then
    castDimVec (leafLevelFin_eq hfull ⟨v, hv⟩) (g ⟨v, hv⟩ x)
  else
    let j := Γ.nodeLayerFin v
    let avg : EuclideanSpace ℝ (Fin (ctx.net.dims j.succ)) :=
      ((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
        matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
            Γ.F v u.1 (Γ.mem_children.mp u.2) ω)
          (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
            (phiPrecompVertex Γ hfull g u.1 ω x))
    castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ j) (avg + ctx.net.b j))
termination_by Γ.level v
decreasing_by exact Γ.level_lt_of_mem_children u.2

/-- Recursive deterministic vertex evaluation `Φ^v_{Γ_det, g}` replacing each `F^e` with `expF`. -/
noncomputable def phiPrecompDetVertex (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (v : Γ.V) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.levelFin v))) :=
  if hv : v ∈ Γ.leaves then
    castDimVec (leafLevelFin_eq hfull ⟨v, hv⟩) (g ⟨v, hv⟩ x)
  else
    let j := Γ.nodeLayerFin v
    let avg : EuclideanSpace ℝ (Fin (ctx.net.dims j.succ)) :=
      ((Γ.children v).card : ℝ)⁻¹ • ∑ u ∈ (Γ.children v).attach,
        matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
            expF Γ v u.1 (Γ.mem_children.mp u.2))
          (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
            (phiPrecompDetVertex Γ hfull g u.1 x))
    castDimVec (Γ.nodeLayerFin_succ_eq v) (applyActivation (ctx.net.σ j) (avg + ctx.net.b j))
termination_by Γ.level v
decreasing_by exact Γ.level_lt_of_mem_children u.2

/-- `phiPrecompVertex` coincides with `phiVertex` applied to `xiToInp hfull (g · x)`. -/
theorem phiPrecompVertex_eq_phiVertex (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (v : Γ.V) (ω : Γ.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    phiPrecompVertex Γ hfull g v ω x = phiVertex Γ v ω (xiToInp hfull (fun ℓ ↦ g ℓ x)) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      phiPrecompVertex Γ hfull g v ω x = phiVertex Γ v ω (xiToInp hfull (fun ℓ ↦ g ℓ x)) :=
    fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      conv_lhs => rw [phiPrecompVertex]
      by_cases hleaf : v ∈ Γ.leaves
      · simp only [hleaf, ↓reduceDIte, phiVertex_leaf Γ hleaf, xiToInp_apply]
      · simp only [hleaf, ↓reduceDIte]
        rw [phiVertex_nonleaf Γ hleaf]
        congr 3
        refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
        rw [ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega)]
  exact h (Γ.level v) v le_rfl

/-- `phiPrecompDetVertex` coincides with `phiVertexDet` applied to `xiToInp hfull (g · x)`. -/
theorem phiPrecompDetVertex_eq_phiVertexDet (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (v : Γ.V) (x : EuclideanSpace ℝ (Fin d)) :
    phiPrecompDetVertex Γ hfull g v x = phiVertexDet Γ v (xiToInp hfull (fun ℓ ↦ g ℓ x)) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      phiPrecompDetVertex Γ hfull g v x = phiVertexDet Γ v (xiToInp hfull (fun ℓ ↦ g ℓ x)) :=
    fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      conv_lhs => rw [phiPrecompDetVertex]
      by_cases hleaf : v ∈ Γ.leaves
      · simp only [hleaf, ↓reduceDIte, phiVertexDet_leaf Γ hleaf, xiToInp_apply]
      · simp only [hleaf, ↓reduceDIte]
        rw [phiVertexDet_nonleaf Γ hleaf]
        congr 3
        refine congrArg (_ • ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
        rw [ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega)]
  exact h (Γ.level v) v le_rfl

/-- Scalar stochastic neural network `NN_{Γ, Ξ}(x)` induced by a full dropout-tree `Γ` and a
stochastic precomposition `Ξ` on an ambient sample space `Ω` projecting to `Γ.Ω` via `π_Γ`. -/
noncomputable def nnGammaXi (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    {Ω : Type*} (π_Γ : Ω → Γ.Ω)
    (Ξ : Γ.leaves → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phiGammaRoot Γ (π_Γ ω) (xiToInp hfull (fun ℓ ↦ Ξ ℓ ω x))

theorem nnGammaXi_def (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    {Ω : Type*} (π_Γ : Ω → Γ.Ω)
    (Ξ : Γ.leaves → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    nnGammaXi Γ hfull π_Γ Ξ ω x = phiGammaRoot Γ (π_Γ ω) (xiToInp hfull (fun ℓ ↦ Ξ ℓ ω x)) := by
  rfl

theorem nnGammaXi_eq_phiPrecompVertex (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    {Ω : Type*} (π_Γ : Ω → Γ.Ω)
    (Ξ : Γ.leaves → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    nnGammaXi Γ hfull π_Γ Ξ ω x =
      (phiPrecompVertex Γ hfull (fun ℓ y ↦ Ξ ℓ ω y) Γ.root (π_Γ ω) x).ofLp
        ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := by
  rw [nnGammaXi_def, phiPrecompVertex_eq_phiVertex]
  rfl

/-- Deterministic expectation-replacement network `NN^{avg-filt}_{Γ, Ξ}(x)` induced by `Γ` and
deterministic leaf functions `Ξ_avg : Γ.leaves → ℝ^d → ℝ^{d_1}`. -/
noncomputable def nnGammaXiAvgFilt (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (Ξ_avg : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  phiGammaDetRoot Γ (xiToInp hfull (fun ℓ ↦ Ξ_avg ℓ x))

theorem nnGammaXiAvgFilt_def (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (Ξ_avg : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (x : EuclideanSpace ℝ (Fin d)) :
    nnGammaXiAvgFilt Γ hfull Ξ_avg x =
      phiGammaDetRoot Γ (xiToInp hfull (fun ℓ ↦ Ξ_avg ℓ x)) := by
  rfl

theorem nnGammaXiAvgFilt_eq_phiPrecompDetVertex (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (Ξ_avg : Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (x : EuclideanSpace ℝ (Fin d)) :
    nnGammaXiAvgFilt Γ hfull Ξ_avg x =
      (phiPrecompDetVertex Γ hfull Ξ_avg Γ.root x).ofLp
        ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := by
  rw [nnGammaXiAvgFilt_def, phiPrecompDetVertex_eq_phiVertexDet]
  rfl

/-- Natural deterministic precomposition assigning `Ψ_1(·, (W^{(1)}, b^{(1)}))` to every leaf of a
full dropout-tree `Γ`. -/
noncomputable def naturalPrecomp (ctx : FilteredBaseNet d) (Γ : DropoutTree ctx) :
    Γ.leaves → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
  fun _ x ↦ psiOne ctx x

@[simp]
theorem naturalPrecomp_apply (ctx : FilteredBaseNet d) (Γ : DropoutTree ctx) (ℓ : Γ.leaves)
    (x : EuclideanSpace ℝ (Fin d)) :
    naturalPrecomp ctx Γ ℓ x = psiOne ctx x := by rfl

/-- Under `naturalPrecomp`, the expectation-replaced network `nnGammaXiAvgFilt` coincides
identically with the base network `ctx.net.eval`. -/
theorem nnGammaXiAvgFilt_naturalPrecomp (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (x : EuclideanSpace ℝ (Fin d)) :
    nnGammaXiAvgFilt Γ hfull (naturalPrecomp ctx Γ) x = ctx.net.eval x := by
  rw [nnGammaXiAvgFilt_def]
  simp only [naturalPrecomp_apply]
  rw [xiToInp_psiOne_eq_inGamma hfull x]
  exact phiVertexDet_inGamma_eq_eval Γ x

end Precomposition

/-! ### Repaired One-Sided Derivatives and Piecewise Linear Approximation -/

section DirectionalDerivatives

/-- Right-limit characterization of `HasDerivWithinAt σ₀ σ_plus (Ici 0) 0`. -/
theorem hasDerivWithinAt_Ici_zero_iff_tendsto (σ₀ : ℝ → ℝ) (σ_plus : ℝ) :
    HasDerivWithinAt σ₀ σ_plus (Ici 0) 0 ↔
      Tendsto (fun α : ℝ ↦ (σ₀ α - σ₀ 0) / α) (𝓝[>] 0) (𝓝 σ_plus) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : (Ici (0 : ℝ) \ {0}) = Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  refine tendsto_congr' (Eventually.of_forall fun α ↦ ?_)
  simp [slope_def_field]

/-- Repaired right-limit characterization of `HasDerivWithinAt σ₀ σ_minus (Iic 0) 0`:
`lim_{α → 0⁺} (σ₀ (-α) - σ₀ 0) / (-α) = σ_minus`. -/
theorem hasDerivWithinAt_Iic_zero_iff_tendsto (σ₀ : ℝ → ℝ) (σ_minus : ℝ) :
    HasDerivWithinAt σ₀ σ_minus (Iic 0) 0 ↔
      Tendsto (fun α : ℝ ↦ (σ₀ (-α) - σ₀ 0) / (-α)) (𝓝[>] 0) (𝓝 σ_minus) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : (Iic (0 : ℝ) \ {0}) = Iio 0 := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hdiff]
  have hneg_pos : Tendsto (fun α : ℝ ↦ -α) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ neg_lt_zero.mpr hα⟩
  have hneg_neg : Tendsto (fun α : ℝ ↦ -α) (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun α (hα : α < 0) ↦ neg_pos.mpr hα⟩
  constructor
  · intro h
    refine (h.comp hneg_pos).congr' (Eventually.of_forall fun α ↦ ?_)
    simp [slope_def_field]
  · intro h
    refine (h.comp hneg_neg).congr' (Eventually.of_forall fun α ↦ ?_)
    simp [slope_def_field]

/-- Piecewise linear directional map `y ↦ σ_{S(y)} y` (`σ_minus * y` for `y < 0`,
`σ_plus * y` for `y ≥ 0`). -/
noncomputable def dirLinear (σ_minus σ_plus y : ℝ) : ℝ :=
  if y < 0 then σ_minus * y else σ_plus * y

theorem dirLinear_def (σ_minus σ_plus y : ℝ) :
    dirLinear σ_minus σ_plus y = if y < 0 then σ_minus * y else σ_plus * y := by rfl

@[simp]
theorem dirLinear_zero (σ_minus σ_plus : ℝ) : dirLinear σ_minus σ_plus 0 = 0 := by
  simp [dirLinear_def]

theorem dirLinear_of_neg (σ_minus σ_plus : ℝ) {y : ℝ} (hy : y < 0) :
    dirLinear σ_minus σ_plus y = σ_minus * y := by
  rw [dirLinear_def]
  exact ite_eq_left hy

theorem dirLinear_of_nonneg (σ_minus σ_plus : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    dirLinear σ_minus σ_plus y = σ_plus * y := by
  rw [dirLinear_def]
  exact ite_eq_right (not_lt.mpr hy)

/-- Positive homogeneity `dirLinear σ_minus σ_plus (c * y) = c * dirLinear σ_minus σ_plus y`
for `0 ≤ c`. -/
theorem dirLinear_mul_nonneg (σ_minus σ_plus : ℝ) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    dirLinear σ_minus σ_plus (c * y) = c * dirLinear σ_minus σ_plus y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hy : y < 0
    · have hcy : c * y < 0 := mul_neg_of_pos_of_neg hc_pos hy
      rw [dirLinear_of_neg _ _ hcy, dirLinear_of_neg _ _ hy]
      ring
    · have hy' : 0 ≤ y := not_lt.mp hy
      have hcy : 0 ≤ c * y := mul_nonneg hc hy'
      rw [dirLinear_of_nonneg _ _ hcy, dirLinear_of_nonneg _ _ hy']
      ring

/-- Key alternating-sign cancellation identity:
`dirLinear σ_minus σ_plus y - dirLinear σ_minus σ_plus (-y) = (σ_minus + σ_plus) * y` for every
`y ∈ ℝ`. -/
theorem dirLinear_sub_neg (σ_minus σ_plus y : ℝ) :
    dirLinear σ_minus σ_plus y - dirLinear σ_minus σ_plus (-y) = (σ_minus + σ_plus) * y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [dirLinear_of_neg _ _ hy, dirLinear_of_nonneg _ _ (by linarith : 0 ≤ -y)]
    ring
  · simp
  · rw [dirLinear_of_nonneg _ _ hy.le, dirLinear_of_neg _ _ (neg_lt_zero.mpr hy)]
    ring

/-- Pointwise bound `|dirLinear σ_minus σ_plus y| ≤ (|σ_minus| + |σ_plus|) * |y|`. -/
theorem abs_dirLinear_le (σ_minus σ_plus y : ℝ) :
    |dirLinear σ_minus σ_plus y| ≤ (|σ_minus| + |σ_plus|) * |y| := by
  by_cases hy : y < 0
  · rw [dirLinear_of_neg _ _ hy, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg y)
  · rw [dirLinear_of_nonneg _ _ (not_lt.mp hy), abs_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg y)

/-- First-order approximation of `σ₀` near `0` by `dirLinear σ_minus σ_plus`. -/
theorem exists_abs_sub_dirLinear_le {σ₀ : ℝ → ℝ} {σ_minus σ_plus : ℝ}
    (h0 : σ₀ 0 = 0)
    (h_minus : HasDerivWithinAt σ₀ σ_minus (Iic 0) 0)
    (h_plus : HasDerivWithinAt σ₀ σ_plus (Ici 0) 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ t : ℝ, |t| ≤ δ₀ → |σ₀ t - dirLinear σ_minus σ_plus t| ≤ η * |t| := by
  have ho_m := (hasDerivWithinAt_iff_isLittleO.mp h_minus).bound hη
  have ho_p := (hasDerivWithinAt_iff_isLittleO.mp h_plus).bound hη
  change _ ∈ 𝓝[≤] (0 : ℝ) at ho_m
  change _ ∈ 𝓝[≥] (0 : ℝ) at ho_p
  rw [Metric.mem_nhdsWithin_iff] at ho_m ho_p
  rcases ho_m with ⟨r₁, hr₁, hm⟩
  rcases ho_p with ⟨r₂, hr₂, hp⟩
  let δ₀ : ℝ := min r₁ r₂ / 2
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
  have ht_lt₁ : dist t 0 < r₁ := by
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _))
  have ht_lt₂ : dist t 0 < r₂ := by
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _))
  by_cases hneg : t < 0
  · rw [dirLinear_of_neg _ _ hneg]
    have h := hm ⟨ht_lt₁, hneg.le⟩
    simpa [h0, smul_eq_mul, mul_comm t σ_minus] using h
  · have hnn : 0 ≤ t := not_lt.mp hneg
    rw [dirLinear_of_nonneg _ _ hnn]
    have h := hp ⟨ht_lt₂, hnn⟩
    simpa [h0, smul_eq_mul, mul_comm t σ_plus] using h

/-- Local linear growth bound `|σ₀ t| ≤ 2 (|σ_minus| + |σ_plus|) |t|` near `0` whenever
`σ_minus + σ_plus ≠ 0`. -/
theorem exists_abs_act_le_two_mul {σ₀ : ℝ → ℝ} {σ_minus σ_plus : ℝ}
    (h0 : σ₀ 0 = 0)
    (h_minus : HasDerivWithinAt σ₀ σ_minus (Iic 0) 0)
    (h_plus : HasDerivWithinAt σ₀ σ_plus (Ici 0) 0)
    (hsum : σ_minus + σ_plus ≠ 0) :
    ∃ δ₀ > 0, ∀ t : ℝ, |t| ≤ δ₀ → |σ₀ t| ≤ 2 * (|σ_minus| + |σ_plus|) * |t| := by
  have hpos : 0 < |σ_minus| + |σ_plus| := by
    have hlt : 0 < |σ_minus + σ_plus| := abs_pos.mpr hsum
    exact hlt.trans_le (abs_add_le σ_minus σ_plus)
  obtain ⟨δ₀, hδ₀, happrox⟩ := exists_abs_sub_dirLinear_le h0 h_minus h_plus hpos
  refine ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
  have h1 := happrox t ht
  have h2 := abs_dirLinear_le σ_minus σ_plus t
  calc |σ₀ t|
      = |(σ₀ t - dirLinear σ_minus σ_plus t) + dirLinear σ_minus σ_plus t| := by ring_nf
    _ ≤ |σ₀ t - dirLinear σ_minus σ_plus t| + |dirLinear σ_minus σ_plus t| := abs_add_le _ _
    _ ≤ 2 * (|σ_minus| + |σ_plus|) * |t| := by linarith

/-- Zeroth-layer identity activation example: `id` satisfies `id 0 = 0` and has one-sided
derivatives `σ_- = 1` and `σ_+ = 1` at `0`. -/
theorem example_zeroth_layer_id :
    id (0 : ℝ) = 0 ∧
      HasDerivWithinAt id 1 (Iic (0 : ℝ)) 0 ∧
      HasDerivWithinAt id 1 (Ici (0 : ℝ)) 0 ∧
      ((1 : ℝ) + 1 = 2) :=
  ⟨rfl, (hasDerivAt_id 0).hasDerivWithinAt, (hasDerivAt_id 0).hasDerivWithinAt, by norm_num⟩

/-- Zeroth-layer ReLU activation example: `relu` satisfies `relu 0 = 0`, has one-sided derivatives
`σ_- = 0` and `σ_+ = 1` at `0`, and satisfies `4 (|σ_-| + |σ_+|) / |σ_- + σ_+| = 4`. -/
theorem example_zeroth_layer_relu :
    relu 0 = 0 ∧
      HasDerivWithinAt relu 0 (Iic (0 : ℝ)) 0 ∧
      HasDerivWithinAt relu 1 (Ici (0 : ℝ)) 0 ∧
      ((0 : ℝ) + 1 ≠ 0) ∧
      4 * (|(0 : ℝ)| + |(1 : ℝ)|) / |(0 : ℝ) + 1| = 4 := by
  refine ⟨relu_zero, ?_, ?_, by norm_num, by norm_num⟩
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun x (hx : x ≤ 0) ↦ relu_of_nonpos hx) relu_zero
  · exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun x (hx : 0 ≤ x) ↦ relu_of_nonneg hx) relu_zero

end DirectionalDerivatives

/-! ### $(\alpha, N)$-Precompositions Associated to Filter Distributions -/

section AlphaNPrecomposition

/-- Entrywise expectation matrix `E[A]` of a matrix probability distribution `μ`. -/
noncomputable def matExpect {m n : ℕ} (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun r c ↦ ∫ A, A r c ∂μ

theorem matExpect_def {m n : ℕ} (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) :
    matExpect μ = Matrix.of fun r c ↦ ∫ A, A r c ∂μ := by rfl

@[simp]
theorem matExpect_apply {m n : ℕ} (μ : Measure (Matrix (Fin m) (Fin n) ℝ))
    (r : Fin m) (c : Fin n) :
    matExpect μ r c = ∫ A, A r c ∂μ := by rfl

@[simp]
theorem matExpect_dirac {m n : ℕ} (M₀ : Matrix (Fin m) (Fin n) ℝ) :
    matExpect (Measure.dirac M₀) = M₀ := by
  ext r c
  simp [matExpect_apply]

/-- Rescaled leaf weight matrix `V^ℓ` with entries
`W^{(1)}_{rc} / (α (σ_- + σ_+) E[F^ℓ_{rc}] E[G^ℓ_{cc}])`. -/
noncomputable def precompV {d₁ d : ℕ} (W₁ : Matrix (Fin d₁) (Fin d) ℝ)
    (σ_minus σ_plus α : ℝ) (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d₁) (Fin d) ℝ :=
  Matrix.of fun r c ↦ W₁ r c / (α * (σ_minus + σ_plus) * EF r c * EG c c)

theorem precompV_def {d₁ d : ℕ} (W₁ : Matrix (Fin d₁) (Fin d) ℝ)
    (σ_minus σ_plus α : ℝ) (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ) :
    precompV W₁ σ_minus σ_plus α EF EG =
      Matrix.of fun r c ↦ W₁ r c / (α * (σ_minus + σ_plus) * EF r c * EG c c) := by rfl

@[simp]
theorem precompV_apply {d₁ d : ℕ} (W₁ : Matrix (Fin d₁) (Fin d) ℝ)
    (σ_minus σ_plus α : ℝ) (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin d₁) (c : Fin d) :
    precompV W₁ σ_minus σ_plus α EF EG r c =
      W₁ r c / (α * (σ_minus + σ_plus) * EF r c * EG c c) := by rfl

/-- Pre-activation vector `Z_N^ℓ(x)` in an $(\alpha, N)$-precomposition:
`N⁻¹ ∑_{i=0}^{2N-1} (-1)^i (V ⊙ F_i) σ_0((-1)^i α (I ⊙ G_i) x) + b₁`. -/
noncomputable def precompZ {d₁ d : ℕ} (σ₀ : ℝ → ℝ) (V : Matrix (Fin d₁) (Fin d) ℝ)
    (b₁ : EuclideanSpace ℝ (Fin d₁)) (α : ℝ) (N : ℕ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d₁) :=
  (N : ℝ)⁻¹ • (∑ i : Fin (2 * N),
    ((-1 : ℝ) ^ (i : ℕ)) •
      matVecMul (V ⊙ F_arr i)
        (applyActivation σ₀
          (((-1 : ℝ) ^ (i : ℕ) * α) • matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i) x))) +
    b₁

theorem precompZ_def {d₁ d : ℕ} (σ₀ : ℝ → ℝ) (V : Matrix (Fin d₁) (Fin d) ℝ)
    (b₁ : EuclideanSpace ℝ (Fin d₁)) (α : ℝ) (N : ℕ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    precompZ σ₀ V b₁ α N F_arr G_arr x =
      (N : ℝ)⁻¹ • (∑ i : Fin (2 * N),
        ((-1 : ℝ) ^ (i : ℕ)) •
          matVecMul (V ⊙ F_arr i)
            (applyActivation σ₀
              (((-1 : ℝ) ^ (i : ℕ) * α) •
                matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i) x))) + b₁ := by rfl

theorem continuous_precompZ {d₁ d : ℕ} {σ₀ : ℝ → ℝ} (hσ₀ : Continuous σ₀)
    (V : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁)) (α : ℝ) (N : ℕ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (precompZ σ₀ V b₁ α N F_arr G_arr) := by
  change Continuous fun x ↦ precompZ σ₀ V b₁ α N F_arr G_arr x
  simp_rw [precompZ_def]
  refine ((continuous_sum_finset Finset.univ fun i _ ↦ ?_).const_smul (N : ℝ)⁻¹).add
    continuous_const
  have hinner : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ((-1 : ℝ) ^ (i : ℕ) * α) •
        matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i) x :=
    (continuous_matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_arr i)).const_smul
      ((-1 : ℝ) ^ (i : ℕ) * α)
  exact ((continuous_matVecMul (V ⊙ F_arr i)).comp
    ((continuous_applyActivation hσ₀ d).comp hinner)).const_smul ((-1 : ℝ) ^ (i : ℕ))

/-- Post-activation leaf map `Ξ^ℓ(x) = σ₁(Z_N^ℓ(x))` for an $(\alpha, N)$-precomposition. -/
noncomputable def alphaNLeafEval {d₁ d : ℕ} (σ₁ σ₀ : ℝ → ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d₁) :=
  applyActivation σ₁
    (precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x)

theorem alphaNLeafEval_def {d₁ d : ℕ} (σ₁ σ₀ : ℝ → ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG F_arr G_arr x =
      applyActivation σ₁
        (precompZ σ₀ (precompV W₁ σ_minus σ_plus α EF EG) b₁ α N F_arr G_arr x) := by rfl

theorem continuous_alphaNLeafEval {d₁ d : ℕ} {σ₁ σ₀ : ℝ → ℝ}
    (hσ₁ : Continuous σ₁) (hσ₀ : Continuous σ₀)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_arr : Fin (2 * N) → Matrix (Fin d₁) (Fin d) ℝ)
    (G_arr : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG F_arr G_arr) := by
  change Continuous fun x ↦ alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG F_arr G_arr x
  simp_rw [alphaNLeafEval_def]
  exact (continuous_applyActivation hσ₁ d₁).comp (continuous_precompZ hσ₀ _ b₁ α N F_arr G_arr)

theorem measurable_alphaNLeafEval {d₁ d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {σ₁ σ₀ : ℝ → ℝ} (hσ₁ : Continuous σ₁) (hσ₀ : Continuous σ₀)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_seq : Fin (2 * N) → Ω → Matrix (Fin d₁) (Fin d) ℝ)
    (G_seq : Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hF_meas : ∀ i, Measurable (F_seq i)) (hG_meas : ∀ i, Measurable (G_seq i))
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : Ω ↦
      alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG (fun i ↦ F_seq i ω)
        (fun i ↦ G_seq i ω) x := by
  simp_rw [alphaNLeafEval_def, precompZ_def]
  refine (continuous_applyActivation hσ₁ d₁).measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (N : ℝ)⁻¹).add_const b₁)
  have hmatF : Measurable fun ω : Ω ↦ precompV W₁ σ_minus σ_plus α EF EG ⊙ F_seq i ω := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    exact measurable_const.mul (Matrix.measurable_apply.comp (hF_meas i))
  have hmatG : Measurable fun ω : Ω ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_seq i ω := by
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    exact measurable_const.mul (Matrix.measurable_apply.comp (hG_meas i))
  have hGx : Measurable fun ω : Ω ↦
      applyActivation σ₀ (((-1 : ℝ) ^ (i : ℕ) * α) •
        matVecMul ((1 : Matrix (Fin d) (Fin d) ℝ) ⊙ G_seq i ω) x) :=
    (continuous_applyActivation hσ₀ d).measurable.comp
      (((continuous_matVecMul_uncurry d d).measurable.comp
        (hmatG.prodMk (measurable_const : Measurable fun _ : Ω ↦ x))).const_smul
        ((-1 : ℝ) ^ (i : ℕ) * α))
  exact ((continuous_matVecMul_uncurry d₁ d).measurable.comp (hmatF.prodMk hGx)).const_smul
    ((-1 : ℝ) ^ (i : ℕ))

/-- Deterministic expectation-replacement leaf map `Ξ^{ℓ, avg-filt}(x)` replacing each `F^{ℓ, i}`
by `EF` and each `G^{ℓ, i}` by `EG`. -/
noncomputable def alphaNLeafAvgFilt {d₁ d : ℕ} (σ₁ σ₀ : ℝ → ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d₁) :=
  alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG (fun _ ↦ EF) (fun _ ↦ EG) x

theorem alphaNLeafAvgFilt_def {d₁ d : ℕ} (σ₁ σ₀ : ℝ → ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    alphaNLeafAvgFilt σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG x =
      alphaNLeafEval σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG (fun _ ↦ EF) (fun _ ↦ EG) x := by rfl

theorem continuous_alphaNLeafAvgFilt {d₁ d : ℕ} {σ₁ σ₀ : ℝ → ℝ}
    (hσ₁ : Continuous σ₁) (hσ₀ : Continuous σ₀)
    (W₁ : Matrix (Fin d₁) (Fin d) ℝ) (b₁ : EuclideanSpace ℝ (Fin d₁))
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (EF : Matrix (Fin d₁) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (alphaNLeafAvgFilt σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG) := by
  change Continuous fun x ↦ alphaNLeafAvgFilt σ₁ σ₀ W₁ b₁ σ_minus σ_plus α N EF EG x
  simp_rw [alphaNLeafAvgFilt_def]
  exact continuous_alphaNLeafEval hσ₁ hσ₀ W₁ b₁ σ_minus σ_plus α N EF EG _ _

/-- Predicate expressing that `F_seq : Fin (2 * N) → Ω → Matrix (Fin d₁) (Fin d) ℝ` and
`G_seq : Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ` are mutually independent copies of `(μ, ν)`
on `(Ω, P)`. -/
structure IsAlphaNLeafSample {d₁ d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Measure (Matrix (Fin d₁) (Fin d) ℝ)) (ν : Measure (Matrix (Fin d) (Fin d) ℝ))
    (F_seq : Fin (2 * N) → Ω → Matrix (Fin d₁) (Fin d) ℝ)
    (G_seq : Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Measurability of each `F_seq i`. -/
  F_meas : ∀ i, Measurable (F_seq i)
  /-- Measurability of each `G_seq i`. -/
  G_meas : ∀ i, Measurable (G_seq i)
  /-- Each `F_seq i` has law `μ` under `P`. -/
  F_law : ∀ i, HasLaw (F_seq i) μ P
  /-- Each `G_seq i` has law `ν` under `P`. -/
  G_law : ∀ i, HasLaw (G_seq i) ν P
  /-- Mutual independence among `{F_seq i}_i`. -/
  F_indep : iIndepFun F_seq P
  /-- Mutual independence among `{G_seq i}_i`. -/
  G_indep : iIndepFun G_seq P
  /-- Independence between the `F` sequence and the `G` sequence. -/
  FG_indep : IndepFun (fun ω i ↦ F_seq i ω) (fun ω i ↦ G_seq i ω) P

/-- Joint law identity pushing any `IsAlphaNLeafSample` to `(Measure.pi μ) × (Measure.pi ν)`. -/
theorem IsAlphaNLeafSample.map_prod_eq {d₁ d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (Matrix (Fin d₁) (Fin d) ℝ)}
    {ν : Measure (Matrix (Fin d) (Fin d) ℝ)}
    {F_seq : Fin (2 * N) → Ω → Matrix (Fin d₁) (Fin d) ℝ}
    {G_seq : Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hs : IsAlphaNLeafSample P μ ν F_seq G_seq) :
    P.map (fun ω ↦ (fun i ↦ F_seq i ω, fun i ↦ G_seq i ω)) =
      (Measure.pi fun _ : Fin (2 * N) ↦ μ).prod (Measure.pi fun _ : Fin (2 * N) ↦ ν) := by
  have hF_tup : Measurable (fun ω i ↦ F_seq i ω) := measurable_pi_iff.mpr hs.F_meas
  have hG_tup : Measurable (fun ω i ↦ G_seq i ω) := measurable_pi_iff.mpr hs.G_meas
  have hF_map : P.map (fun ω i ↦ F_seq i ω) = Measure.pi fun _ : Fin (2 * N) ↦ μ := by
    rw [hs.F_indep.map_fun_eq_pi_map (fun i ↦ (hs.F_meas i).aemeasurable)]
    congr 1; funext i; exact (hs.F_law i).map_eq
  have hG_map : P.map (fun ω i ↦ G_seq i ω) = Measure.pi fun _ : Fin (2 * N) ↦ ν := by
    rw [hs.G_indep.map_fun_eq_pi_map (fun i ↦ (hs.G_meas i).aemeasurable)]
    congr 1; funext i; exact (hs.G_law i).map_eq
  rw [(indepFun_iff_map_prod_eq_prod_map_map hF_tup.aemeasurable hG_tup.aemeasurable).mp
    hs.FG_indep, hF_map, hG_map]

/-- An $(\alpha, N)$-precomposition `Ξ` associated to leaf filter distributions
`(μ ℓ, ν ℓ)_{ℓ ∈ Γ.leaves}` of a full dropout-tree `Γ` on a joint probability space `(Ω, P)`. -/
structure AlphaNPrecomp {d : ℕ} {ctx : FilteredBaseNet d} (Γ : DropoutTree ctx)
    (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)) where
  /-- Ambient probability space `Ω`. -/
  Ω : Type
  /-- Measurable space on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- Probability measure instance. -/
  [hP : IsProbabilityMeasure P]
  /-- Measure-preserving projection onto `Γ.Ω`. -/
  π_Γ : Ω → Γ.Ω
  /-- Proof that `π_Γ` preserves measure. -/
  hπ_Γ : MeasurePreserving π_Γ P Γ.P
  /-- Leaf filter matrix sequences `F^{ℓ, i}`. -/
  F_seq : Γ.leaves → Fin (2 * N) → Ω → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ
  /-- Zeroth-layer diagonal filter matrix sequences `G^{ℓ, i}`. -/
  G_seq : Γ.leaves → Fin (2 * N) → Ω → Matrix (Fin d) (Fin d) ℝ
  /-- At every leaf `ℓ`, `(F_seq ℓ, G_seq ℓ)` is an i.i.d. sample from `(μ ℓ, ν ℓ)`. -/
  sample : ∀ ℓ : Γ.leaves, IsAlphaNLeafSample P (μ ℓ) (ν ℓ) (F_seq ℓ) (G_seq ℓ)

scoped[Papers.arxiv_2012_10351] attribute [instance] AlphaNPrecomp.mΩ AlphaNPrecomp.hP

namespace AlphaNPrecomp

variable {d : ℕ} {ctx : FilteredBaseNet d} {Γ : DropoutTree ctx}
  {σ₀ : ℝ → ℝ} {σ_minus σ_plus α : ℝ} {N : ℕ}
  {μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)}
  {ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)}

/-- Stochastic leaf evaluation `Ξ^ℓ(x)` of an `AlphaNPrecomp`. -/
noncomputable def leafEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν)
    (ℓ : Γ.leaves) (ω : Ξ.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
  alphaNLeafEval (firstLayerAct ctx) σ₀ (firstLayerW ctx) (firstLayerB ctx)
    σ_minus σ_plus α N (matExpect (μ ℓ)) (matExpect (ν ℓ))
    (fun i ↦ Ξ.F_seq ℓ i ω) (fun i ↦ Ξ.G_seq ℓ i ω) x

theorem leafEval_def (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν)
    (ℓ : Γ.leaves) (ω : Ξ.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Ξ.leafEval ℓ ω x =
      alphaNLeafEval (firstLayerAct ctx) σ₀ (firstLayerW ctx) (firstLayerB ctx)
        σ_minus σ_plus α N (matExpect (μ ℓ)) (matExpect (ν ℓ))
        (fun i ↦ Ξ.F_seq ℓ i ω) (fun i ↦ Ξ.G_seq ℓ i ω) x := by rfl

theorem continuous_leafEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν)
    (hσ₀ : Continuous σ₀) (ℓ : Γ.leaves) (ω : Ξ.Ω) :
    Continuous (Ξ.leafEval ℓ ω) := by
  change Continuous fun x ↦ Ξ.leafEval ℓ ω x
  simp_rw [leafEval_def]
  exact continuous_alphaNLeafEval (continuous_firstLayerAct ctx) hσ₀
    (firstLayerW ctx) (firstLayerB ctx) σ_minus σ_plus α N
    (matExpect (μ ℓ)) (matExpect (ν ℓ)) (fun i ↦ Ξ.F_seq ℓ i ω) (fun i ↦ Ξ.G_seq ℓ i ω)

theorem measurable_leafEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν)
    (hσ₀ : Continuous σ₀) (ℓ : Γ.leaves) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : Ξ.Ω ↦ Ξ.leafEval ℓ ω x := by
  simp_rw [leafEval_def]
  exact measurable_alphaNLeafEval (continuous_firstLayerAct ctx) hσ₀
    (firstLayerW ctx) (firstLayerB ctx) σ_minus σ_plus α N
    (matExpect (μ ℓ)) (matExpect (ν ℓ)) (Ξ.F_seq ℓ) (Ξ.G_seq ℓ)
    (Ξ.sample ℓ).F_meas (Ξ.sample ℓ).G_meas x

/-- Deterministic expectation-replacement leaf map `Ξ^{ℓ, avg-filt}(x)` associated to `(μ, ν)`. -/
noncomputable def leafAvgFilt (Γ : DropoutTree ctx) (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    (ℓ : Γ.leaves) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
  alphaNLeafAvgFilt (firstLayerAct ctx) σ₀ (firstLayerW ctx) (firstLayerB ctx)
    σ_minus σ_plus α N (matExpect (μ ℓ)) (matExpect (ν ℓ)) x

theorem leafAvgFilt_def (Γ : DropoutTree ctx) (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    (ℓ : Γ.leaves) (x : EuclideanSpace ℝ (Fin d)) :
    leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x =
      alphaNLeafAvgFilt (firstLayerAct ctx) σ₀ (firstLayerW ctx) (firstLayerB ctx)
        σ_minus σ_plus α N (matExpect (μ ℓ)) (matExpect (ν ℓ)) x := by rfl

theorem continuous_leafAvgFilt (Γ : DropoutTree ctx) (σ₀ : ℝ → ℝ) (hσ₀ : Continuous σ₀)
    (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)) (ℓ : Γ.leaves) :
    Continuous (leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ) := by
  change Continuous fun x ↦ leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν ℓ x
  simp_rw [leafAvgFilt_def]
  exact continuous_alphaNLeafAvgFilt (continuous_firstLayerAct ctx) hσ₀
    (firstLayerW ctx) (firstLayerB ctx) σ_minus σ_plus α N (matExpect (μ ℓ)) (matExpect (ν ℓ))

/-- Induced stochastic network `NN_{Γ, Ξ}(x)` of a full dropout-tree `Γ` and `Ξ`. -/
noncomputable def netEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (hfull : Γ.IsFull)
    (ω : Ξ.Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nnGammaXi Γ hfull Ξ.π_Γ Ξ.leafEval ω x

theorem netEval_def (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (hfull : Γ.IsFull)
    (ω : Ξ.Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Ξ.netEval hfull ω x = nnGammaXi Γ hfull Ξ.π_Γ Ξ.leafEval ω x := by rfl

theorem continuous_netEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (hfull : Γ.IsFull)
    (hσ₀ : Continuous σ₀) (ω : Ξ.Ω) :
    Continuous (Ξ.netEval hfull ω) := by
  change Continuous fun x ↦ Ξ.netEval hfull ω x
  simp_rw [netEval_def, nnGammaXi_def]
  exact (continuous_phiGammaRoot Γ (Ξ.π_Γ ω)).comp
    ((continuous_xiToInp hfull).comp (continuous_pi fun ℓ ↦ Ξ.continuous_leafEval hσ₀ ℓ ω))

theorem measurable_netEval (Ξ : AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν) (hfull : Γ.IsFull)
    (hσ₀ : Continuous σ₀) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : Ξ.Ω ↦ Ξ.netEval hfull ω x := by
  simp_rw [netEval_def, nnGammaXi_def, phiGammaRoot_def]
  refine (PiLp.continuous_apply 2 _ _).measurable.comp
    ((measurable_phiVertex_uncurry Γ Γ.root).comp
      (Ξ.hπ_Γ.measurable.prodMk (measurable_pi_iff.mpr fun ℓ ↦ ?_)))
  exact (continuous_castDimVec (leafLevelFin_eq hfull ℓ)).measurable.comp
    (Ξ.measurable_leafEval hσ₀ ℓ x)

/-- Induced expectation-replaced network `NN^{avg-filt}_{Γ, Ξ}(x)` of `(Γ, μ, ν)`. -/
noncomputable def netAvgFilt (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nnGammaXiAvgFilt Γ hfull (leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν) x

theorem netAvgFilt_def (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν x =
      nnGammaXiAvgFilt Γ hfull (leafAvgFilt Γ σ₀ σ_minus σ_plus α N μ ν) x := by rfl

theorem continuous_netAvgFilt (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
    (σ₀ : ℝ → ℝ) (hσ₀ : Continuous σ₀) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)) :
    Continuous (netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν) := by
  change Continuous fun x ↦ netAvgFilt Γ hfull σ₀ σ_minus σ_plus α N μ ν x
  simp_rw [netAvgFilt_def, nnGammaXiAvgFilt_def]
  exact (continuous_phiGammaDetRoot Γ).comp
    ((continuous_xiToInp hfull).comp
      (continuous_pi fun ℓ ↦ continuous_leafAvgFilt Γ σ₀ hσ₀ σ_minus σ_plus α N μ ν ℓ))

/-- Canonical product-space `AlphaNPrecomp` built directly from probability distributions
`(μ ℓ, ν ℓ)_{ℓ ∈ Γ.leaves}` on `Γ.Ω × ∀ ℓ, (Fin (2 * N) → _) × (Fin (2 * N) → _)`. -/
noncomputable def ofDistributions (Γ : DropoutTree ctx)
    (σ₀ : ℝ → ℝ) (σ_minus σ_plus α : ℝ) (N : ℕ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (μ ℓ)]
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ))
    [∀ ℓ, IsProbabilityMeasure (ν ℓ)] :
    AlphaNPrecomp Γ σ₀ σ_minus σ_plus α N μ ν where
  Ω := Γ.Ω × ∀ _ : Γ.leaves,
    (Fin (2 * N) → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ) ×
      (Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
  P := Γ.P.prod (Measure.pi fun ℓ ↦
    (Measure.pi fun _ : Fin (2 * N) ↦ μ ℓ).prod (Measure.pi fun _ : Fin (2 * N) ↦ ν ℓ))
  π_Γ := Prod.fst
  hπ_Γ := measurePreserving_fst
  F_seq ℓ i ω := (ω.2 ℓ).1 i
  G_seq ℓ i ω := (ω.2 ℓ).2 i
  sample ℓ := by
    let ΩProd := Γ.Ω × ∀ _ : Γ.leaves,
      (Fin (2 * N) → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ) ×
        (Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    let PProd : Measure ΩProd := Γ.P.prod (Measure.pi fun m ↦
      (Measure.pi fun _ : Fin (2 * N) ↦ μ m).prod (Measure.pi fun _ : Fin (2 * N) ↦ ν m))
    let Qℓ := (Measure.pi fun _ : Fin (2 * N) ↦ μ ℓ).prod (Measure.pi fun _ : Fin (2 * N) ↦ ν ℓ)
    have hmp_ℓ : MeasurePreserving (fun ω : ΩProd ↦ ω.2 ℓ) PProd Qℓ :=
      (MeasureTheory.measurePreserving_eval _ ℓ).comp measurePreserving_snd
    have hmp_F : MeasurePreserving (fun ω : ΩProd ↦ (ω.2 ℓ).1) PProd
        (Measure.pi fun _ : Fin (2 * N) ↦ μ ℓ) :=
      measurePreserving_fst.comp hmp_ℓ
    have hmp_G : MeasurePreserving (fun ω : ΩProd ↦ (ω.2 ℓ).2) PProd
        (Measure.pi fun _ : Fin (2 * N) ↦ ν ℓ) :=
      measurePreserving_snd.comp hmp_ℓ
    have hF_meas : ∀ i, Measurable (fun ω : ΩProd ↦ (ω.2 ℓ).1 i) :=
      fun i ↦ (measurable_pi_apply i).comp hmp_F.measurable
    have hG_meas : ∀ i, Measurable (fun ω : ΩProd ↦ (ω.2 ℓ).2 i) :=
      fun i ↦ (measurable_pi_apply i).comp hmp_G.measurable
    refine
      { F_meas := hF_meas
        G_meas := hG_meas
        F_law := fun i ↦ ⟨(hF_meas i).aemeasurable,
          ((MeasureTheory.measurePreserving_eval _ i).comp hmp_F).map_eq⟩
        G_law := fun i ↦ ⟨(hG_meas i).aemeasurable,
          ((MeasureTheory.measurePreserving_eval _ i).comp hmp_G).map_eq⟩
        F_indep := by
          have hind := iIndepFun_pi (μ := fun _ : Fin (2 * N) ↦ μ ℓ)
            (fun _ ↦ measurable_id.aemeasurable)
          rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
          intro S sets hsets
          have hpre : (⋂ i ∈ S, (fun ω : ΩProd ↦ (ω.2 ℓ).1 i) ⁻¹' sets i) =
              (fun ω : ΩProd ↦ (ω.2 ℓ).1) ⁻¹'
                (⋂ i ∈ S, (fun a : Fin (2 * N) → _ ↦ id (a i)) ⁻¹' sets i) := by
            ext ω; simp
          have hm : MeasurableSet (⋂ i ∈ S, (fun a : Fin (2 * N) → _ ↦ id (a i)) ⁻¹' sets i) :=
            Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (measurable_pi_apply i)
          rw [hpre]
          change PProd ((fun ω : ΩProd ↦ (ω.2 ℓ).1) ⁻¹' _) = _
          rw [hmp_F.measure_preimage hm.nullMeasurableSet, hind S hsets]
          exact Finset.prod_congr rfl fun i hi ↦ (hmp_F.measure_preimage
            ((hsets i hi).preimage (measurable_pi_apply i)).nullMeasurableSet).symm
        G_indep := by
          have hind := iIndepFun_pi (μ := fun _ : Fin (2 * N) ↦ ν ℓ)
            (fun _ ↦ measurable_id.aemeasurable)
          rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
          intro S sets hsets
          have hpre : (⋂ i ∈ S, (fun ω : ΩProd ↦ (ω.2 ℓ).2 i) ⁻¹' sets i) =
              (fun ω : ΩProd ↦ (ω.2 ℓ).2) ⁻¹'
                (⋂ i ∈ S, (fun a : Fin (2 * N) → _ ↦ id (a i)) ⁻¹' sets i) := by
            ext ω; simp
          have hm : MeasurableSet (⋂ i ∈ S, (fun a : Fin (2 * N) → _ ↦ id (a i)) ⁻¹' sets i) :=
            Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage (measurable_pi_apply i)
          rw [hpre]
          change PProd ((fun ω : ΩProd ↦ (ω.2 ℓ).2) ⁻¹' _) = _
          rw [hmp_G.measure_preimage hm.nullMeasurableSet, hind S hsets]
          exact Finset.prod_congr rfl fun i hi ↦ (hmp_G.measure_preimage
            ((hsets i hi).preimage (measurable_pi_apply i)).nullMeasurableSet).symm
        FG_indep := by
          rw [indepFun_iff_map_prod_eq_prod_map_map hmp_F.measurable.aemeasurable
            hmp_G.measurable.aemeasurable, hmp_F.map_eq, hmp_G.map_eq]
          exact hmp_ℓ.map_eq }

end AlphaNPrecomp

end AlphaNPrecomposition

end Papers.arxiv_2012_10351
