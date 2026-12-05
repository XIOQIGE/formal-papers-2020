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

public import Papers.arxiv_2012_10351.DropconnectReLUArch
public import Papers.arxiv_2012_10351.MainAverage

import PaperLib.Analysis.Approximation.LeshnoNetwork.UniversalApprox
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Simultaneous Universal Approximation for ReLU Dropconnect (`co:dropconnect-relu-average`)

Formalization of Corollary `co:dropconnect-relu-average` (`UADNNs.tex:312-328`): for every
continuous function $\zeta : \mathbb{R}^d \to \mathbb{R}$ (`continuousSubmodule d`), every dropout
probability $p \in [0, 1)$, every $q \in [1, \infty)$, and every $\varepsilon > 0$, there exists a
deep feedforward dropconnect neural network with ReLU hidden activations and a linear output layer
(`IsReLUArch`) that approximates $\zeta$ on `[0, 1]^d` (`unitCubeSupSeminorm d`) simultaneously:

1. in probability (`P[‖Ψ(·, w ⊙ f) - ζ‖ > ε] < ε`),
2. in $L^q$ (`E[‖Ψ(·, w ⊙ f) - ζ‖^q]^{1/q} < ε`), and
3. under expectation-replacement (`‖Ψ(·, w ⊙ E[f]) - ζ‖ < ε`).

## Main declarations

* `co_dropconnect_relu_average`: main corollary for arbitrary dropout parameter `p < 1`.
* `co_dropconnect_relu_average_exists`: existential-in-`p` version witnessed at `p = 1 / 2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2012_10351

/-! ### Factored Helpers for `co:dropconnect-relu-average` -/

section DropconnectReLUHelpers

private noncomputable def dropconnectReLUW0 (d N_tree N : ℕ) (α : ℝ) :
    Matrix (Fin (N_tree * (2 * N * d))) (Fin d) ℝ :=
  Matrix.of fun row col ↦
    let p₃ := (idxEquiv3 N_tree N d).symm row
    if col = p₃.2.2 then (-1 : ℝ) ^ (p₃.2.1 : ℕ) * α else 0

private noncomputable def dropconnectReLUW1 {d M₀ : ℕ} (N_tree N : ℕ)
    (W₁ : Matrix (Fin M₀) (Fin d) ℝ) (α : ℝ)
    (EF : Fin N_tree → Matrix (Fin M₀) (Fin d) ℝ)
    (EG : Fin N_tree → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (N_tree * M₀)) (Fin (N_tree * (2 * N * d))) ℝ :=
  Matrix.of fun row col ↦
    let p₂ := (idxEquiv2 N_tree M₀).symm row
    let p₃ := (idxEquiv3 N_tree N d).symm col
    if p₃.1 = p₂.1 then
      (N : ℝ)⁻¹ * (-1 : ℝ) ^ (p₃.2.1 : ℕ) *
        precompV W₁ 0 1 α (EF p₂.1) (EG p₂.1) p₂.2 p₃.2.2
    else 0

private noncomputable def dropconnectReLUW2 {M₀ : ℕ} (N_tree : ℕ)
    (V_tree : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ) :
    Matrix (Fin 1) (Fin (N_tree * M₀)) ℝ :=
  Matrix.of fun row col ↦
    let p₂ := (idxEquiv2 N_tree M₀).symm col
    (N_tree : ℝ)⁻¹ * V_tree p₂.1 row p₂.2

private noncomputable def dropconnectReLUW {d M₀ : ℕ} (N_tree N : ℕ)
    (W₁ : Matrix (Fin M₀) (Fin d) ℝ) (α : ℝ)
    (EF : Fin N_tree → Matrix (Fin M₀) (Fin d) ℝ)
    (EG : Fin N_tree → Matrix (Fin d) (Fin d) ℝ)
    (V_tree : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ) :
    (j : Fin (reluArch3 d N_tree N M₀).L) →
      Matrix (Fin ((reluArch3 d N_tree N M₀).dims j.succ))
        (Fin ((reluArch3 d N_tree N M₀).dims j.castSucc)) ℝ
  | ⟨0, _⟩ => dropconnectReLUW0 d N_tree N α
  | ⟨1, _⟩ => dropconnectReLUW1 N_tree N W₁ α EF EG
  | ⟨2, _⟩ => dropconnectReLUW2 N_tree V_tree

private noncomputable def dropconnectReLUB {d M₀ : ℕ} (N_tree N : ℕ)
    (b₁ : EuclideanSpace ℝ (Fin M₀)) :
    (j : Fin (reluArch3 d N_tree N M₀).L) →
      EuclideanSpace ℝ (Fin ((reluArch3 d N_tree N M₀).dims j.succ))
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => WithLp.toLp 2 fun row ↦ b₁.ofLp ((idxEquiv2 N_tree M₀).symm row).2
  | ⟨2, _⟩ => 0

private noncomputable def dropconnectReLUCtxParams {d N_tree N M₀ : ℕ}
    (ctx : FilteredBaseNet d) (hfirst : firstLayerDim ctx = M₀)
    (Γ : DropoutTree ctx) (hdim_root_succ : ctx.net.dims (Γ.nodeLayerFin Γ.root).succ = 1)
    (hdim_root_cast : ctx.net.dims (Γ.nodeLayerFin Γ.root).castSucc = M₀)
    (leafEquiv : Fin N_tree ≃ Γ.leaves)
    (hchild_mem : ∀ u : Fin N_tree, (leafEquiv u).1 ∈ Γ.children Γ.root) (α : ℝ)
    (μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ))
    (ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)) :
    Fin (netParamDim (reluArch3 d N_tree N M₀).dims) → ℝ :=
  packNetParams (reluArch3 d N_tree N M₀).dims
    (dropconnectReLUW N_tree N (castMatrix hfirst rfl (firstLayerW ctx)) α
      (fun u ↦ castMatrix hfirst rfl (matExpect (μ (leafEquiv u))))
      (fun u ↦ matExpect (ν (leafEquiv u)))
      (fun u ↦ castMatrix hdim_root_succ hdim_root_cast
        (V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)))))
    (dropconnectReLUB (d := d) N_tree N (castEuclid hfirst (firstLayerB ctx)))

section BridgeHelpers

variable {d N_tree N M₀ : ℕ} {ctx : FilteredBaseNet d} (hfirst : firstLayerDim ctx = M₀)
  (Γ : DropoutTree ctx) (hfull : Γ.IsFull)
  (hdim_root_succ : ctx.net.dims (Γ.nodeLayerFin Γ.root).succ = 1)
  (hdim_root_cast : ctx.net.dims (Γ.nodeLayerFin Γ.root).castSucc = M₀)
  (leafEquiv : Fin N_tree ≃ Γ.leaves)
  (hchild_mem : ∀ u : Fin N_tree, (leafEquiv u).1 ∈ Γ.children Γ.root)

private lemma tree_bridge_eval
    (hσ_root : ctx.net.σ (Γ.nodeLayerFin Γ.root) = id)
    (hb_root : ctx.net.b (Γ.nodeLayerFin Γ.root) = 0)
    (hchild_leaf : ∀ v : Γ.V, v ∈ Γ.children Γ.root → v ∈ Γ.leaves)
    (E_child : ∀ u' : Γ.V, u' ∈ Γ.children Γ.root →
      Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin Γ.root).succ))
        (Fin (ctx.net.dims (Γ.nodeLayerFin Γ.root).castSucc)) ℝ)
    (g : Γ.leaves → EuclideanSpace ℝ (Fin M₀))
    (g' : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx)))
    (hg_eq : ∀ ℓ r, (g ℓ).ofLp r = (g' ℓ).ofLp (Fin.cast hfirst.symm r)) :
    ((N_tree : ℝ)⁻¹ • ∑ u : Fin N_tree, matVecMul
      (castMatrix hdim_root_succ hdim_root_cast
          (V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u))) ⊙
        castMatrix hdim_root_succ hdim_root_cast (E_child (leafEquiv u).1 (hchild_mem u)))
      (g (leafEquiv u))).ofLp 0 =
      (castDimVec (Γ.nodeLayerFin_succ_eq Γ.root) (applyActivation
        (ctx.net.σ (Γ.nodeLayerFin Γ.root)) (((Γ.children Γ.root).card : ℝ)⁻¹ •
          ∑ u' ∈ (Γ.children Γ.root).attach,
            matVecMul (V_rescaled Γ Γ.root u'.1 (Γ.mem_children.mp u'.2) ⊙ E_child u'.1 u'.2)
              (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u'.2)
                (xiToInp hfull g' ⟨u'.1, hchild_leaf u'.1 u'.2⟩)) +
          ctx.net.b (Γ.nodeLayerFin Γ.root)))).ofLp
        ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := by
  let toIdx : {v : Γ.V // v ∈ Γ.children Γ.root} → Fin N_tree :=
    fun u' ↦ leafEquiv.symm ⟨u'.1, hchild_leaf u'.1 u'.2⟩
  have htoIdx_eq : ∀ u', (leafEquiv (toIdx u')).1 = u'.1 :=
    fun u' ↦ congrArg Subtype.val (leafEquiv.apply_symm_apply ⟨u'.1, hchild_leaf u'.1 u'.2⟩)
  have hcard : (Γ.children Γ.root).card = N_tree := by
    rw [← Finset.card_attach]
    refine (Finset.card_bij (fun u' _ ↦ toIdx u') (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ _ u₂ _ heq ↦ Subtype.ext ((htoIdx_eq u₁).symm.trans
        ((congrArg (fun u ↦ (leafEquiv u).1) heq).trans (htoIdx_eq u₂))))
      (fun u _ ↦ ⟨⟨(leafEquiv u).1, hchild_mem u⟩, Finset.mem_attach _ _,
        by simp [toIdx]⟩)).trans (Finset.card_fin N_tree)
  have hof_root : ∀ v : EuclideanSpace ℝ (Fin (ctx.net.dims (Γ.nodeLayerFin Γ.root).succ)),
      (castDimVec (Γ.nodeLayerFin_succ_eq Γ.root) (applyActivation
        (ctx.net.σ (Γ.nodeLayerFin Γ.root)) (v + ctx.net.b (Γ.nodeLayerFin Γ.root)))).ofLp
        ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ =
      v.ofLp (Fin.cast hdim_root_succ.symm 0) := fun v ↦ by
    rw [castEuclid_apply, applyActivation_apply, hσ_root, hb_root, add_zero]
    exact congrArg v.ofLp (Fin.ext rfl)
  rw [hof_root, hcard, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [piLp_sum_apply, piLp_sum_apply]
  symm
  refine Finset.sum_bij (fun u' _ ↦ toIdx u') (fun _ _ ↦ Finset.mem_univ _)
    (fun u₁ _ u₂ _ heq ↦ Subtype.ext ((htoIdx_eq u₁).symm.trans
      ((congrArg (fun u ↦ (leafEquiv u).1) heq).trans (htoIdx_eq u₂))))
    (fun u _ ↦ ⟨⟨(leafEquiv u).1, hchild_mem u⟩, Finset.mem_attach _ _, by simp [toIdx]⟩)
    fun u' _ ↦ ?_
  let u := toIdx u'
  have hu_eq : (leafEquiv u).1 = u'.1 := htoIdx_eq u'
  rw [xiToInp_apply hfull g']
  simp only [matVecMul_apply, Matrix.hadamard_apply, castEuclid_apply, castMatrix_apply]
  refine Finset.sum_bij (fun c _ ↦ Fin.cast hdim_root_cast c) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.cast_injective hdim_root_cast h)
    (fun r _ ↦ ⟨Fin.cast hdim_root_cast.symm r, Finset.mem_univ _, Fin.ext rfl⟩) fun c _ ↦ ?_
  have hV_subst : ∀ (v : Γ.V) (hv : v ∈ Γ.children Γ.root), (leafEquiv u).1 = v →
      V_rescaled Γ Γ.root v (Γ.mem_children.mp hv) (Fin.cast hdim_root_succ.symm 0) c =
      V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u))
        (Fin.cast hdim_root_succ.symm 0)
        (Fin.cast hdim_root_cast.symm (Fin.cast hdim_root_cast c)) := by
    rintro v hv rfl
    exact congrArg (V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u))
      (Fin.cast hdim_root_succ.symm 0)) (Fin.ext rfl)
  have hF_subst : ∀ (v : Γ.V) (hv : v ∈ Γ.children Γ.root), (leafEquiv u).1 = v →
      E_child v hv (Fin.cast hdim_root_succ.symm 0) c =
      E_child (leafEquiv u).1 (hchild_mem u) (Fin.cast hdim_root_succ.symm 0)
        (Fin.cast hdim_root_cast.symm (Fin.cast hdim_root_cast c)) := by
    rintro v hv rfl
    exact congrArg (E_child (leafEquiv u).1 (hchild_mem u) (Fin.cast hdim_root_succ.symm 0))
      (Fin.ext rfl)
  have hg_subst : ∀ {v : Γ.V} {hv : v ∈ Γ.children Γ.root} {hv_leaf : v ∈ Γ.leaves},
      (leafEquiv u).1 = v →
      (g' ⟨v, hv_leaf⟩).ofLp (Fin.cast
        (congrArg ctx.net.dims (leafLevelFin_eq hfull ⟨v, hv_leaf⟩)).symm
        (Fin.cast (congrArg ctx.net.dims
          (Γ.levelFin_eq_castSucc_of_mem_children hv)).symm c)) =
      (g (leafEquiv u)).ofLp (Fin.cast hdim_root_cast c) := by
    have hsub : ∀ (ℓ : Γ.leaves) (k : Fin (ctx.net.dims (Γ.levelFin ℓ.1))),
        k.1 = c.1 → ℓ = leafEquiv u →
        (g' ℓ).ofLp (Fin.cast (congrArg ctx.net.dims (leafLevelFin_eq hfull ℓ)).symm k) =
          (g (leafEquiv u)).ofLp (Fin.cast hdim_root_cast c) := by
      rintro _ k hk rfl
      rw [hg_eq (leafEquiv u)]
      exact congrArg (g' (leafEquiv u)).ofLp (Fin.ext hk)
    intro v hv hv_leaf hveq
    exact hsub ⟨v, hv_leaf⟩ _ rfl (Subtype.ext hveq.symm)
  rw [hV_subst u'.1 u'.2 hu_eq, hF_subst u'.1 u'.2 hu_eq, hg_subst (hv := u'.2) hu_eq]

private lemma alphaNLeafEval_cast_apply
    (hact1 : firstLayerAct ctx = relu) (α : ℝ)
    (EF : Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ) (EG : Matrix (Fin d) (Fin d) ℝ)
    (F_seq : Fin (2 * N) → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)
    (G_seq : Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin M₀) :
    (alphaNLeafEval relu relu (castMatrix hfirst rfl (firstLayerW ctx))
        (castEuclid hfirst (firstLayerB ctx)) 0 1 α N (castMatrix hfirst rfl EF) EG
        (fun i ↦ castMatrix hfirst rfl (F_seq i)) G_seq x).ofLp r =
      (alphaNLeafEval (firstLayerAct ctx) relu (firstLayerW ctx) (firstLayerB ctx)
        0 1 α N EF EG F_seq G_seq x).ofLp (Fin.cast hfirst.symm r) := by
  rw [alphaNLeafEval_def, alphaNLeafEval_def, hact1, applyActivation_apply,
    applyActivation_apply, precompZ_def, precompZ_def, PiLp.add_apply, PiLp.add_apply,
    castEuclid_apply]
  congr 1
  refine congrArg (· + _) ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [piLp_sum_apply, piLp_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, matVecMul_apply, matVecMul_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.hadamard_apply, precompV_apply, castMatrix_apply]
  rfl

private lemma dropconnect_evalRandom_eq_netEval
    (hσ_root : ctx.net.σ (Γ.nodeLayerFin Γ.root) = id)
    (hb_root : ctx.net.b (Γ.nodeLayerFin Γ.root) = 0)
    (hchild_leaf : ∀ v : Γ.V, v ∈ Γ.children Γ.root → v ∈ Γ.leaves)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hact1 : firstLayerAct ctx = relu) (hnot_leaf_root : Γ.root ∉ Γ.leaves)
    {α : ℝ} {μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)}
    {ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (P_dc : Measure (dropconnectNet (reluArch3 d N_tree N M₀) p hp).Ω)
    [IsProbabilityMeasure P_dc]
    (π_Γ : (dropconnectNet (reluArch3 d N_tree N M₀) p hp).Ω → Γ.Ω)
    (hπ_Γ : MeasurePreserving π_Γ P_dc Γ.P)
    (F_seq : Γ.leaves → Fin (2 * N) → (dropconnectNet (reluArch3 d N_tree N M₀) p hp).Ω →
      Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)
    (G_seq : Γ.leaves → Fin (2 * N) → (dropconnectNet (reluArch3 d N_tree N M₀) p hp).Ω →
      Matrix (Fin d) (Fin d) ℝ)
    (hsample : ∀ ℓ : Γ.leaves, IsAlphaNLeafSample P_dc (μ ℓ) (ν ℓ) (F_seq ℓ) (G_seq ℓ))
    (hF_eq : ∀ ω u i r c,
      F_seq (leafEquiv u) i ω (Fin.cast hfirst.symm r) c =
        dropconnectMat (reluArch3 d N_tree N M₀).dims ω reluArch3_a1
          (idxEquiv2 N_tree M₀ (u, r)) (idxEquiv3 N_tree N d (u, i, c)))
    (hG_eq : ∀ ω u i c,
      G_seq (leafEquiv u) i ω c c =
        dropconnectMat (reluArch3 d N_tree N M₀).dims ω reluArch3_a0
          (idxEquiv3 N_tree N d (u, i, c)) c)
    (hH_eq : ∀ ω u r,
      Γ.F Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)) (π_Γ ω)
        (Fin.cast hdim_root_succ.symm 0) (Fin.cast hdim_root_cast.symm r) =
      dropconnectMat (reluArch3 d N_tree N M₀).dims ω reluArch3_a2
        (Fin.cast reluArch3_dim2_succ.symm 0) (idxEquiv2 N_tree M₀ (u, r)))
    (ω : (dropconnectNet (reluArch3 d N_tree N M₀) p hp).Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    let arch := reluArch3 d N_tree N M₀
    let w := dropconnectReLUCtxParams ctx hfirst Γ hdim_root_succ hdim_root_cast
      leafEquiv hchild_mem α μ ν
    let Ξ : AlphaNPrecomp Γ relu 0 1 α N μ ν :=
      { Ω := (dropconnectNet arch p hp).Ω, P := P_dc, π_Γ := π_Γ, hπ_Γ := hπ_Γ,
        F_seq := F_seq, G_seq := G_seq, sample := hsample }
    ((dropconnectNet arch p hp).evalRandom w ω).1 x = Ξ.netEval hfull ω x := by
  intro arch w Ξ
  let W₁_m := castMatrix hfirst rfl (firstLayerW ctx)
  let b₁_m := castEuclid hfirst (firstLayerB ctx)
  let EF_tree : Fin N_tree → Matrix (Fin M₀) (Fin d) ℝ :=
    fun u ↦ castMatrix hfirst rfl (matExpect (μ (leafEquiv u)))
  let EG_tree : Fin N_tree → Matrix (Fin d) (Fin d) ℝ := fun u ↦ matExpect (ν (leafEquiv u))
  let V_tree : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ := fun u ↦
    castMatrix hdim_root_succ hdim_root_cast
      (V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)))
  let H_ω : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ := fun u ↦
    castMatrix hdim_root_succ hdim_root_cast
      (Γ.F Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)) (π_Γ ω))
  rw [dropconnectNet_evalRandom_eq arch p hp w ω x, dropconnect_eval_eq arch w ω x]
  have hW_eq : (fun j : Fin arch.L ↦
      layerWeightSlice arch.dims w j ⊙ dropconnectMat arch.dims ω j) =
      fun
        | ⟨0, _⟩ => dropconnectReLUW0 d N_tree N α ⊙ dropconnectMat arch.dims ω reluArch3_a0
        | ⟨1, _⟩ => dropconnectReLUW1 N_tree N W₁_m α EF_tree EG_tree ⊙
            dropconnectMat arch.dims ω reluArch3_a1
        | ⟨2, _⟩ => dropconnectReLUW2 N_tree V_tree ⊙ dropconnectMat arch.dims ω reluArch3_a2 := by
    funext j
    dsimp only [w, dropconnectReLUCtxParams]
    rw [layerWeightSlice_packNetParams]
    fin_cases j <;> rfl
  have hb_eq : layerBiasSlice arch.dims w = dropconnectReLUB (d := d) N_tree N b₁_m := by
    funext j
    dsimp only [w, dropconnectReLUCtxParams]
    exact layerBiasSlice_packNetParams arch.dims _ _ j
  rw [arch.eval_toNetWith_eq_of_eq hW_eq hb_eq x]
  let F_arr_ω : Fin N_tree → Fin (2 * N) → Matrix (Fin M₀) (Fin d) ℝ :=
    fun u i ↦ castMatrix hfirst rfl (F_seq (leafEquiv u) i ω)
  let G_arr_ω : Fin N_tree → Fin (2 * N) → Matrix (Fin d) (Fin d) ℝ :=
    fun u i ↦ G_seq (leafEquiv u) i ω
  have hev := eval_reluArch3_with_filters (M₀ := M₀) W₁_m b₁_m α EF_tree EG_tree V_tree
    (dropconnectMat arch.dims ω reluArch3_a0) (dropconnectMat arch.dims ω reluArch3_a1)
    (dropconnectMat arch.dims ω reluArch3_a2) F_arr_ω G_arr_ω H_ω
    (fun u i r c ↦ by simp only [F_arr_ω, castMatrix_apply]; exact hF_eq ω u i r c)
    (fun u i c ↦ hG_eq ω u i c)
    (fun u r ↦ by
      simp only [H_ω, castMatrix_apply]
      exact (hH_eq ω u r).trans
        (congrArg (fun k ↦ dropconnectMat arch.dims ω reluArch3_a2 k _) (Fin.ext rfl)))
    x
  refine hev.trans ?_
  let g_ω : Γ.leaves → EuclideanSpace ℝ (Fin M₀) := fun ℓ ↦
    alphaNLeafEval relu relu W₁_m b₁_m 0 1 α N
      (castMatrix hfirst rfl (matExpect (μ ℓ))) (matExpect (ν ℓ))
      (fun i ↦ castMatrix hfirst rfl (F_seq ℓ i ω))
      (fun i ↦ G_seq ℓ i ω) x
  let g'_ω : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
    fun ℓ ↦ Ξ.leafEval ℓ ω x
  have hg_eq : ∀ ℓ r, (g_ω ℓ).ofLp r = (g'_ω ℓ).ofLp (Fin.cast hfirst.symm r) := fun ℓ r ↦ by
    dsimp only [g_ω, g'_ω]
    rw [Ξ.leafEval_def]
    exact alphaNLeafEval_cast_apply hfirst hact1 α (matExpect (μ ℓ)) (matExpect (ν ℓ))
      (fun i ↦ F_seq ℓ i ω) (fun i ↦ G_seq ℓ i ω) x r
  change ((N_tree : ℝ)⁻¹ • ∑ u : Fin N_tree, matVecMul (V_tree u ⊙ H_ω u)
    (g_ω (leafEquiv u))).ofLp 0 = _
  refine (tree_bridge_eval hfirst Γ hfull hdim_root_succ hdim_root_cast leafEquiv hchild_mem
    hσ_root hb_root hchild_leaf
    (fun u' hu' ↦ Γ.F Γ.root u' (Γ.mem_children.mp hu') (π_Γ ω))
    g_ω g'_ω hg_eq).trans ?_
  rw [Ξ.netEval_def, nnGammaXi_def, phiGammaRoot_def, phiVertex_nonleaf Γ hnot_leaf_root]
  refine congrArg (fun s ↦ (castDimVec (Γ.nodeLayerFin_succ_eq Γ.root)
    (applyActivation (ctx.net.σ (Γ.nodeLayerFin Γ.root))
      (((Γ.children Γ.root).card : ℝ)⁻¹ • s + ctx.net.b (Γ.nodeLayerFin Γ.root)))).ofLp
    ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩) ?_
  exact Finset.sum_congr rfl fun u' _ ↦ by rw [phiVertex_leaf Γ (hchild_leaf u'.1 u'.2)]

private lemma dropconnect_toFunF_eq_netAvgFilt
    (hσ_root : ctx.net.σ (Γ.nodeLayerFin Γ.root) = id)
    (hb_root : ctx.net.b (Γ.nodeLayerFin Γ.root) = 0)
    (hchild_leaf : ∀ v : Γ.V, v ∈ Γ.children Γ.root → v ∈ Γ.leaves)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hact1 : firstLayerAct ctx = relu) (hnot_leaf_root : Γ.root ∉ Γ.leaves)
    {α : ℝ} {μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ)}
    {ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hmatE_μ : ∀ ℓ r c, matExpect (μ ℓ) r c = 1 - (p : ℝ))
    (hmatE_ν : ∀ ℓ r c, matExpect (ν ℓ) r c = 1 - (p : ℝ))
    (hexpF : ∀ u r,
      expF Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u))
        (Fin.cast hdim_root_succ.symm 0) (Fin.cast hdim_root_cast.symm r) = 1 - (p : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    let arch := reluArch3 d N_tree N M₀
    let dc := dropconnectNet arch p hp
    let w := dropconnectReLUCtxParams ctx hfirst Γ hdim_root_succ hdim_root_cast
      leafEquiv hchild_mem α μ ν
    (dc.toFunF (vecHadamard w (expectedFilter dc))).1 x =
      AlphaNPrecomp.netAvgFilt Γ hfull relu 0 1 α N μ ν x := by
  intro arch dc w
  let W₁_m := castMatrix hfirst rfl (firstLayerW ctx)
  let b₁_m := castEuclid hfirst (firstLayerB ctx)
  let EF_tree : Fin N_tree → Matrix (Fin M₀) (Fin d) ℝ :=
    fun u ↦ castMatrix hfirst rfl (matExpect (μ (leafEquiv u)))
  let EG_tree : Fin N_tree → Matrix (Fin d) (Fin d) ℝ := fun u ↦ matExpect (ν (leafEquiv u))
  let V_tree : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ := fun u ↦
    castMatrix hdim_root_succ hdim_root_cast
      (V_rescaled Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)))
  let H_avg : Fin N_tree → Matrix (Fin 1) (Fin M₀) ℝ := fun u ↦
    castMatrix hdim_root_succ hdim_root_cast
      (expF Γ Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)))
  let exp_w : Fin (netParamDim arch.dims) → ℝ := packNetParams arch.dims
    (fun _ ↦ Matrix.of fun _ _ ↦ 1 - (p : ℝ)) (fun _ ↦ WithLp.toLp 2 1)
  have hW_eq : (fun j : Fin arch.L ↦ layerWeightSlice arch.dims (vecHadamard w exp_w) j) =
      fun
        | ⟨0, _⟩ => dropconnectReLUW0 d N_tree N α ⊙ Matrix.of fun _ _ ↦ 1 - (p : ℝ)
        | ⟨1, _⟩ => dropconnectReLUW1 N_tree N W₁_m α EF_tree EG_tree ⊙
            Matrix.of fun _ _ ↦ 1 - (p : ℝ)
        | ⟨2, _⟩ => dropconnectReLUW2 N_tree V_tree ⊙ Matrix.of fun _ _ ↦ 1 - (p : ℝ) := by
    funext j
    dsimp only [exp_w, w, dropconnectReLUCtxParams]
    rw [layerWeightSlice_vecHadamard_packNetParams, layerWeightSlice_packNetParams]
    fin_cases j <;> rfl
  have hb_eq : layerBiasSlice arch.dims (vecHadamard w exp_w) =
      dropconnectReLUB (d := d) N_tree N b₁_m := by
    funext j
    dsimp only [exp_w, w, dropconnectReLUCtxParams]
    rw [layerBiasSlice_vecHadamard_packNetParams]
    ext r
    simp only [Pi.one_apply, mul_one]
    rw [layerBiasSlice_packNetParams]
  rw [dropconnectNet_toFunF_expectedFilter_eq arch p hp w x,
    FeedforwardArch.paramEval_def, FeedforwardArch.toNet_def,
    arch.eval_toNetWith_eq_of_eq hW_eq hb_eq x]
  have hev := eval_reluArch3_with_filters (N := N) (M₀ := M₀) W₁_m b₁_m α EF_tree EG_tree V_tree
    (Matrix.of fun _ _ ↦ 1 - (p : ℝ)) (Matrix.of fun _ _ ↦ 1 - (p : ℝ))
    (Matrix.of fun _ _ ↦ 1 - (p : ℝ)) (fun u _ ↦ EF_tree u) (fun u _ ↦ EG_tree u) H_avg
    (fun u _ r c ↦ by simp only [Matrix.of_apply, EF_tree, castMatrix_apply]; exact hmatE_μ _ _ c)
    (fun u _ c ↦ by simp only [Matrix.of_apply, EG_tree]; exact hmatE_ν _ c c)
    (fun u r ↦ by simp only [Matrix.of_apply, H_avg, castMatrix_apply]; exact hexpF u r) x
  refine hev.trans ?_
  let g_avg : Γ.leaves → EuclideanSpace ℝ (Fin M₀) := fun ℓ ↦
    alphaNLeafEval relu relu W₁_m b₁_m 0 1 α N
      (castMatrix hfirst rfl (matExpect (μ ℓ))) (matExpect (ν ℓ))
      (fun _ ↦ castMatrix hfirst rfl (matExpect (μ ℓ))) (fun _ ↦ matExpect (ν ℓ)) x
  let g'_avg : Γ.leaves → EuclideanSpace ℝ (Fin (firstLayerDim ctx)) :=
    fun ℓ ↦ AlphaNPrecomp.leafAvgFilt Γ relu 0 1 α N μ ν ℓ x
  have hg_eq : ∀ ℓ r, (g_avg ℓ).ofLp r = (g'_avg ℓ).ofLp (Fin.cast hfirst.symm r) := fun ℓ r ↦ by
    dsimp only [g_avg, g'_avg]
    rw [AlphaNPrecomp.leafAvgFilt_def, alphaNLeafAvgFilt_def]
    exact alphaNLeafEval_cast_apply hfirst hact1 α (matExpect (μ ℓ)) (matExpect (ν ℓ))
      (fun _ ↦ matExpect (μ ℓ)) (fun _ ↦ matExpect (ν ℓ)) x r
  change ((N_tree : ℝ)⁻¹ • ∑ u : Fin N_tree, matVecMul (V_tree u ⊙ H_avg u)
    (g_avg (leafEquiv u))).ofLp 0 = _
  refine (tree_bridge_eval hfirst Γ hfull hdim_root_succ hdim_root_cast leafEquiv hchild_mem
    hσ_root hb_root hchild_leaf (fun u' hu' ↦ expF Γ Γ.root u' (Γ.mem_children.mp hu'))
    g_avg g'_avg hg_eq).trans ?_
  rw [AlphaNPrecomp.netAvgFilt_def, nnGammaXiAvgFilt_def, phiGammaDetRoot_def,
    phiVertexDet_nonleaf Γ hnot_leaf_root]
  refine congrArg (fun s ↦ (castDimVec (Γ.nodeLayerFin_succ_eq Γ.root)
    (applyActivation (ctx.net.σ (Γ.nodeLayerFin Γ.root))
      (((Γ.children Γ.root).card : ℝ)⁻¹ • s + ctx.net.b (Γ.nodeLayerFin Γ.root)))).ofLp
    ⟨0, by rw [Γ.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩) ?_
  exact Finset.sum_congr rfl fun u' _ ↦ by rw [phiVertexDet_leaf Γ (hchild_leaf u'.1 u'.2)]

end BridgeHelpers

private lemma unitCube_err_bounds_of_ball_err {d : ℕ} (ctx : FilteredBaseNet d)
    (hR_eq : (d : ℝ) + 1 ≤ ctx.R) (ζ : continuousSubmodule d) {ε ε' q : ℝ}
    (hε : 0 < ε) (hq : 1 ≤ q) (hε'_le : ε' ≤ ε / 4)
    (herr_cube : ∀ x ∈ unitCube d, |ctx.net.eval x - ζ.1 x| ≤ ε / 4)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hΩ_fin : (Set.univ : Set Ω).Finite)
    (f_rand : Ω → continuousSubmodule d) (f_avg : continuousSubmodule d)
    (f_rand_tree : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (f_avg_tree : EuclideanSpace ℝ (Fin d) → ℝ)
    (heval_ω : ∀ ω x, (f_rand ω).1 x = f_rand_tree ω x)
    (heval_avg : ∀ x, f_avg.1 x = f_avg_tree x)
    (hf_cont : ∀ ω, Continuous (f_rand_tree ω))
    (hf_meas : ∀ x, Measurable (fun ω ↦ f_rand_tree ω x))
    (hprob_ξ : P.real {ω | ε' < sSup ((fun x ↦ |f_rand_tree ω x - ctx.net.eval x|) ''
      Metric.closedBall 0 ctx.R)} < ε')
    (hLq_ξ : (∫ ω, (sSup ((fun x ↦ |f_rand_tree ω x - ctx.net.eval x|) ''
      Metric.closedBall 0 ctx.R)) ^ q ∂P) ^ (1 / q) < ε')
    (havg_ξ : sSup ((fun x ↦ |f_avg_tree x - ctx.net.eval x|) ''
      Metric.closedBall 0 ctx.R) < ε') :
    P.real {ω | ε < unitCubeSupSeminorm d (f_rand ω - ζ)} < ε ∧
      (∫ ω, (unitCubeSupSeminorm d (f_rand ω - ζ)) ^ q ∂P) ^ (1 / q) < ε ∧
      unitCubeSupSeminorm d (f_avg - ζ) < ε := by
  let target_base : continuousSubmodule d := ⟨ctx.net.eval, ctx.net.continuous_eval⟩
  let err_base : ℝ := unitCubeSupSeminorm d (target_base - ζ)
  have herr_base_nn : 0 ≤ err_base := apply_nonneg (unitCubeSupSeminorm d) _
  have herr_base_le : err_base ≤ ε / 4 :=
    compactSupSeminorm_le_of_forall (isCompact_unitCube d) (target_base - ζ)
      (by positivity) herr_cube
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ctx.R) :=
    isCompact_closedBall 0 ctx.R
  let supBall : continuousSubmodule d → ℝ := fun g ↦
    sSup ((fun x ↦ |g.1 x - ctx.net.eval x|) '' Metric.closedBall 0 ctx.R)
  have hsupBall_nn : ∀ g : continuousSubmodule d, 0 ≤ supBall g := fun g ↦
    le_csSup ((hK_cpt.image_of_continuousOn
      ((g.2.sub ctx.net.continuous_eval).abs.continuousOn)).bddAbove)
      ⟨0, by simp [Metric.mem_closedBall, ctx.hR.le], rfl⟩ |>.trans' (abs_nonneg _)
  have hcube_le_ball : ∀ g : continuousSubmodule d,
      unitCubeSupSeminorm d (g - target_base) ≤ supBall g := fun g ↦
    compactSupSeminorm_le_of_forall (isCompact_unitCube d) (g - target_base) (hsupBall_nn g)
      fun x hx ↦ le_csSup ((hK_cpt.image_of_continuousOn
        ((g.2.sub ctx.net.continuous_eval).abs.continuousOn)).bddAbove)
        ⟨x, Metric.closedBall_subset_closedBall hR_eq (unitCube_subset_closedBall d hx), rfl⟩
  have htri : ∀ g : continuousSubmodule d,
      unitCubeSupSeminorm d (g - ζ) ≤ supBall g + err_base := fun g ↦
    calc unitCubeSupSeminorm d (g - ζ)
        = unitCubeSupSeminorm d ((g - target_base) + (target_base - ζ)) := by
            rw [sub_add_sub_cancel]
      _ ≤ unitCubeSupSeminorm d (g - target_base) + err_base := map_add_le_add _ _ _
      _ ≤ supBall g + err_base := add_le_add (hcube_le_ball g) le_rfl
  let U : Ω → ℝ := fun ω ↦ unitCubeSupSeminorm d (f_rand ω - ζ)
  let V : Ω → ℝ := fun ω ↦
    sSup ((fun x ↦ |f_rand_tree ω x - ctx.net.eval x|) '' Metric.closedBall 0 ctx.R)
  have hU_le_V : ∀ ω : Ω, U ω ≤ V ω + err_base := fun ω ↦ by
    have hV_eq : V ω = supBall (f_rand ω) := by
      dsimp only [V, supBall]; congr 1; ext y; simp only [Set.mem_image, heval_ω]
    rw [hV_eq]; exact htri (f_rand ω)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ apply_nonneg (unitCubeSupSeminorm d) _
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω ↦
    le_csSup ((hK_cpt.image_of_continuousOn
      (((hf_cont ω).sub ctx.net.continuous_eval).abs.continuousOn)).bddAbove)
      ⟨0, by simp [Metric.mem_closedBall, ctx.hR.le], rfl⟩ |>.trans' (abs_nonneg _)
  have hprob_out : P.real {ω | ε < U ω} < ε := by
    have hsub : {ω : Ω | ε < U ω} ⊆ {ω : Ω | ε' < V ω} := fun ω hω ↦ by
      have := hU_le_V ω; change ε < U ω at hω; change ε' < V ω; linarith [hε, hε'_le, herr_base_le]
    exact ((measureReal_mono hsub).trans_lt hprob_ξ).trans_le (hε'_le.trans (by linarith))
  have hLq_out : (∫ ω, (U ω) ^ q ∂P) ^ (1 / q) < ε := by
    let q_enn : ℝ≥0∞ := ENNReal.ofReal q
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    have hq1 : 1 ≤ q_enn := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
    have hq0 : q_enn ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_top : q_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hU_meas : Measurable U := by
      have hU_eq : U = fun ω ↦ sSup ((fun x ↦ |f_rand_tree ω x - ζ.1 x|) '' unitCube d) := by
        ext ω; dsimp only [U]; rw [unitCubeSupSeminorm_apply]; congr 1; ext y
        simp only [Set.mem_image, Submodule.coe_sub, Pi.sub_apply, heval_ω]
      rw [hU_eq]
      exact measurable_sSup_compact_of_continuous (isCompact_unitCube d)
        (fun x _ ↦ continuous_abs.measurable.comp ((hf_meas x).sub measurable_const))
        (fun ω ↦ ((hf_cont ω).sub ζ.2).abs.continuousOn)
    have hV_meas : Measurable V := measurable_sSup_compact_of_continuous hK_cpt
      (fun x _ ↦ continuous_abs.measurable.comp ((hf_meas x).sub measurable_const))
      (fun ω ↦ ((hf_cont ω).sub ctx.net.continuous_eval).abs.continuousOn)
    have heLp_eq : ∀ (W : Ω → ℝ), Measurable W → (∀ ω, 0 ≤ W ω) →
        eLpNorm W q_enn P = ENNReal.ofReal ((∫ ω, (W ω) ^ q ∂P) ^ (1 / q)) := by
      intro W hWm hWnn
      obtain ⟨C, hC⟩ := (hΩ_fin.image W).bddAbove
      have hmem : MemLp W q_enn P := MemLp.of_bound hWm.aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hWnn ω)]
          exact hC (Set.mem_image_of_mem W (Set.mem_univ ω)))
      rw [hmem.eLpNorm_eq_integral_rpow_norm hq0 hq_top, ENNReal.toReal_ofReal hq_pos.le, one_div]
      refine congrArg ENNReal.ofReal (congrArg (· ^ q⁻¹) (integral_congr_ae
        (Eventually.of_forall fun ω ↦ ?_)))
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hWnn ω)]
    have hlp_le : eLpNorm U q_enn P ≤ eLpNorm V q_enn P + ENNReal.ofReal err_base := by
      have hmono : eLpNorm U q_enn P ≤ eLpNorm (fun ω ↦ V ω + err_base) q_enn P :=
        eLpNorm_mono_ae hU_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hU_nn ω),
            Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hV_nn ω) herr_base_nn)]
          exact hU_le_V ω)
      have hconst : eLpNorm (fun _ : Ω ↦ err_base) q_enn P = ENNReal.ofReal err_base := by
        rw [eLpNorm_const' err_base hq0 hq_top, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg herr_base_nn, measure_univ, ENNReal.one_rpow, mul_one]
      exact hmono.trans ((eLpNorm_add_le hq1).trans (add_le_add le_rfl hconst.le))
    rw [heLp_eq U hU_meas hU_nn, heLp_eq V hV_meas hV_nn, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) q) _) herr_base_nn]
      at hlp_le
    have hrpow_le : (∫ ω, (U ω) ^ q ∂P) ^ (1 / q) ≤
        (∫ ω, (V ω) ^ q ∂P) ^ (1 / q) + err_base :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hV_nn ω) q) _)
        herr_base_nn)).mp hlp_le
    linarith
  have havg_out : unitCubeSupSeminorm d (f_avg - ζ) < ε := by
    have h1 := htri f_avg
    have h2 : supBall f_avg =
        sSup ((fun x ↦ |f_avg_tree x - ctx.net.eval x|) '' Metric.closedBall 0 ctx.R) := by
      dsimp only [supBall]; congr 1; ext y; simp only [Set.mem_image, heval_avg]
    linarith
  exact ⟨hprob_out, hLq_out, havg_out⟩

end DropconnectReLUHelpers

/-! ### Proof of `co:dropconnect-relu-average` -/

section DropconnectReLUCorollary

/-- Corollary `co:dropconnect-relu-average` (`UADNNs.tex:312-328`): for every continuous function
`ζ : continuousSubmodule d`, every dropconnect probability `p < 1`, every `q ≥ 1`, and every
`ε > 0`, there exists a ReLU feedforward architecture `arch` (`IsReLUArch arch`) and parameter
vector `w` whose dropconnect network `dropconnectNet arch p hp` approximates `ζ` on `[0, 1]^d`
simultaneously in probability, in `L^q`, and under expectation-replacement. -/
theorem co_dropconnect_relu_average {d : ℕ} (ζ : continuousSubmodule d)
    (p : unitInterval) (hp : (p : ℝ) < 1) {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ (arch : FeedforwardArch d) (w : Fin (dropconnectNet arch p hp).n → ℝ),
      IsReLUArch arch ∧
      let net := dropconnectNet arch p hp
      net.P.real {ω | ε < unitCubeSupSeminorm d (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (unitCubeSupSeminorm d (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε ∧
      unitCubeSupSeminorm d (net.toFunF (vecHadamard w (expectedFilter net)) - ζ) < ε := by
  obtain ⟨M₀_raw, P₀_raw, hP₀_raw⟩ := ShallowNetwork.exists_eval_sub_lt_of_continuous
    continuous_relu relu_not_polynomial (isCompact_unitCube d) ζ.2 (by positivity : 0 < ε / 4)
  let M₀ : ℕ := max M₀_raw 1
  let P₀ : ShallowNetwork.Params d M₀ := P₀_raw.pad M₀
  have hP₀ : ∀ x ∈ unitCube d, |ShallowNetwork.eval relu P₀ x - ζ.1 x| < ε / 4 := fun x hx ↦ by
    dsimp only [P₀]; rw [ShallowNetwork.eval_pad relu P₀_raw (le_max_left M₀_raw 1) x]
    exact hP₀_raw x hx
  let ε' : ℝ := min (ε / 4) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_lt : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε / 4 := min_le_left _ _
  let p_symm : unitInterval := unitInterval.symm p
  let ctx : FilteredBaseNet d := reluCtx P₀ p hp hq
  have hL2 : ctx.net.L = 2 := rfl
  have hβ : ctx.β ≤ (1 - (p : ℝ)) / 2 := le_rfl
  let R_seq := constructRadii ctx
  have hR : ValidRadii ctx R_seq := validRadii_constructRadii ctx
  let Γ₀ := trivialTree ctx
  have hroot_leaf := trivialTree_root_mem_leaves ctx
  have hroot_lv := one_lt_trivialTree_level_root ctx hL2
  let m_triv := ctx.net.dims (Γ₀.nodeLayerFin Γ₀.root).succ
  let n_triv := ctx.net.dims (Γ₀.nodeLayerFin Γ₀.root).castSucc
  let P_tree : Measure (Fin m_triv × Fin n_triv → Bool) := bernoulliPiMeasure fun _ ↦ p_symm
  let F_tree := bernoulliMatF m_triv n_triv
  let μ_tree := P_tree.map F_tree
  have : IsProbabilityMeasure μ_tree :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bernoulliMatF _ _).aemeasurable).mpr
      inferInstance
  have hμ_tree_bin : ∀ᵐ A ∂μ_tree, ∀ r c, A r c = 0 ∨ A r c = 1 :=
    ae_binary_of_bernoulliPi_map p_symm F_tree (measurable_bernoulliMatF _ _)
      (bernoulliMatF_bin _ _)
  have hμ_tree_prob : ∀ r c, ctx.β ≤ μ_tree.real {A | A r c = 1} := fun r c ↦
    real_map_boolToReal_eq_one_ge p hp F_tree (measurable_bernoulliMatF _ _) (fun r c ↦ (r, c))
      (fun _ _ _ ↦ rfl) r c
  obtain ⟨N₀_tree, hN₀_tree⟩ := lem_propprob_inheritance hR Γ₀ Γ₀.root hroot_leaf hroot_lv
    μ_tree hμ_tree_bin hμ_tree_prob (by positivity : 0 < ε' / 4) hε'_pos
    (trivialTree_apProp ctx hR hε'_pos (by positivity : 0 < ε' / 4) (by linarith))
  let N_tree : ℕ := max N₀_tree 1
  have hN_tree_pos : 0 < N_tree := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let Γ := attachBerTrivialTree ctx hL2 N_tree p hp hβ
  obtain ⟨δ, hδ_pos, hap⟩ := hN₀_tree N_tree (le_max_left _ _) Γ attachChildren_isMuInputCopy
  have hnot_leaf_root := attachBerTrivialTree_not_leaf_root hL2 N_tree p hp hβ hN_tree_pos
  have hfull := attachBerTrivialTree_isFull hL2 N_tree p hp hβ hN_tree_pos
  have hchild_leaf := attachBerTrivialTree_child_leaf hL2 N_tree p hp hβ
  let leafEquiv : Fin N_tree ≃ Γ.leaves :=
    attachBerTrivialTreeLeafEquiv hL2 N_tree p hp hβ hN_tree_pos
  have hchild_mem : ∀ u : Fin N_tree, (leafEquiv u).1 ∈ Γ.children Γ.root :=
    attachBerTrivialTree_child_mem hL2 N_tree p hp hβ
  let map_μ := bernoulliMatF (firstLayerDim ctx) d
  let map_ν : (Fin d → Bool) → Matrix (Fin d) (Fin d) ℝ :=
    fun b ↦ Matrix.of fun _ c ↦ boolToReal (b c)
  have hmap_μ : Measurable map_μ := measurable_bernoulliMatF (firstLayerDim ctx) d
  have hmap_ν : Measurable map_ν :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun c ↦
      measurable_boolToReal.comp (measurable_pi_apply c)
  let μ : Γ.leaves → Measure (Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ) :=
    fun _ ↦ (bernoulliPiMeasure fun _ ↦ p_symm).map map_μ
  let ν : Γ.leaves → Measure (Matrix (Fin d) (Fin d) ℝ) :=
    fun _ ↦ (bernoulliPiMeasure fun _ ↦ p_symm).map map_ν
  have : ∀ ℓ, IsProbabilityMeasure (μ ℓ) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff hmap_μ.aemeasurable).mpr inferInstance
  have : ∀ ℓ, IsProbabilityMeasure (ν ℓ) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff hmap_ν.aemeasurable).mpr inferInstance
  have hμ_bin : ∀ ℓ, ∀ᵐ A ∂(μ ℓ), ∀ r c, A r c = 0 ∨ A r c = 1 := fun _ ↦
    ae_binary_of_bernoulliPi_map p_symm map_μ hmap_μ (bernoulliMatF_bin _ _)
  have hν_bin : ∀ ℓ, ∀ᵐ A ∂(ν ℓ), ∀ r c, A r c = 0 ∨ A r c = 1 := fun _ ↦
    ae_binary_of_bernoulliPi_map p_symm map_ν hmap_ν fun _ _ _ ↦ boolToReal_zero_or_one _
  have hμ_prob : ∀ ℓ r c, ctx.β ≤ (μ ℓ).real {A | A r c = 1} := fun _ r c ↦
    real_map_boolToReal_eq_one_ge p hp map_μ hmap_μ (fun r c ↦ (r, c)) (fun _ _ _ ↦ rfl) r c
  have hν_prob : ∀ ℓ r c, ctx.β ≤ (ν ℓ).real {A | A r c = 1} := fun _ r c ↦
    real_map_boolToReal_eq_one_ge p hp map_ν hmap_ν (fun _ c ↦ c) (fun _ _ _ ↦ rfl) r c
  have h_ex_relu := example_zeroth_layer_relu
  have hQ_dir : 4 * (|(0 : ℝ)| + |(1 : ℝ)|) / |(0 : ℝ) + 1| < ctx.Q := by
    rw [h_ex_relu.2.2.2.2]; dsimp only [ctx]; rw [reluCtx_Q]; norm_num
  obtain ⟨α₀, hα₀_pos, N₀, _, hmain⟩ := th_main_average ctx hR hε'_pos hε'_lt Γ hfull
    hδ_pos hap μ ν hμ_bin hν_bin hμ_prob hν_prob continuous_relu h_ex_relu.1 h_ex_relu.2.1
    h_ex_relu.2.2.1 h_ex_relu.2.2.2.1 hQ_dir
  let α : ℝ := α₀
  let N : ℕ := N₀
  let arch := reluArch3 d N_tree N M₀
  let dc := dropconnectNet arch p hp
  have hfirst : firstLayerDim ctx = M₀ := rfl
  have hact1 : firstLayerAct ctx = relu := by rw [firstLayerAct_def]; rfl
  have h_root_layer : Γ.nodeLayerFin Γ.root = ⟨1, by rw [hL2]; decide⟩ :=
    Fin.ext (by rw [Γ.nodeLayerFin_val, Γ.level_root]; change ctx.net.L - 1 = 1; omega)
  have h_triv_layer : Γ₀.nodeLayerFin Γ₀.root = ⟨1, by rw [hL2]; decide⟩ :=
    Fin.ext (by rw [Γ₀.nodeLayerFin_val, Γ₀.level_root]; change ctx.net.L - 1 = 1; omega)
  have hm_triv : m_triv = 1 := by dsimp only [m_triv]; rw [h_triv_layer]; rfl
  have hn_triv : n_triv = M₀ := by dsimp only [n_triv]; rw [h_triv_layer]; rfl
  have hdim_root_succ : ctx.net.dims (Γ.nodeLayerFin Γ.root).succ = 1 := by
    rw [h_root_layer]; rfl
  have hdim_root_cast : ctx.net.dims (Γ.nodeLayerFin Γ.root).castSucc = M₀ := by
    rw [h_root_layer]; rfl
  have hσ_root : ctx.net.σ (Γ.nodeLayerFin Γ.root) = id := by rw [h_root_layer]; rfl
  have hb_root : ctx.net.b (Γ.nodeLayerFin Γ.root) = 0 := by rw [h_root_layer]; rfl
  let π_Γ : dc.Ω → Γ.Ω := fun ω ↦ ((PUnit.unit : PUnit), fun (u : Fin N_tree)
      (rc : Fin m_triv × Fin n_triv) ↦
    ω ⟨reluArch3_a2, Fin.cast hm_triv rc.1, idxEquiv2 N_tree M₀ (u, Fin.cast hn_triv rc.2)⟩)
  have hπ_Γ : MeasurePreserving π_Γ dc.P Γ.P :=
    measurePreserving_dropconnectToTreeProj hm_triv hn_triv p
  let F_seq : Γ.leaves → Fin (2 * N) → dc.Ω → Matrix (Fin (firstLayerDim ctx)) (Fin d) ℝ :=
    fun ℓ i ω ↦ map_μ (fun rc ↦ ω ⟨reluArch3_a1,
      idxEquiv2 N_tree M₀ (leafEquiv.symm ℓ, Fin.cast hfirst rc.1),
      idxEquiv3 N_tree N d (leafEquiv.symm ℓ, i, rc.2)⟩)
  let G_seq : Γ.leaves → Fin (2 * N) → dc.Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ℓ i ω ↦ map_ν (fun c ↦ ω ⟨reluArch3_a0,
      idxEquiv3 N_tree N d (leafEquiv.symm ℓ, i, c), c⟩)
  let Ξ : AlphaNPrecomp Γ relu 0 1 α N μ ν :=
    { Ω := dc.Ω, P := dc.P, π_Γ := π_Γ, hπ_Γ := hπ_Γ, F_seq := F_seq, G_seq := G_seq,
      sample := fun ℓ ↦ isAlphaNLeafSample_dropconnect hfirst p (leafEquiv.symm ℓ) }
  have hmain_αN := hmain α hα₀_pos (le_rfl : α ≤ α₀) N (le_rfl : N₀ ≤ N)
  obtain ⟨hprob_ξ, hLq_ξ⟩ := hmain_αN.1 Ξ
  have havg_ξ := hmain_αN.2
  have hmatE_μ : ∀ ℓ r c, matExpect (μ ℓ) r c = 1 - (p : ℝ) := fun _ r c ↦
    matExpect_map_boolToReal p map_μ hmap_μ (fun r c ↦ (r, c)) (fun _ _ _ ↦ rfl) r c
  have hmatE_ν : ∀ ℓ r c, matExpect (ν ℓ) r c = 1 - (p : ℝ) := fun _ r c ↦
    matExpect_map_boolToReal p map_ν hmap_ν (fun _ c ↦ c) (fun _ _ _ ↦ rfl) r c
  let w := dropconnectReLUCtxParams ctx hfirst Γ hdim_root_succ hdim_root_cast
    leafEquiv hchild_mem α μ ν (N := N)
  have heval_ω : ∀ ω : dc.Ω, ∀ x : EuclideanSpace ℝ (Fin d),
      (dc.evalRandom w ω).1 x = Ξ.netEval hfull ω x := fun ω x ↦
    dropconnect_evalRandom_eq_netEval hfirst Γ hfull hdim_root_succ hdim_root_cast leafEquiv
      hchild_mem hσ_root hb_root hchild_leaf p hp hact1 hnot_leaf_root dc.P π_Γ hπ_Γ
      F_seq G_seq Ξ.sample
      (fun (ω₁ : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
          Fin (arch.dims j.castSucc)) → Bool) u i r c ↦ by
        dsimp only [F_seq, map_μ]
        rw [bernoulliMatF_apply]
        have hR' :
            dropconnectMat arch.dims ω₁ reluArch3_a1
              (idxEquiv2 N_tree M₀ (u, r)) (idxEquiv3 N_tree N d (u, i, c)) =
            boolToReal (ω₁ ⟨reluArch3_a1,
              idxEquiv2 N_tree M₀ (u, r), idxEquiv3 N_tree N d (u, i, c)⟩) :=
          dropconnectMat_apply arch.dims ω₁ reluArch3_a1 _ _
        refine (congrArg (fun k :
            Fin (arch.dims reluArch3_a1.succ) ×
            Fin (arch.dims reluArch3_a1.castSucc) ↦
            boolToReal (ω₁ ⟨reluArch3_a1, k⟩))
          (Prod.ext
            (congrArg (idxEquiv2 N_tree M₀)
              (Prod.ext (leafEquiv.symm_apply_apply u) (Fin.ext rfl)))
            (congrArg (idxEquiv3 N_tree N d)
              (Prod.ext (leafEquiv.symm_apply_apply u) rfl)))).trans hR'.symm)
      (fun ω₁ u i c ↦ rfl)
      (fun (ω₁ : ((j : Fin arch.L) × Fin (arch.dims j.succ) ×
          Fin (arch.dims j.castSucc)) → Bool) u r ↦ by
        have hL :
            Γ.F Γ.root (leafEquiv u).1 (Γ.mem_children.mp (hchild_mem u)) (π_Γ ω₁)
              (Fin.cast hdim_root_succ.symm 0) (Fin.cast hdim_root_cast.symm r) =
            boolToReal (ω₁ ⟨reluArch3_a2, Fin.cast hm_triv (Fin.cast hm_triv.symm 0),
              idxEquiv2 N_tree M₀ (u, Fin.cast hn_triv (Fin.cast hn_triv.symm r))⟩) :=
          attachBerTrivialTree_F_root_apply hL2 N_tree p hp hβ hm_triv hn_triv u
            (Γ.mem_children.mp (hchild_mem u)) (π_Γ ω₁) 0 r
            (h_root_succ := hdim_root_succ) (h_root_cast := hdim_root_cast)
        have hR' :
            dropconnectMat arch.dims ω₁ reluArch3_a2
              (Fin.cast reluArch3_dim2_succ.symm 0) (idxEquiv2 N_tree M₀ (u, r)) =
            boolToReal (ω₁ ⟨reluArch3_a2, Fin.cast reluArch3_dim2_succ.symm 0,
              idxEquiv2 N_tree M₀ (u, r)⟩) :=
          dropconnectMat_apply arch.dims ω₁ reluArch3_a2 _ _
        exact hL.trans ((congrArg (fun k :
            Fin (arch.dims reluArch3_a2.succ) ×
            Fin (arch.dims reluArch3_a2.castSucc) ↦
            boolToReal (ω₁ ⟨reluArch3_a2, k⟩))
          (Prod.ext (Fin.ext rfl)
            (congrArg (idxEquiv2 N_tree M₀) (Prod.ext rfl (Fin.ext rfl))))).trans
          hR'.symm))
      ω x
  have heval_avg : ∀ x : EuclideanSpace ℝ (Fin d),
      (dc.toFunF (vecHadamard w (expectedFilter dc))).1 x =
        AlphaNPrecomp.netAvgFilt Γ hfull relu 0 1 α N μ ν x := fun x ↦
    dropconnect_toFunF_eq_netAvgFilt hfirst Γ hfull hdim_root_succ hdim_root_cast leafEquiv
      hchild_mem hσ_root hb_root hchild_leaf p hp hact1 hnot_leaf_root
      hmatE_μ hmatE_ν
      (fun u r ↦ attachBerTrivialTree_expF_root hL2 N_tree p hp hβ hm_triv hn_triv u
        (Γ.mem_children.mp (hchild_mem u)) 0 r
        (h_root_succ := hdim_root_succ) (h_root_cast := hdim_root_cast))
      x
  have hΩ_fin : (Set.univ : Set dc.Ω).Finite := by
    dsimp only [dc]; rw [dropconnectNet_Omega]; exact Set.finite_univ
  have herr_cube : ∀ x ∈ unitCube d, |ctx.net.eval x - ζ.1 x| ≤ ε / 4 := fun x hx ↦ by
    change |(FeedforwardNet.ofShallowParams relu continuous_relu P₀).eval x - ζ.1 x| ≤ ε / 4
    rw [FeedforwardNet.eval_ofShallowParams]; exact (hP₀ x hx).le
  obtain ⟨hprob_out, hLq_out, havg_out⟩ := unitCube_err_bounds_of_ball_err ctx le_rfl ζ hε hq
    hε'_le herr_cube dc.P hΩ_fin (fun ω ↦ dc.evalRandom w ω)
    (dc.toFunF (vecHadamard w (expectedFilter dc)))
    (Ξ.netEval hfull) (AlphaNPrecomp.netAvgFilt Γ hfull relu 0 1 α N μ ν)
    heval_ω heval_avg (Ξ.continuous_netEval hfull continuous_relu)
    (Ξ.measurable_netEval hfull continuous_relu) hprob_ξ hLq_ξ havg_ξ
  exact ⟨arch, w, isReLUArch_reluArch3 d N_tree N M₀, hprob_out, hLq_out, havg_out⟩

/-- Existential-in-dropout-rate variant of `co_dropconnect_relu_average` (`UADNNs.tex:312-328`),
witnessed at fair dropconnect rate `p = 1 / 2`. -/
theorem co_dropconnect_relu_average_exists {d : ℕ} (ζ : continuousSubmodule d)
    {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ (p : unitInterval) (hp : (p : ℝ) < 1) (arch : FeedforwardArch d)
      (w : Fin (dropconnectNet arch p hp).n → ℝ),
      0 < (p : ℝ) ∧ IsReLUArch arch ∧
      let net := dropconnectNet arch p hp
      net.P.real {ω | ε < unitCubeSupSeminorm d (net.evalRandom w ω - ζ)} < ε ∧
      (∫ ω, (unitCubeSupSeminorm d (net.evalRandom w ω - ζ)) ^ q ∂net.P) ^ (1 / q) < ε ∧
      unitCubeSupSeminorm d (net.toFunF (vecHadamard w (expectedFilter net)) - ζ) < ε := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (pHalf : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨arch, w, hrelu, h1, h2, h3⟩ := co_dropconnect_relu_average ζ pHalf hp hq hε
  exact ⟨pHalf, hp, arch, w, by change (0 : ℝ) < 1 / 2; norm_num, hrelu, h1, h2, h3⟩

end DropconnectReLUCorollary

end Papers.arxiv_2012_10351
