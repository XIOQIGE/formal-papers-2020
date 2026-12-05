module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Sun, Tiantian Fang, Alex Schwing,
   "Towards a Better Global Loss Landscape of GANs", arXiv:2011.04926 (v1),
   https://arxiv.org/abs/2011.04926. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04926.RelativisticLandscape

import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.LinearCombination

/-!
# Parameter-Space GAN Loss Landscape, Non-Saturating Objectives, and EMA Iterates

Formalization of the parameter-space loss landscape for Separable-GANs and Relativistic-Pairing
GANs (Section 4.2 and Appendix K of Sun, Fang, and Schwing, *Towards a Better Global Loss
Landscape of GANs*, `arXiv:2011.04926v1`), together with the non-saturating alternating objectives
and Exponential Moving Average (EMA) generator recursion from Appendix E, under standard Lean
axioms.

## Main declarations

- `genBatch`, `genPreimage`, `DiscRepresAssumption`, `GenRepresAssumption1`,
  `GenPathKeepingAssumption`: batch generator evaluation map, generator parameter fiber
  `G^{-1}(Y; Z, \mathcal{W})`, discriminator representation power assumption, generator
  representation power assumption, and generator path-keeping assumption.
- `discRepresAssumption_of_exact_card`, `exists_param_eq_on_finset_of_discRepresAssumption`,
  `exists_param_eq_on_samples_of_discRepresAssumption`: equivalence of `DiscRepresAssumption` with
  fixed-size `m`-point interpolation when `d ≥ 1`, and finite-set / two-batch interpolation.
- `paramSepDiscObj`, `paramSepLoss`, `paramRpDiscObj`, `paramRpLoss`,
  `paramSepLoss_eq_empSepLoss`, `paramSepLoss_eq_of_mem_genPreimage`,
  `paramRpLoss_eq_empRpLoss`, `paramRpLoss_eq_of_mem_genPreimage`: parameter-space Separable-GAN
  and RpGAN objectives and exact value correspondence with the function-space losses.
- `isGlobalMin_paramSepLoss_iff`, `not_isGlobalMinReachable_paramSepLoss_of_mem_genPreimage`,
  `exists_finset_not_isGlobalMinReachable_paramSepLoss`, `prop_paramSepLoss_not_gmr`: global
  minima of `paramSepLoss` and existence of at least `n^n - n!` distinct parameter values in
  `\mathcal{W}` that are not global-min-reachable.
- `isGlobalMin_paramRpLoss_iff`, `isGlobalMinReachable_paramRpLoss_of_mem`, `prop_paramRpLoss_gmr`:
  global minima of `paramRpLoss` and global-min-reachability of every `w \in \mathcal{W}`, together
  with concrete specializations to JS-GAN, LS-GAN, RS-GAN, Rp-Hinge-GAN, and Rp-LS-GAN.
- `SupervisedConvexLossGMRProp`, `supervisedEmpiricalLoss`,
  `fullSpace_gmr_paramRpLoss_and_not_gmr_paramSepLoss`: supervised convex loss GMR property and
  full-space (`\mathcal{W} = W`) global-min-reachability transfer.
- `nonSatRpDiscObj`, `nonSatRpGenObj`, `hingeDiscObj`, `hingeGenObj`, `rpHingeDiscObj`,
  `rpHingeGenObj`, `lsDiscObj`, `lsGenObj`, `rpLsDiscObj`, `rpLsGenObj`, `emaGenSeq`,
  `emaGenSeq_eq_sum`, `emaWeights_sum_eq_one`, `norm_emaGenSeq_sub_le`: non-saturating and
  alternating GAN objectives and Exponential Moving Average generator iterates.

## Source correspondence

- `sec3_main_resut.tex:129-143`, `append4_d_param.tex:25-54, 315-321`: `genBatch`, `genPreimage`,
  `DiscRepresAssumption`, `discRepresAssumption_of_exact_card`,
  `exists_param_eq_on_finset_of_discRepresAssumption`, `GenRepresAssumption1`,
  `GenPathKeepingAssumption`.
- `sec3_main_resut.tex:153-175`, `append4_d_param.tex:59-80, 279-413`: `paramSepDiscObj`,
  `paramSepLoss`, `paramRpDiscObj`, `paramRpLoss`, `paramSepLoss_eq_empSepLoss`,
  `paramRpLoss_eq_empRpLoss`, `isGlobalMin_paramSepLoss_iff`,
  `not_isGlobalMinReachable_paramSepLoss_of_mem_genPreimage`,
  `exists_finset_not_isGlobalMinReachable_paramSepLoss`, `prop_paramSepLoss_not_gmr`,
  `isGlobalMin_paramRpLoss_iff`, `isGlobalMinReachable_paramRpLoss_of_mem`, `prop_paramRpLoss_gmr`.
- `append4_d_param.tex:206-274`: `SupervisedConvexLossGMRProp`, `supervisedEmpiricalLoss`,
  `fullSpace_gmr_paramRpLoss_and_not_gmr_paramSepLoss`.
- `append2c_real_experiments.tex:12-26, 104-118, 129-164, 207-239`: `nonSatRpDiscObj`,
  `nonSatRpGenObj`, `hingeDiscObj`, `hingeGenObj`, `rpHingeDiscObj`, `rpHingeGenObj`,
  `lsDiscObj`, `lsGenObj`, `rpLsDiscObj`, `rpLsGenObj`, `emaGenSeq`, `emaGenSeq_eq_sum`,
  `emaWeights_sum_eq_one`, `norm_emaGenSeq_sub_le`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2011_04926

/-! ### Section 1: Parameter-space setup and representation / path-keeping assumptions -/

/-- Batch evaluation of a parameterized generator family
`G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)` on a latent batch
`Z : Fin n → EuclideanSpace ℝ (Fin dz)`, mapping `w : W` to `(G_w(z_1), \dots, G_w(z_n))`. -/
def genBatch {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ G w (Z i)

lemma genBatch_def {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    genBatch G Z w = fun i ↦ G w (Z i) := by rfl

@[simp]
theorem genBatch_apply {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (i : Fin n) :
    genBatch G Z w i = G w (Z i) := by rfl

theorem continuous_genBatch {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    (Z : Fin n → EuclideanSpace ℝ (Fin dz))
    (hG : ∀ i : Fin n, Continuous (fun w : W ↦ G w (Z i))) :
    Continuous (genBatch G Z) :=
  continuous_pi hG

/-- The generator parameter fiber
`G^{-1}(Y; Z, \mathcal{W}) = \{w \in \mathcal{W} \mid \forall i, G_w(z_i) = y_i\}`
over a target sample batch `Y : Fin n → EuclideanSpace ℝ (Fin d)` inside `Wset : Set W`. -/
def genPreimage {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) : Set W :=
  {w ∈ Wset | genBatch G Z w = Y}

lemma genPreimage_def {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    genPreimage G Z Wset Y = {w ∈ Wset | genBatch G Z w = Y} := by rfl

@[simp]
theorem mem_genPreimage_iff {W : Type*} {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} {Wset : Set W}
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} {w : W} :
    w ∈ genPreimage G Z Wset Y ↔ w ∈ Wset ∧ genBatch G Z w = Y := by rfl

theorem genPreimage_subset {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    genPreimage G Z Wset Y ⊆ Wset := fun _ hw ↦ hw.1

theorem genBatch_eq_of_mem_genPreimage {W : Type*} {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} {Wset : Set W}
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} {w : W}
    (hw : w ∈ genPreimage G Z Wset Y) : genBatch G Z w = Y := hw.2

theorem disjoint_genPreimage_of_ne {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W)
    {Y₁ Y₂ : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y₁ ≠ Y₂) :
    Disjoint (genPreimage G Z Wset Y₁) (genPreimage G Z Wset Y₂) := by
  rw [Set.disjoint_left]
  exact fun _ hw₁ hw₂ ↦ hY (hw₁.2.symm.trans hw₂.2)

/-- Discriminator representation power assumption up to `m` points (with `m = 2 * n` in the paper):
for any `k ≤ m`, any `k` distinct vectors `v_1, \dots, v_k \in \mathbb{R}^d`, and any scalar targets
`b_1, \dots, b_k \in \mathbb{R}`, there exists a parameter `\theta \in \Theta` such that
`f_\theta(v_i) = b_i` for all `i`. -/
def DiscRepresAssumption {Θ : Type*} {d : ℕ}
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) : Prop :=
  ∀ (k : ℕ), k ≤ m → ∀ (v : Fin k → EuclideanSpace ℝ (Fin d)), Function.Injective v →
    ∀ (b : Fin k → ℝ), ∃ θ : Θ, ∀ i : Fin k, f θ (v i) = b i

lemma discRepresAssumption_def {Θ : Type*} {d : ℕ}
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) :
    DiscRepresAssumption f m =
      (∀ (k : ℕ), k ≤ m → ∀ (v : Fin k → EuclideanSpace ℝ (Fin d)), Function.Injective v →
        ∀ (b : Fin k → ℝ), ∃ θ : Θ, ∀ i : Fin k, f θ (v i) = b i) := by rfl

theorem DiscRepresAssumption.mono {Θ : Type*} {d m₁ m₂ : ℕ}
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : DiscRepresAssumption f m₂) (hm : m₁ ≤ m₂) : DiscRepresAssumption f m₁ :=
  fun k hk ↦ h k (hk.trans hm)

theorem DiscRepresAssumption.nonempty {Θ : Type*} {d m : ℕ}
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (h : DiscRepresAssumption f m) : Nonempty Θ := by
  rcases h 0 (Nat.zero_le m) Fin.elim0 (Function.injective_of_subsingleton _) Fin.elim0 with ⟨θ, _⟩
  exact ⟨θ⟩

/-- In `\mathbb{R}^d` with `d ≥ 1`, any finite family `v : Fin k → EuclideanSpace ℝ (Fin d)` omits
at least one vector `x : EuclideanSpace ℝ (Fin d)`. -/
private theorem exists_not_mem_range_of_one_le_dim {k d : ℕ} (hd : 1 ≤ d)
    (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin k, v i ≠ x := by
  let i₀ : Fin d := ⟨0, hd⟩
  let M : ℝ := (∑ j : Fin k, |v j i₀|) + 1
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ M), fun i hEq ↦ ?_⟩
  have hcoord : v i i₀ = M := congrFun (congrArg WithLp.ofLp hEq) i₀
  have hle_abs : v i i₀ ≤ |v i i₀| := le_abs_self (v i i₀)
  have hle_sum : |v i i₀| ≤ ∑ j : Fin k, |v j i₀| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j i₀)) (Finset.mem_univ i)
  dsimp [M] at hcoord
  linarith

/-- One-step downward reduction for exact-cardinality interpolation when `d ≥ 1`. -/
private theorem interp_pred_of_interp_succ {Θ : Type*} {d k : ℕ} (hd : 1 ≤ d)
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hsucc : ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin d)), Function.Injective v →
      ∀ (b : Fin (k + 1) → ℝ), ∃ θ : Θ, ∀ i : Fin (k + 1), f θ (v i) = b i) :
    ∀ (v : Fin k → EuclideanSpace ℝ (Fin d)), Function.Injective v →
      ∀ (b : Fin k → ℝ), ∃ θ : Θ, ∀ i : Fin k, f θ (v i) = b i := by
  intro v hv b
  rcases exists_not_mem_range_of_one_le_dim hd v with ⟨x, hx⟩
  let v' : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc v x
  let b' : Fin (k + 1) → ℝ := Fin.snoc b 0
  have hv'_inj : Function.Injective v' := by
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · rfl
    · exfalso; dsimp [v'] at hij; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact hx j' hij.symm
    · exfalso; dsimp [v'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact hx i' hij
    · dsimp [v'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hv hij)
  rcases hsucc v' hv'_inj b' with ⟨θ, hθ⟩
  exact ⟨θ, fun i ↦ by simpa [v', b', Fin.snoc_castSucc] using hθ i.castSucc⟩

/-- When `d ≥ 1`, exact `m`-point interpolation implies `DiscRepresAssumption f m` for all
`k ≤ m`. -/
theorem discRepresAssumption_of_exact_card {Θ : Type*} {d m : ℕ} (hd : 1 ≤ d)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hexact : ∀ (v : Fin m → EuclideanSpace ℝ (Fin d)), Function.Injective v →
      ∀ (b : Fin m → ℝ), ∃ θ : Θ, ∀ i : Fin m, f θ (v i) = b i) :
    DiscRepresAssumption f m := by
  have haux : ∀ (r k : ℕ), k + r = m →
      ∀ (v : Fin k → EuclideanSpace ℝ (Fin d)), Function.Injective v →
        ∀ (b : Fin k → ℝ), ∃ θ : Θ, ∀ i : Fin k, f θ (v i) = b i := by
    intro r
    induction r with
    | zero => intro k hk; rw [Nat.add_zero] at hk; subst hk; exact hexact
    | succ r ih => intro k hk; exact interp_pred_of_interp_succ hd f (ih (k + 1) (by omega))
  exact fun k hk ↦ haux (m - k) k (Nat.add_sub_of_le hk)

/-- Under `DiscRepresAssumption f m`, any target function `g : EuclideanSpace ℝ (Fin d) → ℝ` can be
matched exactly on any finite set `S` of cardinality `S.card ≤ m`. -/
theorem exists_param_eq_on_finset_of_discRepresAssumption {Θ : Type*} {d m : ℕ}
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : DiscRepresAssumption f m)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.card ≤ m)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ θ : Θ, ∀ z ∈ S, f θ z = g z := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let v : Fin S.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  have hv_inj : Function.Injective v := Subtype.val_injective.comp e.injective
  let b : Fin S.card → ℝ := fun i ↦ g (v i)
  rcases hf S.card hS v hv_inj b with ⟨θ, hθ⟩
  refine ⟨θ, fun z hz ↦ ?_⟩
  have hval : v (e.symm ⟨z, hz⟩) = z := by change (e (e.symm ⟨z, hz⟩)).1 = z; simp
  have h1 := hθ (e.symm ⟨z, hz⟩)
  dsimp [b] at h1
  rwa [hval] at h1

/-- Under `DiscRepresAssumption f (2 * n)`, for any real sample batch `X`, generated sample batch
`Y`, and target function `g : EuclideanSpace ℝ (Fin d) → ℝ`, there exists `\theta^* \in \Theta`
agreeing with `g` on all `X_i` and all `Y_i`. -/
theorem exists_param_eq_on_samples_of_discRepresAssumption {Θ : Type*} {n d : ℕ}
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : DiscRepresAssumption f (2 * n))
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ θ : Θ, (∀ i : Fin n, f θ (X i) = g (X i)) ∧ (∀ i : Fin n, f θ (Y i) = g (Y i)) := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X ∪ Finset.univ.image Y
  have hS_card : S.card ≤ 2 * n := by
    calc
      S.card ≤ (Finset.univ.image X).card + (Finset.univ.image Y).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by simp [two_mul]
  rcases exists_param_eq_on_finset_of_discRepresAssumption hf S hS_card g with ⟨θ, hθ⟩
  refine ⟨θ, fun i ↦ hθ (X i) ?_, fun i ↦ hθ (Y i) ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ i))

/-- Generator representation power assumption in `\mathcal{W}`: for any `n` distinct latent vectors
`z_1, \dots, z_n \in \mathbb{R}^{d_z}` and any target outputs `y_1, \dots, y_n \in \mathbb{R}^d`,
the fiber `G^{-1}(Y; Z, \mathcal{W})` is nonempty. -/
def GenRepresAssumption1 {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (Wset : Set W) : Prop :=
  ∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
    ∀ (Y : Fin n → EuclideanSpace ℝ (Fin d)), (genPreimage G Z Wset Y).Nonempty

lemma genRepresAssumption1_def {W : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (Wset : Set W) :
    GenRepresAssumption1 (n := n) G Wset =
      (∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
        ∀ (Y : Fin n → EuclideanSpace ℝ (Fin d)), (genPreimage G Z Wset Y).Nonempty) := by rfl

theorem GenRepresAssumption1.mono {W : Type*} {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset₁ Wset₂ : Set W} (h : GenRepresAssumption1 (n := n) G Wset₁) (hsub : Wset₁ ⊆ Wset₂) :
    GenRepresAssumption1 (n := n) G Wset₂ := by
  intro Z hZ Y
  rcases h Z hZ Y with ⟨w, hwW, hwY⟩
  exact ⟨w, hsub hwW, hwY⟩

/-- Generator path-keeping assumption: for any `n` distinct latent vectors
`z_1, \dots, z_n \in \mathbb{R}^{d_z}`, any continuous sample path
`\gamma_Y : C(\mathbb{R}, (\mathrm{Fin}\ n \to \mathbb{R}^d))`, and any initial parameter
`w_0 \in G^{-1}(\gamma_Y(0); Z, \mathcal{W})`, there exists a continuous parameter path
`\gamma_w : C(\mathbb{R}, W)` starting at `\gamma_w(0) = w_0` such that
`G_{\gamma_w(t)}(Z) = \gamma_Y(t)` for all `t \in [0, 1]`. -/
def GenPathKeepingAssumption {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (Wset : Set W) : Prop :=
  ∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
    ∀ (γY : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))) (w₀ : W),
      w₀ ∈ genPreimage G Z Wset (γY 0) →
      ∃ γw : C(ℝ, W), γw 0 = w₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, genBatch G Z (γw t) = γY t

lemma genPathKeepingAssumption_def {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (Wset : Set W) :
    GenPathKeepingAssumption (n := n) G Wset =
      (∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
        ∀ (γY : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))) (w₀ : W),
          w₀ ∈ genPreimage G Z Wset (γY 0) →
          ∃ γw : C(ℝ, W), γw 0 = w₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, genBatch G Z (γw t) = γY t) := by
  rfl

/-! ### Section 2: Parameter-space GAN objectives and function-space value correspondence -/

/-- Parameter-space Separable-GAN inner discriminator objective
`\mathcal{L}_{\mathrm{sep}}(w; \theta) =
  \frac{1}{2n} \sum_{i=1}^n (h_1(f_\theta(x_i)) + h_2(-f_\theta(G_w(z_i))))`. -/
def paramSepDiscObj {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (h₁ (f θ (X i)) + h₂ (-f θ (G w (Z i))))

lemma paramSepDiscObj_def {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    paramSepDiscObj h₁ h₂ G f X Z w θ =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (h₁ (f θ (X i)) + h₂ (-f θ (G w (Z i)))) := by rfl

/-- Parameter-space Separable-GAN outer loss
`\varphi_{\mathrm{sep}}(w) = \sup_{\theta \in \Theta} \mathcal{L}_{\mathrm{sep}}(w; \theta)`. -/
def paramSepLoss {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) : ℝ :=
  sSup (Set.range (paramSepDiscObj h₁ h₂ G f X Z w))

lemma paramSepLoss_def {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramSepLoss h₁ h₂ G f X Z w = sSup (Set.range (paramSepDiscObj h₁ h₂ G f X Z w)) := by rfl

/-- Parameter-space RpGAN inner discriminator objective
`\mathcal{L}_{\mathrm{R}}(w; \theta) =
  \frac{1}{n} \sum_{i=1}^n h(f_\theta(x_i) - f_\theta(G_w(z_i)))`. -/
def paramRpDiscObj {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (X i) - f θ (G w (Z i)))

lemma paramRpDiscObj_def {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    paramRpDiscObj h G f X Z w θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (X i) - f θ (G w (Z i))) := by rfl

/-- Parameter-space RpGAN outer loss
`\varphi_{\mathrm{R}}(w) = \sup_{\theta \in \Theta} \mathcal{L}_{\mathrm{R}}(w; \theta)`. -/
def paramRpLoss {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) : ℝ :=
  sSup (Set.range (paramRpDiscObj h G f X Z w))

lemma paramRpLoss_def {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramRpLoss h G f X Z w = sSup (Set.range (paramRpDiscObj h G f X Z w)) := by rfl

/-- Under `∀ θ, Continuous (f θ)` and `DiscRepresAssumption f (2 * n)`, the set of discriminator
values achieved by `paramSepDiscObj h₁ h₂ G f X Z w` over `\Theta` equals the set of values achieved
by `empSepDiscObj h₁ h₂ X (genBatch G Z w)` over `C(\mathbb{R}^d, \mathbb{R})`. -/
theorem range_paramSepDiscObj_eq {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    Set.range (paramSepDiscObj h₁ h₂ G f X Z w) =
      Set.range (empSepDiscObj h₁ h₂ X (genBatch G Z w)) := by
  ext v
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨⟨f θ, hf_cont θ⟩, ?_⟩
    rw [empSepDiscObj_def, paramSepDiscObj_def]
    rfl
  · rintro ⟨fHat, rfl⟩
    rcases exists_param_eq_on_samples_of_discRepresAssumption hf_repres X (genBatch G Z w) fHat with
      ⟨θStar, hθX, hθY⟩
    refine ⟨θStar, ?_⟩
    rw [paramSepDiscObj_def, empSepDiscObj_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hθX i, ← genBatch_apply G Z w i, hθY i]

/-- Value correspondence for Separable-GANs:
`\varphi_{\mathrm{sep}}(w) = \phi_{\mathrm{sep}}(G_w(Z), X)` for all `w : W`. -/
theorem paramSepLoss_eq_empSepLoss {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramSepLoss h₁ h₂ G f X Z w = empSepLoss h₁ h₂ X (genBatch G Z w) := by
  rw [paramSepLoss_def, empSepLoss_def, range_paramSepDiscObj_eq h₁ h₂ G hf_cont hf_repres X Z w]

/-- Fiber value correspondence for Separable-GANs: for every
`\hat{w} \in G^{-1}(\hat{Y}; Z, \mathcal{W})`,
`\varphi_{\mathrm{sep}}(\hat{w}) = \phi_{\mathrm{sep}}(\hat{Y}, X)`. -/
theorem paramSepLoss_eq_of_mem_genPreimage {W Θ : Type*} {n dz d : ℕ} (h₁ h₂ : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin n → EuclideanSpace ℝ (Fin dz))
    {Wset : Set W} {Yhat : Fin n → EuclideanSpace ℝ (Fin d)} {wHat : W}
    (hwHat : wHat ∈ genPreimage G Z Wset Yhat) :
    paramSepLoss h₁ h₂ G f X Z wHat = empSepLoss h₁ h₂ X Yhat := by
  rw [paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z wHat, hwHat.2]

/-- Under `∀ θ, Continuous (f θ)` and `DiscRepresAssumption f (2 * n)`, the set of discriminator
values achieved by `paramRpDiscObj h G f X Z w` over `\Theta` equals the set of values achieved by
`empRpDiscObj h X (genBatch G Z w)` over `C(\mathbb{R}^d, \mathbb{R})`. -/
theorem range_paramRpDiscObj_eq {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    Set.range (paramRpDiscObj h G f X Z w) =
      Set.range (empRpDiscObj h X (genBatch G Z w)) := by
  ext v
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨⟨f θ, hf_cont θ⟩, ?_⟩
    rw [empRpDiscObj_def, paramRpDiscObj_def]
    rfl
  · rintro ⟨fHat, rfl⟩
    rcases exists_param_eq_on_samples_of_discRepresAssumption hf_repres X (genBatch G Z w) fHat with
      ⟨θStar, hθX, hθY⟩
    refine ⟨θStar, ?_⟩
    rw [paramRpDiscObj_def, empRpDiscObj_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hθX i, ← genBatch_apply G Z w i, hθY i]

/-- Value correspondence for RpGANs:
`\varphi_{\mathrm{R}}(w) = \phi_{\mathrm{R}}(G_w(Z), X)` for all `w : W`. -/
theorem paramRpLoss_eq_empRpLoss {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramRpLoss h G f X Z w = empRpLoss h X (genBatch G Z w) := by
  rw [paramRpLoss_def, empRpLoss_def, range_paramRpDiscObj_eq h G hf_cont hf_repres X Z w]

/-- Fiber value correspondence for RpGANs: for every
`\hat{w} \in G^{-1}(\hat{Y}; Z, \mathcal{W})`,
`\varphi_{\mathrm{R}}(\hat{w}) = \phi_{\mathrm{R}}(\hat{Y}, X)`. -/
theorem paramRpLoss_eq_of_mem_genPreimage {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Z : Fin n → EuclideanSpace ℝ (Fin dz))
    {Wset : Set W} {Yhat : Fin n → EuclideanSpace ℝ (Fin d)} {wHat : W}
    (hwHat : wHat ∈ genPreimage G Z Wset Yhat) :
    paramRpLoss h G f X Z wHat = empRpLoss h X Yhat := by
  rw [paramRpLoss_eq_empRpLoss h G hf_cont hf_repres X Z wHat, hwHat.2]

/-! ### Section 3: Parameter-space landscape theorems for Separable-GANs and RpGANs -/

/-- Global lower bound on the parameter-space Separable-GAN loss:
`\varphi_{\mathrm{sep}}(w) \ge \frac{1}{2}\xi(1)`. -/
theorem half_sepXi_one_le_paramSepLoss {W Θ : Type*} {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ} (hn : 1 ≤ n)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    (1 / 2 : ℝ) * sepXi h₁ h₂ 1 ≤ paramSepLoss h₁ h₂ G f X Z w := by
  rw [paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z w]
  exact half_sepXi_one_le_empSepLoss hn hX hA1 (genBatch G Z w)

/-- Attainment of the global minimal value `\frac{1}{2}\xi(1)` for `paramSepLoss`:
`\varphi_{\mathrm{sep}}(w) = \frac{1}{2}\xi(1)` if and only if
`\mathrm{range}(G_w(Z)) = \mathrm{range}(X)`. -/
theorem paramSepLoss_eq_half_sepXi_one_iff {W Θ : Type*} {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ} (hn : 1 ≤ n)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramSepLoss h₁ h₂ G f X Z w = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 ↔
      Set.range (genBatch G Z w) = Set.range X := by
  rw [paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z w]
  exact empSepLoss_eq_half_sepXi_one_iff hn hX hA1 hA2 hA3 (genBatch G Z w)

/-- Characterization of global minimizers of `paramSepLoss`: under generator representation power,
`wStar` is a global minimum of `paramSepLoss h₁ h₂ G f X Z` if and only if
`\mathrm{range}(G_{w^*}(Z)) = \mathrm{range}(X)`. -/
theorem isGlobalMin_paramSepLoss_iff {W Θ : Type*} {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ} (hn : 1 ≤ n)
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    (wStar : W) :
    IsGlobalMin (paramSepLoss h₁ h₂ G f X Z) wStar ↔
      Set.range (genBatch G Z wStar) = Set.range X := by
  rw [← paramSepLoss_eq_half_sepXi_one_iff hn G hf_cont hf_repres hX hA1 hA2 hA3 Z wStar,
    isGlobalMin_iff]
  constructor
  · intro hmin
    rcases hG_repres Z hZ X with ⟨wX, hwX⟩
    have hwX_val : paramSepLoss h₁ h₂ G f X Z wX = (1 / 2 : ℝ) * sepXi h₁ h₂ 1 :=
      (paramSepLoss_eq_half_sepXi_one_iff hn G hf_cont hf_repres hX hA1 hA2 hA3 Z wX).mpr
        (by rw [hwX.2])
    exact le_antisymm (hwX_val ▸ hmin wX)
      (half_sepXi_one_le_paramSepLoss hn G hf_cont hf_repres hX hA1 Z wStar)
  · intro hEq w
    rw [hEq]
    exact half_sepXi_one_le_paramSepLoss hn G hf_cont hf_repres hX hA1 Z w

/-- Pushing a global-min-reaching path from parameter space to function space via `genBatch G Z`:
if `w` is global-min-reachable for `paramSepLoss h₁ h₂ G f X Z`, then `genBatch G Z w` is
global-min-reachable for `empSepLoss h₁ h₂ X`. -/
theorem isGlobalMinReachable_empSepLoss_of_paramSepLoss
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z))
    {w : W} (hreach : IsGlobalMinReachable (paramSepLoss h₁ h₂ G f X Z) w) :
    IsGlobalMinReachable (empSepLoss h₁ h₂ X) (genBatch G Z w) := by
  rw [isGlobalMinReachable_def] at hreach ⊢
  rcases hreach with ⟨wStar, γw, hmin, hγw0, hγw1, hanti⟩
  let γY : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d)) :=
    (⟨genBatch G Z, hG_cont⟩ : C(W, Fin n → EuclideanSpace ℝ (Fin d))).comp γw
  refine ⟨genBatch G Z wStar, γY, ?_, ?_, ?_, ?_⟩
  · rw [isGlobalMin_iff] at hmin ⊢
    intro Y'
    rcases hG_repres Z hZ Y' with ⟨w', hw'⟩
    have hle := hmin w'
    rwa [paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z wStar,
      paramSepLoss_eq_of_mem_genPreimage h₁ h₂ G hf_cont hf_repres X Z hw'] at hle
  · change genBatch G Z (γw 0) = genBatch G Z w; rw [hγw0]
  · change genBatch G Z (γw 1) = genBatch G Z wStar; rw [hγw1]
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    change empSepLoss h₁ h₂ X (genBatch G Z (γw t₂)) ≤ empSepLoss h₁ h₂ X (genBatch G Z (γw t₁))
    rw [← paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z (γw t₂),
      ← paramSepLoss_eq_empSepLoss h₁ h₂ G hf_cont hf_repres X Z (γw t₁)]
    exact hanti ht₁ ht₂ ht₁₂

/-- Every parameter `w \in G^{-1}(Y; Z, \mathcal{W})` over a mode-collapsed configuration
`Y \in Q(X)` is not global-min-reachable for `paramSepLoss h₁ h₂ G f X Z`. -/
theorem not_isGlobalMinReachable_paramSepLoss_of_mem_genPreimage
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z))
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin d)} (hY : Y ∈ modeCollapsedSet X)
    {w : W} (hw : w ∈ genPreimage G Z Wset Y) :
    ¬IsGlobalMinReachable (paramSepLoss h₁ h₂ G f X Z) w := by
  intro hreach
  have hY_reach := isGlobalMinReachable_empSepLoss_of_paramSepLoss
    hG_repres hf_cont hf_repres hZ hG_cont hreach
  rw [hw.2] at hY_reach
  exact not_isGlobalMinReachable_empSepLoss_of_mem_modeCollapsedSet hX hA1 hA2 hA3 hY hY_reach

/-- In the parameter space `W`, there exists a finite subset `S \subseteq \mathcal{W}` of
cardinality `n^n - n!` such that no `w \in S` is global-min-reachable for
`paramSepLoss h₁ h₂ G f X Z`. -/
theorem exists_finset_not_isGlobalMinReachable_paramSepLoss
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z))
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n) :
    ∃ S : Finset W,
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ Wset ∧ ¬IsGlobalMinReachable (paramSepLoss h₁ h₂ G f X Z) w := by
  classical
  have hnonempty : ∀ Y : Fin n → EuclideanSpace ℝ (Fin d), (genPreimage G Z Wset Y).Nonempty :=
    hG_repres Z hZ
  choose ψ hψ using hnonempty
  have hψ_inj : Function.Injective ψ := fun Y₁ Y₂ hEq ↦ by rw [← (hψ Y₁).2, ← (hψ Y₂).2, hEq]
  let Qfin : Finset (Fin n → EuclideanSpace ℝ (Fin d)) := (finite_modeCollapsedSet X).toFinset
  have hQfin_card : Qfin.card = n ^ n - Nat.factorial n := by
    rw [← Set.ncard_coe_finset Qfin, Set.Finite.coe_toFinset, ncard_modeCollapsedSet_eq hX]
  refine ⟨Qfin.image ψ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective Qfin hψ_inj, hQfin_card]
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨Y, hYQ, rfl⟩
    have hY : Y ∈ modeCollapsedSet X := (Set.Finite.mem_toFinset _).mp hYQ
    exact ⟨(hψ Y).1, not_isGlobalMinReachable_paramSepLoss_of_mem_genPreimage
      hG_repres hf_cont hf_repres hX hZ hG_cont hA1 hA2 hA3 hY (hψ Y)⟩

/-- Cardinality lower bound form of the parameter-space Separable-GAN result: at least `n^n - n!`
distinct parameter points `w \in \mathcal{W}` are not global-min-reachable for
`paramSepLoss h₁ h₂ G f X Z`. -/
theorem prop_paramSepLoss_not_gmr
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h₁ h₂ : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z))
    (hA1 : SepAssumption1 h₁ h₂) (hA2 : SepAssumption2 h₁ h₂ n) (hA3 : SepAssumption3 h₁ h₂ n) :
    ((n ^ n - Nat.factorial n : ℕ) : ENat) ≤
      Set.encard {w ∈ Wset | ¬IsGlobalMinReachable (paramSepLoss h₁ h₂ G f X Z) w} := by
  rcases exists_finset_not_isGlobalMinReachable_paramSepLoss
      hG_repres hf_cont hf_repres hX hZ hG_cont hA1 hA2 hA3 with ⟨S, hS_card, hS_mem⟩
  rw [← hS_card, ← Set.encard_coe_eq_coe_finsetCard S]
  exact Set.encard_le_encard fun w hw ↦ hS_mem w hw

/-- Global lower bound on the parameter-space RpGAN loss: `\varphi_{\mathrm{R}}(w) \ge h(0)`. -/
theorem apply_zero_le_paramRpLoss {W Θ : Type*} {n dz d : ℕ} {h : ℝ → ℝ} (hn : 1 ≤ n)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    h 0 ≤ paramRpLoss h G f X Z w := by
  rw [paramRpLoss_eq_empRpLoss h G hf_cont hf_repres X Z w]
  exact apply_zero_le_empRpLoss hn hX hA1 hA2 (genBatch G Z w)

/-- Attainment of the global minimal value `h(0)` for `paramRpLoss`:
`\varphi_{\mathrm{R}}(w) = h(0)` if and only if `\mathrm{range}(G_w(Z)) = \mathrm{range}(X)`. -/
theorem paramRpLoss_eq_apply_zero_iff {W Θ : Type*} {n dz d : ℕ} {h : ℝ → ℝ} (hn : 1 ≤ n)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h)
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) :
    paramRpLoss h G f X Z w = h 0 ↔ Set.range (genBatch G Z w) = Set.range X := by
  rw [paramRpLoss_eq_empRpLoss h G hf_cont hf_repres X Z w]
  exact empRpLoss_eq_apply_zero_iff hn hX hA1 hA2 (genBatch G Z w)

/-- Characterization of global minimizers of `paramRpLoss`: under generator representation power,
`wStar` is a global minimum of `paramRpLoss h G f X Z` if and only if
`\mathrm{range}(G_{w^*}(Z)) = \mathrm{range}(X)`. -/
theorem isGlobalMin_paramRpLoss_iff {W Θ : Type*} {n dz d : ℕ} {h : ℝ → ℝ} (hn : 1 ≤ n)
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h) (wStar : W) :
    IsGlobalMin (paramRpLoss h G f X Z) wStar ↔
      Set.range (genBatch G Z wStar) = Set.range X := by
  rw [← paramRpLoss_eq_apply_zero_iff hn G hf_cont hf_repres hX hA1 hA2 Z wStar, isGlobalMin_iff]
  constructor
  · intro hmin
    rcases hG_repres Z hZ X with ⟨wX, hwX⟩
    have hwX_val : paramRpLoss h G f X Z wX = h 0 :=
      (paramRpLoss_eq_apply_zero_iff hn G hf_cont hf_repres hX hA1 hA2 Z wX).mpr (by rw [hwX.2])
    exact le_antisymm (hwX_val ▸ hmin wX)
      (apply_zero_le_paramRpLoss hn G hf_cont hf_repres hX hA1 hA2 Z wStar)
  · intro hEq w
    rw [hEq]
    exact apply_zero_le_paramRpLoss hn G hf_cont hf_repres hX hA1 hA2 Z w

/-- Path-lifting transfer of global-min-reachability from function space to parameter space: if a
function-space loss `L : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ` is global-min-reachable at
`genBatch G Z w₀` for `w₀ \in \mathcal{W}`, and `G` satisfies `GenPathKeepingAssumption G Wset`,
then `w₀` is global-min-reachable for `w ↦ L (genBatch G Z w)`. -/
theorem isGlobalMinReachable_comp_genBatch_of_genPathKeepingAssumption
    {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    {L : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    {w₀ : W} (hw₀ : w₀ ∈ Wset) (hreach : IsGlobalMinReachable L (genBatch G Z w₀)) :
    IsGlobalMinReachable (fun w ↦ L (genBatch G Z w)) w₀ := by
  rw [isGlobalMinReachable_def] at hreach ⊢
  rcases hreach with ⟨YStar, γY, hmin, hγY0, hγY1, hanti⟩
  have hw₀_pre : w₀ ∈ genPreimage G Z Wset (γY 0) := ⟨hw₀, hγY0.symm⟩
  rcases hG_path Z hZ γY w₀ hw₀_pre with ⟨γw, hγw0, hγw_eq⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγw1_batch : genBatch G Z (γw 1) = YStar := (hγw_eq 1 h1_mem).trans hγY1
  refine ⟨γw 1, γw, ?_, hγw0, rfl, ?_⟩
  · rw [isGlobalMin_iff] at hmin ⊢
    intro w; rw [hγw1_batch]; exact hmin (genBatch G Z w)
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    change L (genBatch G Z (γw t₂)) ≤ L (genBatch G Z (γw t₁))
    rw [hγw_eq t₂ ht₂, hγw_eq t₁ ht₁]
    exact hanti ht₁ ht₂ ht₁₂

/-- Every parameter `w \in \mathcal{W}` is global-min-reachable for the parameter-space RpGAN loss
`paramRpLoss h G f X Z`. -/
theorem isGlobalMinReachable_paramRpLoss_of_mem
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h) {w : W} (hw : w ∈ Wset) :
    IsGlobalMinReachable (paramRpLoss h G f X Z) w := by
  have hfun_eq : paramRpLoss h G f X Z = fun w' ↦ empRpLoss h X (genBatch G Z w') :=
    funext (paramRpLoss_eq_empRpLoss h G hf_cont hf_repres X Z)
  rw [hfun_eq]
  exact isGlobalMinReachable_comp_genBatch_of_genPathKeepingAssumption
    hG_path hZ hw (isGlobalMinReachable_empRpLoss hX hA1 hA2 (genBatch G Z w))

/-- Complete statement of the parameter-space RpGAN landscape theorem: under generator
representation power and path-keeping in `\mathcal{W}`, `\mathcal{W}` contains a global minimizer
attaining `h(0)`, and every `w \in \mathcal{W}` is global-min-reachable for
`paramRpLoss h G f X Z`. -/
theorem prop_paramRpLoss_gmr
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h : ℝ → ℝ} (hn : 1 ≤ n)
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)} {Wset : Set W}
    (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h) :
    (∃ wStar ∈ Wset,
      IsGlobalMin (paramRpLoss h G f X Z) wStar ∧ paramRpLoss h G f X Z wStar = h 0) ∧
    (∀ w ∈ Wset, IsGlobalMinReachable (paramRpLoss h G f X Z) w) := by
  refine ⟨?_, fun w hw ↦
    isGlobalMinReachable_paramRpLoss_of_mem hG_path hf_cont hf_repres hX hZ hA1 hA2 hw⟩
  rcases hG_repres Z hZ X with ⟨wStar, hwStarW, hwStarX⟩
  have hrange : Set.range (genBatch G Z wStar) = Set.range X := by rw [hwStarX]
  refine ⟨wStar, hwStarW,
    (isGlobalMin_paramRpLoss_iff hn hG_repres hf_cont hf_repres hX hZ hA1 hA2 wStar).mpr hrange,
    (paramRpLoss_eq_apply_zero_iff hn G hf_cont hf_repres hX hA1 hA2 Z wStar).mpr hrange⟩

/-! #### Concrete specializations in parameter space (JS-GAN, LS-GAN, RS-GAN, Rp-Hinge, Rp-LS) -/

/-- Parameter-space JS-GAN specialization: at least `n^n - n!` distinct parameter points
`w \in \mathcal{W}` are not global-min-reachable for
`paramSepLoss jsScalarLoss jsScalarLoss G f X Z`. -/
theorem exists_finset_not_isGlobalMinReachable_paramSepLoss_jsScalarLoss
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z)) :
    ∃ S : Finset W,
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ Wset ∧
        ¬IsGlobalMinReachable (paramSepLoss jsScalarLoss jsScalarLoss G f X Z) w :=
  exists_finset_not_isGlobalMinReachable_paramSepLoss hG_repres hf_cont hf_repres hX hZ hG_cont
    sepAssumption1_jsScalarLoss (sepAssumption2_jsScalarLoss n) (sepAssumption3_jsScalarLoss n)

/-- Parameter-space LS-GAN specialization: at least `n^n - n!` distinct parameter points
`w \in \mathcal{W}` are not global-min-reachable for
`paramSepLoss lsRealScalarLoss lsFakeScalarLoss G f X Z`. -/
theorem exists_finset_not_isGlobalMinReachable_paramSepLoss_lsScalarLoss
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_repres : GenRepresAssumption1 (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z)) :
    ∃ S : Finset W,
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ Wset ∧
        ¬IsGlobalMinReachable (paramSepLoss lsRealScalarLoss lsFakeScalarLoss G f X Z) w :=
  exists_finset_not_isGlobalMinReachable_paramSepLoss hG_repres hf_cont hf_repres hX hZ hG_cont
    sepAssumption1_lsScalarLoss (sepAssumption2_lsScalarLoss n) (sepAssumption3_lsScalarLoss n)

/-- Parameter-space RS-GAN specialization: every `w \in \mathcal{W}` is global-min-reachable for
`paramRpLoss jsScalarLoss G f X Z`. -/
theorem isGlobalMinReachable_paramRpLoss_jsScalarLoss_of_mem
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    {w : W} (hw : w ∈ Wset) :
    IsGlobalMinReachable (paramRpLoss jsScalarLoss G f X Z) w :=
  isGlobalMinReachable_paramRpLoss_of_mem hG_path hf_cont hf_repres hX hZ
    rpAssumption1_jsScalarLoss rpAssumption2_jsScalarLoss hw

/-- Parameter-space Rp-Hinge-GAN specialization (`a > 0`): every `w \in \mathcal{W}` is
global-min-reachable for `paramRpLoss (rpHingeScalarLoss a) G f X Z`. -/
theorem isGlobalMinReachable_paramRpLoss_rpHingeScalarLoss_of_mem
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {a : ℝ} (ha : 0 < a)
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    {w : W} (hw : w ∈ Wset) :
    IsGlobalMinReachable (paramRpLoss (rpHingeScalarLoss a) G f X Z) w :=
  isGlobalMinReachable_paramRpLoss_of_mem hG_path hf_cont hf_repres hX hZ
    (rpAssumption1_rpHingeScalarLoss ha) (rpAssumption2_rpHingeScalarLoss a) hw

/-- Parameter-space Rp-LS-GAN specialization (`a > 0`): every `w \in \mathcal{W}` is
global-min-reachable for `paramRpLoss (rpLsScalarLoss a) G f X Z`. -/
theorem isGlobalMinReachable_paramRpLoss_rpLsScalarLoss_of_mem
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {a : ℝ} (ha : 0 < a)
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Wset : Set W} (hG_path : GenPathKeepingAssumption (n := n) G Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    {w : W} (hw : w ∈ Wset) :
    IsGlobalMinReachable (paramRpLoss (rpLsScalarLoss a) G f X Z) w :=
  isGlobalMinReachable_paramRpLoss_of_mem hG_path hf_cont hf_repres hX hZ
    (rpAssumption1_rpLsScalarLoss ha) (rpAssumption2_rpLsScalarLoss a) hw

/-! ### Section 4: Supervised convex loss GMR property and full-space landscape transfer -/

/-- The empirical supervised loss `\sum_{i=1}^n \ell(y_i, \hat{y}_i)` for per-sample loss
`\ell : \mathbb{R}^d \to \mathbb{R}^d \to \mathbb{R}` and target batch
`Y : Fin n → EuclideanSpace ℝ (Fin d)`. -/
def supervisedEmpiricalLoss {n d : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Y Yhat : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ℓ (Y i) (Yhat i)

lemma supervisedEmpiricalLoss_def {n d : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Y Yhat : Fin n → EuclideanSpace ℝ (Fin d)) :
    supervisedEmpiricalLoss ℓ Y Yhat = ∑ i : Fin n, ℓ (Y i) (Yhat i) := by rfl

/-- If `\hat{y} \mapsto \ell(y_i, \hat{y})` is convex on `\mathbb{R}^d` for each `i`, then the
empirical supervised loss `\hat{Y} \mapsto \sum_{i=1}^n \ell(y_i, \hat{Y}_i)` is convex on the
batch output space. -/
theorem convexOn_supervisedEmpiricalLoss {n d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ℓ (Y i))) :
    ConvexOn ℝ Set.univ (supervisedEmpiricalLoss ℓ Y) := by
  refine ⟨convex_univ, ?_⟩
  intro Y₁ _ Y₂ _ a b ha hb hab
  simp only [supervisedEmpiricalLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using (hconv i).2 (Set.mem_univ (Y₁ i)) (Set.mem_univ (Y₂ i)) ha hb hab

/-- Supervised convex loss global-min-reachability property for a parameterized network family
`g : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)` at sample size `n`: for any `n`
distinct inputs `Z` and any convex loss `L` on the batch output space, every parameter `w : W` is
global-min-reachable for `w ↦ L (genBatch g Z w)`. -/
def SupervisedConvexLossGMRProp {W : Type*} [TopologicalSpace W] {dz d : ℕ}
    (g : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Prop :=
  ∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
    ∀ (L : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ),
      ConvexOn ℝ Set.univ L → ∀ w : W, IsGlobalMinReachable (fun w' ↦ L (genBatch g Z w')) w

lemma supervisedConvexLossGMRProp_def {W : Type*} [TopologicalSpace W] {dz d : ℕ}
    (g : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    SupervisedConvexLossGMRProp g n =
      (∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
        ∀ (L : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ),
          ConvexOn ℝ Set.univ L →
          ∀ w : W, IsGlobalMinReachable (fun w' ↦ L (genBatch g Z w')) w) := by rfl

/-- Under `SupervisedConvexLossGMRProp g n`, every empirical supervised learning objective
`w ↦ \sum_{i=1}^n \ell(y_i, g_w(z_i))` with convex per-sample losses `\ell(y_i, \cdot)` is
global-min-reachable from any parameter `w : W`. -/
theorem isGlobalMinReachable_supervisedEmpiricalLoss_of_supervisedConvexLossGMRProp
    {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    {g : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    (hconj : SupervisedConvexLossGMRProp g n)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (ℓ (Y i))) (w : W) :
    IsGlobalMinReachable (fun w' ↦ supervisedEmpiricalLoss ℓ Y (genBatch g Z w')) w :=
  hconj Z hZ (supervisedEmpiricalLoss ℓ Y) (convexOn_supervisedEmpiricalLoss hconv) w

/-- In any real topological vector space, every convex function `L` that possesses a global
minimizer `YStar` is global-min-reachable from every point `Y` along the straight-line segment
`t ↦ (1 - t) • Y + t • YStar`. -/
theorem isGlobalMinReachable_of_convexOn_of_isGlobalMin
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {L : E → ℝ} (hconv : ConvexOn ℝ Set.univ L)
    {YStar : E} (hmin : IsGlobalMin L YStar) (Y : E) :
    IsGlobalMinReachable L Y := by
  rw [isGlobalMinReachable_def]
  let γ : C(ℝ, E) := ⟨fun t ↦ (1 - t) • Y + t • YStar, by fun_prop⟩
  refine ⟨YStar, γ, hmin, ?_, ?_, ?_⟩
  · change ((1 - (0 : ℝ)) • Y + (0 : ℝ) • YStar) = Y; simp
  · change ((1 - (1 : ℝ)) • Y + (1 : ℝ) • YStar) = YStar; simp
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    change L ((1 - t₂) • Y + t₂ • YStar) ≤ L ((1 - t₁) • Y + t₁ • YStar)
    rcases eq_or_ne t₁ 1 with rfl | ht₁_ne
    · have ht₂_eq : t₂ = 1 := le_antisymm ht₂.2 ht₁₂
      subst ht₂_eq; exact le_rfl
    · have h1_sub_pos : 0 < 1 - t₁ := sub_pos.mpr (lt_of_le_of_ne ht₁.2 ht₁_ne)
      set α : ℝ := (1 - t₂) / (1 - t₁)
      set β : ℝ := (t₂ - t₁) / (1 - t₁)
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht₂.2) h1_sub_pos.le
      have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht₁₂) h1_sub_pos.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]; rw [← add_div, div_eq_one_iff_eq h1_sub_pos.ne']; ring
      have hcomb : (1 - t₂) • Y + t₂ • YStar =
          α • ((1 - t₁) • Y + t₁ • YStar) + β • YStar := by
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        have hc1 : α * (1 - t₁) = 1 - t₂ := div_mul_cancel₀ (1 - t₂) h1_sub_pos.ne'
        have hc2 : α * t₁ + β = t₂ := by dsimp [α, β]; field_simp [h1_sub_pos.ne']; ring
        rw [hc1, hc2]
      rw [hcomb]
      have hconv_ineq := hconv.2 (Set.mem_univ ((1 - t₁) • Y + t₁ • YStar))
        (Set.mem_univ YStar) hα hβ hαβ
      simp only [smul_eq_mul] at hconv_ineq
      have hmin_le : L YStar ≤ L ((1 - t₁) • Y + t₁ • YStar) :=
        isGlobalMin_iff.mp hmin ((1 - t₁) • Y + t₁ • YStar)
      have hbound : α * L ((1 - t₁) • Y + t₁ • YStar) + β * L YStar ≤
          L ((1 - t₁) • Y + t₁ • YStar) := by
        have hmul := mul_le_mul_of_nonneg_left hmin_le hβ
        have hsum : α * L ((1 - t₁) • Y + t₁ • YStar) + β * L ((1 - t₁) • Y + t₁ • YStar) =
            L ((1 - t₁) • Y + t₁ • YStar) := by
          linear_combination L ((1 - t₁) • Y + t₁ • YStar) * hαβ
        linarith
      exact hconv_ineq.trans hbound

/-- Full-space parameter-landscape transfer theorem: when the generator satisfies full-space
path-keeping `GenPathKeepingAssumption G Set.univ` and representation power
`GenRepresAssumption1 G Set.univ` (as holds for wide 1-hidden-layer networks) and the discriminator
satisfies `DiscRepresAssumption f (2 * n)`, every parameter `w : W` in the entire parameter space
is global-min-reachable for `paramRpLoss h G f X Z`, whereas `paramSepLoss h₁ h₂ G f X Z` still
has at least `n^n - n!` distinct parameter values in `W` that are not global-min-reachable. -/
theorem fullSpace_gmr_paramRpLoss_and_not_gmr_paramSepLoss
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h₁ h₂ h : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    (hG_repres : GenRepresAssumption1 (n := n) G Set.univ)
    (hG_path : GenPathKeepingAssumption (n := n) G Set.univ)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} (hZ : Function.Injective Z)
    (hG_cont : Continuous (genBatch G Z))
    (hSep1 : SepAssumption1 h₁ h₂) (hSep2 : SepAssumption2 h₁ h₂ n)
    (hSep3 : SepAssumption3 h₁ h₂ n)
    (hRp1 : RpAssumption1 h) (hRp2 : RpAssumption2 h) :
    (∀ w : W, IsGlobalMinReachable (paramRpLoss h G f X Z) w) ∧
    (∃ S : Finset W,
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, ¬IsGlobalMinReachable (paramSepLoss h₁ h₂ G f X Z) w) := by
  refine ⟨fun w ↦ isGlobalMinReachable_paramRpLoss_of_mem
    hG_path hf_cont hf_repres hX hZ hRp1 hRp2 (Set.mem_univ w), ?_⟩
  rcases exists_finset_not_isGlobalMinReachable_paramSepLoss
      hG_repres hf_cont hf_repres hX hZ hG_cont hSep1 hSep2 hSep3 with ⟨S, hS_card, hS_mem⟩
  exact ⟨S, hS_card, fun w hw ↦ (hS_mem w hw).2⟩

/-! ### Section 5: Appendix E — Non-saturating objectives and Exponential Moving Average (EMA) -/

/-! #### 5.1 Non-saturating RpGAN and alternating Hinge / Least-Squares objectives -/

/-- Non-saturating RpGAN discriminator objective
`L_D(\theta; w) = \frac{1}{n} \sum_{i=1}^n h(f_\theta(x_i) - f_\theta(G_w(z_i)))`. -/
def nonSatRpDiscObj {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (X i) - f θ (G w (Z i)))

lemma nonSatRpDiscObj_def {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    nonSatRpDiscObj h G f X Z w θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (X i) - f θ (G w (Z i))) := by rfl

@[simp]
theorem nonSatRpDiscObj_eq_paramRpDiscObj {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    nonSatRpDiscObj h G f X Z w θ = paramRpDiscObj h G f X Z w θ := by rfl

/-- Non-saturating RpGAN generator objective
`L_G(w; \theta) = \frac{1}{n} \sum_{i=1}^n h(f_\theta(G_w(z_i)) - f_\theta(x_i))`. -/
def nonSatRpGenObj {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (G w (Z i)) - f θ (X i))

lemma nonSatRpGenObj_def {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    nonSatRpGenObj h G f X Z w θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, h (f θ (G w (Z i)) - f θ (X i)) := by rfl

/-- Real/generated sample-swap symmetry between `nonSatRpGenObj` and `nonSatRpDiscObj`. -/
theorem nonSatRpGenObj_eq_nonSatRpDiscObj_swap {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    nonSatRpGenObj h G f X Z w θ =
      nonSatRpDiscObj h (fun (_ : W) (x : EuclideanSpace ℝ (Fin d)) ↦ x) f
        (genBatch G Z w) X w θ := by
  rfl

/-- Sign-reflection symmetry between `nonSatRpGenObj` and `nonSatRpDiscObj`: replacing the
discriminator `f` by `-f` swaps `nonSatRpGenObj` and `nonSatRpDiscObj`. -/
theorem nonSatRpGenObj_eq_nonSatRpDiscObj_neg {W Θ : Type*} {n dz d : ℕ} (h : ℝ → ℝ)
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    nonSatRpGenObj h G f X Z w θ =
      nonSatRpDiscObj h G (fun θ' x ↦ -f θ' x) X Z w θ := by
  simp only [nonSatRpGenObj_def, nonSatRpDiscObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

/-- Alternating Hinge-GAN discriminator loss
`L_D^{\mathrm{Hinge}}(\theta; w) =
  \frac{1}{2n}\sum_{i=1}^n (\max(0, 1 - f_\theta(x_i)) + \max(0, 1 + f_\theta(G_w(z_i))))`. -/
def hingeDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    ∑ i : Fin n, (max 0 (1 - f θ (X i)) + max 0 (1 + f θ (G w (Z i))))

/-- Alternating Hinge-GAN generator loss
`L_G^{\mathrm{Hinge}}(w; \theta) = -\frac{1}{n}\sum_{i=1}^n f_\theta(G_w(z_i))`. -/
def hingeGenObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i : Fin n, f θ (G w (Z i))

theorem hingeDiscObj_eq_neg_paramSepDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    hingeDiscObj G f X Z w θ =
      -paramSepDiscObj hingeScalarLoss hingeScalarLoss G f X Z w θ := by
  simp only [hingeDiscObj, paramSepDiscObj, hingeScalarLoss_def, sub_neg_eq_add,
    ← neg_add, Finset.sum_neg_distrib]
  ring

/-- Non-saturating Rp-Hinge-GAN discriminator minimization objective
`L_D^{\mathrm{R\text{-}Hinge}}(\theta; w) =
  \frac{1}{n}\sum_{i=1}^n \max(0, 1 + (f_\theta(G_w(z_i)) - f_\theta(x_i)))`. -/
def rpHingeDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 + (f θ (G w (Z i)) - f θ (X i)))

/-- Non-saturating Rp-Hinge-GAN generator minimization objective
`L_G^{\mathrm{R\text{-}Hinge}}(w; \theta) =
  \frac{1}{n}\sum_{i=1}^n \max(0, 1 + (f_\theta(x_i) - f_\theta(G_w(z_i))))`. -/
def rpHingeGenObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 + (f θ (X i) - f θ (G w (Z i))))

theorem rpHingeDiscObj_eq_neg_nonSatRpDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    rpHingeDiscObj G f X Z w θ = -nonSatRpDiscObj hingeScalarLoss G f X Z w θ := by
  simp only [rpHingeDiscObj, nonSatRpDiscObj, hingeScalarLoss_def, Finset.sum_neg_distrib]
  have hcongr :
      ∑ i : Fin n, max 0 (1 + (f θ (G w (Z i)) - f θ (X i))) =
        ∑ i : Fin n, max 0 (1 - (f θ (X i) - f θ (G w (Z i)))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [hcongr]
  ring

theorem rpHingeGenObj_eq_neg_nonSatRpGenObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    rpHingeGenObj G f X Z w θ = -nonSatRpGenObj hingeScalarLoss G f X Z w θ := by
  simp only [rpHingeGenObj, nonSatRpGenObj, hingeScalarLoss_def, Finset.sum_neg_distrib]
  have hcongr :
      ∑ i : Fin n, max 0 (1 + (f θ (X i) - f θ (G w (Z i)))) =
        ∑ i : Fin n, max 0 (1 - (f θ (G w (Z i)) - f θ (X i))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring_nf
  rw [hcongr]
  ring

/-- Alternating LS-GAN discriminator minimization objective
`L_D^{\mathrm{LS}}(\theta; w) =
  \frac{1}{2n}\sum_{i=1}^n ((f_\theta(x_i) - 1)^2 + f_\theta(G_w(z_i))^2)`. -/
def lsDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ i : Fin n, ((f θ (X i) - 1) ^ 2 + f θ (G w (Z i)) ^ 2)

/-- Alternating LS-GAN generator minimization objective
`L_G^{\mathrm{LS}}(w; \theta) = \frac{1}{n}\sum_{i=1}^n (f_\theta(G_w(z_i)) - 1)^2`. -/
def lsGenObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (f θ (G w (Z i)) - 1) ^ 2

theorem lsDiscObj_eq_neg_paramSepDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    lsDiscObj G f X Z w θ =
      -paramSepDiscObj lsRealScalarLoss lsFakeScalarLoss G f X Z w θ := by
  simp only [lsDiscObj, paramSepDiscObj, lsRealScalarLoss_def, lsFakeScalarLoss_def]
  have hcongr :
      ∑ i : Fin n, (-(1 - f θ (X i)) ^ 2 + -(-f θ (G w (Z i))) ^ 2) =
        -∑ i : Fin n, ((f θ (X i) - 1) ^ 2 + f θ (G w (Z i)) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr]
  ring

/-- Rp-LS-GAN discriminator minimization objective
`L_D^{\mathrm{Rp\text{-}LS}}(\theta; w) =
  \frac{1}{n}\sum_{i=1}^n (f_\theta(x_i) - f_\theta(G_w(z_i)) - 1)^2`. -/
def rpLsDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - f θ (G w (Z i)) - 1) ^ 2

/-- Rp-LS-GAN generator minimization objective
`L_G^{\mathrm{Rp\text{-}LS}}(w; \theta) =
  -\frac{1}{n}\sum_{i=1}^n (f_\theta(x_i) - f_\theta(G_w(z_i)) - 1)^2`. -/
def rpLsGenObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i : Fin n, (f θ (X i) - f θ (G w (Z i)) - 1) ^ 2

/-- Zero-sum identity for Rp-LS-GAN:
`L_G^{\mathrm{Rp\text{-}LS}}(w; \theta) = -L_D^{\mathrm{Rp\text{-}LS}}(\theta; w)`. -/
@[simp]
theorem rpLsGenObj_eq_neg_rpLsDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    rpLsGenObj G f X Z w θ = -rpLsDiscObj G f X Z w θ := by
  simp [rpLsGenObj, rpLsDiscObj]

theorem rpLsGenObj_eq_paramRpDiscObj {W Θ : Type*} {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (w : W) (θ : Θ) :
    rpLsGenObj G f X Z w θ = paramRpDiscObj (rpLsScalarLoss 1) G f X Z w θ := by
  simp only [rpLsGenObj, paramRpDiscObj, rpLsScalarLoss_def]
  have hcongr :
      ∑ i : Fin n, -(1 - (f θ (X i) - f θ (G w (Z i)))) ^ 2 =
        -∑ i : Fin n, (f θ (X i) - f θ (G w (Z i)) - 1) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcongr]
  ring

/-! #### 5.2 Exponential Moving Average (EMA) generator recursion -/

/-- Exponential Moving Average (EMA) generator parameter sequence `w_{\mathrm{EMA}}^{(t)}`:
`w_{\mathrm{EMA}}^{(0)} = w^{(0)}` and
`w_{\mathrm{EMA}}^{(t+1)} = \beta w_{\mathrm{EMA}}^{(t)} + (1 - \beta) w^{(t+1)}`. -/
def emaGenSeq {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (wSeq : ℕ → E) : ℕ → E
  | 0 => wSeq 0
  | t + 1 => β • emaGenSeq β wSeq t + (1 - β) • wSeq (t + 1)

@[simp]
theorem emaGenSeq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℝ) (wSeq : ℕ → E) :
    emaGenSeq β wSeq 0 = wSeq 0 := by rfl

@[simp]
theorem emaGenSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (wSeq : ℕ → E) (t : ℕ) :
    emaGenSeq β wSeq (t + 1) = β • emaGenSeq β wSeq t + (1 - β) • wSeq (t + 1) := by rfl

/-- Closed-form geometric-weight expansion of the EMA generator iterate:
`w_{\mathrm{EMA}}^{(t)} = \beta^t w^{(0)} + \sum_{k=1}^t (1 - \beta)\beta^{t-k} w^{(k)}`. -/
theorem emaGenSeq_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (wSeq : ℕ → E) (t : ℕ) :
    emaGenSeq β wSeq t =
      (β ^ t) • wSeq 0 + ∑ k ∈ Finset.Icc 1 t, ((1 - β) * β ^ (t - k)) • wSeq k := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [emaGenSeq_succ, ih, smul_add, smul_smul, ← pow_succ', Finset.smul_sum,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
      simp only [Nat.sub_self, pow_zero, mul_one, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ t := (Finset.mem_Icc.mp hk).2
      rw [smul_smul, Nat.succ_sub hk_le, pow_succ']
      congr 1
      ring

/-- The EMA geometric weights `\beta^t` and `{(1 - \beta)\beta^{t-k}}_{k=1}^t` sum to `1`. -/
theorem emaWeights_sum_eq_one (β : ℝ) (t : ℕ) :
    β ^ t + ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hsum :
          ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t + 1 - k) =
            β * ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.succ_sub (Finset.mem_Icc.mp hk).2, pow_succ']
        ring
      rw [hsum, pow_succ']
      linear_combination β * ih

/-- Stationary sequence fixed-point property: if `w^{(t)} = w^*` for all `t`, then
`w_{\mathrm{EMA}}^{(t)} = w^*` for all `t`. -/
@[simp]
theorem emaGenSeq_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (wStar : E) (t : ℕ) :
    emaGenSeq β (fun _ ↦ wStar) t = wStar := by
  induction t with
  | zero => rfl
  | succ t ih => rw [emaGenSeq_succ, ih, ← add_smul, add_sub_cancel, one_smul]

/-- Error decomposition of the EMA generator relative to any reference parameter `wStar`:
`w_{\mathrm{EMA}}^{(t)} - w^* = \beta^t (w^{(0)} - w^*) +
  \sum_{k=1}^t (1 - \beta)\beta^{t-k} (w^{(k)} - w^*)`. -/
theorem emaGenSeq_sub_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) (wSeq : ℕ → E) (wStar : E) (t : ℕ) :
    emaGenSeq β wSeq t - wStar =
      (β ^ t) • (wSeq 0 - wStar) +
        ∑ k ∈ Finset.Icc 1 t, ((1 - β) * β ^ (t - k)) • (wSeq k - wStar) := by
  have hshift : ∀ n : ℕ, emaGenSeq β wSeq n - wStar = emaGenSeq β (fun k ↦ wSeq k - wStar) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [emaGenSeq_succ, emaGenSeq_succ, ← ih, smul_sub, smul_sub]
        have hw : wStar = β • wStar + (1 - β) • wStar := by
          rw [← add_smul, add_sub_cancel, one_smul]
        conv_lhs => rw [hw]
        abel
  rw [hshift t, emaGenSeq_eq_sum]

/-- Norm triangle inequality bound for the EMA generator distance to a basin center `wStar` when
`\beta \in [0, 1]`. -/
theorem norm_emaGenSeq_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (wSeq : ℕ → E) (wStar : E) (t : ℕ) :
    ‖emaGenSeq β wSeq t - wStar‖ ≤
      β ^ t * ‖wSeq 0 - wStar‖ +
        ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k) * ‖wSeq k - wStar‖ := by
  rw [emaGenSeq_sub_eq_sum]
  refine (norm_add_le _ _).trans ?_
  have h0 : ‖(β ^ t) • (wSeq 0 - wStar)‖ = β ^ t * ‖wSeq 0 - wStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ₀ t)]
  rw [h0]
  refine add_le_add_right ((norm_sum_le _ _).trans ?_) _
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoeff_nonneg : 0 ≤ (1 - β) * β ^ (t - k) :=
    mul_nonneg (sub_nonneg.mpr hβ₁) (pow_nonneg hβ₀ (t - k))
  rw [norm_smul, Real.norm_of_nonneg hcoeff_nonneg]

/-- If the training iterates `w^{(k)}` (`0 \le k \le t`) remain within distance `R` of a basin
center `wStar`, then the EMA generator iterate `w_{\mathrm{EMA}}^{(t)}` also remains within
distance `R` of `wStar`. -/
theorem norm_emaGenSeq_sub_le_of_forall_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {wSeq : ℕ → E} {wStar : E} {t : ℕ} {R : ℝ}
    (hR : ∀ k ≤ t, ‖wSeq k - wStar‖ ≤ R) :
    ‖emaGenSeq β wSeq t - wStar‖ ≤ R := by
  refine (norm_emaGenSeq_sub_le hβ₀ hβ₁ wSeq wStar t).trans ?_
  have h0 : β ^ t * ‖wSeq 0 - wStar‖ ≤ β ^ t * R :=
    mul_le_mul_of_nonneg_left (hR 0 (Nat.zero_le t)) (pow_nonneg hβ₀ t)
  have hsum :
      ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k) * ‖wSeq k - wStar‖ ≤
        (∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k)) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcoeff_nonneg : 0 ≤ (1 - β) * β ^ (t - k) :=
      mul_nonneg (sub_nonneg.mpr hβ₁) (pow_nonneg hβ₀ (t - k))
    exact mul_le_mul_of_nonneg_left (hR k (Finset.mem_Icc.mp hk).2) hcoeff_nonneg
  calc
    β ^ t * ‖wSeq 0 - wStar‖ +
        ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k) * ‖wSeq k - wStar‖
      ≤ β ^ t * R + (∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k)) * R := add_le_add h0 hsum
    _ = (β ^ t + ∑ k ∈ Finset.Icc 1 t, (1 - β) * β ^ (t - k)) * R := by ring
    _ = R := by rw [emaWeights_sum_eq_one, one_mul]

end Papers.arxiv_2011_04926

end
