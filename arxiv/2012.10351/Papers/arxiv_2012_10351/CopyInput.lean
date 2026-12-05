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

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uniform-in-Perturbation Copy-Input Lemma and `ApProp` Inheritance

Formalization of the single-edge and rescaled input-copy lemmas (`UADNNs.tex:285-305`,
`\label{lem:copy-input}`) and the inductive inheritance of `ApProp` under `μ`-input-copy
extensions at leaves (`\label{de:mu-clone}`, `\label{lem:Propprob_inheritance}`).

## Main declarations

* `copyInputSup`, `lem_copy_input_of_hadamard_eq`, `lem_copy_input_intro`, `lem_copy_input`,
  `lem_copy_input_fin_iid`: uniform-in-perturbation weak law of large numbers for averaged
  filtered matrix-vector layers.
* `MuInputCopyHom`, `IsMuInputCopy`, `lem_propprob_inheritance`: `μ`-input-copy extensions at a
  leaf of level `> 1` and inheritance of `ApProp`.

## Source correspondence

* `UADNNs.tex` (`arXiv:2012.10351v1`): Sec 1.4 (`285-305`), Sec 4.3,
  and App B.1–B.2.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2012_10351

/-! ### Uniform-in-Perturbation Copy-Input Lemma (`lem:copy-input`) -/

section CopyInput

variable {m n : ℕ}

/-- Supremum error of an `N`-fold averaged filtered linear layer over `x ∈ closedBall 0 K` and
input perturbations `xtilde ∈ (closedBall x δ)^N`. -/
noncomputable def copyInputSup (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (K δ : ℝ) (N : ℕ) (F : Fin N → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let dom : Set (EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n))) :=
    {p | p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.closedBall p.1 δ}
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
    ‖σ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (p.2 i)) + b) -
      σ (matVecMul W p.1 + b)‖) '' dom)

private lemma compact_copyInput_dom (n N : ℕ) (K δ : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) |
      p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.closedBall p.1 δ} := by
  let g : EuclideanSpace ℝ (Fin n) → (Fin N → EuclideanSpace ℝ (Fin n)) := fun x _ ↦ x
  have hcomp := isCompact_closedBall_prod_graph (R := K) (δ := δ) (g := g)
    (continuous_pi fun _ ↦ continuous_id)
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show {p : EuclideanSpace ℝ (Fin n) × (Fin 0 → EuclideanSpace ℝ (Fin n)) |
        p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin 0, p.2 i ∈ Metric.closedBall p.1 δ} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K ×ˢ Set.univ by ext ⟨_, _⟩; simp]
    exact (isCompact_closedBall 0 K).prod isCompact_univ
  · let _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have heq : {p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) |
        p.1 ∈ Metric.closedBall 0 K ∧ ∀ i : Fin N, p.2 i ∈ Metric.closedBall p.1 δ} =
        {p | p.1 ∈ Metric.closedBall 0 K ∧ p.2 ∈ Metric.closedBall (g p.1) δ} := by
      ext ⟨x, y⟩
      by_cases hδ : 0 ≤ δ
      · simp [Metric.mem_closedBall, dist_pi_le_iff hδ, g]
      · simp only [Set.mem_ofPred_eq, Metric.mem_closedBall]
        exact ⟨fun ⟨_, hy⟩ ↦ False.elim (by
            have : 0 ≤ dist (y ⟨0, Nat.pos_of_ne_zero hN⟩) x := dist_nonneg
            linarith [hy ⟨0, Nat.pos_of_ne_zero hN⟩]),
          fun ⟨_, hy⟩ ↦ False.elim (by
            have : 0 ≤ dist y (g x) := dist_nonneg
            linarith)⟩
    rwa [heq]

private lemma continuous_copyInput_integrand
    {σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hσ : Continuous σ)
    (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (N : ℕ)
    (F_arr : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      ‖σ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F_arr i) (p.2 i)) + b) -
        σ (matVecMul W p.1 + b)‖) :=
  Continuous.norm (Continuous.sub
    (hσ.comp (((continuous_sum_finset Finset.univ fun i _ ↦
        (continuous_matVecMul (V ⊙ F_arr i)).comp
          ((continuous_apply i).comp continuous_snd)).const_smul (N : ℝ)⁻¹).add continuous_const))
    (hσ.comp (((continuous_matVecMul W).comp continuous_fst).add continuous_const)))

theorem measurable_copyInputSup (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hσ : Continuous σ) (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (K δ : ℝ) (N : ℕ) : Measurable (copyInputSup σ V W b K δ N) := by
  refine measurable_sSup_compact_of_continuous (compact_copyInput_dom n N K δ) (fun p _ ↦ ?_)
    (fun F_arr ↦ (continuous_copyInput_integrand hσ V W b N F_arr).continuousOn)
  refine (Continuous.norm ((hσ.comp ((continuous_id.const_smul (N : ℝ)⁻¹).add
    continuous_const)).sub continuous_const)).measurable.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hhad : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ V ⊙ A) :=
    continuous_pi fun r ↦ continuous_pi fun c ↦
      continuous_const.mul ((continuous_apply c).comp (continuous_apply r))
  exact (continuous_matVecMul_uncurry m n).measurable.comp
    ((hhad.measurable.comp (measurable_pi_apply i)).prodMk measurable_const)

private lemma norm_sum_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (f : Fin N → E) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(N : ℝ)⁻¹ • ∑ i : Fin N, f i‖ ≤ C := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, f i‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (inv_nonneg.mpr hNpos.le)
    _ = C := by
        rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

private lemma matVecMul_finset_sum {ι : Type*} (s : Finset ι)
    (W : Matrix (Fin m) (Fin n) ℝ) (f : ι → EuclideanSpace ℝ (Fin n)) :
    matVecMul W (∑ i ∈ s, f i) = ∑ i ∈ s, matVecMul W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, matVecMul_add, ih, Finset.sum_insert ha]

private lemma finset_sum_matVecMul {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matVecMul (∑ i ∈ s, A i) x = ∑ i ∈ s, matVecMul (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_matVecMul, ih, Finset.sum_insert ha]

private lemma copyInputSup_bound_of_entrywise
    {σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {V W : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {K ρ M δ₁ η τ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (_hδ₁_pos : 0 < δ₁) (_hη_pos : 0 < η) (hτ_pos : 0 < τ)
    {C_rad : ℝ} (hC_rad : max (M * ‖V‖ * (K + 1) + ‖b‖) (‖W‖ * (K + 1) + ‖b‖) ≤ C_rad)
    (huc_C : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin m),
      y₁ ∈ Metric.closedBall 0 C_rad → y₂ ∈ Metric.closedBall 0 C_rad →
      dist y₁ y₂ < η → dist (σ y₁) (σ y₂) < ρ / 2)
    (huc_W : ∀ x y : EuclideanSpace ℝ (Fin n),
      x ∈ Metric.closedBall 0 (K + 1) → y ∈ Metric.closedBall 0 (K + 1) →
      dist y x < δ₁ → dist (σ (matVecMul W y + b)) (σ (matVecMul W x + b)) < ρ / 4)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hδ_lt_δ₁ : δ < δ₁)
    (hδ_pert : (M * ‖V‖ + ‖W‖) * δ < η / 2) (hτ_bd : τ * ‖V‖ * K < η / 2)
    {E_F : Matrix (Fin m) (Fin n) ℝ} (hVW : V ⊙ E_F = W)
    {N : ℕ} (hN : 0 < N) {F : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (hF_bd : ∀ i r c, |F i r c| ≤ M)
    (hF_avg : ∀ r c, |((N : ℝ)⁻¹ • ∑ i : Fin N, F i r c) - E_F r c| ≤ τ) :
    copyInputSup σ V W b K δ N F < ρ := by
  refine lt_of_le_of_lt (b := ρ / 2 + ρ / 4) (csSup_le ⟨_, ⟨⟨0, fun _ ↦ 0⟩,
    ⟨by simp [Metric.mem_closedBall, hK], fun _ ↦ by simp [Metric.mem_closedBall, hδ_pos.le]⟩,
    rfl⟩⟩ ?_) (by linarith)
  rintro _ ⟨⟨x, xtilde⟩, ⟨hx, hxtilde⟩, rfl⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_le : ‖x‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxt_le : ∀ i, ‖xtilde i‖ ≤ K + 1 := fun i ↦ by
    have hi : ‖xtilde i - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxtilde i
    calc ‖xtilde i‖ = ‖(xtilde i - x) + x‖ := by abel_nf
      _ ≤ ‖xtilde i - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ K + 1 := by linarith [hi.trans hδ_le_one]
  let xbar : EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • ∑ i : Fin N, xtilde i
  have hxbar_le : ‖xbar‖ ≤ K + 1 := norm_sum_avg_le hN xtilde hxt_le
  have hxbar_dist : dist xbar x ≤ δ := by
    rw [dist_eq_norm, show xbar - x = (N : ℝ)⁻¹ • ∑ i : Fin N, (xtilde i - x) by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]]
    exact norm_sum_avg_le hN (fun i ↦ xtilde i - x) fun i ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxtilde i
  let u := ((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (xtilde i)) + b
  let v := matVecMul W xbar + b
  have hu_mem : u ∈ Metric.closedBall 0 C_rad := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum_bd := norm_sum_avg_le hN (fun i ↦ matVecMul (V ⊙ F i) (xtilde i)) fun i ↦
      (norm_matVecMul_le_frobenius _ _).trans (mul_le_mul (frobenius_norm_hadamard_le V (F i)
        hM (hF_bd i)) (hxt_le i) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)))
    linarith [norm_add_le ((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (xtilde i)) b,
      (le_max_left (M * ‖V‖ * (K + 1) + ‖b‖) (‖W‖ * (K + 1) + ‖b‖)).trans hC_rad]
  have hv_mem : v ∈ Metric.closedBall 0 C_rad := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hW_bd := (norm_matVecMul_le_frobenius W xbar).trans
      (mul_le_mul_of_nonneg_left hxbar_le (norm_nonneg _))
    linarith [norm_add_le (matVecMul W xbar) b,
      (le_max_right (M * ‖V‖ * (K + 1) + ‖b‖) (‖W‖ * (K + 1) + ‖b‖)).trans hC_rad]
  have huv_split : u - v = matVecMul (V ⊙ (((N : ℝ)⁻¹ • ∑ i : Fin N, F i) - E_F)) x +
      (N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i - W) (xtilde i - x) := by
    have hM_eq : V ⊙ (((N : ℝ)⁻¹ • ∑ i : Fin N, F i) - E_F) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, V ⊙ F i) - W := by
      ext r c
      have hWrc : V r c * E_F r c = W r c := congrFun (congrFun hVW r) c
      simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      rw [mul_sub, hWrc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact congrArg (· - W r c) (Finset.sum_congr rfl fun i _ ↦ by ring)
    have h1 : matVecMul (((N : ℝ)⁻¹ • ∑ i : Fin N, V ⊙ F i) - W) x =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) x) - matVecMul W x := by
      rw [sub_matVecMul, smul_matVecMul, finset_sum_matVecMul]
    have h2 : (N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i - W) (xtilde i - x) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) (xtilde i)) -
        ((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i) x) - matVecMul W xbar + matVecMul W x := by
      simp_rw [sub_matVecMul, matVecMul_sub, Finset.sum_sub_distrib, smul_sub]
      rw [← matVecMul_finset_sum, ← matVecMul_smul, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
      abel
    rw [hM_eq, h1, h2]
    dsimp only [u, v]
    abel
  have hterm1 : ‖matVecMul (V ⊙ (((N : ℝ)⁻¹ • ∑ i : Fin N, F i) - E_F)) x‖ ≤ τ * ‖V‖ * K :=
    (norm_matVecMul_le_frobenius _ _).trans (mul_le_mul (frobenius_norm_hadamard_le V _ hτ_pos.le
      fun r c ↦ by simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        using hF_avg r c) hx_le (norm_nonneg _) (mul_nonneg hτ_pos.le (norm_nonneg _)))
  have hterm2 : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V ⊙ F i - W) (xtilde i - x)‖ ≤
      (M * ‖V‖ + ‖W‖) * δ := norm_sum_avg_le hN _ fun i ↦ by
    have hdx : ‖xtilde i - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxtilde i
    exact (norm_matVecMul_le_frobenius _ _).trans (mul_le_mul ((norm_sub_le (V ⊙ F i) W).trans
      (add_le_add (frobenius_norm_hadamard_le V (F i) hM (hF_bd i)) le_rfl)) hdx
      (norm_nonneg _) (add_nonneg (mul_nonneg hM (norm_nonneg _)) (norm_nonneg _)))
  have h1 := huc_C u v hu_mem hv_mem
    (by rw [dist_eq_norm, huv_split]; exact (norm_add_le _ _).trans_lt (by linarith))
  have h2 := huc_W x xbar (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hxbar_le) (hxbar_dist.trans_lt hδ_lt_δ₁)
  have htri := dist_triangle (σ u) (σ v) (σ (matVecMul W x + b))
  rw [dist_eq_norm] at htri
  linarith

theorem measurableSet_matrix_bounds (m n : ℕ) (M : ℝ) :
    MeasurableSet {A : Matrix (Fin m) (Fin n) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} := by
  rw [show {A : Matrix (Fin m) (Fin n) ℝ | ∀ r c, 0 ≤ A r c ∧ A r c ≤ M} =
    ⋂ r, ⋂ c, ({A | 0 ≤ A r c} ∩ {A | A r c ≤ M}) by ext; simp]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le measurable_const Matrix.measurable_apply).inter
      (measurableSet_le Matrix.measurable_apply measurable_const)

/-- General uniform-in-perturbation weak law of large numbers for an averaged filtered matrix
layer whenever `V ⊙ E[F] = W` (`UADNNs.tex:285-305` and `lem:copy-input`). -/
theorem lem_copy_input_of_hadamard_eq (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hσ : Continuous σ) (V W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (hF_meas : ∀ i, Measurable (F i))
    (hF_indep : iIndepFun F P) (hF_ident : ∀ i, IdentDistrib (F i) (F 0) P P)
    {M : ℝ} (hF_bd : ∀ᵐ ω ∂P, ∀ r c, 0 ≤ F 0 ω r c ∧ F 0 ω r c ≤ M)
    (hVW : V ⊙ (Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) = W)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ∃ δ > 0, Tendsto (fun N : ℕ ↦ P.real {ω | ρ <
        copyInputSup σ V W b K δ N (fun i : Fin N ↦ F i.1 ω)}) atTop (𝓝 0) := by
  let E_F : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  let C_rad := max (M' * ‖V‖ * (K + 1) + ‖b‖) (‖W‖ * (K + 1) + ‖b‖)
  obtain ⟨η, hη_pos, huc_C⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 C_rad).uniformContinuousOn_of_continuous hσ.continuousOn)
    (ρ / 2) (half_pos hρ)
  obtain ⟨δ₁, hδ₁_pos, huc_W⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 (K + 1)).uniformContinuousOn_of_continuous
      (hσ.comp ((continuous_matVecMul W).add continuous_const)).continuousOn) (ρ / 4) (by linarith)
  let δ : ℝ := min 1 (min (δ₁ / 2) ((η / 4) / (M' * ‖V‖ + ‖W‖ + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_pert : (M' * ‖V‖ + ‖W‖) * δ < η / 2 := by
    have hle := (min_le_right (1 : ℝ) _).trans
      (min_le_right (δ₁ / 2) ((η / 4) / (M' * ‖V‖ + ‖W‖ + 1)))
    have hden : 0 < M' * ‖V‖ + ‖W‖ + 1 := by positivity
    calc (M' * ‖V‖ + ‖W‖) * δ ≤ (M' * ‖V‖ + ‖W‖ + 1) * ((η / 4) / (M' * ‖V‖ + ‖W‖ + 1)) :=
          mul_le_mul (by linarith) hle hδ_pos.le (by positivity)
      _ = η / 4 := mul_div_cancel₀ _ hden.ne'
      _ < η / 2 := by linarith
  let τ : ℝ := (η / 4) / (‖V‖ * K + 1)
  have hτ_pos : 0 < τ := by positivity
  have hτ_bd : τ * ‖V‖ * K < η / 2 := by
    have hden : 0 < ‖V‖ * K + 1 := by positivity
    calc τ * ‖V‖ * K ≤ τ * (‖V‖ * K + 1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      _ = η / 4 := div_mul_cancel₀ _ hden.ne'
      _ < η / 2 := by linarith
  refine ⟨δ, hδ_pos, ?_⟩
  have hF_bd_all : ∀ᵐ ω ∂P, ∀ i r c, 0 ≤ F i ω r c ∧ F i ω r c ≤ M' := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hF_ident i).symm.ae_snd (measurableSet_matrix_bounds m n M) hF_bd]
      with ω hω r c using ⟨(hω r c).1, (hω r c).2.trans (le_max_left M 0)⟩
  let Snull : Set Ω := {ω | ¬∀ i r c, 0 ≤ F i ω r c ∧ F i ω r c ≤ M'}
  have hSnull : P Snull = 0 := ae_iff.mp hF_bd_all
  let Bbad : ℕ → Fin m → Fin n → Set Ω := fun N r c ↦
    {ω | τ ≤ ‖((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, F i ω r c) - E_F r c‖}
  have hWLLN : ∀ r c, Tendsto (fun N ↦ P.real (Bbad N r c)) atTop (𝓝 0) := fun r c ↦ by
    let X : ℕ → Ω → ℝ := fun i ω ↦ F i ω r c
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦ Matrix.measurable_apply.comp (hF_meas i)
    have hX_int : Integrable (X 0) P := Integrable.of_bound (hX_meas 0).aestronglyMeasurable M'
      (by
        filter_upwards [hF_bd] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (hω r c).1]
        exact (hω r c).2.trans (le_max_left M 0))
    have hin := tendstoInMeasure_avg_of_iid X (fun i ↦ (hX_meas i).aestronglyMeasurable) hX_int
      (fun _ _ hij ↦ (hF_indep.indepFun hij).comp Matrix.measurable_apply Matrix.measurable_apply)
      (fun i ↦ (hF_ident i).comp Matrix.measurable_apply)
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def, Bbad, X, E_F,
      Matrix.of_apply] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      ((tendstoInMeasure_iff_norm.mp hin) τ hτ_pos)
  have hsum_tend : Tendsto (fun N ↦ ∑ p : Fin m × Fin n, P.real (Bbad N p.1 p.2)) atTop (𝓝 0) :=
    Finset.induction_on (Finset.univ : Finset (Fin m × Fin n)) (by simp) fun a s ha ih ↦ by
      simpa [Finset.sum_insert ha] using (hWLLN a.1 a.2).add ih
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hsum_tend
  have hsub : {ω | ρ < copyInputSup σ V W b K δ N (fun i : Fin N ↦ F i.1 ω)} ⊆
      Snull ∪ ⋃ p : Fin m × Fin n, Bbad N p.1 p.2 := by
    intro ω hω
    by_cases hS : ω ∈ Snull
    · exact Or.inl hS
    · right
      simp only [Snull, Set.mem_ofPred_eq, not_not] at hS
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists, Bbad, Set.mem_ofPred_eq, not_le,
        Real.norm_eq_abs] at hnot
      exact (copyInputSup_bound_of_entrywise hK hρ hM' hδ₁_pos hη_pos hτ_pos le_rfl
        (fun y₁ y₂ hy₁ hy₂ hd ↦ huc_C y₁ hy₁ y₂ hy₂ hd)
        (fun x y hx hy hd ↦ huc_W y hy x hx hd) hδ_pos (min_le_left _ _)
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)))
        hδ_pert hτ_bd hVW hN
        (fun i r c ↦ by rw [abs_of_nonneg (hS i.1 r c).1]; exact (hS i.1 r c).2)
        (fun r c ↦ by
          have := (hnot ⟨r, c⟩).le
          rwa [Fin.sum_univ_eq_sum_range (fun i ↦ F i ω r c)])).not_gt hω
  calc P.real {ω | ρ < copyInputSup σ V W b K δ N (fun i : Fin N ↦ F i.1 ω)}
      ≤ P.real (Snull ∪ ⋃ p : Fin m × Fin n, Bbad N p.1 p.2) := measureReal_mono hsub
    _ ≤ P.real Snull + P.real (⋃ p : Fin m × Fin n, Bbad N p.1 p.2) := measureReal_union_le _ _
    _ ≤ ∑ p : Fin m × Fin n, P.real (Bbad N p.1 p.2) := by
        rw [measureReal_def, hSnull, ENNReal.toReal_zero, zero_add]
        exact measureReal_iUnion_fintype_le _

/-- Introductory single-edge lemma (`UADNNs.tex:285-305`): for any `{0, 1}`-valued i.i.d. filter
matrices `F i`, `K > 0`, and error tolerance `ρ > 0`, there exists `δ > 0` such that the
perturbation-supremum error between `σ(N⁻¹ ∑ (W ⊙ F^i) xtilde^i + b)` and `σ((W ⊙ E[F]) x + b)`
exceeds `ρ` with probability tending to `0` as `N → ∞`.
Note: `UADNNs.tex:286–304` literally writes `∃ δ > 0` before the convergence-in-probability
tolerance `ρ > 0`, which fails for fixed `δ` as shown in `ErrataWitnesses.lean`; placing
`{ρ : ℝ} (hρ : 0 < ρ)` before `∃ δ > 0` (matching `lem:copy-input` at `UADNNs.tex:925`, and noting
`Metric.ball ⊆ Metric.closedBall`) repairs this quantifier-order discrepancy (`README.md`,
`## Formalization Notes`). -/
theorem lem_copy_input_intro (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hσ : Continuous σ) (W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (hF_meas : ∀ i, Measurable (F i))
    (hF_indep : iIndepFun F P) (hF_ident : ∀ i, IdentDistrib (F i) (F 0) P P)
    (hF_bin : ∀ᵐ ω ∂P, ∀ r c, F 0 ω r c = 0 ∨ F 0 ω r c = 1)
    {K ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ) :
    ∃ δ > 0, Tendsto (fun N : ℕ ↦ P.real {ω | ρ <
        copyInputSup σ W (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) b K δ N
          (fun i : Fin N ↦ F i.1 ω)}) atTop (𝓝 0) :=
  lem_copy_input_of_hadamard_eq (M := 1) σ hσ W
    (W ⊙ Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P) b F hF_meas hF_indep hF_ident
    (by
      filter_upwards [hF_bin] with ω hω r c
      rcases hω r c with h | h <;> simp [h])
    rfl hK.le hρ

/-- Uniform-in-perturbation weak law of large numbers for an averaged rescaled filtered
matrix-vector layer (`lem:copy-input`, `UADNNs.tex:924-944`). -/
theorem lem_copy_input (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hσ : Continuous σ) (W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (hF_meas : ∀ i, Measurable (F i))
    (hF_indep : iIndepFun F P) (hF_ident : ∀ i, IdentDistrib (F i) (F 0) P P)
    {M : ℝ} (hF_bd : ∀ᵐ ω ∂P, ∀ r c, 0 ≤ F 0 ω r c ∧ F 0 ω r c ≤ M)
    (hE_pos : ∀ r c, 0 < ∫ ω, F 0 ω r c ∂P) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) :
    ∃ δ > 0, Tendsto (fun N : ℕ ↦ P.real {ω | ρ <
        copyInputSup σ (matDiv W (Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P)) W b K δ N
          (fun i : Fin N ↦ F i.1 ω)}) atTop (𝓝 0) :=
  lem_copy_input_of_hadamard_eq σ hσ (matDiv W (Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂P)) W b F
    hF_meas hF_indep hF_ident hF_bd
    (matDiv_hadamard_cancel W _ fun r c ↦ (hE_pos r c).ne') hK hρ

/-- Finite-sample consequence of `lem_copy_input` for any probability space hosting `N ≥ N₀`
mutually independent copies of a matrix law `μ`. -/
theorem lem_copy_input_fin_iid (σ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hσ : Continuous σ) (W : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (μ : Measure (Matrix (Fin m) (Fin n) ℝ)) [IsProbabilityMeasure μ]
    {M : ℝ} (hμ_bd : ∀ᵐ A ∂μ, ∀ r c, 0 ≤ A r c ∧ A r c ≤ M)
    (hE_pos : ∀ r c, 0 < ∫ A, A r c ∂μ) {K ρ κ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        (G : Fin N → Ω' → Matrix (Fin m) (Fin n) ℝ),
        (∀ i, Measurable (G i)) → iIndepFun G P' → (∀ i, HasLaw (G i) μ P') →
        P'.real {ω' | ρ < copyInputSup σ (matDiv W (Matrix.of fun r c ↦ ∫ A, A r c ∂μ)) W b
          K δ N (fun i ↦ G i ω')} < κ := by
  let Pinf : Measure (ℕ → Matrix (Fin m) (Fin n) ℝ) := Measure.infinitePi fun _ ↦ μ
  let F : ℕ → (ℕ → Matrix (Fin m) (Fin n) ℝ) → Matrix (Fin m) (Fin n) ℝ := fun i ω ↦ ω i
  have hF_meas : ∀ i, Measurable (F i) := fun i ↦ measurable_pi_apply i
  have hF_law : ∀ i, HasLaw (F i) μ Pinf :=
    fun i ↦ ⟨(hF_meas i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hF0_bd : ∀ᵐ ω ∂Pinf, ∀ r c, 0 ≤ F 0 ω r c ∧ F 0 ω r c ≤ M :=
    (ae_map_iff (hF_meas 0).aemeasurable (measurableSet_matrix_bounds m n M)).mp
      (by rwa [(hF_law 0).map_eq])
  have hE_eq : (Matrix.of fun r c ↦ ∫ ω', F 0 ω' r c ∂Pinf) =
      Matrix.of fun r c ↦ ∫ A, A r c ∂μ := by
    ext r c
    change ∫ ω', F 0 ω' r c ∂Pinf = ∫ A, A r c ∂μ
    rw [← (hF_law 0).map_eq,
      integral_map (hF_meas 0).aemeasurable Matrix.measurable_apply.aestronglyMeasurable]
  obtain ⟨δ, hδ_pos, htend⟩ := lem_copy_input σ hσ W b F hF_meas
    (iIndepFun_infinitePi fun _ ↦ measurable_id)
    (fun i ↦ ⟨(hF_meas i).aemeasurable, (hF_meas 0).aemeasurable,
      by rw [(hF_law i).map_eq, (hF_law 0).map_eq]⟩)
    hF0_bd (fun r c ↦ by
      have := congrFun (congrFun hE_eq r) c
      dsimp only [Matrix.of_apply] at this
      rw [this]
      exact hE_pos r c) hK hρ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend κ hκ
  refine ⟨δ, hδ_pos, N₀, fun N hN Ω' _ P' _ G hG_meas hG_indep hG_law ↦ ?_⟩
  let V := matDiv W (Matrix.of fun r c ↦ ∫ A, A r c ∂μ)
  let S : Set (Fin N → Matrix (Fin m) (Fin n) ℝ) := {arr | ρ < copyInputSup σ V W b K δ N arr}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_copyInputSup σ hσ V W b K δ N)
  have hG_map : P'.map (fun ω' i ↦ G i ω') = Measure.pi (fun _ : Fin N ↦ μ) := by
    rw [hG_indep.map_fun_eq_pi_map (fun i ↦ (hG_meas i).aemeasurable)]
    congr 1
    funext i
    exact (hG_law i).map_eq
  have hP_eq : P'.real {ω' | ρ < copyInputSup σ V W b K δ N (fun i ↦ G i ω')} =
      Pinf.real {ω | ρ < copyInputSup σ V W b K δ N (fun i : Fin N ↦ F i.1 ω)} := by
    change P'.real ((fun ω' i ↦ G i ω') ⁻¹' S) =
      Pinf.real ((fun (ω : ℕ → Matrix (Fin m) (Fin n) ℝ) (i : Fin N) ↦ ω i.1) ⁻¹' S)
    simp only [measureReal_def]
    rw [← Measure.map_apply (measurable_pi_iff.mpr hG_meas) hS, hG_map, ← infinitePi_map_fin μ N,
      Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hS]
  rw [hP_eq]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
  simpa only [V, ← hE_eq] using hlt

end CopyInput

/-! ### `μ`-Input-Copy Extensions and `ApProp` Inheritance (`lem:Propprob_inheritance`) -/

section PropProbInheritance

variable {d : ℕ} {ctx : FilteredBaseNet d}

private lemma castMatrix_W_eq {j₁ j₂ : Fin ctx.net.L} (hj : j₁ = j₂) :
    castDimMat hj (ctx.net.W j₁) = ctx.net.W j₂ := by
  subst hj; simp

private lemma castEuclid_b_eq {j₁ j₂ : Fin ctx.net.L} (hj : j₁ = j₂) :
    castDimVec (congrArg Fin.succ hj) (ctx.net.b j₁) = ctx.net.b j₂ := by
  subst hj; simp

private lemma castEuclid_applyActivation_eq {j₁ j₂ : Fin ctx.net.L} (hj : j₁ = j₂)
    (x : EuclideanSpace ℝ (Fin (ctx.net.dims j₁.succ))) :
    castDimVec (congrArg Fin.succ hj) (applyActivation (ctx.net.σ j₁) x) =
      applyActivation (ctx.net.σ j₂) (castDimVec (congrArg Fin.succ hj) x) := by
  subst hj; simp

/-- Morphism exhibiting `Γ'` as a `μ`-input-copy of `Γ` of size `N` at leaf `ℓ` (`de:mu-clone`). -/
structure MuInputCopyHom (Γ Γ' : DropoutTree ctx) (ℓ : Γ.V)
    (μ : Measure (Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)) (N : ℕ) where
  /-- `ℓ` is a leaf of `Γ`. -/
  hℓ : ℓ ∈ Γ.leaves
  /-- `ℓ` lies at level `k > 1`. -/
  hℓ_level : 1 < Γ.level ℓ
  /-- Tree embedding `ι : Γ.V ↪ Γ'.V`. -/
  ι : Γ.V ↪ Γ'.V
  /-- Measure-preserving projection `π : Γ'.Ω → Γ.Ω`. -/
  π : Γ'.Ω → Γ.Ω
  /-- Root preservation. -/
  hroot : ι Γ.root = Γ'.root
  /-- Measure preservation of `π`. -/
  hπ : MeasurePreserving π Γ'.P Γ.P
  /-- Level preservation along `ι`. -/
  hlevel : ∀ v : Γ.V, Γ'.level (ι v) = Γ.level v
  /-- Children of non-`ℓ` vertices match via `ι`. -/
  hchildren : ∀ v : Γ.V, v ≠ ℓ → Γ'.children (ι v) = (Γ.children v).map ι
  /-- Size of the input copy at `ι ℓ`. -/
  hsize : (Γ'.children (ι ℓ)).card = N
  /-- All newly attached children of `ι ℓ` are leaves of `Γ'`. -/
  hℓ_children_leaves : ∀ u' ∈ Γ'.children (ι ℓ), u' ∈ Γ'.leaves
  /-- Existing edges carry the `π`-pulled-back filter matrices of `Γ`. -/
  hF_old : ∀ (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (h' : Γ'.graph.Adj (ι u) (ι v) ∧ Γ'.graph.dist (ι v) Γ'.root + 1 =
      Γ'.graph.dist (ι u) Γ'.root) (ω' : Γ'.Ω),
    Γ'.F (ι v) (ι u) h' ω' =
      castDimMat (nodeLayerFin_eq_of_level_eq (hlevel v).symm) (Γ.F v u h (π ω'))
  /-- Incoming child edges at `ι ℓ` each have law `μ`. -/
  hF_new : ∀ (u' : Γ'.V) (hu' : u' ∈ Γ'.children (ι ℓ)),
    HasLaw (fun ω' ↦ castDimMat (nodeLayerFin_eq_of_level_eq (hlevel ℓ))
      (Γ'.F (ι ℓ) u' (Γ'.mem_children.mp hu') ω')) μ Γ'.P

/-- `Γ'` is a `μ`-input-copy of size `N` to the leaf `ℓ` of `Γ` (`de:mu-clone`). -/
def IsMuInputCopy (Γ Γ' : DropoutTree ctx) (ℓ : Γ.V)
    (μ : Measure (Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)) (N : ℕ) : Prop :=
  Nonempty (MuInputCopyHom Γ Γ' ℓ μ N)

private lemma MuInputCopyHom.V_rescaled_old {Γ Γ' : DropoutTree ctx} {ℓ : Γ.V} {μ N}
    (D : MuInputCopyHom Γ Γ' ℓ μ N) (v u : Γ.V)
    (h : Γ.graph.Adj u v ∧ Γ.graph.dist v Γ.root + 1 = Γ.graph.dist u Γ.root)
    (h' : Γ'.graph.Adj (D.ι u) (D.ι v) ∧ Γ'.graph.dist (D.ι v) Γ'.root + 1 =
      Γ'.graph.dist (D.ι u) Γ'.root) :
    V_rescaled Γ' (D.ι v) (D.ι u) h' =
      castDimMat (nodeLayerFin_eq_of_level_eq (D.hlevel v).symm) (V_rescaled Γ v u h) := by
  have hexp : expF Γ' (D.ι v) (D.ι u) h' =
      castDimMat (nodeLayerFin_eq_of_level_eq (D.hlevel v).symm) (expF Γ v u h) := by
    ext r c
    simp only [expF_apply, D.hF_old v u h h', castMatrix_apply]
    have h_eq : ∀ r₀ c₀, (∫ ω', Γ.F v u h (D.π ω') r₀ c₀ ∂Γ'.P) = ∫ ω, Γ.F v u h ω r₀ c₀ ∂Γ.P :=
      fun r₀ c₀ ↦ by
        rw [← D.hπ.map_eq]
        exact (integral_map D.hπ.measurable.aemeasurable
          ((Matrix.measurable_apply (i := r₀) (j := c₀)).comp
            (Γ.F_meas v u h)).aestronglyMeasurable).symm
    exact h_eq _ _
  rw [V_rescaled_def, hexp, ← castMatrix_W_eq (nodeLayerFin_eq_of_level_eq (D.hlevel v).symm),
    ← castDimMat_matDiv, V_rescaled_def]

private noncomputable def restrictInp {Γ Γ' : DropoutTree ctx} {ℓ : Γ.V} {μ N}
    (D : MuInputCopyHom Γ Γ' ℓ μ N) (ω' : Γ'.Ω) (xtilde' : Inp Γ') : Inp Γ := fun m ↦
  if hm : m.1 = ℓ then
    castDimVec (levelFin_eq_of_level_eq (hm ▸ D.hlevel ℓ)) (phiVertex Γ' (D.ι ℓ) ω' xtilde')
  else
    have hm' : D.ι m.1 ∈ Γ'.leaves := by
      rw [Γ'.mem_leaves, D.hchildren m.1 hm, Finset.map_eq_empty]
      exact Γ.mem_leaves.mp m.2
    castDimVec (levelFin_eq_of_level_eq (D.hlevel m.1)) (xtilde' ⟨D.ι m.1, hm'⟩)

private lemma phiVertex_muInputCopy {Γ Γ' : DropoutTree ctx} {ℓ : Γ.V} {μ N}
    (D : MuInputCopyHom Γ Γ' ℓ μ N) (ω' : Γ'.Ω) (xtilde' : Inp Γ') :
    ∀ v : Γ.V, phiVertex Γ' (D.ι v) ω' xtilde' =
      castDimVec (levelFin_eq_of_level_eq (D.hlevel v).symm)
        (phiVertex Γ v (D.π ω') (restrictInp D ω' xtilde')) := by
  have h : ∀ (k : ℕ) (v : Γ.V), Γ.level v ≤ k →
      phiVertex Γ' (D.ι v) ω' xtilde' =
        castDimVec (levelFin_eq_of_level_eq (D.hlevel v).symm)
          (phiVertex Γ v (D.π ω') (restrictInp D ω' xtilde')) := fun k ↦ by
    induction k with
    | zero =>
      intro v hv
      have := Γ.one_le_level v
      omega
    | succ k ih =>
      intro v hv
      by_cases hvℓ : v = ℓ
      · subst hvℓ
        rw [phiVertex_leaf Γ D.hℓ]
        simp [restrictInp, castDimVec_trans]
      · by_cases hleaf : v ∈ Γ.leaves
        · have hleaf' : D.ι v ∈ Γ'.leaves := by
            rw [Γ'.mem_leaves, D.hchildren v hvℓ, Finset.map_eq_empty]
            exact Γ.mem_leaves.mp hleaf
          rw [phiVertex_leaf Γ' hleaf', phiVertex_leaf Γ hleaf]
          simp [restrictInp, hvℓ, castDimVec_trans]
        · have hleaf' : D.ι v ∉ Γ'.leaves := fun hmem ↦ hleaf (Γ.mem_leaves.mpr (by
            rw [Γ'.mem_leaves, D.hchildren v hvℓ, Finset.map_eq_empty] at hmem
            exact hmem))
          rw [phiVertex_nonleaf Γ' hleaf', phiVertex_nonleaf Γ hleaf]
          have hcard : (Γ'.children (D.ι v)).card = (Γ.children v).card := by
            rw [D.hchildren v hvℓ, Finset.card_map]
          have hj := nodeLayerFin_eq_of_level_eq (D.hlevel v).symm
          have hsum : ∑ u' ∈ (Γ'.children (D.ι v)).attach,
              matVecMul (V_rescaled Γ' (D.ι v) u'.1 (Γ'.mem_children.mp u'.2) ⊙
                Γ'.F (D.ι v) u'.1 (Γ'.mem_children.mp u'.2) ω')
                (castDimVec (Γ'.levelFin_eq_castSucc_of_mem_children u'.2)
                  (phiVertex Γ' u'.1 ω' xtilde')) =
              castDimVec (congrArg Fin.succ hj)
                (∑ u ∈ (Γ.children v).attach,
                  matVecMul (V_rescaled Γ v u.1 (Γ.mem_children.mp u.2) ⊙
                    Γ.F v u.1 (Γ.mem_children.mp u.2) (D.π ω'))
                    (castDimVec (Γ.levelFin_eq_castSucc_of_mem_children u.2)
                      (phiVertex Γ u.1 (D.π ω') (restrictInp D ω' xtilde')))) := by
            rw [castDimVec_finset_sum]
            symm
            refine Finset.sum_bij (fun u _ ↦
                ⟨D.ι u.1, by rw [D.hchildren v hvℓ]; exact Finset.mem_map_of_mem _ u.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ heq ↦ Subtype.ext (D.ι.injective (Subtype.mk.inj heq)))
              (fun u' _ ↦ by
                obtain ⟨u, hu, hu_eq⟩ :=
                  Finset.mem_map.mp (by rw [← D.hchildren v hvℓ]; exact u'.2)
                exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, Subtype.ext hu_eq⟩) (fun u _ ↦ ?_)
            have h_old := Γ.mem_children.mp u.2
            have h_new := Γ'.mem_children.mp (show D.ι u.1 ∈ Γ'.children (D.ι v) by
              rw [D.hchildren v hvℓ]
              exact Finset.mem_map_of_mem _ u.2)
            dsimp only
            rw [D.V_rescaled_old v u.1 h_old h_new, D.hF_old v u.1 h_old h_new ω',
              ← castDimMat_hadamard, ih u.1 (by have := Γ.level_lt_of_mem_children u.2; omega),
              castDimVec_trans,
              castDimVec_matVecMul' hj (Γ.levelFin_eq_castSucc_of_mem_children u.2)]
          rw [hcard, hsum, ← castEuclid_b_eq hj, ← castEuclid_smul, ← castEuclid_add,
            ← castEuclid_applyActivation_eq hj, castDimVec_trans]
          rfl
  exact fun v ↦ h (Γ.level v) v le_rfl

private lemma copy_input_leaf_error_le {Γ Γ' : DropoutTree ctx} {ℓ : Γ.V} {μ N}
    (D : MuInputCopyHom Γ Γ' ℓ μ N) (hN : 0 < N)
    {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    (e : Fin N ≃ {u' : Γ'.V // u' ∈ Γ'.children (D.ι ℓ)})
    (G : Fin N → Γ'.Ω → Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)
    (hG_meas : ∀ i, Measurable (G i)) (hG_law : ∀ i, HasLaw (G i) μ Γ'.P)
    (hG_eq : ∀ i ω', G i ω' = castDimMat (nodeLayerFin_eq_of_level_eq (D.hlevel ℓ))
      (Γ'.F (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2) ω'))
    {η δ δ' : ℝ} (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 ctx.R)
    {xtilde' : Inp Γ'} (hxtilde' : xtilde' ∈ Metric.closedBall (inGamma Γ' x) δ')
    {ω' : Γ'.Ω} (hB_le : copyInputSup (applyActivation (ctx.net.σ (Γ.nodeLayerFin ℓ)))
      (matDiv (ctx.net.W (Γ.nodeLayerFin ℓ)) (Matrix.of fun r c ↦ ∫ A, A r c ∂μ))
      (ctx.net.W (Γ.nodeLayerFin ℓ)) (ctx.net.b (Γ.nodeLayerFin ℓ))
      (R_seq (Γ.nodeLayerFin ℓ).castSucc) η N (fun i ↦ G i ω') ≤ δ) :
    dist (castDimVec (levelFin_eq_of_level_eq (D.hlevel ℓ))
      (phiVertex Γ' (D.ι ℓ) ω' xtilde')) (inGamma Γ x ⟨ℓ, D.hℓ⟩) ≤ δ := by
  let j₀ := Γ.nodeLayerFin ℓ
  let m₀ := ctx.net.dims j₀.succ
  let n₀ := ctx.net.dims j₀.castSucc
  let σ₀ : EuclideanSpace ℝ (Fin m₀) → EuclideanSpace ℝ (Fin m₀) := applyActivation (ctx.net.σ j₀)
  let W₀ := ctx.net.W j₀
  let b₀ := ctx.net.b j₀
  let V₀ := matDiv W₀ (Matrix.of fun r c ↦ ∫ A, A r c ∂μ)
  have hjℓ := nodeLayerFin_eq_of_level_eq (D.hlevel ℓ)
  have h_succ_eq : Γ.levelFin ℓ = j₀.succ := (Γ.nodeLayerFin_succ_eq ℓ).symm
  have hm_leaf' : D.ι ℓ ∉ Γ'.leaves := by
    rw [Γ'.mem_leaves, ← Finset.card_eq_zero, D.hsize]
    exact hN.ne'
  have h_VF : ∀ i : Fin N,
      V_rescaled Γ' (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2) ⊙
        Γ'.F (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2) ω' =
      castDimMat hjℓ.symm (V₀ ⊙ G i ω') := fun i ↦ by
    have hexp : castDimMat hjℓ (expF Γ' (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2)) =
        Matrix.of fun r c ↦ ∫ A, A r c ∂μ := by
      have hF_eq : ∀ ω, Γ'.F (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2) ω =
          castDimMat hjℓ.symm (G i ω) := fun ω ↦ by rw [hG_eq i ω, castDimMat_cancel]
      ext r c
      simp only [castMatrix_apply, expF_apply, Matrix.of_apply, hF_eq, Fin.cast_cast,
        Fin.cast_eq_self]
      rw [← (hG_law i).map_eq]
      exact (integral_map (hG_meas i).aemeasurable
        Matrix.measurable_apply.aestronglyMeasurable).symm
    have hV : castDimMat hjℓ (V_rescaled Γ' (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2)) = V₀ := by
      rw [V_rescaled_def, castDimMat_matDiv, castMatrix_W_eq hjℓ, hexp]
    rw [← hV, hG_eq i ω', ← castDimMat_hadamard, castDimMat_cancel]
  let z := ctx.net.evalPrefix j₀.1 (Nat.le_of_lt j₀.isLt) x
  have h_lv_child : ∀ i : Fin N, Γ'.level (e i).1 = j₀.1 := fun i ↦ by
    have := Γ'.level_mem_children (e i).2
    have := D.hlevel ℓ
    change Γ'.level (e i).1 = (Γ.nodeLayerFin ℓ).1
    simp [DropoutTree.nodeLayerFin_val]
    omega
  let z_tilde : Fin N → EuclideanSpace ℝ (Fin n₀) := fun i ↦
    castDimVec (Fin.ext (h_lv_child i) : Γ'.levelFin (e i).1 = j₀.castSucc)
      (xtilde' ⟨(e i).1, D.hℓ_children_leaves _ (e i).2⟩)
  have hphi_eq : castDimVec h_succ_eq (castDimVec (levelFin_eq_of_level_eq (D.hlevel ℓ))
      (phiVertex Γ' (D.ι ℓ) ω' xtilde')) =
      σ₀ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V₀ ⊙ G i ω') (z_tilde i)) + b₀) := by
    rw [phiVertex_nonleaf Γ' hm_leaf']
    have hsum_e : ∑ u' ∈ (Γ'.children (D.ι ℓ)).attach,
        matVecMul (V_rescaled Γ' (D.ι ℓ) u'.1 (Γ'.mem_children.mp u'.2) ⊙
          Γ'.F (D.ι ℓ) u'.1 (Γ'.mem_children.mp u'.2) ω')
          (castDimVec (Γ'.levelFin_eq_castSucc_of_mem_children u'.2)
            (phiVertex Γ' u'.1 ω' xtilde')) =
        castDimVec (congrArg Fin.succ hjℓ.symm)
          (∑ i : Fin N, matVecMul (V₀ ⊙ G i ω') (z_tilde i)) := by
      rw [castDimVec_finset_sum]
      refine Finset.sum_bij (fun u' _ ↦ e.symm ⟨u'.1, u'.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext (congrArg Subtype.val (e.symm.injective heq)))
        (fun i _ ↦ ⟨⟨(e i).1, (e i).2⟩, Finset.mem_attach _ _, by simp⟩) (fun u' _ ↦ ?_)
      set i := e.symm ⟨u'.1, u'.2⟩
      have h_gen : ∀ (w : {w // w ∈ Γ'.children (D.ι ℓ)}), w = e i →
          V_rescaled Γ' (D.ι ℓ) w.1 (Γ'.mem_children.mp w.2) ⊙
            Γ'.F (D.ι ℓ) w.1 (Γ'.mem_children.mp w.2) ω' = castDimMat hjℓ.symm (V₀ ⊙ G i ω') ∧
          castDimVec (Γ'.levelFin_eq_castSucc_of_mem_children w.2)
            (xtilde' ⟨w.1, D.hℓ_children_leaves w.1 w.2⟩) =
            castDimVec ((rfl : j₀.castSucc = j₀.castSucc).trans (congrArg Fin.castSucc hjℓ.symm))
              (z_tilde i) := by
        rintro w rfl
        exact ⟨h_VF i, (castDimVec_trans (Fin.ext (h_lv_child i)) _ _).symm⟩
      obtain ⟨h_VF_u', h_zt_u'⟩ := h_gen ⟨u'.1, u'.2⟩ (e.apply_symm_apply ⟨u'.1, u'.2⟩).symm
      rw [phiVertex_leaf Γ' (D.hℓ_children_leaves u'.1 u'.2) ω' xtilde', h_VF_u', h_zt_u',
        castDimVec_matVecMul' hjℓ.symm rfl, castDimVec_rfl]
    rw [D.hsize, hsum_e, ← castEuclid_b_eq hjℓ.symm, ← castEuclid_smul, ← castEuclid_add,
      ← castEuclid_applyActivation_eq hjℓ.symm, castDimVec_trans, castDimVec_trans,
      castDimVec_trans, castDimVec_rfl]
  have hin_eq : castDimVec h_succ_eq (inGamma Γ x ⟨ℓ, D.hℓ⟩) = σ₀ (matVecMul W₀ z + b₀) := by
    have h1 : Γ.level ℓ = j₀.1 + 1 := by
      have := Γ.one_le_level ℓ
      simp [j₀, DropoutTree.nodeLayerFin_val]
      omega
    have h2 : castDimVec h_succ_eq (inGamma Γ x ⟨ℓ, D.hℓ⟩) =
        ctx.net.evalPrefix (j₀.1 + 1) j₀.isLt x :=
      castEuclid_evalPrefix (Γ.level_le ℓ) j₀.isLt h1 x
    rw [h2, FeedforwardNet.evalPrefix_succ, FeedforwardNet.evalLayer_def]
  have hz_mem : z ∈ Metric.closedBall 0 (R_seq j₀.castSucc) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlt := est_transfer_Rjs hR hx j₀.1 (Nat.le_of_lt j₀.isLt)
    change ‖z‖ < R_seq j₀.castSucc - 1 at hlt
    linarith
  have hzt_mem : ∀ i : Fin N, z_tilde i ∈ Metric.closedBall z η := fun i ↦ by
    have h_le := (dist_inp_le_iff hδ'_pos.le).mp hxtilde' ⟨(e i).1, D.hℓ_children_leaves _ (e i).2⟩
    have h_in' : z = castDimVec (Fin.ext (h_lv_child i) : Γ'.levelFin (e i).1 = j₀.castSucc)
        (inGamma Γ' x ⟨(e i).1, D.hℓ_children_leaves _ (e i).2⟩) := by
      ext idx
      rw [castEuclid_apply]
      exact ofLp_evalPrefix_eq (Nat.le_of_lt j₀.isLt) (Γ'.level_le (e i).1)
        (h_lv_child i).symm x _ _ rfl
    rw [Metric.mem_closedBall, h_in', dist_castEuclid]
    exact h_le.trans hδ'_le
  have h_sup_mem : ‖σ₀ (((N : ℝ)⁻¹ • ∑ i : Fin N, matVecMul (V₀ ⊙ G i ω') (z_tilde i)) + b₀) -
      σ₀ (matVecMul W₀ z + b₀)‖ ≤
      copyInputSup σ₀ V₀ W₀ b₀ (R_seq j₀.castSucc) η N (fun i ↦ G i ω') :=
    le_csSup ((compact_copyInput_dom n₀ N (R_seq j₀.castSucc) η).image
      (continuous_copyInput_integrand (continuous_applyActivation (ctx.net.hσ j₀) m₀)
        V₀ W₀ b₀ N (fun i ↦ G i ω'))).bddAbove ⟨⟨z, z_tilde⟩, ⟨hz_mem, hzt_mem⟩, rfl⟩
  rw [← dist_castEuclid (congrArg ctx.net.dims h_succ_eq)]
  change dist (castDimVec h_succ_eq _) (castDimVec h_succ_eq _) ≤ δ
  rw [dist_eq_norm, hphi_eq, hin_eq]
  exact h_sup_mem.trans hB_le

/-- Inheritance of `ApProp` under sufficiently large `μ`-input-copy extensions at a leaf `ℓ` of
level `k > 1` (`lem:Propprob_inheritance`). -/
theorem lem_propprob_inheritance {R_seq : Fin (ctx.net.L + 1) → ℝ} (hR : ValidRadii ctx R_seq)
    (Γ : DropoutTree ctx) (ℓ : Γ.V) (_hℓ : ℓ ∈ Γ.leaves) (_hℓ_level : 1 < Γ.level ℓ)
    (μ : Measure (Matrix (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).succ))
      (Fin (ctx.net.dims (Γ.nodeLayerFin ℓ).castSucc)) ℝ)) [IsProbabilityMeasure μ]
    (hμ_bin : ∀ᵐ A ∂μ, ∀ r c, A r c = 0 ∨ A r c = 1)
    (hμ_prob : ∀ r c, ctx.β ≤ μ.real {A | A r c = 1})
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hap : ApProp Γ R_seq δ ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (Γ' : DropoutTree ctx),
      IsMuInputCopy Γ Γ' ℓ μ N → ∃ δ' > 0, ApProp Γ' R_seq δ' ε := by
  have _ := hε
  let j₀ := Γ.nodeLayerFin ℓ
  let m₀ := ctx.net.dims j₀.succ
  let σ₀ : EuclideanSpace ℝ (Fin m₀) → EuclideanSpace ℝ (Fin m₀) := applyActivation (ctx.net.σ j₀)
  let R_L := R_seq ⟨ctx.net.L, Nat.lt_succ_self ctx.net.L⟩
  let S_A : Set Γ.Ω := {ω | ε / 2 < apSup Γ δ ω}
  have hSA_meas : MeasurableSet S_A := measurableSet_lt measurable_const (measurable_apSup Γ δ)
  let κ : ℝ := (ε / (4 * R_L)) ^ ctx.q - Γ.P.real S_A
  have hκ : 0 < κ := sub_pos.mpr hap
  have hμ_bd : ∀ᵐ A ∂μ, ∀ r c, 0 ≤ A r c ∧ A r c ≤ 1 := by
    filter_upwards [hμ_bin] with A hA r c
    rcases hA r c with h | h <;> simp [h]
  have hE_pos : ∀ r c, 0 < ∫ A, A r c ∂μ := fun r c ↦ by
    let S : Set (Matrix (Fin m₀) (Fin (ctx.net.dims j₀.castSucc)) ℝ) := {A | A r c = 1}
    have hS : MeasurableSet S := (measurableSet_singleton (1 : ℝ)).preimage Matrix.measurable_apply
    have hae : (fun A ↦ A r c) =ᵐ[μ] S.indicator 1 := by
      filter_upwards [hμ_bin] with A hA
      rcases hA r c with h0 | h1
      · have hnot : A ∉ S := by
          rw [Set.mem_ofPred_eq, h0]
          norm_num
        simp [h0, hnot]
      · have hmem : A ∈ S := h1
        simp [h1, hmem]
    rw [integral_congr_ae hae, integral_indicator_one hS]
    exact ctx.hβ_pos.trans_le (hμ_prob r c)
  obtain ⟨η, hη_pos, N₀_raw, hN₀⟩ := lem_copy_input_fin_iid σ₀
    (continuous_applyActivation (ctx.net.hσ j₀) m₀) (ctx.net.W j₀) (ctx.net.b j₀)
    μ hμ_bd hE_pos (hR.pos j₀.castSucc).le hδ hκ
  refine ⟨max N₀_raw 1, fun N hN Γ' ⟨D⟩ ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  let δ' : ℝ := min δ η
  have hδ'_pos : 0 < δ' := lt_min hδ hη_pos
  refine ⟨δ', hδ'_pos, ?_⟩
  let e : Fin N ≃ {u' : Γ'.V // u' ∈ Γ'.children (D.ι ℓ)} :=
    (Fintype.equivFinOfCardEq (by simp [D.hsize] :
      Fintype.card {u' : Γ'.V // u' ∈ Γ'.children (D.ι ℓ)} = N)).symm
  let G : Fin N → Γ'.Ω → Matrix (Fin m₀) (Fin (ctx.net.dims j₀.castSucc)) ℝ := fun i ω' ↦
    castDimMat (nodeLayerFin_eq_of_level_eq (D.hlevel ℓ))
      (Γ'.F (D.ι ℓ) (e i).1 (Γ'.mem_children.mp (e i).2) ω')
  have hG_meas : ∀ i, Measurable (G i) :=
    fun i ↦ (continuous_castMatrix _ _).measurable.comp (Γ'.F_meas _ _ _)
  let ChildDom := {u : Γ'.V // Γ'.graph.Adj u (D.ι ℓ) ∧
    Γ'.graph.dist (D.ι ℓ) Γ'.root + 1 = Γ'.graph.dist u Γ'.root}
  have hG_indep : iIndepFun G Γ'.P := ((Γ'.children_indep (D.ι ℓ)).precomp
    (fun _ _ heq ↦ e.injective (Subtype.ext (congrArg (Subtype.val : ChildDom → Γ'.V) heq)) :
      Function.Injective (fun i ↦ (⟨(e i).1, Γ'.mem_children.mp (e i).2⟩ : ChildDom)))).comp
    (fun _ ↦ castMatrix _ _) (fun _ ↦ (continuous_castMatrix _ _).measurable)
  let ℬ : Set Γ'.Ω := {ω' | δ < copyInputSup σ₀
    (matDiv (ctx.net.W j₀) (Matrix.of fun r c ↦ ∫ A, A r c ∂μ)) (ctx.net.W j₀) (ctx.net.b j₀)
    (R_seq j₀.castSucc) η N (fun i ↦ G i ω')}
  have hB_lt : Γ'.P.real ℬ < κ :=
    hN₀ N (le_trans (le_max_left _ _) hN) G hG_meas hG_indep (fun i ↦ D.hF_new (e i).1 (e i).2)
  let 𝒜 : Set Γ'.Ω := D.π ⁻¹' S_A
  have hA_eq : Γ'.P.real 𝒜 = Γ.P.real S_A := by
    rw [measureReal_def, ← Measure.map_apply D.hπ.measurable hSA_meas, D.hπ.map_eq, measureReal_def]
  have hsub : {ω' | ε / 2 < apSup Γ' δ' ω'} ⊆ 𝒜 ∪ ℬ := by
    intro ω' hω'
    by_cases hA : ω' ∈ 𝒜
    · exact Or.inl hA
    · by_cases hB : ω' ∈ ℬ
      · exact Or.inr hB
      · exfalso
        have hle_A : apSup Γ δ (D.π ω') ≤ ε / 2 := not_lt.mp hA
        have hle_B : copyInputSup σ₀ (matDiv (ctx.net.W j₀) (Matrix.of fun r c ↦ ∫ A, A r c ∂μ))
            (ctx.net.W j₀) (ctx.net.b j₀) (R_seq j₀.castSucc) η N (fun i ↦ G i ω') ≤ δ :=
          not_lt.mp hB
        have hap_le : apSup Γ' δ' ω' ≤ ε / 2 := by
          refine csSup_le ⟨_, ⟨⟨0, inGamma Γ' 0⟩, ⟨by simp [Metric.mem_closedBall, ctx.hR.le],
            by simp [Metric.mem_closedBall, hδ'_pos.le]⟩, rfl⟩⟩ ?_
          rintro _ ⟨⟨x, xtilde'⟩, ⟨hx, hxtilde'⟩, rfl⟩
          let xtilde_Γ := restrictInp D ω' xtilde'
          have hxtilde_Γ : xtilde_Γ ∈ Metric.closedBall (inGamma Γ x) δ := by
            refine (dist_inp_le_iff hδ.le).mpr fun m ↦ ?_
            by_cases hm : m.1 = ℓ
            · simp only [xtilde_Γ, restrictInp, hm, ↓reduceDIte]
              have h_leaf := copy_input_leaf_error_le D hN_pos hR e G hG_meas
                (fun i ↦ D.hF_new (e i).1 (e i).2) (fun _ _ ↦ rfl) hδ'_pos (min_le_right _ _)
                hx hxtilde' hle_B
              rcases m with ⟨m_v, hm_v⟩
              dsimp only at hm
              subst hm
              exact h_leaf
            · have hm' : D.ι m.1 ∈ Γ'.leaves := by
                rw [Γ'.mem_leaves, D.hchildren m.1 hm, Finset.map_eq_empty]
                exact Γ.mem_leaves.mp m.2
              have h_in' := (castEuclid_evalPrefix (Γ'.level_le (D.ι m.1)) (Γ.level_le m.1)
                (D.hlevel m.1) x).symm
              simp only [xtilde_Γ, restrictInp, hm, ↓reduceDIte]
              change dist _ (inGamma Γ x m) ≤ δ
              rw [show inGamma Γ x m = castEuclid _ (inGamma Γ' x ⟨D.ι m.1, hm'⟩) from h_in',
                dist_castEuclid]
              exact ((dist_inp_le_iff hδ'_pos.le).mp hxtilde'
                ⟨D.ι m.1, hm'⟩).trans (min_le_left _ _)
          have h_root_eq : phiGammaRoot Γ' ω' xtilde' = phiGammaRoot Γ (D.π ω') xtilde_Γ := by
            have hpr := phiVertex_muInputCopy D ω' xtilde' Γ.root
            have hr1 : ∀ v (hv : v = Γ'.root), phiGammaRoot Γ' ω' xtilde' =
                (phiVertex Γ' v ω' xtilde').ofLp
                  ⟨0, by rw [hv, Γ'.levelFin_root, ctx.net.h_out]; exact zero_lt_one⟩ := by
              rintro v rfl; rfl
            rw [hr1 (D.ι Γ.root) D.hroot, hpr, castEuclid_apply]
            exact congrArg (phiVertex Γ Γ.root (D.π ω') xtilde_Γ).ofLp (Fin.ext rfl)
          dsimp only
          rw [h_root_eq, phiVertexDet_inGamma_eq_eval, ← phiVertexDet_inGamma_eq_eval Γ x]
          exact (le_apSup (D.π ω') hx hxtilde_Γ).trans hle_A
        exact hω'.not_ge hap_le
  calc Γ'.P.real {ω' | ε / 2 < apSup Γ' δ' ω'}
      ≤ Γ'.P.real (𝒜 ∪ ℬ) := measureReal_mono hsub
    _ ≤ Γ'.P.real 𝒜 + Γ'.P.real ℬ := measureReal_union_le _ _
    _ < Γ.P.real S_A + κ := by linarith
    _ = (ε / (4 * R_L)) ^ ctx.q := by simp [κ]

end PropProbInheritance

end Papers.arxiv_2012_10351
