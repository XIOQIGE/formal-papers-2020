module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.ExpanderPolymers

import all Papers.arxiv_2007_08293.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SPMC and CTC Conditions for Hard-Core Polymers on Bipartite Expanders

Verification of the polymer-dynamics clique cover, size function, strong polymer mixing condition
(`SatisfiesSPMC`), and clique truncation condition (`SatisfiesCTC`) for `hcPolymerModel` in the
proof of `thm:hc_appx` (`appendix.tex:815-860`) of *Polymer Dynamics via Cliques: New Conditions
for Approximations* (`arXiv:2007.08293`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2007_08293.hcCliqueCover`, `Papers.arxiv_2007_08293.mem_hcCliqueCover_clique`
- `Papers.arxiv_2007_08293.hcSizeFunction`, `Papers.arxiv_2007_08293.hcSizeFunction_apply`
- `Papers.arxiv_2007_08293.hcPolymerModel_satisfiesSPMC`
- `Papers.arxiv_2007_08293.hcPolymerModel_satisfiesCTC`

## Source correspondence

- `content/appendix.tex`: lines 815–860 (`thm:hc_appx`).

## Formalization Notes

None for the conditions verified in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2007_08293

/-! ### 1. Clique Cover, Size Function, SPMC, and CTC for Bipartite Expanders -/

section ExpanderConditions

/-- Canonical vertex-indexed clique cover of `hcPolymerModel G side hs hlam`: clique `i` consists
of all side polymers containing the `i`-th vertex of `side`. -/
noncomputable def hcCliqueCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam : 0 < lam) : CliqueCover (hcPolymerModel G side hs hlam) side.card where
  pos := by omega
  clique i := {γ : hcPolymer G side | (side.equivFin.symm i).1 ∈ γ.val}
  isClique i := by
    rw [isPolymerClique_iff]
    intro γ hγ γ' hγ'
    rw [hcPolymerModel_incompat]
    exact ⟨(side.equivFin.symm i).1, hγ, (side.equivFin.symm i).1, hγ', by simp⟩
  cover γ := by
    obtain ⟨u, hu⟩ := γ.nonempty
    refine ⟨side.equivFin ⟨u, γ.subset hu⟩, ?_⟩
    change (side.equivFin.symm (side.equivFin ⟨u, γ.subset hu⟩)).1 ∈ γ.val
    simpa using hu

@[simp]
lemma mem_hcCliqueCover_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin side.card) (γ : hcPolymer G side) :
    γ ∈ (hcCliqueCover G side hs hlam).clique i ↔ (side.equivFin.symm i).1 ∈ γ.val :=
  Iff.rfl

/-- Canonical polymer size function `s(γ) = |γ|` for `hcPolymer G side`. -/
noncomputable def hcSizeFunction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : Finset V) : SizeFunction (hcPolymer G side) where
  toFun γ := (γ.val.card : ℝ)
  pos γ := Nat.cast_pos.mpr (Finset.card_pos.mpr γ.nonempty)

@[simp]
lemma hcSizeFunction_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : Finset V) (γ : hcPolymer G side) :
    hcSizeFunction G side γ = (γ.val.card : ℝ) := by rfl

private lemma hcWeight_le_of_expander {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} {α lam : ℝ}
    (hα : 0 < α) (hlam1 : 1 ≤ lam)
    (hexp : ∀ S : Finset V, S ⊆ side → (S.card : ℝ) ≤ (side.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))
    (γ : hcPolymer G side) :
    hcWeight G lam γ ≤ (1 / lam ^ α) ^ γ.val.card := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have h1lam_pos : 0 < 1 + lam := by positivity
  have h1lam_ge1 : 1 ≤ 1 + lam := by linarith
  have hN := hexp γ.val γ.subset γ.small
  have hpowN : (1 + lam) ^ ((1 + α) * (γ.val.card : ℝ)) ≤
      (1 + lam) ^ (graphNeighbors G γ.val).card := by
    rw [← Real.rpow_natCast (1 + lam)]
    exact Real.rpow_le_rpow_of_exponent_le h1lam_ge1 hN
  have hsplit : (1 + lam) ^ ((1 + α) * (γ.val.card : ℝ)) =
      (1 + lam) ^ γ.val.card * (1 + lam) ^ (α * (γ.val.card : ℝ)) := by
    rw [show (1 + α) * (γ.val.card : ℝ) = (γ.val.card : ℝ) + α * (γ.val.card : ℝ) by ring,
      Real.rpow_add h1lam_pos, Real.rpow_natCast]
  have hle1 : lam ^ γ.val.card ≤ (1 + lam) ^ γ.val.card :=
    pow_le_pow_left₀ hlam_pos.le (by linarith) _
  have hle2 : (lam ^ α) ^ γ.val.card ≤ (1 + lam) ^ (α * (γ.val.card : ℝ)) := by
    rw [← Real.rpow_natCast (lam ^ α), ← Real.rpow_mul hlam_pos.le]
    exact Real.rpow_le_rpow hlam_pos.le (by linarith) (by positivity)
  have hden : lam ^ γ.val.card * (lam ^ α) ^ γ.val.card ≤
      (1 + lam) ^ (graphNeighbors G γ.val).card :=
    (mul_le_mul hle1 hle2 (by positivity) (by positivity)).trans (hsplit ▸ hpowN)
  rw [hcWeight_def, one_div, inv_pow, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc lam ^ γ.val.card * (lam ^ α) ^ γ.val.card
      ≤ (1 + lam) ^ (graphNeighbors G γ.val).card := hden
    _ = 1 * (1 + lam) ^ (graphNeighbors G γ.val).card := (one_mul _).symm

private lemma le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 ≤ b) : a ≤ √b := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt hab

private lemma two_five_lt_sqrt_two_pi : (2.5 : ℝ) < √(2 * Real.pi) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hlt : (2.5 : ℝ) ^ 2 < 2 * Real.pi := by linarith
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
  exact Real.sqrt_lt_sqrt (by positivity) hlt

private lemma sum_filter_hcPolymer_root_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} {α lam : ℝ}
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hwt : ∀ γ : hcPolymer G side, hcWeight G lam γ ≤ (1 / lam ^ α) ^ γ.val.card)
    (hlam_pos : 0 < lam) (u : V) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    let r : ℝ := Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α
    ∑ γ ∈ Finset.univ.filter (fun γ : hcPolymer G side ↦ u ∈ γ.val),
        g γ.val.card * hcWeight G lam γ ≤
      ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
        ∑ k ∈ Finset.Icc 1 side.card, g k * r ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  intro r
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hlamα_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam_pos α
  let S := Finset.univ.filter (fun γ : hcPolymer G side ↦ u ∈ γ.val)
  have hmaps : ∀ γ ∈ S, γ.val.card ∈ Finset.Icc 1 side.card := fun γ _ ↦
    Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty, Finset.card_le_card γ.subset⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ k ∈ Finset.Icc 1 side.card,
      ∑ γ ∈ S.filter (fun γ ↦ γ.val.card = k), g γ.val.card * hcWeight G lam γ ≤
        ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) * (g k * r ^ k / (k : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    let T := Finset.univ.filter fun W : Finset V ↦
      u ∈ W ∧ #W = k ∧ ((G.graphPower 2).induce (W : Set V)).Connected
    have hcard_le : (S.filter (fun γ ↦ γ.val.card = k)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn hcPolymer.val ?_ fun a _ b _ h ↦ hcPolymer.ext h
      intro γ hγ
      simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and] at hγ
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ.1, hγ.2, γ.connected⟩)
    have hdeg2 : ∀ v, (G.graphPower 2).degree v ≤ Δ ^ 2 := degree_graphPower_two_le hdeg
    have hcount : (T.card : ℝ) ≤
        (Real.exp 1) ^ k * ((Δ : ℝ) ^ 2) ^ (k - 1) /
          ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi)) := by
      have hc := @count_vertex_finset V _ _ (G.graphPower 2) (Classical.decRel _)
        u (Δ ^ 2) k (fun v ↦ by convert hdeg2 v) hk1
      have hcast : (((Δ ^ 2 : ℕ) : ℝ) ^ (k - 1)) = ((Δ : ℝ) ^ 2) ^ (k - 1) := by
        push_cast; rfl
      simpa [T, hcast] using hc
    have hle_each : ∀ γ ∈ S.filter (fun γ ↦ γ.val.card = k),
        g γ.val.card * hcWeight G lam γ ≤ g k * (1 / lam ^ α) ^ k := fun γ hγ ↦ by
      have hk_eq : γ.val.card = k := (Finset.mem_filter.mp hγ).2
      rw [hk_eq]
      exact mul_le_mul_of_nonneg_left (hk_eq ▸ hwt γ) (hg k)
    have hsum1 : ∑ γ ∈ S.filter (fun γ ↦ γ.val.card = k), g γ.val.card * hcWeight G lam γ ≤
        (T.card : ℝ) * (g k * (1 / lam ^ α) ^ k) := by
      have hg_nn : 0 ≤ g k * (1 / lam ^ α) ^ k := mul_nonneg (hg k) (by positivity)
      calc ∑ γ ∈ S.filter (fun γ ↦ γ.val.card = k), g γ.val.card * hcWeight G lam γ
          ≤ ∑ _γ ∈ S.filter (fun γ ↦ γ.val.card = k), g k * (1 / lam ^ α) ^ k :=
            Finset.sum_le_sum hle_each
        _ = ((S.filter (fun γ ↦ γ.val.card = k)).card : ℝ) * (g k * (1 / lam ^ α) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T.card : ℝ) * (g k * (1 / lam ^ α) ^ k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hg_nn
    have hg_nn : 0 ≤ g k * (1 / lam ^ α) ^ k := mul_nonneg (hg k) (by positivity)
    refine hsum1.trans ((mul_le_mul_of_nonneg_right hcount hg_nn).trans_eq ?_)
    have hpow_pred : ((Δ : ℝ) ^ 2) ^ (k - 1) = ((Δ : ℝ) ^ 2)⁻¹ * ((Δ : ℝ) ^ 2) ^ k := by
      have h1 : (Δ : ℝ) ^ 2 * ((Δ : ℝ) ^ 2) ^ (k - 1) = ((Δ : ℝ) ^ 2) ^ k := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk1]
      have hΔ2_ne : (Δ : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hΔ2_ne]; exact h1
    have hΔ2_ne : (Δ : ℝ) ^ 2 ≠ 0 := by positivity
    have hsqrt_ne : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
    have hkr_ne : (k : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    have hpow_r : (Real.exp 1) ^ k * ((Δ : ℝ) ^ 2) ^ k * (1 / lam ^ α) ^ k = r ^ k := by
      rw [← mul_pow, ← mul_pow, mul_one_div]
    rw [hpow_pred]
    calc ((Real.exp 1) ^ k * (((Δ : ℝ) ^ 2)⁻¹ * ((Δ : ℝ) ^ 2) ^ k) /
            ((k : ℝ) ^ ((3 : ℝ) / 2) * √(2 * Real.pi))) * (g k * (1 / lam ^ α) ^ k)
        = ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
            (g k * ((Real.exp 1) ^ k * ((Δ : ℝ) ^ 2) ^ k * (1 / lam ^ α) ^ k) /
              (k : ℝ) ^ ((3 : ℝ) / 2)) := by
          field_simp [hΔ2_ne, hsqrt_ne, hkr_ne]
      _ = ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) * (g k * r ^ k / (k : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [hpow_r]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (a m : ℕ) :
    ∑ k ∈ Finset.Icc a m, (f k - f (k + 1)) = if a ≤ m then f a - f (m + 1) else 0 := by
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · simp only [Finset.Icc_eq_empty (by omega : ¬ a ≤ 0), Finset.sum_empty]
      split_ifs <;> [omega; rfl]
  | succ m ih =>
    by_cases ham : a ≤ m + 1
    · rcases eq_or_lt_of_le ham with rfl | hlt
      · simp
      · have hm : a ≤ m := Nat.lt_succ_iff.mp hlt
        have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [hm, ham, ↓reduceIte]; ring
    · simp only [Finset.Icc_eq_empty ham, Finset.sum_empty]
      simp [ham]

private lemma geom_sum_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a m : ℕ) :
    ∑ k ∈ Finset.Icc a m, q ^ k ≤ q ^ a / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q, Finset.sum_mul]
  have hterm : ∑ k ∈ Finset.Icc a m, q ^ k * (1 - q) =
      ∑ k ∈ Finset.Icc a m, (q ^ k - q ^ (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [hterm, sum_Icc_sub_succ]
  split_ifs
  · linarith [pow_nonneg hq0 (m + 1)]
  · exact pow_nonneg hq0 a

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      have hunion_eq := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma r_le_point_eight {α Δ lam : ℝ} (hα : 0 < α) (hΔ : 0 < Δ)
    (hlam : (Real.exp 1 * Δ ^ 2 / 0.8) ^ (1 / α) ≤ lam) :
    Real.exp 1 * Δ ^ 2 / lam ^ α ≤ 4 / 5 := by
  have hbase : 0 < Real.exp 1 * Δ ^ 2 / 0.8 := by positivity
  have hpow : ((Real.exp 1 * Δ ^ 2 / 0.8) ^ (1 / α)) ^ α ≤ lam ^ α :=
    Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hlam hα.le
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  have hlamα_pos : 0 < lam ^ α := lt_of_lt_of_le hbase hpow
  have hmul : Real.exp 1 * Δ ^ 2 ≤ lam ^ α * 0.8 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.8)).mp hpow
  rw [div_le_iff₀ hlamα_pos]
  linarith

private lemma r_le_small_deg {α lam : ℝ} {Δ : ℕ} (hα : 0 < α) (hΔ10 : Δ ≤ 10)
    (hlam11 : Real.exp (11 / α) ≤ lam) :
    Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α ≤ 1 / 200 := by
  have hpow : (Real.exp (11 / α)) ^ α ≤ lam ^ α :=
    Real.rpow_le_rpow (Real.exp_pos _).le hlam11 hα.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hα.ne'] at hpow
  have hexp1_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp1_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp11 : (2.71 : ℝ) ^ 11 ≤ lam ^ α := by
    calc (2.71 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) hexp1_gt.le 11
      _ = Real.exp ((11 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 11).symm
      _ = Real.exp 11 := by norm_num
      _ ≤ lam ^ α := hpow
  have hlamα_pos : 0 < lam ^ α := lt_of_lt_of_le (by positivity) hexp11
  have hΔ_sq : (Δ : ℝ) ^ 2 ≤ 100 := by
    have : (Δ : ℝ) ≤ 10 := by exact_mod_cast hΔ10
    nlinarith
  have hnum : Real.exp 1 * (Δ : ℝ) ^ 2 ≤ 2.72 * 100 :=
    mul_le_mul hexp1_lt.le hΔ_sq (sq_nonneg _) (by positivity)
  rw [div_le_iff₀ hlamα_pos]
  calc Real.exp 1 * (Δ : ℝ) ^ 2 ≤ 2.72 * 100 := hnum
    _ ≤ (1 / 200 : ℝ) * (2.71 : ℝ) ^ 11 := by norm_num
    _ ≤ (1 / 200 : ℝ) * lam ^ α := by gcongr

private lemma rpow_three_halves_eq_mul_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * √(k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma sum_spmc_tail_le (m : ℕ) :
    (122 / 121 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (4 / 5 : ℝ) ^ k / √(k : ℝ) ≤ 2.5 := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc (1 : ℕ) 5 ∪ Finset.Icc 6 m := by
    intro k hk; simp only [Finset.mem_union, Finset.mem_Icc] at hk ⊢; omega
  have hsplit : ∑ k ∈ Finset.Icc 1 m, (4 / 5 : ℝ) ^ k / √(k : ℝ) ≤
      (∑ k ∈ Finset.Icc (1 : ℕ) 5, (4 / 5 : ℝ) ^ k / √(k : ℝ)) +
        ∑ k ∈ Finset.Icc 6 m, (4 / 5 : ℝ) ^ k / √(k : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : ℕ ↦ (4 / 5 : ℝ) ^ k / √(k : ℝ)) hsub fun k _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter (s₁ := Finset.Icc (1 : ℕ) 5) (s₂ := Finset.Icc 6 m)
      (f := fun k : ℕ ↦ (4 / 5 : ℝ) ^ k / √(k : ℝ))
    have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5 ∩ Finset.Icc 6 m,
        (4 / 5 : ℝ) ^ k / √(k : ℝ) := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  have hs2 : (1.41 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs3 : (1.73 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs5 : (2.23 : ℝ) ≤ √5 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs6 : (2.44 : ℝ) ≤ √6 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hhead : ∑ k ∈ Finset.Icc (1 : ℕ) 5, (4 / 5 : ℝ) ^ k / √(k : ℝ) ≤
      (4 / 5 : ℝ) + (4 / 5 : ℝ) ^ 2 / 1.41 + (4 / 5 : ℝ) ^ 3 / 1.73 +
        (4 / 5 : ℝ) ^ 4 / 2 + (4 / 5 : ℝ) ^ 5 / 2.23 := by
    have hIcc : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
    push_cast; simp only [h1, h4, div_one, pow_one, add_assoc]
    gcongr
  have htail : ∑ k ∈ Finset.Icc 6 m, (4 / 5 : ℝ) ^ k / √(k : ℝ) ≤
      (1 / 2.44 : ℝ) * ((4 / 5 : ℝ) ^ 6 / (1 - 4 / 5)) := by
    have hle : ∑ k ∈ Finset.Icc 6 m, (4 / 5 : ℝ) ^ k / √(k : ℝ) ≤
        ∑ k ∈ Finset.Icc 6 m, (1 / 2.44 : ℝ) * (4 / 5 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hsk : (2.44 : ℝ) ≤ √(k : ℝ) := hs6.trans (Real.sqrt_le_sqrt hk6)
      rw [div_eq_mul_one_div, mul_comm (1 / 2.44 : ℝ)]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hsk) (by positivity)
    rw [← Finset.mul_sum] at hle
    exact hle.trans
      (mul_le_mul_of_nonneg_left (geom_sum_Icc_le (by positivity) (by norm_num) 6 m) (by norm_num))
  calc (122 / 121 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (4 / 5 : ℝ) ^ k / √(k : ℝ)
      ≤ (122 / 121 : ℝ) * (((4 / 5 : ℝ) + (4 / 5 : ℝ) ^ 2 / 1.41 +
          (4 / 5 : ℝ) ^ 3 / 1.73 + (4 / 5 : ℝ) ^ 4 / 2 + (4 / 5 : ℝ) ^ 5 / 2.23) +
          (1 / 2.44 : ℝ) * ((4 / 5 : ℝ) ^ 6 / (1 - 4 / 5))) := by
        exact mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hhead htail)) (by norm_num)
    _ ≤ 2.5 := by norm_num

/-- Verification of `SatisfiesSPMC` (hence `SatisfiesPMC` and `zMax ≤ 2`) for `hcPolymerModel` on
a side `side` (`|side| ≥ 2`) of a bipartite `α`-expander with max degree `≤ Δ` (`1 ≤ Δ`) and
fugacity `λ ≥ max ((exp 1 * Δ^2 / 0.8)^(1/α)) (exp (11/α))` (`appendix.tex:820-845`). -/
theorem hcPolymerModel_satisfiesSPMC {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} (hs : 2 ≤ side.card)
    {α lam : ℝ} (hα : 0 < α) (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hexp : ∀ S : Finset V, S ⊆ side → (S.card : ℝ) ≤ (side.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))
    (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam) :
    SatisfiesSPMC (hcPolymerModel G side hs hlam_pos) (hcSizeFunction G side) := by
  classical
  have hlam1 : 1 ≤ lam :=
    (Real.one_le_exp (by positivity)).trans ((le_max_right _ _).trans hlam)
  have hwt : ∀ γ : hcPolymer G side, hcWeight G lam γ ≤ (1 / lam ^ α) ^ γ.val.card :=
    hcWeight_le_of_expander hα hlam1 hexp
  rw [satisfiesSPMC_iff]
  refine ⟨fun γ ↦ (hcSizeFunction G side).pos γ, fun γ ↦ ⟨Summable.of_finite, ?_⟩⟩
  have htsum_inc :
      (∑' γ' : {γ' : hcPolymer G side // (hcPolymerModel G side hs hlam_pos).incompat γ' γ},
          hcSizeFunction G side γ'.1 * (hcPolymerModel G side hs hlam_pos).weight γ'.1) =
        ∑' γ' : {γ' : hcPolymer G side // hcIncompat G γ' γ},
          (γ'.1.val.card : ℝ) * hcWeight G lam γ'.1 := by
    let e : {γ' : hcPolymer G side // (hcPolymerModel G side hs hlam_pos).incompat γ' γ} ≃
        {γ' : hcPolymer G side // hcIncompat G γ' γ} :=
      Equiv.subtypeEquivRight fun γ' ↦ hcPolymerModel_incompat G side hs hlam_pos γ' γ
    exact e.tsum_eq (fun γ' ↦ (γ'.1.val.card : ℝ) * hcWeight G lam γ'.1)
  rw [htsum_inc]
  rw [tsum_fintype]
  have htsum_eq :
      ∑ γ' : {γ' : hcPolymer G side // hcIncompat G γ' γ},
          (γ'.1.val.card : ℝ) * hcWeight G lam γ'.1 =
        ∑ γ' ∈ Finset.univ.filter (fun γ' : hcPolymer G side ↦ hcIncompat G γ' γ),
          (γ'.val.card : ℝ) * hcWeight G lam γ' := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter (fun γ' : hcPolymer G side ↦ hcIncompat G γ' γ))
      (by simp) (fun γ' ↦ (γ'.val.card : ℝ) * hcWeight G lam γ')]
  rw [htsum_eq]
  let closedN₂ : V → Finset V := fun v ↦ insert v ((G.graphPower 2).neighborFinset v)
  let U : Finset V := γ.val.biUnion closedN₂
  have hsub_inc : Finset.univ.filter (fun γ' : hcPolymer G side ↦ hcIncompat G γ' γ) ⊆
      U.biUnion fun u ↦ Finset.univ.filter (fun γ' : hcPolymer G side ↦ u ∈ γ'.val) := by
    intro γ' hγ'
    obtain ⟨w, hw', v, hv, hed⟩ := (Finset.mem_filter.mp hγ').2
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩⟩
    have hed' : (G.graphPower 2).edist v w ≤ 1 := by rwa [SimpleGraph.edist_comm]
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hed' with hadj | rfl
    · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
    · exact Finset.mem_insert_self _ _
  have hU_card : U.card ≤ γ.val.card * (Δ ^ 2 + 1) := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ Δ ^ 2 + 1) fun v _ ↦ ?_).trans_eq ?_)
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((G.graphPower 2).card_neighborFinset_eq_degree v ▸ degree_graphPower_two_le hdeg v) 1)
    · rw [Finset.sum_const, smul_eq_mul]
  let r : ℝ := Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α
  have hr0 : 0 ≤ r := by positivity
  have hinner : ∀ u : V,
      ∑ γ' ∈ Finset.univ.filter (fun γ' : hcPolymer G side ↦ u ∈ γ'.val),
          (γ'.val.card : ℝ) * hcWeight G lam γ' ≤
        ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
          ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) := by
    intro u
    refine (sum_filter_hcPolymer_root_le hΔ hdeg hwt hlam_pos u (fun k ↦ (k : ℝ))
      (fun _ ↦ Nat.cast_nonneg _)).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hr_eq : Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α = r := rfl
    rw [rpow_three_halves_eq_mul_sqrt hk1, hr_eq]
    field_simp [hk_ne]
  have hsum_U :
      ∑ γ' ∈ Finset.univ.filter (fun γ' : hcPolymer G side ↦ hcIncompat G γ' γ),
          (γ'.val.card : ℝ) * hcWeight G lam γ' ≤
        (γ.val.card : ℝ) * ((Δ : ℝ) ^ 2 + 1) * (((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
          ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) := by
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    have hnn_fac : 0 ≤ ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
        ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) :=
      mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) hnn_sum
    calc ∑ γ' ∈ Finset.univ.filter (fun γ' : hcPolymer G side ↦ hcIncompat G γ' γ),
            (γ'.val.card : ℝ) * hcWeight G lam γ'
        ≤ ∑ γ' ∈ U.biUnion (fun u ↦ Finset.univ.filter fun γ' ↦ u ∈ γ'.val),
            (γ'.val.card : ℝ) * hcWeight G lam γ' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_inc fun _ _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hcWeight_pos G hlam_pos _).le
      _ ≤ ∑ u ∈ U, ∑ γ' ∈ Finset.univ.filter (fun γ' : hcPolymer G side ↦ u ∈ γ'.val),
            (γ'.val.card : ℝ) * hcWeight G lam γ' :=
          sum_biUnion_le_of_nonneg _ _ _ fun _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hcWeight_pos G hlam_pos _).le
      _ ≤ ∑ _u ∈ U, (((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
            ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ hinner u
      _ = (U.card : ℝ) * (((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
            ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (γ.val.card : ℝ) * ((Δ : ℝ) ^ 2 + 1) * (((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
            ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) := by
          have hU_r : (U.card : ℝ) ≤ (γ.val.card : ℝ) * ((Δ : ℝ) ^ 2 + 1) := by
            exact_mod_cast hU_card
          exact mul_le_mul_of_nonneg_right hU_r hnn_fac
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hmain_factor : ((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ *
      ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) ≤ √(2 * Real.pi) := by
    by_cases hΔ10 : Δ ≤ 10
    · have hr_sm : r ≤ 1 / 200 := r_le_small_deg hα hΔ10 ((le_max_right _ _).trans hlam)
      have hgeom : ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) ≤
          (1 / 200 : ℝ) ^ 1 / (1 - 1 / 200) := by
        have h1 : ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 side.card, (1 / 200 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : (1 : ℝ) ≤ √(k : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
          exact (div_le_self (pow_nonneg hr0 k) hk1).trans (pow_le_pow_left₀ hr0 hr_sm k)
        exact h1.trans (geom_sum_Icc_le (by norm_num) (by norm_num) 1 side.card)
      have hfac2 : ((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ ≤ 2 := by
        have hΔ2_ge : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          nlinarith
        rw [add_mul, mul_inv_cancel₀ (by positivity), one_mul]
        linarith [inv_le_one_of_one_le₀ hΔ2_ge]
      have hprod : ((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ *
          ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) ≤ 2.5 := by
        calc _ ≤ 2 * ((1 / 200 : ℝ) ^ 1 / (1 - 1 / 200)) :=
              mul_le_mul hfac2 hgeom (Finset.sum_nonneg fun k _ ↦ by positivity) (by norm_num)
          _ ≤ 2.5 := by norm_num
      exact hprod.trans two_five_lt_sqrt_two_pi.le
    · have hΔ11 : 11 ≤ Δ := by omega
      have hr8 : r ≤ 4 / 5 := r_le_point_eight hα hΔ_pos ((le_max_left _ _).trans hlam)
      have hsum8 : ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 side.card, (4 / 5 : ℝ) ^ k / √(k : ℝ) :=
        Finset.sum_le_sum fun k _ ↦
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hr8 k) (Real.sqrt_nonneg _)
      have hfac122 : ((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ ≤ 122 / 121 := by
        have hΔ2_ge : (121 : ℝ) ≤ (Δ : ℝ) ^ 2 := by
          have : (11 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ11
          nlinarith
        rw [add_mul, mul_inv_cancel₀ (by positivity), one_mul]
        have hinv : ((Δ : ℝ) ^ 2)⁻¹ ≤ 1 / 121 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hΔ2_ge
        linarith
      calc ((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)
          ≤ (122 / 121 : ℝ) * ∑ k ∈ Finset.Icc 1 side.card, (4 / 5 : ℝ) ^ k / √(k : ℝ) :=
            mul_le_mul hfac122 hsum8 (Finset.sum_nonneg fun k _ ↦ by positivity) (by norm_num)
        _ ≤ 2.5 := sum_spmc_tail_le side.card
        _ ≤ √(2 * Real.pi) := two_five_lt_sqrt_two_pi.le
  refine hsum_U.trans ?_
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  rw [show (γ.val.card : ℝ) * ((Δ : ℝ) ^ 2 + 1) *
      (((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
        ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) =
      (γ.val.card : ℝ) * ((((Δ : ℝ) ^ 2 + 1) * ((Δ : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.Icc 1 side.card, r ^ k / √(k : ℝ)) / √(2 * Real.pi)) by ring]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hsqrt_pos).mpr hmain_factor)

private lemma exp_point_two_le : Real.exp (0.2 : ℝ) ≤ 49 / 40 := by
  have hexp1 : Real.exp 1 ≤ (49 / 40 : ℝ) ^ 5 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hpow : (Real.exp (0.2 : ℝ)) ^ 5 ≤ (49 / 40 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (0.2 : ℝ) = 1 by norm_num]
    exact hexp1
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)).mp hpow

private lemma inv_mul_sqrt_le_two_sub {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) * √(k : ℝ)) ≤ 2 * (1 / √((k - 1 : ℕ) : ℝ) - 1 / √(k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := √((k - 1 : ℕ) : ℝ)
  set b : ℝ := √(k : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le k 1))
  have ha2 : a ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
  have hdiff : b ^ 2 - a ^ 2 = 1 := by
    rw [hb2, ha2, Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hsub : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
    have hmul : (b - a) * (b + a) = 1 := by
      linarith [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring]
    field_simp [ha_pos.ne', hb_pos.ne', (show b + a ≠ 0 by positivity)]
    linarith
  rw [hsub]
  have hden : a * b * (b + a) ≤ 2 * ((k : ℝ) * b) := by
    calc a * b * (b + a) ≤ b * b * (b + b) := by gcongr
      _ = 2 * (b ^ 2 * b) := by ring
      _ = 2 * ((k : ℝ) * b) := by rw [hb2]
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < a * b * (b + a)) hden
  calc 1 / ((k : ℝ) * b) = 2 * (1 / (2 * ((k : ℝ) * b))) := by ring
    _ ≤ 2 * (1 / (a * b * (b + a))) := mul_le_mul_of_nonneg_left hinv (by norm_num)

private lemma sum_ctc_tail_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ 2.5 := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc (1 : ℕ) 7 ∪ Finset.Icc 8 m := by
    intro k hk; simp only [Finset.mem_union, Finset.mem_Icc] at hk ⊢; omega
  have hsplit : ∑ k ∈ Finset.Icc 1 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) ≤
      (∑ k ∈ Finset.Icc (1 : ℕ) 7, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2)) +
        ∑ k ∈ Finset.Icc 8 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : ℕ ↦ (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2))
      hsub fun k _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter (s₁ := Finset.Icc (1 : ℕ) 7) (s₂ := Finset.Icc 8 m)
      (f := fun k : ℕ ↦ (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2))
    have h3 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 7 ∩ Finset.Icc 8 m,
        (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) := Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  have hs2 : (1.41 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs3 : (1.73 : ℝ) ≤ √3 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs5 : (2.23 : ℝ) ≤ √5 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs6 : (2.44 : ℝ) ≤ √6 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs7 : (2.64 : ℝ) ≤ √7 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hhead : ∑ k ∈ Finset.Icc (1 : ℕ) 7, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) ≤
      (49 / 50 : ℝ) + (49 / 50 : ℝ) ^ 2 / (2 * 1.41) + (49 / 50 : ℝ) ^ 3 / (3 * 1.73) +
        (49 / 50 : ℝ) ^ 4 / 8 + (49 / 50 : ℝ) ^ 5 / (5 * 2.23) +
        (49 / 50 : ℝ) ^ 6 / (6 * 2.44) + (49 / 50 : ℝ) ^ 7 / (7 * 2.64) := by
    have hrew : ∀ k ∈ Finset.Icc (1 : ℕ) 7, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) =
        (49 / 50 : ℝ) ^ k / ((k : ℝ) * √(k : ℝ)) := fun k hk ↦ by
      rw [rpow_three_halves_eq_mul_sqrt (Finset.mem_Icc.mp hk).1]
    rw [Finset.sum_congr rfl hrew]
    have hIcc : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have h1 : √(1 : ℝ) = 1 := Real.sqrt_one
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    simp only [h1, h4, mul_one, div_one, pow_one, add_assoc]
    have h8 : (4 : ℝ) * 2 = 8 := by norm_num
    rw [h8]
    gcongr
  have htail : ∑ k ∈ Finset.Icc 8 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) ≤
      (49 / 50 : ℝ) ^ 8 * (2 / 2.64) := by
    let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / √((k - 1 : ℕ) : ℝ)
    have hle1 : ∑ k ∈ Finset.Icc 8 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) ≤
        ∑ k ∈ Finset.Icc 8 m, (49 / 50 : ℝ) ^ 8 * (2 * (f k - f (k + 1))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [rpow_three_halves_eq_mul_sqrt (by omega)]
      have hpow : (49 / 50 : ℝ) ^ k ≤ (49 / 50 : ℝ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk8
      have hinv := inv_mul_sqrt_le_two_sub (by omega : 2 ≤ k)
      have hf_eq : f k - f (k + 1) = 1 / √((k - 1 : ℕ) : ℝ) - 1 / √(k : ℝ) := by
        dsimp only [f]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
      rw [hf_eq, div_eq_mul_one_div]
      exact mul_le_mul hpow hinv (by positivity) (by positivity)
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_Icc_sub_succ] at hle1
    have hsub_le : (if 8 ≤ m then f 8 - f (m + 1) else 0) ≤ 1 / 2.64 := by
      split_ifs
      · have hf8 : f 8 = 1 / √(7 : ℝ) := by dsimp only [f]; norm_num
        have hf8_le : f 8 ≤ 1 / 2.64 := by
          rw [hf8]; exact one_div_le_one_div_of_le (by norm_num) hs7
        have hfm : 0 ≤ f (m + 1) := by dsimp only [f]; split_ifs <;> positivity
        linarith
      · norm_num
    rw [show (2 / 2.64 : ℝ) = 2 * (1 / 2.64) by ring]
    exact hle1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le (by norm_num))
      (by positivity))
  calc ∑ k ∈ Finset.Icc 1 m, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2)
      ≤ ((49 / 50 : ℝ) + (49 / 50 : ℝ) ^ 2 / (2 * 1.41) + (49 / 50 : ℝ) ^ 3 / (3 * 1.73) +
          (49 / 50 : ℝ) ^ 4 / 8 + (49 / 50 : ℝ) ^ 5 / (5 * 2.23) +
          (49 / 50 : ℝ) ^ 6 / (6 * 2.44) + (49 / 50 : ℝ) ^ 7 / (7 * 2.64)) +
          (49 / 50 : ℝ) ^ 8 * (2 / 2.64) := hsplit.trans (add_le_add hhead htail)
    _ ≤ 2.5 := by norm_num

/-- Verification of `SatisfiesCTC` with `g x = exp (0.2 * x)`, `gInv y = 5 * log y`, and `B = 1`
for every clique of `hcCliqueCover` (`appendix.tex:847-860`). -/
theorem hcPolymerModel_satisfiesCTC {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {side : Finset V} (hs : 2 ≤ side.card)
    {α lam : ℝ} (hα : 0 < α) (hlam_pos : 0 < lam) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hexp : ∀ S : Finset V, S ⊆ side → (S.card : ℝ) ≤ (side.card : ℝ) / 2 →
      (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))
    (hlam : max ((Real.exp 1 * (Δ : ℝ) ^ 2 / 0.8) ^ (1 / α)) (Real.exp (11 / α)) ≤ lam)
    (i : Fin side.card) :
    SatisfiesCTC (hcPolymerModel G side hs hlam_pos)
      ((hcCliqueCover G side hs hlam_pos).clique i) (hcSizeFunction G side)
      (fun x ↦ Real.exp (0.2 * x)) (fun y ↦ 5 * Real.log y) 1 := by
  classical
  have hlam1 : 1 ≤ lam :=
    (Real.one_le_exp (by positivity)).trans ((le_max_right _ _).trans hlam)
  have hwt : ∀ γ : hcPolymer G side, hcWeight G lam γ ≤ (1 / lam ^ α) ^ γ.val.card :=
    hcWeight_le_of_expander hα hlam1 hexp
  rw [satisfiesCTC_iff]
  refine ⟨fun a b hab ↦ Real.exp_le_exp.mpr (by linarith), fun _ ↦ Real.exp_pos _,
    fun y hy ↦ by
      rw [show (0.2 : ℝ) * (5 * Real.log y) = Real.log y by ring, Real.exp_log hy],
    fun x ↦ by rw [Real.log_exp]; ring, one_pos, Summable.of_finite, ?_⟩
  let u : V := (side.equivFin.symm i).1
  change ∑' γ : {γ : hcPolymer G side // u ∈ γ.val},
      Real.exp (0.2 * (γ.1.val.card : ℝ)) * hcWeight G lam γ.1 ≤ 1
  rw [tsum_fintype]
  have htsum_eq :
      ∑ γ : {γ : hcPolymer G side // u ∈ γ.val},
          Real.exp (0.2 * (γ.1.val.card : ℝ)) * hcWeight G lam γ.1 =
        ∑ γ ∈ Finset.univ.filter (fun γ : hcPolymer G side ↦ u ∈ γ.val),
          Real.exp (0.2 * (γ.val.card : ℝ)) * hcWeight G lam γ := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun γ : hcPolymer G side ↦ u ∈ γ.val))
      (by simp) (fun γ ↦ Real.exp (0.2 * (γ.val.card : ℝ)) * hcWeight G lam γ)]
  rw [htsum_eq]
  have hroot := sum_filter_hcPolymer_root_le hΔ hdeg hwt hlam_pos u
    (fun k ↦ Real.exp (0.2 * (k : ℝ))) (fun _ ↦ (Real.exp_pos _).le)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔ2_ge : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    nlinarith
  have hr8 : Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α ≤ 4 / 5 :=
    r_le_point_eight hα hΔ_pos ((le_max_left _ _).trans hlam)
  have hterm_le :
      ∑ k ∈ Finset.Icc 1 side.card,
          Real.exp (0.2 * (k : ℝ)) * (Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α) ^ k /
            (k : ℝ) ^ ((3 : ℝ) / 2) ≤
        ∑ k ∈ Finset.Icc 1 side.card, (49 / 50 : ℝ) ^ k / (k : ℝ) ^ ((3 : ℝ) / 2) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hexp_eq : Real.exp (0.2 * (k : ℝ)) = (Real.exp (0.2 : ℝ)) ^ k := by
      rw [← Real.exp_nat_mul, mul_comm]
    rw [hexp_eq, ← mul_pow]
    have hbase : Real.exp (0.2 : ℝ) * (Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α) ≤ 49 / 50 := by
      calc Real.exp (0.2 : ℝ) * (Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α)
          ≤ (49 / 40 : ℝ) * (4 / 5 : ℝ) :=
            mul_le_mul exp_point_two_le hr8 (by positivity) (by norm_num)
        _ = 49 / 50 := by norm_num
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hbase k) (by positivity)
  have hinv_le : ((Δ : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΔ2_ge
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  calc ∑ γ ∈ Finset.univ.filter (fun γ : hcPolymer G side ↦ u ∈ γ.val),
          Real.exp (0.2 * (γ.val.card : ℝ)) * hcWeight G lam γ
      ≤ ((Δ : ℝ) ^ 2)⁻¹ / √(2 * Real.pi) *
          ∑ k ∈ Finset.Icc 1 side.card,
            Real.exp (0.2 * (k : ℝ)) * (Real.exp 1 * (Δ : ℝ) ^ 2 / lam ^ α) ^ k /
              (k : ℝ) ^ ((3 : ℝ) / 2) := hroot
    _ ≤ (1 / √(2 * Real.pi)) * 2.5 :=
          mul_le_mul (div_le_div_of_nonneg_right hinv_le hsqrt_pos.le)
            (hterm_le.trans (sum_ctc_tail_le side.card))
            (Finset.sum_nonneg fun k _ ↦ by positivity) (by positivity)
    _ ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hsqrt_pos]
          exact two_five_lt_sqrt_two_pi.le

end ExpanderConditions

end Papers.arxiv_2007_08293
