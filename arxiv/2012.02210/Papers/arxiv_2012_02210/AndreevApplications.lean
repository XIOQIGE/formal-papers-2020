module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.AC0LowerBounds
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized $g$-Based Andreev Function Bounds (`arXiv:2012.02210v3`, Section 8.3 & Non-Vacuity)

This module formalizes Section 8.3 of Filmus, Meir, and Tal (`arXiv:2012.02210v3`) together with
concrete multi-variable non-vacuity witnesses across all measures and projection classes:

* **Theorem 8.6 (`thm_andreev_general`)**: for any family $g_n : \{0, 1\}^n \to \{0, 1\}$ and
  $k_n = \lfloor \log_2 n \rfloor + O(1)$ with total input length $N_n = 2^{k_n} + k_n \cdot n$:
  1. If either $\mathrm{Adv}_s^2(g_n) \ge n^{2 - o(1)}$ or $\mathrm{Khr}(g_n) \ge n^{2 - o(1)}$,
     then $L(\mathrm{gAndreev}\,g_n\,k_n) \ge N_n^{3 - o(1)}$.
  2. If $L(g_n) \le n^{2 + o(1)}$, then $L(\mathrm{gAndreev}\,g_n\,k_n) \le N_n^{3 + o(1)}$.
* **Corollary 8.7 (`cor_parity`)**: the $\mathrm{Parity}_n$-based Andreev function has formula
  complexity $N_n^{3 \pm o(1)}$.
* **Corollary 8.8 (`cor_majority`)**: for odd input lengths $m_n = 2n + 1 \ge 3$, the
  $\mathrm{Majority}_{m_n}$-based Andreev function has formula complexity $\ge N_n^{3 - o(1)}$.
* **Joint Non-Vacuity Witness (`joint_nonvacuity_witness_dim3`)**: concrete $n = 3$ witnesses
  simultaneously inhabiting fixing projections, hiding projections, $\mathrm{Adv}_u$,
  $\mathrm{Adv}_s$, $\mathrm{Khr}$, $\mathrm{Khr}_{H_\infty}$, and block-composition.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter

/-! ## Combinatorial Upper Bound for `gAndreev` -/

private theorem formulaComplexity_list_all_le {M : ℕ} (ls : List (BoolFun M)) (B : ℕ)
    (hB : ∀ h ∈ ls, formulaComplexity h ≤ B) :
    formulaComplexity (fun w => ls.all fun h => h w) ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons h tl ih =>
    have hh := hB h List.mem_cons_self
    have htl := ih fun h' hm => hB h' (List.mem_cons_of_mem _ hm)
    have heq : (fun w : Cslib.BitString M => (h :: tl).all fun g => g w) =
        fun w => h w && tl.all fun g => g w := funext fun _ => rfl
    rw [heq]
    calc formulaComplexity (fun w => h w && tl.all fun g => g w)
        ≤ formulaComplexity h + formulaComplexity (fun w => tl.all fun g => g w) :=
          (fact_subadditivity _ _).1
      _ ≤ B + tl.length * B := Nat.add_le_add hh htl
      _ = (h :: tl).length * B := by simp only [List.length_cons]; ring

private theorem formulaComplexity_list_any_le {M : ℕ} (ls : List (BoolFun M)) (B : ℕ)
    (hB : ∀ h ∈ ls, formulaComplexity h ≤ B) :
    formulaComplexity (fun w => ls.any fun h => h w) ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons h tl ih =>
    have hh := hB h List.mem_cons_self
    have htl := ih fun h' hm => hB h' (List.mem_cons_of_mem _ hm)
    have heq : (fun w : Cslib.BitString M => (h :: tl).any fun g => g w) =
        fun w => h w || tl.any fun g => g w := funext fun _ => rfl
    rw [heq]
    calc formulaComplexity (fun w => h w || tl.any fun g => g w)
        ≤ formulaComplexity h + formulaComplexity (fun w => tl.any fun g => g w) :=
          (fact_subadditivity _ _).2
      _ ≤ B + tl.length * B := Nat.add_le_add hh htl
      _ = (h :: tl).length * B := by simp only [List.length_cons]; ring

/-- Direct multiplexer upper bound on the formula complexity of the $g$-based Andreev function:
$L(\mathrm{gAndreev}\,g\,k) \le 2^k \cdot (1 + k \cdot \max(L(g), 1))$. -/
theorem formulaComplexity_gAndreev_le {n : ℕ} (g : BoolFun n) (k : ℕ) :
    formulaComplexity (gAndreev g k) ≤ 2 ^ k * (1 + k * max (formulaComplexity g) 1) := by
  let M := 2 ^ k + k * n
  let branch (idx : Fin (2 ^ k)) : BoolFun M :=
    let y := (Cslib.BitString.equivFin k).symm idx
    fun w =>
      w (Fin.castAdd (k * n) idx) &&
        (List.finRange k).all fun j =>
          (g fun i => w (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) == y j
  have hmux_eq : gAndreev g k = fun w => ((List.finRange (2 ^ k)).map branch).any fun h => h w := by
    funext w
    rw [Bool.eq_iff_iff]
    simp only [gAndreev_apply, blockComp_apply, List.any_map, List.any_eq_true, List.mem_finRange,
      true_and, true_imp_iff, Function.comp_def, branch, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq]
    let y₀ : Cslib.BitString k := fun j =>
      g fun i => w (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))
    constructor
    · intro hw
      refine ⟨Cslib.BitString.equivFin k y₀, hw, fun j => ?_⟩
      rw [(Cslib.BitString.equivFin k).symm_apply_apply]
    · rintro ⟨idx, hw, hall⟩
      have hy_eq : y₀ = (Cslib.BitString.equivFin k).symm idx := funext hall
      have hidx : Cslib.BitString.equivFin k y₀ = idx := by
        rw [hy_eq, (Cslib.BitString.equivFin k).apply_symm_apply]
      rwa [hidx]
  rw [hmux_eq]
  have hbranch_le : ∀ h ∈ (List.finRange (2 ^ k)).map branch,
      formulaComplexity h ≤ 1 + k * max (formulaComplexity g) 1 := by
    intro h hh
    simp only [List.mem_map, List.mem_finRange, true_and] at hh
    obtain ⟨idx, rfl⟩ := hh
    have htt_le : formulaComplexity (fun w : Cslib.BitString M => w (Fin.castAdd (k * n) idx)) ≤
        1 :=
      (formulaSize_le (F := Formula.input (Fin.castAdd (k * n) idx)) fun _ => rfl).trans_eq
        (by simp)
    have hconj_le : formulaComplexity (fun w : Cslib.BitString M =>
        ((List.finRange k).map fun j => fun w' : Cslib.BitString M =>
          (g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) ==
            (Cslib.BitString.equivFin k).symm idx j).all fun fn => fn w) ≤
        k * max (formulaComplexity g) 1 := by
      have := formulaComplexity_list_all_le
        ((List.finRange k).map fun j => fun w' : Cslib.BitString M =>
          (g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) ==
            (Cslib.BitString.equivFin k).symm idx j)
        (max (formulaComplexity g) 1)
        (fun fn hfn => by
          simp only [List.mem_map, List.mem_finRange, true_and] at hfn
          obtain ⟨j, rfl⟩ := hfn
          -- Map block j via coordinate projection π_j : Projection n M
          let π_j : Projection n M := fun i =>
            .lit (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i))) false
          have hgj : ∀ w' : Cslib.BitString M,
              (g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) =
              projFun g π_j w' := by
            intro w'
            simp only [projFun_apply]
            congr 1; funext i
            simp only [Projection.eval_apply, π_j, ProjVal.eval_lit]
            cases w' _ <;> rfl
          cases hb : (Cslib.BitString.equivFin k).symm idx j
          · have heq_not : (fun w' : Cslib.BitString M =>
                ((g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) == false)) =
                fun w' => !projFun g π_j w' := by
              funext w'; rw [hgj w']; cases projFun g π_j w' <;> rfl
            rw [heq_not, formulaComplexity_not]
            exact (formulaComplexity_projFun_le g π_j).trans (le_max_left _ _)
          · have heq_id : (fun w' : Cslib.BitString M =>
                ((g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) == true)) =
                projFun g π_j := by
              funext w'; rw [hgj w']; cases projFun g π_j w' <;> rfl
            rw [heq_id]
            exact (formulaComplexity_projFun_le g π_j).trans (le_max_left _ _))
      simpa [List.length_map, List.length_finRange] using this
    have hbranch_eq : branch idx = fun w : Cslib.BitString M =>
        w (Fin.castAdd (k * n) idx) &&
          ((List.finRange k).map fun j => fun w' : Cslib.BitString M =>
            (g fun i => w' (Fin.natAdd (2 ^ k) (finProdFinEquiv (j, i)))) ==
              (Cslib.BitString.equivFin k).symm idx j).all fun fn => fn w := by
      funext w
      simp [branch, List.all_map, Function.comp_def]
    rw [hbranch_eq]
    exact ((fact_subadditivity _ _).1).trans (Nat.add_le_add htt_le hconj_le)
  have htop := formulaComplexity_list_any_le ((List.finRange (2 ^ k)).map branch)
    (1 + k * max (formulaComplexity g) 1) hbranch_le
  simpa [List.length_map, List.length_finRange] using htop

/-! ## Theorem 8.6: Generalized $g$-Based Andreev Theorem -/

/-- Hardwiring the truth-table bits of `gAndreev g k` to $f : \{0, 1\}^k \to \mathrm{Bool}$ yields
`blockComp f g`, so $L(f \diamond g) \le L(\mathrm{gAndreev}\,g\,k)$. -/
theorem formulaComplexity_blockComp_le_gAndreev {n k : ℕ} (f : BoolFun k) (g : BoolFun n) :
    formulaComplexity (blockComp f g) ≤ formulaComplexity (gAndreev g k) := by
  let π : Projection (2 ^ k + k * n) (k * n) :=
    Fin.addCases
      (fun idx => .const (f ((Cslib.BitString.equivFin k).symm idx)))
      (fun u => .lit u false)
  have hproj : projFun (gAndreev g k) π = blockComp f g := by
    funext x
    simp only [projFun_apply, gAndreev_apply, Projection.eval_apply]
    congr 2
    · funext y
      simp [π, Fin.addCases_left, Equiv.symm_apply_apply]
    · funext u
      simp only [π, Fin.addCases_right, ProjVal.eval_lit]
      cases x u <;> rfl
  rw [← hproj]
  exact formulaComplexity_projFun_le _ _

/-- **Theorem 8.6** (`thm:andreev-general`, `v019a007.tex:2404-2419`):
let $g_n : \{0, 1\}^n \to \mathrm{Bool}$ be a family of Boolean functions and $k_n \in \mathbb{N}$
satisfy $k_n = \lfloor \log_2 n \rfloor + O(1)$ (`Nat.log 2 n ≤ k n + c₁` and
`k n ≤ Nat.log 2 n + c₂` eventually), so $F_n = \mathrm{gAndreev}\,g_n\,k_n$ has
$N_n = 2^{k_n} + k_n \cdot n$ input variables.
1. If either $\mathrm{Adv}_s^2(g_n) \ge n^{2 - o(1)}$ or $\mathrm{Khr}(g_n) \ge n^{2 - o(1)}$,
   then $L(F_n) \ge N_n^{3 - o(1)}$.
2. If $L(g_n) \le n^{2 + o(1)}$, then $L(F_n) \le N_n^{3 + o(1)}$. -/
theorem thm_andreev_general (g : (n : ℕ) → BoolFun n) (k : ℕ → ℕ)
    (hk_low : ∃ c₁ : ℕ, ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ k n + c₁)
    (hk_high : ∃ c₂ : ℕ, ∀ᶠ n : ℕ in atTop, k n ≤ Nat.log 2 n + c₂) :
    (((∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - δ) ≤ softAdversary (g n) ^ 2) ∨
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - δ) ≤ khrapchenko (g n))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 - ε) ≤
          (formulaComplexity (gAndreev (g n) (k n)) : ℝ)) ∧
    ((∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (formulaComplexity (g n) : ℝ) ≤ (n : ℝ) ^ (2 + δ)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (formulaComplexity (gAndreev (g n) (k n)) : ℝ) ≤
          ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 + ε)) := by
  obtain ⟨c₁, hc₁⟩ := hk_low
  obtain ⟨c₂, hc₂⟩ := hk_high
  rw [eventually_atTop] at hc₁ hc₂
  obtain ⟨N_c1, hN_c1⟩ := hc₁
  obtain ⟨N_c2, hN_c2⟩ := hc₂
  refine ⟨fun hlow ε hε => ?_, fun hhigh ε hε => ?_⟩
  · -- Part 1: Lower bound N_n^(3 - ε) ≤ L(gAndreev (g n) (k n))
    -- Unify both branches into (n : ℝ)^(2 - δ') / 4 ≤ softAdversary (g n)^2 or use 512 constant
    let δ : ℝ := min (ε / 4) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le_eps : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 2); linarith
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hg_unified : ∀ᶠ n : ℕ in atTop,
        ¬ IsConstant (g n) ∧
        ∀ {m : ℕ} {f : BoolFun m}, ¬ IsConstant f →
          1 / (512 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (n : ℝ) ^ (2 - δ / 4) ≤
            (formulaComplexity (blockComp f (g n)) : ℝ) ^
              (1 + balanceExp 42 (formulaComplexity (blockComp f (g n)))) := by
      rcases hlow with hadv_ev | hkhr_ev
      · filter_upwards [hadv_ev (δ / 4) (by positivity), eventually_ge_atTop 2] with n hn_adv hn2
        have hn_r1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - δ / 4) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        have hnot_c : ¬ IsConstant (g n) := by
          intro hc
          have h0 : formulaComplexity (g n) = 0 := formulaComplexity_eq_zero_iff.mpr hc
          have hle := prop_L_Am (g n)
          rw [h0, Nat.cast_zero] at hle
          linarith
        refine ⟨hnot_c, fun {m f} hf => ?_⟩
        have h81 := thm_composition_theorem_explicit hf hnot_c
        refine le_trans ?_ h81
        have h512 : 1 / (512 * (m : ℝ) ^ 4) ≤ 1 / (128 * (m : ℝ) ^ 4) := by
          have : NeZero m := neZero_of_not_isConstant hf
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [one_le_pow₀ hm1 (n := 4)])
        calc 1 / (512 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (n : ℝ) ^ (2 - δ / 4)
            ≤ 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (n : ℝ) ^ (2 - δ / 4) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h512 (Nat.cast_nonneg _)) (by positivity)
          _ ≤ 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary (g n) ^ 2 :=
              mul_le_mul_of_nonneg_left hn_adv (by positivity)
      · filter_upwards [hkhr_ev (δ / 4) (by positivity), eventually_ge_atTop 2] with n hn_khr hn2
        have hn_r1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - δ / 4) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        have hnot_c : ¬ IsConstant (g n) := by
          intro hc
          rw [khrapchenko_eq_zero_of_isConstant hc] at hn_khr
          linarith
        refine ⟨hnot_c, fun {m f} hf => ?_⟩
        exact (mul_le_mul_of_nonneg_left hn_khr (by positivity)).trans
          (cor_KRW_original_khrapchenko hf hnot_c).1
    rw [eventually_atTop] at hg_unified ⊢
    obtain ⟨N_g, hN_g⟩ := hg_unified
    obtain ⟨B_shan, hB_shan⟩ := exists_hard_function_formulaSize
    obtain ⟨K_poly, hK_poly⟩ := nat_pow_le_two_rpow_eventually 5 (η := δ / 8) (by positivity)
    obtain ⟨K_N, hK_N⟩ := nat_pow_le_two_rpow_eventually 2 (η := δ / 8) (by positivity)
    obtain ⟨K_inv, hK_inv⟩ := rpow_balanceExp_inversion (C := 42)
      (α := 3 - δ / 2) (δ := δ / 2) (by norm_num) (by linarith) (by positivity)
    let C_den : ℝ := 1536 * ((2 : ℝ) ^ c₂) ^ (2 - δ / 4)
    let K_const : ℕ := ⌈(Real.logb 2 (max C_den 2) + (c₁ + 2 : ℝ)) / (δ / 8)⌉₊ + 4
    let K_all : ℕ := max (max B_shan 2) (max (max K_poly K_N) (max K_inv K_const))
    let N₀ : ℕ := max (max N_c1 N_c2) (max N_g (2 ^ (K_all + c₁ + 1)))
    refine ⟨N₀, fun n hn => ?_⟩
    have hn_c1 : Nat.log 2 n ≤ k n + c₁ :=
      hN_c1 n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    have hn_c2 : k n ≤ Nat.log 2 n + c₂ :=
      hN_c2 n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
    obtain ⟨hg_nc, hg_comp⟩ := hN_g n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn_pow : 2 ^ (K_all + c₁ + 1) ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_pow
    -- Deduce K_all ≤ k n
    have hk_all : K_all ≤ k n := by
      have hlog_ge : K_all + c₁ + 1 ≤ Nat.log 2 n := by
        have := Nat.log_mono_right (b := 2) hn_pow
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      omega
    have hk_shan : B_shan ≤ k n := ((le_max_left _ _).trans (le_max_left _ _)).trans hk_all
    have hk2 : 2 ≤ k n := ((le_max_right _ _).trans (le_max_left _ _)).trans hk_all
    have hk_poly : K_poly ≤ k n :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk_all
    have hk_N : K_N ≤ k n :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hk_all
    have hk_inv : K_inv ≤ k n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk_all
    have hk_const : K_const ≤ k n :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk_all
    obtain ⟨f, hf_hard⟩ := hB_shan (k n) hk_shan
    change 2 ^ k n < 3 * k n * formulaComplexity f at hf_hard
    have hf_nc : ¬ IsConstant f := fun hc => by
      have := formulaComplexity_eq_zero_iff.mpr hc
      rw [this, mul_zero] at hf_hard
      exact absurd hf_hard (Nat.not_lt_zero _)
    have hbc_le := formulaComplexity_blockComp_le_gAndreev f (g n)
    have hbc_pos : 1 ≤ formulaComplexity (blockComp f (g n)) :=
      (formulaComplexity_pos_of_not_isConstant hg_nc).trans
        (formulaComplexity_inner_le_blockComp hf_nc _)
    have hs_pos : 1 ≤ formulaComplexity (gAndreev (g n) (k n)) := hbc_pos.trans hbc_le
    have hcomp_s := (hg_comp hf_nc).trans
      (rpow_one_add_balanceExp_mono (by norm_num : (0 : ℝ) ≤ 42) hbc_pos hbc_le)
    -- Relate n and 2 ^ (k n): 2 ^ (k n) ≤ 2 ^ c₂ * n and n ≤ 2 ^ (c₁ + 1) * 2 ^ (k n)
    have h2k_le_n : (2 : ℝ) ^ (k n : ℝ) / (2 : ℝ) ^ c₂ ≤ (n : ℝ) := by
      have hnat : 2 ^ k n ≤ 2 ^ c₂ * n := by
        calc 2 ^ k n ≤ 2 ^ (Nat.log 2 n + c₂) := Nat.pow_le_pow_right (by norm_num) hn_c2
          _ = 2 ^ c₂ * 2 ^ Nat.log 2 n := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ c₂ * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn_pos.ne')
      rw [div_le_iff₀ (by positivity)]
      rw [Real.rpow_natCast]
      have : ((2 ^ k n : ℕ) : ℝ) ≤ ((2 ^ c₂ * n : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using this
    have hn_le_2k : (n : ℝ) ≤ (2 : ℝ) ^ (c₁ + 1 : ℕ) * (2 : ℝ) ^ (k n : ℝ) := by
      have hnat : n ≤ 2 ^ (c₁ + 1) * 2 ^ k n := by
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        calc n ≤ 2 ^ (Nat.log 2 n + 1) := hlt.le
          _ ≤ 2 ^ (k n + c₁ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ (c₁ + 1) * 2 ^ k n := by
              rw [show k n + c₁ + 1 = (c₁ + 1) + k n by omega, pow_add]
      rw [Real.rpow_natCast]
      have : ((n : ℕ) : ℝ) ≤ ((2 ^ (c₁ + 1) * 2 ^ k n : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    -- Bound (n : ℝ)^(2 - δ/4) ≥ 2^((2 - δ/4) * k n) / (2^c₂)^(2 - δ/4)
    have hn_rpow_ge :
        (2 : ℝ) ^ ((2 - δ / 4) * (k n : ℝ)) / ((2 : ℝ) ^ c₂) ^ (2 - δ / 4) ≤
          (n : ℝ) ^ (2 - δ / 4) := by
      have hexp_nn : 0 ≤ 2 - δ / 4 := by linarith
      have h1 := Real.rpow_le_rpow (by positivity) h2k_le_n hexp_nn
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), mul_comm (k n : ℝ)] at h1
      exact h1
    have hf_ge : (2 : ℝ) ^ (k n : ℝ) / (3 * (k n : ℝ)) ≤ (formulaComplexity f : ℝ) := by
      rw [div_le_iff₀ (by positivity), Real.rpow_natCast]
      have hnat := hf_hard.le
      have hcast : ((2 ^ k n : ℕ) : ℝ) ≤ ((3 * k n * formulaComplexity f : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hlhs_ge :
        (2 : ℝ) ^ ((3 - δ / 4) * (k n : ℝ)) / (C_den * (k n : ℝ) ^ 5) ≤
          1 / (512 * (k n : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (n : ℝ) ^ (2 - δ / 4) := by
      have hprod : 1 / (512 * (k n : ℝ) ^ 4) * ((2 : ℝ) ^ (k n : ℝ) / (3 * (k n : ℝ))) *
          ((2 : ℝ) ^ ((2 - δ / 4) * (k n : ℝ)) / ((2 : ℝ) ^ c₂) ^ (2 - δ / 4)) ≤
          1 / (512 * (k n : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (n : ℝ) ^ (2 - δ / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf_ge (by positivity))
          hn_rpow_ge (by positivity) (by positivity)
      refine le_trans ?_ hprod
      have hcomb : (2 : ℝ) ^ ((3 - δ / 4) * (k n : ℝ)) =
          (2 : ℝ) ^ (k n : ℝ) * (2 : ℝ) ^ ((2 - δ / 4) * (k n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hkne : (k n : ℝ) ≠ 0 := by positivity
      have hc2ne : ((2 : ℝ) ^ c₂) ^ (2 - δ / 4) ≠ 0 := by positivity
      rw [hcomb]
      dsimp only [C_den]
      field_simp [hkne, hc2ne]
      exact le_of_eq (by ring)
    -- Bound C_den * (k n)^5 ≤ 2 ^ ((δ / 4) * k n)
    have hconst_pow : C_den ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) ∧
        (2 : ℝ) ^ (c₁ + 2 : ℕ) ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) := by
      have hδk : Real.logb 2 (max C_den 2) + (c₁ + 2 : ℝ) ≤ (δ / 8) * (k n : ℝ) := by
        have hc := Nat.le_ceil ((Real.logb 2 (max C_den 2) + (c₁ + 2 : ℝ)) / (δ / 8))
        have hk_r : (K_const : ℝ) ≤ k n := by exact_mod_cast hk_const
        have hKeq : (K_const : ℝ) =
            (⌈(Real.logb 2 (max C_den 2) + (c₁ + 2 : ℝ)) / (δ / 8)⌉₊ : ℝ) + 4 := by
          dsimp [K_const]; push_cast; ring
        have hdiv : (Real.logb 2 (max C_den 2) + (c₁ + 2 : ℝ)) / (δ / 8) ≤ k n := by linarith
        have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ δ / 8)
        rwa [mul_div_cancel₀ _ (by positivity)] at hm
      have hmax_pos : 0 < max C_den 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hlog_nn : 0 ≤ Real.logb 2 (max C_den 2) := by
        have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (max C_den 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_right C_den 2)
        rw [Real.logb_self_eq_one (by norm_num)] at this; linarith
      refine ⟨?_, ?_⟩
      · calc C_den ≤ max C_den 2 := le_max_left _ _
          _ = (2 : ℝ) ^ (Real.logb 2 (max C_den 2)) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hmax_pos).symm
          _ ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      · rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hk5_le : (k n : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (k n : ℝ) ≤ k n + 2) 5).trans
        (hK_poly (k n) hk_poly)
    have hden_le : C_den * (k n : ℝ) ^ 5 ≤ (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) := by
      calc C_den * (k n : ℝ) ^ 5
          ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) * (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) :=
            mul_le_mul hconst_pow.1 hk5_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2_3md : (2 : ℝ) ^ ((3 - δ / 2) * (k n : ℝ)) ≤
        (2 : ℝ) ^ ((3 - δ / 4) * (k n : ℝ)) / (C_den * (k n : ℝ) ^ 5) := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ ((3 - δ / 2) * (k n : ℝ)) * (C_den * (k n : ℝ) ^ 5)
          ≤ (2 : ℝ) ^ ((3 - δ / 2) * (k n : ℝ)) * (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (2 : ℝ) ^ ((3 - δ / 4) * (k n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hs_lower := hK_inv (k n) hk_inv (formulaComplexity (gAndreev (g n) (k n))) hs_pos
      (h2_3md.trans (hlhs_ge.trans hcomp_s))
    -- Upper-bound N_n = 2^(k n) + k n * n ≤ 2 ^ ((1 + δ / 4) * k n)
    have hN_upper : ((2 ^ k n + k n * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + δ / 4) * (k n : ℝ)) := by
      have h1 : ((2 ^ k n + k n * n : ℕ) : ℝ) ≤
          ((k n + 2 : ℝ) ^ 2 * (2 : ℝ) ^ (c₁ + 2 : ℕ)) * (2 : ℝ) ^ (k n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        have hc1_step : (2 : ℝ) ^ (c₁ + 1 : ℕ) ≤ (2 : ℝ) ^ (c₁ + 2 : ℕ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : c₁ + 1 ≤ c₁ + 2)
        have hkn_prod : (k n : ℝ) * n ≤
            (k n : ℝ) * (2 : ℝ) ^ (c₁ + 2 : ℕ) * (2 : ℝ) ^ (k n : ℝ) := by
          calc (k n : ℝ) * n
              ≤ (k n : ℝ) * ((2 : ℝ) ^ (c₁ + 1 : ℕ) * (2 : ℝ) ^ (k n : ℝ)) :=
                mul_le_mul_of_nonneg_left hn_le_2k (Nat.cast_nonneg _)
            _ ≤ (k n : ℝ) * ((2 : ℝ) ^ (c₁ + 2 : ℕ) * (2 : ℝ) ^ (k n : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hc1_step (by positivity)) (Nat.cast_nonneg _)
            _ = (k n : ℝ) * (2 : ℝ) ^ (c₁ + 2 : ℕ) * (2 : ℝ) ^ (k n : ℝ) := by ring
        have hc2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₁ + 2 : ℕ) := one_le_pow₀ (by norm_num)
        have hcoef : 1 + (k n : ℝ) * (2 : ℝ) ^ (c₁ + 2 : ℕ) ≤
            (k n + 2 : ℝ) ^ 2 * (2 : ℝ) ^ (c₁ + 2 : ℕ) := by
          have : 1 + (k n : ℝ) ≤ (k n + 2 : ℝ) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (k n)]
          nlinarith
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k n : ℝ) := by positivity
        nlinarith
      have h2 : (k n + 2 : ℝ) ^ 2 * (2 : ℝ) ^ (c₁ + 2 : ℕ) ≤
          (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) := by
        calc (k n + 2 : ℝ) ^ 2 * (2 : ℝ) ^ (c₁ + 2 : ℕ)
            ≤ (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) * (2 : ℝ) ^ ((δ / 8) * (k n : ℝ)) :=
              mul_le_mul (hK_N (k n) hk_N) hconst_pow.2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc ((2 ^ k n + k n * n : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((δ / 4) * (k n : ℝ)) * (2 : ℝ) ^ (k n : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ = (2 : ℝ) ^ ((1 + δ / 4) * (k n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hN_ge1 : (1 : ℝ) ≤ ((2 ^ k n + k n * n : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ k n + k n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hN_rpow : ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 - ε) ≤
        (2 : ℝ) ^ ((1 + δ / 4) * (3 - 4 * δ) * (k n : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : 3 - ε ≤ 3 - 4 * δ)
      have h2 := Real.rpow_le_rpow (by positivity) hN_upper (by linarith : 0 ≤ 3 - 4 * δ)
      calc ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 - ε)
          ≤ ((2 : ℝ) ^ ((1 + δ / 4) * (k n : ℝ))) ^ (3 - 4 * δ) := h1.trans h2
        _ = (2 : ℝ) ^ ((1 + δ / 4) * (3 - 4 * δ) * (k n : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hexp_cmp : (1 + δ / 4) * (3 - 4 * δ) * (k n : ℝ) ≤
        (3 - δ / 2) / (1 + δ / 2) * (k n : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by linarith)]
      have hpoly : (3 - δ / 2) - (1 + δ / 4) * (3 - 4 * δ) * (1 + δ / 2) =
          δ * (5 / 4 + 21 / 8 * δ + 1 / 2 * δ ^ 2) := by ring
      have hnn : 0 ≤ δ * (5 / 4 + 21 / 8 * δ + 1 / 2 * δ ^ 2) := by positivity
      linarith
    exact hN_rpow.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cmp).trans hs_lower)
  · -- Part 2: Upper bound L(gAndreev (g n) (k n)) ≤ N_n^(3 + ε)
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by positivity
    have hupper_ev := hhigh δ hδ_pos
    rw [eventually_atTop] at hupper_ev ⊢
    obtain ⟨N_u, hN_u⟩ := hupper_ev
    -- Need 2^(c₂ + 1) * (log₂ n + c₂ + 1) ≤ n ^ δ eventually
    obtain ⟨K_u, hK_u⟩ := linear_le_two_rpow_eventually (θ := δ / 2) (by positivity)
    let K_cu : ℕ := ⌈(c₂ + 2 + δ * (c₂ + 2)) / (δ / 2)⌉₊ + 4
    let M_log : ℕ := max (max K_u K_cu) (c₁ + c₂ + 2)
    let N₀ : ℕ := max (max N_c1 N_c2) (max N_u (2 ^ M_log))
    refine ⟨N₀, fun n hn => ?_⟩
    have hn_c1 : Nat.log 2 n ≤ k n + c₁ :=
      hN_c1 n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    have hn_c2 : k n ≤ Nat.log 2 n + c₂ :=
      hN_c2 n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
    have hn_Lg : (formulaComplexity (g n) : ℝ) ≤ (n : ℝ) ^ (2 + δ) :=
      hN_u n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hn_pow : 2 ^ M_log ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_pow
    have hlog_ge : M_log ≤ Nat.log 2 n := by
      have := Nat.log_mono_right (b := 2) hn_pow
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
    have hk1 : 1 ≤ k n := by
      have : c₁ + c₂ + 2 ≤ M_log := le_max_right _ _
      omega
    have hn_le_N : n ≤ 2 ^ k n + k n * n :=
      (Nat.le_mul_of_pos_left n hk1).trans (Nat.le_add_left _ _)
    have hmax_Lg : (max (formulaComplexity (g n)) 1 : ℝ) ≤ (n : ℝ) ^ (2 + δ) := by
      refine max_le hn_Lg ?_
      exact Real.one_le_rpow (by exact_mod_cast hn_pos) (by positivity)
    have hcomb := formulaComplexity_gAndreev_le (g n) (k n)
    have hcomb_r : (formulaComplexity (gAndreev (g n) (k n)) : ℝ) ≤
        (2 : ℝ) ^ k n * (2 * (k n : ℝ) * (n : ℝ) ^ (2 + δ)) := by
      have hnat_r : (formulaComplexity (gAndreev (g n) (k n)) : ℝ) ≤
          (2 : ℝ) ^ k n * (1 + (k n : ℝ) * (max (formulaComplexity (g n)) 1 : ℝ)) := by
        exact_mod_cast hcomb
      have h1_le : (1 : ℝ) ≤ (k n : ℝ) * (n : ℝ) ^ (2 + δ) := by
        have hk_r1 : (1 : ℝ) ≤ k n := by exact_mod_cast hk1
        have hn_r1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 + δ) :=
          Real.one_le_rpow (by exact_mod_cast hn_pos) (by positivity)
        nlinarith
      have hinner : 1 + (k n : ℝ) * (max (formulaComplexity (g n)) 1 : ℝ) ≤
          2 * (k n : ℝ) * (n : ℝ) ^ (2 + δ) := by
        have := mul_le_mul_of_nonneg_left hmax_Lg (Nat.cast_nonneg (k n))
        linarith
      exact hnat_r.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
    -- Bound 2^(k n) ≤ 2^c₂ * n and 2^(c₂ + 1) * k n ≤ n ^ δ
    have h2k_le : (2 : ℝ) ^ k n ≤ (2 : ℝ) ^ c₂ * n := by
      have hnat : 2 ^ k n ≤ 2 ^ c₂ * n := by
        calc 2 ^ k n ≤ 2 ^ (Nat.log 2 n + c₂) := Nat.pow_le_pow_right (by norm_num) hn_c2
          _ = 2 ^ c₂ * 2 ^ Nat.log 2 n := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ c₂ * n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn_pos.ne')
      exact_mod_cast hnat
    let m := Nat.log 2 n + c₂
    have hm_ku : K_u ≤ m :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans hlog_ge).trans (Nat.le_add_right _ _)
    have hm_kcu : K_cu ≤ m :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans hlog_ge).trans (Nat.le_add_right _ _)
    have hoverhead_le_nd : (2 : ℝ) ^ (c₂ + 1) * (k n : ℝ) ≤ (n : ℝ) ^ δ := by
      have hkn_le_m : (k n : ℝ) ≤ m + 2 := by
        have : (k n : ℝ) ≤ m := by exact_mod_cast hn_c2
        linarith
      have hm2_pow : (m + 2 : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * m) := hK_u m hm_ku
      have hc2_pow : (2 : ℝ) ^ (c₂ + 1) ≤ (2 : ℝ) ^ ((δ / 2) * m - δ * c₂) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hc := Nat.le_ceil ((c₂ + 2 + δ * (c₂ + 2)) / (δ / 2))
        have hm_r : (K_cu : ℝ) ≤ m := by exact_mod_cast hm_kcu
        have hKeq : (K_cu : ℝ) =
            (⌈(c₂ + 2 + δ * (c₂ + 2)) / (δ / 2)⌉₊ : ℝ) + 4 := by
          dsimp [K_cu]; push_cast; ring
        have hdiv : (c₂ + 2 + δ * (c₂ + 2)) / (δ / 2) ≤ m := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ δ / 2)
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        push_cast
        linarith
      have h2log_le_n : ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ δ ≤ (n : ℝ) ^ δ := by
        rw [Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne') hδ_pos.le
      calc (2 : ℝ) ^ (c₂ + 1) * (k n : ℝ)
          ≤ (2 : ℝ) ^ ((δ / 2) * m - δ * c₂) * (2 : ℝ) ^ ((δ / 2) * m) :=
            mul_le_mul hc2_pow (hkn_le_m.trans hm2_pow) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (δ * ((m : ℝ) - c₂)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ δ := by
            have hmc : (m : ℝ) - c₂ = Nat.log 2 n := by dsimp [m]; push_cast; ring
            rw [hmc, ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (n : ℝ) ^ δ := h2log_le_n
    calc (formulaComplexity (gAndreev (g n) (k n)) : ℝ)
        ≤ ((2 : ℝ) ^ c₂ * n) * (2 * (k n : ℝ) * (n : ℝ) ^ (2 + δ)) :=
          hcomb_r.trans (mul_le_mul_of_nonneg_right h2k_le (by positivity))
      _ = ((2 : ℝ) ^ (c₂ + 1) * (k n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (2 + δ)) := by
          rw [pow_succ]; ring
      _ ≤ (n : ℝ) ^ δ * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 + δ)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hoverhead_le_nd (by positivity)
      _ = (n : ℝ) ^ (3 + ε) := by
          have hn_p : (0 : ℝ) < n := by exact_mod_cast hn_pos
          rw [← Real.rpow_add hn_p, ← Real.rpow_add hn_p]
          congr 1; dsimp [δ]; ring
      _ ≤ ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_le_N) (by positivity)

/-! ## Corollary 8.7 (Parity) and Corollary 8.8 (Majority) -/

/-- Exact Khrapchenko lower bound $\mathrm{Khr}(\mathrm{Parity}_n) \ge n^2$
(`v019a007.tex:2427`). -/
theorem khrapchenko_parity_ge (n : ℕ) :
    (n : ℝ) ^ 2 ≤ khrapchenko (Cslib.parity n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : IsConstant (Cslib.parity 0) := ⟨false, fun x => by simp [Cslib.parity]⟩
    simp [khrapchenko_eq_zero_of_isConstant hc]
  · let A : Finset (Cslib.BitString n) := Finset.univ.filter fun x => Cslib.parity n x = true
    let B : Finset (Cslib.BitString n) := Finset.univ.filter fun x => Cslib.parity n x = false
    let a₀ : Cslib.BitString n := Function.update (fun _ => false) ⟨0, hn⟩ true
    have ha₀ : Cslib.parity n a₀ = true := by
      have ht : (true : Bool) = !(fun _ : Fin n => false) ⟨0, hn⟩ := rfl
      have hf : (false : Bool) = 0 := rfl
      rw [Cslib.parity]
      dsimp only [a₀]
      rw [ht, Cslib.parityOn_update_not (Finset.mem_univ _), Cslib.parityOn_eq_sum]
      simp [hf]
    have hb₀ : Cslib.parity n (fun _ => false) = false := by
      have hf : (false : Bool) = 0 := rfl
      rw [Cslib.parity, Cslib.parityOn_eq_sum]
      simp [hf]
    have hA_ne : A.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    have hB_ne : B.Nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
    have hcut : IsValidCut (Cslib.parity n) A B :=
      ⟨fun a ha => (Finset.mem_filter.mp ha).2,
       fun b hb => (Finset.mem_filter.mp hb).2, hA_ne, hB_ne⟩
    have hnc : ¬ IsConstant (Cslib.parity n) :=
      not_isConstant_iff.mpr ⟨⟨a₀, ha₀⟩, ⟨fun _ => false, hb₀⟩⟩
    obtain ⟨_, _, -, -, -, hmax⟩ := exists_attains_khrapchenkoAlph hnc
    refine le_trans ?_ (hmax A B hcut)
    -- Every a ∈ A has n Hamming-1 neighbors in B
    have hdegA : ∀ a ∈ A, n ≤ (B.filter fun b => hammingDist a b = 1).card := by
      intro a ha
      have hpa : Cslib.parity n a = true := (Finset.mem_filter.mp ha).2
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (B.filter fun b => hammingDist a b = 1).card :=
          Finset.card_le_card_of_injOn (fun i => Function.update a i (!a i))
            (fun i _ => by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                hammingDist_update_of_ne (by simp)⟩
              rw [Cslib.parity, Cslib.parityOn_update_not (Finset.mem_univ i)]
              simpa [Cslib.parity] using hpa)
            (fun i _ j _ heq => by
              by_contra hij
              have := congrFun heq i
              simp only [Function.update_self, Function.update_of_ne hij] at this
              cases h : a i <;> simp [h] at this)
    have heA : A.card * n ≤ (hammingEdgesAlph A B).card := by
      rw [card_hammingEdgesAlph_eq_sum_left, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum A _ _ hdegA
    -- Note |A| = |B| by bit-0 flip bijection
    have hcard_eq : A.card = B.card := by
      refine Finset.card_nbij' (fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩))
        (fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩))
        (fun a ha => ?_) (fun b hb => ?_) (fun x _ => ?_) (fun x _ => ?_)
      · have hpa := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Cslib.parity, Cslib.parityOn_update_not (Finset.mem_univ _)]
        simpa [Cslib.parity] using hpa
      · have hpb := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Cslib.parity, Cslib.parityOn_update_not (Finset.mem_univ _)]
        simpa [Cslib.parity] using hpb
      · funext j
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp
        · simp [hj]
      · funext j
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp
        · simp [hj]
    refine le_khrCutVal_of_mul_le hA_ne hB_ne ?_
    rw [← hcard_eq]
    have hsq_nat : (A.card * n) ^ 2 ≤ (hammingEdgesAlph A B).card ^ 2 :=
      Nat.pow_le_pow_left heA 2
    have hsq_r : ((A.card : ℝ) * n) ^ 2 ≤ ((hammingEdgesAlph A B).card : ℝ) ^ 2 := by
      exact_mod_cast hsq_nat
    nlinarith

/-- Quadratic De Morgan formula upper bound $L(\mathrm{Parity}_n) \le 4 n^2$ obtained by padding to
the next power of $2$ (`exists_formula_parity_two_pow`). -/
theorem formulaComplexity_parity_le (n : ℕ) :
    formulaComplexity (Cslib.parity n) ≤ 4 * n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : IsConstant (Cslib.parity 0) := ⟨false, fun _ => by simp [Cslib.parity]⟩
    simp [formulaComplexity_eq_zero_iff.mpr hc]
  · let c := Nat.clog 2 n
    have hn_le : n ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) n
    have h2c_le : 2 ^ c ≤ 2 * n := by
      rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
      · rw [hc0, pow_zero]; omega
      · obtain ⟨c', hc'_eq⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        have hnot_le : ¬ c ≤ c' := by omega
        have hgt : 2 ^ c' < n :=
          not_le.mp (fun h => hnot_le ((Nat.clog_le_iff_le_pow (by norm_num)).mpr h))
        rw [hc'_eq, pow_succ]
        omega
    let π_pad : Projection (2 ^ c) n := fun u =>
      if h : u.val < n then .lit ⟨u.val, h⟩ false else .const false
    have hproj : projFun (Cslib.parity (2 ^ c)) π_pad = Cslib.parity n := by
      funext x
      simp only [projFun_apply, Cslib.parity, Cslib.parityOn]
      congr 3
      refine Finset.card_nbij'
        (fun u => if h : u.val < n then ⟨u.val, h⟩ else ⟨0, hn⟩)
        (fun i => Fin.castLE hn_le i)
        (fun u hu => ?_) (fun i hi => ?_) (fun u hu => ?_) (fun i _ => ?_)
      · have htrue := (Finset.mem_filter.mp hu).2
        simp only [Projection.eval_apply, π_pad] at htrue
        by_cases hlt : u.val < n
        · simp only [hlt, ↓reduceDIte, ProjVal.eval_lit] at htrue ⊢
          have hx : x ⟨u.val, hlt⟩ = true := by cases h : x ⟨u.val, hlt⟩ <;> simp_all
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        · simp [hlt] at htrue
      · have hx := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [Projection.eval_apply, π_pad, hx]
      · have htrue := (Finset.mem_filter.mp hu).2
        simp only [Projection.eval_apply, π_pad] at htrue
        by_cases hlt : u.val < n
        · simp [hlt]
        · simp [hlt] at htrue
      · simp [i.isLt]
    obtain ⟨F, hF_comp, hF_leaf⟩ := exists_formula_parity_two_pow c
    have hL_pow : formulaComplexity (Cslib.parity (2 ^ c)) ≤ (2 ^ c) ^ 2 :=
      (formulaSize_le hF_comp).trans hF_leaf.le
    calc formulaComplexity (Cslib.parity n)
        ≤ formulaComplexity (Cslib.parity (2 ^ c)) := by
          rw [← hproj]; exact formulaComplexity_projFun_le _ _
      _ ≤ (2 ^ c) ^ 2 := hL_pow
      _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2c_le 2
      _ = 4 * n ^ 2 := by ring

/-- **Corollary 8.7** (`cor:parity`, `v019a007.tex:2429-2432`):
for $k_n = \lfloor \log_2 n \rfloor + O(1)$ and $N_n = 2^{k_n} + k_n \cdot n$, the
$\mathrm{Parity}_n$-based Andreev function satisfies $N_n^{3 - \varepsilon} \le
L(\mathrm{gAndreev}\,(\mathrm{Parity}_n)\,k_n) \le N_n^{3 + \varepsilon}$ eventually for every
$\varepsilon > 0$. -/
theorem cor_parity (k : ℕ → ℕ)
    (hk_low : ∃ c₁ : ℕ, ∀ᶠ n : ℕ in atTop, Nat.log 2 n ≤ k n + c₁)
    (hk_high : ∃ c₂ : ℕ, ∀ᶠ n : ℕ in atTop, k n ≤ Nat.log 2 n + c₂) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaComplexity (gAndreev (Cslib.parity n) (k n)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (formulaComplexity (gAndreev (Cslib.parity n) (k n)) : ℝ) ≤
        ((2 ^ k n + k n * n : ℕ) : ℝ) ^ (3 + ε)) := by
  have h86 := thm_andreev_general Cslib.parity k hk_low hk_high
  refine ⟨h86.1 (Or.inr fun δ hδ => ?_), h86.2 fun δ hδ => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_r1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc (n : ℝ) ^ (2 - δ)
        ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_r1 (by linarith)
      _ = (n : ℝ) ^ 2 := Real.rpow_two _
      _ ≤ khrapchenko (Cslib.parity n) := khrapchenko_parity_ge n
  · -- Need 4 * n^2 ≤ n ^ (2 + δ) eventually, i.e. 4 ≤ n ^ δ for n ≥ ⌈4^(1/δ)⌉₊ + 1
    let N_d : ℕ := ⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 2
    filter_upwards [eventually_ge_atTop N_d] with n hn
    have hn_nat : 0 < n := by dsimp [N_d] at hn; omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ δ := by
      have hc : (4 : ℝ) ^ (1 / δ) ≤ (n : ℝ) := by
        have h1 := Nat.le_ceil ((4 : ℝ) ^ (1 / δ))
        have h2 : (N_d : ℝ) ≤ n := by exact_mod_cast hn
        have hNeq : (N_d : ℝ) = (⌈(4 : ℝ) ^ (1 / δ)⌉₊ : ℝ) + 2 := by dsimp [N_d]; push_cast; ring
        linarith
      calc (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hc hδ.le
    calc (formulaComplexity (Cslib.parity n) : ℝ)
        ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast formulaComplexity_parity_le n
      _ = 4 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = (n : ℝ) ^ (2 + δ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Khrapchenko lower bound $\mathrm{Khr}(\mathrm{Majority}_m) \ge \frac{(m + 1)^2}{4}$ for odd
$m \ge 3$ (`v019a007.tex:2427`, `2435`). -/
theorem khrapchenko_majority_odd_ge {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) :
    ((m + 1 : ℝ) ^ 2) / 4 ≤ khrapchenko (Cslib.majority m) := by
  obtain ⟨t, rfl⟩ := hodd
  have ht1 : 1 ≤ t := by omega
  let A : Finset (Cslib.BitString (2 * t + 1)) :=
    Cslib.BitString.weightLayer (2 * t + 1) (t + 1)
  let B : Finset (Cslib.BitString (2 * t + 1)) :=
    Cslib.BitString.weightLayer (2 * t + 1) t
  have hA_ne : A.Nonempty := Cslib.BitString.weightLayer_nonempty (by omega)
  have hB_ne : B.Nonempty := Cslib.BitString.weightLayer_nonempty (by omega)
  have hhalf : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have hcut : IsValidCut (Cslib.majority (2 * t + 1)) A B := by
    refine ⟨fun a ha => ?_, fun b hb => ?_, hA_ne, hB_ne⟩
    · have hw := Cslib.BitString.mem_weightLayer.mp ha
      simp [Cslib.majority, Cslib.threshold, hhalf, hw]
    · have hw := Cslib.BitString.mem_weightLayer.mp hb
      simp [Cslib.majority, Cslib.threshold, hhalf, hw]
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hnc : ¬ IsConstant (Cslib.majority (2 * t + 1)) :=
    not_isConstant_iff.mpr ⟨⟨a₀, hcut.1 a₀ ha₀⟩, ⟨b₀, hcut.2.1 b₀ hb₀⟩⟩
  obtain ⟨_, _, -, -, -, hmax⟩ := exists_attains_khrapchenkoAlph hnc
  refine le_trans ?_ (hmax A B hcut)
  have hdegA : ∀ a ∈ A, t + 1 ≤ (B.filter fun b => hammingDist a b = 1).card := by
    intro a ha
    have hw : Cslib.BitString.weight a = t + 1 := Cslib.BitString.mem_weightLayer.mp ha
    calc t + 1 = (Finset.univ.filter fun i => a i = true).card := hw.symm
      _ ≤ (B.filter fun b => hammingDist a b = 1).card :=
        Finset.card_le_card_of_injOn (fun i => Function.update a i false)
          (fun i hi => by
            have hai : a i = true := (Finset.mem_filter.mp hi).2
            have hw' : Cslib.BitString.weight (Function.update a i false) = t := by
              have := Cslib.BitString.weight_update_false hai
              omega
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Cslib.BitString.mem_weightLayer.mpr hw',
               hammingDist_update_of_ne (by simp [hai])⟩))
          (fun i hi j _ heq => by
            by_contra hij
            have := congrFun heq i
            simp only [Function.update_self, Function.update_of_ne hij] at this
            have hai : a i = true := (Finset.mem_filter.mp hi).2
            rw [hai] at this; exact Bool.noConfusion this)
  have hdegB : ∀ b ∈ B, t + 1 ≤ (A.filter fun a => hammingDist a b = 1).card := by
    intro b hb
    have hw : Cslib.BitString.weight b = t := Cslib.BitString.mem_weightLayer.mp hb
    have hfalse_card : (Finset.univ.filter fun i => b i = false).card = t + 1 := by
      have := Cslib.BitString.card_filter_eq_false_eq_card_sub_weight b
      simp only [Fintype.card_fin, hw] at this
      omega
    calc t + 1 = (Finset.univ.filter fun i => b i = false).card := hfalse_card.symm
      _ ≤ (A.filter fun a => hammingDist a b = 1).card :=
        Finset.card_le_card_of_injOn (fun i => Function.update b i true)
          (fun i hi => by
            have hbi : b i = false := (Finset.mem_filter.mp hi).2
            have hw' : Cslib.BitString.weight (Function.update b i true) = t + 1 := by
              rw [Cslib.BitString.weight_update_true hbi, hw]
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Cslib.BitString.mem_weightLayer.mpr hw',
               (hammingDist_comm _ _).trans (hammingDist_update_of_ne (by simp [hbi]))⟩))
          (fun i hi j _ heq => by
            by_contra hij
            have := congrFun heq i
            simp only [Function.update_self, Function.update_of_ne hij] at this
            have hbi : b i = false := (Finset.mem_filter.mp hi).2
            rw [hbi] at this; exact Bool.noConfusion this)
  have heA : A.card * (t + 1) ≤ (hammingEdgesAlph A B).card := by
    rw [card_hammingEdgesAlph_eq_sum_left, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum A _ _ hdegA
  have heB : B.card * (t + 1) ≤ (hammingEdgesAlph A B).card := by
    rw [card_hammingEdgesAlph_eq_sum_right, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum B _ _ hdegB
  refine le_khrCutVal_of_mul_le hcut.2.2.1 hcut.2.2.2 ?_
  have hmul : (A.card * (t + 1)) * (B.card * (t + 1)) ≤ (hammingEdgesAlph A B).card ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul heA heB
  have hmul_r : ((A.card : ℝ) * (t + 1)) * ((B.card : ℝ) * (t + 1)) ≤
      ((hammingEdgesAlph A B).card : ℝ) ^ 2 := by exact_mod_cast hmul
  have hrew : ((2 * t + 1 + 1 : ℝ) ^ 2) / 4 * ((A.card : ℝ) * B.card) =
      ((A.card : ℝ) * (t + 1)) * ((B.card : ℝ) * (t + 1)) := by ring
  push_cast at *
  linarith

/-- **Corollary 8.8** (`cor:majority`, `v019a007.tex:2434-2438`):
along odd input lengths $m = 2n + 1 \ge 3$ with $k_n = \lfloor \log_2 (2n + 1) \rfloor + O(1)$ and
$N_n = 2^{k_n} + k_n \cdot (2n + 1)$, the $\mathrm{Majority}_{2n + 1}$-based Andreev function
satisfies $L(\mathrm{gAndreev}\,(\mathrm{Majority}_{2n + 1})\,k_n) \ge N_n^{3 - \varepsilon}$
eventually for every $\varepsilon > 0$. -/
theorem cor_majority (k : ℕ → ℕ)
    (hk_low : ∃ c₁ : ℕ, ∀ᶠ n : ℕ in atTop, Nat.log 2 (2 * n + 1) ≤ k n + c₁)
    (hk_high : ∃ c₂ : ℕ, ∀ᶠ n : ℕ in atTop, k n ≤ Nat.log 2 (2 * n + 1) + c₂) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((2 ^ k n + k n * (2 * n + 1) : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaComplexity (gAndreev (Cslib.majority (2 * n + 1)) (k n)) : ℝ) := by
  -- Embed into a full-ℕ sequence g_maj m = Cslib.majority m evaluated at m = 2 * n + 1
  let k_ext (m : ℕ) : ℕ := if Odd m then k (m / 2) else Nat.log 2 m
  obtain ⟨c₁, hc₁⟩ := hk_low
  obtain ⟨c₂, hc₂⟩ := hk_high
  rw [eventually_atTop] at hc₁ hc₂
  obtain ⟨N₁, hN₁⟩ := hc₁
  obtain ⟨N₂, hN₂⟩ := hc₂
  have hk_ext_low : ∃ c₁' : ℕ, ∀ᶠ m : ℕ in atTop, Nat.log 2 m ≤ k_ext m + c₁' := by
    refine ⟨c₁, eventually_atTop.mpr ⟨2 * N₁ + 3, fun m hm => ?_⟩⟩
    by_cases ho : Odd m
    · have hm_eq : 2 * (m / 2) + 1 = m := by obtain ⟨t, rfl⟩ := ho; omega
      have hdiv_ge : N₁ ≤ m / 2 := by omega
      have := hN₁ (m / 2) hdiv_ge
      rw [hm_eq] at this
      simpa [k_ext, ho] using this
    · simp [k_ext, ho]
  have hk_ext_high : ∃ c₂' : ℕ, ∀ᶠ m : ℕ in atTop, k_ext m ≤ Nat.log 2 m + c₂' := by
    refine ⟨c₂, eventually_atTop.mpr ⟨2 * N₂ + 3, fun m hm => ?_⟩⟩
    by_cases ho : Odd m
    · have hm_eq : 2 * (m / 2) + 1 = m := by obtain ⟨t, rfl⟩ := ho; omega
      have hdiv_ge : N₂ ≤ m / 2 := by omega
      have := hN₂ (m / 2) hdiv_ge
      rw [hm_eq] at this
      simpa [k_ext, ho] using this
    · simp [k_ext, ho]
  -- Define g_full m = majority m on odd m ≥ 3 and parity m otherwise so Khr(g_full m) ≥ m^2 / 4 ∀ m
  -- ≥ 3
  let g_full (m : ℕ) : BoolFun m :=
    if 3 ≤ m ∧ Odd m then Cslib.majority m else Cslib.parity m
  have h86 := (thm_andreev_general g_full k_ext hk_ext_low hk_ext_high).1
    (Or.inr fun δ hδ => by
      let M_d : ℕ := max 3 (⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 2)
      filter_upwards [eventually_ge_atTop M_d] with m hm
      have hm3 : 3 ≤ m := (le_max_left 3 _).trans hm
      have hm_d : ⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 2 ≤ m := (le_max_right 3 _).trans hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have h4_le : (4 : ℝ) ≤ (m : ℝ) ^ δ := by
        have hc : (4 : ℝ) ^ (1 / δ) ≤ (m : ℝ) := by
          have h1 := Nat.le_ceil ((4 : ℝ) ^ (1 / δ))
          have h2 : (⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 2 : ℕ) ≤ m := hm_d
          have h2r : ((⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2
          push_cast at h2r
          linarith
        calc (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
          _ ≤ (m : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hc hδ.le
      have hm2_div4 : (m : ℝ) ^ (2 - δ) ≤ ((m : ℝ) ^ 2) / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        calc (m : ℝ) ^ (2 - δ) * 4
            ≤ (m : ℝ) ^ (2 - δ) * (m : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left h4_le (by positivity)
          _ = (m : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
          _ = (m : ℝ) ^ 2 := Real.rpow_two _
      by_cases ho : Odd m
      · have hcond : 3 ≤ m ∧ Odd m := ⟨hm3, ho⟩
        simp only [g_full, hcond, and_self, ↓reduceIte]
        refine hm2_div4.trans (le_trans ?_ (khrapchenko_majority_odd_ge hm3 ho))
        have : (m : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) 2
        linarith
      · have hcond : ¬ (3 ≤ m ∧ Odd m) := fun h => ho h.2
        simp only [g_full, hcond, ↓reduceIte]
        exact hm2_div4.trans
          (le_trans (by nlinarith [sq_nonneg (m : ℝ)]) (khrapchenko_parity_ge m)))
  intro ε hε
  have hev := h86 ε hε
  rw [eventually_atTop] at hev ⊢
  obtain ⟨M₀, hM₀⟩ := hev
  refine ⟨max 1 M₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hm_ge : M₀ ≤ 2 * n + 1 :=
    ((le_max_right 1 _).trans hn).trans (by omega)
  have hstep := hM₀ (2 * n + 1) hm_ge
  have ho : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hm3 : 3 ≤ 2 * n + 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hkeq : k_ext (2 * n + 1) = k n := by simp [k_ext, ho, hdiv]
  have hgeq : g_full (2 * n + 1) = Cslib.majority (2 * n + 1) := by
    simp [g_full, hm3, ho]
  rwa [hkeq, hgeq] at hstep

/-! ## Joint Intended-Domain Non-Vacuity Witness ($n = 3$) -/

/-- Concrete multi-variable ($n = 3$) intended-domain witness simultaneously inhabiting fixing
projections, hiding projections, $\mathrm{Adv}_u$, $\mathrm{Adv}_s$, $\mathrm{Khr}$,
$\mathrm{Khr}_{H_\infty}$, and block-composition on non-constant Boolean and finite-alphabet
functions. -/
theorem joint_nonvacuity_witness_dim3 :
    ¬ IsConstant (Cslib.parity 3) ∧
    ¬ IsConstant (Cslib.majority 3) ∧
    ¬ IsConstant (surjectivity (Fin 3) 4) ∧
    ¬ IsConstant (blockComp (Cslib.parity 3) (Cslib.majority 3)) ∧
    IsFixingProjection (1 / 2)
      (pRandomRestriction 3 (1 / 5) (by norm_num) (by norm_num)) ∧
    IsHidingProjection (1 / 3) (randomEdgeProjection 3 (by norm_num)) ∧
    (9 : ℝ) ≤ khrapchenko (Cslib.parity 3) ∧
    (4 : ℝ) ≤ khrapchenko (Cslib.majority 3) ∧
    (1 : ℝ) ≤ unweightedAdversary (Cslib.parity 3) ∧
    (1 : ℝ) ≤ softAdversary (Cslib.majority 3) ∧
    (1 : ℝ) ≤ minEntropyKhrapchenko (surjectivity (Fin 3) 4) ∧
    4 ≤ formulaComplexity (blockComp (Cslib.parity 3) (Cslib.majority 3)) := by
  have hkp : (9 : ℝ) ≤ khrapchenko (Cslib.parity 3) := by
    have := khrapchenko_parity_ge 3
    norm_num at this
    exact this
  have hkm : (4 : ℝ) ≤ khrapchenko (Cslib.majority 3) := by
    have := khrapchenko_majority_odd_ge (m := 3) (by norm_num) ⟨1, rfl⟩
    norm_num at this
    exact this
  have hnc_p : ¬ IsConstant (Cslib.parity 3) := fun hc => by
    rw [khrapchenko_eq_zero_of_isConstant hc] at hkp; norm_num at hkp
  have hnc_m : ¬ IsConstant (Cslib.majority 3) := fun hc => by
    rw [khrapchenko_eq_zero_of_isConstant hc] at hkm; norm_num at hkm
  have hnc_surj : ¬ IsConstant (surjectivity (Fin 3) 4) := by
    refine not_isConstant_iff.mpr ⟨⟨fun i => ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩,
      ⟨fun _ => 0, ?_⟩⟩
    · rw [surjectivity_eq_true_iff]
      intro γ
      refine ⟨⟨γ.val, by omega⟩, Fin.ext ?_⟩
      exact Nat.mod_eq_of_lt γ.isLt
    · rw [surjectivity_eq_false_iff]
      intro hsurj
      obtain ⟨_, hj⟩ := hsurj ⟨1, by norm_num⟩
      exact absurd (congrArg Fin.val hj) (by norm_num)
  have hL_bc : 4 ≤ formulaComplexity (blockComp (Cslib.parity 3) (Cslib.majority 3)) := by
    have hLm : (4 : ℝ) ≤ formulaComplexity (Cslib.majority 3) :=
      hkm.trans (thm_khrapchenko_formula_size (Cslib.majority 3))
    have hLm_nat : 4 ≤ formulaComplexity (Cslib.majority 3) := by exact_mod_cast hLm
    exact hLm_nat.trans (formulaComplexity_inner_le_blockComp hnc_p _)
  have hnc_bc : ¬ IsConstant (blockComp (Cslib.parity 3) (Cslib.majority 3)) := fun hc => by
    have := formulaComplexity_eq_zero_iff.mpr hc; omega
  have hfix : IsFixingProjection (1 / 2)
      (pRandomRestriction 3 (1 / 5) (by norm_num) (by norm_num)) := by
    have h := (example_pRandomRestriction_isFixing 3 (p := 1 / 5)
      (by norm_num) (by norm_num)).2
    have heq : 2 * (1 / 5 : ℝ) / (1 - 1 / 5) = 1 / 2 := by norm_num
    rwa [heq] at h
  have hhid : IsHidingProjection (1 / 3) (randomEdgeProjection 3 (by norm_num)) := by
    simpa using (example_randomEdge_isHiding (n := 3) (by norm_num)).2
  have hadv_u : (1 : ℝ) ≤ unweightedAdversary (Cslib.parity 3) := by
    have h := (prop_K_Amb (Cslib.parity 3)).1
    have hge : (1 : ℝ) ≤ Real.sqrt (khrapchenko (Cslib.parity 3) / 4) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact hge.trans h
  have hadv_s : (1 : ℝ) ≤ softAdversary (Cslib.majority 3) := by
    have h := ((prop_K_Amb (Cslib.majority 3)).1).trans (prop_Amb_Am (Cslib.majority 3))
    have hge : (1 : ℝ) ≤ Real.sqrt (khrapchenko (Cslib.majority 3) / 4) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact hge.trans h
  have hkhr_min_ent : (1 : ℝ) ≤ minEntropyKhrapchenko (surjectivity (Fin 3) 4) := by
    obtain ⟨_, -, -, hge1, -⟩ := exists_attains_minEntropyKhrapchenko hnc_surj
    exact hge1
  exact ⟨hnc_p, hnc_m, hnc_surj, hnc_bc, hfix, hhid, hkp, hkm, hadv_u, hadv_s, hkhr_min_ent,
    hL_bc⟩

end Papers.arxiv_2012_02210
