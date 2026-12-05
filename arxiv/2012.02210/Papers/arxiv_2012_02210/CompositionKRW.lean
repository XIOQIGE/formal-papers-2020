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

public import Papers.arxiv_2012_02210.KhrapchenkoMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Composition and the KRW Conjecture Special Cases (`arXiv:2012.02210v3`, Section 8.1)

This module formalizes Subsection 8.1 of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Block-composition bounds**:
  $L(f \diamond g) \le L(f) \cdot L(g)$ (`formulaComplexity_blockComp_le`),
  $L(f) \le L(f \diamond g)$ when $g$ is non-constant (`formulaComplexity_outer_le_blockComp`), and
  $L(g) \le L(f \diamond g)$ when $f$ is non-constant (`formulaComplexity_inner_le_blockComp`).
* **Theorem 8.1 (`thm_composition_theorem_explicit`, `thm_composition_theorem`)**:
  for all non-constant $f : \{0, 1\}^m \to \{0, 1\}$ and $g : \{0, 1\}^n \to \{0, 1\}$,
  $L(f \diamond g)^{1 + O(1 / \sqrt{\log_2 L(f \diamond g)})} \ge \frac{1}{O(m^4)} \cdot L(f)
  \cdot \mathrm{Adv}_s(g)^2$.
* **Corollary 8.2 (`cor_KRW_special_case`)**: KRW lower bound when
  $\mathrm{Adv}_s(g)^2 \ge L(g)^{1 - O(1 / \sqrt{\log_2 L(g)})}$.
* **Corollary 8.3 (`cor_KRW_original_khrapchenko`)**: analogous composition and KRW lower bounds
  with $\mathrm{Khr}(g)$ in place of $\mathrm{Adv}_s(g)^2$.
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset
open scoped BigOperators ENNReal

/-! ## Structural Lemmas for Block-Composition $f \diamond g$ -/

/-- Every non-constant Boolean function $f : \{0, 1\}^m \to \{0, 1\}$ has a sensitive coordinate
$(j, a)$ with $f(a_{j \gets 0}) \ne f(a_{j \gets 1})$. -/
theorem exists_sensitive_coord_of_not_isConstant {m : ℕ} {f : BoolFun m}
    (hf : ¬ IsConstant f) :
    ∃ (j : Fin m) (a : Cslib.BitString m),
      f (Function.update a j false) ≠ f (Function.update a j true) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := not_isConstant_iff.mp hf
  let z (t : ℕ) : Cslib.BitString m := fun i => if i.val < t then y i else x i
  have hz0 : z 0 = x := funext fun i => by simp [z]
  have hzm : z m = y := funext fun i => by simp [z, i.isLt]
  have hex_step : ∃ t : Fin m, f (z t.val) ≠ f (z (t.val + 1)) := by
    by_contra hall
    push Not at hall
    have hconst_step : ∀ r ≤ m, f (z r) = f (z 0) := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ih =>
        exact (hall ⟨r, hr⟩).symm.trans (ih (Nat.le_of_succ_le hr))
    have hxy := hconst_step m le_rfl
    rw [hzm, hz0, hx, hy] at hxy
    exact Bool.noConfusion hxy
  obtain ⟨t, ht⟩ := hex_step
  refine ⟨t, z t.val, ?_⟩
  have hzt_x : Function.update (z t.val) t (x t) = z t.val := by
    funext i
    by_cases hit : i = t
    · subst hit; simp [z]
    · simp [hit]
  have hzt_y : Function.update (z t.val) t (y t) = z (t.val + 1) := by
    funext i
    by_cases hit : i = t
    · subst hit; simp [z]
    · have hiff : i.val < t.val + 1 ↔ i.val < t.val := by
        have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
        omega
      simp [hit, z, hiff]
  cases hxt : x t <;> cases hyt : y t
  · rw [hxt] at hzt_x; rw [hyt] at hzt_y
    exact False.elim (ht (hzt_x ▸ hzt_y ▸ rfl))
  · rw [hxt] at hzt_x; rw [hyt] at hzt_y
    rwa [hzt_x, hzt_y]
  · rw [hxt] at hzt_x; rw [hyt] at hzt_y
    rw [hzt_y, hzt_x]
    exact ht.symm
  · rw [hxt] at hzt_x; rw [hyt] at hzt_y
    exact False.elim (ht (hzt_x ▸ hzt_y ▸ rfl))

private theorem leafSize_bind_le_mul {m N : ℕ} (F : DeMorganFormula m)
    (σ : Fin m → DeMorganFormula N) {B : ℕ} (hσ : ∀ j, (σ j).leafSize ≤ B) :
    (F.bind σ).leafSize ≤ F.leafSize * B := by
  induction F with
  | input j => simpa using hσ j
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.bind]
    | not =>
      simp only [Formula.bind, Formula.leafSize_gate, Fin.sum_univ_one]
      exact ih 0
    | and =>
      simp only [Formula.bind, Formula.leafSize_gate, Fin.sum_univ_two, Nat.add_mul]
      exact Nat.add_le_add (ih 0) (ih 1)
    | or =>
      simp only [Formula.bind, Formula.leafSize_gate, Fin.sum_univ_two, Nat.add_mul]
      exact Nat.add_le_add (ih 0) (ih 1)

/-- Upper bound $L(f \diamond g) \le L(f) \cdot L(g)$ (`v019a007.tex:2165`). -/
theorem formulaComplexity_blockComp_le {m n : ℕ} (f : BoolFun m) (g : BoolFun n) :
    formulaComplexity (blockComp f g) ≤ formulaComplexity f * formulaComplexity g := by
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq g
  let σ (j : Fin m) : DeMorganFormula (m * n) :=
    G.bind fun i => .input (finProdFinEquiv (j, i))
  have hσ_eval : ∀ (j : Fin m) (x : Cslib.BitString (m * n)),
      (σ j).eval interpretation x = g (fun i => x (finProdFinEquiv (j, i))) := by
    intro j x
    simp only [σ, Formula.eval_bind, Formula.eval_input]
    exact hG _
  have hcomp : (F.bind σ).Computes interpretation (blockComp f g) := by
    intro x
    simp only [Formula.eval_bind, hσ_eval, blockComp_apply]
    exact hF _
  have hσ_leaf : ∀ j : Fin m, (σ j).leafSize ≤ formulaComplexity g := by
    intro j
    have h1 := leafSize_bind_le_mul G (fun i => .input (finProdFinEquiv (j, i)))
      (B := 1) (fun _ => le_rfl)
    simpa [σ, hGL] using h1
  calc formulaComplexity (blockComp f g)
      ≤ (F.bind σ).leafSize := formulaSize_le hcomp
    _ ≤ F.leafSize * formulaComplexity g := leafSize_bind_le_mul F σ hσ_leaf
    _ = formulaComplexity f * formulaComplexity g := by rw [hFL]

/-- Negating the output of a Boolean function preserves `formulaComplexity`. -/
theorem formulaComplexity_not {n : ℕ} (g : BoolFun n) :
    formulaComplexity (fun x => !g x) = formulaComplexity g := by
  have hle : ∀ h : BoolFun n, formulaComplexity (fun x => !h x) ≤ formulaComplexity h := by
    intro h
    obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq h
    have hcomp : F.not.Computes interpretation (fun x => !h x) := fun x => by simp [hF x]
    exact (formulaSize_le hcomp).trans (by simpa using hFL.le)
  have h2 := hle (fun x => !g x)
  simp only [Bool.not_not] at h2
  exact le_antisymm (hle g) h2

/-- If each single-variable projection $\pi_r$ leaves $g|_{\pi_r}$ non-constant, then $f$ reduces
to $(f \diamond g)|_{\mathrm{tupleJoinProj}\,\pi s}$, so
$L(f) \le L((f \diamond g)|_{\mathrm{tupleJoinProj}\,\pi s})$ (`v019a007.tex:2204-2209`). -/
theorem formulaComplexity_outer_le_proj_blockComp {m n : ℕ} (f : BoolFun m) {g : BoolFun n}
    {πs : Fin m → Projection n 1}
    (hπs : ∀ r : Fin m, ¬ IsConstant (projFun g (πs r))) :
    formulaComplexity f ≤ formulaComplexity (projFun (blockComp f g) (tupleJoinProj πs)) := by
  -- For each r : Fin m, g|_{πs r} on 1 bit is either y_0 or ¬y_0!
  let τ (r : Fin m) : Bool := projFun g (πs r) (fun _ => false)
  have hbit : ∀ (r : Fin m) (b : Bool),
      projFun g (πs r) (fun _ => xor b (τ r)) = b := by
    intro r b
    have hne : projFun g (πs r) (fun _ => false) ≠ projFun g (πs r) (fun _ => true) := by
      intro heq
      apply hπs r
      refine ⟨projFun g (πs r) (fun _ => false), fun z => ?_⟩
      have hz : z = (fun _ => z 0) := funext fun i => congrArg z (Subsingleton.elim i 0)
      rw [hz]
      cases z 0
      · rfl
      · exact heq.symm
    dsimp only [τ] at *
    cases h0 : projFun g (πs r) (fun _ => false) <;>
      cases h1 : projFun g (πs r) (fun _ => true) <;>
      cases b <;> simp_all
  let ρ : Projection m m := fun r => .lit r (τ r)
  have hred : projFun (projFun (blockComp f g) (tupleJoinProj πs)) ρ = f := by
    funext z
    change projFun (blockComp f g) (tupleJoinProj πs) (ρ.eval z) = f z
    rw [projFun_blockComp_tupleJoinProj]
    congr 1
    funext r
    change projFun g (πs r) (fun _ => (ρ r).eval z) = z r
    simp only [ρ, ProjVal.eval_lit]
    exact hbit r (z r)
  calc formulaComplexity f
      = formulaComplexity (projFun (projFun (blockComp f g) (tupleJoinProj πs)) ρ) := by rw [hred]
    _ ≤ formulaComplexity (projFun (blockComp f g) (tupleJoinProj πs)) :=
        formulaComplexity_projFun_le _ ρ

/-- When $g$ is non-constant, $L(f) \le L(f \diamond g)$. -/
theorem formulaComplexity_outer_le_blockComp {m n : ℕ} (f : BoolFun m) {g : BoolFun n}
    (hg : ¬ IsConstant g) :
    formulaComplexity f ≤ formulaComplexity (blockComp f g) := by
  obtain ⟨i₀, a, hsens⟩ := exists_sensitive_coord_of_not_isConstant hg
  let π₀ : Projection n 1 := fun i => if i = i₀ then .lit 0 false else .const (a i)
  have hπ₀ : ¬ IsConstant (projFun g π₀) := by
    rw [not_isConstant_iff]
    have hev : ∀ b : Bool, projFun g π₀ (fun _ => b) = g (Function.update a i₀ b) := by
      intro b
      simp only [projFun_apply]
      congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp [Projection.eval_apply, π₀]
      · simp [Projection.eval_apply, π₀, hi]
    cases h0 : g (Function.update a i₀ false) <;> cases h1 : g (Function.update a i₀ true)
    · exact False.elim (hsens (h0.trans h1.symm))
    · exact ⟨⟨fun _ => true, (hev true).trans h1⟩, ⟨fun _ => false, (hev false).trans h0⟩⟩
    · exact ⟨⟨fun _ => false, (hev false).trans h0⟩, ⟨fun _ => true, (hev true).trans h1⟩⟩
    · exact False.elim (hsens (h0.trans h1.symm))
  exact (formulaComplexity_outer_le_proj_blockComp f (πs := fun _ => π₀) (fun _ => hπ₀)).trans
    (formulaComplexity_projFun_le _ _)

/-- When $f$ is non-constant, $g$ or $\neg g$ is a projection of $f \diamond g$, so
$L(g) \le L(f \diamond g)$ (`v019a007.tex:2219`). -/
theorem formulaComplexity_inner_le_blockComp {m n : ℕ} {f : BoolFun m} (hf : ¬ IsConstant f)
    (g : BoolFun n) :
    formulaComplexity g ≤ formulaComplexity (blockComp f g) := by
  by_cases hg : IsConstant g
  · rw [formulaComplexity_eq_zero_iff.mpr hg]
    exact Nat.zero_le _
  · obtain ⟨j₀, y₀, hsens⟩ := exists_sensitive_coord_of_not_isConstant hf
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₀, hx₀⟩⟩ := not_isConstant_iff.mp hg
    let π : Projection (m * n) n := fun u =>
      let p := finProdFinEquiv.symm u
      if p.1 = j₀ then .lit p.2 false
      else .const (if y₀ p.1 then x₁ p.2 else x₀ p.2)
    have heval : ∀ z : Cslib.BitString n,
        projFun (blockComp f g) π z = f (Function.update y₀ j₀ (g z)) := by
      intro z
      simp only [projFun_apply, blockComp_apply, Projection.eval_apply, π]
      congr 1; funext j
      by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self]
        congr 1; funext i
        simp
      · simp only [Function.update_of_ne hj]
        have hblock : (fun i : Fin n =>
            (if (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1 = j₀ then
              ProjVal.lit (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 false
             else ProjVal.const
              (if y₀ (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1 then
                x₁ (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2
               else x₀ (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2)).eval z) =
            if y₀ j then x₁ else x₀ := by
          funext i
          by_cases hy : y₀ j = true <;> simp [hj, hy]
        rw [hblock]
        cases hyj : y₀ j
        · simp [hx₀]
        · simp [hx₁]
    cases hf0 : f (Function.update y₀ j₀ false) <;>
      cases hf1 : f (Function.update y₀ j₀ true)
    · exact False.elim (hsens (hf0.trans hf1.symm))
    · have hproj_eq : projFun (blockComp f g) π = g := by
        funext z; rw [heval z]; cases hgz : g z <;> simp [hf0, hf1]
      calc formulaComplexity g
          = formulaComplexity (projFun (blockComp f g) π) := by rw [hproj_eq]
        _ ≤ formulaComplexity (blockComp f g) := formulaComplexity_projFun_le _ _
    · have hproj_eq : projFun (blockComp f g) π = fun z => !g z := by
        funext z; rw [heval z]; cases hgz : g z <;> simp [hf0, hf1]
      rw [← formulaComplexity_not g, ← hproj_eq]
      exact formulaComplexity_projFun_le _ _
    · exact False.elim (hsens (hf0.trans hf1.symm))

/-! ## Subpolynomial Exponent Helpers (`balanceExp`) -/

theorem balanceExp_nonneg {C : ℝ} (hC : 0 ≤ C) (s : ℕ) : 0 ≤ balanceExp C s := by
  by_cases hs : s ≤ 1
  · rw [balanceExp_of_le_one _ hs]
  · rw [balanceExp_of_two_le _ (by omega)]
    exact div_nonneg hC (Real.sqrt_nonneg _)

theorem balanceExp_add (A B : ℝ) (s : ℕ) :
    balanceExp A s + balanceExp B s = balanceExp (A + B) s := by
  by_cases hs : s ≤ 1
  · rw [balanceExp_of_le_one _ hs, balanceExp_of_le_one _ hs, balanceExp_of_le_one _ hs, add_zero]
  · have hs2 : 2 ≤ s := by omega
    rw [balanceExp_of_two_le _ hs2, balanceExp_of_two_le _ hs2, balanceExp_of_two_le _ hs2]
    exact (add_div A B _).symm

theorem two_mul_balanceExp (C : ℝ) (s : ℕ) :
    2 * balanceExp C s = balanceExp (2 * C) s := by
  rw [two_mul, two_mul, balanceExp_add]

theorem balanceExp_mono_const {A B : ℝ} (hAB : A ≤ B) (s : ℕ) :
    balanceExp A s ≤ balanceExp B s := by
  by_cases hs : s ≤ 1
  · rw [balanceExp_of_le_one _ hs, balanceExp_of_le_one _ hs]
  · have hs2 : 2 ≤ s := by omega
    rw [balanceExp_of_two_le _ hs2, balanceExp_of_two_le _ hs2]
    exact div_le_div_of_nonneg_right hAB (Real.sqrt_nonneg _)

/-- For $1 \le a \le b$ and $C \ge 0$, $a^{\varepsilon_C(b)} \le a^{\varepsilon_C(a)}$
(`v019a007.tex:2249`). -/
theorem rpow_balanceExp_le_of_le {C : ℝ} (hC : 0 ≤ C) {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ balanceExp C b ≤ (a : ℝ) ^ balanceExp C a := by
  by_cases ha_eq1 : a = 1
  · subst ha_eq1; simp
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := ha2.trans hab
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) ?_
    rw [balanceExp_of_two_le C ha2, balanceExp_of_two_le C hb2]
    have hloga_ge1 : 1 ≤ Real.logb 2 (a : ℝ) := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (a : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast ha2)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hlog_le : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hab)
    have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (a : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith)
    exact div_le_div_of_nonneg_left hC hsqrt_pos (Real.sqrt_le_sqrt hlog_le)

/-! ## Theorem 8.1, Corollary 8.2, and Corollary 8.3 -/

/-- **Theorem 8.1** (`thm:composition-theorem`, explicit-constant form, `v019a007.tex:2170-2224`):
for all non-constant Boolean functions $f : \{0, 1\}^m \to \{0, 1\}$ and
$g : \{0, 1\}^n \to \{0, 1\}$,
$L(f \diamond g)^{1 + \varepsilon_{42}(L(f \diamond g))} \ge
\frac{1}{128 m^4} \cdot L(f) \cdot \mathrm{Adv}_s(g)^2$. -/
theorem thm_composition_theorem_explicit {m n : ℕ} {f : BoolFun m} {g : BoolFun n}
    (hf : ¬ IsConstant f) (hg : ¬ IsConstant g) :
    1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary g ^ 2 ≤
      (formulaComplexity (blockComp f g) : ℝ) ^
        (1 + balanceExp 42 (formulaComplexity (blockComp f g))) := by
  classical
  have hm_ne : NeZero m := neZero_of_not_isConstant hf
  have hm1 : 1 ≤ m := NeZero.pos m
  have hm4_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hm1)
  have hm4_pos : (0 : ℝ) < 128 * (m : ℝ) ^ 4 := by positivity
  let s := formulaComplexity (blockComp f g)
  have hsg_pos : 1 ≤ formulaComplexity g := formulaComplexity_pos_of_not_isConstant hg
  have hsg_le_s : formulaComplexity g ≤ s := formulaComplexity_inner_le_blockComp hf g
  have hs1 : 1 ≤ s := hsg_pos.trans hsg_le_s
  have hs_r1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs_pos : (0 : ℝ) < s := by positivity
  obtain ⟨_, -, _, hadv_ge1, -⟩ := exists_attains_softAdversary hg
  have hadv_pos : 0 < softAdversary g := by linarith
  by_cases hcase : 64 ≤ formulaComplexity f
  · -- Case 1: L(f) ≥ 64 — use Corollary 3.13 on the m-fold hiding projection from Lemma 7.6!
    obtain ⟨μ, hhid, hsupp, -⟩ := lemma_ambainis_hiding hg
    let joint := prodFinPMF fun _ : Fin m => μ
    let M := joint.map tupleJoinProj
    have hM_hid : IsHidingProjection (1 / softAdversary g) M :=
      prodFin_tupleJoinProj_isHiding hhid m
    -- Every γ ∈ M.support satisfies L(f) ≤ L((f ⋄ g)|_γ)
    have hLf_le_supp : ∀ γ ∈ M.support,
        (formulaComplexity f : ℝ) ≤ formulaComplexity (projFun (blockComp f g) γ) := by
      intro γ hγ
      rw [PMF.mem_support_map_iff] at hγ
      obtain ⟨πs, hπs_supp, rfl⟩ := hγ
      have hall_supp : ∀ r : Fin m, πs r ∈ μ.support := by
        intro r
        by_contra hr0
        have h0 : μ (πs r) = 0 := not_not.mp hr0
        apply hπs_supp
        rw [prodFinPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ r) h0
      exact_mod_cast formulaComplexity_outer_le_proj_blockComp f fun r => hsupp (πs r) (hall_supp r)
    have hLf_le_exp : (formulaComplexity f : ℝ) ≤
        expectPMF M (fun γ => (formulaComplexity (projFun (blockComp f g) γ) : ℝ)) := by
      calc (formulaComplexity f : ℝ)
          = (∑ γ, (M γ).toReal) * formulaComplexity f := by rw [sum_toReal_pmf M, one_mul]
        _ = ∑ γ, (M γ).toReal * formulaComplexity f := Finset.sum_mul _ _ _
        _ ≤ expectPMF M (fun γ => (formulaComplexity (projFun (blockComp f g) γ) : ℝ)) := by
            rw [expectPMF_eq_sum]
            refine Finset.sum_le_sum fun γ _ => ?_
            by_cases hγ : γ ∈ M.support
            · exact mul_le_mul_of_nonneg_left (hLf_le_supp γ hγ) ENNReal.toReal_nonneg
            · simp [not_not.mp hγ]
    have hshrink := cor_shrinkage_without_depth_hiding (blockComp f g) (s := s) rfl hM_hid
    let q := 1 / softAdversary g
    have hq_nn : 0 ≤ q := by positivity
    let x : ℝ := (m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s)
    have hx_nn : 0 ≤ x := by positivity
    have hx_sq : x ^ 2 = (m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 42 s) := by
      have hs_sq : ((s : ℝ) ^ (1 / 2 + balanceExp 21 s)) ^ 2 =
          (s : ℝ) ^ (1 + balanceExp 42 s) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hs_pos.le]
        congr 1
        have h2 := two_mul_balanceExp 21 s
        norm_num at h2
        linarith
      calc x ^ 2
          = (m : ℝ) ^ 4 * q ^ 2 * ((s : ℝ) ^ (1 / 2 + balanceExp 21 s)) ^ 2 := by
            dsimp only [x]; ring
        _ = (m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 42 s) := by rw [hs_sq]
    have hterm1_le : (m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) ≤ x ^ 2 := by
      rw [hx_sq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_le hs_r1 ?_
      have := balanceExp_nonneg (by norm_num : (0 : ℝ) ≤ 21) s
      have h2 := two_mul_balanceExp 21 s
      norm_num at h2
      linarith
    have hterm2_le : x ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (x - 1)]
    have hLf_bound : (formulaComplexity f : ℝ) ≤ 64 * x ^ 2 + 32 := by
      have := hLf_le_exp.trans hshrink
      dsimp only [q] at *
      have hsum_x : (m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) +
          (m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s) ≤ 2 * x ^ 2 + 1 := by
        change _ + x ≤ _
        linarith
      linarith
    have hLf_r64 : (64 : ℝ) ≤ formulaComplexity f := by exact_mod_cast hcase
    have hLf_half : (formulaComplexity f : ℝ) / 2 ≤
        64 * ((m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 42 s)) := by
      rw [← hx_sq]; linarith
    have hq_sq : q ^ 2 = 1 / softAdversary g ^ 2 := by dsimp [q]; ring
    rw [hq_sq] at hLf_half
    have hadv2_pos : 0 < softAdversary g ^ 2 := sq_pos_of_pos hadv_pos
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)] at hLf_half
    -- Rearrange (formulaComplexity f) ≤ 128 * m^4 * (1 / softAdversary g ^ 2) * s^(1 + ε)
    calc 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary g ^ 2
        ≤ 1 / (128 * (m : ℝ) ^ 4) *
            (2 * (64 * ((m : ℝ) ^ 4 * (1 / softAdversary g ^ 2) *
              (s : ℝ) ^ (1 + balanceExp 42 s)))) * softAdversary g ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLf_half (by positivity)) hadv2_pos.le
      _ = (s : ℝ) ^ (1 + balanceExp 42 s) := by
          field_simp [hm4_pos.ne', hadv2_pos.ne']
          ring
  · -- Case 2: L(f) < 64 — use L(f ⋄ g) ≥ L(g) ≥ Adv_s(g)^2 directly!
    have hLf_lt : (formulaComplexity f : ℝ) ≤ 64 := by
      exact_mod_cast (by omega : formulaComplexity f ≤ 64)
    have hLf_div_le1 : 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hm4_pos]
      nlinarith
    have hadv_le_s : softAdversary g ^ 2 ≤ (s : ℝ) :=
      (prop_L_Am g).trans (by exact_mod_cast hsg_le_s)
    have hs_le_pow : (s : ℝ) ≤ (s : ℝ) ^ (1 + balanceExp 42 s) := by
      conv_lhs => rw [← Real.rpow_one (s : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hs_r1
        (by linarith [balanceExp_nonneg (by norm_num : (0 : ℝ) ≤ 42) s])
    calc 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary g ^ 2
        ≤ 1 * softAdversary g ^ 2 :=
          mul_le_mul_of_nonneg_right hLf_div_le1 (sq_nonneg _)
      _ = softAdversary g ^ 2 := one_mul _
      _ ≤ (s : ℝ) := hadv_le_s
      _ ≤ (s : ℝ) ^ (1 + balanceExp 42 s) := hs_le_pow

/-- **Theorem 8.1** (`thm:composition-theorem`, `v019a007.tex:2170-2175`):
existential universal-constant formulation matching the paper's $O(\cdot)$ statement. -/
theorem thm_composition_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ} {f : BoolFun m} {g : BoolFun n},
      ¬ IsConstant f → ¬ IsConstant g →
      1 / (C * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary g ^ 2 ≤
        (formulaComplexity (blockComp f g) : ℝ) ^
          (1 + balanceExp C (formulaComplexity (blockComp f g))) := by
  refine ⟨128, by norm_num, fun {m n f g} hf hg => ?_⟩
  refine (thm_composition_theorem_explicit hf hg).trans ?_
  have hs1 : (1 : ℝ) ≤ formulaComplexity (blockComp f g) := by
    exact_mod_cast (formulaComplexity_pos_of_not_isConstant hg).trans
      (formulaComplexity_inner_le_blockComp hf g)
  have hmono := balanceExp_mono_const (by norm_num : (42 : ℝ) ≤ 128)
    (formulaComplexity (blockComp f g))
  exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)

/-- Core step of **Corollary 8.2** (`v019a007.tex:2245-2251`): for non-constant $f$ and $g$,
$L(f \diamond g)^{1 + \varepsilon_C(L(f \diamond g))} \le
L(f \diamond g) \cdot L(f)^{\varepsilon_C(L(f))} \cdot L(g)^{\varepsilon_C(L(g))}$. -/
theorem blockComp_rpow_one_add_balanceExp_le {m n : ℕ} {f : BoolFun m} {g : BoolFun n}
    (hf : ¬ IsConstant f) (hg : ¬ IsConstant g) {C : ℝ} (hC : 0 ≤ C) :
    let s := formulaComplexity (blockComp f g)
    (s : ℝ) ^ (1 + balanceExp C s) ≤
      (s : ℝ) * (formulaComplexity f : ℝ) ^ balanceExp C (formulaComplexity f) *
        (formulaComplexity g : ℝ) ^ balanceExp C (formulaComplexity g) := by
  dsimp only
  let s := formulaComplexity (blockComp f g)
  let sf := formulaComplexity f
  let sg := formulaComplexity g
  have hsf1 : 1 ≤ sf := formulaComplexity_pos_of_not_isConstant hf
  have hsg1 : 1 ≤ sg := formulaComplexity_pos_of_not_isConstant hg
  have hsf_le_s : sf ≤ s := formulaComplexity_outer_le_blockComp f hg
  have hsg_le_s : sg ≤ s := formulaComplexity_inner_le_blockComp hf g
  have hs_le_mul : s ≤ sf * sg := formulaComplexity_blockComp_le f g
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (hsf1.trans hsf_le_s)
  have hε_nn : 0 ≤ balanceExp C s := balanceExp_nonneg hC s
  have hpow_mul : (s : ℝ) ^ balanceExp C s ≤
    (sf : ℝ) ^ balanceExp C s * (sg : ℝ) ^ balanceExp C s := by
    calc (s : ℝ) ^ balanceExp C s
        ≤ ((sf : ℝ) * (sg : ℝ)) ^ balanceExp C s :=
          Real.rpow_le_rpow hs_pos.le (by exact_mod_cast hs_le_mul) hε_nn
      _ = (sf : ℝ) ^ balanceExp C s * (sg : ℝ) ^ balanceExp C s :=
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf_exp := rpow_balanceExp_le_of_le hC hsf1 hsf_le_s
  have hg_exp := rpow_balanceExp_le_of_le hC hsg1 hsg_le_s
  calc (s : ℝ) ^ (1 + balanceExp C s)
      = (s : ℝ) * (s : ℝ) ^ balanceExp C s := by
        rw [Real.rpow_add hs_pos, Real.rpow_one]
    _ ≤ (s : ℝ) * ((sf : ℝ) ^ balanceExp C s * (sg : ℝ) ^ balanceExp C s) :=
        mul_le_mul_of_nonneg_left hpow_mul hs_pos.le
    _ ≤ (s : ℝ) * ((sf : ℝ) ^ balanceExp C sf * (sg : ℝ) ^ balanceExp C sg) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hf_exp hg_exp (by positivity) (by positivity)) hs_pos.le
    _ = (s : ℝ) * (sf : ℝ) ^ balanceExp C sf * (sg : ℝ) ^ balanceExp C sg := by ring

/-- **Corollary 8.2** (`cor:KRW-special-case`, `v019a007.tex:2229-2252`):
if $f : \{0, 1\}^m \to \{0, 1\}$ and $g : \{0, 1\}^n \to \{0, 1\}$ are non-constant and
$\mathrm{Adv}_s(g)^2 \ge L(g)^{1 - \varepsilon_{c_g}(L(g))}$, then
$L(f \diamond g) \ge \frac{1}{128 m^4} \cdot L(f)^{1 - \varepsilon_{42}(L(f))} \cdot
L(g)^{1 - \varepsilon_{c_g + 42}(L(g))}$. -/
theorem cor_KRW_special_case {m n : ℕ} {f : BoolFun m} {g : BoolFun n}
    (hf : ¬ IsConstant f) (hg : ¬ IsConstant g) {c_g : ℝ}
    (hg_tight :
      (formulaComplexity g : ℝ) ^ (1 - balanceExp c_g (formulaComplexity g)) ≤
        softAdversary g ^ 2) :
    1 / (128 * (m : ℝ) ^ 4) *
        (formulaComplexity f : ℝ) ^ (1 - balanceExp 42 (formulaComplexity f)) *
        (formulaComplexity g : ℝ) ^ (1 - balanceExp (c_g + 42) (formulaComplexity g)) ≤
      (formulaComplexity (blockComp f g) : ℝ) := by
  have hm_pos : (0 : ℝ) < 128 * (m : ℝ) ^ 4 := by
    have : NeZero m := neZero_of_not_isConstant hf
    have : 1 ≤ m := NeZero.pos m
    positivity
  let sf := formulaComplexity f
  let sg := formulaComplexity g
  let s := formulaComplexity (blockComp f g)
  have hsf_pos : (0 : ℝ) < sf := by exact_mod_cast formulaComplexity_pos_of_not_isConstant hf
  have hsg_pos : (0 : ℝ) < sg := by exact_mod_cast formulaComplexity_pos_of_not_isConstant hg
  have h1 := thm_composition_theorem_explicit hf hg
  have h2 := blockComp_rpow_one_add_balanceExp_le hf hg (by norm_num : (0 : ℝ) ≤ 42)
  have hchain : 1 / (128 * (m : ℝ) ^ 4) * (sf : ℝ) *
      (sg : ℝ) ^ (1 - balanceExp c_g sg) ≤
      (s : ℝ) * (sf : ℝ) ^ balanceExp 42 sf * (sg : ℝ) ^ balanceExp 42 sg := by
    calc 1 / (128 * (m : ℝ) ^ 4) * (sf : ℝ) * (sg : ℝ) ^ (1 - balanceExp c_g sg)
        ≤ 1 / (128 * (m : ℝ) ^ 4) * (sf : ℝ) * softAdversary g ^ 2 :=
          mul_le_mul_of_nonneg_left hg_tight (by positivity)
      _ ≤ (s : ℝ) ^ (1 + balanceExp 42 s) := h1
      _ ≤ (s : ℝ) * (sf : ℝ) ^ balanceExp 42 sf * (sg : ℝ) ^ balanceExp 42 sg := h2
  have hden_pos : 0 < (sf : ℝ) ^ balanceExp 42 sf * (sg : ℝ) ^ balanceExp 42 sg := by positivity
  rw [mul_assoc (s : ℝ), ← div_le_iff₀ hden_pos] at hchain
  refine le_trans ?_ hchain
  have hsf_div : (sf : ℝ) ^ (1 - balanceExp 42 sf) = (sf : ℝ) / (sf : ℝ) ^ balanceExp 42 sf := by
    rw [sub_eq_add_neg, Real.rpow_add hsf_pos, Real.rpow_one, Real.rpow_neg hsf_pos.le,
      div_eq_mul_inv]
  have hsg_div : (sg : ℝ) ^ (1 - balanceExp (c_g + 42) sg) =
      (sg : ℝ) ^ (1 - balanceExp c_g sg) / (sg : ℝ) ^ balanceExp 42 sg := by
    rw [← balanceExp_add c_g 42 sg, show 1 - (balanceExp c_g sg + balanceExp 42 sg) =
      (1 - balanceExp c_g sg) + (-balanceExp 42 sg) by ring,
      Real.rpow_add hsg_pos, Real.rpow_neg hsg_pos.le, div_eq_mul_inv]
  rw [hsf_div, hsg_div]
  exact le_of_eq (by ring)

/-- **Corollary 8.3** (`cor:KRW-original-khrapchenko`, `v019a007.tex:2256-2266`):
composition lower bound in terms of $\mathrm{Khr}(g)$, and corresponding KRW special case when
$\mathrm{Khr}(g) \ge L(g)^{1 - \varepsilon_{c_g}(L(g))}$. -/
theorem cor_KRW_original_khrapchenko {m n : ℕ} {f : BoolFun m} {g : BoolFun n}
    (hf : ¬ IsConstant f) (hg : ¬ IsConstant g) :
    1 / (512 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * khrapchenko g ≤
        (formulaComplexity (blockComp f g) : ℝ) ^
          (1 + balanceExp 42 (formulaComplexity (blockComp f g))) ∧
      ∀ {c_g : ℝ},
        (formulaComplexity g : ℝ) ^ (1 - balanceExp c_g (formulaComplexity g)) ≤ khrapchenko g →
        1 / (512 * (m : ℝ) ^ 4) *
            (formulaComplexity f : ℝ) ^ (1 - balanceExp 42 (formulaComplexity f)) *
            (formulaComplexity g : ℝ) ^ (1 - balanceExp (c_g + 42) (formulaComplexity g)) ≤
          (formulaComplexity (blockComp f g) : ℝ) := by
  have hkhr_le : khrapchenko g / 4 ≤ softAdversary g ^ 2 := by
    have hamb : Real.sqrt (khrapchenko g / 4) ≤ softAdversary g :=
      (prop_K_Amb g).1.trans (prop_Amb_Am g)
    obtain ⟨_, _, _, _, hkhr_pos, -⟩ := exists_attains_khrapchenkoAlph hg
    calc khrapchenko g / 4
        = (Real.sqrt (khrapchenko g / 4)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ softAdversary g ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (khrapchenko g / 4)]) hamb
  have hpart1 : 1 / (512 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * khrapchenko g ≤
      (formulaComplexity (blockComp f g) : ℝ) ^
        (1 + balanceExp 42 (formulaComplexity (blockComp f g))) := by
    calc 1 / (512 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * khrapchenko g
        = 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * (khrapchenko g / 4) := by ring
      _ ≤ 1 / (128 * (m : ℝ) ^ 4) * (formulaComplexity f : ℝ) * softAdversary g ^ 2 :=
          mul_le_mul_of_nonneg_left hkhr_le (by positivity)
      _ ≤ _ := thm_composition_theorem_explicit hf hg
  refine ⟨hpart1, fun {c_g} hg_tight => ?_⟩
  let sf := formulaComplexity f
  let sg := formulaComplexity g
  let s := formulaComplexity (blockComp f g)
  have hsf_pos : (0 : ℝ) < sf := by exact_mod_cast formulaComplexity_pos_of_not_isConstant hf
  have hsg_pos : (0 : ℝ) < sg := by exact_mod_cast formulaComplexity_pos_of_not_isConstant hg
  have h2 := blockComp_rpow_one_add_balanceExp_le hf hg (by norm_num : (0 : ℝ) ≤ 42)
  have hchain : 1 / (512 * (m : ℝ) ^ 4) * (sf : ℝ) * (sg : ℝ) ^ (1 - balanceExp c_g sg) ≤
      (s : ℝ) * (sf : ℝ) ^ balanceExp 42 sf * (sg : ℝ) ^ balanceExp 42 sg :=
    (mul_le_mul_of_nonneg_left hg_tight (by positivity)).trans (hpart1.trans h2)
  have hden_pos : 0 < (sf : ℝ) ^ balanceExp 42 sf * (sg : ℝ) ^ balanceExp 42 sg := by positivity
  rw [mul_assoc (s : ℝ), ← div_le_iff₀ hden_pos] at hchain
  refine le_trans ?_ hchain
  have hsf_div : (sf : ℝ) ^ (1 - balanceExp 42 sf) = (sf : ℝ) / (sf : ℝ) ^ balanceExp 42 sf := by
    rw [sub_eq_add_neg, Real.rpow_add hsf_pos, Real.rpow_one, Real.rpow_neg hsf_pos.le,
      div_eq_mul_inv]
  have hsg_div : (sg : ℝ) ^ (1 - balanceExp (c_g + 42) sg) =
      (sg : ℝ) ^ (1 - balanceExp c_g sg) / (sg : ℝ) ^ balanceExp 42 sg := by
    rw [← balanceExp_add c_g 42 sg, show 1 - (balanceExp c_g sg + balanceExp 42 sg) =
      (1 - balanceExp c_g sg) + (-balanceExp 42 sg) by ring,
      Real.rpow_add hsg_pos, Real.rpow_neg hsg_pos.le, div_eq_mul_inv]
  rw [hsf_div, hsg_div]
  exact le_of_eq (by ring)

end Papers.arxiv_2012_02210
