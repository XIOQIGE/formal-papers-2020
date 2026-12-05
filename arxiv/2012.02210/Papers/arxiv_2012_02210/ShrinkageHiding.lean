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

public import Papers.arxiv_2012_02210.ShrinkageFixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shrinkage under Hiding Projections and Projection Joins (`arXiv:2012.02210v3`, Sections 5–6)

This module proves Sections 5 and 6 of Filmus, Meir, and Tal (`arXiv:2012.02210v3`) in full:

* **Claim 5.2 (`claim_generalized_hiding`)**: generalized hiding inequality under an independent
  random set of target projections.
* **Lemma 5.1 (`lemma_hiding_to_fixing`)**: every $q$-hiding projection $\boldsymbol{\pi}$ into $m$
  variables admits a joint coupling with a $(4 m^2 q)$-fixing projection $\boldsymbol{\pi}'$ and an
  independent event $\mathcal{H}$ of probability $\ge 1/2$ on which $\boldsymbol{\pi}' =
  \boldsymbol{\pi}$.
* **Theorem 3.12 (`thm_shrinkage_hiding`)**:
  $\mathbb{E}[L(\phi|_{\boldsymbol{\pi}})] \le 96 (m^4 q^2 d^2 s + m^2 q \sqrt{s})$.
* **Corollary 3.13 (`cor_shrinkage_without_depth_hiding`)**: depth-independent shrinkage under
  hiding projections.
* **Lemma 6.2 (`lemma_concat_fixing`)**, **Lemma 6.3 (`lemma_concat_hiding`)**, and iterated
  $k$-fold join preservation (`iterJoinProjPMF_isHiding`).
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset
open scoped BigOperators ENNReal

/-! ## Section 5: Hiding-to-Fixing Reduction and Shrinkage under Hiding Projections -/

private theorem probPMF_map_eq {α β : Type*} [Fintype α] [Fintype β]
    (ν : PMF α) (f : α → β) (S : Set β) :
    probPMF (ν.map f) S = probPMF ν {a | f a ∈ S} := by
  classical
  rw [probPMF_eq_sum, probPMF_eq_sum]
  have hmv : ∀ b, (ν.map f b).toReal = ∑ a, if f a = b then (ν a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h : f a = b
      · simp [h]
      · have h' : b ≠ f a := fun heq => h heq.symm
        simp [h, h']
  simp_rw [hmv]
  trans ∑ b, ∑ a, if b ∈ S ∧ f a = b then (ν a).toReal else 0
  · exact Finset.sum_congr rfl fun b _ => by by_cases hS : b ∈ S <;> simp [hS]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Claim 5.2** (`claim:generalized-hiding`, multiplicative form, `v019a007.tex:1706-1725`):
for a $(q_0, q_1)$-hiding projection $\mu$ and an independent random set
$E : \Omega \to \mathrm{Set}\,(\mathrm{Projection}\,n\,m)$ drawn from $\nu : \mathrm{PMF}\,\Omega$,
$\Pr_{(\pi, \omega) \sim \mu \times \nu}[\pi(x_i) \in \{y_j,
  \overline{y}_j\} \wedge \pi_{y_j \gets \sigma} \in E(\omega)] \le q_\sigma \cdot \Pr_{(\pi,
    \omega) \sim \mu \times \nu}[\pi_{y_j \gets \sigma} \in E(\omega)]$. -/
theorem claim_generalized_hiding_mul {n m : ℕ} {Ω : Type*} [Fintype Ω] {q₀ q₁ : ℝ}
    {μ : PMF (Projection n m)} (hμ : IsPairHidingProjection q₀ q₁ μ) (ν : PMF Ω)
    (E : Ω → Set (Projection n m)) (σ : Bool) (i : Fin n) (j : Fin m) :
    probPMF (μ.bind fun π => ν.map fun ω => (π, ω))
      {p | (p.1 i).var? = some j ∧ p.1.substVar j σ ∈ E p.2} ≤
    (if σ then q₁ else q₀) *
      probPMF (μ.bind fun π => ν.map fun ω => (π, ω))
        {p | p.1.substVar j σ ∈ E p.2} := by
  classical
  let joint := μ.bind fun π => ν.map fun ω => (π, ω)
  have hjoint_toReal : ∀ (π : Projection n m) (ω : Ω),
      (joint (π, ω)).toReal = (μ π).toReal * (ν ω).toReal := by
    intro π ω
    change ((μ.bind fun π' => ν.map fun ω' => (π', ω')) (π, ω)).toReal = _
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single π]
    · have hmap : (ν.map fun ω' => (π, ω')) (π, ω) = ν ω := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ω]
        · simp
        · intro ω' _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hmap, ENNReal.toReal_mul]
    · intro π' _ hne
      have hmap0 : (ν.map fun ω' => (π', ω')) (π, ω) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro ω'
        simp [Ne.symm hne]
      rw [hmap0, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hfactor : ∀ P : Projection n m → Ω → Prop,
      probPMF joint {p | P p.1 p.2} = ∑ ω : Ω, (ν ω).toReal * probPMF μ {π | P π ω} := by
    intro P
    rw [probPMF_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [probPMF_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hjoint_toReal]
    by_cases hP : P π ω <;> simp [hP, mul_comm]
  rw [hfactor (fun π ω => (π i).var? = some j ∧ π.substVar j σ ∈ E ω),
    hfactor (fun π ω => π.substVar j σ ∈ E ω), Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hfib : ∀ Q : Projection n m → Prop,
      probPMF μ {π | Q π ∧ π.substVar j σ ∈ E ω} =
        ∑ π₀ ∈ Finset.univ.filter (· ∈ E ω),
          probPMF μ {π | Q π ∧ π.substVar j σ = π₀} := by
    intro Q
    simp only [probPMF_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hQ : Q π
    · by_cases hm : π.substVar j σ ∈ E ω
      · rw [ite_eq_left (show π ∈ {π | Q π ∧ π.substVar j σ ∈ E ω} from ⟨hQ, hm⟩),
          Finset.sum_eq_single (π.substVar j σ)]
        · simp [hQ]
        · intro π₀ _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
      · rw [ite_eq_right (show π ∉ {π | Q π ∧ π.substVar j σ ∈ E ω} from fun h => hm h.2)]
        refine (Finset.sum_eq_zero fun π₀ hπ₀ => ?_).symm
        have hne : π.substVar j σ ≠ π₀ := fun heq => hm (heq ▸ (Finset.mem_filter.mp hπ₀).2)
        simp [hne]
    · simp [hQ]
  have hrhs_fib := hfib (fun _ => True)
  simp only [true_and] at hrhs_fib
  rw [hfib (fun π => (π i).var? = some j), hrhs_fib, Finset.mul_sum]
  exact Finset.sum_le_sum fun π₀ _ => hμ.2.2 π₀ σ i j

/-- **Claim 5.2** (`claim:generalized-hiding`, conditional probability form,
`v019a007.tex:1706-1713`):
$\Pr[\boldsymbol{\pi}(x_i) \in \{y_j,
  \overline{y}_j\} \mid \boldsymbol{\pi}_{y_j \gets \sigma} \in \mathcal{E}] \le q_\sigma$. -/
theorem claim_generalized_hiding {n m : ℕ} {Ω : Type*} [Fintype Ω] {q₀ q₁ : ℝ}
    {μ : PMF (Projection n m)} (hμ : IsPairHidingProjection q₀ q₁ μ) (ν : PMF Ω)
    (E : Ω → Set (Projection n m)) (σ : Bool) (i : Fin n) (j : Fin m) :
    condProbPMF (μ.bind fun π => ν.map fun ω => (π, ω))
      {p | (p.1 i).var? = some j}
      {p | p.1.substVar j σ ∈ E p.2} ≤ (if σ then q₁ else q₀) := by
  refine condProbPMF_le_of_mul_le (by cases σ <;> simp [hμ.1, hμ.2.1]) ?_
  exact claim_generalized_hiding_mul hμ ν E σ i j

/-- Apply a partial assignment `ρ : Fin m → Option Bool` (`none` keeps $y_k$, `some b` fixes
$y_k \gets b$) to a projection $\pi : \mathrm{Projection}\,n\,m$ (`v019a007.tex:1744-1752`). -/
private def applyOptRestr {n m : ℕ} (ρ : Fin m → Option Bool) (π : Projection n m) :
    Projection n m :=
  fun i =>
    match π i with
    | .const b => .const b
    | .lit k neg =>
      match ρ k with
      | none => .lit k neg
      | some b => .const (xor b neg)

private theorem applyOptRestr_var?_eq_some {n m : ℕ} (ρ : Fin m → Option Bool)
    (π : Projection n m) (i : Fin n) (j : Fin m) :
    ((applyOptRestr ρ π) i).var? = some j ↔ (π i).var? = some j ∧ ρ j = none := by
  rcases hπi : π i with b | ⟨k, neg⟩
  · simp [applyOptRestr, hπi]
  · rcases hρk : ρ k with _ | c
    · simp only [applyOptRestr, hπi, hρk, ProjVal.var?_lit, Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ hρk⟩, fun h => h.1⟩
    · simp only [applyOptRestr, hπi, hρk, ProjVal.var?_const, ProjVal.var?_lit, Option.some.injEq,
        reduceCtorEq, false_iff, not_and]
      rintro rfl hnone
      rw [hρk] at hnone
      exact absurd hnone (by simp)

private theorem applyOptRestr_substVar_of_none {n m : ℕ} {ρ : Fin m → Option Bool}
    (π : Projection n m) {j : Fin m} (hρj : ρ j = none) (σ : Bool)
    (b_dummy : Option Bool) :
    (applyOptRestr ρ π).substVar j σ =
      applyOptRestr (Function.update ρ j b_dummy) (π.substVar j σ) := by
  funext u
  simp only [Projection.substVar_apply, applyOptRestr]
  rcases hπu : π u with b | ⟨k, neg⟩
  · rfl
  · by_cases hkj : k = j
    · subst hkj
      simp [hρj]
    · cases hρk : ρ k <;>
        simp [ProjVal.substVar_lit, hρk, hkj]

private theorem applyOptRestr_update_some {n m : ℕ} (ρ : Fin m → Option Bool)
    (π : Projection n m) (j : Fin m) (σ : Bool) (b_dummy : Option Bool) :
    applyOptRestr (Function.update ρ j (some σ)) π =
      applyOptRestr (Function.update ρ j b_dummy) (π.substVar j σ) := by
  funext u
  rcases hπu : π u with b | ⟨k, neg⟩
  · simp [applyOptRestr, Projection.substVar_apply, hπu]
  · by_cases hkj : k = j
    · subst hkj
      simp [applyOptRestr, Projection.substVar_apply, hπu]
    · simp [applyOptRestr, Projection.substVar_apply, hπu, ProjVal.substVar_lit_of_ne hkj,
        Function.update_of_ne hkj]

/-- Single-coordinate Option-valued $p$-random restriction (`none` with probability $p$,
`some false` and `some true` with probability $(1 - p)/2$ each). -/
private noncomputable def optRandomCoord (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Option Bool) :=
  PMF.ofFintype
    (fun v =>
      match v with
      | none => ENNReal.ofReal p
      | some false => ENNReal.ofReal ((1 - p) / 2)
      | some true => ENNReal.ofReal ((1 - p) / 2))
    (by
      have hset : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
        ext x; rcases x with _ | (_ | _) <;> simp
      rw [hset]
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, Option.some.injEq,
        Bool.false_eq_true, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      have hhalf : 0 ≤ (1 - p) / 2 := by linarith
      rw [← ENNReal.ofReal_add hhalf hhalf, ← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

/-- **Lemma 5.1** (`lemma:hiding-to-fixing`, `v019a007.tex:1663-1670`, `1727-1801`):
for every $q$-hiding projection $\mu : \mathrm{PMF}\,(\mathrm{Projection}\,n\,m)$, there exists a
joint coupling $\gamma : \mathrm{PMF}\,(\mathrm{Projection}\,n\,m \times \mathrm{Projection}\,n\,m
\times \mathrm{Bool})$
of $(\boldsymbol{\pi}, \boldsymbol{\pi}', 1_{\mathcal{H}})$ such that:
1. the first marginal is $\mu$ (`γ.map Prod.fst = μ`),
2. the second marginal $\mu' := \gamma.\mathrm{map}\,(\text{fun } t \Rightarrow t.2.1)$ is a
   $(4 m^2 q)$-fixing projection,
3. $\Pr[\mathcal{H}] \ge 1/2$ (`1 / 2 ≤ probPMF γ {t | t.2.2 = true}`),
4. $\boldsymbol{\pi}' = \boldsymbol{\pi}$ whenever $\mathcal{H}$ holds (`t.2.2 = true`), and
5. $\mathcal{H}$ is independent of $\boldsymbol{\pi}$. -/
theorem lemma_hiding_to_fixing {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsHidingProjection q μ) :
    ∃ γ : PMF (Projection n m × Projection n m × Bool),
      γ.map Prod.fst = μ ∧
      IsFixingProjection (4 * (m : ℝ) ^ 2 * q) (γ.map fun t => t.2.1) ∧
      1 / 2 ≤ probPMF γ {t | t.2.2 = true} ∧
      (∀ t ∈ γ.support, t.2.2 = true → t.2.1 = t.1) ∧
      (∀ (π : Projection n m) (b : Bool),
        probPMF γ {t | t.1 = π ∧ t.2.2 = b} =
          (μ π).toReal * probPMF γ {t | t.2.2 = b}) := by
  classical
  obtain ⟨q₀, q₁, hpair, rfl⟩ := hμ
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · -- m = 0: Fin 0 is empty, so μ itself is (0, 0)-fixing!
    let γ : PMF (Projection n 0 × Projection n 0 × Bool) := μ.map fun π => (π, π, true)
    have hγ_apply : ∀ t : Projection n 0 × Projection n 0 × Bool,
        (γ t).toReal = if t.2.1 = t.1 ∧ t.2.2 = true then (μ t.1).toReal else 0 := by
      intro t
      dsimp only [γ]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t.1]
      · rcases t with ⟨t1, t2, t3⟩
        by_cases h : t2 = t1 ∧ t3 = true
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne : (t1, t2, t3) ≠ (t1, t1, true) := fun heq =>
            h ⟨(Prod.mk.inj (Prod.mk.inj heq).2).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
          simp [h, hne]
      · intro π' _ hne
        have hne' : t ≠ (π', π', true) := fun h => hne (congrArg Prod.fst h).symm
        simp [hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have h1R : probPMF γ {t | t.2.2 = true} = 1 := by
      rw [probPMF_eq_sum]
      trans ∑ t, (γ t).toReal
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [hγ_apply]
        by_cases h : t.2.2 = true
        · by_cases h2 : t.2.1 = t.1
          · simp [h, h2]
          · simp [h, h2]
        · simp [h]
      · exact sum_toReal_pmf γ
    refine ⟨γ, ?_, ?_, by linarith, ?_, ?_⟩
    · rw [PMF.map_comp]; exact PMF.map_id μ
    · have hmap2 : (γ.map fun t => t.2.1) = μ := by
        dsimp only [γ]; rw [PMF.map_comp]; exact PMF.map_id μ
      rw [hmap2]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      refine ⟨0, 0, ⟨le_rfl, le_rfl, fun π σ i => ?_⟩, by simp⟩
      have hemp : {π' : Projection n 0 | ∃ j : Fin 0, (π' i).var? = some j ∧
          π'.substVar j σ = π} = ∅ := by
        ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun j => j.elim0
      rw [hemp, probPMF_empty]
      positivity
    · intro t ht _
      rw [PMF.mem_support_map_iff] at ht
      obtain ⟨_, -, rfl⟩ := ht; rfl
    · intro π b
      cases b
      · have h0L : probPMF γ {t | t.1 = π ∧ t.2.2 = false} = 0 := by
          rw [probPMF_eq_sum]; refine Finset.sum_eq_zero fun t _ => ?_
          rw [hγ_apply]; by_cases h : t.1 = π ∧ t.2.2 = false <;> simp [h]
        have h0R : probPMF γ {t | t.2.2 = false} = 0 := by
          rw [probPMF_eq_sum]; refine Finset.sum_eq_zero fun t _ => ?_
          rw [hγ_apply]; by_cases h : t.2.2 = false <;> simp [h]
        rw [h0L, h0R, mul_zero]
      · have h1L : probPMF γ {t | t.1 = π ∧ t.2.2 = true} = (μ π).toReal := by
          rw [probPMF_eq_sum, Finset.sum_eq_single (π, π, true)]
          · simp [hγ_apply]
          · intro t _ hne
            rw [hγ_apply]
            by_cases h : t.1 = π ∧ t.2.2 = true
            · have h2 : t.2.1 ≠ t.1 := fun heq => hne (by
                rcases t with ⟨t1, t2, t3⟩
                rcases h with ⟨rfl, rfl⟩
                dsimp only at heq
                rw [heq])
              simp [h2]
            · simp [h]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [h1L, h1R, mul_one]
  · -- m ≥ 1: compose with (1 - 1/(2m))-random Option restriction ρ_pmf!
    have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    let p : ℝ := 1 - 1 / (2 * (m : ℝ))
    have hp0 : 0 ≤ p := by
      dsimp only [p]
      have : 1 / (2 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      have : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
      linarith
    let coordPMF := optRandomCoord p hp0 hp1
    let ρ_pmf : PMF (Fin m → Option Bool) := prodFinPMF fun _ => coordPMF
    let isId (ρ : Fin m → Option Bool) : Bool := decide (∀ j : Fin m, ρ j = none)
    let joint : PMF (Projection n m × (Fin m → Option Bool)) :=
      μ.bind fun π => ρ_pmf.map fun ρ => (π, ρ)
    let γ : PMF (Projection n m × Projection n m × Bool) :=
      joint.map fun ⟨π, ρ⟩ => (π, applyOptRestr ρ π, isId ρ)
    have hcoord_toReal : ∀ v : Option Bool,
        (coordPMF v).toReal =
          match v with
          | none => p
          | some _ => 1 / (4 * (m : ℝ)) := by
      intro v
      have h1mp : (1 - p) / 2 = 1 / (4 * (m : ℝ)) := by
        dsimp only [p]; ring
      rcases v with _ | (_ | _) <;>
        simp [coordPMF, optRandomCoord, PMF.ofFintype_apply, h1mp, ENNReal.toReal_ofReal, hp0]
    have hρ_toReal : ∀ ρ : Fin m → Option Bool,
        (ρ_pmf ρ).toReal = ∏ k : Fin m, (coordPMF (ρ k)).toReal := by
      intro ρ
      change (prodFinPMF _ ρ).toReal = _
      rw [prodFinPMF_apply, ENNReal.toReal_prod]
    have hjoint_toReal : ∀ (π : Projection n m) (ρ : Fin m → Option Bool),
        (joint (π, ρ)).toReal = (μ π).toReal * (ρ_pmf ρ).toReal := by
      intro π ρ
      change ((μ.bind fun π' => ρ_pmf.map fun ρ' => (π', ρ')) (π, ρ)).toReal = _
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single π]
      · have hmap : (ρ_pmf.map fun ρ' => (π, ρ')) (π, ρ) = ρ_pmf ρ := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ρ]
          · simp
          · intro ρ' _ hne; simp [Ne.symm hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hmap, ENNReal.toReal_mul]
      · intro π' _ hne
        have hmap0 : (ρ_pmf.map fun ρ' => (π', ρ')) (π, ρ) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro _
          simp [Ne.symm hne]
        rw [hmap0, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hjoint_factor : ∀ Q : Projection n m → (Fin m → Option Bool) → Prop,
        probPMF joint {w | Q w.1 w.2} =
          ∑ π : Projection n m, (μ π).toReal * probPMF ρ_pmf {ρ | Q π ρ} := by
      intro Q
      rw [probPMF_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [probPMF_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [hjoint_toReal]
      by_cases hQ : Q π ρ <;> simp [hQ]
    have hprob_γ : ∀ Q : Projection n m × Projection n m × Bool → Prop,
        probPMF γ {t | Q t} = probPMF joint {w | Q (w.1, applyOptRestr w.2 w.1, isId w.2)} :=
      fun Q => probPMF_map_eq joint (fun w => (w.1, applyOptRestr w.2 w.1, isId w.2)) {t | Q t}
    refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. First marginal γ.map Prod.fst = μ
      dsimp only [γ, joint]
      rw [PMF.map_comp, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      have hconst : ∀ π : Projection n m, (ρ_pmf.map fun _ => π) = PMF.pure π := fun π => by
        ext π'
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases h : π' = π
        · subst h
          simp only [↓reduceIte]
          exact ρ_pmf.tsum_coe
        · simp [h]
      simp_rw [hconst]
      exact PMF.bind_pure μ
    · -- 2. Second marginal μ' := γ.map (·.2.1) is (4 * m^2 * q₀, 4 * m^2 * q₁)-fixing
      let μ' := γ.map fun t => t.2.1
      have hμ'_eq : μ' = joint.map fun w => applyOptRestr w.2 w.1 := by
        dsimp only [μ', γ]; rw [PMF.map_comp]; rfl
      have hpair_fix : IsPairFixingProjection (4 * (m : ℝ) ^ 2 * q₀) (4 * (m : ℝ) ^ 2 * q₁) μ' := by
        refine ⟨by have := hpair.1; positivity, by have := hpair.2.1; positivity, fun π' σ i => ?_⟩
        have hprob_μ' : ∀ S : Set (Projection n m),
            probPMF μ' S = probPMF joint {w | applyOptRestr w.2 w.1 ∈ S} :=
          fun S => hμ'_eq ▸ probPMF_map_eq joint (fun w => applyOptRestr w.2 w.1) S
        rw [hprob_μ', ← probPMF_singleton μ' π', hprob_μ']
        have hlhs_sum : probPMF joint {w | ∃ j : Fin m,
            ((applyOptRestr w.2 w.1) i).var? = some j ∧
            (applyOptRestr w.2 w.1).substVar j σ = π'} ≤
            ∑ j : Fin m, probPMF joint {w |
              ((applyOptRestr w.2 w.1) i).var? = some j ∧
              (applyOptRestr w.2 w.1).substVar j σ = π'} := by
          have hun : {w : Projection n m × (Fin m → Option Bool) | ∃ j : Fin m,
              ((applyOptRestr w.2 w.1) i).var? = some j ∧
              (applyOptRestr w.2 w.1).substVar j σ = π'} =
              ⋃ j ∈ (Finset.univ : Finset (Fin m)),
                {w | ((applyOptRestr w.2 w.1) i).var? = some j ∧
                  (applyOptRestr w.2 w.1).substVar j σ = π'} := by
            ext w; simp
          rw [hun]
          exact probPMF_biUnion_le joint Finset.univ _
        -- Per-j inequality (eq:shrinkage-hiding-goal, v019a007.tex:1769)
        have hper_j : ∀ j : Fin m,
            probPMF joint {w |
              ((applyOptRestr w.2 w.1) i).var? = some j ∧
              (applyOptRestr w.2 w.1).substVar j σ = π'} ≤
            4 * (m : ℝ) * (if σ then q₁ else q₀) *
              probPMF joint {w | applyOptRestr w.2 w.1 = π'} := by
          intro j
          let eraseJ (ρ : Fin m → Option Bool) : Fin m → Option Bool :=
            Function.update ρ j (some false)
          -- Step A (eq:shrinkage-hiding-auxiliary-goal, L1782):
          -- LHS ≤ q_σ * Pr[applyOptRestr (eraseJ ρ) (π.substVar j σ) = π']
          have hsub_aux : {w : Projection n m × (Fin m → Option Bool) |
              ((applyOptRestr w.2 w.1) i).var? = some j ∧
              (applyOptRestr w.2 w.1).substVar j σ = π'} ⊆
              {w | (w.1 i).var? = some j ∧
                w.1.substVar j σ ∈ {π₀ | applyOptRestr (eraseJ w.2) π₀ = π'}} := by
            rintro ⟨π, ρ⟩ ⟨hvar, hsub⟩
            obtain ⟨hπvar, hρnone⟩ := (applyOptRestr_var?_eq_some ρ π i j).mp hvar
            rw [applyOptRestr_substVar_of_none π hρnone σ (some false)] at hsub
            exact ⟨hπvar, hsub⟩
          have haux := (probPMF_mono joint hsub_aux).trans
            (claim_generalized_hiding_mul hpair ρ_pmf
              (fun ρ => {π₀ | applyOptRestr (eraseJ ρ) π₀ = π'}) σ i j)
          -- Step B (L1776): Pr[applyOptRestr (eraseJ ρ) (π.substVar j σ) = π'] ≤
          -- 4 * m * Pr[applyOptRestr ρ π = π'] because ρ j = some σ has independent prob 1/(4m)!
          have hstepB : probPMF joint {w | applyOptRestr (eraseJ w.2) (w.1.substVar j σ) = π'} ≤
              4 * (m : ℝ) * probPMF joint {w | applyOptRestr w.2 w.1 = π'} := by
            rw [hjoint_factor (fun π ρ => applyOptRestr (eraseJ ρ) (π.substVar j σ) = π'),
              hjoint_factor (fun π ρ => applyOptRestr ρ π = π'), Finset.mul_sum]
            refine Finset.sum_le_sum fun π _ => ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hrel_ρ : ∀ ρ : Fin m → Option Bool,
                (ρ_pmf ρ).toReal =
                  (coordPMF (ρ j)).toReal * (4 * (m : ℝ) *
                    (ρ_pmf (Function.update ρ j (some σ))).toReal) := by
              intro ρ
              rw [hρ_toReal ρ, hρ_toReal (Function.update ρ j (some σ)),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              have herase : ∏ x ∈ Finset.univ.erase j,
                  (coordPMF (Function.update ρ j (some σ) x)).toReal =
                  ∏ x ∈ Finset.univ.erase j, (coordPMF (ρ x)).toReal :=
                Finset.prod_congr rfl fun x hx => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
              rw [herase, Function.update_self, hcoord_toReal (some σ)]
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              field_simp [hm0]
            -- Group sum over v : Option Bool by fixing ρ' with ρ' j = some σ and setting ρ = update
            -- ρ' j v!
            let S_σ := Finset.univ.filter fun ρ' : Fin m → Option Bool =>
              ρ' j = some σ ∧ applyOptRestr ρ' π = π'
            have hbij_sum :
                probPMF ρ_pmf {ρ | applyOptRestr (eraseJ ρ) (π.substVar j σ) = π'} =
                ∑ ρ' ∈ S_σ, ∑ v : Option Bool,
                  (coordPMF v).toReal * (4 * (m : ℝ) * (ρ_pmf ρ').toReal) := by
              have hlhs_eq :
                  probPMF ρ_pmf {ρ | applyOptRestr (eraseJ ρ) (π.substVar j σ) = π'} =
                  ∑ ρ : Fin m → Option Bool,
                    if applyOptRestr (eraseJ ρ) (π.substVar j σ) = π' then (ρ_pmf ρ).toReal
                    else 0 := by
                rw [probPMF_eq_sum]
                refine Finset.sum_congr rfl fun ρ _ => ?_
                by_cases hc : applyOptRestr (eraseJ ρ) (π.substVar j σ) = π' <;> simp [hc]
              rw [hlhs_eq]
              have hlhs_split : ∑ ρ : Fin m → Option Bool,
                  (if applyOptRestr (eraseJ ρ) (π.substVar j σ) = π' then (ρ_pmf ρ).toReal else 0) =
                  ∑ ρ' : Fin m → Option Bool,
                    if ρ' j = some σ then
                      ∑ v : Option Bool,
                        if applyOptRestr (eraseJ (Function.update ρ' j v)) (π.substVar j σ) = π'
                        then (ρ_pmf (Function.update ρ' j v)).toReal else 0
                    else 0 := by
                let F (ρ : Fin m → Option Bool) : ℝ :=
                  if applyOptRestr (eraseJ ρ) (π.substVar j σ) = π' then (ρ_pmf ρ).toReal else 0
                change ∑ ρ, F ρ = ∑ ρ', if ρ' j = some σ then ∑ v, F (Function.update ρ' j v) else 0
                trans ∑ ρ : Fin m → Option Bool, ∑ ρ' : Fin m → Option Bool, ∑ v : Option Bool,
                    if ρ' j = some σ ∧ Function.update ρ' j v = ρ then F ρ else 0
                · refine Finset.sum_congr rfl fun ρ _ => ?_
                  rw [Finset.sum_eq_single (Function.update ρ j (some σ))]
                  · rw [Finset.sum_eq_single (ρ j)]
                    · have hself : Function.update (Function.update ρ j (some σ)) j (ρ j) = ρ := by
                        funext k
                        by_cases hkj : k = j
                        · subst k; simp
                        · simp [Function.update_of_ne hkj]
                      simp [hself]
                    · intro v _ hv
                      simp [hv]
                    · intro h; exact False.elim (h (Finset.mem_univ _))
                  · intro ρ' _ hne
                    refine Finset.sum_eq_zero fun v _ => ?_
                    have hbad : ¬ (ρ' j = some σ ∧ Function.update ρ' j v = ρ) := by
                      rintro ⟨hρ'j, hupd⟩
                      apply hne
                      funext k
                      by_cases hkj : k = j
                      · subst k; simp [hρ'j]
                      · rw [Function.update_of_ne hkj, ← hupd, Function.update_of_ne hkj]
                    simp [hbad]
                  · intro h; exact False.elim (h (Finset.mem_univ _))
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun ρ' _ => ?_
                  by_cases hρ'j : ρ' j = some σ
                  · simp only [hρ'j, true_and, ↓reduceIte]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    rw [Finset.sum_eq_single (Function.update ρ' j v)]
                    · simp
                    · intro ρ _ hne; simp [hne.symm]
                    · intro h; exact False.elim (h (Finset.mem_univ _))
                  · simp [hρ'j]
              rw [hlhs_split, Finset.sum_filter]
              refine Finset.sum_congr rfl fun ρ' _ => ?_
              by_cases hρ'j : ρ' j = some σ
              · have hupd : Function.update ρ' j (some σ) = ρ' := by
                  funext k; by_cases hkj : k = j
                  · subst k; simp [hρ'j]
                  · simp [Function.update_of_ne hkj]
                have heq_cond : ∀ v : Option Bool,
                    (applyOptRestr (eraseJ (Function.update ρ' j v)) (π.substVar j σ) = π') ↔
                      applyOptRestr ρ' π = π' := by
                  intro v
                  have her : eraseJ (Function.update ρ' j v) = eraseJ ρ' := by
                    funext k; simp [eraseJ]
                  rw [her, ← applyOptRestr_update_some ρ' π j σ (some false), hupd]
                by_cases hap : applyOptRestr ρ' π = π'
                · simp only [hρ'j, hap, and_self, ↓reduceIte]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [ite_eq_left ((heq_cond v).mpr hap), hrel_ρ (Function.update ρ' j v)]
                  simp [hupd]
                · simp only [hρ'j, hap, and_false, ↓reduceIte]
                  refine Finset.sum_eq_zero fun v _ => ?_
                  rw [ite_eq_right (mt (heq_cond v).mp hap)]
              · simp [hρ'j]
            rw [hbij_sum]
            have hsum_v : ∀ ρ' : Fin m → Option Bool,
                ∑ v : Option Bool, (coordPMF v).toReal * (4 * (m : ℝ) * (ρ_pmf ρ').toReal) =
                  4 * (m : ℝ) * (ρ_pmf ρ').toReal := by
              intro ρ'
              rw [← Finset.sum_mul, sum_toReal_pmf coordPMF, one_mul]
            simp_rw [hsum_v]
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.sum_filter, probPMF_eq_sum]
            refine Finset.sum_le_sum fun ρ' _ => ?_
            by_cases hap : applyOptRestr ρ' π = π'
            · by_cases h2 : ρ' j = some σ <;> simp [hap, h2, ENNReal.toReal_nonneg]
            · simp [hap]
          have hq_nn : 0 ≤ (if σ then q₁ else q₀) := by cases σ <;> simp [hpair.1, hpair.2.1]
          calc probPMF joint {w |
                ((applyOptRestr w.2 w.1) i).var? = some j ∧
                (applyOptRestr w.2 w.1).substVar j σ = π'}
              ≤ (if σ then q₁ else q₀) *
                  probPMF joint {w | applyOptRestr (eraseJ w.2) (w.1.substVar j σ) = π'} := haux
            _ ≤ (if σ then q₁ else q₀) *
                  (4 * (m : ℝ) * probPMF joint {w | applyOptRestr w.2 w.1 = π'}) :=
                mul_le_mul_of_nonneg_left hstepB hq_nn
            _ = 4 * (m : ℝ) * (if σ then q₁ else q₀) *
                  probPMF joint {w | applyOptRestr w.2 w.1 = π'} := by ring
        calc probPMF joint {w | ∃ j : Fin m,
              ((applyOptRestr w.2 w.1) i).var? = some j ∧
              (applyOptRestr w.2 w.1).substVar j σ = π'}
            ≤ ∑ _j : Fin m,
                4 * (m : ℝ) * (if σ then q₁ else q₀) *
                  probPMF joint {w | applyOptRestr w.2 w.1 = π'} :=
              hlhs_sum.trans (Finset.sum_le_sum fun j _ => hper_j j)
          _ = (m : ℝ) * (4 * (m : ℝ) * (if σ then q₁ else q₀) *
                probPMF joint {w | applyOptRestr w.2 w.1 = π'}) := by
              simp
          _ = (if σ then 4 * (m : ℝ) ^ 2 * q₁ else 4 * (m : ℝ) ^ 2 * q₀) *
                probPMF joint {w | applyOptRestr w.2 w.1 = π'} := by
              cases σ <;> simp <;> ring
      exact ⟨_, _, hpair_fix, by
        have h4m : 0 ≤ 4 * (m : ℝ) ^ 2 := by positivity
        calc 4 * (m : ℝ) ^ 2 * Real.sqrt (q₀ * q₁)
            = Real.sqrt ((4 * (m : ℝ) ^ 2) ^ 2) * Real.sqrt (q₀ * q₁) := by
              rw [Real.sqrt_sq h4m]
          _ = Real.sqrt ((4 * (m : ℝ) ^ 2) ^ 2 * (q₀ * q₁)) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (4 * (m : ℝ) ^ 2 * q₀ * (4 * (m : ℝ) ^ 2 * q₁)) := by
              congr 1; ring⟩
    · -- 3. Pr[isId ρ = true] = p ^ m ≥ 1 / 2
      rw [hprob_γ]
      have hprob_id : probPMF joint {w | isId w.2 = true} = p ^ m := by
        rw [hjoint_factor (fun _ ρ => isId ρ = true), ← Finset.sum_mul, sum_toReal_pmf μ, one_mul]
        let ρ_id : Fin m → Option Bool := fun _ => none
        rw [probPMF_eq_sum, Finset.sum_eq_single ρ_id]
        · have hid : isId ρ_id = true := by simp [isId, ρ_id]
          simp [hid, hρ_toReal, ρ_id, hcoord_toReal]
        · intro ρ _ hne
          have hnid : isId ρ ≠ true := by
            intro hid
            simp only [isId, decide_eq_true_eq] at hid
            exact hne (funext hid)
          simp [hnid]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hprob_id]
      let d : ℝ := 1 / (2 * (m : ℝ))
      have hd0 : 0 ≤ d := by positivity
      have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hbern : ∀ k : ℕ, 1 - (k : ℝ) * d ≤ (1 - d) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc 1 - ((k + 1 : ℕ) : ℝ) * d
              ≤ (1 - (k : ℝ) * d) * (1 - d) := by
                push_cast
                nlinarith [show 0 ≤ (k : ℝ) * d ^ 2 by positivity]
            _ ≤ (1 - d) ^ k * (1 - d) := mul_le_mul_of_nonneg_right ih (by linarith)
            _ = (1 - d) ^ (k + 1) := (pow_succ _ _).symm
      have hbm := hbern m
      have h1 : 1 - (m : ℝ) * d = 1 / 2 := by
        dsimp only [d]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm0]; ring
      have h2 : 1 - d = p := rfl
      linarith
    · -- 4. On H (isId ρ = true), applyOptRestr ρ π = π
      intro t ht hid_true
      dsimp only [γ] at ht
      rw [PMF.mem_support_map_iff] at ht
      obtain ⟨⟨π, ρ⟩, -, rfl⟩ := ht
      simp only [isId, decide_eq_true_eq] at hid_true
      funext i
      rcases hπi : π i with b | ⟨j, neg⟩ <;> simp [applyOptRestr, hid_true, hπi]
    · -- 5. Independence of H and π
      intro π₀ b
      rw [hprob_γ, hprob_γ]
      have hlhs : probPMF joint {w | w.1 = π₀ ∧ isId w.2 = b} =
          (μ π₀).toReal * probPMF ρ_pmf {ρ | isId ρ = b} := by
        rw [probPMF_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single π₀]
        · rw [probPMF_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [hjoint_toReal]
          by_cases hb : isId ρ = b <;> simp [hb]
        · intro π' _ hne
          refine Finset.sum_eq_zero fun ρ _ => ?_
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hrhs : probPMF joint {w | isId w.2 = b} = probPMF ρ_pmf {ρ | isId ρ = b} := by
        rw [hjoint_factor (fun _ ρ => isId ρ = b), ← Finset.sum_mul, sum_toReal_pmf μ, one_mul]
      rw [hlhs, hrhs]

/-- Expectation transfer through Lemma 5.1 coupling (`v019a007.tex:1688-1690`): for any
non-negative function $g$,
$\mathbb{E}_{\boldsymbol{\pi}}[g(\boldsymbol{\pi})] \le
  2 \cdot \mathbb{E}_{\boldsymbol{\pi}'}[g(\boldsymbol{\pi}')]$. -/
private theorem expectPMF_le_two_mul_of_hiding_coupling {n m : ℕ}
    {μ : PMF (Projection n m)}
    {γ : PMF (Projection n m × Projection n m × Bool)}
    (_h1 : γ.map Prod.fst = μ)
    (hH_prob : 1 / 2 ≤ probPMF γ {t | t.2.2 = true})
    (hH_eq : ∀ t ∈ γ.support, t.2.2 = true → t.2.1 = t.1)
    (hindep : ∀ (π : Projection n m) (b : Bool),
      probPMF γ {t | t.1 = π ∧ t.2.2 = b} = (μ π).toReal * probPMF γ {t | t.2.2 = b})
    {g : Projection n m → ℝ} (hg : ∀ π, 0 ≤ g π) :
    expectPMF μ g ≤ 2 * expectPMF (γ.map fun t => t.2.1) g := by
  classical
  -- Express expectPMF (γ.map (·.2.1)) g as expectPMF γ (fun t => g t.2.1)
  have hexp_map : expectPMF (γ.map fun t => t.2.1) g = expectPMF γ (fun t => g t.2.1) := by
    rw [expectPMF_eq_sum, expectPMF_eq_sum]
    have hmv : ∀ x, ((γ.map fun t => t.2.1) x).toReal =
        ∑ t, if t.2.1 = x then (γ t).toReal else 0 := by
      intro x
      rw [PMF.map_apply, tsum_fintype]
      rw [ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : t.2.1 = x
      · simp [h]
      · have h' : x ≠ t.2.1 := fun heq => h heq.symm
        simp [h, h']
    simp_rw [hmv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t.2.1]
    · simp
    · intro x _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hexp_map]
  -- Lower-bound expectPMF γ (fun t => g t.2.1) by restricting to t.2.2 = true!
  have hge_H : probPMF γ {t | t.2.2 = true} * expectPMF μ g ≤
      expectPMF γ (fun t => g t.2.1) := by
    have h1 : probPMF γ {t | t.2.2 = true} * expectPMF μ g =
        ∑ π : Projection n m, probPMF γ {t | t.1 = π ∧ t.2.2 = true} * g π := by
      rw [expectPMF_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [hindep π true]
      ring
    have h2 : ∑ π : Projection n m, probPMF γ {t | t.1 = π ∧ t.2.2 = true} * g π =
        ∑ t : Projection n m × Projection n m × Bool,
          if t.2.2 = true then (γ t).toReal * g t.1 else 0 := by
      simp_rw [probPMF_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.1]
      · by_cases ht : t.2.2 = true <;> simp [ht]
      · intro π _ hne; simp [hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1, h2, expectPMF_eq_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ht : t.2.2 = true
    · rw [ite_eq_left ht]
      by_cases hsupp : t ∈ γ.support
      · rw [hH_eq t hsupp ht]
      · have h0 : γ t = 0 := not_not.mp hsupp
        simp [h0]
    · rw [ite_eq_right ht]
      exact mul_nonneg ENNReal.toReal_nonneg (hg _)
  have hexp_nn : 0 ≤ expectPMF μ g := expectPMF_nonneg μ hg
  nlinarith

/-- **Theorem 3.12** (`thm:shrinkage-hiding`, `v019a007.tex:822-828`, `1676-1700`):
for every De Morgan formula $\phi$ of leaf size $s$ and binary-gate depth $d$, and every $q$-hiding
projection $\boldsymbol{\pi}$ into $m$ variables,
$\mathbb{E}[L(\phi|_{\boldsymbol{\pi}})] \le 96 \cdot (m^4 \cdot q^2 \cdot d^2 \cdot s +
  m^2 \cdot q \cdot \sqrt{s})$. -/
theorem thm_shrinkage_hiding {n m : ℕ} (F : DeMorganFormula n) {s d : ℕ}
    (hs : F.leafSize = s) (hd : F.depthWith binaryCost = d) {q : ℝ}
    {μ : PMF (Projection n m)} (hμ : IsHidingProjection q μ) :
    expectPMF μ (fun π => (formulaComplexity (projFun (F.eval interpretation) π) : ℝ)) ≤
      96 * ((m : ℝ) ^ 4 * q ^ 2 * (d : ℝ) ^ 2 * s + (m : ℝ) ^ 2 * q * Real.sqrt s) := by
  have hq0 : 0 ≤ q := hμ.nonneg
  obtain ⟨γ, hfst, hfix', hH_prob, hH_eq, hindep⟩ := lemma_hiding_to_fixing hμ
  have h2 := expectPMF_le_two_mul_of_hiding_coupling hfst hH_prob hH_eq hindep
    (g := fun π => (formulaComplexity (projFun (F.eval interpretation) π) : ℝ))
    (fun _ => Nat.cast_nonneg _)
  have h36 := thm_shrinkage_fixing F hs hd hfix'
  calc expectPMF μ (fun π => (formulaComplexity (projFun (F.eval interpretation) π) : ℝ))
      ≤ 2 * (3 * ((4 * (m : ℝ) ^ 2 * q) ^ 2 * (d : ℝ) ^ 2 * s +
          (4 * (m : ℝ) ^ 2 * q) * Real.sqrt s)) := by linarith
    _ = 96 * ((m : ℝ) ^ 4 * q ^ 2 * (d : ℝ) ^ 2 * s) +
          24 * ((m : ℝ) ^ 2 * q * Real.sqrt s) := by ring
    _ ≤ 96 * ((m : ℝ) ^ 4 * q ^ 2 * (d : ℝ) ^ 2 * s +
          (m : ℝ) ^ 2 * q * Real.sqrt s) := by
        have : 0 ≤ (m : ℝ) ^ 2 * q * Real.sqrt s := by positivity
        linarith

/-- **Corollary 3.13** (`cor:shrinkage-without-depth-hiding`, `v019a007.tex:833-840`):
for every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ with formula complexity $s = L(f)$ and
every $q$-hiding projection $\boldsymbol{\pi}$ into $m$ variables,
$\mathbb{E}[L(f|_{\boldsymbol{\pi}})] \le 32 \cdot (m^4 q^2 s^{1 + \varepsilon_{21}(s)} +
  m^2 q s^{1/2 + \varepsilon_{21}(s)})$. -/
theorem cor_shrinkage_without_depth_hiding {n m : ℕ} (f : BoolFun n) {s : ℕ}
    (hs : formulaComplexity f = s) {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsHidingProjection q μ) :
    expectPMF μ (fun π => (formulaComplexity (projFun f π) : ℝ)) ≤
      32 * ((m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) +
        (m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s)) := by
  have hq0 : 0 ≤ q := hμ.nonneg
  obtain ⟨γ, hfst, hfix', hH_prob, hH_eq, hindep⟩ := lemma_hiding_to_fixing hμ
  have h2 := expectPMF_le_two_mul_of_hiding_coupling hfst hH_prob hH_eq hindep
    (g := fun π => (formulaComplexity (projFun f π) : ℝ))
    (fun _ => Nat.cast_nonneg _)
  have h38 := cor_shrinkage_without_depth_fixing f hs hfix'
  calc expectPMF μ (fun π => (formulaComplexity (projFun f π) : ℝ))
      ≤ 2 * ((4 * (m : ℝ) ^ 2 * q) ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) +
          (4 * (m : ℝ) ^ 2 * q) * (s : ℝ) ^ (1 / 2 + balanceExp 21 s)) := by linarith
    _ = 32 * ((m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s)) +
          8 * ((m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s)) := by ring
    _ ≤ 32 * ((m : ℝ) ^ 4 * q ^ 2 * (s : ℝ) ^ (1 + balanceExp 21 s) +
          (m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s)) := by
        have : 0 ≤ (m : ℝ) ^ 2 * q * (s : ℝ) ^ (1 / 2 + balanceExp 21 s) := by positivity
        linarith

/-! ## Section 6: Joining Projections (`lemma:concat-fixing`, `lemma:concat-hiding`) -/

private theorem join_injective {n_a m_a n_b m_b : ℕ} :
    ∀ {α₁ α₂ : Projection n_a m_a} {β₁ β₂ : Projection n_b m_b},
      α₁.join β₁ = α₂.join β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  intro α₁ α₂ β₁ β₂
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun ⟨rfl, rfl⟩ => rfl⟩
  · have hi := congrFun h (Fin.castAdd n_b i)
    simp only [Projection.join_castAdd] at hi
    rcases h1 : α₁ i with b₁ | ⟨j₁, neg₁⟩ <;> rcases h2 : α₂ i with b₂ | ⟨j₂, neg₂⟩
    · simpa [h1, h2] using hi
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · simp only [h1, h2, ProjVal.lit.injEq] at hi
      exact congrArg₂ ProjVal.lit (Fin.castAdd_injective _ _ hi.1) hi.2
  · have hi := congrFun h (Fin.natAdd n_a i)
    simp only [Projection.join_natAdd] at hi
    rcases h1 : β₁ i with b₁ | ⟨j₁, neg₁⟩ <;> rcases h2 : β₂ i with b₂ | ⟨j₂, neg₂⟩
    · simpa [h1, h2] using hi
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · simp only [h1, h2, ProjVal.lit.injEq] at hi
      exact congrArg₂ ProjVal.lit (Fin.natAdd_injective _ _ hi.1) hi.2

private theorem join_substVar_castAdd {n_a m_a n_b m_b : ℕ}
    (α : Projection n_a m_a) (β : Projection n_b m_b) (j : Fin m_a) (σ : Bool) :
    (α.join β).substVar (Fin.castAdd m_b j) σ = (α.substVar j σ).join β := by
  funext u
  refine Fin.addCases (fun i => ?_) (fun i => ?_) u
  · simp only [Projection.substVar_apply, Projection.join_castAdd]
    rcases α i with b | ⟨k, neg⟩
    · rfl
    · by_cases hkj : k = j
      · subst hkj; simp
      · have hne : Fin.castAdd m_b k ≠ Fin.castAdd m_b j :=
          fun h => hkj (Fin.castAdd_injective _ _ h)
        simp [ProjVal.substVar_lit, hkj, hne]
  · simp only [Projection.substVar_apply, Projection.join_natAdd]
    rcases β i with b | ⟨k, neg⟩
    · rfl
    · simp [ProjVal.substVar_lit, (Fin.castAdd_ne_natAdd j k).symm]

private theorem join_substVar_natAdd {n_a m_a n_b m_b : ℕ}
    (α : Projection n_a m_a) (β : Projection n_b m_b) (j : Fin m_b) (σ : Bool) :
    (α.join β).substVar (Fin.natAdd m_a j) σ = α.join (β.substVar j σ) := by
  funext u
  refine Fin.addCases (fun i => ?_) (fun i => ?_) u
  · simp only [Projection.substVar_apply, Projection.join_castAdd]
    rcases α i with b | ⟨k, neg⟩
    · rfl
    · simp [ProjVal.substVar_lit, Fin.castAdd_ne_natAdd k j]
  · simp only [Projection.substVar_apply, Projection.join_natAdd]
    rcases β i with b | ⟨k, neg⟩
    · rfl
    · by_cases hkj : k = j
      · subst hkj; simp
      · have hne : Fin.natAdd m_a k ≠ Fin.natAdd m_a j :=
          fun h => hkj (Fin.natAdd_injective _ _ h)
        simp [ProjVal.substVar_lit, hkj, hne]

private theorem probPMF_joinProjPMF {n_a m_a n_b m_b : ℕ}
    (μ_a : PMF (Projection n_a m_a)) (μ_b : PMF (Projection n_b m_b))
    (S : Set (Projection (n_a + n_b) (m_a + m_b))) [DecidablePred (· ∈ S)] :
    probPMF (joinProjPMF μ_a μ_b) S =
      ∑ α : Projection n_a m_a, ∑ β : Projection n_b m_b,
        if α.join β ∈ S then (μ_a α).toReal * (μ_b β).toReal else 0 := by
  classical
  have htoReal : ∀ γ : Projection (n_a + n_b) (m_a + m_b),
      (joinProjPMF μ_a μ_b γ).toReal =
        ∑ α, ∑ β, if α.join β = γ then (μ_a α).toReal * (μ_b β).toReal else 0 := by
    intro γ
    change ((μ_a.bind fun α => μ_b.map fun β => α.join β) γ).toReal = _
    rw [PMF.bind_apply, tsum_fintype]
    have hnt_a : ∀ α ∈ (Finset.univ : Finset (Projection n_a m_a)),
        μ_a α * (μ_b.map fun β => α.join β) γ ≠ ⊤ :=
      fun α _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_sum hnt_a]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top],
          Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : α.join β = γ
    · simp [h]
    · have h' : γ ≠ α.join β := fun heq => h heq.symm
      simp [h, h']
  rw [probPMF_eq_sum]
  simp_rw [htoReal]
  trans ∑ γ, ∑ α, ∑ β, if γ ∈ S ∧ α.join β = γ then (μ_a α).toReal * (μ_b β).toReal else 0
  · refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hS : γ ∈ S <;> simp [hS]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (α.join β)]
    · simp
    · intro γ _ hne; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Lemma 6.2** (`lemma:concat-fixing`, `v019a007.tex:1830-1862`):
if $\boldsymbol{\alpha}$ and $\boldsymbol{\beta}$ are independent $(q_0, q_1)$-fixing projections,
then $\boldsymbol{\alpha} \uplus \boldsymbol{\beta}$ is $(q_0, q_1)$-fixing. -/
theorem lemma_concat_fixing {n_a m_a n_b m_b : ℕ} {q₀ q₁ : ℝ}
    {μ_a : PMF (Projection n_a m_a)} {μ_b : PMF (Projection n_b m_b)}
    (ha : IsPairFixingProjection q₀ q₁ μ_a) (hb : IsPairFixingProjection q₀ q₁ μ_b) :
    IsPairFixingProjection q₀ q₁ (joinProjPMF μ_a μ_b) := by
  classical
  refine ⟨ha.1, ha.2.1, fun γ σ u => ?_⟩
  rw [← probPMF_singleton (joinProjPMF μ_a μ_b) γ]
  by_cases hex : ∃ (α₀ : Projection n_a m_a) (β₀ : Projection n_b m_b), α₀.join β₀ = γ
  · obtain ⟨α₀, β₀, rfl⟩ := hex
    have hrhs : probPMF (joinProjPMF μ_a μ_b) {α₀.join β₀} =
        (μ_a α₀).toReal * (μ_b β₀).toReal := by
      rw [probPMF_joinProjPMF, Finset.sum_eq_single α₀]
      · rw [Finset.sum_eq_single β₀]
        · simp
        · intro β _ hne; simp [join_injective, hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro α _ hne
        refine Finset.sum_eq_zero fun β _ => ?_
        simp [join_injective, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hrhs]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · -- Left input Fin.castAdd n_b i
      have hlhs : probPMF (joinProjPMF μ_a μ_b)
          {γ' | ∃ v, (γ' (Fin.castAdd n_b i)).var? = some v ∧
            γ'.substVar v σ = α₀.join β₀} =
          probPMF μ_a {α | ∃ j, (α i).var? = some j ∧ α.substVar j σ = α₀} *
            (μ_b β₀).toReal := by
        have hcond : ∀ (α : Projection n_a m_a) (β : Projection n_b m_b),
            (∃ v, ((α.join β) (Fin.castAdd n_b i)).var? = some v ∧
              (α.join β).substVar v σ = α₀.join β₀) ↔
            (∃ j, (α i).var? = some j ∧ α.substVar j σ = α₀) ∧ β = β₀ := by
          intro α β
          constructor
          · rintro ⟨v, hvar, hsub⟩
            simp only [Projection.join_castAdd] at hvar
            rcases hαi : α i with c | ⟨j, neg⟩
            · simp [hαi] at hvar
            · simp only [hαi, ProjVal.var?_lit, Option.some.injEq] at hvar
              subst hvar
              rw [join_substVar_castAdd, join_injective] at hsub
              exact ⟨⟨j, rfl, hsub.1⟩, hsub.2⟩
          · rintro ⟨⟨j, hvar, hsub⟩, rfl⟩
            refine ⟨Fin.castAdd m_b j, ?_, ?_⟩
            · simp only [Projection.join_castAdd]
              rcases hαi : α i with c | ⟨k, neg⟩
              · simp [hαi] at hvar
              · simp only [hαi, ProjVal.var?_lit, Option.some.injEq] at hvar
                simp [hvar]
            · rw [join_substVar_castAdd, hsub]
        rw [probPMF_joinProjPMF, probPMF_eq_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single β₀]
        · by_cases hx : ∃ j, (α i).var? = some j ∧ α.substVar j σ = α₀
          · have hm : α.join β₀ ∈ {γ' | ∃ v, (γ' (Fin.castAdd n_b i)).var? = some v ∧
                γ'.substVar v σ = α₀.join β₀} := (hcond α β₀).mpr ⟨hx, rfl⟩
            simp [hm, hx]
          · have hm : α.join β₀ ∉ {γ' | ∃ v, (γ' (Fin.castAdd n_b i)).var? = some v ∧
                γ'.substVar v σ = α₀.join β₀} := fun h => hx ((hcond α β₀).mp h).1
            simp [hm, hx]
        · intro β _ hne
          have hm : α.join β ∉ {γ' | ∃ v, (γ' (Fin.castAdd n_b i)).var? = some v ∧
              γ'.substVar v σ = α₀.join β₀} := fun h => hne ((hcond α β).mp h).2
          simp [hm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hlhs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha.2.2 α₀ σ i) ENNReal.toReal_nonneg
    · -- Right input Fin.natAdd n_a i
      have hlhs : probPMF (joinProjPMF μ_a μ_b)
          {γ' | ∃ v, (γ' (Fin.natAdd n_a i)).var? = some v ∧
            γ'.substVar v σ = α₀.join β₀} =
          (μ_a α₀).toReal *
            probPMF μ_b {β | ∃ j, (β i).var? = some j ∧ β.substVar j σ = β₀} := by
        have hcond : ∀ (α : Projection n_a m_a) (β : Projection n_b m_b),
            (∃ v, ((α.join β) (Fin.natAdd n_a i)).var? = some v ∧
              (α.join β).substVar v σ = α₀.join β₀) ↔
            α = α₀ ∧ ∃ j, (β i).var? = some j ∧ β.substVar j σ = β₀ := by
          intro α β
          constructor
          · rintro ⟨v, hvar, hsub⟩
            simp only [Projection.join_natAdd] at hvar
            rcases hβi : β i with c | ⟨j, neg⟩
            · simp [hβi] at hvar
            · simp only [hβi, ProjVal.var?_lit, Option.some.injEq] at hvar
              subst hvar
              rw [join_substVar_natAdd, join_injective] at hsub
              exact ⟨hsub.1, j, rfl, hsub.2⟩
          · rintro ⟨rfl, j, hvar, hsub⟩
            refine ⟨Fin.natAdd m_a j, ?_, ?_⟩
            · simp only [Projection.join_natAdd]
              rcases hβi : β i with c | ⟨k, neg⟩
              · simp [hβi] at hvar
              · simp only [hβi, ProjVal.var?_lit, Option.some.injEq] at hvar
                simp [hvar]
            · rw [join_substVar_natAdd, hsub]
        rw [probPMF_joinProjPMF, Finset.sum_eq_single α₀]
        · rw [probPMF_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          by_cases hx : ∃ j, (β i).var? = some j ∧ β.substVar j σ = β₀
          · have hm : α₀.join β ∈ {γ' | ∃ v, (γ' (Fin.natAdd n_a i)).var? = some v ∧
                γ'.substVar v σ = α₀.join β₀} := (hcond α₀ β).mpr ⟨rfl, hx⟩
            simp [hm, hx]
          · have hm : α₀.join β ∉ {γ' | ∃ v, (γ' (Fin.natAdd n_a i)).var? = some v ∧
                γ'.substVar v σ = α₀.join β₀} := fun h => hx ((hcond α₀ β).mp h).2
            simp [hm, hx]
        · intro α _ hne
          refine Finset.sum_eq_zero fun β _ => ?_
          have hm : α.join β ∉ {γ' | ∃ v, (γ' (Fin.natAdd n_a i)).var? = some v ∧
              γ'.substVar v σ = α₀.join β₀} := fun h => hne ((hcond α β).mp h).1
          simp [hm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hlhs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb.2.2 β₀ σ i) ENNReal.toReal_nonneg
  · push Not at hex
    have h0L : probPMF (joinProjPMF μ_a μ_b)
        {γ' | ∃ v, (γ' u).var? = some v ∧ γ'.substVar v σ = γ} = 0 := by
      rw [probPMF_joinProjPMF]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have hnot : α.join β ∉ {γ' | ∃ v, (γ' u).var? = some v ∧ γ'.substVar v σ = γ} := by
        rintro ⟨v, -, hsub⟩
        revert hsub
        refine Fin.addCases (fun j hsub => ?_) (fun j hsub => ?_) v
        · rw [join_substVar_castAdd] at hsub; exact hex _ _ hsub
        · rw [join_substVar_natAdd] at hsub; exact hex _ _ hsub
      simp [hnot]
    have h0R : probPMF (joinProjPMF μ_a μ_b) {γ} = 0 := by
      rw [probPMF_joinProjPMF]
      exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by simp [hex α β]
    rw [h0L, h0R, mul_zero]

/-- **Lemma 6.3** (`lemma:concat-hiding`, `v019a007.tex:1863-1896`):
if $\boldsymbol{\alpha}$ and $\boldsymbol{\beta}$ are independent $(q_0, q_1)$-hiding projections,
then $\boldsymbol{\alpha} \uplus \boldsymbol{\beta}$ is $(q_0, q_1)$-hiding. -/
theorem lemma_concat_hiding {n_a m_a n_b m_b : ℕ} {q₀ q₁ : ℝ}
    {μ_a : PMF (Projection n_a m_a)} {μ_b : PMF (Projection n_b m_b)}
    (ha : IsPairHidingProjection q₀ q₁ μ_a) (hb : IsPairHidingProjection q₀ q₁ μ_b) :
    IsPairHidingProjection q₀ q₁ (joinProjPMF μ_a μ_b) := by
  classical
  refine ⟨ha.1, ha.2.1, fun γ σ u v => ?_⟩
  by_cases hex : ∃ (α₀ : Projection n_a m_a) (β₀ : Projection n_b m_b), α₀.join β₀ = γ
  · obtain ⟨α₀, β₀, rfl⟩ := hex
    refine Fin.addCases (fun i => ?_) (fun i => ?_) u
    · -- Left input Fin.castAdd n_b i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v
      · -- Output var Fin.castAdd m_b j: reduces to ha!
        have hlhs : probPMF (joinProjPMF μ_a μ_b)
            {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.castAdd m_b j) ∧
              γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} =
            probPMF μ_a {α | (α i).var? = some j ∧ α.substVar j σ = α₀} *
              (μ_b β₀).toReal := by
          have hc : ∀ (α : Projection n_a m_a) (β : Projection n_b m_b),
              (((α.join β) (Fin.castAdd n_b i)).var? = some (Fin.castAdd m_b j) ∧
                (α.join β).substVar (Fin.castAdd m_b j) σ = α₀.join β₀) ↔
              ((α i).var? = some j ∧ α.substVar j σ = α₀) ∧ β = β₀ := by
            intro α β
            rw [join_substVar_castAdd, join_injective]
            simp only [Projection.join_castAdd]
            rcases α i with b | ⟨k, neg⟩
            · simp
            · simp only [ProjVal.var?_lit, Option.some.injEq, Fin.castAdd_inj]; tauto
          rw [probPMF_joinProjPMF, probPMF_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single β₀]
          · by_cases hx : (α i).var? = some j ∧ α.substVar j σ = α₀
            · have hm : α.join β₀ ∈
                  {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.castAdd m_b j) ∧
                    γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} := (hc α β₀).mpr ⟨hx, rfl⟩
              simp [hm, hx]
            · have hm : α.join β₀ ∉
                  {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.castAdd m_b j) ∧
                    γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} :=
                fun h => hx ((hc α β₀).mp h).1
              simp [hm, hx]
          · intro β _ hne
            have hm : α.join β ∉
                {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.castAdd m_b j) ∧
                  γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} :=
              fun h => hne ((hc α β).mp h).2
            simp [hm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hrhs : probPMF (joinProjPMF μ_a μ_b)
            {γ' | γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} =
            probPMF μ_a {α | α.substVar j σ = α₀} * (μ_b β₀).toReal := by
          rw [probPMF_joinProjPMF, probPMF_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single β₀]
          · by_cases hx : α.substVar j σ = α₀
            · have hm : α.join β₀ ∈ {γ' | γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} := by
                simp [join_substVar_castAdd, hx]
              simp [hm, hx]
            · have hm : α.join β₀ ∉ {γ' | γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} := by
                simp [join_substVar_castAdd, join_injective, hx]
              simp [hm, hx]
          · intro β _ hne
            have hm : α.join β ∉ {γ' | γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} := by
              simp [join_substVar_castAdd, join_injective, hne]
            simp [hm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hlhs, hrhs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha.2.2 α₀ σ i j) ENNReal.toReal_nonneg
      · -- Output var Fin.natAdd m_a j: left input never maps to right var, so LHS = 0!
        have h0L : probPMF (joinProjPMF μ_a μ_b)
            {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.natAdd m_a j) ∧
              γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} = 0 := by
          rw [probPMF_joinProjPMF]
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
          have hbad : α.join β ∉
              {γ' | (γ' (Fin.castAdd n_b i)).var? = some (Fin.natAdd m_a j) ∧
                γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} := by
            rintro ⟨hv, -⟩
            simp only [Projection.join_castAdd] at hv
            rcases hα : α i with b | ⟨k, neg⟩
            · simp [hα] at hv
            · simp only [hα, ProjVal.var?_lit] at hv
              exact Fin.castAdd_ne_natAdd k j (Option.some.inj hv)
          simp [hbad]
        rw [h0L]
        exact mul_nonneg (by cases σ <;> simp [ha.1, ha.2.1]) (probPMF_nonneg _ _)
    · -- Right input Fin.natAdd n_a i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) v
      · -- Output var Fin.castAdd m_b j: LHS = 0!
        have h0L : probPMF (joinProjPMF μ_a μ_b)
            {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.castAdd m_b j) ∧
              γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} = 0 := by
          rw [probPMF_joinProjPMF]
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
          have hbad : α.join β ∉
              {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.castAdd m_b j) ∧
                γ'.substVar (Fin.castAdd m_b j) σ = α₀.join β₀} := by
            rintro ⟨hv, -⟩
            simp only [Projection.join_natAdd] at hv
            rcases hβ : β i with b | ⟨k, neg⟩
            · simp [hβ] at hv
            · simp only [hβ, ProjVal.var?_lit] at hv
              exact (Fin.castAdd_ne_natAdd j k).symm (Option.some.inj hv)
          simp [hbad]
        rw [h0L]
        exact mul_nonneg (by cases σ <;> simp [ha.1, ha.2.1]) (probPMF_nonneg _ _)
      · -- Output var Fin.natAdd m_a j: reduces to hb!
        have hlhs : probPMF (joinProjPMF μ_a μ_b)
            {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.natAdd m_a j) ∧
              γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} =
            (μ_a α₀).toReal * probPMF μ_b {β | (β i).var? = some j ∧ β.substVar j σ = β₀} := by
          have hc : ∀ (α : Projection n_a m_a) (β : Projection n_b m_b),
              (((α.join β) (Fin.natAdd n_a i)).var? = some (Fin.natAdd m_a j) ∧
                (α.join β).substVar (Fin.natAdd m_a j) σ = α₀.join β₀) ↔
              α = α₀ ∧ ((β i).var? = some j ∧ β.substVar j σ = β₀) := by
            intro α β
            rw [join_substVar_natAdd, join_injective]
            simp only [Projection.join_natAdd]
            rcases β i with b | ⟨k, neg⟩
            · simp
            · simp only [ProjVal.var?_lit, Option.some.injEq, Fin.natAdd_inj]; tauto
          rw [probPMF_joinProjPMF, Finset.sum_eq_single α₀]
          · rw [probPMF_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            by_cases hx : (β i).var? = some j ∧ β.substVar j σ = β₀
            · have hm : α₀.join β ∈
                  {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.natAdd m_a j) ∧
                    γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} := (hc α₀ β).mpr ⟨rfl, hx⟩
              simp [hm, hx]
            · have hm : α₀.join β ∉
                  {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.natAdd m_a j) ∧
                    γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} :=
                fun h => hx ((hc α₀ β).mp h).2
              simp [hm, hx]
          · intro α _ hne
            refine Finset.sum_eq_zero fun β _ => ?_
            have hm : α.join β ∉
                {γ' | (γ' (Fin.natAdd n_a i)).var? = some (Fin.natAdd m_a j) ∧
                  γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} :=
              fun h => hne ((hc α β).mp h).1
            simp [hm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hrhs : probPMF (joinProjPMF μ_a μ_b)
            {γ' | γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} =
            (μ_a α₀).toReal * probPMF μ_b {β | β.substVar j σ = β₀} := by
          rw [probPMF_joinProjPMF, Finset.sum_eq_single α₀]
          · rw [probPMF_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            by_cases hx : β.substVar j σ = β₀
            · have hm : α₀.join β ∈ {γ' | γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} := by
                simp [join_substVar_natAdd, hx]
              simp [hm, hx]
            · have hm : α₀.join β ∉ {γ' | γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} := by
                simp [join_substVar_natAdd, join_injective, hx]
              simp [hm, hx]
          · intro α _ hne
            refine Finset.sum_eq_zero fun β _ => ?_
            have hm : α.join β ∉ {γ' | γ'.substVar (Fin.natAdd m_a j) σ = α₀.join β₀} := by
              simp [join_substVar_natAdd, join_injective, hne]
            simp [hm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hlhs, hrhs, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hb.2.2 β₀ σ i j) ENNReal.toReal_nonneg
  · push Not at hex
    have hnot_subst : ∀ (α : Projection n_a m_a) (β : Projection n_b m_b),
        (α.join β).substVar v σ ≠ γ := by
      intro α β hsub
      revert hsub
      refine Fin.addCases (fun j hsub => ?_) (fun j hsub => ?_) v
      · rw [join_substVar_castAdd] at hsub; exact hex _ _ hsub
      · rw [join_substVar_natAdd] at hsub; exact hex _ _ hsub
    have h0L : probPMF (joinProjPMF μ_a μ_b)
        {γ' | (γ' u).var? = some v ∧ γ'.substVar v σ = γ} = 0 := by
      rw [probPMF_joinProjPMF]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have hm : α.join β ∉ {γ' | (γ' u).var? = some v ∧ γ'.substVar v σ = γ} :=
        fun h => hnot_subst α β h.2
      simp [hm]
    have h0R : probPMF (joinProjPMF μ_a μ_b) {γ' | γ'.substVar v σ = γ} = 0 := by
      rw [probPMF_joinProjPMF]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have hm : α.join β ∉ {γ' | γ'.substVar v σ = γ} := hnot_subst α β
      simp [hm]
    rw [h0L, h0R, mul_zero]

/-- Equivalence of projections under index equalities preserves $(q_0, q_1)$-hiding. -/
private theorem isPairHiding_map_cast {n₁ n₂ m₁ m₂ : ℕ} (hn : n₂ = n₁) (hm : m₁ = m₂)
    {q₀ q₁ : ℝ} {μ : PMF (Projection n₁ m₁)} (hμ : IsPairHidingProjection q₀ q₁ μ)
    {f : Projection n₁ m₁ → Projection n₂ m₂}
    (hf : ∀ π i, f π i =
      ProjVal.rec (motive := fun _ => ProjVal m₂)
        (fun b => .const b) (fun j neg => .lit (Fin.cast hm j) neg) (π (Fin.cast hn i))) :
    IsPairHidingProjection q₀ q₁ (μ.map f) := by
  subst hn hm
  have hfid : f = id := by
    funext π i
    rw [hf]
    simp only [Fin.cast_refl, id_eq]
    cases π i <;> rfl
  simpa [hfid, PMF.map_id] using hμ

/-- Iterated $k$-fold independent join $\boldsymbol{\pi}^{\uplus k}$ of a $q$-hiding projection is
$q$-hiding (`v019a007.tex:1863-1867`, `2194-2195`). -/
theorem iterJoinProjPMF_isHiding {n m : ℕ} {q : ℝ} {μ : PMF (Projection n m)}
    (hμ : IsHidingProjection q μ) (k : ℕ) :
    IsHidingProjection q (iterJoinProjPMF μ k) := by
  obtain ⟨q₀, q₁, hpair, rfl⟩ := hμ
  refine ⟨q₀, q₁, ?_, rfl⟩
  induction k with
  | zero =>
    refine ⟨hpair.1, hpair.2.1, fun _ _ _ j => ?_⟩
    exact Fin.elim0 (Fin.cast (Nat.zero_mul m) j)
  | succ k ih =>
    rw [iterJoinProjPMF_succ]
    have hn : (k + 1) * n = n + k * n := by ring
    have hm : m + k * m = (k + 1) * m := by ring
    refine isPairHiding_map_cast hn hm (lemma_concat_hiding hpair ih) fun π i => ?_
    have hcast_eq : π (Fin.cast (by ring : (k + 1) * n = n + k * n) i) = π (Fin.cast hn i) := rfl
    rw [hcast_eq]
    cases π (Fin.cast hn i) <;> rfl

/-- Independent $k$-tuple join of projections `(Fin k → Projection n 1) → Projection (k * n) k`
used directly for block-composition $(f \diamond g)|_{\boldsymbol{\pi}^k}$
(`v019a007.tex:2193-2206`). -/
@[expose] def tupleJoinProj {k n : ℕ} (πs : Fin k → Projection n 1) : Projection (k * n) k :=
  fun u =>
    let p := finProdFinEquiv.symm u
    match πs p.1 p.2 with
    | .const b => .const b
    | .lit _ neg => .lit p.1 neg

@[simp]
theorem projFun_blockComp_tupleJoinProj {k n : ℕ} (f : BoolFun k) (g : BoolFun n)
    (πs : Fin k → Projection n 1) (y : Cslib.BitString k) :
    projFun (blockComp f g) (tupleJoinProj πs) y =
      f fun r => projFun g (πs r) (fun _ => y r) := by
  simp only [projFun_apply, blockComp_apply, Projection.eval_apply]
  congr 1
  funext r
  congr 1
  funext i
  simp only [tupleJoinProj, Equiv.symm_apply_apply]
  rcases h : πs r i with b | ⟨j, neg⟩ <;> simp [Projection.eval_apply, h]

/-- Independent $k$-fold tuple join `PMF` over `(k * n)` to `k` variables, proved $q$-hiding via
`lemma_concat_hiding` (`v019a007.tex:2193-2196`). -/
theorem prodFin_tupleJoinProj_isHiding {n : ℕ} {q : ℝ} {μ : PMF (Projection n 1)}
    (hμ : IsHidingProjection q μ) (k : ℕ) :
    IsHidingProjection q ((prodFinPMF fun _ : Fin k => μ).map tupleJoinProj) := by
  classical
  obtain ⟨q₀, q₁, hpair, rfl⟩ := hμ
  refine ⟨q₀, q₁, ?_, rfl⟩
  -- Direct coordinatewise product proof (equivalent to k-fold Lemma 6.3 without Fin.cast overhead)
  let joint := prodFinPMF fun _ : Fin k => μ
  let M := joint.map tupleJoinProj
  have hjoint_toReal : ∀ πs : Fin k → Projection n 1,
      (joint πs).toReal = ∏ r : Fin k, (μ (πs r)).toReal := by
    intro πs
    change (prodFinPMF _ πs).toReal = _
    rw [prodFinPMF_apply, ENNReal.toReal_prod]
  -- Notice tupleJoinProj is injective on Fin k → Projection n 1!
  have hinj_tj : Function.Injective (@tupleJoinProj k n) := by
    intro πs₁ πs₂ h
    funext r i
    have hu := congrFun h (finProdFinEquiv (r, i))
    simp only [tupleJoinProj, Equiv.symm_apply_apply] at hu
    rcases h1 : πs₁ r i with b₁ | ⟨j₁, neg₁⟩ <;> rcases h2 : πs₂ r i with b₂ | ⟨j₂, neg₂⟩
    · simpa [h1, h2] using hu
    · simp [h1, h2] at hu
    · simp [h1, h2] at hu
    · simp only [h1, h2, ProjVal.lit.injEq] at hu
      exact congrArg₂ ProjVal.lit (Subsingleton.elim j₁ j₂) hu.2
  have hprob_M : ∀ S : Set (Projection (k * n) k),
      probPMF M S = ∑ πs : Fin k → Projection n 1,
        if tupleJoinProj πs ∈ S then ∏ r : Fin k, (μ (πs r)).toReal else 0 := by
    intro S
    rw [probPMF_map_eq joint tupleJoinProj S, probPMF_eq_sum]
    exact Finset.sum_congr rfl fun πs _ => by
      by_cases h : tupleJoinProj πs ∈ S <;> simp [h, hjoint_toReal]
  have htj_subst : ∀ (πs : Fin k → Projection n 1) (j : Fin k) (σ : Bool),
      (tupleJoinProj πs).substVar j σ =
        tupleJoinProj (Function.update πs j ((πs j).substVar 0 σ)) := by
    intro πs j σ
    funext u
    simp only [Projection.substVar_apply, tupleJoinProj]
    by_cases hpj : (finProdFinEquiv.symm u).1 = j
    · simp only [hpj, Function.update_self, Projection.substVar_apply]
      rcases πs j (finProdFinEquiv.symm u).2 with b | ⟨j₀, neg⟩
      · rfl
      · rw [Subsingleton.elim j₀ 0]; simp
    · simp only [Function.update_of_ne hpj]
      rcases πs (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 with b | ⟨j₀, neg⟩
      · rfl
      · simp only [ProjVal.substVar_lit]
        have hne : u.divNat ≠ j := by simpa using hpj
        simp [hne]
  refine ⟨hpair.1, hpair.2.1, fun γ σ u j => ?_⟩
  by_cases hex : ∃ πs₀, tupleJoinProj πs₀ = γ
  · obtain ⟨πs₀, rfl⟩ := hex
    let p := finProdFinEquiv.symm u
    by_cases hpj : p.1 = j
    · -- Coordinate u belongs to block j: reduces to hpair on block j!
      have hvar_eq : ∀ πs : Fin k → Projection n 1,
          ((tupleJoinProj πs) u).var? = some j ↔ ((πs j) p.2).var? = some 0 := by
        intro πs
        simp only [tupleJoinProj]
        change (match πs p.1 p.2 with
          | .const b => ProjVal.const b
          | .lit _ neg => ProjVal.lit p.1 neg).var? = some j ↔ _
        rw [hpj]
        rcases πs j p.2 with b | ⟨j₀, neg⟩
        · simp
        · rw [Subsingleton.elim j₀ 0]; simp
      have hsub_eq : ∀ πs : Fin k → Projection n 1,
          (tupleJoinProj πs).substVar j σ = tupleJoinProj πs₀ ↔
            (πs j).substVar 0 σ = πs₀ j ∧ ∀ r ≠ j, πs r = πs₀ r := by
        intro πs
        rw [htj_subst, hinj_tj.eq_iff]
        constructor
        · intro h
          refine ⟨by simpa using congrFun h j, fun r hr => by simpa [hr] using congrFun h r⟩
        · rintro ⟨hj, hrest⟩
          funext r
          by_cases hrj : r = j
          · subst hrj; simpa using hj
          · simpa [hrj] using hrest r hrj
      have hfactor_M : ∀ (P : Projection (k * n) k → Prop) (Q : Projection n 1 → Prop),
          (∀ πs, P (tupleJoinProj πs) ↔ Q (πs j)) →
          probPMF M {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀} =
            probPMF μ {π_j | Q π_j ∧ π_j.substVar 0 σ = πs₀ j} *
              ∏ r ∈ Finset.univ.erase j, (μ (πs₀ r)).toReal := by
        intro P Q hPQ
        rw [hprob_M]
        let g (πs : Fin k → Projection n 1) : ℝ :=
          if tupleJoinProj πs ∈ {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀} then
            ∏ r, (μ (πs r)).toReal else 0
        trans ∑ πs, g πs
        · exact Finset.sum_congr rfl fun πs _ => by dsimp only [g]; split_ifs <;> rfl
        trans ∑ πs ∈ (Finset.univ : Finset (Projection n 1)).image (Function.update πs₀ j), g πs
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) fun πs _ hnot => ?_
          dsimp only [g]
          have hbad : tupleJoinProj πs ∉
              {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀} := by
            rintro ⟨-, hsub⟩
            obtain ⟨-, hall⟩ := (hsub_eq πs).mp hsub
            apply hnot
            rw [Finset.mem_image]
            refine ⟨πs j, Finset.mem_univ _, funext fun r => ?_⟩
            by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, hall r hrj]
          simp [hbad]
        · have hinj_upd : Function.Injective (Function.update πs₀ j) := fun a b hab => by
            simpa using congrFun hab j
          rw [Finset.sum_image (fun a _ b _ h => hinj_upd h), probPMF_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun π_j _ => ?_
          dsimp only [g]
          have hiff_upd : (tupleJoinProj (Function.update πs₀ j π_j) ∈
              {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀}) ↔
              (Q π_j ∧ π_j.substVar 0 σ = πs₀ j) := by
            change (P (tupleJoinProj (Function.update πs₀ j π_j)) ∧
              (tupleJoinProj (Function.update πs₀ j π_j)).substVar j σ = tupleJoinProj πs₀) ↔ _
            rw [hPQ, hsub_eq, Function.update_self]
            exact ⟨fun h => ⟨h.1, h.2.1⟩,
              fun h => ⟨h.1, h.2, fun r hr => Function.update_of_ne hr _ _⟩⟩
          by_cases hcond : Q π_j ∧ π_j.substVar 0 σ = πs₀ j
          · have hmL : tupleJoinProj (Function.update πs₀ j π_j) ∈
                {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀} := hiff_upd.mpr hcond
            have hmR : π_j ∈ {π_j | Q π_j ∧ π_j.substVar 0 σ = πs₀ j} := hcond
            rw [ite_eq_left hmL, ite_eq_left hmR,
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun r hr => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
          · have hmL : tupleJoinProj (Function.update πs₀ j π_j) ∉
                {γ' | P γ' ∧ γ'.substVar j σ = tupleJoinProj πs₀} := mt hiff_upd.mp hcond
            have hmR : π_j ∉ {π_j | Q π_j ∧ π_j.substVar 0 σ = πs₀ j} := hcond
            rw [ite_eq_right hmL, ite_eq_right hmR, zero_mul]
      have hL := hfactor_M (fun γ' => (γ' u).var? = some j)
        (fun π_j => (π_j p.2).var? = some 0) hvar_eq
      have hR : probPMF M {γ' | γ'.substVar j σ = tupleJoinProj πs₀} =
          probPMF μ {π_j | π_j.substVar 0 σ = πs₀ j} *
            ∏ r ∈ Finset.univ.erase j, (μ (πs₀ r)).toReal := by
        have := hfactor_M (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
        simpa only [true_and] using this
      rw [hL, hR, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (hpair.2.2 (πs₀ j) σ p.2 0) ?_
      exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
    · -- Coordinate u is in block p.1 ≠ j, so ((tupleJoinProj πs) u).var? = some p.1 ≠ some j!
      have h0L : probPMF M
          {γ' | (γ' u).var? = some j ∧ γ'.substVar j σ = tupleJoinProj πs₀} = 0 := by
        rw [hprob_M]
        refine Finset.sum_eq_zero fun πs _ => ?_
        have hbad : tupleJoinProj πs ∉
            {γ' | (γ' u).var? = some j ∧ γ'.substVar j σ = tupleJoinProj πs₀} := by
          rintro ⟨hv, -⟩
          have hne_var : ((tupleJoinProj πs) u).var? ≠ some j := by
            simp only [tupleJoinProj]
            change (match πs p.1 p.2 with
              | .const b => ProjVal.const b
              | .lit _ neg => ProjVal.lit p.1 neg).var? ≠ some j
            rcases πs p.1 p.2 with b | ⟨_, neg⟩ <;> simp [hpj]
          exact hne_var hv
        simp [hbad]
      rw [h0L]
      exact mul_nonneg (by cases σ <;> simp [hpair.1, hpair.2.1]) (probPMF_nonneg _ _)
  · push Not at hex
    have hnot : ∀ πs, (tupleJoinProj πs).substVar j σ ≠ γ := fun πs h => by
      rw [htj_subst] at h; exact hex _ h
    have h0L : probPMF M {γ' | (γ' u).var? = some j ∧ γ'.substVar j σ = γ} = 0 := by
      rw [hprob_M]
      refine Finset.sum_eq_zero fun πs _ => ?_
      have hm : tupleJoinProj πs ∉ {γ' | (γ' u).var? = some j ∧ γ'.substVar j σ = γ} :=
        fun h => hnot πs h.2
      simp [hm]
    have h0R : probPMF M {γ' | γ'.substVar j σ = γ} = 0 := by
      rw [hprob_M]
      refine Finset.sum_eq_zero fun πs _ => ?_
      have hm : tupleJoinProj πs ∉ {γ' | γ'.substVar j σ = γ} := hnot πs
      simp [hm]
    rw [h0L, h0R, mul_zero]

end Papers.arxiv_2012_02210
