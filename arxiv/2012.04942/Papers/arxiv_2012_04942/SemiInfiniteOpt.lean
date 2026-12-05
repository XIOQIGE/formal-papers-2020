module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Correa, A. Hantoute, M. A. López,
   "Alternative representations of the normal cone to the domain of supremum functions and
   subdifferential calculus", arXiv:2012.04942v1, https://arxiv.org/abs/2012.04942v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04942.SubdifferentialCorollaries
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# Semi-Infinite Convex Optimization Optimality Conditions (`arXiv:2012.04942v1`)

Formalizes the approximate-subdifferential KKT optimality conditions for the semi-infinite convex
program $\min \{g(x) : f_t(x) \le 0,\, t \in T\}$, including the active/inactive multiplier
decomposition with `m, n : ℕ`, the nonempty active/inactive-set $m, n \ge 1$ sharpening, the
strictly positive $\lambda_0 > 0$ perturbation, and the Slater condition strengthenings, under
standard Lean axioms.

## Source correspondence

* Section 4, Corollary 17 & Remark 3 (`main.tex` L1918–2073): `activeConstraintSet`,
  `activeConstraintSet_def`, `mem_activeConstraintSet_iff`, `corollary_semi_infinite_opt`,
  `corollary_semi_infinite_opt_nonempty`, `corollary_semi_infinite_opt_pos`,
  `corollary_semi_infinite_opt_slater`.

## Source notes

* `main.tex` L1942 asserts $m, n \ge 1$ and Remark 3 (`main.tex` L1969) asserts
  $T(\bar{x}) \neq \emptyset$; `corollary_semi_infinite_opt` uses $m, n : \mathbb{N}$, while
  `corollary_semi_infinite_opt_nonempty` recovers $1 \le m \wedge 1 \le n$ under explicit
  nonemptiness of `activeConstraintSet F xBar` and `Set.univ \ activeConstraintSet F xBar`.
  Likewise `corollary_semi_infinite_opt_slater` states the valid positive-multiplier existence
  and fully-active uniqueness sharpenings under Slater.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology VariationalAnalysis
open scoped Pointwise

/-! ### 1. Semi-Infinite Convex Optimization Optimality Conditions -/

section SemiInfiniteOptimization

/-- The active constraint index set $\{t \in T : f_t(x) = 0\}$ for an inequality system
$f_t(x) \le 0$. -/
def activeConstraintSet {T X : Type*} (F : T → X → EReal) (x : X) : Set T :=
  {t : T | F t x = 0}

/-- Unapplied unfolding equation for `activeConstraintSet`. -/
theorem activeConstraintSet_def {T X : Type*} (F : T → X → EReal) (x : X) :
    activeConstraintSet F x = {t : T | F t x = 0} := (rfl)

/-- Membership characterization for `activeConstraintSet`. -/
@[simp, grind =] theorem mem_activeConstraintSet_iff {T X : Type*} {F : T → X → EReal}
    {x : X} {t : T} : t ∈ activeConstraintSet F x ↔ F t x = 0 := Iff.rfl

private lemma exists_coe_le_of_biInf_gt_bot {T : Type*} {S : Set T} {g : T → EReal}
    (htop : ∀ t ∈ S, g t < ⊤) (hbdd : ⊥ < ⨅ t ∈ S, g t) :
    ∃ m : ℝ, ∀ t ∈ S, (m : EReal) ≤ g t := by
  by_cases hS : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hS; set infVal : EReal := ⨅ t ∈ S, g t
    have hinf_ne_top : infVal ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (biInf_le g ht₀) (htop t₀ ht₀))
    refine ⟨infVal.toReal, fun t ht ↦ ?_⟩
    rw [EReal.coe_toReal hinf_ne_top (ne_of_gt hbdd)]
    exact biInf_le g ht
  · exact ⟨0, fun t ht ↦ absurd ⟨t, ht⟩ hS⟩

private lemma isGammaZero_sub_coe {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {g : X → EReal} (hg : IsGammaZero g) (c : ℝ) :
    IsGammaZero (fun z : X ↦ g z - (c : EReal)) := by
  have hepi : {p : X × ℝ | g p.1 - (c : EReal) ≤ (p.2 : EReal)} =
      (fun p : X × ℝ ↦ (p.1, p.2 + c)) ⁻¹' {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    ext ⟨z, r⟩; simp only [Set.mem_ofPred_eq, mem_preimage]
    induction h : g z with
    | bot => simp
    | top => simp
    | coe s =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]
  refine isGammaZero_iff.mpr ⟨?_, fun z ↦ ?_, ?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hg.effDom_nonempty
    refine ⟨y₀, mem_effDom_iff.mpr ?_⟩
    rw [hg.apply_eq_coe_toReal hy₀, ← EReal.coe_sub]; exact EReal.coe_lt_top _
  · have hbot := hg.ne_bot z
    induction h : g z with
    | bot => exact absurd h hbot
    | top => simp
    | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  · rw [hepi]
    rintro ⟨z₁, r₁⟩ hp₁ ⟨z₂, r₂⟩ hp₂ a b ha hb hab
    simp only [mem_preimage] at hp₁ hp₂ ⊢
    have hpt :
        (a • z₁ + b • z₂, a * r₁ + b * r₂ + c) = a • (z₁, r₁ + c) + b • (z₂, r₂ + c) := by
      ext
      · rfl
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        calc a * r₁ + b * r₂ + c = a * r₁ + b * r₂ + (a + b) * c := by rw [hab, one_mul]
          _ = a * (r₁ + c) + b * (r₂ + c) := by ring
    simpa [hpt] using hg.convex_epigraph hp₁ hp₂ ha hb hab
  · rw [← isClosed_epigraph_iff_lowerSemicontinuous, hepi]
    exact (isClosed_epigraph_iff_lowerSemicontinuous.mpr hg.lowerSemicontinuous).preimage
      (continuous_fst.prodMk (continuous_snd.add continuous_const))

private lemma exists_mem_finset_sum_set {E ι : Type*} [AddCommMonoid E] (s : Finset ι)
    {A : ι → Set E} {z : E} (hz : z ∈ ∑ i ∈ s, A i) :
    ∃ v : ι → E, (∀ i ∈ s, v i ∈ A i) ∧ ∑ i ∈ s, v i = z := by
  classical
  induction s using Finset.induction generalizing z with
  | empty =>
    simp only [Finset.sum_empty] at hz ⊢
    rcases Set.mem_zero.mp hz with rfl
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨v, hv, hsum⟩ := ih hb
    refine ⟨fun j ↦ if j = i then a else v j, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · simpa using ha
      · dsimp only; rw [ite_eq_right_iff.mpr fun (h : j = i) ↦ absurd (h ▸ hj') hi]
        exact hv j hj'
    · rw [Finset.sum_insert hi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← hsum]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun (h : j = i) ↦ absurd (h ▸ hj) hi]

private lemma mem_finset_sum_set {E ι : Type*} [AddCommMonoid E] (s : Finset ι)
    {A : ι → Set E} {v : ι → E} (hv : ∀ i ∈ s, v i ∈ A i) :
    (∑ i ∈ s, v i) ∈ ∑ i ∈ s, A i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (hv i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))

private lemma smul_finset_sum_set {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (r : ℝ) (A : ι → Set E) :
    r • (∑ i ∈ s, A i) = ∑ i ∈ s, r • A i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]; ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨0, Set.mem_zero.mpr rfl, ?_⟩⟩
    · rcases Set.mem_zero.mp hy with rfl; change r • (0 : E) = x at hyx
      rw [← hyx, smul_zero]; rfl
    · change r • (0 : E) = x; rw [smul_zero, Set.mem_zero.mp hx]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    ext x; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨r • a, Set.smul_mem_smul_set ha, r • b, Set.smul_mem_smul_set hb,
        (smul_add r a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, smul_add r a b⟩

private lemma zero_mem_zero_smul_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : S.Nonempty) : (0 : E) ∈ (0 : ℝ) • S :=
  let ⟨s, hs⟩ := hS; ⟨s, hs, zero_smul ℝ s⟩

private lemma zero_mem_closedConvexHull_kkt {T X : Type*} [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} {g : X → EReal} (hSH : IsCompactUscFamily F) (hg : IsGammaZero g)
    (hF : ∀ t : T, IsGammaZero (F t)) {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    (hxBar_feas : ∀ t : T, F t xBar ≤ 0)
    (hxBar_opt : ∀ z : X, (∀ t : T, F t z ≤ 0) → g xBar ≤ g z)
    {ρ : T → ℝ} (hρ_pos : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, 0 < ρ t)
    (hρ_le : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F xBar, erealScale (ρ t) (F t) xBar)
    {ε : ℝ} (hε : 0 < ε) :
    (0 : WeakDual ℝ X) ∈
      closedConvexHull ℝ
        (epsSubdiff g ε xBar ∪
          (⋃ t ∈ activeConstraintSet F xBar, epsSubdiff (F t) ε xBar) ∪
          (⋃ t ∈ Set.univ \ activeConstraintSet F xBar,
            ε • epsSubdiff (erealScale (ρ t) (F t)) ε xBar)) := by
  classical
  let c : ℝ := (g xBar).toReal
  let gShift : X → EReal := fun z ↦ g z - (c : EReal)
  let H : T ⊕ Unit → X → EReal := Sum.elim F (fun _ : Unit ↦ gShift)
  have hH_sh : IsCompactUscFamily H := hSH.sumUnit gShift
  have hH_gamma : ∀ s : T ⊕ Unit, IsGammaZero (H s) := by
    rintro (t | _)
    · exact hF t
    · exact isGammaZero_sub_coe hg c
  have hgShift_xBar : gShift xBar = 0 := by
    change g xBar - ((g xBar).toReal : EReal) = 0
    conv_lhs => arg 1; rw [hg.apply_eq_coe_toReal hxBar_dom]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hH_xBar : supFun H xBar = 0 := by
    change supFun (Sum.elim F (fun _ : Unit ↦ gShift)) xBar = 0
    rw [supFun_sumUnit, hgShift_xBar, supFun_apply, max_eq_right (iSup_le hxBar_feas)]
  have hxBar_H : xBar ∈ effDom (supFun H) := by
    rw [mem_effDom_iff, hH_xBar]; exact EReal.zero_lt_top
  have hmin : IsMinOn (supFun H) Set.univ xBar := by
    intro z _
    change supFun H xBar ≤ supFun H z
    rw [hH_xBar]; change (0 : EReal) ≤ supFun (Sum.elim F (fun _ : Unit ↦ gShift)) z
    rw [supFun_sumUnit]
    by_cases hz : ∀ t : T, F t z ≤ 0
    · refine le_max_of_le_right ?_
      change (0 : EReal) ≤ g z - (c : EReal)
      have hle := hxBar_opt z hz
      rw [hg.apply_eq_coe_toReal hxBar_dom] at hle
      induction hgz : g z with
      | bot => exact absurd hgz (hg.ne_bot z)
      | top => simp
      | coe r =>
        rw [hgz, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]; dsimp [c]; linarith
    · push Not at hz; rcases hz with ⟨t, ht⟩
      exact le_max_of_le_left (lt_of_lt_of_le ht (le_supFun F t z)).le
  have h0_sub : (0 : WeakDual ℝ X) ∈ subdiff (supFun H) xBar :=
    zero_mem_subdiff_iff_forall_le.mpr
      ⟨supFun_ne_bot fun s ↦ (hH_gamma s).ne_bot xBar, hxBar_H, fun z ↦ hmin (mem_univ z)⟩
  let ρH : T ⊕ Unit → ℝ :=
    Sum.elim (fun t ↦ if t ∈ activeConstraintSet F xBar then 1 else ρ t) (fun _ ↦ 1)
  have hρH_pos : ∀ s : T ⊕ Unit, 0 < ρH s := by
    rintro (t | _)
    · dsimp [ρH]; split_ifs with ht
      · exact zero_lt_one
      · exact hρ_pos t ⟨mem_univ t, ht⟩
    · exact zero_lt_one
  have hρH_le : ∀ s : T ⊕ Unit, ρH s ≤ 1 := by
    rintro (t | _)
    · dsimp [ρH]; split_ifs with ht
      · exact le_rfl
      · exact hρ_le t ⟨mem_univ t, ht⟩
    · exact le_rfl
  obtain ⟨m, hm⟩ := exists_coe_le_of_biInf_gt_bot
    (fun t ht ↦ by
      rw [← mem_effDom_iff, effDom_erealScale (hρ_pos t ht).le]
      exact mem_effDom_iff.mpr (lt_of_le_of_lt (hxBar_feas t) EReal.zero_lt_top)) hbdd
  have hH_bdd : ⊥ < ⨅ s : T ⊕ Unit, erealScale (ρH s) (H s) xBar := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (min m 0)) (le_iInf fun s ↦ ?_)
    rcases s with t | _
    · dsimp [ρH, H]; split_ifs with ht
      · rw [erealScale_one, mem_activeConstraintSet_iff.mp ht, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        exact min_le_right m 0
      · exact (EReal.coe_le_coe_iff.mpr (min_le_left m 0)).trans (hm t ⟨mem_univ t, ht⟩)
    · dsimp [ρH, H]; rw [erealScale_one, hgShift_xBar, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact min_le_right m 0
  have hsub := mem_iInter₂.mp
    (theorem_t1_subset hH_sh hH_gamma hxBar_H hρH_pos hρH_le hH_bdd h0_sub) ε hε
  have hunion_sub :
      (⋃ s ∈ activeSet H xBar, epsSubdiff (H s) ε xBar) ∪
        (⋃ s ∈ Set.univ \ activeSet H xBar,
          ε • epsSubdiff (erealScale (ρH s) (H s)) ε xBar) ⊆
        epsSubdiff g ε xBar ∪
          (⋃ t ∈ activeConstraintSet F xBar, epsSubdiff (F t) ε xBar) ∪
          (⋃ t ∈ Set.univ \ activeConstraintSet F xBar,
            ε • epsSubdiff (erealScale (ρ t) (F t)) ε xBar) := by
    rintro wStar (hwA | hwB)
    · rcases mem_iUnion₂.mp hwA with ⟨s, hs, hw⟩
      rw [mem_activeSet_iff, hH_xBar] at hs
      rcases s with t | _
      · exact Or.inl (Or.inr (mem_biUnion (mem_activeConstraintSet_iff.mpr hs) hw))
      · dsimp [H, gShift] at hw; rw [epsSubdiff_sub_const] at hw; exact Or.inl (Or.inl hw)
    · rcases mem_iUnion₂.mp hwB with ⟨s, hs, w, hw, rfl⟩
      rcases s with t | _
      · have hnt : t ∉ activeConstraintSet F xBar := fun hmem ↦
          hs.2 (mem_activeSet_iff.mpr (hH_xBar ▸ mem_activeConstraintSet_iff.mp hmem))
        dsimp [ρH, H] at hw
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnt] at hw
        exact Or.inr (mem_biUnion ⟨mem_univ t, hnt⟩ ⟨w, hw, rfl⟩)
      · exact False.elim (hs.2 (mem_activeSet_iff.mpr (hH_xBar ▸ hgShift_xBar)))
  exact (closedConvexHull ℝ).monotone hunion_sub hsub

private lemma decompose_convexHull_kkt {T X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} {g : X → EReal} (hg : IsGammaZero g)
    {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    {ρ : T → ℝ} {ε : ℝ} (hε : 0 < ε) {w : WeakDual ℝ X}
    (hw : w ∈ convexHull ℝ
      (epsSubdiff g ε xBar ∪
        (⋃ t ∈ activeConstraintSet F xBar, epsSubdiff (F t) ε xBar) ∪
        (⋃ t ∈ Set.univ \ activeConstraintSet F xBar,
          ε • epsSubdiff (erealScale (ρ t) (F t)) ε xBar))) :
    ∃ (m n : ℕ) (tAct : Fin m → T) (tInact : Fin n → T)
      (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
      (∀ i, tAct i ∈ activeConstraintSet F xBar) ∧
      (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F xBar) ∧
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
      lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
      w ∈ lam0 • epsSubdiff g ε xBar +
        (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) +
        (∑ j : Fin n, (ε * lamInact j) •
          epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) := by
  classical
  set S₀ : Set (WeakDual ℝ X) := epsSubdiff g ε xBar
  set S₁ : Set (WeakDual ℝ X) := ⋃ t ∈ activeConstraintSet F xBar, epsSubdiff (F t) ε xBar
  set S₂ : Set (WeakDual ℝ X) := ⋃ t ∈ Set.univ \ activeConstraintSet F xBar,
    ε • epsSubdiff (erealScale (ρ t) (F t)) ε xBar
  rcases mem_convexHull_iff_exists_fintype.mp hw with
    ⟨ι, hfin, μ, v, hμ_nn, hμ_sum, hv, rfl⟩
  let I₀ : Finset ι := Finset.univ.filter fun k ↦ v k ∈ S₀
  let I₁ : Finset ι := Finset.univ.filter fun k ↦ k ∉ I₀ ∧ v k ∈ S₁
  let I₂ : Finset ι := Finset.univ.filter fun k ↦ k ∉ I₀ ∧ k ∉ I₁
  have hdisj01 : Disjoint I₀ I₁ :=
    Finset.disjoint_left.mpr fun k hk0 hk1 ↦ (Finset.mem_filter.mp hk1).2.1 hk0
  have hdisj01_2 : Disjoint (I₀ ∪ I₁) I₂ := Finset.disjoint_left.mpr fun k hk01 hk2 ↦ by
    rcases Finset.mem_union.mp hk01 with h0 | h1
    · exact (Finset.mem_filter.mp hk2).2.1 h0
    · exact (Finset.mem_filter.mp hk2).2.2 h1
  have huniv_eq : (Finset.univ : Finset ι) = I₀ ∪ I₁ ∪ I₂ := by
    ext k; dsimp only [I₀, I₁, I₂]
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases h0 : v k ∈ S₀
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : v k ∈ S₁
      · exact Or.inl (Or.inr ⟨h0, h1⟩)
      · exact Or.inr ⟨h0, fun h ↦ h1 h.2⟩
  have hsum_μ : ∑ k : ι, μ k = (∑ k ∈ I₀, μ k) + (∑ k ∈ I₁, μ k) + (∑ k ∈ I₂, μ k) := by
    conv_lhs => rw [huniv_eq, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  have hsum_v :
      ∑ k : ι, μ k • v k =
        (∑ k ∈ I₀, μ k • v k) + (∑ k ∈ I₁, μ k • v k) + (∑ k ∈ I₂, μ k • v k) := by
    conv_lhs => rw [huniv_eq, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  set lam0 : ℝ := ∑ k ∈ I₀, μ k
  have hlam0_nn : 0 ≤ lam0 := Finset.sum_nonneg fun k _ ↦ hμ_nn k
  have h0_mem : (∑ k ∈ I₀, μ k • v k) ∈ lam0 • S₀ := by
    rcases hlam0_nn.eq_or_lt with h0 | hpos
    · have hzero : ∀ k ∈ I₀, μ k = 0 := fun k hk ↦ le_antisymm
        (by rw [h0]; exact Finset.single_le_sum (fun j _ ↦ hμ_nn j) hk) (hμ_nn k)
      have hsum0 : ∑ k ∈ I₀, μ k • v k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_smul]
      rw [hsum0, ← h0]; exact zero_mem_zero_smul_set (hg.epsSubdiff_nonempty hxBar_dom hε)
    · have hcomb : ∑ k ∈ I₀, (μ k / lam0) • v k ∈ S₀ := by
        refine (convex_epsSubdiff g ε xBar).sum_mem (fun k _ ↦ div_nonneg (hμ_nn k) hpos.le)
          ?_ fun k hk ↦ (Finset.mem_filter.mp hk).2
        rw [← Finset.sum_div, div_self hpos.ne']
      refine ⟨∑ k ∈ I₀, (μ k / lam0) • v k, hcomb, ?_⟩
      dsimp only; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
  let e₁ : Fin I₁.card ≃ I₁ := I₁.equivFin.symm
  let e₂ : Fin I₂.card ≃ I₂ := I₂.equivFin.symm
  have hS₁_mem : ∀ i : Fin I₁.card,
      ∃ t ∈ activeConstraintSet F xBar, v (e₁ i) ∈ epsSubdiff (F t) ε xBar := fun i ↦ by
    rcases mem_iUnion₂.mp (Finset.mem_filter.mp (e₁ i).2).2.2 with ⟨t, ht, hmem⟩
    exact ⟨t, ht, hmem⟩
  choose tAct htAct hvAct using hS₁_mem
  have hS₂_mem : ∀ j : Fin I₂.card,
      ∃ t ∈ Set.univ \ activeConstraintSet F xBar,
        ∃ zStar ∈ epsSubdiff (erealScale (ρ t) (F t)) ε xBar, ε • zStar = v (e₂ j) := fun j ↦ by
    have h2 : (e₂ j : ι) ∈ I₂ := (e₂ j).2
    have hnot0 : (e₂ j : ι) ∉ I₀ := (Finset.mem_filter.mp h2).2.1
    have hnot1 : (e₂ j : ι) ∉ I₁ := (Finset.mem_filter.mp h2).2.2
    have hnotS0 : v (e₂ j) ∉ S₀ :=
      fun h ↦ hnot0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hnotS1 : v (e₂ j) ∉ S₁ :=
      fun h ↦ hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot0, h⟩)
    rcases hv (e₂ j) with (h0 | h1) | h2_mem
    · exact absurd h0 hnotS0
    · exact absurd h1 hnotS1
    · rcases mem_iUnion₂.mp h2_mem with ⟨t, ht, zStar, hz, hzv⟩
      exact ⟨t, ht, zStar, hz, hzv⟩
  choose tInact htInact zInact hzInact hvInact using hS₂_mem
  let lamAct : Fin I₁.card → ℝ := fun i ↦ μ (e₁ i)
  let lamInact : Fin I₂.card → ℝ := fun j ↦ μ (e₂ j)
  have hsum_lamAct : ∑ i : Fin I₁.card, lamAct i = ∑ k ∈ I₁, μ k := by
    rw [e₁.sum_comp (fun x : I₁ ↦ μ x), Finset.sum_coe_sort]
  have hsum_lamInact : ∑ j : Fin I₂.card, lamInact j = ∑ k ∈ I₂, μ k := by
    rw [e₂.sum_comp (fun x : I₂ ↦ μ x), Finset.sum_coe_sort]
  have hsum_v1 : ∑ k ∈ I₁, μ k • v k = ∑ i : Fin I₁.card, lamAct i • v (e₁ i) := by
    rw [← Finset.sum_coe_sort I₁, ← e₁.sum_comp (fun x : I₁ ↦ μ x • v x)]
  have hsum_v2 :
      ∑ k ∈ I₂, μ k • v k = ∑ j : Fin I₂.card, (ε * lamInact j) • zInact j := by
    rw [← Finset.sum_coe_sort I₂, ← e₂.sum_comp (fun x : I₂ ↦ μ x • v x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hvInact j, smul_smul, mul_comm (lamInact j) ε]
  refine ⟨I₁.card, I₂.card, tAct, tInact, lam0, lamAct, lamInact, htAct, htInact, hlam0_nn,
    fun i ↦ hμ_nn (e₁ i), fun j ↦ hμ_nn (e₂ j), by linarith, ?_⟩
  rw [hsum_v, hsum_v1, hsum_v2]
  refine Set.add_mem_add
    (Set.add_mem_add h0_mem (mem_finset_sum_set Finset.univ fun i _ ↦ ?_))
    (mem_finset_sum_set Finset.univ fun j _ ↦ ?_)
  · exact ⟨v (e₁ i), hvAct i, rfl⟩
  · exact ⟨zInact j, hzInact j, rfl⟩

/-- Necessary approximate-subdifferential KKT optimality condition for the semi-infinite convex
program $\min \{g(x) : f_t(x) \le 0,\, t \in T\}$ allowing $m, n : \mathbb{N}$ (handling both
$T(\bar{x}) = \emptyset$ and $T \setminus T(\bar{x}) = \emptyset$). -/
theorem corollary_semi_infinite_opt {T X : Type*} [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} {g : X → EReal} (hSH : IsCompactUscFamily F) (hg : IsGammaZero g)
    (hF : ∀ t : T, IsGammaZero (F t)) {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    (hxBar_feas : ∀ t : T, F t xBar ≤ 0)
    (hxBar_opt : ∀ z : X, (∀ t : T, F t z ≤ 0) → g xBar ≤ g z)
    {ρ : T → ℝ} (hρ_pos : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, 0 < ρ t)
    (hρ_le : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F xBar, erealScale (ρ t) (F t) xBar)
    {ε : ℝ} (hε : 0 < ε) {U : Set (WeakDual ℝ X)} (hU : U ∈ 𝓝 (0 : WeakDual ℝ X)) :
    ∃ (m n : ℕ) (tAct : Fin m → T) (tInact : Fin n → T)
      (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
      (∀ i, tAct i ∈ activeConstraintSet F xBar) ∧
      (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F xBar) ∧
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
      lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
      (0 : WeakDual ℝ X) ∈
        lam0 • epsSubdiff g ε xBar +
          (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) +
          (∑ j : Fin n, (ε * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) + U := by
  have hcl := zero_mem_closedConvexHull_kkt hSH hg hF hxBar_dom hxBar_feas hxBar_opt
    hρ_pos hρ_le hbdd hε
  rw [closedConvexHull_eq_closure_convexHull, closure_eq_iInter_nhds_zero_add] at hcl
  rcases mem_iInter₂.mp hcl U hU with ⟨w, hw, u, hu, hwu⟩
  obtain ⟨m, n, tAct, tInact, lam0, lamAct, lamInact, htA, htI, h0, hA, hI, hsum, hw_mem⟩ :=
    decompose_convexHull_kkt hg hxBar_dom hε hw
  refine ⟨m, n, tAct, tInact, lam0, lamAct, lamInact, htA, htI, h0, hA, hI, hsum, ?_⟩
  change w + u = 0 at hwu
  rw [← hwu]; exact Set.add_mem_add hw_mem hu

/-- Necessary approximate-subdifferential KKT optimality condition with positive index counts
$1 \le m \wedge 1 \le n$ when both the active constraint set $T(\bar{x})$ and the inactive
constraint set $T \setminus T(\bar{x})$ are nonempty. -/
theorem corollary_semi_infinite_opt_nonempty {T X : Type*} [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} {g : X → EReal} (hSH : IsCompactUscFamily F) (hg : IsGammaZero g)
    (hF : ∀ t : T, IsGammaZero (F t)) {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    (hxBar_feas : ∀ t : T, F t xBar ≤ 0)
    (hxBar_opt : ∀ z : X, (∀ t : T, F t z ≤ 0) → g xBar ≤ g z)
    {ρ : T → ℝ} (hρ_pos : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, 0 < ρ t)
    (hρ_le : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F xBar, erealScale (ρ t) (F t) xBar)
    (htA_ne : (activeConstraintSet F xBar).Nonempty)
    (htI_ne : (Set.univ \ activeConstraintSet F xBar).Nonempty)
    {ε : ℝ} (hε : 0 < ε) {U : Set (WeakDual ℝ X)} (hU : U ∈ 𝓝 (0 : WeakDual ℝ X)) :
    ∃ (m n : ℕ) (tAct : Fin m → T) (tInact : Fin n → T)
      (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
      1 ≤ m ∧ 1 ≤ n ∧
      (∀ i, tAct i ∈ activeConstraintSet F xBar) ∧
      (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F xBar) ∧
      0 ≤ lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
      lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
      (0 : WeakDual ℝ X) ∈
        lam0 • epsSubdiff g ε xBar +
          (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) +
          (∑ j : Fin n, (ε * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) + U := by
  obtain ⟨m, n, tAct, tInact, lam0, lamAct, lamInact, htA, htI, h0, hA, hI, hsum, hmem⟩ :=
    corollary_semi_infinite_opt hSH hg hF hxBar_dom hxBar_feas hxBar_opt
      hρ_pos hρ_le hbdd hε hU
  rcases hmem with ⟨w, ⟨w₀₁, ⟨w₀, hw₀, w₁, hw₁, rfl⟩, w₂, hw₂, rfl⟩, u, hu, hwu0⟩
  change w₀ + w₁ + w₂ + u = 0 at hwu0
  have hpadA :
      ∃ (m' : ℕ) (tAct' : Fin m' → T) (lamAct' : Fin m' → ℝ),
        1 ≤ m' ∧ (∀ i, tAct' i ∈ activeConstraintSet F xBar) ∧ (∀ i, 0 ≤ lamAct' i) ∧
        (∑ i : Fin m', lamAct' i = ∑ i : Fin m, lamAct i) ∧
        w₁ ∈ ∑ i : Fin m', lamAct' i • epsSubdiff (F (tAct' i)) ε xBar := by
    by_cases hm : 1 ≤ m
    · exact ⟨m, tAct, lamAct, hm, htA, hA, rfl, hw₁⟩
    · obtain rfl : m = 0 := by omega
      obtain ⟨t₀, ht₀⟩ := htA_ne
      have hx_t₀ : xBar ∈ effDom (F t₀) :=
        mem_effDom_iff.mpr (lt_of_le_of_lt (hxBar_feas t₀) EReal.zero_lt_top)
      have hw₁_zero : w₁ = 0 := by
        simpa only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_zero] using hw₁
      refine ⟨1, fun _ ↦ t₀, fun _ ↦ 0, le_rfl, fun _ ↦ ht₀, fun _ ↦ le_rfl, by simp, ?_⟩
      rw [hw₁_zero, Fin.sum_univ_one]
      exact zero_mem_zero_smul_set ((hF t₀).epsSubdiff_nonempty hx_t₀ hε)
  have hpadI :
      ∃ (n' : ℕ) (tInact' : Fin n' → T) (lamInact' : Fin n' → ℝ),
        1 ≤ n' ∧ (∀ j, tInact' j ∈ Set.univ \ activeConstraintSet F xBar) ∧
        (∀ j, 0 ≤ lamInact' j) ∧
        (∑ j : Fin n', lamInact' j = ∑ j : Fin n, lamInact j) ∧
        w₂ ∈ ∑ j : Fin n', (ε * lamInact' j) •
          epsSubdiff (erealScale (ρ (tInact' j)) (F (tInact' j))) ε xBar := by
    by_cases hn : 1 ≤ n
    · exact ⟨n, tInact, lamInact, hn, htI, hI, rfl, hw₂⟩
    · obtain rfl : n = 0 := by omega
      obtain ⟨t₁, ht₁⟩ := htI_ne
      have hρ_t₁ : 0 < ρ t₁ := hρ_pos t₁ ht₁
      have hx_t₁ : xBar ∈ effDom (erealScale (ρ t₁) (F t₁)) := by
        rw [effDom_erealScale hρ_t₁.le]
        exact mem_effDom_iff.mpr (lt_of_le_of_lt (hxBar_feas t₁) EReal.zero_lt_top)
      have hw₂_zero : w₂ = 0 := by
        simpa only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_zero] using hw₂
      refine ⟨1, fun _ ↦ t₁, fun _ ↦ 0, le_rfl, fun _ ↦ ht₁, fun _ ↦ le_rfl, by simp, ?_⟩
      rw [hw₂_zero, Fin.sum_univ_one, mul_zero]
      exact zero_mem_zero_smul_set (((hF t₁).erealScale_pos hρ_t₁).epsSubdiff_nonempty hx_t₁ hε)
  obtain ⟨m', tAct', lamAct', hm', htA', hA', hsum_A, hw₁'⟩ := hpadA
  obtain ⟨n', tInact', lamInact', hn', htI', hI', hsum_I, hw₂'⟩ := hpadI
  refine ⟨m', n', tAct', tInact', lam0, lamAct', lamInact', hm', hn', htA', htI', h0, hA', hI',
    ?_, ?_⟩
  · rw [hsum_A, hsum_I]; exact hsum
  · rw [← hwu0]; exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hw₀ hw₁') hw₂') hu

/-- Perturbed KKT optimality condition guaranteeing strict positivity $0 < \lambda_0$ for any
$\varepsilon > 0$ and any $U \in \mathcal{N}$ via convex perturbation inside $U$. -/
theorem corollary_semi_infinite_opt_pos {T X : Type*} [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} {g : X → EReal} (hSH : IsCompactUscFamily F) (hg : IsGammaZero g)
    (hF : ∀ t : T, IsGammaZero (F t)) {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    (hxBar_feas : ∀ t : T, F t xBar ≤ 0)
    (hxBar_opt : ∀ z : X, (∀ t : T, F t z ≤ 0) → g xBar ≤ g z)
    {ρ : T → ℝ} (hρ_pos : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, 0 < ρ t)
    (hρ_le : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F xBar, erealScale (ρ t) (F t) xBar)
    {ε : ℝ} (hε : 0 < ε) {U : Set (WeakDual ℝ X)} (hU : U ∈ 𝓝 (0 : WeakDual ℝ X)) :
    ∃ (m n : ℕ) (tAct : Fin m → T) (tInact : Fin n → T)
      (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
      (∀ i, tAct i ∈ activeConstraintSet F xBar) ∧
      (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F xBar) ∧
      0 < lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
      lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
      (0 : WeakDual ℝ X) ∈
        lam0 • epsSubdiff g ε xBar +
          (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) +
          (∑ j : Fin n, (ε * lamInact j) •
            epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) + U := by
  obtain ⟨V, hV_nhds, hVV⟩ := exists_nhds_zero_half hU
  obtain ⟨m, n, tAct, tInact, lam0, lamAct, lamInact, htA, htI, h0, hA, hI, hsum, hmem⟩ :=
    corollary_semi_infinite_opt hSH hg hF hxBar_dom hxBar_feas hxBar_opt
      hρ_pos hρ_le hbdd hε hV_nhds
  rcases hmem with ⟨w, ⟨w₀₁, ⟨w₀, hw₀, w₁, hw₁, rfl⟩, w₂, hw₂, rfl⟩, u, huV, hwu0⟩
  change w₀ + w₁ + w₂ + u = 0 at hwu0
  obtain ⟨z₀, hz₀⟩ := hg.epsSubdiff_nonempty hxBar_dom hε
  set diffVec : WeakDual ℝ X := (w₀ + w₁ + w₂) - z₀
  have hcont : Continuous (fun δ : ℝ ↦ δ • diffVec) := continuous_id.smul continuous_const
  have hnhds : ∀ᶠ δ : ℝ in 𝓝 0, δ • diffVec ∈ V :=
    hcont.continuousAt.eventually (by simpa using hV_nhds)
  rcases (Filter.eventually_and.mpr ⟨hnhds, eventually_lt_nhds zero_lt_one⟩).exists_gt
      (a := 0) with ⟨δ, hδ_pos, hδV, hδ1⟩
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  set lam0' : ℝ := (1 - δ) * lam0 + δ
  set lamAct' : Fin m → ℝ := fun i ↦ (1 - δ) * lamAct i
  set lamInact' : Fin n → ℝ := fun j ↦ (1 - δ) * lamInact j
  have hlam0'_pos : 0 < lam0' := by dsimp [lam0']; nlinarith
  have hsum' : lam0' + ∑ i : Fin m, lamAct' i + ∑ j : Fin n, lamInact' j = 1 := by
    dsimp [lam0', lamAct', lamInact']; rw [← Finset.mul_sum, ← Finset.mul_sum]; nlinarith
  have hw₀' : (1 - δ) • w₀ + δ • z₀ ∈ lam0' • epsSubdiff g ε xBar := by
    rcases hw₀ with ⟨g₀, hg₀, rfl⟩
    set θ : ℝ := ((1 - δ) * lam0) / lam0'
    have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg h1δ_pos.le h0) hlam0'_pos.le
    have h1θ0 : 0 ≤ δ / lam0' := div_nonneg hδ_pos.le hlam0'_pos.le
    have hθ_sum : θ + δ / lam0' = 1 := by dsimp [θ, lam0']; field_simp [hlam0'_pos.ne']
    refine ⟨θ • g₀ + (δ / lam0') • z₀, (convex_epsSubdiff g ε xBar) hg₀ hz₀ hθ0 h1θ0 hθ_sum, ?_⟩
    dsimp only; rw [smul_add, smul_smul, smul_smul, smul_smul]
    dsimp [θ]; rw [mul_div_cancel₀ _ hlam0'_pos.ne', mul_div_cancel₀ _ hlam0'_pos.ne']
  have hw₁' :
      (1 - δ) • w₁ ∈ ∑ i : Fin m, lamAct' i • epsSubdiff (F (tAct i)) ε xBar := by
    have hsmul_sum :
        (1 - δ) • (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) =
          ∑ i : Fin m, lamAct' i • epsSubdiff (F (tAct i)) ε xBar := by
      rw [smul_finset_sum_set]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [← hsmul_sum]; exact Set.smul_mem_smul_set hw₁
  have hw₂' : (1 - δ) • w₂ ∈
      ∑ j : Fin n, (ε * lamInact' j) •
        epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar := by
    have hsmul_sum :
        (1 - δ) • (∑ j : Fin n, (ε * lamInact j) •
          epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) =
          ∑ j : Fin n, (ε * lamInact' j) •
            epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar := by
      rw [smul_finset_sum_set]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]; dsimp [lamInact']; ring_nf
    rw [← hsmul_sum]; exact Set.smul_mem_smul_set hw₂
  have h0_eq :
      ((1 - δ) • w₀ + δ • z₀ + (1 - δ) • w₁ + (1 - δ) • w₂) + (u + δ • diffVec) = 0 := by
    have hdiff : (1 - δ) • (w₀ + w₁ + w₂) + δ • z₀ + δ • diffVec = w₀ + w₁ + w₂ := by
      dsimp [diffVec]; module
    calc ((1 - δ) • w₀ + δ • z₀ + (1 - δ) • w₁ + (1 - δ) • w₂) + (u + δ • diffVec)
        = ((1 - δ) • (w₀ + w₁ + w₂) + δ • z₀ + δ • diffVec) + u := by module
      _ = (w₀ + w₁ + w₂) + u := by rw [hdiff]
      _ = 0 := hwu0
  refine ⟨m, n, tAct, tInact, lam0', lamAct', lamInact', htA, htI, hlam0'_pos,
    fun i ↦ mul_nonneg h1δ_pos.le (hA i), fun j ↦ mul_nonneg h1δ_pos.le (hI j), hsum', ?_⟩
  rw [← h0_eq]
  exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hw₀' hw₁') hw₂')
    (hVV u huV (δ • diffVec) hδV)

/-- Slater strengthening of the semi-infinite KKT optimality condition: under the Slater
condition $\exists x_0 \in X,\ \forall t \in T,\ f_t(x_0) < 0$, (1)
$0 \notin \partial h(\bar{x})$ whenever $T(\bar{x}) \neq \emptyset$, (2) when
$T(\bar{x}) = T$, every approximate KKT tuple for sufficiently small $(\varepsilon, U_0)$ must
satisfy $\lambda_0 > 0$, and (3) for every $\varepsilon > 0$ and $U \in \mathcal{N}$ there
exists an approximate KKT tuple with $\lambda_0 > 0$. -/
theorem corollary_semi_infinite_opt_slater {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} {g : X → EReal} (hSH : IsCompactUscFamily F) (hg : IsGammaZero g)
    (hF : ∀ t : T, IsGammaZero (F t)) {xBar : X} (hxBar_dom : xBar ∈ effDom g)
    (hxBar_feas : ∀ t : T, F t xBar ≤ 0)
    (hxBar_opt : ∀ z : X, (∀ t : T, F t z ≤ 0) → g xBar ≤ g z)
    {ρ : T → ℝ} (hρ_pos : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, 0 < ρ t)
    (hρ_le : ∀ t ∈ Set.univ \ activeConstraintSet F xBar, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t ∈ Set.univ \ activeConstraintSet F xBar, erealScale (ρ t) (F t) xBar)
    (hslater : ∃ x₀ : X, ∀ t : T, F t x₀ < 0) :
    ((activeConstraintSet F xBar).Nonempty →
      (0 : WeakDual ℝ X) ∉ subdiff (supFun F) xBar) ∧
    (activeConstraintSet F xBar = Set.univ →
      ∃ ε₀ ∈ Set.Ioi (0 : ℝ), ∃ U₀ ∈ 𝓝 (0 : WeakDual ℝ X),
        ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ (m : ℕ) (tAct : Fin m → T)
          (lam0 : ℝ) (lamAct : Fin m → ℝ),
          (∀ i, tAct i ∈ activeConstraintSet F xBar) →
          0 ≤ lam0 → (∀ i, 0 ≤ lamAct i) →
          lam0 + ∑ i : Fin m, lamAct i = 1 →
          (0 : WeakDual ℝ X) ∈
            lam0 • epsSubdiff g ε xBar +
              (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) + U₀ →
          0 < lam0) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ {U : Set (WeakDual ℝ X)}, U ∈ 𝓝 (0 : WeakDual ℝ X) →
      ∃ (m n : ℕ) (tAct : Fin m → T) (tInact : Fin n → T)
        (lam0 : ℝ) (lamAct : Fin m → ℝ) (lamInact : Fin n → ℝ),
        (∀ i, tAct i ∈ activeConstraintSet F xBar) ∧
        (∀ j, tInact j ∈ Set.univ \ activeConstraintSet F xBar) ∧
        0 < lam0 ∧ (∀ i, 0 ≤ lamAct i) ∧ (∀ j, 0 ≤ lamInact j) ∧
        lam0 + ∑ i : Fin m, lamAct i + ∑ j : Fin n, lamInact j = 1 ∧
        (0 : WeakDual ℝ X) ∈
          lam0 • epsSubdiff g ε xBar +
            (∑ i : Fin m, lamAct i • epsSubdiff (F (tAct i)) ε xBar) +
            (∑ j : Fin n, (ε * lamInact j) •
              epsSubdiff (erealScale (ρ (tInact j)) (F (tInact j))) ε xBar) + U) := by
  have hnot_sub : (activeConstraintSet F xBar).Nonempty →
      (0 : WeakDual ℝ X) ∉ subdiff (supFun F) xBar := by
    rintro ⟨t₁, ht₁⟩ h0
    rcases hslater with ⟨x₀, hx₀⟩
    obtain ⟨t₂, ht₂⟩ := hSH.activeSet_nonempty x₀
    have hsup_xBar : supFun F xBar = 0 := by
      rw [supFun_apply]
      exact le_antisymm (iSup_le hxBar_feas)
        (mem_activeConstraintSet_iff.mp ht₁ ▸ le_iSup (fun t ↦ F t xBar) t₁)
    have hsup_x₀ : supFun F x₀ < 0 := by rw [← mem_activeSet_iff.mp ht₂]; exact hx₀ t₂
    exact not_lt_of_ge ((zero_mem_subdiff_iff_forall_le.mp h0).2.2 x₀) (hsup_xBar ▸ hsup_x₀)
  refine ⟨hnot_sub, fun hT ↦ ?_, fun {ε} hε {U} hU ↦
    corollary_semi_infinite_opt_pos hSH hg hF hxBar_dom hxBar_feas hxBar_opt
      hρ_pos hρ_le hbdd hε hU⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have ht₀ : t₀ ∈ activeConstraintSet F xBar := hT ▸ mem_univ t₀
  have hsup_xBar : supFun F xBar = 0 := by
    rw [supFun_apply]
    exact le_antisymm (iSup_le hxBar_feas)
      (mem_activeConstraintSet_iff.mp ht₀ ▸ le_iSup (fun t ↦ F t xBar) t₀)
  have hxBar_sup : xBar ∈ effDom (supFun F) := by
    rw [mem_effDom_iff, hsup_xBar]; exact EReal.zero_lt_top
  have hact_eq : activeSet F xBar = Set.univ := by
    ext t; simp only [mem_activeSet_iff, mem_univ, iff_true]
    exact (mem_activeConstraintSet_iff.mp (hT ▸ mem_univ t)).trans hsup_xBar.symm
  have h0_not := hnot_sub ⟨t₀, ht₀⟩
  rw [corollary_brondsted_active hSH hF hxBar_sup hact_eq] at h0_not
  simp only [mem_iInter, mem_Ioi, not_forall] at h0_not
  rcases h0_not with ⟨ε₀, hε₀, h0_not_cl⟩
  set C₀ : Set (WeakDual ℝ X) :=
    closedConvexHull ℝ (⋃ t ∈ activeSet F xBar, epsSubdiff (F t) ε₀ xBar)
  have hV_nhds : C₀ᶜ ∈ 𝓝 (0 : WeakDual ℝ X) :=
    isClosed_closedConvexHull.isOpen_compl.mem_nhds h0_not_cl
  set U₀ : Set (WeakDual ℝ X) := -C₀ᶜ
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : WeakDual ℝ X) := by
    have hpre : ((Neg.neg : WeakDual ℝ X → WeakDual ℝ X) ⁻¹' C₀ᶜ) ∈ 𝓝 (0 : WeakDual ℝ X) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by rw [neg_zero]; exact hV_nhds)
    simpa [U₀] using hpre
  refine ⟨ε₀, hε₀, U₀, hU₀_nhds, fun ε hε m tAct lam0 lamAct htAct hlam0 hlamAct hsum hmem ↦ ?_⟩
  refine lt_of_le_of_ne hlam0 ?_
  rintro rfl
  rw [zero_add] at hsum
  rcases hmem with ⟨_, ⟨w₀, hw₀, w₁, hw₁, rfl⟩, u, hu, hwu0⟩
  change w₀ + w₁ + u = 0 at hwu0
  rcases hw₀ with ⟨g₀, _, hg₀_eq⟩
  dsimp only at hg₀_eq
  rw [zero_smul] at hg₀_eq
  rw [← hg₀_eq, zero_add] at hwu0
  have hw₁_conv : w₁ ∈ convexHull ℝ (⋃ t ∈ activeSet F xBar, epsSubdiff (F t) ε₀ xBar) := by
    obtain ⟨v, hv, hv_sum⟩ := exists_mem_finset_sum_set Finset.univ hw₁
    have hex : ∀ i : Fin m,
        ∃ u ∈ ⋃ t ∈ activeSet F xBar, epsSubdiff (F t) ε₀ xBar,
          lamAct i • u = v i := fun i ↦ by
      rcases hv i (Finset.mem_univ i) with ⟨u, hu, huv⟩
      exact ⟨u, mem_biUnion (hact_eq ▸ mem_univ (tAct i)) (epsSubdiff_mono hε.2 hu), huv⟩
    choose u hu_mem hu_eq using hex
    rw [← hv_sum, ← Finset.sum_congr rfl fun i _ ↦ hu_eq i]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hlamAct i) hsum
      fun i _ ↦ subset_convexHull ℝ _ (hu_mem i)
  have hu_mem : -u ∈ C₀ := by
    rw [show -u = w₁ from (eq_neg_of_add_eq_zero_left hwu0).symm]
    exact convexHull_subset_closedConvexHull hw₁_conv
  exact absurd hu_mem (by simpa [U₀] using hu)

end SemiInfiniteOptimization

end Papers.arxiv_2012_04942
end
end
