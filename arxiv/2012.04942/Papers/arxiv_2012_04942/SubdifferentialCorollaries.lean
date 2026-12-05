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

public import Papers.arxiv_2012_04942.Subdifferential
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# General and Explicit-Weight Subdifferential Formulas (`arXiv:2012.04942v1`)

Formalizes the active/inactive subdifferential representations of $\partial f(x)$ for
$f = \sup_{t \in T} f_t$ without assuming minimality at $x$, together with the interval
formulation, explicit active/inactive weights eliminating the lower-boundedness hypothesis,
unweighted formulas, and the fully active extended Brøndsted formula, under standard Lean axioms.

## Source correspondence

* Section 4, Theorem 13 (eq. (39), `main.tex` L1538–1570):
  `theorem_t1bis`, `theorem_t1bis_piecewise`.
* Section 4, Remark 2 (`main.tex` L1572–1595): `theorem_t1bis_Icc`.
* Section 4, Corollary 14 (`main.tex` L1776–1839): `corrWeight`, `corrWeight_def`,
  `corrWeight_apply`, `corrWeight_of_mem`, `corrWeight_of_notMem`, `corrWeight_mem_Ioo_of_notMem`,
  `corrWeight_pos`, `corrWeight_le_one`, `corrWeight_bddBelow`, `corollary_corr`,
  `corollary_corr_min`.
* Section 4, Corollary 15 (`main.tex` L1841–1887): `corollary_unweighted_subdiff`,
  `corollary_unweighted_subdiff_min`.
* Section 4, Corollary 16 (`main.tex` L1894–1916): `corollary_brondsted_active`.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology VariationalAnalysis
open scoped Pointwise

/-! ### 1. Internal Domain and Infimum Helpers -/

section InternalHelpers

private lemma mem_effDom_of_mem_supFun {T X : Type*} {F : T → X → EReal}
    {x : X} (hx : x ∈ effDom (supFun F)) (t : T) : x ∈ effDom (F t) :=
  mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t x) (mem_effDom_iff.mp hx))

private lemma exists_coe_le_of_iInf_gt_bot {T : Type*} {g : T → EReal}
    (htop : ∃ t₀ : T, g t₀ < ⊤) (hbdd : ⊥ < ⨅ t : T, g t) :
    ∃ m : ℝ, ∀ t : T, (m : EReal) ≤ g t := by
  rcases htop with ⟨t₀, ht₀⟩; set infVal : EReal := ⨅ t : T, g t
  have hinf_ne_top : infVal ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (iInf_le g t₀) ht₀)
  refine ⟨infVal.toReal, fun t ↦ ?_⟩
  rw [EReal.coe_toReal hinf_ne_top (ne_of_gt hbdd)]
  exact iInf_le g t

end InternalHelpers

/-! ### 2. General Subdifferential Equality Without Minimality -/

section Theorem13

private lemma inactive_pair_eq_piecewise {T X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ρ : T → ℝ} (hρ_pos : ∀ t : T, 0 < ρ t) {ε : ℝ} (hε : 0 < ε) :
    insert (0 : WeakDual ℝ X)
        (⋃ t ∈ Set.univ \ activeSet F x,
          ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x) =
      (by
        classical
        exact if (Set.univ \ activeSet F x).Nonempty then
          ⋃ t ∈ Set.univ \ activeSet F x,
            ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x
        else {(0 : WeakDual ℝ X)}) := by
  classical
  by_cases hne : (Set.univ \ activeSet F x).Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    obtain ⟨t₁, ht₁⟩ := hne
    have hx_sc : x ∈ effDom (erealScale (ρ t₁) (F t₁)) :=
      (effDom_erealScale (hρ_pos t₁).le (F t₁)).symm ▸ mem_effDom_of_mem_supFun hx t₁
    obtain ⟨wStar, hw⟩ := ((hF t₁).erealScale_pos (hρ_pos t₁)).epsSubdiff_nonempty hx_sc hε
    exact Set.insert_eq_of_mem
      (mem_biUnion ht₁ ⟨0, Set.mem_insert 0 {ε}, wStar, hw, zero_smul ℝ wStar⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hempty :
        (⋃ t ∈ Set.univ \ activeSet F x,
          ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x) = ∅ := by
      ext z; simp only [mem_iUnion₂, mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, _⟩; exact hne ⟨t, ht⟩
    rw [hempty]; ext; simp

private lemma closedConvexHull_add_insert_Icc_eq {T X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (A : Set (WeakDual ℝ X)) (P : Set T) (S : T → Set (WeakDual ℝ X))
    {ε : ℝ} (hε : 0 < ε) :
    closedConvexHull ℝ
        (A + insert (0 : WeakDual ℝ X) (⋃ t ∈ P, ({(0 : ℝ), ε} : Set ℝ) • S t)) =
      closedConvexHull ℝ
        (A + insert (0 : WeakDual ℝ X) (⋃ t ∈ P, Set.Icc (0 : ℝ) ε • S t)) := by
  refine Subset.antisymm ((closedConvexHull ℝ).monotone (Set.add_subset_add_left
    (Set.insert_subset_insert (iUnion₂_mono fun t _ ↦ Set.smul_subset_smul_right ?_)))) ?_
  · rintro r (rfl | hr)
    · exact ⟨le_rfl, hε.le⟩
    · rw [Set.mem_singleton_iff.mp hr]; exact ⟨hε.le, le_rfl⟩
  · refine closedConvexHull_min ?_ convex_closedConvexHull isClosed_closedConvexHull
    rintro _ ⟨a, ha, w, hw, rfl⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw_mem
    · exact subset_closedConvexHull ⟨a, ha, 0, Set.mem_insert 0 _, rfl⟩
    · rcases mem_iUnion₂.mp hw_mem with ⟨t, ht, lam, hlam, s, hs, rfl⟩
      set θ : ℝ := lam / ε
      have hθ0 : 0 ≤ θ := div_nonneg hlam.1 hε.le
      have hθ1 : θ ≤ 1 := (div_le_one hε).mpr hlam.2
      have h0_mem : a + (0 : ℝ) • s ∈
          A + insert (0 : WeakDual ℝ X) (⋃ t ∈ P, ({(0 : ℝ), ε} : Set ℝ) • S t) :=
        ⟨a, ha, (0 : ℝ) • s, Set.mem_insert_of_mem 0
          (mem_biUnion ht ⟨0, Set.mem_insert 0 {ε}, s, hs, rfl⟩), rfl⟩
      have hε_mem : a + ε • s ∈
          A + insert (0 : WeakDual ℝ X) (⋃ t ∈ P, ({(0 : ℝ), ε} : Set ℝ) • S t) :=
        ⟨a, ha, ε • s, Set.mem_insert_of_mem 0
          (mem_biUnion ht ⟨ε, Set.mem_insert_of_mem 0 (Set.mem_singleton ε), s, hs, rfl⟩),
          rfl⟩
      have hcomb : a + lam • s = (1 - θ) • (a + (0 : ℝ) • s) + θ • (a + ε • s) := by
        have hθε : θ * ε = lam := div_mul_cancel₀ lam hε.ne'
        rw [smul_add, smul_add, zero_smul, smul_zero, add_zero, smul_smul, hθε]
        calc a + lam • s = (1 - θ + θ) • a + lam • s := by rw [sub_add_cancel, one_smul]
          _ = ((1 - θ) • a + θ • a) + lam • s := by rw [add_smul]
          _ = (1 - θ) • a + (θ • a + lam • s) := by rw [add_assoc]
      dsimp only
      rw [hcomb]
      exact convex_closedConvexHull (subset_closedConvexHull h0_mem)
        (subset_closedConvexHull hε_mem) (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)

/-- Exact subdifferential representation for a compact upper-semicontinuous $\Gamma_0(X)$ family
without assuming minimality at $x$, using `insert 0` to incorporate the empty-inactive-set
convention when $T(x) = T$. -/
theorem theorem_t1bis {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            insert (0 : WeakDual ℝ X)
              (⋃ t ∈ Set.univ \ activeSet F x,
                ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x)) := by
  refine Subset.antisymm (subset_iInter₂ fun _ hε ↦
    subdiff_supFun_subset_closedConvexHull_add_at_eps hSH hF hx hρ_pos hρ_le hbdd
      (mem_Ioi.mp hε)) fun xStar hxStar ↦ ?_
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have htop_t₀ : erealScale (ρ t₀) (F t₀) x < ⊤ := by
    rw [← mem_effDom_iff, effDom_erealScale (hρ_pos t₀).le]
    exact mem_effDom_of_mem_supFun hx t₀
  obtain ⟨m, hm⟩ := exists_coe_le_of_iInf_gt_bot ⟨t₀, htop_t₀⟩ hbdd
  set c : ℝ := (supFun F x).toReal; set M : ℝ := max 0 (|c| - m)
  refine mem_subdiff_of_forall_Ioc_closedConvexHull_add hF hx
    (fun _ _ ↦ hρ_pos) (fun _ _ ↦ hρ_le) (M := M) (le_max_left 0 _)
    (fun _ _ t ↦ ?_) hxStar
  have hm_t := hm t
  rw [erealScale_apply_of_mem_effDom (hρ_pos t).le (hF t).ne_bot
    (mem_effDom_of_mem_supFun hx t), EReal.coe_le_coe_iff] at hm_t
  linarith [le_max_right (0 : ℝ) (|c| - m)]

/-- Piecewise formulation of the general active/inactive subdifferential representation matching
the explicit $\bigcup_{\emptyset} = \{0\}$ convention when $T(x) = T$. -/
theorem theorem_t1bis_piecewise {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            (by
              classical
              exact if (Set.univ \ activeSet F x).Nonempty then
                ⋃ t ∈ Set.univ \ activeSet F x,
                  ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x
              else {(0 : WeakDual ℝ X)})) := by
  rw [theorem_t1bis hSH hF hx hρ_pos hρ_le hbdd]
  refine iInter₂_congr fun ε hε ↦ ?_
  rw [inactive_pair_eq_piecewise hF hx hρ_pos (mem_Ioi.mp hε)]

/-- Replacing $\{0, \varepsilon\}$ by the full closed interval $[0, \varepsilon]$ inside
`closedConvexHull` yields the same characterization of $\partial f(x)$. -/
theorem theorem_t1bis_Icc {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            insert (0 : WeakDual ℝ X)
              (⋃ t ∈ Set.univ \ activeSet F x,
                Set.Icc (0 : ℝ) ε • epsSubdiff (erealScale (ρ t) (F t)) ε x)) := by
  rw [theorem_t1bis hSH hF hx hρ_pos hρ_le hbdd]
  exact iInter₂_congr fun ε hε ↦ closedConvexHull_add_insert_Icc_eq _ _ _ (mem_Ioi.mp hε)

end Theorem13

/-! ### 3. Explicit Weights, Unweighted, and Fully Active Formulas -/

section Corollaries14to16

/-- Explicit active/inactive scaling weight: $1$ on $T(x)$ and
$\varepsilon / (2 f(x) - 2 f_t(x) + \varepsilon)$ on $T \setminus T(x)$. -/
def corrWeight {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X) (t : T) : ℝ := by
  classical
  exact if t ∈ activeSet F x then 1
    else ε / (2 * (supFun F x).toReal - 2 * (F t x).toReal + ε)

/-- Unapplied unfolding equation for `corrWeight`. -/
theorem corrWeight_def {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X) :
    corrWeight F ε x = fun t ↦ by
      classical
      exact if t ∈ activeSet F x then 1
        else ε / (2 * (supFun F x).toReal - 2 * (F t x).toReal + ε) := by rfl

/-- Pointwise evaluation formula for `corrWeight`. -/
@[simp, grind =] theorem corrWeight_apply {T X : Type*} (F : T → X → EReal) (ε : ℝ) (x : X)
    (t : T) :
    corrWeight F ε x t = (by
      classical
      exact if t ∈ activeSet F x then 1
        else ε / (2 * (supFun F x).toReal - 2 * (F t x).toReal + ε)) := by rfl

/-- On the exact active set $T(x)$, `corrWeight` equals $1$. -/
theorem corrWeight_of_mem {T X : Type*} {F : T → X → EReal} {ε : ℝ} {x : X} {t : T}
    (ht : t ∈ activeSet F x) : corrWeight F ε x t = 1 := by
  classical rw [corrWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Outside the exact active set $T(x)$, `corrWeight` equals
$\varepsilon / (2 f(x) - 2 f_t(x) + \varepsilon)$. -/
theorem corrWeight_of_notMem {T X : Type*} {F : T → X → EReal} {ε : ℝ} {x : X} {t : T}
    (ht : t ∉ activeSet F x) :
    corrWeight F ε x t = ε / (2 * (supFun F x).toReal - 2 * (F t x).toReal + ε) := by
  classical rw [corrWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Strict bounds $0 < \rho_t < 1$ for `corrWeight` on $T \setminus T(x)$ when
$x \in \mathrm{dom}\,f$ and $\varepsilon > 0$. -/
theorem corrWeight_mem_Ioo_of_notMem {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) {t : T} (ht : t ∉ activeSet F x) :
    0 < corrWeight F ε x t ∧ corrWeight F ε x t < 1 := by
  have hx_t := mem_effDom_of_mem_supFun hx t
  have hsup_real : supFun F x = ((supFun F x).toReal : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot fun s ↦ (hF s).ne_bot x)).symm
  have hlt_ereal : F t x < supFun F x :=
    lt_of_le_of_ne (le_supFun F t x) fun heq ↦ ht (mem_activeSet_iff.mpr heq)
  rw [(hF t).apply_eq_coe_toReal hx_t, hsup_real, EReal.coe_lt_coe_iff] at hlt_ereal
  set u : ℝ := (supFun F x).toReal - (F t x).toReal
  have hu : 0 < u := sub_pos.mpr hlt_ereal
  have hden : 0 < 2 * u + ε := by linarith
  have hden_eq : 2 * (supFun F x).toReal - 2 * (F t x).toReal + ε = 2 * u + ε := by
    dsimp [u]; ring
  rw [corrWeight_of_notMem ht, hden_eq]
  exact ⟨div_pos hε hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Strict positivity $0 < \rho_t$ of `corrWeight` across all $t \in T$. -/
theorem corrWeight_pos {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (t : T) :
    0 < corrWeight F ε x t := by
  by_cases ht : t ∈ activeSet F x
  · rw [corrWeight_of_mem ht]; exact zero_lt_one
  · exact (corrWeight_mem_Ioo_of_notMem hF hx hε ht).1

/-- Upper bound $\rho_t \le 1$ for `corrWeight` across all $t \in T$. -/
theorem corrWeight_le_one {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (t : T) :
    corrWeight F ε x t ≤ 1 := by
  by_cases ht : t ∈ activeSet F x
  · rw [corrWeight_of_mem ht]
  · exact (corrWeight_mem_Ioo_of_notMem hF hx hε ht).2.le

private lemma corrWeight_pointwise_lower_bound {T X : Type*} [Nonempty T] [AddCommMonoid X]
    [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) (t : T) :
    -|((supFun F x).toReal)| - ε / 2 ≤ corrWeight F ε x t * (F t x).toReal := by
  set b : ℝ := (supFun F x).toReal
  have hsup_real : supFun F x = (b : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot fun s ↦ (hF s).ne_bot x)).symm
  by_cases ht : t ∈ activeSet F x
  · rw [corrWeight_of_mem ht, one_mul]
    have hft : F t x = (b : EReal) := (mem_activeSet_iff.mp ht).trans hsup_real
    rw [(hF t).apply_eq_coe_toReal (mem_effDom_of_mem_supFun hx t),
      EReal.coe_eq_coe_iff] at hft
    linarith [neg_abs_le b]
  · have hpos := corrWeight_pos hF hx hε t
    have hle := corrWeight_le_one hF hx hε t
    set u : ℝ := b - (F t x).toReal
    have hlt : F t x < supFun F x :=
      lt_of_le_of_ne (le_supFun F t x) fun heq ↦ ht (mem_activeSet_iff.mpr heq)
    rw [(hF t).apply_eq_coe_toReal (mem_effDom_of_mem_supFun hx t), hsup_real,
      EReal.coe_lt_coe_iff] at hlt
    have hu : 0 < u := sub_pos.mpr hlt
    have hden : 0 < 2 * u + ε := by linarith
    have hw_eq : corrWeight F ε x t = ε / (2 * u + ε) := by
      rw [corrWeight_of_notMem ht, show 2 * b - 2 * (F t x).toReal + ε = 2 * u + ε by
        dsimp [u]; ring]
    have hwu : corrWeight F ε x t * u ≤ ε / 2 := by
      rw [hw_eq, div_mul_eq_mul_div, div_le_div_iff₀ hden zero_lt_two]; nlinarith
    have hwb : -|b| ≤ corrWeight F ε x t * b := neg_le_of_abs_le (by
      rw [abs_mul, abs_of_pos hpos]; exact mul_le_of_le_one_left (abs_nonneg b) hle)
    have hdecomp : corrWeight F ε x t * (F t x).toReal =
        corrWeight F ε x t * b - corrWeight F ε x t * u := by dsimp [u]; ring
    linarith

/-- Uniform lower bound $\inf_{t \in T} (\rho_t f_t)(x) > -\infty$ for `corrWeight` at any
$x \in \mathrm{dom}\,f$ and $\varepsilon > 0$. -/
theorem corrWeight_bddBelow {T X : Type*} [Nonempty T] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) {x : X}
    (hx : x ∈ effDom (supFun F)) {ε : ℝ} (hε : 0 < ε) :
    ⊥ < ⨅ t : T, erealScale (corrWeight F ε x t) (F t) x := by
  refine lt_of_lt_of_le (EReal.bot_lt_coe (-|(supFun F x).toReal| - ε / 2))
    (le_iInf fun t ↦ ?_)
  rw [erealScale_apply_of_mem_effDom (corrWeight_pos hF hx hε t).le (hF t).ne_bot
    (mem_effDom_of_mem_supFun hx t), EReal.coe_le_coe_iff]
  exact corrWeight_pointwise_lower_bound hF hx hε t

/-- Unconditional active/inactive subdifferential formula using the explicit weights
`corrWeight F ε x`, removing the lower-boundedness hypothesis
$\inf_{t \in T} (\rho_t f_t)(x) > -\infty$. -/
theorem corollary_corr {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            insert (0 : WeakDual ℝ X)
              (⋃ t ∈ Set.univ \ activeSet F x,
                ({(0 : ℝ), ε} : Set ℝ) •
                  epsSubdiff (erealScale (corrWeight F ε x t) (F t)) ε x)) := by
  refine Subset.antisymm (subset_iInter₂ fun ε hε ↦
    subdiff_supFun_subset_closedConvexHull_add_at_eps hSH hF hx
      (corrWeight_pos hF hx (mem_Ioi.mp hε)) (corrWeight_le_one hF hx (mem_Ioi.mp hε))
      (corrWeight_bddBelow hF hx (mem_Ioi.mp hε)) (mem_Ioi.mp hε)) fun xStar hxStar ↦ ?_
  set c : ℝ := (supFun F x).toReal
  refine mem_subdiff_of_forall_Ioc_closedConvexHull_add hF hx
    (fun ε hε ↦ corrWeight_pos hF hx hε.1) (fun ε hε ↦ corrWeight_le_one hF hx hε.1)
    (M := 2 * |c| + 1) (by positivity : 0 ≤ 2 * |c| + 1) (fun ε hε t ↦ ?_) hxStar
  have hpt := corrWeight_pointwise_lower_bound hF hx hε.1 t
  have hε1 : ε ≤ 1 := hε.2
  dsimp [c] at hpt ⊢; linarith [abs_nonneg c]

/-- Minimizer specialization of the unconditional subdifferential formula with explicit
active/inactive weights `corrWeight F ε x`. -/
theorem corollary_corr_min {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) (hmin : IsMinOn (supFun F) Set.univ x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ activeSet F x,
              ε • epsSubdiff (erealScale (corrWeight F ε x t) (F t)) ε x)) := by
  refine Subset.antisymm (subset_iInter₂ fun ε hε ↦
    subdiff_supFun_subset_closedConvexHull_union_at_eps hSH hF hx
      (corrWeight_pos hF hx (mem_Ioi.mp hε)) (corrWeight_le_one hF hx (mem_Ioi.mp hε))
      (corrWeight_bddBelow hF hx (mem_Ioi.mp hε)) (mem_Ioi.mp hε)) fun xStar hxStar ↦ ?_
  set c : ℝ := (supFun F x).toReal
  refine mem_subdiff_of_forall_Ioc_closedConvexHull_union hF hx hmin
    (fun ε hε ↦ corrWeight_pos hF hx hε.1) (fun ε hε ↦ corrWeight_le_one hF hx hε.1)
    (M := 2 * |c| + 1) (by positivity : 0 ≤ 2 * |c| + 1) (fun ε hε t ↦ ?_) hxStar
  have hpt := corrWeight_pointwise_lower_bound hF hx hε.1 t
  have hε1 : ε ≤ 1 := hε.2
  dsimp [c] at hpt ⊢; linarith [abs_nonneg c]

/-- Unweighted active/inactive subdifferential representation without minimality when
$\inf_{t \in T} f_t(x) > -\infty$. -/
theorem corollary_unweighted_subdiff {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) (hbdd : ⊥ < ⨅ t : T, F t x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            insert (0 : WeakDual ℝ X)
              (⋃ t ∈ Set.univ \ activeSet F x,
                ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (F t) ε x)) := by
  simpa only [erealScale_one] using
    theorem_t1bis hSH hF hx (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
      (by simpa only [erealScale_one] using hbdd)

/-- Unweighted active/inactive subdifferential representation when
$\inf_{t \in T} f_t(x) > -\infty$ and $f$ attains its global minimum at $x$. -/
theorem corollary_unweighted_subdiff_min {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) (hbdd : ⊥ < ⨅ t : T, F t x)
    (hmin : IsMinOn (supFun F) Set.univ x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ activeSet F x, ε • epsSubdiff (F t) ε x)) := by
  simpa only [erealScale_one] using
    theorem_t1_eq hSH hF hx (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
      (by simpa only [erealScale_one] using hbdd) hmin

/-- Extended Brøndsted active-set subdifferential formula when every index is active at $x$
($T(x) = T$). -/
theorem corollary_brondsted_active {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) (hT : activeSet F x = Set.univ) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ (⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) := by
  have hsup_real : supFun F x = ((supFun F x).toReal : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot fun s ↦ (hF s).ne_bot x)).symm
  have hbdd : ⊥ < ⨅ t : T, F t x := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (supFun F x).toReal) (le_iInf fun t ↦ ?_)
    have ht : t ∈ activeSet F x := hT ▸ mem_univ t
    rw [(mem_activeSet_iff.mp ht).trans hsup_real]
  have hsdiff : Set.univ \ activeSet F x = ∅ := by rw [hT, Set.sdiff_self]
  simpa [hsdiff] using corollary_unweighted_subdiff hSH hF hx hbdd

end Corollaries14to16

end Papers.arxiv_2012_04942
end
end
