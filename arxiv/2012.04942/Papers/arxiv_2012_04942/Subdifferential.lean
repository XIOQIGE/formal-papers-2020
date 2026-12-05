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

public import Papers.arxiv_2012_04942.NormalCone
public import Papers.arxiv_2012_04942.FiniteSections
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations

/-!
# Active/Inactive Subdifferential Representations (`arXiv:2012.04942v1`)

Formalizes the active/inactive approximate-subdifferential representation of $\partial f(x)$ free
of finite-dimensional sections $\mathcal{F}(x)$ and normal cones
$\mathrm{N}_{L \cap \mathrm{dom}\,f}(x)$ when $f = \sup_{t \in T} f_t$ attains its minimum at
$x$, together with the strict-inclusion counterexample when minimality fails, under standard Lean
axioms.

## Source correspondence

* Section 4, Theorem 12 (eq. (36), `main.tex` L1306–1489):
  `theorem_t1_subset`, `theorem_t1_eq`, and `theorem_t1`.
* Section 4, Example 1 (`main.tex` L1491–1536): `example_strict_inclusion_of_not_isMinOn`.
* Section 4 bridge theorems (used for Theorem 12 and downstream subdifferential corollaries):
  `mem_subdiff_of_forall_Ioc_closedConvexHull_union`,
  `mem_subdiff_of_forall_Ioc_closedConvexHull_add`,
  `subdiff_supFun_subset_closedConvexHull_union_at_eps`, and
  `subdiff_supFun_subset_closedConvexHull_add_at_eps`.

## Source notes

* The Theorem 12 proof in `main.tex` contains three minor typographical slips: L1438 writes
  $\varepsilon_t$ in place of $\rho_t$, L1477 writes $-M$ in place of $+M$, and L1480 writes
  $f_t$ in place of $f$.
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology VariationalAnalysis
open scoped Pointwise

/-! ### 1. Domain, Halfspace, and Subdifferential Bridge Lemmas -/

section InternalHelpers

private lemma mem_effDom_of_mem_supFun {T X : Type*} {F : T → X → EReal}
    {x : X} (hx : x ∈ effDom (supFun F)) (t : T) : x ∈ effDom (F t) :=
  mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t x) (mem_effDom_iff.mp hx))

private lemma recessionCone_mono_of_nonempty_convex_isClosed {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hAB : A ⊆ B) (hA_ne : A.Nonempty) (hB_conv : Convex ℝ B)
    (hB_cl : IsClosed B) :
    (Set.recessionCone ℝ A : Set E) ⊆ (Set.recessionCone ℝ B : Set E) := by
  intro d hd; obtain ⟨x₀, hx₀⟩ := hA_ne
  exact (mem_recessionCone_iff_exists ⟨x₀, hAB hx₀⟩ hB_conv hB_cl).mpr
    ⟨x₀, hAB hx₀, fun t ht ↦ hAB (Set.mem_recessionCone.mp hd x₀ hx₀ t ht)⟩

private lemma exists_coe_le_of_iInf_gt_bot {T : Type*} {g : T → EReal}
    (htop : ∃ t₀ : T, g t₀ < ⊤) (hbdd : ⊥ < ⨅ t : T, g t) :
    ∃ m : ℝ, ∀ t : T, (m : EReal) ≤ g t := by
  rcases htop with ⟨t₀, ht₀⟩; set infVal : EReal := ⨅ t : T, g t
  have hinf_ne_top : infVal ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (iInf_le g t₀) ht₀)
  refine ⟨infVal.toReal, fun t ↦ ?_⟩
  rw [EReal.coe_toReal hinf_ne_top (ne_of_gt hbdd)]
  exact iInf_le g t

private lemma exists_coe_le_erealScale_of_iInf_gt_bot {T X : Type*} [Nonempty T]
    {F : T → X → EReal} {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    ∃ m : ℝ, ∀ t : T, (m : EReal) ≤ erealScale (ρ t) (F t) x := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have htop_t₀ : erealScale (ρ t₀) (F t₀) x < ⊤ := by
    rw [← mem_effDom_iff, effDom_erealScale (hρ_pos t₀).le]
    exact mem_effDom_of_mem_supFun hx t₀
  exact exists_coe_le_of_iInf_gt_bot ⟨t₀, htop_t₀⟩ hbdd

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

private lemma closedHalfspace_eval_convex_isClosed {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (v : X) (b : ℝ) :
    Convex ℝ {wStar : WeakDual ℝ X | wStar v ≤ b} ∧
      IsClosed {wStar : WeakDual ℝ X | wStar v ≤ b} := by
  have heq : {wStar : WeakDual ℝ X | wStar v ≤ b} = (weakDualPairing X v) ⁻¹' Set.Iic b := by
    ext wStar; simp [weakDualPairing_apply]
  exact ⟨heq ▸ (convex_Iic b).linear_preimage (weakDualPairing X v),
    isClosed_Iic.preimage (WeakDual.eval_continuous v)⟩

private lemma mem_subdiff_of_forall_Ioc_halfspace {T X : Type*} [Nonempty T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {M : ℝ} (hM : 0 ≤ M) {xStar : WeakDual ℝ X}
    (hbound : ∀ y ∈ effDom (supFun F), ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      xStar (y - x) ≤ ((supFun F y).toReal - (supFun F x).toReal + ε) +
        ε * (max ((supFun F y).toReal - (supFun F x).toReal) 0 + M + ε)) :
    xStar ∈ subdiff (supFun F) x := by
  rw [mem_subdiff_iff_toReal (fun z ↦ supFun_ne_bot fun t ↦ (hF t).ne_bot z) hx]
  intro y hy; set df : ℝ := (supFun F y).toReal - (supFun F x).toReal; set dfp : ℝ := max df 0
  by_contra hlt; push Not at hlt
  set δ : ℝ := xStar (y - x) - df; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdfp_nn : 0 ≤ dfp := le_max_right df 0
  set q : ℝ := δ / (2 * (dfp + M + 2)); have hq_pos : 0 < q := div_pos hδ (by linarith)
  set ε : ℝ := min 1 q
  have hbd := hbound y hy ε ⟨lt_min zero_lt_one hq_pos, min_le_left 1 q⟩
  have h1 : ε + ε * (dfp + M + ε) ≤ ε * (dfp + M + 2) := by
    have hle1 : ε ≤ 1 := min_le_left 1 q
    nlinarith [lt_min zero_lt_one hq_pos]
  have h2 : ε * (dfp + M + 2) ≤ q * (dfp + M + 2) :=
    mul_le_mul_of_nonneg_right (min_le_right 1 q) (by linarith)
  have h3 : 2 * (q * (dfp + M + 2)) = δ := by
    dsimp [q]; field_simp [(by linarith : dfp + M + 2 ≠ 0)]
  linarith

private lemma inactive_term_eval_bound {T X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ρ : T → ℝ} (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    {M : ℝ} (hM : ∀ t : T, |(supFun F x).toReal| - M ≤ ρ t * (F t x).toReal)
    {ε : ℝ} {t : T} {zStar : WeakDual ℝ X}
    (hz : zStar ∈ epsSubdiff (erealScale (ρ t) (F t)) ε x)
    {y : X} (hy : y ∈ effDom (supFun F)) :
    zStar (y - x) ≤ max ((supFun F y).toReal - (supFun F x).toReal) 0 + M + ε := by
  have hx_t := mem_effDom_of_mem_supFun hx t; have hy_t := mem_effDom_of_mem_supFun hy t
  have hy_sc : y ∈ effDom (erealScale (ρ t) (F t)) :=
    (effDom_erealScale (hρ_pos t).le (F t)).symm ▸ hy_t
  have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdiff hz hy_sc
  rw [erealScale_apply_of_mem_effDom (hρ_pos t).le (hF t).ne_bot hx_t,
    erealScale_apply_of_mem_effDom (hρ_pos t).le (hF t).ne_bot hy_t,
    EReal.toReal_coe, EReal.toReal_coe] at hsub
  have hfty : (F t y).toReal ≤ (supFun F y).toReal := EReal.toReal_le_toReal
    (le_supFun F t y) ((hF t).ne_bot y) (mem_effDom_iff_ne_top.mp hy)
  set c : ℝ := (supFun F x).toReal; set dfp : ℝ := max ((supFun F y).toReal - c) 0
  have hmul_le : ρ t * (F t y).toReal - ρ t * c ≤ dfp := by
    have h1 : (F t y).toReal - c ≤ dfp := (sub_le_sub_right hfty c).trans (le_max_left _ 0)
    have h2 := mul_le_mul_of_nonneg_left h1 (hρ_pos t).le
    have h3 := (mul_le_mul_of_nonneg_right (hρ_le t) (le_max_right _ 0)).trans_eq (one_mul dfp)
    linarith
  have hc_le : ρ t * c ≤ |c| := (le_abs_self _).trans <| by
    rw [abs_mul, abs_of_pos (hρ_pos t)]
    exact mul_le_of_le_one_left (abs_nonneg c) (hρ_le t)
  linarith [hM t]

private lemma mem_epsSubdiff_supFun_of_active {T X : Type*} [Nonempty T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    {ε : ℝ} {t : T} (ht : t ∈ activeSet F x) {uStar : WeakDual ℝ X}
    (hu : uStar ∈ epsSubdiff (F t) ε x) : uStar ∈ epsSubdiff (supFun F) ε x := by
  rw [mem_epsSubdiff_iff] at hu ⊢
  refine ⟨supFun_ne_bot fun s ↦ (hF s).ne_bot x, hx, fun y ↦ ?_⟩
  rw [← mem_activeSet_iff.mp ht]
  exact (hu.2.2 y).trans (le_supFun F t y)

private lemma normalCone_inter_finDim_eq_recessionCone_split {T X : Type*} [Nonempty T]
    [TopologicalSpace T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) {ε : ℝ} (hε : 0 < ε)
    {L : Submodule ℝ X} (hL_fin : FiniteDimensional ℝ L) (hxL : x ∈ L) :
    normalCone ((L : Set X) ∩ effDom (supFun F)) x =
      (Set.recessionCone ℝ
          (closedConvexHull ℝ
            (((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
              annihilatorSubspace (L : Set X)) ∪
              (⋃ t ∈ Set.univ \ activeSet F x,
                epsSubdiff (erealScale (ρ t) (F t)) ε x))) :
        Set (WeakDual ℝ X)) := by
  classical
  have := hL_fin
  let G : T ⊕ Unit → X → EReal :=
    Sum.elim F (fun _ : Unit ↦ VariationalAnalysis.charIndicator (L : Set X))
  have hG_sh : IsCompactUscFamily G := hSH.sumUnit (VariationalAnalysis.charIndicator (L : Set X))
  have hG_gamma : ∀ s : T ⊕ Unit, IsGammaZero (G s) := by
    rintro (t | _)
    · exact hF t
    · exact isGammaZero_charIndicator ⟨x, hxL⟩ L.convex L.isClosed_of_finiteDimensional
  have hG_dom : effDom (supFun G) = (L : Set X) ∩ effDom (supFun F) := by
    rw [effDom_supFun_sumUnit, effDom_charIndicator, Set.inter_comm]
  have hx_G : x ∈ effDom (supFun G) := hG_dom ▸ ⟨hxL, hx⟩
  let ρ' : T → ℝ := fun t ↦ if t ∈ activeSet F x then (1 : ℝ) else ρ t
  let w : T ⊕ Unit → ℝ := Sum.elim ρ' (fun _ : Unit ↦ (1 : ℝ))
  have hw_pos : ∀ s : T ⊕ Unit, 0 < w s := by
    rintro (t | _)
    · dsimp [w, ρ']; split_ifs; exacts [zero_lt_one, hρ_pos t]
    · exact zero_lt_one
  have hw_le : ∀ s : T ⊕ Unit, w s ≤ 1 := by
    rintro (t | _)
    · dsimp [w, ρ']; split_ifs; exacts [le_rfl, hρ_le t]
    · exact le_rfl
  obtain ⟨m, hm⟩ := exists_coe_le_erealScale_of_iInf_gt_bot hx hρ_pos hbdd
  have hsup_real : supFun F x = ((supFun F x).toReal : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot fun t ↦ (hF t).ne_bot x)).symm
  have hw_bdd : ⊥ < ⨅ s : T ⊕ Unit, erealScale (w s) (G s) x := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (min m (min (supFun F x).toReal 0)))
      (le_iInf fun s ↦ ?_)
    rcases s with t | _
    · dsimp [w, G, ρ']; split_ifs with ht
      · rw [erealScale_one, mem_activeSet_iff.mp ht, hsup_real, EReal.coe_le_coe_iff]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hm t)
    · dsimp [w, G]
      rw [erealScale_one, VariationalAnalysis.charIndicator_of_mem hxL, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hp1 := theorem_p1_eq hG_sh hG_gamma hx_G hw_pos hw_le hw_bdd hε
  rw [hG_dom] at hp1
  have hunion :
      (⋃ s : T ⊕ Unit, epsSubdiff (erealScale (w s) (G s)) ε x) =
        ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
          annihilatorSubspace (L : Set X)) ∪
          (⋃ t ∈ Set.univ \ activeSet F x, epsSubdiff (erealScale (ρ t) (F t)) ε x) := by
    ext vStar
    simp only [mem_iUnion, Sum.exists, mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨t, ht⟩ | ⟨⟨⟩, hu⟩)
      · dsimp [w, G, ρ'] at ht; split_ifs at ht with hact
        · rw [erealScale_one] at ht; exact Or.inl (Or.inl ⟨t, hact, ht⟩)
        · exact Or.inr ⟨t, ⟨mem_univ t, hact⟩, ht⟩
      · dsimp [w, G] at hu
        rw [erealScale_one, ← epsNormalSet_def, epsNormalSet_submodule L hxL hε.le] at hu
        exact Or.inl (Or.inr hu)
    · rintro ((⟨t, hact, ht⟩ | hu) | ⟨t, hact, ht⟩)
      · refine Or.inl ⟨t, ?_⟩; dsimp [w, G, ρ']
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hact h, erealScale_one]
      · refine Or.inr ⟨(), ?_⟩; dsimp [w, G]
        rwa [erealScale_one, ← epsNormalSet_def, epsNormalSet_submodule L hxL hε.le]
      · refine Or.inl ⟨t, ?_⟩; dsimp [w, G, ρ']
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hact.2]
  rwa [hunion] at hp1

end InternalHelpers

/-- Reverse inclusion for the minimizer scaled subdifferential representation: any element in
the intersection over $\varepsilon > 0$ of $\overline{\mathrm{co}}(\bigcup_{t \in T(x)}
\partial_\varepsilon f_t(x) \cup \bigcup_{t \in T \setminus T(x)} \varepsilon
\partial_\varepsilon (\rho_\varepsilon(t) f_t)(x))$ belongs to $\partial f(x)$ when $x$
minimizes $f = \sup_{t \in T} f_t$ globally and $(\rho_\varepsilon(t) f_t)(x)$ satisfies a
uniform lower bound for $\varepsilon \in (0, 1]$. -/
theorem mem_subdiff_of_forall_Ioc_closedConvexHull_union {T X : Type*} [Nonempty T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F))
    (hmin : IsMinOn (supFun F) Set.univ x) {ρ : ℝ → T → ℝ}
    (hρ_pos : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T, 0 < ρ ε t)
    (hρ_le : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T, ρ ε t ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bd : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T,
      |(supFun F x).toReal| - M ≤ ρ ε t * (F t x).toReal)
    {xStar : WeakDual ℝ X}
    (hxStar : xStar ∈ ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ
        ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
          (⋃ t ∈ Set.univ \ activeSet F x,
            ε • epsSubdiff (erealScale (ρ ε t) (F t)) ε x))) :
    xStar ∈ subdiff (supFun F) x := by
  refine mem_subdiff_of_forall_Ioc_halfspace hF hx hM fun y hy ε hε ↦ ?_
  have hε_pos : 0 < ε := hε.1
  set c : ℝ := (supFun F x).toReal
  set df : ℝ := (supFun F y).toReal - c; set dfp : ℝ := max df 0
  have hdf_nn : 0 ≤ df := by
    have hle : supFun F x ≤ supFun F y := hmin (mem_univ y)
    have hsup_bot : ∀ z, supFun F z ≠ ⊥ := fun z ↦ supFun_ne_bot fun t ↦ (hF t).ne_bot z
    rw [← EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) (hsup_bot x),
      ← EReal.coe_toReal (mem_effDom_iff_ne_top.mp hy) (hsup_bot y), EReal.coe_le_coe_iff] at hle
    dsimp [df, c]; linarith
  set b : ℝ := (df + ε) + ε * (dfp + M + ε)
  have hsub :
      (⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
        (⋃ t ∈ Set.univ \ activeSet F x, ε • epsSubdiff (erealScale (ρ ε t) (F t)) ε x) ⊆
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} := by
    rintro wStar (hwA | hwB)
    · rcases mem_iUnion₂.mp hwA with ⟨t, ht, hu⟩
      have hle := toReal_add_sub_le_toReal_of_mem_epsSubdiff
        (mem_epsSubdiff_supFun_of_active hF hx ht hu) hy
      have hpos : 0 ≤ ε * (dfp + M + ε) :=
        mul_nonneg hε_pos.le (by linarith [le_max_right df 0])
      change wStar (y - x) ≤ b; dsimp [b, df, c] at *; linarith
    · rcases mem_iUnion₂.mp hwB with ⟨t, _, zStar, hz, rfl⟩
      have hbd := inactive_term_eval_bound hF hx (hρ_pos ε hε) (hρ_le ε hε) (hM_bd ε hε) hz hy
      change ε * zStar (y - x) ≤ b
      have hmul := mul_le_mul_of_nonneg_left hbd hε_pos.le
      dsimp [b, df, dfp, c] at *; linarith
  obtain ⟨hH_conv, hH_cl⟩ := closedHalfspace_eval_convex_isClosed (y - x) b
  exact closedConvexHull_min hsub hH_conv hH_cl (mem_iInter₂.mp hxStar ε hε_pos)

/-- Reverse inclusion for the general subdifferential representation without minimality: any
element in the intersection over $\varepsilon > 0$ of $\overline{\mathrm{co}}(\bigcup_{t \in
T(x)} \partial_\varepsilon f_t(x) + (\{0\} \cup \bigcup_{t \in T \setminus T(x)} \{0,
\varepsilon\} \partial_\varepsilon (\rho_\varepsilon(t) f_t)(x)))$ belongs to $\partial f(x)$
under a uniform lower bound on $(\rho_\varepsilon(t) f_t)(x)$ for $\varepsilon \in (0, 1]$. -/
theorem mem_subdiff_of_forall_Ioc_closedConvexHull_add {T X : Type*} [Nonempty T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) {ρ : ℝ → T → ℝ}
    (hρ_pos : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T, 0 < ρ ε t)
    (hρ_le : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T, ρ ε t ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bd : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ t : T,
      |(supFun F x).toReal| - M ≤ ρ ε t * (F t x).toReal)
    {xStar : WeakDual ℝ X}
    (hxStar : xStar ∈ ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ
        ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
          insert (0 : WeakDual ℝ X)
            (⋃ t ∈ Set.univ \ activeSet F x,
              ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ ε t) (F t)) ε x))) :
    xStar ∈ subdiff (supFun F) x := by
  refine mem_subdiff_of_forall_Ioc_halfspace hF hx hM fun y hy ε hε ↦ ?_
  have hε_pos : 0 < ε := hε.1
  set c : ℝ := (supFun F x).toReal
  set df : ℝ := (supFun F y).toReal - c; set dfp : ℝ := max df 0
  have hdfp_nn : 0 ≤ dfp := le_max_right df 0
  set b : ℝ := (df + ε) + ε * (dfp + M + ε)
  have hsub :
      (⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
        insert (0 : WeakDual ℝ X)
          (⋃ t ∈ Set.univ \ activeSet F x,
            ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ ε t) (F t)) ε x) ⊆
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} := by
    rintro _ ⟨uStar, huStar, wStar, hwStar, rfl⟩
    rcases mem_iUnion₂.mp huStar with ⟨t, ht, hu⟩
    have hu_le := toReal_add_sub_le_toReal_of_mem_epsSubdiff
      (mem_epsSubdiff_supFun_of_active hF hx ht hu) hy
    have hw_le : wStar (y - x) ≤ ε * (dfp + M + ε) := by
      rcases Set.mem_insert_iff.mp hwStar with rfl | hw_mem
      · change (0 : ℝ) ≤ ε * (dfp + M + ε); exact mul_nonneg hε_pos.le (by positivity)
      · rcases mem_iUnion₂.mp hw_mem with ⟨s, _, lam, hlam, zStar, hz, hzw⟩
        subst hzw
        rcases Set.mem_insert_iff.mp hlam with rfl | hlam_ε
        · dsimp only; rw [zero_smul]; change (0 : ℝ) ≤ ε * (dfp + M + ε)
          exact mul_nonneg hε_pos.le (by positivity)
        · rw [Set.mem_singleton_iff.mp hlam_ε]
          have hbd := inactive_term_eval_bound hF hx (hρ_pos ε hε) (hρ_le ε hε) (hM_bd ε hε) hz hy
          change ε * zStar (y - x) ≤ ε * (dfp + M + ε)
          exact mul_le_mul_of_nonneg_left hbd hε_pos.le
    change uStar (y - x) + wStar (y - x) ≤ b; dsimp [b, df, c] at *; linarith
  obtain ⟨hH_conv, hH_cl⟩ := closedHalfspace_eval_convex_isClosed (y - x) b
  exact closedConvexHull_min hsub hH_conv hH_cl (mem_iInter₂.mp hxStar ε hε_pos)

/-- Fixed-$\varepsilon$ forward inclusion for the active/inactive scaled subdifferential
representation: for any $\varepsilon > 0$ and scaling weights $0 < \rho_t \le 1$ with
$\inf_{t \in T} (\rho_t f_t)(x) > -\infty$, $\partial f(x)$ is contained in
$\overline{\mathrm{co}}(\bigcup_{t \in T(x)} \partial_\varepsilon f_t(x) \cup
\bigcup_{t \in T \setminus T(x)} \varepsilon \partial_\varepsilon (\rho_t f_t)(x))$. -/
theorem subdiff_supFun_subset_closedConvexHull_union_at_eps {T X : Type*} [Nonempty T]
    [TopologicalSpace T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) {ε : ℝ} (hε : 0 < ε) :
    subdiff (supFun F) x ⊆
      closedConvexHull ℝ
        ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
          (⋃ t ∈ Set.univ \ activeSet F x,
            ε • epsSubdiff (erealScale (ρ t) (F t)) ε x)) := by
  set A : Set (WeakDual ℝ X) := ⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x
  set S₂ : Set (WeakDual ℝ X) :=
    ⋃ t ∈ Set.univ \ activeSet F x, epsSubdiff (erealScale (ρ t) (F t)) ε x
  set B : Set (WeakDual ℝ X) :=
    ⋃ t ∈ Set.univ \ activeSet F x, ε • epsSubdiff (erealScale (ρ t) (F t)) ε x
  have hA_ne : A.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hSH.activeSet_nonempty x
    obtain ⟨uStar, huStar⟩ := (hF t₀).epsSubdiff_nonempty (mem_effDom_of_mem_supFun hx t₀) hε
    exact ⟨uStar, mem_biUnion ht₀ huStar⟩
  have hsmul_S₂ : ε • S₂ = B := by
    ext vStar; simp only [S₂, B, Set.mem_smul_set, mem_iUnion₂]
    exact ⟨fun ⟨wStar, ⟨t, ht, hw⟩, hvw⟩ ↦ ⟨t, ht, wStar, hw, hvw⟩,
      fun ⟨t, ht, wStar, hw, hvw⟩ ↦ ⟨wStar, ⟨t, ht, hw⟩, hvw⟩⟩
  intro xStar hxStar; rw [closedConvexHull_eq_closure_convexHull]
  refine mem_closure_of_forall_convex_nhds_zero_two_smul fun U hU_nhds hU_conv ↦ ?_
  obtain ⟨L, hL_mem, hLU⟩ := exists_mem_finDimSubspacesThrough_annihilator_subset (x := x) hU_nhds
  rcases mem_finDimSubspacesThrough_iff.mp hL_mem with ⟨hL_fin, hxL⟩
  set K : Set (WeakDual ℝ X) := annihilatorSubspace (L : Set X)
  have hK_ne : K.Nonempty := ⟨0, zero_mem_annihilatorSubspace (L : Set X)⟩
  have hx_sec := mem_iInter₂.mp (mem_iInter₂.mp
    ((subdiff_supFun_eq_iInter_finDim_active hSH hF hx).subset hxStar) L hL_mem) ε hε
  have hNC := normalCone_inter_finDim_eq_recessionCone_split
    hSH hF hx hρ_pos hρ_le hbdd hε hL_fin hxL
  change normalCone ((L : Set X) ∩ effDom (supFun F)) x =
    (Set.recessionCone ℝ (closedConvexHull ℝ ((A ∪ K) ∪ S₂)) : Set (WeakDual ℝ X)) at hNC
  by_cases hInact : (Set.univ \ activeSet F x).Nonempty
  · obtain ⟨t₁, ht₁⟩ := hInact
    have hx_t₁ : x ∈ effDom (erealScale (ρ t₁) (F t₁)) :=
      (effDom_erealScale (hρ_pos t₁).le (F t₁)).symm ▸ mem_effDom_of_mem_supFun hx t₁
    obtain ⟨w₁, hw₁⟩ := ((hF t₁).erealScale_pos (hρ_pos t₁)).epsSubdiff_nonempty hx_t₁ hε
    have hS₂_ne : S₂.Nonempty := ⟨w₁, mem_biUnion ht₁ hw₁⟩
    have hB_ne : B.Nonempty := ⟨ε • w₁, mem_biUnion ht₁ (Set.smul_mem_smul_set hw₁)⟩
    have hrec1 :
        Set.recessionCone ℝ (closedConvexHull ℝ ((A ∪ K) ∪ S₂)) =
          Set.recessionCone ℝ (closedConvexHull ℝ ((A ∪ K) ∪ B)) := by
      rw [← hsmul_S₂]
      exact recessionCone_closedConvexHull_union_eq_union_smul
        (hA_ne.mono subset_union_left) hS₂_ne hε
    have hAKB : (A ∪ K) ∪ B = A ∪ (B ∪ K) := by ext z; simp only [mem_union]; tauto
    have hrec2 :
        Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ (B ∪ K))) =
          Set.recessionCone ℝ (closedConvexHull ℝ (A ∪ (B + K))) :=
      recessionCone_closedConvexHull_union_add hA_ne hB_ne hK_ne
    rw [hrec1, hAKB, hrec2] at hNC
    have hsub1 : closedConvexHull ℝ (A + normalCone ((L : Set X) ∩ effDom (supFun F)) x) ⊆
        closedConvexHull ℝ (A ∪ (B + K)) := by
      rw [hNC]
      exact closedConvexHull_add_recessionCone_subset
        ((subset_union_left (s := A) (t := B + K)).trans subset_closedConvexHull)
    exact closedConvexHull_union_add_subset_convexHull_add_two_smul
      (zero_mem_annihilatorSubspace _) hLU hU_nhds hU_conv (hsub1 hx_sec)
  · have hS₂_empty : S₂ = ∅ := by
      ext z; simp only [S₂, mem_iUnion₂, mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, _⟩; exact hInact ⟨t, ht⟩
    have hB_empty : B = ∅ := by rw [← hsmul_S₂, hS₂_empty, Set.smul_set_empty]
    rw [hS₂_empty, union_empty, recessionCone_closedConvexHull_union_eq_add hA_ne hK_ne] at hNC
    have hA_sub : A ⊆ closedConvexHull ℝ (A + K) := fun a ha ↦
      subset_closedConvexHull ⟨a, ha, 0, zero_mem_annihilatorSubspace _, add_zero a⟩
    have hsub1 : closedConvexHull ℝ (A + normalCone ((L : Set X) ∩ effDom (supFun F)) x) ⊆
        closedConvexHull ℝ (A + K) := by
      rw [hNC]
      exact closedConvexHull_add_recessionCone_subset hA_sub
    have hmem := closedConvexHull_add_subset_convexHull_add_two_smul hLU hU_nhds hU_conv
      (hsub1 hx_sec)
    rwa [hB_empty, union_empty]

/-- Fixed-$\varepsilon$ forward inclusion for the unminimized active/inactive subdifferential
representation: for any $\varepsilon > 0$ and scaling weights $0 < \rho_t \le 1$ with
$\inf_{t \in T} (\rho_t f_t)(x) > -\infty$, $\partial f(x)$ is contained in
$\overline{\mathrm{co}}(\bigcup_{t \in T(x)} \partial_\varepsilon f_t(x) + (\{0\} \cup
\bigcup_{t \in T \setminus T(x)} \{0, \varepsilon\} \partial_\varepsilon
(\rho_t f_t)(x)))$. -/
theorem subdiff_supFun_subset_closedConvexHull_add_at_eps {T X : Type*} [Nonempty T]
    [TopologicalSpace T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) {ε : ℝ} (hε : 0 < ε) :
    subdiff (supFun F) x ⊆
      closedConvexHull ℝ
        ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
          insert (0 : WeakDual ℝ X)
            (⋃ t ∈ Set.univ \ activeSet F x,
              ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x)) := by
  set A : Set (WeakDual ℝ X) := ⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x
  set S₂ : Set (WeakDual ℝ X) :=
    ⋃ t ∈ Set.univ \ activeSet F x, epsSubdiff (erealScale (ρ t) (F t)) ε x
  set B : Set (WeakDual ℝ X) :=
    ⋃ t ∈ Set.univ \ activeSet F x, ε • epsSubdiff (erealScale (ρ t) (F t)) ε x
  set P : Set (WeakDual ℝ X) :=
    insert (0 : WeakDual ℝ X)
      (⋃ t ∈ Set.univ \ activeSet F x,
        ({(0 : ℝ), ε} : Set ℝ) • epsSubdiff (erealScale (ρ t) (F t)) ε x)
  have hA_ne : A.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hSH.activeSet_nonempty x
    obtain ⟨uStar, huStar⟩ := (hF t₀).epsSubdiff_nonempty (mem_effDom_of_mem_supFun hx t₀) hε
    exact ⟨uStar, mem_biUnion ht₀ huStar⟩
  have h0P : (0 : WeakDual ℝ X) ∈ P := Set.mem_insert 0 _
  have hBP : B ⊆ P := by
    intro z hz; rcases mem_iUnion₂.mp hz with ⟨t, ht, wStar, hw, rfl⟩
    exact Set.mem_insert_of_mem 0
      (mem_biUnion ht ⟨ε, Set.mem_insert_of_mem 0 (Set.mem_singleton ε), wStar, hw, rfl⟩)
  have hsmul_S₂ : ε • S₂ = B := by
    ext vStar; simp only [S₂, B, Set.mem_smul_set, mem_iUnion₂]
    exact ⟨fun ⟨wStar, ⟨t, ht, hw⟩, hvw⟩ ↦ ⟨t, ht, wStar, hw, hvw⟩,
      fun ⟨t, ht, wStar, hw, hvw⟩ ↦ ⟨wStar, ⟨t, ht, hw⟩, hvw⟩⟩
  intro xStar hxStar; rw [closedConvexHull_eq_closure_convexHull]
  refine mem_closure_of_forall_convex_nhds_zero_two_smul fun U hU_nhds hU_conv ↦ ?_
  obtain ⟨L, hL_mem, hLU⟩ := exists_mem_finDimSubspacesThrough_annihilator_subset (x := x) hU_nhds
  rcases mem_finDimSubspacesThrough_iff.mp hL_mem with ⟨hL_fin, hxL⟩
  set K : Set (WeakDual ℝ X) := annihilatorSubspace (L : Set X)
  have hK_ne : K.Nonempty := ⟨0, zero_mem_annihilatorSubspace (L : Set X)⟩
  have hx_sec := mem_iInter₂.mp (mem_iInter₂.mp
    ((subdiff_supFun_eq_iInter_finDim_active hSH hF hx).subset hxStar) L hL_mem) ε hε
  have hNC := normalCone_inter_finDim_eq_recessionCone_split
    hSH hF hx hρ_pos hρ_le hbdd hε hL_fin hxL
  change normalCone ((L : Set X) ∩ effDom (supFun F)) x =
    (Set.recessionCone ℝ (closedConvexHull ℝ ((A ∪ K) ∪ S₂)) : Set (WeakDual ℝ X)) at hNC
  have hrec_sub :
      normalCone ((L : Set X) ∩ effDom (supFun F)) x ⊆
        (Set.recessionCone ℝ (closedConvexHull ℝ ((A + P) + K)) : Set (WeakDual ℝ X)) := by
    by_cases hInact : (Set.univ \ activeSet F x).Nonempty
    · obtain ⟨t₁, ht₁⟩ := hInact
      have hx_t₁ : x ∈ effDom (erealScale (ρ t₁) (F t₁)) :=
        (effDom_erealScale (hρ_pos t₁).le (F t₁)).symm ▸ mem_effDom_of_mem_supFun hx t₁
      obtain ⟨w₁, hw₁⟩ := ((hF t₁).erealScale_pos (hρ_pos t₁)).epsSubdiff_nonempty hx_t₁ hε
      have hS₂_ne : S₂.Nonempty := ⟨w₁, mem_biUnion ht₁ hw₁⟩
      have hB_ne : B.Nonempty := ⟨ε • w₁, mem_biUnion ht₁ (Set.smul_mem_smul_set hw₁)⟩
      have hrec1 :
          Set.recessionCone ℝ (closedConvexHull ℝ ((A ∪ K) ∪ S₂)) =
            Set.recessionCone ℝ (closedConvexHull ℝ (K ∪ (A ∪ B))) := by
        rw [← hsmul_S₂, recessionCone_closedConvexHull_union_eq_union_smul
          (hA_ne.mono subset_union_left) hS₂_ne hε, hsmul_S₂]
        congr 2; ext z; simp only [mem_union]; tauto
      have hrec2 :
          Set.recessionCone ℝ (closedConvexHull ℝ (K ∪ (A ∪ B))) =
            Set.recessionCone ℝ (closedConvexHull ℝ ((A + B) + K)) := by
        rw [recessionCone_closedConvexHull_union_add hK_ne hA_ne hB_ne,
          recessionCone_closedConvexHull_union_eq_add hK_ne (hA_ne.add hB_ne)]
        congr 2; rw [add_comm K (A + B)]
      rw [hrec1, hrec2] at hNC; rw [hNC]
      exact recessionCone_mono_of_nonempty_convex_isClosed
        ((closedConvexHull ℝ).monotone (Set.add_subset_add_right (Set.add_subset_add_left hBP)))
        (((hA_ne.add hB_ne).add hK_ne).mono subset_closedConvexHull)
        convex_closedConvexHull isClosed_closedConvexHull
    · have hS₂_empty : S₂ = ∅ := by
        ext z; simp only [S₂, mem_iUnion₂, mem_empty_iff_false, iff_false]
        rintro ⟨t, ht, _⟩; exact hInact ⟨t, ht⟩
      rw [hS₂_empty, union_empty, recessionCone_closedConvexHull_union_eq_add hA_ne hK_ne] at hNC
      rw [hNC]
      have hAK_sub : A + K ⊆ (A + P) + K :=
        Set.add_subset_add_right fun a ha ↦ ⟨a, ha, 0, h0P, add_zero a⟩
      exact recessionCone_mono_of_nonempty_convex_isClosed
        ((closedConvexHull ℝ).monotone hAK_sub)
        ((hA_ne.add hK_ne).mono subset_closedConvexHull)
        convex_closedConvexHull isClosed_closedConvexHull
  have hAP_sub : A ⊆ closedConvexHull ℝ ((A + P) + K) := fun a ha ↦
    subset_closedConvexHull ⟨a + 0, ⟨a, ha, 0, h0P, rfl⟩, 0,
      zero_mem_annihilatorSubspace _, by simp⟩
  have hsub1 : closedConvexHull ℝ (A + normalCone ((L : Set X) ∩ effDom (supFun F)) x) ⊆
      closedConvexHull ℝ ((A + P) + K) :=
    ((closedConvexHull ℝ).monotone (Set.add_subset_add_left hrec_sub)).trans
      (closedConvexHull_add_recessionCone_subset hAP_sub)
  exact closedConvexHull_add_subset_convexHull_add_two_smul hLU hU_nhds hU_conv (hsub1 hx_sec)

/-! ### 2. Active/Inactive Representation Under Minimality -/

section Theorem12

/-- Forward inclusion in the active/inactive scaled subdifferential representation: for a compact
upper-semicontinuous $\Gamma_0(X)$ family with $0 < \rho_t \le 1$ and
$\inf_{t \in T} (\rho_t f_t)(x) > -\infty$, $\partial f(x)$ is contained in the intersection over
$\varepsilon > 0$ of $\overline{\mathrm{co}}(\bigcup_{t \in T(x)} \partial_\varepsilon f_t(x) \cup
\bigcup_{t \in T \setminus T(x)} \varepsilon \partial_\varepsilon(\rho_t f_t)(x))$. -/
theorem theorem_t1_subset {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    subdiff (supFun F) x ⊆
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ activeSet F x,
              ε • epsSubdiff (erealScale (ρ t) (F t)) ε x)) :=
  subset_iInter₂ fun _ hε ↦
    subdiff_supFun_subset_closedConvexHull_union_at_eps hSH hF hx hρ_pos hρ_le hbdd
      (mem_Ioi.mp hε)

/-- Equality in the active/inactive scaled subdifferential representation when
$f = \sup_{t \in T} f_t$ attains its global minimum at $x$. -/
theorem theorem_t1_eq {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x)
    (hmin : IsMinOn (supFun F) Set.univ x) :
    subdiff (supFun F) x =
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ activeSet F x,
              ε • epsSubdiff (erealScale (ρ t) (F t)) ε x)) := by
  refine Subset.antisymm (theorem_t1_subset hSH hF hx hρ_pos hρ_le hbdd) fun xStar hxStar ↦ ?_
  obtain ⟨m, hm⟩ := exists_coe_le_erealScale_of_iInf_gt_bot hx hρ_pos hbdd
  set c : ℝ := (supFun F x).toReal; set M : ℝ := max 0 (|c| - m)
  refine mem_subdiff_of_forall_Ioc_closedConvexHull_union hF hx hmin
    (fun _ _ ↦ hρ_pos) (fun _ _ ↦ hρ_le) (M := M) (le_max_left 0 _) (fun _ _ t ↦ ?_) hxStar
  have hm_t := hm t
  rw [erealScale_apply_of_mem_effDom (hρ_pos t).le (hF t).ne_bot (mem_effDom_of_mem_supFun hx t),
    EReal.coe_le_coe_iff] at hm_t
  linarith [le_max_right (0 : ℝ) (|c| - m)]

/-- Combined general inclusion and global-minimizer equality for the active/inactive scaled
subdifferential representation of $f = \sup_{t \in T} f_t$ under compact upper-semicontinuous
hypotheses. -/
theorem theorem_t1 {T X : Type*} [Nonempty T] [TopologicalSpace T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {ρ : T → ℝ}
    (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) :
    (subdiff (supFun F) x ⊆
      ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
            (⋃ t ∈ Set.univ \ activeSet F x,
              ε • epsSubdiff (erealScale (ρ t) (F t)) ε x))) ∧
    (IsMinOn (supFun F) Set.univ x →
      subdiff (supFun F) x =
        ⋂ ε ∈ Set.Ioi (0 : ℝ),
          closedConvexHull ℝ
            ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) ∪
              (⋃ t ∈ Set.univ \ activeSet F x,
                ε • epsSubdiff (erealScale (ρ t) (F t)) ε x))) :=
  ⟨theorem_t1_subset hSH hF hx hρ_pos hρ_le hbdd,
    fun hmin ↦ theorem_t1_eq hSH hF hx hρ_pos hρ_le hbdd hmin⟩

end Theorem12

/-! ### 3. Strict Inclusion Without Minimality -/

section Example1

private lemma subdiff_eq_of_ge_and_eqOn_nhds {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X] {f g : X → EReal}
    (hf : IsGammaZero f) {x : X} (hx : x ∈ effDom f) (hfg : ∀ z : X, f z ≤ g z)
    (hU : ∀ᶠ z in 𝓝 x, g z = f z) : subdiff g x = subdiff f x := by
  have hgfx : g x = f x := hU.self_of_nhds
  have hgx_dom : x ∈ effDom g := by rwa [mem_effDom_iff, hgfx, ← mem_effDom_iff]
  refine Subset.antisymm (fun xStar hxStar ↦ ?_) (fun xStar hxStar ↦ ?_)
  · rw [mem_subdiff_iff] at hxStar ⊢
    refine ⟨hf.ne_bot x, hx, fun y ↦ ?_⟩
    by_cases hy : y ∈ effDom f
    · have hcont : Continuous (fun θ : ℝ ↦ x + θ • (y - x)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : (fun θ : ℝ ↦ x + θ • (y - x)) 0 = x := by simp
      have hnhds : ∀ᶠ θ : ℝ in 𝓝 0, g (x + θ • (y - x)) = f (x + θ • (y - x)) :=
        hcont.continuousAt.eventually (by rwa [h0])
      rcases (Filter.eventually_and.mpr ⟨hnhds, eventually_lt_nhds zero_lt_one⟩).exists_gt
          (a := 0) with ⟨θ, hθ_pos, hθ_eq, hθ_lt⟩
      set z : X := x + θ • (y - x)
      have hz_eq : z = (1 - θ) • x + θ • y := by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      have hz_dom : z ∈ effDom f := by
        rw [hz_eq]
        exact hf.convex_effDom hx hy (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (sub_add_cancel 1 θ)
      have hex : (x, (f x).toReal) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        Set.mem_ofPred_eq.mpr (hf.apply_eq_coe_toReal hx).le
      have hey : (y, (f y).toReal) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        Set.mem_ofPred_eq.mpr (hf.apply_eq_coe_toReal hy).le
      have hconv : (f z).toReal ≤ (1 - θ) * (f x).toReal + θ * (f y).toReal := by
        have he := hf.convex_epigraph hex hey
          (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (sub_add_cancel 1 θ)
        rw [Set.mem_ofPred_eq] at he
        simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at he
        rw [← hz_eq, hf.apply_eq_coe_toReal hz_dom, EReal.coe_le_coe_iff] at he; exact he
      have hgz : g z = ((f z).toReal : EReal) := hθ_eq.trans (hf.apply_eq_coe_toReal hz_dom)
      have hsub := hxStar.2.2 z
      rw [hgfx, hf.apply_eq_coe_toReal hx, hgz, show z - x = θ • (y - x) by
        dsimp [z]; rw [add_sub_cancel_left], map_smul, smul_eq_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hsub
      rw [hf.apply_eq_coe_toReal hx, hf.apply_eq_coe_toReal hy, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hmul : θ * xStar (y - x) ≤ θ * ((f y).toReal - (f x).toReal) := by linarith
      linarith [(mul_le_mul_iff_right₀ hθ_pos).mp hmul]
    · have hfy_top : f y = ⊤ := by_contra fun h ↦ hy (mem_effDom_iff_ne_top.mpr h)
      rw [hfy_top]; exact le_top
  · rw [mem_subdiff_iff] at hxStar ⊢
    exact ⟨hgfx ▸ hf.ne_bot x, hgx_dom, fun y ↦ hgfx ▸ (hxStar.2.2 y).trans (hfg y)⟩

/-- Adjoining a constant function $h \equiv f(x) - 1$ when $x$ does not minimize $f$ preserves
all compact upper-semicontinuous and lower-boundedness hypotheses and leaves
$\partial g(x) = \partial f(x)$ unchanged, while placing $0$ in the intersection of closed convex
hulls of active and $\varepsilon$-scaled inactive approximate subdifferentials outside
$\partial g(x)$, yielding a strict inclusion. -/
theorem example_strict_inclusion_of_not_isMinOn {T X : Type*} [Nonempty T] [TopologicalSpace T]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) (hnot : ¬ IsMinOn (supFun F) Set.univ x)
    {ρ : T → ℝ} (hρ_pos : ∀ t : T, 0 < ρ t) (hρ_le : ∀ t : T, ρ t ≤ 1)
    (hbdd : ⊥ < ⨅ t : T, erealScale (ρ t) (F t) x) {ρ₀ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    let G : T ⊕ Unit → X → EReal :=
      Sum.elim F (fun _ : Unit ↦ fun _ : X ↦ (((supFun F x).toReal - 1 : ℝ) : EReal))
    let ρG : T ⊕ Unit → ℝ := Sum.elim ρ (fun _ : Unit ↦ ρ₀)
    IsCompactUscFamily G ∧ (∀ s : T ⊕ Unit, IsGammaZero (G s)) ∧ x ∈ effDom (supFun G) ∧
      (∀ s : T ⊕ Unit, 0 < ρG s) ∧ (∀ s : T ⊕ Unit, ρG s ≤ 1) ∧
      ⊥ < ⨅ s : T ⊕ Unit, erealScale (ρG s) (G s) x ∧
      subdiff (supFun G) x = subdiff (supFun F) x ∧
      (0 : WeakDual ℝ X) ∈
        ⋂ ε ∈ Set.Ioi (0 : ℝ),
          closedConvexHull ℝ
            ((⋃ s ∈ activeSet G x, epsSubdiff (G s) ε x) ∪
              (⋃ s ∈ Set.univ \ activeSet G x,
                ε • epsSubdiff (erealScale (ρG s) (G s)) ε x)) ∧
      (0 : WeakDual ℝ X) ∉ subdiff (supFun G) x ∧
      subdiff (supFun G) x ⊂
        ⋂ ε ∈ Set.Ioi (0 : ℝ),
          closedConvexHull ℝ
            ((⋃ s ∈ activeSet G x, epsSubdiff (G s) ε x) ∪
              (⋃ s ∈ Set.univ \ activeSet G x,
                ε • epsSubdiff (erealScale (ρG s) (G s)) ε x)) := by
  let c : ℝ := (supFun F x).toReal
  let h : X → EReal := fun _ : X ↦ ((c - 1 : ℝ) : EReal)
  let G : T ⊕ Unit → X → EReal := Sum.elim F (fun _ : Unit ↦ h)
  let ρG : T ⊕ Unit → ℝ := Sum.elim ρ (fun _ : Unit ↦ ρ₀)
  have hG_sh : IsCompactUscFamily G := hSH.sumUnit h
  have hG_gamma : ∀ s : T ⊕ Unit, IsGammaZero (G s) := by
    rintro (t | _)
    · exact hF t
    · exact @isGammaZero_const X _ _ _ ⟨x⟩ (c - 1)
  have hsup_G : ∀ z : X, supFun G z = max (supFun F z) ((c - 1 : ℝ) : EReal) :=
    supFun_sumUnit F h
  have hsup_F_real : supFun F x = (c : EReal) :=
    (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx)
      (supFun_ne_bot fun t ↦ (hF t).ne_bot x)).symm
  have hlt_x : ((c - 1 : ℝ) : EReal) < supFun F x := by
    rw [hsup_F_real, EReal.coe_lt_coe_iff]; linarith
  have hx_G : x ∈ effDom (supFun G) := by
    rw [mem_effDom_iff, hsup_G x, max_eq_left hlt_x.le, ← mem_effDom_iff]; exact hx
  have hρG_pos : ∀ s : T ⊕ Unit, 0 < ρG s := by
    rintro (t | _); exacts [hρ_pos t, hρ₀_pos]
  have hρG_le : ∀ s : T ⊕ Unit, ρG s ≤ 1 := by
    rintro (t | _); exacts [hρ_le t, hρ₀_le]
  obtain ⟨m, hm⟩ := exists_coe_le_erealScale_of_iInf_gt_bot hx hρ_pos hbdd
  have hG_bdd : ⊥ < ⨅ s : T ⊕ Unit, erealScale (ρG s) (G s) x := by
    refine lt_of_lt_of_le (EReal.bot_lt_coe (min m (ρ₀ * (c - 1)))) (le_iInf fun s ↦ ?_)
    rcases s with t | _
    · exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans (hm t)
    · change ((min m (ρ₀ * (c - 1)) : ℝ) : EReal) ≤ erealScale ρ₀ h x
      rw [erealScale_of_pos hρ₀_pos]
      change ((min m (ρ₀ * (c - 1)) : ℝ) : EReal) ≤ (ρ₀ : EReal) * ((c - 1 : ℝ) : EReal)
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact min_le_right _ _
  have hsup_Γ : IsGammaZero (supFun F) := IsGammaZero.supFun hF ⟨x, hx⟩
  have hU_open : IsOpen {z : X | ((c - 1 : ℝ) : EReal) < supFun F z} :=
    hsup_Γ.lowerSemicontinuous.isOpen_preimage ((c - 1 : ℝ) : EReal)
  have hU_ev : ∀ᶠ z in 𝓝 x, supFun G z = supFun F z := by
    filter_upwards [hU_open.mem_nhds hlt_x] with z hz
    rw [hsup_G z, max_eq_left hz.le]
  have hsub_eq : subdiff (supFun G) x = subdiff (supFun F) x :=
    subdiff_eq_of_ge_and_eqOn_nhds hsup_Γ hx (fun z ↦ (hsup_G z) ▸ le_max_left _ _) hU_ev
  have hinr_not_act : Sum.inr () ∈ Set.univ \ activeSet G x := by
    refine ⟨mem_univ _, fun hact ↦ ?_⟩
    rw [mem_activeSet_iff, hsup_G x, max_eq_left hlt_x.le] at hact
    change ((c - 1 : ℝ) : EReal) = supFun F x at hact
    exact hlt_x.ne hact
  have h0_mem :
      (0 : WeakDual ℝ X) ∈
        ⋂ ε ∈ Set.Ioi (0 : ℝ),
          closedConvexHull ℝ
            ((⋃ s ∈ activeSet G x, epsSubdiff (G s) ε x) ∪
              (⋃ s ∈ Set.univ \ activeSet G x,
                ε • epsSubdiff (erealScale (ρG s) (G s)) ε x)) := by
    refine mem_iInter₂.mpr fun ε hε ↦ subset_closedConvexHull (mem_union_right _ ?_)
    refine mem_biUnion hinr_not_act ⟨(0 : WeakDual ℝ X), ?_, smul_zero ε⟩
    change (0 : WeakDual ℝ X) ∈ epsSubdiff (erealScale ρ₀ h) ε x
    rw [show erealScale ρ₀ h = fun _ : X ↦ ((ρ₀ * (c - 1) : ℝ) : EReal) by
      ext z; rw [erealScale_of_pos hρ₀_pos]; change (ρ₀ : EReal) * ((c - 1 : ℝ) : EReal) = _
      rw [← EReal.coe_mul]]
    rw [epsSubdiff_const _ (mem_Ioi.mp hε).le x]
    exact Set.mem_singleton 0
  have h0_not : (0 : WeakDual ℝ X) ∉ subdiff (supFun G) x := by
    rw [hsub_eq, zero_mem_subdiff_iff_forall_le]
    rintro ⟨_, _, hmin⟩; exact hnot fun y _ ↦ hmin y
  have hsub_subset := theorem_t1_subset hG_sh hG_gamma hx_G hρG_pos hρG_le hG_bdd
  exact ⟨hG_sh, hG_gamma, hx_G, hρG_pos, hρG_le, hG_bdd, hsub_eq, h0_mem, h0_not,
    ssubset_iff_subset_ne.mpr ⟨hsub_subset, fun heq ↦ h0_not (heq ▸ h0_mem)⟩⟩

end Example1

end Papers.arxiv_2012_04942
end
end
