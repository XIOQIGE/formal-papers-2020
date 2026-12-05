module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Correa, A. Hantoute, M. A. López,
   "Alternative representations of the normal cone to the domain of supremum functions and
   subdifferential calculus", arXiv:2012.04942v1, https://arxiv.org/abs/2012.04942v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import Papers.arxiv_2012_04942.Envelopes
public import Papers.arxiv_2012_04942.Polarity
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Approximate Subdifferential, Directional Derivative, and Positive-Part Calculus

Formalizes the weak-* Fenchel conjugate, $\varepsilon$-subdifferential, exact subdifferential,
approximate directional derivative, and positive-part $\varepsilon$-subdifferential calculus of
Sections 2, 3, and 4 of Correa, Hantoute, and López (`arXiv:2012.04942v1`) under standard Lean
axioms.

## Source correspondence

* Section 2 (`main.tex` L404–438): `fenchelConj`, `epsSubdiff` (eq. (9)), `subdiff`,
  `mem_epsSubdiff_iff_add_fenchelConj_le` (eq. (11)), `subdiff_eq_iInter_pos_epsSubdiff`
  (eq. (12)), `epsNormalSet`, and shift/scaling/subspace calculus (`main.tex` L1232–1242, L1351,
  L1506, L1615).
* Lemma 1 (eq. (13), `main.tex` L442–493): `lemma_lemvo_self`, `lemma_lemvo_posPart`, and
  `lemma_lemvo`.
* Directional derivative and recession formula (`main.tex` L416–420, L926–947): `epsDirDeriv`,
  `effDom_epsDirDeriv`, `IsGammaZero.effDom_epsDirDeriv`, `supportFun_epsSubdiff_eq_epsDirDeriv`,
  `effDom_supportFun_epsSubdiff`, and `normalCone_effDom_eq_recessionCone_epsSubdiff` (eq. (10)).
* Lemma 4 (eq. (21), `main.tex` L619–722): `epsSubdiff_posPartFun_eq_biUnion`,
  `epsSubdiff_posPartFun_eq_biUnion_of_nonpos`, and `subdiff_posPartFun_eq_biUnion`. -/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology TauCeti VariationalAnalysis
open scoped Pointwise

private lemma nonpos_of_forall_pos_mul_le {a : ℝ} (b : ℝ) (h : ∀ t : ℝ, 0 < t → t * a ≤ b) :
    a ≤ 0 := by
  by_contra ha; push Not at ha; set t : ℝ := (max b 0 + 1) / a
  have hle := h t (div_pos (by positivity) ha)
  rw [div_mul_cancel₀ _ ha.ne'] at hle; linarith [le_max_left b 0]

private lemma eq_zero_of_forall_mul_le {a : ℝ} (b : ℝ) (h : ∀ t : ℝ, t * a ≤ b) : a = 0 :=
  le_antisymm (nonpos_of_forall_pos_mul_le b fun t _ ↦ h t)
    (neg_nonpos.mp <| nonpos_of_forall_pos_mul_le b fun t _ ↦ by have := h (-t); linarith)

private lemma prod_clm_apply (φ : (ℝ × ℝ) →L[ℝ] ℝ) (u v : ℝ) :
    φ (u, v) = φ (1, 0) * u + φ (0, 1) * v := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm u, mul_comm v]

private lemma toReal_posPartFun_of_mem_effDom {Y : Type*} {f : Y → EReal} (hbot : ∀ z, f z ≠ ⊥)
    {y : Y} (hy : y ∈ effDom f) : (posPartFun f y).toReal = max (f y).toReal 0 := by
  have hfy := (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hy) (hbot y)).symm
  conv_lhs => rw [posPartFun_apply, hfy, ← EReal.coe_zero]
  rcases le_total (f y).toReal 0 with hle | hge
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr hle), max_eq_right hle, EReal.toReal_coe]
  · rw [max_eq_left (EReal.coe_le_coe_iff.mpr hge), max_eq_left hge, EReal.toReal_coe]

private lemma ereal_diff_quot_eq_top_of_eq_top {t : ℝ} (ht : 0 < t) {u : EReal} (hu : u = ⊤)
    (r ε : ℝ) : ((t⁻¹ : ℝ) : EReal) * (u - (r : EReal) + (ε : EReal)) = ⊤ := by
  subst hu; have h1 : (⊤ : EReal) - (r : EReal) = ⊤ := by
    change (⊤ : EReal) + (-(r : EReal)) = ⊤
    rw [← EReal.coe_neg]; exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
  rw [h1, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-! ### 1. Approximate Directional Derivative -/

/-- Approximate directional derivative $\inf_{t > 0} t^{-1}(f(x + t d) - f(x) + \varepsilon)$. -/
def epsDirDeriv (f : X → EReal) (ε : ℝ) (x d : X) : EReal := sInf {q : EReal | ∃ t : ℝ, 0 < t ∧
  q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - ((f x).toReal : EReal) + (ε : EReal))}
/-- Unapplied unfolding equation for `epsDirDeriv`. -/
theorem epsDirDeriv_def (f : X → EReal) (ε : ℝ) (x : X) :
    epsDirDeriv f ε x = fun d ↦ sInf {q : EReal | ∃ t : ℝ, 0 < t ∧
      q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - ((f x).toReal : EReal) + (ε : EReal))} := by rfl
/-- Pointwise evaluation formula for `epsDirDeriv`. -/
@[simp, grind =] theorem epsDirDeriv_apply (f : X → EReal) (ε : ℝ) (x d : X) :
    epsDirDeriv f ε x d = sInf {q : EReal | ∃ t : ℝ, 0 < t ∧
      q = ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - ((f x).toReal : EReal) + (ε : EReal))} := by rfl
/-- Difference-quotient upper bound for `epsDirDeriv` at $t > 0$. -/
theorem epsDirDeriv_le_of_pos (f : X → EReal) (ε : ℝ) (x d : X) {t : ℝ} (ht : 0 < t) :
    epsDirDeriv f ε x d ≤
      ((t⁻¹ : ℝ) : EReal) * (f (x + t • d) - ((f x).toReal : EReal) + (ε : EReal)) :=
  sInf_le ⟨t, ht, rfl⟩
/-- Effective domain $\mathrm{dom}(f'_\varepsilon(x; \cdot)) =
\mathbb{R}_+(\mathrm{dom}\,f - \{x\})$ for $f > -\infty$ and $x \in \mathrm{dom}\,f$. -/
theorem effDom_epsDirDeriv {f : X → EReal} (hbot : ∀ z : X, f z ≠ ⊥) {x : X} (hx : x ∈ effDom f)
    (ε : ℝ) : effDom (epsDirDeriv f ε x) = Set.Ici (0 : ℝ) • (effDom f - {x}) := by
  ext d; rw [mem_effDom_iff, epsDirDeriv_apply, sInf_lt_iff]
  refine ⟨fun ⟨q, ⟨t, ht, hq⟩, hq_lt⟩ ↦ ?_, fun hd ↦ ?_⟩
  · subst hq; have hxd : x + t • d ∈ effDom f := mem_effDom_iff_ne_top.mpr fun htop ↦ by
      rw [ereal_diff_quot_eq_top_of_eq_top ht htop] at hq_lt; exact lt_irrefl _ hq_lt
    refine mem_smul.mpr ⟨t⁻¹, (inv_pos.mpr ht).le, (x + t • d) - x,
      mem_sub.mpr ⟨x + t • d, hxd, x, rfl, rfl⟩, ?_⟩
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  · rcases mem_smul.mp hd with ⟨c, hc, w, hw, rfl⟩
    rcases mem_sub.mp hw with ⟨y, hy, x', hx', rfl⟩; rw [mem_singleton_iff.mp hx']
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · refine ⟨_, ⟨1, zero_lt_one, rfl⟩, ?_⟩
      have hfx := (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) (hbot x)).symm
      rw [zero_smul, smul_zero, add_zero, inv_one, EReal.coe_one, one_mul]
      conv_lhs => arg 1; arg 1; rw [hfx]
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero, zero_add]; exact EReal.coe_lt_top ε
    · refine ⟨_, ⟨c⁻¹, inv_pos.mpr hc_pos, rfl⟩, ?_⟩
      have hpt : x + c⁻¹ • (c • (y - x)) = y := by rw [inv_smul_smul₀ hc_pos.ne', add_sub_cancel]
      have hfy := (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hy) (hbot y)).symm
      rw [hpt]; conv_lhs => arg 2; arg 1; arg 1; rw [hfy]
      rw [inv_inv, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_lt_top _

variable [TopologicalSpace X]

/-- Effective domain of `epsDirDeriv` for $f \in \Gamma_0(X)$ at $x \in \mathrm{dom}\,f$. -/
theorem IsGammaZero.effDom_epsDirDeriv {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hx : x ∈ effDom f) (ε : ℝ) :
    effDom (epsDirDeriv f ε x) = Set.Ici (0 : ℝ) • (effDom f - {x}) :=
  Papers.arxiv_2012_04942.effDom_epsDirDeriv hf.ne_bot hx ε

/-! ### 2. Fenchel Conjugate, Approximate Subdifferential, and Exact Subdifferential -/

/-- Weak-* Fenchel conjugate $f^*$ with respect to `weakDualPairing X`. -/
def fenchelConj (f : X → EReal) : WeakDual ℝ X → EReal := fenchelConjugate (weakDualPairing X) f
/-- Unapplied unfolding equation for `fenchelConj`. -/
theorem fenchelConj_def (f : X → EReal) :
    fenchelConj f = TauCeti.fenchelConjugate (weakDualPairing X) f := by rfl
/-- Pointwise evaluation formula $f^*(x^*) = \sup_{x \in X} (\langle x^*, x \rangle - f(x))$. -/
@[simp, grind =] theorem fenchelConj_apply (f : X → EReal) (xStar : WeakDual ℝ X) :
    fenchelConj f xStar = ⨆ x : X, ((xStar x : EReal) - f x) := by
  rw [fenchelConj_def, fenchelConjugate_apply]; simp [weakDualPairing_apply]
/-- Upper-bound universal property of `fenchelConj`. -/
theorem fenchelConj_le_iff {f : X → EReal} {xStar : WeakDual ℝ X} {a : EReal} :
    fenchelConj f xStar ≤ a ↔ ∀ x : X, (xStar x : EReal) - f x ≤ a := by
  rw [fenchelConj_def, fenchelConjugate_le_iff]; simp [weakDualPairing_apply]
/-- Fenchel–Young lower bound $\langle x^*, x \rangle - f(x) \le f^*(x^*)$. -/
theorem sub_le_fenchelConj (f : X → EReal) (x : X) (xStar : WeakDual ℝ X) :
    (xStar x : EReal) - f x ≤ fenchelConj f xStar :=
  fenchelConj_def f ▸ weakDualPairing_apply x xStar ▸
    sub_le_fenchelConjugate (weakDualPairing X) f x xStar
/-- Fenchel–Moreau biconjugate identity $f^{**} = f$ for $f \in \Gamma_0(X)$. -/
theorem IsGammaZero.biconjugate_eq [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f : X → EReal} (hf : IsGammaZero f) :
    TauCeti.fenchelConjugate (weakDualPairing X).flip (fenchelConj f) = f := by
  rw [fenchelConj_def]; exact fenchelConjugate_flip_fenchelConjugate_eq
    surjective_weakDualPairing_strongDual hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot
/-- Approximate $\varepsilon$-subdifferential $\partial_\varepsilon f(x)$ in `WeakDual ℝ X`. -/
def epsSubdiff (f : X → EReal) (ε : ℝ) (x : X) : Set (WeakDual ℝ X) :=
  epsSubdifferential (weakDualPairing X) f ε x
/-- Unfolding equation for `epsSubdiff`. -/
theorem epsSubdiff_def (f : X → EReal) (ε : ℝ) (x : X) :
    epsSubdiff f ε x = TauCeti.epsSubdifferential (weakDualPairing X) f ε x := by rfl
/-- Membership characterization for `epsSubdiff f ε x`. -/
@[simp, grind =] theorem mem_epsSubdiff_iff {f : X → EReal} {ε : ℝ} {x : X}
    {xStar : WeakDual ℝ X} : xStar ∈ epsSubdiff f ε x ↔
      f x ≠ ⊥ ∧ x ∈ effDom f ∧ ∀ y : X, f x + ((xStar (y - x) - ε : ℝ) : EReal) ≤ f y := by
  rw [epsSubdiff_def, mem_epsSubdifferential_iff, mem_effDom_iff_ne_top]
  simp [weakDualPairing_apply]
/-- Real-valued characterization of `epsSubdiff f ε x` on $\mathrm{dom}\,f$ when $f > -\infty$. -/
theorem mem_epsSubdiff_iff_toReal {f : X → EReal} (hbot : ∀ z : X, f z ≠ ⊥) {x : X}
    (hx : x ∈ effDom f) {ε : ℝ} {xStar : WeakDual ℝ X} : xStar ∈ epsSubdiff f ε x ↔
      ∀ y ∈ effDom f, (f x).toReal + xStar (y - x) - ε ≤ (f y).toReal := by
  rw [epsSubdiff_def, mem_epsSubdifferential_iff_forall_toReal_add_sub_le (weakDualPairing X) hbot
    (mem_effDom_iff_ne_top.mp hx)]; simp only [weakDualPairing_apply, mem_effDom_iff_ne_top]
/-- Real-valued subgradient inequality on $\mathrm{dom}\,f$ for `epsSubdiff f ε x`. -/
theorem toReal_add_sub_le_toReal_of_mem_epsSubdiff {f : X → EReal} {ε : ℝ} {x : X}
    {xStar : WeakDual ℝ X} (h : xStar ∈ epsSubdiff f ε x) {y : X} (hy : y ∈ effDom f) :
    (f x).toReal + xStar (y - x) - ε ≤ (f y).toReal := by
  rw [epsSubdiff_def] at h; simpa [weakDualPairing_apply] using
    toReal_add_sub_le_toReal_of_mem_epsSubdifferential _ h (mem_effDom_iff_ne_top.mp hy)
/-- Outside $\mathrm{dom}\,f$, the $\varepsilon$-subdifferential is empty. -/
theorem epsSubdiff_eq_empty_of_notMem_effDom {f : X → EReal} {x : X} (hx : x ∉ effDom f) (ε : ℝ) :
    epsSubdiff f ε x = ∅ := by
  rw [epsSubdiff_def]; exact epsSubdifferential_eq_empty_of_eq_top _
    (not_ne_iff.mp (mt mem_effDom_iff_ne_top.mpr hx))
/-- Where $f(x) = -\infty$, the $\varepsilon$-subdifferential is empty. -/
theorem epsSubdiff_eq_empty_of_eq_bot {f : X → EReal} {x : X} (hx : f x = ⊥) (ε : ℝ) :
    epsSubdiff f ε x = ∅ := epsSubdiff_def f ε x ▸ epsSubdifferential_eq_empty_of_eq_bot _ hx
/-- For $\varepsilon < 0$, the $\varepsilon$-subdifferential is empty. -/
theorem epsSubdiff_eq_empty_of_neg {ε : ℝ} (hε : ε < 0) (f : X → EReal) (x : X) :
    epsSubdiff f ε x = ∅ := epsSubdiff_def f ε x ▸ epsSubdifferential_eq_empty_of_neg _ hε f x
/-- Any element of `epsSubdiff f ε x` forces $\varepsilon \ge 0$. -/
theorem nonneg_of_mem_epsSubdiff {f : X → EReal} {ε : ℝ} {x : X} {xStar : WeakDual ℝ X}
    (h : xStar ∈ epsSubdiff f ε x) : 0 ≤ ε :=
  nonneg_of_mem_epsSubdifferential _ (epsSubdiff_def f ε x ▸ h)
/-- Monotonicity of `epsSubdiff` in the tolerance $\varepsilon$. -/
theorem epsSubdiff_mono {f : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x : X} :
    epsSubdiff f ε₁ x ⊆ epsSubdiff f ε₂ x := by
  rw [epsSubdiff_def, epsSubdiff_def]; exact epsSubdifferential_mono (weakDualPairing X) hε
/-- Convexity of `epsSubdiff f ε x` in `WeakDual ℝ X`. -/
theorem convex_epsSubdiff (f : X → EReal) (ε : ℝ) (x : X) : Convex ℝ (epsSubdiff f ε x) :=
  epsSubdiff_def f ε x ▸ convex_epsSubdifferential (weakDualPairing X) f ε x
/-- Weak-* closedness of `epsSubdiff f ε x` in `WeakDual ℝ X`. -/
theorem isClosed_epsSubdiff (f : X → EReal) (ε : ℝ) (x : X) : IsClosed (epsSubdiff f ε x) :=
  epsSubdiff_def f ε x ▸ isClosed_epsSubdifferential _ continuous_weakDualPairing_right f ε x
/-- Nonemptiness of $\partial_\varepsilon f(x)$ for $f \in \Gamma_0(X)$, $x \in \mathrm{dom}\,f$,
$\varepsilon > 0$. -/
theorem IsGammaZero.epsSubdiff_nonempty [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f : X → EReal} (hf : IsGammaZero f) {x : X} (hx : x ∈ effDom f)
    {ε : ℝ} (hε : 0 < ε) : (epsSubdiff f ε x).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := nonempty_epsSubdifferential_of_pos
    hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot
    (mem_effDom_iff_ne_top.mp hx) hε
  rw [mem_epsSubdifferential_iff] at hℓ; exact ⟨StrongDual.toWeakDual ℓ,
    mem_epsSubdiff_iff.mpr ⟨hℓ.1, hx, fun y ↦ by simpa using hℓ.2.2 y⟩⟩
/-- Exact convex subdifferential $\partial f(x)$ in `WeakDual ℝ X`. -/
def subdiff (f : X → EReal) (x : X) : Set (WeakDual ℝ X) :=
  subdifferential (weakDualPairing X) f x
/-- Unfolding equation for `subdiff`. -/
theorem subdiff_def (f : X → EReal) (x : X) :
    subdiff f x = TauCeti.subdifferential (weakDualPairing X) f x := by rfl
/-- At tolerance $\varepsilon = 0$, `epsSubdiff` coincides with `subdiff`. -/
@[simp] theorem epsSubdiff_zero (f : X → EReal) (x : X) : epsSubdiff f 0 x = subdiff f x := by
  rw [epsSubdiff_def, subdiff_def, epsSubdifferential_zero]
/-- Membership characterization for `subdiff f x`. -/
@[simp, grind =] theorem mem_subdiff_iff {f : X → EReal} {x : X} {xStar : WeakDual ℝ X} :
    xStar ∈ subdiff f x ↔
      f x ≠ ⊥ ∧ x ∈ effDom f ∧ ∀ y : X, f x + (xStar (y - x) : EReal) ≤ f y := by
  rw [subdiff_def, mem_subdifferential_iff, mem_effDom_iff_ne_top]; simp [weakDualPairing_apply]
/-- Real-valued characterization of `subdiff f x` on $\mathrm{dom}\,f$ when $f > -\infty$. -/
theorem mem_subdiff_iff_toReal {f : X → EReal} (hbot : ∀ z : X, f z ≠ ⊥) {x : X}
    (hx : x ∈ effDom f) {xStar : WeakDual ℝ X} :
    xStar ∈ subdiff f x ↔ ∀ y ∈ effDom f, (f x).toReal + xStar (y - x) ≤ (f y).toReal := by
  rw [subdiff_def, mem_subdifferential_iff_forall_toReal_add_le (weakDualPairing X) hbot
    (mem_effDom_iff_ne_top.mp hx)]; simp only [weakDualPairing_apply, mem_effDom_iff_ne_top]
/-- Inclusion $\partial f(x) \subseteq \partial_\varepsilon f(x)$ for $\varepsilon \ge 0$. -/
theorem subdiff_subset_epsSubdiff {f : X → EReal} {ε : ℝ} (hε : 0 ≤ ε) {x : X} :
    subdiff f x ⊆ epsSubdiff f ε x := by
  rw [subdiff_def, epsSubdiff_def]; exact subdifferential_subset_epsSubdifferential _ hε
/-- Convexity of `subdiff f x` in `WeakDual ℝ X`. -/
theorem convex_subdiff (f : X → EReal) (x : X) : Convex ℝ (subdiff f x) :=
  subdiff_def f x ▸ convex_subdifferential (weakDualPairing X) f x
/-- Weak-* closedness of `subdiff f x` in `WeakDual ℝ X`. -/
theorem isClosed_subdiff (f : X → EReal) (x : X) : IsClosed (subdiff f x) :=
  subdiff_def f x ▸ isClosed_subdifferential _ continuous_weakDualPairing_right f x
/-- Optimality condition $0 \in \partial f(x)$ characterizing global minimizers of $f$. -/
theorem zero_mem_subdiff_iff_forall_le {f : X → EReal} {x : X} :
    (0 : WeakDual ℝ X) ∈ subdiff f x ↔ f x ≠ ⊥ ∧ x ∈ effDom f ∧ ∀ y : X, f x ≤ f y := by
  rw [mem_subdiff_iff]; simp [show ∀ z : X, (0 : WeakDual ℝ X) z = 0 from fun _ ↦ rfl]
/-- The subdifferential of the characteristic indicator of $A$ is the normal cone to $A$. -/
@[simp] theorem subdiff_charIndicator_eq_normalCone (A : Set X) (x : X) :
    subdiff (VariationalAnalysis.charIndicator A) x = normalCone A x := by
  rw [subdiff_def, ← normalCone_eq_subdifferential_charIndicator]
/-- Fenchel–Young characterization of `epsSubdiff` via `fenchelConj`. -/
theorem mem_epsSubdiff_iff_add_fenchelConj_le {f : X → EReal} {ε : ℝ} {x : X}
    {xStar : WeakDual ℝ X} : xStar ∈ epsSubdiff f ε x ↔
      f x ≠ ⊥ ∧ x ∈ effDom f ∧ f x + fenchelConj f xStar ≤ ((xStar x + ε : ℝ) : EReal) := by
  rw [epsSubdiff_def, fenchelConj_def, mem_epsSubdifferential_iff_add_fenchelConjugate_le,
    mem_effDom_iff_ne_top, weakDualPairing_apply]
/-- Intersection formula $\partial f(x) = \bigcap_{\varepsilon > 0} \partial_\varepsilon f(x)$. -/
theorem subdiff_eq_iInter_pos_epsSubdiff (f : X → EReal) (x : X) :
    subdiff f x = ⋂ ε ∈ Set.Ioi (0 : ℝ), epsSubdiff f ε x := by
  ext xStar; simp only [mem_iInter, mem_Ioi, epsSubdiff_def, subdiff_def]
  exact (forall_pos_mem_epsSubdifferential_iff (weakDualPairing X)).symm
/-- Adding a real constant leaves `epsSubdiff` unchanged. -/
theorem epsSubdiff_add_const (f : X → EReal) (c ε : ℝ) (x : X) :
    epsSubdiff (fun z ↦ f z + (c : EReal)) ε x = epsSubdiff f ε x := by
  have heq : (fun z : X ↦ f z + (c : EReal)) =
      fun z ↦ f z + ((weakDualPairing X z (0 : WeakDual ℝ X) + c : ℝ) : EReal) := by
    ext z; rw [weakDualPairing_apply]
    change f z + (c : EReal) = f z + ((0 + c : ℝ) : EReal); rw [zero_add]
  ext xStar; rw [epsSubdiff_def, epsSubdiff_def, heq,
    mem_epsSubdifferential_add_affine_iff (weakDualPairing X) (0 : WeakDual ℝ X) c, sub_zero]
/-- Subtracting a real constant leaves `epsSubdiff` unchanged. -/
theorem epsSubdiff_sub_const (f : X → EReal) (c ε : ℝ) (x : X) :
    epsSubdiff (fun z ↦ f z - (c : EReal)) ε x = epsSubdiff f ε x := by
  have heq : (fun z : X ↦ f z - (c : EReal)) = fun z ↦ f z + ((-c : ℝ) : EReal) := by
    ext z; rw [EReal.coe_neg, sub_eq_add_neg]
  rw [heq, epsSubdiff_add_const]
/-- Adding a real constant leaves `subdiff` unchanged. -/
theorem subdiff_add_const (f : X → EReal) (c : ℝ) (x : X) :
    subdiff (fun z ↦ f z + (c : EReal)) x = subdiff f x := by
  rw [← epsSubdiff_zero, ← epsSubdiff_zero, epsSubdiff_add_const]
/-- Subtracting a real constant leaves `subdiff` unchanged. -/
theorem subdiff_sub_const (f : X → EReal) (c : ℝ) (x : X) :
    subdiff (fun z ↦ f z - (c : EReal)) x = subdiff f x := by
  rw [← epsSubdiff_zero, ← epsSubdiff_zero, epsSubdiff_sub_const]
/-- The $\varepsilon$-subdifferential of a finite constant is $\{0\}$ for $\varepsilon \ge 0$. -/
theorem epsSubdiff_const (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    epsSubdiff (fun _ : X ↦ (c : EReal)) ε x = {(0 : WeakDual ℝ X)} := by
  ext xStar; rw [mem_epsSubdiff_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ DFunLike.ext _ _ fun v ↦ eq_zero_of_forall_mul_le ε fun t ↦ ?_,
    fun hxStar ↦ ?_⟩
  · have hy := h (x + t • v); rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left,
      map_smul, smul_eq_mul] at hy; linarith
  · subst hxStar; refine ⟨EReal.coe_ne_bot c, mem_effDom_iff.mpr (EReal.coe_lt_top c), fun _ ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; change c + (0 - ε) ≤ c; linarith
/-- The exact subdifferential of a finite constant function is $\{0\}$. -/
@[simp] theorem subdiff_const (c : ℝ) (x : X) :
    subdiff (fun _ : X ↦ (c : EReal)) x = {(0 : WeakDual ℝ X)} := by
  rw [← epsSubdiff_zero, epsSubdiff_const c le_rfl x]
/-- Positive scalar homogeneity of `epsSubdiff` under `erealScale` ($c > 0$). -/
theorem epsSubdiff_erealScale_pos {c : ℝ} (hc : 0 < c) (f : X → EReal) (δ : ℝ) (x : X) :
    epsSubdiff (erealScale c f) δ x = c • epsSubdiff f (c⁻¹ * δ) x := by
  by_cases hbot : f x = ⊥
  · have hcbot : erealScale c f x = ⊥ := by
      rw [erealScale_of_pos hc, hbot, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
    rw [epsSubdiff_eq_empty_of_eq_bot hcbot, epsSubdiff_eq_empty_of_eq_bot hbot, smul_set_empty]
  by_cases hdom : x ∈ effDom f
  · have hcdom : x ∈ effDom (erealScale c f) := by rwa [effDom_erealScale hc.le]
    set r : ℝ := (f x).toReal
    have hfx : f x = (r : EReal) := (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hdom) hbot).symm
    have hc_ne_bot : erealScale c f x ≠ ⊥ := by
      rw [erealScale_of_pos hc, hfx, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    have hsc : ∀ (w : ℝ) (y : X), erealScale c f x + ((c * w - δ : ℝ) : EReal) ≤
        erealScale c f y ↔ f x + ((w - c⁻¹ * δ : ℝ) : EReal) ≤ f y := fun w y ↦ by
      rw [erealScale_of_pos hc, erealScale_of_pos hc, hfx, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_add, show ((c * r + (c * w - δ) : ℝ) : EReal) =
          (c : EReal) * ((r + (w - c⁻¹ * δ) : ℝ) : EReal) by
          rw [← EReal.coe_mul]; congr 1; rw [mul_add, mul_sub, mul_inv_cancel_left₀ hc.ne'],
        EReal.coe_mul_le_coe_mul_iff hc]
    ext xStar; rw [mem_epsSubdiff_iff]
    refine ⟨fun ⟨_, _, h⟩ ↦ ⟨c⁻¹ • xStar, mem_epsSubdiff_iff.mpr ⟨hbot, hdom, fun y ↦ ?_⟩,
        smul_inv_smul₀ hc.ne' xStar⟩, fun ⟨yStar, hyStar, hxy⟩ ↦ ?_⟩
    · refine (hsc ((c⁻¹ • xStar) (y - x)) y).mp ?_
      change erealScale c f x + ((c * (c⁻¹ * xStar (y - x)) - δ : ℝ) : EReal) ≤ erealScale c f y
      rw [mul_inv_cancel_left₀ hc.ne']; exact h y
    · subst hxy; rw [mem_epsSubdiff_iff] at hyStar
      exact ⟨hc_ne_bot, hcdom, fun y ↦ (hsc (yStar (y - x)) y).mpr (hyStar.2.2 y)⟩
  · have hcdom : x ∉ effDom (erealScale c f) := by rwa [effDom_erealScale hc.le]
    rw [epsSubdiff_eq_empty_of_notMem_effDom hcdom, epsSubdiff_eq_empty_of_notMem_effDom hdom,
      smul_set_empty]
/-- Scaled-tolerance homogeneity of `epsSubdiff` under `erealScale` ($c > 0$). -/
theorem epsSubdiff_erealScale_mul_pos {c : ℝ} (hc : 0 < c) (f : X → EReal) (ε : ℝ) (x : X) :
    epsSubdiff (erealScale c f) (c * ε) x = c • epsSubdiff f ε x := by
  rw [epsSubdiff_erealScale_pos hc, inv_mul_cancel_left₀ hc.ne']
/-- Shifted scaled-tolerance homogeneity of `epsSubdiff` under `erealScale` ($c > 0$). -/
theorem epsSubdiff_erealScale_add_mul_pos {c : ℝ} (hc : 0 < c) (f : X → EReal) (ε r : ℝ) (x : X) :
    epsSubdiff (erealScale c f) (ε + c * r) x = c • epsSubdiff f (c⁻¹ * ε + r) x := by
  rw [epsSubdiff_erealScale_pos hc, mul_add, inv_mul_cancel_left₀ hc.ne']
/-- Exact subdifferential homogeneity $\partial (c f)(x) = c\,\partial f(x)$ for $c > 0$. -/
theorem subdiff_erealScale_pos {c : ℝ} (hc : 0 < c) (f : X → EReal) (x : X) :
    subdiff (erealScale c f) x = c • subdiff f x := by
  simpa [← epsSubdiff_zero] using epsSubdiff_erealScale_mul_pos hc f 0 x
/-- Approximate normal set $\mathrm{N}_A^\varepsilon(x)$ to $A$ at $x$. -/
def epsNormalSet (A : Set X) (ε : ℝ) (x : X) : Set (WeakDual ℝ X) :=
  epsSubdiff (charIndicator A) ε x
/-- Unfolding equation for `epsNormalSet`. -/
theorem epsNormalSet_def (A : Set X) (ε : ℝ) (x : X) :
    epsNormalSet A ε x = epsSubdiff (VariationalAnalysis.charIndicator A) ε x := by rfl
/-- At $\varepsilon = 0$, `epsNormalSet` reduces to `normalCone`. -/
@[simp] theorem epsNormalSet_zero (A : Set X) (x : X) : epsNormalSet A 0 x = normalCone A x := by
  rw [epsNormalSet_def, epsSubdiff_zero, subdiff_charIndicator_eq_normalCone]
/-- Membership characterization for `epsNormalSet A ε x`. -/
@[simp, grind =] theorem mem_epsNormalSet_iff {A : Set X} {ε : ℝ} {x : X}
    {xStar : WeakDual ℝ X} :
    xStar ∈ epsNormalSet A ε x ↔ x ∈ A ∧ ∀ y ∈ A, xStar (y - x) ≤ ε := by
  rw [epsNormalSet_def, mem_epsSubdiff_iff, effDom_charIndicator]
  refine ⟨fun ⟨_, hx, h⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩,
    fun ⟨hx, h⟩ ↦ ⟨charIndicator_ne_bot A x, hx, fun y ↦ ?_⟩⟩
  · have hy' := h y
    rw [charIndicator_of_mem hx, charIndicator_of_mem hy, zero_add, EReal.coe_nonpos] at hy'
    linarith
  · by_cases hy : y ∈ A
    · rw [charIndicator_of_mem hx, charIndicator_of_mem hy, zero_add, EReal.coe_nonpos]
      linarith [h y hy]
    · rw [charIndicator_of_notMem hy]; exact le_top
/-- Zero-scale formula for `epsSubdiff` in terms of `epsNormalSet` of `effDom`. -/
theorem epsSubdiff_erealScale_zero (f : X → EReal) (ε : ℝ) (x : X) :
    epsSubdiff (erealScale 0 f) ε x = epsNormalSet (effDom f) ε x := by
  rw [erealScale_zero, epsNormalSet_def]
/-- On a subspace $L \le X$ at $x \in L$ ($\varepsilon \ge 0$), `epsNormalSet` is $L^\perp$. -/
theorem epsNormalSet_submodule (L : Submodule ℝ X) {x : X} (hx : x ∈ L) {ε : ℝ} (hε : 0 ≤ ε) :
    epsNormalSet (L : Set X) ε x = annihilatorSubspace (L : Set X) := by
  ext xStar; rw [mem_epsNormalSet_iff, mem_annihilatorSubspace_iff]
  refine ⟨fun ⟨_, h⟩ z hz ↦ eq_zero_of_forall_mul_le ε fun t ↦ ?_,
    fun h ↦ ⟨hx, fun y hy ↦ (h (y - x) (L.sub_mem hy hx)).symm ▸ hε⟩⟩
  simpa [add_sub_cancel_left] using h (x + t • z) (L.add_mem hx (L.smul_mem t hz))
/-- For a linear subspace $L \le X$ and $x \in L$, $\mathrm{N}_L(x) = L^\perp$. -/
theorem normalCone_submodule (L : Submodule ℝ X) {x : X} (hx : x ∈ L) :
    normalCone (L : Set X) x = annihilatorSubspace (L : Set X) := by
  rw [← epsNormalSet_zero, epsNormalSet_submodule L hx le_rfl]

/-! ### 3. Minimizer Intersection Formula -/

private lemma subdiff_eq_biInter_closedConvexHull_aux {f g : X → EReal} (hf : IsGammaZero f)
    (hg_dom : effDom f ⊆ effDom g) {x : X} (hmin : IsMinOn f Set.univ x)
    (hg_min : x ∈ effDom f → ∀ y ∈ effDom f, (g x).toReal ≤ (g y).toReal) {M : ℝ} (hM : 0 ≤ M) :
    subdiff f x = ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ (epsSubdiff f ε x ∪ ε • epsSubdiff g (ε + M) x) := by
  obtain ⟨x₀, hx₀⟩ := hf.effDom_nonempty; have hx : x ∈ effDom f :=
    mem_effDom_iff.mpr (lt_of_le_of_lt (hmin (mem_univ x₀)) (mem_effDom_iff.mp hx₀))
  refine Subset.antisymm (fun xStar hxStar ↦ mem_iInter₂.mpr fun ε hε ↦
    subset_closedConvexHull (mem_union_left _ (subdiff_subset_epsSubdiff hε.le hxStar))) ?_
  intro xStar hxStar; rw [mem_subdiff_iff_toReal hf.ne_bot hx]; intro y hy
  have hdf : 0 ≤ (f y).toReal - (f x).toReal := by
    have hle : f x ≤ f y := hmin (mem_univ y)
    rw [hf.apply_eq_coe_toReal hx, hf.apply_eq_coe_toReal hy, EReal.coe_le_coe_iff] at hle
    linarith
  have hdg : 0 ≤ (g y).toReal - (g x).toReal := sub_nonneg.mpr (hg_min hx y hy)
  set df : ℝ := (f y).toReal - (f x).toReal; set dg : ℝ := (g y).toReal - (g x).toReal
  have hbound : ∀ ε : ℝ, 0 < ε → xStar (y - x) ≤ df + ε + ε * (dg + ε + M) := fun ε hε ↦ by
    let b : ℝ := df + ε + ε * (dg + ε + M)
    have hsub : epsSubdiff f ε x ∪ ε • epsSubdiff g (ε + M) x ⊆
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} := by
      rintro wStar (hw | ⟨zStar, hz, rfl⟩)
      · have hle := toReal_add_sub_le_toReal_of_mem_epsSubdiff hw hy
        change wStar (y - x) ≤ df + ε + ε * (dg + ε + M)
        linarith [mul_nonneg hε.le (show 0 ≤ dg + ε + M by linarith)]
      · have hle := toReal_add_sub_le_toReal_of_mem_epsSubdiff hz (hg_dom hy)
        change ε * zStar (y - x) ≤ df + ε + ε * (dg + ε + M)
        linarith [mul_le_mul_of_nonneg_left (show zStar (y - x) ≤ dg + ε + M by linarith) hε.le]
    have hH_conv : Convex ℝ {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} :=
      (by ext wStar; simp [weakDualPairing_apply] :
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} = (weakDualPairing X (y - x)) ⁻¹' Iic b) ▸
        (convex_Iic b).linear_preimage (weakDualPairing X (y - x))
    exact closedConvexHull_min hsub hH_conv
      (isClosed_Iic.preimage (WeakDual.eval_continuous (y - x))) (mem_iInter₂.mp hxStar ε hε)
  by_contra hlt; push Not at hlt
  set δ : ℝ := xStar (y - x) - df; have hδ : 0 < δ := by dsimp [δ]; linarith
  set q : ℝ := δ / (2 * (dg + 2 + M)); have hq_pos : 0 < q := div_pos hδ (by linarith)
  set ε : ℝ := min 1 q; have hε_pos : 0 < ε := lt_min zero_lt_one hq_pos
  have hε1 : ε ≤ 1 := min_le_left 1 q; have hεq : ε ≤ q := min_le_right 1 q
  have h1 : ε + ε * (dg + ε + M) ≤ ε * (dg + 2 + M) := by nlinarith
  have hmul : ε * (dg + 2 + M) ≤ q * (dg + 2 + M) := mul_le_mul_of_nonneg_right hεq (by linarith)
  have hsimp : 2 * (q * (dg + 2 + M)) = δ := by
    dsimp [q]; field_simp [(by linarith : dg + 2 + M ≠ 0)]
  linarith [hbound ε hε_pos]

/-- First intersection identity at a global minimizer $x$ of $f \in \Gamma_0(X)$ ($M \ge 0$). -/
theorem lemma_lemvo_self {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hmin : IsMinOn f Set.univ x) {M : ℝ} (hM : 0 ≤ M) : subdiff f x = ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ (epsSubdiff f ε x ∪ ε • epsSubdiff f (ε + M) x) := by
  refine subdiff_eq_biInter_closedConvexHull_aux hf Subset.rfl hmin (fun hx y hy ↦ ?_) hM
  have hle : f x ≤ f y := hmin (mem_univ y)
  rwa [hf.apply_eq_coe_toReal hx, hf.apply_eq_coe_toReal hy, EReal.coe_le_coe_iff] at hle
/-- Positive-part intersection identity at a global minimizer $x$ of $f \in \Gamma_0(X)$. -/
theorem lemma_lemvo_posPart {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hmin : IsMinOn f Set.univ x) {M : ℝ} (hM : 0 ≤ M) : subdiff f x = ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ (epsSubdiff f ε x ∪ ε • epsSubdiff (posPartFun f) (ε + M) x) := by
  refine subdiff_eq_biInter_closedConvexHull_aux hf (by rw [effDom_posPartFun]) hmin
    (fun hx y hy ↦ ?_) hM
  rw [toReal_posPartFun_of_mem_effDom hf.ne_bot hx, toReal_posPartFun_of_mem_effDom hf.ne_bot hy]
  have hle : f x ≤ f y := hmin (mem_univ y)
  rw [hf.apply_eq_coe_toReal hx, hf.apply_eq_coe_toReal hy, EReal.coe_le_coe_iff] at hle
  exact max_le_max_right 0 hle
/-- Combined minimizer subdifferential intersection formulas for $f \in \Gamma_0(X)$. -/
theorem lemma_lemvo {f : X → EReal} (hf : IsGammaZero f) {x : X} (hmin : IsMinOn f Set.univ x)
    {M : ℝ} (hM : 0 ≤ M) : subdiff f x = (⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ (epsSubdiff f ε x ∪ ε • epsSubdiff f (ε + M) x)) ∧
      subdiff f x = (⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ (epsSubdiff f ε x ∪ ε • epsSubdiff (posPartFun f) (ε + M) x)) :=
  ⟨lemma_lemvo_self hf hmin hM, lemma_lemvo_posPart hf hmin hM⟩

/-! ### 4. Support Function of `epsSubdiff`, Recession Cone, and Positive-Part Calculus -/

/-- Support function $\sigma_{\partial_\varepsilon f(x)} = f'_\varepsilon(x; \cdot)$ for
$f \in \Gamma_0(X)$, $x \in \mathrm{dom}\,f$, and $\varepsilon > 0$. -/
theorem supportFun_epsSubdiff_eq_epsDirDeriv [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f : X → EReal} (hf : IsGammaZero f) {x : X} (hx : x ∈ effDom f)
    {ε : ℝ} (hε : 0 < ε) :
    VariationalAnalysis.supportFun (weakDualPairing X).flip (epsSubdiff f ε x) =
      epsDirDeriv f ε x := by
  ext d; refine le_antisymm ?_ ?_
  · refine (supportFun_le_iff (weakDualPairing X).flip).mpr fun xStar hxStar ↦
      le_sInf fun _ ⟨t, ht, hq⟩ ↦ ?_
    subst hq; rw [weakDualPairing_flip_apply]; by_cases hxd : x + t • d ∈ effDom f
    · have hle := toReal_add_sub_le_toReal_of_mem_epsSubdiff hxStar hxd
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hle
      conv_rhs => arg 2; arg 1; arg 1; rw [hf.apply_eq_coe_toReal hxd]
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff,
        ← mul_le_mul_iff_right₀ ht, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]; linarith
    · rw [ereal_diff_quot_eq_top_of_eq_top ht (not_ne_iff.mp (mt mem_effDom_iff_ne_top.mpr hxd))]
      exact le_top
  · set S : EReal := supportFun (weakDualPairing X).flip (epsSubdiff f ε x) d
    by_cases hStop : S = ⊤; · rw [hStop]; exact le_top
    have hSne_bot : S ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty (weakDualPairing X).flip (hf.epsSubdiff_nonempty hx hε) d
    set r : ℝ := S.toReal; have hSr : S = (r : EReal) := (EReal.coe_toReal hStop hSne_bot).symm
    rw [hSr]; suffices h_lt : ∀ r' : ℝ, r < r' → epsDirDeriv f ε x d ≤ (r' : EReal) by
      induction hval : epsDirDeriv f ε x d with
      | bot => exact bot_le
      | top =>
        exact absurd (hval ▸ h_lt (r + 1) (by linarith)) (not_le_of_gt (EReal.coe_lt_top _))
      | coe u =>
        rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
        have hbad := h_lt ((r + u) / 2) (by linarith); rw [hval, EReal.coe_le_coe_iff] at hbad
        linarith
    intro r' hr'; set fx : ℝ := (f x).toReal
    have hfx : f x = (fx : EReal) := hf.apply_eq_coe_toReal hx
    obtain ⟨xStar₀, hxStar₀⟩ := hf.epsSubdiff_nonempty hx (half_pos hε)
    let A : Set (ℝ × ℝ) :=
      {p | ∃ xStar : WeakDual ℝ X, xStar ∈ epsSubdiff f (p.1 + ε) x ∧ p.2 ≤ xStar d}
    have hA_conv : Convex ℝ A := by
      rintro ⟨u₁, v₁⟩ ⟨xStar₁, h₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨xStar₂, h₂, hv₂⟩ a b ha hb hab
      refine ⟨a • xStar₁ + b • xStar₂, (mem_epsSubdiff_iff_toReal hf.ne_bot hx).mpr fun y hy ↦ ?_,
        ?_⟩
      · have hy₁ := toReal_add_sub_le_toReal_of_mem_epsSubdiff h₁ hy
        have hy₂ := toReal_add_sub_le_toReal_of_mem_epsSubdiff h₂ hy
        change fx + (a * xStar₁ (y - x) + b * xStar₂ (y - x)) - (a * u₁ + b * u₂ + ε) ≤
          (f y).toReal
        linarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb,
          congrArg (· * fx) hab, congrArg (· * (f y).toReal) hab, congrArg (· * ε) hab]
      · change a * v₁ + b * v₂ ≤ a * xStar₁ d + b * xStar₂ d
        linarith [mul_le_mul_of_nonneg_left hv₁ ha, mul_le_mul_of_nonneg_left hv₂ hb]
    have hp₀ : (-ε / 2, xStar₀ d) ∈ A := ⟨xStar₀, by convert hxStar₀ using 2; ring, le_rfl⟩
    have hA_le : ∀ p ∈ A, p.1 ≤ 0 → p.2 ≤ r := fun ⟨u, v⟩ ⟨xStar, hu, hv⟩ hu0 ↦ by
      dsimp at hu hv hu0; have hsup := le_supportFun (weakDualPairing X).flip
        (epsSubdiff_mono (by linarith : u + ε ≤ ε) hu) d
      rw [weakDualPairing_flip_apply] at hsup; change (xStar d : EReal) ≤ S at hsup
      rw [hSr, EReal.coe_le_coe_iff] at hsup; exact hv.trans hsup
    let C : Set (ℝ × ℝ) := {p | (ε / 2) * p.2 ≤ r * (max p.1 0 + ε / 2) - max p.1 0 * xStar₀ d}
    have hC_cl : IsClosed C := isClosed_le (continuous_const.mul continuous_snd)
      ((continuous_const.mul ((continuous_fst.max continuous_const).add continuous_const)).sub
        ((continuous_fst.max continuous_const).mul continuous_const))
    have hAC : A ⊆ C := fun ⟨u, v⟩ huv ↦ by
      change (ε / 2) * v ≤ r * (max u 0 + ε / 2) - max u 0 * xStar₀ d
      rcases le_or_gt u 0 with hu0 | hu_pos
      · rw [max_eq_right hu0, zero_add, zero_mul, sub_zero, mul_comm r]
        exact mul_le_mul_of_nonneg_left (hA_le (u, v) huv hu0) (half_pos hε).le
      · rw [max_eq_left hu_pos.le]; have hden : 0 < u + ε / 2 := by linarith
        set θ : ℝ := (ε / 2) / (u + ε / 2); set θ' : ℝ := u / (u + ε / 2)
        have hθ : θ + θ' = 1 := by dsimp [θ, θ']; field_simp [hden.ne']; ring
        have hcomb := hA_conv huv hp₀ (div_nonneg (half_pos hε).le hden.le)
          (div_nonneg hu_pos.le hden.le) hθ
        have hfst0 : (θ • (u, v) + θ' • (-ε / 2, xStar₀ d)).1 ≤ 0 := by
          simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          refine le_of_eq ?_; dsimp [θ, θ']; field_simp [hden.ne']; ring
        have hsnd := mul_le_mul_of_nonneg_right (hA_le _ hcomb hfst0) hden.le
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsnd
        have hlhs : (θ * v + θ' * xStar₀ d) * (u + ε / 2) = (ε / 2) * v + u * xStar₀ d := by
          dsimp [θ, θ']; field_simp [hden.ne']
        linarith
    have hnot_cl : ((0 : ℝ), r') ∉ closure A := fun hcl ↦ by
      have h := closure_minimal hAC hC_cl hcl
      change (ε / 2) * r' ≤ r * (max (0 : ℝ) 0 + ε / 2) - max (0 : ℝ) 0 * xStar₀ d at h
      rw [max_self, zero_add, zero_mul, sub_zero, mul_comm r] at h
      linarith [mul_lt_mul_of_pos_left hr' (half_pos hε)]
    obtain ⟨φ, γ, hφA_cl, hφ0⟩ :=
      geometric_hahn_banach_closed_point hA_conv.closure isClosed_closure hnot_cl
    have hφA : ∀ p ∈ A, φ p < γ := fun p hp ↦ hφA_cl p (subset_closure hp)
    set α : ℝ := φ (1, 0) with hα_def; set β : ℝ := φ (0, 1) with hβ_def
    have hγ_lt : γ < β * r' := by rw [prod_clm_apply, ← hα_def, ← hβ_def] at hφ0; linarith
    have hα : α ≤ 0 := nonpos_of_forall_pos_mul_le (γ + α * (ε / 2) - β * xStar₀ d) fun s hs ↦ by
      have hlt := hφA (-ε / 2 + s, xStar₀ d)
        ⟨xStar₀, epsSubdiff_mono (by dsimp; linarith) hxStar₀, le_rfl⟩
      rw [prod_clm_apply, ← hα_def, ← hβ_def] at hlt; linarith
    have hβ_nn : 0 ≤ β := neg_nonpos.mp <|
      nonpos_of_forall_pos_mul_le (γ - α * (-ε / 2) - β * xStar₀ d) fun s hs ↦ by
        have hlt := hφA (-ε / 2, xStar₀ d - s)
          ⟨xStar₀, by convert hxStar₀ using 2; ring, by linarith⟩
        rw [mul_neg]; rw [prod_clm_apply, ← hα_def, ← hβ_def, mul_sub, mul_comm β s] at hlt
        linarith
    have hβ : 0 < β := lt_of_le_of_ne hβ_nn fun hβ0 ↦ by
      have hp₀_lt := hφA (-ε / 2, xStar₀ d) hp₀
      rw [prod_clm_apply, ← hα_def, ← hβ_def, ← hβ0, zero_mul, add_zero] at hp₀_lt
      rw [← hβ0, zero_mul] at hγ_lt
      linarith [mul_nonneg_of_nonpos_of_nonpos hα (show -ε / 2 ≤ 0 by linarith)]
    set t : ℝ := (-α) / β; set c' : ℝ := γ / β
    have ht_nn : 0 ≤ t := div_nonneg (neg_nonneg.mpr hα) hβ.le
    have hc' : c' < r' := (div_lt_iff₀ hβ).mpr (by linarith)
    have hA_line : ∀ u v : ℝ, (u, v) ∈ A → v ≤ c' + t * u := fun u v huv ↦ by
      have hlt := hφA (u, v) huv; rw [prod_clm_apply, ← hα_def, ← hβ_def] at hlt
      rw [← mul_le_mul_iff_left₀ hβ]
      have hcalc : β * (c' + t * u) = γ - α * u := by dsimp [c', t]; field_simp [hβ.ne']; ring
      linarith
    have hf_bd : ∀ s K : ℝ, (∀ δ : ℝ, 0 ≤ δ → ∀ v : ℝ, v ≤ c' + t * (δ - ε) → s * v - δ ≤ K) →
        f (x + s • d) ≤ ((fx + K : ℝ) : EReal) := fun s K hK ↦ by
      conv_lhs => rw [← hf.biconjugate_eq]
      rw [fenchelConjugate_le_iff]; intro xStar
      rw [weakDualPairing_flip_apply, map_add, map_smul, smul_eq_mul]
      have hfy := sub_le_fenchelConj f x xStar; rw [hfx, ← EReal.coe_sub] at hfy
      have hbot0 := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hfy)
      induction hconj : fenchelConj f xStar with
      | bot => exact absurd hconj hbot0
      | top => rw [EReal.sub_top]; exact bot_le
      | coe w =>
        rw [hconj, EReal.coe_le_coe_iff] at hfy; set δ : ℝ := fx + w - xStar x
        have hmem : xStar ∈ epsSubdiff f δ x := mem_epsSubdiff_iff_add_fenchelConj_le.mpr
          ⟨hf.ne_bot x, hx, by
            rw [hfx, hconj, ← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp [δ]; linarith⟩
        have hv := hA_line (δ - ε) (xStar d) ⟨xStar, by dsimp; rwa [sub_add_cancel], le_rfl⟩
        have hstep := hK δ (by dsimp [δ]; linarith) (xStar d) hv
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp [δ] at hstep; linarith
    have hquot : ∀ s K : ℝ, 0 < s → f (x + s • d) ≤ ((fx + K : ℝ) : EReal) →
        epsDirDeriv f ε x d ≤ ((s⁻¹ * (K + ε) : ℝ) : EReal) := fun s K hs hle ↦ by
      have hsub : f (x + s • d) - (fx : EReal) + (ε : EReal) ≤ ((K + ε : ℝ) : EReal) := by
        refine (add_le_add (add_le_add hle (le_rfl : -(fx : EReal) ≤ -(fx : EReal))) le_rfl).trans
          (le_of_eq ?_)
        change ((fx + K : ℝ) : EReal) - (fx : EReal) + (ε : EReal) = ((K + ε : ℝ) : EReal)
        rw [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
      exact (epsDirDeriv_le_of_pos f ε x d hs).trans (EReal.coe_mul s⁻¹ (K + ε) ▸
        mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.mpr (inv_pos.mpr hs).le))
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hrc : 0 < r' - c' := sub_pos.mpr hc'
      set s : ℝ := (ε + 1) / (r' - c'); have hs : 0 < s := div_pos (by linarith) hrc
      have hrc_s : (r' - c') * s = ε + 1 := mul_div_cancel₀ _ hrc.ne'
      have hf_le := hf_bd s (s * c') fun δ hδ v hv ↦ by
        rw [← ht0, zero_mul, add_zero] at hv; linarith [mul_le_mul_of_nonneg_left hv hs.le]
      refine (hquot s (s * c') hs hf_le).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [← mul_le_mul_iff_right₀ hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]; nlinarith
    · set s : ℝ := t⁻¹; have hs : 0 < s := inv_pos.mpr ht_pos
      have hf_le := hf_bd s (s * c' - ε) fun δ _ v hv ↦ by
        have hmul := mul_le_mul_of_nonneg_left hv hs.le
        have hst : s * (c' + t * (δ - ε)) = s * c' + δ - ε := by
          dsimp [s]; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]; ring
        linarith
      refine (hquot s (s * c' - ε) hs hf_le).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [sub_add_cancel, inv_mul_cancel_left₀ hs.ne']; exact hc'.le
/-- Effective domain $\mathrm{dom}\,\sigma_{\partial_\varepsilon f(x)} =
\mathbb{R}_+(\mathrm{dom}\,f - \{x\})$ for $f \in \Gamma_0(X)$, $x \in \mathrm{dom}\,f$,
$\varepsilon > 0$. -/
theorem effDom_supportFun_epsSubdiff [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f : X → EReal} (hf : IsGammaZero f) {x : X} (hx : x ∈ effDom f)
    {ε : ℝ} (hε : 0 < ε) :
    effDom (VariationalAnalysis.supportFun (weakDualPairing X).flip (epsSubdiff f ε x)) =
      Set.Ici (0 : ℝ) • (effDom f - {x}) := by
  rw [supportFun_epsSubdiff_eq_epsDirDeriv hf hx hε, hf.effDom_epsDirDeriv hx ε]
/-- Recession formula $\mathrm{N}_{\mathrm{dom}\,f}(x) = (\partial_\varepsilon f(x))_\infty$ for
$f \in \Gamma_0(X)$, $x \in \mathrm{dom}\,f$, and $\varepsilon > 0$. -/
theorem normalCone_effDom_eq_recessionCone_epsSubdiff [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hx : x ∈ effDom f) {ε : ℝ} (hε : 0 < ε) :
    normalCone (effDom f) x = (Set.recessionCone ℝ (epsSubdiff f ε x) : Set (WeakDual ℝ X)) := by
  obtain ⟨xStar₀, hxStar₀⟩ := hf.epsSubdiff_nonempty hx hε
  ext xStar; rw [mem_normalCone_iff, SetLike.mem_coe, mem_recessionCone]
  refine ⟨fun ⟨_, hN⟩ wStar hwStar t ht ↦ ?_, fun hrec ↦ ⟨hx, fun y hy ↦
    nonpos_of_forall_pos_mul_le ((f y).toReal - (f x).toReal + ε - xStar₀ (y - x)) fun t ht ↦ ?_⟩⟩
  · rw [mem_epsSubdiff_iff_toReal hf.ne_bot hx] at hwStar ⊢; intro y hy
    change (f x).toReal + (wStar (y - x) + t * xStar (y - x)) - ε ≤ (f y).toReal
    linarith [hwStar y hy, mul_nonpos_of_nonneg_of_nonpos ht (hN y hy)]
  · have hle := toReal_add_sub_le_toReal_of_mem_epsSubdiff (hrec xStar₀ hxStar₀ t ht.le) hy
    change (f x).toReal + (xStar₀ (y - x) + t * xStar (y - x)) - ε ≤ (f y).toReal at hle; linarith

/-- Positive-part $\varepsilon$-subdifferential representation:
$\partial_\varepsilon f^+(x) = \bigcup_{0 \le \lambda \le 1}
\partial_{\varepsilon + \lambda f(x) - f^+(x)}(\lambda f)(x)$ for $f \in \Gamma_0(X)$ and
$x \in \mathrm{dom}\,f$. -/
theorem epsSubdiff_posPartFun_eq_biUnion {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hx : x ∈ effDom f) (ε : ℝ) : epsSubdiff (posPartFun f) ε x = ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
      epsSubdiff (erealScale lam f) (ε + lam * (f x).toReal - (posPartFun f x).toReal) x := by
  have hx_pos : x ∈ effDom (posPartFun f) := by rwa [effDom_posPartFun]
  refine Subset.antisymm (fun xStar hxStar ↦ ?_) (iUnion₂_subset fun lam hlam xStar hxStar ↦ ?_)
  · rw [mem_epsSubdiff_iff_toReal (posPartFun_ne_bot f) hx_pos] at hxStar
    let c₀ : ℝ := (posPartFun f x).toReal - ε
    have hc₀_le : ∀ y ∈ effDom f, xStar (y - x) + c₀ ≤ max (f y).toReal 0 := fun y hy ↦ by
      have h := hxStar y (by rwa [effDom_posPartFun])
      rw [toReal_posPartFun_of_mem_effDom hf.ne_bot hy] at h; dsimp [c₀]; linarith
    let S : Set (ℝ × ℝ) := {p | ∃ y ∈ effDom f, (f y).toReal ≤ p.1 ∧ p.2 ≤ xStar (y - x) + c₀}
    let Q : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ 0 < p.2}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_const continuous_snd)
    have hQ_conv : Convex ℝ Q := by
      rintro ⟨a₁, b₁⟩ ⟨h₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨h₂, hb₂⟩ u v hu hv huv
      simp only [Q, mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
        smul_eq_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [zero_add] at huv; subst huv; simp [h₂, hb₂]
      · exact ⟨by linarith [mul_lt_mul_of_pos_left h₁ hu_pos, mul_le_mul_of_nonneg_left h₂.le hv],
          by linarith [mul_pos hu_pos hb₁, mul_nonneg hv hb₂.le]⟩
    have hS_conv : Convex ℝ S := by
      rintro ⟨a₁, b₁⟩ ⟨y₁, hy₁, ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨y₂, hy₂, ha₂, hb₂⟩ u v hu hv huv
      have hy := hf.convex_effDom hy₁ hy₂ hu hv huv; refine ⟨u • y₁ + v • y₂, hy, ?_, ?_⟩
      · have he₁ : (y₁, a₁) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
          simp only [Set.mem_ofPred_eq]; rw [hf.apply_eq_coe_toReal hy₁, EReal.coe_le_coe_iff]
          exact ha₁
        have he₂ : (y₂, a₂) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
          simp only [Set.mem_ofPred_eq]; rw [hf.apply_eq_coe_toReal hy₂, EReal.coe_le_coe_iff]
          exact ha₂
        have he := hf.convex_epigraph he₁ he₂ hu hv huv
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
          smul_eq_mul] at he ⊢
        rwa [hf.apply_eq_coe_toReal hy, EReal.coe_le_coe_iff] at he
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hsub : u • y₁ + v • y₂ - x = u • (y₁ - x) + v • (y₂ - x) := by
          calc u • y₁ + v • y₂ - x = u • y₁ + v • y₂ - (u + v) • x := by rw [huv, one_smul]
            _ = u • (y₁ - x) + v • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hb₁ hu, mul_le_mul_of_nonneg_left hb₂ hv,
          congrArg (· * c₀) huv]
    have hdisj : Disjoint Q S := disjoint_left.mpr fun ⟨_, _⟩ ⟨hab, hb0⟩ ⟨y, hy, hay, hby⟩ ↦ by
      have hmax := hc₀_le y hy; rcases le_total (f y).toReal 0 with hle | hge
      · rw [max_eq_right hle] at hmax; linarith
      · rw [max_eq_left hge] at hmax; linarith
    obtain ⟨φ, u, hφQ, hφS⟩ := geometric_hahn_banach_open hQ_conv hQ_open hS_conv hdisj
    set α : ℝ := φ (1, 0) with hα_def; set β : ℝ := φ (0, 1) with hβ_def
    have hQ_nonpos : ∀ a b : ℝ, a < b → 0 < b → α * a + β * b ≤ 0 := fun a b hab hb0 ↦
      nonpos_of_forall_pos_mul_le u fun t ht ↦ by
        have hqt := hφQ (t * a, t * b) ⟨mul_lt_mul_of_pos_left hab ht, mul_pos ht hb0⟩
        rw [prod_clm_apply, ← hα_def, ← hβ_def] at hqt; linarith
    have hβ_nonpos : β ≤ 0 := by simpa using hQ_nonpos 0 1 zero_lt_one zero_lt_one
    have h_pert : ∀ z : ℝ, (∀ δ : ℝ, 0 < δ → z + β * δ ≤ 0) → z ≤ 0 := fun z hz ↦ by
      by_contra hz_pos; push Not at hz_pos; have hden : 0 < 1 - β := by linarith
      set δ : ℝ := z / (2 * (1 - β)); have hδ : 0 < δ := div_pos hz_pos (by linarith)
      have hbd : (-β) * δ ≤ (1 - β) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      have hmul : 2 * ((1 - β) * δ) = z := by dsimp [δ]; field_simp [hden.ne']
      linarith [hz δ hδ]
    have hu_nn : 0 ≤ u := neg_nonpos.mp <| h_pert (-u) fun δ hδ ↦ by
      have hqt := hφQ (0, δ) ⟨hδ, hδ⟩
      rw [prod_clm_apply, ← hα_def, ← hβ_def, mul_zero, zero_add] at hqt; linarith
    have hα_nn : 0 ≤ α := neg_nonpos.mp <| h_pert (-α) fun δ hδ ↦ by
      have h := hQ_nonpos (-1) δ (by linarith) hδ; linarith
    have hαβ_nonpos : α + β ≤ 0 := h_pert (α + β) fun δ hδ ↦ by
      have h := hQ_nonpos 1 (1 + δ) (by linarith) (by linarith); rw [mul_one, mul_add] at h
      linarith
    have hβ_neg : β < 0 := lt_of_le_of_ne hβ_nonpos fun hβ0 ↦ by
      have hα0 : α = 0 := by linarith
      have hlt := hφQ (0, 1) ⟨zero_lt_one, zero_lt_one⟩
      have hle := hφS ((f x).toReal, c₀) ⟨x, hx, le_rfl, by simp⟩
      rw [prod_clm_apply, ← hα_def, ← hβ_def, hα0, hβ0] at hlt hle; linarith
    have hnegβ : 0 < -β := neg_pos.mpr hβ_neg; set lam : ℝ := α / (-β)
    have hlam0 : 0 ≤ lam := div_nonneg hα_nn hnegβ.le
    have hlam1 : lam ≤ 1 := (div_le_one hnegβ).mpr (by linarith)
    refine mem_iUnion₂.mpr ⟨lam, ⟨hlam0, hlam1⟩, ?_⟩
    have hx_sc : x ∈ effDom (erealScale lam f) := by rwa [effDom_erealScale hlam0]
    rw [mem_epsSubdiff_iff_toReal (erealScale_ne_bot hlam0 hf.ne_bot) hx_sc]; intro y hy_sc
    have hy : y ∈ effDom f := by rwa [effDom_erealScale hlam0] at hy_sc
    have hleS := hu_nn.trans (hφS ((f y).toReal, xStar (y - x) + c₀) ⟨y, hy, le_rfl, le_rfl⟩)
    rw [prod_clm_apply, ← hα_def, ← hβ_def] at hleS
    have hdiv : xStar (y - x) + c₀ ≤ lam * (f y).toReal := by
      dsimp [lam]; rw [← mul_le_mul_iff_right₀ hnegβ, ← mul_assoc, mul_div_cancel₀ α hnegβ.ne']
      linarith
    rw [erealScale_apply_of_mem_effDom hlam0 hf.ne_bot hx,
      erealScale_apply_of_mem_effDom hlam0 hf.ne_bot hy, EReal.toReal_coe, EReal.toReal_coe]
    dsimp [c₀] at hdiv; linarith
  · rcases hlam with ⟨hlam0, hlam1⟩
    have hx_sc : x ∈ effDom (erealScale lam f) := by rwa [effDom_erealScale hlam0]
    rw [mem_epsSubdiff_iff_toReal (erealScale_ne_bot hlam0 hf.ne_bot) hx_sc] at hxStar
    rw [mem_epsSubdiff_iff_toReal (posPartFun_ne_bot f) hx_pos]; intro y hy_pos
    have hy : y ∈ effDom f := by rwa [effDom_posPartFun] at hy_pos
    have h := hxStar y (by rwa [effDom_erealScale hlam0])
    rw [erealScale_apply_of_mem_effDom hlam0 hf.ne_bot hx,
      erealScale_apply_of_mem_effDom hlam0 hf.ne_bot hy, EReal.toReal_coe, EReal.toReal_coe] at h
    rw [toReal_posPartFun_of_mem_effDom hf.ne_bot hy]
    have hmax : lam * (f y).toReal ≤ max (f y).toReal 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0).trans
        ((mul_le_mul_of_nonneg_right hlam1 (le_max_right _ _)).trans_eq (one_mul _))
    linarith
/-- Positive-part $\varepsilon$-subdifferential representation when $f(x) \le 0$. -/
theorem epsSubdiff_posPartFun_eq_biUnion_of_nonpos {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hx : x ∈ effDom f) (hfx : f x ≤ 0) (ε : ℝ) : epsSubdiff (posPartFun f) ε x =
      ⋃ lam ∈ Set.Icc (0 : ℝ) 1, epsSubdiff (erealScale lam f) (ε + lam * (f x).toReal) x := by
  have hpos0 : (posPartFun f x).toReal = 0 := by
    rw [posPartFun_apply, max_eq_right hfx, EReal.toReal_zero]
  rw [epsSubdiff_posPartFun_eq_biUnion hf hx ε, hpos0]; simp only [sub_zero]
/-- Exact subdifferential representation for $f^+$ when $f \in \Gamma_0(X)$ and
$x \in \mathrm{dom}\,f$. -/
theorem subdiff_posPartFun_eq_biUnion {f : X → EReal} (hf : IsGammaZero f) {x : X}
    (hx : x ∈ effDom f) : subdiff (posPartFun f) x = ⋃ lam ∈ Set.Icc (0 : ℝ) 1,
      epsSubdiff (erealScale lam f) (lam * (f x).toReal - (posPartFun f x).toReal) x := by
  simpa [← epsSubdiff_zero] using epsSubdiff_posPartFun_eq_biUnion hf hx 0

end Papers.arxiv_2012_04942
end
end
