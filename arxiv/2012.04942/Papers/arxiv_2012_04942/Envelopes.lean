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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Extended-Real Convex Envelopes and Supremum Function Domains

Formalizes Sections 2 and 3 of Correa, Hantoute, and López (`arXiv:2012.04942v1`): `effDom`,
`IsGammaZero` ($\Gamma_0(X)$), `erealScale` ($0 f = \mathrm{I}_{\mathrm{dom}\,f}$),
`posPartFun`, `clHull` (eq. (6)), `coHull` (eqs. (7)–(8)), `clCoHull`, `supFun`,
`IsCompactUscFamily` (eq. (22)), `epsActiveSet`, `activeSet`, `posEpsActiveSet`, and Lemma 5
(eqs. (23)–(24)), under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2012_04942
open Set Filter Topology
open scoped Pointwise
noncomputable section

/-! ### Effective domain, epigraph, and `\Gamma_0(X)` -/

section BasicDefs
variable {X : Type*}
/-- The effective domain `\{x \in X : f(x) < +\infty\}` of an extended-real function. -/
def effDom (f : X → EReal) : Set X := {x : X | f x < ⊤}
/-- Unapplied unfolding equation for `effDom`. -/
theorem effDom_def (f : X → EReal) : effDom f = {x : X | f x < ⊤} := by rfl
/-- Membership in `effDom f` holds if and only if `f x < ⊤`. -/
@[simp, grind =] theorem mem_effDom_iff {f : X → EReal} {x : X} : x ∈ effDom f ↔ f x < ⊤ := by rfl
/-- Membership in `effDom f` is equivalent to `f x ≠ ⊤`. -/
theorem mem_effDom_iff_ne_top {f : X → EReal} {x : X} : x ∈ effDom f ↔ f x ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]
/-- The effective domain coincides with `{x | f x ≠ ⊤}`. -/
theorem effDom_eq_setOf_ne_top (f : X → EReal) : effDom f = {x : X | f x ≠ ⊤} :=
  Set.ext fun _ ↦ mem_effDom_iff_ne_top
/-- The effective domain of a characteristic indicator function is the underlying set. -/
@[simp] theorem effDom_charIndicator (S : Set X) :
    effDom (VariationalAnalysis.charIndicator S) = S := by
  rw [effDom_eq_setOf_ne_top, VariationalAnalysis.setOf_charIndicator_ne_top]
/-- The effective domain of a finite constant function is the whole space. -/
@[simp] theorem effDom_const_coe (c : ℝ) : effDom (fun _ : X ↦ (c : EReal)) = Set.univ := by
  ext x; simp [EReal.coe_lt_top]
private theorem epigraph_anti {f g : X → EReal} (h : f ≤ g) :
    {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} ⊆ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  fun p hp ↦ le_trans (h p.1) hp
private theorem mem_epigraph_of_le {f : X → EReal} {x : X} {r s : ℝ}
    (hr : (x, r) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hrs : r ≤ s) :
    (x, s) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  le_trans hr (EReal.coe_le_coe_iff.mpr hrs)
private theorem ereal_le_coe_of_forall_pos_add {u : EReal} {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → u ≤ ((r + ε : ℝ) : EReal)) : u ≤ (r : EReal) := by
  induction u with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe s =>
    rw [EReal.coe_le_coe_iff]; by_contra! hlt
    linarith [EReal.coe_le_coe_iff.mp (h ((s - r) / 2) (by linarith))]
private theorem ereal_le_iff_forall_lt_coe {u v : EReal} :
    u ≤ v ↔ ∀ r : ℝ, v < (r : EReal) → u ≤ (r : EReal) := by
  refine ⟨fun huv r hvr ↦ le_trans huv hvr.le, fun h ↦ ?_⟩; induction v with
  | top => exact le_top
  | coe s =>
    exact ereal_le_coe_of_forall_pos_add fun ε hε ↦
      h (s + ε) (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right s hε))
  | bot =>
    induction u with
    | bot => exact le_rfl
    | top => exact absurd (h 0 EReal.bot_lt_zero) (not_le_of_gt (EReal.coe_lt_top 0))
    | coe s => linarith [EReal.coe_le_coe_iff.mp (h (s - 1) (EReal.bot_lt_coe (s - 1)))]
/-- An extended-real function is lower semicontinuous iff its epigraph is closed. -/
theorem isClosed_epigraph_iff_lowerSemicontinuous [TopologicalSpace X] {f : X → EReal} :
    IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ↔ LowerSemicontinuous f := by
  refine ⟨fun hcl ↦ lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦
    isOpen_iff_mem_nhds.mpr fun x₀ hx₀ ↦ ?_, fun hlsc ↦
    (lowerSemicontinuous_iff_isClosed_epigraph.mp hlsc).preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))⟩
  simp only [mem_preimage, mem_Ioi] at hx₀
  have ⟨r, hyr, hrf⟩ : ∃ r : ℝ, y ≤ (r : EReal) ∧ (r : EReal) < f x₀ := by
    induction y with
    | top => exact absurd hx₀ (not_lt_of_ge le_top)
    | coe r => exact ⟨r, le_rfl, hx₀⟩
    | bot =>
      induction hfx₀ : f x₀ with
      | bot => exact absurd (hfx₀ ▸ hx₀) (lt_irrefl _)
      | top => exact ⟨0, bot_le, EReal.coe_lt_top 0⟩
      | coe s => exact ⟨s - 1, bot_le, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  rcases mem_nhds_prod_iff.mp (hcl.isOpen_compl.mem_nhds (not_le_of_gt hrf)) with
    ⟨U, hU, V, hV, hUV⟩; filter_upwards [hU] with x hx
  have hxr : (x, r) ∈ ({p : X × ℝ | f p.1 ≤ (p.2 : EReal)})ᶜ := hUV ⟨hx, mem_of_mem_nhds hV⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hxr; exact lt_of_le_of_lt hyr hxr
end BasicDefs
section GammaZero
variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
/-- The class `\Gamma_0(X)` of proper, convex, lower semicontinuous extended-real functions. -/
def IsGammaZero (f : X → EReal) : Prop :=
  (effDom f).Nonempty ∧ (∀ x : X, f x ≠ ⊥) ∧
    Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous f
/-- Unfolding equation for `IsGammaZero`. -/
theorem isGammaZero_def (f : X → EReal) : IsGammaZero f = ((effDom f).Nonempty ∧
    (∀ x : X, f x ≠ ⊥) ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous f) := by rfl
variable {f : X → EReal}
/-- Equivalence unpacking `IsGammaZero`. -/
@[simp, grind =] theorem isGammaZero_iff : IsGammaZero f ↔ (effDom f).Nonempty ∧
    (∀ x : X, f x ≠ ⊥) ∧ Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous f := by rfl
/-- Any function in `\Gamma_0(X)` has nonempty effective domain. -/
theorem IsGammaZero.effDom_nonempty (hf : IsGammaZero f) : (effDom f).Nonempty := hf.1
/-- Any function in `\Gamma_0(X)` never takes the value `-\infty`. -/
theorem IsGammaZero.ne_bot (hf : IsGammaZero f) (x : X) : f x ≠ ⊥ := hf.2.1 x
/-- Any function in `\Gamma_0(X)` has convex epigraph. -/
theorem IsGammaZero.convex_epigraph (hf : IsGammaZero f) :
    Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := hf.2.2.1
/-- Any function in `\Gamma_0(X)` is lower semicontinuous. -/
theorem IsGammaZero.lowerSemicontinuous (hf : IsGammaZero f) : LowerSemicontinuous f := hf.2.2.2
/-- Any function in `\Gamma_0(X)` satisfies `TauCeti.IsProper`. -/
theorem IsGammaZero.isProper (hf : IsGammaZero f) : TauCeti.IsProper f :=
  TauCeti.isProper_iff.mpr
    ⟨hf.ne_bot, let ⟨x, hx⟩ := hf.effDom_nonempty; ⟨x, mem_effDom_iff_ne_top.mp hx⟩⟩
/-- Any function in `\Gamma_0(X)` has convex effective domain. -/
theorem IsGammaZero.convex_effDom (hf : IsGammaZero f) : Convex ℝ (effDom f) := by
  rw [effDom_eq_setOf_ne_top]; exact TauCeti.convex_setOf_ne_top hf.convex_epigraph
/-- At any point of its effective domain, a function in `\Gamma_0(X)` equals its `toReal` cast. -/
theorem IsGammaZero.apply_eq_coe_toReal (hf : IsGammaZero f) {x : X} (hx : x ∈ effDom f) :
    f x = ((f x).toReal : EReal) :=
  (EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) (hf.ne_bot x)).symm
/-- The characteristic indicator of a nonempty closed convex set belongs to `\Gamma_0(X)`. -/
theorem isGammaZero_charIndicator {S : Set X} (hne : S.Nonempty) (hconv : Convex ℝ S)
    (hcl : IsClosed S) : IsGammaZero (VariationalAnalysis.charIndicator S) :=
  ⟨by simpa using hne, VariationalAnalysis.charIndicator_ne_bot S,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hconv,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hcl⟩
/-- Any finite real constant function on a nonempty space belongs to `\Gamma_0(X)`. -/
theorem isGammaZero_const [Nonempty X] (c : ℝ) : IsGammaZero (fun _ : X ↦ (c : EReal)) := by
  refine ⟨by simp [Set.univ_nonempty], fun _ ↦ EReal.coe_ne_bot c, ?_,
    continuous_const.lowerSemicontinuous⟩; intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at *; linarith [show a * c + b * c = c by rw [← add_mul, hab, one_mul],
    mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
end GammaZero

/-! ### Nonnegative extended-real scaling and positive part -/

section ScaleAndPosPart
variable {X : Type*}
/-- Extended-real scalar multiplication implementing `0 f = \mathrm{I}_{\mathrm{dom} f}`. -/
def erealScale (c : ℝ) (f : X → EReal) (x : X) : EReal := by
  classical
  exact if c = 0 then VariationalAnalysis.charIndicator (effDom f) x else (c : EReal) * f x
/-- Unapplied unfolding equation for `erealScale`. -/
theorem erealScale_def (c : ℝ) (f : X → EReal) : erealScale c f = fun x ↦ by
    classical exact if c = 0 then VariationalAnalysis.charIndicator (effDom f) x
      else (c : EReal) * f x := by rfl
/-- Pointwise unfolding equation for `erealScale`. -/
theorem erealScale_apply (c : ℝ) (f : X → EReal) (x : X) : erealScale c f x = by
    classical exact if c = 0 then VariationalAnalysis.charIndicator (effDom f) x
      else (c : EReal) * f x := by rfl
/-- Scaling by `0` yields the characteristic indicator of the effective domain. -/
@[simp, grind =] theorem erealScale_zero (f : X → EReal) :
    erealScale 0 f = VariationalAnalysis.charIndicator (effDom f) := by
  ext x; simp [erealScale_apply]
/-- Scaling by a nonzero scalar reduces to pointwise `EReal` multiplication. -/
theorem erealScale_of_ne_zero {c : ℝ} (hc : c ≠ 0) (f : X → EReal) (x : X) :
    erealScale c f x = (c : EReal) * f x := by simp [erealScale_apply, hc]
/-- Scaling by a strictly positive scalar reduces to pointwise `EReal` multiplication. -/
theorem erealScale_of_pos {c : ℝ} (hc : 0 < c) (f : X → EReal) (x : X) :
    erealScale c f x = (c : EReal) * f x := erealScale_of_ne_zero hc.ne' f x
/-- Scaling by `1` is the identity on extended-real functions. -/
@[simp, grind =] theorem erealScale_one (f : X → EReal) : erealScale 1 f = f := by
  ext x; rw [erealScale_of_ne_zero one_ne_zero]; simp
/-- Nonnegative scaling preserves the effective domain. -/
@[simp] theorem effDom_erealScale {c : ℝ} (hc : 0 ≤ c) (f : X → EReal) :
    effDom (erealScale c f) = effDom f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  ext x; rw [mem_effDom_iff_ne_top, mem_effDom_iff_ne_top, erealScale_of_pos hc_pos]
  refine ⟨EReal.ne_top_of_coe_mul_ne_top hc_pos, fun hx ↦ ?_⟩; induction hfx : f x with
  | top => exact absurd hfx hx
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc_pos)]; exact bot_ne_top
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
/-- Nonnegative scaling preserves `≠ ⊥`. -/
theorem erealScale_ne_bot {c : ℝ} (hc : 0 ≤ c) {f : X → EReal} (hf : ∀ x : X, f x ≠ ⊥) (x : X) :
    erealScale c f x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp [VariationalAnalysis.charIndicator_ne_bot]
  rw [erealScale_of_pos hc_pos]; have hfx := hf x; induction h : f x with
  | bot => exact absurd h hfx
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos)]; exact top_ne_bot
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
/-- On `effDom f` for `f` avoiding `-\infty`, nonnegative scaling agrees with `toReal` scaling. -/
theorem erealScale_apply_of_mem_effDom {c : ℝ} (hc : 0 ≤ c) {f : X → EReal}
    (hf : ∀ z : X, f z ≠ ⊥) {x : X} (hx : x ∈ effDom f) :
    erealScale c f x = ((c * (f x).toReal : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp [VariationalAnalysis.charIndicator_of_mem hx]
  rw [erealScale_of_pos hc_pos, EReal.coe_mul]
  conv_lhs => rw [← EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) (hf x)]
/-- For `c ≥ 0`, `erealScale c f x` equals `(c : EReal) * f x + I_{dom f}(x)`. -/
theorem erealScale_eq_mul_add_charIndicator {c : ℝ} (hc : 0 ≤ c) (f : X → EReal) (x : X) :
    erealScale c f x = (c : EReal) * f x + VariationalAnalysis.charIndicator (effDom f) x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos; · simp
  rw [erealScale_of_pos hc_pos]
  by_cases hx : x ∈ effDom f; · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero]
  rw [VariationalAnalysis.charIndicator_of_notMem hx,
    not_ne_iff.mp (mt mem_effDom_iff_ne_top.mpr hx),
    EReal.mul_top_of_pos (EReal.coe_pos.mpr hc_pos), EReal.top_add_top]
/-- Nonnegative scaling preserves convexity of the epigraph. -/
theorem convex_epigraph_erealScale [AddCommMonoid X] [Module ℝ X] {c : ℝ} (hc : 0 ≤ c)
    {f : X → EReal} (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : X × ℝ | erealScale c f p.1 ≤ (p.2 : EReal)} := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [erealScale_zero, VariationalAnalysis.convex_epigraph_charIndicator_iff,
      effDom_eq_setOf_ne_top]; exact TauCeti.convex_setOf_ne_top hf
  · rw [show erealScale c f = fun x ↦ (c : EReal) * f x from funext (erealScale_of_pos hc_pos f)]
    exact (TauCeti.convex_epigraph_coe_mul_iff hc_pos f).mpr hf
private theorem lowerSemicontinuous_erealScale_pos [TopologicalSpace X] {c : ℝ} (hc : 0 < c)
    {f : X → EReal} (hf : LowerSemicontinuous f) : LowerSemicontinuous (erealScale c f) := by
  rw [← isClosed_epigraph_iff_lowerSemicontinuous] at hf ⊢
  have hpre : {p : X × ℝ | erealScale c f p.1 ≤ (p.2 : EReal)} =
      (fun p : X × ℝ ↦ (p.1, c⁻¹ * p.2)) ⁻¹' {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩; simp only [mem_ofPred_eq, mem_preimage, erealScale_of_pos hc]
    conv_lhs => rw [show (r : EReal) = (c : EReal) * ((c⁻¹ * r : ℝ) : EReal) by
      rw [← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']]
    exact EReal.coe_mul_le_coe_mul_iff hc (f x) ((c⁻¹ * r : ℝ) : EReal)
  rw [hpre]; exact hf.preimage (continuous_fst.prodMk (continuous_const.mul continuous_snd))
/-- Strictly positive scaling preserves membership in `\Gamma_0(X)`. -/
theorem IsGammaZero.erealScale_pos [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {c : ℝ} (hc : 0 < c) {f : X → EReal} (hf : IsGammaZero f) : IsGammaZero (erealScale c f) :=
  ⟨by rw [effDom_erealScale hc.le]; exact hf.effDom_nonempty, erealScale_ne_bot hc.le hf.ne_bot,
    convex_epigraph_erealScale hc.le hf.convex_epigraph,
    lowerSemicontinuous_erealScale_pos hc hf.lowerSemicontinuous⟩
/-- The positive part `f^+(x) = \max\{f(x), 0\}` of an extended-real function. -/
def posPartFun (f : X → EReal) (x : X) : EReal := max (f x) 0
/-- Unapplied unfolding equation for `posPartFun`. -/
theorem posPartFun_def (f : X → EReal) : posPartFun f = fun x ↦ max (f x) 0 := by rfl
/-- Pointwise evaluation of `posPartFun`. -/
@[simp, grind =] theorem posPartFun_apply (f : X → EReal) (x : X) :
    posPartFun f x = max (f x) 0 := by rfl
/-- Taking the positive part preserves the effective domain. -/
@[simp] theorem effDom_posPartFun (f : X → EReal) : effDom (posPartFun f) = effDom f := by
  ext x; simp [EReal.zero_lt_top]
/-- The positive part is everywhere nonnegative. -/
theorem posPartFun_nonneg (f : X → EReal) (x : X) : 0 ≤ posPartFun f x := le_max_right _ _
/-- The positive part never takes the value `-\infty`. -/
theorem posPartFun_ne_bot (f : X → EReal) (x : X) : posPartFun f x ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (posPartFun_nonneg f x))
/-- Every function is bounded above by its positive part. -/
theorem le_posPartFun (f : X → EReal) (x : X) : f x ≤ posPartFun f x := le_max_left _ _
/-- Taking the positive part preserves membership in `\Gamma_0(X)`. -/
theorem IsGammaZero.posPartFun [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {f : X → EReal} (hf : IsGammaZero f) : IsGammaZero (posPartFun f) := by
  have hepi : {p : X × ℝ | Papers.arxiv_2012_04942.posPartFun f p.1 ≤ (p.2 : EReal)} =
      {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ∩ {p : X × ℝ | 0 ≤ p.2} := by
    ext ⟨x, r⟩; simp [max_le_iff]
  exact ⟨by rw [effDom_posPartFun]; exact hf.effDom_nonempty, posPartFun_ne_bot f,
    hepi ▸ hf.convex_epigraph.inter fun _ hp₁ _ hp₂ _ _ ha hb _ ↦
      add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂),
    hf.lowerSemicontinuous.sup lowerSemicontinuous_const⟩
end ScaleAndPosPart

/-! ### Closed, convex, and closed convex hulls -/

section Envelopes
variable {X : Type*}
private def epigraphInf (E : Set (X × ℝ)) (x : X) : EReal :=
  sInf {μ : EReal | ∃ r : ℝ, μ = (r : EReal) ∧ (x, r) ∈ E}
private theorem epigraphInf_anti {E₁ E₂ : Set (X × ℝ)} (h : E₁ ⊆ E₂) :
    epigraphInf E₂ ≤ epigraphInf E₁ := fun _ ↦ sInf_le_sInf fun _ ⟨r, hr, hmem⟩ ↦ ⟨r, hr, h hmem⟩
private theorem epigraphInf_le_of_mem {E : Set (X × ℝ)} {x : X} {r : ℝ} (h : (x, r) ∈ E) :
    epigraphInf E x ≤ (r : EReal) := sInf_le ⟨r, rfl, h⟩
private theorem le_epigraphInf_of_subset_epigraph {E : Set (X × ℝ)} {g : X → EReal}
    (h : E ⊆ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)}) : g ≤ epigraphInf E :=
  fun _ ↦ le_sInf fun _ ⟨_, hμ, hxr⟩ ↦ hμ ▸ h hxr
private theorem mem_upward_of_epigraphInf_le_add_pos {E : Set (X × ℝ)}
    (hup : ∀ (y : X) (a b : ℝ), (y, a) ∈ E → a ≤ b → (y, b) ∈ E) {x : X} {r ε : ℝ}
    (h : epigraphInf E x ≤ (r : EReal)) (hε : 0 < ε) : (x, r + ε) ∈ E := by
  rcases sInf_lt_iff.mp (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hε)))
    with ⟨_, ⟨s, rfl, hxs⟩, hsr⟩; exact hup x s (r + ε) hxs (EReal.coe_lt_coe_iff.mp hsr).le
private theorem epigraph_epigraphInf_eq_of_isClosed [TopologicalSpace X] {E : Set (X × ℝ)}
    (hup : ∀ (y : X) (a b : ℝ), (y, a) ∈ E → a ≤ b → (y, b) ∈ E) (hcl : IsClosed E) :
    {p : X × ℝ | epigraphInf E p.1 ≤ (p.2 : EReal)} = E := by
  ext ⟨x, r⟩; simp only [mem_ofPred_eq]; refine ⟨fun hle ↦ ?_, epigraphInf_le_of_mem⟩
  have hr : r ∈ closure {t : ℝ | (x, t) ∈ E} := Metric.mem_closure_iff.mpr fun ε hε ↦
    ⟨r + ε / 2, mem_upward_of_epigraphInf_le_add_pos hup hle (half_pos hε), by
      rw [Real.dist_eq, show r - (r + ε / 2) = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith⟩
  have hcl_s : IsClosed {t : ℝ | (x, t) ∈ E} := hcl.preimage (Continuous.prodMk_right x)
  rwa [hcl_s.closure_eq] at hr
private theorem convex_epigraph_epigraphInf [AddCommMonoid X] [Module ℝ X] {E : Set (X × ℝ)}
    (hup : ∀ (y : X) (a b : ℝ), (y, a) ∈ E → a ≤ b → (y, b) ∈ E) (hconv : Convex ℝ E) :
    Convex ℝ {p : X × ℝ | epigraphInf E p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | _; · rw [zero_add] at hab; subst hab; simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | _; · rw [add_zero] at hab; subst hab; simpa using h₁
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
  have hcomb := hconv (mem_upward_of_epigraphInf_le_add_pos hup h₁ hε)
    (mem_upward_of_epigraphInf_le_add_pos hup h₂ hε) ha hb hab
  rw [show a • (x₁, r₁ + ε) + b • (x₂, r₂ + ε) = (a • x₁ + b • x₂, a * r₁ + b * r₂ + ε) from
    Prod.ext rfl (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; nlinarith)] at hcomb
  exact epigraphInf_le_of_mem hcomb
private theorem upward_closure [TopologicalSpace X] {E : Set (X × ℝ)}
    (hup : ∀ (y : X) (a b : ℝ), (y, a) ∈ E → a ≤ b → (y, b) ∈ E) :
    ∀ (y : X) (a b : ℝ), (y, a) ∈ closure E → a ≤ b → (y, b) ∈ closure E := fun y a b hya hab ↦ by
  have hmaps : MapsTo (fun p : X × ℝ ↦ (p.1, p.2 + (b - a))) E E :=
    fun ⟨z, t⟩ hzt ↦ hup z t (t + (b - a)) hzt (by linarith)
  simpa using hmaps.closure (continuous_fst.prodMk (continuous_snd.add continuous_const)) hya
private theorem upward_convexHull [AddCommMonoid X] [Module ℝ X] {E : Set (X × ℝ)}
    (hup : ∀ (y : X) (a b : ℝ), (y, a) ∈ E → a ≤ b → (y, b) ∈ E) :
    ∀ (y : X) (a b : ℝ), (y, a) ∈ convexHull ℝ E → a ≤ b → (y, b) ∈ convexHull ℝ E := by
  intro y a b hya hab
  let S : Set (X × ℝ) := {p : X × ℝ | (p.1, p.2 + (b - a)) ∈ convexHull ℝ E}
  have hS_conv : Convex ℝ S := fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ u v hu hv huv ↦ by
    have hcomb := (convex_convexHull ℝ E) h₁ h₂ hu hv huv
    rwa [show u • (x₁, t₁ + (b - a)) + v • (x₂, t₂ + (b - a)) =
        (u • x₁ + v • x₂, u * t₁ + v * t₂ + (b - a)) from
      Prod.ext rfl (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; nlinarith)] at hcomb
  simpa [S] using convexHull_min
    (fun ⟨z, t⟩ hzt ↦ subset_convexHull ℝ E (hup z t (t + (b - a)) hzt (by linarith))) hS_conv hya
section ClHull
variable [TopologicalSpace X]
/-- The closed hull `\mathrm{cl} f` defined from the closure of the epigraph of `f`. -/
def clHull (f : X → EReal) (x : X) : EReal :=
  sInf {μ : EReal |
    ∃ r : ℝ, μ = (r : EReal) ∧ (x, r) ∈ closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}}
/-- Unapplied unfolding equation for `clHull`. -/
theorem clHull_def (f : X → EReal) : clHull f = fun x ↦ sInf {μ : EReal |
    ∃ r : ℝ, μ = (r : EReal) ∧ (x, r) ∈ closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}} := by rfl
/-- Pointwise evaluation of `clHull`. -/
@[simp, grind =] theorem clHull_apply (f : X → EReal) (x : X) : clHull f x = sInf {μ : EReal |
    ∃ r : ℝ, μ = (r : EReal) ∧ (x, r) ∈ closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}} := by rfl
/-- The epigraph of `clHull f` is the closure of the epigraph of `f`. -/
theorem epigraph_clHull (f : X → EReal) :
    {p : X × ℝ | clHull f p.1 ≤ (p.2 : EReal)} =
      closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  epigraph_epigraphInf_eq_of_isClosed
    (upward_closure fun _ _ _ ↦ mem_epigraph_of_le) isClosed_closure
/-- The closed hull `clHull f` is lower semicontinuous. -/
theorem lowerSemicontinuous_clHull (f : X → EReal) : LowerSemicontinuous (clHull f) :=
  isClosed_epigraph_iff_lowerSemicontinuous.mp
    (by rw [epigraph_clHull]; exact isClosed_closure)
/-- The closed hull `clHull f` minorizes `f`. -/
theorem clHull_le (f : X → EReal) : clHull f ≤ f := fun _ ↦
  ereal_le_iff_forall_lt_coe.mpr fun _ hfr ↦ epigraphInf_le_of_mem (subset_closure hfr.le)
/-- `clHull f` is the greatest lower semicontinuous minorant of `f`. -/
theorem isGreatest_clHull (f : X → EReal) :
    IsGreatest {g : X → EReal | LowerSemicontinuous g ∧ g ≤ f} (clHull f) :=
  ⟨⟨lowerSemicontinuous_clHull f, clHull_le f⟩, fun _ ⟨hg, hgf⟩ ↦
    le_epigraphInf_of_subset_epigraph (closure_minimal (epigraph_anti hgf)
      (isClosed_epigraph_iff_lowerSemicontinuous.mpr hg))⟩
/-- Liminf characterization of `clHull f`: `(\mathrm{cl} f)(x) = \liminf_{x' \to x} f(x')`. -/
theorem clHull_eq_liminf (f : X → EReal) (x : X) : clHull f x = Filter.liminf f (𝓝 x) := by
  rw [Filter.liminf_eq]; apply le_antisymm
  · refine ereal_le_iff_forall_lt_coe.mpr fun r hlt ↦ ?_
    change (x, r) ∈ {p : X × ℝ | clHull f p.1 ≤ (p.2 : EReal)}
    rw [epigraph_clHull]; by_contra hnot
    rcases mem_nhds_prod_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hnot) with
      ⟨U, hU, V, hV, hUV⟩; refine not_le_of_gt hlt (le_sSup ?_); filter_upwards [hU] with x' hx'
    exact le_of_lt (not_le.mp fun (hmem : (x', r) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) ↦
      hUV ⟨hx', mem_of_mem_nhds hV⟩ (subset_closure hmem))
  · refine sSup_le fun a ha ↦ le_sInf ?_; rintro _ ⟨r, rfl, hxr⟩
    refine ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_
    rcases mem_closure_iff_nhds.mp hxr _ (prod_mem_nhds ha (Metric.ball_mem_nhds r hε)) with
      ⟨⟨x', s⟩, ⟨hx', hs⟩, hmem⟩; rw [Metric.mem_ball, Real.dist_eq] at hs
    exact le_trans hx' (le_trans hmem (EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp hs).2])))
private theorem clHull_eq_iSup_iInf_nhds (f : X → EReal) (x : X) :
    clHull f x = ⨆ U ∈ 𝓝 x, ⨅ x' ∈ U, f x' := by
  rw [clHull_eq_liminf, Filter.liminf_eq]; apply le_antisymm
  · exact sSup_le fun a ha ↦ le_iSup₂_of_le {x' : X | a ≤ f x'} ha (le_iInf₂ fun _ hx' ↦ hx')
  · refine iSup₂_le fun U hU ↦ le_sSup ?_; filter_upwards [hU] with x' hx'; exact iInf₂_le x' hx'
end ClHull
/-- Zero-neighborhood characterization of `clHull f` in a topological additive group. -/
theorem clHull_eq_iSup_nhds_zero [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (f : X → EReal) (x : X) : clHull f x = ⨆ V ∈ 𝓝 (0 : X), ⨅ x' ∈ ({x} + V : Set X), f x' := by
  rw [clHull_eq_iSup_iInf_nhds]; apply le_antisymm
  · refine iSup₂_le fun U hU ↦ le_iSup₂_of_le ((fun v : X ↦ x + v) ⁻¹' U)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU))
      (le_iInf₂ fun x' hx' ↦ ?_); rcases Set.mem_add.mp hx' with ⟨y, hy, v, hv, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]; exact iInf₂_le (x + v) hv
  · refine iSup₂_le fun V hV ↦ le_iSup₂_of_le ({x} + V) ?_ le_rfl
    have hpre : ({x} + V : Set X) = (fun z : X ↦ -x + z) ⁻¹' V := by
      ext z; simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, mem_preimage]
      exact ⟨fun ⟨v, hv, hzv⟩ ↦ by rw [← hzv, neg_add_cancel_left]; exact hv,
        fun hz ↦ ⟨-x + z, hz, add_neg_cancel_left x z⟩⟩
    rw [hpre]
    exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
/-- Characterization of `clHull f` over closed, convex, balanced `0`-neighborhoods in a locally
convex space. -/
theorem clHull_eq_iSup_closed_convex_balanced_nhds_zero [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (f : X → EReal) (x : X) : clHull f x =
      ⨆ V ∈ {V : Set X | V ∈ 𝓝 (0 : X) ∧ IsClosed V ∧ Convex ℝ V ∧ Balanced ℝ V},
        ⨅ x' ∈ ({x} + V : Set X), f x' := by
  rw [clHull_eq_iSup_nhds_zero]; apply le_antisymm (iSup₂_le fun W hW ↦ ?_)
    (iSup₂_le fun V hV ↦ le_iSup₂_of_le V hV.1 le_rfl)
  rcases (nhds_hasBasis_absConvex_closed ℝ X).mem_iff.mp hW with ⟨V, ⟨hVn, hVc, hVa⟩, hVW⟩
  exact le_iSup₂_of_le V ⟨hVn, hVc, hVa.2, hVa.1⟩
    (le_iInf₂ fun x' hx' ↦ iInf₂_le x' (Set.add_subset_add Set.Subset.rfl hVW hx'))
section CoHull
variable [AddCommMonoid X] [Module ℝ X]
/-- The convex hull `\mathrm{co} f` defined from the convex hull of the epigraph of `f`. -/
def coHull (f : X → EReal) (x : X) : EReal :=
  sInf {μ : EReal |
    ∃ r : ℝ, μ = (r : EReal) ∧ (x, r) ∈ convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}}
/-- Unapplied unfolding equation for `coHull`. -/
theorem coHull_def (f : X → EReal) : coHull f = fun x ↦ sInf {μ : EReal | ∃ r : ℝ,
    μ = (r : EReal) ∧ (x, r) ∈ convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}} := by rfl
/-- Pointwise evaluation of `coHull`. -/
@[simp, grind =] theorem coHull_apply (f : X → EReal) (x : X) : coHull f x = sInf {μ : EReal |
    ∃ r : ℝ, μ = (r : EReal) ∧
      (x, r) ∈ convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}} := by rfl
/-- The convex hull `coHull f` has convex epigraph. -/
theorem convex_epigraph_coHull (f : X → EReal) :
    Convex ℝ {p : X × ℝ | coHull f p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_epigraphInf
    (upward_convexHull fun _ _ _ ↦ mem_epigraph_of_le)
    (convex_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
/-- The convex hull `coHull f` minorizes `f`. -/
theorem coHull_le (f : X → EReal) : coHull f ≤ f := fun _ ↦
  ereal_le_iff_forall_lt_coe.mpr fun _ hfr ↦
    epigraphInf_le_of_mem (subset_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} hfr.le)
/-- Every convex minorant of `f` is bounded above by `coHull f`. -/
theorem le_coHull_of_convex_epigraph {f g : X → EReal}
    (hg : Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)}) (hgf : g ≤ f) : g ≤ coHull f :=
  le_epigraphInf_of_subset_epigraph (convexHull_min (epigraph_anti hgf) hg)
/-- `coHull f` is the greatest convex minorant of `f`. -/
theorem isGreatest_coHull (f : X → EReal) :
    IsGreatest {g : X → EReal | Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} ∧ g ≤ f}
      (coHull f) :=
  ⟨⟨convex_epigraph_coHull f, coHull_le f⟩,
    fun _ ⟨hg, hgf⟩ ↦ le_coHull_of_convex_epigraph hg hgf⟩
end CoHull
private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (((∑ i ∈ s, v i : ℝ) : EReal)) = ∑ i ∈ s, (v i : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
private theorem finset_sum_ereal_eq_top_of_mem_top {ι : Type*} {s : Finset ι} {u : ι → EReal}
    (hbot : ∀ i ∈ s, u i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : u i₀ = ⊤) :
    (∑ i ∈ s, u i) = ⊤ := by
  classical
  have hsum_bot : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, u i) ≠ ⊥ := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha]; exact mt EReal.add_eq_bot_iff.mp (by
        push Not; exact ⟨hbot a (ht (Finset.mem_insert_self a t')),
          ih (Finset.Subset.trans (Finset.subset_insert a t') ht)⟩)
  rw [← Finset.insert_erase hi₀, Finset.sum_insert (Finset.notMem_erase i₀ s), htop]
  exact EReal.top_add_of_ne_bot (hsum_bot (s.erase i₀) (Finset.erase_subset i₀ s))
/-- Simplex convex-combination formula for `coHull f` when `f` avoids `-\infty`. -/
theorem coHull_eq_iInf_simplex [AddCommGroup X] [Module ℝ X] {f : X → EReal}
    (hf : ∀ z : X, f z ≠ ⊥) (x : X) : coHull f x =
      ⨅ (k : ℕ) (_ : 1 ≤ k) (w : Fin k → ℝ) (_ : (∀ i, 0 < w i) ∧ ∑ i, w i = 1)
        (pts : Fin k → X) (_ : ∑ i, w i • pts i = x), ∑ i, erealScale (w i) f (pts i) := by
  classical apply le_antisymm
  · refine le_iInf₂ fun k _ ↦ le_iInf₂ fun w ⟨hw_pos, hw_sum⟩ ↦ le_iInf₂ fun pts hpts ↦ ?_
    by_cases htop : ∃ i : Fin k, f (pts i) = ⊤
    · rcases htop with ⟨i₀, hi₀⟩
      rw [finset_sum_ereal_eq_top_of_mem_top (fun i _ ↦ erealScale_ne_bot (hw_pos i).le hf _)
        (Finset.mem_univ i₀) (by rw [erealScale_of_pos (hw_pos i₀), hi₀,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr (hw_pos i₀))])]; exact le_top
    · push Not at htop; let vals : Fin k → ℝ := fun i ↦ (f (pts i)).toReal
      have hcm : (∑ i : Fin k, w i • (pts i, vals i)) ∈
          convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        (convex_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}).sum_mem
          (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦
          subset_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
            (mem_ofPred_eq.mpr (EReal.coe_toReal (htop i) (hf (pts i))).ge)
      rw [show (∑ i : Fin k, w i • (pts i, vals i)) = (x, ∑ i : Fin k, w i * vals i) from
        Prod.ext (by simpa [Prod.fst_sum] using hpts)
          (by simp [Prod.snd_sum, smul_eq_mul])] at hcm
      have hval_eq : (((∑ i : Fin k, w i * vals i : ℝ) : EReal)) =
          ∑ i : Fin k, erealScale (w i) f (pts i) := by
        rw [ereal_coe_finset_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [erealScale_of_pos (hw_pos i), EReal.coe_mul]
        conv_rhs => rw [← EReal.coe_toReal (htop i) (hf (pts i))]
      rw [← hval_eq]; exact epigraphInf_le_of_mem hcm
  · let C : Set (X × ℝ) := {p : X × ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (w : Fin k → ℝ)
      (pts : Fin k → X) (vals : Fin k → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, (pts i, vals i) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) ∧
      (∑ i, w i • pts i = p.1) ∧ (∑ i, w i * vals i = p.2)}
    have hsub : convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ⊆ C := by
      refine convexHull_min (fun p hp ↦ ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ p.1, fun _ ↦ p.2,
        fun _ ↦ zero_lt_one, by simp, fun _ ↦ hp, by simp, by simp⟩) ?_
      rintro p₁ ⟨k₁, hk₁, w₁, pts₁, vals₁, hw₁_pos, hw₁_sum, hmem₁, hpts₁, hvals₁⟩
        p₂ ⟨k₂, hk₂, w₂, pts₂, vals₂, hw₂_pos, hw₂_sum, hmem₂, hpts₂, hvals₂⟩ a b ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab
        simpa using ⟨k₂, hk₂, w₂, pts₂, vals₂, hw₂_pos, hw₂_sum, hmem₂, hpts₂, hvals₂⟩
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab
        simpa using ⟨k₁, hk₁, w₁, pts₁, vals₁, hw₁_pos, hw₁_sum, hmem₁, hpts₁, hvals₁⟩
      let e : Fin k₁ ⊕ Fin k₂ ≃ Fin (k₁ + k₂) := finSumFinEquiv
      let w' := Sum.elim (fun i ↦ a * w₁ i) (fun j ↦ b * w₂ j)
      let pts' := Sum.elim pts₁ pts₂; let vals' := Sum.elim vals₁ vals₂
      refine ⟨k₁ + k₂, by omega, fun r ↦ w' (e.symm r), fun r ↦ pts' (e.symm r),
        fun r ↦ vals' (e.symm r), ?_, ?_, ?_, ?_, ?_⟩
      · intro r; dsimp only [w']; rcases e.symm r with i | j
        · exact mul_pos ha_pos (hw₁_pos i)
        · exact mul_pos hb_pos (hw₂_pos j)
      · rw [e.symm.sum_comp w', Fintype.sum_sum_type]
        simp only [w', Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one,
          hab]
      · intro r
        change (pts' (e.symm r), vals' (e.symm r)) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
        rcases e.symm r with i | j; · exact hmem₁ i
        · exact hmem₂ j
      · rw [e.symm.sum_comp (fun s ↦ w' s • pts' s), Fintype.sum_sum_type]
        simp only [w', pts', Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum, hpts₁,
          hpts₂, Prod.fst_add, Prod.smul_fst]
      · rw [e.symm.sum_comp (fun s ↦ w' s * vals' s), Fintype.sum_sum_type]
        simp only [w', vals', Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, hvals₁,
          hvals₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine le_sInf ?_; rintro _ ⟨r, rfl, hxr⟩
    rcases hsub hxr with ⟨k, hk, w, pts, vals, hw_pos, hw_sum, hmem, hpts, hvals⟩
    dsimp only at hpts hvals
    refine iInf₂_le_of_le k hk <| iInf₂_le_of_le w ⟨hw_pos, hw_sum⟩ <| iInf₂_le_of_le pts hpts ?_
    rw [← hvals, ereal_coe_finset_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [erealScale_of_pos (hw_pos i), EReal.coe_mul]
    exact (EReal.coe_mul_le_coe_mul_iff (hw_pos i) _ _).mpr (hmem i)
end Envelopes
section ClCoHull
variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
/-- The closed convex hull `\overline{\mathrm{co}} f` from `closure (convexHull ℝ (epi f))`. -/
def clCoHull (f : X → EReal) (x : X) : EReal := sInf {μ : EReal | ∃ r : ℝ,
  μ = (r : EReal) ∧ (x, r) ∈ closure (convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})}
/-- Unapplied unfolding equation for `clCoHull`. -/
theorem clCoHull_def (f : X → EReal) : clCoHull f = fun x ↦ sInf {μ : EReal | ∃ r : ℝ,
    μ = (r : EReal) ∧
      (x, r) ∈ closure (convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})} := by rfl
/-- Pointwise evaluation of `clCoHull`. -/
@[simp, grind =] theorem clCoHull_apply (f : X → EReal) (x : X) : clCoHull f x =
    sInf {μ : EReal | ∃ r : ℝ, μ = (r : EReal) ∧
      (x, r) ∈ closure (convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})} := by rfl
/-- The epigraph of `clCoHull f` is `\overline{\mathrm{co}}(\mathrm{epi} f)`. -/
theorem epigraph_clCoHull (f : X → EReal) :
    {p : X × ℝ | clCoHull f p.1 ≤ (p.2 : EReal)} =
      closure (convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) :=
  epigraph_epigraphInf_eq_of_isClosed
    (upward_closure (upward_convexHull fun _ _ _ ↦ mem_epigraph_of_le)) isClosed_closure
/-- The closed convex hull `clCoHull f` is lower semicontinuous. -/
theorem lowerSemicontinuous_clCoHull (f : X → EReal) : LowerSemicontinuous (clCoHull f) :=
  isClosed_epigraph_iff_lowerSemicontinuous.mp
    (by rw [epigraph_clCoHull]; exact isClosed_closure)
/-- Under continuous addition and scalar multiplication, `clCoHull f` has convex epigraph. -/
theorem convex_epigraph_clCoHull [ContinuousAdd X] [ContinuousConstSMul ℝ X]
    (f : X → EReal) : Convex ℝ {p : X × ℝ | clCoHull f p.1 ≤ (p.2 : EReal)} := by
  rw [epigraph_clCoHull]; let S := convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
  intro p hp q hq a b ha hb hab
  have hpq : (p, q) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hp, hq⟩
  have hmaps : MapsTo (fun pq : (X × ℝ) × (X × ℝ) ↦ a • pq.1 + b • pq.2) (S ×ˢ S) S :=
    fun ⟨_, _⟩ ⟨hu, hv⟩ ↦
      (convex_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) hu hv ha hb hab
  exact hmaps.closure (((continuous_const_smul a).comp continuous_fst).add
    ((continuous_const_smul b).comp continuous_snd)) hpq
/-- Pointwise inequality `\overline{\mathrm{co}} f \le \mathrm{cl} f`. -/
theorem clCoHull_le_clHull (f : X → EReal) : clCoHull f ≤ clHull f :=
  epigraphInf_anti (closure_mono (subset_convexHull ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}))
/-- Pointwise inequality `\overline{\mathrm{co}} f \le f`. -/
theorem clCoHull_le (f : X → EReal) : clCoHull f ≤ f :=
  le_trans (clCoHull_le_clHull f) (clHull_le f)
/-- `clCoHull f` is the greatest lower semicontinuous convex minorant of `f`. -/
theorem isGreatest_clCoHull [ContinuousAdd X] [ContinuousConstSMul ℝ X] (f : X → EReal) :
    IsGreatest
      {g : X → EReal |
        Convex ℝ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous g ∧ g ≤ f}
      (clCoHull f) :=
  ⟨⟨convex_epigraph_clCoHull f, lowerSemicontinuous_clCoHull f, clCoHull_le f⟩,
    fun _ ⟨hg_conv, hg_lsc, hgf⟩ ↦ le_epigraphInf_of_subset_epigraph
      (closure_minimal (convexHull_min (epigraph_anti hgf) hg_conv)
        (isClosed_epigraph_iff_lowerSemicontinuous.mpr hg_lsc))⟩
end ClCoHull

/-! ### Supremum functions, compact upper-semicontinuous families, and active sets -/

section SupremumFamily
variable {T X : Type*}
/-- The pointwise supremum `f(x) = \sup_{t \in T} f_t(x)` of an indexed family of functions. -/
def supFun (F : T → X → EReal) (x : X) : EReal := ⨆ t : T, F t x
/-- Unapplied unfolding equation for `supFun`. -/
theorem supFun_def (F : T → X → EReal) : supFun F = fun x ↦ ⨆ t : T, F t x := by rfl
/-- Pointwise evaluation of `supFun`. -/
@[simp, grind =] theorem supFun_apply (F : T → X → EReal) (x : X) :
    supFun F x = ⨆ t : T, F t x := by rfl
/-- Each member of the family is bounded above by `supFun F`. -/
theorem le_supFun (F : T → X → EReal) (t : T) (x : X) : F t x ≤ supFun F x := le_iSup (F · x) t
/-- Upper-bound universal property of `supFun`. -/
theorem supFun_le_iff {F : T → X → EReal} {x : X} {a : EReal} :
    supFun F x ≤ a ↔ ∀ t : T, F t x ≤ a := iSup_le_iff
/-- On a nonempty index set, if every member avoids `-\infty` then `supFun F` avoids `-\infty`. -/
theorem supFun_ne_bot [Nonempty T] {F : T → X → EReal} {x : X} (hbot : ∀ t : T, F t x ≠ ⊥) :
    supFun F x ≠ ⊥ := let ⟨t₀⟩ := ‹Nonempty T›
  ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (hbot t₀)) (le_supFun F t₀ x))
/-- Supremum of a nonempty `\Gamma_0(X)` family with nonempty domain belongs to `\Gamma_0(X)`. -/
theorem IsGammaZero.supFun [Nonempty T] [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    (hdom : (effDom (supFun F)).Nonempty) : IsGammaZero (supFun F) := by
  have hepi : {p : X × ℝ | Papers.arxiv_2012_04942.supFun F p.1 ≤ (p.2 : EReal)} =
      ⋂ t : T, {p : X × ℝ | F t p.1 ≤ (p.2 : EReal)} := by ext ⟨x, r⟩; simp
  exact ⟨hdom, fun x ↦ supFun_ne_bot (fun t ↦ (hF t).ne_bot x),
    hepi ▸ convex_iInter (fun t ↦ (hF t).convex_epigraph),
    lowerSemicontinuous_iSup (fun t ↦ (hF t).lowerSemicontinuous)⟩
/-- Compact Hausdorff index set with indexwise upper-semicontinuous evaluations `t ↦ F t z`. -/
def IsCompactUscFamily [TopologicalSpace T] (F : T → X → EReal) : Prop :=
  CompactSpace T ∧ T2Space T ∧ ∀ z : X, UpperSemicontinuous (fun t : T ↦ F t z)
/-- Unfolding equation for `IsCompactUscFamily`. -/
theorem isCompactUscFamily_def [TopologicalSpace T] (F : T → X → EReal) : IsCompactUscFamily F =
    (CompactSpace T ∧ T2Space T ∧ ∀ z : X, UpperSemicontinuous (fun t : T ↦ F t z)) := by rfl
section CompactUscProjections
variable [TopologicalSpace T] {F : T → X → EReal}
/-- Equivalence unpacking `IsCompactUscFamily`. -/
@[simp, grind =] theorem isCompactUscFamily_iff : IsCompactUscFamily F ↔
    CompactSpace T ∧ T2Space T ∧ ∀ z : X, UpperSemicontinuous (fun t : T ↦ F t z) := by rfl
/-- Compactness of the index space from `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.compactSpace (hF : IsCompactUscFamily F) : CompactSpace T := hF.1
/-- Hausdorff separation of the index space from `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.t2Space (hF : IsCompactUscFamily F) : T2Space T := hF.2.1
/-- Indexwise upper semicontinuity from `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.upperSemicontinuous (hF : IsCompactUscFamily F) (z : X) :
    UpperSemicontinuous (fun t : T ↦ F t z) := hF.2.2 z
/-- Adjoining a single function via `T ⊕ Unit` preserves `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.sumUnit (hF : IsCompactUscFamily F) (g : X → EReal) :
    IsCompactUscFamily (Sum.elim F (fun _ : Unit ↦ g)) := by
  have := hF.compactSpace; have := hF.t2Space
  refine ⟨inferInstance, inferInstance, fun z ↦ upperSemicontinuous_iff_isOpen_preimage.mpr ?_⟩
  exact fun y ↦ isOpen_sum_iff.mpr ⟨(hF.upperSemicontinuous z).isOpen_preimage y,
    continuous_const.upperSemicontinuous.isOpen_preimage y⟩
end CompactUscProjections
/-- Supremum of a family extended by an isolated index equals `max (supFun F x) (g x)`. -/
theorem supFun_sumUnit (F : T → X → EReal) (g : X → EReal) (x : X) :
    supFun (Sum.elim F (fun _ : Unit ↦ g)) x = max (supFun F x) (g x) := by
  simp [supFun_apply, iSup_sum]
/-- Effective domain of a supremum extended by an isolated index. -/
@[simp] theorem effDom_supFun_sumUnit (F : T → X → EReal) (g : X → EReal) :
    effDom (supFun (Sum.elim F (fun _ : Unit ↦ g))) = effDom (supFun F) ∩ effDom g := by
  ext x; rw [mem_effDom_iff, mem_inter_iff, mem_effDom_iff, mem_effDom_iff, supFun_sumUnit,
    max_lt_iff]
/-- The `\varepsilon`-active set `\{t \in T : f(x) - \varepsilon \le f_t(x)\}`. -/
def epsActiveSet (F : T → X → EReal) (ε : ℝ) (x : X) : Set T := {t | supFun F x - ε ≤ F t x}
/-- Unapplied unfolding equation for `epsActiveSet`. -/
theorem epsActiveSet_def (F : T → X → EReal) (ε : ℝ) (x : X) :
    epsActiveSet F ε x = {t : T | supFun F x - (ε : EReal) ≤ F t x} := by rfl
/-- Membership in `epsActiveSet F ε x`. -/
@[simp, grind =] theorem mem_epsActiveSet_iff {F : T → X → EReal} {ε : ℝ} {x : X} {t : T} :
    t ∈ epsActiveSet F ε x ↔ supFun F x - (ε : EReal) ≤ F t x := by rfl
/-- Real-valued characterization of `epsActiveSet` at `x ∈ effDom (supFun F)`. -/
theorem mem_epsActiveSet_iff_toReal [Nonempty T] {F : T → X → EReal} {ε : ℝ} {x : X}
    (hx : x ∈ effDom (supFun F)) (hbot : ∀ s : T, F s x ≠ ⊥) {t : T} :
    t ∈ epsActiveSet F ε x ↔ (supFun F x).toReal - ε ≤ (F t x).toReal := by
  rw [mem_epsActiveSet_iff]; conv_lhs =>
    rw [(EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) (supFun_ne_bot hbot)).symm,
      (EReal.coe_toReal (mem_effDom_iff_ne_top.mp (lt_of_le_of_lt (le_supFun F t x) hx))
        (hbot t)).symm, ← EReal.coe_sub, EReal.coe_le_coe_iff]
/-- Monotonicity of `epsActiveSet` in the tolerance `ε`. -/
theorem epsActiveSet_mono {F : T → X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    epsActiveSet F ε₁ x ⊆ epsActiveSet F ε₂ x :=
  fun _ ht ↦ le_trans (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr hε)) ht
/-- Closedness of `epsActiveSet` when `t ↦ F t x` is upper semicontinuous. -/
theorem isClosed_epsActiveSet [TopologicalSpace T] {F : T → X → EReal} {x : X}
    (husc : UpperSemicontinuous (fun t : T ↦ F t x)) (ε : ℝ) : IsClosed (epsActiveSet F ε x) :=
  husc.isClosed_preimage (supFun F x - (ε : EReal))
/-- Compactness of `epsActiveSet` under `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.isCompact_epsActiveSet [TopologicalSpace T] {F : T → X → EReal}
    (hF : IsCompactUscFamily F) (ε : ℝ) (x : X) : IsCompact (epsActiveSet F ε x) := by
  have := hF.compactSpace; exact (isClosed_epsActiveSet (hF.upperSemicontinuous x) ε).isCompact
/-- The exact active index set `T(x) := T_0(x)`. -/
def activeSet (F : T → X → EReal) (x : X) : Set T := epsActiveSet F 0 x
/-- Unfolding equation for `activeSet`. -/
theorem activeSet_def (F : T → X → EReal) (x : X) : activeSet F x = epsActiveSet F 0 x := by rfl
/-- Membership in `activeSet F x` holds iff `F t x` attains `supFun F x`. -/
@[simp, grind =] theorem mem_activeSet_iff {F : T → X → EReal} {x : X} {t : T} :
    t ∈ activeSet F x ↔ F t x = supFun F x := by
  rw [activeSet_def, mem_epsActiveSet_iff, EReal.coe_zero, sub_zero]
  exact ⟨fun h ↦ le_antisymm (le_supFun F t x) h, fun h ↦ h.ge⟩
/-- For `ε ≥ 0`, `activeSet F x ⊆ epsActiveSet F ε x`. -/
theorem activeSet_subset_epsActiveSet {F : T → X → EReal} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    activeSet F x ⊆ epsActiveSet F ε x := epsActiveSet_mono hε x
/-- Under `IsCompactUscFamily` on a nonempty index set, the active set `T(x)` is nonempty. -/
theorem IsCompactUscFamily.activeSet_nonempty [TopologicalSpace T] [Nonempty T]
    {F : T → X → EReal} (hF : IsCompactUscFamily F) (x : X) : (activeSet F x).Nonempty := by
  have := hF.compactSpace
  rcases ((hF.upperSemicontinuous x).upperSemicontinuousOn (s := Set.univ)).exists_isMaxOn
      Set.univ_nonempty isCompact_univ with ⟨t₀, -, hmax⟩; exact ⟨t₀, mem_activeSet_iff.mpr
    (le_antisymm (le_supFun F t₀ x) (iSup_le fun t ↦ isMaxOn_iff.mp hmax t (mem_univ t)))⟩
/-- Nonemptiness of `epsActiveSet F ε x` (`ε ≥ 0`) on a nonempty `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.epsActiveSet_nonempty [TopologicalSpace T] [Nonempty T]
    {F : T → X → EReal} (hF : IsCompactUscFamily F) {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    (epsActiveSet F ε x).Nonempty :=
  (hF.activeSet_nonempty x).mono (activeSet_subset_epsActiveSet hε x)
/-- The augmented `\varepsilon`-active set `T_\varepsilon(x) \cup \{t : f_t(x) \ge 0\}`. -/
def posEpsActiveSet (F : T → X → EReal) (ε : ℝ) (x : X) : Set T :=
  epsActiveSet F ε x ∪ {t : T | (0 : EReal) ≤ F t x}
/-- Unfolding equation for `posEpsActiveSet`. -/
theorem posEpsActiveSet_def (F : T → X → EReal) (ε : ℝ) (x : X) :
    posEpsActiveSet F ε x = epsActiveSet F ε x ∪ {t : T | (0 : EReal) ≤ F t x} := by rfl
/-- Membership in `posEpsActiveSet F ε x`. -/
@[simp, grind =] theorem mem_posEpsActiveSet_iff {F : T → X → EReal} {ε : ℝ} {x : X} {t : T} :
    t ∈ posEpsActiveSet F ε x ↔ t ∈ epsActiveSet F ε x ∨ (0 : EReal) ≤ F t x := by rfl
/-- Inclusion `epsActiveSet F ε x ⊆ posEpsActiveSet F ε x`. -/
theorem epsActiveSet_subset_posEpsActiveSet (F : T → X → EReal) (ε : ℝ) (x : X) :
    epsActiveSet F ε x ⊆ posEpsActiveSet F ε x := subset_union_left
/-- Compactness of `posEpsActiveSet` under `IsCompactUscFamily`. -/
theorem IsCompactUscFamily.isCompact_posEpsActiveSet [TopologicalSpace T] {F : T → X → EReal}
    (hF : IsCompactUscFamily F) (ε : ℝ) (x : X) : IsCompact (posEpsActiveSet F ε x) := by
  have := hF.compactSpace; exact ((isClosed_epsActiveSet (hF.upperSemicontinuous x) ε).union
    ((hF.upperSemicontinuous x).isClosed_preimage 0)).isCompact
private theorem lt_coe_max_toReal_add_one {u : EReal} (hu : u < ⊤) :
    u < ((max u.toReal 0 + 1 : ℝ) : EReal) := by
  have htop : u ≠ ⊤ := ne_of_lt hu; induction h : u with
  | top => exact absurd h htop
  | bot => exact EReal.bot_lt_coe _
  | coe r => rw [EReal.coe_lt_coe_iff, EReal.toReal_coe]; linarith [le_max_left r 0]
/-- Domain intersection identity for the supremum of a compact upper-semicontinuous family. -/
theorem effDom_supFun_eq_iInter [TopologicalSpace T] {F : T → X → EReal}
    (hF : IsCompactUscFamily F) : effDom (supFun F) = ⋂ t : T, effDom (F t) := by
  classical have := hF.compactSpace
  apply Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun t ↦ lt_of_le_of_lt (le_supFun F t x) hx)
  intro z hz; simp only [mem_iInter, mem_effDom_iff] at hz ⊢
  let m : T → ℝ := fun t ↦ max (F t z).toReal 0 + 1
  rcases isCompact_univ.elim_finite_subcover (fun t ↦ {s : T | F s z < (m t : EReal)})
    (fun t ↦ (hF.upperSemicontinuous z).isOpen_preimage (m t : EReal))
    (fun t _ ↦ mem_iUnion.mpr ⟨t, lt_coe_max_toReal_add_one (hz t)⟩) with ⟨S, hS⟩
  refine lt_of_le_of_lt (b := ((S.fold max 0 m : ℝ) : EReal)) (iSup_le fun t ↦ ?_)
    (EReal.coe_lt_top _)
  rcases mem_iUnion₂.mp (hS (mem_univ t)) with ⟨i, hiS, htV⟩; exact le_trans htV.le
    (EReal.coe_le_coe_iff.mpr ((Finset.le_fold_max (m i)).mpr (Or.inr ⟨i, hiS, le_rfl⟩)))
/-- Conical-hull intersection identity for the shifted effective domain of `supFun F`. -/
theorem nonnegSmul_effDom_supFun_sub_eq_iInter [AddCommGroup X] [Module ℝ X] [TopologicalSpace T]
    {F : T → X → EReal} (hF : IsCompactUscFamily F) (hconv : ∀ t : T, Convex ℝ (effDom (F t)))
    {x : X} (hx : x ∈ effDom (supFun F)) :
    Set.Ici (0 : ℝ) • (effDom (supFun F) - {x}) =
      ⋂ t : T, Set.Ici (0 : ℝ) • (effDom (F t) - {x}) := by
  classical have := hF.compactSpace
  refine Subset.antisymm (subset_iInter fun t ↦ Set.smul_subset_smul_left
    (Set.sub_subset_sub_right fun y hy ↦ lt_of_le_of_lt (le_supFun F t y) hy)) fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, le_rfl, 0, Set.mem_sub.mpr ⟨x, hx, x, rfl, sub_self x⟩, zero_smul ℝ 0⟩
  simp only [mem_iInter] at hz
  have hex : ∀ t : T, ∃ α : ℝ, 0 < α ∧ ∃ z_t ∈ effDom (F t), α • (z_t - x) = z := fun t ↦ by
    rcases Set.mem_smul.mp (hz t) with ⟨α, hα_nn, w, hw, hαw⟩
    rcases Set.mem_sub.mp hw with ⟨z_t, hz_t, x', hx', rfl⟩
    rw [Set.mem_singleton_iff.mp hx'] at hαw; refine ⟨α, lt_of_le_of_ne hα_nn ?_, z_t, hz_t, hαw⟩
    rintro rfl; exact hz0 (zero_smul ℝ (z_t - x) ▸ hαw).symm
  choose α hα_pos zPt hzPt hα_eq using hex
  let m : T → ℝ := fun t ↦ max (F t (zPt t)).toReal 0 + 1
  rcases isCompact_univ.elim_finite_subcover (fun t ↦ {s : T | F s (zPt t) < (m t : EReal)})
    (fun t ↦ (hF.upperSemicontinuous (zPt t)).isOpen_preimage (m t : EReal))
    (fun t _ ↦ mem_iUnion.mpr ⟨t, lt_coe_max_toReal_add_one (hzPt t)⟩) with ⟨S, hS⟩
  by_cases hS_ne : S.Nonempty
  · let αBar : ℝ := S.sup' hS_ne α; obtain ⟨i₀, hi₀⟩ := hS_ne
    have hαBar_pos : 0 < αBar := lt_of_lt_of_le (hα_pos i₀) (Finset.le_sup' α hi₀)
    let y : X := x + αBar⁻¹ • z; have hy_dom : y ∈ effDom (supFun F) := by
      rw [effDom_supFun_eq_iInter hF, mem_iInter]; intro t
      rcases mem_iUnion₂.mp (hS (mem_univ t)) with ⟨i, hiS, htV⟩; let θ : ℝ := αBar⁻¹ * α i
      have hθ1 : θ ≤ 1 :=
        (inv_mul_le_iff₀ hαBar_pos).mpr ((Finset.le_sup' α hiS).trans_eq (mul_one αBar).symm)
      rw [show y = (1 - θ) • x + θ • zPt i by
        dsimp [y, θ]; rw [← hα_eq i, smul_smul, sub_smul, one_smul, smul_sub]; abel]
      exact hconv t (lt_of_le_of_lt (le_supFun F t x) hx) (lt_trans htV (EReal.coe_lt_top (m i)))
        (sub_nonneg.mpr hθ1) (mul_nonneg (inv_nonneg.mpr hαBar_pos.le) (hα_pos i).le)
        (sub_add_cancel 1 θ)
    exact Set.mem_smul.mpr ⟨αBar, hαBar_pos.le, y - x, Set.mem_sub.mpr ⟨y, hy_dom, x, rfl, rfl⟩,
      by dsimp [y]; rw [add_sub_cancel_left, smul_inv_smul₀ hαBar_pos.ne']⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
    have hy_dom : z + x ∈ effDom (supFun F) := by
      rw [effDom_supFun_eq_iInter hF, mem_iInter]; intro t
      have ht := hS (mem_univ t); simp [hS_ne] at ht
    exact Set.mem_smul.mpr ⟨1, zero_le_one, (z + x) - x,
      Set.mem_sub.mpr ⟨z + x, hy_dom, x, rfl, rfl⟩, by simp⟩
/-- Conical-hull intersection identity for a `\Gamma_0(X)` family under `IsCompactUscFamily`. -/
theorem nonnegSmul_effDom_supFun_sub_eq_iInter_of_isGammaZero
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [TopologicalSpace T]
    {F : T → X → EReal} (hF : IsCompactUscFamily F) (hΓ : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) :
    Set.Ici (0 : ℝ) • (effDom (supFun F) - {x}) =
      ⋂ t : T, Set.Ici (0 : ℝ) • (effDom (F t) - {x}) :=
  nonnegSmul_effDom_supFun_sub_eq_iInter hF (fun t ↦ (hΓ t).convex_effDom) hx
end SupremumFamily
end
end Papers.arxiv_2012_04942
end
