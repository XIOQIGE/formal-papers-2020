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

public import Papers.arxiv_2012_04942.ApproxSubdiff
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Data.EReal.Operations

/-!
# Finite-Dimensional Section Subdifferential Formulas (`arXiv:2012.04942v1`)

Proves from first principles under standard Lean axioms the finite-dimensional section
representations of the convex subdifferential $\partial f(x)$ of the pointwise supremum
$f = \sup_{t \in T} f_t$ of a family $\{f_t : t \in T\} \subseteq \Gamma_0(X)$ at
$x \in \mathrm{dom}\,f$:

* In full generality without topological or compactness assumptions on the index set $T$, via
  the $\varepsilon$-active index sets $T_\varepsilon(x)$.
* Under the compact Hausdorff upper-semicontinuous hypothesis (eq. (22)), via the exact active
  index set $T(x)$.

## Source correspondence

* Section 4 (eq. (34), `main.tex` L1248–1272): `subdiff_supFun_eq_iInter_finDim_epsActive`
  (Hantoute–López–Zălinescu finite-dimensional section representation).
* Section 4 (eq. (35), `main.tex` L1275–1295): `subdiff_supFun_eq_iInter_finDim_active`
  (Correa–Hantoute–López active-set finite-dimensional section representation under eq. (22)).
-/

public section
noncomputable section

namespace Papers.arxiv_2012_04942
open Filter Set Topology
open scoped Pointwise

/-! ### 1. Extended-Real Arithmetic Preliminaries -/

private lemma nonpos_of_forall_pos_mul_le {a : ℝ} (b : ℝ) (h : ∀ k : ℝ, 0 < k → k * a ≤ b) :
    a ≤ 0 := by
  by_contra ha; push Not at ha
  have hle := h ((max b 0 + 1) / a) (div_pos (by positivity) ha)
  rw [div_mul_cancel₀ _ ha.ne'] at hle; linarith [le_max_left b 0]
private lemma ereal_sub_coe_ne_bot {u : EReal} (hu : u ≠ ⊥) (c : ℝ) :
    u - (c : EReal) ≠ ⊥ := by induction u <;> simp_all [← EReal.coe_sub]
private lemma ereal_sub_coe_lt_top_iff {u : EReal} (hu : u ≠ ⊥) (c : ℝ) :
    u - (c : EReal) < ⊤ ↔ u < ⊤ := by induction u <;> simp_all [← EReal.coe_sub, EReal.coe_lt_top]
private lemma ereal_sub_coe_le_coe_iff (u : EReal) (c r : ℝ) :
    u - (c : EReal) ≤ (r : EReal) ↔ u ≤ ((r + c : ℝ) : EReal) := by
  induction u with
  | bot | top => simp
  | coe s => rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]
private lemma ereal_sub_coe_lt_coe_iff {u : EReal} (hu : u ≠ ⊥) (c r : ℝ) :
    u - (c : EReal) < (r : EReal) ↔ u < ((r + c : ℝ) : EReal) := by
  induction u with
  | bot => exact absurd rfl hu
  | coe s => rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, sub_lt_iff_lt_add]
  | top => simp
private lemma toReal_sub_coe {u : EReal} (hu_bot : u ≠ ⊥) (hu_top : u < ⊤) (c : ℝ) :
    (u - (c : EReal)).toReal = u.toReal - c := by
  conv_lhs => rw [(EReal.coe_toReal hu_top.ne hu_bot).symm, ← EReal.coe_sub, EReal.toReal_coe]

/-! ### 2. Easy Inclusion (`⊇`) for Both Section Formulas -/

private lemma iInter_finDim_active_subset_epsActive {T X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (x : X) :
    (⋂ L ∈ finDimSubspacesThrough x, ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) x)) ⊆
    ⋂ L ∈ finDimSubspacesThrough x, ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) x) :=
  iInter₂_mono fun _ _ ↦ iInter₂_mono fun _ hε ↦ (closedConvexHull ℝ).monotone <|
    Set.add_subset_add_right <| biUnion_subset_biUnion_left <|
      activeSet_subset_epsActiveSet (mem_Ioi.mp hε).le x

private lemma iInter_finDim_epsActive_subset_subdiff {T X : Type*} [Nonempty T] [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) :
    (⋂ L ∈ finDimSubspacesThrough x, ⋂ ε ∈ Set.Ioi (0 : ℝ),
      closedConvexHull ℝ ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) x)) ⊆ subdiff (supFun F) x := by
  have hsup_bot : ∀ z : X, supFun F z ≠ ⊥ := fun z ↦ supFun_ne_bot fun t ↦ (hF t).ne_bot z
  intro xStar hxStar; rw [mem_subdiff_iff_toReal hsup_bot hx]; intro y hy
  let L : Submodule ℝ X := Submodule.span ℝ ({x, y} : Set X)
  have hL : L ∈ finDimSubspacesThrough x := mem_finDimSubspacesThrough_iff.mpr
    ⟨FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton y).insert x),
      Submodule.subset_span (Set.mem_insert x {y})⟩
  have hyD : y ∈ (L : Set X) ∩ effDom (supFun F) :=
    ⟨Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y)), hy⟩
  set d : ℝ := (supFun F y).toReal - (supFun F x).toReal
  have hbound : ∀ ε : ℝ, 0 < ε → xStar (y - x) ≤ d + 2 * ε := fun ε hε ↦ by
    let b : ℝ := d + 2 * ε
    have hsub : (⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) x ⊆
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} := by
      rintro _ ⟨uStar, huStar, nStar, hnStar, rfl⟩
      rcases mem_iUnion₂.mp huStar with ⟨t, ht, hu_t⟩
      have hy_t := mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t y) (mem_effDom_iff.mp hy))
      have hu_le := toReal_add_sub_le_toReal_of_mem_epsSubdiff hu_t hy_t
      have ht_act := (mem_epsActiveSet_iff_toReal hx (fun s ↦ (hF s).ne_bot x)).mp ht
      have hfty := EReal.toReal_le_toReal (le_supFun F t y) ((hF t).ne_bot y)
        (mem_effDom_iff_ne_top.mp hy)
      have hn_le : nStar (y - x) ≤ 0 := (mem_normalCone_iff.mp hnStar).2 y hyD
      change uStar (y - x) + nStar (y - x) ≤ d + 2 * ε; dsimp [d]; linarith
    have hH_conv : Convex ℝ {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} :=
      (by ext wStar; simp [weakDualPairing_apply] :
        {wStar : WeakDual ℝ X | wStar (y - x) ≤ b} = (weakDualPairing X (y - x)) ⁻¹' Iic b) ▸
        (convex_Iic b).linear_preimage (weakDualPairing X (y - x))
    exact closedConvexHull_min hsub hH_conv
      (isClosed_Iic.preimage (WeakDual.eval_continuous (y - x)))
      (mem_iInter₂.mp (mem_iInter₂.mp hxStar L hL) ε hε)
  have hle : xStar (y - x) ≤ d := by
    by_contra hgt; push Not at hgt; linarith [hbound ((xStar (y - x) - d) / 4) (by linarith)]
  dsimp [d] at hle; linarith

/-! ### 3. Translation and Normalization Reduction to $x = 0$ and $f(0) = 0$ -/

private def shiftedFamily {T X : Type*} [Add X] (F : T → X → EReal) (x : X) (t : T) (z : X) :
    EReal := F t (x + z) - ((supFun F x).toReal : EReal)
private lemma epigraph_shift_sub {X : Type*} [Add X] (g : X → EReal) (x : X) (c : ℝ) :
    {p : X × ℝ | g (x + p.1) - (c : EReal) ≤ (p.2 : EReal)} =
      (fun p : X × ℝ ↦ (x + p.1, p.2 + c)) ⁻¹' {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} := by
  ext ⟨z, r⟩; simp [ereal_sub_coe_le_coe_iff]
private lemma supFun_shiftedFamily {T X : Type*} [Add X] (F : T → X → EReal) (x z : X) :
    supFun (shiftedFamily F x) z = supFun F (x + z) - ((supFun F x).toReal : EReal) := by
  rw [supFun_apply, supFun_apply]; exact EReal.iSup_sub_coe (fun t ↦ F t (x + z)) _

section ShiftReduction
variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma epsSubdiff_shift_sub (g : X → EReal) (x : X) (c ε : ℝ) :
    epsSubdiff (fun z ↦ g (x + z) - (c : EReal)) ε 0 = epsSubdiff g ε x := by
  rw [epsSubdiff_sub_const]; ext wStar
  rw [mem_epsSubdiff_iff, mem_epsSubdiff_iff, mem_effDom_iff, mem_effDom_iff, add_zero]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun y ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun z ↦ ?_⟩⟩
  · simpa [add_sub_cancel, sub_zero] using h3 (y - x)
  · simpa [add_sub_cancel_left, sub_zero] using h3 (x + z)
private lemma epsSubdiff_shiftedFamily (F : T → X → EReal) (x : X) (t : T) (ε : ℝ) :
    epsSubdiff (shiftedFamily F x t) ε 0 = epsSubdiff (F t) ε x :=
  epsSubdiff_shift_sub (F t) x _ ε
private lemma subdiff_supFun_shiftedFamily (F : T → X → EReal) (x : X) :
    subdiff (supFun (shiftedFamily F x)) 0 = subdiff (supFun F) x := by
  rw [← epsSubdiff_zero, ← epsSubdiff_zero, funext (supFun_shiftedFamily F x),
    epsSubdiff_shift_sub]
private lemma isCompactUscFamily_shiftedFamily [TopologicalSpace T] {F : T → X → EReal}
    (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t)) (x : X) :
    IsCompactUscFamily (shiftedFamily F x) := by
  refine isCompactUscFamily_iff.mpr ⟨hSH.compactSpace, hSH.t2Space, fun z ↦
    upperSemicontinuous_iff_isOpen_preimage.mpr fun a ↦ ?_⟩
  set c : ℝ := (supFun F x).toReal
  induction a with
  | bot => convert isOpen_empty; ext t; simp
  | coe r =>
    convert (hSH.upperSemicontinuous (x + z)).isOpen_preimage ((r + c : ℝ) : EReal) using 1
    ext t; exact ereal_sub_coe_lt_coe_iff ((hF t).ne_bot (x + z)) c r
  | top =>
    convert (hSH.upperSemicontinuous (x + z)).isOpen_preimage ⊤ using 1
    ext t; exact ereal_sub_coe_lt_top_iff ((hF t).ne_bot (x + z)) c

private lemma isGammaZero_shiftedFamily [IsTopologicalAddGroup X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) (x : X) (t : T) : IsGammaZero (shiftedFamily F x t) := by
  set c : ℝ := (supFun F x).toReal
  refine isGammaZero_iff.mpr ⟨?_, fun z ↦ ereal_sub_coe_ne_bot ((hF t).ne_bot (x + z)) c, ?_, ?_⟩
  · obtain ⟨y₀, hy₀⟩ := (hF t).effDom_nonempty
    refine ⟨y₀ - x, mem_effDom_iff.mpr ?_⟩; change F t (x + (y₀ - x)) - (c : EReal) < ⊤
    rw [add_sub_cancel, ereal_sub_coe_lt_top_iff ((hF t).ne_bot y₀)]; exact mem_effDom_iff.mp hy₀
  · rw [show shiftedFamily F x t = fun z ↦ F t (x + z) - (c : EReal) from rfl]
    change Convex ℝ {p : X × ℝ | F t (x + p.1) - (c : EReal) ≤ (p.2 : EReal)}
    rw [epigraph_shift_sub]
    rintro ⟨z₁, r₁⟩ hp₁ ⟨z₂, r₂⟩ hp₂ a b ha hb hab; simp only [mem_preimage] at hp₁ hp₂ ⊢
    have hpt : (x + (a • z₁ + b • z₂), a * r₁ + b * r₂ + c) =
        a • (x + z₁, r₁ + c) + b • (x + z₂, r₂ + c) := by
      ext
      · calc x + (a • z₁ + b • z₂) = (a + b) • x + (a • z₁ + b • z₂) := by rw [hab, one_smul]
          _ = a • (x + z₁) + b • (x + z₂) := by rw [add_smul, smul_add, smul_add]; abel
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        calc a * r₁ + b * r₂ + c = a * r₁ + b * r₂ + (a + b) * c := by rw [hab, one_mul]
          _ = a * (r₁ + c) + b * (r₂ + c) := by ring
    simpa [hpt] using (hF t).convex_epigraph hp₁ hp₂ ha hb hab
  · rw [← isClosed_epigraph_iff_lowerSemicontinuous,
      show shiftedFamily F x t = fun z ↦ F t (x + z) - (c : EReal) from rfl,
      epigraph_shift_sub]
    exact (isClosed_epigraph_iff_lowerSemicontinuous.mpr
      (hF t).lowerSemicontinuous).preimage
      ((continuous_const.add continuous_fst).prodMk (continuous_snd.add continuous_const))

variable [Nonempty T]
private lemma supFun_shiftedFamily_zero {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) : supFun (shiftedFamily F x) 0 = 0 := by
  have hsup_bot : supFun F x ≠ ⊥ := supFun_ne_bot fun t ↦ (hF t).ne_bot x
  rw [supFun_shiftedFamily F x 0, add_zero]
  conv_lhs => arg 1; rw [(EReal.coe_toReal (mem_effDom_iff_ne_top.mp hx) hsup_bot).symm]
  rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
private lemma mem_effDom_supFun_shiftedFamily_iff {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) (x z : X) :
    z ∈ effDom (supFun (shiftedFamily F x)) ↔ x + z ∈ effDom (supFun F) := by
  rw [mem_effDom_iff, mem_effDom_iff, supFun_shiftedFamily F x z,
    ereal_sub_coe_lt_top_iff (supFun_ne_bot fun t ↦ (hF t).ne_bot (x + z))]
private lemma normalCone_inter_shiftedFamily {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) {L : Submodule ℝ X} (hxL : x ∈ L) :
    normalCone ((L : Set X) ∩ effDom (supFun (shiftedFamily F x))) 0 =
      normalCone ((L : Set X) ∩ effDom (supFun F)) x := by
  have h0D : (0 : X) ∈ (L : Set X) ∩ effDom (supFun (shiftedFamily F x)) :=
    ⟨L.zero_mem, (mem_effDom_supFun_shiftedFamily_iff hF x 0).mpr (by simpa using hx)⟩
  ext nStar; rw [mem_normalCone_iff, mem_normalCone_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨hxL, hx⟩, fun y ⟨hyL, hy⟩ ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨h0D, fun z ⟨hzL, hz⟩ ↦ ?_⟩⟩
  · have hz := (mem_effDom_supFun_shiftedFamily_iff hF x (y - x)).mpr
      (by simpa [add_sub_cancel] using hy)
    simpa [sub_zero] using h (y - x) ⟨L.sub_mem hyL hxL, hz⟩
  · simpa [add_sub_cancel_left, sub_zero] using
      h (x + z) ⟨L.add_mem hxL hzL, (mem_effDom_supFun_shiftedFamily_iff hF x z).mp hz⟩
private lemma epsActiveSet_shiftedFamily [IsTopologicalAddGroup X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) (ε : ℝ) :
    epsActiveSet (shiftedFamily F x) ε 0 = epsActiveSet F ε x := by
  have h0 : (0 : X) ∈ effDom (supFun (shiftedFamily F x)) := by
    rw [mem_effDom_iff, supFun_shiftedFamily_zero hF hx]; exact EReal.zero_lt_top
  ext t; rw [mem_epsActiveSet_iff_toReal h0 (fun s ↦ (isGammaZero_shiftedFamily hF x s).ne_bot 0),
    mem_epsActiveSet_iff_toReal hx (fun s ↦ (hF s).ne_bot x),
    supFun_shiftedFamily_zero hF hx, EReal.toReal_zero]
  have htx : F t x < ⊤ := lt_of_le_of_lt (le_supFun F t x) (mem_effDom_iff.mp hx)
  change (0 : ℝ) - ε ≤ (F t (x + 0) - ((supFun F x).toReal : EReal)).toReal ↔ _
  rw [add_zero, toReal_sub_coe ((hF t).ne_bot x) htx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma activeSet_shiftedFamily [IsTopologicalAddGroup X] {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) :
    activeSet (shiftedFamily F x) 0 = activeSet F x := by
  rw [activeSet_def, activeSet_def, epsActiveSet_shiftedFamily hF hx 0]
end ShiftReduction

/-! ### 4. Finite-Dimensional Simplex Interiority and Direction Perturbation -/

private lemma exists_finBasis_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    {M : Submodule ℝ X} [FiniteDimensional ℝ M] {D : Set X} (hM : Submodule.span ℝ D = M) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ M), ∀ i : Fin n, (b i : X) ∈ D := by
  let S : Set M := {v : M | (v : X) ∈ D}
  have himg : Subtype.val '' S = D := by
    ext z; simp only [S, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hM ▸ Submodule.subset_span hz, hz⟩⟩
  have hmap : Submodule.map M.subtype (Submodule.span ℝ S) = Submodule.map M.subtype ⊤ := by
    rw [Submodule.map_span, Submodule.coe_subtype, himg, hM, M.map_subtype_top]
  have htop : ⊤ ≤ Submodule.span ℝ S :=
    (Submodule.map_injective_of_injective M.injective_subtype hmap).ge
  let ι := (linearIndepOn_empty ℝ (id : M → M)).extend (empty_subset S)
  let b₀ : Module.Basis ι ℝ M := Module.Basis.ofSpan htop
  have hb₀ : ∀ i : ι, (b₀ i : X) ∈ D := fun i ↦
    Module.Basis.ofSpan_subset htop (Set.mem_range_self (f := ⇑b₀) i)
  let _ : Fintype ι := FiniteDimensional.fintypeBasisIndex b₀
  let eqv := Fintype.equivFin ι
  exact ⟨Fintype.card ι, b₀.reindex eqv, fun j ↦ by
    rw [Module.Basis.reindex_apply]; exact hb₀ (eqv.symm j)⟩

private lemma mem_section_and_supFun_le_of_mem_coordinateSimplex
    {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) (hsup0 : supFun F 0 = 0)
    {L M : Submodule ℝ X} {n : ℕ} [Nonempty (Fin n)] (b : Module.Basis (Fin n) ℝ M)
    (hb_mem : ∀ i : Fin n, (b i : X) ∈ (L : Set X) ∩ effDom (supFun F))
    {u : M} (hu : b.equivFun u ∈ TauCeti.coordinateSimplex (Fin n)) :
    let B : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (supFun F (b i : X)).toReal)
    (u : X) ∈ (L : Set X) ∩ effDom (supFun F) ∧ supFun F (u : X) ≤ (B : EReal) := by
  intro B; let D : Set X := (L : Set X) ∩ effDom (supFun F)
  have h0_dom : (0 : X) ∈ effDom (supFun F) := mem_effDom_iff.mpr (hsup0 ▸ EReal.zero_lt_top)
  have hsup_Γ : IsGammaZero (supFun F) := IsGammaZero.supFun hF ⟨0, h0_dom⟩
  have hD_conv : Convex ℝ D := L.convex.inter hsup_Γ.convex_effDom
  rcases (TauCeti.mem_coordinateSimplex (Fin n) (b.equivFun u)).mp hu with ⟨hc_nn, hc_sum⟩
  let w : Option (Fin n) → ℝ :=
    fun o ↦ Option.casesOn o (1 - ∑ i : Fin n, b.equivFun u i) (b.equivFun u)
  let pts : Option (Fin n) → X := fun o ↦ Option.casesOn o (0 : X) fun i ↦ (b i : X)
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
    rintro (_ | i) _; exacts [sub_nonneg.mpr hc_sum, hc_nn i]
  have hw_sum : ∑ o : Option (Fin n), w o = 1 := by rw [Fintype.sum_option]; dsimp [w]; linarith
  have hpts_sum : ∑ o : Option (Fin n), w o • pts o = (u : X) := by
    rw [Fintype.sum_option]; dsimp [w, pts]; rw [smul_zero, zero_add]
    calc ∑ i : Fin n, b.equivFun u i • (b i : X)
        = M.subtype (∑ i : Fin n, b.equivFun u i • b i) :=
          (map_sum M.subtype (fun i : Fin n ↦ b.equivFun u i • b i) Finset.univ).symm
      _ = (u : X) := congrArg Subtype.val (b.sum_equivFun u)
  have huD : (u : X) ∈ D := by
    rw [← hpts_sum]; refine hD_conv.sum_mem hw_nn hw_sum ?_
    rintro (_ | i) _; exacts [⟨L.zero_mem, h0_dom⟩, hb_mem i]
  have hepi : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
      (pts o, B) ∈ {p : X × ℝ | supFun F p.1 ≤ (p.2 : EReal)} := by
    rintro (_ | i) _
    · simp only [mem_ofPred_eq]; dsimp [pts]
      rw [hsup0, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact le_max_left 0 _
    · simp only [mem_ofPred_eq]; dsimp [pts]
      rw [hsup_Γ.apply_eq_coe_toReal (hb_mem i).2, EReal.coe_le_coe_iff]
      exact (Finset.le_sup' (fun j : Fin n ↦ (supFun F (b j : X)).toReal)
        (Finset.mem_univ i)).trans (le_max_right 0 _)
  have hsum_epi := hsup_Γ.convex_epigraph.sum_mem hw_nn hw_sum hepi
  have hp_eq : ∑ o : Option (Fin n), w o • (pts o, B) = ((u : X), B) := by
    ext
    · simpa [Prod.fst_sum] using hpts_sum
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hp_eq, mem_ofPred_eq] at hsum_epi; exact ⟨huD, hsum_epi⟩

private lemma exists_mem_section_lt_of_notMem_closedConvexHull
    {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) (hsup0 : supFun F 0 = 0)
    {L : Submodule ℝ X} [FiniteDimensional ℝ L] {ε : ℝ} {A : Set (WeakDual ℝ X)}
    (hA_ne : A.Nonempty) (hA_sub : A ⊆ ⋃ t ∈ epsActiveSet F ε 0, epsSubdiff (F t) ε 0)
    {xStar : WeakDual ℝ X}
    (hxStar_not : xStar ∉
      closedConvexHull ℝ (A + normalCone ((L : Set X) ∩ effDom (supFun F)) 0)) :
    ∃ y ∈ (L : Set X) ∩ effDom (supFun F), ∃ γ : ℝ, γ < xStar y ∧ ∀ uStar ∈ A, uStar y ≤ γ := by
  let D : Set X := (L : Set X) ∩ effDom (supFun F)
  have h0_dom : (0 : X) ∈ effDom (supFun F) := mem_effDom_iff.mpr (hsup0 ▸ EReal.zero_lt_top)
  have h0D : (0 : X) ∈ D := ⟨L.zero_mem, h0_dom⟩
  have hD_conv : Convex ℝ D := L.convex.inter (IsGammaZero.supFun hF ⟨0, h0_dom⟩).convex_effDom
  let M : Submodule ℝ X := Submodule.span ℝ D
  have : FiniteDimensional ℝ M :=
    Submodule.finiteDimensional_of_le (Submodule.span_le.mpr Set.inter_subset_left : M ≤ L)
  obtain ⟨n, b, hb_mem⟩ := exists_finBasis_subset (M := M) (D := D) rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hD_zero : ∀ z ∈ D, z = 0 := fun z hz ↦ congrArg Subtype.val
      (by simpa using (b.sum_equivFun ⟨z, Submodule.subset_span hz⟩).symm :
        (⟨z, Submodule.subset_span hz⟩ : M) = 0)
    have hNC_univ : normalCone D 0 = Set.univ := Set.ext fun wStar ↦ by
      simp only [mem_normalCone_iff, mem_univ, iff_true]
      exact ⟨h0D, fun z hz ↦ by rw [hD_zero z hz, sub_self, map_zero]⟩
    obtain ⟨uStar₀, huStar₀⟩ := hA_ne
    exact False.elim (hxStar_not (subset_closedConvexHull <| hNC_univ ▸
      ⟨uStar₀, huStar₀, xStar - uStar₀, mem_univ _, add_sub_cancel uStar₀ xStar⟩))
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩; let e : M ≃L[ℝ] (Fin n → ℝ) := b.equivFunL
    obtain ⟨c₀, hc₀⟩ := TauCeti.nonempty_interior_coordinateSimplex (Fin n)
    let v₀ : M := e.symm c₀; have he_v₀ : e v₀ = c₀ := e.apply_symm_apply c₀
    let B := max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (supFun F (b i : X)).toReal)
    have hv₀_mem : (v₀ : X) ∈ D ∧ supFun F (v₀ : X) ≤ (B : EReal) := by
      refine mem_section_and_supFun_le_of_mem_coordinateSimplex hF hsup0 b hb_mem ?_
      change e v₀ ∈ TauCeti.coordinateSimplex (Fin n); rw [he_v₀]; exact interior_subset hc₀
    have hA_v₀ : ∀ uStar ∈ A, uStar (v₀ : X) ≤ B + 2 * ε := fun uStar huStar ↦ by
      rcases mem_iUnion₂.mp (hA_sub huStar) with ⟨t, ht_act, hu_t⟩
      have hv₀_t := mem_effDom_iff.mpr
        (lt_of_le_of_lt (le_supFun F t (v₀ : X)) (mem_effDom_iff.mp hv₀_mem.1.2))
      have hu_le := toReal_add_sub_le_toReal_of_mem_epsSubdiff hu_t hv₀_t
      have ht_le := (mem_epsActiveSet_iff_toReal h0_dom (fun s ↦ (hF s).ne_bot 0)).mp ht_act
      have hle := (le_supFun F t (v₀ : X)).trans hv₀_mem.2
      rw [hsup0, EReal.toReal_zero] at ht_le
      rw [(hF t).apply_eq_coe_toReal hv₀_t, EReal.coe_le_coe_iff] at hle
      rw [sub_zero] at hu_le; linarith
    let U_M : Set M :=
      (fun w : M ↦ v₀ + w) ⁻¹' (e ⁻¹' interior (TauCeti.coordinateSimplex (Fin n)))
    have hU_open : IsOpen U_M :=
      (isOpen_interior.preimage e.continuous).preimage (continuous_const.add continuous_id)
    have h0U : (0 : M) ∈ U_M := by
      change e (v₀ + 0) ∈ interior (TauCeti.coordinateSimplex (Fin n)); rwa [add_zero, he_v₀]
    obtain ⟨φ, γ, hφC, hφx⟩ := geometric_hahn_banach_closed_point
      convex_closedConvexHull isClosed_closedConvexHull hxStar_not
    obtain ⟨d, hd_eq⟩ := WeakDual.exists_forall_apply_eq_apply φ
    have hγx : γ < xStar d := by rwa [hd_eq xStar] at hφx
    have hd_lt : ∀ zStar ∈ A + normalCone D 0, zStar d < γ := fun zStar hz ↦ by
      have h := hφC zStar (subset_closedConvexHull hz); rwa [hd_eq zStar] at h
    obtain ⟨uStar₀, huStar₀⟩ := hA_ne
    have hd_polar : d ∈ negPolarDual (normalCone D 0) := mem_negPolarDual_iff.mpr fun nStar hn ↦
      nonpos_of_forall_pos_mul_le (γ - uStar₀ d) fun k hk ↦ by
        have hkn : k • nStar ∈ normalCone D 0 := mem_normalCone_iff.mpr
          ⟨(mem_normalCone_iff.mp hn).1, fun z hz ↦
            mul_nonpos_of_nonneg_of_nonpos hk.le ((mem_normalCone_iff.mp hn).2 z hz)⟩
        have hlt := hd_lt (uStar₀ + k • nStar) ⟨uStar₀, huStar₀, k • nStar, hkn, rfl⟩
        change uStar₀ d + k * nStar d < γ at hlt; linarith
    have hd_cl : d ∈ closure (Set.Ici (0 : ℝ) • D) := by
      have h := hd_polar; rwa [negPolarDual_normalCone_eq_closure_Ici_smul hD_conv h0D,
        show D - ({(0 : X)} : Set X) = D by simp] at h
    have hcone_sub_M : Set.Ici (0 : ℝ) • D ⊆ (M : Set X) := by
      rintro _ ⟨r, _, z, hz, rfl⟩; exact M.smul_mem r (Submodule.subset_span hz)
    let d_M : M := ⟨d, closure_minimal hcone_sub_M M.isClosed_of_finiteDimensional hd_cl⟩
    have hdM_cl : d_M ∈ closure {v : M | (v : X) ∈ Set.Ici (0 : ℝ) • D} :=
      mem_closure_iff.mpr fun V hV hdV ↦ by
        rcases isOpen_induced_iff.mp hV with ⟨V_X, hVX_open, rfl⟩
        obtain ⟨z, hzV, hzK⟩ := mem_closure_iff.mp hd_cl V_X hVX_open hdV
        exact ⟨⟨z, hcone_sub_M hzK⟩, hzV, hzK⟩
    set δ : ℝ := xStar d - γ; have hδ_pos : 0 < δ := sub_pos.mpr hγx
    set Q : ℝ := max (B + 2 * ε - xStar (v₀ : X)) 0 + 1; have hQ_pos : 0 < Q := by positivity
    set θ : ℝ := (δ / 4) / Q; have hθ_pos : 0 < θ := div_pos (by positivity) hQ_pos
    have hθ_lt : θ * (B + 2 * ε - xStar (v₀ : X)) < δ / 2 := by
      have hle : θ * (B + 2 * ε - xStar (v₀ : X)) ≤ θ * Q := mul_le_mul_of_nonneg_left
        (by dsimp [Q]; linarith [le_max_left (B + 2 * ε - xStar (v₀ : X)) 0]) hθ_pos.le
      linarith [div_mul_cancel₀ (δ / 4) hQ_pos.ne']
    have hO_open : IsOpen {c_M : M | θ⁻¹ • (d_M - c_M) ∈ U_M} :=
      hU_open.preimage ((continuous_const_smul θ⁻¹).comp (continuous_const.sub continuous_id))
    obtain ⟨c_M, hc_O, hc_K⟩ := mem_closure_iff.mp hdM_cl _ hO_open
      (show θ⁻¹ • (d_M - d_M) ∈ U_M by simpa using h0U)
    let w : M := θ⁻¹ • (d_M - c_M)
    have hv₀w_D : ((v₀ + w : M) : X) ∈ D :=
      (mem_section_and_supFun_le_of_mem_coordinateSimplex hF hsup0 b hb_mem
        (interior_subset hc_O)).1
    rcases Set.mem_smul.mp hc_K with ⟨r₁, hr₁_nn, z₁, hz₁_D, hc_eq⟩
    set r : ℝ := r₁ + θ; have hr_pos : 0 < r := by linarith [show 0 ≤ r₁ from hr₁_nn]
    let y : X := (r₁ / r) • z₁ + (θ / r) • ((v₀ + w : M) : X)
    have hy_D : y ∈ D := hD_conv hz₁_D hv₀w_D (div_nonneg hr₁_nn hr_pos.le)
      (div_nonneg hθ_pos.le hr_pos.le) (by rw [← add_div, div_self hr_pos.ne'])
    have hry_eq : r • y = d + θ • (v₀ : X) := by
      have h1 : r • y = r₁ • z₁ + θ • ((v₀ + w : M) : X) := by
        dsimp [y]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr_pos.ne',
          mul_div_cancel₀ _ hr_pos.ne']
      have h2 : c_M + θ • (v₀ + w) = d_M + θ • v₀ := by
        dsimp [w]; rw [smul_add, smul_inv_smul₀ hθ_pos.ne']; abel
      rw [h1, hc_eq, show (c_M : X) + θ • ((v₀ + w : M) : X) = d + θ • (v₀ : X) from
        congrArg Subtype.val h2]
    refine ⟨y, hy_D, (γ + θ * (B + 2 * ε)) / r, ?_, fun uStar huStar ↦ ?_⟩
    · rw [div_lt_iff₀ hr_pos, mul_comm _ r]
      have hxry : r * xStar y = xStar d + θ * xStar (v₀ : X) := by
        rw [← smul_eq_mul, ← map_smul, hry_eq, map_add, map_smul, smul_eq_mul]
      linarith
    · rw [le_div_iff₀ hr_pos, mul_comm _ r]
      have hury : r * uStar y = uStar d + θ * uStar (v₀ : X) := by
        rw [← smul_eq_mul, ← map_smul, hry_eq, map_add, map_smul, smul_eq_mul]
      have hud := (hd_lt uStar ⟨uStar, huStar, 0, zero_mem_normalCone h0D, add_zero uStar⟩).le
      linarith [mul_le_mul_of_nonneg_left (hA_v₀ uStar huStar) hθ_pos.le]

/-! ### 5. Finite-Dimensional Section Formula in Full Generality (eq. (34)) -/

private lemma subdiff_zero_contradiction {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t))
    (hsup0 : supFun F 0 = 0) {xStar : WeakDual ℝ X} (hxStar : xStar ∈ subdiff (supFun F) 0)
    {s c : ℝ} (hs : 0 < s) {z : X} (hc : c < xStar z)
    (hsup : supFun F (s • z) ≤ ((s * c : ℝ) : EReal)) : False := by
  have hsup_bot : ∀ w : X, supFun F w ≠ ⊥ := fun w ↦ supFun_ne_bot fun t ↦ (hF t).ne_bot w
  have h0_dom : (0 : X) ∈ effDom (supFun F) := mem_effDom_iff.mpr (hsup0 ▸ EReal.zero_lt_top)
  have hsz_dom := mem_effDom_iff.mpr (lt_of_le_of_lt hsup (EReal.coe_lt_top _))
  have hsub := (mem_subdiff_iff_toReal hsup_bot h0_dom).mp hxStar (s • z) hsz_dom
  have h := hsup
  rw [(IsGammaZero.supFun hF ⟨0, h0_dom⟩).apply_eq_coe_toReal hsz_dom, EReal.coe_le_coe_iff] at h
  rw [hsup0, EReal.toReal_zero, zero_add, sub_zero, map_smul, smul_eq_mul] at hsub
  linarith [mul_lt_mul_of_pos_left hc hs]

section GeneralSectionFormula
variable {T X : Type*} [Nonempty T] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]

private lemma subdiff_supFun_zero_subset_epsActive
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) (hsup0 : supFun F 0 = 0)
    {L : Submodule ℝ X} [FiniteDimensional ℝ L] {ε : ℝ} (hε : 0 < ε) :
    subdiff (supFun F) 0 ⊆
      closedConvexHull ℝ ((⋃ t ∈ epsActiveSet F ε 0, epsSubdiff (F t) ε 0) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) 0) := by
  intro xStar hxStar; by_contra hxStar_not
  let D : Set X := (L : Set X) ∩ effDom (supFun F); let M : Submodule ℝ X := Submodule.span ℝ D
  let A : Set (WeakDual ℝ X) := ⋃ t ∈ epsActiveSet F ε 0, epsSubdiff (F t) ε 0
  have h0_dom : (0 : X) ∈ effDom (supFun F) := mem_effDom_iff.mpr (hsup0 ▸ EReal.zero_lt_top)
  have hft0_dom : ∀ t : T, (0 : X) ∈ effDom (F t) := fun t ↦
    mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t 0) (mem_effDom_iff.mp h0_dom))
  have hft0_nonpos : ∀ t : T, (F t 0).toReal ≤ 0 := fun t ↦ by
    have hle : F t 0 ≤ 0 := hsup0 ▸ le_supFun F t 0
    rwa [(hF t).apply_eq_coe_toReal (hft0_dom t), ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  have hconj_ge : ∀ (t : T) (uStar : WeakDual ℝ X),
      ((-(F t 0).toReal : ℝ) : EReal) ≤ fenchelConj (F t) uStar := fun t uStar ↦ by
    have hfy := sub_le_fenchelConj (F t) 0 uStar
    rwa [map_zero, (hF t).apply_eq_coe_toReal (hft0_dom t), ← EReal.coe_sub, zero_sub] at hfy
  have hconj_nn : ∀ (t : T) (uStar : WeakDual ℝ X), (0 : EReal) ≤ fenchelConj (F t) uStar :=
    fun t uStar ↦ (EReal.coe_nonneg.mpr (by linarith [hft0_nonpos t])).trans (hconj_ge t uStar)
  have hA_ne : A.Nonempty := by
    have hlt : ((-(ε / 2) : ℝ) : EReal) < ⨆ t : T, F t 0 := by
      rw [← supFun_apply, hsup0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp hlt
    have ht₀_act : t₀ ∈ epsActiveSet F ε 0 := by
      rw [mem_epsActiveSet_iff, hsup0, ← EReal.coe_zero, ← EReal.coe_sub, zero_sub]
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans ht₀.le
    obtain ⟨uStar₀, huStar₀⟩ := (hF t₀).epsSubdiff_nonempty (hft0_dom t₀) hε
    exact ⟨uStar₀, mem_biUnion ht₀_act huStar₀⟩
  obtain ⟨y, hyD, γ'', hγ''_lt, hA_le⟩ :=
    exists_mem_section_lt_of_notMem_closedConvexHull hF hsup0 hA_ne Subset.rfl hxStar_not
  have hyM : y ∈ M := Submodule.subset_span hyD
  let G : Set (WeakDual ℝ X × ℝ) := {p | ∃ (t : T) (uStar mStar : WeakDual ℝ X),
    p.1 = uStar + mStar ∧ mStar ∈ annihilatorSubspace (M : Set X) ∧
    fenchelConj (F t) uStar ≤ (p.2 : EReal)}
  have hG_ne : G.Nonempty := by
    obtain ⟨uStar₀, huStar₀⟩ := hA_ne; rcases mem_iUnion₂.mp huStar₀ with ⟨t₀, _, hu₀⟩
    have hle := (mem_epsSubdiff_iff_add_fenchelConj_le.mp hu₀).2.2
    have hne_top : fenchelConj (F t₀) uStar₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot ((hF t₀).ne_bot 0)] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    exact ⟨(uStar₀, (fenchelConj (F t₀) uStar₀).toReal), t₀, uStar₀, 0, (add_zero uStar₀).symm,
      zero_mem_annihilatorSubspace _, EReal.le_coe_toReal hne_top⟩
  have hx0_cl : (xStar, (0 : ℝ)) ∈ closure (convexHull ℝ G) := by
    by_contra hnot
    obtain ⟨Ψ, c, hΨ_cl, hΨx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ G).closure isClosed_closure hnot
    let φ : WeakDual ℝ X →L[ℝ] ℝ := Ψ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
    set α : ℝ := Ψ (0, 1) with hα_def
    obtain ⟨z, hz_eq⟩ := WeakDual.exists_forall_apply_eq_apply φ
    have hΨ_decomp : ∀ (wStar : WeakDual ℝ X) (r : ℝ), Ψ (wStar, r) = wStar z + α * r :=
      fun wStar r ↦ by
        have hpair : ((wStar, r) : WeakDual ℝ X × ℝ) =
            (wStar, 0) + r • ((0 : WeakDual ℝ X), (1 : ℝ)) := by ext <;> simp
        rw [hpair, map_add, map_smul, smul_eq_mul, ← hα_def, mul_comm r α]; congr 1
        exact hz_eq wStar
    have hcz : c < xStar z := by rwa [hΨ_decomp xStar 0, mul_zero, add_zero] at hΨx
    have hGz : ∀ p ∈ G, p.1 z + α * p.2 < c := fun p hp ↦ by
      have hlt := hΨ_cl p (subset_closure (subset_convexHull ℝ G hp))
      rwa [hΨ_decomp p.1 p.2] at hlt
    obtain ⟨⟨wStar₀, r₀⟩, t₀, uStar₀, mStar₀, hw₀, hm₀, hr₀⟩ := hG_ne
    have hα_nonpos : α ≤ 0 := nonpos_of_forall_pos_mul_le (c - wStar₀ z - α * r₀) fun k hk ↦ by
      have hlt := hGz (wStar₀, r₀ + k)
        ⟨t₀, uStar₀, mStar₀, hw₀, hm₀, hr₀.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
      dsimp at hlt; linarith
    let s : ℝ := by classical exact if α = 0 then 1 else (-α)⁻¹
    have hs_pos : 0 < s := by
      dsimp [s]; split_ifs with hα0
      · exact zero_lt_one
      · exact inv_pos.mpr (neg_pos.mpr (lt_of_le_of_ne hα_nonpos hα0))
    have hft_sz : ∀ t : T, F t (s • z) ≤ ((s * c : ℝ) : EReal) := fun t ↦ by
      conv_lhs => rw [← (hF t).biconjugate_eq]
      rw [TauCeti.fenchelConjugate_le_iff]; intro uStar; rw [weakDualPairing_flip_apply]
      have hbot := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hconj_nn t uStar))
      induction hconj : fenchelConj (F t) uStar with
      | bot => exact absurd hconj hbot
      | top => rw [EReal.sub_top]; exact bot_le
      | coe w =>
        have huG : (uStar, w) ∈ G :=
          ⟨t, uStar, 0, (add_zero uStar).symm, zero_mem_annihilatorSubspace _, hconj.le⟩
        have hlt := mul_lt_mul_of_pos_left (hGz (uStar, w) huG) hs_pos
        dsimp at hlt; rw [map_smul, smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        dsimp [s] at hlt ⊢; split_ifs at hlt ⊢ with hα0
        · have hw_nn : 0 ≤ w := EReal.coe_nonneg.mp (hconj ▸ hconj_nn t uStar)
          rw [hα0] at hlt; linarith
        · have hsc : (-α)⁻¹ * (uStar z + α * w) = (-α)⁻¹ * uStar z - w := by
            rw [mul_add, ← mul_assoc, show (-α)⁻¹ * α = -1 by field_simp [neg_ne_zero.mpr hα0]]
            ring
          linarith
    exact subdiff_zero_contradiction hF hsup0 hxStar hs_pos hcz (supFun_le_iff.mpr hft_sz)
  set K : ℝ := 1 + max 0 (((supFun F y).toReal - γ'') / (ε / 2))
  have hK_ge_one : 1 ≤ K := by
    dsimp [K]; linarith [le_max_left (0 : ℝ) (((supFun F y).toReal - γ'') / (ε / 2))]
  let H : Set (WeakDual ℝ X × ℝ) := {p | p.1 y - K * p.2 ≤ γ''}
  have hGH : G ⊆ H := by
    rintro ⟨wStar, r⟩ ⟨t, uStar, mStar, rfl, hm_ann, hconj_r⟩; dsimp [H] at hconj_r ⊢
    have hwy : (uStar + mStar) y = uStar y := by
      change uStar y + mStar y = uStar y
      rw [(mem_annihilatorSubspace_iff.mp hm_ann) y hyM, add_zero]
    rw [hwy]; have hft0_r := EReal.coe_le_coe_iff.mp ((hconj_ge t uStar).trans hconj_r)
    have hr_nn : 0 ≤ r := by linarith [hft0_nonpos t]
    rcases lt_or_ge r (ε / 2) with hr_lt | hr_ge
    · have ht_act : t ∈ epsActiveSet F ε 0 := by
        rw [mem_epsActiveSet_iff_toReal h0_dom (fun s ↦ (hF s).ne_bot 0),
          hsup0, EReal.toReal_zero]
        linarith
      have hu_sub : uStar ∈ epsSubdiff (F t) ε 0 :=
        mem_epsSubdiff_iff_add_fenchelConj_le.mpr ⟨(hF t).ne_bot 0, hft0_dom t, by
          rw [map_zero, zero_add]
          exact (add_le_add (hsup0 ▸ le_supFun F t 0 : F t 0 ≤ 0) hconj_r).trans
            (by rw [zero_add, EReal.coe_le_coe_iff]; linarith)⟩
      linarith [hA_le uStar (mem_biUnion ht_act hu_sub),
        mul_nonneg (show 0 ≤ K by linarith) hr_nn]
    · have hy_t := mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t y) (mem_effDom_iff.mp hyD.2))
      have hfy := (sub_le_fenchelConj (F t) y uStar).trans hconj_r
      rw [(hF t).apply_eq_coe_toReal hy_t, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
      have hfty := EReal.toReal_le_toReal (le_supFun F t y) ((hF t).ne_bot y)
        (mem_effDom_iff_ne_top.mp hyD.2)
      have hdiv : ((supFun F y).toReal - γ'') / (ε / 2) ≤ K - 1 := by
        dsimp [K]; linarith [le_max_right (0 : ℝ) (((supFun F y).toReal - γ'') / (ε / 2))]
      linarith [(div_le_iff₀ (half_pos hε)).mp hdiv,
        mul_le_mul_of_nonneg_left hr_ge (show 0 ≤ K - 1 by linarith)]
  let ell : (WeakDual ℝ X × ℝ) →ₗ[ℝ] ℝ :=
    (weakDualPairing X y).comp (LinearMap.fst ℝ (WeakDual ℝ X) ℝ) -
      K • LinearMap.snd ℝ (WeakDual ℝ X) ℝ
  have hH_conv : Convex ℝ H :=
    (by ext ⟨wStar, r⟩; simp [H, ell, weakDualPairing_apply] : H = ell ⁻¹' Iic γ'') ▸
      (convex_Iic γ'').linear_preimage ell
  have hx0_H : (xStar, (0 : ℝ)) ∈ H := closure_minimal (convexHull_min hGH hH_conv)
    (isClosed_Iic.preimage (((WeakDual.eval_continuous y).comp continuous_fst).sub
      (continuous_const.mul continuous_snd))) hx0_cl
  dsimp [H] at hx0_H; linarith

/-- Finite-dimensional section representation of the subdifferential of $f = \sup_{t \in T} f_t$
for any nonempty family $\{f_t : t \in T\} \subseteq \Gamma_0(X)$ at $x \in \mathrm{dom}\,f$:
$$\partial f(x) = \bigcap_{L \in \mathcal{F}(x),\,\varepsilon > 0}
  \overline{\mathrm{co}}\!\left(\bigcup_{t \in T_\varepsilon(x)} \partial_\varepsilon f_t(x)
    + \mathrm{N}_{L \cap \mathrm{dom}\,f}(x)\right).$$ -/
theorem subdiff_supFun_eq_iInter_finDim_epsActive {F : T → X → EReal}
    (hF : ∀ t : T, IsGammaZero (F t)) {x : X} (hx : x ∈ effDom (supFun F)) :
    subdiff (supFun F) x =
      ⋂ L ∈ finDimSubspacesThrough x, ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x) +
            normalCone ((L : Set X) ∩ effDom (supFun F)) x) := by
  refine Subset.antisymm (fun xStar hxStar ↦ mem_iInter₂.mpr fun L hL ↦
    mem_iInter₂.mpr fun ε hε ↦ ?_) (iInter_finDim_epsActive_subset_subdiff hF hx)
  rcases mem_finDimSubspacesThrough_iff.mp hL with ⟨hL_fin, hxL⟩
  have hxStar₀ : xStar ∈ subdiff (supFun (shiftedFamily F x)) 0 := by
    rwa [subdiff_supFun_shiftedFamily F x]
  have hmem := subdiff_supFun_zero_subset_epsActive (isGammaZero_shiftedFamily hF x)
    (supFun_shiftedFamily_zero hF hx) (L := L) (mem_Ioi.mp hε) hxStar₀
  rwa [epsActiveSet_shiftedFamily hF hx ε, normalCone_inter_shiftedFamily hF hx hxL,
    show (⋃ t ∈ epsActiveSet F ε x, epsSubdiff (shiftedFamily F x t) ε 0) =
      ⋃ t ∈ epsActiveSet F ε x, epsSubdiff (F t) ε x from
      iUnion₂_congr fun t _ ↦ epsSubdiff_shiftedFamily F x t ε] at hmem
end GeneralSectionFormula

/-! ### 6. Active-Set Finite-Dimensional Section Formula under eq. (22) (eq. (35)) -/

private lemma toReal_smul_le_of_isGammaZero {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {g : X → EReal} (hg : IsGammaZero g) (h0 : (0 : X) ∈ effDom g)
    {z : X} (hz : z ∈ effDom g) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • z ∈ effDom g ∧ (g (θ • z)).toReal ≤ (1 - θ) * (g 0).toReal + θ * (g z).toReal := by
  have hθz_dom : θ • z ∈ effDom g := by
    simpa using hg.convex_effDom h0 hz (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  have he0 : ((0 : X), (g 0).toReal) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    mem_ofPred_eq.mpr (hg.apply_eq_coe_toReal h0).le
  have hez : (z, (g z).toReal) ∈ {p : X × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    mem_ofPred_eq.mpr (hg.apply_eq_coe_toReal hz).le
  have he := hg.convex_epigraph he0 hez (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  rw [mem_ofPred_eq] at he
  simp only [Prod.smul_fst, smul_zero, Prod.fst_add, zero_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at he
  rw [hg.apply_eq_coe_toReal hθz_dom, EReal.coe_le_coe_iff] at he; exact ⟨hθz_dom, he⟩

section ActiveSectionFormula
variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

private lemma exists_step_lt_of_notMem_active_section
    {F : T → X → EReal} (hF : ∀ t : T, IsGammaZero (F t)) (hsup0 : supFun F 0 = 0)
    {ε : ℝ} (hε : 0 < ε) {y : X} (hy : y ∈ effDom (supFun F)) {γ μ : ℝ} (hγμ : γ < μ)
    (hact_le : ∀ t ∈ activeSet F 0, ∀ uStar ∈ epsSubdiff (F t) ε 0, uStar y ≤ γ) (t : T) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1, F t (s • y) < ((s * μ : ℝ) : EReal) := by
  have h0_t := mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t 0) (hsup0 ▸ EReal.zero_lt_top))
  have hy_t := mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t y) (mem_effDom_iff.mp hy))
  by_cases ht : t ∈ activeSet F 0
  · have hft0_real : (F t 0).toReal = 0 := by
      rw [mem_activeSet_iff.mp ht, hsup0, EReal.toReal_zero]
    have hsup_le : VariationalAnalysis.supportFun (weakDualPairing X).flip
        (epsSubdiff (F t) ε 0) y ≤ (γ : EReal) :=
      (VariationalAnalysis.supportFun_le_iff (weakDualPairing X).flip).mpr fun uStar hu ↦ by
        rw [weakDualPairing_flip_apply]; exact EReal.coe_le_coe_iff.mpr (hact_le t ht uStar hu)
    rw [supportFun_epsSubdiff_eq_epsDirDeriv (hF t) h0_t hε] at hsup_le
    have hlt_μ := lt_of_le_of_lt hsup_le (EReal.coe_lt_coe_iff.mpr hγμ)
    rw [epsDirDeriv_apply, sInf_lt_iff] at hlt_μ
    rcases hlt_μ with ⟨_, ⟨s, hs_pos, rfl⟩, hs_lt⟩
    rw [zero_add, hft0_real, EReal.coe_zero, sub_zero] at hs_lt
    have hsy_t : s • y ∈ effDom (F t) := mem_effDom_iff_ne_top.mpr fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot ε),
        EReal.coe_mul_top_of_pos (inv_pos.mpr hs_pos)] at hs_lt
      exact not_lt_of_ge le_top hs_lt
    rw [(hF t).apply_eq_coe_toReal hsy_t, ← EReal.coe_add, ← EReal.coe_mul,
      EReal.coe_lt_coe_iff] at hs_lt
    rcases le_or_gt s 1 with hs1 | hs1
    · refine ⟨s, ⟨hs_pos, hs1⟩, ?_⟩; rw [(hF t).apply_eq_coe_toReal hsy_t, EReal.coe_lt_coe_iff]
      have hmul := mul_lt_mul_of_pos_left hs_lt hs_pos
      rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul; linarith
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      rw [one_smul, one_mul, (hF t).apply_eq_coe_toReal hy_t, EReal.coe_lt_coe_iff]
      have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
      have hconv := (toReal_smul_le_of_isGammaZero (hF t) h0_t hsy_t hsinv_pos.le
        (inv_le_one_of_one_le₀ hs1.le)).2
      rw [inv_smul_smul₀ hs_pos.ne', hft0_real, mul_zero, zero_add] at hconv
      linarith [mul_pos hsinv_pos hε]
  · have hft0_lt : (F t 0).toReal < 0 := by
      have hne : F t 0 ≠ 0 := fun heq ↦ ht (mem_activeSet_iff.mpr (heq.trans hsup0.symm))
      have hlt_ereal : F t 0 < (0 : EReal) := lt_of_le_of_ne (hsup0 ▸ le_supFun F t 0) hne
      rwa [(hF t).apply_eq_coe_toReal h0_t, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt_ereal
    set a₀ : ℝ := -(F t 0).toReal; have ha₀_pos : 0 < a₀ := neg_pos.mpr hft0_lt
    set M_y : ℝ := max ((F t y).toReal - μ) 0; have hMy_nn : 0 ≤ M_y := le_max_right _ 0
    set s : ℝ := min (1 / 2) ((a₀ / 4) / (M_y + 1))
    have hs_pos : 0 < s := lt_min (by positivity) (div_pos (by positivity) (by positivity))
    have hs_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_My : s * ((F t y).toReal - μ) ≤ a₀ / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left ((F t y).toReal - μ) 0) hs_pos.le
      have h2 : s * M_y ≤ ((a₀ / 4) / (M_y + 1)) * (M_y + 1) := mul_le_mul (min_le_right _ _)
        (by linarith) hMy_nn (div_nonneg (by positivity) (by positivity))
      linarith [div_mul_cancel₀ (a₀ / 4) (by positivity : M_y + 1 ≠ 0)]
    obtain ⟨hsy_dom, hconv⟩ :=
      toReal_smul_le_of_isGammaZero (hF t) h0_t hy_t hs_pos.le (by linarith)
    refine ⟨s, ⟨hs_pos, by linarith⟩, ?_⟩
    rw [(hF t).apply_eq_coe_toReal hsy_dom, EReal.coe_lt_coe_iff]
    have h2 : (1 / 2) * a₀ ≤ (1 - s) * a₀ := mul_le_mul_of_nonneg_right (by linarith) ha₀_pos.le
    dsimp [a₀] at h2; linarith

variable [Nonempty T] [T2Space X]

private lemma subdiff_supFun_zero_subset_active [TopologicalSpace T]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    (hsup0 : supFun F 0 = 0) {L : Submodule ℝ X} [FiniteDimensional ℝ L] {ε : ℝ} (hε : 0 < ε) :
    subdiff (supFun F) 0 ⊆
      closedConvexHull ℝ ((⋃ t ∈ activeSet F 0, epsSubdiff (F t) ε 0) +
        normalCone ((L : Set X) ∩ effDom (supFun F)) 0) := by
  classical have := hSH.compactSpace; intro xStar hxStar; by_contra hxStar_not
  let A : Set (WeakDual ℝ X) := ⋃ t ∈ activeSet F 0, epsSubdiff (F t) ε 0
  have h0_dom : (0 : X) ∈ effDom (supFun F) := mem_effDom_iff.mpr (hsup0 ▸ EReal.zero_lt_top)
  have hft0_dom : ∀ t : T, (0 : X) ∈ effDom (F t) := fun t ↦
    mem_effDom_iff.mpr (lt_of_le_of_lt (le_supFun F t 0) (mem_effDom_iff.mp h0_dom))
  have hft0_nonpos : ∀ t : T, (F t 0).toReal ≤ 0 := fun t ↦ by
    have hle : F t 0 ≤ 0 := hsup0 ▸ le_supFun F t 0
    rwa [(hF t).apply_eq_coe_toReal (hft0_dom t), ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  have hA_ne : A.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := hSH.activeSet_nonempty 0
    obtain ⟨uStar₀, hu₀⟩ := (hF t₀).epsSubdiff_nonempty (hft0_dom t₀) hε
    exact ⟨uStar₀, mem_biUnion ht₀ hu₀⟩
  obtain ⟨y, hyD, γ'', hγ''_lt, hA_le⟩ :=
    exists_mem_section_lt_of_notMem_closedConvexHull hF hsup0 hA_ne
      (biUnion_subset_biUnion_left (activeSet_subset_epsActiveSet hε.le 0)) hxStar_not
  set μ : ℝ := (xStar y + γ'') / 2
  have hγ''_μ : γ'' < μ := by dsimp [μ]; linarith
  have hμ_xy : μ < xStar y := by dsimp [μ]; linarith
  choose s_fn hs_mem hs_lt using exists_step_lt_of_notMem_active_section hF hsup0 hε hyD.2 hγ''_μ
    (fun t ht uStar hu ↦ hA_le uStar (mem_biUnion ht hu))
  let V : T → Set T := fun i ↦ {τ : T | F τ (s_fn i • y) < ((s_fn i * μ : ℝ) : EReal)}
  obtain ⟨S_fin, hcov⟩ := isCompact_univ.elim_finite_subcover V
    (fun i ↦ (hSH.upperSemicontinuous (s_fn i • y)).isOpen_preimage _)
    (fun i _ ↦ mem_iUnion.mpr ⟨i, hs_lt i⟩)
  obtain ⟨t₀⟩ := ‹Nonempty T›; rcases mem_iUnion₂.mp (hcov (mem_univ t₀)) with ⟨i₀, hi₀, -⟩
  have hS_ne : S_fin.Nonempty := ⟨i₀, hi₀⟩; set s_star : ℝ := S_fin.inf' hS_ne s_fn
  have hs_star_pos : 0 < s_star := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ (hs_mem i).1
  have hsup_le : supFun F (s_star • y) ≤ ((s_star * μ : ℝ) : EReal) := by
    refine supFun_le_iff.mpr fun τ ↦ ?_
    rcases mem_iUnion₂.mp (hcov (mem_univ τ)) with ⟨i, hiS, hτV⟩
    have hsi_pos : 0 < s_fn i := (hs_mem i).1
    have hτ_dom := mem_effDom_iff.mpr (lt_trans hτV (EReal.coe_lt_top _))
    have hτ_real : (F τ (s_fn i • y)).toReal < s_fn i * μ := by
      have h : F τ (s_fn i • y) < ((s_fn i * μ : ℝ) : EReal) := hτV
      rwa [(hF τ).apply_eq_coe_toReal hτ_dom, EReal.coe_lt_coe_iff] at h
    set θ : ℝ := s_star / s_fn i
    have hθ0 : 0 ≤ θ := div_nonneg hs_star_pos.le hsi_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hsi_pos).mpr (Finset.inf'_le s_fn hiS)
    obtain ⟨hθ_dom, hconv⟩ := toReal_smul_le_of_isGammaZero (hF τ) (hft0_dom τ) hτ_dom hθ0 hθ1
    have hsmul_eq : θ • (s_fn i • y) = s_star • y := by
      dsimp [θ]; rw [smul_smul, div_mul_cancel₀ _ hsi_pos.ne']
    rw [hsmul_eq] at hθ_dom hconv; rw [(hF τ).apply_eq_coe_toReal hθ_dom, EReal.coe_le_coe_iff]
    have hterm0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ1) (hft0_nonpos τ)
    have hmul := mul_le_mul_of_nonneg_left hτ_real.le hθ0
    have hsimp : θ * (s_fn i * μ) = s_star * μ := by dsimp [θ]; field_simp [hsi_pos.ne']
    linarith
  exact subdiff_zero_contradiction hF hsup0 hxStar hs_star_pos hμ_xy hsup_le

/-- Active-set finite-dimensional section representation of the subdifferential of
$f = \sup_{t \in T} f_t$ for a compact Hausdorff upper-semicontinuous nonempty family
`IsCompactUscFamily F` with $\{f_t : t \in T\} \subseteq \Gamma_0(X)$ at $x \in \mathrm{dom}\,f$:
$$\partial f(x) = \bigcap_{L \in \mathcal{F}(x),\,\varepsilon > 0}
  \overline{\mathrm{co}}\!\left(\bigcup_{t \in T(x)} \partial_\varepsilon f_t(x)
    + \mathrm{N}_{L \cap \mathrm{dom}\,f}(x)\right).$$ -/
theorem subdiff_supFun_eq_iInter_finDim_active [TopologicalSpace T]
    {F : T → X → EReal} (hSH : IsCompactUscFamily F) (hF : ∀ t : T, IsGammaZero (F t))
    {x : X} (hx : x ∈ effDom (supFun F)) :
    subdiff (supFun F) x =
      ⋂ L ∈ finDimSubspacesThrough x, ⋂ ε ∈ Set.Ioi (0 : ℝ),
        closedConvexHull ℝ
          ((⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x) +
            normalCone ((L : Set X) ∩ effDom (supFun F)) x) := by
  refine Subset.antisymm (fun xStar hxStar ↦ mem_iInter₂.mpr fun L hL ↦
    mem_iInter₂.mpr fun ε hε ↦ ?_)
    ((iInter_finDim_active_subset_epsActive x).trans
      (iInter_finDim_epsActive_subset_subdiff hF hx))
  rcases mem_finDimSubspacesThrough_iff.mp hL with ⟨hL_fin, hxL⟩
  have hxStar₀ : xStar ∈ subdiff (supFun (shiftedFamily F x)) 0 := by
    rwa [subdiff_supFun_shiftedFamily F x]
  have hmem := subdiff_supFun_zero_subset_active (isCompactUscFamily_shiftedFamily hSH hF x)
    (isGammaZero_shiftedFamily hF x) (supFun_shiftedFamily_zero hF hx) (L := L)
    (mem_Ioi.mp hε) hxStar₀
  rwa [activeSet_shiftedFamily hF hx, normalCone_inter_shiftedFamily hF hx hxL,
    show (⋃ t ∈ activeSet F x, epsSubdiff (shiftedFamily F x t) ε 0) =
      ⋃ t ∈ activeSet F x, epsSubdiff (F t) ε x from
      iUnion₂_congr fun t _ ↦ epsSubdiff_shiftedFamily F x t ε] at hmem
end ActiveSectionFormula

end Papers.arxiv_2012_04942
end
end
