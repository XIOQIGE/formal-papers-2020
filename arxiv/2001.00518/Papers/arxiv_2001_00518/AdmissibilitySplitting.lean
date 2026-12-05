module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2001_00518.Topologies

/-!
# Admissibility and Splittingness on `EC(Y, Z)`

Formalizes Section 4 of Ankit Gupta and Ratna Dev Sarma,
*A study of topological structures on equi-continuous mappings* (`arXiv:2001.00518v1`).

## Main declarations

- `continuous_withTopology_of_le`: continuity of the identity between `WithTopology α t₁` and
  `WithTopology α t₂` when `t₁ ≤ t₂`.
- `associatedMap`, `associatedCurry`, `associatedCurryOfEquicontinuous`, `evalMap`:
  associated maps between `X × Y → Z` and `X → EC(Y, Z)` and the evaluation map.
- `IsAdmissibleTopology`, `IsSplittingTopology`: admissibility and splittingness of a
  topology `𝔗` on `EC(Y, Z)`.
- `IsEquicontinuousAt.comp_continuousAt`, `IsEquicontinuous.comp_continuous`:
  composition of continuous and equi-continuous mappings.
- `isAdmissibleTopology_iff_associatedMap`: characterization of admissibility via
  associated maps.
- `directedExtensionTopology`, `net_tendsto_nhds_iff_continuousAt_none`,
  `net_tendsto_nhds_iff_continuous_directedExtension`: one-point directed extension `Δ₀`
  characterizing net convergence by continuity.
- `EquicontinuouslyConvergesTo`, `isSplittingTopology_iff_equicontinuouslyConvergesTo`,
  `isAdmissibleTopology_iff_equicontinuouslyConvergesTo`: net-theoretic characterizations
  of splitting and admissible topologies on `EC(Y, Z)`.
- `IsAdmissibleTopology.mono`, `IsSplittingTopology.anti`: order monotonicity under
  topology refinement.
- `isAdmissibleTopology_openEntourageTopology`,
  `isSplittingTopology_pointTransitiveEntourageTopology`: admissibility of the
  open-entourage topology and splittingness of the point-transitive-entourage topology.

## Source correspondence

- `main.tex` (`\label{thm: a}`, `\label{thm:3.10}`,
  Section 4, lines 199–284).
-/

namespace Papers.arxiv_2001_00518

open Filter Topology Uniformity

universe u uY uZ

public section

section WithTopology

theorem isOpen_preimage_ofTopology {α : Type*} {t : TopologicalSpace α}
    {u : Set α} (hu : IsOpen[t] u) :
    IsOpen (WithTopology.ofTopology ⁻¹' u : Set (WithTopology α t)) := by
  rw [WithTopology.isOpen_iff]
  exact hu

theorem continuous_withTopology_of_le {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (hle : t₁ ≤ t₂) :
    Continuous (fun x : WithTopology α t₁ ↦ WithTopology.toTopology t₂ x.ofTopology) := by
  rw [continuous_def]
  intro s hs
  rw [WithTopology.isOpen_iff] at hs ⊢
  have hpre : WithTopology.toTopology t₁ ⁻¹'
      ((fun x : WithTopology α t₁ ↦ WithTopology.toTopology t₂ x.ofTopology) ⁻¹' s) =
      WithTopology.toTopology t₂ ⁻¹' s := rfl
  rw [hpre]
  exact hle _ hs

end WithTopology

section AssociatedMaps

/-- Evaluation map `e(f, y) = f(y)` on `EC(Y, Z) × Y`. -/
def evalMap (Y : Type*) (Z : Type*) [TopologicalSpace Y] [UniformSpace Z] :
    EquicontinuousMap Y Z × Y → Z :=
  fun p ↦ p.1 p.2

@[simp]
theorem evalMap_apply {Y : Type*} {Z : Type*} [TopologicalSpace Y] [UniformSpace Z]
    (p : EquicontinuousMap Y Z × Y) :
    evalMap Y Z p = p.1 p.2 := by
  dsimp only [evalMap]

/-- Associated map `g(x, y) = g*(x)(y)` induced by `g* : X → EC(Y, Z)`. -/
def associatedMap {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (gStar : X → EquicontinuousMap Y Z) : X × Y → Z :=
  fun p ↦ gStar p.1 p.2

@[simp]
theorem associatedMap_apply {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (gStar : X → EquicontinuousMap Y Z) (x : X) (y : Y) :
    associatedMap gStar (x, y) = gStar x y := by
  dsimp only [associatedMap]

/-- Associated map `g*(x)(y) = g(x, y)` when each section `g(x, ·)` is equi-continuous. -/
def associatedCurry {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (g : X × Y → Z) (hg : ∀ x : X, IsEquicontinuous (fun y ↦ g (x, y))) :
    X → EquicontinuousMap Y Z :=
  fun x ↦ ⟨fun y ↦ g (x, y), hg x⟩

@[simp]
theorem associatedCurry_apply {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (g : X × Y → Z) (hg : ∀ x : X, IsEquicontinuous (fun y ↦ g (x, y)))
    (x : X) (y : Y) :
    associatedCurry g hg x y = g (x, y) := by
  dsimp only [associatedCurry, EquicontinuousMap.coe_mk]

/-- Composition of a continuous map at `x` with an equi-continuous map at `f x` is
equi-continuous at `x`. -/
theorem IsEquicontinuousAt.comp_continuousAt {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hg : IsEquicontinuousAt g (f x)) (hf : ContinuousAt f x) :
    IsEquicontinuousAt (g ∘ f) x := by
  rw [isEquicontinuousAt_def]
  intro U hU
  obtain ⟨V, hVopen, hfxV, hVsub⟩ := isEquicontinuousAt_apply hg hU
  have hmem : f ⁻¹' V ∈ 𝓝 x := hf (hVopen.mem_nhds hfxV)
  rw [mem_nhds_iff] at hmem
  obtain ⟨W, hWsub, hWopen, hxW⟩ := hmem
  refine ⟨W, hWopen, hxW, ?_⟩
  rintro z ⟨w, hwW, rfl⟩
  exact hVsub ⟨f w, hWsub hwW, rfl⟩

/-- Global composition of a continuous map with an equi-continuous map is equi-continuous. -/
theorem IsEquicontinuous.comp_continuous {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsEquicontinuous g) (hf : Continuous f) :
    IsEquicontinuous (g ∘ f) := by
  rw [isEquicontinuous_def]
  exact fun x ↦ (isEquicontinuous_apply hg (f x)).comp_continuousAt hf.continuousAt

/-- Every section `y ↦ g(x, y)` of an equi-continuous map `g : X × Y → Z` is
equi-continuous. -/
theorem IsEquicontinuous.curry_right {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    {g : X × Y → Z} (hg : IsEquicontinuous g) (x : X) :
    IsEquicontinuous (fun y ↦ g (x, y)) :=
  hg.comp_continuous (continuous_const.prodMk continuous_id)

/-- Associated map `g* : X → EC(Y, Z)` of an equi-continuous map `g : X × Y → Z`. -/
def associatedCurryOfEquicontinuous {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    {g : X × Y → Z} (hg : IsEquicontinuous g) :
    X → EquicontinuousMap Y Z :=
  associatedCurry g hg.curry_right

@[simp]
theorem associatedCurryOfEquicontinuous_apply {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    {g : X × Y → Z} (hg : IsEquicontinuous g) (x : X) (y : Y) :
    associatedCurryOfEquicontinuous hg x y = g (x, y) := by
  dsimp only [associatedCurryOfEquicontinuous]
  exact associatedCurry_apply g hg.curry_right x y

/-- A topology `𝔗` on `EC(Y, Z)` is *admissible* if the evaluation map
`e : (EC(Y, Z), 𝔗) × Y → Z` is equi-continuous. -/
def IsAdmissibleTopology {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) : Prop :=
  IsEquicontinuous (fun p : WithTopology (EquicontinuousMap Y Z) 𝔗 × Y ↦
    evalMap Y Z (p.1.ofTopology, p.2))

theorem isAdmissibleTopology_def {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    IsAdmissibleTopology 𝔗 ↔
      IsEquicontinuous (fun p : WithTopology (EquicontinuousMap Y Z) 𝔗 × Y ↦
        evalMap Y Z (p.1.ofTopology, p.2)) :=
  Iff.rfl

/-- A topology `𝔗` on `EC(Y, Z)` is *splitting* if for every topological space `X`,
equi-continuity of `g : X × Y → Z` implies continuity of `g* : X → (EC(Y, Z), 𝔗)`. -/
def IsSplittingTopology {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (g : X × Y → Z) (hg : IsEquicontinuous g),
    Continuous (fun x : X ↦ WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg x))

theorem isSplittingTopology_def {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    IsSplittingTopology.{u} 𝔗 ↔
      ∀ (X : Type u) [TopologicalSpace X] (g : X × Y → Z) (hg : IsEquicontinuous g),
        Continuous
          (fun x : X ↦ WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg x)) :=
  Iff.rfl

/-- Characterization of admissibility: `𝔗` is admissible if and only if for every
topological space `X` and every map `g* : X → (EC(Y, Z), 𝔗)`, continuity of `g*` implies
equi-continuity of its associated map `g : X × Y → Z`. -/
theorem isAdmissibleTopology_iff_associatedMap {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    IsAdmissibleTopology 𝔗 ↔
      ∀ (X : Type (max uY uZ)) [TopologicalSpace X]
        (gStar : X → EquicontinuousMap Y Z),
        Continuous (fun x : X ↦ WithTopology.toTopology 𝔗 (gStar x)) →
          IsEquicontinuous (associatedMap gStar) := by
  constructor
  · intro hadm X _ gStar hgStar
    have hpair : Continuous (fun p : X × Y ↦ (WithTopology.toTopology 𝔗 (gStar p.1), p.2)) :=
      (hgStar.comp continuous_fst).prodMk continuous_snd
    have heq : associatedMap gStar =
        (fun q : WithTopology (EquicontinuousMap Y Z) 𝔗 × Y ↦ evalMap Y Z (q.1.ofTopology, q.2)) ∘
        (fun p : X × Y ↦ (WithTopology.toTopology 𝔗 (gStar p.1), p.2)) := rfl
    rw [heq]
    exact hadm.comp_continuous hpair
  · intro h
    exact h (WithTopology (EquicontinuousMap Y Z) 𝔗) (fun x ↦ x.ofTopology) continuous_id

end AssociatedMaps

section DirectedExtension

/-- One-point directed extension topology `𝓣₀` on `Option Δ` (`Δ₀ = Δ ∪ {∞}`), where
every `{n}` (`n ∈ Δ`) is open and neighbourhoods of `none` (`∞`) contain a tail
`{some n | n ≥ n₀}` for some `n₀ ∈ Δ`. -/
@[instance_reducible]
def directedExtensionTopology (Δ : Type*) [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ] :
    TopologicalSpace (Option Δ) where
  IsOpen s := none ∈ s → ∃ n₀ : Δ, ∀ n : Δ, n₀ ≤ n → some n ∈ s
  isOpen_univ _ := by
    obtain ⟨n₀⟩ := ‹Nonempty Δ›
    exact ⟨n₀, fun _ _ ↦ Set.mem_univ _⟩
  isOpen_inter s t hs ht hst := by
    obtain ⟨n₁, hn₁⟩ := hs hst.1
    obtain ⟨n₂, hn₂⟩ := ht hst.2
    obtain ⟨n₀, hn₁₀, hn₂₀⟩ := directed_of (· ≤ ·) n₁ n₂
    exact ⟨n₀, fun n hn ↦ ⟨hn₁ n (hn₁₀.trans hn), hn₂ n (hn₂₀.trans hn)⟩⟩
  isOpen_sUnion S hS hmem := by
    rw [Set.mem_sUnion] at hmem
    obtain ⟨s, hsS, hnone⟩ := hmem
    obtain ⟨n₀, hn₀⟩ := hS s hsS hnone
    exact ⟨n₀, fun n hn ↦ Set.mem_sUnion.mpr ⟨s, hsS, hn₀ n hn⟩⟩

theorem isOpen_directedExtension_singleton_some {Δ : Type*}
    [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ] (n : Δ) :
    IsOpen ({WithTopology.toTopology (directedExtensionTopology Δ) (some n)} :
      Set (WithTopology (Option Δ) (directedExtensionTopology Δ))) := by
  rw [WithTopology.isOpen_iff]
  intro h
  simp only [Set.mem_preimage, Set.mem_singleton_iff, WithTopology.toTopology_inj] at h
  cases h

/-- Extension of a net `y : Δ → Y` to `Option Δ` sending `none` (`∞`) to `y₀`. -/
def extendNet {Δ : Type*} {Y : Type*} (y₀ : Y) (y : Δ → Y) : Option Δ → Y :=
  fun d ↦ Option.elim d y₀ y

@[simp]
theorem extendNet_none {Δ : Type*} {Y : Type*} (y₀ : Y) (y : Δ → Y) :
    extendNet y₀ y none = y₀ := by
  simp [extendNet]

@[simp]
theorem extendNet_some {Δ : Type*} {Y : Type*} (y₀ : Y) (y : Δ → Y) (n : Δ) :
    extendNet y₀ y (some n) = y n := by
  simp [extendNet]

/-- A net `{y_n}_{n ∈ Δ}` converges to `y₀` in `Y` if and only if its extension to `Δ₀`
is continuous at `∞` (`none`). -/
theorem net_tendsto_nhds_iff_continuousAt_none {Δ : Type*}
    [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ]
    {Y : Type*} [TopologicalSpace Y] {y : Δ → Y} {y₀ : Y} :
    Tendsto y atTop (𝓝 y₀) ↔
      ContinuousAt
        (fun d : WithTopology (Option Δ) (directedExtensionTopology Δ) ↦
          extendNet y₀ y d.ofTopology)
        (WithTopology.toTopology (directedExtensionTopology Δ) none) := by
  rw [tendsto_nhds, ContinuousAt, tendsto_nhds]
  constructor
  · intro h W hWopen hy₀W
    rw [mem_nhds_iff]
    have hev : ∀ᶠ n : Δ in atTop, y n ∈ W := h W hWopen hy₀W
    rw [eventually_atTop] at hev
    obtain ⟨n₀, hn₀⟩ := hev
    let U₀ : Set (Option Δ) := insert none {p : Option Δ | ∃ n : Δ, n₀ ≤ n ∧ p = some n}
    have hU₀open : IsOpen[directedExtensionTopology Δ] U₀ :=
      fun _ ↦ ⟨n₀, fun n hn ↦ Or.inr ⟨n, hn, rfl⟩⟩
    refine ⟨WithTopology.ofTopology ⁻¹' U₀, ?_, isOpen_preimage_ofTopology hU₀open, Or.inl rfl⟩
    rintro d (hd | ⟨n, hn, hd⟩)
    · change extendNet y₀ y d.ofTopology ∈ W
      rw [hd, extendNet_none]
      simpa using hy₀W
    · change extendNet y₀ y d.ofTopology ∈ W
      rw [hd, extendNet_some]
      exact hn₀ n hn
  · intro h W hWopen hy₀W
    have hmem := h W hWopen (by simpa using hy₀W)
    rw [mem_nhds_iff] at hmem
    obtain ⟨U, hUsub, hUopen, hnoneU⟩ := hmem
    rw [WithTopology.isOpen_iff] at hUopen
    obtain ⟨n₀, hn₀⟩ := hUopen hnoneU
    exact Filter.mem_atTop_sets.mpr ⟨n₀, fun n hn ↦
      by simpa using hUsub (hn₀ n hn)⟩

/-- Remark following Lemma 4.5: `{y_n}_{n ∈ Δ}` converges to `y₀` in `Y` if and only if
its extension to `Δ₀` is globally continuous on `Δ₀`. -/
theorem net_tendsto_nhds_iff_continuous_directedExtension {Δ : Type*}
    [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ]
    {Y : Type*} [TopologicalSpace Y] {y : Δ → Y} {y₀ : Y} :
    Tendsto y atTop (𝓝 y₀) ↔
      Continuous
        (fun d : WithTopology (Option Δ) (directedExtensionTopology Δ) ↦
          extendNet y₀ y d.ofTopology) := by
  rw [net_tendsto_nhds_iff_continuousAt_none, continuous_iff_continuousAt]
  refine ⟨fun h d ↦ ?_, fun h ↦ h _⟩
  obtain ⟨o, rfl⟩ := WithTopology.toTopology_surjective (directedExtensionTopology Δ) d
  cases o with
  | none => exact h
  | some n =>
    rw [ContinuousAt, tendsto_nhds]
    intro W _ hynW
    rw [mem_nhds_iff]
    refine ⟨{WithTopology.toTopology (directedExtensionTopology Δ) (some n)}, ?_,
      isOpen_directedExtension_singleton_some n, rfl⟩
    rintro _ rfl
    simpa using hynW

end DirectedExtension

section EquicontinuousConvergence

/-- A net `{f_n}_{n ∈ Δ}` in `EC(Y, Z)` *equi-continuously converges* to `f₀ ∈ EC(Y, Z)`
if for every net `{y_m}_{m ∈ σ}` in `Y` converging to `y₀`, the product net
`{f_n(y_m)}_{(n, m) ∈ Δ × σ}` converges to `f₀(y₀)` in `Z`. -/
def EquicontinuouslyConvergesTo {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z]
    {Δ : Type u} [Preorder Δ]
    (f : Δ → EquicontinuousMap Y Z) (f₀ : EquicontinuousMap Y Z) : Prop :=
  ∀ (σ : Type (max u uY)) [Preorder σ] [IsDirectedOrder σ] [Nonempty σ]
    (y : σ → Y) {y₀ : Y},
    Tendsto y atTop (𝓝 y₀) →
      NetUniformConvergesTo (f₀ y₀) (fun p : Δ × σ ↦ f p.1 (y p.2))

theorem equicontinuouslyConvergesTo_def {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z]
    {Δ : Type u} [Preorder Δ]
    {f : Δ → EquicontinuousMap Y Z} {f₀ : EquicontinuousMap Y Z} :
    EquicontinuouslyConvergesTo f f₀ ↔
      ∀ (σ : Type (max u uY)) [Preorder σ] [IsDirectedOrder σ] [Nonempty σ]
        (y : σ → Y) {y₀ : Y},
        Tendsto y atTop (𝓝 y₀) →
          NetUniformConvergesTo (f₀ y₀) (fun p : Δ × σ ↦ f p.1 (y p.2)) :=
  Iff.rfl

private def NhdsOpenSet (X : Type*) [TopologicalSpace X] (x : X) :=
  {V : Set X // IsOpen V ∧ x ∈ V}

private instance instPreorderNhdsOpenSet (X : Type*) [TopologicalSpace X] (x : X) :
    Preorder (NhdsOpenSet X x) where
  le V₁ V₂ := V₂.1 ⊆ V₁.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂

private instance instIsDirectedOrderNhdsOpenSet (X : Type*) [TopologicalSpace X] (x : X) :
    IsDirectedOrder (NhdsOpenSet X x) where
  directed V₁ V₂ :=
    ⟨⟨V₁.1 ∩ V₂.1, V₁.2.1.inter V₂.2.1, ⟨V₁.2.2, V₂.2.2⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩

private instance instNonemptyNhdsOpenSet (X : Type*) [TopologicalSpace X] (x : X) :
    Nonempty (NhdsOpenSet X x) :=
  ⟨⟨Set.univ, isOpen_univ, Set.mem_univ x⟩⟩

private def BadIndex {Y : Type uY} {Z : Type uZ} [TopologicalSpace Y] [UniformSpace Z]
    {Δ : Type u} (f : Δ → EquicontinuousMap Y Z) (f₀ : EquicontinuousMap Y Z)
    (y₀ : Y) (U : Set (Z × Z)) :=
  {p : Δ × NhdsOpenSet Y y₀ // ∃ y' ∈ p.2.1, (f₀ y₀, f p.1 y') ∉ U}

private instance instPreorderBadIndex {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z] {Δ : Type u} [Preorder Δ]
    (f : Δ → EquicontinuousMap Y Z) (f₀ : EquicontinuousMap Y Z)
    (y₀ : Y) (U : Set (Z × Z)) :
    Preorder (BadIndex f f₀ y₀ U) where
  le a b := a.1.1 ≤ b.1.1 ∧ b.1.2.1 ⊆ a.1.2.1
  le_refl _ := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

private instance instIsDirectedOrderProd {α β : Type*} [Preorder α] [Preorder β]
    [IsDirectedOrder α] [IsDirectedOrder β] : IsDirectedOrder (α × β) where
  directed a b := by
    obtain ⟨c₁, hc₁a, hc₁b⟩ := directed_of (· ≤ ·) a.1 b.1
    obtain ⟨c₂, hc₂a, hc₂b⟩ := directed_of (· ≤ ·) a.2 b.2
    exact ⟨(c₁, c₂), ⟨hc₁a, hc₂a⟩, ⟨hc₁b, hc₂b⟩⟩

private lemma tendsto_prod_atTop_nhds {α β X Y : Type*}
    [Preorder α] [Preorder β] [IsDirectedOrder α] [IsDirectedOrder β] [Nonempty α] [Nonempty β]
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : α → X} {g : β → Y} {x : X} {y : Y}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun p : α × β ↦ (f p.1, g p.2)) atTop (𝓝 (x, y)) := by
  rw [tendsto_nhds]
  intro W hWopen hxyW
  obtain ⟨U, V, hU, hV, hxU, hyV, hUVsub⟩ := isOpen_prod_iff.mp hWopen x y hxyW
  have hevf : ∀ᶠ a : α in atTop, f a ∈ U := hf (hU.mem_nhds hxU)
  have hevg : ∀ᶠ b : β in atTop, g b ∈ V := hg (hV.mem_nhds hyV)
  rw [eventually_atTop] at hevf hevg
  obtain ⟨a₀, ha₀⟩ := hevf
  obtain ⟨b₀, hb₀⟩ := hevg
  exact Filter.mem_atTop_sets.mpr
    ⟨(a₀, b₀), fun p hp ↦ hUVsub ⟨ha₀ p.1 hp.1, hb₀ p.2 hp.2⟩⟩

/-- Splitting characterization: a topology `𝔗` on `EC(Y, Z)` is splitting if and only if
equi-continuous convergence of a net `{f_n}_{n ∈ Δ}` to `f₀` implies convergence of
`{f_n}_{n ∈ Δ}` to `f₀` under `𝔗`. -/
theorem isSplittingTopology_iff_equicontinuouslyConvergesTo {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    IsSplittingTopology.{u} 𝔗 ↔
      ∀ (Δ : Type u) [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ]
        (f : Δ → EquicontinuousMap Y Z) (f₀ : EquicontinuousMap Y Z),
        EquicontinuouslyConvergesTo f f₀ →
          Tendsto (fun n ↦ WithTopology.toTopology 𝔗 (f n)) atTop
            (𝓝 (WithTopology.toTopology 𝔗 f₀)) := by
  rw [isSplittingTopology_def]
  constructor
  · intro hsplit Δ _ _ _ f f₀ hec
    let Δ₀ := WithTopology (Option Δ) (directedExtensionTopology Δ)
    let g : Δ₀ × Y → Z := fun p ↦ extendNet f₀ f p.1.ofTopology p.2
    have hg : IsEquicontinuous g := by
      rw [isEquicontinuous_def]
      rintro ⟨d, y₀⟩
      rw [isEquicontinuousAt_def]
      intro U hU
      obtain ⟨o, rfl⟩ := WithTopology.toTopology_surjective (directedExtensionTopology Δ) d
      cases o with
      | some n =>
        obtain ⟨V, hVopen, hy₀V, hVsub⟩ :=
          isEquicontinuousAt_apply (isEquicontinuous_apply (f n).isEquicontinuous y₀) hU
        refine ⟨({WithTopology.toTopology (directedExtensionTopology Δ) (some n)} : Set Δ₀) ×ˢ V,
          (isOpen_directedExtension_singleton_some n).prod hVopen,
          ⟨rfl, hy₀V⟩, ?_⟩
        rintro z ⟨⟨d', y'⟩, ⟨hd', hy'⟩, rfl⟩
        simp only [Set.mem_singleton_iff] at hd'
        subst hd'
        dsimp only [g]
        rw [extendNet_some]
        exact hVsub ⟨y', hy', rfl⟩
      | none =>
        by_contra hnot
        push Not at hnot
        obtain ⟨V₀, hV₀open, hy₀V₀, hV₀sub⟩ :=
          isEquicontinuousAt_apply (isEquicontinuous_apply f₀.isEquicontinuous y₀) hU
        have hcof : ∀ (m₀ : Δ) (V : NhdsOpenSet Y y₀),
            ∃ m : Δ, m₀ ≤ m ∧ ∃ y' ∈ V.1, (f₀ y₀, f m y') ∉ U := by
          intro m₀ V
          let U₁ : Set (Option Δ) :=
            insert none {p : Option Δ | ∃ m : Δ, m₀ ≤ m ∧ p = some m}
          have hU₁open : IsOpen[directedExtensionTopology Δ] U₁ :=
            fun _ ↦ ⟨m₀, fun m hm ↦ Or.inr ⟨m, hm, rfl⟩⟩
          let W₂ : Set Y := V.1 ∩ V₀
          have hW₂open : IsOpen W₂ := V.2.1.inter hV₀open
          have hbad := hnot ((WithTopology.ofTopology ⁻¹' U₁ : Set Δ₀) ×ˢ W₂)
            ((isOpen_preimage_ofTopology hU₁open).prod hW₂open)
            ⟨Or.inl rfl, ⟨V.2.2, hy₀V₀⟩⟩
          rw [Set.not_subset] at hbad
          obtain ⟨z, ⟨⟨d', y'⟩, ⟨hd', hy'W₂⟩, rfl⟩, hzU⟩ := hbad
          dsimp only [g] at hzU
          rw [extendNet_none] at hzU
          rcases hd' with hd'none | ⟨m, hm₀m, hd'some⟩
          · rw [hd'none, extendNet_none] at hzU
            exact False.elim (hzU (hV₀sub ⟨y', hy'W₂.2, rfl⟩))
          · rw [hd'some, extendNet_some] at hzU
            exact ⟨m, hm₀m, y', hy'W₂.1, hzU⟩
        have hdir : IsDirectedOrder (BadIndex f f₀ y₀ U) := by
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨m₁, hma, hmb⟩ := directed_of (· ≤ ·) a.1.1 b.1.1
          let V₁₂ : NhdsOpenSet Y y₀ :=
            ⟨a.1.2.1 ∩ b.1.2.1, a.1.2.2.1.inter b.1.2.2.1, ⟨a.1.2.2.2, b.1.2.2.2⟩⟩
          obtain ⟨m, hm₁m, y', hy', hbad⟩ := hcof m₁ V₁₂
          exact ⟨⟨(m, V₁₂), ⟨y', hy', hbad⟩⟩,
            ⟨hma.trans hm₁m, Set.inter_subset_left⟩,
            ⟨hmb.trans hm₁m, Set.inter_subset_right⟩⟩
        have hne : Nonempty (BadIndex f f₀ y₀ U) := by
          obtain ⟨m₀⟩ := ‹Nonempty Δ›
          obtain ⟨m, _, y', hy', hbad⟩ := hcof m₀ ⟨Set.univ, isOpen_univ, Set.mem_univ y₀⟩
          exact ⟨⟨(m, ⟨Set.univ, isOpen_univ, Set.mem_univ y₀⟩), ⟨y', hy', hbad⟩⟩⟩
        let ynet : BadIndex f f₀ y₀ U → Y := fun idx ↦ Classical.choose idx.2
        have hynet_mem : ∀ idx : BadIndex f f₀ y₀ U, ynet idx ∈ idx.1.2.1 :=
          fun idx ↦ (Classical.choose_spec idx.2).1
        have hynet_not : ∀ idx : BadIndex f f₀ y₀ U, (f₀ y₀, f idx.1.1 (ynet idx)) ∉ U :=
          fun idx ↦ (Classical.choose_spec idx.2).2
        have hytend : Tendsto ynet atTop (𝓝 y₀) := by
          rw [tendsto_nhds]
          intro W hWopen hy₀W
          obtain ⟨m₀⟩ := ‹Nonempty Δ›
          obtain ⟨m₁, _, y', hy', hbad⟩ := hcof m₀ ⟨W, hWopen, hy₀W⟩
          let idx₀ : BadIndex f f₀ y₀ U := ⟨(m₁, ⟨W, hWopen, hy₀W⟩), ⟨y', hy', hbad⟩⟩
          exact Filter.mem_atTop_sets.mpr ⟨idx₀, fun idx hidx ↦ hidx.2 (hynet_mem idx)⟩
        obtain ⟨⟨n₀, idx₀⟩, hconv⟩ :=
          netUniformConvergesTo_apply (hec (BadIndex f f₀ y₀ U) ynet hytend) hU
        obtain ⟨m₂, hn₀m₂, hidx₀m₂⟩ := directed_of (· ≤ ·) n₀ idx₀.1.1
        obtain ⟨m, hm₂m, y', hy', hbad⟩ := hcof m₂ idx₀.1.2
        let idx₁ : BadIndex f f₀ y₀ U := ⟨(m, idx₀.1.2), ⟨y', hy', hbad⟩⟩
        have hle_prod : (n₀, idx₀) ≤ (idx₁.1.1, idx₁) :=
          ⟨hn₀m₂.trans hm₂m, ⟨hidx₀m₂.trans hm₂m, Set.Subset.rfl⟩⟩
        exact hynet_not idx₁ (hconv (idx₁.1.1, idx₁) hle_prod)
    have hgStarCont : Continuous
        (fun d : Δ₀ ↦ WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg d)) :=
      hsplit Δ₀ g hg
    have hnoneTend : Tendsto
        (fun n : Δ ↦ WithTopology.toTopology (directedExtensionTopology Δ) (some n)) atTop
        (𝓝 (WithTopology.toTopology (directedExtensionTopology Δ) none)) := by
      rw [tendsto_nhds]
      intro W hWopen hnoneW
      rw [WithTopology.isOpen_iff] at hWopen
      obtain ⟨n₀, hn₀⟩ := hWopen hnoneW
      exact Filter.mem_atTop_sets.mpr ⟨n₀, hn₀⟩
    have hcomp := hgStarCont.continuousAt.tendsto.comp hnoneTend
    have heq : (fun d : Δ₀ ↦ WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg d)) ∘
        (fun n : Δ ↦ WithTopology.toTopology (directedExtensionTopology Δ) (some n)) =
        (fun n : Δ ↦ WithTopology.toTopology 𝔗 (f n)) := by
      ext n y
      rfl
    have heq0 : WithTopology.toTopology 𝔗
        (associatedCurryOfEquicontinuous hg
          (WithTopology.toTopology (directedExtensionTopology Δ) none)) =
        WithTopology.toTopology 𝔗 f₀ := by
      ext y
      rfl
    rwa [heq, heq0] at hcomp
  · intro h X _ g hg
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_nhds]
    intro W hWopen hgStarW
    by_contra hnot
    rw [mem_nhds_iff] at hnot
    push Not at hnot
    have hex : ∀ V : NhdsOpenSet X x₀,
        ∃ x ∈ V.1,
          WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg x) ∉ W := by
      intro V
      have hsub : ¬ (V.1 ⊆
          (fun x ↦ WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg x)) ⁻¹' W) :=
        fun hs ↦ hnot V.1 hs V.2.1 V.2.2
      rw [Set.not_subset] at hsub
      obtain ⟨x, hxV, hxW⟩ := hsub
      exact ⟨x, hxV, hxW⟩
    let xnet : NhdsOpenSet X x₀ → X := fun V ↦ Classical.choose (hex V)
    have hxnet_mem : ∀ V : NhdsOpenSet X x₀, xnet V ∈ V.1 :=
      fun V ↦ (Classical.choose_spec (hex V)).1
    have hxnet_not : ∀ V : NhdsOpenSet X x₀,
        WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg (xnet V)) ∉ W :=
      fun V ↦ (Classical.choose_spec (hex V)).2
    have hxtend : Tendsto xnet atTop (𝓝 x₀) := by
      rw [tendsto_nhds]
      intro V hVopen hx₀V
      exact Filter.mem_atTop_sets.mpr ⟨⟨V, hVopen, hx₀V⟩, fun V' hV' ↦ hV' (hxnet_mem V')⟩
    have hec : EquicontinuouslyConvergesTo
        (fun V : NhdsOpenSet X x₀ ↦ associatedCurryOfEquicontinuous hg (xnet V))
        (associatedCurryOfEquicontinuous hg x₀) := by
      rw [equicontinuouslyConvergesTo_def]
      intro σ _ _ _ ynet y₀ hytend
      rw [netUniformConvergesTo_def]
      intro U hU
      have hpair : Tendsto (fun p : NhdsOpenSet X x₀ × σ ↦ (xnet p.1, ynet p.2))
          atTop (𝓝 (x₀, y₀)) :=
        tendsto_prod_atTop_nhds hxtend hytend
      exact netUniformConvergesTo_apply
        ((isEquicontinuous_apply hg (x₀, y₀)).netUniformConvergesTo hpair) hU
    have hftend := h (NhdsOpenSet X x₀)
      (fun V ↦ associatedCurryOfEquicontinuous hg (xnet V))
      (associatedCurryOfEquicontinuous hg x₀) hec
    have hev : ∀ᶠ V : NhdsOpenSet X x₀ in atTop,
        WithTopology.toTopology 𝔗 (associatedCurryOfEquicontinuous hg (xnet V)) ∈ W :=
      hftend (hWopen.mem_nhds hgStarW)
    rw [eventually_atTop] at hev
    obtain ⟨V₀, hV₀⟩ := hev
    exact hxnet_not V₀ (hV₀ V₀ le_rfl)

/-- Admissibility characterization (`\label{thm:3.10}`): a topology `𝔗` on `EC(Y, Z)` is
admissible if and only if convergence of a net `{f_n}_{n ∈ Δ}` to `f₀` under `𝔗` implies
equi-continuous convergence of `{f_n}_{n ∈ Δ}` to `f₀`. -/
theorem isAdmissibleTopology_iff_equicontinuouslyConvergesTo {Y : Type uY} {Z : Type uZ}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    IsAdmissibleTopology 𝔗 ↔
      ∀ (Δ : Type (max uY uZ)) [Preorder Δ] [IsDirectedOrder Δ] [Nonempty Δ]
        (f : Δ → EquicontinuousMap Y Z) (f₀ : EquicontinuousMap Y Z),
        Tendsto (fun n ↦ WithTopology.toTopology 𝔗 (f n)) atTop
          (𝓝 (WithTopology.toTopology 𝔗 f₀)) →
          EquicontinuouslyConvergesTo f f₀ := by
  rw [isAdmissibleTopology_def]
  constructor
  · intro hadm Δ _ _ _ f f₀ hftend
    rw [equicontinuouslyConvergesTo_def]
    intro σ _ _ _ ynet y₀ hytend
    rw [netUniformConvergesTo_def]
    intro U hU
    have hp_tend : Tendsto (fun p : Δ × σ ↦
        (WithTopology.toTopology 𝔗 (f p.1), ynet p.2)) atTop
        (𝓝 (WithTopology.toTopology 𝔗 f₀, y₀)) :=
      tendsto_prod_atTop_nhds hftend hytend
    exact netUniformConvergesTo_apply
      ((isEquicontinuous_apply hadm (WithTopology.toTopology 𝔗 f₀,
        y₀)).netUniformConvergesTo hp_tend) hU
  · intro h
    rw [isEquicontinuous_def]
    intro p
    rw [isEquicontinuousAt_def]
    intro U hU
    by_contra hnot
    push Not at hnot
    let E := WithTopology (EquicontinuousMap Y Z) 𝔗 × Y
    let D := NhdsOpenSet E p
    have hex : ∀ W : D,
        ∃ q ∈ W.1,
          evalMap Y Z (q.1.ofTopology, q.2) ∉
            {z : Z | (evalMap Y Z (p.1.ofTopology, p.2), z) ∈ U} := by
      intro W
      have hW := hnot W.1 W.2.1 W.2.2
      rw [Set.not_subset] at hW
      obtain ⟨z, ⟨q, hqW, rfl⟩, hz⟩ := hW
      exact ⟨q, hqW, hz⟩
    let qnet : D → E := fun W ↦ Classical.choose (hex W)
    have hq_mem : ∀ W : D, qnet W ∈ W.1 := fun W ↦ (Classical.choose_spec (hex W)).1
    have hq_not : ∀ W : D,
        evalMap Y Z ((qnet W).1.ofTopology, (qnet W).2) ∉
          {z : Z | (evalMap Y Z (p.1.ofTopology, p.2), z) ∈ U} :=
      fun W ↦ (Classical.choose_spec (hex W)).2
    have hqtend : Tendsto qnet atTop (𝓝 p) := by
      rw [tendsto_nhds]
      intro W hWopen hpW
      exact Filter.mem_atTop_sets.mpr ⟨⟨W, hWopen, hpW⟩, fun W' hW' ↦ hW' (hq_mem W')⟩
    have hftend : Tendsto (fun W : D ↦ (qnet W).1) atTop (𝓝 p.1) :=
      continuous_fst.continuousAt.tendsto.comp hqtend
    have hytend : Tendsto (fun W : D ↦ (qnet W).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hqtend
    have hec := h D (fun W : D ↦ (qnet W).1.ofTopology) p.1.ofTopology hftend
      D (fun W : D ↦ (qnet W).2) hytend
    obtain ⟨⟨W₁, W₂⟩, hW⟩ := netUniformConvergesTo_apply hec hU
    obtain ⟨W₀, h₁₀, h₂₀⟩ := directed_of (α := NhdsOpenSet E p) (· ≤ ·) W₁ W₂
    exact hq_not W₀ (hW (W₀, W₀) ⟨h₁₀, h₂₀⟩)

/-- Monotonicity of admissibility: if `μ` is finer than `τ` (`μ ≤ τ` in `TopologicalSpace`),
and `τ` is admissible, then `μ` is admissible. -/
theorem IsAdmissibleTopology.mono {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    {τ μ : TopologicalSpace (EquicontinuousMap Y Z)}
    (hle : μ ≤ τ) (hτ : IsAdmissibleTopology τ) :
    IsAdmissibleTopology μ := by
  rw [isAdmissibleTopology_def] at hτ ⊢
  have hmap : Continuous (fun p : WithTopology (EquicontinuousMap Y Z) μ × Y ↦
      (WithTopology.toTopology τ p.1.ofTopology, p.2)) :=
    ((continuous_withTopology_of_le hle).comp continuous_fst).prodMk continuous_snd
  exact hτ.comp_continuous hmap

/-- Anti-monotonicity of splittingness: if `μ` is finer than `τ` (`μ ≤ τ` in
`TopologicalSpace`), and `μ` is splitting, then `τ` is splitting. -/
theorem IsSplittingTopology.anti {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    {τ μ : TopologicalSpace (EquicontinuousMap Y Z)}
    (hle : μ ≤ τ) (hμ : IsSplittingTopology.{u} μ) :
    IsSplittingTopology.{u} τ := by
  rw [isSplittingTopology_def] at hμ ⊢
  intro X _ g hg
  exact (continuous_withTopology_of_le hle).comp (hμ X g hg)

end EquicontinuousConvergence

section MainExamples

/-- Theorem 4.10: The open-entourage topology on `EC(Y, Z)` is admissible. -/
theorem isAdmissibleTopology_openEntourageTopology (Y : Type uY) (Z : Type uZ)
    [TopologicalSpace Y] [UniformSpace Z] :
    IsAdmissibleTopology (openEntourageTopology Y Z) := by
  rw [isAdmissibleTopology_iff_equicontinuouslyConvergesTo]
  intro Δ _ _ _ f f₀ hftend
  rw [equicontinuouslyConvergesTo_def]
  intro σ _ _ _ ynet y₀ hytend
  rw [netUniformConvergesTo_def]
  intro U hU
  obtain ⟨V₀, hV₀open, hy₀V₀, hV₀sub⟩ :=
    isEquicontinuousAt_apply (isEquicontinuous_apply f₀.isEquicontinuous y₀) hU
  let S₀ : Set (WithTopology (EquicontinuousMap Y Z) (openEntourageTopology Y Z)) :=
    WithTopology.ofTopology ⁻¹' openEntourageSet V₀ U (f₀ y₀)
  have hS₀open : IsOpen S₀ :=
    isOpen_preimage_ofTopology (isOpen_openEntourageSet hV₀open hU (f₀ y₀))
  have hf₀mem : WithTopology.toTopology (openEntourageTopology Y Z) f₀ ∈ S₀ :=
    mem_openEntourageSet.mpr hV₀sub
  have hevf : ∀ᶠ n : Δ in atTop,
      WithTopology.toTopology (openEntourageTopology Y Z) (f n) ∈ S₀ :=
    hftend (hS₀open.mem_nhds hf₀mem)
  have hevy : ∀ᶠ m : σ in atTop, ynet m ∈ V₀ :=
    hytend (hV₀open.mem_nhds hy₀V₀)
  rw [eventually_atTop] at hevf hevy
  obtain ⟨n₀, hn₀⟩ := hevf
  obtain ⟨m₀, hm₀⟩ := hevy
  refine ⟨(n₀, m₀), fun ⟨n, m⟩ ⟨hn, hm⟩ ↦ ?_⟩
  exact (mem_openEntourageSet.mp (hn₀ n hn)) ⟨ynet m, hm₀ m hm, rfl⟩

/-- Theorem 4.11: The point-transitive-entourage topology on `EC(Y, Z)` is splitting. -/
theorem isSplittingTopology_pointTransitiveEntourageTopology (Y : Type uY) (Z : Type uZ)
    [TopologicalSpace Y] [UniformSpace Z] :
    IsSplittingTopology.{u} (pointTransitiveEntourageTopology Y Z) := by
  rw [isSplittingTopology_iff_equicontinuouslyConvergesTo]
  intro Δ _ _ _ f f₀ hec
  rw [tendsto_nhds]
  intro W hWopen hf₀W
  rw [WithTopology.isOpen_iff] at hWopen
  have hftend : Tendsto f atTop (@nhds _ (pointTransitiveEntourageTopology Y Z) f₀) := by
    rw [tendsto_nhds_pointTransitiveEntourageTopology]
    rintro S' hS' hf₀S'
    rw [mem_pointTransitiveEntourageSubbasis] at hS'
    obtain ⟨y, U, hU, ht, z, rfl⟩ := hS'
    have hf₀z : (z, f₀ y) ∈ U := mem_pointEntourageSet.mp hf₀S'
    let constNet : PUnit.{max u uY + 1} → Y := fun _ ↦ y
    have hconstTend : Tendsto constNet atTop (𝓝 y) := tendsto_const_nhds
    obtain ⟨⟨n₀, _⟩, hn₀⟩ :=
      netUniformConvergesTo_apply
        (hec (PUnit.{max u uY + 1}) constNet hconstTend) hU
    refine Filter.mem_atTop_sets.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have hf₀n : (f₀ y, f n y) ∈ U := hn₀ (n, PUnit.unit) ⟨hn, le_rfl⟩
    exact mem_pointEntourageSet.mpr (ht.apply hf₀z hf₀n)
  exact hftend (@IsOpen.mem_nhds _ (pointTransitiveEntourageTopology Y Z) _ _ hWopen hf₀W)

end MainExamples

end

end Papers.arxiv_2001_00518
