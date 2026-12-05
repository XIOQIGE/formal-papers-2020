module

public import Mathlib.Order.Directed
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.UniformSpace.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Equi-Continuity, Pseudo-Dislocated Equi-Continuity, and Net Convergence

Formalizes Section 2 of Ankit Gupta and Ratna Dev Sarma,
*A study of topological structures on equi-continuous mappings* (`arXiv:2001.00518v1`).

## Main declarations

- `IsEquicontinuousAt`, `IsEquicontinuous`, `EquicontinuousMap`: point-wise and global
  equi-continuity of maps from a topological space `(X, τ)` into a uniform space `(Y, 𝓤)`,
  together with the equivalence `equicontinuousMapEquivContinuousMap` with `C(X, Y)`.
- `NetUniformConvergesTo`, `isEquicontinuousAt_iff_netUniformConvergesTo`: net convergence
  in uniform spaces and the net convergence criterion for equi-continuity.
- `PseudoDislocatedUniformity`, `IsPseudoDislocatedEquicontinuousAt`,
  `IsPseudoDislocatedEquicontinuous`, `PseudoDislocatedEquicontinuousMap`,
  `NetPseudoDislocatedConvergesTo`, `isPseudoDislocatedEquicontinuousAt_iff_netConvergesTo`:
  pseudo-dislocated uniformities associated with a subset `A ⊆ X`, pseudo-dislocated
  equi-continuous mappings, and their net convergence characterization.

## Source correspondence

- `main.tex` (`\label{Def:1}`, Section 2, lines 85–139).
-/

namespace Papers.arxiv_2001_00518

open Filter Topology Uniformity

universe u v

public section

section Equicontinuity

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [UniformSpace Y]

/-- A map `f : X → Y` from a topological space `X` to a uniform space `Y` is
*equi-continuous* at `x ∈ X` if for every entourage `U ∈ 𝓤 Y`, there exists an open
neighbourhood `V` of `x` such that `f '' V ⊆ {y : Y | (f x, y) ∈ U}`. -/
def IsEquicontinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ U ∈ 𝓤 Y, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ f '' V ⊆ {y : Y | (f x, y) ∈ U}

/-- A map `f : X → Y` is *equi-continuous* if it is equi-continuous at every `x ∈ X`. -/
def IsEquicontinuous (f : X → Y) : Prop :=
  ∀ x : X, IsEquicontinuousAt f x

theorem isEquicontinuousAt_def {f : X → Y} {x : X} :
    IsEquicontinuousAt f x ↔
      ∀ U ∈ 𝓤 Y, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ f '' V ⊆ {y : Y | (f x, y) ∈ U} :=
  Iff.rfl

theorem isEquicontinuous_def {f : X → Y} :
    IsEquicontinuous f ↔ ∀ x : X, IsEquicontinuousAt f x :=
  Iff.rfl

theorem isEquicontinuousAt_apply {f : X → Y} {x : X} (hf : IsEquicontinuousAt f x)
    {U : Set (Y × Y)} (hU : U ∈ 𝓤 Y) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ f '' V ⊆ {y : Y | (f x, y) ∈ U} :=
  hf U hU

@[simp]
theorem isEquicontinuous_apply {f : X → Y} (hf : IsEquicontinuous f) (x : X) :
    IsEquicontinuousAt f x :=
  hf x

/-- Equi-continuity at `x` coincides with continuity at `x` into the uniform topology. -/
theorem isEquicontinuousAt_iff_continuousAt {f : X → Y} {x : X} :
    IsEquicontinuousAt f x ↔ ContinuousAt f x := by
  constructor
  · intro hf
    rw [ContinuousAt, nhds_eq_comap_uniformity, Filter.tendsto_comap_iff]
    intro U hU
    obtain ⟨V, hVopen, hxV, hsub⟩ := hf U hU
    rw [Filter.mem_map, mem_nhds_iff]
    exact ⟨V, fun y hy ↦ hsub ⟨y, hy, rfl⟩, hVopen, hxV⟩
  · intro hf U hU
    have hmem : f ⁻¹' {y : Y | (f x, y) ∈ U} ∈ 𝓝 x := by
      have hnhds : {y : Y | (f x, y) ∈ U} ∈ 𝓝 (f x) := by
        rw [nhds_eq_comap_uniformity]
        exact Filter.mem_comap.mpr ⟨U, hU, fun _ hy ↦ hy⟩
      exact hf hnhds
    rw [mem_nhds_iff] at hmem
    obtain ⟨V, hVsub, hVopen, hxV⟩ := hmem
    exact ⟨V, hVopen, hxV, Set.image_subset_iff.mpr hVsub⟩

/-- Global equi-continuity coincides with continuity into the uniform topology. -/
theorem isEquicontinuous_iff_continuous {f : X → Y} :
    IsEquicontinuous f ↔ Continuous f := by
  simp only [isEquicontinuous_def, continuous_iff_continuousAt, isEquicontinuousAt_iff_continuousAt]

end Equicontinuity

section EquicontinuousMap

/-- The type `EC(X, Y)` of equi-continuous mappings from a topological space `X` to a
uniform space `Y`. -/
@[ext]
structure EquicontinuousMap (X : Type*) (Y : Type*)
    [TopologicalSpace X] [UniformSpace Y] where
  /-- Underlying function of an equi-continuous map. -/
  toFun : X → Y
  /-- Proof that `toFun` is equi-continuous at every point of `X`. -/
  isEquicontinuous' : IsEquicontinuous toFun

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [UniformSpace Y]

/-- Scoped notation `EC X Y` for `EquicontinuousMap X Y`. -/
scoped notation "EC" => EquicontinuousMap

instance : FunLike (EquicontinuousMap X Y) X Y where
  coe := EquicontinuousMap.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem EquicontinuousMap.coe_mk (f : X → Y) (hf : IsEquicontinuous f) :
    ((⟨f, hf⟩ : EquicontinuousMap X Y) : X → Y) = f :=
  rfl

theorem EquicontinuousMap.isEquicontinuous (f : EquicontinuousMap X Y) :
    IsEquicontinuous f :=
  f.isEquicontinuous'

theorem EquicontinuousMap.continuous (f : EquicontinuousMap X Y) :
    Continuous f :=
  isEquicontinuous_iff_continuous.mp f.isEquicontinuous

/-- View an equi-continuous map as a bundled continuous map `C(X, Y)`. -/
def EquicontinuousMap.toContinuousMap (f : EquicontinuousMap X Y) : C(X, Y) :=
  ⟨f.toFun, f.continuous⟩

@[simp]
theorem EquicontinuousMap.coe_toContinuousMap (f : EquicontinuousMap X Y) :
    (f.toContinuousMap : X → Y) = f := by
  dsimp only [EquicontinuousMap.toContinuousMap]
  rfl

/-- Equivalence between `EC(X, Y)` and `C(X, Y)`. -/
def equicontinuousMapEquivContinuousMap : EquicontinuousMap X Y ≃ C(X, Y) where
  toFun := EquicontinuousMap.toContinuousMap
  invFun f := ⟨f.toFun, isEquicontinuous_iff_continuous.mpr f.continuous⟩
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl

@[simp]
theorem equicontinuousMapEquivContinuousMap_apply (f : EquicontinuousMap X Y) (x : X) :
    equicontinuousMapEquivContinuousMap f x = f x := by
  dsimp only [equicontinuousMapEquivContinuousMap]
  exact EquicontinuousMap.coe_toContinuousMap f ▸ rfl

@[simp]
theorem equicontinuousMapEquivContinuousMap_symm_apply (f : C(X, Y)) (x : X) :
    equicontinuousMapEquivContinuousMap.symm f x = f x := by
  dsimp only [equicontinuousMapEquivContinuousMap]
  rfl

end EquicontinuousMap

section NetConvergence

/-- A net `{x_n}_{n ∈ D}` in a uniform space `X` *converges* to `x₀ ∈ X` if for each
entourage `U ∈ 𝓤 X`, there exists `m ∈ D` such that `(x₀, x_n) ∈ U` for all `n ≥ m`. -/
def NetUniformConvergesTo {X : Type*} [UniformSpace X] {D : Type*} [Preorder D]
    (x₀ : X) (x : D → X) : Prop :=
  ∀ U ∈ 𝓤 X, ∃ m : D, ∀ n : D, m ≤ n → (x₀, x n) ∈ U

theorem netUniformConvergesTo_def {X : Type*} [UniformSpace X] {D : Type*} [Preorder D]
    {x₀ : X} {x : D → X} :
    NetUniformConvergesTo x₀ x ↔ ∀ U ∈ 𝓤 X, ∃ m : D, ∀ n : D, m ≤ n → (x₀, x n) ∈ U :=
  Iff.rfl

theorem netUniformConvergesTo_apply {X : Type*} [UniformSpace X] {D : Type*} [Preorder D]
    {x₀ : X} {x : D → X} (h : NetUniformConvergesTo x₀ x) {U : Set (X × X)} (hU : U ∈ 𝓤 X) :
    ∃ m : D, ∀ n : D, m ≤ n → (x₀, x n) ∈ U :=
  h U hU

/-- For a directed nonempty preorder `D`, uniform net convergence agrees with
`Filter.Tendsto` along `Filter.atTop` into `𝓝 x₀`. -/
theorem netUniformConvergesTo_iff_tendsto {X : Type*} [UniformSpace X]
    {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D] {x₀ : X} {x : D → X} :
    NetUniformConvergesTo x₀ x ↔ Tendsto x atTop (𝓝 x₀) := by
  rw [nhds_eq_comap_uniformity, tendsto_comap_iff, netUniformConvergesTo_def]
  refine forall₂_congr fun U _ ↦ ?_
  rw [Filter.mem_map, Filter.mem_atTop_sets]
  rfl

/-- Forward direction of the net convergence criterion for equi-continuity,
valid for nets indexed by any directed nonempty preorder `D`. -/
theorem IsEquicontinuousAt.netUniformConvergesTo {X : Type*} {Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {f : X → Y} {x : X}
    (hf : IsEquicontinuousAt f x) {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {net : D → X} (hnet : Tendsto net atTop (𝓝 x)) :
    NetUniformConvergesTo (f x) (fun d ↦ f (net d)) := by
  intro U hU
  obtain ⟨V, hVopen, hxV, hsub⟩ := hf U hU
  have hev : ∀ᶠ d in atTop, net d ∈ V := hnet (hVopen.mem_nhds hxV)
  rw [eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  exact ⟨m, fun n hn ↦ hsub ⟨net n, hm n hn, rfl⟩⟩

private def NhdsOpen (X : Type*) [TopologicalSpace X] (x : X) :=
  {V : Set X // IsOpen V ∧ x ∈ V}

private instance instPreorderNhdsOpen (X : Type*) [TopologicalSpace X] (x : X) :
    Preorder (NhdsOpen X x) where
  le V₁ V₂ := V₂.1 ⊆ V₁.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂

private instance instIsDirectedOrderNhdsOpen (X : Type*) [TopologicalSpace X] (x : X) :
    IsDirectedOrder (NhdsOpen X x) where
  directed V₁ V₂ :=
    ⟨⟨V₁.1 ∩ V₂.1, V₁.2.1.inter V₂.2.1, ⟨V₁.2.2, V₂.2.2⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩

private instance instNonemptyNhdsOpen (X : Type*) [TopologicalSpace X] (x : X) :
    Nonempty (NhdsOpen X x) :=
  ⟨⟨Set.univ, isOpen_univ, Set.mem_univ x⟩⟩

/-- Net convergence criterion for equi-continuity: `f : X → Y` is equi-continuous at `x`
if and only if every net converging to `x` has image net converging to `f x`. -/
theorem isEquicontinuousAt_iff_netUniformConvergesTo {X : Type u} {Y : Type v}
    [TopologicalSpace X] [UniformSpace Y] {f : X → Y} {x : X} :
    IsEquicontinuousAt f x ↔
      ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
        Tendsto net atTop (𝓝 x) → NetUniformConvergesTo (f x) (fun d ↦ f (net d)) := by
  refine ⟨fun hf D _ _ _ net hnet ↦ hf.netUniformConvergesTo hnet, fun h ↦ ?_⟩
  by_contra hnot
  unfold IsEquicontinuousAt at hnot
  push Not at hnot
  obtain ⟨U, hU, hbad⟩ := hnot
  have hex : ∀ V : NhdsOpen X x, ∃ y ∈ V.1, f y ∉ {z : Y | (f x, z) ∈ U} := by
    intro V
    have hV := hbad V.1 V.2.1 V.2.2
    rw [Set.not_subset] at hV
    obtain ⟨z, ⟨y, hyV, rfl⟩, hz⟩ := hV
    exact ⟨y, hyV, hz⟩
  let net : NhdsOpen X x → X := fun V ↦ Classical.choose (hex V)
  have hnet_mem : ∀ V : NhdsOpen X x, net V ∈ V.1 :=
    fun V ↦ (Classical.choose_spec (hex V)).1
  have hnet_not : ∀ V : NhdsOpen X x, f (net V) ∉ {z : Y | (f x, z) ∈ U} :=
    fun V ↦ (Classical.choose_spec (hex V)).2
  have htend : Tendsto net atTop (𝓝 x) := by
    rw [tendsto_nhds]
    intro W hWopen hxW
    exact Filter.mem_atTop_sets.mpr ⟨⟨W, hWopen, hxW⟩, fun V hV ↦ hV (hnet_mem V)⟩
  obtain ⟨m, hm⟩ := h (NhdsOpen X x) net htend U hU
  exact hnet_not m (hm m le_rfl)

end NetConvergence

section PseudoDislocated

/-- A *pseudo-dislocated uniformity* on `X` associated with `A ⊆ X` is a filter of
entourages on `X × X` satisfying reflexivity on `A`, symmetry, and triangle composition. -/
structure PseudoDislocatedUniformity (X : Type*) (A : Set X) where
  /-- The filter of entourages on `X × X`. -/
  uniformity : Filter (X × X)
  /-- Every entourage contains the diagonal of `A`. -/
  refl_on : ∀ U ∈ uniformity, ∀ x ∈ A, (x, x) ∈ U
  /-- Entourages are closed under relational inversion. -/
  symm : ∀ U ∈ uniformity, Prod.swap ⁻¹' U ∈ uniformity
  /-- Triangle composition axiom for entourages. -/
  comp : ∀ U ∈ uniformity, ∃ V ∈ uniformity, {p : X × X | ∃ y : X, (p.1, y) ∈ V ∧ (y, p.2) ∈ V} ⊆ U

/-- Every uniformity on `X` restricts to a pseudo-dislocated uniformity associated with any
subset `A ⊆ X`, whose entourages are sets containing `(A ×ˢ A) ∩ U` for some `U ∈ 𝓤 X`.
When `A ≠ Set.univ`, points outside `A` fail diagonal reflexivity, so this structure does not
arise from any uniformity on `X`. -/
def UniformSpace.toPseudoDislocatedUniformity (X : Type*) [UniformSpace X]
    (A : Set X) : PseudoDislocatedUniformity X A where
  uniformity := 𝓤 X ⊓ 𝓟 (A ×ˢ A)
  refl_on _ hU x hx := refl_mem_uniformity (Filter.mem_inf_principal.mp hU) (x := x) ⟨hx, hx⟩
  symm _ hU := Filter.mem_inf_principal.mpr
    (Filter.mem_of_superset (symm_le_uniformity (Filter.mem_inf_principal.mp hU))
      fun _ hp hpA ↦ hp ⟨hpA.2, hpA.1⟩)
  comp _ hU := by
    rw [Filter.mem_inf_principal] at hU
    obtain ⟨V, hV, hVV⟩ := comp_mem_uniformity_sets hU
    refine ⟨V ∩ (A ×ˢ A), Filter.inter_mem (Filter.mem_inf_of_left hV)
      (Filter.mem_inf_of_right (Filter.mem_principal_self _)), ?_⟩
    rintro ⟨x, z⟩ ⟨y, ⟨hxy, ⟨hxA, _⟩⟩, ⟨hyz, ⟨_, hzA⟩⟩⟩
    exact hVV (SetRel.mem_comp.mpr ⟨y, hxy, hyz⟩) ⟨hxA, hzA⟩

/-- For `x ∉ A`, `(x, x)` does not belong to every entourage of
`UniformSpace.toPseudoDislocatedUniformity X A`. -/
theorem not_refl_toPseudoDislocatedUniformity {X : Type*} [UniformSpace X]
    {A : Set X} {x : X} (hx : x ∉ A) :
    ¬ ∀ U ∈ (UniformSpace.toPseudoDislocatedUniformity X A).uniformity, (x, x) ∈ U := by
  intro hall
  have hmem : A ×ˢ A ∈ (UniformSpace.toPseudoDislocatedUniformity X A).uniformity :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  exact hx (hall (A ×ˢ A) hmem).1

/-- A map `f : X → Y` from a topological space `X` to a pseudo-dislocated uniform space
`(Y, 𝓤_A)` is *pseudo-dislocated equi-continuous* at `x ∈ X` if for each entourage
`U ∈ 𝓤_A`, there exists an open neighbourhood `V` of `x` with `f '' V ⊆ {y : Y | (f x, y) ∈ U}`. -/
def IsPseudoDislocatedEquicontinuousAt {X : Type*} {Y : Type*} [TopologicalSpace X]
    {A : Set Y} (uA : PseudoDislocatedUniformity Y A) (f : X → Y) (x : X) : Prop :=
  ∀ U ∈ uA.uniformity, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ f '' V ⊆ {y : Y | (f x, y) ∈ U}

/-- A map `f : X → Y` is *pseudo-dislocated equi-continuous* if it is pseudo-dislocated
equi-continuous at every `x ∈ X`. -/
def IsPseudoDislocatedEquicontinuous {X : Type*} {Y : Type*} [TopologicalSpace X]
    {A : Set Y} (uA : PseudoDislocatedUniformity Y A) (f : X → Y) : Prop :=
  ∀ x : X, IsPseudoDislocatedEquicontinuousAt uA f x

/-- The type `_pEC(X, Y)` of pseudo-dislocated equi-continuous mappings. -/
@[ext]
structure PseudoDislocatedEquicontinuousMap (X : Type*) (Y : Type*)
    [TopologicalSpace X] {A : Set Y} (uA : PseudoDislocatedUniformity Y A) where
  /-- Underlying function of a pseudo-dislocated equi-continuous map. -/
  toFun : X → Y
  /-- Proof that `toFun` is pseudo-dislocated equi-continuous everywhere. -/
  isPseudoDislocatedEquicontinuous' : IsPseudoDislocatedEquicontinuous uA toFun

/-- Scoped notation `pEC X Y` for `PseudoDislocatedEquicontinuousMap X Y`. -/
scoped notation "pEC" => PseudoDislocatedEquicontinuousMap

instance {X : Type*} {Y : Type*} [TopologicalSpace X] {A : Set Y}
    {uA : PseudoDislocatedUniformity Y A} :
    FunLike (PseudoDislocatedEquicontinuousMap X Y uA) X Y where
  coe := PseudoDislocatedEquicontinuousMap.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

@[simp]
theorem PseudoDislocatedEquicontinuousMap.coe_mk {X : Type*} {Y : Type*} [TopologicalSpace X]
    {A : Set Y} {uA : PseudoDislocatedUniformity Y A}
    (f : X → Y) (hf : IsPseudoDislocatedEquicontinuous uA f) :
    ((⟨f, hf⟩ : PseudoDislocatedEquicontinuousMap X Y uA) : X → Y) = f :=
  rfl

/-- Net convergence in a pseudo-dislocated uniform space `(X, 𝓤_A)`. -/
def NetPseudoDislocatedConvergesTo {X : Type*} {A : Set X}
    (uA : PseudoDislocatedUniformity X A) {D : Type*} [Preorder D]
    (x₀ : X) (x : D → X) : Prop :=
  ∀ U ∈ uA.uniformity, ∃ m : D, ∀ n : D, m ≤ n → (x₀, x n) ∈ U

/-- Net convergence criterion for pseudo-dislocated equi-continuity at `x ∈ X`. -/
theorem isPseudoDislocatedEquicontinuousAt_iff_netConvergesTo {X : Type u} {Y : Type v}
    [TopologicalSpace X] {A : Set Y} (uA : PseudoDislocatedUniformity Y A)
    {f : X → Y} {x : X} :
    IsPseudoDislocatedEquicontinuousAt uA f x ↔
      ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D] (net : D → X),
        Tendsto net atTop (𝓝 x) → NetPseudoDislocatedConvergesTo uA (f x) (fun d ↦ f (net d)) := by
  constructor
  · intro hf D _ _ _ net hnet U hU
    obtain ⟨V, hVopen, hxV, hsub⟩ := hf U hU
    have hev : ∀ᶠ d in atTop, net d ∈ V := hnet (hVopen.mem_nhds hxV)
    rw [eventually_atTop] at hev
    obtain ⟨m, hm⟩ := hev
    exact ⟨m, fun n hn ↦ hsub ⟨net n, hm n hn, rfl⟩⟩
  · intro h
    by_contra hnot
    unfold IsPseudoDislocatedEquicontinuousAt at hnot
    push Not at hnot
    obtain ⟨U, hU, hbad⟩ := hnot
    have hex : ∀ V : NhdsOpen X x, ∃ y ∈ V.1, f y ∉ {z : Y | (f x, z) ∈ U} := by
      intro V
      have hV := hbad V.1 V.2.1 V.2.2
      rw [Set.not_subset] at hV
      obtain ⟨z, ⟨y, hyV, rfl⟩, hz⟩ := hV
      exact ⟨y, hyV, hz⟩
    let net : NhdsOpen X x → X := fun V ↦ Classical.choose (hex V)
    have hnet_mem : ∀ V : NhdsOpen X x, net V ∈ V.1 :=
      fun V ↦ (Classical.choose_spec (hex V)).1
    have hnet_not : ∀ V : NhdsOpen X x, f (net V) ∉ {z : Y | (f x, z) ∈ U} :=
      fun V ↦ (Classical.choose_spec (hex V)).2
    have htend : Tendsto net atTop (𝓝 x) := by
      rw [tendsto_nhds]
      intro W hWopen hxW
      exact Filter.mem_atTop_sets.mpr ⟨⟨W, hWopen, hxW⟩, fun V hV ↦ hV (hnet_mem V)⟩
    obtain ⟨m, hm⟩ := h (NhdsOpen X x) net htend U hU
    exact hnet_not m (hm m le_rfl)

end PseudoDislocated

end

end Papers.arxiv_2001_00518
