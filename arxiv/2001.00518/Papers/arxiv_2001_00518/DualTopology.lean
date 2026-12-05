module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2001_00518.AdmissibilitySplitting

/-!
# Dual Topologies on `EC(Y, Z)` and `𝓞_Z(Y)`

Formalizes Section 5 of Ankit Gupta and Ratna Dev Sarma,
*A study of topological structures on equi-continuous mappings* (`arXiv:2001.00518v1`).

## Main declarations

- `entourageWitnessOpen`, `OpenWitnessSet`, `openWitnessElem`: open witness sets
  `U(f, y)` and the family `𝓞_Z(Y) = {U(f, y) | U ∈ 𝓤, f ∈ EC(Y, Z), y ∈ Y}`.
- `dualFuncSet`, `dualOpenSet`, `dualFuncSubbasis`, `sUnion_dualFuncSubbasis`,
  `dualFuncTopology`, `dualOpenSubbasis`, `sUnion_dualOpenSubbasis`, `dualOpenTopology`:
  the dual topologies `𝔗(𝕋)` on `EC(Y, Z)` and `𝕋(𝔗)` on `𝓞_Z(Y)`.
- `IsUpperSemicontinuousAt`, `IsLowerSemicontinuousAt`, `IsMultiContinuousAt`,
  `IsUpperSemicontinuous`, `IsLowerSemicontinuous`, `IsMultiContinuous`:
  semicontinuity and continuity of multifunctions.
- `associatedMultifunction`, `IsUpperSemicontinuousFirst`,
  `IsSplittingWitnessTopology`, `IsAdmissibleWitnessTopology`: associated multifunctions
  and splittingness / admissibility on `𝓞_Z(Y)`.
- `isSplittingWitnessTopology_iff_dualFuncTopology`,
  `isAdmissibleWitnessTopology_iff_dualFuncTopology`: duality equivalences between `𝕋` on
  `𝓞_Z(Y)` and `𝔗(𝕋)` on `EC(Y, Z)`.
- `not_isSplittingWitnessTopology_dualOpenTopology_iff`,
  `not_isAdmissibleWitnessTopology_dualOpenTopology_iff`,
  `isSplittingWitnessTopology_dualOpenTopology_iff_of_saturated`,
  `isAdmissibleWitnessTopology_dualOpenTopology_iff_of_saturated`: counterexamples on
  `Y = PUnit`, `Z = ℝ` with the discrete topology on `EC(Y, Z)`, together with
  conditional equivalences under `IsWitnessSaturated 𝔗` (which forces `𝔗 = ⊤` and
  `dualOpenTopology 𝔗 = ⊤` whenever `Y` is nonempty).

## Source correspondence

- `main.tex` (Section 5, lines 286–382).

## Formalization notes

- In Section 5 (`main.tex`, lines 365–379), the last two
  theorems assert that a topology `𝔗` on `EC(Y, Z)` is splitting (respectively admissible)
  if and only if its dual topology `𝕋(𝔗)` on `𝓞_Z(Y)` is splitting (respectively
  admissible). On `Y = PUnit`, `Z = ℝ`, and `𝔗 = ⊥` (the discrete topology),
  `𝓞_Z(Y)` is a singleton so `𝕋(𝔗)` is splitting and not admissible, whereas `𝔗` is
  admissible and not splitting (`not_isSplittingWitnessTopology_dualOpenTopology_iff`,
  `not_isAdmissibleWitnessTopology_dualOpenTopology_iff`). Under the auxiliary condition
  `IsWitnessSaturated 𝔗` modelling the membership inference in the paper's proof, both
  biconditionals hold (`isSplittingWitnessTopology_dualOpenTopology_iff_of_saturated`,
  `isAdmissibleWitnessTopology_dualOpenTopology_iff_of_saturated`), though for every
  nonempty `Y`, `IsWitnessSaturated 𝔗` forces both `𝔗 = ⊤` and `dualOpenTopology 𝔗 = ⊤`
  (the indiscrete topologies only).
-/

namespace Papers.arxiv_2001_00518

open Filter Topology Uniformity

universe u uY uZ

public section

/-- Chosen open neighbourhood `U(f, y)` of `y` such that `f(U(f, y)) ⊆ U[f(y)]`. -/
noncomputable def entourageWitnessOpen {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y) : Set Y :=
  Classical.choose (isEquicontinuousAt_apply (isEquicontinuous_apply f.isEquicontinuous y) U.2)

theorem isOpen_entourageWitnessOpen {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y) :
    IsOpen (entourageWitnessOpen U f y) :=
  (Classical.choose_spec
    (isEquicontinuousAt_apply (isEquicontinuous_apply f.isEquicontinuous y) U.2)).1

theorem mem_entourageWitnessOpen {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y) :
    y ∈ entourageWitnessOpen U f y :=
  (Classical.choose_spec
    (isEquicontinuousAt_apply (isEquicontinuous_apply f.isEquicontinuous y) U.2)).2.1

theorem image_entourageWitnessOpen_subset {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y) :
    f '' entourageWitnessOpen U f y ⊆ {w : Z | (f y, w) ∈ U.1} :=
  (Classical.choose_spec
    (isEquicontinuousAt_apply (isEquicontinuous_apply f.isEquicontinuous y) U.2)).2.2

/-- The family `𝓞_Z(Y) = {U(f, y) | U ∈ 𝓤, f ∈ EC(Y, Z), y ∈ Y}` of witness open sets. -/
@[ext]
structure OpenWitnessSet (Y : Type*) (Z : Type*) [TopologicalSpace Y] [UniformSpace Z] where
  /-- Underlying open subset of `Y`. -/
  carrier : Set Y
  /-- Witness triple `(U, f, y)` realizing `carrier = U(f, y)`. -/
  exists_witness :
    ∃ (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y),
      entourageWitnessOpen U f y = carrier

section OpenWitnessSets

variable {Y : Type*} {Z : Type*} [TopologicalSpace Y] [UniformSpace Z]

/-- View `U(f, y)` as an element of `𝓞_Z(Y)`. -/
noncomputable def openWitnessElem
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y) :
    OpenWitnessSet Y Z :=
  ⟨entourageWitnessOpen U f y, ⟨U, f, y, rfl⟩⟩

/-- Dual set `(ℍ, U) = {f ∈ EC(Y, Z) | ∀ y ∈ Y, U(f, y) ∈ ℍ}` for `ℍ ⊆ 𝓞_Z(Y)`. -/
def dualFuncSet (ℍ : Set (OpenWitnessSet Y Z)) (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    Set (EquicontinuousMap Y Z) :=
  {f | ∀ y : Y, openWitnessElem U f y ∈ ℍ}

@[simp]
theorem mem_dualFuncSet {ℍ : Set (OpenWitnessSet Y Z)} {U : {U : Set (Z × Z) // U ∈ 𝓤 Z}}
    {f : EquicontinuousMap Y Z} :
    f ∈ dualFuncSet ℍ U ↔ ∀ y : Y, openWitnessElem U f y ∈ ℍ :=
  Iff.rfl

/-- Dual set `(ℋ, U) = {U(f, y) | f ∈ ℋ, y ∈ Y}` for `ℋ ⊆ EC(Y, Z)`. -/
def dualOpenSet (ℋ : Set (EquicontinuousMap Y Z)) (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    Set (OpenWitnessSet Y Z) :=
  {W | ∃ f ∈ ℋ, ∃ y : Y, openWitnessElem U f y = W}

@[simp]
theorem mem_dualOpenSet {ℋ : Set (EquicontinuousMap Y Z)} {U : {U : Set (Z × Z) // U ∈ 𝓤 Z}}
    {W : OpenWitnessSet Y Z} :
    W ∈ dualOpenSet ℋ U ↔ ∃ f ∈ ℋ, ∃ y : Y, openWitnessElem U f y = W :=
  Iff.rfl

/-- Every `f ∈ EC(Y, Z)` belongs to `(ℍ, U)` for `ℍ = {U(f, y) | y ∈ Y}`. -/
theorem mem_dualFuncSet_range (f : EquicontinuousMap Y Z) (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    f ∈ dualFuncSet (Set.range (fun y : Y ↦ openWitnessElem U f y)) U :=
  fun y ↦ ⟨y, rfl⟩

/-- `(ℋ, U)` is nonempty whenever `ℋ` and `Y` are nonempty. -/
theorem nonempty_dualOpenSet {ℋ : Set (EquicontinuousMap Y Z)} (hℋ : ℋ.Nonempty) [Nonempty Y]
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    (dualOpenSet ℋ U).Nonempty := by
  obtain ⟨f, hf⟩ := hℋ
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨openWitnessElem U f y, f, hf, y, rfl⟩

/-- Subbasis `𝓢(𝕋) = {(ℍ, U) | ℍ ∈ 𝕋, U ∈ 𝓤}` on `EC(Y, Z)`. -/
def dualFuncSubbasis (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) :
    Set (Set (EquicontinuousMap Y Z)) :=
  {S | ∃ (ℍ : Set (OpenWitnessSet Y Z)) (_ : IsOpen[𝕋] ℍ)
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}), dualFuncSet ℍ U = S}

/-- Theorem 5.3: `𝓢(𝕋)` covers `EC(Y, Z)` and is a subbasis for a topology on `EC(Y, Z)`. -/
theorem sUnion_dualFuncSubbasis (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) :
    ⋃₀ dualFuncSubbasis 𝕋 = Set.univ := by
  ext f
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  let Uuniv : {U : Set (Z × Z) // U ∈ 𝓤 Z} := ⟨Set.univ, Filter.univ_mem⟩
  refine ⟨dualFuncSet Set.univ Uuniv, ?_, ?_⟩
  · exact ⟨Set.univ, @isOpen_univ _ 𝕋, Uuniv, rfl⟩
  · intro _
    exact Set.mem_univ _

/-- The *dual topology* `𝔗(𝕋)` on `EC(Y, Z)` generated by `𝓢(𝕋)`. -/
@[expose, instance_reducible]
def dualFuncTopology (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) :
    TopologicalSpace (EquicontinuousMap Y Z) :=
  TopologicalSpace.generateFrom (dualFuncSubbasis 𝕋)

theorem isOpen_dualFuncSet {𝕋 : TopologicalSpace (OpenWitnessSet Y Z)}
    {ℍ : Set (OpenWitnessSet Y Z)} (hℍ : IsOpen[𝕋] ℍ)
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    IsOpen[dualFuncTopology 𝕋] (dualFuncSet ℍ U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ℍ, hℍ, U, rfl⟩

/-- Subbasis `𝓢(𝔗) = {(ℋ, U) | ℋ ∈ 𝔗, U ∈ 𝓤}` on `𝓞_Z(Y)`. -/
def dualOpenSubbasis (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    Set (Set (OpenWitnessSet Y Z)) :=
  {S | ∃ (ℋ : Set (EquicontinuousMap Y Z)) (_ : IsOpen[𝔗] ℋ)
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}), dualOpenSet ℋ U = S}

/-- Theorem 5.4: `𝓢(𝔗)` covers `𝓞_Z(Y)` and is a subbasis for a topology on `𝓞_Z(Y)`. -/
theorem sUnion_dualOpenSubbasis (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    ⋃₀ dualOpenSubbasis 𝔗 = Set.univ := by
  ext W
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨U, f, y, hW⟩ := W.exists_witness
  refine ⟨dualOpenSet Set.univ U, ?_, ?_⟩
  · exact ⟨Set.univ, @isOpen_univ _ 𝔗, U, rfl⟩
  · exact ⟨f, Set.mem_univ f, y, OpenWitnessSet.ext hW⟩

/-- The *dual topology* `𝕋(𝔗)` on `𝓞_Z(Y)` generated by `𝓢(𝔗)`. -/
@[expose, instance_reducible]
def dualOpenTopology (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) :
    TopologicalSpace (OpenWitnessSet Y Z) :=
  TopologicalSpace.generateFrom (dualOpenSubbasis 𝔗)

theorem isOpen_dualOpenSet {𝔗 : TopologicalSpace (EquicontinuousMap Y Z)}
    {ℋ : Set (EquicontinuousMap Y Z)} (hℋ : IsOpen[𝔗] ℋ)
    (U : {U : Set (Z × Z) // U ∈ 𝓤 Z}) :
    IsOpen[dualOpenTopology 𝔗] (dualOpenSet ℋ U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨ℋ, hℋ, U, rfl⟩

end OpenWitnessSets

section Multifunctions

/-- A multifunction `F : X → Set Y` is *upper semi-continuous* (`u.s.c.`) at `x ∈ X` if
for every open set `V ⊆ Y` with `F x ⊆ V`, there exists an open neighbourhood `U` of `x`
such that `F u ⊆ V` for all `u ∈ U`. -/
def IsUpperSemicontinuousAt {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) (x : X) : Prop :=
  ∀ V : Set Y, IsOpen V → F x ⊆ V → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, F u ⊆ V

/-- A multifunction `F : X → Set Y` is *lower semi-continuous* (`l.s.c.`) at `x ∈ X` if
for every open set `V ⊆ Y` with `(F x ∩ V).Nonempty`, there exists an open neighbourhood `U`
of `x` such that `(F u ∩ V).Nonempty` for all `u ∈ U`. -/
def IsLowerSemicontinuousAt {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) (x : X) : Prop :=
  ∀ V : Set Y, IsOpen V → (F x ∩ V).Nonempty →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ u ∈ U, (F u ∩ V).Nonempty

/-- A multifunction `F : X → Set Y` is *continuous* at `x ∈ X` if it is both upper and
lower semi-continuous at `x`. -/
def IsMultiContinuousAt {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) (x : X) : Prop :=
  IsUpperSemicontinuousAt F x ∧ IsLowerSemicontinuousAt F x

/-- Global upper semi-continuity of a multifunction `F : X → Set Y`. -/
def IsUpperSemicontinuous {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) : Prop :=
  ∀ x : X, IsUpperSemicontinuousAt F x

/-- Global lower semi-continuity of a multifunction `F : X → Set Y`. -/
def IsLowerSemicontinuous {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) : Prop :=
  ∀ x : X, IsLowerSemicontinuousAt F x

/-- Global continuity of a multifunction `F : X → Set Y`. -/
def IsMultiContinuous {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) : Prop :=
  ∀ x : X, IsMultiContinuousAt F x

/-- Associated multifunction `ḡ : X × 𝓤 → Set 𝓞_Z(Y)` defined by
`ḡ(x, U) = {U(g*(x), y) | y ∈ Y}`. -/
noncomputable def associatedMultifunction {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (gStar : X → EquicontinuousMap Y Z) :
    X × {U : Set (Z × Z) // U ∈ 𝓤 Z} → Set (OpenWitnessSet Y Z) :=
  fun p ↦ {W | ∃ y : Y, openWitnessElem p.2 (gStar p.1) y = W}

@[simp]
theorem mem_associatedMultifunction {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    {gStar : X → EquicontinuousMap Y Z} {x : X}
    {U : {U : Set (Z × Z) // U ∈ 𝓤 Z}} {W : OpenWitnessSet Y Z} :
    W ∈ associatedMultifunction gStar (x, U) ↔ ∃ y : Y, openWitnessElem U (gStar x) y = W :=
  Iff.rfl

/-- A multifunction `M : X × 𝓤 → Set 𝓞_Z(Y)` is *upper semi-continuous with respect to
the first variable* under topology `𝕋` on `𝓞_Z(Y)` if for every `U ∈ 𝓤`, `x ↦ M(x, U)`
is upper semi-continuous. -/
def IsUpperSemicontinuousFirst {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z))
    (M : X × {U : Set (Z × Z) // U ∈ 𝓤 Z} → Set (OpenWitnessSet Y Z)) : Prop :=
  ∀ U : {U : Set (Z × Z) // U ∈ 𝓤 Z},
    IsUpperSemicontinuous (fun x : X ↦
      (WithTopology.toTopology 𝕋 '' M (x, U) : Set (WithTopology (OpenWitnessSet Y Z) 𝕋)))

/-- A topology `𝕋` on `𝓞_Z(Y)` is *splitting* if equi-continuity of `g : X × Y → Z`
implies upper semi-continuity with respect to the first variable of `ḡ`. -/
def IsSplittingWitnessTopology {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (gStar : X → EquicontinuousMap Y Z),
    IsEquicontinuous (associatedMap gStar) →
      IsUpperSemicontinuousFirst 𝕋 (associatedMultifunction gStar)

/-- A topology `𝕋` on `𝓞_Z(Y)` is *admissible* if upper semi-continuity with respect to
the first variable of `ḡ` implies equi-continuity of `g : X × Y → Z`. -/
def IsAdmissibleWitnessTopology {Y : Type*} {Z : Type*}
    [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (gStar : X → EquicontinuousMap Y Z),
    IsUpperSemicontinuousFirst 𝕋 (associatedMultifunction gStar) →
      IsEquicontinuous (associatedMap gStar)

end Multifunctions

section DualityTheorems

/-- Key duality equivalence: for any topology `𝕋` on `𝓞_Z(Y)` and any map
`g* : X → EC(Y, Z)`, `g*` is continuous with respect to `𝔗(𝕋)` if and only if
`ḡ` is upper semi-continuous with respect to the first variable under `𝕋`. -/
theorem continuous_dualFuncTopology_iff_isUpperSemicontinuousFirst
    {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z))
    (gStar : X → EquicontinuousMap Y Z) :
    Continuous (fun x : X ↦ WithTopology.toTopology (dualFuncTopology 𝕋) (gStar x)) ↔
      IsUpperSemicontinuousFirst 𝕋 (associatedMultifunction gStar) := by
  constructor
  · intro hcont U x ℍ' hℍ'open hsub
    let ℍ : Set (OpenWitnessSet Y Z) := WithTopology.toTopology 𝕋 ⁻¹' ℍ'
    have hℍopen : IsOpen[𝕋] ℍ := (WithTopology.isOpen_iff 𝕋).mp hℍ'open
    have hmem : WithTopology.toTopology (dualFuncTopology 𝕋) (gStar x) ∈
        (WithTopology.ofTopology ⁻¹' dualFuncSet ℍ U :
          Set (WithTopology (EquicontinuousMap Y Z) (dualFuncTopology 𝕋))) := by
      rw [Set.mem_preimage, mem_dualFuncSet]
      intro y
      exact hsub ⟨openWitnessElem U (gStar x) y, ⟨y, rfl⟩, rfl⟩
    have hopen : IsOpen (WithTopology.ofTopology ⁻¹' dualFuncSet ℍ U :
        Set (WithTopology (EquicontinuousMap Y Z) (dualFuncTopology 𝕋))) :=
      isOpen_preimage_ofTopology (isOpen_dualFuncSet hℍopen U)
    have hpre : (fun x' : X ↦ WithTopology.toTopology (dualFuncTopology 𝕋) (gStar x')) ⁻¹'
        (WithTopology.ofTopology ⁻¹' dualFuncSet ℍ U) ∈ 𝓝 x :=
      hcont.continuousAt (hopen.mem_nhds hmem)
    rw [mem_nhds_iff] at hpre
    obtain ⟨V, hVsub, hVopen, hxV⟩ := hpre
    refine ⟨V, hVopen, hxV, ?_⟩
    rintro x' hx'V _ ⟨W, ⟨y, rfl⟩, rfl⟩
    have hx'mem : gStar x' ∈ dualFuncSet ℍ U := hVsub hx'V
    exact mem_dualFuncSet.mp hx'mem y
  · intro husc
    rw [continuous_def]
    intro S hSopen
    rw [WithTopology.isOpen_iff] at hSopen
    have hopen_pre : ∀ S₀ : Set (EquicontinuousMap Y Z),
        IsOpen[dualFuncTopology 𝕋] S₀ → IsOpen (gStar ⁻¹' S₀) := by
      intro S₀ hS₀
      induction hS₀ with
      | basic S₀ hS₀ =>
        rcases hS₀ with ⟨ℍ, hℍopen, U, rfl⟩
        rw [isOpen_iff_mem_nhds]
        intro x hx
        have hx' : gStar x ∈ dualFuncSet ℍ U := hx
        have hsub : (WithTopology.toTopology 𝕋 '' associatedMultifunction gStar (x, U)) ⊆
            (WithTopology.ofTopology ⁻¹' ℍ : Set (WithTopology (OpenWitnessSet Y Z) 𝕋)) := by
          rintro _ ⟨W, ⟨y, rfl⟩, rfl⟩
          exact mem_dualFuncSet.mp hx' y
        obtain ⟨V, hVopen, hxV, hVsub⟩ :=
          husc U x (WithTopology.ofTopology ⁻¹' ℍ) (isOpen_preimage_ofTopology hℍopen) hsub
        rw [mem_nhds_iff]
        refine ⟨V, ?_, hVopen, hxV⟩
        intro x' hx'V y
        exact hVsub x' hx'V ⟨openWitnessElem U (gStar x') y, ⟨y, rfl⟩, rfl⟩
      | univ => exact isOpen_univ
      | inter A B _ _ ihA ihB => exact ihA.inter ihB
      | sUnion F _ ih =>
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun A hAF ↦ ih A hAF
    exact hopen_pre _ hSopen

/-- Theorem 5.9: A topology `𝕋` on `𝓞_Z(Y)` is splitting if and only if its dual topology
`𝔗(𝕋)` on `EC(Y, Z)` is splitting. -/
theorem isSplittingWitnessTopology_iff_dualFuncTopology
    {Y : Type uY} {Z : Type uZ} [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) :
    IsSplittingWitnessTopology.{u} 𝕋 ↔ IsSplittingTopology.{u} (dualFuncTopology 𝕋) := by
  rw [isSplittingTopology_def]
  constructor
  · intro hsplit X _ g hg
    have heq : associatedMap (associatedCurryOfEquicontinuous hg) = g := by
      ext ⟨x, y⟩
      simp
    have hg' : IsEquicontinuous (associatedMap (associatedCurryOfEquicontinuous hg)) :=
      heq.symm ▸ hg
    exact (continuous_dualFuncTopology_iff_isUpperSemicontinuousFirst 𝕋
      (associatedCurryOfEquicontinuous hg)).mpr (hsplit X _ hg')
  · intro hsplit X _ gStar hg
    have hg' : IsEquicontinuous (associatedMap gStar) := hg
    have heq : associatedCurryOfEquicontinuous hg' = gStar := by
      funext x
      rw [EquicontinuousMap.ext_iff]
      funext y
      exact (associatedCurryOfEquicontinuous_apply hg' x y).trans (associatedMap_apply gStar x y)
    have hcont : Continuous
        (fun x : X ↦ WithTopology.toTopology (dualFuncTopology 𝕋) (gStar x)) := by
      simpa [heq] using hsplit X (associatedMap gStar) hg'
    exact (continuous_dualFuncTopology_iff_isUpperSemicontinuousFirst 𝕋 gStar).mp hcont

/-- Theorem 5.10: A topology `𝕋` on `𝓞_Z(Y)` is admissible if and only if its dual topology
`𝔗(𝕋)` on `EC(Y, Z)` is admissible. -/
theorem isAdmissibleWitnessTopology_iff_dualFuncTopology
    {Y : Type uY} {Z : Type uZ} [TopologicalSpace Y] [UniformSpace Z]
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z)) :
    IsAdmissibleWitnessTopology.{max uY uZ} 𝕋 ↔
      IsAdmissibleTopology (dualFuncTopology 𝕋) := by
  rw [isAdmissibleTopology_iff_associatedMap]
  constructor
  · intro hadm X _ gStar hcont
    exact hadm X gStar
      ((continuous_dualFuncTopology_iff_isUpperSemicontinuousFirst 𝕋 gStar).mp hcont)
  · intro hadm X _ gStar husc
    exact hadm X gStar
      ((continuous_dualFuncTopology_iff_isUpperSemicontinuousFirst 𝕋 gStar).mpr husc)

end DualityTheorems

section DualOpenCounterexamplesAndRepair

/-- A topology `𝔗` on `EC(Y, Z)` is *witness-saturated* if membership of `f` in any
`𝔗`-open set `ℋ` is equivalent to its witness sets `U(f, y)` belonging to `(ℋ, U')`
for every `y ∈ Y` and every `U, U' ∈ 𝓤 Z`. -/
def IsWitnessSaturated {Y : Type*} {Z : Type*} [TopologicalSpace Y] [UniformSpace Z]
    (𝔗 : TopologicalSpace (EquicontinuousMap Y Z)) : Prop :=
  ∀ (ℋ : Set (EquicontinuousMap Y Z)), IsOpen[𝔗] ℋ →
    ∀ (U U' : {U : Set (Z × Z) // U ∈ 𝓤 Z}) (f : EquicontinuousMap Y Z) (y : Y),
      openWitnessElem U f y ∈ dualOpenSet ℋ U' ↔ f ∈ ℋ

/-- Auxiliary conditional equivalence for Theorems 5.11 and 5.12: when `𝔗` is
witness-saturated and `Y` is nonempty (which forces `𝔗 = ⊤` and
`dualOpenTopology 𝔗 = ⊤`, the indiscrete topologies), `g* : X → (EC(Y, Z), 𝔗)` is
continuous if and only if `ḡ` is upper semi-continuous with respect to the first variable
under `𝕋(𝔗)`. -/
theorem continuous_iff_isUpperSemicontinuousFirst_dualOpenTopology
    {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z] [Nonempty Y]
    {𝔗 : TopologicalSpace (EquicontinuousMap Y Z)}
    (hsat : IsWitnessSaturated 𝔗)
    (gStar : X → EquicontinuousMap Y Z) :
    Continuous (fun x : X ↦ WithTopology.toTopology 𝔗 (gStar x)) ↔
      IsUpperSemicontinuousFirst (dualOpenTopology 𝔗) (associatedMultifunction gStar) := by
  constructor
  · intro hcont U x ℍ' hℍ'open hsub
    let ℍ : Set (OpenWitnessSet Y Z) := WithTopology.toTopology (dualOpenTopology 𝔗) ⁻¹' ℍ'
    have hℍopen : IsOpen[dualOpenTopology 𝔗] ℍ :=
      (WithTopology.isOpen_iff (dualOpenTopology 𝔗)).mp hℍ'open
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hy₀ℍ : openWitnessElem U (gStar x) y₀ ∈ ℍ :=
      hsub ⟨openWitnessElem U (gStar x) y₀, ⟨y₀, rfl⟩, rfl⟩
    have hnhds_all : ∀ ℍ₀ : Set (OpenWitnessSet Y Z),
        IsOpen[dualOpenTopology 𝔗] ℍ₀ →
        openWitnessElem U (gStar x) y₀ ∈ ℍ₀ →
        {g : EquicontinuousMap Y Z | ∀ y : Y, openWitnessElem U g y ∈ ℍ₀} ∈
          @nhds _ 𝔗 (gStar x) := by
      intro ℍ₀ hℍ₀
      induction hℍ₀ with
      | basic S hS =>
        intro hy₀S
        rcases hS with ⟨ℋ₁, hℋ₁open, U₁, rfl⟩
        have hfℋ₁ : gStar x ∈ ℋ₁ := (hsat ℋ₁ hℋ₁open U U₁ (gStar x) y₀).mp hy₀S
        rw [@mem_nhds_iff _ 𝔗]
        refine ⟨ℋ₁, fun g hg y ↦ ?_, hℋ₁open, hfℋ₁⟩
        exact (hsat ℋ₁ hℋ₁open U U₁ g y).mpr hg
      | univ =>
        intro _
        simp
      | inter A B _ _ ihA ihB =>
        intro hy₀AB
        have hAB :
            {g : EquicontinuousMap Y Z | ∀ y : Y, openWitnessElem U g y ∈ A ∩ B} =
              {g | ∀ y : Y, openWitnessElem U g y ∈ A} ∩
                {g | ∀ y : Y, openWitnessElem U g y ∈ B} := by
          ext g
          simp [forall_and]
        rw [hAB]
        exact Filter.inter_mem (ihA hy₀AB.1) (ihB hy₀AB.2)
      | sUnion F _ ih =>
        intro hy₀F
        obtain ⟨A, hAF, hy₀A⟩ := hy₀F
        exact Filter.mem_of_superset (ih A hAF hy₀A)
          fun g hg y ↦ Set.mem_sUnion.mpr ⟨A, hAF, hg y⟩
    have hnhds := hnhds_all ℍ hℍopen hy₀ℍ
    rw [@mem_nhds_iff _ 𝔗] at hnhds
    obtain ⟨ℋ, hℋsub, hℋopen, hgxℋ⟩ := hnhds
    have hpre : (fun x' : X ↦ WithTopology.toTopology 𝔗 (gStar x')) ⁻¹'
        (WithTopology.ofTopology ⁻¹' ℋ : Set (WithTopology (EquicontinuousMap Y Z) 𝔗)) ∈ 𝓝 x :=
      hcont.continuousAt ((isOpen_preimage_ofTopology hℋopen).mem_nhds hgxℋ)
    rw [mem_nhds_iff] at hpre
    obtain ⟨V, hVsub, hVopen, hxV⟩ := hpre
    refine ⟨V, hVopen, hxV, ?_⟩
    rintro x' hx'V _ ⟨W, ⟨y, rfl⟩, rfl⟩
    exact hℋsub (hVsub hx'V) y
  · intro husc
    rw [continuous_def]
    intro S hSopen
    rw [WithTopology.isOpen_iff] at hSopen
    let ℋ : Set (EquicontinuousMap Y Z) := WithTopology.toTopology 𝔗 ⁻¹' S
    have hℋopen : IsOpen[𝔗] ℋ := hSopen
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    let U₀ : {U : Set (Z × Z) // U ∈ 𝓤 Z} := ⟨Set.univ, Filter.univ_mem⟩
    have hsub : (WithTopology.toTopology (dualOpenTopology 𝔗) ''
        associatedMultifunction gStar (x, U₀)) ⊆
        (WithTopology.ofTopology ⁻¹' dualOpenSet ℋ U₀ :
          Set (WithTopology (OpenWitnessSet Y Z) (dualOpenTopology 𝔗))) := by
      rintro _ ⟨W, ⟨y, rfl⟩, rfl⟩
      exact ⟨gStar x, hx, y, rfl⟩
    obtain ⟨V, hVopen, hxV, hVsub⟩ :=
      husc U₀ x (WithTopology.ofTopology ⁻¹' dualOpenSet ℋ U₀)
        (isOpen_preimage_ofTopology (isOpen_dualOpenSet hℋopen U₀)) hsub
    rw [mem_nhds_iff]
    refine ⟨V, ?_, hVopen, hxV⟩
    intro x' hx'V
    have hy₀mem : openWitnessElem U₀ (gStar x') y₀ ∈ dualOpenSet ℋ U₀ :=
      hVsub x' hx'V ⟨openWitnessElem U₀ (gStar x') y₀, ⟨y₀, rfl⟩, rfl⟩
    exact (hsat ℋ hℋopen U₀ U₀ (gStar x') y₀).mp hy₀mem

/-- Conditional Theorem 5.11: Under witness saturation `IsWitnessSaturated 𝔗` (with `Y`
nonempty, forcing `𝔗 = ⊤` and `dualOpenTopology 𝔗 = ⊤`), `𝔗` is splitting if and only
if its dual topology `𝕋(𝔗)` is splitting. -/
theorem isSplittingWitnessTopology_dualOpenTopology_iff_of_saturated
    {Y : Type uY} {Z : Type uZ} [TopologicalSpace Y] [UniformSpace Z] [Nonempty Y]
    {𝔗 : TopologicalSpace (EquicontinuousMap Y Z)}
    (hsat : IsWitnessSaturated 𝔗) :
    IsSplittingTopology.{u} 𝔗 ↔ IsSplittingWitnessTopology.{u} (dualOpenTopology 𝔗) := by
  rw [isSplittingTopology_def]
  constructor
  · intro hsplit X _ gStar hg
    have hg' : IsEquicontinuous (associatedMap gStar) := hg
    have heq : associatedCurryOfEquicontinuous hg' = gStar := by
      funext x
      rw [EquicontinuousMap.ext_iff]
      funext y
      exact (associatedCurryOfEquicontinuous_apply hg' x y).trans (associatedMap_apply gStar x y)
    have hcont : Continuous (fun x : X ↦ WithTopology.toTopology 𝔗 (gStar x)) := by
      simpa [heq] using hsplit X (associatedMap gStar) hg'
    exact (continuous_iff_isUpperSemicontinuousFirst_dualOpenTopology hsat gStar).mp hcont
  · intro hsplit X _ g hg
    have heq : associatedMap (associatedCurryOfEquicontinuous hg) = g := by
      ext ⟨x, y⟩
      simp
    have hg' : IsEquicontinuous (associatedMap (associatedCurryOfEquicontinuous hg)) :=
      heq.symm ▸ hg
    exact (continuous_iff_isUpperSemicontinuousFirst_dualOpenTopology hsat
      (associatedCurryOfEquicontinuous hg)).mpr (hsplit X _ hg')

/-- Conditional Theorem 5.12: Under witness saturation `IsWitnessSaturated 𝔗` (with `Y`
nonempty, forcing `𝔗 = ⊤` and `dualOpenTopology 𝔗 = ⊤`), `𝔗` is admissible if and only
if its dual topology `𝕋(𝔗)` is admissible. -/
theorem isAdmissibleWitnessTopology_dualOpenTopology_iff_of_saturated
    {Y : Type uY} {Z : Type uZ} [TopologicalSpace Y] [UniformSpace Z] [Nonempty Y]
    {𝔗 : TopologicalSpace (EquicontinuousMap Y Z)}
    (hsat : IsWitnessSaturated 𝔗) :
    IsAdmissibleTopology 𝔗 ↔
      IsAdmissibleWitnessTopology.{max uY uZ} (dualOpenTopology 𝔗) := by
  rw [isAdmissibleTopology_iff_associatedMap]
  constructor
  · intro hadm X _ gStar husc
    exact hadm X gStar
      ((continuous_iff_isUpperSemicontinuousFirst_dualOpenTopology hsat gStar).mpr husc)
  · intro hadm X _ gStar hcont
    exact hadm X gStar
      ((continuous_iff_isUpperSemicontinuousFirst_dualOpenTopology hsat gStar).mp hcont)

/-- On `Y = PUnit`, every open witness set equals `Set.univ`, so `𝓞_Z(PUnit)` is a
subsingleton for every uniform space `Z`. -/
theorem subsingleton_openWitnessSet_punit (Z : Type*) [UniformSpace Z] :
    Subsingleton (OpenWitnessSet PUnit.{uY + 1} Z) where
  allEq W₁ W₂ := by
    obtain ⟨U₁, f₁, y₁, hW₁⟩ := W₁.exists_witness
    obtain ⟨U₂, f₂, y₂, hW₂⟩ := W₂.exists_witness
    apply OpenWitnessSet.ext
    have h₁ : entourageWitnessOpen U₁ f₁ y₁ = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      have hy₁ : y₁ = u := Subsingleton.elim y₁ u
      rw [← hy₁]
      exact mem_entourageWitnessOpen U₁ f₁ y₁
    have h₂ : entourageWitnessOpen U₂ f₂ y₂ = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      have hy₂ : y₂ = u := Subsingleton.elim y₂ u
      rw [← hy₂]
      exact mem_entourageWitnessOpen U₂ f₂ y₂
    rw [← hW₁, ← hW₂, h₁, h₂]

/-- The indiscrete topology `⊤` on `EC(PUnit, Z)` is witness-saturated for every uniform
space `Z`; conversely, for any nonempty `Y`, `IsWitnessSaturated 𝔗` forces both
`𝔗 = ⊤` and `dualOpenTopology 𝔗 = ⊤`. -/
theorem isWitnessSaturated_top_punit (Z : Type*) [UniformSpace Z] :
    IsWitnessSaturated (⊤ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} Z)) := by
  have : Subsingleton (OpenWitnessSet PUnit.{uY + 1} Z) := subsingleton_openWitnessSet_punit Z
  intro ℋ hℋ U U' f y
  rw [TopologicalSpace.isOpen_top_iff] at hℋ
  rcases hℋ with rfl | rfl
  · simp [dualOpenSet]
  · simp only [Set.mem_univ, iff_true, mem_dualOpenSet]
    exact ⟨f, Set.mem_univ f, PUnit.unit, Subsingleton.elim _ _⟩

/-- Whenever `𝓞_Z(Y)` is a subsingleton, every associated multifunction `ḡ` is upper
semi-continuous with respect to the first variable under every topology `𝕋` on `𝓞_Z(Y)`. -/
theorem isUpperSemicontinuousFirst_of_subsingleton
    {X : Type*} {Y : Type*} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [UniformSpace Z]
    (hsub_ws : Subsingleton (OpenWitnessSet Y Z))
    (𝕋 : TopologicalSpace (OpenWitnessSet Y Z))
    (gStar : X → EquicontinuousMap Y Z) :
    IsUpperSemicontinuousFirst 𝕋 (associatedMultifunction gStar) := by
  intro U x ℍ hℍopen hsub
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
  rintro x' - _ ⟨W, ⟨y, rfl⟩, rfl⟩
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    have heq : WithTopology.toTopology 𝕋 (openWitnessElem U (gStar x') y) =
        WithTopology.toTopology 𝕋 (openWitnessElem U (gStar x) y₀) := by
      congr 1
      exact hsub_ws.elim _ _
    rw [heq]
    exact hsub ⟨openWitnessElem U (gStar x) y₀, ⟨y₀, rfl⟩, rfl⟩
  · exact False.elim (hY ⟨y⟩)

/-- The discrete topology `⊥` on `EC(PUnit, ℝ)` is admissible. -/
theorem bot_isAdmissibleTopology_punit_real :
    IsAdmissibleTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)) := by
  rw [isAdmissibleTopology_def, isEquicontinuous_iff_continuous]
  have hdisc : DiscreteTopology (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun f ↦ by
      have h1 : IsOpen (WithTopology.ofTopology ⁻¹' ({f.ofTopology} :
          Set (EquicontinuousMap PUnit.{uY + 1} ℝ)) :
          Set (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥)) :=
        isOpen_preimage_ofTopology (t := ⊥) trivial
      have heq : (WithTopology.ofTopology ⁻¹' ({f.ofTopology} :
          Set (EquicontinuousMap PUnit.{uY + 1} ℝ)) :
          Set (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥)) = {f} := by
        ext g
        simp
      rwa [heq] at h1
  have hdiscY : DiscreteTopology (PUnit.{uY + 1}) := ⟨Subsingleton.elim _ _⟩
  exact continuous_of_discreteTopology

/-- The discrete topology `⊥` on `EC(PUnit, ℝ)` is not splitting. -/
theorem not_bot_isSplittingTopology_punit_real :
    ¬ IsSplittingTopology.{0}
      (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)) := by
  intro hsplit
  rw [isSplittingTopology_def] at hsplit
  let g : ℝ × PUnit.{uY + 1} → ℝ := fun p ↦ p.1
  have hg : IsEquicontinuous g :=
    isEquicontinuous_iff_continuous.mpr continuous_fst
  have hcont := hsplit ℝ g hg
  have hdisc : DiscreteTopology (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun f ↦ by
      have h1 : IsOpen (WithTopology.ofTopology ⁻¹' ({f.ofTopology} :
          Set (EquicontinuousMap PUnit.{uY + 1} ℝ)) :
          Set (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥)) :=
        isOpen_preimage_ofTopology (t := ⊥) trivial
      have heq : (WithTopology.ofTopology ⁻¹' ({f.ofTopology} :
          Set (EquicontinuousMap PUnit.{uY + 1} ℝ)) :
          Set (WithTopology (EquicontinuousMap PUnit.{uY + 1} ℝ) ⊥)) = {f} := by
        ext g'
        simp
      rwa [heq] at h1
  have hopen : IsOpen ((fun x : ℝ ↦
      WithTopology.toTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))
        (associatedCurryOfEquicontinuous hg x)) ⁻¹'
      {WithTopology.toTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))
        (associatedCurryOfEquicontinuous hg 0)}) :=
    hcont.isOpen_preimage _ (isOpen_discrete _)
  have heq : ((fun x : ℝ ↦
      WithTopology.toTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))
        (associatedCurryOfEquicontinuous hg x)) ⁻¹'
      {WithTopology.toTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))
        (associatedCurryOfEquicontinuous hg 0)}) = ({0} : Set ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, WithTopology.ext_iff,
      EquicontinuousMap.ext_iff]
    constructor
    · intro h
      have h0 : associatedCurryOfEquicontinuous hg x PUnit.unit =
          associatedCurryOfEquicontinuous hg 0 PUnit.unit := congrFun h PUnit.unit
      simpa [g] using h0
    · intro hx
      funext _
      simp [hx]
  rw [heq] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Counterexample refuting the unqualified biconditional of Theorem 5.11 (`𝔗` splitting
↔ `𝕋(𝔗)` splitting): for `Y = PUnit`, `Z = ℝ`, and `𝔗 = ⊥`, `𝕋(𝔗)` is splitting while
`𝔗` is not splitting. -/
theorem not_isSplittingWitnessTopology_dualOpenTopology_iff :
    ¬ (IsSplittingTopology.{0}
          (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)) ↔
        IsSplittingWitnessTopology.{0}
          (dualOpenTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)))) := by
  intro hiff
  have hdual : IsSplittingWitnessTopology.{0}
      (dualOpenTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))) :=
    fun X _ gStar _ ↦
      isUpperSemicontinuousFirst_of_subsingleton (subsingleton_openWitnessSet_punit ℝ) _ gStar
  exact not_bot_isSplittingTopology_punit_real (hiff.mpr hdual)

/-- Counterexample refuting the unqualified biconditional of Theorem 5.12 (`𝔗` admissible
↔ `𝕋(𝔗)` admissible): for `Y = PUnit`, `Z = ℝ`, and `𝔗 = ⊥`, `𝔗` is admissible while
`𝕋(𝔗)` is not admissible. -/
theorem not_isAdmissibleWitnessTopology_dualOpenTopology_iff :
    ¬ (IsAdmissibleTopology
          (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)) ↔
        IsAdmissibleWitnessTopology.{0}
          (dualOpenTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)))) := by
  classical
  intro hiff
  have hadmDual : IsAdmissibleWitnessTopology.{0}
      (dualOpenTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ))) :=
    hiff.mp bot_isAdmissibleTopology_punit_real
  let gStar : ℝ → EquicontinuousMap PUnit.{uY + 1} ℝ :=
    fun x ↦ ⟨fun _ ↦ if x = 0 then (1 : ℝ) else 0,
      isEquicontinuous_iff_continuous.mpr continuous_const⟩
  have husc : IsUpperSemicontinuousFirst
      (dualOpenTopology (⊥ : TopologicalSpace (EquicontinuousMap PUnit.{uY + 1} ℝ)))
      (associatedMultifunction gStar) :=
    isUpperSemicontinuousFirst_of_subsingleton (subsingleton_openWitnessSet_punit ℝ) _ gStar
  have heqCont : Continuous (associatedMap gStar) :=
    isEquicontinuous_iff_continuous.mp (hadmDual ℝ gStar husc)
  have hcont0 : Continuous (fun x : ℝ ↦ associatedMap gStar (x, PUnit.unit)) :=
    heqCont.comp (continuous_id.prodMk continuous_const)
  have h0 : associatedMap gStar (0, PUnit.unit) = 1 := by
    simp [gStar]
  have hball : Metric.ball (1 : ℝ) (1 / 2) ∈ 𝓝 (associatedMap gStar (0, PUnit.unit)) := by
    rw [h0]
    exact Metric.ball_mem_nhds (1 : ℝ) (by norm_num)
  have hpre : (fun x : ℝ ↦ associatedMap gStar (x, PUnit.unit)) ⁻¹' Metric.ball (1 : ℝ) (1 / 2) ∈
      𝓝 (0 : ℝ) :=
    hcont0.continuousAt hball
  have hpre_eq : (fun x : ℝ ↦ associatedMap gStar (x, PUnit.unit)) ⁻¹'
      Metric.ball (1 : ℝ) (1 / 2) = ({0} : Set ℝ) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, associatedMap_apply,
      gStar, EquicontinuousMap.coe_mk, Real.dist_eq]
    split_ifs with hx
    · simp [hx]
    · simp only [zero_sub, abs_neg, abs_one, hx, iff_false, not_lt]
      norm_num
  rw [hpre_eq] at hpre
  have hnot0 : ({0} : Set ℝ) ∉ 𝓝 (0 : ℝ) := by
    rw [mem_nhds_iff]
    rintro ⟨U, hUsub, hUopen, hx0⟩
    exact not_isOpen_singleton (0 : ℝ)
      ((Set.Subset.antisymm hUsub (Set.singleton_subset_iff.mpr hx0)) ▸ hUopen)
  exact hnot0 hpre

end DualOpenCounterexamplesAndRepair

end

end Papers.arxiv_2001_00518
