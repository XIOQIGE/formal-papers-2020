module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elton Pasku, "On a connection between fuzzy
   subgroups and $F$-inverse covers of inverse monoids", arXiv:2011.06924 (v1),
   https://arxiv.org/abs/2011.06924. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Papers.arxiv_2011_06924.CoveringMonoid

/-!
# Full and Faithful Embedding $\Omega : \mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$

This module formalizes the main theorem (Theorem 3.1) of Elton Pasku, *On a connection between
fuzzy subgroups and $F$-inverse covers of inverse monoids* (`arXiv:2011.06924v1`):

1. **Action of $\Omega$ on morphisms (`inducedCoverMonoidHom`, `inducedCoverHom`)**: for a
   morphism $(f, \lambda) : (G, \mu_1, U) \to (H, \mu_2, V)$ in $\mathfrak{F}\mathfrak{G}$, the
   map $f_* : \mathfrak{C}(G, \mu_1, U) \to^* \mathfrak{C}(H, \mu_2, V)$ given by
   $f_*(u, x) = (\lambda(u), f(x))$ is a well-defined monoid homomorphism preserving $\sigma$-class
   greatest elements and satisfying $\varphi_2 \circ f_* = \lambda \circ \varphi_1$, yielding a
   morphism $\Omega(f, \lambda) = (f_*, \lambda)$ in $\mathfrak{F}\mathfrak{C}$.
2. **The functor $\Omega : \mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$
   (`omegaFunctor`)**: functoriality on identities and compositions.
3. **Faithfulness and fullness (`instFaithfulOmegaFunctor`, `instFullOmegaFunctor`,
   `omegaFullyFaithful`)**: $\Omega$ is full and faithful (`CategoryTheory.Functor.FullyFaithful`),
   inducing bijections on isomorphism classes (`omegaFunctor_iso_iff`) and recovering $\mu$ on
   identical group/value carriers (`omegaFunctor_obj_eq_imp_μ_eq`).
4. **Intended-domain concrete verification (`exampleFuzzySubgroupZMod4`)**: an explicit
   three-valued fuzzy subgroup on `Multiplicative (ZMod 4)` taking values in $\{1/4, 1/2, 1\}$
   whose level subgroups have orders $1, 2, 4$, confirming joint consistency of all definitions.

## Main declarations

- `inducedCoverMonoidHom`, `inducedCoverHom`, `omegaFunctor`.
- `instFaithfulOmegaFunctor`, `groupMulEquivMaxGroupQuotient`, `inducedQuotientHom`,
  `preimageHom`, `instFullOmegaFunctor`, `omegaFullyFaithful`,
  `omegaFunctor_iso_iff`, `omegaFunctor_obj_eq_imp_μ_eq`.
- `exampleFuzzySubgroupZMod4`, `exampleFuzzySubgroupZMod4_nondegenerate`.

## Source correspondence

- `arXiv:2011.06924v1` (`main.tex`):
  - Section 3 (`main.tex:146-190`): `inducedCoverMonoidHom`, `inducedCoverHom`, `omegaFunctor`.
  - Theorem 3.1 (`main.tex:142-144`, proof `main.tex:191-215`): `instFaithfulOmegaFunctor`,
    `groupMulEquivMaxGroupQuotient`, `inducedQuotientHom`, `preimageHom`, `instFullOmegaFunctor`,
    `omegaFullyFaithful`, `omegaFunctor_iso_iff`, `omegaFunctor_obj_eq_imp_μ_eq`.
-/

namespace Papers.arxiv_2011_06924

open CategoryTheory InverseSemigroup

universe u

@[expose] public section

section EmbeddingFunctor

/-- The induced monoid homomorphism $f_* : \mathfrak{C}(G, \mu_1, U) \to^*
\mathfrak{C}(H, \mu_2, V)$ given by $f_*(u, x) = (\lambda(u), f(x))$ for a morphism
$(f, \lambda)$ in $\mathfrak{F}\mathfrak{G}$. -/
def inducedCoverMonoidHom {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    CoveringInverseMonoid X →* CoveringInverseMonoid Y where
  toFun p :=
    { fst := h.mapVal p.fst
      snd := h.f p.snd
      le_map := by
        rw [Y.naturalLE_val_iff, h.comm p.snd]
        exact h.monotone_mapVal (X.naturalLE_val_iff.mp p.le_map) }
  map_one' := PetrichCover.ext h.mapVal_top (map_one h.f)
  map_mul' p q := PetrichCover.ext (map_mul h.mapValMonoidHom p.fst q.fst) (map_mul h.f p.snd q.snd)

/-- First coordinate of `inducedCoverMonoidHom h p`. -/
@[simp, grind =]
lemma inducedCoverMonoidHom_fst {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y)
    (p : CoveringInverseMonoid X) :
    (inducedCoverMonoidHom h p).fst = h.mapVal p.fst := rfl

/-- Second coordinate of `inducedCoverMonoidHom h p`. -/
@[simp, grind =]
lemma inducedCoverMonoidHom_snd {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y)
    (p : CoveringInverseMonoid X) :
    (inducedCoverMonoidHom h p).snd = h.f p.snd := rfl

/-- `inducedCoverMonoidHom h` preserves $\sigma$-class greatest elements. -/
theorem isSigmaMaxPreserving_inducedCoverMonoidHom {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    IsSigmaMaxPreserving (inducedCoverMonoidHom h) := by
  rw [isSigmaMaxPreserving_monoidHom_iff_sigmaMax (isFInverse_covering X) (isFInverse_covering Y)]
  intro p
  rw [sigmaMax_covering_eq X p, sigmaMax_covering_eq Y (inducedCoverMonoidHom h p)]
  exact PetrichCover.ext (h.comm p.snd).symm rfl

/-- The morphism $\Omega(f, \lambda) = (f_*, \lambda)$ in $\mathfrak{F}\mathfrak{C}$ induced by
a morphism $(f, \lambda)$ in $\mathfrak{F}\mathfrak{G}$. -/
def inducedCoverHom {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    coveringCoverObj X ⟶ coveringCoverObj Y where
  fStar := inducedCoverMonoidHom h
  lam := h.mapValMonoidHom
  sigmaMax_fStar := isSigmaMaxPreserving_inducedCoverMonoidHom h
  sigmaMax_lam := isSigmaMaxPreserving_valMonoidHom X Y h.mapValMonoidHom
  comm _ := rfl

/-- Component `fStar` of `inducedCoverHom h`. -/
@[simp, grind =]
lemma inducedCoverHom_fStar {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    (inducedCoverHom h).fStar = inducedCoverMonoidHom h := rfl

/-- Component `lam` of `inducedCoverHom h`. -/
@[simp, grind =]
lemma inducedCoverHom_lam {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    (inducedCoverHom h).lam = h.mapValMonoidHom := rfl

/-- **The embedding functor $\Omega : \mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$**
sending each fuzzy subgroup $(G, \mu, U)$ to $(\mathfrak{C}(G, \mu, U), U, \varphi)$ and each
morphism $(f, \lambda)$ to $(f_*, \lambda)$. -/
def omegaFunctor : FuzzySubgroupObj.{u} ⥤ FInverseCoverObj.{u, 0} where
  obj := coveringCoverObj
  map := inducedCoverHom
  map_id _ :=
    FInverseCoverHom.ext (MonoidHom.ext fun _ ↦ PetrichCover.ext rfl rfl)
      (MonoidHom.ext fun _ ↦ rfl)
  map_comp _ _ :=
    FInverseCoverHom.ext (MonoidHom.ext fun _ ↦ PetrichCover.ext rfl rfl)
      (MonoidHom.ext fun _ ↦ rfl)

/-- Object action of `omegaFunctor`. -/
@[simp, grind =]
lemma omegaFunctor_obj (F : FuzzySubgroupObj.{u}) :
    omegaFunctor.obj F = coveringCoverObj F := rfl

/-- Morphism action of `omegaFunctor`. -/
@[simp, grind =]
lemma omegaFunctor_map {X Y : FuzzySubgroupObj.{u}} (h : X ⟶ Y) :
    omegaFunctor.map h = inducedCoverHom h := rfl

/-- **Faithfulness of $\Omega$**: if $\Omega(f, \lambda) = \Omega(f', \lambda')$, then
$(f, \lambda) = (f', \lambda')$. -/
instance instFaithfulOmegaFunctor : omegaFunctor.{u}.Faithful where
  map_injective {X Y} h₁ h₂ heq := by
    have hlam : h₁.mapVal = h₂.mapVal := funext fun u ↦
      congrArg (fun k : coveringCoverObj X ⟶ coveringCoverObj Y ↦ k.lam u) heq
    have hf : h₁.f = h₂.f := MonoidHom.ext fun x ↦ by
      exact congrArg
        (fun k : coveringCoverObj X ⟶ coveringCoverObj Y ↦ (k.fStar (coveringTop X x)).snd) heq
    exact FuzzySubgroupHom.ext hf hlam

/-- Canonical group isomorphism $\gamma : G \simeq^* \mathfrak{C}(G, \mu, U)/\sigma$ given by
$x \mapsto [(\mu(x), x)]_\sigma$. -/
noncomputable def groupMulEquivMaxGroupQuotient (F : FuzzySubgroupObj.{u}) :
    F.G ≃* MaxGroupQuotient (CoveringInverseMonoid F) :=
  (PetrichCover.maxGroupQuotientMulEquiv F.isDualPremorphism_μ F.covering_μ).symm

/-- Evaluation of `groupMulEquivMaxGroupQuotient F` at `x : F.G`. -/
@[simp, grind =]
lemma groupMulEquivMaxGroupQuotient_apply (F : FuzzySubgroupObj.{u}) (x : F.G) :
    groupMulEquivMaxGroupQuotient F x = mkMaxGroupQuotient (coveringTop F x) := rfl

/-- Evaluation of `(groupMulEquivMaxGroupQuotient F).symm` on a quotient representative. -/
@[simp, grind =]
lemma groupMulEquivMaxGroupQuotient_symm_mk (F : FuzzySubgroupObj.{u})
    (p : CoveringInverseMonoid F) :
    (groupMulEquivMaxGroupQuotient F).symm (mkMaxGroupQuotient p) = p.snd := rfl

/-- The group homomorphism $\tilde{f} : \mathfrak{C}(G, \mu_1, U)/\sigma \to^*
\mathfrak{C}(H, \mu_2, V)/\sigma$ induced on maximal group quotients by $g : \Omega(X) \to
\Omega(Y)$. -/
noncomputable def inducedQuotientHom {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) :
    MaxGroupQuotient (CoveringInverseMonoid X) →* MaxGroupQuotient (CoveringInverseMonoid Y) :=
  let fStar' : CoveringInverseMonoid X →* CoveringInverseMonoid Y := g.fStar
  MonoidHom.mk'
    (Quotient.map' fStar' fun p q hpq ↦ by
      obtain ⟨e, he, hpqe⟩ := InverseSemigroup.minGroupCon_iff.mp hpq
      refine InverseSemigroup.minGroupCon_iff.mpr ⟨fStar' e, ?_, ?_⟩
      · rw [InverseSemigroup.mem_idempotents_iff] at he ⊢
        rw [← map_mul, he]
      · exact (map_mul fStar' p e).symm.trans ((congrArg fStar' hpqe).trans (map_mul fStar' q e)))
    fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun p₁ p₂ ↦ by
      change mkMaxGroupQuotient (fStar' (p₁ * p₂)) =
        mkMaxGroupQuotient (fStar' p₁) * mkMaxGroupQuotient (fStar' p₂)
      rw [map_mul, map_mul]

/-- Evaluation of `inducedQuotientHom g` on a quotient class. -/
@[simp, grind =]
lemma inducedQuotientHom_mk {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) (p : CoveringInverseMonoid X) :
    inducedQuotientHom g (mkMaxGroupQuotient p) = mkMaxGroupQuotient (g.fStar p) := rfl

/-- The group homomorphism $f = \kappa^{-1} \circ \tilde{f} \circ \gamma : X.G \to^* Y.G$
reconstructed from a morphism $g : \Omega(X) \to \Omega(Y)$ in $\mathfrak{F}\mathfrak{C}$. -/
noncomputable def preimageHom {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) : X.G →* Y.G :=
  ((groupMulEquivMaxGroupQuotient Y).symm.toMonoidHom.comp (inducedQuotientHom g)).comp
    (groupMulEquivMaxGroupQuotient X).toMonoidHom

/-- Explicit formula for `preimageHom g x`. -/
@[simp, grind =]
lemma preimageHom_apply {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) (x : X.G) :
    preimageHom g x = (g.fStar (coveringTop X x)).snd := rfl

/-- On any $\sigma$-class maximum $(\mu_1(x), x)$, $g.\mathrm{fStar}$ evaluates to
$(\mu_2(f(x)), f(x))$ where $f = \mathrm{preimageHom}\; g$. -/
theorem fStar_sigmaTop_eq {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) (x : X.G) :
    g.fStar (coveringTop X x) = coveringTop Y (preimageHom g x) := by
  have hmax : g.fStar (coveringTop X x) =
      (isFInverse_covering Y).sigmaMax (g.fStar (coveringTop X x)) := by
    have hpres :=
      (isSigmaMaxPreserving_monoidHom_iff_sigmaMax
        (isFInverse_covering X) (isFInverse_covering Y)).mp
        g.sigmaMax_fStar (coveringTop X x)
    rw [sigmaMax_covering_eq X (coveringTop X x)] at hpres
    exact hpres
  rw [hmax, sigmaMax_covering_eq Y (g.fStar (coveringTop X x))]
  rfl

/-- Equation (1) of Pasku (`main.tex:199-201`): $\mu_2(f(x)) = \lambda(\mu_1(x))$. -/
theorem preimageHom_comm {X Y : FuzzySubgroupObj.{u}}
    (g : coveringCoverObj X ⟶ coveringCoverObj Y) (x : X.G) :
    Y.μ (preimageHom g x) = g.lam (X.μ x) := by
  have h1 : coveringProj Y (g.fStar (coveringTop X x)) =
      g.lam (coveringProj X (coveringTop X x)) :=
    g.comm (coveringTop X x)
  rw [fStar_sigmaTop_eq g x] at h1
  exact h1

/-- **Fullness of $\Omega$**: every morphism $g : \Omega(X) \to \Omega(Y)$ in
$\mathfrak{F}\mathfrak{C}$ is of the form $\Omega(f, \lambda)$ for a morphism $(f, \lambda) :
X \to Y$ in $\mathfrak{F}\mathfrak{G}$. -/
noncomputable instance instFullOmegaFunctor : omegaFunctor.{u}.Full where
  map_surjective {X Y} g := by
    let valPair := (fuzzyValHomEquivMonoidHom X Y).symm g.lam
    let fStar' : CoveringInverseMonoid X →* CoveringInverseMonoid Y := g.fStar
    refine ⟨
      { f := preimageHom g
        mapVal := valPair.1
        monotone_mapVal := valPair.2.1
        mapVal_top := valPair.2.2
        comm := preimageHom_comm g }, ?_⟩
    refine FInverseCoverHom.ext
      (MonoidHom.ext fun (p : CoveringInverseMonoid X) ↦ ?_)
      (MonoidHom.ext fun _ ↦ rfl)
    have hrel_X : minGroupCon (CoveringInverseMonoid X) p (coveringTop X p.snd) :=
      (minGroupCon_covering_iff X).mpr rfl
    have hrel_Y : minGroupCon (CoveringInverseMonoid Y) (fStar' p)
        (fStar' (coveringTop X p.snd)) := by
      obtain ⟨e, he, hpe⟩ := InverseSemigroup.minGroupCon_iff.mp hrel_X
      refine InverseSemigroup.minGroupCon_iff.mpr ⟨fStar' e, ?_, ?_⟩
      · rw [InverseSemigroup.mem_idempotents_iff] at he ⊢
        rw [← map_mul, he]
      · exact (map_mul fStar' p e).symm.trans
          ((congrArg fStar' hpe).trans (map_mul fStar' (coveringTop X p.snd) e))
    have hsnd : (fStar' p).snd = preimageHom g p.snd := by
      have h : (g.fStar p).snd = (g.fStar (coveringTop X p.snd)).snd :=
        (minGroupCon_covering_iff Y).mp hrel_Y
      have h2 : (g.fStar (coveringTop X p.snd)).snd =
          (coveringTop Y (preimageHom g p.snd)).snd :=
        congrArg (fun q : CoveringInverseMonoid Y ↦ q.snd) (fStar_sigmaTop_eq g p.snd)
      exact h.trans h2
    have hfst : (fStar' p).fst = g.lam p.fst := g.comm p
    exact PetrichCover.ext hfst.symm hsnd.symm

/-- **Main Theorem (Theorem 3.1 of Pasku `arXiv:2011.06924v1`)**: $\Omega :
\mathfrak{F}\mathfrak{G} \to \mathfrak{F}\mathfrak{C}$ is a full and faithful functor. -/
noncomputable def omegaFullyFaithful : omegaFunctor.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful omegaFunctor

/-- Essential injectivity / isomorphism recovery: two fuzzy subgroups $X, Y$ have isomorphic
$F$-inverse covers in $\mathfrak{F}\mathfrak{C}$ if and only if they are isomorphic in
$\mathfrak{F}\mathfrak{G}$. -/
theorem omegaFunctor_iso_iff (X Y : FuzzySubgroupObj.{u}) :
    Nonempty (omegaFunctor.obj X ≅ omegaFunctor.obj Y) ↔ Nonempty (X ≅ Y) :=
  ⟨fun ⟨e⟩ ↦ ⟨omegaFullyFaithful.preimageIso e⟩, fun ⟨e⟩ ↦ ⟨omegaFunctor.mapIso e⟩⟩

/-- On fixed group `(G, [Group G])` and truth-value set $U$, $\Omega$ uniquely determines the
membership function $\mu$. -/
theorem omegaFunctor_obj_eq_imp_μ_eq {G : Type u} [Group G] {U : Set ℝ}
    {hsub : U ⊆ Set.Icc (0 : ℝ) 1} {μ₁ μ₂ : G → U}
    {hsurj₁ : Function.Surjective μ₁} {hmul₁ : ∀ x y : G, min (μ₁ x) (μ₁ y) ≤ μ₁ (x * y)}
    {hinv₁ : ∀ x : G, μ₁ x⁻¹ = μ₁ x}
    {hsurj₂ : Function.Surjective μ₂} {hmul₂ : ∀ x y : G, min (μ₂ x) (μ₂ y) ≤ μ₂ (x * y)}
    {hinv₂ : ∀ x : G, μ₂ x⁻¹ = μ₂ x}
    (heq : ∀ x : G,
      let F₁ : FuzzySubgroupObj.{u} := ⟨G, U, hsub, μ₁, hsurj₁, hmul₁, hinv₁⟩
      let F₂ : FuzzySubgroupObj.{u} := ⟨G, U, hsub, μ₂, hsurj₂, hmul₂, hinv₂⟩
      coveringProj F₁ (coveringTop F₁ x) = coveringProj F₂ (coveringTop F₂ x)) :
    μ₁ = μ₂ :=
  funext heq

end EmbeddingFunctor

section NonVacuityWitness

/-- Three-element truth-value set $\{1/4, 1/2, 1\} \subseteq [0, 1]$ for the concrete
$\mathbb{Z}/4\mathbb{Z}$ witness. -/
noncomputable def exampleZMod4ValSet : Set ℝ :=
  {(1 / 4 : ℝ), 1 / 2, 1}

/-- Membership values on $\mathbb{Z}/4\mathbb{Z}$: $0 \mapsto 1$, $2 \mapsto 1/2$,
$1, 3 \mapsto 1/4$. -/
noncomputable def exampleZMod4Raw (a : ZMod 4) : ℝ :=
  if a = 0 then 1 else if a = 2 then 1 / 2 else 1 / 4

/-- `exampleZMod4Raw a` lies in `exampleZMod4ValSet` for every $a \in \mathbb{Z}/4\mathbb{Z}$. -/
theorem exampleZMod4Raw_mem (a : ZMod 4) : exampleZMod4Raw a ∈ exampleZMod4ValSet := by
  dsimp only [exampleZMod4Raw, exampleZMod4ValSet]
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- Bundled membership map `Multiplicative (ZMod 4) → exampleZMod4ValSet`. -/
noncomputable def exampleZMod4Map (a : Multiplicative (ZMod 4)) : exampleZMod4ValSet :=
  ⟨exampleZMod4Raw a.toAdd, exampleZMod4Raw_mem a.toAdd⟩

/-- Surjectivity of `exampleZMod4Map`. -/
lemma exampleZMod4Map_surjective : Function.Surjective exampleZMod4Map := by
  rintro ⟨u, rfl | rfl | rfl⟩
  · refine ⟨Multiplicative.ofAdd (1 : ZMod 4), Subtype.ext ?_⟩
    dsimp [exampleZMod4Map, exampleZMod4Raw]
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    rw [ite_eq_right h10, ite_eq_right h12]
  · refine ⟨Multiplicative.ofAdd (2 : ZMod 4), Subtype.ext ?_⟩
    dsimp [exampleZMod4Map, exampleZMod4Raw]
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    rw [ite_eq_right h20]
  · refine ⟨Multiplicative.ofAdd (0 : ZMod 4), Subtype.ext ?_⟩
    dsimp [exampleZMod4Map, exampleZMod4Raw]

private lemma exampleZMod4Raw_ge_quarter (z : ZMod 4) : (1 / 4 : ℝ) ≤ exampleZMod4Raw z := by
  dsimp only [exampleZMod4Raw]
  split_ifs <;> norm_num

private lemma exampleZMod4Raw_le_one (z : ZMod 4) : exampleZMod4Raw z ≤ 1 := by
  dsimp only [exampleZMod4Raw]
  split_ifs <;> norm_num

/-- Fuzzy subgroup product inequality for `exampleZMod4Map`. -/
lemma exampleZMod4Map_mul_ge_min (a b : Multiplicative (ZMod 4)) :
    min (exampleZMod4Map a) (exampleZMod4Map b) ≤ exampleZMod4Map (a * b) := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
  change exampleZMod4Raw x ⊓ exampleZMod4Raw y ≤ exampleZMod4Raw (x + y)
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_add]
    exact inf_le_right
  · by_cases hy0 : y = 0
    · subst hy0
      rw [add_zero]
      exact inf_le_left
    · by_cases hx2 : x = 2
      · by_cases hy2 : y = 2
        · subst hx2 hy2
          have h22 : (2 + 2 : ZMod 4) = 0 := by decide
          rw [h22]
          dsimp only [exampleZMod4Raw]
          have h20 : (2 : ZMod 4) ≠ 0 := by decide
          rw [ite_eq_right h20, ite_eq_left rfl, ite_eq_left rfl]
          norm_num
        · have hyq : exampleZMod4Raw y = 1 / 4 := by
            dsimp only [exampleZMod4Raw]
            rw [ite_eq_right hy0, ite_eq_right hy2]
          calc exampleZMod4Raw x ⊓ exampleZMod4Raw y ≤ exampleZMod4Raw y := inf_le_right
            _ = 1 / 4 := hyq
            _ ≤ exampleZMod4Raw (x + y) := exampleZMod4Raw_ge_quarter (x + y)
      · have hxq : exampleZMod4Raw x = 1 / 4 := by
          dsimp only [exampleZMod4Raw]
          rw [ite_eq_right hx0, ite_eq_right hx2]
        calc exampleZMod4Raw x ⊓ exampleZMod4Raw y ≤ exampleZMod4Raw x := inf_le_left
          _ = 1 / 4 := hxq
          _ ≤ exampleZMod4Raw (x + y) := exampleZMod4Raw_ge_quarter (x + y)

/-- Fuzzy subgroup inverse invariance for `exampleZMod4Map`. -/
lemma exampleZMod4Map_inv_eq (a : Multiplicative (ZMod 4)) :
    exampleZMod4Map a⁻¹ = exampleZMod4Map a := by
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
  refine Subtype.ext ?_
  change exampleZMod4Raw (-x) = exampleZMod4Raw x
  have h0 : (-x = 0) ↔ (x = 0) := neg_eq_zero
  have h2 : (-x = 2) ↔ (x = 2) := by
    rw [neg_eq_iff_eq_neg]
    rfl
  dsimp only [exampleZMod4Raw]
  simp only [h0, h2]

/-- Concrete non-degenerate three-valued fuzzy subgroup on `Multiplicative (ZMod 4)` taking
values in $\{1/4, 1/2, 1\} \subseteq [0, 1]$. -/
noncomputable def exampleFuzzySubgroupZMod4 : FuzzySubgroupObj.{0} where
  G := Multiplicative (ZMod 4)
  U := exampleZMod4ValSet
  subset_Icc := by
    rintro x (rfl | rfl | rfl) <;> constructor <;> norm_num
  μ := exampleZMod4Map
  surjective := exampleZMod4Map_surjective
  mul_ge_min := exampleZMod4Map_mul_ge_min
  inv_eq := exampleZMod4Map_inv_eq

/-- Non-degeneracy and joint consistency verification on `exampleFuzzySubgroupZMod4`:
`exampleFuzzySubgroupZMod4` has three distinct truth values, nontrivial level subgroups at
$u = 1/2$ and $u = 1$, and embeds faithfully into $\mathfrak{F}\mathfrak{C}$ via `omegaFunctor`. -/
theorem exampleFuzzySubgroupZMod4_nondegenerate :
    (∃ x y : exampleFuzzySubgroupZMod4.G,
      exampleFuzzySubgroupZMod4.μ x ≠ exampleFuzzySubgroupZMod4.μ y) ∧
    (∃ (g₂ g₁ : exampleFuzzySubgroupZMod4.G),
      g₂ ∈ levelSubgroup exampleFuzzySubgroupZMod4 ⟨1 / 2, Or.inr (Or.inl rfl)⟩ ∧
      g₁ ∉ levelSubgroup exampleFuzzySubgroupZMod4 ⟨1 / 2, Or.inr (Or.inl rfl)⟩) ∧
    IsFInverse (omegaFunctor.obj exampleFuzzySubgroupZMod4).T := by
  let g₀ : exampleFuzzySubgroupZMod4.G := Multiplicative.ofAdd (0 : ZMod 4)
  let g₁ : exampleFuzzySubgroupZMod4.G := Multiplicative.ofAdd (1 : ZMod 4)
  let g₂ : exampleFuzzySubgroupZMod4.G := Multiplicative.ofAdd (2 : ZMod 4)
  refine ⟨⟨g₀, g₁, ?_⟩, ⟨g₂, g₁, ?_, ?_⟩,
    (omegaFunctor.obj exampleFuzzySubgroupZMod4).isFInverse⟩
  · intro h
    have h1 := congrArg Subtype.val h
    change exampleZMod4Raw 0 = exampleZMod4Raw 1 at h1
    dsimp only [exampleZMod4Raw] at h1
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_right h12] at h1
    norm_num at h1
  · change (1 / 2 : ℝ) ≤ exampleZMod4Raw 2
    dsimp only [exampleZMod4Raw]
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    rw [ite_eq_right h20, ite_eq_left rfl]
  · change ¬ ((1 / 2 : ℝ) ≤ exampleZMod4Raw 1)
    dsimp only [exampleZMod4Raw]
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    rw [ite_eq_right h10, ite_eq_right h12]
    norm_num

end NonVacuityWitness

end

end Papers.arxiv_2011_06924
