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

public import PaperLib.GroupTheory.Semigroup.Stability
public import Papers.arxiv_2011_06924.Categories

/-!
# The $F$-Inverse Cover $\mathfrak{C}(G, \mu, U)$, Clifford Structure, and Level Subgroups

This module formalizes the first half of Section 3 of Elton Pasku, *On a connection between fuzzy
subgroups and $F$-inverse covers of inverse monoids* (`arXiv:2011.06924v1`):

1. **The covering inverse monoid $\mathfrak{C}(G, \mu, U)$ (`CoveringInverseMonoid`)**:
   defined as `PetrichCover F.μ` for any fuzzy subgroup object $F = (G, \mu, U)$, together with
   explicit characterizations of its idempotents $\{(u, 1)\}$, identity $(\mu(1), 1)$, natural
   partial order $(u, x) \le (v, y) \iff y = x \land u \le v$, minimum group congruence
   $\sigma$-classes with greatest elements $(\mu(x), x)$, and the surjective idempotent-separating
   projection $\varphi : \mathfrak{C}(G, \mu, U) \to^* U$ (`coveringCoverObj`).
2. **Clifford monoid structure (`isCliffordSemigroup_covering`)**: idempotents $(u, 1)$ of
   $\mathfrak{C}(G, \mu, U)$ are central, making $\mathfrak{C}(G, \mu, U)$ a Clifford inverse
   monoid in which Green's relations $\mathcal{H}$ and $\mathcal{R}$ coincide
   (`greenH_iff_greenR_of_isCliffordSemigroup`).
3. **$\mathcal{H}$-classes and Das's level subgroups (`levelSubgroup`,
   `maximalSubgroupMulEquivLevelSubgroup`)**: for every $u \in U$, the $\mathcal{H}$-class
   $H_{(u, 1)} = \{(u, h) \mid u \le \mu(h)\}$ is a maximal subgroup of $\mathfrak{C}(G, \mu, U)$
   isomorphic as a group via $(u, h) \mapsto h$ to the level subgroup
   $\mu_u = \{h \in G \mid u \le \mu(h)\} \le G$.

## Main declarations

- `CoveringInverseMonoid`, `instInverseMonoidCoveringInverseMonoid`.
- `coveringIdem`, `mem_idempotents_covering_iff`, `naturalLE_covering_iff`,
  `minGroupCon_covering_iff`, `isFInverse_covering`, `sigmaMax_covering_eq`,
  `coveringProj`, `coveringCoverObj`.
- `isCliffordSemigroup_covering`, `greenH_iff_greenR_of_isCliffordSemigroup`,
  `greenH_coveringIdem_iff`, `levelSubgroup`, `coveringIdemPoset`,
  `maximalSubgroupMulEquivLevelSubgroup`.

## Source correspondence

- `arXiv:2011.06924v1` (`main.tex`):
  - Section 3 (`main.tex:122-124`): `CoveringInverseMonoid`, `mem_idempotents_covering_iff`,
    `naturalLE_covering_iff`, `minGroupCon_covering_iff`, `isFInverse_covering`,
    `sigmaMax_covering_eq`, `coveringProj`, `coveringCoverObj`.
  - Section 3 (`main.tex:125-136`): `levelSubgroup`, `isCliffordSemigroup_covering`,
    `greenH_iff_greenR_of_isCliffordSemigroup`, `greenH_coveringIdem_iff`,
    `maximalSubgroupMulEquivLevelSubgroup`.
-/

namespace Papers.arxiv_2011_06924

open InverseSemigroup

universe u

@[expose] public section

section CoveringMonoid

/-- The $F$-inverse cover carrier $\mathfrak{C}(G, \mu, U) = \{(u, x) \in U \times G \mid
u \le \mu(x)\}$ associated with a fuzzy subgroup $F = (G, \mu, U)$. -/
def CoveringInverseMonoid (F : FuzzySubgroupObj.{u}) : Type u :=
  PetrichCover F.μ

/-- Definitional equality between `CoveringInverseMonoid F` and `PetrichCover F.μ`. -/
lemma coveringInverseMonoid_def (F : FuzzySubgroupObj.{u}) :
    CoveringInverseMonoid F = PetrichCover F.μ := rfl

/-- `InverseMonoid` structure on `CoveringInverseMonoid F`. -/
instance instInverseMonoidCoveringInverseMonoid (F : FuzzySubgroupObj.{u}) :
    InverseMonoid (CoveringInverseMonoid F) :=
  PetrichCover.inverseMonoid F.isDualPremorphism_μ F.covering_μ

/-- `CoveringInverseMonoid F` is inhabited by its multiplicative identity `(F.μ 1, 1)`. -/
instance instInhabitedCoveringInverseMonoid (F : FuzzySubgroupObj.{u}) :
    Inhabited (CoveringInverseMonoid F) := ⟨1⟩

/-- First coordinate of `1 : CoveringInverseMonoid F` is `F.μ 1`. -/
@[simp, grind =]
lemma covering_one_fst (F : FuzzySubgroupObj.{u}) :
    (1 : CoveringInverseMonoid F).fst = F.μ 1 := rfl

/-- Second coordinate of `1 : CoveringInverseMonoid F` is `1 : F.G`. -/
@[simp, grind =]
lemma covering_one_snd (F : FuzzySubgroupObj.{u}) :
    (1 : CoveringInverseMonoid F).snd = 1 := rfl

/-- First coordinate of a product in `CoveringInverseMonoid F` is `min a.fst b.fst`. -/
@[simp, grind =]
lemma covering_mul_fst {F : FuzzySubgroupObj.{u}} (a b : CoveringInverseMonoid F) :
    (a * b).fst = min a.fst b.fst := rfl

/-- Second coordinate of a product in `CoveringInverseMonoid F` is `a.snd * b.snd`. -/
@[simp, grind =]
lemma covering_mul_snd {F : FuzzySubgroupObj.{u}} (a b : CoveringInverseMonoid F) :
    (a * b).snd = a.snd * b.snd := rfl

/-- First coordinate of `star a` in `CoveringInverseMonoid F` is `a.fst`. -/
@[simp, grind =]
lemma covering_star_fst {F : FuzzySubgroupObj.{u}} (a : CoveringInverseMonoid F) :
    (star a).fst = a.fst := rfl

/-- Second coordinate of `star a` in `CoveringInverseMonoid F` is `a.snd⁻¹`. -/
@[simp, grind =]
lemma covering_star_snd {F : FuzzySubgroupObj.{u}} (a : CoveringInverseMonoid F) :
    (star a).snd = a.snd⁻¹ := rfl

/-- The idempotent $(u, 1) \in \mathfrak{C}(G, \mu, U)$ associated with $u \in U$. -/
def coveringIdem (F : FuzzySubgroupObj.{u}) (u : F.U) : CoveringInverseMonoid F where
  fst := u
  snd := 1
  le_map := F.naturalLE_val_iff.mpr (F.le_μ_one u)

/-- First coordinate of `coveringIdem F u`. -/
@[simp, grind =]
lemma coveringIdem_fst (F : FuzzySubgroupObj.{u}) (u : F.U) :
    (coveringIdem F u).fst = u := rfl

/-- Second coordinate of `coveringIdem F u`. -/
@[simp, grind =]
lemma coveringIdem_snd (F : FuzzySubgroupObj.{u}) (u : F.U) :
    (coveringIdem F u).snd = 1 := rfl

/-- `coveringIdem F u` is an idempotent in `CoveringInverseMonoid F`. -/
theorem coveringIdem_mem_idempotents (F : FuzzySubgroupObj.{u}) (u : F.U) :
    coveringIdem F u ∈ idempotents (CoveringInverseMonoid F) :=
  PetrichCover.ext (min_self u) (mul_one (1 : F.G))

/-- The $\sigma$-class maximum element $(\mu(x), x) \in \mathfrak{C}(G, \mu, U)$ for $x \in G$. -/
def coveringTop (F : FuzzySubgroupObj.{u}) (x : F.G) : CoveringInverseMonoid F where
  fst := F.μ x
  snd := x
  le_map := NaturalLE.refl (F.μ x)

/-- First coordinate of `coveringTop F x`. -/
@[simp, grind =]
lemma coveringTop_fst (F : FuzzySubgroupObj.{u}) (x : F.G) :
    (coveringTop F x).fst = F.μ x := rfl

/-- Second coordinate of `coveringTop F x`. -/
@[simp, grind =]
lemma coveringTop_snd (F : FuzzySubgroupObj.{u}) (x : F.G) :
    (coveringTop F x).snd = x := rfl

/-- Characterization of idempotents in `CoveringInverseMonoid F`: $(u, x)$ is idempotent iff
$x = 1$. -/
theorem mem_idempotents_covering_iff (F : FuzzySubgroupObj.{u}) {p : CoveringInverseMonoid F} :
    p ∈ idempotents (CoveringInverseMonoid F) ↔ p.snd = 1 :=
  (PetrichCover.mem_idempotents_iff F.isDualPremorphism_μ).trans
    (and_iff_right (F.mem_idempotents_val p.fst))

/-- Characterization of the natural partial order in `CoveringInverseMonoid F`:
$(u, x) \le (v, y) \iff y = x \land u \le v$. -/
theorem naturalLE_covering_iff (F : FuzzySubgroupObj.{u}) {p q : CoveringInverseMonoid F} :
    NaturalLE p q ↔ q.snd = p.snd ∧ p.fst ≤ q.fst :=
  (PetrichCover.naturalLE_iff F.isDualPremorphism_μ).trans
    (by rw [F.naturalLE_val_iff, eq_comm])

/-- Characterization of the minimum group congruence $\sigma$ on `CoveringInverseMonoid F`:
$(u, x) \mathrel{\sigma} (v, y) \iff x = y$. -/
theorem minGroupCon_covering_iff (F : FuzzySubgroupObj.{u}) {p q : CoveringInverseMonoid F} :
    minGroupCon (CoveringInverseMonoid F) p q ↔ p.snd = q.snd :=
  PetrichCover.minGroupCon_iff F.isDualPremorphism_μ

/-- `CoveringInverseMonoid F` is an $F$-inverse monoid. -/
theorem isFInverse_covering (F : FuzzySubgroupObj.{u}) :
    IsFInverse (CoveringInverseMonoid F) :=
  PetrichCover.isFInverse F.isDualPremorphism_μ

/-- The greatest element of the $\sigma$-class of $(u, x)$ in `CoveringInverseMonoid F` is
$(\mu(x), x)$. -/
theorem sigmaMax_covering_eq (F : FuzzySubgroupObj.{u}) (p : CoveringInverseMonoid F) :
    (isFInverse_covering F).sigmaMax p = ⟨F.μ p.snd, p.snd, NaturalLE.refl _⟩ :=
  PetrichCover.sigmaMax_eq F.isDualPremorphism_μ p

/-- First-coordinate projection $\varphi : \mathfrak{C}(G, \mu, U) \to^* U$, $(u, x) \mapsto u$. -/
def coveringProj (F : FuzzySubgroupObj.{u}) : CoveringInverseMonoid F →* F.U :=
  PetrichCover.projHom F.isDualPremorphism_μ F.covering_μ

/-- Evaluation of `coveringProj F`. -/
@[simp, grind =]
lemma coveringProj_apply (F : FuzzySubgroupObj.{u}) (p : CoveringInverseMonoid F) :
    coveringProj F p = p.fst := rfl

/-- The $F$-inverse cover object $(\mathfrak{C}(G, \mu, U), U, \varphi) \in
\mathfrak{F}\mathfrak{C}$ associated with $F = (G, \mu, U)$. -/
def coveringCoverObj (F : FuzzySubgroupObj.{u}) : FInverseCoverObj.{u, 0} where
  T := CoveringInverseMonoid F
  isFInverse := isFInverse_covering F
  M := F.U
  φ := coveringProj F
  surjective := PetrichCover.proj_surjective F.covering_μ
  idempotent_separating :=
    PetrichCover.proj_idempotentSeparating F.isDualPremorphism_μ

end CoveringMonoid

section CliffordAndLevelSubgroups

/-- $\mathfrak{C}(G, \mu, U)$ is a Clifford monoid: every idempotent $(u, 1)$ is central. -/
theorem isCliffordSemigroup_covering (F : FuzzySubgroupObj.{u}) :
    Semigroup.IsCliffordSemigroup (CoveringInverseMonoid F) := by
  intro e he p
  have hesnd : e.snd = 1 := (mem_idempotents_covering_iff F).mp he
  refine PetrichCover.ext (min_comm e.fst p.fst) ?_
  change e.snd * p.snd = p.snd * e.snd
  rw [hesnd, one_mul, mul_one]

/-- In any Clifford inverse semigroup, Green's relations $\mathcal{H}$ and $\mathcal{R}$
coincide. -/
theorem greenH_iff_greenR_of_isCliffordSemigroup {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenH a b ↔ Semigroup.GreenR a b := by
  have hRL : Semigroup.GreenR a b ↔ Semigroup.GreenL a b :=
    ((Semigroup.isCliffordSemigroup_tfae S).out 1 3 :
      Semigroup.IsCliffordSemigroup S ↔ ∀ x y : S, Semigroup.GreenR x y ↔ Semigroup.GreenL x y).mp
      hC a b
  exact ⟨fun hH ↦ hH.greenR, fun hR ↦ ⟨hRL.mp hR, hR⟩⟩

/-- In $\mathfrak{C}(G, \mu, U)$, an element $(v, h)$ lies in the $\mathcal{H}$-class of the
idempotent $(u, 1)$ if and only if $v = u$. -/
theorem greenH_coveringIdem_iff (F : FuzzySubgroupObj.{u}) (u : F.U)
    (p : CoveringInverseMonoid F) :
    Semigroup.GreenH p (coveringIdem F u) ↔ p.fst = u := by
  rw [greenH_iff_greenR_of_isCliffordSemigroup (isCliffordSemigroup_covering F),
    InverseSemigroup.greenR_iff_mul_star_eq]
  have hp : p * star p = coveringIdem F p.fst :=
    PetrichCover.ext (min_self p.fst) (mul_inv_cancel p.snd)
  have hu : coveringIdem F u * star (coveringIdem F u) = coveringIdem F u :=
    PetrichCover.ext (min_self u) (mul_inv_cancel (1 : F.G))
  rw [hp, hu]
  exact ⟨fun h ↦ congrArg PetrichCover.fst h, fun h ↦ by rw [h]⟩

/-- The *level subgroup* $\mu_u = \{h \in G \mid u \le \mu(h)\} \le G$ associated with
$u \in U$ (Das 1981, Theorem 2.1). -/
def levelSubgroup (F : FuzzySubgroupObj.{u}) (u : F.U) : Subgroup F.G where
  carrier := {h : F.G | u ≤ F.μ h}
  mul_mem' {a b} ha hb := (le_min ha hb).trans (F.mul_ge_min a b)
  one_mem' := F.le_μ_one u
  inv_mem' {a} ha := by
    change u ≤ F.μ a⁻¹
    rwa [F.inv_eq a]

/-- Membership criterion for `levelSubgroup F u`. -/
@[simp, grind =]
lemma mem_levelSubgroup_iff (F : FuzzySubgroupObj.{u}) (u : F.U) (h : F.G) :
    h ∈ levelSubgroup F u ↔ u ≤ F.μ h := Iff.rfl

/-- The idempotent $(u, 1)$ bundled in `Semigroup.IdempotentPoset (CoveringInverseMonoid F)`. -/
def coveringIdemPoset (F : FuzzySubgroupObj.{u}) (u : F.U) :
    Semigroup.IdempotentPoset (CoveringInverseMonoid F) :=
  ⟨coveringIdem F u, coveringIdem_mem_idempotents F u⟩

/-- First coordinate of any element in the maximal subgroup at `(u, 1)` equals `u`. -/
theorem maximalSubgroup_coe_fst (F : FuzzySubgroupObj.{u}) (u : F.U)
    (x : MaximalSubgroup (coveringIdemPoset F u)) :
    (x : CoveringInverseMonoid F).fst = u := by
  have h := congrArg PetrichCover.fst (MaximalSubgroup.mul_star_coe x)
  simpa only [covering_mul_fst, covering_star_fst, min_self,
    coveringIdemPoset, coveringIdem_fst] using h

/-- Group isomorphism $(u, h) \mapsto h$ between the $\mathcal{H}$-class $H_{(u, 1)}$
(`MaximalSubgroup`) in $\mathfrak{C}(G, \mu, U)$ and the level subgroup $\mu_u \le G$. -/
def maximalSubgroupMulEquivLevelSubgroup (F : FuzzySubgroupObj.{u}) (u : F.U) :
    MaximalSubgroup (coveringIdemPoset F u) ≃* levelSubgroup F u where
  toFun x :=
    ⟨(x : CoveringInverseMonoid F).snd, by
      have hle : (x : CoveringInverseMonoid F).fst ≤ F.μ (x : CoveringInverseMonoid F).snd :=
        F.naturalLE_val_iff.mp (x : CoveringInverseMonoid F).le_map
      rwa [maximalSubgroup_coe_fst F u x] at hle⟩
  invFun g :=
    ⟨⟨u, g.val, F.naturalLE_val_iff.mpr g.prop⟩, (greenH_coveringIdem_iff F u _).mpr rfl⟩
  left_inv x :=
    MaximalSubgroup.ext
      (PetrichCover.ext (maximalSubgroup_coe_fst F u x).symm rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `maximalSubgroupMulEquivLevelSubgroup`. -/
lemma maximalSubgroupMulEquivLevelSubgroup_apply (F : FuzzySubgroupObj.{u}) (u : F.U)
    (x : MaximalSubgroup (coveringIdemPoset F u)) :
    ((maximalSubgroupMulEquivLevelSubgroup F u x : levelSubgroup F u) : F.G) =
      (x : CoveringInverseMonoid F).snd := rfl

/-- Evaluation of `(maximalSubgroupMulEquivLevelSubgroup F u).symm`. -/
lemma maximalSubgroupMulEquivLevelSubgroup_symm_apply (F : FuzzySubgroupObj.{u}) (u : F.U)
    (g : levelSubgroup F u) :
    (((maximalSubgroupMulEquivLevelSubgroup F u).symm g :
      MaximalSubgroup (coveringIdemPoset F u)) : CoveringInverseMonoid F) =
      ⟨u, g.val, F.naturalLE_val_iff.mpr g.prop⟩ :=
  MaximalSubgroup.coe_mk _ ((greenH_coveringIdem_iff F u _).mpr rfl)

end CliffordAndLevelSubgroups

end

end Papers.arxiv_2011_06924
