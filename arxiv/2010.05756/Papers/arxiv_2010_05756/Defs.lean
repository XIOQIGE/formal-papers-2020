module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sneha K K, "Generalized groups
   and module groupoids", arXiv:2010.05756 (v1), https://arxiv.org/abs/2010.05756. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GeneralizedGroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.CategoryTheory.Groupoid

/-!
# Core Definitions for Generalized Rings, Modules, and Module Groupoids

This module defines additive generalized groups (bridging directly to `IsGeneralizedGroup` on
`Multiplicative M`), generalized rings, generalized modules over a ring with unity, generalized
module homomorphisms, generalized submodules, generalized group groupoids, and generalized module
groupoids, together with their basic `@[simp]` and `@[ext]` APIs.

## Main declarations

- `Papers.arxiv_2010_05756.IsAddGeneralizedGroup`,
  `Papers.arxiv_2010_05756.AddGeneralizedGroup.localId`,
  `Papers.arxiv_2010_05756.AddGeneralizedGroup.neg`,
  `Papers.arxiv_2010_05756.AddGeneralizedGroup.IsNormal`,
  `Papers.arxiv_2010_05756.AddGeneralizedGroup.IsSubgroup`:
  additive generalized groups via `IsGeneralizedGroup (Multiplicative M)` (Definitions 4–6).
- `Papers.arxiv_2010_05756.GeneralizedRing`: generalized rings (Definition 9).
- `Papers.arxiv_2010_05756.GeneralizedModule`: left generalized $R$-modules (Definition 10).
- `Papers.arxiv_2010_05756.GenModuleHom`: generalized $R$-module homomorphisms (Definition 11).
- `Papers.arxiv_2010_05756.IsGenSubmodule`, `Papers.arxiv_2010_05756.GenSubmodule`:
  unbundled and bundled generalized submodules (Definition 12).
- `Papers.arxiv_2010_05756.GrpdArrow`, `Papers.arxiv_2010_05756.GeneralizedGroupGroupoid`:
  generalized group groupoids (Definition 8).
- `Papers.arxiv_2010_05756.GeneralizedModuleGroupoid`,
  `Papers.arxiv_2010_05756.GenModuleGroupoidHom`: generalized module groupoids over $R$ and
  their homomorphisms (Definitions 13–14).

## Source correspondence

- `main.tex` (arXiv:2010.05756v1):
  - Section 2.1: Definition 8 (generalized group groupoid, lines 266–295).
  - Section 2.2: Definition 9 (generalized ring, lines 397–407).
  - Section 3: Definition 10 (generalized $R$-module, lines 417–433), Definition 11 (generalized
    module homomorphism, lines 547–552), Definition 12 (generalized submodule, lines 554–560),
    Definition 13 (generalized module groupoid, lines 662–676), and Definition 14 (homomorphism
    of generalized module groupoids, lines 702–707).
-/

@[expose] public section

namespace Papers.arxiv_2010_05756

open CategoryTheory PaperLib

/-! ### Additive Generalized Groups -/

/-- An **additive generalized group** is an additive semigroup `M` whose multiplicative wrapper
`Multiplicative M` is a generalized group in the sense of Molaei. -/
class IsAddGeneralizedGroup (M : Type*) [AddSemigroup M] : Prop where
  /-- The underlying multiplicative wrapper `Multiplicative M` is a generalized group. -/
  toIsGeneralizedGroup : IsGeneralizedGroup (Multiplicative M)

attribute [instance] IsAddGeneralizedGroup.toIsGeneralizedGroup

/-- Construct an `IsAddGeneralizedGroup M` instance from `IsGeneralizedGroup (Multiplicative M)`. -/
theorem IsAddGeneralizedGroup.ofMultiplicative {M : Type*} [AddSemigroup M]
    (h : IsGeneralizedGroup (Multiplicative M)) : IsAddGeneralizedGroup M :=
  ⟨h⟩

namespace AddGeneralizedGroup

section Basic

variable {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M]

/-- The unique two-sided additive local identity $e(m) \in M$ of $m \in M$. -/
noncomputable def localId (m : M) : M :=
  Multiplicative.toAdd (GeneralizedGroup.localId (Multiplicative.ofAdd m))

lemma localId_def (m : M) :
    localId m = Multiplicative.toAdd (GeneralizedGroup.localId (Multiplicative.ofAdd m)) :=
  rfl

/-- The unique two-sided additive local inverse $-m \in M$ of $m \in M$ relative to `localId m`. -/
noncomputable def neg (m : M) : M :=
  Multiplicative.toAdd (GeneralizedGroup.inv (Multiplicative.ofAdd m))

lemma neg_def (m : M) :
    neg m = Multiplicative.toAdd (GeneralizedGroup.inv (Multiplicative.ofAdd m)) :=
  rfl

/-- Right additive local identity law $m + e(m) = m$. -/
@[simp, grind =]
theorem add_localId (m : M) : m + localId m = m :=
  GeneralizedGroup.mul_localId (Multiplicative.ofAdd m)

/-- Left additive local identity law $e(m) + m = m$. -/
@[simp, grind =]
theorem localId_add (m : M) : localId m + m = m :=
  GeneralizedGroup.localId_mul (Multiplicative.ofAdd m)

/-- Uniqueness of the additive local identity. -/
theorem localId_unique {m e : M} (hme : m + e = m) (hem : e + m = m) : e = localId m :=
  GeneralizedGroup.localId_unique (G := Multiplicative M) hme hem

/-- Characterization of `localId m`. -/
theorem localId_eq_iff {m e : M} : localId m = e ↔ m + e = m ∧ e + m = m :=
  GeneralizedGroup.localId_eq_iff (G := Multiplicative M)

/-- Every additive local identity is idempotent: $e(m) + e(m) = e(m)$. -/
@[simp, grind =]
theorem localId_add_localId (m : M) : localId m + localId m = localId m :=
  GeneralizedGroup.localId_mul_localId (Multiplicative.ofAdd m)

/-- Taking the additive local identity is idempotent: $e(e(m)) = e(m)$. -/
@[simp, grind =]
theorem localId_localId (m : M) : localId (localId m) = localId m :=
  GeneralizedGroup.localId_localId (Multiplicative.ofAdd m)

/-- Right additive local inverse law $m + (-m) = e(m)$. -/
@[simp, grind =]
theorem add_neg (m : M) : m + neg m = localId m :=
  GeneralizedGroup.mul_inv (Multiplicative.ofAdd m)

/-- Left additive local inverse law $(-m) + m = e(m)$. -/
@[simp, grind =]
theorem neg_add (m : M) : neg m + m = localId m :=
  GeneralizedGroup.inv_mul (Multiplicative.ofAdd m)

/-- Uniqueness of the additive local inverse. -/
theorem neg_unique {m n : M} (hmn : m + n = localId m) (hnm : n + m = localId m) : n = neg m :=
  GeneralizedGroup.inv_unique (G := Multiplicative M) hmn hnm

/-- Characterization of `neg m`. -/
theorem neg_eq_iff {m n : M} : neg m = n ↔ m + n = localId m ∧ n + m = localId m :=
  GeneralizedGroup.inv_eq_iff (G := Multiplicative M)

/-- An element and its additive local inverse share the same local identity. -/
@[simp, grind =]
theorem localId_neg (m : M) : localId (neg m) = localId m :=
  GeneralizedGroup.localId_inv (Multiplicative.ofAdd m)

/-- The additive local inverse of a local identity is itself. -/
@[simp, grind =]
theorem neg_localId (m : M) : neg (localId m) = localId m :=
  GeneralizedGroup.inv_localId (Multiplicative.ofAdd m)

/-- Additive local inversion is involutive: $-(-m) = m$. -/
@[simp, grind =]
theorem neg_neg (m : M) : neg (neg m) = m :=
  GeneralizedGroup.inv_inv (Multiplicative.ofAdd m)

end Basic

/-- An additive generalized group $M$ is **normal** if $e(m + n) = e(m) + e(n)$ for all
$m, n \in M$. -/
def IsNormal (M : Type*) [AddSemigroup M] [IsAddGeneralizedGroup M] : Prop :=
  ∀ m n : M, localId (m + n) = localId m + localId n

lemma isNormal_def (M : Type*) [AddSemigroup M] [IsAddGeneralizedGroup M] :
    IsNormal M = ∀ m n : M, localId (m + n) = localId m + localId n :=
  rfl

theorem isNormal_iff {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M] :
    IsNormal M ↔ ∀ m n : M, localId (m + n) = localId m + localId n :=
  Iff.rfl

section Subgroups

variable {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M]

/-- A subset $H \subseteq M$ of an additive generalized group is an **additive generalized
subgroup** if $H$ is nonempty and closed under $(a, b) \mapsto a + (-b)$. -/
def IsSubgroup (H : Set M) : Prop :=
  H.Nonempty ∧ ∀ ⦃a b : M⦄, a ∈ H → b ∈ H → a + neg b ∈ H

lemma isSubgroup_def (H : Set M) :
    IsSubgroup H = (H.Nonempty ∧ ∀ ⦃a b : M⦄, a ∈ H → b ∈ H → a + neg b ∈ H) :=
  rfl

theorem isSubgroup_iff {H : Set M} :
    IsSubgroup H ↔ H.Nonempty ∧ ∀ ⦃a b : M⦄, a ∈ H → b ∈ H → a + neg b ∈ H :=
  Iff.rfl

theorem IsSubgroup.nonempty {H : Set M} (hH : IsSubgroup H) : H.Nonempty :=
  hH.1

theorem IsSubgroup.add_neg_mem {H : Set M} (hH : IsSubgroup H) {a b : M}
    (ha : a ∈ H) (hb : b ∈ H) : a + neg b ∈ H :=
  hH.2 ha hb

theorem IsSubgroup.localId_mem {H : Set M} (hH : IsSubgroup H) {a : M} (ha : a ∈ H) :
    localId a ∈ H :=
  add_neg a ▸ hH.add_neg_mem ha ha

theorem IsSubgroup.neg_mem {H : Set M} (hH : IsSubgroup H) {a : M} (ha : a ∈ H) :
    neg a ∈ H := by
  have he : localId a ∈ H := hH.localId_mem ha
  have hmem : localId a + neg a ∈ H := hH.add_neg_mem he ha
  rwa [← localId_neg a, localId_add] at hmem

theorem IsSubgroup.add_mem {H : Set M} (hH : IsSubgroup H) {a b : M}
    (ha : a ∈ H) (hb : b ∈ H) : a + b ∈ H :=
  neg_neg b ▸ hH.add_neg_mem ha (hH.neg_mem hb)

/-- Every `AddGroup` is an additive generalized group with `localId m = 0` and `neg m = -m`. -/
instance instIsAddGeneralizedGroupOfAddGroup {G : Type*} [AddGroup G] :
    IsAddGeneralizedGroup G where
  toIsGeneralizedGroup :=
    { nonempty' := ⟨Multiplicative.ofAdd 0⟩
      existsUnique_id := fun a ↦
        ⟨1, ⟨mul_one a, one_mul a⟩, fun e ⟨hae, _⟩ ↦ by
          have h : Multiplicative.toAdd a + Multiplicative.toAdd e = Multiplicative.toAdd a := hae
          exact Multiplicative.toAdd.injective
            (add_left_cancel (h.trans (add_zero (Multiplicative.toAdd a)).symm))⟩
      exists_inv := fun a ↦
        ⟨Multiplicative.ofAdd (-Multiplicative.toAdd a), 1, ⟨mul_one a, one_mul a⟩,
          show Multiplicative.toAdd a + -Multiplicative.toAdd a = 0 from add_neg_cancel _,
          show -Multiplicative.toAdd a + Multiplicative.toAdd a = 0 from neg_add_cancel _⟩ }

@[simp, grind =]
theorem localId_eq_zero {G : Type*} [AddGroup G] (a : G) : localId a = 0 :=
  (localId_unique (add_zero a) (zero_add a)).symm

@[simp, grind =]
theorem neg_eq_neg {G : Type*} [AddGroup G] (a : G) : neg a = -a :=
  (neg_unique (by simp) (by simp)).symm

end Subgroups

end AddGeneralizedGroup

/-! ### Generalized Rings -/

/-- A **generalized ring** (in the sense of Molaei) is an additive generalized group `(R, +)`
equipped with an associative multiplication distributing on both sides over `+`. -/
class GeneralizedRing (R : Type*) extends AddSemigroup R, Semigroup R, Distrib R where
  /-- The additive structure `(R, +)` is a generalized group. -/
  isAddGeneralizedGroup : IsAddGeneralizedGroup R

attribute [instance] GeneralizedRing.isAddGeneralizedGroup

namespace GeneralizedRing

variable {R : Type*} [GeneralizedRing R]

/-- In a generalized ring, $e(a \cdot b) = a \cdot e(b)$. -/
theorem localId_mul_right (a b : R) :
    AddGeneralizedGroup.localId (a * b) = a * AddGeneralizedGroup.localId b := by
  refine (AddGeneralizedGroup.localId_unique ?_ ?_).symm
  · rw [← left_distrib, AddGeneralizedGroup.add_localId]
  · rw [← left_distrib, AddGeneralizedGroup.localId_add]

/-- In a generalized ring, $e(a \cdot b) = e(a) \cdot b$. -/
theorem localId_mul_left (a b : R) :
    AddGeneralizedGroup.localId (a * b) = AddGeneralizedGroup.localId a * b := by
  refine (AddGeneralizedGroup.localId_unique ?_ ?_).symm
  · rw [← right_distrib, AddGeneralizedGroup.add_localId]
  · rw [← right_distrib, AddGeneralizedGroup.localId_add]

/-- In a generalized ring, $e(a \cdot b) = e(a) \cdot e(b)$ for all $a, b \in R$. -/
@[simp, grind =]
theorem localId_mul (a b : R) :
    AddGeneralizedGroup.localId (a * b) =
      AddGeneralizedGroup.localId a * AddGeneralizedGroup.localId b := by
  calc
    AddGeneralizedGroup.localId (a * b) =
        AddGeneralizedGroup.localId (AddGeneralizedGroup.localId (a * b)) :=
      (AddGeneralizedGroup.localId_localId (a * b)).symm
    _ = AddGeneralizedGroup.localId (AddGeneralizedGroup.localId a * b) := by
      rw [localId_mul_left]
    _ = AddGeneralizedGroup.localId a * AddGeneralizedGroup.localId b :=
      localId_mul_right (AddGeneralizedGroup.localId a) b

end GeneralizedRing

/-! ### Generalized Modules, Homomorphisms, and Submodules -/

/-- A (left) **generalized $R$-module** over a ring $R$ with unity is an additive generalized
group `M` equipped with a scalar action `R × M → M` satisfying the left module axioms together
with $r \cdot e(m) = e(m)$ for all $r \in R$ and $m \in M$. -/
class GeneralizedModule (R : Type*) [Ring R] (M : Type*) [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] : Prop where
  /-- Right distributivity over ring addition: $(r + s) \cdot m = r \cdot m + s \cdot m$. -/
  add_smul : ∀ (r s : R) (m : M), (r + s) • m = r • m + s • m
  /-- Left distributivity over generalized addition: $r \cdot (m + n) = r \cdot m + r \cdot n$. -/
  smul_add : ∀ (r : R) (m n : M), r • (m + n) = r • m + r • n
  /-- Associativity of scalar multiplication: $r \cdot (s \cdot m) = (r \cdot s) \cdot m$. -/
  mul_smul : ∀ (r s : R) (m : M), r • (s • m) = (r * s) • m
  /-- Compatibility with local identities: $r \cdot e(m) = e(m)$. -/
  smul_localId : ∀ (r : R) (m : M),
    r • AddGeneralizedGroup.localId m = AddGeneralizedGroup.localId m
  /-- Unitality: $1 \cdot m = m$. -/
  one_smul : ∀ (m : M), (1 : R) • m = m

namespace GeneralizedModule

variable {R : Type*} [Ring R] {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M]
  [SMul R M] [GeneralizedModule R M]

@[simp, grind =]
theorem add_smul' (r s : R) (m : M) : (r + s) • m = r • m + s • m :=
  GeneralizedModule.add_smul r s m

@[simp, grind =]
theorem smul_add' (r : R) (m n : M) : r • (m + n) = r • m + r • n :=
  GeneralizedModule.smul_add r m n

@[simp, grind =]
theorem mul_smul' (r s : R) (m : M) : r • (s • m) = (r * s) • m :=
  GeneralizedModule.mul_smul r s m

@[simp, grind =]
theorem smul_localId' (r : R) (m : M) :
    r • AddGeneralizedGroup.localId m = AddGeneralizedGroup.localId m :=
  GeneralizedModule.smul_localId r m

@[simp, grind =]
theorem one_smul' (m : M) : (1 : R) • m = m :=
  GeneralizedModule.one_smul m

end GeneralizedModule

/-- A **generalized $R$-module homomorphism** $f : M \to N$ is a map preserving generalized
addition and scalar multiplication by $R$. -/
@[ext]
structure GenModuleHom (R : Type*) [Ring R] (M : Type*) [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] (N : Type*) [AddSemigroup N]
    [IsAddGeneralizedGroup N] [SMul R N] where
  /-- The underlying function $M \to N$. -/
  toFun : M → N
  /-- Preservation of generalized addition: $f(m + n) = f(m) + f(n)$. -/
  map_add' : ∀ m n : M, toFun (m + n) = toFun m + toFun n
  /-- Preservation of scalar multiplication: $f(r \cdot m) = r \cdot f(m)$. -/
  map_smul' : ∀ (r : R) (m : M), toFun (r • m) = r • toFun m

namespace GenModuleHom

section Basic

variable {R : Type*} [Ring R]
  {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M]
  {N : Type*} [AddSemigroup N] [IsAddGeneralizedGroup N] [SMul R N]
  {P : Type*} [AddSemigroup P] [IsAddGeneralizedGroup P] [SMul R P]

instance instFunLike : FunLike (GenModuleHom R M N) M N where
  coe := GenModuleHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
theorem coe_mk (toFun : M → N) (map_add' : ∀ m n : M, toFun (m + n) = toFun m + toFun n)
    (map_smul' : ∀ (r : R) (m : M), toFun (r • m) = r • toFun m) :
    ((⟨toFun, map_add', map_smul'⟩ : GenModuleHom R M N) : M → N) = toFun :=
  rfl

@[simp, grind =]
theorem map_add (f : GenModuleHom R M N) (m n : M) : f (m + n) = f m + f n :=
  f.map_add' m n

@[simp, grind =]
theorem map_smul (f : GenModuleHom R M N) (r : R) (m : M) : f (r • m) = r • f m :=
  f.map_smul' r m

/-- Every generalized $R$-module homomorphism preserves local identities: $f(e(m)) = e(f(m))$. -/
@[simp, grind =]
theorem map_localId (f : GenModuleHom R M N) (m : M) :
    f (AddGeneralizedGroup.localId m) = AddGeneralizedGroup.localId (f m) := by
  refine AddGeneralizedGroup.localId_unique ?_ ?_
  · rw [← f.map_add, AddGeneralizedGroup.add_localId]
  · rw [← f.map_add, AddGeneralizedGroup.localId_add]

/-- Every generalized $R$-module homomorphism preserves local inverses: $f(-m) = -f(m)$. -/
@[simp, grind =]
theorem map_neg (f : GenModuleHom R M N) (m : M) :
    f (AddGeneralizedGroup.neg m) = AddGeneralizedGroup.neg (f m) := by
  refine AddGeneralizedGroup.neg_unique ?_ ?_
  · rw [← f.map_add, AddGeneralizedGroup.add_neg, f.map_localId]
  · rw [← f.map_add, AddGeneralizedGroup.neg_add, f.map_localId]

end Basic

/-- The identity homomorphism on a generalized $R$-module. -/
def id (R : Type*) [Ring R] (M : Type*) [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M] :
    GenModuleHom R M M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem id_apply {R : Type*} [Ring R] {M : Type*} [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] (m : M) : id R M m = m :=
  rfl

/-- Composition of generalized $R$-module homomorphisms (`f` followed by `g`). -/
def comp {R : Type*} [Ring R]
    {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M]
    {N : Type*} [AddSemigroup N] [IsAddGeneralizedGroup N] [SMul R N]
    {P : Type*} [AddSemigroup P] [IsAddGeneralizedGroup P] [SMul R P]
    (g : GenModuleHom R N P) (f : GenModuleHom R M N) : GenModuleHom R M P where
  toFun m := g (f m)
  map_add' m n := by rw [f.map_add, g.map_add]
  map_smul' r m := by rw [f.map_smul r m, g.map_smul r (f m)]

@[simp, grind =]
theorem comp_apply {R : Type*} [Ring R]
    {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M]
    {N : Type*} [AddSemigroup N] [IsAddGeneralizedGroup N] [SMul R N]
    {P : Type*} [AddSemigroup P] [IsAddGeneralizedGroup P] [SMul R P]
    (g : GenModuleHom R N P) (f : GenModuleHom R M N) (m : M) :
    g.comp f m = g (f m) :=
  rfl

end GenModuleHom

/-- Unbundled **generalized submodule** predicate: a subset $N \subseteq M$ of a generalized
$R$-module is a generalized submodule if it is an additive generalized subgroup of $M$ closed
under scalar multiplication by $R$. -/
def IsGenSubmodule (R : Type*) {M : Type*} [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] (N : Set M) : Prop :=
  AddGeneralizedGroup.IsSubgroup N ∧ ∀ (r : R) ⦃m : M⦄, m ∈ N → r • m ∈ N

lemma isGenSubmodule_def (R : Type*) {M : Type*} [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] (N : Set M) :
    IsGenSubmodule R N =
      (AddGeneralizedGroup.IsSubgroup N ∧ ∀ (r : R) ⦃m : M⦄, m ∈ N → r • m ∈ N) :=
  rfl

theorem isGenSubmodule_iff {R : Type*} {M : Type*} [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] {N : Set M} :
    IsGenSubmodule R N ↔
      AddGeneralizedGroup.IsSubgroup N ∧ ∀ (r : R) ⦃m : M⦄, m ∈ N → r • m ∈ N :=
  Iff.rfl

/-- Bundled **generalized submodule** of a generalized $R$-module $M$. -/
@[ext]
structure GenSubmodule (R : Type*) [Ring R] (M : Type*) [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] where
  /-- The underlying subset of $M$. -/
  carrier : Set M
  /-- The carrier is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- Closure under $(a, b) \mapsto a + (-b)$. -/
  add_neg_mem' : ∀ ⦃a b : M⦄, a ∈ carrier → b ∈ carrier → a + AddGeneralizedGroup.neg b ∈ carrier
  /-- Closure under scalar multiplication by $R$. -/
  smul_mem' : ∀ (r : R) ⦃m : M⦄, m ∈ carrier → r • m ∈ carrier

namespace GenSubmodule

section Basic

variable {R : Type*} [Ring R] {M : Type*} [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M]

instance instSetLike : SetLike (GenSubmodule R M) M where
  coe := GenSubmodule.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[simp, grind =]
theorem mem_carrier {N : GenSubmodule R M} {x : M} : x ∈ N.carrier ↔ x ∈ N :=
  Iff.rfl

@[simp, grind =]
theorem mem_mk {s : Set M} {hne : s.Nonempty}
    {hadd : ∀ ⦃a b : M⦄, a ∈ s → b ∈ s → a + AddGeneralizedGroup.neg b ∈ s}
    {hsmul : ∀ (r : R) ⦃m : M⦄, m ∈ s → r • m ∈ s} {x : M} :
    x ∈ (⟨s, hne, hadd, hsmul⟩ : GenSubmodule R M) ↔ x ∈ s :=
  Iff.rfl

@[simp, grind =]
theorem coe_set_mk {s : Set M} {hne : s.Nonempty}
    {hadd : ∀ ⦃a b : M⦄, a ∈ s → b ∈ s → a + AddGeneralizedGroup.neg b ∈ s}
    {hsmul : ∀ (r : R) ⦃m : M⦄, m ∈ s → r • m ∈ s} :
    ((⟨s, hne, hadd, hsmul⟩ : GenSubmodule R M) : Set M) = s :=
  rfl

/-- Construct a bundled `GenSubmodule R M` from an unbundled `IsGenSubmodule R s` proof. -/
def ofIsGenSubmodule {s : Set M} (hs : IsGenSubmodule R s) : GenSubmodule R M :=
  ⟨s, hs.1.1, hs.1.2, hs.2⟩

@[simp, grind =]
theorem coe_ofIsGenSubmodule {s : Set M} (hs : IsGenSubmodule R s) :
    (ofIsGenSubmodule hs : Set M) = s :=
  rfl

theorem isGenSubmodule (N : GenSubmodule R M) : IsGenSubmodule R (N : Set M) :=
  ⟨⟨N.nonempty', N.add_neg_mem'⟩, N.smul_mem'⟩

end Basic

/-- Every generalized $R$-module $M$ contains itself (`Set.univ`) as a generalized submodule. -/
def top (R : Type*) [Ring R] (M : Type*) [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M] :
    GenSubmodule R M where
  carrier := Set.univ
  nonempty' :=
    let ⟨m⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative M)
    ⟨Multiplicative.toAdd m, Set.mem_univ _⟩
  add_neg_mem' _ _ _ _ := Set.mem_univ _
  smul_mem' _ _ _ := Set.mem_univ _

@[simp, grind =]
theorem coe_top {R : Type*} [Ring R] {M : Type*} [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] : (top R M : Set M) = Set.univ :=
  rfl

end GenSubmodule

/-! ### Total Arrow Type of a Groupoid and Generalized Group / Module Groupoids -/

/-- The total morphism type
$\mathrm{Mor}(\mathcal{G}) = \Sigma (p : V \times V), (p.1 \longrightarrow p.2)$
of a category or groupoid `V`. -/
abbrev GrpdArrow (V : Type*) [CategoryStruct V] : Type _ :=
  Σ p : V × V, (p.1 ⟶ p.2)

namespace GrpdArrow

variable {V : Type*} [CategoryStruct V]

/-- Construct an arrow in `GrpdArrow V` from source `a`, target `b`, and morphism `f : a ⟶ b`. -/
def mk {a b : V} (f : a ⟶ b) : GrpdArrow V :=
  ⟨(a, b), f⟩

@[simp, grind =]
theorem mk_fst {a b : V} (f : a ⟶ b) : (mk f).1 = (a, b) :=
  rfl

@[simp, grind =]
theorem mk_snd {a b : V} (f : a ⟶ b) : (mk f).2 = f :=
  rfl

/-- Domain (source object) of a total arrow. -/
def dom (f : GrpdArrow V) : V :=
  f.1.1

/-- Codomain (target object) of a total arrow. -/
def cod (f : GrpdArrow V) : V :=
  f.1.2

@[simp, grind =]
theorem dom_mk {a b : V} (f : a ⟶ b) : dom (mk f) = a :=
  rfl

@[simp, grind =]
theorem cod_mk {a b : V} (f : a ⟶ b) : cod (mk f) = b :=
  rfl

end GrpdArrow

/-- A **generalized group groupoid** (in the sense of Gürsoy–Aslan–İçen) is a groupoid `V`
equipped with an additive generalized group structure on its total morphism type `GrpdArrow V`
such that addition `+`, local inversion `neg`, and local identity `localId` are functorial on `V`
(in particular satisfying the interchange law between groupoid composition and `+`). -/
class GeneralizedGroupGroupoid (V : Type*) [Groupoid V] where
  /-- Additive semigroup structure on total morphisms. -/
  addSemigroup : AddSemigroup (GrpdArrow V)
  /-- Additive generalized group property on total morphisms. -/
  isAddGeneralizedGroup : IsAddGeneralizedGroup (GrpdArrow V)
  /-- Object-level addition induced by functoriality of `+`. -/
  addObj : V → V → V
  /-- Domain compatibility of morphism addition: `dom (f + g) = addObj (dom f) (dom g)`. -/
  dom_add : ∀ f g : GrpdArrow V, GrpdArrow.dom (f + g) = addObj (GrpdArrow.dom f) (GrpdArrow.dom g)
  /-- Codomain compatibility of morphism addition: `cod (f + g) = addObj (cod f) (cod g)`. -/
  cod_add : ∀ f g : GrpdArrow V, GrpdArrow.cod (f + g) = addObj (GrpdArrow.cod f) (GrpdArrow.cod g)
  /-- Preservation of identity morphisms by `+`: `𝟙 a + 𝟙 b = 𝟙 (addObj a b)`. -/
  id_add_id : ∀ a b : V, GrpdArrow.mk (𝟙 a) + GrpdArrow.mk (𝟙 b) = GrpdArrow.mk (𝟙 (addObj a b))
  /-- Interchange law between groupoid composition and `+`. -/
  interchange : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : V} (f₁ : a₁ ⟶ b₁) (g₁ : b₁ ⟶ c₁)
    (f₂ : a₂ ⟶ b₂) (g₂ : b₂ ⟶ c₂),
    GrpdArrow.mk (f₁ ≫ g₁) + GrpdArrow.mk (f₂ ≫ g₂) =
      GrpdArrow.mk ((eqToHom (dom_add (GrpdArrow.mk f₁) (GrpdArrow.mk f₂)).symm ≫
        (GrpdArrow.mk f₁ + GrpdArrow.mk f₂).2 ≫
        eqToHom (cod_add (GrpdArrow.mk f₁) (GrpdArrow.mk f₂))) ≫
        (eqToHom (dom_add (GrpdArrow.mk g₁) (GrpdArrow.mk g₂)).symm ≫
        (GrpdArrow.mk g₁ + GrpdArrow.mk g₂).2 ≫
        eqToHom (cod_add (GrpdArrow.mk g₁) (GrpdArrow.mk g₂))))
  /-- Object-level local inversion induced by functoriality of `neg`. -/
  negObj : V → V
  /-- Domain compatibility of local inversion. -/
  dom_neg : ∀ f : GrpdArrow V, GrpdArrow.dom (AddGeneralizedGroup.neg f) = negObj (GrpdArrow.dom f)
  /-- Codomain compatibility of local inversion. -/
  cod_neg : ∀ f : GrpdArrow V, GrpdArrow.cod (AddGeneralizedGroup.neg f) = negObj (GrpdArrow.cod f)
  /-- Preservation of identity morphisms by local inversion. -/
  neg_id : ∀ a : V, AddGeneralizedGroup.neg (GrpdArrow.mk (𝟙 a)) = GrpdArrow.mk (𝟙 (negObj a))
  /-- Preservation of groupoid composition by local inversion. -/
  neg_comp : ∀ {a b c : V} (f : a ⟶ b) (g : b ⟶ c),
    AddGeneralizedGroup.neg (GrpdArrow.mk (f ≫ g)) =
      GrpdArrow.mk ((eqToHom (dom_neg (GrpdArrow.mk f)).symm ≫
        (AddGeneralizedGroup.neg (GrpdArrow.mk f)).2 ≫
        eqToHom (cod_neg (GrpdArrow.mk f))) ≫
        (eqToHom (dom_neg (GrpdArrow.mk g)).symm ≫
        (AddGeneralizedGroup.neg (GrpdArrow.mk g)).2 ≫
        eqToHom (cod_neg (GrpdArrow.mk g))))
  /-- Object-level local identity induced by functoriality of `localId`. -/
  localIdObj : V → V
  /-- Domain compatibility of local identity. -/
  dom_localId : ∀ f : GrpdArrow V,
    GrpdArrow.dom (AddGeneralizedGroup.localId f) = localIdObj (GrpdArrow.dom f)
  /-- Codomain compatibility of local identity. -/
  cod_localId : ∀ f : GrpdArrow V,
    GrpdArrow.cod (AddGeneralizedGroup.localId f) = localIdObj (GrpdArrow.cod f)
  /-- Preservation of identity morphisms by local identity. -/
  localId_id : ∀ a : V,
    AddGeneralizedGroup.localId (GrpdArrow.mk (𝟙 a)) = GrpdArrow.mk (𝟙 (localIdObj a))
  /-- Preservation of groupoid composition by local identity. -/
  localId_comp : ∀ {a b c : V} (f : a ⟶ b) (g : b ⟶ c),
    AddGeneralizedGroup.localId (GrpdArrow.mk (f ≫ g)) =
      GrpdArrow.mk ((eqToHom (dom_localId (GrpdArrow.mk f)).symm ≫
        (AddGeneralizedGroup.localId (GrpdArrow.mk f)).2 ≫
        eqToHom (cod_localId (GrpdArrow.mk f))) ≫
        (eqToHom (dom_localId (GrpdArrow.mk g)).symm ≫
        (AddGeneralizedGroup.localId (GrpdArrow.mk g)).2 ≫
        eqToHom (cod_localId (GrpdArrow.mk g))))

attribute [instance_reducible, instance] GeneralizedGroupGroupoid.addSemigroup
attribute [instance] GeneralizedGroupGroupoid.isAddGeneralizedGroup

/-- A **generalized module groupoid** over a ring `R` is a generalized group groupoid `V`
equipped with a generalized $R$-module structure on `GrpdArrow V` such that for each $r \in R$,
the scalar multiplication map $\eta_r : g \mapsto r \cdot g$ is a functor on `V`. -/
class GeneralizedModuleGroupoid (R : Type*) [Ring R] (V : Type*) [Groupoid V] extends
    GeneralizedGroupGroupoid V where
  /-- Scalar multiplication by `R` on total morphisms. -/
  smul : SMul R (GrpdArrow V)
  /-- Generalized $R$-module axioms on total morphisms. -/
  generalizedModule : GeneralizedModule R (GrpdArrow V)
  /-- Object-level scalar action induced by functoriality of $\eta_r$. -/
  smulObj : R → V → V
  /-- Domain compatibility of scalar multiplication. -/
  dom_smul : ∀ (r : R) (f : GrpdArrow V),
    GrpdArrow.dom (r • f) = smulObj r (GrpdArrow.dom f)
  /-- Codomain compatibility of scalar multiplication. -/
  cod_smul : ∀ (r : R) (f : GrpdArrow V),
    GrpdArrow.cod (r • f) = smulObj r (GrpdArrow.cod f)
  /-- Preservation of identity morphisms by $\eta_r$:
  $r \cdot \mathbb{1}_a = \mathbb{1}_{r \cdot a}$. -/
  smul_id : ∀ (r : R) (a : V),
    r • GrpdArrow.mk (𝟙 a) = GrpdArrow.mk (𝟙 (smulObj r a))
  /-- Functoriality of $\eta_r$ on composable morphisms:
  $r \cdot (f \gg g) = (r \cdot f) \gg (r \cdot g)$. -/
  smul_comp : ∀ (r : R) {a b c : V} (f : a ⟶ b) (g : b ⟶ c),
    r • GrpdArrow.mk (f ≫ g) =
      GrpdArrow.mk ((eqToHom (dom_smul r (GrpdArrow.mk f)).symm ≫
        (r • GrpdArrow.mk f).2 ≫
        eqToHom (cod_smul r (GrpdArrow.mk f))) ≫
        (eqToHom (dom_smul r (GrpdArrow.mk g)).symm ≫
        (r • GrpdArrow.mk g).2 ≫
        eqToHom (cod_smul r (GrpdArrow.mk g))))

attribute [instance_reducible, instance] GeneralizedModuleGroupoid.smul
attribute [instance] GeneralizedModuleGroupoid.generalizedModule

/-- A **homomorphism of generalized module groupoids** over `R` from `V` to `W` is a functor
`F : V ⥤ W` whose total action on `GrpdArrow` preserves generalized addition and scalar
multiplication by `R`. -/
@[ext]
structure GenModuleGroupoidHom (R : Type*) [Ring R] (V : Type*) [Groupoid V]
    [GeneralizedModuleGroupoid R V] (W : Type*) [Groupoid W]
    [GeneralizedModuleGroupoid R W] where
  /-- The underlying functor between groupoids. -/
  toFunctor : V ⥤ W
  /-- Preservation of generalized addition on total morphisms. -/
  map_add' : ∀ f g : GrpdArrow V,
    GrpdArrow.mk (toFunctor.map (f + g).2) =
      GrpdArrow.mk (toFunctor.map f.2) + GrpdArrow.mk (toFunctor.map g.2)
  /-- Preservation of scalar multiplication on total morphisms. -/
  map_smul' : ∀ (r : R) (f : GrpdArrow V),
    GrpdArrow.mk (toFunctor.map (r • f).2) = r • GrpdArrow.mk (toFunctor.map f.2)

namespace GenModuleGroupoidHom

section Basic

variable {R : Type*} [Ring R]
  {V : Type*} [Groupoid V] [GeneralizedModuleGroupoid R V]
  {W : Type*} [Groupoid W] [GeneralizedModuleGroupoid R W]
  {U : Type*} [Groupoid U] [GeneralizedModuleGroupoid R U]

/-- Induced action of `f : GenModuleGroupoidHom R V W` on `GrpdArrow V`. -/
def onArrow (f : GenModuleGroupoidHom R V W) (x : GrpdArrow V) : GrpdArrow W :=
  GrpdArrow.mk (f.toFunctor.map x.2)

@[simp, grind =]
theorem onArrow_mk (f : GenModuleGroupoidHom R V W) {a b : V} (g : a ⟶ b) :
    f.onArrow (GrpdArrow.mk g) = GrpdArrow.mk (f.toFunctor.map g) :=
  rfl

@[simp, grind =]
theorem onArrow_add (f : GenModuleGroupoidHom R V W) (x y : GrpdArrow V) :
    f.onArrow (x + y) = f.onArrow x + f.onArrow y :=
  f.map_add' x y

@[simp, grind =]
theorem onArrow_smul (f : GenModuleGroupoidHom R V W) (r : R) (x : GrpdArrow V) :
    f.onArrow (r • x) = r • f.onArrow x :=
  f.map_smul' r x

end Basic

/-- The identity homomorphism on a generalized $R$-module groupoid. -/
def id (R : Type*) [Ring R] (V : Type*) [Groupoid V] [GeneralizedModuleGroupoid R V] :
    GenModuleGroupoidHom R V V where
  toFunctor := 𝟭 V
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem id_toFunctor {R : Type*} [Ring R] {V : Type*} [Groupoid V]
    [GeneralizedModuleGroupoid R V] : (id R V).toFunctor = 𝟭 V :=
  rfl

/-- Composition of generalized $R$-module groupoid homomorphisms (`f` followed by `g`). -/
def comp {R : Type*} [Ring R]
    {V : Type*} [Groupoid V] [GeneralizedModuleGroupoid R V]
    {W : Type*} [Groupoid W] [GeneralizedModuleGroupoid R W]
    {U : Type*} [Groupoid U] [GeneralizedModuleGroupoid R U]
    (g : GenModuleGroupoidHom R W U) (f : GenModuleGroupoidHom R V W) :
    GenModuleGroupoidHom R V U where
  toFunctor := f.toFunctor ⋙ g.toFunctor
  map_add' x y := by
    change g.onArrow (f.onArrow (x + y)) = g.onArrow (f.onArrow x) + g.onArrow (f.onArrow y)
    rw [f.onArrow_add, g.onArrow_add]
  map_smul' r x := by
    change g.onArrow (f.onArrow (r • x)) = r • g.onArrow (f.onArrow x)
    rw [f.onArrow_smul, g.onArrow_smul]

@[simp, grind =]
theorem comp_toFunctor {R : Type*} [Ring R]
    {V : Type*} [Groupoid V] [GeneralizedModuleGroupoid R V]
    {W : Type*} [Groupoid W] [GeneralizedModuleGroupoid R W]
    {U : Type*} [Groupoid U] [GeneralizedModuleGroupoid R U]
    (g : GenModuleGroupoidHom R W U) (f : GenModuleGroupoidHom R V W) :
    (g.comp f).toFunctor = f.toFunctor ⋙ g.toFunctor :=
  rfl

end GenModuleGroupoidHom

end Papers.arxiv_2010_05756
