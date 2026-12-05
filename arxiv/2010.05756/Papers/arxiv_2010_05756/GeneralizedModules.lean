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

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2010_05756.Defs

/-!
# Generalized Modules, Kernels, Images, Cyclic Modules, and Products

This module formalizes the generalized-module results of Section 3 of Romeo and Sneha
(arXiv:2010.05756v1):
1. Proposition 1 & Example 8: For any left $R$-module $M$, the product $M \times M$ with
   $(x, y) + (m, n) = (x, y + n)$ and $r \cdot (x, y) = (x, ry)$ is a generalized $R$-module,
   and each fiber $M_x = \{(x, y) : y \in M\}$ is an ordinary $R$-module (instantiated also at
   $M = \mathbb{R}$, $R = \mathbb{R}$).
2. Theorem 3: In any generalized $R$-module $M$, $e(r \cdot m) = r \cdot e(m)$ and
   $-(r \cdot m) = r \cdot (-m)$.
3. Proposition 2: If $M$ is a normal generalized $R$-module, the set of local identities
   $e(M) = \{e(x) : x \in M\}$ is a generalized submodule of $M$.
4. Theorem 4: If $f : M \to N$ is a homomorphism between normal generalized $R$-modules,
   $\ker f = \{x \in M : f(x) \in e(N)\}$ is a generalized submodule of $M$ and
   $\mathrm{Im}\, f = \{f(x) : x \in M\}$ is a generalized submodule of $N$.
5. Theorem 5: Every cyclic generalized $R$-module $M = Rx$ is an ordinary $R$-module.
6. Result 7: The Cartesian product $M \times N$ of two generalized $R$-modules is a generalized
   $R$-module under componentwise operations.

## Main declarations

- `Papers.arxiv_2010_05756.FiberedGenMod`, `Papers.arxiv_2010_05756.FiberedGenMod.Fiber`:
  fibered generalized $R$-module $M \times M$ over an $R$-module $M$ and its $R$-module fibers $M_x$
  (Proposition 1 & Example 8).
- `Papers.arxiv_2010_05756.GeneralizedModule.localId_smul`,
  `Papers.arxiv_2010_05756.GeneralizedModule.neg_smul`: scalar compatibility with local
  identities and local inverses (Theorem 3).
- `Papers.arxiv_2010_05756.localIdSubmodule`: the trivial/zero submodule $e(M)$ of a normal
  generalized $R$-module (Proposition 2).
- `Papers.arxiv_2010_05756.GenModuleHom.ker`, `Papers.arxiv_2010_05756.GenModuleHom.range`:
  kernel and image generalized submodules (Theorem 4).
- `Papers.arxiv_2010_05756.cyclic_add_comm`,
  `Papers.arxiv_2010_05756.cyclicToAddCommGroup`,
  `Papers.arxiv_2010_05756.cyclicToModule`: cyclic generalized $R$-modules are ordinary
  $R$-modules (Theorem 5).
- `Papers.arxiv_2010_05756.Prod.instGeneralizedModule`: Cartesian product of two generalized
  $R$-modules (Result 7).

## Source correspondence

- `main.tex` (arXiv:2010.05756v1):
  - Section 3: Proposition 1 (lines 434–507), Example 8 (lines 510–520), Theorem 3
    (lines 521–545), Proposition 2 (lines 562–578), Theorem 4 (lines 583–631), Theorem 5
    (lines 633–647), and Result 7 (lines 654–660).
-/

@[expose] public section

namespace Papers.arxiv_2010_05756

open PaperLib

/-! ### Section 3: Proposition 1 & Example 8 — Fibered Generalized $R$-Module $M \times M$ -/

/-- Proposition 1: Carrier $M \times M$ equipped with $(x, y) + (m, n) = (x, y + n)$ and
$r \cdot (x, y) = (x, r \cdot y)$. -/
@[ext]
structure FiberedGenMod (M : Type*) where
  /-- Base fiber coordinate in `M`. -/
  fst : M
  /-- Fiber entry in `M`. -/
  snd : M

namespace FiberedGenMod

section AddGroup

variable {M : Type*} [AddCommGroup M]

instance instAddSemigroup : AddSemigroup (FiberedGenMod M) where
  add p q := ⟨p.fst, p.snd + q.snd⟩
  add_assoc p q r := by
    ext
    · rfl
    · exact add_assoc p.snd q.snd r.snd

@[simp, grind =]
theorem add_fst (p q : FiberedGenMod M) : (p + q).fst = p.fst :=
  rfl

@[simp, grind =]
theorem add_snd (p q : FiberedGenMod M) : (p + q).snd = p.snd + q.snd :=
  rfl

instance instIsAddGeneralizedGroup : IsAddGeneralizedGroup (FiberedGenMod M) where
  toIsGeneralizedGroup :=
    { nonempty' := ⟨Multiplicative.ofAdd ⟨0, 0⟩⟩
      existsUnique_id := fun p ↦
        ⟨Multiplicative.ofAdd ⟨(Multiplicative.toAdd p).fst, 0⟩,
          ⟨by ext
              · rfl
              · exact add_zero _,
           by ext
              · rfl
              · exact zero_add _⟩,
          fun e ⟨hpe, hep⟩ ↦ by
            have hep' : (⟨(Multiplicative.toAdd e).fst,
                (Multiplicative.toAdd e).snd + (Multiplicative.toAdd p).snd⟩ :
                FiberedGenMod M) = Multiplicative.toAdd p := hep
            have hpe' : (⟨(Multiplicative.toAdd p).fst,
                (Multiplicative.toAdd p).snd + (Multiplicative.toAdd e).snd⟩ :
                FiberedGenMod M) = Multiplicative.toAdd p := hpe
            have h1 := congrArg FiberedGenMod.fst hep'
            have h2 := congrArg FiberedGenMod.snd hpe'
            have h2' : (Multiplicative.toAdd e).snd = 0 :=
              add_left_cancel (h2.trans (add_zero _).symm)
            ext
            · exact h1
            · exact h2'⟩
      exists_inv := fun p ↦
        ⟨Multiplicative.ofAdd ⟨(Multiplicative.toAdd p).fst, -(Multiplicative.toAdd p).snd⟩,
          Multiplicative.ofAdd ⟨(Multiplicative.toAdd p).fst, 0⟩,
          ⟨by ext
              · rfl
              · exact add_zero _,
           by ext
              · rfl
              · exact zero_add _⟩,
          by ext
             · rfl
             · exact add_neg_cancel _,
          by ext
             · rfl
             · exact neg_add_cancel _⟩ }

@[simp, grind =]
theorem localId_eq (p : FiberedGenMod M) :
    AddGeneralizedGroup.localId p = ⟨p.fst, 0⟩ :=
  (AddGeneralizedGroup.localId_unique
    (by ext
        · rfl
        · exact add_zero p.snd)
    (by ext
        · rfl
        · exact zero_add p.snd)).symm

@[simp, grind =]
theorem neg_eq (p : FiberedGenMod M) :
    AddGeneralizedGroup.neg p = ⟨p.fst, -p.snd⟩ :=
  (AddGeneralizedGroup.neg_unique
    (by
      rw [localId_eq]
      ext
      · rfl
      · exact add_neg_cancel p.snd)
    (by
      rw [localId_eq]
      ext
      · rfl
      · exact neg_add_cancel p.snd)).symm

/-- Each fiber $M_x = \{(x, y) : y \in M\}$ of `FiberedGenMod M`. -/
@[ext]
structure Fiber (M : Type*) (x : M) where
  /-- Second coordinate $y \in M$. -/
  val : M

namespace Fiber

/-- Injection of `Fiber M x` into `FiberedGenMod M` sending $y \mapsto (x, y)$. -/
def toFibered (x : M) (y : Fiber M x) : FiberedGenMod M :=
  ⟨x, y.val⟩

instance instAddCommGroup (x : M) : AddCommGroup (Fiber M x) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := Fiber.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := Fiber.ext (zero_add a.val)
  add_zero a := Fiber.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := Fiber.ext (zero_nsmul a.val)
  nsmul_succ n a := Fiber.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := Fiber.ext (zero_zsmul a.val)
  zsmul_succ' n a := Fiber.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Fiber.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := Fiber.ext (neg_add_cancel a.val)
  add_comm a b := Fiber.ext (add_comm a.val b.val)

@[simp, grind =]
theorem toFibered_add (x : M) (a b : Fiber M x) :
    toFibered x (a + b) = toFibered x a + toFibered x b :=
  rfl

@[simp, grind =]
theorem toFibered_zero (x : M) :
    toFibered x (0 : Fiber M x) = ⟨x, 0⟩ :=
  rfl

@[simp, grind =]
theorem toFibered_neg (x : M) (a : Fiber M x) :
    toFibered x (-a) = AddGeneralizedGroup.neg (toFibered x a) := by
  rw [neg_eq]
  rfl

end Fiber

end AddGroup

section Module

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

instance instSMul : SMul R (FiberedGenMod M) where
  smul r p := ⟨p.fst, r • p.snd⟩

@[simp, grind =]
theorem smul_fst (r : R) (p : FiberedGenMod M) : (r • p).fst = p.fst :=
  rfl

@[simp, grind =]
theorem smul_snd (r : R) (p : FiberedGenMod M) : (r • p).snd = r • p.snd :=
  rfl

/-- Proposition 1 (part 1): `FiberedGenMod M` is a generalized $R$-module. -/
instance instGeneralizedModule : GeneralizedModule R (FiberedGenMod M) where
  add_smul r s p := by
    ext
    · rfl
    · exact add_smul r s p.snd
  smul_add r p q := by
    ext
    · rfl
    · exact smul_add r p.snd q.snd
  mul_smul r s p := by
    ext
    · rfl
    · exact (mul_smul r s p.snd).symm
  smul_localId r p := by
    rw [localId_eq]
    ext
    · rfl
    · exact smul_zero r
  one_smul p := by
    ext
    · rfl
    · exact one_smul R p.snd

/-- Proposition 1 (part 2): Each fiber $M_x = \{(x, y) : y \in M\}$ is an ordinary $R$-module. -/
instance Fiber.instModule (x : M) : Module R (Fiber M x) where
  smul r a := ⟨r • a.val⟩
  one_smul a := Fiber.ext (one_smul R a.val)
  mul_smul r s a := Fiber.ext (mul_smul r s a.val)
  smul_zero r := Fiber.ext (smul_zero r)
  smul_add r a b := Fiber.ext (smul_add r a.val b.val)
  add_smul r s a := Fiber.ext (add_smul r s a.val)
  zero_smul a := Fiber.ext (zero_smul R a.val)

/-- Example 8: Specialization of Proposition 1 to $M = \mathbb{R}$ over $R = \mathbb{R}$. -/
example : GeneralizedModule ℝ (FiberedGenMod ℝ) :=
  inferInstance

end Module

end FiberedGenMod

/-! ### Section 3: Theorem 3 — Preservation of Local Identities and Inverses by Scalars -/

namespace GeneralizedModule

variable {R M : Type*} [Ring R] [AddSemigroup M] [IsAddGeneralizedGroup M]
  [SMul R M] [GeneralizedModule R M]

/-- Theorem 3 (1): $e(r \cdot m) = r \cdot e(m)$ for all $r \in R$ and $m \in M$. -/
@[simp, grind =]
theorem localId_smul (r : R) (m : M) :
    AddGeneralizedGroup.localId (r • m) = r • AddGeneralizedGroup.localId m := by
  refine (AddGeneralizedGroup.localId_unique ?_ ?_).symm
  · rw [← smul_add', AddGeneralizedGroup.add_localId]
  · rw [← smul_add', AddGeneralizedGroup.localId_add]

/-- Theorem 3 (2): $-(r \cdot m) = r \cdot (-m)$ for all $r \in R$ and $m \in M$. -/
@[simp, grind =]
theorem neg_smul (r : R) (m : M) :
    AddGeneralizedGroup.neg (r • m) = r • AddGeneralizedGroup.neg m := by
  refine (AddGeneralizedGroup.neg_unique ?_ ?_).symm
  · rw [← smul_add', AddGeneralizedGroup.add_neg, smul_localId', localId_smul, smul_localId']
  · rw [← smul_add', AddGeneralizedGroup.neg_add, smul_localId', localId_smul, smul_localId']

end GeneralizedModule

/-! ### Section 3: Proposition 2 & Theorem 4 — Zero Submodule, Kernel, and Image -/

/-- Proposition 2: For a normal generalized $R$-module $M$, the set of local identities
$e(M) = \{e(x) : x \in M\}$ is a generalized submodule of $M$ (the zero/trivial submodule). -/
noncomputable def localIdSubmodule (R : Type*) [Ring R] (M : Type*) [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] [GeneralizedModule R M]
    (hN : AddGeneralizedGroup.IsNormal M) : GenSubmodule R M where
  carrier := Set.range AddGeneralizedGroup.localId
  nonempty' :=
    let ⟨m⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative M)
    ⟨AddGeneralizedGroup.localId (Multiplicative.toAdd m), Multiplicative.toAdd m, rfl⟩
  add_neg_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    rw [AddGeneralizedGroup.neg_localId, ← hN x y]
  smul_mem' := by
    rintro r _ ⟨x, rfl⟩
    exact ⟨x, (GeneralizedModule.smul_localId' r x).symm⟩

@[simp, grind =]
theorem mem_localIdSubmodule_iff {R M : Type*} [Ring R] [AddSemigroup M]
    [IsAddGeneralizedGroup M] [SMul R M] [GeneralizedModule R M]
    (hN : AddGeneralizedGroup.IsNormal M) {z : M} :
    z ∈ localIdSubmodule R M hN ↔ ∃ x : M, AddGeneralizedGroup.localId x = z :=
  Iff.rfl

namespace GenModuleHom

variable {R M N : Type*} [Ring R]
  [AddSemigroup M] [IsAddGeneralizedGroup M] [SMul R M] [GeneralizedModule R M]
  [AddSemigroup N] [IsAddGeneralizedGroup N] [SMul R N] [GeneralizedModule R N]

/-- Theorem 4 (part 1): For a homomorphism $f : M \to N$ between normal generalized $R$-modules,
$\ker f = \{x \in M : f(x) \in e(N)\}$ is a generalized submodule of $M$. -/
noncomputable def ker (f : GenModuleHom R M N) (hN : AddGeneralizedGroup.IsNormal N) :
    GenSubmodule R M where
  carrier := {x : M | f x ∈ Set.range AddGeneralizedGroup.localId}
  nonempty' := by
    rcases IsGeneralizedGroup.nonempty' (G := Multiplicative M) with ⟨m⟩
    refine ⟨AddGeneralizedGroup.localId (Multiplicative.toAdd m), ?_⟩
    change f (AddGeneralizedGroup.localId (Multiplicative.toAdd m)) ∈
      Set.range AddGeneralizedGroup.localId
    rw [f.map_localId]
    exact ⟨f (Multiplicative.toAdd m), rfl⟩
  add_neg_mem' := by
    rintro x y ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    change f (x + AddGeneralizedGroup.neg y) ∈ Set.range AddGeneralizedGroup.localId
    rw [f.map_add, f.map_neg, ← hn₁, ← hn₂, AddGeneralizedGroup.neg_localId, ← hN n₁ n₂]
    exact ⟨n₁ + n₂, rfl⟩
  smul_mem' := by
    rintro r x ⟨n, hn⟩
    change f (r • x) ∈ Set.range AddGeneralizedGroup.localId
    rw [f.map_smul, ← hn, GeneralizedModule.smul_localId']
    exact ⟨n, rfl⟩

omit [GeneralizedModule R M] in
@[simp, grind =]
theorem mem_ker_iff (f : GenModuleHom R M N) (hN : AddGeneralizedGroup.IsNormal N) {x : M} :
    x ∈ f.ker hN ↔ ∃ n : N, AddGeneralizedGroup.localId n = f x :=
  Iff.rfl

/-- Theorem 4 (part 2): For any homomorphism $f : M \to N$ of generalized $R$-modules,
$\mathrm{Im}\, f = \{f(x) : x \in M\}$ is a generalized submodule of $N$. -/
def range (f : GenModuleHom R M N) : GenSubmodule R N where
  carrier := Set.range f
  nonempty' :=
    let ⟨m⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative M)
    ⟨f (Multiplicative.toAdd m), Multiplicative.toAdd m, rfl⟩
  add_neg_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + AddGeneralizedGroup.neg b, by rw [f.map_add, f.map_neg]⟩
  smul_mem' := by
    rintro r _ ⟨a, rfl⟩
    exact ⟨r • a, f.map_smul r a⟩

omit [GeneralizedModule R M] [GeneralizedModule R N] in
@[simp, grind =]
theorem mem_range_iff (f : GenModuleHom R M N) {y : N} :
    y ∈ f.range ↔ ∃ x : M, f x = y :=
  Iff.rfl

end GenModuleHom

/-! ### Section 3: Theorem 5 — Cyclic Generalized $R$-Modules Are Ordinary $R$-Modules -/

section Cyclic

variable {R M : Type*} [Ring R] [AddSemigroup M] [IsAddGeneralizedGroup M]
  [SMul R M] [GeneralizedModule R M]

/-- Theorem 5 (commutativity step): If $M = R \cdot x$ for some $x \in M$, then addition on $M$
is commutative. -/
theorem cyclic_add_comm (hcyc : ∃ x : M, ∀ m : M, ∃ r : R, r • x = m) (m n : M) :
    m + n = n + m := by
  rcases hcyc with ⟨x, hx⟩
  rcases hx m with ⟨r, rfl⟩
  rcases hx n with ⟨s, rfl⟩
  calc
    r • x + s • x = (r + s) • x := (GeneralizedModule.add_smul' r s x).symm
    _ = (s + r) • x := by rw [add_comm r s]
    _ = s • x + r • x := GeneralizedModule.add_smul' s r x

/-- Theorem 5 (abelian group structure): A cyclic generalized $R$-module $M = R \cdot x$
carries an `AddCommGroup` structure extending its generalized addition. -/
@[instance_reducible]
noncomputable def cyclicToAddCommGroup (hcyc : ∃ x : M, ∀ m : M, ∃ r : R, r • x = m) :
    AddCommGroup M :=
  let hcomm := cyclic_add_comm hcyc
  let hmult : ∀ a b : Multiplicative M, a * b = b * a := hcomm
  let cg : CommGroup (Multiplicative M) := GeneralizedGroup.toCommGroup hmult
  let z : M := Multiplicative.toAdd cg.one
  let n : M → M := fun a ↦ Multiplicative.toAdd (cg.inv (Multiplicative.ofAdd a))
  let ns : ℕ → M → M := @nsmulRec M ⟨z⟩ ⟨(· + ·)⟩
  { add := (· + ·)
    add_assoc := add_assoc
    zero := z
    zero_add := fun a ↦ @one_mul (Multiplicative M) cg.toMulOneClass (Multiplicative.ofAdd a)
    add_zero := fun a ↦ @mul_one (Multiplicative M) cg.toMulOneClass (Multiplicative.ofAdd a)
    nsmul := ns
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    neg := n
    zsmul := @zsmulRec M ⟨z⟩ ⟨(· + ·)⟩ ⟨n⟩ ns
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    neg_add_cancel := fun a ↦ @inv_mul_cancel (Multiplicative M) cg.toGroup (Multiplicative.ofAdd a)
    add_comm := hcomm }

/-- Theorem 5 (full module structure): If $M = R \cdot x$, then $M$ is an ordinary $R$-module. -/
@[instance_reducible]
noncomputable def cyclicToModule (hcyc : ∃ x : M, ∀ m : M, ∃ r : R, r • x = m) :
    @Module R M _ (cyclicToAddCommGroup hcyc).toAddCommMonoid :=
  let acg := cyclicToAddCommGroup hcyc
  { smul_add := fun r m n ↦ GeneralizedModule.smul_add' r m n
    add_smul := fun r s m ↦ GeneralizedModule.add_smul' r s m
    zero_smul := fun m ↦ by
      have hidem : (0 : R) • m + (0 : R) • m = (0 : R) • m := by
        rw [← GeneralizedModule.add_smul', zero_add]
      have hadd : (0 : R) • m + acg.zero = (0 : R) • m := acg.add_zero ((0 : R) • m)
      have hcancel : (0 : R) • m + (0 : R) • m = (0 : R) • m + acg.zero :=
        hidem.trans hadd.symm
      let : AddCommGroup M := acg
      exact add_left_cancel hcancel
    one_smul := fun m ↦ GeneralizedModule.one_smul' m
    mul_smul := fun r s m ↦ (GeneralizedModule.mul_smul' r s m).symm
    smul_zero := fun r ↦ by
      have hzero : acg.zero = AddGeneralizedGroup.localId acg.zero :=
        AddGeneralizedGroup.localId_unique (e := acg.zero)
          (acg.add_zero acg.zero) (acg.zero_add acg.zero)
      change r • acg.zero = acg.zero
      rw [hzero, GeneralizedModule.smul_localId'] }

end Cyclic

/-! ### Section 3: Result 7 — Cartesian Product of Two Generalized $R$-Modules -/

section ProdModule

variable {R M N : Type*} [Ring R]
  [AddSemigroup M] [IsAddGeneralizedGroup M]
  [AddSemigroup N] [IsAddGeneralizedGroup N]

/-- Cartesian product of two additive generalized groups is an additive generalized group. -/
instance Prod.instIsAddGeneralizedGroup : IsAddGeneralizedGroup (M × N) where
  toIsGeneralizedGroup :=
    { nonempty' :=
        let ⟨m⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative M)
        let ⟨n⟩ := IsGeneralizedGroup.nonempty' (G := Multiplicative N)
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd m, Multiplicative.toAdd n)⟩
      existsUnique_id := fun p ↦
        ⟨Multiplicative.ofAdd (AddGeneralizedGroup.localId p.1, AddGeneralizedGroup.localId p.2),
          ⟨Prod.ext (AddGeneralizedGroup.add_localId p.1) (AddGeneralizedGroup.add_localId p.2),
           Prod.ext (AddGeneralizedGroup.localId_add p.1) (AddGeneralizedGroup.localId_add p.2)⟩,
          fun _e ⟨hpe, hep⟩ ↦ Prod.ext
            (AddGeneralizedGroup.localId_unique (congrArg Prod.fst hpe) (congrArg Prod.fst hep))
            (AddGeneralizedGroup.localId_unique (congrArg Prod.snd hpe) (congrArg Prod.snd hep))⟩
      exists_inv := fun p ↦
        ⟨Multiplicative.ofAdd (AddGeneralizedGroup.neg p.1, AddGeneralizedGroup.neg p.2),
          Multiplicative.ofAdd (AddGeneralizedGroup.localId p.1, AddGeneralizedGroup.localId p.2),
          ⟨Prod.ext (AddGeneralizedGroup.add_localId p.1) (AddGeneralizedGroup.add_localId p.2),
           Prod.ext (AddGeneralizedGroup.localId_add p.1) (AddGeneralizedGroup.localId_add p.2)⟩,
          Prod.ext (AddGeneralizedGroup.add_neg p.1) (AddGeneralizedGroup.add_neg p.2),
          Prod.ext (AddGeneralizedGroup.neg_add p.1) (AddGeneralizedGroup.neg_add p.2)⟩ }

@[simp, grind =]
theorem prod_localId (p : M × N) :
    AddGeneralizedGroup.localId p =
      (AddGeneralizedGroup.localId p.1, AddGeneralizedGroup.localId p.2) :=
  (AddGeneralizedGroup.localId_unique
    (Prod.ext (AddGeneralizedGroup.add_localId p.1) (AddGeneralizedGroup.add_localId p.2))
    (Prod.ext (AddGeneralizedGroup.localId_add p.1) (AddGeneralizedGroup.localId_add p.2))).symm

/-- Result 7: The Cartesian product $M \times N$ of two generalized $R$-modules is a generalized
$R$-module under componentwise addition and scalar multiplication. -/
instance Prod.instGeneralizedModule [SMul R M] [GeneralizedModule R M]
    [SMul R N] [GeneralizedModule R N] : GeneralizedModule R (M × N) where
  add_smul r s p := Prod.ext (GeneralizedModule.add_smul' r s p.1)
    (GeneralizedModule.add_smul' r s p.2)
  smul_add r p q := Prod.ext (GeneralizedModule.smul_add' r p.1 q.1)
    (GeneralizedModule.smul_add' r p.2 q.2)
  mul_smul r s p := Prod.ext (GeneralizedModule.mul_smul' r s p.1)
    (GeneralizedModule.mul_smul' r s p.2)
  smul_localId r p := by
    rw [prod_localId]
    exact Prod.ext (GeneralizedModule.smul_localId' r p.1)
      (GeneralizedModule.smul_localId' r p.2)
  one_smul p := Prod.ext (GeneralizedModule.one_smul' p.1) (GeneralizedModule.one_smul' p.2)

end ProdModule

end Papers.arxiv_2010_05756
