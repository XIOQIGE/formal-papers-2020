module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán Dunne, J. B. Wells, Fairouz
   Kamareddine, "Adding an Abstraction Barrier to ZF Set Theory", arXiv:2005.13954,
   https://arxiv.org/abs/2005.13954. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_13954.ZF
import Mathlib.Tactic.FinCases

/-!
# Ordinals and the Cumulative Hierarchy `W` in Any Model of ZF

This module formalizes Section 4.1 and the first part of Section 4.2 (`sec:zfp-model`) of
Ciarán Dunne, J. B. Wells, and Fairouz Kamareddine,
*Adding an Abstraction Barrier to ZF Set Theory* (`arXiv:2005.13954`).

All constructions and proofs are carried out inside an arbitrary first-order model `M ⊨ ZF`,
establishing ordinal arithmetic, `ω`, transfinite recursion for the hierarchy `W_α`, the domain
class `H(x)`, and the interpreted relations `∈̂`, `π̂₁`, `π̂₂` in full first-order generality.

## Main definitions

* `zfIsOrd`, `zfOrdLe`, `zfIsLimitOrd`, `zfOmega`: Von Neumann ordinals and `ω` inside `M ⊨ ZF`.
* `zfWStep`, `zfIsWApprox`, `zfW`: **Definition 4.1** cumulative hierarchy `W_α` defined via
  first-order transfinite recursion in `M ⊨ ZF`.
* `zfInW`, `isInWF`: **Definition 4.2** membership predicate `H(x) := ∃ α, Ord(α) ∧ x ∈ W_α`.
* `zin`, `zpl`, `zpr` and `zinF`, `zplF`, `zprF`: **Definition 4.5** (`zf_rel`) interpreted
  relations `∈̂`, `π̂₁`, `π̂₂`.
* `zfWRank`, `isWRankF`: Minimal tier `α` with `x ∈ W_α` for `x ∈ W`.

## Main results

* `zfW_zero`, `zfW_succ`, `zfW_limit`: Recursion equations of **Definition 4.1**.
* `zset_or_zpair`: **Lemma 4.3** (`thm:zset-or-zpair`).
* `W_subset_of_le`: **Lemma 4.4** (`lem:W-subset`).
* `prev_tier_rel`: **Lemma 4.6** (`prev_tier_rel`).
-/

public section

namespace Papers.arxiv_2005_13954

open FirstOrder Language

/-! ### First-Order Formulas for ZF Operations and Ordinals -/

/-- Formula asserting `x ⊆ y` in `L_ZF`. -/
noncomputable def subsetF {α : Type*} (x y : α) : L_ZF.Formula α :=
  all₁ ((memF none (some x)).imp (memF none (some y)))

/-- Formula asserting `x = ∅` in `L_ZF`. -/
noncomputable def isEmptyF {α : Type*} (x : α) : L_ZF.Formula α :=
  all₁ (memF none (some x)).not

/-- Formula asserting `s = x⁺` (`s = x ∪ {x}`) in `L_ZF`. -/
noncomputable def isSuccF {α : Type*} (x s : α) : L_ZF.Formula α :=
  all₁ ((memF none (some s)).iff (memF none (some x) ⊔ eqF none (some x)))

/-- Formula asserting `x = 1 = 0⁺` in `L_ZF`. -/
noncomputable def isOneF {α : Type*} (x : α) : L_ZF.Formula α :=
  ex₁ (isEmptyF none ⊓ isSuccF none (some x))

/-- Formula asserting `u = x ∪ y` in `L_ZF`. -/
noncomputable def isUnionF {α : Type*} (x y u : α) : L_ZF.Formula α :=
  all₁ ((memF none (some u)).iff (memF none (some x) ⊔ memF none (some y)))

/-- Formula asserting `p = P(x)` in `L_ZF`. -/
noncomputable def isPowersetF {α : Type*} (x p : α) : L_ZF.Formula α :=
  all₁ ((memF none (some p)).iff (subsetF none (some x)))

/-- Formula asserting `p = a × b` in `L_ZF`. -/
noncomputable def isProdF {α : Type*} (a b p : α) : L_ZF.Formula α :=
  all₁ ((memF none (some p)).iff
    (ex₁ (ex₁ (memF (some none) (some (some (some a))) ⊓
      memF none (some (some (some b))) ⊓
      isKPairF (some none) none (some (some none))))))

/-- Formula asserting `Ord(x)` (Section 4.1, L1265–1269): `x` is transitive and totally ordered
by `∈`. -/
noncomputable def isOrdF {α : Type*} (x : α) : L_ZF.Formula α :=
  all₁ ((memF none (some x)).imp (subsetF none (some x))) ⊓
  all₁ ((memF none (some x)).imp
    (all₁ ((memF none (some (some x))).imp
      (eqF (some none) none ⊔ memF (some none) none ⊔ memF none (some none)))))

/-- Formula asserting `x` is a limit ordinal (nonzero ordinal that is not a successor). -/
noncomputable def isLimitOrdF {α : Type*} (x : α) : L_ZF.Formula α :=
  isOrdF x ⊓ (isEmptyF x).not ⊓ (ex₁ (isOrdF none ⊓ isSuccF none (some x))).not

/-- Formula asserting `w' = ({0} × P(w)) ∪ ({1} × (w × w))` in `L_ZF`. -/
noncomputable def isWStepF {α : Type*} (w w' : α) : L_ZF.Formula α :=
  ex₁ (isEmptyF none ⊓
    ex₁ (isOneF none ⊓
      ex₁ (isSingletonF (some (some none)) none ⊓
        ex₁ (isSingletonF (some (some none)) none ⊓
          ex₁ (isPowersetF (some (some (some (some (some w))))) none ⊓
            ex₁ (isProdF (some (some (some none))) (some none) none ⊓
              ex₁ (isProdF (some (some (some (some (some (some (some w)))))))
                (some (some (some (some (some (some (some w))))))) none ⊓
                ex₁ (isProdF (some (some (some (some none)))) (some none) none ⊓
                  isUnionF (some (some none)) none
                    (some (some (some (some (some (some (some (some w'))))))))))))))))

/-- Formula asserting that `p = ⟨a, b⟩ ∈ f` in `L_ZF`. -/
noncomputable def pairMemF {α : Type*} (a b f : α) : L_ZF.Formula α :=
  ex₁ (isKPairF (some a) (some b) none ⊓ memF none (some f))

/-- Formula asserting `IsWApprox(α, f)`: `α` is an ordinal and `f` is a function on `α⁺`
satisfying the three transfinite recursion equations of **Definition 4.1**. -/
noncomputable def isWApproxF {α : Type*} (a f : α) : L_ZF.Formula α :=
  isOrdF a ⊓
  ex₁ (isSuccF (some a) none ⊓
    -- Every element of `f` is a pair `⟨β, w⟩` with `β ∈ α⁺`
    all₁ ((memF none (some (some f))).imp
      (ex₁ (ex₁ (memF (some none) (some (some (some none))) ⊓
        isKPairF (some none) none (some (some none)))))) ⊓
    -- Every `β ∈ α⁺` has a unique value `w` with `⟨β, w⟩ ∈ f`
    all₁ ((memF none (some none)).imp
      (exUnique₁ (pairMemF (some none) none (some (some (some f)))))) ⊓
    -- Zero clause: `⟨∅, ∅⟩ ∈ f`
    ex₁ (isEmptyF none ⊓ pairMemF none none (some (some f))) ⊓
    -- Successor clause: for `β, s ∈ α⁺` with `s = β⁺`, `f(s) = WStep(f(β))`
    all₁ ((memF none (some none)).imp
      (all₁ ((memF none (some (some none))).imp
        ((isSuccF (some none) none).imp
          (all₁ ((pairMemF (some (some none)) none (some (some (some (some f))))).imp
            (all₁ ((pairMemF (some (some none)) none
                (some (some (some (some (some f)))))).imp
              (isWStepF (some none) none))))))))) ⊓
    -- Limit clause: for limit `λ ∈ α⁺`, `f(λ) = ⋃_{β ∈ λ} f(β)`
    all₁ ((memF none (some none)).imp
      ((isLimitOrdF none).imp
        (all₁ ((pairMemF (some none) none (some (some (some f)))).imp
          (all₁ ((memF none (some none)).iff
            (ex₁ (memF none (some (some (some none))) ⊓
              ex₁ (pairMemF (some none) none
                (some (some (some (some (some (some f)))))) ⊓
                memF (some (some none)) none))))))))))

/-- Formula asserting `Ord(α) ∧ w = W_α` in `L_ZF`. -/
noncomputable def isWValF {α : Type*} (a w : α) : L_ZF.Formula α :=
  ex₁ (isWApproxF (some a) none ⊓ pairMemF (some a) (some w) none)

/-- **Definition 4.2**: First-order formula `H(x) := ∃ α : Ord(α) ∧ x ∈ W_α` in `L_ZF`. -/
noncomputable def isInWF {α : Type*} (x : α) : L_ZF.Formula α :=
  ex₁ (isOrdF none ⊓ ex₁ (isWValF (some none) none ⊓ memF (some (some x)) none))

/-- **Definition 4.5 (`zf_rel`)**: First-order formula `a ∈̂ x := ∃ y, x = ⟨0, y⟩ ∧ a ∈ y`. -/
noncomputable def zinF {α : Type*} (a x : α) : L_ZF.Formula α :=
  ex₁ (isEmptyF none ⊓
    ex₁ (isKPairF (some none) none (some (some x)) ⊓ memF (some (some a)) none))

/-- **Definition 4.5 (`zf_rel`)**: First-order formula
`a π̂₁ p := ∃ u, v, p = ⟨1, ⟨u, v⟩⟩ ∧ a = u`. -/
noncomputable def zplF {α : Type*} (a p : α) : L_ZF.Formula α :=
  ex₁ (isOneF none ⊓
    ex₁ (ex₁ (ex₁ (isKPairF (some (some none)) (some none) none ⊓
      isKPairF (some (some (some none))) none (some (some (some (some p)))) ⊓
      eqF (some (some (some (some a)))) (some (some none))))))

/-- **Definition 4.5 (`zf_rel`)**: First-order formula
`a π̂₂ p := ∃ u, v, p = ⟨1, ⟨u, v⟩⟩ ∧ a = v`. -/
noncomputable def zprF {α : Type*} (a p : α) : L_ZF.Formula α :=
  ex₁ (isOneF none ⊓
    ex₁ (ex₁ (ex₁ (isKPairF (some (some none)) (some none) none ⊓
      isKPairF (some (some (some none))) none (some (some (some (some p)))) ⊓
      eqF (some (some (some (some a)))) (some none)))))

/-! ### Ordinals and `ω` in an Arbitrary Model `M ⊨ ZF` -/

/-- `0 := ∅` in `M ⊨ ZF`. -/
@[expose] noncomputable def zfZero (M : Type*) [L_ZF.Structure M] [M ⊨ ZF] : M :=
  zfEmpty M

theorem zfZero_eq_zfEmpty (M : Type*) [L_ZF.Structure M] [M ⊨ ZF] :
    zfZero M = zfEmpty M :=
  rfl

/-- `1 := 0⁺ = {∅}` in `M ⊨ ZF`. -/
@[expose] noncomputable def zfOne (M : Type*) [L_ZF.Structure M] [M ⊨ ZF] : M :=
  zfSucc (zfEmpty M)

section HierarchyInZF

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

theorem zfZero_ne_zfOne : zfZero M ≠ zfOne M := by
  intro h
  rw [zfZero] at h
  have hmem : zfMem (zfEmpty M) (zfOne M) := zfMem_zfSucc.2 (Or.inr rfl)
  exact not_zfMem_zfEmpty (zfEmpty M) (h.symm ▸ hmem)

/-- Von Neumann ordinal predicate `Ord(x)` (Section 4.1, L1265–1269):
`x` is transitive and strictly totally ordered by `∈`. -/
@[expose] def zfIsOrd (x : M) : Prop :=
  (∀ y : M, zfMem y x → zfSubset y x) ∧
  (∀ y z : M, zfMem y x → zfMem z x → y = z ∨ zfMem y z ∨ zfMem z y)

/-- Ordinal ordering `x < y := x ∈ y ∧ Ord(y)` (Section 4.1, L1282). -/
@[expose] def zfOrdLt (x y : M) : Prop :=
  zfMem x y ∧ zfIsOrd y

/-- Ordinal non-strict ordering `x ≤ y := (x ∈ y ∨ x = y) ∧ Ord(x) ∧ Ord(y)`. -/
@[expose] def zfOrdLe (x y : M) : Prop :=
  (zfMem x y ∨ x = y) ∧ zfIsOrd x ∧ zfIsOrd y

/-- Limit ordinal predicate: nonzero ordinal that is not a successor ordinal. -/
@[expose] def zfIsLimitOrd (x : M) : Prop :=
  zfIsOrd x ∧ x ≠ zfEmpty M ∧ ¬ ∃ β : M, zfIsOrd β ∧ x = zfSucc β

/-- Successor-stage operator `WStep(w) := ({0} × P(w)) ∪ ({1} × (w × w))`. -/
@[expose] noncomputable def zfWStep (w : M) : M :=
  zfUnion (zfProd (zfSingleton (zfZero M)) (zfPowerset w))
    (zfProd (zfSingleton (zfOne M)) (zfProd w w))

/-- Semantic predicate `IsWApprox(α, f)` asserting that `f` is a function on `α⁺` satisfying
the recursion equations for `W` up to ordinal `α`. -/
def zfIsWApprox (α f : M) : Prop :=
  zfIsOrd α ∧
  (∀ p : M, zfMem p f → ∃ β : M, zfMem β (zfSucc α) ∧ ∃ w : M, p = zfKPair β w) ∧
  (∀ β : M, zfMem β (zfSucc α) → ∃! w : M, zfMem (zfKPair β w) f) ∧
  zfMem (zfKPair (zfEmpty M) (zfEmpty M)) f ∧
  (∀ β s : M, zfMem β (zfSucc α) → zfMem s (zfSucc α) → s = zfSucc β →
    ∀ w w' : M, zfMem (zfKPair β w) f → zfMem (zfKPair s w') f → w' = zfWStep w) ∧
  (∀ lam : M, zfMem lam (zfSucc α) → zfIsLimitOrd lam →
    ∀ w : M, zfMem (zfKPair lam w) f →
      ∀ u : M, zfMem u w ↔ ∃ β : M, zfMem β lam ∧ ∃ v : M, zfMem (zfKPair β v) f ∧ zfMem u v)

/-! ### Semantic Realization Lemmas for the `L_ZF` Formulas -/

omit hZF in
@[simp]
theorem realize_subsetF {α : Type*} (x y : α) (v : α → M) :
    (subsetF x y).Realize v ↔ zfSubset (v x) (v y) := by
  simp [subsetF, zfSubset_iff]

@[simp]
theorem realize_isEmptyF {α : Type*} (x : α) (v : α → M) :
    (isEmptyF x).Realize v ↔ v x = zfEmpty M := by
  simp [isEmptyF, eq_zfEmpty_iff]

@[simp]
theorem realize_isSuccF {α : Type*} (x s : α) (v : α → M) :
    (isSuccF x s).Realize v ↔ v s = zfSucc (v x) := by
  simp only [isSuccF, realize_all₁, Formula.realize_iff, realize_memF, Formula.realize_sup,
    realize_eqF, Option.elim'_none, Option.elim'_some]
  constructor
  · intro h; exact zf_ext fun c ↦ by rw [h c, zfMem_zfSucc]
  · rintro h c; rw [h, zfMem_zfSucc]

@[simp]
theorem realize_isOneF {α : Type*} (x : α) (v : α → M) :
    (isOneF x).Realize v ↔ v x = zfOne M := by
  simp [isOneF, zfOne]

@[simp]
theorem realize_isUnionF {α : Type*} (x y u : α) (v : α → M) :
    (isUnionF x y u).Realize v ↔ v u = zfUnion (v x) (v y) := by
  simp only [isUnionF, realize_all₁, Formula.realize_iff, realize_memF, Formula.realize_sup,
    Option.elim'_none, Option.elim'_some]
  constructor
  · intro h; exact zf_ext fun c ↦ by rw [h c, zfMem_zfUnion]
  · rintro h c; rw [h, zfMem_zfUnion]

@[simp]
theorem realize_isPowersetF {α : Type*} (x p : α) (v : α → M) :
    (isPowersetF x p).Realize v ↔ v p = zfPowerset (v x) := by
  simp only [isPowersetF, realize_all₁, Formula.realize_iff, realize_memF, realize_subsetF,
    Option.elim'_none, Option.elim'_some]
  constructor
  · intro h; exact zf_ext fun c ↦ by rw [h c, zfMem_zfPowerset]
  · rintro h c; rw [h, zfMem_zfPowerset]

@[simp]
theorem realize_isProdF {α : Type*} (a b p : α) (v : α → M) :
    (isProdF a b p).Realize v ↔ v p = zfProd (v a) (v b) := by
  simp only [isProdF, realize_all₁, Formula.realize_iff, realize_memF, realize_ex₁,
    Formula.realize_inf, realize_isKPairF, Option.elim'_none, Option.elim'_some]
  constructor
  · intro h
    refine zf_ext fun q ↦ ?_
    rw [h q, zfMem_zfProd]
    exact ⟨fun ⟨c, d, ⟨hc, hd⟩, hq⟩ ↦ ⟨c, hc, d, hd, hq⟩,
      fun ⟨c, hc, d, hd, hq⟩ ↦ ⟨c, d, ⟨hc, hd⟩, hq⟩⟩
  · intro h q
    rw [h, zfMem_zfProd]
    exact ⟨fun ⟨c, hc, d, hd, hq⟩ ↦ ⟨c, d, ⟨hc, hd⟩, hq⟩,
      fun ⟨c, d, ⟨hc, hd⟩, hq⟩ ↦ ⟨c, hc, d, hd, hq⟩⟩

omit hZF in
@[simp]
theorem realize_isOrdF {α : Type*} (x : α) (v : α → M) :
    (isOrdF x).Realize v ↔ zfIsOrd (v x) := by
  simp only [isOrdF, Formula.realize_inf, realize_all₁, Formula.realize_imp, realize_memF,
    realize_subsetF, Formula.realize_sup, realize_eqF, Option.elim'_none, Option.elim'_some,
    zfIsOrd]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h y z hy hz
    rcases h y hy z hz with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h y hy z hz
    rcases h y z hy hz with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

@[simp]
theorem realize_isLimitOrdF {α : Type*} (x : α) (v : α → M) :
    (isLimitOrdF x).Realize v ↔ zfIsLimitOrd (v x) := by
  simp [isLimitOrdF, zfIsLimitOrd, and_assoc]

@[simp]
theorem realize_isWStepF {α : Type*} (w w' : α) (v : α → M) :
    (isWStepF w w').Realize v ↔ v w' = zfWStep (v w) := by
  simp only [isWStepF, realize_ex₁, Formula.realize_inf, realize_isEmptyF, realize_isOneF,
    realize_isSingletonF, realize_isPowersetF, realize_isProdF, realize_isUnionF,
    Option.elim'_none, Option.elim'_some, zfWStep, zfZero]
  constructor
  · rintro ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, hw'⟩
    exact hw'
  · intro hw'
    exact ⟨zfEmpty M, rfl, zfOne M, rfl, zfSingleton (zfEmpty M), rfl,
      zfSingleton (zfOne M), rfl, zfPowerset (v w), rfl,
      zfProd (zfSingleton (zfEmpty M)) (zfPowerset (v w)), rfl,
      zfProd (v w) (v w), rfl,
      zfProd (zfSingleton (zfOne M)) (zfProd (v w) (v w)), rfl, hw'⟩

@[simp]
theorem realize_pairMemF {α : Type*} (a b f : α) (v : α → M) :
    (pairMemF a b f).Realize v ↔ zfMem (zfKPair (v a) (v b)) (v f) := by
  simp [pairMemF]

@[simp]
theorem realize_isWApproxF {α : Type*} (a f : α) (v : α → M) :
    (isWApproxF a f).Realize v ↔ zfIsWApprox (v a) (v f) := by
  simp only [isWApproxF, Formula.realize_inf, realize_isOrdF, realize_ex₁, realize_isSuccF,
    realize_all₁, Formula.realize_imp, realize_memF, realize_isKPairF, realize_exUnique₁,
    realize_pairMemF, realize_isEmptyF, realize_isWStepF, realize_isLimitOrdF,
    Formula.realize_iff, Option.elim'_none, Option.elim'_some, zfIsWApprox]
  constructor
  · rintro ⟨hord, s, ⟨⟨⟨⟨⟨rfl, hdom⟩, hfun⟩, ⟨_, rfl, hzero⟩⟩, hsucc⟩, hlim⟩⟩
    refine ⟨hord, ?_, hfun, hzero, ?_, ?_⟩
    · intro p hp
      obtain ⟨β, w, hβ, hp'⟩ := hdom p hp
      exact ⟨β, hβ, w, hp'⟩
    · intro β s' hβ hs' hseq w w' hw hw'
      exact hsucc β hβ s' hs' hseq w hw w' hw'
    · intro lam hlam hlimord w hw u
      rw [hlim lam hlam hlimord w hw u]
  · rintro ⟨hord, hdom, hfun, hzero, hsucc, hlim⟩
    refine ⟨hord, zfSucc (v a), ⟨⟨⟨⟨⟨rfl, ?_⟩, hfun⟩, ⟨zfEmpty M, rfl, hzero⟩⟩, ?_⟩, ?_⟩⟩
    · intro p hp
      obtain ⟨β, hβ, w, hp'⟩ := hdom p hp
      exact ⟨β, w, hβ, hp'⟩
    · intro β hβ s' hs' hseq w hw w' hw'
      exact hsucc β s' hβ hs' hseq w w' hw hw'
    · intro lam hlam hlimord w hw u
      rw [hlim lam hlam hlimord w hw u]

/-! ### Ordinal Theory inside `M ⊨ ZF` -/

theorem zfIsOrd_empty : zfIsOrd (zfEmpty M) :=
  ⟨fun _ h ↦ absurd h (not_zfMem_zfEmpty _), fun _ _ h ↦ absurd h (not_zfMem_zfEmpty _)⟩

theorem zfIsOrd_of_mem {x y : M} (hx : zfIsOrd x) (hyx : zfMem y x) : zfIsOrd y := by
  refine ⟨fun b hby a hab ↦ ?_,
    fun u v huy hvy ↦ hx.2 u v (hx.1 y hyx u huy) (hx.1 y hyx v hvy)⟩
  have hbx : zfMem b x := hx.1 y hyx b hby
  have hax : zfMem a x := hx.1 b hbx a hab
  rcases hx.2 a y hax hyx with rfl | hay | hya
  · exact absurd hby (zfMem_asymm hab)
  · exact hay
  · exact absurd hya (zfMem_no_three_cycle hab hby)

private theorem mem_ord_of_transitive_ssubset {α δ : M} (hα : zfIsOrd α)
    (htrans : ∀ y : M, zfMem y δ → zfSubset y δ) (hsub : zfSubset δ α) (hne : δ ≠ α) :
    zfMem δ α := by
  let S : M := zfSdiff α δ
  have hSne : S ≠ zfEmpty M := by
    intro hS
    apply hne
    refine zf_ext fun u ↦ ⟨fun hu ↦ hsub u hu, fun hu ↦ ?_⟩
    by_contra huδ
    exact not_zfMem_zfEmpty u (hS ▸ zfMem_zfSdiff.2 ⟨hu, huδ⟩)
  rcases zf_foundation S with hemp | ⟨m, hmS, hmin⟩
  · exact absurd hemp hSne
  · obtain ⟨hmα, hmδ⟩ := zfMem_zfSdiff.1 hmS
    have hmeq : m = δ := by
      refine zf_ext fun u ↦ ⟨fun hum ↦ ?_, fun huδ ↦ ?_⟩
      · have huα : zfMem u α := hα.1 m hmα u hum
        by_contra huδ
        exact hmin u (zfMem_zfSdiff.2 ⟨huα, huδ⟩) hum
      · have huα : zfMem u α := hsub u huδ
        rcases hα.2 u m huα hmα with rfl | hum | hmu
        · exact absurd huδ hmδ
        · exact hum
        · exact absurd (htrans u huδ m hmu) hmδ
    exact hmeq ▸ hmα

/-- **Ordinal Trichotomy** inside any model `M ⊨ ZF`. -/
theorem zfOrd_trichotomy {α β : M} (hα : zfIsOrd α) (hβ : zfIsOrd β) :
    α = β ∨ zfMem α β ∨ zfMem β α := by
  let γ : M := zfInter α β
  have hγtrans : ∀ y : M, zfMem y γ → zfSubset y γ := fun y hy u huy ↦ by
    obtain ⟨hyα, hyβ⟩ := zfMem_zfInter.1 hy
    exact zfMem_zfInter.2 ⟨hα.1 y hyα u huy, hβ.1 y hyβ u huy⟩
  have hγα : zfSubset γ α := fun u hu ↦ (zfMem_zfInter.1 hu).1
  have hγβ : zfSubset γ β := fun u hu ↦ (zfMem_zfInter.1 hu).2
  by_cases h1 : γ = α
  · by_cases h2 : γ = β
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (Or.inl (h1 ▸ mem_ord_of_transitive_ssubset hβ hγtrans hγβ h2))
  · by_cases h2 : γ = β
    · exact Or.inr (Or.inr (h2 ▸ mem_ord_of_transitive_ssubset hα hγtrans hγα h1))
    · have hmemα : zfMem γ α := mem_ord_of_transitive_ssubset hα hγtrans hγα h1
      have hmemβ : zfMem γ β := mem_ord_of_transitive_ssubset hβ hγtrans hγβ h2
      exact absurd (zfMem_zfInter.2 ⟨hmemα, hmemβ⟩) (zfMem_irrefl γ)

theorem zfOrd_le_iff_subset {α β : M} (hα : zfIsOrd α) (hβ : zfIsOrd β) :
    zfOrdLe α β ↔ zfSubset α β := by
  constructor
  · rintro ⟨hmem | rfl, _, _⟩
    · exact hβ.1 α hmem
    · exact fun _ h ↦ h
  · intro hsub
    refine ⟨?_, hα, hβ⟩
    rcases zfOrd_trichotomy hα hβ with rfl | hlt | hgt
    · exact Or.inr rfl
    · exact Or.inl hlt
    · exact absurd (hsub β hgt) (zfMem_irrefl β)

theorem zfIsOrd_succ {α : M} (hα : zfIsOrd α) : zfIsOrd (zfSucc α) := by
  refine ⟨fun y hy u huy ↦ ?_, fun y z hy hz ↦ ?_⟩
  · rcases zfMem_zfSucc.1 hy with hyα | rfl
    · exact zfMem_zfSucc.2 (Or.inl (hα.1 y hyα u huy))
    · exact zfMem_zfSucc.2 (Or.inl huy)
  · rcases zfMem_zfSucc.1 hy with hyα | rfl <;> rcases zfMem_zfSucc.1 hz with hzα | rfl
    · exact hα.2 y z hyα hzα
    · exact Or.inr (Or.inl hyα)
    · exact Or.inr (Or.inr hzα)
    · exact Or.inl rfl

theorem zfIsOrd_union {α β : M} (hα : zfIsOrd α) (hβ : zfIsOrd β) :
    zfIsOrd (zfUnion α β) := by
  rcases zfOrd_trichotomy hα hβ with rfl | hlt | hgt
  · have : zfUnion α α = α := zf_ext fun c ↦ by simp
    rwa [this]
  · have : zfUnion α β = β := zf_ext fun c ↦ by
      simp only [zfMem_zfUnion, or_iff_right_iff_imp]
      exact hβ.1 α hlt c
    rwa [this]
  · have : zfUnion α β = α := zf_ext fun c ↦ by
      simp only [zfMem_zfUnion, or_iff_left_iff_imp]
      exact hα.1 β hgt c
    rwa [this]

theorem zfIsOrd_sUnion {S : M} (hS : ∀ α : M, zfMem α S → zfIsOrd α) :
    zfIsOrd (zfSUnion S) := by
  refine ⟨fun y hy u huy ↦ ?_, fun y z hy hz ↦ ?_⟩
  · obtain ⟨α, hαS, hyα⟩ := zfMem_zfSUnion.1 hy
    exact zfMem_zfSUnion.2 ⟨α, hαS, (hS α hαS).1 y hyα u huy⟩
  · obtain ⟨α, hαS, hyα⟩ := zfMem_zfSUnion.1 hy
    obtain ⟨β, hβS, hzβ⟩ := zfMem_zfSUnion.1 hz
    exact zfOrd_trichotomy (zfIsOrd_of_mem (hS α hαS) hyα) (zfIsOrd_of_mem (hS β hβS) hzβ)

/-- Every ordinal in `M ⊨ ZF` is either `0`, a successor ordinal, or a limit ordinal. -/
theorem zfOrd_cases {α : M} (hα : zfIsOrd α) :
    α = zfEmpty M ∨ (∃ β : M, zfIsOrd β ∧ α = zfSucc β) ∨ zfIsLimitOrd α := by
  by_cases h0 : α = zfEmpty M
  · exact Or.inl h0
  · by_cases hs : ∃ β : M, zfIsOrd β ∧ α = zfSucc β
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨hα, h0, hs⟩)

theorem zfIsLimitOrd_mem_succ {lam β : M} (hlam : zfIsLimitOrd lam) (hβ : zfMem β lam) :
    zfMem (zfSucc β) lam := by
  have hβord : zfIsOrd β := zfIsOrd_of_mem hlam.1 hβ
  have hsord : zfIsOrd (zfSucc β) := zfIsOrd_succ hβord
  rcases zfOrd_trichotomy hsord hlam.1 with heq | hlt | hgt
  · exact absurd ⟨β, hβord, heq.symm⟩ hlam.2.2
  · exact hlt
  · rcases zfMem_zfSucc.1 hgt with hlamβ | heq
    · exact absurd hlamβ (zfMem_asymm hβ)
    · exact absurd (heq ▸ hβ) (zfMem_irrefl lam)

theorem zfIsLimitOrd_empty_mem {lam : M} (hlam : zfIsLimitOrd lam) :
    zfMem (zfEmpty M) lam := by
  rcases zfOrd_trichotomy zfIsOrd_empty hlam.1 with heq | hlt | hgt
  · exact absurd heq.symm hlam.2.1
  · exact hlt
  · exact absurd hgt (not_zfMem_zfEmpty lam)

/-- **Least ordinal principle** in `M ⊨ ZF`: any definable nonempty class of ordinals has a
unique least element. -/
theorem zfOrd_exists_least {k : ℕ} (φ : L_ZF.Formula (Fin k ⊕ Unit)) (ps : Fin k → M)
    (hex : ∃ α : M, zfIsOrd α ∧ φ.Realize (Sum.elim ps (fun _ ↦ α))) :
    ∃! α₀ : M, zfIsOrd α₀ ∧ φ.Realize (Sum.elim ps (fun _ ↦ α₀)) ∧
      ∀ β : M, zfIsOrd β → φ.Realize (Sum.elim ps (fun _ ↦ β)) → zfOrdLe α₀ β := by
  obtain ⟨α, hαord, hαφ⟩ := hex
  obtain ⟨S, hS⟩ := zf_specification_n φ ps (zfSucc α)
  have hαS : zfMem α S := (hS α).2 ⟨zfMem_zfSucc.2 (Or.inr rfl), hαφ⟩
  have hSne : S ≠ zfEmpty M := fun h ↦ not_zfMem_zfEmpty α (h ▸ hαS)
  rcases zf_foundation S with hemp | ⟨α₀, hα₀S, hmin⟩
  · exact absurd hemp hSne
  · obtain ⟨hα₀mem, hα₀φ⟩ := (hS α₀).1 hα₀S
    have hα₀ord : zfIsOrd α₀ := zfIsOrd_of_mem (zfIsOrd_succ hαord) hα₀mem
    have hle : ∀ β : M, zfIsOrd β → φ.Realize (Sum.elim ps (fun _ ↦ β)) → zfOrdLe α₀ β := by
      intro β hβord hβφ
      refine ⟨?_, hα₀ord, hβord⟩
      rcases zfOrd_trichotomy hα₀ord hβord with rfl | hlt | hgt
      · exact Or.inr rfl
      · exact Or.inl hlt
      · have hβsucc : zfMem β (zfSucc α) := (zfIsOrd_succ hαord).1 α₀ hα₀mem β hgt
        exact absurd hgt (hmin β ((hS β).2 ⟨hβsucc, hβφ⟩))
    refine ⟨α₀, ⟨hα₀ord, hα₀φ, hle⟩, fun γ ⟨hγord, hγφ, hγle⟩ ↦ ?_⟩
    rcases (hle γ hγord hγφ).1 with h1 | h1
    · rcases (hγle α₀ hα₀ord hα₀φ).1 with h2 | h2
      · exact absurd h2 (zfMem_asymm h1)
      · exact h2
    · exact h1.symm

/-- **Transfinite induction** for first-order definable properties of ordinals in `M ⊨ ZF`. -/
theorem zfOrd_induction {k : ℕ} (φ : L_ZF.Formula (Fin k ⊕ Unit)) (ps : Fin k → M)
    (hstep : ∀ α : M, zfIsOrd α →
      (∀ β : M, zfMem β α → φ.Realize (Sum.elim ps (fun _ ↦ β))) →
      φ.Realize (Sum.elim ps (fun _ ↦ α))) :
    ∀ α : M, zfIsOrd α → φ.Realize (Sum.elim ps (fun _ ↦ α)) := by
  intro α hαord
  by_contra hnot
  obtain ⟨α₀, ⟨hα₀ord, hα₀not, hleast⟩, _⟩ :=
    zfOrd_exists_least φ.not ps ⟨α, hαord, hnot⟩
  have hprev : ∀ β : M, zfMem β α₀ → φ.Realize (Sum.elim ps (fun _ ↦ β)) := by
    intro β hβα₀
    by_contra hβnot
    have hle := hleast β (zfIsOrd_of_mem hα₀ord hβα₀) hβnot
    rcases hle.1 with h1 | h1
    · exact zfMem_asymm hβα₀ h1
    · exact zfMem_irrefl α₀ (h1 ▸ hβα₀)
  exact hα₀not (hstep α₀ hα₀ord hprev)

/-! ### Finite Ordinals `ω` Inside `M ⊨ ZF` (Needed for ZFP Infinity S4) -/

/-- Existence of the least inductive set `ω` inside any model `M ⊨ ZF`. -/
theorem zfOmega_exists :
    ∃ ω : M, zfIsOrd ω ∧ zfMem (zfEmpty M) ω ∧
      (∀ n : M, zfMem n ω → zfMem (zfSucc n) ω) ∧
      (∀ n : M, zfMem n ω → n = zfEmpty M ∨ ∃ k : M, zfMem k ω ∧ n = zfSucc k) := by
  obtain ⟨I, ⟨z, hzI, hzemp⟩, hind⟩ := zf_infinity_exists (M := M)
  have hz0 : z = zfEmpty M := eq_zfEmpty_iff.2 hzemp
  subst hz0
  have hIsucc : ∀ x : M, zfMem x I → zfMem (zfSucc x) I := by
    intro x hxI
    obtain ⟨s, hsI, hs⟩ := hind x hxI
    have hseq : s = zfSucc x := zf_ext fun c ↦ by rw [hs c, zfMem_zfSucc]
    exact hseq ▸ hsI
  -- `ω = {n ∈ I | ∀ J, J ⊆ I → ∅ ∈ J → (∀ x ∈ J, x⁺ ∈ J) → n ∈ J}`
  let isIndSubF : L_ZF.Formula (Option (Fin 1 ⊕ Unit)) :=
    subsetF none (some (.inl 0)) ⊓
    ex₁ (isEmptyF none ⊓ memF none (some none)) ⊓
    all₁ ((memF none (some none)).imp
      (ex₁ (isSuccF (some none) none ⊓ memF none (some (some none)))))
  let inOmegaF : L_ZF.Formula (Fin 1 ⊕ Unit) :=
    all₁ (isIndSubF.imp (memF (some (.inr ())) none))
  obtain ⟨ω, hω⟩ := zf_specification_n inOmegaF ![I] I
  have hω_iff : ∀ n : M, zfMem n ω ↔
      zfMem n I ∧ ∀ J : M, zfSubset J I → zfMem (zfEmpty M) J →
        (∀ x : M, zfMem x J → zfMem (zfSucc x) J) → zfMem n J := by
    intro n
    rw [hω n]
    simp [inOmegaF, isIndSubF]
  have hω_sub_I : zfSubset ω I := fun n hn ↦ (hω_iff n).1 hn |>.1
  have h0_mem : zfMem (zfEmpty M) ω :=
    (hω_iff _).2 ⟨hzI, fun _ _ h0J _ ↦ h0J⟩
  have hsucc_mem : ∀ n : M, zfMem n ω → zfMem (zfSucc n) ω := by
    intro n hn
    refine (hω_iff _).2 ⟨hIsucc n (hω_sub_I n hn), fun J hJI h0J hsJ ↦ ?_⟩
    exact hsJ n ((hω_iff n).1 hn |>.2 J hJI h0J hsJ)
  -- Helper: induction on `ω` for any definable predicate `ψ`
  have hω_ind : ∀ (k : ℕ) (ψ : L_ZF.Formula (Fin k ⊕ Unit)) (ps : Fin k → M),
      ψ.Realize (Sum.elim ps (fun _ ↦ zfEmpty M)) →
      (∀ n : M, zfMem n ω → ψ.Realize (Sum.elim ps (fun _ ↦ n)) →
        ψ.Realize (Sum.elim ps (fun _ ↦ zfSucc n))) →
      ∀ n : M, zfMem n ω → ψ.Realize (Sum.elim ps (fun _ ↦ n)) := by
    intro k ψ ps hbase hstep n hn
    obtain ⟨J, hJ⟩ := zf_specification_n ψ ps ω
    have hJI : zfSubset J I := fun x hx ↦ hω_sub_I x ((hJ x).1 hx).1
    have h0J : zfMem (zfEmpty M) J := (hJ _).2 ⟨h0_mem, hbase⟩
    have hsJ : ∀ x : M, zfMem x J → zfMem (zfSucc x) J := by
      intro x hx
      obtain ⟨hxω, hxψ⟩ := (hJ x).1 hx
      exact (hJ _).2 ⟨hsucc_mem x hxω, hstep x hxω hxψ⟩
    exact ((hJ n).1 ((hω_iff n).1 hn |>.2 J hJI h0J hsJ)).2
  -- Every `n ∈ ω` is an ordinal and a subset of `ω`, and is `0` or `k⁺` for some `k ∈ ω`.
  have hord_mem : ∀ n : M, zfMem n ω → zfIsOrd n := by
    have h := hω_ind 0 (isOrdF (.inr ())) Fin.elim0
      (by simpa using zfIsOrd_empty)
      (fun n _ hn ↦ by simpa using zfIsOrd_succ (by simpa using hn))
    intro n hn; simpa using h n hn
  have hsub_mem : ∀ n : M, zfMem n ω → zfSubset n ω := by
    have h := hω_ind 1 (subsetF (.inr ()) (.inl 0)) ![ω]
      (by simp [zfSubset_iff])
      (fun n hnω hsub ↦ by
        simp only [realize_subsetF, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero] at hsub ⊢
        intro u hu
        rcases zfMem_zfSucc.1 hu with hun | rfl
        · exact hsub u hun
        · exact hnω)
    intro n hn; simpa using h n hn
  have hcases_mem : ∀ n : M, zfMem n ω →
      n = zfEmpty M ∨ ∃ k : M, zfMem k ω ∧ n = zfSucc k := by
    let ψ : L_ZF.Formula (Fin 1 ⊕ Unit) :=
      isEmptyF (.inr ()) ⊔ ex₁ (memF none (some (.inl 0)) ⊓ isSuccF none (some (.inr ())))
    have h := hω_ind 1 ψ ![ω]
      (by simp [ψ])
      (fun n hnω _ ↦ by
        simp only [ψ, Formula.realize_sup, realize_isEmptyF, realize_ex₁, Formula.realize_inf,
          realize_memF, realize_isSuccF, Option.elim'_none, Option.elim'_some, Sum.elim_inr,
          Sum.elim_inl, Matrix.cons_val_zero]
        exact Or.inr ⟨n, hnω, rfl⟩)
    intro n hn; simpa [ψ] using h n hn
  have hω_ord : zfIsOrd ω :=
    ⟨hsub_mem, fun y z hy hz ↦ zfOrd_trichotomy (hord_mem y hy) (hord_mem z hz)⟩
  exact ⟨ω, hω_ord, h0_mem, hsucc_mem, hcases_mem⟩

end HierarchyInZF

/-- The set `ω` of finite von Neumann ordinals inside `M ⊨ ZF`. -/
noncomputable def zfOmega (M : Type*) [L_ZF.Structure M] [M ⊨ ZF] : M :=
  (zfOmega_exists (M := M)).choose

section HierarchyInZFOps

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

theorem zfIsOrd_zfOmega : zfIsOrd (zfOmega M) :=
  (zfOmega_exists (M := M)).choose_spec.1

theorem zfEmpty_mem_zfOmega : zfMem (zfEmpty M) (zfOmega M) :=
  (zfOmega_exists (M := M)).choose_spec.2.1

theorem zfSucc_mem_zfOmega {n : M} (hn : zfMem n (zfOmega M)) :
    zfMem (zfSucc n) (zfOmega M) :=
  (zfOmega_exists (M := M)).choose_spec.2.2.1 n hn

theorem zfOmega_cases {n : M} (hn : zfMem n (zfOmega M)) :
    n = zfEmpty M ∨ ∃ k : M, zfMem k (zfOmega M) ∧ n = zfSucc k :=
  (zfOmega_exists (M := M)).choose_spec.2.2.2 n hn

/-! ### Transfinite Recursion for `W` Inside `M ⊨ ZF` (Definition 4.1) -/

/-- Agreement of two `W`-approximations on their common domain. -/
theorem zfIsWApprox_agree {α β f g : M} (hf : zfIsWApprox α f) (hg : zfIsWApprox β g)
    {γ w₁ w₂ : M} (hγα : zfMem γ (zfSucc α)) (hγβ : zfMem γ (zfSucc β))
    (hw₁ : zfMem (zfKPair γ w₁) f) (hw₂ : zfMem (zfKPair γ w₂) g) :
    w₁ = w₂ := by
  -- Prove by ordinal induction on `γ` using `zfOrd_induction`!
  let agreeF : L_ZF.Formula (Fin 4 ⊕ Unit) :=
    (memF (.inr ()) (.inl 0)).imp
      ((memF (.inr ()) (.inl 1)).imp
        (all₁ ((pairMemF (some (.inr ())) none (some (.inl 2))).imp
          (all₁ ((pairMemF (some (some (.inr ()))) none (some (some (.inl 3)))).imp
            (eqF (some none) none))))))
  have hrec := zfOrd_induction agreeF ![zfSucc α, zfSucc β, f, g] (fun δ hδord ih ↦ by
    simp only [agreeF, Formula.realize_imp, realize_memF, realize_all₁, realize_pairMemF,
      realize_eqF, Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    intro hδα hδβ u₁ hu₁ u₂ hu₂
    have ih' : ∀ η : M, zfMem η δ → ∀ v₁ v₂ : M,
        zfMem (zfKPair η v₁) f → zfMem (zfKPair η v₂) g → v₁ = v₂ := by
      intro η hηδ v₁ v₂ hv₁ hv₂
      have hηα : zfMem η (zfSucc α) := (zfIsOrd_succ hf.1).1 δ hδα η hηδ
      have hηβ : zfMem η (zfSucc β) := (zfIsOrd_succ hg.1).1 δ hδβ η hηδ
      have hη := ih η hηδ
      simp only [agreeF, Formula.realize_imp, realize_memF, realize_all₁, realize_pairMemF,
        realize_eqF, Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hη
      exact hη hηα hηβ v₁ hv₁ v₂ hv₂
    rcases zfOrd_cases hδord with rfl | ⟨η, _, rfl⟩ | hlim
    · have h1 := (hf.2.2.1 (zfEmpty M) hδα).choose_spec.2
      have h2 := (hg.2.2.1 (zfEmpty M) hδβ).choose_spec.2
      exact (h1 u₁ hu₁).trans (h1 _ hf.2.2.2.1).symm |>.trans
        ((h2 _ hg.2.2.2.1).trans (h2 u₂ hu₂).symm)
    · have hηδ : zfMem η (zfSucc η) := zfMem_zfSucc.2 (Or.inr rfl)
      have hηα : zfMem η (zfSucc α) := (zfIsOrd_succ hf.1).1 (zfSucc η) hδα η hηδ
      have hηβ : zfMem η (zfSucc β) := (zfIsOrd_succ hg.1).1 (zfSucc η) hδβ η hηδ
      obtain ⟨v₁, hv₁, _⟩ := hf.2.2.1 η hηα
      obtain ⟨v₂, hv₂, _⟩ := hg.2.2.1 η hηβ
      have hveq : v₁ = v₂ := ih' η hηδ v₁ v₂ hv₁ hv₂
      rw [hf.2.2.2.2.1 η (zfSucc η) hηα hδα rfl v₁ u₁ hv₁ hu₁,
          hg.2.2.2.2.1 η (zfSucc η) hηβ hδβ rfl v₂ u₂ hv₂ hu₂, hveq]
    · refine zf_ext fun x ↦ ?_
      rw [hf.2.2.2.2.2 δ hδα hlim u₁ hu₁ x, hg.2.2.2.2.2 δ hδβ hlim u₂ hu₂ x]
      constructor
      · rintro ⟨η, hηδ, v₁, hv₁, hxv₁⟩
        have hηβ : zfMem η (zfSucc β) := (zfIsOrd_succ hg.1).1 δ hδβ η hηδ
        obtain ⟨v₂, hv₂, _⟩ := hg.2.2.1 η hηβ
        exact ⟨η, hηδ, v₂, hv₂, ih' η hηδ v₁ v₂ hv₁ hv₂ ▸ hxv₁⟩
      · rintro ⟨η, hηδ, v₂, hv₂, hxv₂⟩
        have hηα : zfMem η (zfSucc α) := (zfIsOrd_succ hf.1).1 δ hδα η hηδ
        obtain ⟨v₁, hv₁, _⟩ := hf.2.2.1 η hηα
        exact ⟨η, hηδ, v₁, hv₁, (ih' η hηδ v₁ v₂ hv₁ hv₂).symm ▸ hxv₂⟩)
  have hγord : zfIsOrd γ := zfIsOrd_of_mem (zfIsOrd_succ hf.1) hγα
  have hres := hrec γ hγord
  simp only [agreeF, Formula.realize_imp, realize_memF, realize_all₁, realize_pairMemF,
    realize_eqF, Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  exact hres hγα hγβ w₁ hw₁ w₂ hw₂

/-- Uniqueness of the `W`-approximation on `α⁺`. -/
theorem zfIsWApprox_unique {α f g : M} (hf : zfIsWApprox α f) (hg : zfIsWApprox α g) :
    f = g := by
  refine zf_ext fun p ↦ ⟨fun hpf ↦ ?_, fun hpg ↦ ?_⟩
  · obtain ⟨β, hβ, w₁, rfl⟩ := hf.2.1 p hpf
    obtain ⟨w₂, hw₂, _⟩ := hg.2.2.1 β hβ
    exact (zfIsWApprox_agree hf hg hβ hβ hpf hw₂).symm ▸ hw₂
  · obtain ⟨β, hβ, w₂, rfl⟩ := hg.2.1 p hpg
    obtain ⟨w₁, hw₁, _⟩ := hf.2.2.1 β hβ
    exact (zfIsWApprox_agree hf hg hβ hβ hw₁ hpg) ▸ hw₁

/-- Existence and uniqueness of the `W`-approximation for every ordinal `α` in `M ⊨ ZF`
(Transfinite Recursion Theorem for `W`). -/
theorem zfIsWApprox_existsUnique {α : M} (hα : zfIsOrd α) :
    ∃! f : M, zfIsWApprox α f := by
  have hex : ∀ γ : M, zfIsOrd γ → ∃ f : M, zfIsWApprox γ f := by
    let hasApproxF : L_ZF.Formula (Fin 0 ⊕ Unit) := ex₁ (isWApproxF (some (.inr ())) none)
    have h := zfOrd_induction (M := M) hasApproxF Fin.elim0 (fun δ hδord ih ↦ by
      simp only [hasApproxF, realize_ex₁, realize_isWApproxF, Option.elim'_none,
        Option.elim'_some, Sum.elim_inr] at ih ⊢
      rcases zfOrd_cases hδord with rfl | ⟨η, hηord, rfl⟩ | hlim
      · -- Case `δ = 0`: `f = {⟨0, 0⟩}`
        refine ⟨zfSingleton (zfKPair (zfEmpty M) (zfEmpty M)), hδord, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rw [zfMem_zfSingleton.1 hp]
          exact ⟨zfEmpty M, zfMem_zfSucc.2 (Or.inr rfl), zfEmpty M, rfl⟩
        · intro β hβ
          have hβ0 : β = zfEmpty M := by
            rcases zfMem_zfSucc.1 hβ with h | h
            · exact absurd h (not_zfMem_zfEmpty β)
            · exact h
          subst hβ0
          refine ⟨zfEmpty M, zfMem_zfSingleton.2 rfl, fun w hw ↦ ?_⟩
          exact (zfKPair_inj.1 (zfMem_zfSingleton.1 hw)).2
        · exact zfMem_zfSingleton.2 rfl
        · intro β s hβ hs hseq
          rcases zfMem_zfSucc.1 hs with h | rfl
          · exact absurd h (not_zfMem_zfEmpty s)
          · exact absurd (zfMem_zfSucc.2 (Or.inr rfl)) (hseq ▸ not_zfMem_zfEmpty β)
        · intro lam hlam hlimord
          rcases zfMem_zfSucc.1 hlam with h | rfl
          · exact absurd h (not_zfMem_zfEmpty lam)
          · exact absurd rfl hlimord.2.1
      · -- Case `δ = η⁺`: extend `f_η` by `⟨η⁺, WStep(f_η(η))⟩`
        have hηδ : zfMem η (zfSucc η) := zfMem_zfSucc.2 (Or.inr rfl)
        obtain ⟨fη, hfη⟩ := ih η hηδ
        obtain ⟨wη, hwη, huniqη⟩ := hfη.2.2.1 η (zfMem_zfSucc.2 (Or.inr rfl))
        let f' : M := zfUnion fη (zfSingleton (zfKPair (zfSucc η) (zfWStep wη)))
        refine ⟨f', hδord, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases zfMem_zfUnion.1 hp with hpfη | hps
          · obtain ⟨β, hβ, w, rfl⟩ := hfη.2.1 p hpfη
            exact ⟨β, zfMem_zfSucc.2 (Or.inl hβ), w, rfl⟩
          · rw [zfMem_zfSingleton.1 hps]
            exact ⟨zfSucc η, zfMem_zfSucc.2 (Or.inr rfl), zfWStep wη, rfl⟩
        · intro β hβ
          rcases zfMem_zfSucc.1 hβ with hβη | rfl
          · obtain ⟨w, hw, hwu⟩ := hfη.2.2.1 β hβη
            refine ⟨w, zfMem_zfUnion.2 (Or.inl hw), fun w' hw' ↦ ?_⟩
            rcases zfMem_zfUnion.1 hw' with h1 | h2
            · exact hwu w' h1
            · have heq := (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1
              exact absurd (heq ▸ hβη) (zfMem_irrefl (zfSucc η))
          · refine ⟨zfWStep wη, zfMem_zfUnion.2 (Or.inr (zfMem_zfSingleton.2 rfl)),
              fun w' hw' ↦ ?_⟩
            rcases zfMem_zfUnion.1 hw' with h1 | h2
            · obtain ⟨γ, hγ, _, hpair⟩ := hfη.2.1 _ h1
              have heq := (zfKPair_inj.1 hpair).1
              exact absurd (heq ▸ hγ) (zfMem_irrefl (zfSucc η))
            · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2
        · exact zfMem_zfUnion.2 (Or.inl hfη.2.2.2.1)
        · intro β s hβ hs hseq w w' hw hw'
          rcases zfMem_zfSucc.1 hs with hsη | rfl
          · have hβs : zfMem β s := hseq ▸ zfMem_zfSucc.2 (Or.inr rfl)
            have hβη : zfMem β (zfSucc η) := (zfIsOrd_succ hηord).1 s hsη β hβs
            have hwf : zfMem (zfKPair β w) fη := by
              rcases zfMem_zfUnion.1 hw with h1 | h2
              · exact h1
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβη)
                  (zfMem_irrefl (zfSucc η))
            have hw'f : zfMem (zfKPair s w') fη := by
              rcases zfMem_zfUnion.1 hw' with h1 | h2
              · exact h1
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hsη)
                  (zfMem_irrefl (zfSucc η))
            exact hfη.2.2.2.2.1 β s hβη hsη hseq w w' hwf hw'f
          · -- `s = η⁺ = β⁺`, so `β = η`
            have hβord : zfIsOrd β := zfIsOrd_of_mem (zfIsOrd_succ hδord) hβ
            have hβηeq : β = η := by
              rcases zfOrd_trichotomy hβord hηord with rfl | hlt | hgt
              · rfl
              · have h1 : zfMem η (zfSucc β) := hseq ▸ zfMem_zfSucc.2 (Or.inr rfl)
                rcases zfMem_zfSucc.1 h1 with h2 | heq
                · exact absurd h2 (zfMem_asymm hlt)
                · exact absurd (heq ▸ hlt) (zfMem_irrefl η)
              · have h1 : zfMem β (zfSucc η) := hseq.symm ▸ zfMem_zfSucc.2 (Or.inr rfl)
                rcases zfMem_zfSucc.1 h1 with h2 | heq
                · exact absurd h2 (zfMem_asymm hgt)
                · exact absurd (heq ▸ hgt) (zfMem_irrefl β)
            subst hβηeq
            have hwf : zfMem (zfKPair β w) fη := by
              rcases zfMem_zfUnion.1 hw with h1 | h2
              · exact h1
              · have heq : β = zfSucc β := (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1
                have hmem : zfMem β (zfSucc β) := zfMem_zfSucc.2 (Or.inr rfl)
                exact absurd (heq ▸ hmem) (zfMem_irrefl (zfSucc β))
            have hweq : w = wη := huniqη w hwf
            have hw'eq : w' = zfWStep wη := by
              rcases zfMem_zfUnion.1 hw' with h1 | h2
              · obtain ⟨γ, hγ, _, hpair⟩ := hfη.2.1 _ h1
                exact absurd ((zfKPair_inj.1 hpair).1 ▸ hγ) (zfMem_irrefl (zfSucc β))
              · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2
            rw [hw'eq, hweq]
        · intro lam hlam hlimord w hw u
          rcases zfMem_zfSucc.1 hlam with hlamη | rfl
          · have hwf : zfMem (zfKPair lam w) fη := by
              rcases zfMem_zfUnion.1 hw with h1 | h2
              · exact h1
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hlamη)
                  (zfMem_irrefl (zfSucc η))
            rw [hfη.2.2.2.2.2 lam hlamη hlimord w hwf u]
            constructor
            · rintro ⟨β, hβ, v, hv, huv⟩
              exact ⟨β, hβ, v, zfMem_zfUnion.2 (Or.inl hv), huv⟩
            · rintro ⟨β, hβ, v, hv, huv⟩
              have hβη : zfMem β (zfSucc η) := (zfIsOrd_succ hηord).1 lam hlamη β hβ
              rcases zfMem_zfUnion.1 hv with h1 | h2
              · exact ⟨β, hβ, v, h1, huv⟩
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβη)
                  (zfMem_irrefl (zfSucc η))
          · exact absurd ⟨η, hηord, rfl⟩ hlimord.2.2
      · -- Case `δ` is a limit ordinal: glue `{f_η | η ∈ δ}` via Replacement
        have huniq_ih : ∀ η : M, zfMem η δ → ∃! fη : M, zfIsWApprox η fη := fun η hη ↦ by
          obtain ⟨fη, hfη⟩ := ih η hη
          exact ⟨fη, hfη, fun g hg ↦ zfIsWApprox_unique hg hfη⟩
        obtain ⟨F, hF⟩ := zf_replacement_n (isWApproxF (.inr 0) (.inr 1)) Fin.elim0 δ
          (fun η hη ↦ by simpa using huniq_ih η hη)
        let g : M := zfSUnion F
        have hg_mem : ∀ p : M, zfMem p g ↔
            ∃ η : M, zfMem η δ ∧ ∃ fη : M, zfIsWApprox η fη ∧ zfMem p fη := by
          intro p
          rw [zfMem_zfSUnion]
          constructor
          · rintro ⟨fη, hfηF, hpfη⟩
            obtain ⟨η, hηδ, hfη⟩ := (hF fη).1 hfηF
            exact ⟨η, hηδ, fη, by simpa using hfη, hpfη⟩
          · rintro ⟨η, hηδ, fη, hfη, hpfη⟩
            exact ⟨fη, (hF fη).2 ⟨η, hηδ, by simpa using hfη⟩, hpfη⟩
        have hg_fun : ∀ β : M, zfMem β δ → ∃! w : M, zfMem (zfKPair β w) g := by
          intro β hβδ
          obtain ⟨fβ, hfβ⟩ := ih β hβδ
          obtain ⟨w, hw, _⟩ := hfβ.2.2.1 β (zfMem_zfSucc.2 (Or.inr rfl))
          refine ⟨w, (hg_mem _).2 ⟨β, hβδ, fβ, hfβ, hw⟩, fun w' hw' ↦ ?_⟩
          obtain ⟨η, _, fη, hfη, hw'η⟩ := (hg_mem _).1 hw'
          obtain ⟨β', hβ'η, _, hpair⟩ := hfη.2.1 _ hw'η
          have hβeq := (zfKPair_inj.1 hpair).1
          exact zfIsWApprox_agree hfη hfβ (hβeq ▸ hβ'η) (zfMem_zfSucc.2 (Or.inr rfl)) hw'η hw
        obtain ⟨U, hU⟩ := zf_replacement_n (pairMemF (.inr 0) (.inr 1) (.inl 0)) ![g] δ
          (fun β hβ ↦ by simpa using hg_fun β hβ)
        let wlam : M := zfSUnion U
        have hwlam_mem : ∀ u : M, zfMem u wlam ↔
            ∃ β : M, zfMem β δ ∧ ∃ v : M, zfMem (zfKPair β v) g ∧ zfMem u v := by
          intro u
          rw [zfMem_zfSUnion]
          constructor
          · rintro ⟨v, hvU, huv⟩
            obtain ⟨β, hβδ, hv⟩ := (hU v).1 hvU
            exact ⟨β, hβδ, v, by simpa using hv, huv⟩
          · rintro ⟨β, hβδ, v, hv, huv⟩
            exact ⟨v, (hU v).2 ⟨β, hβδ, by simpa using hv⟩, huv⟩
        let f' : M := zfUnion g (zfSingleton (zfKPair δ wlam))
        have hg_sub_dom : ∀ p : M, zfMem p g → ∃ β : M, zfMem β δ ∧ ∃ w : M, p = zfKPair β w := by
          intro p hpg
          obtain ⟨η, hηδ, fη, hfη, hpfη⟩ := (hg_mem p).1 hpg
          obtain ⟨β, hβη, w, rfl⟩ := hfη.2.1 p hpfη
          have hβδ : zfMem β δ := by
            rcases zfMem_zfSucc.1 hβη with h | rfl
            · exact hδord.1 η hηδ β h
            · exact hηδ
          exact ⟨β, hβδ, w, rfl⟩
        refine ⟨f', hδord, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases zfMem_zfUnion.1 hp with hpg | hps
          · obtain ⟨β, hβδ, w, rfl⟩ := hg_sub_dom p hpg
            exact ⟨β, zfMem_zfSucc.2 (Or.inl hβδ), w, rfl⟩
          · rw [zfMem_zfSingleton.1 hps]
            exact ⟨δ, zfMem_zfSucc.2 (Or.inr rfl), wlam, rfl⟩
        · intro β hβ
          rcases zfMem_zfSucc.1 hβ with hβδ | hβeq
          · obtain ⟨w, hw, hwu⟩ := hg_fun β hβδ
            refine ⟨w, zfMem_zfUnion.2 (Or.inl hw), fun w' hw' ↦ ?_⟩
            rcases zfMem_zfUnion.1 hw' with h1 | h2
            · exact hwu w' h1
            · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβδ) (zfMem_irrefl δ)
          · rw [hβeq]
            refine ⟨wlam, zfMem_zfUnion.2 (Or.inr (zfMem_zfSingleton.2 rfl)), fun w' hw' ↦ ?_⟩
            rcases zfMem_zfUnion.1 hw' with h1 | h2
            · obtain ⟨γ, hγδ, _, hpair⟩ := hg_sub_dom _ h1
              exact absurd ((zfKPair_inj.1 hpair).1 ▸ hγδ) (zfMem_irrefl δ)
            · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2
        · have h0δ : zfMem (zfEmpty M) δ := zfIsLimitOrd_empty_mem hlim
          obtain ⟨f0, hf0⟩ := ih (zfEmpty M) h0δ
          exact zfMem_zfUnion.2 (Or.inl ((hg_mem _).2 ⟨zfEmpty M, h0δ, f0, hf0, hf0.2.2.2.1⟩))
        · intro β s hβ hs hseq w w' hw hw'
          have hsδ : zfMem s δ := by
            rcases zfMem_zfSucc.1 hs with h | rfl
            · exact h
            · exact absurd ⟨β, zfIsOrd_of_mem (zfIsOrd_succ hδord) hβ, hseq⟩ hlim.2.2
          have hβs : zfMem β s := hseq ▸ zfMem_zfSucc.2 (Or.inr rfl)
          have hβδ : zfMem β δ := hδord.1 s hsδ β hβs
          obtain ⟨fs, hfs⟩ := ih s hsδ
          have hwg : zfMem (zfKPair β w) g := by
            rcases zfMem_zfUnion.1 hw with h1 | h2
            · exact h1
            · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβδ) (zfMem_irrefl δ)
          have hw'g : zfMem (zfKPair s w') g := by
            rcases zfMem_zfUnion.1 hw' with h1 | h2
            · exact h1
            · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hsδ) (zfMem_irrefl δ)
          obtain ⟨w₁, hw₁, _⟩ := hfs.2.2.1 β (zfMem_zfSucc.2 (Or.inl hβs))
          obtain ⟨w₂, hw₂, _⟩ := hfs.2.2.1 s (zfMem_zfSucc.2 (Or.inr rfl))
          have hw_eq : w = w₁ := (hg_fun β hβδ).choose_spec.2 w hwg |>.trans
            ((hg_fun β hβδ).choose_spec.2 w₁ ((hg_mem _).2 ⟨s, hsδ, fs, hfs, hw₁⟩)).symm
          have hw'_eq : w' = w₂ := (hg_fun s hsδ).choose_spec.2 w' hw'g |>.trans
            ((hg_fun s hsδ).choose_spec.2 w₂ ((hg_mem _).2 ⟨s, hsδ, fs, hfs, hw₂⟩)).symm
          rw [hw_eq, hw'_eq]
          exact hfs.2.2.2.2.1 β s (zfMem_zfSucc.2 (Or.inl hβs)) (zfMem_zfSucc.2 (Or.inr rfl))
            hseq w₁ w₂ hw₁ hw₂
        · intro lam hlam hlimord w hw u
          rcases zfMem_zfSucc.1 hlam with hlamδ | hlameq
          · obtain ⟨flam, hflam⟩ := ih lam hlamδ
            have hwg : zfMem (zfKPair lam w) g := by
              rcases zfMem_zfUnion.1 hw with h1 | h2
              · exact h1
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hlamδ) (zfMem_irrefl δ)
            obtain ⟨w₁, hw₁, _⟩ := hflam.2.2.1 lam (zfMem_zfSucc.2 (Or.inr rfl))
            have hweq : w = w₁ := (hg_fun lam hlamδ).choose_spec.2 w hwg |>.trans
              ((hg_fun lam hlamδ).choose_spec.2 w₁
                ((hg_mem _).2 ⟨lam, hlamδ, flam, hflam, hw₁⟩)).symm
            rw [hweq, hflam.2.2.2.2.2 lam (zfMem_zfSucc.2 (Or.inr rfl)) hlimord w₁ hw₁ u]
            constructor
            · rintro ⟨β, hβlam, v, hv, huv⟩
              exact ⟨β, hβlam, v,
                zfMem_zfUnion.2 (Or.inl ((hg_mem _).2 ⟨lam, hlamδ, flam, hflam, hv⟩)), huv⟩
            · rintro ⟨β, hβlam, v, hv, huv⟩
              have hβδ : zfMem β δ := hδord.1 lam hlamδ β hβlam
              have hvg : zfMem (zfKPair β v) g := by
                rcases zfMem_zfUnion.1 hv with h1 | h2
                · exact h1
                · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβδ) (zfMem_irrefl δ)
              obtain ⟨v₁, hv₁, _⟩ := hflam.2.2.1 β (zfMem_zfSucc.2 (Or.inl hβlam))
              have hveq : v = v₁ := (hg_fun β hβδ).choose_spec.2 v hvg |>.trans
                ((hg_fun β hβδ).choose_spec.2 v₁
                  ((hg_mem _).2 ⟨lam, hlamδ, flam, hflam, hv₁⟩)).symm
              exact ⟨β, hβlam, v₁, hv₁, hveq ▸ huv⟩
          · rw [hlameq] at hw ⊢
            have hweq : w = wlam := by
              rcases zfMem_zfUnion.1 hw with h1 | h2
              · obtain ⟨γ, hγδ, _, hpair⟩ := hg_sub_dom _ h1
                exact absurd ((zfKPair_inj.1 hpair).1 ▸ hγδ) (zfMem_irrefl δ)
              · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2
            rw [hweq, hwlam_mem u]
            constructor
            · rintro ⟨β, hβδ, v, hv, huv⟩
              exact ⟨β, hβδ, v, zfMem_zfUnion.2 (Or.inl hv), huv⟩
            · rintro ⟨β, hβδ, v, hv, huv⟩
              rcases zfMem_zfUnion.1 hv with h1 | h2
              · exact ⟨β, hβδ, v, h1, huv⟩
              · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hβδ) (zfMem_irrefl δ)
      )
    intro γ hγ
    simpa [hasApproxF] using h γ hγ
  obtain ⟨f, hf⟩ := hex α hα
  exact ⟨f, hf, fun g hg ↦ zfIsWApprox_unique hg hf⟩

/-- **Definition 4.1**: The cumulative hierarchy tier `W_α` for an ordinal `α` inside `M ⊨ ZF`
(defaulting to `∅` when `α` is not an ordinal). -/
noncomputable def zfW (α : M) : M := by
  classical
  exact if hα : zfIsOrd α then
    let f := (zfIsWApprox_existsUnique hα).choose
    let hf := (zfIsWApprox_existsUnique hα).choose_spec.1
    (hf.2.2.1 α (zfMem_zfSucc.2 (Or.inr rfl))).choose
  else zfEmpty M

theorem zfW_spec {α f w : M} (hf : zfIsWApprox α f) (hw : zfMem (zfKPair α w) f) :
    zfW α = w := by
  classical
  have hα : zfIsOrd α := hf.1
  simp only [zfW, dite_eq_left_of_eq_true (eq_true hα)]
  have hchoose := (zfIsWApprox_existsUnique hα).choose_spec.1
  have hw0 := (hchoose.2.2.1 α (zfMem_zfSucc.2 (Or.inr rfl))).choose_spec.1
  exact zfIsWApprox_agree hchoose hf (zfMem_zfSucc.2 (Or.inr rfl))
    (zfMem_zfSucc.2 (Or.inr rfl)) hw0 hw

theorem zfW_spec_of_mem {α β f w : M} (hf : zfIsWApprox α f) (hβ : zfMem β (zfSucc α))
    (hw : zfMem (zfKPair β w) f) : zfW β = w := by
  have hβord : zfIsOrd β := zfIsOrd_of_mem (zfIsOrd_succ hf.1) hβ
  obtain ⟨fβ, hfβ, _⟩ := zfIsWApprox_existsUnique hβord
  obtain ⟨wβ, hwβ, _⟩ := hfβ.2.2.1 β (zfMem_zfSucc.2 (Or.inr rfl))
  have heq : wβ = w := zfIsWApprox_agree hfβ hf (zfMem_zfSucc.2 (Or.inr rfl)) hβ hwβ hw
  exact heq ▸ zfW_spec hfβ hwβ

@[simp]
theorem realize_isWValF {α : Type*} (a w : α) (v : α → M) :
    (isWValF a w).Realize v ↔ zfIsOrd (v a) ∧ v w = zfW (v a) := by
  simp only [isWValF, realize_ex₁, Formula.realize_inf, realize_isWApproxF, realize_pairMemF,
    Option.elim'_none, Option.elim'_some]
  constructor
  · rintro ⟨f, hf, hmem⟩
    exact ⟨hf.1, (zfW_spec hf hmem).symm⟩
  · rintro ⟨hord, hweq⟩
    obtain ⟨f, hf, _⟩ := zfIsWApprox_existsUnique hord
    obtain ⟨w₀, hw₀, _⟩ := hf.2.2.1 (v a) (zfMem_zfSucc.2 (Or.inr rfl))
    have : v w = w₀ := hweq.trans (zfW_spec hf hw₀)
    exact ⟨f, hf, this ▸ hw₀⟩

/-- **Definition 4.1 (Zero case)**: `W_0 = ∅`. -/
theorem zfW_zero : zfW (zfEmpty M) = zfEmpty M := by
  obtain ⟨f, hf, _⟩ := zfIsWApprox_existsUnique (M := M) zfIsOrd_empty
  exact zfW_spec hf hf.2.2.2.1

/-- **Definition 4.1 (Successor case)**:
`W_{β⁺} = ({0} × P(W_β)) ∪ ({1} × (W_β × W_β))`. -/
theorem zfW_succ {β : M} (hβ : zfIsOrd β) :
    zfW (zfSucc β) = zfWStep (zfW β) := by
  obtain ⟨f, hf, _⟩ := zfIsWApprox_existsUnique (zfIsOrd_succ hβ)
  obtain ⟨wβ, hwβ, _⟩ := hf.2.2.1 β (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
  obtain ⟨ws, hws, _⟩ := hf.2.2.1 (zfSucc β) (zfMem_zfSucc.2 (Or.inr rfl))
  rw [zfW_spec hf hws, zfW_spec_of_mem hf
    (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl)))) hwβ]
  exact hf.2.2.2.2.1 β (zfSucc β)
    (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
    (zfMem_zfSucc.2 (Or.inr rfl)) rfl wβ ws hwβ hws

/-- **Definition 4.1 (Limit case)**: for a limit ordinal `λ`,
`u ∈ W_λ ↔ ∃ β ∈ λ, u ∈ W_β`. -/
theorem zfW_limit {lam : M} (hlam : zfIsLimitOrd lam) (u : M) :
    zfMem u (zfW lam) ↔ ∃ β : M, zfMem β lam ∧ zfMem u (zfW β) := by
  obtain ⟨f, hf, _⟩ := zfIsWApprox_existsUnique hlam.1
  obtain ⟨w, hw, _⟩ := hf.2.2.1 lam (zfMem_zfSucc.2 (Or.inr rfl))
  rw [zfW_spec hf hw, hf.2.2.2.2.2 lam (zfMem_zfSucc.2 (Or.inr rfl)) hlam w hw u]
  constructor
  · rintro ⟨β, hβ, v, hv, huv⟩
    exact ⟨β, hβ, (zfW_spec_of_mem hf (zfMem_zfSucc.2 (Or.inl hβ)) hv).symm ▸ huv⟩
  · rintro ⟨β, hβ, huβ⟩
    obtain ⟨v, hv, _⟩ := hf.2.2.1 β (zfMem_zfSucc.2 (Or.inl hβ))
    exact ⟨β, hβ, v, hv, (zfW_spec_of_mem hf (zfMem_zfSucc.2 (Or.inl hβ)) hv) ▸ huβ⟩

theorem zfKPair_zero_mem_zfW_succ {α y : M} (hα : zfIsOrd α) (hy : zfSubset y (zfW α)) :
    zfMem (zfKPair (zfZero M) y) (zfW (zfSucc α)) := by
  rw [zfW_succ hα, zfWStep]
  exact zfMem_zfUnion.2 (Or.inl (zfKPair_mem_zfProd.2
    ⟨zfMem_zfSingleton.2 rfl, zfMem_zfPowerset.2 hy⟩))

theorem zfKPair_one_mem_zfW_succ {α a b : M} (hα : zfIsOrd α)
    (ha : zfMem a (zfW α)) (hb : zfMem b (zfW α)) :
    zfMem (zfKPair (zfOne M) (zfKPair a b)) (zfW (zfSucc α)) := by
  rw [zfW_succ hα, zfWStep]
  exact zfMem_zfUnion.2 (Or.inr (zfKPair_mem_zfProd.2
    ⟨zfMem_zfSingleton.2 rfl, zfKPair_mem_zfProd.2 ⟨ha, hb⟩⟩))

/-! ### Definition 4.2, Lemma 4.3, Lemma 4.4, Definition 4.5, and Lemma 4.6 -/

/-- **Definition 4.2**: Membership in the cumulative hierarchy `W`:
`H(x) := ∃ α : Ord(α) ∧ x ∈ W_α`. -/
@[expose] def zfInW (x : M) : Prop :=
  ∃ α : M, zfIsOrd α ∧ zfMem x (zfW α)

@[simp]
theorem realize_isInWF {α : Type*} (x : α) (v : α → M) :
    (isInWF x).Realize v ↔ zfInW (v x) := by
  simp [isInWF, zfInW]

/-- **Lemma 4.3 (`thm:zset-or-zpair`, L1343–1352)**:
Suppose `x ∈ W_α` for an ordinal `α`. Then for some ordinal `β < α`, either
`x = ⟨0, x'⟩` with `x' ⊆ W_β`, or `x = ⟨1, ⟨a, b⟩⟩` with `a, b ∈ W_β`. -/
theorem zset_or_zpair {α x : M} (hα : zfIsOrd α) (hx : zfMem x (zfW α)) :
    ∃ β : M, zfIsOrd β ∧ zfMem β α ∧
      ((∃ x' : M, x = zfKPair (zfZero M) x' ∧ zfSubset x' (zfW β)) ∨
       (∃ a b : M, x = zfKPair (zfOne M) (zfKPair a b) ∧
         zfMem a (zfW β) ∧ zfMem b (zfW β))) := by
  let setBranch : L_ZF.Formula (Option (Option (Option (Option (Fin 0 ⊕ Unit))))) :=
    ex₁ (isEmptyF none ⊓ ex₁ (isKPairF (some none) none (some (some (some (some none)))) ⊓
      subsetF none (some (some none))))
  let pairBranch : L_ZF.Formula (Option (Option (Option (Option (Fin 0 ⊕ Unit))))) :=
    ex₁ (isOneF none ⊓ ex₁ (ex₁ (ex₁ (isKPairF (some (some none)) (some none) none ⊓
      isKPairF (some (some (some none))) none (some (some (some (some (some (some none)))))) ⊓
      memF (some (some none)) (some (some (some (some none)))) ⊓
      memF (some none) (some (some (some (some none))))))))
  let propF : L_ZF.Formula (Fin 0 ⊕ Unit) :=
    all₁ ((isWValF (some (.inr ())) none).imp
      (all₁ ((memF none (some none)).imp
        (ex₁ (isOrdF none ⊓ memF none (some (some (some (.inr ())))) ⊓
          ex₁ (isWValF (some none) none ⊓ (setBranch ⊔ pairBranch)))))))
  have hrec := zfOrd_induction (M := M) propF Fin.elim0 (fun γ hγord ih ↦ by
    simp only [propF, setBranch, pairBranch, realize_all₁, Formula.realize_imp, realize_isWValF,
      realize_memF, realize_ex₁, Formula.realize_inf, realize_isOrdF, Formula.realize_sup,
      realize_isEmptyF, realize_isKPairF, realize_subsetF, realize_isOneF, Option.elim'_none,
      Option.elim'_some, Sum.elim_inr] at ih ⊢
    rintro w ⟨_, rfl⟩ y hy
    rcases zfOrd_cases hγord with rfl | ⟨β, hβord, rfl⟩ | hlim
    · rw [zfW_zero] at hy
      exact absurd hy (not_zfMem_zfEmpty y)
    · rw [zfW_succ hβord, zfWStep] at hy
      refine ⟨β, ⟨hβord, zfMem_zfSucc.2 (Or.inr rfl)⟩, zfW β, ⟨hβord, rfl⟩, ?_⟩
      rcases zfMem_zfUnion.1 hy with hset | hpair
      · obtain ⟨t, ht, x', hx', rfl⟩ := zfMem_zfProd.1 hset
        have ht0 : t = zfZero M := zfMem_zfSingleton.1 ht
        subst ht0
        exact Or.inl ⟨zfEmpty M, rfl, x', rfl, zfMem_zfPowerset.1 hx'⟩
      · obtain ⟨t, ht, ab, hab, rfl⟩ := zfMem_zfProd.1 hpair
        have ht1 : t = zfOne M := zfMem_zfSingleton.1 ht
        subst ht1
        obtain ⟨a, ha, b, hb, rfl⟩ := zfMem_zfProd.1 hab
        exact Or.inr ⟨zfOne M, rfl, a, b, zfKPair a b, ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩⟩
    · obtain ⟨δ, hδγ, hyδ⟩ := (zfW_limit hlim y).1 hy
      have hδord : zfIsOrd δ := zfIsOrd_of_mem hγord hδγ
      obtain ⟨β, ⟨hβord, hβδ⟩, wβ, ⟨_, rfl⟩, hbody⟩ := ih δ hδγ (zfW δ) ⟨hδord, rfl⟩ y hyδ
      exact ⟨β, ⟨hβord, hγord.1 δ hδγ β hβδ⟩, zfW β, ⟨hβord, rfl⟩, hbody⟩)
  have hres := hrec α hα
  simp only [propF, setBranch, pairBranch, realize_all₁, Formula.realize_imp, realize_isWValF,
    realize_memF, realize_ex₁, Formula.realize_inf, realize_isOrdF, Formula.realize_sup,
    realize_isEmptyF, realize_isKPairF, realize_subsetF, realize_isOneF, Option.elim'_none,
    Option.elim'_some, Sum.elim_inr] at hres
  obtain ⟨β, ⟨hβord, hβα⟩, wβ, ⟨_, rfl⟩, hbody⟩ := hres (zfW α) ⟨hα, rfl⟩ x hx
  refine ⟨β, hβord, hβα, ?_⟩
  rcases hbody with ⟨_, rfl, x', hx', hsub⟩ | ⟨_, rfl, a, b, _, ⟨⟨⟨rfl, hx'⟩, ha⟩, hb⟩⟩
  · exact Or.inl ⟨x', hx', hsub⟩
  · exact Or.inr ⟨a, b, hx', ha, hb⟩

/-- **Lemma 4.4 (`lem:W-subset`, L1361–1370)**:
If `α ≤ β` are ordinals, then `W_α ⊆ W_β`. -/
theorem W_subset_of_le {α β : M} (hα : zfIsOrd α) (hβ : zfIsOrd β) (hle : zfOrdLe α β) :
    zfSubset (zfW α) (zfW β) := by
  let monoF : L_ZF.Formula (Fin 0 ⊕ Unit) :=
    all₁ ((isOrdF none).imp
      (((memF none (some (.inr ())) ⊔ eqF none (some (.inr ())))).imp
        (all₁ ((isWValF (some none) none).imp
          (all₁ ((isWValF (some (some (some (.inr ())))) none).imp
            (subsetF (some none) none)))))))
  have hrec := zfOrd_induction (M := M) monoF Fin.elim0 (fun δ hδord ih ↦ by
    simp only [monoF, realize_all₁, Formula.realize_imp, realize_isOrdF, Formula.realize_sup,
      realize_memF, realize_eqF, realize_isWValF, realize_subsetF, Option.elim'_none,
      Option.elim'_some, Sum.elim_inr] at ih ⊢
    rintro γ hγord hγle wγ ⟨_, rfl⟩ wδ ⟨_, rfl⟩
    rcases hγle with hγlt | rfl
    · rcases zfOrd_cases hδord with rfl | ⟨η, hηord, rfl⟩ | hlim
      · exact absurd hγlt (not_zfMem_zfEmpty γ)
      · have hη_step : zfSubset (zfW η) (zfW (zfSucc η)) := by
          intro x hx
          obtain ⟨θ, hθord, hθη, hcases⟩ := zset_or_zpair hηord hx
          have hWθ : zfSubset (zfW θ) (zfW η) :=
            ih η (zfMem_zfSucc.2 (Or.inr rfl)) θ hθord (Or.inl hθη)
              (zfW θ) ⟨hθord, rfl⟩ (zfW η) ⟨hηord, rfl⟩
          rw [zfW_succ hηord, zfWStep]
          rcases hcases with ⟨x', rfl, hx'sub⟩ | ⟨a, b, rfl, ha, hb⟩
          · refine zfMem_zfUnion.2 (Or.inl (zfKPair_mem_zfProd.2 ⟨zfMem_zfSingleton.2 rfl, ?_⟩))
            exact zfMem_zfPowerset.2 fun u hu ↦ hWθ u (hx'sub u hu)
          · refine zfMem_zfUnion.2 (Or.inr (zfKPair_mem_zfProd.2 ⟨zfMem_zfSingleton.2 rfl, ?_⟩))
            exact zfKPair_mem_zfProd.2 ⟨hWθ a ha, hWθ b hb⟩
        have hWγ : zfSubset (zfW γ) (zfW η) :=
          ih η (zfMem_zfSucc.2 (Or.inr rfl)) γ hγord (zfMem_zfSucc.1 hγlt)
            (zfW γ) ⟨hγord, rfl⟩ (zfW η) ⟨hηord, rfl⟩
        exact fun x hx ↦ hη_step x (hWγ x hx)
      · exact fun x hx ↦ (zfW_limit hlim x).2 ⟨γ, hγlt, hx⟩
    · exact fun _ h ↦ h)
  have hres := hrec β hβ
  simp only [monoF, realize_all₁, Formula.realize_imp, realize_isOrdF, Formula.realize_sup,
    realize_memF, realize_eqF, realize_isWValF, realize_subsetF, Option.elim'_none,
    Option.elim'_some, Sum.elim_inr] at hres
  exact hres α hα hle.1 (zfW α) ⟨hα, rfl⟩ (zfW β) ⟨hβ, rfl⟩

/-- **Definition 4.5 (`zf_rel`, L1381–1392)**: Interpreted membership `a ∈̂ x`. -/
@[expose] def zin (a x : M) : Prop :=
  ∃ y : M, x = zfKPair (zfZero M) y ∧ zfMem a y

/-- **Definition 4.5 (`zf_rel`, L1381–1392)**: Interpreted first projection `a π̂₁ p`. -/
@[expose] def zpl (a p : M) : Prop :=
  ∃ u v : M, p = zfKPair (zfOne M) (zfKPair u v) ∧ a = u

/-- **Definition 4.5 (`zf_rel`, L1381–1392)**: Interpreted second projection `a π̂₂ p`. -/
@[expose] def zpr (a p : M) : Prop :=
  ∃ u v : M, p = zfKPair (zfOne M) (zfKPair u v) ∧ a = v

theorem zin_iff {a x : M} : zin a x ↔ ∃ y : M, x = zfKPair (zfZero M) y ∧ zfMem a y :=
  Iff.rfl

theorem zpl_iff {a p : M} : zpl a p ↔ ∃ u v : M, p = zfKPair (zfOne M) (zfKPair u v) ∧ a = u :=
  Iff.rfl

theorem zpr_iff {a p : M} : zpr a p ↔ ∃ u v : M, p = zfKPair (zfOne M) (zfKPair u v) ∧ a = v :=
  Iff.rfl

@[simp]
theorem realize_zinF {α : Type*} (a x : α) (v : α → M) :
    (zinF a x).Realize v ↔ zin (v a) (v x) := by
  simp only [zinF, realize_ex₁, Formula.realize_inf, realize_isEmptyF, realize_isKPairF,
    realize_memF, Option.elim'_none, Option.elim'_some, zin, zfZero]
  constructor
  · rintro ⟨_, rfl, y, hx, hay⟩; exact ⟨y, hx, hay⟩
  · rintro ⟨y, hx, hay⟩; exact ⟨zfEmpty M, rfl, y, hx, hay⟩

@[simp]
theorem realize_zplF {α : Type*} (a p : α) (v : α → M) :
    (zplF a p).Realize v ↔ zpl (v a) (v p) := by
  simp only [zplF, realize_ex₁, Formula.realize_inf, realize_isOneF, realize_isKPairF,
    realize_eqF, Option.elim'_none, Option.elim'_some, zpl]
  constructor
  · rintro ⟨_, rfl, u, v', _, ⟨rfl, hp⟩, ha⟩; exact ⟨u, v', hp, ha⟩
  · rintro ⟨u, v', hp, ha⟩; exact ⟨zfOne M, rfl, u, v', zfKPair u v', ⟨rfl, hp⟩, ha⟩

@[simp]
theorem realize_zprF {α : Type*} (a p : α) (v : α → M) :
    (zprF a p).Realize v ↔ zpr (v a) (v p) := by
  simp only [zprF, realize_ex₁, Formula.realize_inf, realize_isOneF, realize_isKPairF,
    realize_eqF, Option.elim'_none, Option.elim'_some, zpr]
  constructor
  · rintro ⟨_, rfl, u, v', _, ⟨rfl, hp⟩, ha⟩; exact ⟨u, v', hp, ha⟩
  · rintro ⟨u, v', hp, ha⟩; exact ⟨zfOne M, rfl, u, v', zfKPair u v', ⟨rfl, hp⟩, ha⟩

/-- **Lemma 4.6 (`prev_tier_rel`, L1399–1408)**:
Suppose `x ∈ W_α` for an ordinal `α`, and suppose `a ∈̂ x`, `a π̂₁ x`, or `a π̂₂ x`.
Then `a ∈ W_β` for some ordinal `β < α`, and in particular `H(a)`. -/
theorem prev_tier_rel {α x a : M} (hα : zfIsOrd α) (hx : zfMem x (zfW α))
    (hrel : zin a x ∨ zpl a x ∨ zpr a x) :
    ∃ β : M, zfIsOrd β ∧ zfMem β α ∧ zfMem a (zfW β) := by
  obtain ⟨β, hβord, hβα, hcases⟩ := zset_or_zpair hα hx
  refine ⟨β, hβord, hβα, ?_⟩
  rcases hcases with ⟨x', rfl, hx'sub⟩ | ⟨u, v, rfl, hu, hv⟩
  · rcases hrel with ⟨y, hy, hay⟩ | ⟨u, v, hpair, _⟩ | ⟨u, v, hpair, _⟩
    · obtain ⟨_, rfl⟩ := zfKPair_inj.1 hy
      exact hx'sub a hay
    · exact absurd (zfKPair_inj.1 hpair).1 zfZero_ne_zfOne
    · exact absurd (zfKPair_inj.1 hpair).1 zfZero_ne_zfOne
  · rcases hrel with ⟨y, hpair, _⟩ | ⟨u', v', hpair, rfl⟩ | ⟨u', v', hpair, rfl⟩
    · exact absurd (zfKPair_inj.1 hpair).1.symm zfZero_ne_zfOne
    · obtain ⟨_, hp⟩ := zfKPair_inj.1 hpair
      obtain ⟨rfl, _⟩ := zfKPair_inj.1 hp
      exact hu
    · obtain ⟨_, hp⟩ := zfKPair_inj.1 hpair
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hp
      exact hv

theorem zfInW_of_rel {x a : M} (hx : zfInW x) (hrel : zin a x ∨ zpl a x ∨ zpr a x) :
    zfInW a := by
  obtain ⟨α, hα, hxα⟩ := hx
  obtain ⟨β, hβ, _, haβ⟩ := prev_tier_rel hα hxα hrel
  exact ⟨β, hβ, haβ⟩

/-! ### Minimal `W`-Rank of an Element of `W` (Used for S5 Replacement and S6 Foundation) -/

/-- Formula asserting that `α` is the least ordinal with `x ∈ W_α`. -/
noncomputable def isWRankF {α : Type*} (x a : α) : L_ZF.Formula α :=
  isOrdF a ⊓
  ex₁ (isWValF (some a) none ⊓ memF (some x) none) ⊓
  all₁ ((isOrdF none).imp
    ((ex₁ (isWValF (some none) none ⊓ memF (some (some x)) none)).imp
      (memF (some a) none ⊔ eqF (some a) none)))

/-- Predicate stating that `α` is the least ordinal with `x ∈ W_α`. -/
@[expose] def zfIsWRank (x α : M) : Prop :=
  zfIsOrd α ∧ zfMem x (zfW α) ∧ ∀ β : M, zfIsOrd β → zfMem x (zfW β) → zfOrdLe α β

@[simp]
theorem realize_isWRankF {α : Type*} (x a : α) (v : α → M) :
    (isWRankF x a).Realize v ↔ zfIsWRank (v x) (v a) := by
  simp only [isWRankF, Formula.realize_inf, realize_isOrdF, realize_ex₁, realize_isWValF,
    realize_memF, realize_all₁, Formula.realize_imp, Formula.realize_sup, realize_eqF,
    Option.elim'_none, Option.elim'_some, zfIsWRank, zfOrdLe]
  constructor
  · rintro ⟨⟨ha, _, ⟨_, rfl⟩, hmem⟩, hmin⟩
    exact ⟨ha, hmem, fun β hβ hmemβ ↦ ⟨hmin β hβ ⟨zfW β, ⟨hβ, rfl⟩, hmemβ⟩, ha, hβ⟩⟩
  · rintro ⟨ha, hmem, hmin⟩
    refine ⟨⟨ha, zfW (v a), ⟨ha, rfl⟩, hmem⟩, fun β hβ ⟨_, ⟨_, rfl⟩, hmemβ⟩ ↦ ?_⟩
    exact (hmin β hβ hmemβ).1

theorem zfIsWRank_existsUnique {x : M} (hx : zfInW x) :
    ∃! α : M, zfIsWRank x α := by
  let hasX : L_ZF.Formula (Fin 1 ⊕ Unit) :=
    ex₁ (isWValF (some (.inr ())) none ⊓ memF (some (.inl 0)) none)
  obtain ⟨α, hα⟩ := hx
  obtain ⟨α₀, ⟨hα₀ord, hα₀mem, hmin⟩, huniq⟩ :=
    zfOrd_exists_least hasX ![x] ⟨α, hα.1, by simp [hasX, hα.1, hα.2]⟩
  have hmem₀ : zfMem x (zfW α₀) := by
    simp only [hasX, realize_ex₁, Formula.realize_inf, realize_isWValF, realize_memF,
      Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
      Matrix.cons_val_zero] at hα₀mem
    rcases hα₀mem with ⟨_, ⟨_, rfl⟩, h⟩
    exact h
  refine ⟨α₀, ⟨hα₀ord, hmem₀, fun β hβ hmemβ ↦ hmin β hβ (by simp [hasX, hβ, hmemβ])⟩,
    fun γ ⟨hγord, hγmem, hγmin⟩ ↦ huniq γ ⟨hγord, by simp [hasX, hγord, hγmem],
      fun β hβ hβhas ↦ ?_⟩⟩
  simp only [hasX, realize_ex₁, Formula.realize_inf, realize_isWValF, realize_memF,
    Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
    Matrix.cons_val_zero] at hβhas
  rcases hβhas with ⟨_, ⟨_, rfl⟩, h⟩
  exact hγmin β hβ h

end HierarchyInZFOps

end Papers.arxiv_2005_13954

end
