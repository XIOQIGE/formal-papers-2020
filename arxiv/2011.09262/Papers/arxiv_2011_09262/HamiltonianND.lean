module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Gordeev, E. H. Haeusler, "Proof
   Compression and NP Versus PSPACE II: Addendum", arXiv:2011.09262,
   https://arxiv.org/abs/2011.09262, DOI: https://doi.org/10.18788/0138-0680.2022.01. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.FinRange
public import Papers.arxiv_2011_09262.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Propositional Encoding and Normal ND Proofs of Non-Hamiltonicity

Formalizes Section 2 of *Proof Compression and NP Versus PSPACE II: Addendum*
(`arXiv:2011.09262`, `AddendumHamiltonian1.tex:155-450`):

- Semantic correctness of Definition 6 (`sat_alphaG_iff_hasHamiltonianPath`): `α_G` is
  classically satisfiable if and only if `G` has a directed Hamiltonian path.
- **Lemma 8** (`lemma8_pi_p`, `AddendumHamiltonian1.tex:265-277`): for any non-Hamiltonian
  directed graph `G` on `n > 0` vertices and any vertex sequence `p : Fin n → V`, there exists
  a normal minimal tree-like natural deduction `Π_p` of `⊥` from `𝒳_p ∪ {α_G}` of height
  `O(n²)`.
- **Lemma 9** (`lemma9_pi_p_n`, `AddendumHamiltonian1.tex:417-422`): in the extended natural
  deduction system with `n`-ary disjunction elimination, `Π_p^n` is a normal tree-like
  deduction of `⊥` from sole open assumption `α_G` of height `O(n²)`.
- **Corollary 10** (`corollary10_partial`, `AddendumHamiltonian1.tex:447-450`): unfolding
  `Π_Id^n` into binary `∨`-eliminations followed by `(→I)` yields a normal minimal tree-like
  ND proof `∂` of `α_G → ⊥` of height polynomial in `n` (`O(n³)`).
- **Claim 7** (`claim7_non_hamiltonian_iff`, `AddendumHamiltonian1.tex:245-249`): `G` is
  non-Hamiltonian if and only if there exists a normal intuitionistic tree-like ND proof of
  `α_G → ⊥` whose height is polynomial in `n`.
-/

public section

namespace Papers.arxiv_2011_09262

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### 1. Arithmetic Helper for Balanced Tree Heights -/

theorem list_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith

private theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp
    · rw [Nat.clog_of_one_lt (by omega) (by omega)]
      have h1 : (k + 2 - 1) / 2 < k := by omega
      have h2 := ih _ h1
      omega

private theorem clog_cube_le_three_sq (n : ℕ) : Nat.clog 2 (n * n * n) ≤ 3 * n ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : Nat.clog 2 (n * n * n) ≤ Nat.clog 2 (2 ^ (3 * n)) := by
      refine Nat.clog_mono_right 2 ?_
      have hpow : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
      calc
        n * n * n ≤ 2 ^ n * 2 ^ n * 2 ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul hpow hpow) hpow
        _ = 2 ^ (3 * n) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          exact congrArg (2 ^ ·) (by omega)
    rw [Nat.clog_pow _ _ (by omega)] at h1
    have hn2 : n ≤ n ^ 2 := by nlinarith
    omega

private theorem deriv_ctx_cast {Atom : Type*} [DecidableEq Atom]
    {T : Set (Proposition Atom)} {Γ₁ Γ₂ : Ctx Atom} {A : Proposition Atom}
    (h : Γ₁ = Γ₂) (d : Derivation T Γ₁ A) :
    derivIsNormal (h ▸ d) = derivIsNormal d ∧
      derivIsMinimal (h ▸ d) = derivIsMinimal d ∧
      derivHeight (h ▸ d) = derivHeight d := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- Extended intuitionistic tree-like natural deduction with `n`-ary disjunction elimination
over `balOr l`, used in Lemma 9 (Addendum, L332–426). -/
inductive ExtDerivation (Atom : Type*) [DecidableEq Atom] :
    Ctx Atom → Proposition Atom → Type _ where
  /-- Any basic `Cslib` intuitionistic ND derivation. -/
  | basic {Γ : Ctx Atom} {A : Proposition Atom} (d : Derivation (IPL Atom) Γ A) :
      ExtDerivation Atom Γ A
  /-- `n`-ary disjunction elimination over `balOr l` (`l ≠ []`). -/
  | orENary {Γ : Ctx Atom} {l : List (Proposition Atom)} {C : Proposition Atom}
      (hne : l ≠ [])
      (major : Derivation (IPL Atom) Γ (balOr l))
      (branches : ∀ A ∈ l, ExtDerivation Atom (insert A Γ) C) :
      ExtDerivation Atom Γ C

namespace ExtDerivation

variable {Atom : Type*} [DecidableEq Atom]

/-- Height of an extended ND derivation (`orENary` adds `1` above max branch height). -/
@[expose] def height {Γ : Ctx Atom} {A : Proposition Atom} : ExtDerivation Atom Γ A → ℕ
  | basic d => derivHeight d
  | orENary (l := l) _ major branches =>
      max (derivHeight major)
        ((l.attach.map (fun ⟨B, hB⟩ => (branches B hB).height)).max?.getD 0) + 1

/-- Normality of an extended ND derivation. -/
@[expose] def IsNormal {Γ : Ctx Atom} {A : Proposition Atom} : ExtDerivation Atom Γ A → Prop
  | basic d => derivIsNormal d
  | orENary _ major branches =>
      derivIsNormal major ∧ derivIsElimChain major ∧
        ∀ B (hB : B ∈ _), (branches B hB).IsNormal

end ExtDerivation

private theorem extDeriv_ctx_cast {Atom : Type*} [DecidableEq Atom]
    {Γ₁ Γ₂ : Ctx Atom} {A : Proposition Atom}
    (h : Γ₁ = Γ₂) (D : ExtDerivation Atom Γ₁ A) :
    (h ▸ D).IsNormal = D.IsNormal ∧ (h ▸ D).height = D.height := by
  subst h
  exact ⟨rfl, rfl⟩

/-! ### 2. Directed Hamiltonian Path Encoding (`α_G`) and Semantic Faithfulness -/

/-- Directed Hamiltonian path in a finite directed graph `G : Digraph V` (Addendum §2,
L161–164): a bijection `f : Fin (card V) ≃ V` such that `(f i, f (i + 1))` is an arc of `G`
for every `0 ≤ i < n - 1`. -/
@[expose] def HasHamiltonianPath {V : Type*} [Fintype V] (G : Digraph V) : Prop :=
  ∃ f : Fin (Fintype.card V) ≃ V,
    ∀ i : Fin (Fintype.card V), (h : i.val + 1 < Fintype.card V) →
      G.Adj (f i) (f ⟨i.val + 1, h⟩)

/-- Propositional atom `X_{i, v}` representing "vertex `v` is visited at step `i`". -/
abbrev HamAtom (V : Type*) [Fintype V] := Fin (Fintype.card V) × V

/-- Definition 6(1): `A = ⋀_{v ∈ V} (X_{1, v} ∨ ... ∨ X_{n, v})` (every vertex is visited). -/
@[expose] noncomputable def hamA {V : Type*} [Fintype V] :
    Proposition (HamAtom V) :=
  balAnd ((Finset.univ.toList : List V).map fun v =>
    balOr ((List.finRange (Fintype.card V)).map fun i => .atom (i, v)))

/-- Definition 6(2): `B = ⋀_{v ∈ V} ⋀_{i ≠ j} (X_{i, v} → (X_{j, v} → ⊥))` (no repetitions). -/
@[expose] noncomputable def hamB {V : Type*} [Fintype V] :
    Proposition (HamAtom V) :=
  balAnd ((Finset.univ.toList : List V).flatMap fun v =>
    ((List.finRange (Fintype.card V)).flatMap fun i =>
      ((List.finRange (Fintype.card V)).filter (· ≠ i)).map fun j =>
        Proposition.imp (.atom (i, v)) (.imp (.atom (j, v)) ⊥)))

/-- Definition 6(3): `C = ⋀_{i ∈ [n]} ⋁_{v ∈ V} X_{i, v}` (at each step ≥ 1 vertex). -/
@[expose] noncomputable def hamC {V : Type*} [Fintype V] :
    Proposition (HamAtom V) :=
  balAnd ((List.finRange (Fintype.card V)).map fun i =>
    balOr ((Finset.univ.toList : List V).map fun v => .atom (i, v)))

/-- Definition 6(4): `D = ⋀_{v ≠ w} ⋀_{i ∈ [n]} (X_{i, v} → (X_{i, w} → ⊥))` (at each step ≤ 1). -/
@[expose] noncomputable def hamD {V : Type*} [Fintype V] [DecidableEq V] :
    Proposition (HamAtom V) :=
  balAnd ((Finset.univ.toList : List V).flatMap fun v =>
    (((Finset.univ.toList : List V).filter (· ≠ v)).flatMap fun w =>
      (List.finRange (Fintype.card V)).map fun i =>
        Proposition.imp (.atom (i, v)) (.imp (.atom (i, w)) ⊥)))

/-- Definition 6(5): `E = ⋀_{(v, w) ∉ E_G} ⋀_{i ∈ [n-1]} (X_{i, v} → (X_{i+1, w} → ⊥))`
(missing edges cannot be traversed). -/
@[expose] noncomputable def hamE {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] : Proposition (HamAtom V) :=
  balAnd ((Finset.univ.toList : List V).flatMap fun v =>
    (((Finset.univ.toList : List V).filter (fun w => ¬ G.Adj v w)).flatMap fun w =>
      ((List.finRange (Fintype.card V)).filter
        (fun i => i.val + 1 < Fintype.card V)).map fun i =>
          if h : i.val + 1 < Fintype.card V then
            Proposition.imp (.atom (i, v)) (.imp (.atom (⟨i.val + 1, h⟩, w)) ⊥)
          else ⊤))

/-- Definition 6: `α_G := A ∧ B ∧ C ∧ D ∧ E`. -/
@[expose] noncomputable def alphaG {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] : Proposition (HamAtom V) :=
  .and (.and (.and (.and hamA hamB) hamC) hamD) (hamE G)

/-- Definition 6 (`AddendumHamiltonian1.tex:186-215`): `α_G` is classically satisfiable if and
only if `G` has a directed Hamiltonian path. -/
theorem sat_alphaG_iff_hasHamiltonianPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (∃ σ : HamAtom V → Bool, propEval σ (alphaG G) = true) ↔ HasHamiltonianPath G := by
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [alphaG, propEval_and, Bool.and_eq_true] at hσ
    rcases hσ with ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩
    rw [hamA, propEval_balAnd] at hA
    rw [hamB, propEval_balAnd] at hB
    rw [hamC, propEval_balAnd] at hC
    rw [hamD, propEval_balAnd] at hD
    rw [hamE, propEval_balAnd] at hE
    have hex : ∀ i : Fin (Fintype.card V), ∃ v : V, σ (i, v) = true := by
      intro i
      have hi := hC (balOr ((Finset.univ.toList : List V).map fun v => .atom (i, v)))
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      rw [propEval_balOr] at hi
      rcases hi with ⟨φ, hφ, hval⟩
      rcases List.mem_map.mp hφ with ⟨v, _, rfl⟩
      exact ⟨v, hval⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hmem : Proposition.imp (.atom (j, f i)) (.imp (.atom (i, f i)) ⊥) ∈
          (Finset.univ.toList : List V).flatMap (fun v =>
            (List.finRange (Fintype.card V)).flatMap fun i₀ =>
              ((List.finRange (Fintype.card V)).filter (· ≠ i₀)).map fun j₀ =>
                Proposition.imp (.atom (i₀, v)) (.imp (.atom (j₀, v)) ⊥)) := by
        rw [List.mem_flatMap]
        refine ⟨f i, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
        rw [List.mem_flatMap]
        refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]
        refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hne⟩, rfl⟩
      have hb := hB _ hmem
      have hfi : σ (i, f i) = true := hf i
      have hfj : σ (j, f i) = true := hij ▸ hf j
      simp [hfi, hfj] at hb
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hbij, fun i hi => ?_⟩
    by_contra hnotadj
    have hmem : (if h : i.val + 1 < Fintype.card V then
        Proposition.imp (.atom (i, f i)) (.imp (.atom (⟨i.val + 1, h⟩, f ⟨i.val + 1, hi⟩)) ⊥)
      else ⊤) ∈
        (Finset.univ.toList : List V).flatMap (fun v =>
          (((Finset.univ.toList : List V).filter (fun w => ¬ G.Adj v w)).flatMap fun w =>
            ((List.finRange (Fintype.card V)).filter
              (fun i₀ => i₀.val + 1 < Fintype.card V)).map fun i₀ =>
                if h : i₀.val + 1 < Fintype.card V then
                  Proposition.imp (.atom (i₀, v)) (.imp (.atom (⟨i₀.val + 1, h⟩, w)) ⊥)
                else ⊤)) := by
      rw [List.mem_flatMap]
      refine ⟨f i, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨f ⟨i.val + 1, hi⟩, List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true hnotadj⟩, ?_⟩
      rw [List.mem_map]
      refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩
    have he := hE _ hmem
    simp only [hi, ↓reduceDIte] at he
    have h1 := hf i
    have h2 := hf ⟨i.val + 1, hi⟩
    simp [h1, h2] at he
  · rintro ⟨e, he⟩
    refine ⟨fun ⟨i, v⟩ => decide (e i = v), ?_⟩
    simp only [alphaG, propEval_and, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hamA, propEval_balAnd]
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨v, _, rfl⟩
      rw [propEval_balOr]
      refine ⟨.atom (e.symm v, v),
        List.mem_map.mpr ⟨e.symm v, List.mem_finRange _, rfl⟩, ?_⟩
      simp
    · rw [hamB, propEval_balAnd]
      intro φ hφ
      rcases List.mem_flatMap.mp hφ with ⟨v, _, hφ1⟩
      rcases List.mem_flatMap.mp hφ1 with ⟨i, _, hφ2⟩
      rcases List.mem_map.mp hφ2 with ⟨j, hj, rfl⟩
      have hne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
      simp only [propEval_imp, propEval_atom, propEval_bot, Bool.or_false, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases h1 : e i = v
      · right; intro h2; exact hne (e.injective (h2.trans h1.symm))
      · left; exact h1
    · rw [hamC, propEval_balAnd]
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
      rw [propEval_balOr]
      refine ⟨.atom (i, e i),
        List.mem_map.mpr ⟨e i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
      simp
    · rw [hamD, propEval_balAnd]
      intro φ hφ
      rcases List.mem_flatMap.mp hφ with ⟨v, _, hφ1⟩
      rcases List.mem_flatMap.mp hφ1 with ⟨w, hw, hφ2⟩
      rcases List.mem_map.mp hφ2 with ⟨i, _, rfl⟩
      have hne : w ≠ v := of_decide_eq_true (List.mem_filter.mp hw).2
      simp only [propEval_imp, propEval_atom, propEval_bot, Bool.or_false, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases h1 : e i = v
      · right; intro h2; exact hne (h2.symm.trans h1)
      · left; exact h1
    · rw [hamE, propEval_balAnd]
      intro φ hφ
      rcases List.mem_flatMap.mp hφ with ⟨v, _, hφ1⟩
      rcases List.mem_flatMap.mp hφ1 with ⟨w, hw, hφ2⟩
      rcases List.mem_map.mp hφ2 with ⟨i, hi, rfl⟩
      have hnotadj : ¬ G.Adj v w := of_decide_eq_true (List.mem_filter.mp hw).2
      have hilt : i.val + 1 < Fintype.card V := of_decide_eq_true (List.mem_filter.mp hi).2
      simp only [hilt, ↓reduceDIte]
      simp only [propEval_imp, propEval_atom, propEval_bot, Bool.or_false, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases h1 : e i = v
      · right; intro h2
        exact hnotadj (h1 ▸ h2 ▸ he i hilt)
      · left; exact h1

/-! ### 3. Lemma 8 — Normal ND Refutation `Π_p` of Candidate Path `p` -/

/-- Set of propositional variables `𝒳_p := {X_{1, p[1]}, ..., X_{n, p[n]}}` (Addendum §2.1,
L257–259). -/
def xpCtx {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin (Fintype.card V) → V) : Ctx (HamAtom V) :=
  Finset.univ.image fun i => Proposition.atom (i, p i)

/-- Suffix assumption set `{X_{i, p[i]} | k ≤ i}` used during the inductive `∨`-elimination
in Lemma 9 (`k = 0` is `xpCtx p`; `k = card V` is `∅`). -/
def xpSuffixCtx {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (p : Fin (Fintype.card V) → V) : Ctx (HamAtom V) :=
  (Finset.univ.filter fun i : Fin (Fintype.card V) => k ≤ i.val).image
    fun i => Proposition.atom (i, p i)

theorem xpSuffixCtx_zero {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin (Fintype.card V) → V) : xpSuffixCtx 0 p = xpCtx p := by
  simp [xpSuffixCtx, xpCtx]

theorem xpSuffixCtx_card {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin (Fintype.card V) → V) : xpSuffixCtx (Fintype.card V) p = ∅ := by
  ext φ
  simp only [xpSuffixCtx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  omega

/-- **Lemma 8** (`AddendumHamiltonian1.tex:265-277`): For any non-Hamiltonian directed graph `G`
on `n` vertices and any candidate sequence `p : Fin n → V`, there exists a normal minimal
intuitionistic tree-like ND derivation `Π_p` of `⊥` from `𝒳_p ∪ {α_G}` of height
`≤ 3 * n² + 10 = O(n²)`. -/
noncomputable def lemma8_pi_p {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G)
    (p : Fin (Fintype.card V) → V) :
    { d : Derivation (IPL (HamAtom V)) (insert (alphaG G) (xpCtx p)) ⊥ //
      derivIsNormal d ∧ derivIsMinimal d ∧
        derivHeight d ≤ 3 * (Fintype.card V) ^ 2 + 10 } := by
  classical
  let n := Fintype.card V
  let Γ := insert (alphaG G) (xpCtx p)
  let dAlpha : Derivation (IPL (HamAtom V)) Γ (alphaG G) :=
    Derivation.ass (Finset.mem_insert_self _ _)
  by_cases hinj : Function.Injective p
  · -- `p` is injective, hence a bijection `Fin n ≃ V`; since `G` is non-Hamiltonian, some
    -- consecutive pair `(p i, p (i + 1))` is missing from `E_G`.
    have hbij : Function.Bijective p :=
      (Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, Fintype.card_fin _⟩
    have hmiss : ∃ (i : Fin n) (hi : i.val + 1 < n), ¬ G.Adj (p i) (p ⟨i.val + 1, hi⟩) := by
      by_contra hall
      push Not at hall
      exact hG ⟨Equiv.ofBijective p hbij, fun i hi => hall i hi⟩
    let i := Classical.choose hmiss
    let hi := Classical.choose (Classical.choose_spec hmiss)
    have hnotadj : ¬ G.Adj (p i) (p ⟨i.val + 1, hi⟩) :=
      Classical.choose_spec (Classical.choose_spec hmiss)
    let dE : Derivation (IPL (HamAtom V)) Γ (hamE G) := Derivation.andE₂ dAlpha
    let listE := (Finset.univ.toList : List V).flatMap fun v =>
      (((Finset.univ.toList : List V).filter (fun w => ¬ G.Adj v w)).flatMap fun w =>
        ((List.finRange n).filter (fun i₀ => i₀.val + 1 < n)).map fun i₀ =>
          if h : i₀.val + 1 < n then
            Proposition.imp (.atom (i₀, v)) (.imp (.atom (⟨i₀.val + 1, h⟩, w)) ⊥)
          else ⊤)
    let target : Proposition (HamAtom V) :=
      Proposition.imp (.atom (i, p i)) (.imp (.atom (⟨i.val + 1, hi⟩, p ⟨i.val + 1, hi⟩)) ⊥)
    have hmemE : target ∈ listE := by
      simp only [listE, target, List.mem_flatMap]
      refine ⟨p i, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      refine ⟨p ⟨i.val + 1, hi⟩, List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true hnotadj⟩, ?_⟩
      rw [List.mem_map]
      refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, ?_⟩
      split_ifs with h
      · rfl
      · exact absurd hi h
    let dImp := derivBalAndElim listE dE hmemE
      ⟨trivial, trivial⟩ trivial trivial
    let dXi : Derivation (IPL (HamAtom V)) Γ (.atom (i, p i)) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    let dXi1 : Derivation (IPL (HamAtom V)) Γ (.atom (⟨i.val + 1, hi⟩, p ⟨i.val + 1, hi⟩)) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨i.val + 1, hi⟩, Finset.mem_univ _, rfl⟩))
    let dStep1 : Derivation (IPL (HamAtom V)) Γ
        (Cslib.Logic.HasImp.imp (.atom (⟨i.val + 1, hi⟩, p ⟨i.val + 1, hi⟩)) ⊥) :=
      Derivation.impE dImp.1 dXi
    let dBot : Derivation (IPL (HamAtom V)) Γ ⊥ := Derivation.impE dStep1 dXi1
    refine ⟨dBot, ?_, ?_, ?_⟩
    · exact ⟨⟨dImp.2.1, trivial, dImp.2.2.2.1⟩, trivial, trivial⟩
    · exact ⟨⟨dImp.2.2.1, trivial⟩, trivial⟩
    · have hlenE : listE.length ≤ n * n * n := by
        have hcard : (Finset.univ.toList : List V).length = n := by simp [n]
        calc
          listE.length ≤ (Finset.univ.toList : List V).length * (n * n) := by
            refine list_length_flatMap_le _ _ (n * n) ?_
            intro v _
            refine (list_length_flatMap_le _ _ n ?_).trans ?_
            · intro w _
              rw [List.length_map]
              exact (List.length_filter_le _ _).trans (by simp [n])
            · exact Nat.mul_le_mul_right n
                ((List.length_filter_le _ _).trans (by simp [hcard]))
          _ = n * n * n := by rw [hcard]; ring
      have hcl := (Nat.clog_mono_right 2 hlenE).trans (clog_cube_le_three_sq n)
      have hh : derivHeight dImp.1 ≤ 1 + Nat.clog 2 listE.length := dImp.2.2.2.2
      dsimp only [n] at hcl
      simp only [dBot, dStep1, dXi, dXi1, derivHeight_impE, derivHeight_ass]
      omega
  · -- `p` has repeated nodes: `∃ i ≠ j, p i = p j`.
    have hrep : ∃ i j : Fin n, j ≠ i ∧ p i = p j := by
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i, j, hij, hne⟩
      exact ⟨i, j, hne.symm, hij⟩
    let i := Classical.choose hrep
    let j := Classical.choose (Classical.choose_spec hrep)
    have hspec := Classical.choose_spec (Classical.choose_spec hrep)
    have hne : j ≠ i := hspec.1
    have hpij : p i = p j := hspec.2
    let d1 : Derivation (IPL (HamAtom V)) Γ
        (Cslib.Logic.HasAnd.and (.and (.and hamA hamB) hamC) hamD) := Derivation.andE₁ dAlpha
    let d2 : Derivation (IPL (HamAtom V)) Γ (Cslib.Logic.HasAnd.and (.and hamA hamB) hamC) :=
      Derivation.andE₁ d1
    let d3 : Derivation (IPL (HamAtom V)) Γ (Cslib.Logic.HasAnd.and hamA hamB) :=
      Derivation.andE₁ d2
    let dB : Derivation (IPL (HamAtom V)) Γ hamB := Derivation.andE₂ d3
    let listB := (Finset.univ.toList : List V).flatMap fun v =>
      ((List.finRange n).flatMap fun i₀ =>
        ((List.finRange n).filter (· ≠ i₀)).map fun j₀ =>
          Proposition.imp (.atom (i₀, v)) (.imp (.atom (j₀, v)) ⊥))
    let target : Proposition (HamAtom V) :=
      Proposition.imp (.atom (i, p i)) (.imp (.atom (j, p i)) ⊥)
    have hmemB : target ∈ listB := by
      simp only [listB, target, List.mem_flatMap]
      refine ⟨p i, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_map]
      exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩, rfl⟩
    let dImp := derivBalAndElim listB dB hmemB
      ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩ trivial trivial
    let dXi : Derivation (IPL (HamAtom V)) Γ (.atom (i, p i)) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    let dXj : Derivation (IPL (HamAtom V)) Γ (.atom (j, p i)) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hpij]⟩))
    let dStep1 : Derivation (IPL (HamAtom V)) Γ
        (Cslib.Logic.HasImp.imp (.atom (j, p i)) ⊥) :=
      Derivation.impE dImp.1 dXi
    let dBot : Derivation (IPL (HamAtom V)) Γ ⊥ := Derivation.impE dStep1 dXj
    refine ⟨dBot, ?_, ?_, ?_⟩
    · exact ⟨⟨dImp.2.1, trivial, dImp.2.2.2.1⟩, trivial, trivial⟩
    · exact ⟨⟨dImp.2.2.1, trivial⟩, trivial⟩
    · have hlenB : listB.length ≤ n * n * n := by
        have hcard : (Finset.univ.toList : List V).length = n := by simp [n]
        calc
          listB.length ≤ (Finset.univ.toList : List V).length * (n * n) := by
            refine list_length_flatMap_le _ _ (n * n) ?_
            intro v _
            refine (list_length_flatMap_le _ _ n ?_).trans ?_
            · intro i₀ _
              rw [List.length_map]
              exact (List.length_filter_le _ _).trans (by simp [n])
            · simp [n]
          _ = n * n * n := by rw [hcard]; ring
      have hcl := (Nat.clog_mono_right 2 hlenB).trans (clog_cube_le_three_sq n)
      have hh : derivHeight dImp.1 ≤ 4 + Nat.clog 2 listB.length := dImp.2.2.2.2
      dsimp only [n] at hcl
      simp only [dBot, dStep1, dXi, dXj, derivHeight_impE, derivHeight_ass]
      omega

/-! ### 4. Lemma 9, Corollary 10, and Claim 7 -/

private theorem xpSuffixCtx_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj]
    {m : ℕ} (hm : m < Fintype.card V) (p : Fin (Fintype.card V) → V) (v : V) :
    insert (Proposition.atom (⟨m, hm⟩, v)) (insert (alphaG G) (xpSuffixCtx (m + 1) p)) =
      insert (alphaG G) (xpSuffixCtx m (Function.update p ⟨m, hm⟩ v)) := by
  ext φ
  simp only [Finset.mem_insert, xpSuffixCtx, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · right; refine ⟨⟨m, hm⟩, le_rfl, ?_⟩; simp
    · left; rfl
    · right; refine ⟨i, by omega, ?_⟩
      have hne : i ≠ ⟨m, hm⟩ := fun heq => by
        have : i.val = m := congrArg Fin.val heq
        omega
      simp [Function.update, hne]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · right; left; rfl
    · by_cases hieq : i = ⟨m, hm⟩
      · subst hieq; simp
      · right; right
        have hgt : m + 1 ≤ i.val := by
          have : i.val ≠ m := fun hv => hieq (Fin.ext hv)
          omega
        refine ⟨i, hgt, ?_⟩
        simp [Function.update, hieq]

/-- Recursive construction of `Π_p^m` (`0 ≤ m ≤ n`) in the extended ND system with `n`-ary
disjunction elimination, discharging the first `m` path variables `X_{0, p[0]}, ..., X_{m-1,
  p[m-1]}`. -/
noncomputable def buildPiM {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G) :
    (m : ℕ) → (hm : m ≤ Fintype.card V) → (p : Fin (Fintype.card V) → V) →
    { D : ExtDerivation (HamAtom V) (insert (alphaG G) (xpSuffixCtx m p)) ⊥ //
      D.IsNormal ∧ D.height ≤ 3 * (Fintype.card V) ^ 2 + 10 + m }
  | 0, _, p =>
    let base := lemma8_pi_p G hG p
    have hEq : insert (alphaG G) (xpCtx p) = insert (alphaG G) (xpSuffixCtx 0 p) := by
      rw [xpSuffixCtx_zero]
    ⟨.basic (hEq ▸ base.1),
      by simp only [ExtDerivation.IsNormal]; rw [(deriv_ctx_cast hEq base.1).1]; exact base.2.1,
      by
        simp only [ExtDerivation.height, (deriv_ctx_cast hEq base.1).2.2]
        exact base.2.2.2⟩
  | m + 1, hm, p => by
    classical
    let n := Fintype.card V
    have hmn : m < n := Nat.lt_of_succ_le hm
    let Γ := insert (alphaG G) (xpSuffixCtx (m + 1) p)
    let dAlpha : Derivation (IPL (HamAtom V)) Γ (alphaG G) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    let d1 : Derivation (IPL (HamAtom V)) Γ
        (Cslib.Logic.HasAnd.and (.and (.and hamA hamB) hamC) hamD) := Derivation.andE₁ dAlpha
    let d2 : Derivation (IPL (HamAtom V)) Γ (Cslib.Logic.HasAnd.and (.and hamA hamB) hamC) :=
      Derivation.andE₁ d1
    let dC : Derivation (IPL (HamAtom V)) Γ hamC := Derivation.andE₂ d2
    let listC := (List.finRange n).map fun i =>
      balOr ((Finset.univ.toList : List V).map fun v => Proposition.atom (i, v))
    let disjM := (Finset.univ.toList : List V).map fun v =>
      Proposition.atom ((⟨m, hmn⟩ : Fin n), v)
    have hmemC : balOr disjM ∈ listC :=
      List.mem_map.mpr ⟨⟨m, hmn⟩, List.mem_finRange _, rfl⟩
    let dMajor := derivBalAndElim listC dC hmemC
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ trivial trivial
    have hneDisj : disjM ≠ [] := by
      intro heq
      have hmem : Classical.arbitrary V ∈ (Finset.univ.toList : List V) :=
        Finset.mem_toList.mpr (Finset.mem_univ _)
      exact List.ne_nil_of_mem (List.mem_map_of_mem hmem) heq
    let mkBranch : ∀ A ∈ disjM, ExtDerivation (HamAtom V) (insert A Γ) ⊥ := fun A hA =>
      let v : V := Classical.choose (List.mem_map.mp hA)
      have hv : Proposition.atom (⟨m, hmn⟩, v) = A := (Classical.choose_spec (List.mem_map.mp hA)).2
      let sub := buildPiM G hG m (Nat.le_of_lt hmn) (Function.update p ⟨m, hmn⟩ v)
      have hctx : insert (alphaG G) (xpSuffixCtx m (Function.update p ⟨m, hmn⟩ v)) =
          insert A Γ := by
        rw [← hv]; exact (xpSuffixCtx_update G hmn p v).symm
      hctx ▸ sub.1
    refine ⟨ExtDerivation.orENary hneDisj dMajor.1 mkBranch, ?_, ?_⟩
    · refine ⟨dMajor.2.1, dMajor.2.2.2.1, fun A hA => ?_⟩
      dsimp only [mkBranch]
      set v : V := Classical.choose (List.mem_map.mp hA)
      have hv : Proposition.atom (⟨m, hmn⟩, v) = A := (Classical.choose_spec (List.mem_map.mp hA)).2
      let sub := buildPiM G hG m (Nat.le_of_lt hmn) (Function.update p ⟨m, hmn⟩ v)
      have hctx : insert (alphaG G) (xpSuffixCtx m (Function.update p ⟨m, hmn⟩ v)) =
          insert A Γ := by
        rw [← hv]; exact (xpSuffixCtx_update G hmn p v).symm
      rw [(extDeriv_ctx_cast hctx sub.1).1]
      exact sub.2.1
    · simp only [ExtDerivation.height]
      have hmajH : derivHeight dMajor.1 ≤ 3 + n := by
        have hh : derivHeight dMajor.1 ≤ 3 + Nat.clog 2 listC.length := dMajor.2.2.2.2
        have hlenC : listC.length = n := by simp [listC, n]
        have hcl : Nat.clog 2 listC.length ≤ n := by rw [hlenC]; exact clog_two_le_self n
        omega
      have hn1 : 1 ≤ n := Fintype.card_pos
      have hmajBound : derivHeight dMajor.1 ≤ 3 * n ^ 2 + 10 + m := by nlinarith
      have hbrBound :
          ((disjM.attach.map (fun ⟨B, hB⟩ => (mkBranch B hB).height)).max?.getD 0) ≤
            3 * n ^ 2 + 10 + m := by
        cases hmax : (disjM.attach.map (fun ⟨B, hB⟩ => (mkBranch B hB).height)).max? with
        | none => simp
        | some k =>
          simp only [Option.getD_some]
          have hmemK : k ∈ disjM.attach.map (fun ⟨B, hB⟩ => (mkBranch B hB).height) :=
            List.max?_mem hmax
          rcases List.mem_map.mp hmemK with ⟨⟨A, hA⟩, _, rfl⟩
          dsimp only [mkBranch]
          set v : V := Classical.choose (List.mem_map.mp hA)
          have hv : Proposition.atom (⟨m, hmn⟩, v) = A :=
            (Classical.choose_spec (List.mem_map.mp hA)).2
          let sub := buildPiM G hG m (Nat.le_of_lt hmn) (Function.update p ⟨m, hmn⟩ v)
          have hctx : insert (alphaG G) (xpSuffixCtx m (Function.update p ⟨m, hmn⟩ v)) =
              insert A Γ := by
            rw [← hv]; exact (xpSuffixCtx_update G hmn p v).symm
          rw [(extDeriv_ctx_cast hctx sub.1).2]
          exact sub.2.2
      exact Nat.add_le_add_right (max_le hmajBound hbrBound) 1

/-- **Lemma 9** (`AddendumHamiltonian1.tex:417-422`): For any non-Hamiltonian directed graph `G`
on `n > 0` vertices and any `p : Fin n → V`, `Π_p^n` is a normal intuitionistic tree-like
deduction in the extended ND system with conclusion `⊥`, sole open assumption `α_G`, and
`height(Π_p^n) ≤ 4 * n² + 10 = O(n²)`. -/
noncomputable def lemma9_pi_p_n {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G)
    (p : Fin (Fintype.card V) → V) :
    { D : ExtDerivation (HamAtom V) {alphaG G} ⊥ //
      D.IsNormal ∧ D.height ≤ 4 * (Fintype.card V) ^ 2 + 10 } := by
  let res := buildPiM G hG (Fintype.card V) le_rfl p
  have hctx : insert (alphaG G) (xpSuffixCtx (Fintype.card V) p) = {alphaG G} := by
    rw [xpSuffixCtx_card]; rfl
  refine ⟨hctx ▸ res.1, ?_, ?_⟩
  · rw [(extDeriv_ctx_cast hctx res.1).1]; exact res.2.1
  · rw [(extDeriv_ctx_cast hctx res.1).2]
    have hh := res.2.2
    have hn : Fintype.card V ≤ (Fintype.card V) ^ 2 := by nlinarith
    omega

/-- Parallel construction of `widehat_Pi` directly in basic `Cslib` intuitionistic ND (unfolding
each `n`-ary `∨`-elimination via `derivBalOrElim`), preserving normality and minimality with
height `≤ 3 * n² + 10 + m * (2 * n + 4)`. -/
noncomputable def buildWidehatPiM {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G) :
    (m : ℕ) → (hm : m ≤ Fintype.card V) → (p : Fin (Fintype.card V) → V) →
    { d : Derivation (IPL (HamAtom V)) (insert (alphaG G) (xpSuffixCtx m p)) ⊥ //
      derivIsNormal d ∧ derivIsMinimal d ∧
        derivHeight d ≤ 3 * (Fintype.card V) ^ 2 + 10 + m * (2 * Fintype.card V + 4) }
  | 0, _, p =>
    let base := lemma8_pi_p G hG p
    have hEq : insert (alphaG G) (xpCtx p) = insert (alphaG G) (xpSuffixCtx 0 p) := by
      rw [xpSuffixCtx_zero]
    ⟨hEq ▸ base.1,
      by rw [(deriv_ctx_cast hEq base.1).1]; exact base.2.1,
      by rw [(deriv_ctx_cast hEq base.1).2.1]; exact base.2.2.1,
      by rw [(deriv_ctx_cast hEq base.1).2.2]; simpa using base.2.2.2⟩
  | m + 1, hm, p => by
    classical
    let n := Fintype.card V
    have hmn : m < n := Nat.lt_of_succ_le hm
    let Γ := insert (alphaG G) (xpSuffixCtx (m + 1) p)
    let dAlpha : Derivation (IPL (HamAtom V)) Γ (alphaG G) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    let d1 : Derivation (IPL (HamAtom V)) Γ
        (Cslib.Logic.HasAnd.and (.and (.and hamA hamB) hamC) hamD) := Derivation.andE₁ dAlpha
    let d2 : Derivation (IPL (HamAtom V)) Γ (Cslib.Logic.HasAnd.and (.and hamA hamB) hamC) :=
      Derivation.andE₁ d1
    let dC : Derivation (IPL (HamAtom V)) Γ hamC := Derivation.andE₂ d2
    let listC := (List.finRange n).map fun i =>
      balOr ((Finset.univ.toList : List V).map fun v => Proposition.atom (i, v))
    let disjM := (Finset.univ.toList : List V).map fun v =>
      Proposition.atom ((⟨m, hmn⟩ : Fin n), v)
    have hmemC : balOr disjM ∈ listC :=
      List.mem_map.mpr ⟨⟨m, hmn⟩, List.mem_finRange _, rfl⟩
    let dMajor := derivBalAndElim listC dC hmemC
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ trivial trivial
    have hneDisj : disjM ≠ [] := by
      intro heq
      have hmem : Classical.arbitrary V ∈ (Finset.univ.toList : List V) :=
        Finset.mem_toList.mpr (Finset.mem_univ _)
      exact List.ne_nil_of_mem (List.mem_map_of_mem hmem) heq
    let bH := 3 * n ^ 2 + 10 + m * (2 * n + 4)
    let branches : ∀ A ∈ disjM, { d : Derivation (IPL (HamAtom V)) (insert A Γ) ⊥ //
        derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH } := fun A hA =>
      let v : V := Classical.choose (List.mem_map.mp hA)
      have hv : Proposition.atom (⟨m, hmn⟩, v) = A := (Classical.choose_spec (List.mem_map.mp hA)).2
      let sub := buildWidehatPiM G hG m (Nat.le_of_lt hmn) (Function.update p ⟨m, hmn⟩ v)
      have hctx : insert (alphaG G) (xpSuffixCtx m (Function.update p ⟨m, hmn⟩ v)) =
          insert A Γ := by
        rw [← hv]; exact (xpSuffixCtx_update G hmn p v).symm
      ⟨hctx ▸ sub.1,
        by rw [(deriv_ctx_cast hctx sub.1).1]; exact sub.2.1,
        by rw [(deriv_ctx_cast hctx sub.1).2.1]; exact sub.2.2.1,
        by rw [(deriv_ctx_cast hctx sub.1).2.2]; exact sub.2.2.2⟩
    let res := derivBalOrElim disjM hneDisj dMajor.1 dMajor.2.1 dMajor.2.2.1 dMajor.2.2.2.1
      bH branches
    refine ⟨res.1, res.2.1, res.2.2.1, ?_⟩
    have hh := res.2.2.2
    have hmajH : derivHeight dMajor.1 ≤ 3 + n := by
      have hm1 : derivHeight dMajor.1 ≤ 3 + Nat.clog 2 listC.length := dMajor.2.2.2.2
      have hlenC : listC.length = n := by simp [listC, n]
      have hcl : Nat.clog 2 listC.length ≤ n := by rw [hlenC]; exact clog_two_le_self n
      omega
    have hlenD : disjM.length = n := by simp [disjM, n]
    have hclD : Nat.clog 2 disjM.length ≤ n := by rw [hlenD]; exact clog_two_le_self n
    calc
      derivHeight res.1 ≤ derivHeight dMajor.1 + bH + Nat.clog 2 disjM.length := hh
      _ ≤ (3 + n) + (3 * n ^ 2 + 10 + m * (2 * n + 4)) + n := by omega
      _ ≤ 3 * n ^ 2 + 10 + (m + 1) * (2 * n + 4) := by ring_nf; omega

/-- **Corollary 10** (`AddendumHamiltonian1.tex:447-450`): `∂` is a normal minimal intuitionistic
tree-like ND proof of `α_G → ⊥` whose height is polynomial in `n` (`≤ 10 * n³ + 11`). -/
noncomputable def corollary10_partial {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : ¬ HasHamiltonianPath G) :
    { d : Derivation (IPL (HamAtom V)) ∅ (Cslib.Logic.HasImp.imp (alphaG G) ⊥) //
      derivIsNormal d ∧ derivIsMinimal d ∧
        derivHeight d ≤ 10 * (Fintype.card V) ^ 3 + 11 } := by
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  let pId : Fin n → V := (Fintype.equivFin V).symm
  let wPi := buildWidehatPiM G hG n le_rfl pId
  have hctx : insert (alphaG G) (xpSuffixCtx n pId) = insert (alphaG G) ∅ := by
    rw [xpSuffixCtx_card]
  let wPi0 : Derivation (IPL (HamAtom V)) (insert (alphaG G) ∅) ⊥ := hctx ▸ wPi.1
  let d : Derivation (IPL (HamAtom V)) ∅ (Cslib.Logic.HasImp.imp (alphaG G) ⊥) :=
    Derivation.impI ∅ wPi0
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [show d = Derivation.impI ∅ wPi0 from rfl, derivIsNormal_impI,
      (deriv_ctx_cast hctx wPi.1).1]
    exact wPi.2.1
  · rw [show d = Derivation.impI ∅ wPi0 from rfl, derivIsMinimal_impI,
      (deriv_ctx_cast hctx wPi.1).2.1]
    exact wPi.2.2.1
  · simp only [d, derivHeight_impI, wPi0, (deriv_ctx_cast hctx wPi.1).2.2]
    have hh := wPi.2.2.2
    change derivHeight wPi.1 ≤ 3 * n ^ 2 + 10 + n * (2 * n + 4) at hh
    have hpoly : 3 * n ^ 2 + 10 + n * (2 * n + 4) + 1 ≤ 10 * n ^ 3 + 11 := by
      have h1 : n ^ 2 ≤ n ^ 3 := by nlinarith
      have h2 : n ≤ n ^ 3 := by nlinarith
      nlinarith
    exact (Nat.add_le_add_right hh 1).trans hpoly

/-- **Claim 7** (`AddendumHamiltonian1.tex:245-249`): A finite nonempty directed graph `G` is
non-Hamiltonian if and only if there exists a normal intuitionistic tree-like ND proof of
`α_G → ⊥` whose height is polynomial in `n = card V` (explicitly `≤ 10 * n³ + 11`). -/
theorem claim7_non_hamiltonian_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] :
    ¬ HasHamiltonianPath G ↔
      ∃ d : Derivation (IPL (HamAtom V)) ∅ (Cslib.Logic.HasImp.imp (alphaG G) ⊥),
        derivIsNormal d ∧ derivHeight d ≤ 10 * (Fintype.card V) ^ 3 + 11 := by
  constructor
  · intro hG
    let res := corollary10_partial G hG
    exact ⟨res.1, res.2.1, res.2.2.2⟩
  · rintro ⟨d, _, _⟩ hHam
    rcases (sat_alphaG_iff_hasHamiltonianPath G).mpr hHam with ⟨σ, hσ⟩
    have hsound := derivation_sound d σ (fun _ h => absurd h (Finset.notMem_empty _))
    simp [hσ] at hsound

end Papers.arxiv_2011_09262
