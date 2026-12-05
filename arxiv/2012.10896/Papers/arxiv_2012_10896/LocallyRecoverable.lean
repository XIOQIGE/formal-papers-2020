module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Recursive methods
   for some problems in coding and random permutations", arXiv:2012.10896 (v1),
   https://arxiv.org/abs/2012.10896v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Locally Recoverable Codes with Partial Locality

This module formalizes locally recoverable codes with partial locality and recursive upper bounds
on their minimum Hamming distance under standard Lean axioms.

For $1 \le k \le n$ and a finite alphabet $\mathcal{A}$ of size $q$, an $(n, k)$-code is a subset
$\mathcal{C} \subseteq \mathcal{A}^n$ of size $q^k$ (or, over a field $F$, a $k$-dimensional
subspace of $F^n$). We formalize coordinate determination, the reach $\mathcal{F}_{\mathcal{U}}$
and maximum reach size $L(w, \mathcal{C})$, $(\Theta, \tau, r)$-partial local correction, the
$(k + \binom{k}{3} + 1, k)$ binary triple-parity plus overall-parity benchmark code for $k \ge 10$,
the reach caps $\Delta(w) \in \{q^w, q^{q^w}\}$ together with a $(9, 2)$ duplicate-coordinate
counterexample ($L(1, \mathcal{C}) = 5 > 4 > 2$) and repaired functional/distinct-coordinate
bounds, and the unconditional recursive minimum-distance bound
$d(\mathcal{C}) \le n - k + 1 - T \cdot \tau$ in both nonlinear and linear settings.

## Main declarations

* `Papers.arxiv_2012_10896.IsNKCode`, `Papers.arxiv_2012_10896.IsLinearNKCode`,
  `Papers.arxiv_2012_10896.DeterminesCoord`, `Papers.arxiv_2012_10896.coordReach`,
  `Papers.arxiv_2012_10896.maxReachCard`, `Papers.arxiv_2012_10896.HasPartialLocalCorrection`,
  `Papers.arxiv_2012_10896.HasFullLocalCorrection`: $(n, k)$-codes, reach, and partial locality.
* `Papers.arxiv_2012_10896.tripleParityLen`, `Papers.arxiv_2012_10896.tripleParityCode`,
  `Papers.arxiv_2012_10896.hasPartialLocalCorrection_tripleParityCode`,
  `Papers.arxiv_2012_10896.not_determinesCoord_last_tripleParityCode`: triple-parity benchmark.
* `Papers.arxiv_2012_10896.nonlinearReachCap`, `Papers.arxiv_2012_10896.linearReachCap`,
  `Papers.arxiv_2012_10896.exists_linearNKCode_maxReachCard_gt_reachCap`,
  `Papers.arxiv_2012_10896.HasPairwiseDistinctCoords`,
  `Papers.arxiv_2012_10896.maxReachCard_le_nonlinearReachCap`,
  `Papers.arxiv_2012_10896.maxReachCard_le_linearReachCap`: reach caps, counterexample, and
  repaired reach bounds.
* `Papers.arxiv_2012_10896.IsFeasibleLocalityStep`, `Papers.arxiv_2012_10896.maxLocalitySteps`,
  `Papers.arxiv_2012_10896.hammingMinDist_le_of_hasPartialLocalCorrection`,
  `Papers.arxiv_2012_10896.hammingMinDist_le_of_linear_hasPartialLocalCorrection`: unconditional
  minimum-distance upper bounds and positive-step non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2012.10896v1`), Section 2:
  * Lines 266–275: `IsNKCode`, `IsLinearNKCode`,
    `DeterminesCoord`, `coordReach`, `maxReachCard`.
  * Lines 276–277: `nonlinearReachCap`, `linearReachCap`,
    `natCard_image_coordReach_le_nonlinearReachCap`, `natCard_image_coordReach_le_linearReachCap`,
    `HasPairwiseDistinctCoords`, `maxReachCard_le_nonlinearReachCap`,
    `maxReachCard_le_linearReachCap`, `exists_linearNKCode_maxReachCard_gt_reachCap`.
  * Lines 278–290 (Definition 1 and example): `HasPartialLocalCorrection`, `HasFullLocalCorrection`,
    `tripleParityLen`, `tripleParityCode`, `isLinearNKCode_tripleParityCode`,
    `hasPartialLocalCorrection_tripleParityCode`, `not_determinesCoord_last_tripleParityCode`.
  * Lines 296–366 (Theorem 1, , , ):
    `IsFeasibleLocalityStep`, `maxLocalitySteps`, `hammingMinDist_le_of_hasPartialLocalCorrection`,
    `hammingMinDist_le_of_linear_hasPartialLocalCorrection`.

## Formalization Notes

In `arXiv:2012.10896v1`, Section 2 (lines 276–277), the prose bound $L(w, \mathcal{C}) \le
\Delta(w)$ on the number of coordinate *positions* in $\mathcal{F}_{\mathcal{U}}$ need not hold
when distinct coordinates induce identical functionals on $\mathcal{C}$:
`exists_linearNKCode_maxReachCard_gt_reachCap` exhibits a $(9, 2)$ binary linear code with $(2, 2)$
full local correction and minimum distance $3$ satisfying $L(1, \mathcal{C}) = 5 > 4 > 2$. The cap
holds unconditionally for distinct induced coordinate functionals on $\mathcal{C}$ and for
$L(w, \mathcal{C})$ under `HasPairwiseDistinctCoords`, while Theorem 1 itself
holds unconditionally without `HasPairwiseDistinctCoords`.
-/

public section

namespace Papers.arxiv_2012_10896

private lemma set_nontrivial_of_one_lt_natCard {α : Type*} {S : Set α} (h : 1 < Nat.card S) :
    S.Nontrivial := by
  by_contra hnot
  rcases (Set.not_nontrivial_iff.mp hnot).eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp at h

private lemma finset_card_sdiff_of_subset {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s ⊆ t) : (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma submodule_natCard_eq_pow_finrank {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (W : Submodule F V) :
    Nat.card W = Fintype.card F ^ Module.finrank F W := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := W)]

/-! ### Codes, coordinate determination, and reach -/

section CodesAndReach

/-- An $(n, k)$-code over a finite alphabet $A$ is a subset $C \subseteq A^n$ with $1 \le k \le n$
and cardinality $\lvert C\rvert = \lvert A\rvert^k$. -/
def IsNKCode {n : ℕ} {A : Type*} [Fintype A] (C : Set (Fin n → A)) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ Nat.card C = Fintype.card A ^ k

/-- Unfolding characterization of `IsNKCode`. -/
theorem isNKCode_def {n : ℕ} {A : Type*} [Fintype A] (C : Set (Fin n → A)) (k : ℕ) :
    IsNKCode C k = (1 ≤ k ∧ k ≤ n ∧ Nat.card C = Fintype.card A ^ k) := by rfl

@[simp, grind =]
theorem isNKCode_iff {n : ℕ} {A : Type*} [Fintype A] {C : Set (Fin n → A)} {k : ℕ} :
    IsNKCode C k ↔ 1 ≤ k ∧ k ≤ n ∧ Nat.card C = Fintype.card A ^ k := by rfl

/-- Every $(n, k)$-code over a nontrivial finite alphabet contains at least two codewords. -/
theorem IsNKCode.nontrivial {n : ℕ} {A : Type*} [Fintype A] [Nontrivial A]
    {C : Set (Fin n → A)} {k : ℕ} (hC : IsNKCode C k) : C.Nontrivial :=
  set_nontrivial_of_one_lt_natCard <| hC.2.2 ▸
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      ((Nat.pow_le_pow_left Fintype.one_lt_card 1).trans
        (Nat.pow_le_pow_right Fintype.card_pos hC.1))

/-- A linear $(n, k)$-code over a field $F$ is an $F$-linear subspace $C \le F^n$ with
$1 \le k \le n$ and $\dim_F C = k$. -/
def IsLinearNKCode {n : ℕ} {F : Type*} [Field F] (C : TauCeti.LinearCode F (Fin n)) (k : ℕ) :
    Prop := 1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k

/-- Unfolding characterization of `IsLinearNKCode`. -/
theorem isLinearNKCode_def {n : ℕ} {F : Type*} [Field F] (C : TauCeti.LinearCode F (Fin n))
    (k : ℕ) : IsLinearNKCode C k = (1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k) := by rfl

@[simp, grind =]
theorem isLinearNKCode_iff {n : ℕ} {F : Type*} [Field F] {C : TauCeti.LinearCode F (Fin n)}
    {k : ℕ} : IsLinearNKCode C k ↔ 1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k := by rfl

/-- Every linear $(n, k)$-code is nonzero since $k \ge 1$. -/
theorem IsLinearNKCode.ne_bot {n : ℕ} {F : Type*} [Field F] {C : TauCeti.LinearCode F (Fin n)}
    {k : ℕ} (hC : IsLinearNKCode C k) : C ≠ ⊥ := by
  rintro rfl; have hk : 1 ≤ Module.finrank F (⊥ : TauCeti.LinearCode F (Fin n)) := hC.2.2 ▸ hC.1
  simp at hk

/-- Over a finite field $F$, every linear $(n, k)$-code is an $(n, k)$-code of size
$\lvert F\rvert^k$. -/
theorem IsLinearNKCode.isNKCode {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {C : TauCeti.LinearCode F (Fin n)} {k : ℕ} (hC : IsLinearNKCode C k) :
    IsNKCode (C : Set (Fin n → F)) k :=
  ⟨hC.1, hC.2.1, (submodule_natCard_eq_pow_finrank C).trans (by rw [hC.2.2])⟩

/-- Coordinate $j$ is determined by $U$ on $C \subseteq A^n$ if $j \notin U$ and there exists
$g : A^U \to A$ such that $c_j = g(c|_U)$ for every $c \in C$. -/
def DeterminesCoord {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (U : Finset (Fin n))
    (j : Fin n) : Prop := j ∉ U ∧ ∃ g : (U → A) → A, ∀ c ∈ C, c j = g (fun i ↦ c i.1)

/-- Unfolding characterization of `DeterminesCoord`. -/
theorem determinesCoord_def {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (U : Finset (Fin n))
    (j : Fin n) :
    DeterminesCoord C U j = (j ∉ U ∧ ∃ g : (U → A) → A, ∀ c ∈ C, c j = g (fun i ↦ c i.1)) := by rfl

@[simp, grind =]
theorem determinesCoord_iff {n : ℕ} {A : Type*} {C : Set (Fin n → A)} {U : Finset (Fin n)}
    {j : Fin n} :
    DeterminesCoord C U j ↔ j ∉ U ∧ ∃ g : (U → A) → A, ∀ c ∈ C, c j = g (fun i ↦ c i.1) := by rfl

/-- Any coordinate determined by $U$ lies outside $U$. -/
theorem DeterminesCoord.notMem {n : ℕ} {A : Type*} {C : Set (Fin n → A)} {U : Finset (Fin n)}
    {j : Fin n} (h : DeterminesCoord C U j) : j ∉ U := h.1

/-- Codewords in $C$ agreeing on $U$ also agree at any coordinate $j$ determined by $U$. -/
theorem DeterminesCoord.eq_of_eq_on {n : ℕ} {A : Type*} {C : Set (Fin n → A)}
    {U : Finset (Fin n)} {j : Fin n} (h : DeterminesCoord C U j) {c₁ c₂ : Fin n → A}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (heq : ∀ i ∈ U, c₁ i = c₂ i) : c₁ j = c₂ j :=
  let ⟨_, g, hg⟩ := h
  (hg c₁ hc₁).trans ((congrArg g (funext fun i ↦ heq i.1 i.2)).trans (hg c₂ hc₂).symm)

/-- Over a nonempty alphabet $A$, $U$ determines $j$ on $C$ iff $j \notin U$ and codewords in $C$
agreeing on $U$ agree at $j$. -/
theorem determinesCoord_iff_eq_of_eq_on {n : ℕ} {A : Type*} [Nonempty A] (C : Set (Fin n → A))
    (U : Finset (Fin n)) (j : Fin n) :
    DeterminesCoord C U j ↔
      j ∉ U ∧ ∀ c₁ ∈ C, ∀ c₂ ∈ C, (∀ i ∈ U, c₁ i = c₂ i) → c₁ j = c₂ j := by
  refine ⟨fun h ↦ ⟨h.notMem, fun _ hc₁ _ hc₂ heq ↦ h.eq_of_eq_on hc₁ hc₂ heq⟩, fun ⟨hjU, heq⟩ ↦ ?_⟩
  classical
  refine ⟨hjU, fun u ↦ if h : ∃ c ∈ C, (fun i : U ↦ c i.1) = u then h.choose j
    else Classical.arbitrary A, fun c hc ↦ ?_⟩
  have hex : ∃ c' ∈ C, (fun i : U ↦ c' i.1) = fun i : U ↦ c i.1 := ⟨c, hc, rfl⟩
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact heq c hc hex.choose hex.choose_spec.1 fun i hi ↦ (congrFun hex.choose_spec.2 ⟨i, hi⟩).symm

/-- Monotonicity of coordinate determination under enlarging $U \subseteq V$ when $j \notin V$. -/
theorem DeterminesCoord.mono_subset {n : ℕ} {A : Type*} {C : Set (Fin n → A)}
    {U V : Finset (Fin n)} {j : Fin n} (hUV : U ⊆ V) (hjV : j ∉ V)
    (h : DeterminesCoord C U j) : DeterminesCoord C V j :=
  let ⟨_, g, hg⟩ := h; ⟨hjV, fun v ↦ g (fun i : U ↦ v ⟨i.1, hUV i.2⟩), fun c hc ↦ hg c hc⟩

/-- The reach $\mathcal{F}_U$ of $U$ with respect to $C$ is the finite set of coordinates outside
$U$ determined by $U$. -/
noncomputable def coordReach {n : ℕ} {A : Type*} (C : Set (Fin n → A))
    (U : Finset (Fin n)) : Finset (Fin n) :=
  let _ := Classical.decPred (DeterminesCoord C U); Finset.univ.filter (DeterminesCoord C U)

@[simp, grind =]
theorem mem_coordReach_iff {n : ℕ} {A : Type*} {C : Set (Fin n → A)} {U : Finset (Fin n)}
    {j : Fin n} : j ∈ coordReach C U ↔ DeterminesCoord C U j := by simp [coordReach]

/-- Every coordinate subset $U$ is disjoint from its reach `coordReach C U`. -/
theorem disjoint_coordReach {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (U : Finset (Fin n)) :
    Disjoint U (coordReach C U) :=
  Finset.disjoint_left.mpr fun _ hiU hiR ↦ (mem_coordReach_iff.mp hiR).notMem hiU

/-- Enlarging $U \subseteq V$ enlarges $U \cup \mathcal{F}_U \subseteq V \cup \mathcal{F}_V$. -/
theorem subset_union_coordReach_of_subset {n : ℕ} {A : Type*} (C : Set (Fin n → A))
    {U V : Finset (Fin n)} (hUV : U ⊆ V) : U ∪ coordReach C U ⊆ V ∪ coordReach C V := fun j hj ↦ by
  rw [Finset.mem_union] at hj ⊢
  by_cases hjV : j ∈ V
  · exact Or.inl hjV
  · exact hj.elim (fun hjU ↦ False.elim (hjV (hUV hjU))) fun hjR ↦
      Or.inr (mem_coordReach_iff.mpr ((mem_coordReach_iff.mp hjR).mono_subset hUV hjV))

/-- Transitivity of coordinate determination: if $T \subseteq U \cup \mathcal{F}_U$, then any
coordinate $j \notin U$ determined by $T$ is also determined by $U$. -/
theorem DeterminesCoord.of_subset_union_coordReach {n : ℕ} {A : Type*} {C : Set (Fin n → A)}
    {U T : Finset (Fin n)} {j : Fin n} (hTU : T ⊆ U ∪ coordReach C U)
    (hj : DeterminesCoord C T j) (hjU : j ∉ U) : DeterminesCoord C U j := by
  classical
  obtain ⟨-, g, hg⟩ := hj
  have hmem : ∀ i : T, i.1 ∈ U ∨ ∃ f : (U → A) → A, ∀ c ∈ C, c i.1 = f (fun k ↦ c k.1) := fun i ↦
    (Finset.mem_union.mp (hTU i.2)).elim Or.inl fun hiR ↦ Or.inr (mem_coordReach_iff.mp hiR).2
  let lift : (U → A) → (T → A) := fun u i ↦
    if hiU : i.1 ∈ U then u ⟨i.1, hiU⟩ else ((hmem i).resolve_left hiU).choose u
  refine ⟨hjU, fun u ↦ g (lift u), fun c hc ↦ ?_⟩
  have hlift : lift (fun k : U ↦ c k.1) = fun i : T ↦ c i.1 := funext fun i ↦ by
    dsimp only [lift]
    split_ifs with hiU
    · rfl
    · exact (((hmem i).resolve_left hiU).choose_spec c hc).symm
  dsimp only; rw [hlift, hg c hc]

/-- Closure idempotence of coordinate reach: if $T \subseteq U \cup \mathcal{F}_U$, then
$T \cup \mathcal{F}_T \subseteq U \cup \mathcal{F}_U$. -/
theorem union_coordReach_subset_of_subset_union_coordReach {n : ℕ} {A : Type*}
    {C : Set (Fin n → A)} {U T : Finset (Fin n)} (hTU : T ⊆ U ∪ coordReach C U) :
    T ∪ coordReach C T ⊆ U ∪ coordReach C U := fun j hj ↦
  (Finset.mem_union.mp hj).elim (fun hjT ↦ hTU hjT) fun hjR ↦ by
    by_cases hjU : j ∈ U
    · exact Finset.mem_union_left _ hjU
    · exact Finset.mem_union_right _
        (mem_coordReach_iff.mpr ((mem_coordReach_iff.mp hjR).of_subset_union_coordReach hTU hjU))

/-- Maximum reach cardinality $L(w, C) = \max_{\lvert U\rvert = w} \lvert\mathcal{F}_U\rvert$. -/
noncomputable def maxReachCard {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (w : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard w).sup fun U ↦ (coordReach C U).card

/-- Unfolding characterization of `maxReachCard`. -/
theorem maxReachCard_def {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (w : ℕ) :
    maxReachCard C w =
      ((Finset.univ : Finset (Fin n)).powersetCard w).sup fun U ↦ (coordReach C U).card := by rfl

/-- Every $w$-element coordinate subset $U$ has reach cardinality at most `maxReachCard C w`. -/
theorem coordReach_card_le_maxReachCard {n : ℕ} {A : Type*} (C : Set (Fin n → A))
    {U : Finset (Fin n)} {w : ℕ} (hU : U.card = w) : (coordReach C U).card ≤ maxReachCard C w :=
  Finset.le_sup (f := fun V ↦ (coordReach C V).card)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩)

/-- Whenever $w \le n$, some $w$-element coordinate subset $U$ attains `maxReachCard C w`. -/
theorem exists_card_eq_and_coordReach_card_eq_maxReachCard {n : ℕ} {A : Type*}
    (C : Set (Fin n → A)) {w : ℕ} (hw : w ≤ n) :
    ∃ U : Finset (Fin n), U.card = w ∧ (coordReach C U).card = maxReachCard C w := by
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard w).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hw)
  obtain ⟨U, hU, hsup⟩ := Finset.exists_mem_eq_sup _ hne fun V ↦ (coordReach C V).card
  exact ⟨U, (Finset.mem_powersetCard.mp hU).2, hsup.symm⟩

end CodesAndReach

/-! ### Partial and full local correction capability and the triple-parity benchmark code -/

section PartialLocalityAndBenchmark

/-- A code $C \subseteq A^n$ has $(\Theta, \tau, r)$-local correction capability if every subset
$P \subseteq \Theta$ of cardinality $\tau$ admits a set $T \subseteq \mathrm{univ} \setminus P$ of
cardinality at most $r$ determining every coordinate in $P$. -/
def HasPartialLocalCorrection {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (Θ : Finset (Fin n))
    (τ r : ℕ) : Prop :=
  ∀ P ⊆ Θ, P.card = τ → ∃ T ⊆ Finset.univ \ P, T.card ≤ r ∧ ∀ j ∈ P, DeterminesCoord C T j

/-- Unfolding characterization of `HasPartialLocalCorrection`. -/
theorem hasPartialLocalCorrection_def {n : ℕ} {A : Type*} (C : Set (Fin n → A))
    (Θ : Finset (Fin n)) (τ r : ℕ) :
    HasPartialLocalCorrection C Θ τ r =
      (∀ P ⊆ Θ, P.card = τ →
        ∃ T ⊆ Finset.univ \ P, T.card ≤ r ∧ ∀ j ∈ P, DeterminesCoord C T j) := by rfl

@[simp, grind =]
theorem hasPartialLocalCorrection_iff {n : ℕ} {A : Type*} {C : Set (Fin n → A)}
    {Θ : Finset (Fin n)} {τ r : ℕ} :
    HasPartialLocalCorrection C Θ τ r ↔
      ∀ P ⊆ Θ, P.card = τ →
        ∃ T ⊆ Finset.univ \ P, T.card ≤ r ∧ ∀ j ∈ P, DeterminesCoord C T j := by rfl

/-- A code $C \subseteq A^n$ has $(\tau, r)$-full local correction capability if it has
$(\Theta, \tau, r)$-local correction capability on $\Theta = \mathrm{univ}$. -/
def HasFullLocalCorrection {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (τ r : ℕ) : Prop :=
  HasPartialLocalCorrection C Finset.univ τ r

/-- Unfolding characterization of `HasFullLocalCorrection`. -/
theorem hasFullLocalCorrection_def {n : ℕ} {A : Type*} (C : Set (Fin n → A)) (τ r : ℕ) :
    HasFullLocalCorrection C τ r = HasPartialLocalCorrection C Finset.univ τ r := by rfl

@[simp, grind =]
theorem hasFullLocalCorrection_iff {n : ℕ} {A : Type*} {C : Set (Fin n → A)} {τ r : ℕ} :
    HasFullLocalCorrection C τ r ↔ HasPartialLocalCorrection C Finset.univ τ r := by rfl

/-- Block length $k + \binom{k}{3} + 1$ of the binary triple-parity plus overall-parity code. -/
@[expose]
def tripleParityLen (k : ℕ) : ℕ := k + Nat.choose k 3 + 1

/-- Functional definition of `tripleParityLen`. -/
theorem tripleParityLen_def : tripleParityLen = fun k ↦ k + Nat.choose k 3 + 1 := rfl

@[simp, grind =]
theorem tripleParityLen_apply (k : ℕ) : tripleParityLen k = k + Nat.choose k 3 + 1 := rfl

private noncomputable def tripleSubsetsEquiv (k : ℕ) :
    {s : Finset (Fin k) // s.card = 3} ≃ Fin (Nat.choose k 3) := by
  refine Fintype.equivFinOfCardEq ?_
  let heq : {s : Finset (Fin k) // s.card = 3} ≃
      ↥((Finset.univ : Finset (Fin k)).powersetCard 3) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private def tripleSysIdx {k : ℕ} (i : Fin k) : Fin (tripleParityLen k) :=
  ⟨i.1, by simp [tripleParityLen]; omega⟩

private noncomputable def tripleSumIdx {k : ℕ} (s : {s : Finset (Fin k) // s.card = 3}) :
    Fin (tripleParityLen k) :=
  ⟨k + (tripleSubsetsEquiv k s).1, by
    have hlt := (tripleSubsetsEquiv k s).2; simp only [tripleParityLen]; omega⟩

private noncomputable def tripleParityEncode (k : ℕ) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (tripleParityLen k) → ZMod 2) where
  toFun u j :=
    if h1 : j.1 < k then u ⟨j.1, h1⟩
    else if h2 : j.1 < k + Nat.choose k 3 then
      ∑ x ∈ ((tripleSubsetsEquiv k).symm ⟨j.1 - k, by omega⟩).1, u x
    else ∑ x : Fin k, u x
  map_add' u v := by
    ext j; simp only [Pi.add_apply]; split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' a u := by
    ext j; simp only [RingHom.id_apply, Pi.smul_apply]; split_ifs <;> simp [Finset.mul_sum]

private lemma tripleParityEncode_sysIdx {k : ℕ} (u : Fin k → ZMod 2) (i : Fin k) :
    tripleParityEncode k u (tripleSysIdx i) = u i := by
  change (if h1 : i.1 < k then u ⟨i.1, h1⟩ else _) = u i
  rw [dite_eq_left_of_eq_true (eq_true i.2)]

private lemma tripleParityEncode_sumIdx {k : ℕ} (u : Fin k → ZMod 2)
    (s : {s : Finset (Fin k) // s.card = 3}) :
    tripleParityEncode k u (tripleSumIdx s) = ∑ x ∈ s.1, u x := by
  have h1 : ¬ (tripleSumIdx s).1 < k := by simp [tripleSumIdx]
  have h2 : (tripleSumIdx s).1 < k + Nat.choose k 3 := by
    simp [tripleSumIdx, (tripleSubsetsEquiv k s).2]
  change (if h : (tripleSumIdx s).1 < k then u ⟨(tripleSumIdx s).1, h⟩
    else if h' : (tripleSumIdx s).1 < k + Nat.choose k 3 then
      ∑ x ∈ ((tripleSubsetsEquiv k).symm ⟨(tripleSumIdx s).1 - k, by omega⟩).1, u x
    else ∑ x : Fin k, u x) = ∑ x ∈ s.1, u x
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  have hidx : (⟨(tripleSumIdx s).1 - k, by omega⟩ : Fin (Nat.choose k 3)) =
      tripleSubsetsEquiv k s := by ext; simp [tripleSumIdx]
  rw [hidx, Equiv.symm_apply_apply]

private lemma tripleParityEncode_last {k : ℕ} (u : Fin k → ZMod 2) :
    tripleParityEncode k u (Fin.last (k + Nat.choose k 3)) = ∑ x : Fin k, u x := by
  have h1 : ¬ (Fin.last (k + Nat.choose k 3)).1 < k := by simp [Fin.val_last]
  have h2 : ¬ (Fin.last (k + Nat.choose k 3)).1 < k + Nat.choose k 3 := by simp [Fin.val_last]
  change (if ha : (Fin.last (k + Nat.choose k 3)).1 < k then _
    else if hb : (Fin.last (k + Nat.choose k 3)).1 < k + Nat.choose k 3 then _
    else ∑ x : Fin k, u x) = ∑ x : Fin k, u x
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- The binary linear code of length $k + \binom{k}{3} + 1$ encoding $u \in \mathbb{F}_2^k$ into
its $k$ systematic bits, all $\binom{k}{3}$ triple sums, and the overall parity bit. -/
noncomputable def tripleParityCode (k : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin (tripleParityLen k)) :=
  LinearMap.range (tripleParityEncode k)

private lemma injective_tripleParityEncode (k : ℕ) :
    Function.Injective (tripleParityEncode k) := fun u v huv ↦ funext fun i ↦ by
  have h := congrFun huv (tripleSysIdx i)
  rwa [tripleParityEncode_sysIdx, tripleParityEncode_sysIdx] at h

/-- For every $k \ge 1$, `tripleParityCode k` is a linear $(k + \binom{k}{3} + 1, k)$-code over
$\mathbb{F}_2$. -/
theorem isLinearNKCode_tripleParityCode {k : ℕ} (hk : 1 ≤ k) :
    IsLinearNKCode (tripleParityCode k) k := by
  refine ⟨hk, by simp [tripleParityLen]; omega, ?_⟩
  rw [tripleParityCode, LinearMap.finrank_range_of_inj (injective_tripleParityEncode k),
    Module.finrank_pi, Fintype.card_fin]

/-- For every $k \ge 1$, `tripleParityCode k` is an $(n, k)$-code of cardinality $2^k$ with
$n = k + \binom{k}{3} + 1$. -/
theorem isNKCode_tripleParityCode {k : ℕ} (hk : 1 ≤ k) :
    IsNKCode (tripleParityCode k : Set (Fin (tripleParityLen k) → ZMod 2)) k :=
  (isLinearNKCode_tripleParityCode hk).isNKCode

private lemma add_self_zmod_two (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

/-- For $k \ge 10$, `tripleParityCode k` has $(\Theta, 1, 3)$-local correction capability on
$\Theta = \mathrm{univ} \setminus \{\mathrm{last}\}$. -/
theorem hasPartialLocalCorrection_tripleParityCode {k : ℕ} (hk : 10 ≤ k) :
    HasPartialLocalCorrection
      (tripleParityCode k : Set (Fin (tripleParityLen k) → ZMod 2))
      ((Finset.univ : Finset (Fin (tripleParityLen k))).erase (Fin.last (k + Nat.choose k 3)))
      1 3 := by
  intro P hPΘ hPcard
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hPcard
  have hplast : p ≠ Fin.last (k + Nat.choose k 3) :=
    (Finset.mem_erase.mp (hPΘ (Finset.mem_singleton_self p))).1
  have hplt : p.1 < k + Nat.choose k 3 := by
    have hp2 := p.2
    have hval : p.1 ≠ k + Nat.choose k 3 := fun h ↦ hplast (Fin.ext h)
    simp only [tripleParityLen] at hp2; omega
  by_cases hsys : p.1 < k
  · let j : Fin k := ⟨p.1, hsys⟩
    have hp_eq : p = tripleSysIdx j := Fin.ext rfl
    have herase_card : 3 ≤ ((Finset.univ : Finset (Fin k)).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq herase_card
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hBcard
    have hja : j ≠ a := ((Finset.mem_erase.mp (hBsub (by simp))).1).symm
    have hjb : j ≠ b := ((Finset.mem_erase.mp (hBsub (by simp))).1).symm
    have hjc : j ≠ c := ((Finset.mem_erase.mp (hBsub (by simp))).1).symm
    let i₁ := tripleSumIdx ⟨{j, a, b}, Finset.card_eq_three.mpr ⟨j, a, b, hja, hjb, hab, rfl⟩⟩
    let i₂ := tripleSumIdx ⟨{j, a, c}, Finset.card_eq_three.mpr ⟨j, a, c, hja, hjc, hac, rfl⟩⟩
    let i₃ := tripleSumIdx ⟨{j, b, c}, Finset.card_eq_three.mpr ⟨j, b, c, hjb, hjc, hbc, rfl⟩⟩
    let T : Finset (Fin (tripleParityLen k)) := {i₁, i₂, i₃}
    have hp_notMem_T : p ∉ T := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro heq; have hv := congrArg Fin.val heq
         simp only [i₁, i₂, i₃, tripleSumIdx] at hv; omega)
    refine ⟨T, fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxp ↦ hp_notMem_T ((Finset.mem_singleton.mp hxp) ▸ hx)⟩, ?_, ?_⟩
    · calc T.card ≤ ({i₂, i₃} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({i₃} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by rw [Finset.card_singleton]
    · intro q hq
      rw [Finset.mem_singleton.mp hq]
      have hm1 : i₁ ∈ T := Finset.mem_insert_self _ _
      have hm2 : i₂ ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hm3 : i₃ ∈ T :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨hp_notMem_T, fun f ↦ f ⟨i₁, hm1⟩ + f ⟨i₂, hm2⟩ + f ⟨i₃, hm3⟩, ?_⟩
      rintro w ⟨u, rfl⟩
      dsimp only
      rw [hp_eq, tripleParityEncode_sysIdx, tripleParityEncode_sumIdx, tripleParityEncode_sumIdx,
        tripleParityEncode_sumIdx]
      change u j = ({j, a, b} : Finset (Fin k)).sum u + ({j, a, c} : Finset (Fin k)).sum u +
        ({j, b, c} : Finset (Fin k)).sum u
      rw [Finset.sum_insert (by simp [hja, hjb]), Finset.sum_pair hab,
        Finset.sum_insert (by simp [hja, hjc]), Finset.sum_pair hac,
        Finset.sum_insert (by simp [hjb, hjc]), Finset.sum_pair hbc]
      have hcalc : (u j + (u a + u b)) + (u j + (u a + u c)) + (u j + (u b + u c)) =
          u j + (u j + u j) + (u a + u a) + (u b + u b) + (u c + u c) := by ring
      rw [hcalc, add_self_zmod_two, add_self_zmod_two, add_self_zmod_two, add_self_zmod_two]
      simp
  · let s : {s : Finset (Fin k) // s.card = 3} := (tripleSubsetsEquiv k).symm ⟨p.1 - k, by omega⟩
    have hp_eq : p = tripleSumIdx s := by
      ext; simp only [tripleSumIdx, s, Equiv.apply_symm_apply]; omega
    let T : Finset (Fin (tripleParityLen k)) := s.1.image tripleSysIdx
    have hp_notMem_T : p ∉ T := fun hpT ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpT
      have hv := congrArg Fin.val hi; simp only [tripleSysIdx] at hv; omega
    refine ⟨T, fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxp ↦ hp_notMem_T ((Finset.mem_singleton.mp hxp) ▸ hx)⟩,
      Finset.card_image_le.trans s.2.le, fun q hq ↦ ?_⟩
    rw [Finset.mem_singleton.mp hq]
    refine ⟨hp_notMem_T,
      fun f ↦ ∑ x ∈ s.1.attach, f ⟨tripleSysIdx x.1, Finset.mem_image_of_mem _ x.2⟩, ?_⟩
    rintro w ⟨u, rfl⟩
    dsimp only; rw [hp_eq, tripleParityEncode_sumIdx]
    conv_lhs => rw [← Finset.sum_attach s.1 u]
    exact Finset.sum_congr rfl fun x _ ↦ (tripleParityEncode_sysIdx u x.1).symm

private noncomputable def tripleDepCoords (k : ℕ) (j : Fin (tripleParityLen k)) : Finset (Fin k) :=
  if h1 : j.1 < k then {⟨j.1, h1⟩}
  else if h2 : j.1 < k + Nat.choose k 3 then
    ((tripleSubsetsEquiv k).symm ⟨j.1 - k, by omega⟩).1
  else ∅

private lemma card_tripleDepCoords_le (k : ℕ) (j : Fin (tripleParityLen k)) :
    (tripleDepCoords k j).card ≤ 3 := by
  unfold tripleDepCoords; split_ifs
  · simp
  · exact (((tripleSubsetsEquiv k).symm ⟨j.1 - k, by omega⟩).2).le
  · simp

private lemma tripleParityEncode_eq_of_eq_on_depCoords {k : ℕ} {u₁ u₂ : Fin k → ZMod 2}
    {j : Fin (tripleParityLen k)} (hj : j.1 < k + Nat.choose k 3)
    (heq : ∀ i ∈ tripleDepCoords k j, u₁ i = u₂ i) :
    tripleParityEncode k u₁ j = tripleParityEncode k u₂ j := by
  change (if h1 : j.1 < k then u₁ ⟨j.1, h1⟩
    else if h2 : j.1 < k + Nat.choose k 3 then
      ∑ x ∈ ((tripleSubsetsEquiv k).symm ⟨j.1 - k, by omega⟩).1, u₁ x
    else ∑ x : Fin k, u₁ x) =
    (if h1 : j.1 < k then u₂ ⟨j.1, h1⟩
    else if h2 : j.1 < k + Nat.choose k 3 then
      ∑ x ∈ ((tripleSubsetsEquiv k).symm ⟨j.1 - k, by omega⟩).1, u₂ x
    else ∑ x : Fin k, u₂ x)
  by_cases h1 : j.1 < k
  · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
    exact heq ⟨j.1, h1⟩ (by simp [tripleDepCoords, h1])
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1),
      dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj)]
    exact Finset.sum_congr rfl fun i hi ↦ heq i (by simp [tripleDepCoords, h1, hj, hi])

/-- For $k \ge 10$, the final overall-parity coordinate of `tripleParityCode k` is not determined
by any subset $T \subseteq \Theta = \mathrm{univ} \setminus \{\mathrm{last}\}$ of size at most
$3$. -/
theorem not_determinesCoord_last_tripleParityCode {k : ℕ} (hk : 10 ≤ k)
    {T : Finset (Fin (tripleParityLen k))}
    (hTΘ : T ⊆ (Finset.univ : Finset (Fin (tripleParityLen k))).erase
      (Fin.last (k + Nat.choose k 3)))
    (hTcard : T.card ≤ 3) :
    ¬ DeterminesCoord (tripleParityCode k : Set (Fin (tripleParityLen k) → ZMod 2)) T
      (Fin.last (k + Nat.choose k 3)) := by
  classical
  intro hdet
  let S : Finset (Fin k) := T.biUnion (tripleDepCoords k)
  have hScard : S.card ≤ 9 := by
    calc S.card ≤ ∑ j ∈ T, (tripleDepCoords k j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ T, 3 := Finset.sum_le_sum fun j _ ↦ card_tripleDepCoords_le k j
      _ = T.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 9 := by omega
  have hdiff_pos : 0 < ((Finset.univ : Finset (Fin k)) \ S).card := by
    rw [finset_card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hdiff_pos
  have hi₀S : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
  let u₁ : Fin k → ZMod 2 := 0
  let u₂ : Fin k → ZMod 2 := Pi.single i₀ 1
  have heqT : ∀ j ∈ T, tripleParityEncode k u₁ j = tripleParityEncode k u₂ j := fun j hjT ↦ by
    have hjne : j ≠ Fin.last (k + Nat.choose k 3) := (Finset.mem_erase.mp (hTΘ hjT)).1
    have hjlt : j.1 < k + Nat.choose k 3 := by
      have hj2 := j.2
      have hval : j.1 ≠ k + Nat.choose k 3 := fun h ↦ hjne (Fin.ext h)
      simp only [tripleParityLen] at hj2; omega
    refine tripleParityEncode_eq_of_eq_on_depCoords hjlt fun i hi ↦ ?_
    have hi_ne : i ≠ i₀ := fun h ↦ hi₀S (Finset.mem_biUnion.mpr ⟨j, hjT, h ▸ hi⟩)
    simp [u₁, u₂, Pi.single_eq_of_ne hi_ne]
  have hlast := hdet.eq_of_eq_on ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ heqT
  rw [tripleParityEncode_last, tripleParityEncode_last] at hlast
  simp [u₁, u₂] at hlast

end PartialLocalityAndBenchmark

/-! ### Reach caps, duplicate-coordinate counterexample, and repaired reach bounds -/

section ReachCapsAndCounterexample

/-- Reach cap $\Delta(w) = q^{q^w}$ bounding the number of maps $A^w \to A$ when $\lvert A\rvert =
q$. -/
def nonlinearReachCap (q w : ℕ) : ℕ := q ^ (q ^ w)

/-- Functional definition of `nonlinearReachCap`. -/
theorem nonlinearReachCap_def : nonlinearReachCap = fun q w ↦ q ^ (q ^ w) := by rfl

@[simp, grind =]
theorem nonlinearReachCap_apply (q w : ℕ) : nonlinearReachCap q w = q ^ (q ^ w) := by rfl

/-- Linear reach cap $\Delta(w) = q^w$ bounding the number of linear maps $F^w \to F$ when
$\lvert F\rvert = q$. -/
def linearReachCap (q w : ℕ) : ℕ := q ^ w

/-- Functional definition of `linearReachCap`. -/
theorem linearReachCap_def : linearReachCap = fun q w ↦ q ^ w := by rfl

@[simp, grind =]
theorem linearReachCap_apply (q w : ℕ) : linearReachCap q w = q ^ w := by rfl

/-- Unconditionally, the number of distinct restricted coordinate functions $C \to A$ induced by
`coordReach C U` is at most `nonlinearReachCap (Fintype.card A) U.card` ($= q^{q^w}$). -/
theorem natCard_image_coordReach_le_nonlinearReachCap {n : ℕ} {A : Type*} [Fintype A]
    (C : Set (Fin n → A)) (U : Finset (Fin n)) :
    Nat.card ((fun (j : Fin n) (c : C) ↦ c.1 j) '' (coordReach C U : Set (Fin n))) ≤
      nonlinearReachCap (Fintype.card A) U.card := by
  classical
  let S := (fun (j : Fin n) (c : C) ↦ c.1 j) '' (coordReach C U : Set (Fin n))
  have hchoose : ∀ f : S, ∃ g : (U → A) → A, ∀ c : C, f.1 c = g (fun i ↦ c.1 i.1) := by
    rintro ⟨_, j, hjR, rfl⟩
    obtain ⟨-, g, hg⟩ := mem_coordReach_iff.mp hjR
    exact ⟨g, fun c ↦ hg c.1 c.2⟩
  let Φ : S → ((U → A) → A) := fun f ↦ (hchoose f).choose
  have hΦ : Function.Injective Φ := fun f₁ f₂ h12 ↦ Subtype.ext <| funext fun c ↦ by
    rw [(hchoose f₁).choose_spec c, (hchoose f₂).choose_spec c]
    exact congrFun h12 (fun i ↦ c.1 i.1)
  calc Nat.card S ≤ Nat.card ((U → A) → A) := Nat.card_le_card_of_injective Φ hΦ
    _ = Fintype.card ((U → A) → A) := Nat.card_eq_fintype_card
    _ = nonlinearReachCap (Fintype.card A) U.card := by simp [nonlinearReachCap]

/-- Unconditionally, for any linear code $C \le F^n$ over a finite field $F$, the number of
distinct restricted coordinate functionals $C \to F$ induced by `coordReach` is at most
`linearReachCap (Fintype.card F) U.card` ($= q^w$). -/
theorem natCard_image_coordReach_le_linearReachCap {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F (Fin n)) (U : Finset (Fin n)) :
    Nat.card
        ((fun (j : Fin n) (c : (C : Set (Fin n → F))) ↦ c.1 j) ''
          (coordReach (C : Set (Fin n → F)) U : Set (Fin n))) ≤
      linearReachCap (Fintype.card F) U.card := by
  classical
  let S := (fun (j : Fin n) (c : (C : Set (Fin n → F))) ↦ c.1 j) ''
    (coordReach (C : Set (Fin n → F)) U : Set (Fin n))
  let resU : C →ₗ[F] (U → F) :=
    { toFun := fun c i ↦ c.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let W := LinearMap.range resU
  let b := Module.finBasis F W
  let rep : Fin (Module.finrank F W) → C := fun k ↦ (b k).2.choose
  have hrep : ∀ k, resU (rep k) = b k := fun k ↦ (b k).2.choose_spec
  let Φ : S → (Fin (Module.finrank F W) → F) := fun f k ↦ f.1 (rep k)
  have hΦ : Function.Injective Φ := by
    rintro ⟨_, j₁, hj₁, rfl⟩ ⟨_, j₂, hj₂, rfl⟩ h12
    apply Subtype.ext; ext c
    let α := b.repr (resU.rangeRestrict c)
    let c' : C := ∑ k, α k • rep k
    have hres_eq : resU c = resU c' := by
      have hexp := congrArg Subtype.val (b.sum_repr (resU.rangeRestrict c)).symm
      rw [Submodule.coe_sum] at hexp
      calc resU c = ∑ k, α k • (b k).1 := by simpa [SetLike.val_smul] using hexp
        _ = ∑ k, α k • resU (rep k) := Finset.sum_congr rfl fun k _ ↦ by rw [hrep k]
        _ = resU c' := by simp [c', map_sum, map_smul]
    have heqU : ∀ i ∈ U, (c : Fin n → F) i = (c' : Fin n → F) i :=
      fun i hi ↦ congrFun hres_eq ⟨i, hi⟩
    have hc1 := (mem_coordReach_iff.mp hj₁).eq_of_eq_on c.2 c'.2 heqU
    have hc2 := (mem_coordReach_iff.mp hj₂).eq_of_eq_on c.2 c'.2 heqU
    have hc'_eq : (c' : Fin n → F) j₁ = (c' : Fin n → F) j₂ := by
      have hval : (c' : Fin n → F) = ∑ k, α k • (rep k : Fin n → F) := by simp [c']
      rw [hval, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (rep k : Fin n → F) j₁ = (rep k : Fin n → F) j₂ from congrFun h12 k]
    exact hc1.trans (hc'_eq.trans hc2.symm)
  have hfinW : Module.finrank F W ≤ U.card :=
    (Submodule.finrank_le W).trans (by rw [Module.finrank_pi, Fintype.card_coe])
  calc Nat.card S ≤ Nat.card (Fin (Module.finrank F W) → F) := Nat.card_le_card_of_injective Φ hΦ
    _ = Fintype.card F ^ Module.finrank F W := by simp [Nat.card_eq_fintype_card]
    _ ≤ Fintype.card F ^ U.card := Nat.pow_le_pow_right Fintype.card_pos hfinW
    _ = linearReachCap (Fintype.card F) U.card := rfl

/-- A code $C \subseteq A^n$ has pairwise distinct coordinates if for every $i \ne j$, some
codeword $c \in C$ satisfies $c_i \ne c_j$. -/
def HasPairwiseDistinctCoords {n : ℕ} {A : Type*} (C : Set (Fin n → A)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ c ∈ C, c i ≠ c j

/-- Unfolding characterization of `HasPairwiseDistinctCoords`. -/
theorem hasPairwiseDistinctCoords_def {n : ℕ} {A : Type*} (C : Set (Fin n → A)) :
    HasPairwiseDistinctCoords C = (∀ i j : Fin n, i ≠ j → ∃ c ∈ C, c i ≠ c j) := by rfl

@[simp, grind =]
theorem hasPairwiseDistinctCoords_iff {n : ℕ} {A : Type*} {C : Set (Fin n → A)} :
    HasPairwiseDistinctCoords C ↔ ∀ i j : Fin n, i ≠ j → ∃ c ∈ C, c i ≠ c j := by rfl

private lemma injective_coordEval_of_hasPairwiseDistinctCoords {n : ℕ} {A : Type*}
    {C : Set (Fin n → A)} (hC : HasPairwiseDistinctCoords C) :
    Function.Injective (fun (j : Fin n) (c : C) ↦ c.1 j) := fun i j hij ↦ by
  by_contra hne
  obtain ⟨c, hc, hcij⟩ := hC i j hne
  exact hcij (congrFun hij ⟨c, hc⟩)

/-- Repaired nonlinear reach bound: under `HasPairwiseDistinctCoords C`, $L(w, C) \le q^{q^w}$. -/
theorem maxReachCard_le_nonlinearReachCap {n : ℕ} {A : Type*} [Fintype A]
    {C : Set (Fin n → A)} (hC : HasPairwiseDistinctCoords C) (w : ℕ) :
    maxReachCard C w ≤ nonlinearReachCap (Fintype.card A) w := by
  rw [maxReachCard]
  refine Finset.sup_le fun U hU ↦ ?_
  have hinj := injective_coordEval_of_hasPairwiseDistinctCoords hC
  calc (coordReach C U).card
      = Nat.card (coordReach C U : Set (Fin n)) := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ = Nat.card ((fun (j : Fin n) (c : C) ↦ c.1 j) '' (coordReach C U : Set (Fin n))) :=
        (Nat.card_image_of_injective hinj _).symm
    _ ≤ nonlinearReachCap (Fintype.card A) U.card :=
        natCard_image_coordReach_le_nonlinearReachCap C U
    _ = nonlinearReachCap (Fintype.card A) w := by rw [(Finset.mem_powersetCard.mp hU).2]

/-- Repaired linear reach bound: for a linear code $C \le F^n$ satisfying
`HasPairwiseDistinctCoords`, $L(w, C) \le q^w$. -/
theorem maxReachCard_le_linearReachCap {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {C : TauCeti.LinearCode F (Fin n)}
    (hC : HasPairwiseDistinctCoords (C : Set (Fin n → F))) (w : ℕ) :
    maxReachCard (C : Set (Fin n → F)) w ≤ linearReachCap (Fintype.card F) w := by
  rw [maxReachCard]
  refine Finset.sup_le fun U hU ↦ ?_
  have hinj := injective_coordEval_of_hasPairwiseDistinctCoords hC
  calc (coordReach (C : Set (Fin n → F)) U).card
      = Nat.card (coordReach (C : Set (Fin n → F)) U : Set (Fin n)) := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ = Nat.card ((fun (j : Fin n) (c : (C : Set (Fin n → F))) ↦ c.1 j) ''
          (coordReach (C : Set (Fin n → F)) U : Set (Fin n))) :=
        (Nat.card_image_of_injective hinj _).symm
    _ ≤ linearReachCap (Fintype.card F) U.card := natCard_image_coordReach_le_linearReachCap C U
    _ = linearReachCap (Fintype.card F) w := by rw [(Finset.mem_powersetCard.mp hU).2]

private def dupRepEncode : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 9 → ZMod 2) where
  toFun u i := if i.1 < 6 then u 0 else u 1
  map_add' _ _ := by ext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' _ _ := by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

private lemma injective_dupRepEncode : Function.Injective dupRepEncode := fun _ _ huv ↦
  funext fun k ↦ by fin_cases k; exacts [congrFun huv ⟨0, by decide⟩, congrFun huv ⟨6, by decide⟩]

private lemma coordReach_dupRep_lt6 {i : Fin 9} (hi6 : i.1 < 6) :
    coordReach (LinearMap.range dupRepEncode : Set (Fin 9 → ZMod 2)) {i} =
      ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)).erase i := by
  ext j; rw [mem_coordReach_iff, Finset.mem_erase]
  refine ⟨fun hj ↦ ⟨Finset.notMem_singleton.mp hj.notMem, ?_⟩, fun ⟨hji, hjset⟩ ↦ ?_⟩
  · by_cases hj6 : j.1 < 6
    · fin_cases j <;> simp_all
    · exfalso
      let u₁ : Fin 2 → ZMod 2 := fun k ↦ if k = 0 then 0 else 1
      have hjeq := hj.eq_of_eq_on ⟨0, rfl⟩ ⟨u₁, rfl⟩ fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; simp [dupRepEncode, hi6, u₁]
      simp [dupRepEncode, hj6, u₁] at hjeq
  · have hj6 : j.1 < 6 := by fin_cases j <;> simp_all
    exact ⟨Finset.notMem_singleton.mpr hji, fun f ↦ f ⟨i, by simp⟩,
      by rintro c ⟨u, rfl⟩; simp [dupRepEncode, hi6, hj6]⟩

/-- Genuine counterexample showing that without `HasPairwiseDistinctCoords`, the position-count
reach $L(1, C) = 5$ of a $(9, 2)$ binary linear code with $(2, 2)$-full local correction and
minimum distance $3$ exceeds both $q^1 = 2$ and $q^{q^1} = 4$. -/
theorem exists_linearNKCode_maxReachCard_gt_reachCap :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 9),
      IsLinearNKCode C 2 ∧ IsNKCode (C : Set (Fin 9 → ZMod 2)) 2 ∧
        HasPartialLocalCorrection (C : Set (Fin 9 → ZMod 2)) Finset.univ 2 2 ∧
        3 ≤ (C : Set (Fin 9 → ZMod 2)).hammingMinDist ∧
        maxReachCard (C : Set (Fin 9 → ZMod 2)) 1 = 5 ∧
        linearReachCap (Fintype.card (ZMod 2)) 1 < maxReachCard (C : Set (Fin 9 → ZMod 2)) 1 ∧
        nonlinearReachCap (Fintype.card (ZMod 2)) 1 <
          maxReachCard (C : Set (Fin 9 → ZMod 2)) 1 := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 9) := LinearMap.range dupRepEncode
  have hlin : IsLinearNKCode C 2 := ⟨by decide, by decide, by
    rw [LinearMap.finrank_range_of_inj injective_dupRepEncode, Module.finrank_pi, Fintype.card_fin]⟩
  have hloc : HasPartialLocalCorrection (C : Set (Fin 9 → ZMod 2)) Finset.univ 2 2 := by
    intro P _ hPcard
    have hcard_pos : ∀ B : Finset (Fin 9), B.card = 3 → 0 < (B \ P).card := fun B hBc ↦ by
      have hs := Finset.card_sdiff_add_card_inter B P
      have hi : (B ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hcard_pos {0, 1, 2} (by decide))
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (hcard_pos {6, 7, 8} (by decide))
    have ha6 : a.1 < 6 := by have haB := (Finset.mem_sdiff.mp ha).1; fin_cases a <;> simp at haB ⊢
    have hb6 : ¬ b.1 < 6 := by have hbB := (Finset.mem_sdiff.mp hb).1; fin_cases b <;> simp at hbB ⊢
    have haP : a ∉ P := (Finset.mem_sdiff.mp ha).2
    have hbP : b ∉ P := (Finset.mem_sdiff.mp hb).2
    refine ⟨{a, b}, fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        (Finset.mem_insert.mp hx).elim (· ▸ haP) fun h ↦ (Finset.mem_singleton.mp h) ▸ hbP⟩,
      Finset.card_insert_le a {b}, fun j hjP ↦ ?_⟩
    have hjT : j ∉ ({a, b} : Finset (Fin 9)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ haP (h ▸ hjP), fun h ↦ hbP (h ▸ hjP)⟩
    by_cases hj6 : j.1 < 6
    · exact ⟨hjT, fun f ↦ f ⟨a, by simp⟩, by rintro c ⟨u, rfl⟩; simp [dupRepEncode, hj6, ha6]⟩
    · exact ⟨hjT, fun f ↦ f ⟨b, by simp⟩, by rintro c ⟨u, rfl⟩; simp [dupRepEncode, hj6, hb6]⟩
  have hdist : 3 ≤ (C : Set (Fin 9 → ZMod 2)).hammingMinDist := by
    have hne : C.toAddSubgroup ≠ ⊥ := fun h ↦ hlin.ne_bot (Submodule.toAddSubgroup_injective h)
    rw [show (C : Set (Fin 9 → ZMod 2)) = (C.toAddSubgroup : Set (Fin 9 → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hne]
    rintro x ⟨u, rfl⟩ hx0
    have hu : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h
      have hu0 : u = 0 := by ext k; fin_cases k; exacts [h.1, h.2]
      exact hx0 (by rw [hu0, map_zero])
    rcases hu with hu0 | hu1
    · refine le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 9)).card)
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hi6 : i.1 < 6 := by fin_cases i <;> simp at hi ⊢
      simpa [dupRepEncode, hi6] using hu0
    · refine le_trans (by decide : 3 ≤ ({6, 7, 8} : Finset (Fin 9)).card)
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hi6 : ¬ i.1 < 6 := by fin_cases i <;> simp at hi ⊢
      simpa [dupRepEncode, hi6] using hu1
  have hmax : maxReachCard (C : Set (Fin 9 → ZMod 2)) 1 = 5 := by
    refine le_antisymm (Finset.sup_le fun U hU ↦ ?_) ?_
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hU).2
      by_cases hi6 : i.1 < 6
      · have himem : i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) := by fin_cases i <;> simp_all
        rw [coordReach_dupRep_lt6 hi6, Finset.card_erase_of_mem himem]; decide
      · refine (Finset.card_le_card (t := ({6, 7, 8} : Finset (Fin 9))) fun j hj ↦ ?_).trans
          (by decide)
        by_cases hj6 : j.1 < 6
        · exfalso
          let u₀ : Fin 2 → ZMod 2 := fun k ↦ if k = 0 then 1 else 0
          have hjeq := (mem_coordReach_iff.mp hj).eq_of_eq_on ⟨0, rfl⟩ ⟨u₀, rfl⟩ fun x hx ↦ by
            rw [Finset.mem_singleton.mp hx]; simp [dupRepEncode, hi6, u₀]
          simp [dupRepEncode, hj6, u₀] at hjeq
        · fin_cases j <;> simp_all
    · have h0 : (coordReach (C : Set (Fin 9 → ZMod 2)) {0}).card = 5 := by
        rw [coordReach_dupRep_lt6 (by decide : (0 : Fin 9).1 < 6)]; decide
      exact h0 ▸ coordReach_card_le_maxReachCard _ (Finset.card_singleton 0)
  refine ⟨C, hlin, hlin.isNKCode, hloc, hdist, hmax, ?_, ?_⟩ <;> simp [hmax, ZMod.card]

end ReachCapsAndCounterexample

/-! ### Recursive minimum-distance bounds under partial locality -/

section MainMinimumDistanceBound

/-- Feasibility condition for performing $t$ locality-reduction steps:
$t \cdot r \le k - 1 + \theta - n$ and $t \cdot r + \Delta(t \cdot r) \le \theta - \tau + 1$. -/
def IsFeasibleLocalityStep (n k θ τ r : ℕ) (Δ : ℕ → ℕ) (t : ℕ) : Prop :=
  (t : ℤ) * (r : ℤ) ≤ (k : ℤ) - 1 + (θ : ℤ) - (n : ℤ) ∧
    (t : ℤ) * (r : ℤ) + (Δ (t * r) : ℤ) ≤ (θ : ℤ) - (τ : ℤ) + 1

/-- Unfolding characterization of `IsFeasibleLocalityStep`. -/
theorem isFeasibleLocalityStep_def (n k θ τ r : ℕ) (Δ : ℕ → ℕ) (t : ℕ) :
    IsFeasibleLocalityStep n k θ τ r Δ t =
      ((t : ℤ) * (r : ℤ) ≤ (k : ℤ) - 1 + (θ : ℤ) - (n : ℤ) ∧
        (t : ℤ) * (r : ℤ) + (Δ (t * r) : ℤ) ≤ (θ : ℤ) - (τ : ℤ) + 1) := by rfl

@[simp, grind =]
theorem isFeasibleLocalityStep_iff {n k θ τ r : ℕ} {Δ : ℕ → ℕ} {t : ℕ} :
    IsFeasibleLocalityStep n k θ τ r Δ t ↔
      (t : ℤ) * (r : ℤ) ≤ (k : ℤ) - 1 + (θ : ℤ) - (n : ℤ) ∧
        (t : ℤ) * (r : ℤ) + (Δ (t * r) : ℤ) ≤ (θ : ℤ) - (τ : ℤ) + 1 := by rfl

/-- Decidability of `IsFeasibleLocalityStep`. -/
instance instDecidableIsFeasibleLocalityStep (n k θ τ r : ℕ) (Δ : ℕ → ℕ) (t : ℕ) :
    Decidable (IsFeasibleLocalityStep n k θ τ r Δ t) := by
  rw [isFeasibleLocalityStep_def]; infer_instance

/-- Largest nonnegative integer $t \le k$ satisfying `IsFeasibleLocalityStep n k θ τ r Δ t`,
defaulting to $0$ if no positive step count is feasible. -/
def maxLocalitySteps (n k θ τ r : ℕ) (Δ : ℕ → ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter
    (fun t ↦ t = 0 ∨ IsFeasibleLocalityStep n k θ τ r Δ t)).max' ⟨0, by simp⟩

/-- Unfolding characterization of `maxLocalitySteps`. -/
theorem maxLocalitySteps_def (n k θ τ r : ℕ) (Δ : ℕ → ℕ) :
    maxLocalitySteps n k θ τ r Δ =
      ((Finset.range (k + 1)).filter
        (fun t ↦ t = 0 ∨ IsFeasibleLocalityStep n k θ τ r Δ t)).max' ⟨0, by simp⟩ := by rfl

/-- Whenever $\theta \le n$ and $1 \le r$, every feasible step count $t$ is at most
`maxLocalitySteps n k θ τ r Δ`. -/
theorem le_maxLocalitySteps_of_isFeasibleLocalityStep {n k θ τ r t : ℕ} {Δ : ℕ → ℕ}
    (hθ : θ ≤ n) (hr : 1 ≤ r) (ht : IsFeasibleLocalityStep n k θ τ r Δ t) :
    t ≤ maxLocalitySteps n k θ τ r Δ := by
  have htk : t < k + 1 := by
    have h1 := ht.1
    have htr : (t : ℤ) * 1 ≤ (t : ℤ) * (r : ℤ) := by gcongr; exact_mod_cast hr
    omega
  exact Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, Or.inr ht⟩)

/-- If `maxLocalitySteps n k θ τ r Δ ≥ 1`, then it satisfies `IsFeasibleLocalityStep`. -/
theorem isFeasibleLocalityStep_maxLocalitySteps_of_one_le {n k θ τ r : ℕ} {Δ : ℕ → ℕ}
    (hpos : 1 ≤ maxLocalitySteps n k θ τ r Δ) :
    IsFeasibleLocalityStep n k θ τ r Δ (maxLocalitySteps n k θ τ r Δ) := by
  have hmem : maxLocalitySteps n k θ τ r Δ ∈
      (Finset.range (k + 1)).filter (fun t ↦ t = 0 ∨ IsFeasibleLocalityStep n k θ τ r Δ t) :=
    Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2.resolve_left (by omega)

/-- Whenever $\theta \le n$, $1 \le r$, and at least one nonnegative integer satisfies
`IsFeasibleLocalityStep`, `maxLocalitySteps n k θ τ r Δ` is the greatest such natural number. -/
theorem isFeasibleLocalityStep_maxLocalitySteps_of_exists {n k θ τ r : ℕ} {Δ : ℕ → ℕ}
    (hθ : θ ≤ n) (hr : 1 ≤ r) (hex : ∃ t : ℕ, IsFeasibleLocalityStep n k θ τ r Δ t) :
    IsFeasibleLocalityStep n k θ τ r Δ (maxLocalitySteps n k θ τ r Δ) ∧
      ∀ t : ℕ, IsFeasibleLocalityStep n k θ τ r Δ t → t ≤ maxLocalitySteps n k θ τ r Δ := by
  refine ⟨?_, fun t ht ↦ le_maxLocalitySteps_of_isFeasibleLocalityStep hθ hr ht⟩
  obtain ⟨t₀, ht₀⟩ := hex
  by_cases h1 : 1 ≤ maxLocalitySteps n k θ τ r Δ
  · exact isFeasibleLocalityStep_maxLocalitySteps_of_one_le h1
  · have hmax0 : maxLocalitySteps n k θ τ r Δ = 0 := by omega
    have ht₀0 : t₀ = 0 := by
      have hle := le_maxLocalitySteps_of_isFeasibleLocalityStep hθ hr ht₀; omega
    rwa [hmax0, ← ht₀0]

private lemma hammingMinDist_le_singleton_of_isNKCode {n : ℕ} {A : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] {C : Set (Fin n → A)} {k : ℕ}
    (hC : IsNKCode C k) : C.hammingMinDist ≤ n - k + 1 := by
  have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC.nontrivial
  rw [hC.2.2, Fintype.card_fin] at hsing
  have hexp := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hsing
  have hdle : C.hammingMinDist ≤ n := by simpa using (Set.hammingMinDist_le_card (C := C))
  omega

private lemma hammingMinDist_add_coordReach_card_le {n : ℕ} {A : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] {C : Set (Fin n → A)} {k : ℕ}
    (hC : IsNKCode C k) {I : Finset (Fin n)} (hI : I.card ≤ k - 1) :
    C.hammingMinDist + (coordReach C I).card ≤ n - k + 1 := by
  classical
  let q := Fintype.card A
  have hq : 1 < q := Fintype.one_lt_card
  let Cfin : Finset (Fin n → A) := C.toFinset
  have hCfin_card : Cfin.card = q ^ k := by
    rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq, hC.2.2]
  let πI : (Fin n → A) → (I → A) := fun c i ↦ c i.1
  have hex_fiber : ∃ x₀ : I → A, q ^ (k - I.card) ≤ (Cfin.filter (fun c ↦ πI c = x₀)).card := by
    by_contra! hlt
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := πI) (s := Cfin) (t := (Finset.univ : Finset (I → A)))
      (fun c _ ↦ Finset.mem_univ (πI c))
    have hstrict := Finset.sum_lt_sum_of_nonempty
      ⟨fun _ ↦ Classical.arbitrary A, Finset.mem_univ _⟩ fun x _ ↦ hlt x
    have htot : (∑ _x ∈ (Finset.univ : Finset (I → A)), q ^ (k - I.card)) = q ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, smul_eq_mul,
        ← pow_add]
      congr 1; have hk1 := hC.1; omega
    omega
  obtain ⟨x₀, hx₀⟩ := hex_fiber
  let C' : Set (Fin n → A) := {c ∈ C | πI c = x₀}
  have hC'_card : q ^ (k - I.card) ≤ Nat.card C' := by
    have heq : C'.toFinset = Cfin.filter (fun c ↦ πI c = x₀) := by ext c; simp [C', Cfin]
    rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', heq]
  have hC'_nt : C'.Nontrivial := by
    have hk1 := hC.1
    refine set_nontrivial_of_one_lt_natCard ?_
    calc 1 < q ^ 1 := by simpa using hq
      _ ≤ q ^ (k - I.card) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ Nat.card C' := hC'_card
  let FI : Finset (Fin n) := I ∪ coordReach C I
  let Q : Finset (Fin n) := Finset.univ \ FI
  have hFI_const : ∀ x ∈ C', ∀ y ∈ C', ∀ j ∈ FI, x j = y j := fun x hx y hy j hj ↦ by
    have heqI : ∀ i ∈ I, x i = y i := fun i hi ↦ congrFun (hx.2.trans hy.2.symm) ⟨i, hi⟩
    exact (Finset.mem_union.mp hj).elim (heqI j) fun hjR ↦
      (mem_coordReach_iff.mp hjR).eq_of_eq_on hx.1 hy.1 heqI
  let resQ : (Fin n → A) → (Q → A) := fun c j ↦ c j.1
  have hdist_eq : ∀ x ∈ C', ∀ y ∈ C', hammingDist (resQ x) (resQ y) = hammingDist x y := by
    intro x hx y hy; simp only [hammingDist]
    refine Finset.card_bij (fun (j : Q) _ ↦ j.1)
      (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ Subtype.ext h) fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      fun hjFI ↦ hj (hFI_const x hx y hy j hjFI)⟩⟩, by simp [resQ, hj], rfl⟩
  have hinjOn : Set.InjOn resQ C' := fun x hx y hy hxy ↦
    hammingDist_eq_zero.mp (by rw [← hdist_eq x hx y hy, hxy, hammingDist_self])
  let D : Set (Q → A) := resQ '' C'
  have hD_nt : D.Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC'_nt
    exact ⟨resQ x, ⟨x, hx, rfl⟩, resQ y, ⟨y, hy, rfl⟩, fun h ↦ hxy (hinjOn hx hy h)⟩
  have hD_dist : D.hammingMinDist = C'.hammingMinDist :=
    Set.hammingMinDist_image resQ fun x hx y hy _ ↦ hdist_eq x hx y hy
  have hC_le_C' : C.hammingMinDist ≤ C'.hammingMinDist :=
    Set.hammingMinDist_le_of_subset hC'_nt fun _ hx ↦ hx.1
  have hexp : k - I.card ≤ Fintype.card Q - D.hammingMinDist + 1 :=
    (Nat.pow_le_pow_iff_right hq).mp <|
      (hC'_card.trans (Nat.card_image_of_injOn hinjOn).symm.le).trans
        (Set.natCard_le_pow_card_sub_hammingMinDist_add_one hD_nt)
  have hD_le_Q : D.hammingMinDist ≤ Fintype.card Q := Set.hammingMinDist_le_card
  have hFI_card : FI.card = I.card + (coordReach C I).card :=
    Finset.card_union_of_disjoint (disjoint_coordReach C I)
  have hFI_le : FI.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ FI)
  have hQ_card : Fintype.card Q = n - FI.card := by
    rw [Fintype.card_coe, finset_card_sdiff_of_subset (Finset.subset_univ FI), Finset.card_univ,
      Fintype.card_fin]
  have hk1 := hC.1; omega

private lemma false_of_pow_lt_natCard_restrict {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {C : Set (Fin n → A)} {S Θ : Finset (Fin n)} {τ r : ℕ}
    (hloc : HasPartialLocalCorrection C Θ τ r) (hSΘ : S ⊆ Θ) (hSτ : S.card ≤ τ)
    (hτΘ : τ ≤ Θ.card)
    (hgt : Fintype.card A ^ r < Nat.card ((fun (c : Fin n → A) (i : S) ↦ c i.1) '' C)) :
    False := by
  classical
  have hdiff : τ - S.card ≤ (Θ \ S).card := by rw [finset_card_sdiff_of_subset hSΘ]; omega
  obtain ⟨E, hES, hEcard⟩ := Finset.exists_subset_card_eq hdiff
  let P := S ∪ E
  have hPΘ : P ⊆ Θ := Finset.union_subset hSΘ (hES.trans Finset.sdiff_subset)
  have hSP : S ⊆ P := Finset.subset_union_left
  have hPcard : P.card = τ := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hxS hxE ↦
      (Finset.mem_sdiff.mp (hES hxE)).2 hxS), hEcard]; omega
  obtain ⟨T, _, hTcard, hTdet⟩ := hloc P hPΘ hPcard
  have hg : ∀ j : P, ∃ g : (T → A) → A, ∀ c ∈ C, c j.1 = g (fun i ↦ c i.1) :=
    fun j ↦ (hTdet j.1 j.2).2
  let G : (T → A) → (S → A) := fun u i ↦ (hg ⟨i.1, hSP i.2⟩).choose u
  have hsub : (fun (c : Fin n → A) (i : S) ↦ c i.1) '' C ⊆ Set.range G := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨fun k : T ↦ c k.1, funext fun i ↦ ((hg ⟨i.1, hSP i.2⟩).choose_spec c hc).symm⟩
  have hub : Nat.card ((fun (c : Fin n → A) (i : S) ↦ c i.1) '' C) ≤ Fintype.card A ^ r :=
    (Nat.card_mono (Set.toFinite _) hsub).trans <|
      (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans <|
        (by simp [Nat.card_eq_fintype_card] : Nat.card (T → A) = Fintype.card A ^ T.card).le.trans
          (Nat.pow_le_pow_right Fintype.card_pos hTcard)
  omega

private lemma false_of_restrict_theta_natCard_le_pow {n : ℕ} {A : Type*}
    [Fintype A] [Nontrivial A] {C : Set (Fin n → A)} {k r : ℕ} {Θ : Finset (Fin n)}
    (hC : IsNKCode C k) (hrk : r + (n - Θ.card) < k)
    (hΘproj : Nat.card ((fun (c : Fin n → A) (i : Θ) ↦ c i.1) '' C) ≤ Fintype.card A ^ r) :
    False := by
  classical
  let q := Fintype.card A
  let Θc : Finset (Fin n) := Finset.univ \ Θ
  let split : (Fin n → A) → (Θ → A) × (Θc → A) := fun c ↦ (fun i ↦ c i.1, fun j ↦ c j.1)
  have hsplit_inj : Function.Injective split := fun c₁ c₂ h12 ↦ funext fun i ↦ by
    by_cases hi : i ∈ Θ
    · exact congrFun (congrArg Prod.fst h12) ⟨i, hi⟩
    · exact congrFun (congrArg Prod.snd h12) ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let M : Set (Θ → A) := (fun (c : Fin n → A) (i : Θ) ↦ c i.1) '' C
  have hsub : split '' C ⊆ M ×ˢ (Set.univ : Set (Θc → A)) := by
    rintro _ ⟨c, hc, rfl⟩; exact ⟨⟨c, hc, rfl⟩, trivial⟩
  have hΘc_card : Θc.card = n - Θ.card := by
    rw [finset_card_sdiff_of_subset (Finset.subset_univ Θ), Finset.card_univ, Fintype.card_fin]
  have hle : q ^ k ≤ q ^ (r + (n - Θ.card)) := by
    calc q ^ k = Nat.card (split '' C) :=
          hC.2.2.symm.trans (Nat.card_image_of_injective hsplit_inj C).symm
      _ ≤ Nat.card ↥(M ×ˢ (Set.univ : Set (Θc → A))) := Nat.card_mono (Set.toFinite _) hsub
      _ ≤ q ^ r * q ^ Θc.card := by
          let eqProd : ↥(M ×ˢ (Set.univ : Set (Θc → A))) ≃ ↥M × (Θc → A) :=
            ⟨fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2), fun y ↦ ⟨(y.1.1, y.2), ⟨y.1.2, trivial⟩⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [Nat.card_congr eqProd, Nat.card_prod]
          exact Nat.mul_le_mul hΘproj (by simp [q, Nat.card_eq_fintype_card])
      _ = q ^ (r + (n - Θ.card)) := by rw [hΘc_card, ← pow_add]
  exact Nat.not_le.mpr (Nat.pow_lt_pow_right Fintype.one_lt_card hrk) hle

private lemma exists_finset_separating {ι α : Type*} (M : Finset (ι → α)) :
    ∃ S : Finset ι, S.card ≤ M.card - 1 ∧
      Set.InjOn (fun (f : ι → α) (i : S) ↦ f i.1) (M : Set (ι → α)) := by
  classical
  induction hcard : M.card generalizing M with
  | zero => exact ⟨∅, by simp, fun x hx ↦ by simp [Finset.card_eq_zero.mp hcard] at hx⟩
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; obtain ⟨f₀, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨∅, by simp, by simp [Set.injOn_singleton]⟩
    · obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      obtain ⟨S', hS'card, hS'inj⟩ :=
        ih (M.erase f₀) (by rw [Finset.card_erase_of_mem hf₀, hcard]; omega)
      by_cases hex : ∃ g ∈ M.erase f₀, ∀ i ∈ S', g i = f₀ i
      · obtain ⟨g, hgM', hgS'⟩ := hex
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hgM').1
        let S : Finset ι := insert i₀ S'
        have hnot_f₀ : ∀ h ∈ M.erase f₀, (fun i : S ↦ h i.1) ≠ fun i : S ↦ f₀ i.1 := fun h hh heq ↦
          hi₀ ((hS'inj hh hgM' (funext fun i ↦ (congrFun heq
            ⟨i.1, Finset.mem_insert_of_mem i.2⟩).trans (hgS' i.1 i.2).symm)) ▸
            congrFun heq ⟨i₀, Finset.mem_insert_self i₀ S'⟩)
        refine ⟨S, (Finset.card_insert_le _ _).trans (by omega), fun h₁ hh₁ h₂ hh₂ heq ↦ ?_⟩
        by_cases h1f : h₁ = f₀ <;> by_cases h2f : h₂ = f₀
        · exact h1f.trans h2f.symm
        · exact False.elim (hnot_f₀ h₂ (Finset.mem_erase.mpr ⟨h2f, hh₂⟩) (h1f ▸ heq.symm))
        · exact False.elim (hnot_f₀ h₁ (Finset.mem_erase.mpr ⟨h1f, hh₁⟩) (h2f ▸ heq))
        · exact hS'inj (Finset.mem_erase.mpr ⟨h1f, hh₁⟩) (Finset.mem_erase.mpr ⟨h2f, hh₂⟩)
            (funext fun i ↦ congrFun heq ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      · push Not at hex
        refine ⟨S', by omega, fun h₁ hh₁ h₂ hh₂ heq ↦ ?_⟩
        by_cases h1f : h₁ = f₀ <;> by_cases h2f : h₂ = f₀
        · exact h1f.trans h2f.symm
        · obtain ⟨i, hiS', hne⟩ := hex h₂ (Finset.mem_erase.mpr ⟨h2f, hh₂⟩)
          exact False.elim (hne (by simpa [h1f] using (congrFun heq ⟨i, hiS'⟩).symm))
        · obtain ⟨i, hiS', hne⟩ := hex h₁ (Finset.mem_erase.mpr ⟨h1f, hh₁⟩)
          exact False.elim (hne (by simpa [h2f] using congrFun heq ⟨i, hiS'⟩))
        · exact hS'inj (Finset.mem_erase.mpr ⟨h1f, hh₁⟩) (Finset.mem_erase.mpr ⟨h2f, hh₂⟩) heq

private lemma exists_finset_finrank_restrict_ge {ι F : Type*} [Field F] [Finite ι]
    (W : Submodule F (ι → F)) {m : ℕ} (hm : m ≤ Module.finrank F W) :
    ∃ S : Finset ι, S.card ≤ m ∧
      m ≤ Module.finrank F
        (LinearMap.range ((LinearMap.funLeft F F (Subtype.val : S → ι)).comp W.subtype)) := by
  classical
  cases nonempty_fintype ι
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨S', hS'card, hS'rank⟩ := ih (Nat.le_of_succ_le hm)
    let resS' : W →ₗ[F] (S' → F) := (LinearMap.funLeft F F (Subtype.val : S' → ι)).comp W.subtype
    change m ≤ Module.finrank F (LinearMap.range resS') at hS'rank
    have hS'ub : Module.finrank F (LinearMap.range resS') ≤ m :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_coe]; exact hS'card)
    have hrn' := LinearMap.finrank_range_add_finrank_ker resS'
    have hker_ne : LinearMap.ker resS' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hrn'; omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hw_ne (Subtype.ext h) : (w : ι → F) ≠ 0)
    let S : Finset ι := insert i₀ S'
    let resS : W →ₗ[F] (S → F) := (LinearMap.funLeft F F (Subtype.val : S → ι)).comp W.subtype
    have hker_lt : LinearMap.ker resS < LinearMap.ker resS' := by
      refine lt_of_le_of_ne (fun x hx ↦ ?_) (fun heq ↦ ?_)
      · rw [LinearMap.mem_ker] at hx ⊢
        ext j; exact congrFun hx ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      · have hwS : w ∈ LinearMap.ker resS := heq ▸ hw_ker
        rw [LinearMap.mem_ker] at hwS
        exact hi₀ (congrFun hwS ⟨i₀, Finset.mem_insert_self i₀ S'⟩)
    have hker_rank_lt := Submodule.finrank_lt_finrank_of_lt hker_lt
    have hrnS := LinearMap.finrank_range_add_finrank_ker resS
    refine ⟨S, (Finset.card_insert_le i₀ S').trans (Nat.succ_le_succ hS'card), ?_⟩
    change m + 1 ≤ Module.finrank F (LinearMap.range resS); omega

private lemma add_reachCap_le_coordReach_card {n k τ r t s : ℕ} {A : Type*}
    {C : Set (Fin n → A)} {Θ : Finset (Fin n)} {Δ : ℕ → ℕ} {I : Finset (Fin n)}
    (ht : IsFeasibleLocalityStep n k Θ.card τ r Δ t) (hst : s < t)
    (hIcard : I.card ≤ s * r) (hRlt : (Θ \ (I ∪ coordReach C I)).card < τ) :
    (t - s) * r + Δ (t * r) ≤ (coordReach C I).card := by
  have hΘcov : Θ ⊆ ((Θ \ (I ∪ coordReach C I)) ∪ I) ∪ coordReach C I := fun x hx ↦ by
    by_cases hxIR : x ∈ I ∪ coordReach C I
    · exact (Finset.mem_union.mp hxIR).elim
        (fun hxI ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hxI))
        (Finset.mem_union_right _)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxIR⟩))
  have hΘsum : Θ.card ≤ (Θ \ (I ∪ coordReach C I)).card + I.card + (coordReach C I).card :=
    (Finset.card_le_card hΘcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h2 := ht.2
  have hsub : ((t - s : ℕ) : ℤ) * (r : ℤ) = (t : ℤ) * (r : ℤ) - (s : ℤ) * (r : ℤ) := by
    rw [Nat.cast_sub hst.le, sub_mul]
  omega

private lemma exists_coordReach_ge_mul_of_early_stop {n : ℕ} {A : Type*}
    {C : Set (Fin n → A)} {Θ : Finset (Fin n)} {τ r t : ℕ}
    (hloc : HasPartialLocalCorrection C Θ τ r) (hτΘ : τ ≤ Θ.card) (ht1 : 1 ≤ t)
    (hearly : ∀ s : ℕ, 1 ≤ s → s < t → ∀ I : Finset (Fin n),
      I.card ≤ s * r → (Θ \ (I ∪ coordReach C I)).card < τ → t * τ ≤ (coordReach C I).card) :
    ∃ I : Finset (Fin n), I.card ≤ t * r ∧ t * τ ≤ (coordReach C I).card := by
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ t →
      (∃ I : Finset (Fin n), I.card ≤ t * r ∧ t * τ ≤ (coordReach C I).card) ∨
        (∃ I Q : Finset (Fin n),
          I.card ≤ s * r ∧ Q ⊆ coordReach C I ∩ Θ ∧ Q.card = s * τ) := by
    intro s hs1 hst
    induction s with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨P₁, hP₁Θ, hP₁card⟩ := Finset.exists_subset_card_eq hτΘ
        obtain ⟨I₁, _, hI₁card, hI₁det⟩ := hloc P₁ hP₁Θ hP₁card
        exact Or.inr ⟨I₁, P₁, by simpa using hI₁card,
          fun j hj ↦ Finset.mem_inter.mpr ⟨mem_coordReach_iff.mpr (hI₁det j hj), hP₁Θ hj⟩,
          by simpa using hP₁card⟩
      · obtain hwin | ⟨Is, Qs, hIscard, hQs_sub, hQscard⟩ := ih (by omega) (by omega)
        · exact Or.inl hwin
        · by_cases hR : τ ≤ (Θ \ (Is ∪ coordReach C Is)).card
          · obtain ⟨P, hPRs, hPcard⟩ := Finset.exists_subset_card_eq hR
            have hPΘ : P ⊆ Θ := hPRs.trans Finset.sdiff_subset
            obtain ⟨T, hTcompl, hTcard, hTdet⟩ := hloc P hPΘ hPcard
            let Inext := Is ∪ (T \ (Is ∪ coordReach C Is))
            have hInext_card : Inext.card ≤ (m + 1) * r := by
              calc Inext.card ≤ Is.card + (T \ (Is ∪ coordReach C Is)).card :=
                    Finset.card_union_le _ _
                _ ≤ Is.card + T.card := by gcongr; exact Finset.sdiff_subset
                _ ≤ m * r + r := Nat.add_le_add hIscard hTcard
                _ = (m + 1) * r := by ring
            have hT_sub : T ⊆ Inext ∪ coordReach C Inext := fun x hxT ↦ by
              by_cases hxold : x ∈ Is ∪ coordReach C Is
              · exact subset_union_coordReach_of_subset C Finset.subset_union_left hxold
              · exact Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxT, hxold⟩))
            have hQs_next : Qs ⊆ coordReach C Inext ∩ Θ := fun j hjQ ↦ by
              obtain ⟨hjR, hjΘ⟩ := Finset.mem_inter.mp (hQs_sub hjQ)
              have hjInext : j ∉ Inext := fun hjI ↦
                (Finset.mem_union.mp hjI).elim ((mem_coordReach_iff.mp hjR).notMem) fun hjTnew ↦
                  (Finset.mem_sdiff.mp hjTnew).2 (Finset.mem_union_right _ hjR)
              exact Finset.mem_inter.mpr
                ⟨mem_coordReach_iff.mpr
                  ((mem_coordReach_iff.mp hjR).mono_subset Finset.subset_union_left hjInext), hjΘ⟩
            have hP_next : P ⊆ coordReach C Inext ∩ Θ := fun j hjP ↦ by
              have hjold : j ∉ Is ∪ coordReach C Is := (Finset.mem_sdiff.mp (hPRs hjP)).2
              have hjT : j ∉ T := fun hj ↦ (Finset.mem_sdiff.mp (hTcompl hj)).2 hjP
              have hjInext : j ∉ Inext := fun hjI ↦
                (Finset.mem_union.mp hjI).elim (fun h ↦ hjold (Finset.mem_union_left _ h))
                  fun h ↦ hjT (Finset.sdiff_subset h)
              exact Finset.mem_inter.mpr
                ⟨mem_coordReach_iff.mpr
                  ((hTdet j hjP).of_subset_union_coordReach hT_sub hjInext), hPΘ hjP⟩
            have hdisj : Disjoint Qs P := Finset.disjoint_left.mpr fun j hjQ hjP ↦
              (Finset.mem_sdiff.mp (hPRs hjP)).2
                (Finset.mem_union_right _ (Finset.mem_inter.mp (hQs_sub hjQ)).1)
            refine Or.inr ⟨Inext, Qs ∪ P, hInext_card, Finset.union_subset hQs_next hP_next, ?_⟩
            rw [Finset.card_union_of_disjoint hdisj, hQscard, hPcard]; ring
          · exact Or.inl ⟨Is, hIscard.trans (Nat.mul_le_mul_right r (by omega)),
              hearly m (by omega) (by omega) Is hIscard (Nat.lt_of_not_ge hR)⟩
  rcases hstep t ht1 le_rfl with hwin | ⟨I, Q, hIcard, hQsub, hQcard⟩
  · exact hwin
  · exact ⟨I, hIcard, hQcard ▸ Finset.card_le_card (hQsub.trans Finset.inter_subset_left)⟩

/-- Core step-bound theorem for general $(n, k)$-codes with $(\Theta, \tau, r)$-partial local
correction capability ($r \ge 1$): for every $t \ge 1$ satisfying `IsFeasibleLocalityStep` with
$\Delta(w) = q^{q^w}$, we have $d(C) + t \cdot \tau \le n - k + 1$ unconditionally. -/
theorem hammingMinDist_add_mul_le_of_isFeasibleLocalityStep {n : ℕ} {A : Type*}
    [Fintype A] [Nontrivial A] [DecidableEq A] {C : Set (Fin n → A)} {Θ : Finset (Fin n)}
    {k τ r t : ℕ} (hC : IsNKCode C k) (hr : 1 ≤ r)
    (hloc : HasPartialLocalCorrection C Θ τ r) (ht1 : 1 ≤ t)
    (ht : IsFeasibleLocalityStep n k Θ.card τ r (nonlinearReachCap (Fintype.card A)) t) :
    C.hammingMinDist + t * τ ≤ n - k + 1 := by
  classical
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  have hτΘ : τ ≤ Θ.card := by
    have h2 := ht.2; have htr : (1 : ℤ) ≤ (t : ℤ) * (r : ℤ) := by nlinarith
    have hcap : (0 : ℤ) ≤ (nonlinearReachCap (Fintype.card A) (t * r) : ℤ) := Nat.cast_nonneg _
    omega
  have hearly : ∀ s : ℕ, 1 ≤ s → s < t → ∀ I : Finset (Fin n),
      I.card ≤ s * r → (Θ \ (I ∪ coordReach C I)).card < τ → t * τ ≤ (coordReach C I).card := by
    intro s hs1 hst I hIcard hRlt
    have hreach_lb := add_reachCap_le_coordReach_card ht hst hIcard hRlt
    by_cases hge : t * τ ≤ (t - s) * r + nonlinearReachCap (Fintype.card A) (t * r)
    · exact hge.trans hreach_lb
    · exfalso
      let q := Fintype.card A
      have hlt : (t - s) * r + q ^ (q ^ (t * r)) < t * τ := by
        simpa [nonlinearReachCap, q] using Nat.lt_of_not_ge hge
      have ht_le_pow : t ≤ q ^ (t - 1) := by
        have h2p : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
        exact (by omega : t ≤ 2 ^ (t - 1)).trans (Nat.pow_le_pow_left hq _)
      have hexp_le : t - 1 + r ≤ t * r := by
        calc t - 1 + r ≤ (t - 1) * r + r := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hr) r
          _ = (t - 1 + 1) * r := by ring
          _ = t * r := by rw [Nat.sub_add_cancel ht1]
      have htqr_lt : t * q ^ r < t * τ := by
        calc t * q ^ r ≤ q ^ (t - 1) * q ^ r := Nat.mul_le_mul_right _ ht_le_pow
          _ = q ^ (t - 1 + r) := (pow_add q (t - 1) r).symm
          _ ≤ q ^ (t * r) := Nat.pow_le_pow_right (by omega) hexp_le
          _ < 2 ^ (q ^ (t * r)) := Nat.lt_two_pow_self
          _ ≤ q ^ (q ^ (t * r)) := Nat.pow_le_pow_left hq _
          _ ≤ (t - s) * r + q ^ (q ^ (t * r)) := Nat.le_add_left _ _
          _ < t * τ := hlt
      have hqr_lt_τ : q ^ r < τ := Nat.lt_of_mul_lt_mul_left htqr_lt
      let Mset : Set (Θ → A) := (fun (c : Fin n → A) (i : Θ) ↦ c i.1) '' C
      have hMset_le : Nat.card Mset ≤ q ^ r := by
        by_contra hgt
        have hcard_gt : q ^ r + 1 ≤ Mset.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]; omega
        obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hcard_gt
        obtain ⟨S₀, hS₀card, hS₀inj⟩ := exists_finset_separating M
        let S : Finset (Fin n) := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
        have hSΘ : S ⊆ Θ := fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
        have hScard : S.card ≤ τ := by rw [Finset.card_map]; omega
        let projS : (Θ → A) → (S → A) := fun f j ↦ f ⟨j.1, hSΘ j.2⟩
        have hMinj : Set.InjOn projS (M : Set (Θ → A)) := fun f₁ hf₁ f₂ hf₂ h12 ↦
          hS₀inj hf₁ hf₂ (funext fun i ↦
            congrFun h12 ⟨i.1.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩)
        have hM_sub_S : projS '' (M : Set (Θ → A)) ⊆
            (fun (c : Fin n → A) (j : S) ↦ c j.1) '' C := by
          rintro _ ⟨f, hfM, rfl⟩; obtain ⟨c, hc, rfl⟩ := Set.mem_toFinset.mp (hMsub hfM)
          exact ⟨c, hc, rfl⟩
        have hSlb : q ^ r < Nat.card ((fun (c : Fin n → A) (j : S) ↦ c j.1) '' C) := by
          have hm : Nat.card (M : Set (Θ → A)) = q ^ r + 1 := by
            rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hMcard]
          have hinj_card := Nat.card_image_of_injOn hMinj
          have hmono := Nat.card_mono (Set.toFinite _) hM_sub_S
          omega
        exact false_of_pow_lt_natCard_restrict hloc hSΘ hScard hτΘ hSlb
      have hΘle : Θ.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ Θ)
      have hrk : r + (n - Θ.card) < k := by
        have h1 := ht.1
        have h2r : (2 : ℤ) * (r : ℤ) ≤ (t : ℤ) * (r : ℤ) := by
          gcongr; exact_mod_cast (by omega : 2 ≤ t)
        omega
      exact false_of_restrict_theta_natCard_le_pow hC hrk hMset_le
  obtain ⟨I, hIcard, hIreach⟩ := exists_coordReach_ge_mul_of_early_stop hloc hτΘ ht1 hearly
  have hΘle : Θ.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ Θ)
  have hfib := hammingMinDist_add_coordReach_card_le hC (I := I) (by have h1 := ht.1; omega)
  omega

/-- Core step-bound theorem for linear $(n, k)$-codes over a finite field $F$ with
$(\Theta, \tau, r)$-partial local correction capability ($r \ge 1$): for every $t \ge 1$ satisfying
`IsFeasibleLocalityStep` with $\Delta(w) = q^w$, we have $d(C) + t \cdot \tau \le n - k + 1$
unconditionally. -/
theorem hammingMinDist_add_mul_le_of_linear_isFeasibleLocalityStep {n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {C : TauCeti.LinearCode F (Fin n)}
    {Θ : Finset (Fin n)} {k τ r t : ℕ} (hC : IsLinearNKCode C k) (hr : 1 ≤ r)
    (hloc : HasPartialLocalCorrection (C : Set (Fin n → F)) Θ τ r) (ht1 : 1 ≤ t)
    (ht : IsFeasibleLocalityStep n k Θ.card τ r (linearReachCap (Fintype.card F)) t) :
    (C : Set (Fin n → F)).hammingMinDist + t * τ ≤ n - k + 1 := by
  classical
  have hCnk : IsNKCode (C : Set (Fin n → F)) k := hC.isNKCode
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hτΘ : τ ≤ Θ.card := by
    have h2 := ht.2; have htr : (1 : ℤ) ≤ (t : ℤ) * (r : ℤ) := by nlinarith
    have hcap : (0 : ℤ) ≤ (linearReachCap (Fintype.card F) (t * r) : ℤ) := Nat.cast_nonneg _
    omega
  have hearly : ∀ s : ℕ, 1 ≤ s → s < t → ∀ I : Finset (Fin n),
      I.card ≤ s * r → (Θ \ (I ∪ coordReach (C : Set (Fin n → F)) I)).card < τ →
        t * τ ≤ (coordReach (C : Set (Fin n → F)) I).card := by
    intro s hs1 hst I hIcard hRlt
    have hreach_lb :=
      add_reachCap_le_coordReach_card (C := (C : Set (Fin n → F))) ht hst hIcard hRlt
    by_cases hge : t * τ ≤ (t - s) * r + linearReachCap (Fintype.card F) (t * r)
    · exact hge.trans hreach_lb
    · exfalso
      let q := Fintype.card F
      have hlt : (t - s) * r + q ^ (t * r) < t * τ := by
        simpa [linearReachCap, q] using Nat.lt_of_not_ge hge
      have htr_lt : t * r < t * τ :=
        lt_of_le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
          ((Nat.pow_le_pow_left hq _).trans (Nat.le_add_left _ _))).le hlt
      have hr1_le_τ : r + 1 ≤ τ := Nat.lt_of_mul_lt_mul_left htr_lt
      let W := LinearMap.range
        ((LinearMap.funLeft F F (Subtype.val : Θ → Fin n)).comp C.subtype)
      have hWrank_le : Module.finrank F W ≤ r := by
        by_contra hgt
        obtain ⟨S₀, hS₀card, hS₀rank⟩ :=
          exists_finset_finrank_restrict_ge W (by omega : r + 1 ≤ Module.finrank F W)
        let WS₀ := LinearMap.range ((LinearMap.funLeft F F (Subtype.val : S₀ → Θ)).comp W.subtype)
        change r + 1 ≤ Module.finrank F WS₀ at hS₀rank
        let S : Finset (Fin n) := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
        have hSΘ : S ⊆ Θ := fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
        have hScard : S.card ≤ τ := by rw [Finset.card_map]; omega
        let equivS : (S → F) → (S₀ → F) :=
          fun f i ↦ f ⟨i.1.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        have hWS₀_sub : (WS₀ : Set (S₀ → F)) ⊆
            equivS '' ((fun (c : Fin n → F) (j : S) ↦ c j.1) '' (C : Set (Fin n → F))) := by
          rintro _ ⟨⟨_, c, rfl⟩, rfl⟩; exact ⟨fun j : S ↦ c.1 j.1, ⟨c.1, c.2, rfl⟩, rfl⟩
        have hWS₀_card : q ^ r < Nat.card WS₀ :=
          (submodule_natCard_eq_pow_finrank WS₀).symm ▸
            Nat.pow_lt_pow_right (by omega : 1 < q) hS₀rank
        exact false_of_pow_lt_natCard_restrict hloc hSΘ hScard hτΘ <|
          hWS₀_card.trans_le ((Nat.card_mono (Set.toFinite _) hWS₀_sub).trans
            (Nat.card_image_le (Set.toFinite _)))
      have hMset_le : Nat.card
          ((fun (c : Fin n → F) (i : Θ) ↦ c i.1) '' (C : Set (Fin n → F))) ≤ q ^ r := by
        have heq : (fun (c : Fin n → F) (i : Θ) ↦ c i.1) '' (C : Set (Fin n → F)) =
            (W : Set (Θ → F)) := by
          ext y; exact ⟨fun ⟨c, hc, hy⟩ ↦ ⟨⟨c, hc⟩, hy⟩, fun ⟨⟨c, hc⟩, hy⟩ ↦ ⟨c, hc, hy⟩⟩
        rw [heq]; change Nat.card W ≤ q ^ r; rw [submodule_natCard_eq_pow_finrank W]
        exact Nat.pow_le_pow_right (by omega) hWrank_le
      have hΘle : Θ.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ Θ)
      have hrk : r + (n - Θ.card) < k := by
        have h1 := ht.1
        have h2r : (2 : ℤ) * (r : ℤ) ≤ (t : ℤ) * (r : ℤ) := by
          gcongr; exact_mod_cast (by omega : 2 ≤ t)
        omega
      exact false_of_restrict_theta_natCard_le_pow hCnk hrk hMset_le
  obtain ⟨I, hIcard, hIreach⟩ := exists_coordReach_ge_mul_of_early_stop hloc hτΘ ht1 hearly
  have hΘle : Θ.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ Θ)
  have hfib := hammingMinDist_add_coordReach_card_le hCnk (I := I) (by have h1 := ht.1; omega)
  omega

/-- Natural-number formulation of the partial-locality minimum-distance upper bound for general
$(n, k)$-codes over a nontrivial finite alphabet $A$: $d(C) + T \cdot \tau \le n - k + 1$. -/
theorem hammingMinDist_add_maxLocalitySteps_mul_le_of_hasPartialLocalCorrection
    {n : ℕ} {A : Type*} [Fintype A] [Nontrivial A] [DecidableEq A]
    {C : Set (Fin n → A)} {Θ : Finset (Fin n)} {k τ r : ℕ}
    (hC : IsNKCode C k) (hr : 1 ≤ r) (hloc : HasPartialLocalCorrection C Θ τ r) :
    C.hammingMinDist +
      maxLocalitySteps n k Θ.card τ r (nonlinearReachCap (Fintype.card A)) * τ ≤ n - k + 1 := by
  set T := maxLocalitySteps n k Θ.card τ r (nonlinearReachCap (Fintype.card A))
  by_cases hT : 1 ≤ T
  · exact hammingMinDist_add_mul_le_of_isFeasibleLocalityStep hC hr hloc hT
      (isFeasibleLocalityStep_maxLocalitySteps_of_one_le hT)
  · rw [show T = 0 by omega, zero_mul, add_zero]; exact hammingMinDist_le_singleton_of_isNKCode hC

/-- Main partial-locality minimum-distance upper bound for general $(n, k)$-codes over a
nontrivial finite alphabet $A$: $d(C) \le n - k + 1 - T \cdot \tau$ in $\mathbb{Z}$. -/
theorem hammingMinDist_le_of_hasPartialLocalCorrection
    {n : ℕ} {A : Type*} [Fintype A] [Nontrivial A] [DecidableEq A]
    {C : Set (Fin n → A)} {Θ : Finset (Fin n)} {k τ r : ℕ}
    (hC : IsNKCode C k) (hr : 1 ≤ r) (hloc : HasPartialLocalCorrection C Θ τ r) :
    (C.hammingMinDist : ℤ) ≤
      (n : ℤ) - (k : ℤ) + 1 -
        (maxLocalitySteps n k Θ.card τ r (nonlinearReachCap (Fintype.card A)) : ℤ) * (τ : ℤ) := by
  have hnat := hammingMinDist_add_maxLocalitySteps_mul_le_of_hasPartialLocalCorrection hC hr hloc
  have hkn := hC.2.1; omega

/-- Natural-number formulation of the partial-locality minimum-distance upper bound for linear
$(n, k)$-codes over a finite field $F$: $d(C) + T \cdot \tau \le n - k + 1$. -/
theorem hammingMinDist_add_maxLocalitySteps_mul_le_of_linear_hasPartialLocalCorrection
    {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {Θ : Finset (Fin n)} {k τ r : ℕ}
    (hC : IsLinearNKCode C k) (hr : 1 ≤ r)
    (hloc : HasPartialLocalCorrection (C : Set (Fin n → F)) Θ τ r) :
    (C : Set (Fin n → F)).hammingMinDist +
      maxLocalitySteps n k Θ.card τ r (linearReachCap (Fintype.card F)) * τ ≤ n - k + 1 := by
  set T := maxLocalitySteps n k Θ.card τ r (linearReachCap (Fintype.card F))
  by_cases hT : 1 ≤ T
  · exact hammingMinDist_add_mul_le_of_linear_isFeasibleLocalityStep hC hr hloc hT
      (isFeasibleLocalityStep_maxLocalitySteps_of_one_le hT)
  · rw [show T = 0 by omega, zero_mul, add_zero]
    exact hammingMinDist_le_singleton_of_isNKCode hC.isNKCode

/-- Main partial-locality minimum-distance upper bound for linear $(n, k)$-codes over a finite
field $F$: $d(C) \le n - k + 1 - T \cdot \tau$ in $\mathbb{Z}$. -/
theorem hammingMinDist_le_of_linear_hasPartialLocalCorrection
    {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} {Θ : Finset (Fin n)} {k τ r : ℕ}
    (hC : IsLinearNKCode C k) (hr : 1 ≤ r)
    (hloc : HasPartialLocalCorrection (C : Set (Fin n → F)) Θ τ r) :
    ((C : Set (Fin n → F)).hammingMinDist : ℤ) ≤
      (n : ℤ) - (k : ℤ) + 1 -
        (maxLocalitySteps n k Θ.card τ r (linearReachCap (Fintype.card F)) : ℤ) * (τ : ℤ) := by
  have hnat :=
    hammingMinDist_add_maxLocalitySteps_mul_le_of_linear_hasPartialLocalCorrection hC hr hloc
  have hkn := hC.2.1; omega

/-! ### Joint non-vacuity witnesses with positive locality step count -/

private def blockRepEncode (m k : ℕ) (hk : 1 ≤ k) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (m * k) → ZMod 2) where
  toFun u j := u ⟨j.1 % k, Nat.mod_lt _ hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma injective_blockRepEncode {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Function.Injective (blockRepEncode m k hk) := fun _ _ huv ↦ funext fun i ↦ by
  have hlt : i.1 < m * k := lt_of_lt_of_le (by simp) (Nat.mul_le_mul_right k hm)
  simpa [blockRepEncode, Nat.mod_eq_of_lt i.2] using congrFun huv ⟨i.1, hlt⟩

private lemma isLinearNKCode_blockRep {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLinearNKCode (LinearMap.range (blockRepEncode m k hk)) k := by
  refine ⟨hk, (one_mul k).symm.le.trans (Nat.mul_le_mul_right k hm), ?_⟩
  rw [LinearMap.finrank_range_of_inj (injective_blockRepEncode hm hk), Module.finrank_pi,
    Fintype.card_fin]

private lemma hasPartialLocalCorrection_blockRep {m k τ : ℕ} (hk : 1 ≤ k) (hτm : τ < m) :
    HasPartialLocalCorrection
      (LinearMap.range (blockRepEncode m k hk) : Set (Fin (m * k) → ZMod 2))
      Finset.univ τ τ := by
  classical
  intro P _ hPcard
  have hex_rep : ∀ p : Fin (m * k), ∃ q : Fin (m * k), q ∉ P ∧ q.1 % k = p.1 % k := fun p ↦ by
    let emb : Fin m ↪ Fin (m * k) :=
      { toFun := fun a ↦ ⟨p.1 % k + a.1 * k, by
          calc p.1 % k + a.1 * k < k + a.1 * k := Nat.add_lt_add_right (Nat.mod_lt _ hk) _
            _ = (a.1 + 1) * k := by ring
            _ ≤ m * k := Nat.mul_le_mul_right k a.2⟩
        inj' := fun a₁ a₂ h12 ↦ by
          have hval := congrArg Fin.val h12; dsimp at hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (by omega)) }
    let F := (Finset.univ : Finset (Fin m)).map emb
    have hpos : 0 < (F \ P).card := by
      have hs := Finset.card_sdiff_add_card_inter F P
      have hi : (F ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
      have hc : F.card = m := by simp [F]
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hF, hqP⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hF
    refine ⟨emb a, hqP, ?_⟩
    change (p.1 % k + a.1 * k) % k = p.1 % k
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  let rep : Fin (m * k) → Fin (m * k) := fun p ↦ (hex_rep p).choose
  let T := P.image rep
  refine ⟨T, fun x hx ↦ ?_, Finset.card_image_le.trans hPcard.le, fun p hp ↦ ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hex_rep p).choose_spec.1⟩
  · have hpT : p ∉ T := fun hmT ↦ by
      obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hmT
      rw [← hp'] at hp; exact (hex_rep p').choose_spec.1 hp
    refine ⟨hpT, fun f ↦ f ⟨rep p, Finset.mem_image_of_mem rep hp⟩, ?_⟩
    rintro c ⟨u, rfl⟩; simp only [blockRepEncode, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg u (Fin.ext (hex_rep p).choose_spec.2.symm)

/-- Non-vacuity witness for the general partial-locality minimum-distance theorem: the $5$-fold
block repetition of $\mathbb{F}_2^4$ is a $(20, 4)$-code with $(2, 2)$-local correction achieving
$1 \le \text{maxLocalitySteps}$. -/
theorem exists_isNKCode_hasPartialLocalCorrection_one_le_maxLocalitySteps :
    ∃ C : Set (Fin 20 → ZMod 2),
      IsNKCode C 4 ∧ HasPartialLocalCorrection C Finset.univ 2 2 ∧
        1 ≤ maxLocalitySteps 20 4 (Finset.univ : Finset (Fin 20)).card 2 2
          (nonlinearReachCap (Fintype.card (ZMod 2))) :=
  let C : TauCeti.LinearCode (ZMod 2) (Fin (5 * 4)) :=
    LinearMap.range (blockRepEncode 5 4 (by decide))
  ⟨(C : Set (Fin 20 → ZMod 2)),
    (isLinearNKCode_blockRep (m := 5) (k := 4) (by decide) (by decide)).isNKCode,
    hasPartialLocalCorrection_blockRep (m := 5) (k := 4) (τ := 2) (by decide) (by decide),
    le_maxLocalitySteps_of_isFeasibleLocalityStep (by simp) (by decide)
      (by simp [IsFeasibleLocalityStep, nonlinearReachCap, ZMod.card])⟩

/-- Non-vacuity witness for the linear partial-locality minimum-distance theorem: the $3$-fold
block repetition of $\mathbb{F}_2^4$ is a linear $(12, 4)$-code with $(2, 2)$-local correction
achieving $1 \le \text{maxLocalitySteps}$. -/
theorem exists_isLinearNKCode_hasPartialLocalCorrection_one_le_maxLocalitySteps :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 12),
      IsLinearNKCode C 4 ∧
        HasPartialLocalCorrection (C : Set (Fin 12 → ZMod 2)) Finset.univ 2 2 ∧
        1 ≤ maxLocalitySteps 12 4 (Finset.univ : Finset (Fin 12)).card 2 2
          (linearReachCap (Fintype.card (ZMod 2))) :=
  let C : TauCeti.LinearCode (ZMod 2) (Fin (3 * 4)) :=
    LinearMap.range (blockRepEncode 3 4 (by decide))
  ⟨C, isLinearNKCode_blockRep (m := 3) (k := 4) (by decide) (by decide),
    hasPartialLocalCorrection_blockRep (m := 3) (k := 4) (τ := 2) (by decide) (by decide),
    le_maxLocalitySteps_of_isFeasibleLocalityStep (by simp) (by decide)
      (by simp [IsFeasibleLocalityStep, linearReachCap, ZMod.card])⟩

end MainMinimumDistanceBound

end Papers.arxiv_2012_10896
