module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Combinatorics.Additive.Bohr
public import PaperLib.Combinatorics.Additive.PollardDenseConvolution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Core Definitions, Bohr Set Covering, and Discrete Fourier Identities

Foundational definitions and reusable combinatorial/analytic tools for counting sum-avoiding
subset triples $A, B, C \subseteq G$ ($a + b \ne c$ for all $a \in A, b \in B, c \in C$) in finite
abelian groups:

1. **Sum-avoiding triples and exact small-set counts** (`IsSumAvoidingTriple`,
   `sumAvoidingTripleCount`): symmetry equivalences under $S_3$ permutations and group
   translations/dilations, exact count $3 \cdot 4^N - 3 \cdot 2^N + 1$ of triples with at least
   one empty set, and upper/lower bounds $3 N \cdot 3^N + O(N^2 2^N)$ for triples of nonempty
   subsets with minimum cardinality $1$.
2. **Popular sumsets** (`popularSumset`): the $\varepsilon$-popular sumset
   $A +_\varepsilon B = \{x \in G : (A * B)(x) \ge \varepsilon |G|\}$ and its bridge to
   `Finset.popularAdd`.
3. **Bohr set cardinality and covering** (`card_bohrFinset_ge_div_two_pi_pow`,
   `exists_bohrFinset_cover`): the volume lower bound
   $|\mathrm{Bohr}(\Gamma, \varepsilon)| \ge (\varepsilon / (2\pi))^{|\Gamma|} |G|$ and maximal
   separated-packing covering by translates of $\mathrm{Bohr}(\Gamma, \rho)$.
4. **Discrete Fourier identities and binomial tail bound** (`dft_eq_sum_mul_conj`,
   `sum_mul_conj_eq_inv_card_mul_sum_dft`, `sum_norm_discreteConv_sq`, `fourier_inversion_sum`,
   `sum_choose_le_exp_pow`).

## Main declarations

- `Papers.arxiv_2012_13433.IsSumAvoidingTriple`,
  `Papers.arxiv_2012_13433.sumAvoidingTripleCount`
- `Papers.arxiv_2012_13433.card_sumAvoidingTriple_has_empty`,
  `Papers.arxiv_2012_13433.sumAvoidingTripleCount_ge_empty`,
  `Papers.arxiv_2012_13433.sumAvoidingTripleCount_ge_empty_add_singleton`
- `Papers.arxiv_2012_13433.popularSumset`,
  `Papers.arxiv_2012_13433.popularSumset_eq_popularAdd`
- `Papers.arxiv_2012_13433.card_bohrFinset_ge_div_two_pi_pow`,
  `Papers.arxiv_2012_13433.exists_bohrFinset_cover`
- `Papers.arxiv_2012_13433.dft_eq_sum_mul_conj`,
  `Papers.arxiv_2012_13433.sum_mul_conj_eq_inv_card_mul_sum_dft`,
  `Papers.arxiv_2012_13433.sum_norm_discreteConv_sq`,
  `Papers.arxiv_2012_13433.fourier_inversion_sum`,
  `Papers.arxiv_2012_13433.sum_choose_le_exp_pow`

## Source correspondence

- `main.tex` (`arXiv:2012.13433`):
  - Section 1.2 (lines 197–204, `\eqref{f:lower_3^N}`): `IsSumAvoidingTriple`,
    `sumAvoidingTripleCount`, `card_sumAvoidingTriple_has_empty`,
    `sumAvoidingTripleCount_ge_empty`, `sumAvoidingTripleCount_ge_empty_add_singleton`.
  - Section 2 (lines 228–239, 318): `isSumAvoidingTriple_iff_disjoint`,
    `isSumAvoidingTriple_iff_disjoint_sub`.
  - Inequality (5) (`\label{f:Bohr_size}`, line 266): `card_bohrFinset_ge_div_two_pi_pow`.
  - Section 4 (lines 541–565, `\eqref{F:Fourier}`, `\eqref{F_Par}`, `\eqref{svertka}`,
    `\eqref{f:inverse}`): `dft_eq_sum_mul_conj`, `sum_mul_conj_eq_inv_card_mul_sum_dft`,
    `sum_norm_discreteConv_sq`, `fourier_inversion_sum`.
  - Section 4 (line 574): `popularSumset`, `popularSumset_eq_popularAdd`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Pointwise ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2012_13433

/-! ### Sum-Avoiding Subset Triples -/

section SumAvoiding

/-- A triple of finite subsets `(A, B, C)` of an additive magma `G` is *sum-avoiding* (`A + B ≠ C`
in the notation of the source paper) if `a + b ≠ c` for all `a ∈ A`, `b ∈ B`, and `c ∈ C`. -/
def IsSumAvoidingTriple {G : Type*} [Add G] (A B C : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b ≠ c

/-- Definitional unfolding of `IsSumAvoidingTriple`. -/
lemma isSumAvoidingTriple_def {G : Type*} [Add G] (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b ≠ c := Iff.rfl

/-- Computable decidability of `IsSumAvoidingTriple` when `G` has decidable equality. -/
instance instDecidableIsSumAvoidingTriple {G : Type*} [Add G] [DecidableEq G]
    (A B C : Finset G) : Decidable (IsSumAvoidingTriple A B C) :=
  inferInstanceAs (Decidable (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b ≠ c))

/-- Characterization of `IsSumAvoidingTriple` via pointwise sumset disjointness
`Disjoint (A + B) C`. -/
@[simp, grind =]
theorem isSumAvoidingTriple_iff_disjoint {G : Type*} [Add G] [DecidableEq G]
    (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ Disjoint (A + B) C := by
  rw [isSumAvoidingTriple_def, Finset.disjoint_left]
  constructor
  · intro h x hxAB hxC
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hxAB
    exact h a ha b hb (a + b) hxC rfl
  · intro h a ha b hb c hc hab
    exact h (hab ▸ Finset.add_mem_add ha hb) hc

/-- Characterization of `IsSumAvoidingTriple` as `C ⊆ (A + B)ᶜ` in a finite type. -/
theorem isSumAvoidingTriple_iff_subset_compl {G : Type*} [Add G] [Fintype G] [DecidableEq G]
    (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ C ⊆ (A + B)ᶜ := by
  rw [isSumAvoidingTriple_iff_disjoint, Finset.subset_compl_iff_disjoint_left]

/-- Characterization of `IsSumAvoidingTriple A B C` as `Disjoint A (C - B)` in an additive
commutative group. -/
theorem isSumAvoidingTriple_iff_disjoint_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ Disjoint A (C - B) := by
  rw [isSumAvoidingTriple_def, Finset.disjoint_left]
  constructor
  · intro h a ha hCB
    obtain ⟨c, hc, b, hb, hcb⟩ := Finset.mem_sub.mp hCB
    exact h a ha b hb c hc (by rw [← hcb]; abel)
  · intro h a ha b hb c hc hab
    exact h ha (Finset.mem_sub.mpr ⟨c, hc, b, hb, by rw [← hab]; abel⟩)

/-- Commutativity in the first two arguments of `IsSumAvoidingTriple`. -/
theorem isSumAvoidingTriple_comm {G : Type*} [AddCommMagma G] {A B C : Finset G} :
    IsSumAvoidingTriple A B C ↔ IsSumAvoidingTriple B A C := by
  simp only [isSumAvoidingTriple_def]
  constructor <;> intro h x hx y hy z hz hxy <;>
    exact h y hy x hx z hz (by rw [add_comm]; exact hxy)

/-- Cyclic-negation symmetry `(A, B, C) ↔ (C, -B, A)` of `IsSumAvoidingTriple`. -/
theorem isSumAvoidingTriple_neg_swap_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B C : Finset G} :
    IsSumAvoidingTriple A B C ↔ IsSumAvoidingTriple C (-B) A := by
  simp only [isSumAvoidingTriple_def, Finset.mem_neg]
  constructor
  · rintro h c hc _ ⟨b, hb, rfl⟩ a ha hcba
    exact h a ha b hb c hc (by rw [← hcba]; abel)
  · intro h a ha b hb c hc habc
    exact h c hc (-b) ⟨b, hb, rfl⟩ a ha (by rw [← habc]; abel)

/-- Cyclic-negation symmetry `(A, B, C) ↔ (-A, C, B)` of `IsSumAvoidingTriple`. -/
theorem isSumAvoidingTriple_neg_swap_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B C : Finset G} :
    IsSumAvoidingTriple A B C ↔ IsSumAvoidingTriple (-A) C B := by
  rw [isSumAvoidingTriple_comm, isSumAvoidingTriple_neg_swap_left, isSumAvoidingTriple_comm]

/-- Translation invariance `(A, B, C) ↔ (A, v +ᵥ B, v +ᵥ C)`. -/
theorem isSumAvoidingTriple_vadd_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : G) (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ IsSumAvoidingTriple A (v +ᵥ B) (v +ᵥ C) := by
  simp only [isSumAvoidingTriple_def, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro h a ha _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
    exact h a ha b hb c hc (add_left_cancel (by rw [← habc]; abel))
  · intro h a ha b hb c hc habc
    exact h a ha (v + b) ⟨b, hb, rfl⟩ (v + c) ⟨c, hc, rfl⟩ (by rw [← habc]; abel)

/-- Unit-dilation invariance `(A, B, C) ↔ (u • A, u • B, u • C)` for `u : Rˣ`. -/
theorem isSumAvoidingTriple_smul_units {R G : Type*} [Monoid R] [AddCommMonoid G]
    [DistribMulAction R G] [DecidableEq G] (u : Rˣ) (A B C : Finset G) :
    IsSumAvoidingTriple A B C ↔ IsSumAvoidingTriple (u • A) (u • B) (u • C) := by
  simp only [isSumAvoidingTriple_def, Finset.mem_smul_finset]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
    rw [← smul_add] at habc
    have hinv := congrArg (fun x ↦ u⁻¹ • x) habc
    simp only [inv_smul_smul] at hinv
    exact h a ha b hb c hc hinv
  · intro h a ha b hb c hc habc
    exact h (u • a) ⟨a, ha, rfl⟩ (u • b) ⟨b, hb, rfl⟩ (u • c) ⟨c, hc, rfl⟩
      (by rw [← smul_add, habc])

/-- The number of subset triples `(A, B, C)` in a finite additive type `G` with `A + B ≠ C`. -/
noncomputable def sumAvoidingTripleCount (G : Type*) [Add G] [Fintype G] : ℕ := by
  classical
  exact #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
    IsSumAvoidingTriple t.1 t.2.1 t.2.2}

/-- Definitional unfolding of `sumAvoidingTripleCount`. -/
lemma sumAvoidingTripleCount_def (G : Type*) [Add G] [Fintype G] [DecidableEq G] :
    sumAvoidingTripleCount G =
      #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        IsSumAvoidingTriple t.1 t.2.1 t.2.2} := by
  classical
  rw [sumAvoidingTripleCount]
  convert rfl

/-- Exact exponential sum representation
`sumAvoidingTripleCount G = ∑ A : Finset G, ∑ B : Finset G, 2 ^ (Fintype.card G - #(A + B))`. -/
theorem sumAvoidingTripleCount_eq_sum_two_pow (G : Type*) [Add G] [Fintype G] [DecidableEq G] :
    sumAvoidingTripleCount G =
      ∑ A : Finset G, ∑ B : Finset G, 2 ^ (Fintype.card G - #(A + B)) := by
  classical
  rw [sumAvoidingTripleCount_def]
  have hfiber :
      #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
          IsSumAvoidingTriple t.1 t.2.1 t.2.2} =
        ∑ A : Finset G, ∑ B : Finset G,
          #{C : Finset G | IsSumAvoidingTriple A B C} := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Fintype.sum_prod_type]
  rw [hfiber]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have hpow : Finset.univ.filter (fun C : Finset G ↦ IsSumAvoidingTriple A B C) =
      (A + B)ᶜ.powerset := by
    ext C
    rw [Finset.mem_filter, Finset.mem_powerset, isSumAvoidingTriple_iff_subset_compl]
    exact and_iff_right (Finset.mem_univ C)
  rw [hpow, Finset.card_powerset, Finset.card_compl]

/-- Exact count `3 * 4 ^ |G| - 3 * 2 ^ |G| + 1` of subset triples `(A, B, C)` with at least one
empty set. -/
theorem card_sumAvoidingTriple_has_empty (G : Type*) [Add G] [Fintype G] [DecidableEq G] :
    #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2} =
      3 * 4 ^ Fintype.card G - 3 * 2 ^ Fintype.card G + 1 := by
  have hsub : ∀ t : Finset G × Finset G × Finset G,
      (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) → IsSumAvoidingTriple t.1 t.2.1 t.2.2 := by
    rintro ⟨A, B, C⟩ (rfl | rfl | rfl) a ha b hb c hc
    · exact absurd ha (Finset.notMem_empty a)
    · exact absurd hb (Finset.notMem_empty b)
    · exact absurd hc (Finset.notMem_empty c)
  have hfilt :
      (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2) =
        (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun h ↦ ⟨h, hsub t h⟩⟩
  rw [hfilt]
  have htot : #(Finset.univ : Finset (Finset G × Finset G × Finset G)) = 8 ^ Fintype.card G := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_finset]
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hcomp :
      #((Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ ¬ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅))) = (2 ^ Fintype.card G - 1) ^ 3 := by
    have heq :
        (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
            (fun t ↦ ¬ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅)) =
          (Finset.univ.erase (∅ : Finset G)) ×ˢ
            ((Finset.univ.erase (∅ : Finset G)) ×ˢ (Finset.univ.erase (∅ : Finset G))) := by
      ext ⟨A, B, C⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, Finset.mem_product,
        Finset.mem_erase, ne_eq, and_true]
    rw [heq, Finset.card_product, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]
    ring
  have hpart :
      #((Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅)) +
        #((Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ ¬ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅))) =
        #(Finset.univ : Finset (Finset G × Finset G × Finset G)) := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [htot, hcomp] at hpart
  have hpow_ge : 1 ≤ 2 ^ Fintype.card G := Nat.one_le_two_pow
  generalize Fintype.card G = N at hpart hpow_ge ⊢
  have h24 : 3 * 2 ^ N ≤ 3 * 4 ^ N :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) N)
  zify [hpow_ge, h24] at hpart ⊢
  have h8 : (8 : ℤ) ^ N = (2 ^ N : ℤ) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : (4 : ℤ) ^ N = (2 ^ N : ℤ) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h8] at hpart
  rw [h4]
  linarith

/-- Lower bound `3 * 4 ^ |G| - 3 * 2 ^ |G| + 1 ≤ sumAvoidingTripleCount G` from triples with an
empty set. -/
theorem sumAvoidingTripleCount_ge_empty (G : Type*) [Add G] [Fintype G] :
    3 * 4 ^ Fintype.card G - 3 * 2 ^ Fintype.card G + 1 ≤ sumAvoidingTripleCount G := by
  classical
  rw [sumAvoidingTripleCount_def, ← card_sumAvoidingTriple_has_empty G]
  exact Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2

private lemma card_nonempty_disjoint_pairs (G : Type*) [Fintype G] [DecidableEq G] :
    #{p : Finset G × Finset G | p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2} =
      3 ^ Fintype.card G + 1 - 2 * 2 ^ Fintype.card G := by
  have htot : #{p : Finset G × Finset G | Disjoint p.1 p.2} = 3 ^ Fintype.card G := by
    have hbij : #{p : Finset G × Finset G | Disjoint p.1 p.2} =
        Fintype.card (G → Fin 3) := by
      refine Finset.card_bij
        (fun p _ x ↦ if x ∈ p.1 then (0 : Fin 3) else if x ∈ p.2 then 1 else 2)
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
        have hd₁ : Disjoint A₁ B₁ := (Finset.mem_filter.mp h₁).2
        have hd₂ : Disjoint A₂ B₂ := (Finset.mem_filter.mp h₂).2
        have hA : ∀ x : G, x ∈ A₁ ↔ x ∈ A₂ := fun x ↦ by
          have hx' := congrFun heq x
          dsimp only at hx'
          split_ifs at hx' <;> simp_all
        ext x
        · exact hA x
        · by_cases hxA₁ : x ∈ A₁
          · have hxA₂ : x ∈ A₂ := (hA x).mp hxA₁
            exact ⟨fun hxB₁ ↦ absurd hxB₁ (Finset.disjoint_left.mp hd₁ hxA₁),
              fun hxB₂ ↦ absurd hxB₂ (Finset.disjoint_left.mp hd₂ hxA₂)⟩
          · have hxA₂ : x ∉ A₂ := mt (hA x).mpr hxA₁
            have hx' := congrFun heq x
            simp only [hxA₁, hxA₂, ↓reduceIte] at hx'
            split_ifs at hx' <;> simp_all
      · intro f _
        refine ⟨(Finset.univ.filter (fun x ↦ f x = 0), Finset.univ.filter (fun x ↦ f x = 1)),
          ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
          intro x hx0 hx1; rw [hx0] at hx1; exact absurd hx1 (by decide)
        · ext x
          have hfx : f x = 0 ∨ f x = 1 ∨ f x = 2 := by
            rcases f x with ⟨k, hk⟩
            interval_cases k <;> simp
          rcases hfx with h | h | h <;> simp [h]
    rw [hbij, Fintype.card_fun, Fintype.card_fin]
  have hemp :
      #{p : Finset G × Finset G | (p.1 = ∅ ∨ p.2 = ∅) ∧ Disjoint p.1 p.2} =
        2 * 2 ^ Fintype.card G - 1 := by
    have heq :
        (Finset.univ : Finset (Finset G × Finset G)).filter
            (fun p ↦ (p.1 = ∅ ∨ p.2 = ∅) ∧ Disjoint p.1 p.2) =
          (Finset.univ.image (fun B : Finset G ↦ ((∅ : Finset G), B))) ∪
            (Finset.univ.image (fun A : Finset G ↦ (A, (∅ : Finset G)))) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, _⟩
        · exact Or.inl ⟨B, rfl, rfl⟩
        · exact Or.inr ⟨A, rfl, rfl⟩
      · rintro (⟨B', h1, h2⟩ | ⟨A', h1, h2⟩)
        · subst h1 h2; exact ⟨Or.inl rfl, Finset.disjoint_empty_left B'⟩
        · subst h1 h2; exact ⟨Or.inr rfl, Finset.disjoint_empty_right A'⟩
    have hinter :
        (Finset.univ.image (fun B : Finset G ↦ ((∅ : Finset G), B))) ∩
          (Finset.univ.image (fun A : Finset G ↦ (A, (∅ : Finset G)))) =
          {((∅ : Finset G), (∅ : Finset G))} := by
      ext ⟨A, B⟩
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨B', h1, h2⟩, ⟨A', h3, h4⟩⟩
        exact ⟨h1.symm, h4.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨∅, rfl, rfl⟩, ⟨∅, rfl, rfl⟩⟩
    have hcard_u := Finset.card_union_add_card_inter
      (Finset.univ.image (fun B : Finset G ↦ ((∅ : Finset G), B)))
      (Finset.univ.image (fun A : Finset G ↦ (A, (∅ : Finset G))))
    rw [← heq, hinter, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_finset] at hcard_u
    have h1 : 1 ≤ 2 ^ Fintype.card G := Nat.one_le_two_pow
    omega
  have hpart :
      #((Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ (p.1 = ∅ ∨ p.2 = ∅))) +
        #((Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ ¬ (p.1 = ∅ ∨ p.2 = ∅))) =
        #((Finset.univ : Finset (Finset G × Finset G)).filter (fun p ↦ Disjoint p.1 p.2)) := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp_all
  have hneg :
      (Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ ¬ (p.1 = ∅ ∨ p.2 = ∅)) =
        (Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      Finset.nonempty_iff_ne_empty]
    tauto
  rw [hneg] at hpart
  have hpos_eq :
      (Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ Disjoint p.1 p.2 ∧ (p.1 = ∅ ∨ p.2 = ∅)) =
        (Finset.univ : Finset (Finset G × Finset G)).filter
          (fun p ↦ (p.1 = ∅ ∨ p.2 = ∅) ∧ Disjoint p.1 p.2) := by
    ext p; simp only [Finset.mem_filter]; tauto
  rw [hpos_eq, hemp, htot] at hpart
  have h1 : 1 ≤ 2 ^ Fintype.card G := Nat.one_le_two_pow
  omega

/-- Exact count `Fintype.card G * (3 ^ Fintype.card G + 1 - 2 * 2 ^ Fintype.card G)` of
sum-avoiding triples `(A, B, C)` with `#A = 1` and `B, C` nonempty. -/
theorem card_sumAvoidingTriple_card_left_eq_one (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        #t.1 = 1 ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2} =
      Fintype.card G * (3 ^ Fintype.card G + 1 - 2 * 2 ^ Fintype.card G) := by
  let P := (Finset.univ : Finset (Finset G × Finset G)).filter
    (fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2)
  have hbij :
      #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
          #t.1 = 1 ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2} =
        #((Finset.univ : Finset G) ×ˢ P) := by
    refine Finset.card_bij
      (fun t ht ↦
        let a := (Finset.card_eq_one.mp (Finset.mem_filter.mp ht).2.1).choose
        (a, ((-a) +ᵥ t.2.2, t.2.1))) ?_ ?_ ?_
    · intro ⟨A, B, C⟩ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hA1, hB, hC, htr⟩
      set a := (Finset.card_eq_one.mp hA1).choose
      have ha_eq : A = {a} := (Finset.card_eq_one.mp hA1).choose_spec
      simp only [Finset.mem_product, Finset.mem_univ, true_and, P, Finset.mem_filter,
        Finset.vadd_finset_nonempty, hC, hB]
      rw [Finset.disjoint_left]
      rintro x hxC hxB
      obtain ⟨c, hc, rfl⟩ := Finset.mem_vadd_finset.mp hxC
      exact htr a (ha_eq ▸ Finset.mem_singleton_self a) (-a +ᵥ c) hxB c hc (by simp)
    · intro ⟨A₁, B₁, C₁⟩ h₁ ⟨A₂, B₂, C₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      set a₁ := (Finset.card_eq_one.mp h₁.1).choose
      set a₂ := (Finset.card_eq_one.mp h₂.1).choose
      have ha₁ : A₁ = {a₁} := (Finset.card_eq_one.mp h₁.1).choose_spec
      have ha₂ : A₂ = {a₂} := (Finset.card_eq_one.mp h₂.1).choose_spec
      have hfst : a₁ = a₂ := (Prod.mk.inj heq).1
      have hsnd := Prod.mk.inj (Prod.mk.inj heq).2
      have hB : B₁ = B₂ := hsnd.2
      have hC : C₁ = C₂ := by
        have h1 : (-a₁) +ᵥ C₁ = (-a₁) +ᵥ C₂ := by simpa [hfst] using hsnd.1
        simpa using congrArg (fun S ↦ a₁ +ᵥ S) h1
      rw [ha₁, ha₂, hfst, hB, hC]
    · rintro ⟨a, B', C'⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, P, Finset.mem_filter] at hp
      refine ⟨({a}, C', a +ᵥ B'), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton,
          hp.2.1, Finset.vadd_finset_nonempty, hp.1]
        intro x hx y hy z hz hxyz
        rw [Finset.mem_singleton] at hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hz
        subst hx
        have hyb : y = b := add_left_cancel hxyz
        exact Finset.disjoint_left.mp hp.2.2 hb (hyb ▸ hy)
      · dsimp only
        set a' := (Finset.card_eq_one.mp (Finset.card_singleton a)).choose
        have ha'_eq : ({a} : Finset G) = {a'} :=
          (Finset.card_eq_one.mp (Finset.card_singleton a)).choose_spec
        have ha' : a' = a := (Finset.singleton_injective ha'_eq).symm
        ext <;> simp [ha']
  rw [hbij, Finset.card_product, Finset.card_univ, card_nonempty_disjoint_pairs]

/-- Lower bound `3 * 4 ^ N + 3 * N * 3 ^ N - (6 * N + 3 * N ^ 2 + 3) * 2 ^ N + 1 ≤
sumAvoidingTripleCount G` accounting for empty and singleton sets (`N = Fintype.card G`). -/
theorem sumAvoidingTripleCount_ge_empty_add_singleton (G : Type*) [AddCommGroup G] [Fintype G] :
    3 * 4 ^ Fintype.card G + 3 * Fintype.card G * 3 ^ Fintype.card G -
        (6 * Fintype.card G + 3 * Fintype.card G ^ 2 + 3) * 2 ^ Fintype.card G + 1 ≤
      sumAvoidingTripleCount G := by
  classical
  set N := Fintype.card G
  let S₀ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ (t.1 = ∅ ∨ t.2.1 = ∅ ∨ t.2.2 = ∅) ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let S₁ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ #t.1 = 1 ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let S₂ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ t.1.Nonempty ∧ #t.2.1 = 1 ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let S₃ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ #t.2.2 = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  have hS₁ : #S₁ = N * (3 ^ N + 1 - 2 * 2 ^ N) := card_sumAvoidingTriple_card_left_eq_one G
  have hS₂ : #S₂ = #S₁ := by
    refine Finset.card_bij (fun t _ ↦ (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
    · intro ⟨A, B, C⟩ ht
      simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.1, ht.1, ht.2.2.1, isSumAvoidingTriple_comm.mp ht.2.2.2⟩
    · intro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ h
      have h' := Prod.mk.inj h
      have h'' := Prod.mk.inj h'.2
      exact Prod.ext h''.1 (Prod.ext h'.1 h''.2)
    · intro ⟨B, A, C⟩ ht
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨A, B, C⟩, ⟨ht.2.1, ht.1, ht.2.2.1, isSumAvoidingTriple_comm.mpr ht.2.2.2⟩, rfl⟩
  have hS₃ : #S₃ = #S₁ := by
    refine Finset.card_bij (fun t _ ↦ (t.2.2, -t.2.1, t.1)) ?_ ?_ ?_
    · intro ⟨A, B, C⟩ ht
      simp only [S₃, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨b, hb⟩ := ht.2.1
      exact ⟨ht.2.2.1, ⟨-b, by simpa using hb⟩, ht.1, isSumAvoidingTriple_neg_swap_left.mp ht.2.2.2⟩
    · intro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ h
      have h' := Prod.mk.inj h
      have h'' := Prod.mk.inj h'.2
      exact Prod.ext h''.2 (Prod.ext (neg_injective h''.1) h'.1)
    · intro ⟨C, B', A⟩ ht
      simp only [S₁, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨b', hb'⟩ := ht.2.1
      have htr : IsSumAvoidingTriple A (-B') C := by
        have h1 := isSumAvoidingTriple_neg_swap_left (A := A) (B := -B') (C := C)
        have hneg2 : -(-B') = B' := neg_neg B'
        rw [hneg2] at h1
        exact h1.mpr ht.2.2.2
      exact ⟨⟨A, -B', C⟩, ⟨ht.2.2.1, ⟨-b', by simpa using hb'⟩, ht.1, htr⟩, by simp⟩
  have hdisj₀ : Disjoint S₀ (S₁ ∪ S₂ ∪ S₃) := by
    rw [Finset.disjoint_left]
    rintro ⟨A, B, C⟩ h0 h123
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at h0
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h123
    rcases h123 with ((h1 | h2) | h3)
    · have hA : A.Nonempty := Finset.card_pos.mp (by omega)
      rcases h0.1 with rfl | rfl | rfl <;> simp_all
    · have hB : B.Nonempty := Finset.card_pos.mp (by omega)
      rcases h0.1 with rfl | rfl | rfl <;> simp_all
    · have hC : C.Nonempty := Finset.card_pos.mp (by omega)
      rcases h0.1 with rfl | rfl | rfl <;> simp_all
  have h12_inter : #(S₁ ∩ S₂) ≤ N ^ 2 * 2 ^ N := by
    have hsub : S₁ ∩ S₂ ⊆
        (Finset.univ.powersetCard 1) ×ˢ ((Finset.univ.powersetCard 1) ×ˢ Finset.univ) := by
      rintro ⟨A, B, C⟩ h
      simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true, Finset.mem_product, Finset.mem_powersetCard] at h ⊢
      exact ⟨⟨Finset.subset_univ _, h.1.1⟩, ⟨Finset.subset_univ _, h.2.2.1⟩⟩
    calc #(S₁ ∩ S₂)
        ≤ #((Finset.univ.powersetCard 1) ×ˢ ((Finset.univ.powersetCard 1) ×ˢ
            (Finset.univ : Finset (Finset G)))) := Finset.card_le_card hsub
      _ = N * (N * 2 ^ N) := by
          simp [Finset.card_product, Finset.card_powersetCard, N]
      _ = N ^ 2 * 2 ^ N := by ring
  have h13_inter : #(S₁ ∩ S₃) ≤ N ^ 2 * 2 ^ N := by
    have hsub : S₁ ∩ S₃ ⊆
        (Finset.univ.powersetCard 1) ×ˢ (Finset.univ ×ˢ (Finset.univ.powersetCard 1)) := by
      rintro ⟨A, B, C⟩ h
      simp only [S₁, S₃, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_powersetCard] at h ⊢
      exact ⟨⟨Finset.subset_univ _, h.1.1⟩, ⟨Finset.subset_univ _, h.2.2.2.1⟩⟩
    calc #(S₁ ∩ S₃)
        ≤ #((Finset.univ.powersetCard 1) ×ˢ ((Finset.univ : Finset (Finset G)) ×ˢ
            (Finset.univ.powersetCard 1))) := Finset.card_le_card hsub
      _ = N * (2 ^ N * N) := by
          simp [Finset.card_product, Finset.card_powersetCard, N]
      _ = N ^ 2 * 2 ^ N := by ring
  have h23_inter : #(S₂ ∩ S₃) ≤ N ^ 2 * 2 ^ N := by
    have hsub : S₂ ∩ S₃ ⊆
        Finset.univ ×ˢ ((Finset.univ.powersetCard 1) ×ˢ (Finset.univ.powersetCard 1)) := by
      rintro ⟨A, B, C⟩ h
      simp only [S₂, S₃, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_powersetCard] at h ⊢
      exact ⟨⟨Finset.subset_univ _, h.1.2.1⟩, ⟨Finset.subset_univ _, h.2.2.2.1⟩⟩
    calc #(S₂ ∩ S₃)
        ≤ #((Finset.univ : Finset (Finset G)) ×ˢ ((Finset.univ.powersetCard 1) ×ˢ
            (Finset.univ.powersetCard 1))) := Finset.card_le_card hsub
      _ = 2 ^ N * (N * N) := by
          simp [Finset.card_product, Finset.card_powersetCard, N]
      _ = N ^ 2 * 2 ^ N := by ring
  have hunion123 : #S₁ + #S₂ + #S₃ ≤ #(S₁ ∪ S₂ ∪ S₃) + (#(S₁ ∩ S₂) + #(S₁ ∩ S₃) + #(S₂ ∩ S₃)) := by
    have hu1 : #(S₁ ∪ S₂) + #(S₁ ∩ S₂) = #S₁ + #S₂ := Finset.card_union_add_card_inter S₁ S₂
    have hu2 : #(S₁ ∪ S₂ ∪ S₃) + #((S₁ ∪ S₂) ∩ S₃) = #(S₁ ∪ S₂) + #S₃ :=
      Finset.card_union_add_card_inter (S₁ ∪ S₂) S₃
    have hinter_sub : (S₁ ∪ S₂) ∩ S₃ ⊆ (S₁ ∩ S₃) ∪ (S₂ ∩ S₃) := by
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
      tauto
    have hinter_le : #((S₁ ∪ S₂) ∩ S₃) ≤ #(S₁ ∩ S₃) + #(S₂ ∩ S₃) :=
      (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
    omega
  have hsub_all : S₀ ∪ (S₁ ∪ S₂ ∪ S₃) ⊆
      (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
        (fun t ↦ IsSumAvoidingTriple t.1 t.2.1 t.2.2) := by
    intro t ht
    simp only [S₀, S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at ht ⊢
    rcases ht with h0 | ((h1 | h2) | h3)
    · exact h0.2
    · exact h1.2.2.2
    · exact h2.2.2.2
    · exact h3.2.2.2
  rw [sumAvoidingTripleCount_def]
  have hcard_le : #(S₀ ∪ (S₁ ∪ S₂ ∪ S₃)) ≤
      #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        IsSumAvoidingTriple t.1 t.2.1 t.2.2} := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj₀] at hcard_le
  have hS₀ : #S₀ = 3 * 4 ^ N - 3 * 2 ^ N + 1 := card_sumAvoidingTriple_has_empty G
  dsimp only [N] at hS₀ hS₁ h12_inter h13_inter h23_inter ⊢
  generalize Fintype.card G = M at hS₀ hS₁ h12_inter h13_inter h23_inter ⊢
  have h24 : 3 * 2 ^ M ≤ 3 * 4 ^ M :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) M)
  by_cases hsmall : 3 * 4 ^ M + 3 * M * 3 ^ M ≤ (6 * M + 3 * M ^ 2 + 3) * 2 ^ M
  · have hzero : 3 * 4 ^ M + 3 * M * 3 ^ M - (6 * M + 3 * M ^ 2 + 3) * 2 ^ M = 0 :=
      Nat.sub_eq_zero_of_le hsmall
    rw [hzero, zero_add]
    omega
  · push Not at hsmall
    have hM2 : 2 ≤ M := by
      rcases M with _ | _ | k
      · simp at hsmall
      · simp at hsmall
      · omega
    have h2pow_aux : ∀ k : ℕ, 2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        calc 2 * 2 ^ (k + 1 + 2)
            = 2 * (2 * 2 ^ (k + 2)) := by ring
          _ ≤ 2 * 3 ^ (k + 2) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 3 ^ (k + 1 + 2) := by ring
    have h2pow : 2 * 2 ^ M ≤ 3 ^ M := by
      rw [← Nat.sub_add_cancel hM2]
      exact h2pow_aux (M - 2)
    have h2pow' : 2 * 2 ^ M ≤ 3 ^ M + 1 := by omega
    zify [h2pow', h24, hsmall.le]
      at hS₀ hS₁ hS₂ hS₃ hunion123 h12_inter h13_inter h23_inter hcard_le ⊢
    nlinarith

/-- Upper bound `3 * N * 3 ^ N` on the number of sum-avoiding triples `(A, B, C)` of nonempty
subsets with `min #A (min #B #C) = 1`. -/
theorem card_sumAvoidingTriple_nonempty_min_eq_one_le (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
        t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
          min #t.1 (min #t.2.1 #t.2.2) = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2} ≤
      3 * Fintype.card G * 3 ^ Fintype.card G := by
  set N := Fintype.card G
  let S₁ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ #t.1 = 1 ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let S₂ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ t.1.Nonempty ∧ #t.2.1 = 1 ∧ t.2.2.Nonempty ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  let S₃ := (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
    (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ #t.2.2 = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2)
  have hsub :
      (Finset.univ : Finset (Finset G × Finset G × Finset G)).filter
          (fun t ↦ t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
            min #t.1 (min #t.2.1 #t.2.2) = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2) ⊆
        S₁ ∪ S₂ ∪ S₃ := by
    intro ⟨A, B, C⟩ ht
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨hA, hB, hC, hmin, htr⟩
    have hcases : #A = 1 ∨ #B = 1 ∨ #C = 1 := by
      have : min #A (min #B #C) = 1 := hmin
      omega
    rcases hcases with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨h1, hB, hC, htr⟩)
    · exact Or.inl (Or.inr ⟨hA, h2, hC, htr⟩)
    · exact Or.inr ⟨hA, hB, h3, htr⟩
  have hS₁ : #S₁ ≤ N * 3 ^ N := by
    rw [card_sumAvoidingTriple_card_left_eq_one G]
    have h1le : 1 ≤ 2 * 2 ^ Fintype.card G := by
      have := Nat.one_le_two_pow (n := Fintype.card G); omega
    have hsub : 3 ^ Fintype.card G + 1 - 2 * 2 ^ Fintype.card G ≤ 3 ^ Fintype.card G :=
      Nat.sub_le_of_le_add (by linarith)
    dsimp only [N]
    exact Nat.mul_le_mul_left _ hsub
  have hS₂ : #S₂ = #S₁ := by
    refine Finset.card_bij (fun t _ ↦ (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
    · intro ⟨A, B, C⟩ ht
      simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2.1, ht.1, ht.2.2.1, isSumAvoidingTriple_comm.mp ht.2.2.2⟩
    · intro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ h
      have h' := Prod.mk.inj h; have h'' := Prod.mk.inj h'.2
      exact Prod.ext h''.1 (Prod.ext h'.1 h''.2)
    · intro ⟨B, A, C⟩ ht
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨⟨A, B, C⟩, ⟨ht.2.1, ht.1, ht.2.2.1, isSumAvoidingTriple_comm.mpr ht.2.2.2⟩, rfl⟩
  have hS₃ : #S₃ = #S₁ := by
    refine Finset.card_bij (fun t _ ↦ (t.2.2, -t.2.1, t.1)) ?_ ?_ ?_
    · intro ⟨A, B, C⟩ ht
      simp only [S₃, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨b, hb⟩ := ht.2.1
      exact ⟨ht.2.2.1, ⟨-b, by simpa using hb⟩, ht.1, isSumAvoidingTriple_neg_swap_left.mp ht.2.2.2⟩
    · intro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ h
      have h' := Prod.mk.inj h; have h'' := Prod.mk.inj h'.2
      exact Prod.ext h''.2 (Prod.ext (neg_injective h''.1) h'.1)
    · intro ⟨C, B', A⟩ ht
      simp only [S₁, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨b', hb'⟩ := ht.2.1
      have htr : IsSumAvoidingTriple A (-B') C := by
        have h1 := isSumAvoidingTriple_neg_swap_left (A := A) (B := -B') (C := C)
        have hneg2 : -(-B') = B' := neg_neg B'
        rw [hneg2] at h1
        exact h1.mpr ht.2.2.2
      exact ⟨⟨A, -B', C⟩, ⟨ht.2.2.1, ⟨-b', by simpa using hb'⟩, ht.1, htr⟩, by simp⟩
  calc #{t ∈ (Finset.univ : Finset (Finset G × Finset G × Finset G)) |
          t.1.Nonempty ∧ t.2.1.Nonempty ∧ t.2.2.Nonempty ∧
            min #t.1 (min #t.2.1 #t.2.2) = 1 ∧ IsSumAvoidingTriple t.1 t.2.1 t.2.2}
      ≤ #(S₁ ∪ S₂ ∪ S₃) := Finset.card_le_card hsub
    _ ≤ #S₁ + #S₂ + #S₃ :=
        (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _)
    _ = 3 * #S₁ := by omega
    _ ≤ 3 * (N * 3 ^ N) := by omega
    _ = 3 * N * 3 ^ N := by ring

end SumAvoiding

/-! ### Popular Sumsets `A +_ε B` -/

section PopularSumset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The `ε`-popular sumset `A +_ε B = {x : G | ε * |G| ≤ (A * B)(x)}` of two finite subsets
`A, B ⊆ G`. -/
noncomputable def popularSumset (A B : Finset G) (ε : ℝ) : Finset G := by
  classical
  exact Finset.univ.filter fun x ↦ ε * (Fintype.card G : ℝ) ≤ (A.addConvolution B x : ℝ)

/-- Definitional unfolding of `popularSumset`. -/
lemma popularSumset_def (A B : Finset G) (ε : ℝ) [DecidableEq G] :
    popularSumset A B ε =
      Finset.univ.filter fun x ↦ ε * (Fintype.card G : ℝ) ≤ (A.addConvolution B x : ℝ) := by
  classical
  rw [popularSumset]
  convert rfl

/-- Membership characterization of `popularSumset`. -/
@[simp, grind =]
theorem mem_popularSumset_iff {A B : Finset G} {ε : ℝ} [DecidableEq G] {x : G} :
    x ∈ popularSumset A B ε ↔ ε * (Fintype.card G : ℝ) ≤ (A.addConvolution B x : ℝ) := by
  rw [popularSumset_def, Finset.mem_filter]
  simp

/-- Bridge between `popularSumset A B ε` and `Finset.popularAdd A B ⌈ε * |G|⌉₊` for `ε > 0`. -/
theorem popularSumset_eq_popularAdd (A B : Finset G) [DecidableEq G] {ε : ℝ} (hε : 0 < ε) :
    popularSumset A B ε = A.popularAdd B ⌈ε * (Fintype.card G : ℝ)⌉₊ := by
  have hpos : 0 < ε * (Fintype.card G : ℝ) :=
    mul_pos hε (Nat.cast_pos.mpr Fintype.card_pos)
  have hceil_pos : 1 ≤ ⌈ε * (Fintype.card G : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  ext x
  rw [mem_popularSumset_iff, Finset.mem_popularAdd_of_pos hceil_pos, Nat.ceil_le]

/-- For `ε > 0`, `popularSumset A B ε` is contained in `A + B`. -/
theorem popularSumset_subset_add (A B : Finset G) [DecidableEq G] {ε : ℝ} (hε : 0 < ε) :
    popularSumset A B ε ⊆ A + B := by
  intro x hx
  rw [popularSumset_eq_popularAdd A B hε, Finset.mem_popularAdd_iff] at hx
  exact hx.1

/-- Antitonicity of `popularSumset A B ε` in `ε`. -/
theorem popularSumset_anti (A B : Finset G) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    popularSumset A B ε₂ ⊆ popularSumset A B ε₁ := by
  classical
  intro x hx
  rw [mem_popularSumset_iff] at hx ⊢
  exact (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hx

/-- Complement cardinality identity `#(univ \ popularSumset A B ε) = |G| - #(popularSumset A B ε)`.
-/
theorem card_sdiff_popularSumset (A B : Finset G) [DecidableEq G] (ε : ℝ) :
    #(Finset.univ \ popularSumset A B ε) = Fintype.card G - #(popularSumset A B ε) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

end PopularSumset

/-! ### Bohr Set Volume Lower Bound and Covering -/

section BohrVolumeAndCover

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    nlinarith
  exact abs_le_of_sq_le_sq' hsq (abs_nonneg θ) |>.2

private lemma circle_arc_grid_count (M : ℕ) (hM : 1 ≤ M) (t L : ℝ) (hL1 : L < 1) :
    ∃ S : Finset ℕ,
      (∀ j ∈ S, j < M ∧ ∃ m : ℤ, |(j : ℝ) / (M : ℝ) - (t + (m : ℝ))| ≤ L / 2) ∧
      (M : ℝ) * L - 1 ≤ (#S : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := (M : ℝ) * (t - L / 2)
  let b : ℝ := (M : ℝ) * (t + L / 2)
  let I : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
  have hba : b - a = (M : ℝ) * L := by dsimp [a, b]; ring
  have hI_card : (M : ℝ) * L - 1 < (#I : ℝ) := by
    have hceil : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
    have hfloor : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
    by_cases hle : ⌈a⌉ ≤ ⌊b⌋
    · have hc : (#I : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hc' : (#I : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by exact_mod_cast hc
      linarith
    · push Not at hle
      have hlt_int : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hle
      have hba_lt : b - a < 1 := by linarith
      have hML_lt : (M : ℝ) * L < 1 := by linarith
      have hI0 : #I = 0 := by
        rw [Finset.card_eq_zero, Finset.Icc_eq_empty_iff]
        exact not_le.mpr hle
      simp only [hI0, CharP.cast_eq_zero]
      linarith
  let f : ℤ → ℕ := fun k ↦ (k % (M : ℤ)).toNat
  have hf_inj : Set.InjOn f (I : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, I, Finset.mem_Icc] at hk₁ hk₂
    have hk₁_r : a ≤ (k₁ : ℝ) ∧ (k₁ : ℝ) ≤ b :=
      ⟨(Int.le_ceil a).trans (by exact_mod_cast hk₁.1),
       (by exact_mod_cast hk₁.2 : (k₁ : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)⟩
    have hk₂_r : a ≤ (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ b :=
      ⟨(Int.le_ceil a).trans (by exact_mod_cast hk₂.1),
       (by exact_mod_cast hk₂.2 : (k₂ : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)⟩
    have hdiff_lt : |(k₁ : ℝ) - (k₂ : ℝ)| < (M : ℝ) := by
      rw [abs_lt]
      have hML_lt : (M : ℝ) * L < (M : ℝ) := by nlinarith
      constructor <;> linarith
    have hdiff_int : |k₁ - k₂| < (M : ℤ) := by exact_mod_cast hdiff_lt
    have hm0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
    have hmod_nn₁ : 0 ≤ k₁ % (M : ℤ) := Int.emod_nonneg k₁ hm0.ne'
    have hmod_nn₂ : 0 ≤ k₂ % (M : ℤ) := Int.emod_nonneg k₂ hm0.ne'
    have hmod_eq : k₁ % (M : ℤ) = k₂ % (M : ℤ) := by
      have h1 : ((k₁ % (M : ℤ)).toNat : ℤ) = k₁ % (M : ℤ) := Int.toNat_of_nonneg hmod_nn₁
      have h2 : ((k₂ % (M : ℤ)).toNat : ℤ) = k₂ % (M : ℤ) := Int.toNat_of_nonneg hmod_nn₂
      have heq' : (k₁ % (M : ℤ)).toNat = (k₂ % (M : ℤ)).toNat := heq
      rw [← h1, ← h2, heq']
    have hdvd : (M : ℤ) ∣ k₁ - k₂ := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have habs_q : 1 ≤ |q| := Int.one_le_abs hqne
      have hge : (M : ℤ) ≤ |k₁ - k₂| := by
        rw [hq, abs_mul, abs_of_pos hm0]
        nlinarith
      omega
    subst hq0
    simp only [mul_zero, sub_eq_zero] at hq
    exact hq
  have hf_prop : ∀ k ∈ I, f k < M ∧ ∃ m : ℤ, |(f k : ℝ) / (M : ℝ) - (t + (m : ℝ))| ≤ L / 2 := by
    intro k hk
    simp only [I, Finset.mem_Icc] at hk
    have hk_r : a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b :=
      ⟨(Int.le_ceil a).trans (by exact_mod_cast hk.1),
       (by exact_mod_cast hk.2 : (k : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)⟩
    have hm0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
    have hmod_nn : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hm0.ne'
    have hmod_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hm0
    have hf_lt : f k < M := by
      have : ((f k : ℕ) : ℤ) < (M : ℤ) := by
        rw [Int.toNat_of_nonneg hmod_nn]; exact hmod_lt
      exact_mod_cast this
    refine ⟨hf_lt, -(k / (M : ℤ)), ?_⟩
    have hdiv_mod : (M : ℤ) * (k / (M : ℤ)) + (f k : ℤ) = k := by
      rw [Int.toNat_of_nonneg hmod_nn]
      exact Int.mul_ediv_add_emod k (M : ℤ)
    have hdiv_real : (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) + ((f k : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast hdiv_mod
    have h1 : (M : ℝ) * (t - L / 2) ≤ (k : ℝ) := hk_r.1
    have h2 : (k : ℝ) ≤ (M : ℝ) * (t + L / 2) := hk_r.2
    have hdiff_eq : (f k : ℝ) / (M : ℝ) - (t + ((-(k / (M : ℤ)) : ℤ) : ℝ)) =
        ((k : ℝ) - (M : ℝ) * t) / (M : ℝ) := by
      push_cast
      field_simp [hMpos.ne']
      linarith
    rw [hdiff_eq, abs_le]
    constructor
    · rw [le_div_iff₀ hMpos]; nlinarith
    · rw [div_le_iff₀ hMpos]; nlinarith
  refine ⟨I.image f, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hf_prop k hk
  · rw [Finset.card_image_of_injOn hf_inj]
    exact hI_card.le

/-- **Bohr set volume lower bound** (Inequality (5)): for any finite
character set `Γ` on a finite abelian group `G` and `0 < ε < 2 * π`,
`(ε / (2 * π)) ^ #Γ * |G| ≤ |Bohr(Γ, ε)|`. -/
theorem card_bohrFinset_ge_div_two_pi_pow (Γ : Finset (AddChar G ℂ)) {ε : ℝ}
    (hε0 : 0 < ε) (hε2pi : ε < 2 * Real.pi) :
    (ε / (2 * Real.pi)) ^ #Γ * (Fintype.card G : ℝ) ≤ #(AddChar.bohrFinset Γ ε) := by
  classical
  have h2pi : 0 < 2 * Real.pi := by positivity
  set r : ℝ := ε / (2 * Real.pi)
  have hr0 : 0 < r := div_pos hε0 h2pi
  have hr1 : r < 1 := (div_lt_one h2pi).mpr hε2pi
  let θ : AddChar G ℂ → G → ℝ := fun ψ x ↦ Complex.arg (ψ x) / (2 * Real.pi)
  have hψ_exp : ∀ (ψ : AddChar G ℂ) (x : G),
      ψ x = Complex.exp (((2 * Real.pi * θ ψ x : ℝ) : ℂ) * Complex.I) := by
    intro ψ x
    have harg : 2 * Real.pi * θ ψ x = Complex.arg (ψ x) := by
      dsimp [θ]; field_simp [h2pi.ne']
    rw [harg]
    have hnorm : (‖ψ x‖ : ℂ) = 1 := by simp [ψ.norm_apply]
    simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (ψ x)).symm
  have hgrid : ∀ M : ℕ, 1 ≤ M → 2 / (M : ℝ) < r →
      (r - 2 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ) ≤ (#(AddChar.bohrFinset Γ ε) : ℝ) := by
    intro M hM1 hMr
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    let L : ℝ := r - 1 / (M : ℝ)
    have hL1 : L < 1 := by
      have : 0 < 1 / (M : ℝ) := by positivity
      dsimp [L]; linarith
    let Grid := Γ → Fin M
    let S : Grid → Finset G := fun v ↦
      Finset.univ.filter fun x : G ↦ ∀ (ψ : AddChar G ℂ) (hψ : ψ ∈ Γ),
        ∃ m : ℤ, |((v ⟨ψ, hψ⟩).1 : ℝ) / (M : ℝ) - (θ ψ x + (m : ℝ))| ≤ L / 2
    have hS_le : ∀ v : Grid, #(S v) ≤ #(AddChar.bohrFinset Γ ε) := by
      intro v
      rcases (S v).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · have hx₀_prop := (Finset.mem_filter.mp hx₀).2
        have hmap : Set.MapsTo (fun x : G ↦ x - x₀) (S v : Set G)
            (AddChar.bohrFinset Γ ε : Set G) := by
          intro x hx
          have hx_prop := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_coe, AddChar.mem_bohrFinset_iff]
          intro ψ hψ
          obtain ⟨mx, hmx⟩ := hx_prop ψ hψ
          obtain ⟨mx₀, hmx₀⟩ := hx₀_prop ψ hψ
          have hdiff : |(θ ψ x - θ ψ x₀) - ((mx₀ - mx : ℤ) : ℝ)| ≤ L := by
            have hid : (θ ψ x - θ ψ x₀) - ((mx₀ - mx : ℤ) : ℝ) =
                (((v ⟨ψ, hψ⟩).1 : ℝ) / (M : ℝ) - (θ ψ x₀ + (mx₀ : ℝ))) -
                (((v ⟨ψ, hψ⟩).1 : ℝ) / (M : ℝ) - (θ ψ x + (mx : ℝ))) := by push_cast; ring
            rw [hid]
            exact (abs_sub _ _).trans (by linarith)
          have hangle : |2 * Real.pi * (θ ψ x - θ ψ x₀) -
              ((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi)| ≤ ε := by
            have hid : 2 * Real.pi * (θ ψ x - θ ψ x₀) - ((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi) =
                2 * Real.pi * ((θ ψ x - θ ψ x₀) - ((mx₀ - mx : ℤ) : ℝ)) := by ring
            rw [hid, abs_mul, abs_of_pos h2pi]
            have hLr : L ≤ r := by
              have : 0 ≤ 1 / (M : ℝ) := by positivity
              dsimp [L]; linarith
            calc 2 * Real.pi * |(θ ψ x - θ ψ x₀) - ((mx₀ - mx : ℤ) : ℝ)|
                ≤ 2 * Real.pi * L := mul_le_mul_of_nonneg_left hdiff h2pi.le
              _ ≤ 2 * Real.pi * r := mul_le_mul_of_nonneg_left hLr h2pi.le
              _ = ε := by dsimp [r]; field_simp [h2pi.ne']
          have hchar : ψ (x - x₀) =
              Complex.exp (((2 * Real.pi * (θ ψ x - θ ψ x₀) -
                ((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
            rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_inv, hψ_exp ψ x, hψ_exp ψ x₀,
              ← Complex.exp_neg, ← Complex.exp_add]
            have hper :
                Complex.exp (((((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
                  1 := by
              simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (mx₀ - mx)
            calc Complex.exp (((2 * Real.pi * θ ψ x : ℝ) : ℂ) * Complex.I +
                    -(((2 * Real.pi * θ ψ x₀ : ℝ) : ℂ) * Complex.I))
                = Complex.exp (((2 * Real.pi * θ ψ x : ℝ) : ℂ) * Complex.I +
                    -(((2 * Real.pi * θ ψ x₀ : ℝ) : ℂ) * Complex.I)) *
                    (Complex.exp
                      (((((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))⁻¹ := by
                  rw [hper, inv_one, mul_one]
              _ = Complex.exp (((2 * Real.pi * (θ ψ x - θ ψ x₀) -
                    ((mx₀ - mx : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
                  rw [← Complex.exp_neg, ← Complex.exp_add]
                  congr 1; push_cast; ring
          rw [hchar]
          exact (norm_exp_ofReal_mul_I_sub_one_le _).trans hangle
        exact Finset.card_le_card_of_injOn (fun x ↦ x - x₀) hmap
          (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    have hdouble :
        ∑ x : G, #{v : Grid | x ∈ S v} = ∑ v : Grid, #(S v) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hfiber_lb : ∀ x : G,
        ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ ≤ (#{v : Grid | x ∈ S v} : ℝ) := by
      intro x
      let J : Γ → Finset (Fin M) := fun ψ ↦
        Finset.univ.filter fun j : Fin M ↦
          ∃ m : ℤ, |(j.1 : ℝ) / (M : ℝ) - (θ ψ.1 x + (m : ℝ))| ≤ L / 2
      have hfilt_eq : (Finset.univ : Finset Grid).filter (fun v ↦ x ∈ S v) =
          Fintype.piFinset J := by
        ext v
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, S, J, Finset.mem_filter]
        exact ⟨fun hv ψ ↦ hv ψ.1 ψ.2, fun hv ψ hψ ↦ hv ⟨ψ, hψ⟩⟩
      rw [hfilt_eq, Fintype.card_piFinset, Nat.cast_prod]
      have hcoord : ∀ ψ : Γ, (M : ℝ) * (r - 2 / (M : ℝ)) ≤ (#(J ψ) : ℝ) := by
        intro ψ
        obtain ⟨S_arc, hS_arc_prop, hS_arc_card⟩ :=
          circle_arc_grid_count M hM1 (θ ψ.1 x) L hL1
        have hS_le_J : #S_arc ≤ #(J ψ) := by
          rw [← Finset.card_attach]
          refine Finset.card_le_card_of_injOn
            (fun j : {x // x ∈ S_arc} ↦ (⟨j.1, (hS_arc_prop j.1 j.2).1⟩ : Fin M)) ?_ ?_
          · intro j _
            simp only [Finset.mem_coe, J, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hS_arc_prop j.1 j.2).2
          · intro j₁ _ j₂ _ heq
            exact Subtype.ext (congrArg Fin.val heq)
        have hML_eq : (M : ℝ) * L - 1 = (M : ℝ) * (r - 2 / (M : ℝ)) := by
          dsimp [L]; field_simp [hMpos.ne']; ring
        have hS_le_J' : (#S_arc : ℝ) ≤ (#(J ψ) : ℝ) := by exact_mod_cast hS_le_J
        linarith
      have hnonneg : 0 ≤ (M : ℝ) * (r - 2 / (M : ℝ)) := by
        have : 0 ≤ r - 2 / (M : ℝ) := sub_nonneg.mpr hMr.le
        positivity
      calc ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ
          = ∏ _ψ : Γ, (M : ℝ) * (r - 2 / (M : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ ≤ ∏ ψ : Γ, (#(J ψ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hnonneg) (fun ψ _ ↦ hcoord ψ)
    have hsum_ineq :
        (Fintype.card G : ℝ) * ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ ≤
          (M : ℝ) ^ #Γ * (#(AddChar.bohrFinset Γ ε) : ℝ) := by
      have h1 : (Fintype.card G : ℝ) * ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ ≤
          ∑ x : G, (#{v : Grid | x ∈ S v} : ℝ) := by
        calc (Fintype.card G : ℝ) * ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ
            = ∑ _x : G, ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ x : G, (#{v : Grid | x ∈ S v} : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ hfiber_lb x
      have h2 : (∑ v : Grid, (#(S v) : ℝ)) ≤ (M : ℝ) ^ #Γ * (#(AddChar.bohrFinset Γ ε) : ℝ) := by
        calc (∑ v : Grid, (#(S v) : ℝ))
            ≤ ∑ _v : Grid, (#(AddChar.bohrFinset Γ ε) : ℝ) :=
              Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hS_le v
          _ = (Fintype.card Grid : ℝ) * (#(AddChar.bohrFinset Γ ε) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (M : ℝ) ^ #Γ * (#(AddChar.bohrFinset Γ ε) : ℝ) := by
              simp [Grid]
      have hd_real : (∑ x : G, (#{v : Grid | x ∈ S v} : ℝ)) = ∑ v : Grid, (#(S v) : ℝ) := by
        exact_mod_cast hdouble
      linarith
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ #Γ := pow_pos hMpos #Γ
    have hmul_pow : (M : ℝ) ^ #Γ * (r - 2 / (M : ℝ)) ^ #Γ =
        ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ := (mul_pow _ _ _).symm
    refine le_of_mul_le_mul_right ?_ hMpow_pos
    calc (r - 2 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ) * (M : ℝ) ^ #Γ
        = (Fintype.card G : ℝ) * ((M : ℝ) ^ #Γ * (r - 2 / (M : ℝ)) ^ #Γ) := by ring
      _ = (Fintype.card G : ℝ) * ((M : ℝ) * (r - 2 / (M : ℝ))) ^ #Γ := by rw [hmul_pow]
      _ ≤ (M : ℝ) ^ #Γ * (#(AddChar.bohrFinset Γ ε) : ℝ) := hsum_ineq
      _ = (#(AddChar.bohrFinset Γ ε) : ℝ) * (M : ℝ) ^ #Γ := by ring
  have htend_div : Tendsto (fun M : ℕ ↦ 2 / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_sub : Tendsto (fun M : ℕ ↦ r - 2 / (M : ℝ)) atTop (nhds r) := by
    simpa using tendsto_const_nhds.sub htend_div
  have htend_lhs :
      Tendsto (fun M : ℕ ↦ (r - 2 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ)) atTop
        (nhds (r ^ #Γ * (Fintype.card G : ℝ))) :=
    (htend_sub.pow #Γ).mul tendsto_const_nhds
  have hev : ∀ᶠ M : ℕ in atTop,
      (r - 2 / (M : ℝ)) ^ #Γ * (Fintype.card G : ℝ) ≤ (#(AddChar.bohrFinset Γ ε) : ℝ) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / r)
    rw [eventually_atTop]
    refine ⟨max 1 M₀, fun M hM ↦ hgrid M ((le_max_left 1 M₀).trans hM) ?_⟩
    have hM_gt : 2 / r < (M : ℝ) := hM₀.trans_le (by exact_mod_cast (le_max_right 1 M₀).trans hM)
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
    exact (div_lt_comm₀ hr0 hMpos).mp hM_gt
  exact le_of_tendsto htend_lhs hev

/-- **Bohr shift covering lemma**: if `B', B : Finset G` satisfy `0 ∈ B'` and `∀ x ∈ B', ∀ y ∈ B',
x - y ∈ B`, then there exists `S : Finset G` such that `Finset.univ = S.biUnion (fun s ↦ s +ᵥ B)`
and `#S * #B' ≤ Fintype.card G`. -/
theorem exists_bohrFinset_cover (B' B : Finset G) [DecidableEq G] (h0 : (0 : G) ∈ B')
    (hdiff : ∀ x ∈ B', ∀ y ∈ B', x - y ∈ B) :
    ∃ S : Finset G, Finset.univ = S.biUnion (fun s ↦ s +ᵥ B) ∧ #S * #B' ≤ Fintype.card G := by
  classical
  let P : Finset G → Prop := fun S ↦ (S : Set G).PairwiseDisjoint (fun s ↦ s +ᵥ B')
  have hex : ∃ S : Finset G, P S := ⟨∅, by simp [P]⟩
  have hmax : ∀ S : Finset G, P S → #S ≤ Fintype.card G := fun S _ ↦ Finset.card_le_univ S
  obtain ⟨S, hPS, hS_max⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [P]⟩⟩
  have hPS' : P S := (Finset.mem_filter.mp hPS).2
  refine ⟨S, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, Finset.mem_vadd_finset.mpr ⟨0, by simpa using hdiff 0 h0 0 h0, by simp⟩⟩
    · have hnot : ¬ P (insert x S) := by
        intro hPins
        have hlt : #S < #(insert x S) := Finset.card_lt_card (Finset.ssubset_insert hxS)
        have hle := hS_max (insert x S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPins⟩)
        omega
      simp only [P, Finset.coe_insert, Set.pairwiseDisjoint_insert] at hnot
      rw [not_and_or] at hnot
      rcases hnot with hPS_not | hnot
      · exact absurd hPS' hPS_not
      push Not at hnot
      obtain ⟨s, hsS, -, hndisj⟩ := hnot
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨y, hyx, hys⟩ := hndisj
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_vadd_finset.mp hyx
      obtain ⟨b₂, hb₂, hbeq⟩ := Finset.mem_vadd_finset.mp hys
      refine ⟨s, hsS, Finset.mem_vadd_finset.mpr ⟨b₂ - b₁, hdiff b₂ hb₂ b₁ hb₁, ?_⟩⟩
      simp only [vadd_eq_add] at hbeq ⊢
      calc s + (b₂ - b₁)
          = (s + b₂) - b₁ := (add_sub_assoc s b₂ b₁).symm
        _ = (x + b₁) - b₁ := by rw [hbeq]
        _ = x := add_sub_cancel_right x b₁
  · calc #S * #B'
        = ∑ _s ∈ S, #(B') := by simp [Finset.sum_const]
      _ = ∑ s ∈ S, #(s +ᵥ B') := Finset.sum_congr rfl fun s _ ↦ (Finset.card_vadd_finset s B').symm
      _ = #(S.biUnion (fun s ↦ s +ᵥ B')) := (Finset.card_biUnion hPS').symm
      _ ≤ Fintype.card G := Finset.card_le_univ _

end BohrVolumeAndCover

/-! ### Discrete Fourier Identities and Binomial Tail Bound -/

section FourierAndBinomial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Equation (8): `AddChar.dft f χ = ∑ x : G, f x * star (χ x)`. -/
theorem dft_eq_sum_mul_conj (f : G → ℂ) (χ : AddChar G ℂ) :
    AddChar.dft f χ = ∑ x : G, f x * star (χ x) := by
  rw [AddChar.dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm, AddChar.map_neg_eq_conj, Complex.star_def]

/-- Equation (9) (`\label{F_Par}`, Plancherel / Parseval identity):
`∑ x : G, f x * star (g x) = |G|⁻¹ * ∑ χ : AddChar G ℂ, dft f χ * star (dft g χ)`. -/
theorem sum_mul_conj_eq_inv_card_mul_sum_dft (f g : G → ℂ) :
    ∑ x : G, f x * star (g x) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, AddChar.dft f χ * star (AddChar.dft g χ) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := AddChar.sum_inner_dft_eq f g
  have hinner : ∀ u v : ℂ, ⟪u, v⟫_ℂ = star u * v := fun u v ↦ by
    rw [RCLike.inner_apply, mul_comm]; rfl
  simp_rw [hinner] at h
  have hconj := congrArg star h
  simp only [star_sum, star_mul', star_star, star_natCast] at hconj
  calc ∑ x : G, f x * star (g x)
      = ((Fintype.card G : ℂ) * ∑ x : G, f x * star (g x)) * (Fintype.card G : ℂ)⁻¹ := by
        field_simp [hcard]
    _ = (∑ χ : AddChar G ℂ, AddChar.dft f χ * star (AddChar.dft g χ)) *
          (Fintype.card G : ℂ)⁻¹ := by rw [← hconj]
    _ = (Fintype.card G : ℂ)⁻¹ *
          ∑ χ : AddChar G ℂ, AddChar.dft f χ * star (AddChar.dft g χ) := by ring

/-- Equation (10) (`\label{svertka}`, convolution $L^2$ identity):
`∑ x : G, ‖discreteConv f g x‖ ^ 2 = |G|⁻¹ * ∑ χ, ‖dft f χ‖ ^ 2 * ‖dft g χ‖ ^ 2`. -/
theorem sum_norm_discreteConv_sq (f g : G → ℂ) :
    ∑ x : G, ‖AddChar.discreteConv f g x‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ ^ 2 * ‖AddChar.dft g χ‖ ^ 2 := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := AddChar.sum_norm_dft_sq_eq (AddChar.discreteConv f g)
  have hdft : ∀ χ : AddChar G ℂ,
      ‖AddChar.dft (AddChar.discreteConv f g) χ‖ ^ 2 =
        ‖AddChar.dft f χ‖ ^ 2 * ‖AddChar.dft g χ‖ ^ 2 := fun χ ↦ by
    rw [AddChar.dft_discreteConv_apply, norm_mul, mul_pow]
  simp_rw [hdft] at h
  calc ∑ x : G, ‖AddChar.discreteConv f g x‖ ^ 2
      = ((Fintype.card G : ℝ) * ∑ x : G, ‖AddChar.discreteConv f g x‖ ^ 2) *
          (Fintype.card G : ℝ)⁻¹ := by field_simp [hcard]
    _ = (∑ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ ^ 2 * ‖AddChar.dft g χ‖ ^ 2) *
          (Fintype.card G : ℝ)⁻¹ := by rw [← h]
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ χ : AddChar G ℂ, ‖AddChar.dft f χ‖ ^ 2 * ‖AddChar.dft g χ‖ ^ 2 := by ring

/-- Equation (11) (`\label{f:inverse}`, Fourier inversion formula):
`f x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, AddChar.dft f χ * χ x`. -/
theorem fourier_inversion_sum (f : G → ℂ) (x : G) :
    f x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, AddChar.dft f χ * χ x := by
  have h := congrFun (AddChar.dftInv_dft f) x
  rw [AddChar.dftInv_apply] at h
  rw [← h]
  simp only [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _

end FourierAndBinomial

section BinomialBound

/-- Chernoff-type binomial tail bound `∑ k ≤ M, Nat.choose N k ≤ (exp 1 * N / M) ^ M` for
`1 ≤ M ≤ N`. -/
theorem sum_choose_le_exp_pow {N M : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    (∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (M : ℝ)) ^ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (M : ℝ) / (N : ℝ)
  have hx0 : 0 < x := div_pos hMpos hNpos
  have hx1 : x ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hMN)
  have hpow_le : ∀ k ∈ Finset.range (M + 1), x ^ M ≤ x ^ k := fun k hk ↦ by
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact pow_le_pow_of_le_one hx0.le hx1 hk_le
  have hsum_le : x ^ M * ∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ) ≤ Real.exp (M : ℝ) := by
    calc x ^ M * ∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ)
        = ∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ) * x ^ M := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ) * x ^ k :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hpow_le k hk) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * x ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hMN 1)) (fun _ _ _ ↦ by positivity)
      _ = (x + 1) ^ N := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (M : ℝ) := by
          congr 1; dsimp [x]; field_simp [hNpos.ne']
  have hxM_pos : 0 < x ^ M := pow_pos hx0 M
  calc ∑ k ∈ Finset.range (M + 1), (N.choose k : ℝ)
      ≤ Real.exp (M : ℝ) / x ^ M := (le_div_iff₀' hxM_pos).mpr hsum_le
    _ = ((Real.exp 1) ^ M) / x ^ M := by
        rw [← Real.exp_nat_mul, mul_one]
    _ = (Real.exp 1 / x) ^ M := (div_pow _ _ M).symm
    _ = (Real.exp 1 * (N : ℝ) / (M : ℝ)) ^ M := by
        congr 1; dsimp [x]; field_simp [hMpos.ne', hNpos.ne']

end BinomialBound

end Papers.arxiv_2012_13433

