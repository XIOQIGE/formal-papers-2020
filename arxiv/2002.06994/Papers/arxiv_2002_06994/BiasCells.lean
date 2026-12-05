module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Separating Bohr denseness
from measurable recurrence", arXiv:2002.06994 (published in Discrete Analysis, 2021:9, 20pp,
DOI: 10.19086/da.26859), https://arxiv.org/abs/2002.06994. Original paper copyright (c) 2020-2021
John T. Griesmer, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Positivity

/-!
# Hamming Balls, Bias Cells, and Rohlin-Tower Bases in $(\mathbb{Z}/p\mathbb{Z})^d$

This module formalizes Section 5 of John T. Griesmer, *Separating Bohr denseness from measurable
recurrence* (`arXiv:2002.06994`), constructing subsets of $G_p^d = (\mathbb{Z}/p\mathbb{Z})^d$
for prime $p$ that are nearly invariant under translation by Hamming balls while having mutually
disjoint diagonal translates by $\mathbf{1} = (1, \dots, 1)$.

## Main declarations

- `modHammingWeight`, `modHammingWeight_def`, `modHammingWeight_zero`,
  `modHammingWeight_le`, `modHammingWeight_neg`: Hamming weight $w(\mathbf{x})$
  on `Fin d → ZMod N`.
- `modHammingBall`, `modHammingBall_def`, `mem_modHammingBall_iff`,
  `zero_mem_modHammingBall`, `modHammingBall_mono`: Hamming balls $H_k$ around
  $\mathbf{0}$ in `Fin d → ZMod N`.
- `coordCount`, `coordCount_def`, `coordCount_le`,
  `sum_coordCount`, `coordCount_add_one`, `abs_coordCount_add_sub_le`:
  coordinate multiplicity $w(\mathbf{y}; t)$ and its shift and Hamming perturbation properties.
- `properNonemptySubsets`, `properNonemptySubsets_def`,
  `mem_properNonemptySubsets_iff`,
  `add_singleton_mem_properNonemptySubsets_iff`: the family $\mathcal{P}$ of nonempty
  proper subsets of $\mathbb{Z}/p\mathbb{Z}$.
- `biasCell`, `biasCell_def`, `mem_biasCell_iff`,
  `biasCell_add_one`, `biasCell_add_nsmul_one`,
  `biasCell_add_zsmul_one`, `disjoint_biasCell_of_ne`,
  `biasCell_subset_of_le`, `biasCell_add_modHammingBall_subset`: bias cells
  $\mathrm{Bias}(C, k, d)$ and their diagonal-shift, disjointness, monotonicity, and Hamming-ball
  stability properties.
- `eq_zero_of_add_singleton_eq`, `orbitRepSubsets`,
  `orbitRepSubsets_subset`, `eq_and_eq_of_mem_orbitRepSubsets_add`,
  `exists_mem_orbitRepSubsets_add`, `exists_mem_orbitRepSubsets_natCast_add`:
  freeness of the $\mathbb{Z}/p\mathbb{Z}$-translation action on $\mathcal{P}$ for prime $p$ and
  the orbit transversal $\mathcal{P}_0 \subseteq \mathcal{P}$.
- `assembledBias0`, `assembledBias0_def`, `mem_assembledBias0_iff`,
  `assembledBias`, `assembledBias_def`, `mem_assembledBias_iff`:
  the assembled bias sets $E_0(k, d)$ and $E(k, d)$ and their asymptotic density and partition
  properties `eventually_card_assembledBias_gt`,
  `assembledBias0_add_modHammingBall_subset`,
  `pairwiseDisjoint_assembledBias0_add_nsmul_one`,
  `biUnion_assembledBias0_add_nsmul_one_eq_assembledBias`, and
  `eventually_card_assembledBias0_gt`.
- `exists_gpTile`, `exists_gt_gpTile`: existence of high-density subsets
  $A \subseteq A_1 \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ with $A + H_k \subseteq A_1$ and
  pairwise disjoint diagonal translates $A_1 + n\mathbf{1}$ ($0 \le n < p$).

## Source correspondence

In `griesmer2021.tex` (`arXiv:2002.06994v3`, published in
*Discrete Analysis*, 2021:9, 20pp):

- §5.1 (`\label{sec:HammField}`, lines 447–459): `modHammingWeight` ($w(\mathbf{x})$),
  `modHammingBall` ($H_k$).
- Lemma 5.1 (`\label{lem:GpTile}`, lines 460–465): `exists_gpTile` and dimension-lower-bounded
  refinement `exists_gt_gpTile`.
- §5.2 (`\label{sec:BiasCells}`, lines 473–483): `coordCount` ($w(\mathbf{y}; t)$),
  `properNonemptySubsets` ($\mathcal{P}$), `biasCell` ($\mathrm{Bias}(C, k, d)$).
- Lemma 5.2 (`\label{lem:Bias}`, lines 484–493):
  - (i) `biasCell_add_one` (with `biasCell_add_nsmul_one` and
    `biasCell_add_zsmul_one`),
  - (ii) `disjoint_biasCell_of_ne`,
  - (iii) `biasCell_subset_of_le`,
  - (iv) `biasCell_add_modHammingBall_subset`.
- §5.3 (`\label{sec:Assembly}`, lines 512–531), (`\label{eqn:E0def}`), (`\label{eqn:Edef}`):
  `orbitRepSubsets` ($\mathcal{P}_0$), `assembledBias0` ($E_0(k, d)$),
  `assembledBias` ($E(k, d)$).
- Lemma 5.3 (`\label{lem:CountE}`, lines 532–535): `eventually_card_assembledBias_gt`.
- Lemma 5.4 (`\label{lem:CountBkd}`, lines 544–552):
  - (i) `assembledBias0_add_modHammingBall_subset`,
  - (ii) `pairwiseDisjoint_assembledBias0_add_nsmul_one` and
    `biUnion_assembledBias0_add_nsmul_one_eq_assembledBias`,
  - (iii) `eventually_card_assembledBias0_gt`.
-/

@[expose] public section

namespace Papers.arxiv_2002_06994

open scoped Pointwise

/-! ### Hamming weight and Hamming balls in $(\mathbb{Z}/N\mathbb{Z})^d$ -/

section Hamming

/-- The Hamming weight $w(\mathbf{x}) = |\{j \in \mathrm{Fin}\, d : x_j \ne 0\}|$ of a tuple
$\mathbf{x} \in (\mathbb{Z}/N\mathbb{Z})^d$, counting its nonzero coordinates. -/
def modHammingWeight {N d : ℕ} (x : Fin d → ZMod N) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).card

/-- Explicit `Finset.filter` formula for `modHammingWeight`. -/
theorem modHammingWeight_def {N d : ℕ} (x : Fin d → ZMod N) :
    modHammingWeight x = (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0).card :=
  rfl

@[simp, grind =]
theorem modHammingWeight_zero {N d : ℕ} : modHammingWeight (0 : Fin d → ZMod N) = 0 := by
  simp [modHammingWeight_def]

/-- The Hamming weight of any tuple in $(\mathbb{Z}/N\mathbb{Z})^d$ is at most $d$. -/
theorem modHammingWeight_le {N d : ℕ} (x : Fin d → ZMod N) : modHammingWeight x ≤ d := by
  simpa [modHammingWeight_def] using
    Finset.card_le_univ (Finset.univ.filter fun j : Fin d ↦ x j ≠ 0)

@[simp]
theorem modHammingWeight_neg {N d : ℕ} (x : Fin d → ZMod N) :
    modHammingWeight (-x) = modHammingWeight x := by
  simp [modHammingWeight_def]

/-- The Hamming ball $H_k = \{\mathbf{x} \in (\mathbb{Z}/N\mathbb{Z})^d : w(\mathbf{x}) \le k\}$
of radius $k$ around $\mathbf{0}$ in $(\mathbb{Z}/N\mathbb{Z})^d$. -/
def modHammingBall (N d k : ℕ) : Set (Fin d → ZMod N) :=
  {x | modHammingWeight x ≤ k}

/-- Set-comprehension formula for `modHammingBall`. -/
theorem modHammingBall_def (N d k : ℕ) :
    modHammingBall N d k = {x | modHammingWeight x ≤ k} :=
  rfl

@[simp, grind =]
theorem mem_modHammingBall_iff {N d k : ℕ} {x : Fin d → ZMod N} :
    x ∈ modHammingBall N d k ↔ modHammingWeight x ≤ k :=
  Iff.rfl

/-- The zero tuple belongs to every Hamming ball around $\mathbf{0}$. -/
theorem zero_mem_modHammingBall {N d k : ℕ} : (0 : Fin d → ZMod N) ∈ modHammingBall N d k := by
  simp

/-- Hamming balls in $(\mathbb{Z}/N\mathbb{Z})^d$ are monotone in the radius. -/
theorem modHammingBall_mono {N d : ℕ} {l k : ℕ} (hlk : l ≤ k) :
    modHammingBall N d l ⊆ modHammingBall N d k :=
  fun _ hx ↦ le_trans hx hlk

end Hamming

/-! ### Coordinate multiplicities and bias cells -/

section BiasCells

/-- The coordinate multiplicity $w(\mathbf{y}; t) = |\{j \in \mathrm{Fin}\, d : y_j = t\}|$ of a
residue $t \in \mathbb{Z}/N\mathbb{Z}$ in $\mathbf{y} \in (\mathbb{Z}/N\mathbb{Z})^d$. -/
def coordCount {N d : ℕ} (y : Fin d → ZMod N) (t : ZMod N) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ y j = t).card

/-- Explicit `Finset.filter` formula for `coordCount`. -/
theorem coordCount_def {N d : ℕ} (y : Fin d → ZMod N) (t : ZMod N) :
    coordCount y t = (Finset.univ.filter fun j : Fin d ↦ y j = t).card :=
  rfl

/-- Each coordinate multiplicity in $(\mathbb{Z}/N\mathbb{Z})^d$ is at most $d$. -/
theorem coordCount_le {N d : ℕ} (y : Fin d → ZMod N) (t : ZMod N) : coordCount y t ≤ d := by
  simpa [coordCount_def] using Finset.card_le_univ (Finset.univ.filter fun j : Fin d ↦ y j = t)

/-- For nonzero $N$, the coordinate multiplicities of $\mathbf{y} \in (\mathbb{Z}/N\mathbb{Z})^d$
sum over all $t \in \mathbb{Z}/N\mathbb{Z}$ to the dimension $d$. -/
theorem sum_coordCount {N d : ℕ} [NeZero N] (y : Fin d → ZMod N) :
    ∑ t : ZMod N, coordCount y t = d := by
  simp_rw [coordCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma coordCount_add_const {N d : ℕ} (x : Fin d → ZMod N) (m t : ZMod N) :
    coordCount (x + fun _ ↦ m) t = coordCount x (t - m) := by
  simp only [coordCount_def, Pi.add_apply]
  congr 1
  ext j
  simp [eq_sub_iff_add_eq]

/-- Adding $\mathbf{1} = (1, \dots, 1)$ shifts coordinate multiplicities by $-1$. -/
theorem coordCount_add_one {N d : ℕ} (x : Fin d → ZMod N) (t : ZMod N) :
    coordCount (x + 1) t = coordCount x (t - 1) :=
  coordCount_add_const x 1 t

private lemma coordCount_add_le_add_modHammingWeight {N d : ℕ} (x y : Fin d → ZMod N)
    (t : ZMod N) :
    coordCount (x + y) t ≤ coordCount x t + modHammingWeight y := by
  rw [coordCount_def, coordCount_def, modHammingWeight_def]
  calc
    (Finset.univ.filter fun j : Fin d ↦ (x + y) j = t).card
      ≤ ((Finset.univ.filter fun j : Fin d ↦ x j = t) ∪
          (Finset.univ.filter fun j : Fin d ↦ y j ≠ 0)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
          Finset.mem_union] at hj ⊢
        by_cases hy : y j = 0
        · left; simpa [hy] using hj
        · exact Or.inr hy
    _ ≤ (Finset.univ.filter fun j : Fin d ↦ x j = t).card +
          (Finset.univ.filter fun j : Fin d ↦ y j ≠ 0).card :=
        Finset.card_union_le _ _

/-- Perturbing $\mathbf{x} \in (\mathbb{Z}/N\mathbb{Z})^d$ by $\mathbf{y}$ changes any coordinate
multiplicity $w(\mathbf{x}; t)$ by at most the Hamming weight $w(\mathbf{y})$. -/
theorem abs_coordCount_add_sub_le {N d : ℕ} (x y : Fin d → ZMod N) (t : ZMod N) :
    |(coordCount (x + y) t : ℤ) - (coordCount x t : ℤ)| ≤ (modHammingWeight y : ℤ) := by
  have h₁ : coordCount (x + y) t ≤ coordCount x t + modHammingWeight y :=
    coordCount_add_le_add_modHammingWeight x y t
  have h₂ : coordCount x t ≤ coordCount (x + y) t + modHammingWeight y := by
    have h := coordCount_add_le_add_modHammingWeight (x + y) (-y) t
    simpa [add_neg_cancel_right] using h
  rw [abs_le]
  omega

/-- The collection $\mathcal{P}$ of nonempty proper subsets of $\mathbb{Z}/p\mathbb{Z}$. -/
def properNonemptySubsets (p : ℕ) : Set (Set (ZMod p)) :=
  {C | C.Nonempty ∧ C ≠ Set.univ}

/-- Set-comprehension formula for `properNonemptySubsets`. -/
theorem properNonemptySubsets_def (p : ℕ) :
    properNonemptySubsets p = {C | C.Nonempty ∧ C ≠ Set.univ} :=
  rfl

@[simp, grind =]
theorem mem_properNonemptySubsets_iff {p : ℕ} {C : Set (ZMod p)} :
    C ∈ properNonemptySubsets p ↔ C.Nonempty ∧ C ≠ Set.univ :=
  Iff.rfl

/-- Translating a subset of $\mathbb{Z}/p\mathbb{Z}$ by a singleton preserves membership in
$\mathcal{P}$. -/
theorem add_singleton_mem_properNonemptySubsets_iff {p : ℕ} {C : Set (ZMod p)} (t : ZMod p) :
    C + {t} ∈ properNonemptySubsets p ↔ C ∈ properNonemptySubsets p := by
  simp only [mem_properNonemptySubsets_iff, Set.add_singleton, Set.image_nonempty, ne_eq]
  refine and_congr_right' (not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · ext x
    simp only [Set.mem_univ, iff_true]
    have hx : x + t ∈ (· + t) '' C := by rw [h]; trivial
    rcases hx with ⟨y, hy, hyx⟩
    rwa [add_right_cancel hyx] at hy
  · ext x
    simp only [h, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x - t, sub_add_cancel x t⟩

/-- The bias cell $\mathrm{Bias}(C, k, d)$ of tuples $\mathbf{y} \in (\mathbb{Z}/p\mathbb{Z})^d$
whose coordinate multiplicity $w(\mathbf{y}; t)$ exceeds $d / p + k$ for $t \in C$ and lies
strictly below $d / p - k$ for $t \notin C$. -/
def biasCell {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) : Set (Fin d → ZMod p) :=
  {y | (∀ t ∈ C, (d : ℝ) / (p : ℝ) + (k : ℝ) < (coordCount y t : ℝ)) ∧
    (∀ t ∉ C, (coordCount y t : ℝ) < (d : ℝ) / (p : ℝ) - (k : ℝ))}

/-- Set-comprehension formula for `biasCell`. -/
theorem biasCell_def {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) :
    biasCell C k d =
      {y | (∀ t ∈ C, (d : ℝ) / (p : ℝ) + (k : ℝ) < (coordCount y t : ℝ)) ∧
        (∀ t ∉ C, (coordCount y t : ℝ) < (d : ℝ) / (p : ℝ) - (k : ℝ))} :=
  rfl

@[simp, grind =]
theorem mem_biasCell_iff {p : ℕ} {C : Set (ZMod p)} {k d : ℕ} {y : Fin d → ZMod p} :
    y ∈ biasCell C k d ↔
      (∀ t ∈ C, (d : ℝ) / (p : ℝ) + (k : ℝ) < (coordCount y t : ℝ)) ∧
        (∀ t ∉ C, (coordCount y t : ℝ) < (d : ℝ) / (p : ℝ) - (k : ℝ)) :=
  Iff.rfl

private lemma biasCell_add_const {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) (m : ZMod p) :
    biasCell C k d + {fun _ : Fin d ↦ m} = biasCell (C + {m}) k d := by
  ext y
  have hcount : ∀ t : ZMod p, coordCount y t = coordCount (y - fun _ ↦ m) (t - m) := by
    intro t
    have hy : y = (y - fun _ ↦ m) + fun _ ↦ m := (sub_add_cancel y _).symm
    conv_lhs => rw [hy]
    exact coordCount_add_const (y - fun _ ↦ m) m t
  have hmemC : ∀ t : ZMod p, t ∈ C + {m} ↔ t - m ∈ C := by
    intro t
    simp only [Set.add_singleton, Set.mem_image]
    exact ⟨by rintro ⟨s, hs, rfl⟩; simpa using hs, fun h ↦ ⟨t - m, h, sub_add_cancel t m⟩⟩
  have hmemS : y ∈ biasCell C k d + {fun _ : Fin d ↦ m} ↔ (y - fun _ ↦ m) ∈ biasCell C k d := by
    simp only [Set.add_singleton, Set.mem_image]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h ↦ ⟨y - fun _ ↦ m, h, sub_add_cancel y _⟩⟩
  rw [hmemS, mem_biasCell_iff, mem_biasCell_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hcount]
      exact h₁ (t - m) ((hmemC t).mp ht)
    · rw [hcount]
      exact h₂ (t - m) (mt (hmemC t).mpr ht)
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have h := h₁ (s + m) ((hmemC (s + m)).mpr (by simpa using hs))
      rwa [hcount (s + m), add_sub_cancel_right] at h
    · have h := h₂ (s + m) (mt (hmemC (s + m)).mp (by simpa using hs))
      rwa [hcount (s + m), add_sub_cancel_right] at h

/-- Translating $\mathrm{Bias}(C, k, d)$ by $n\mathbf{1}$ ($n \in \mathbb{Z}$) shifts the target
residue set $C$ by $n \bmod p$. -/
theorem biasCell_add_zsmul_one {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) (n : ℤ) :
    biasCell C k d + {n • (1 : Fin d → ZMod p)} = biasCell (C + {(n : ZMod p)}) k d := by
  have h1 : n • (1 : Fin d → ZMod p) = fun _ ↦ (n : ZMod p) := by
    ext j; simp
  rw [h1]
  exact biasCell_add_const C k d (n : ZMod p)

/-- Translating $\mathrm{Bias}(C, k, d)$ by $n\mathbf{1}$ ($n \in \mathbb{N}$) shifts the target
residue set $C$ by $n \bmod p$. -/
theorem biasCell_add_nsmul_one {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) (n : ℕ) :
    biasCell C k d + {n • (1 : Fin d → ZMod p)} = biasCell (C + {(n : ZMod p)}) k d := by
  have h1 : n • (1 : Fin d → ZMod p) = fun _ ↦ (n : ZMod p) := by
    ext j; simp
  rw [h1]
  exact biasCell_add_const C k d (n : ZMod p)

/-- Translating $\mathrm{Bias}(C, k, d)$ by $\mathbf{1} = (1, \dots, 1)$ yields
$\mathrm{Bias}(C + \{1\}, k, d)$. -/
theorem biasCell_add_one {p : ℕ} (C : Set (ZMod p)) (k d : ℕ) :
    biasCell C k d + {(1 : Fin d → ZMod p)} = biasCell (C + {1}) k d := by
  simpa using biasCell_add_nsmul_one C k d 1

/-- Distinct residue sets $C \ne C'$ determine disjoint bias cells $\mathrm{Bias}(C, k, d)$ and
$\mathrm{Bias}(C', k, d)$. -/
theorem disjoint_biasCell_of_ne {p : ℕ} {C C' : Set (ZMod p)} (h : C ≠ C') (k d : ℕ) :
    Disjoint (biasCell C k d) (biasCell C' k d) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  rw [mem_biasCell_iff] at hy hy'
  have hdiff : ∃ t : ZMod p, ¬ (t ∈ C ↔ t ∈ C') := by
    by_contra hall
    push Not at hall
    exact h (Set.ext hall)
  rcases hdiff with ⟨t, ht⟩
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  by_cases htC : t ∈ C
  · have htC' : t ∉ C' := fun h' ↦ ht ⟨fun _ ↦ h', fun _ ↦ htC⟩
    linarith [hy.1 t htC, hy'.2 t htC']
  · have htC' : t ∈ C' := by
      by_contra h'
      exact ht ⟨fun hc ↦ (htC hc).elim, fun hc' ↦ (h' hc').elim⟩
    linarith [hy.2 t htC, hy'.1 t htC']

/-- Bias cells are antitone in the margin parameter: for $l \le k$,
$\mathrm{Bias}(C, k, d) \subseteq \mathrm{Bias}(C, l, d)$. -/
theorem biasCell_subset_of_le {p : ℕ} (C : Set (ZMod p)) {l k : ℕ} (hlk : l ≤ k) (d : ℕ) :
    biasCell C k d ⊆ biasCell C l d := by
  intro y hy
  rw [mem_biasCell_iff] at hy ⊢
  have hlkR : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlk
  exact ⟨fun t ht ↦ by linarith [hy.1 t ht], fun t ht ↦ by linarith [hy.2 t ht]⟩

/-- Adding the Hamming ball $H_l$ ($l \le k$) to $\mathrm{Bias}(C, k, d)$ lands inside
$\mathrm{Bias}(C, k - l, d)$. -/
theorem biasCell_add_modHammingBall_subset {p : ℕ} (C : Set (ZMod p)) {l k : ℕ} (hlk : l ≤ k)
    (d : ℕ) :
    biasCell C k d + modHammingBall p d l ⊆ biasCell C (k - l) d := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [mem_biasCell_iff] at hx ⊢
  rw [mem_modHammingBall_iff] at hy
  have hsub : ((k - l : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hlk
  have hpert : ∀ t : ZMod p, |(coordCount (x + y) t : ℝ) - (coordCount x t : ℝ)| ≤ (l : ℝ) := by
    intro t
    have hZ : |(coordCount (x + y) t : ℤ) - (coordCount x t : ℤ)| ≤ (l : ℤ) :=
      le_trans (abs_coordCount_add_sub_le x y t) (Int.ofNat_le.mpr hy)
    exact_mod_cast hZ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hb := (abs_le.mp (hpert t)).1
    linarith [hx.1 t ht]
  · have hb := (abs_le.mp (hpert t)).2
    linarith [hx.2 t ht]

end BiasCells

/-! ### Orbit transversal $\mathcal{P}_0$ and assembled bias sets -/

section Assembly

/-- For prime $p$, the additive translation action $C \mapsto C + \{t\}$ of $\mathbb{Z}/p\mathbb{Z}$
on $\mathcal{P}$ is free: if $C \in \mathcal{P}$ satisfies $C + \{t\} = C$, then $t = 0$. -/
theorem eq_zero_of_add_singleton_eq {p : ℕ} [Fact p.Prime] {C : Set (ZMod p)}
    (hC : C ∈ properNonemptySubsets p) {t : ZMod p} (ht : C + {t} = C) : t = 0 := by
  by_contra ht0
  have ht_ne : t ≠ 0 := ht0
  have hiter : ∀ n : ℕ, C + {(n : ZMod p) * t} = C := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : C + {((n + 1 : ℕ) : ZMod p) * t} = (C + {(n : ZMod p) * t}) + {t} := by
        rw [add_assoc, Set.singleton_add_singleton]
        congr 2
        push_cast
        ring
      rw [hstep, ih, ht]
  rcases hC.1 with ⟨c₀, hc₀⟩
  apply hC.2
  ext x
  simp only [Set.mem_univ, iff_true]
  let u : ZMod p := (x - c₀) * t⁻¹
  have hu : (u.val : ZMod p) * t = x - c₀ := by
    rw [ZMod.natCast_zmod_val]
    exact inv_mul_cancel_right₀ ht_ne (x - c₀)
  have hx : c₀ + ((u.val : ZMod p) * t) ∈ C + {(u.val : ZMod p) * t} :=
    ⟨c₀, hc₀, (u.val : ZMod p) * t, rfl, rfl⟩
  rw [hiter u.val, hu, add_sub_cancel] at hx
  exact hx

private def transOrbit {p : ℕ} (C : Set (ZMod p)) : Set (Set (ZMod p)) :=
  {D | ∃ t : ZMod p, C + {t} = D}

private lemma transOrbit_add_singleton {p : ℕ} (C : Set (ZMod p)) (t : ZMod p) :
    transOrbit (C + {t}) = transOrbit C := by
  ext D
  simp only [transOrbit, Set.mem_ofPred]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t + s, ?_⟩
    rw [add_assoc, Set.singleton_add_singleton]
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    rw [add_assoc, Set.singleton_add_singleton, add_sub_cancel]

private noncomputable def orbitRep {p : ℕ} (C : Set (ZMod p)) : Set (ZMod p) :=
  Set.Nonempty.some (⟨C, 0, by simp⟩ : {D : Set (ZMod p) | ∃ t : ZMod p, C + {t} = D}.Nonempty)

private lemma orbitRep_mem_transOrbit {p : ℕ} (C : Set (ZMod p)) :
    orbitRep C ∈ transOrbit C :=
  Set.Nonempty.some_mem _

private lemma orbitRep_add_singleton {p : ℕ} (C : Set (ZMod p)) (t : ZMod p) :
    orbitRep (C + {t}) = orbitRep C := by
  unfold orbitRep
  congr 1
  exact transOrbit_add_singleton C t

/-- A transversal $\mathcal{P}_0 \subseteq \mathcal{P}$ selecting one representative from each
$\mathbb{Z}/p\mathbb{Z}$-translation orbit in `properNonemptySubsets p`. -/
noncomputable def orbitRepSubsets (p : ℕ) [Fact p.Prime] : Set (Set (ZMod p)) :=
  (fun C : Set (ZMod p) ↦
    Set.Nonempty.some
      (⟨C, 0, by simp⟩ : {D : Set (ZMod p) | ∃ t : ZMod p, C + {t} = D}.Nonempty)) ''
    properNonemptySubsets p

private lemma orbitRepSubsets_eq_image (p : ℕ) [Fact p.Prime] :
    orbitRepSubsets p = orbitRep '' properNonemptySubsets p :=
  rfl

/-- Every representative in $\mathcal{P}_0$ is a nonempty proper subset of
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem orbitRepSubsets_subset (p : ℕ) [Fact p.Prime] :
    orbitRepSubsets p ⊆ properNonemptySubsets p := by
  rw [orbitRepSubsets_eq_image]
  rintro _ ⟨C, hC, rfl⟩
  rcases orbitRep_mem_transOrbit C with ⟨t, ht⟩
  rw [← ht]
  exact (add_singleton_mem_properNonemptySubsets_iff t).mpr hC

private lemma orbitRep_eq_self_of_mem {p : ℕ} [Fact p.Prime] {C₀ : Set (ZMod p)}
    (hC₀ : C₀ ∈ orbitRepSubsets p) : orbitRep C₀ = C₀ := by
  rw [orbitRepSubsets_eq_image] at hC₀
  rcases hC₀ with ⟨C, _, rfl⟩
  rcases orbitRep_mem_transOrbit C with ⟨t, ht⟩
  calc
    orbitRep (orbitRep C) = orbitRep (C + {t}) := by rw [ht]
    _ = orbitRep C := orbitRep_add_singleton C t

/-- Distinct pairs $(C_0, t)$ with $C_0 \in \mathcal{P}_0$ and $t \in \mathbb{Z}/p\mathbb{Z}$ have
distinct translates $C_0 + \{t\}$. -/
theorem eq_and_eq_of_mem_orbitRepSubsets_add {p : ℕ} [Fact p.Prime] {C₀ C₁ : Set (ZMod p)}
    (hC₀ : C₀ ∈ orbitRepSubsets p) (hC₁ : C₁ ∈ orbitRepSubsets p) {t₀ t₁ : ZMod p}
    (h : C₀ + {t₀} = C₁ + {t₁}) : C₀ = C₁ ∧ t₀ = t₁ := by
  have hrep : C₀ = C₁ := by
    calc
      C₀ = orbitRep C₀ := (orbitRep_eq_self_of_mem hC₀).symm
      _ = orbitRep (C₀ + {t₀}) := (orbitRep_add_singleton C₀ t₀).symm
      _ = orbitRep (C₁ + {t₁}) := by rw [h]
      _ = orbitRep C₁ := orbitRep_add_singleton C₁ t₁
      _ = C₁ := orbitRep_eq_self_of_mem hC₁
  subst hrep
  refine ⟨rfl, ?_⟩
  have hshift : C₀ + {t₀ - t₁} = C₀ := by
    calc
      C₀ + {t₀ - t₁} = (C₀ + {t₀}) + {-t₁} := by
        rw [add_assoc, Set.singleton_add_singleton, sub_eq_add_neg]
      _ = (C₀ + {t₁}) + {-t₁} := by rw [h]
      _ = C₀ := by
        rw [add_assoc, Set.singleton_add_singleton, add_neg_cancel, Set.singleton_zero, add_zero]
  exact sub_eq_zero.mp (eq_zero_of_add_singleton_eq (orbitRepSubsets_subset p hC₀) hshift)

/-- Every nonempty proper subset $C \in \mathcal{P}$ decomposes uniquely as $C_0 + \{m\}$ with
$C_0 \in \mathcal{P}_0$ and $m \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_mem_orbitRepSubsets_add {p : ℕ} [Fact p.Prime] {C : Set (ZMod p)}
    (hC : C ∈ properNonemptySubsets p) :
    ∃! p₀ : Set (ZMod p) × ZMod p, p₀.1 ∈ orbitRepSubsets p ∧ p₀.1 + {p₀.2} = C := by
  rcases orbitRep_mem_transOrbit C with ⟨t, ht⟩
  have hmem0 : orbitRep C ∈ orbitRepSubsets p := by
    rw [orbitRepSubsets_eq_image]
    exact ⟨C, hC, rfl⟩
  refine ⟨(orbitRep C, -t), ⟨hmem0, ?_⟩, ?_⟩
  · calc
      orbitRep C + {-t} = (C + {t}) + {-t} := by rw [ht]
      _ = C := by
        rw [add_assoc, Set.singleton_add_singleton, add_neg_cancel, Set.singleton_zero, add_zero]
  · rintro ⟨C₁, m₁⟩ ⟨hC₁, hm₁⟩
    have heq := eq_and_eq_of_mem_orbitRepSubsets_add hC₁ hmem0
      (by
        calc
          C₁ + {m₁} = C := hm₁
          _ = (C + {t}) + {-t} := by
            rw [add_assoc, Set.singleton_add_singleton, add_neg_cancel, Set.singleton_zero,
              add_zero]
          _ = orbitRep C + {-t} := by rw [ht])
    exact Prod.ext heq.1 heq.2

/-- Every $C \in \mathcal{P}$ is a translate $C_0 + \{(m : \mathbb{Z}/p\mathbb{Z})\}$ for some
$C_0 \in \mathcal{P}_0$ and $0 \le m < p$. -/
theorem exists_mem_orbitRepSubsets_natCast_add {p : ℕ} [Fact p.Prime] {C : Set (ZMod p)}
    (hC : C ∈ properNonemptySubsets p) :
    ∃ C₀ ∈ orbitRepSubsets p, ∃ m < p, C = C₀ + {(m : ZMod p)} := by
  obtain ⟨⟨C₀, t⟩, ⟨hC₀, ht⟩, _⟩ := exists_mem_orbitRepSubsets_add hC
  refine ⟨C₀, hC₀, t.val, ZMod.val_lt t, ?_⟩
  rw [ZMod.natCast_zmod_val, ht]

/-- The assembled bias set $E_0(k, d) = \bigcup_{C \in \mathcal{P}_0} \mathrm{Bias}(C, k, d)$ over
the orbit transversal $\mathcal{P}_0$. -/
noncomputable def assembledBias0 (p : ℕ) [Fact p.Prime] (k d : ℕ) : Set (Fin d → ZMod p) :=
  ⋃ C ∈ orbitRepSubsets p, biasCell C k d

/-- Indexed-union formula for `assembledBias0`. -/
theorem assembledBias0_def (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    assembledBias0 p k d = ⋃ C ∈ orbitRepSubsets p, biasCell C k d :=
  rfl

@[simp, grind =]
theorem mem_assembledBias0_iff {p : ℕ} [Fact p.Prime] {k d : ℕ} {y : Fin d → ZMod p} :
    y ∈ assembledBias0 p k d ↔ ∃ C ∈ orbitRepSubsets p, y ∈ biasCell C k d := by
  simp only [assembledBias0_def, Set.mem_iUnion, exists_prop]

/-- The union $E(k, d) = \bigcup_{C \in \mathcal{P}} \mathrm{Bias}(C, k, d)$ of all bias cells over
nonempty proper subsets of $\mathbb{Z}/p\mathbb{Z}$. -/
def assembledBias (p k d : ℕ) : Set (Fin d → ZMod p) :=
  ⋃ C ∈ properNonemptySubsets p, biasCell C k d

/-- Indexed-union formula for `assembledBias`. -/
theorem assembledBias_def (p k d : ℕ) :
    assembledBias p k d = ⋃ C ∈ properNonemptySubsets p, biasCell C k d :=
  rfl

@[simp, grind =]
theorem mem_assembledBias_iff {p k d : ℕ} {y : Fin d → ZMod p} :
    y ∈ assembledBias p k d ↔ ∃ C ∈ properNonemptySubsets p, y ∈ biasCell C k d := by
  simp only [assembledBias_def, Set.mem_iUnion, exists_prop]

end Assembly

/-! ### Asymptotic cardinality of $E(k, d)$ and $E_0(k, d)$ -/

section Counting

private lemma compl_assembledBias_subset (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    (assembledBias p k d)ᶜ ⊆
      ⋃ t : ZMod p,
        {y : Fin d → ZMod p | |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)} := by
  have hp : p.Prime := Fact.out
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  intro y hy
  by_contra hbad
  simp only [Set.mem_iUnion, Set.mem_ofPred, not_exists, not_le] at hbad
  let C : Set (ZMod p) := {t : ZMod p | (d : ℝ) / (p : ℝ) + (k : ℝ) < (coordCount y t : ℝ)}
  have hyBias : y ∈ biasCell C k d := by
    rw [mem_biasCell_iff]
    refine ⟨fun t ht ↦ ht, fun t ht ↦ ?_⟩
    have ht' : ¬ ((d : ℝ) / (p : ℝ) + (k : ℝ) < (coordCount y t : ℝ)) := ht
    rcases lt_abs.mp (hbad t) with hpos | hneg
    · linarith
    · linarith
  have hsum : ∑ t : ZMod p, (coordCount y t : ℝ) = (d : ℝ) := by
    exact_mod_cast sum_coordCount y
  have hsumConst : ∑ _t : ZMod p, ((d : ℝ) / (p : ℝ)) = (d : ℝ) := by
    simp [ZMod.card, mul_div_cancel₀ _ hpR]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hne : C.Nonempty := by
    by_contra hC0
    rw [Set.not_nonempty_iff_eq_empty] at hC0
    have hlt : ∀ t ∈ (Finset.univ : Finset (ZMod p)),
        (coordCount y t : ℝ) < (d : ℝ) / (p : ℝ) := by
      intro t _
      have htC : t ∉ C := by simp [hC0]
      linarith [(mem_biasCell_iff.mp hyBias).2 t htC]
    have hstrict := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
    linarith
  have hproper : C ≠ Set.univ := by
    intro hCuniv
    have hgt : ∀ t ∈ (Finset.univ : Finset (ZMod p)),
        (d : ℝ) / (p : ℝ) < (coordCount y t : ℝ) := by
      intro t _
      have htC : t ∈ C := by simp [hCuniv]
      linarith [(mem_biasCell_iff.mp hyBias).1 t htC]
    have hstrict := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hgt
    linarith
  exact hy (mem_assembledBias_iff.mpr ⟨C, ⟨hne, hproper⟩, hyBias⟩)

private lemma coordCount_cons {N d : ℕ} (a : ZMod N) (x : Fin d → ZMod N) (t : ZMod N) :
    coordCount (Fin.cons a x) t = (if a = t then 1 else 0) + coordCount x t := by
  simp_rw [coordCount_def, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private lemma card_filter_coordCount_eq {p : ℕ} [NeZero p] (t : ZMod p) :
    ∀ d m : ℕ,
      (Finset.univ.filter fun y : Fin d → ZMod p ↦ coordCount y t = m).card =
        d.choose m * (p - 1) ^ (d - m)
  | 0, 0 => by simp [coordCount_def]
  | 0, m + 1 => by simp [coordCount_def]
  | d + 1, m => by
    have hcard_erase : ((Finset.univ : Finset (ZMod p)).erase t).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, ZMod.card]
    rw [Finset.card_filter]
    let e : ZMod p × (Fin d → ZMod p) ≃ (Fin (d + 1) → ZMod p) :=
      Fin.consEquiv fun _ ↦ ZMod p
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, coordCount_cons]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    simp only [↓reduceIte]
    have herase :
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase t,
          ∑ x : Fin d → ZMod p, (if (if a = t then 1 else 0) + coordCount x t = m then 1 else 0) =
        (p - 1) * (Finset.univ.filter fun x : Fin d → ZMod p ↦ coordCount x t = m).card := by
      rw [Finset.card_filter, ← hcard_erase]
      refine Finset.sum_const_nat fun a ha ↦ ?_
      have hat : a ≠ t := Finset.ne_of_mem_erase ha
      simp [hat]
    rw [herase, card_filter_coordCount_eq t d m]
    cases m with
    | zero =>
      have hzero : (∑ x : Fin d → ZMod p, if 1 + coordCount x t = 0 then 1 else 0) = 0 := by
        simp
      rw [hzero, zero_add, Nat.choose_zero_right, Nat.choose_zero_right, one_mul, one_mul,
        Nat.sub_zero, Nat.sub_zero, ← pow_succ']
    | succ m =>
      have hsucc :
          (∑ x : Fin d → ZMod p, if 1 + coordCount x t = m + 1 then 1 else 0) =
            (Finset.univ.filter fun x : Fin d → ZMod p ↦ coordCount x t = m).card := by
        rw [Finset.card_filter]
        congr 1
        ext x
        simp [Nat.add_comm 1]
      rw [hsucc, card_filter_coordCount_eq t d m, Nat.succ_sub_succ_eq_sub]
      by_cases hmd : m < d
      · have hsub : d - m = d - (m + 1) + 1 := by omega
        calc
          d.choose m * (p - 1) ^ (d - m) +
              (p - 1) * (d.choose (m + 1) * (p - 1) ^ (d - (m + 1)))
            = d.choose m * (p - 1) ^ (d - m) +
                d.choose (m + 1) * ((p - 1) ^ (d - (m + 1)) * (p - 1)) := by ring
          _ = d.choose m * (p - 1) ^ (d - m) + d.choose (m + 1) * (p - 1) ^ (d - m) := by
                rw [← pow_succ, ← hsub]
          _ = (d + 1).choose (m + 1) * (p - 1) ^ (d - m) := by
                rw [← add_mul, Nat.choose_succ_succ]
      · have hgt : d < m + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, zero_mul, mul_zero, add_zero]
        by_cases hmeq : m = d
        · subst hmeq; simp
        · have hgt' : d + 1 < m + 1 := by omega
          have hgt'' : d < m := by omega
          simp [Nat.choose_eq_zero_of_lt hgt', Nat.choose_eq_zero_of_lt hgt'']

private lemma card_badWindow_le (p k d : ℕ) :
    ((Finset.range (d + 1)).filter fun m : ℕ ↦
      |(m : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)).card ≤ 2 * k + 1 := by
  set M := (Finset.range (d + 1)).filter fun m : ℕ ↦
    |(m : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)
  by_cases hM : M.Nonempty
  · let a := M.min' hM
    let b := M.max' hM
    have ha : |(a : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ) := (Finset.mem_filter.mp (M.min'_mem hM)).2
    have hb : |(b : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ) := (Finset.mem_filter.mp (M.max'_mem hM)).2
    have hab_le : a ≤ b := M.min'_le b (M.max'_mem hM)
    have hdiffR : ((b - a : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab_le, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
    have hba : b ≤ a + 2 * k := by
      have hdiff : b - a ≤ 2 * k := Nat.cast_le.mp hdiffR
      omega
    have hsub : M ⊆ Finset.Icc a (a + 2 * k) := by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨M.min'_le m hm, le_trans (M.le_max' m hm) hba⟩
    calc
      M.card ≤ (Finset.Icc a (a + 2 * k)).card := Finset.card_le_card hsub
      _ = a + 2 * k + 1 - a := Nat.card_Icc a (a + 2 * k)
      _ = 2 * k + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    simp [hM]

private noncomputable def binomProb (p d m : ℕ) : ℝ :=
  (d.choose m : ℝ) * (1 / (p : ℝ)) ^ m * (1 - 1 / (p : ℝ)) ^ (d - m)

private lemma binomProb_nonneg {p : ℕ} (hp : 1 ≤ p) (d m : ℕ) : 0 ≤ binomProb p d m := by
  unfold binomProb
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have h1p : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp0]
    exact_mod_cast hp
  have hsub : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr h1p
  positivity

private lemma binomProb_mul_pow {p : ℕ} (hp : 1 ≤ p) {d m : ℕ} (hmd : m ≤ d) :
    binomProb p d m * (p : ℝ) ^ d = ((d.choose m * (p - 1) ^ (d - m) : ℕ) : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : 1 - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    field_simp
  have hpow_d : (p : ℝ) ^ d = (p : ℝ) ^ m * (p : ℝ) ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmd]
  unfold binomProb
  rw [hp1, one_div_pow, div_pow, hpow_d, Nat.cast_mul, Nat.cast_pow]
  field_simp

private lemma sum_binomProb {p : ℕ} (d : ℕ) :
    ∑ m ∈ Finset.range (d + 1), binomProb p d m = 1 := by
  calc
    ∑ m ∈ Finset.range (d + 1), binomProb p d m
      = ∑ m ∈ Finset.range (d + 1),
          (1 / (p : ℝ)) ^ m * (1 - 1 / (p : ℝ)) ^ (d - m) * (d.choose m : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        unfold binomProb
        ring
    _ = (1 / (p : ℝ) + (1 - 1 / (p : ℝ))) ^ d := (add_pow _ _ d).symm
    _ = 1 := by ring

private lemma binomProb_ratio {p : ℕ} (hp : 1 ≤ p) {d m : ℕ} (hmd : m < d) :
    (((m : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d (m + 1) =
      ((d : ℝ) - (m : ℝ)) * binomProb p d m := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hchooseNat : (m + 1) * d.choose (m + 1) = (d - m) * d.choose m := by
    simpa [mul_comm] using Nat.choose_succ_right_eq d m
  have hchooseR : ((m : ℝ) + 1) * (d.choose (m + 1) : ℝ) =
      ((d : ℝ) - (m : ℝ)) * (d.choose m : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hchooseNat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt hmd)] using h
  have hsub : d - m = d - (m + 1) + 1 := by omega
  have hpfrac : ((p : ℝ) - 1) * (1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by field_simp
  unfold binomProb
  calc
    (((m : ℝ) + 1) * ((p : ℝ) - 1)) *
        ((d.choose (m + 1) : ℝ) * (1 / (p : ℝ)) ^ (m + 1) * (1 - 1 / (p : ℝ)) ^ (d - (m + 1)))
      = (((m : ℝ) + 1) * (d.choose (m + 1) : ℝ)) * (1 / (p : ℝ)) ^ m *
          (((p : ℝ) - 1) * (1 / (p : ℝ))) * (1 - 1 / (p : ℝ)) ^ (d - (m + 1)) := by
        rw [pow_succ]
        ring
    _ = (((d : ℝ) - (m : ℝ)) * (d.choose m : ℝ)) * (1 / (p : ℝ)) ^ m *
          ((1 - 1 / (p : ℝ)) ^ (d - (m + 1)) * (1 - 1 / (p : ℝ))) := by
        rw [hchooseR, hpfrac]
        ring
    _ = ((d : ℝ) - (m : ℝ)) *
          ((d.choose m : ℝ) * (1 / (p : ℝ)) ^ m * (1 - 1 / (p : ℝ)) ^ (d - m)) := by
        rw [← pow_succ, ← hsub]
        ring

private lemma mode_le_dim {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : (d + 1) / p ≤ d := by
  rcases d with _ | d
  · exact (Nat.div_eq_of_lt hp).le
  · refine Nat.div_le_of_le_mul ?_
    calc
      d + 1 + 1 ≤ 2 * (d + 1) := by omega
      _ ≤ p * (d + 1) := Nat.mul_le_mul_right (d + 1) hp

private lemma binomProb_le_succ_of_lt_mode {p : ℕ} (hp : 2 ≤ p) {d m : ℕ}
    (hm : m < (d + 1) / p) :
    binomProb p d m ≤ binomProb p d (m + 1) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hmd : m < d := lt_of_lt_of_le hm (mode_le_dim hp d)
  have hmul : (m + 1) * p ≤ d + 1 := (Nat.le_div_iff_mul_le hp0).mp hm
  have hineqNat : (m + 1) * (p - 1) ≤ d - m := by
    have hp_split : (m + 1) * (p - 1) + (m + 1) = (m + 1) * p := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.mul_add]
    omega
  have hineqR : ((m : ℝ) + 1) * ((p : ℝ) - 1) ≤ (d : ℝ) - (m : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hineqNat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp1, Nat.cast_sub (le_of_lt hmd)] using h
  have hpos : 0 < ((m : ℝ) + 1) * ((p : ℝ) - 1) := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hm0R : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hstep : (((m : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d m ≤
      (((m : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d (m + 1) := by
    rw [binomProb_ratio hp1 hmd]
    exact mul_le_mul_of_nonneg_right hineqR (binomProb_nonneg hp1 d m)
  exact le_of_mul_le_mul_left hstep hpos

private lemma binomProb_succ_le_of_mode_le {p : ℕ} (hp : 2 ≤ p) {d m : ℕ}
    (hm : (d + 1) / p ≤ m) (hmd : m < d) :
    binomProb p d (m + 1) ≤ binomProb p d m := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hlt : d + 1 < (m + 1) * p := (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_of_le hm)
  have hineqNat : d - m ≤ (m + 1) * (p - 1) := by
    have hp_split : (m + 1) * (p - 1) + (m + 1) = (m + 1) * p := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.mul_add]
    omega
  have hineqR : (d : ℝ) - (m : ℝ) ≤ ((m : ℝ) + 1) * ((p : ℝ) - 1) := by
    have h := Nat.cast_le (α := ℝ).mpr hineqNat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hp1, Nat.cast_sub (le_of_lt hmd)] using h
  have hpos : 0 < ((m : ℝ) + 1) * ((p : ℝ) - 1) := by
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hm0R : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hstep : (((m : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d (m + 1) ≤
      (((m : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d m := by
    rw [binomProb_ratio hp1 hmd]
    exact mul_le_mul_of_nonneg_right hineqR (binomProb_nonneg hp1 d m)
  exact le_of_mul_le_mul_left hstep hpos

private lemma binomProb_le_mode {p : ℕ} (hp : 2 ≤ p) {d m : ℕ} (hmd : m ≤ d) :
    binomProb p d m ≤ binomProb p d ((d + 1) / p) := by
  by_cases hm : m ≤ (d + 1) / p
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
    rw [hr]
    have hmr_le : m + r ≤ (d + 1) / p := by omega
    clear hr hm hmd
    induction r with
    | zero => simp
    | succ r ih =>
      exact le_trans (ih (by omega)) (binomProb_le_succ_of_lt_mode hp (by omega))
  · have hm' : (d + 1) / p ≤ m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm'
    clear hm hm'
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : (d + 1) / p + r < d := by omega
      exact le_trans (binomProb_succ_le_of_mode_le hp (Nat.le_add_right _ _) hlt) (ih (by omega))

private lemma one_sub_nsmul_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ r : ℕ, 1 - (r : ℝ) * x ≤ (1 - x) ^ r
  | 0 => by simp
  | r + 1 => by
    have ih := one_sub_nsmul_le_pow hx0 hx1 r
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (r : ℝ) * x) * (1 - x) ≤ (1 - x) ^ r * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hr0 : (0 : ℝ) ≤ (r : ℝ) * (x * x) := by positivity
    have hid : (1 - (r : ℝ) * x) * (1 - x) = 1 - ((r : ℝ) + 1) * x + (r : ℝ) * (x * x) := by ring
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

private lemma mode_shift_ratio_ineq {p R d r : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hd : 4 * p * R * (R + 2) ≤ d) (hr : r < R) :
    (1 - 1 / (2 * (R : ℝ))) * ((((d + 1) / p + r : ℕ) + 1 : ℝ) * ((p : ℝ) - 1)) ≤
      (d : ℝ) - (((d + 1) / p + r : ℕ) : ℝ) := by
  set m₀ := (d + 1) / p
  have hpm₀ : p * m₀ ≤ d + 1 := Nat.mul_div_le (d + 1) p
  set m := m₀ + r
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hRZ : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  have hdZ : 4 * (p : ℤ) * (R : ℤ) * ((R : ℤ) + 2) ≤ (d : ℤ) := by exact_mod_cast hd
  have hpm₀Z : (p : ℤ) * (m₀ : ℤ) ≤ (d : ℤ) + 1 := by exact_mod_cast hpm₀
  have hmZ : (m : ℤ) + 1 ≤ (m₀ : ℤ) + (R : ℤ) := by
    change (m₀ + r : ℤ) + 1 ≤ (m₀ : ℤ) + (R : ℤ)
    omega
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  let P : ℤ := (p : ℤ) * (R : ℤ)
  have hP_def : P = (p : ℤ) * (R : ℤ) := rfl
  have hP2 : 2 ≤ P := by nlinarith
  have hpm1 : (p : ℤ) * ((m : ℤ) + 1) ≤ (d : ℤ) + 1 + P := by nlinarith
  have hpm0 : (p : ℤ) * (m : ℤ) ≤ (d : ℤ) + 1 + P := by nlinarith
  have hlhs_p : (2 * (R : ℤ) - 1) * ((p : ℤ) * ((m : ℤ) + 1)) * ((p : ℤ) - 1) ≤
      (2 * (R : ℤ) - 1) * ((d : ℤ) + 1 + P) * ((p : ℤ) - 1) := by
    have hnonneg1 : 0 ≤ 2 * (R : ℤ) - 1 := by omega
    have hnonneg2 : 0 ≤ (p : ℤ) - 1 := by omega
    have hstep := mul_le_mul_of_nonneg_left hpm1 hnonneg1
    exact mul_le_mul_of_nonneg_right hstep hnonneg2
  have hd_bound : ((p : ℤ) - 1) * (d : ℤ) ≥ 2 * P * P + 4 * P := by
    have hstep1 : ((p : ℤ) - 1) * (d : ℤ) ≥ (2 * ((p : ℤ) - 1)) * (2 * P * ((R : ℤ) + 2)) := by
      calc
        ((p : ℤ) - 1) * (d : ℤ) ≥ ((p : ℤ) - 1) * (4 * (p : ℤ) * (R : ℤ) * ((R : ℤ) + 2)) :=
          mul_le_mul_of_nonneg_left hdZ (by omega)
        _ = (2 * ((p : ℤ) - 1)) * (2 * P * ((R : ℤ) + 2)) := by rw [hP_def]; ring
    have h2p : (p : ℤ) ≤ 2 * ((p : ℤ) - 1) := by omega
    have hPR_nonneg : 0 ≤ 2 * P * ((R : ℤ) + 2) := by positivity
    have hstep2 : (p : ℤ) * (2 * P * ((R : ℤ) + 2)) ≤
        (2 * ((p : ℤ) - 1)) * (2 * P * ((R : ℤ) + 2)) :=
      mul_le_mul_of_nonneg_right h2p hPR_nonneg
    have hstep3 : (p : ℤ) * (2 * P * ((R : ℤ) + 2)) = 2 * P * P + 4 * (p : ℤ) * P := by
      rw [hP_def]; ring
    nlinarith
  have herr_bound : (1 + P) * (2 * (R : ℤ) + (2 * (R : ℤ) - 1) * ((p : ℤ) - 1)) ≤
      2 * P * P + 2 * P := by
    have hinner : 2 * (R : ℤ) + (2 * (R : ℤ) - 1) * ((p : ℤ) - 1) ≤ 2 * P := by
      have hid : 2 * (R : ℤ) + (2 * (R : ℤ) - 1) * ((p : ℤ) - 1) = 2 * P - (p : ℤ) + 1 := by
        rw [hP_def]; ring
      linarith
    have h1P : 0 ≤ 1 + P := by omega
    calc
      (1 + P) * (2 * (R : ℤ) + (2 * (R : ℤ) - 1) * ((p : ℤ) - 1))
        ≤ (1 + P) * (2 * P) := mul_le_mul_of_nonneg_left hinner h1P
      _ = 2 * P * P + 2 * P := by ring
  have hZ_p : (p : ℤ) * ((2 * (R : ℤ) - 1) * (((m : ℤ) + 1) * ((p : ℤ) - 1))) ≤
      (p : ℤ) * (2 * (R : ℤ) * ((d : ℤ) - (m : ℤ))) := by
    have hlhs_eq : (p : ℤ) * ((2 * (R : ℤ) - 1) * (((m : ℤ) + 1) * ((p : ℤ) - 1))) =
        (2 * (R : ℤ) - 1) * ((p : ℤ) * ((m : ℤ) + 1)) * ((p : ℤ) - 1) := by ring
    have hrhs_lb : (2 * (R : ℤ) - 1) * ((d : ℤ) + 1 + P) * ((p : ℤ) - 1) ≤
        (p : ℤ) * (2 * (R : ℤ) * ((d : ℤ) - (m : ℤ))) := by
      have hrhs_p : 2 * (R : ℤ) * ((p : ℤ) * (d : ℤ) - ((d : ℤ) + 1 + P)) ≤
          (p : ℤ) * (2 * (R : ℤ) * ((d : ℤ) - (m : ℤ))) := by nlinarith
      have hdiff_id : 2 * (R : ℤ) * ((p : ℤ) * (d : ℤ) - ((d : ℤ) + 1 + P)) -
          (2 * (R : ℤ) - 1) * ((d : ℤ) + 1 + P) * ((p : ℤ) - 1) =
          ((p : ℤ) - 1) * (d : ℤ) -
            (1 + P) * (2 * (R : ℤ) + (2 * (R : ℤ) - 1) * ((p : ℤ) - 1)) := by ring
      linarith
    linarith
  have hZ : (2 * (R : ℤ) - 1) * (((m : ℤ) + 1) * ((p : ℤ) - 1)) ≤
      2 * (R : ℤ) * ((d : ℤ) - (m : ℤ)) :=
    le_of_mul_le_mul_left hZ_p (by omega)
  have hR_ineq : (2 * (R : ℝ) - 1) * (((m : ℝ) + 1) * ((p : ℝ) - 1)) ≤
      2 * (R : ℝ) * ((d : ℝ) - (m : ℝ)) := by exact_mod_cast hZ
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  rw [show (1 : ℝ) - 1 / (2 * (R : ℝ)) = (2 * (R : ℝ) - 1) / (2 * (R : ℝ)) by field_simp]
  rw [div_mul_eq_mul_div, div_le_iff₀ h2R_pos]
  linarith

private lemma binomProb_mode_le {p R : ℕ} (hp : 2 ≤ p) (hR : 1 ≤ R) {d : ℕ}
    (hd : 4 * p * R * (R + 2) ≤ d) :
    binomProb p d ((d + 1) / p) ≤ 2 / (R : ℝ) := by
  set m₀ := (d + 1) / p
  have hp1 : 1 ≤ p := by omega
  have hm₀R : m₀ + R ≤ d := by
    have hdiv2 : (d + 1) / p ≤ (d + 1) / 2 := Nat.div_le_div_left hp (by omega)
    have hdR : 2 * R + 1 ≤ d := by
      have hpR : 2 * R ≤ p * R := Nat.mul_le_mul_right R hp
      nlinarith
    omega
  let c : ℝ := 1 - 1 / (2 * (R : ℝ))
  have hc_nonneg : 0 ≤ c := by
    change 0 ≤ 1 - 1 / (2 * (R : ℝ))
    have h2R : (1 : ℝ) ≤ 2 * (R : ℝ) := by
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    have hdiv : 1 / (2 * (R : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h2R
    linarith
  have hstep : ∀ r < R, c * binomProb p d (m₀ + r) ≤ binomProb p d (m₀ + r + 1) := by
    intro r hr
    have hmr_lt : m₀ + r < d := by omega
    have hrat := binomProb_ratio hp1 hmr_lt
    have hineq := mode_shift_ratio_ineq hp hR hd hr
    have hpos : 0 < (((m₀ + r : ℕ) : ℝ) + 1) * ((p : ℝ) - 1) := by
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hm_nn : (0 : ℝ) ≤ ((m₀ + r : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul : ((((m₀ + r : ℕ) : ℝ) + 1) * ((p : ℝ) - 1)) * (c * binomProb p d (m₀ + r)) ≤
        ((((m₀ + r : ℕ) : ℝ) + 1) * ((p : ℝ) - 1)) * binomProb p d (m₀ + r + 1) := by
      rw [hrat]
      calc
        ((((m₀ + r : ℕ) : ℝ) + 1) * ((p : ℝ) - 1)) * (c * binomProb p d (m₀ + r))
          = (c * ((((m₀ + r : ℕ) : ℝ) + 1) * ((p : ℝ) - 1))) * binomProb p d (m₀ + r) := by ring
        _ ≤ ((d : ℝ) - ((m₀ + r : ℕ) : ℝ)) * binomProb p d (m₀ + r) :=
          mul_le_mul_of_nonneg_right hineq (binomProb_nonneg hp1 d (m₀ + r))
    exact le_of_mul_le_mul_left hmul hpos
  have hpow : ∀ r ≤ R, c ^ r * binomProb p d m₀ ≤ binomProb p d (m₀ + r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        c ^ (r + 1) * binomProb p d m₀ = c * (c ^ r * binomProb p d m₀) := by rw [pow_succ']; ring
        _ ≤ c * binomProb p d (m₀ + r) := mul_le_mul_of_nonneg_left (ih (by omega)) hc_nonneg
        _ ≤ binomProb p d (m₀ + (r + 1)) := by
          rw [← Nat.add_assoc]
          exact hstep r (by omega)
  have hhalf : ∀ r ∈ Finset.range R, (1 / 2 : ℝ) * binomProb p d m₀ ≤ binomProb p d (m₀ + r) := by
    intro r hr
    have hrlt : r < R := Finset.mem_range.mp hr
    have hx0 : 0 ≤ 1 / (2 * (R : ℝ)) := by positivity
    have hx1 : 1 / (2 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    have hbern := one_sub_nsmul_le_pow hx0 hx1 r
    have hcr : (1 / 2 : ℝ) ≤ c ^ r := by
      have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt hrlt)
      have hR0 : (R : ℝ) ≠ 0 := by positivity
      have hlin : (1 / 2 : ℝ) ≤ 1 - (r : ℝ) * (1 / (2 * (R : ℝ))) := by
        have h1 : (r : ℝ) * (1 / (2 * (R : ℝ))) ≤ (R : ℝ) * (1 / (2 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hrR hx0
        have h2 : (R : ℝ) * (1 / (2 * (R : ℝ))) = 1 / 2 := by field_simp
        linarith
      exact le_trans hlin hbern
    exact le_trans
      (mul_le_mul_of_nonneg_right hcr (binomProb_nonneg hp1 d m₀))
      (hpow r (le_of_lt hrlt))
  have himg_sub : (Finset.range R).image (fun r ↦ m₀ + r) ⊆ Finset.range (d + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr ⊢
    omega
  have hinj : Function.Injective (fun r : ℕ ↦ m₀ + r) := add_right_injective m₀
  have hsum_le : (R : ℝ) * ((1 / 2 : ℝ) * binomProb p d m₀) ≤ 1 := by
    calc
      (R : ℝ) * ((1 / 2 : ℝ) * binomProb p d m₀)
        = ∑ _r ∈ Finset.range R, (1 / 2 : ℝ) * binomProb p d m₀ := by simp
      _ ≤ ∑ r ∈ Finset.range R, binomProb p d (m₀ + r) := Finset.sum_le_sum hhalf
      _ = ∑ m ∈ (Finset.range R).image (fun r ↦ m₀ + r), binomProb p d m := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑ m ∈ Finset.range (d + 1), binomProb p d m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m _ _ ↦ binomProb_nonneg hp1 d m
      _ = 1 := sum_binomProb d
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  rw [ le_div_iff₀ hR_pos]
  linarith

private lemma ncard_badCoord_le {p : ℕ} [Fact p.Prime] (k d : ℕ) (t : ZMod p) :
    ({y : Fin d → ZMod p | |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}.ncard : ℝ) ≤
      (2 * (k : ℝ) + 1) * binomProb p d ((d + 1) / p) * (p : ℝ) ^ d := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  set M := (Finset.range (d + 1)).filter fun m : ℕ ↦
    |(m : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)
  let B : Finset (Fin d → ZMod p) :=
    Finset.univ.filter fun y : Fin d → ZMod p ↦
      |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)
  have hncard :
      {y : Fin d → ZMod p | |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}.ncard =
        B.card := by
    rw [← Set.ncard_coe_finset B]
    congr 1
    ext y
    simp [B]
  have hB_sub : B ⊆ M.biUnion (fun m ↦ Finset.univ.filter fun y : Fin d → ZMod p ↦
      coordCount y t = m) := by
    intro y hy
    rw [Finset.mem_biUnion]
    refine ⟨coordCount y t, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (coordCount_le y t), (Finset.mem_filter.mp hy).2⟩
    · simp
  have hB_card_nat : B.card ≤ ∑ m ∈ M, d.choose m * (p - 1) ^ (d - m) := by
    calc
      B.card ≤ (M.biUnion fun m ↦ Finset.univ.filter fun y : Fin d → ZMod p ↦
          coordCount y t = m).card := Finset.card_le_card hB_sub
      _ ≤ ∑ m ∈ M, (Finset.univ.filter fun y : Fin d → ZMod p ↦ coordCount y t = m).card :=
          Finset.card_biUnion_le
      _ = ∑ m ∈ M, d.choose m * (p - 1) ^ (d - m) := by
          refine Finset.sum_congr rfl fun m _ ↦ card_filter_coordCount_eq t d m
  have hB_card_R : (B.card : ℝ) ≤
      ∑ m ∈ M, ((d.choose m * (p - 1) ^ (d - m) : ℕ) : ℝ) := by exact_mod_cast hB_card_nat
  rw [hncard]
  calc
    (B.card : ℝ)
      ≤ ∑ m ∈ M, ((d.choose m * (p - 1) ^ (d - m) : ℕ) : ℝ) := hB_card_R
    _ = ∑ m ∈ M, binomProb p d m * (p : ℝ) ^ d := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        exact (binomProb_mul_pow hp1 hmd).symm
    _ ≤ ∑ _m ∈ M, binomProb p d ((d + 1) / p) * (p : ℝ) ^ d := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        exact mul_le_mul_of_nonneg_right (binomProb_le_mode hp2 hmd) (by positivity)
    _ = (M.card : ℝ) * binomProb p d ((d + 1) / p) * (p : ℝ) ^ d := by
        simp [mul_assoc]
    _ ≤ (2 * (k : ℝ) + 1) * binomProb p d ((d + 1) / p) * (p : ℝ) ^ d := by
        have hMcard : (M.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by
          exact_mod_cast card_badWindow_le p k d
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMcard (binomProb_nonneg hp1 d ((d + 1) / p)))
          (by positivity)

/-- For fixed prime $p$, margin $k \in \mathbb{N}$, and $\varepsilon > 0$, the union $E(k, d)$ of
all bias cells in $(\mathbb{Z}/p\mathbb{Z})^d$ eventually has cardinality strictly greater than
$(1 - \varepsilon)\, |(\mathbb{Z}/p\mathbb{Z})^d|$ as $d \to \infty$. -/
theorem eventually_card_assembledBias_gt (p : ℕ) [Fact p.Prime] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) * (Fintype.card (Fin d → ZMod p) : ℝ) < ((assembledBias p k d).ncard : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt ((p : ℝ) * (2 * (k : ℝ) + 1) * 2 / ε)
  let R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_gt : (p : ℝ) * (2 * (k : ℝ) + 1) * 2 / ε < (R : ℝ) :=
    lt_of_lt_of_le hR₀ (Nat.cast_le.mpr (le_max_left R₀ 1))
  have hsmall : (p : ℝ) * (2 * (k : ℝ) + 1) * (2 / (R : ℝ)) < ε := by
    have hmul := (div_lt_iff₀ hε).mp hR_gt
    rw [mul_div_assoc', div_lt_iff₀ hR_pos]
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨4 * p * R * (R + 2), fun d hd ↦ ?_⟩
  have hcard_univ : (Fintype.card (Fin d → ZMod p) : ℝ) = (p : ℝ) ^ d := by
    simp [ZMod.card]
  have hcompl_nat :
      (assembledBias p k d)ᶜ.ncard ≤
        ∑ t : ZMod p,
          {y : Fin d → ZMod p | |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}.ncard := by
    calc
      (assembledBias p k d)ᶜ.ncard
        ≤ (⋃ t : ZMod p,
            {y : Fin d → ZMod p |
              |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}).ncard :=
          Set.ncard_le_ncard (compl_assembledBias_subset p k d) (Set.toFinite _)
      _ ≤ ∑ t : ZMod p,
            {y : Fin d → ZMod p |
              |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}.ncard :=
          Set.ncard_iUnion_le_of_fintype _
  have hcompl_R : ((assembledBias p k d)ᶜ.ncard : ℝ) <
      ε * (Fintype.card (Fin d → ZMod p) : ℝ) := by
    have hmode := binomProb_mode_le hp2 hR1 hd
    calc
      ((assembledBias p k d)ᶜ.ncard : ℝ)
        ≤ ∑ t : ZMod p,
            ({y : Fin d → ZMod p |
              |(coordCount y t : ℝ) - (d : ℝ) / (p : ℝ)| ≤ (k : ℝ)}.ncard : ℝ) := by
            exact_mod_cast hcompl_nat
      _ ≤ ∑ _t : ZMod p, (2 * (k : ℝ) + 1) * binomProb p d ((d + 1) / p) * (p : ℝ) ^ d :=
            Finset.sum_le_sum fun t _ ↦ ncard_badCoord_le k d t
      _ = (p : ℝ) * ((2 * (k : ℝ) + 1) * binomProb p d ((d + 1) / p) * (p : ℝ) ^ d) := by
            simp [ZMod.card]
      _ ≤ ((p : ℝ) * (2 * (k : ℝ) + 1) * (2 / (R : ℝ))) * (p : ℝ) ^ d := by
            have h1 : binomProb p d ((d + 1) / p) ≤ 2 / (R : ℝ) := hmode
            have hcoeff : 0 ≤ (p : ℝ) * (2 * (k : ℝ) + 1) := by positivity
            have hpow_nn : (0 : ℝ) ≤ (p : ℝ) ^ d := by positivity
            have hmul1 := mul_le_mul_of_nonneg_left h1 hcoeff
            have hmul2 := mul_le_mul_of_nonneg_right hmul1 hpow_nn
            linarith
      _ < ε * (p : ℝ) ^ d := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = ε * (Fintype.card (Fin d → ZMod p) : ℝ) := by rw [hcard_univ]
  have hpart : (assembledBias p k d).ncard + (assembledBias p k d)ᶜ.ncard =
      Fintype.card (Fin d → ZMod p) := by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_add_ncard_compl (assembledBias p k d)
  have hpartR : ((assembledBias p k d).ncard : ℝ) + ((assembledBias p k d)ᶜ.ncard : ℝ) =
      (Fintype.card (Fin d → ZMod p) : ℝ) := by exact_mod_cast hpart
  linarith

/-- Adding the Hamming ball $H_l$ ($l \le k$) to $E_0(k, d)$ lands inside $E_0(k - l, d)$. -/
theorem assembledBias0_add_modHammingBall_subset (p : ℕ) [Fact p.Prime] {l k : ℕ} (hlk : l ≤ k)
    (d : ℕ) :
    assembledBias0 p k d + modHammingBall p d l ⊆ assembledBias0 p (k - l) d := by
  rw [assembledBias0_def, assembledBias0_def, Set.iUnion₂_add]
  exact Set.iUnion₂_mono fun C _ ↦ biasCell_add_modHammingBall_subset C hlk d

/-- For prime $p$, the diagonal translates $E_0(k, d) + n\mathbf{1}$ for $0 \le n < p$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_assembledBias0_add_nsmul_one (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    Set.PairwiseDisjoint (Set.Ico 0 p)
      (fun n : ℕ ↦ assembledBias0 p k d + {n • (1 : Fin d → ZMod p)}) := by
  intro m hm n hn hmn
  change Disjoint _ _
  simp only [assembledBias0_def, Set.iUnion₂_add, biasCell_add_nsmul_one]
  rw [Set.disjoint_iUnion₂_left]
  intro C₀ hC₀
  rw [Set.disjoint_iUnion₂_right]
  intro C₁ hC₁
  refine disjoint_biasCell_of_ne ?_ k d
  intro heq
  have hpair := eq_and_eq_of_mem_orbitRepSubsets_add hC₀ hC₁ heq
  have hm_lt : m < p := hm.2
  have hn_lt : n < p := hn.2
  have hval : m = n := by
    have hv := congr_arg ZMod.val hpair.2
    rwa [ZMod.val_natCast_of_lt hm_lt, ZMod.val_natCast_of_lt hn_lt] at hv
  exact hmn hval

/-- For prime $p$, the diagonal translates $E_0(k, d) + n\mathbf{1}$ ($0 \le n < p$) cover
$E(k, d)$. -/
theorem biUnion_assembledBias0_add_nsmul_one_eq_assembledBias (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    (⋃ n ∈ Set.Ico 0 p, (assembledBias0 p k d + {n • (1 : Fin d → ZMod p)})) =
      assembledBias p k d := by
  apply Set.Subset.antisymm
  · rw [Set.iUnion₂_subset_iff]
    intro n _
    rw [assembledBias0_def, Set.iUnion₂_add, Set.iUnion₂_subset_iff]
    intro C₀ hC₀
    rw [biasCell_add_nsmul_one]
    have hmem : C₀ + {(n : ZMod p)} ∈ properNonemptySubsets p :=
      (add_singleton_mem_properNonemptySubsets_iff (n : ZMod p)).mpr (orbitRepSubsets_subset p hC₀)
    intro y hy
    exact mem_assembledBias_iff.mpr ⟨C₀ + {(n : ZMod p)}, hmem, hy⟩
  · rw [assembledBias_def, Set.iUnion₂_subset_iff]
    intro C hC
    obtain ⟨C₀, hC₀, m, hmp, rfl⟩ := exists_mem_orbitRepSubsets_natCast_add hC
    intro y hy
    rw [Set.mem_iUnion₂]
    refine ⟨m, ⟨Nat.zero_le m, hmp⟩, ?_⟩
    rw [assembledBias0_def, Set.iUnion₂_add, Set.mem_iUnion₂]
    refine ⟨C₀, hC₀, ?_⟩
    rwa [biasCell_add_nsmul_one]

private lemma mul_ncard_assembledBias0_eq (p : ℕ) [Fact p.Prime] (k d : ℕ) :
    p * (assembledBias0 p k d).ncard = (assembledBias p k d).ncard := by
  have hIco : (Finset.range p : Set ℕ) = Set.Ico 0 p := by
    ext n
    simp
  rw [← biUnion_assembledBias0_add_nsmul_one_eq_assembledBias p k d, ← hIco]
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ)
      (fun n : ℕ ↦ assembledBias0 p k d + {n • (1 : Fin d → ZMod p)}) := by
    rw [hIco]
    exact pairwiseDisjoint_assembledBias0_add_nsmul_one p k d
  rw [(Finset.finite_toSet (Finset.range p)).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
    finsum_mem_coe_finset]
  have hcard_shift : ∀ n : ℕ,
      (assembledBias0 p k d + {n • (1 : Fin d → ZMod p)}).ncard =
        (assembledBias0 p k d).ncard := by
    intro n
    rw [Set.add_singleton]
    exact Set.ncard_image_of_injective _ (add_left_injective _)
  simp_rw [hcard_shift]
  simp

/-- For fixed prime $p$, margin $k \in \mathbb{N}$, and $\varepsilon > 0$, the transversal bias
union $E_0(k, d)$ eventually has cardinality strictly greater than
$\frac{1 - \varepsilon}{p}\, |(\mathbb{Z}/p\mathbb{Z})^d|$ as $d \to \infty$. -/
theorem eventually_card_assembledBias0_gt (p : ℕ) [Fact p.Prime] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (1 - ε) / (p : ℝ) * (Fintype.card (Fin d → ZMod p) : ℝ) <
        ((assembledBias0 p k d).ncard : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  filter_upwards [eventually_card_assembledBias_gt p k hε] with d hd
  have hmul : (p : ℝ) * ((assembledBias0 p k d).ncard : ℝ) =
      ((assembledBias p k d).ncard : ℝ) := by
    exact_mod_cast mul_ncard_assembledBias0_eq p k d
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp_pos]
  linarith

/-- For any prime $p$, radius $k \in \mathbb{N}$, and $\varepsilon > 0$, there exist a dimension
$d > k$ and subsets $A \subseteq A_1 \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ such that
$|A| > \frac{1 - \varepsilon}{p}\, |(\mathbb{Z}/p\mathbb{Z})^d|$, $A + H_k \subseteq A_1$, and the
diagonal translates $A_1 + n\mathbf{1}$ ($0 \le n < p$) are pairwise disjoint. -/
theorem exists_gt_gpTile (p : ℕ) [Fact p.Prime] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (A A₁ : Set (Fin d → ZMod p)),
      k < d ∧
      (1 - ε) / (p : ℝ) * (Fintype.card (Fin d → ZMod p) : ℝ) < (A.ncard : ℝ) ∧
      A ⊆ A₁ ∧
      A + modHammingBall p d k ⊆ A₁ ∧
      Set.PairwiseDisjoint (Set.Ico 0 p) (fun n : ℕ ↦ A₁ + {n • (1 : Fin d → ZMod p)}) := by
  obtain ⟨d, hkd, hcard⟩ :=
    ((Filter.eventually_gt_atTop k).and (eventually_card_assembledBias0_gt p (k + 1) hε)).exists
  have hle : k ≤ k + 1 := Nat.le_succ k
  have hadd : assembledBias0 p (k + 1) d + modHammingBall p d k ⊆ assembledBias0 p 1 d := by
    simpa [Nat.add_sub_cancel_left] using assembledBias0_add_modHammingBall_subset p hle d
  refine ⟨d, assembledBias0 p (k + 1) d, assembledBias0 p 1 d, hkd, hcard, ?_, hadd, ?_⟩
  · intro x hx
    exact hadd ⟨x, hx, 0, zero_mem_modHammingBall, add_zero x⟩
  · exact pairwiseDisjoint_assembledBias0_add_nsmul_one p 1 d

/-- For any prime $p$, radius $k \in \mathbb{N}$, and $\varepsilon > 0$, there exist a dimension
$d \in \mathbb{N}$ and subsets $A \subseteq A_1 \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ such that
$|A| > \frac{1 - \varepsilon}{p}\, |(\mathbb{Z}/p\mathbb{Z})^d|$, $A + H_k \subseteq A_1$, and the
diagonal translates $A_1 + n\mathbf{1}$ ($0 \le n < p$) are pairwise disjoint. -/
theorem exists_gpTile (p : ℕ) [Fact p.Prime] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (A A₁ : Set (Fin d → ZMod p)),
      (1 - ε) / (p : ℝ) * (Fintype.card (Fin d → ZMod p) : ℝ) < (A.ncard : ℝ) ∧
      A ⊆ A₁ ∧
      A + modHammingBall p d k ⊆ A₁ ∧
      Set.PairwiseDisjoint (Set.Ico 0 p) (fun n : ℕ ↦ A₁ + {n • (1 : Fin d → ZMod p)}) := by
  obtain ⟨d, A, A₁, _, hrest⟩ := exists_gt_gpTile p k hε
  exact ⟨d, A, A₁, hrest⟩

end Counting

end Papers.arxiv_2002_06994
