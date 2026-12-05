module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Three-Dimensional Cube Construction and Freiman Projection on `ℤ`

This module formalizes Gowers's explicit signed indicator on the three-dimensional grid
$\{1, 2, 3, 4\}^3 \subset \mathbb{Z}^3$ and its transfer to $\{1, \dots, 300\} \subset \mathbb{Z}$
via the Freiman $2$-isomorphism $\phi(a, b, c) = a + 8b + 64c$, from W. T. Gowers, *A uniform set
with fewer than expected arithmetic progressions of length 4* (`arXiv:2004.07598v2`):

1. **Grid and signed indicator on $\mathbb{Z}^3$**:
   `gowersCube` ($\{1, 2, 3, 4\}^3$, cardinality $64$), `gowersStepCube`
   ($\{-1, 0, 1\}^3$, cardinality $27$), the $16$ negative triples `gowersNegTriples`, and the
   grid sign function `gowersGridSign` ($g : \mathbb{Z}^3 \to \{-1, 0, 1\}$), together with
   its exact $4$-AP sum
   $\sum_{x, d \in \mathbb{Z}^3} g(x) g(x+d) g(x+2d) g(x+3d) = -72$
   (`sum_ap4_gowersGridSign_eq`, `finsum_ap4_gowersGridSign_eq`).
2. **Freiman $2$-isomorphism and signed indicator on $\mathbb{Z}$**:
   `gowersFreimanProj` ($\phi(a, b, c) = a + 8b + 64c$) is injective on `gowersCube`,
   maps `gowersCube` into $\{1, \dots, 300\}$ (in fact $\{73, \dots, 292\}$), and satisfies
   $\phi(x) - \phi(y) = \phi(z) - \phi(w) \iff x - y = z - w$ for $x, y, z, w \in \{1, 2, 3, 4\}^3$
   (`gowersFreimanProj_isFreiman2Iso`). Pushing `gowersGridSign` forward along $\phi$ yields
   `gowersIntSign` ($f : \mathbb{Z} \to \{-1, 0, 1\}$ supported on $64$ points inside
   $\{1, \dots, 300\}$) with exact $4$-AP sum $-72$ (`sum_ap4_gowersIntSign_eq`,
   `finsum_ap4_gowersIntSign_eq`), establishing the existence of a $\{-1, 0, 1\}$-valued
   function supported on $\{1, \dots, 300\}$ with negative $4$-AP count
   (`lemma1_exists_int_sign_ap4_neg`).

## Main declarations

* `gowersCube`, `gowersStepCube`, `gowersNegTriples`, `gowersGridSign`:
  the $\{1, 2, 3, 4\}^3$ grid, step cube $\{-1, 0, 1\}^3$, $16$ negative triples, and
  $\{-1, 0, 1\}$-valued sign function $g$ on $\mathbb{Z}^3$.
* `sum_ap4_gowersGridSign_eq`, `finsum_ap4_gowersGridSign_eq`:
  exact evaluation of the three-dimensional $4$-AP sum of `gowersGridSign` as $-72$.
* `gowersFreimanProj`, `gowersFreimanProj_injOn`, `gowersFreimanProj_isFreiman2Iso`:
  the projection $\phi(a, b, c) = a + 8b + 64c$ and its Freiman $2$-isomorphism property on
  `gowersCube`.
* `gowersIntSign`, `sum_ap4_gowersIntSign_eq`, `finsum_ap4_gowersIntSign_eq`:
  the projected integer sign function $f$ supported inside $\{1, \dots, 300\}$ and its exact $4$-AP
  sum $-72$.
* `lemma1_exists_int_sign_ap4_neg`:
  existence of $f : \mathbb{Z} \to \{-1, 0, 1\}$ vanishing outside $\{1, \dots, 300\}$ with
  $\sum_{x, d \in \mathbb{Z}} f(x) f(x+d) f(x+2d) f(x+3d) < 0$.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, Lemma 1, lines 175–188 (the $\{1, 2, 3, 4\}^3$ grid, $16$ triples, and $g$):
    `gowersCube`, `gowersNegTriples`, `gowersGridSign`.
  - Section 2, Lemma 1, lines 190–202 (three-dimensional $4$-AP sum equals $-72$):
    `sum_ap4_gowersGridSign_eq`, `finsum_ap4_gowersGridSign_eq`.
  - Section 2, Lemma 1, lines 204–219 (Freiman isomorphism $\phi(a, b, c) = a + 8b + 64c$):
    `gowersFreimanProj`, `gowersFreimanProj_mem_Icc`, `gowersFreimanProj_injOn`,
    `gowersFreimanProj_isFreiman2Iso`.
  - Section 2, Lemma 1, lines 171–174 and 219–223 (projected sign function $f$, exact $4$-AP sum
    $-72$, and existence of $f$ with negative $4$-AP sum):
    `gowersIntSign`, `sum_ap4_gowersIntSign_eq`, `finsum_ap4_gowersIntSign_eq`,
    `lemma1_exists_int_sign_ap4_neg`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2004_07598

/-! ### Three-Dimensional Grid and Sign Function -/

section GridSign

/-- The three-dimensional integer cube $\{1, 2, 3, 4\}^3 \subset \mathbb{Z}^3$ of cardinality
$64$. -/
def gowersCube : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc 1 4 ×ˢ (Finset.Icc 1 4 ×ˢ Finset.Icc 1 4)

/-- Definitional formula for `gowersCube`. -/
theorem gowersCube_def :
    gowersCube = Finset.Icc (1 : ℤ) 4 ×ˢ (Finset.Icc (1 : ℤ) 4 ×ˢ Finset.Icc (1 : ℤ) 4) := by
  rfl

@[simp, grind =]
theorem mem_gowersCube_iff (p : ℤ × ℤ × ℤ) :
    p ∈ gowersCube ↔ 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ 4 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 4 := by
  rw [gowersCube_def, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_Icc]
  tauto

@[simp, grind =]
theorem card_gowersCube : gowersCube.card = 64 := by
  rw [gowersCube_def, Finset.card_product, Finset.card_product]
  decide

/-- The three-dimensional step cube $\{-1, 0, 1\}^3 \subset \mathbb{Z}^3$ of cardinality $27$,
containing all common differences $d$ of $4$-term arithmetic progressions inside
`gowersCube`. -/
def gowersStepCube : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-1) 1 ×ˢ (Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1)

/-- Definitional formula for `gowersStepCube`. -/
theorem gowersStepCube_def :
    gowersStepCube =
      Finset.Icc (-1 : ℤ) 1 ×ˢ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1) := by
  rfl

@[simp, grind =]
theorem mem_gowersStepCube_iff (d : ℤ × ℤ × ℤ) :
    d ∈ gowersStepCube ↔
      -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2.1 ∧ d.2.1 ≤ 1 ∧ -1 ≤ d.2.2 ∧ d.2.2 ≤ 1 := by
  rw [gowersStepCube_def, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_Icc]
  tauto

@[simp, grind =]
theorem card_gowersStepCube : gowersStepCube.card = 27 := by
  rw [gowersStepCube_def, Finset.card_product, Finset.card_product]
  decide

/-- The explicit $16$-element subset of $\{1, 2, 3, 4\}^3$ on which `gowersGridSign` takes
the value $-1$. Every $4$-point line in $\{1, 2, 3, 4\}^3$ other than the four main diagonals
intersects this set in a single point. -/
def gowersNegTriples : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 3), (1, 2, 1), (1, 3, 2), (1, 4, 4),
   (2, 1, 2), (2, 2, 4), (2, 3, 3), (2, 4, 1),
   (3, 1, 4), (3, 2, 2), (3, 3, 1), (3, 4, 3),
   (4, 1, 1), (4, 2, 3), (4, 3, 4), (4, 4, 2)}

/-- Definitional formula for `gowersNegTriples`. -/
theorem gowersNegTriples_def :
    gowersNegTriples =
      {(1, 1, 3), (1, 2, 1), (1, 3, 2), (1, 4, 4),
       (2, 1, 2), (2, 2, 4), (2, 3, 3), (2, 4, 1),
       (3, 1, 4), (3, 2, 2), (3, 3, 1), (3, 4, 3),
       (4, 1, 1), (4, 2, 3), (4, 3, 4), (4, 4, 2)} := by
  rfl

@[simp, grind =]
theorem card_gowersNegTriples : gowersNegTriples.card = 16 := by
  rw [gowersNegTriples_def]
  decide

/-- Every triple in `gowersNegTriples` lies in `gowersCube`. -/
theorem gowersNegTriples_subset_gowersCube : gowersNegTriples ⊆ gowersCube := by
  intro p hp
  rw [gowersNegTriples_def] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp [mem_gowersCube_iff]

/-- The $\{-1, 0, 1\}$-valued sign function on $\mathbb{Z}^3$ equal to $-1$ on
`gowersNegTriples`, $1$ on `gowersCube \ gowersNegTriples`, and $0$ outside
`gowersCube`. -/
def gowersGridSign (p : ℤ × ℤ × ℤ) : ℤ :=
  if p ∈ gowersNegTriples then -1 else if p ∈ gowersCube then 1 else 0

/-- Definitional formula for `gowersGridSign`. -/
theorem gowersGridSign_def (p : ℤ × ℤ × ℤ) :
    gowersGridSign p = if p ∈ gowersNegTriples then -1 else if p ∈ gowersCube then 1 else 0 := by
  rfl

/-- `gowersGridSign` takes the value $-1$ on `gowersNegTriples`. -/
theorem gowersGridSign_of_mem_negTriples {p : ℤ × ℤ × ℤ} (hp : p ∈ gowersNegTriples) :
    gowersGridSign p = -1 := by
  simp only [gowersGridSign_def, hp, ↓reduceIte]

/-- `gowersGridSign` takes the value $1$ on `gowersCube \ gowersNegTriples`. -/
theorem gowersGridSign_of_mem_cube_notMem {p : ℤ × ℤ × ℤ} (hc : p ∈ gowersCube)
    (hn : p ∉ gowersNegTriples) :
    gowersGridSign p = 1 := by
  simp only [gowersGridSign_def, hn, hc, ↓reduceIte]

/-- `gowersGridSign` takes values in $\{-1, 0, 1\}$. -/
theorem gowersGridSign_mem_signs (p : ℤ × ℤ × ℤ) :
    gowersGridSign p ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [gowersGridSign_def]
  split_ifs <;> simp

/-- `gowersGridSign` vanishes outside `gowersCube`. -/
theorem gowersGridSign_eq_zero_of_notMem {p : ℤ × ℤ × ℤ} (hp : p ∉ gowersCube) :
    gowersGridSign p = 0 := by
  have hn : p ∉ gowersNegTriples := fun h ↦ hp (gowersNegTriples_subset_gowersCube h)
  simp only [gowersGridSign_def, hn, hp, ↓reduceIte]

@[simp, grind =]
theorem gowersGridSign_eq_zero_iff (p : ℤ × ℤ × ℤ) :
    gowersGridSign p = 0 ↔ p ∉ gowersCube := by
  constructor
  · intro h0 hc
    by_cases hn : p ∈ gowersNegTriples
    · simp only [gowersGridSign_def, hn, ↓reduceIte] at h0
      omega
    · simp only [gowersGridSign_def, hn, hc, ↓reduceIte] at h0
      omega
  · exact gowersGridSign_eq_zero_of_notMem

theorem gowersGridSign_ne_zero_iff (p : ℤ × ℤ × ℤ) :
    gowersGridSign p ≠ 0 ↔ p ∈ gowersCube := by
  rw [ne_eq, gowersGridSign_eq_zero_iff, not_not]

private def gowersNegBool : ℤ × ℤ × ℤ → Bool
  | (1, 1, 3) | (1, 2, 1) | (1, 3, 2) | (1, 4, 4)
  | (2, 1, 2) | (2, 2, 4) | (2, 3, 3) | (2, 4, 1)
  | (3, 1, 4) | (3, 2, 2) | (3, 3, 1) | (3, 4, 3)
  | (4, 1, 1) | (4, 2, 3) | (4, 3, 4) | (4, 4, 2) => true
  | _ => false

private lemma mem_gowersNegTriples_iff_bool (p : ℤ × ℤ × ℤ) :
    p ∈ gowersNegTriples ↔ gowersNegBool p = true := by
  constructor
  · intro hp
    rw [gowersNegTriples_def] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  · intro hb
    unfold gowersNegBool at hb
    split at hb <;> first | contradiction | simp [gowersNegTriples_def]

private lemma gowersGridSign_eq_of_mem_cube {p : ℤ × ℤ × ℤ} (hp : p ∈ gowersCube) :
    gowersGridSign p = if gowersNegBool p then -1 else 1 := by
  by_cases hn : p ∈ gowersNegTriples
  · have hb : gowersNegBool p = true := (mem_gowersNegTriples_iff_bool p).mp hn
    simp only [gowersGridSign_def, hn, hb, ↓reduceIte]
  · have hb : gowersNegBool p = false :=
      Bool.eq_false_iff.mpr fun h ↦ hn ((mem_gowersNegTriples_iff_bool p).mpr h)
    simp only [gowersGridSign_def, hn, hp, hb, Bool.false_eq_true, ↓reduceIte]

private def gowersValid1DPairs : Finset (ℤ × ℤ) :=
  {(1, 0), (2, 0), (3, 0), (4, 0), (1, 1), (4, -1)}

private lemma mem_gowersValid1DPairs_iff (x d : ℤ) :
    (x, d) ∈ gowersValid1DPairs ↔ 1 ≤ x ∧ x ≤ 4 ∧ 1 ≤ x + 3 * d ∧ x + 3 * d ≤ 4 := by
  simp only [gowersValid1DPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ap4_step_mem_stepCube {x d : ℤ × ℤ × ℤ} (hx : x ∈ gowersCube)
    (hx3 : x + 3 • d ∈ gowersCube) :
    d ∈ gowersStepCube := by
  simp only [mem_gowersCube_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    nsmul_eq_mul, Nat.cast_ofNat] at hx hx3
  rw [mem_gowersStepCube_iff]
  omega

private lemma gowersValid3D_points_mem_cube {a b c : ℤ × ℤ}
    (ha : a ∈ gowersValid1DPairs) (hb : b ∈ gowersValid1DPairs) (hc : c ∈ gowersValid1DPairs) :
    let x : ℤ × ℤ × ℤ := (a.1, b.1, c.1)
    let d : ℤ × ℤ × ℤ := (a.2, b.2, c.2)
    x ∈ gowersCube ∧ x + d ∈ gowersCube ∧ x + 2 • d ∈ gowersCube ∧ x + 3 • d ∈ gowersCube := by
  rw [mem_gowersValid1DPairs_iff] at ha hb hc
  simp only [mem_gowersCube_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    nsmul_eq_mul, Nat.cast_ofNat]
  omega

private def gowersBoolSign (p : ℤ × ℤ × ℤ) : ℤ :=
  if gowersNegBool p then -1 else 1

private lemma sum_valid1D_gowersBoolSign_eq :
    ∑ a ∈ gowersValid1DPairs, ∑ b ∈ gowersValid1DPairs, ∑ c ∈ gowersValid1DPairs,
      gowersBoolSign (a.1, b.1, c.1) *
        gowersBoolSign ((a.1, b.1, c.1) + (a.2, b.2, c.2)) *
        gowersBoolSign ((a.1, b.1, c.1) + 2 • (a.2, b.2, c.2)) *
        gowersBoolSign ((a.1, b.1, c.1) + 3 • (a.2, b.2, c.2)) = -72 := by
  decide

private lemma sum_double_eq_of_bij {α₁ α₂ β₁ β₂ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (t₁ : Finset β₁) (t₂ : Finset β₂)
    (i : α₁ × α₂ → β₁ × β₂) (f : α₁ → α₂ → ℤ) (g : β₁ → β₂ → ℤ)
    (hi : ∀ a₁ ∈ s₁, ∀ a₂ ∈ s₂, (i (a₁, a₂)).1 ∈ t₁ ∧ (i (a₁, a₂)).2 ∈ t₂)
    (hinj : ∀ a₁ ∈ s₁, ∀ a₂ ∈ s₂, ∀ a₁' ∈ s₁, ∀ a₂' ∈ s₂,
      i (a₁, a₂) = i (a₁', a₂') → a₁ = a₁' ∧ a₂ = a₂')
    (hsurj : ∀ b₁ ∈ t₁, ∀ b₂ ∈ t₂, g b₁ b₂ ≠ 0 →
      ∃ a₁ ∈ s₁, ∃ a₂ ∈ s₂, i (a₁, a₂) = (b₁, b₂))
    (hval : ∀ a₁ ∈ s₁, ∀ a₂ ∈ s₂, f a₁ a₂ = g (i (a₁, a₂)).1 (i (a₁, a₂)).2) :
    ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, g b₁ b₂ = ∑ a₁ ∈ s₁, ∑ a₂ ∈ s₂, f a₁ a₂ := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hsub : (s₁ ×ˢ s₂).image i ⊆ t₁ ×ˢ t₂ := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨⟨a₁, a₂⟩, ha, rfl⟩
    rcases Finset.mem_product.mp ha with ⟨ha₁, ha₂⟩
    exact Finset.mem_product.mpr (hi a₁ ha₁ a₂ ha₂)
  have hzero : ∀ b ∈ t₁ ×ˢ t₂, b ∉ (s₁ ×ˢ s₂).image i → g b.1 b.2 = 0 := by
    intro ⟨b₁, b₂⟩ hb hnot
    by_contra hne
    rcases Finset.mem_product.mp hb with ⟨hb₁, hb₂⟩
    rcases hsurj b₁ hb₁ b₂ hb₂ hne with ⟨a₁, ha₁, a₂, ha₂, heq⟩
    exact hnot (Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, heq⟩)
  rw [← Finset.sum_subset hsub hzero]
  have hinj' : Set.InjOn i ((s₁ ×ˢ s₂ : Finset _) : Set _) := by
    intro ⟨a₁, a₂⟩ ha ⟨a₁', a₂'⟩ ha' heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha) with ⟨ha₁, ha₂⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha') with ⟨ha₁', ha₂'⟩
    rcases hinj a₁ ha₁ a₂ ha₂ a₁' ha₁' a₂' ha₂' heq with ⟨rfl, rfl⟩
    rfl
  rw [Finset.sum_image hinj']
  refine Finset.sum_congr rfl fun ⟨a₁, a₂⟩ ha ↦ ?_
  rcases Finset.mem_product.mp ha with ⟨ha₁, ha₂⟩
  exact (hval a₁ ha₁ a₂ ha₂).symm

/-- The three-dimensional $4$-term arithmetic progression sum of `gowersGridSign` over
`gowersCube ×ˢ gowersStepCube` equals $-72$. -/
theorem sum_ap4_gowersGridSign_eq :
    ∑ x ∈ gowersCube, ∑ d ∈ gowersStepCube,
      gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
        gowersGridSign (x + 3 • d) = -72 := by
  have hbij := sum_double_eq_of_bij gowersValid1DPairs (gowersValid1DPairs ×ˢ gowersValid1DPairs)
    gowersCube gowersStepCube
    (fun q ↦ ((q.1.1, q.2.1.1, q.2.2.1), (q.1.2, q.2.1.2, q.2.2.2)))
    (fun a bc ↦
      gowersBoolSign (a.1, bc.1.1, bc.2.1) *
        gowersBoolSign ((a.1, bc.1.1, bc.2.1) + (a.2, bc.1.2, bc.2.2)) *
        gowersBoolSign ((a.1, bc.1.1, bc.2.1) + 2 • (a.2, bc.1.2, bc.2.2)) *
        gowersBoolSign ((a.1, bc.1.1, bc.2.1) + 3 • (a.2, bc.1.2, bc.2.2)))
    (fun x d ↦
      gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
        gowersGridSign (x + 3 • d))
    (fun a ha ⟨b, c⟩ hbc ↦ by
      rw [Finset.mem_product] at hbc
      have hpts := gowersValid3D_points_mem_cube ha hbc.1 hbc.2
      exact ⟨hpts.1, ap4_step_mem_stepCube hpts.1 hpts.2.2.2⟩)
    (fun ⟨a1, a2⟩ _ ⟨⟨b1, b2⟩, ⟨c1, c2⟩⟩ _ ⟨a1', a2'⟩ _ ⟨⟨b1', b2'⟩, ⟨c1', c2'⟩⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      exact ⟨rfl, rfl⟩)
    (fun x hx d _ hne ↦ by
      have hx3 : x + 3 • d ∈ gowersCube := by
        by_contra h
        exact hne (by simp [gowersGridSign_eq_zero_of_notMem h])
      simp only [mem_gowersCube_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        nsmul_eq_mul, Nat.cast_ofNat] at hx hx3
      refine ⟨(x.1, d.1), (mem_gowersValid1DPairs_iff _ _).mpr (by omega),
        ((x.2.1, d.2.1), (x.2.2, d.2.2)), ?_, rfl⟩
      rw [Finset.mem_product, mem_gowersValid1DPairs_iff, mem_gowersValid1DPairs_iff]
      omega)
    (fun a ha ⟨b, c⟩ hbc ↦ by
      rw [Finset.mem_product] at hbc
      have hpts := gowersValid3D_points_mem_cube ha hbc.1 hbc.2
      simp only [gowersBoolSign,
        gowersGridSign_eq_of_mem_cube hpts.1,
        gowersGridSign_eq_of_mem_cube hpts.2.1,
        gowersGridSign_eq_of_mem_cube hpts.2.2.1,
        gowersGridSign_eq_of_mem_cube hpts.2.2.2])
  rw [hbij]
  have hsplit : ∀ a : ℤ × ℤ,
      ∑ bc ∈ gowersValid1DPairs ×ˢ gowersValid1DPairs,
        gowersBoolSign (a.1, bc.1.1, bc.2.1) *
          gowersBoolSign ((a.1, bc.1.1, bc.2.1) + (a.2, bc.1.2, bc.2.2)) *
          gowersBoolSign ((a.1, bc.1.1, bc.2.1) + 2 • (a.2, bc.1.2, bc.2.2)) *
          gowersBoolSign ((a.1, bc.1.1, bc.2.1) + 3 • (a.2, bc.1.2, bc.2.2)) =
      ∑ b ∈ gowersValid1DPairs, ∑ c ∈ gowersValid1DPairs,
        gowersBoolSign (a.1, b.1, c.1) *
          gowersBoolSign ((a.1, b.1, c.1) + (a.2, b.2, c.2)) *
          gowersBoolSign ((a.1, b.1, c.1) + 2 • (a.2, b.2, c.2)) *
          gowersBoolSign ((a.1, b.1, c.1) + 3 • (a.2, b.2, c.2)) := fun a ↦
    Finset.sum_product gowersValid1DPairs gowersValid1DPairs _
  simp_rw [hsplit]
  exact sum_valid1D_gowersBoolSign_eq

/-- The full $\mathbb{Z}^3 \times \mathbb{Z}^3$ finitely supported $4$-AP sum of
`gowersGridSign` equals $-72$. -/
theorem finsum_ap4_gowersGridSign_eq :
    ∑ᶠ x : ℤ × ℤ × ℤ, ∑ᶠ d : ℤ × ℤ × ℤ,
      gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
        gowersGridSign (x + 3 • d) = -72 := by
  have hinner : ∀ x : ℤ × ℤ × ℤ,
      (∑ᶠ d : ℤ × ℤ × ℤ,
        gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
          gowersGridSign (x + 3 • d)) =
      ∑ d ∈ gowersStepCube,
        gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
          gowersGridSign (x + 3 • d) := by
    intro x
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    have hx : x ∈ gowersCube := by
      by_contra h
      exact hd (by simp [gowersGridSign_eq_zero_of_notMem h])
    have hx3 : x + 3 • d ∈ gowersCube := by
      by_contra h
      exact hd (by simp [gowersGridSign_eq_zero_of_notMem h])
    exact Finset.mem_coe.mpr (ap4_step_mem_stepCube hx hx3)
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := gowersCube)]
  · exact sum_ap4_gowersGridSign_eq
  · intro x hx
    rw [Function.mem_support] at hx
    by_contra h
    exact hx (by simp [gowersGridSign_eq_zero_of_notMem h])

end GridSign

/-! ### Freiman 2-Isomorphism Projection and Integer Sign Function -/

section FreimanProjection

/-- The linear projection $\phi : \mathbb{Z}^3 \to \mathbb{Z}$ defined by
$\phi(a, b, c) = a + 8b + 64c$, which restricts to a Freiman $2$-isomorphism on
`gowersCube`. -/
def gowersFreimanProj (p : ℤ × ℤ × ℤ) : ℤ :=
  p.1 + 8 * p.2.1 + 64 * p.2.2

/-- Function-level definitional formula for `gowersFreimanProj`. -/
theorem gowersFreimanProj_def :
    gowersFreimanProj = fun p : ℤ × ℤ × ℤ ↦ p.1 + 8 * p.2.1 + 64 * p.2.2 := by
  rfl

@[simp, grind =]
theorem gowersFreimanProj_apply (p : ℤ × ℤ × ℤ) :
    gowersFreimanProj p = p.1 + 8 * p.2.1 + 64 * p.2.2 := by
  rfl

/-- `gowersFreimanProj` is additive on $\mathbb{Z}^3$. -/
theorem gowersFreimanProj_add (p q : ℤ × ℤ × ℤ) :
    gowersFreimanProj (p + q) = gowersFreimanProj p + gowersFreimanProj q := by
  simp only [gowersFreimanProj_apply, Prod.fst_add, Prod.snd_add]
  omega

/-- `gowersFreimanProj` preserves subtraction on $\mathbb{Z}^3$. -/
theorem gowersFreimanProj_sub (p q : ℤ × ℤ × ℤ) :
    gowersFreimanProj (p - q) = gowersFreimanProj p - gowersFreimanProj q := by
  simp only [gowersFreimanProj_apply, Prod.fst_sub, Prod.snd_sub]
  omega

/-- `gowersFreimanProj` preserves natural-number scalar multiplication on $\mathbb{Z}^3$. -/
theorem gowersFreimanProj_nsmul (k : ℕ) (p : ℤ × ℤ × ℤ) :
    gowersFreimanProj (k • p) = (k : ℤ) * gowersFreimanProj p := by
  simp only [gowersFreimanProj_apply, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, mul_add,
    mul_left_comm]

/-- Every point in `gowersCube` maps into $\{1, \dots, 300\}$ (in fact into
$\{73, \dots, 292\}$) under `gowersFreimanProj`. -/
theorem gowersFreimanProj_mem_Icc {p : ℤ × ℤ × ℤ} (hp : p ∈ gowersCube) :
    1 ≤ gowersFreimanProj p ∧ gowersFreimanProj p ≤ 300 := by
  rw [mem_gowersCube_iff] at hp
  rw [gowersFreimanProj_apply]
  omega

/-- `gowersFreimanProj` is a Freiman $2$-isomorphism on `gowersCube`:
for $x, y, z, w \in \{1, 2, 3, 4\}^3$, $\phi(x) - \phi(y) = \phi(z) - \phi(w)$ if and only if
$x - y = z - w$. -/
theorem gowersFreimanProj_isFreiman2Iso {x y z w : ℤ × ℤ × ℤ}
    (hx : x ∈ gowersCube) (hy : y ∈ gowersCube)
    (hz : z ∈ gowersCube) (hw : w ∈ gowersCube) :
    gowersFreimanProj x - gowersFreimanProj y = gowersFreimanProj z - gowersFreimanProj w ↔
      x - y = z - w := by
  rw [mem_gowersCube_iff] at hx hy hz hw
  simp only [gowersFreimanProj_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

/-- `gowersFreimanProj` is injective on `gowersCube`. -/
theorem gowersFreimanProj_injOn :
    Set.InjOn gowersFreimanProj (gowersCube : Set (ℤ × ℤ × ℤ)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_gowersCube_iff] at hx hy
  simp only [gowersFreimanProj_apply] at hxy
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- The integer sign function $f : \mathbb{Z} \to \{-1, 0, 1\}$ obtained by pushing
`gowersGridSign` forward along `gowersFreimanProj`: it equals `gowersGridSign p`
at `gowersFreimanProj p` for $p \in \{1, 2, 3, 4\}^3$ and $0$ outside the image. -/
def gowersIntSign (n : ℤ) : ℤ :=
  ∑ p ∈ gowersCube, if gowersFreimanProj p = n then gowersGridSign p else 0

/-- Definitional formula for `gowersIntSign`. -/
theorem gowersIntSign_def (n : ℤ) :
    gowersIntSign n =
      ∑ p ∈ gowersCube, if gowersFreimanProj p = n then gowersGridSign p else 0 := by
  rfl

/-- Evaluation of `gowersIntSign` at a projected cube point recovers `gowersGridSign`. -/
theorem gowersIntSign_apply_proj {p : ℤ × ℤ × ℤ} (hp : p ∈ gowersCube) :
    gowersIntSign (gowersFreimanProj p) = gowersGridSign p := by
  rw [gowersIntSign_def, Finset.sum_eq_single p]
  · simp
  · intro q hq hne
    have hproj : gowersFreimanProj q ≠ gowersFreimanProj p := fun heq ↦
      hne (gowersFreimanProj_injOn hq hp heq)
    simp only [hproj, ↓reduceIte]
  · intro hnot
    exact absurd hp hnot

/-- `gowersIntSign` vanishes outside the projected cube `gowersCube.image gowersFreimanProj`. -/
theorem gowersIntSign_eq_zero_of_notMem_image {n : ℤ}
    (hn : n ∉ gowersCube.image gowersFreimanProj) :
    gowersIntSign n = 0 := by
  rw [gowersIntSign_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hne : gowersFreimanProj p ≠ n := fun heq ↦
    hn (Finset.mem_image.mpr ⟨p, hp, heq⟩)
  simp only [hne, ↓reduceIte]

@[simp, grind =]
theorem gowersIntSign_eq_zero_iff (n : ℤ) :
    gowersIntSign n = 0 ↔ n ∉ gowersCube.image gowersFreimanProj := by
  constructor
  · intro h0 himg
    rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
    rw [gowersIntSign_apply_proj hp] at h0
    exact (gowersGridSign_ne_zero_iff p).mpr hp h0
  · exact gowersIntSign_eq_zero_of_notMem_image

theorem gowersIntSign_ne_zero_iff (n : ℤ) :
    gowersIntSign n ≠ 0 ↔ n ∈ gowersCube.image gowersFreimanProj := by
  rw [ne_eq, gowersIntSign_eq_zero_iff, not_not]

/-- `gowersIntSign` vanishes outside $\{1, \dots, 300\}$. -/
theorem gowersIntSign_eq_zero_of_not_Icc {n : ℤ} (hn : ¬(1 ≤ n ∧ n ≤ 300)) :
    gowersIntSign n = 0 := by
  refine gowersIntSign_eq_zero_of_notMem_image fun himg ↦ ?_
  rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
  exact hn (gowersFreimanProj_mem_Icc hp)

/-- `gowersIntSign` takes values in $\{-1, 0, 1\}$. -/
theorem gowersIntSign_mem_signs (n : ℤ) :
    gowersIntSign n ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hn : n ∈ gowersCube.image gowersFreimanProj
  · rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    rw [gowersIntSign_apply_proj hp]
    exact gowersGridSign_mem_signs p
  · rw [gowersIntSign_eq_zero_of_notMem_image hn]
    simp

/-- The support of `gowersIntSign` inside $\{1, \dots, 300\}$ coincides with the projected
cube `gowersCube.image gowersFreimanProj`. -/
theorem gowersIntSign_support_eq :
    (Finset.Icc 1 300).filter (fun n ↦ gowersIntSign n ≠ 0) =
      gowersCube.image gowersFreimanProj := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, gowersIntSign_ne_zero_iff]
  constructor
  · exact And.right
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact ⟨gowersFreimanProj_mem_Icc hp, hn⟩

/-- The support of `gowersIntSign` inside $\{1, \dots, 300\}$ has cardinality $64$. -/
theorem card_gowersIntSign_support :
    ((Finset.Icc 1 300).filter (fun n ↦ gowersIntSign n ≠ 0)).card = 64 := by
  rw [gowersIntSign_support_eq, Finset.card_image_of_injOn gowersFreimanProj_injOn, card_gowersCube]

private lemma gowersIntSign_apply_proj_of_bounds {p : ℤ × ℤ × ℤ}
    (h1 : -2 ≤ p.1 ∧ p.1 ≤ 7) (h2 : -2 ≤ p.2.1 ∧ p.2.1 ≤ 7) :
    gowersIntSign (gowersFreimanProj p) = gowersGridSign p := by
  by_cases hp : p ∈ gowersCube
  · exact gowersIntSign_apply_proj hp
  · rw [gowersGridSign_eq_zero_of_notMem hp]
    refine gowersIntSign_eq_zero_of_notMem_image fun himg ↦ hp ?_
    rcases Finset.mem_image.mp himg with ⟨q, hq, hqp⟩
    have hq' := (mem_gowersCube_iff q).mp hq
    simp only [gowersFreimanProj_apply] at hqp
    have heq : p = q := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    rwa [heq]

private lemma gowersIntSign_apply_proj_add_nsmul {x d : ℤ × ℤ × ℤ} (hx : x ∈ gowersCube)
    (hd : d ∈ gowersStepCube) {k : ℕ} (hk : k ≤ 3) :
    gowersIntSign (gowersFreimanProj (x + k • d)) = gowersGridSign (x + k • d) := by
  have hx' := (mem_gowersCube_iff x).mp hx
  have hd' := (mem_gowersStepCube_iff d).mp hd
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  refine gowersIntSign_apply_proj_of_bounds ?_ ?_
  · rcases hk' with rfl | rfl | rfl | rfl
    · simp only [zero_smul, add_zero]; omega
    · simp only [one_nsmul, Prod.fst_add]; omega
    · simp only [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul, Nat.cast_ofNat]; omega
    · simp only [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul, Nat.cast_ofNat]; omega
  · rcases hk' with rfl | rfl | rfl | rfl
    · simp only [zero_smul, add_zero]; omega
    · simp only [one_nsmul, Prod.snd_add, Prod.fst_add]; omega
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, nsmul_eq_mul,
        Nat.cast_ofNat]
      omega
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, nsmul_eq_mul,
        Nat.cast_ofNat]
      omega

private lemma gowersFreimanProj_step_injOn :
    Set.InjOn gowersFreimanProj (gowersStepCube : Set (ℤ × ℤ × ℤ)) := by
  intro d₁ hd₁ d₂ hd₂ h
  rw [Finset.mem_coe, mem_gowersStepCube_iff] at hd₁ hd₂
  simp only [gowersFreimanProj_apply] at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- The $4$-term arithmetic progression sum of `gowersIntSign` over
$\{1, \dots, 300\} \times \{-300, \dots, 300\}$ equals $-72$. -/
theorem sum_ap4_gowersIntSign_eq :
    ∑ x ∈ Finset.Icc (1 : ℤ) 300, ∑ d ∈ Finset.Icc (-300 : ℤ) 300,
      gowersIntSign x * gowersIntSign (x + d) * gowersIntSign (x + 2 * d) *
        gowersIntSign (x + 3 * d) = -72 := by
  have hbij := sum_double_eq_of_bij gowersCube gowersStepCube
    (Finset.Icc (1 : ℤ) 300) (Finset.Icc (-300 : ℤ) 300)
    (fun q ↦ (gowersFreimanProj q.1, gowersFreimanProj q.2))
    (fun x d ↦
      gowersGridSign x * gowersGridSign (x + d) * gowersGridSign (x + 2 • d) *
        gowersGridSign (x + 3 • d))
    (fun x d ↦
      gowersIntSign x * gowersIntSign (x + d) * gowersIntSign (x + 2 * d) *
        gowersIntSign (x + 3 * d))
    (fun x hx d hd ↦ by
      dsimp only
      refine ⟨Finset.mem_Icc.mpr (gowersFreimanProj_mem_Icc hx), ?_⟩
      rw [mem_gowersStepCube_iff] at hd
      rw [Finset.mem_Icc, gowersFreimanProj_apply]
      omega)
    (fun x₁ hx₁ d₁ hd₁ x₂ hx₂ d₂ hd₂ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact ⟨gowersFreimanProj_injOn hx₁ hx₂ h.1, gowersFreimanProj_step_injOn hd₁ hd₂ h.2⟩)
    (fun x' _ d' _ hne ↦ by
      have h0 : gowersIntSign x' ≠ 0 := fun h ↦ hne (by simp [h])
      have h1 : gowersIntSign (x' + d') ≠ 0 := fun h ↦ hne (by simp [h])
      have h2 : gowersIntSign (x' + 2 * d') ≠ 0 := fun h ↦ hne (by simp [h])
      have h3 : gowersIntSign (x' + 3 * d') ≠ 0 := fun h ↦ hne (by simp [h])
      rcases Finset.mem_image.mp ((gowersIntSign_ne_zero_iff _).mp h0) with ⟨x, hx, hpx⟩
      rcases Finset.mem_image.mp ((gowersIntSign_ne_zero_iff _).mp h1) with ⟨y, hy, hpy⟩
      rcases Finset.mem_image.mp ((gowersIntSign_ne_zero_iff _).mp h2) with ⟨z, hz, hpz⟩
      rcases Finset.mem_image.mp ((gowersIntSign_ne_zero_iff _).mp h3) with ⟨w, hw, hpw⟩
      have hyx_zy : y - x = z - y :=
        (gowersFreimanProj_isFreiman2Iso hy hx hz hy).mp (by omega)
      have hzy_wz : z - y = w - z :=
        (gowersFreimanProj_isFreiman2Iso hz hy hw hz).mp (by omega)
      let d : ℤ × ℤ × ℤ := y - x
      have hw_eq : x + 3 • d = w := by
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          nsmul_eq_mul, Nat.cast_ofNat, d, Prod.fst_sub, Prod.snd_sub] at hyx_zy hzy_wz ⊢
        omega
      have hd_mem : d ∈ gowersStepCube := ap4_step_mem_stepCube hx (hw_eq.symm ▸ hw)
      have hpd : gowersFreimanProj d = d' := by
        dsimp only [d]
        rw [gowersFreimanProj_sub, hpy, hpx]
        omega
      exact ⟨x, hx, d, hd_mem, Prod.ext hpx hpd⟩)
    (fun x hx d hd ↦ by
      have he1 : gowersFreimanProj x + gowersFreimanProj d = gowersFreimanProj (x + d) :=
        (gowersFreimanProj_add x d).symm
      have he2 : gowersFreimanProj x + 2 * gowersFreimanProj d =
          gowersFreimanProj (x + 2 • d) := by
        rw [gowersFreimanProj_add, gowersFreimanProj_nsmul]; rfl
      have he3 : gowersFreimanProj x + 3 * gowersFreimanProj d =
          gowersFreimanProj (x + 3 • d) := by
        rw [gowersFreimanProj_add, gowersFreimanProj_nsmul]; rfl
      have hs1 : gowersIntSign (gowersFreimanProj (x + d)) = gowersGridSign (x + d) := by
        simpa only [one_nsmul] using gowersIntSign_apply_proj_add_nsmul hx hd (k := 1) (by omega)
      dsimp only
      rw [he1, he2, he3, gowersIntSign_apply_proj hx, hs1,
        gowersIntSign_apply_proj_add_nsmul hx hd (k := 2) (by omega),
        gowersIntSign_apply_proj_add_nsmul hx hd (k := 3) (by omega)])
  rw [hbij]
  exact sum_ap4_gowersGridSign_eq

/-- The full $\mathbb{Z} \times \mathbb{Z}$ finitely supported $4$-AP sum of `gowersIntSign`
equals $-72$. -/
theorem finsum_ap4_gowersIntSign_eq :
    ∑ᶠ x : ℤ, ∑ᶠ d : ℤ,
      gowersIntSign x * gowersIntSign (x + d) * gowersIntSign (x + 2 * d) *
        gowersIntSign (x + 3 * d) = -72 := by
  have hinner : ∀ x : ℤ,
      (∑ᶠ d : ℤ,
        gowersIntSign x * gowersIntSign (x + d) * gowersIntSign (x + 2 * d) *
          gowersIntSign (x + 3 * d)) =
      ∑ d ∈ Finset.Icc (-300 : ℤ) 300,
        gowersIntSign x * gowersIntSign (x + d) * gowersIntSign (x + 2 * d) *
          gowersIntSign (x + 3 * d) := by
    intro x
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    have hx : 1 ≤ x ∧ x ≤ 300 := by
      by_contra h
      exact hd (by simp [gowersIntSign_eq_zero_of_not_Icc h])
    have hxd : 1 ≤ x + d ∧ x + d ≤ 300 := by
      by_contra h
      exact hd (by simp [gowersIntSign_eq_zero_of_not_Icc h])
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (1 : ℤ) 300)]
  · exact sum_ap4_gowersIntSign_eq
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra h
    exact hx (by simp [gowersIntSign_eq_zero_of_not_Icc h])

/-- There exists a function $f : \mathbb{Z} \to \{-1, 0, 1\}$ vanishing outside $\{1, \dots, 300\}$
whose $4$-term arithmetic progression sum
$\sum_{x, d \in \mathbb{Z}} f(x) f(x+d) f(x+2d) f(x+3d)$ is strictly negative. -/
theorem lemma1_exists_int_sign_ap4_neg :
    ∃ f : ℤ → ℤ,
      (∀ n : ℤ, f n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n : ℤ, ¬(1 ≤ n ∧ n ≤ 300) → f n = 0) ∧
      (∑ᶠ x : ℤ, ∑ᶠ d : ℤ, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d)) < 0 := by
  refine ⟨gowersIntSign, gowersIntSign_mem_signs, fun _ ↦ gowersIntSign_eq_zero_of_not_Icc, ?_⟩
  rw [finsum_ap4_gowersIntSign_eq]
  omega

end FreimanProjection

end Papers.arxiv_2004_07598
