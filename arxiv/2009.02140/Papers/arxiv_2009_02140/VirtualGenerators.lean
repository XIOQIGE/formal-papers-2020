module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Curran, Leo Goldmakher,
   "Khovanskii's theorem and effective results on sumset structure", arXiv:2009.02140
   (Discrete Analysis 2021:27, DOI 10.19086/da.28814), https://arxiv.org/abs/2009.02140.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Virtual Generators and Residue Cones for One-Dimensional Sumsets

Formalization of one-dimensional tangent cones, lifted sumset cones, residue classes modulo the
vertex lattice, virtual generators and extraneous sets, height bounds, tangent-cone coset
decompositions, reflection symmetry, and worked examples from `arXiv:2009.02140` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2009_02140.tangentConeInt`, `Papers.arxiv_2009_02140.coneInt`,
  `Papers.arxiv_2009_02140.vertexConeInt`, `Papers.arxiv_2009_02140.vertexLatticeInt`,
  `Papers.arxiv_2009_02140.residueClassInt`: tangent and lifted cones and residue classes.
- `Papers.arxiv_2009_02140.IsVirtualGenerator`, `Papers.arxiv_2009_02140.virtualGenerator`,
  `Papers.arxiv_2009_02140.existsUnique_virtualGenerator`,
  `Papers.arxiv_2009_02140.extraneousSet`: virtual generators $(g_a, h_a)$ and sets $E_a$.
- `Papers.arxiv_2009_02140.virtualGenerator_height_le`,
  `Papers.arxiv_2009_02140.height_le_two_mul_sub_five_of_mem_extraneousSet`: height bounds.
- `Papers.arxiv_2009_02140.tangentConeInt_zero_eq_iUnion_virtualGenerator`,
  `Papers.arxiv_2009_02140.virtualGenerator_reflect`: coset decomposition and reflection.

## Source correspondence

- Proposition 5.2: `IsVirtualGenerator`, `existsUnique_virtualGenerator`, `virtualGenerator`,
  `extraneousSet`, `finite_extraneousSet`.
- Worked example $A = \{0, 1, 7, 8\}$ (Section 5, `CurranGoldmakher.tex` lines 955–965):
  `residueClassInt_zero_one_seven_eight_four`, `virtualGenerator_zero_one_seven_eight_four`,
  `extraneousSet_zero_one_seven_eight_four`.
- Eq. (18) and Corollary 5.3: `virtualGenerator_height_le`,
  `height_le_two_mul_sub_five_of_mem_extraneousSet`.
- Propositions 5.4 and 5.5: `tangentConeInt_zero_eq_iUnion_virtualGenerator`,
  `pairwiseDisjoint_virtualGenerator_cosets`, `reflect_standing_assumptions`,
  `virtualGenerator_reflect`, `prop_vgsym_paper_sign_discrepancy`.

## Formalization notes

- In Proposition 5.5 (`CurranGoldmakher.tex` lines 1035–1038, `arXiv:2009.02140`,
  *Discrete Analysis* 2021:27), for $0 \le a < b$ with virtual generators
  $(g_a, h_a) \in \mathbb{N}^2$ of $A$ and $(g'_r, h'_r) \in \mathbb{N}^2$ of $b - A$, the
  statement writes $h_a = h'_{b-a}$ and $g'_{b-a} = g_a - b h_a$. At $a = 0$ the index reduces
  to $(b - a) \bmod b = 0$; for $1 \le a < b$, since $b - A \subseteq \mathbb{N}$ has virtual
  generators in $\mathbb{N}^2$ (while line 1046 works in $\mathcal{C}_{A - b}$),
  $g'_{(b - a) \bmod b} = b h_a - g_a$ (`prop_vgsym_paper_sign_discrepancy`).
-/

public section
noncomputable section
open scoped Finset Pointwise

namespace Papers.arxiv_2009_02140

/-! ### Standing One-Dimensional Hypotheses and Tangent Cones -/

/-- If $\min A = 0$, $\max A = b$, and $\gcd A = 1$, then $b > 0$. -/
theorem pos_of_isLeast_zero_isGreatest_gcd_one {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) : 0 < b := by
  rcases (hmin.2 hmax.1).eq_or_lt with rfl | hpos
  · have hA0 : ∀ x ∈ A, Int.natAbs x = 0 := fun x hx ↦ by
      simp [le_antisymm (hmax.2 hx) (hmin.2 hx)]
    have := Finset.gcd_eq_zero_iff.mpr hA0; omega
  · exact hpos

/-- Equivalence between `Finset.min'` / `Finset.max'` and `IsLeast` / `IsGreatest` on `A`. -/
theorem isLeast_zero_isGreatest_iff_min'_max' {A : Finset ℤ} (hA : A.Nonempty) {b : ℤ} :
    (IsLeast (A : Set ℤ) 0 ∧ IsGreatest (A : Set ℤ) b) ↔ A.min' hA = 0 ∧ A.max' hA = b :=
  ⟨fun ⟨⟨h0A, h0le⟩, ⟨hbA, hble⟩⟩ ↦
    ⟨le_antisymm (Finset.min'_le A 0 h0A) (Finset.le_min' A hA 0 fun _ hx ↦ h0le hx),
      le_antisymm (Finset.max'_le A hA b fun _ hx ↦ hble hx) (Finset.le_max' A b hbA)⟩,
   fun ⟨hmin, hmax⟩ ↦
    ⟨⟨hmin ▸ Finset.min'_mem A hA, fun x hx ↦ hmin ▸ Finset.min'_le A x hx⟩,
      ⟨hmax ▸ Finset.max'_mem A hA, fun x hx ↦ hmax ▸ Finset.le_max' A x hx⟩⟩⟩

/-- The one-dimensional tangent cone $T_v(A) = \bigcup_{h \ge 0} h(A - v)$. -/
def tangentConeInt (A : Finset ℤ) (v : ℤ) : Set ℤ :=
  ⋃ h : ℕ, ((h • A.image (· - v) : Finset ℤ) : Set ℤ)

/-- Membership characterization for `tangentConeInt`. -/
@[simp, grind =] theorem mem_tangentConeInt_iff {A : Finset ℤ} {v x : ℤ} :
    x ∈ tangentConeInt A v ↔ ∃ h : ℕ, x ∈ h • A.image (· - v) := by
  simp only [tangentConeInt, Set.mem_iUnion, Finset.mem_coe]

/-- Membership characterization for `tangentConeInt` at `0`. -/
@[grind =] theorem mem_tangentConeInt_zero_iff {A : Finset ℤ} {x : ℤ} :
    x ∈ tangentConeInt A 0 ↔ ∃ h : ℕ, x ∈ h • A := by
  rw [mem_tangentConeInt_iff, show A.image (· - (0 : ℤ)) = A by simp]

private lemma nonneg_of_mem_nsmul {A : Finset ℤ} (hmin : ∀ a ∈ A, 0 ≤ a) :
    ∀ {h : ℕ} {x : ℤ}, x ∈ h • A → 0 ≤ x
  | 0, _, hx => (by simpa using hx : _ = (0 : ℤ)).ge
  | _ + 1, _, hx => by
    rw [add_nsmul, one_nsmul] at hx; obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    exact add_nonneg (nonneg_of_mem_nsmul hmin hy) (hmin z hz)

/-- If every element of $A$ is nonnegative, then the tangent cone $T_0(A)$ is bounded below. -/
theorem bddBelow_tangentConeInt_zero {A : Finset ℤ} (hmin : ∀ a ∈ A, 0 ≤ a) :
    BddBelow (tangentConeInt A 0) :=
  ⟨0, fun _ hx ↦ let ⟨_, hh⟩ := mem_tangentConeInt_zero_iff.mp hx; nonneg_of_mem_nsmul hmin hh⟩

/-! ### Lifted Sumset Cone, Vertex Cone, and Residue Classes -/

/-- The lifted sumset cone $\mathcal{C}_A = \{(x, h) : h \in \mathbb{N},\, x \in hA\}$. -/
def coneInt (A : Finset ℤ) : Set (ℤ × ℤ) := {p | ∃ h : ℕ, p.2 = (h : ℤ) ∧ p.1 ∈ h • A}

@[simp, grind =] theorem mem_coneInt_iff {A : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ coneInt A ↔ ∃ h : ℕ, p.2 = (h : ℤ) ∧ p.1 ∈ h • A := Iff.rfl

/-- The vertex monoid cone $\Lambda^+ = \{(nb, m + n) : m, n \in \mathbb{N}\}$. -/
def vertexConeInt (b : ℤ) : Set (ℤ × ℤ) := {p | ∃ m n : ℕ, p = ((n : ℤ) * b, (m + n : ℤ))}

@[simp, grind =] theorem mem_vertexConeInt_iff {b : ℤ} {p : ℤ × ℤ} :
    p ∈ vertexConeInt b ↔ ∃ m n : ℕ, p = ((n : ℤ) * b, (m + n : ℤ)) := Iff.rfl

/-- The vertex lattice $\Lambda = \mathrm{Span}_{\mathbb{Z}}\{(0, 1), (b, 1)\}$. -/
def vertexLatticeInt (b : ℤ) : Set (ℤ × ℤ) := {p | ∃ m n : ℤ, p = (n * b, m + n)}

@[simp, grind =] theorem mem_vertexLatticeInt_iff_dvd {b : ℤ} {p : ℤ × ℤ} :
    p ∈ vertexLatticeInt b ↔ b ∣ p.1 := by
  refine ⟨fun ⟨_, n, hp⟩ ↦ ⟨n, by rw [congrArg Prod.fst hp, mul_comm]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  refine ⟨p.2 - n, n, ?_⟩; ext <;> dsimp
  · rw [hn, mul_comm]
  · ring

/-- Residue class $\mathcal{S}_a \subseteq \mathcal{C}_A$ congruent to $(a, 1)$ mod $\Lambda$. -/
def residueClassInt (A : Finset ℤ) (b a : ℤ) : Set (ℤ × ℤ) :=
  {p ∈ coneInt A | p - (a, 1) ∈ vertexLatticeInt b}

@[simp, grind =] theorem mem_residueClassInt_iff {A : Finset ℤ} {b a : ℤ} {p : ℤ × ℤ} :
    p ∈ residueClassInt A b a ↔ p ∈ coneInt A ∧ b ∣ (p.1 - a) := by simp [residueClassInt]

/-- Coordinate inequalities characterizing membership in $q + \Lambda^+$ for $b > 0$. -/
theorem mem_vadd_vertexConeInt_iff {b : ℤ} (hb : 0 < b) {q p : ℤ × ℤ} :
    p ∈ q +ᵥ vertexConeInt b ↔
      b ∣ (p.1 - q.1) ∧ q.1 ≤ p.1 ∧ p.1 - q.1 ≤ (p.2 - q.2) * b := by
  constructor
  · rintro ⟨v, ⟨m, n, rfl⟩, rfl⟩
    dsimp [HVAdd.hVAdd, VAdd.vadd]; exact ⟨⟨n, by ring⟩, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨n, hn⟩, hle1, hle2⟩
    have hn0 : 0 ≤ n := by nlinarith
    have hm0 : 0 ≤ (p.2 - q.2) - n := by nlinarith
    refine ⟨((n.toNat : ℤ) * b, (((p.2 - q.2 - n).toNat : ℤ) + (n.toNat : ℤ))),
      ⟨(p.2 - q.2 - n).toNat, n.toNat, rfl⟩, ?_⟩
    ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]
    · rw [Int.toNat_of_nonneg hn0]; linarith
    · rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hn0]; linarith

private lemma zero_mem_vertexConeInt (b : ℤ) : (0 : ℤ × ℤ) ∈ vertexConeInt b :=
  ⟨0, 0, by ext <;> simp⟩
private lemma add_mem_vertexConeInt {b : ℤ} {p q : ℤ × ℤ}
    (hp : p ∈ vertexConeInt b) (hq : q ∈ vertexConeInt b) : p + q ∈ vertexConeInt b := by
  rcases hp with ⟨m₁, n₁, rfl⟩; rcases hq with ⟨m₂, n₂, rfl⟩
  exact ⟨m₁ + m₂, n₁ + n₂, by ext <;> dsimp <;> ring⟩
private lemma list_sum_mem_nsmul {A : Finset ℤ} {L : List ℤ}
    (hL : ∀ x ∈ L, x ∈ A) : L.sum ∈ L.length • A := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]; rw [add_comm xs.length 1, add_nsmul, one_nsmul]
    exact Finset.add_mem_add (hL x List.mem_cons_self)
      (ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
private lemma add_vertexConeInt_mem_coneInt {A : Finset ℤ} {b : ℤ}
    (h0 : 0 ∈ A) (hb : b ∈ A) {p q : ℤ × ℤ}
    (hp : p ∈ coneInt A) (hq : q ∈ vertexConeInt b) : p + q ∈ coneInt A := by
  rcases hp with ⟨h, hp2, hp1⟩; rcases hq with ⟨m, n, rfl⟩
  refine ⟨h + (m + n), by dsimp; omega, ?_⟩
  have hrep : ((n : ℤ) * b) ∈ (m + n) • A := by
    simpa using list_sum_mem_nsmul (A := A) (L := List.replicate m 0 ++ List.replicate n b)
      fun y hy ↦ (List.mem_append.mp hy).elim (fun h ↦ (List.eq_of_mem_replicate h).symm ▸ h0)
        (fun h ↦ (List.eq_of_mem_replicate h).symm ▸ hb)
  rw [add_nsmul]; exact Finset.add_mem_add hp1 hrep
private lemma add_vertexConeInt_mem_residueClassInt {A : Finset ℤ} {b a : ℤ}
    (h0 : 0 ∈ A) (hb : b ∈ A) {p q : ℤ × ℤ}
    (hp : p ∈ residueClassInt A b a) (hq : q ∈ vertexConeInt b) :
    p + q ∈ residueClassInt A b a := by
  rw [mem_residueClassInt_iff] at hp ⊢; refine ⟨add_vertexConeInt_mem_coneInt h0 hb hp.1 hq, ?_⟩
  rcases hq with ⟨m, n, rfl⟩; dsimp
  rw [show p.1 + (n : ℤ) * b - a = (p.1 - a) + b * (n : ℤ) by ring]
  exact dvd_add hp.2 (dvd_mul_right b _)
private lemma coneInt_bounds {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    {p : ℤ × ℤ} (hp : p ∈ coneInt A) : 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 * b := by
  rcases hp with ⟨h, hp2, hp1⟩; rw [hp2]; refine ⟨Nat.cast_nonneg h, ?_⟩; clear hp2
  induction h generalizing p with
  | zero => simp [show p.1 = 0 by simpa using hp1]
  | succ h ih =>
    rw [add_nsmul, one_nsmul] at hp1; obtain ⟨x, hx, y, hy, _⟩ := Finset.mem_add.mp hp1
    have ihx := ih (p := (x, h)) hx; dsimp at ihx
    exact ⟨by linarith [hmin.2 hy], by push_cast; linarith [hmax.2 hy]⟩
private lemma nsmul_finset_mono (n : ℕ) {S T : Finset ℤ} (hST : S ⊆ T) : n • S ⊆ n • T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]; exact Finset.add_subset_add ih hST
private lemma sum_nsmul_mem_nsmul (S : Finset ℤ) (k : ℤ → ℕ) :
    (∑ z ∈ S, (k z : ℤ) * z) ∈ (∑ z ∈ S, k z) • S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert z T hzT ih =>
    rw [Finset.sum_insert hzT, Finset.sum_insert hzT, add_nsmul]
    have hkz : (k z : ℤ) * z ∈ k z • insert z T := by
      simpa using list_sum_mem_nsmul (A := insert z T) (L := List.replicate (k z) z)
        fun y hy ↦ (List.eq_of_mem_replicate hy).symm ▸ Finset.mem_insert_self z T
    exact Finset.add_mem_add hkz (nsmul_finset_mono _ (Finset.subset_insert z T) ih)
private lemma residueClassInt_nonempty {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) : (residueClassInt A b a).Nonempty := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  have hgcdZ : A.gcd (fun z : ℤ ↦ z) = 1 := by
    have hdvd : (A.gcd (fun z : ℤ ↦ z)).natAbs = 1 :=
      Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun z hz ↦
        Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hz))
    have hnorm : normalize (A.gcd (fun z : ℤ ↦ z)) = A.gcd (fun z : ℤ ↦ z) := Finset.normalize_gcd
    rw [← Int.abs_eq_normalize, ← Int.natCast_natAbs, hdvd] at hnorm; exact hnorm.symm
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul A (fun z : ℤ ↦ z); rw [hgcdZ] at hc
  let k : ℤ → ℕ := fun z ↦ ((a * c z) % b).toNat
  have hk_dvd : ∀ z : ℤ, b ∣ ((k z : ℤ) - a * c z) := fun z ↦ by
    rw [show (k z : ℤ) = (a * c z) % b from Int.toNat_of_nonneg (Int.emod_nonneg _ hb_pos.ne')]
    exact ⟨-((a * c z) / b), by have := Int.emod_add_mul_ediv (a * c z) b; linarith⟩
  refine ⟨(∑ z ∈ A, (k z : ℤ) * z, ((∑ z ∈ A, k z : ℕ) : ℤ)),
    mem_residueClassInt_iff.mpr ⟨⟨∑ z ∈ A, k z, rfl, sum_nsmul_mem_nsmul A k⟩, ?_⟩⟩
  have ha_eq : a = ∑ z ∈ A, z * (a * c z) := by
    calc a = a * ∑ z ∈ A, z * c z := by rw [← hc, mul_one]
      _ = ∑ z ∈ A, z * (a * c z) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp; rw [ha_eq, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun z _ ↦ ?_
  rw [show (k z : ℤ) * z - z * (a * c z) = z * ((k z : ℤ) - a * c z) by ring]
  exact dvd_mul_of_dvd_right (hk_dvd z) z

/-! ### Minimal Elements and Virtual Generators -/

private def IsMinimalResidue (A : Finset ℤ) (b a : ℤ) (p : ℤ × ℤ) : Prop :=
  p ∈ residueClassInt A b a ∧ (p.1, p.2 - 1) ∉ coneInt A ∧ (p.1 - b, p.2 - 1) ∉ coneInt A
private lemma exists_minimalResidue_le {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    {p : ℤ × ℤ} (hp : p ∈ residueClassInt A b a) :
    ∃ q : ℤ × ℤ, IsMinimalResidue A b a q ∧ p - q ∈ vertexConeInt b := by
  have hmain : ∀ H : ℕ, ∀ p : ℤ × ℤ, p ∈ residueClassInt A b a → p.2 = (H : ℤ) →
      ∃ q : ℤ × ℤ, IsMinimalResidue A b a q ∧ p - q ∈ vertexConeInt b := by
    intro H; induction H using Nat.strong_induction_on with
    | _ H ih =>
      intro p hp hp2
      by_cases h1 : (p.1, p.2 - 1) ∈ coneInt A
      · have hbnd := (coneInt_bounds hmin hmax h1).1; dsimp at hbnd
        obtain ⟨q, hqmin, hqcone⟩ := ih (H - 1) (by omega) (p.1, p.2 - 1)
          (mem_residueClassInt_iff.mpr ⟨h1, (mem_residueClassInt_iff.mp hp).2⟩) (by dsimp; omega)
        have hstep : p - q = ((p.1, p.2 - 1) - q) + (0, 1) := by ext <;> dsimp <;> ring
        exact ⟨q, hqmin, hstep ▸ add_mem_vertexConeInt hqcone ⟨1, 0, by ext <;> simp⟩⟩
      · by_cases h2 : (p.1 - b, p.2 - 1) ∈ coneInt A
        · have hbnd := (coneInt_bounds hmin hmax h2).1; dsimp at hbnd
          have hres2 : (p.1 - b, p.2 - 1) ∈ residueClassInt A b a := mem_residueClassInt_iff.mpr
            ⟨h2, by
              dsimp; rw [show p.1 - b - a = (p.1 - a) - b by ring]
              exact dvd_sub (mem_residueClassInt_iff.mp hp).2 dvd_rfl⟩
          obtain ⟨q, hqmin, hqcone⟩ :=
            ih (H - 1) (by omega) (p.1 - b, p.2 - 1) hres2 (by dsimp; omega)
          have hstep : p - q = ((p.1 - b, p.2 - 1) - q) + (b, 1) := by ext <;> dsimp <;> ring
          exact ⟨q, hqmin, hstep ▸ add_mem_vertexConeInt hqcone ⟨0, 1, by ext <;> simp⟩⟩
        · exact ⟨p, ⟨hp, h1, h2⟩, (sub_self p).symm ▸ zero_mem_vertexConeInt b⟩
  rcases hp.1 with ⟨H, hp2, _⟩; exact hmain H p hp hp2
private lemma exists_list_of_mem_nsmul {A : Finset ℤ} {M : ℕ} {x : ℤ}
    (hx : x ∈ M • A) : ∃ L : List ℤ, L.length = M ∧ (∀ y ∈ L, y ∈ A) ∧ L.sum = x := by
  induction M generalizing x with
  | zero => exact ⟨[], rfl, by simp, (by simpa using hx : x = 0).symm⟩
  | succ M ih =>
    rw [add_nsmul, one_nsmul] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨L, hlen, hmem, hsum⟩ := ih hu
    refine ⟨v :: L, by simp [hlen], fun y hy ↦ ?_, by simp [hsum, add_comm]⟩
    exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hv) (hmem y)
private lemma residueClassInt_zero_eq_vertexConeInt {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b) (hb_pos : 0 < b) :
    residueClassInt A b 0 = vertexConeInt b := by
  ext p; constructor
  · intro hp; have hbnd := coneInt_bounds hmin hmax hp.1; rcases hp.1 with ⟨M, hp2, _⟩
    rcases (mem_residueClassInt_iff.mp hp).2 with ⟨k, hk⟩; rw [sub_zero] at hk
    have hk0 : 0 ≤ k := by nlinarith
    have hkM : k ≤ M := by nlinarith
    refine ⟨((M : ℤ) - k).toNat, k.toNat, ?_⟩; ext <;> dsimp
    · rw [hk, Int.toNat_of_nonneg hk0, mul_comm]
    · rw [hp2, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hk0]; omega
  · intro hp
    simpa using add_vertexConeInt_mem_residueClassInt hmin.1 hmax.1
      (show (0 : ℤ × ℤ) ∈ residueClassInt A b 0 from ⟨⟨0, rfl, by simp⟩, by simp⟩) hp
private lemma minimalResidue_zero {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hb_pos : 0 < b) {p : ℤ × ℤ} (hp : IsMinimalResidue A b 0 p) : p = (0, 0) := by
  rcases (residueClassInt_zero_eq_vertexConeInt hmin hmax hb_pos) ▸ hp.1 with ⟨m, n, rfl⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne n 0 with rfl | hn
    · ext <;> simp
    · refine False.elim (hp.2.2 ?_)
      convert add_vertexConeInt_mem_coneInt hmin.1 hmax.1 (p := (0, 0))
        ⟨0, rfl, by simp⟩ ⟨0, n - 1, rfl⟩ using 1
      ext <;> dsimp <;> push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hn)] <;> ring
  · refine False.elim (hp.2.1 ?_)
    convert add_vertexConeInt_mem_coneInt hmin.1 hmax.1 (p := (0, 0))
      ⟨0, rfl, by simp⟩ ⟨m - 1, n, rfl⟩ using 1
    ext <;> dsimp <;> push_cast [Nat.cast_sub (Nat.pos_of_ne_zero hm)] <;> ring
private lemma minimalResidue_height_le {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hb_pos : 0 < b) {p : ℤ × ℤ} (hp : IsMinimalResidue A b a p) : p.2 ≤ b - 1 := by
  rcases eq_or_ne (a % b) 0 with ha0 | ha0
  · have hres0 : residueClassInt A b a = residueClassInt A b 0 := by
      ext q; simp only [mem_residueClassInt_iff, sub_zero]
      have hdvd_a : b ∣ a := Int.dvd_of_emod_eq_zero ha0
      exact ⟨fun ⟨hq, hd⟩ ↦ ⟨hq, (show q.1 = (q.1 - a) + a by ring) ▸ dvd_add hd hdvd_a⟩,
        fun ⟨hq, hd⟩ ↦ ⟨hq, dvd_sub hd hdvd_a⟩⟩
    rw [minimalResidue_zero hmin hmax hb_pos ⟨hres0 ▸ hp.1, hp.2⟩]; dsimp; omega
  · rcases hp.1.1 with ⟨M, hp2, hp1⟩; rw [hp2]; by_contra! hgt
    have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb_pos.le
    obtain ⟨L, hlen, hmem, hsum⟩ := exists_list_of_mem_nsmul hp1
    let pref : Fin (M + 1) → ℤ := fun i ↦ (L.take i.1).sum
    let res : Fin (M + 1) → Fin b.toNat := fun i ↦ ⟨(pref i % b).toNat, by
      have := Int.emod_lt_of_pos (pref i) hb_pos
      have := Int.emod_nonneg (pref i) hb_pos.ne'; omega⟩
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt res
      (by simp only [Fintype.card_fin]; omega)
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
    have hmod_eq : pref j % b = pref i % b := by
      simpa [res, Int.toNat_of_nonneg (Int.emod_nonneg _ hb_pos.ne')] using
        congrArg (fun x : Fin b.toNat ↦ (x.1 : ℤ)) hij_eq.symm
    let mid : List ℤ := (L.drop i.1).take (j.1 - i.1); let rest := L.take i.1 ++ L.drop j.1
    have htake_j : L.take j.1 = L.take i.1 ++ mid := by
      dsimp [mid]; rw [← List.take_add]; congr 1; omega
    have hsum_L : L.sum = rest.sum + mid.sum := by
      conv_lhs => rw [← List.take_append_drop j.1 L, htake_j]
      simp [rest, List.sum_append, add_assoc, add_left_comm, add_comm]
    have hlen_mid : mid.length = j.1 - i.1 := by
      dsimp [mid]; rw [List.length_take, List.length_drop, hlen]; omega
    have hlen_rest : rest.length = M - (j.1 - i.1) := by
      dsimp [rest]; rw [List.length_append, List.length_take, List.length_drop, hlen]; omega
    have hpref_j : pref j = pref i + mid.sum := by dsimp [pref]; rw [htake_j, List.sum_append]
    have hdvd_mid : b ∣ mid.sum := ⟨pref j / b - pref i / b, by
      have hj := Int.emod_add_mul_ediv (pref j) b; have hi := Int.emod_add_mul_ediv (pref i) b
      rw [hmod_eq] at hj; linarith⟩
    have hmid_cone : (mid.sum, (mid.length : ℤ)) ∈ coneInt A :=
      ⟨mid.length, rfl, list_sum_mem_nsmul fun y hy ↦
        hmem y (List.mem_of_mem_drop (List.mem_of_mem_take hy))⟩
    have hmid_bnds := coneInt_bounds hmin hmax hmid_cone
    rcases hdvd_mid with ⟨k, hk⟩; dsimp at hmid_bnds
    have hk0 : 0 ≤ k := by nlinarith
    have hk_le : k ≤ mid.length := by nlinarith
    have hrest_cone : (rest.sum, (rest.length : ℤ)) ∈ coneInt A :=
      ⟨rest.length, rfl, list_sum_mem_nsmul fun y hy ↦
        (List.mem_append.mp hy).elim (fun h ↦ hmem y (List.mem_of_mem_take h))
          (fun h ↦ hmem y (List.mem_of_mem_drop h))⟩
    rcases eq_or_lt_of_le hk0 with rfl | hk_pos
    · apply hp.2.1; convert add_vertexConeInt_mem_coneInt hmin.1 hmax.1 hrest_cone
        ⟨j.1 - i.1 - 1, 0, rfl⟩ using 1
      ext <;> dsimp
      · rw [← hsum, hsum_L, hk]; ring
      · rw [hp2, hlen_rest]; omega
    · apply hp.2.2; convert add_vertexConeInt_mem_coneInt hmin.1 hmax.1 hrest_cone
        ⟨(j.1 - i.1) - k.toNat, k.toNat - 1, rfl⟩ using 1
      ext <;> dsimp
      · have := Int.toNat_of_nonneg hk_pos.le
        rw [← hsum, hsum_L, hk, show ((k.toNat - 1 : ℕ) : ℤ) = k - 1 by omega]; ring
      · have := Int.toNat_of_nonneg hk_pos.le; rw [hp2, hlen_rest]; omega

/-- A pair $(g, h) \in \mathbb{N}^2$ is a virtual generator of $\mathcal{S}_a$ if
$\mathcal{S}_a \subseteq (g, h) + \Lambda^+$ and $((g, h) + \Lambda^+) \setminus \mathcal{S}_a$
is finite. -/
def IsVirtualGenerator (A : Finset ℤ) (b a : ℤ) (gh : ℕ × ℕ) : Prop :=
  residueClassInt A b a ⊆ ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b ∧
    ((((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b) \ residueClassInt A b a).Finite
theorem isVirtualGenerator_def (A : Finset ℤ) (b a : ℤ) (gh : ℕ × ℕ) :
    IsVirtualGenerator A b a gh ↔
      residueClassInt A b a ⊆ ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b ∧
        ((((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b) \ residueClassInt A b a).Finite := Iff.rfl
private lemma vray_eventually_mem {A : Finset ℤ} {b a : ℤ} {gh : ℕ × ℕ}
    (hvg : IsVirtualGenerator A b a gh) :
    ∃ k : ℕ, ((gh.1 : ℤ), (gh.2 : ℤ) + (k : ℤ)) ∈ residueClassInt A b a := by
  have hfin := hvg.2.preimage fun (k₁ : ℕ) _ k₂ _
    (hk : ((gh.1 : ℤ), (gh.2 : ℤ) + k₁) = ((gh.1 : ℤ), (gh.2 : ℤ) + k₂)) ↦ by
      have hk2 := congrArg Prod.snd hk; dsimp at hk2; omega
  obtain ⟨k, hk⟩ := Filter.Eventually.exists hfin.compl_mem_cofinite
  exact ⟨k, by by_contra hnot; exact hk ⟨⟨(0, k), ⟨k, 0, by simp⟩, by ext <;> simp⟩, hnot⟩⟩
private lemma dray_eventually_mem {A : Finset ℤ} {b a : ℤ} {gh : ℕ × ℕ}
    (hvg : IsVirtualGenerator A b a gh) :
    ∃ k : ℕ, ((gh.1 : ℤ) + (k : ℤ) * b, (gh.2 : ℤ) + (k : ℤ)) ∈ residueClassInt A b a := by
  have hfin := hvg.2.preimage fun (k₁ : ℕ) _ k₂ _
    (hk : ((gh.1 : ℤ) + k₁ * b, (gh.2 : ℤ) + k₁) = ((gh.1 : ℤ) + k₂ * b, (gh.2 : ℤ) + k₂)) ↦ by
      have hk2 := congrArg Prod.snd hk; dsimp at hk2; omega
  obtain ⟨k, hk⟩ := Filter.Eventually.exists hfin.compl_mem_cofinite
  exact ⟨k, by
    by_contra hnot; exact hk ⟨⟨((k : ℤ) * b, k), ⟨0, k, by simp⟩, by ext <;> simp⟩, hnot⟩⟩
private lemma zero_zero_vadd_eq (S : Set (ℤ × ℤ)) : ((0 : ℤ), (0 : ℤ)) +ᵥ S = S :=
  zero_vadd (ℤ × ℤ) S
private lemma isVirtualGenerator_zero_zero {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b) (hb_pos : 0 < b) :
    IsVirtualGenerator A b 0 (0, 0) := by
  rw [isVirtualGenerator_def, residueClassInt_zero_eq_vertexConeInt hmin hmax hb_pos]
  simp only [Nat.cast_zero, zero_zero_vadd_eq, Set.sdiff_self]
  exact ⟨Set.Subset.rfl, Set.finite_empty⟩

/-- Every $a \in \{0, \dots, b - 1\}$ admits a unique virtual generator $(g_a, h_a)$. -/
theorem existsUnique_virtualGenerator {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    ∃! gh : ℕ × ℕ, IsVirtualGenerator A b a gh := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  have huniq : ∀ gh₁ gh₂ : ℕ × ℕ,
      IsVirtualGenerator A b a gh₁ → IsVirtualGenerator A b a gh₂ → gh₁ = gh₂ := by
    intro gh₁ gh₂ h₁ h₂
    obtain ⟨kv₁, hkv₁⟩ := vray_eventually_mem h₁; obtain ⟨kv₂, hkv₂⟩ := vray_eventually_mem h₂
    have h12 := ((mem_vadd_vertexConeInt_iff hb_pos).mp (h₁.1 hkv₂)).2.1
    have h21 := ((mem_vadd_vertexConeInt_iff hb_pos).mp (h₂.1 hkv₁)).2.1
    have hg_eq : gh₁.1 = gh₂.1 := by dsimp at h12 h21; omega
    obtain ⟨kd₁, hkd₁⟩ := dray_eventually_mem h₁; obtain ⟨kd₂, hkd₂⟩ := dray_eventually_mem h₂
    have hd1 := ((mem_vadd_vertexConeInt_iff hb_pos).mp (h₂.1 hkd₁)).2.2
    have hd2 := ((mem_vadd_vertexConeInt_iff hb_pos).mp (h₁.1 hkd₂)).2.2
    rw [hg_eq] at hd1 hd2; dsimp at hd1 hd2; exact Prod.ext hg_eq (by nlinarith)
  rcases ha0.eq_or_lt with rfl | ha_pos
  · have hz := isVirtualGenerator_zero_zero hmin hmax hb_pos
    exact ⟨(0, 0), hz, fun gh hgh ↦ huniq gh (0, 0) hgh hz⟩
  · classical
    have hparam : ∀ p ∈ residueClassInt A b a,
        ∃ m n : ℕ, p = (a + (n : ℤ) * b, 1 + (m : ℤ) + (n : ℤ)) := fun p hp ↦ by
      have hbnd := coneInt_bounds hmin hmax hp.1
      rcases (mem_residueClassInt_iff.mp hp).2 with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by nlinarith
      have hkp2 : 1 + k ≤ p.2 := by nlinarith
      refine ⟨(p.2 - 1 - k).toNat, k.toNat, ?_⟩; ext <;> dsimp
      · rw [Int.toNat_of_nonneg hk0]; linarith
      · rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hk0]; omega
    obtain ⟨p₀, hp₀⟩ := residueClassInt_nonempty hmin hmax hgcd (a := a)
    obtain ⟨mp₀, np₀, hp₀_eq⟩ := hparam p₀ hp₀
    have hex_n : ∃ n m : ℕ, (a + (n : ℤ) * b, 1 + (m : ℤ) + (n : ℤ)) ∈ residueClassInt A b a :=
      ⟨np₀, mp₀, hp₀_eq ▸ hp₀⟩
    have hex_m : ∃ m n : ℕ, (a + (n : ℤ) * b, 1 + (m : ℤ) + (n : ℤ)) ∈ residueClassInt A b a :=
      ⟨mp₀, np₀, hp₀_eq ▸ hp₀⟩
    let n₀ : ℕ := Nat.find hex_n; let m₀ : ℕ := Nat.find hex_m
    obtain ⟨m₁, hm₁⟩ := Nat.find_spec hex_n; obtain ⟨n₂, hn₂⟩ := Nat.find_spec hex_m
    let g₀ : ℕ := (a + (n₀ : ℤ) * b).toNat; let h₀ : ℕ := 1 + m₀ + n₀
    have hg₀ : (g₀ : ℤ) = a + (n₀ : ℤ) * b := Int.toNat_of_nonneg (by nlinarith)
    have hh₀ : (h₀ : ℤ) = 1 + (m₀ : ℤ) + (n₀ : ℤ) := by omega
    have hvg : IsVirtualGenerator A b a (g₀, h₀) := by
      constructor
      · intro p hp; obtain ⟨m, n, rfl⟩ := hparam p hp
        have hn_ge : n₀ ≤ n := Nat.find_min' hex_n ⟨m, hp⟩
        have hm_ge : m₀ ≤ m := Nat.find_min' hex_m ⟨n, hp⟩
        exact (mem_vadd_vertexConeInt_iff hb_pos).mpr
          ⟨⟨(n : ℤ) - (n₀ : ℤ), by dsimp; rw [hg₀]; ring⟩,
            by dsimp; rw [hg₀]; nlinarith, by dsimp; rw [hg₀, hh₀]; nlinarith⟩
      · let B : Finset (ℤ × ℤ) :=
          ((Finset.range (m₁ + 1)) ×ˢ (Finset.range (n₂ + 1))).image fun mn : ℕ × ℕ ↦
            ((g₀ : ℤ) + (mn.2 : ℤ) * b, (h₀ : ℤ) + (mn.1 : ℤ) + (mn.2 : ℤ))
        refine B.finite_toSet.subset fun q hq ↦ ?_
        rcases hq with ⟨⟨v, ⟨m', n', rfl⟩, rfl⟩, hq_not⟩
        have hm'_lt : m' < m₁ + 1 := by
          by_contra! hm'_ge; apply hq_not
          convert add_vertexConeInt_mem_residueClassInt hmin.1 hmax.1 hm₁
            ⟨m₀ + m' - m₁, n', rfl⟩ using 1
          ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]
          · rw [hg₀]
          · rw [hh₀, Nat.cast_sub (by omega : m₁ ≤ m₀ + m'), Nat.cast_add]; dsimp [n₀, m₀]; ring
        have hn'_lt : n' < n₂ + 1 := by
          by_contra! hn'_ge; apply hq_not
          convert add_vertexConeInt_mem_residueClassInt hmin.1 hmax.1 hn₂
            ⟨m', n₀ + n' - n₂, rfl⟩ using 1
          ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]
          · rw [hg₀, Nat.cast_sub (by omega : n₂ ≤ n₀ + n'), Nat.cast_add]; ring
          · rw [hh₀, Nat.cast_sub (by omega : n₂ ≤ n₀ + n'), Nat.cast_add]; dsimp [n₀, m₀]; ring
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_range, B]
        exact ⟨(m', n'), ⟨hm'_lt, hn'_lt⟩, by ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]; ring⟩
    exact ⟨(g₀, h₀), hvg, fun gh hgh ↦ huniq gh (g₀, h₀) hgh hvg⟩

/-- The unique virtual generator $(g_a, h_a) \in \mathbb{N}^2$ of $\mathcal{S}_a$ when one exists,
defaulting to $(0, 0)$ outside the domain. -/
def virtualGenerator (A : Finset ℤ) (b a : ℤ) : ℕ × ℕ := by
  classical
  exact if h : ∃ gh : ℕ × ℕ, IsVirtualGenerator A b a gh then h.choose else (0, 0)
/-- The canonical `virtualGenerator A b a` satisfies `IsVirtualGenerator` for $0 \le a < b$. -/
theorem isVirtualGenerator_virtualGenerator {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    IsVirtualGenerator A b a (virtualGenerator A b a) := by
  classical
  obtain ⟨gh, hgh, _⟩ := existsUnique_virtualGenerator hmin hmax hgcd ha0 hab
  have hex : ∃ gh : ℕ × ℕ, IsVirtualGenerator A b a gh := ⟨gh, hgh⟩
  unfold virtualGenerator; split_ifs; exact hex.choose_spec
theorem virtualGenerator_eq_iff {A : Finset ℤ} {b a : ℤ} {gh : ℕ × ℕ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    virtualGenerator A b a = gh ↔ IsVirtualGenerator A b a gh := by
  have hvg := isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab
  obtain ⟨_, _, huniq⟩ := existsUnique_virtualGenerator hmin hmax hgcd ha0 hab
  exact ⟨fun h ↦ h ▸ hvg, fun h ↦ (huniq _ hvg).trans (huniq _ h).symm⟩
@[simp, grind =]
theorem virtualGenerator_zero {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) : virtualGenerator A b 0 = (0, 0) := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  exact (virtualGenerator_eq_iff hmin hmax hgcd le_rfl hb_pos).mpr
    (isVirtualGenerator_zero_zero hmin hmax hb_pos)
/-- The extraneous set $E_a = ((g_a, h_a) + \Lambda^+) \setminus \mathcal{S}_a$. -/
def extraneousSet (A : Finset ℤ) (b a : ℤ) : Set (ℤ × ℤ) :=
  ((((virtualGenerator A b a).1 : ℤ), ((virtualGenerator A b a).2 : ℤ)) +ᵥ
    vertexConeInt b) \ residueClassInt A b a
theorem extraneousSet_def (A : Finset ℤ) (b a : ℤ) :
    extraneousSet A b a =
      ((((virtualGenerator A b a).1 : ℤ), ((virtualGenerator A b a).2 : ℤ)) +ᵥ
        vertexConeInt b) \ residueClassInt A b a := by rfl
/-- For every $0 \le a < b$, the extraneous set $E_a$ is finite. -/
theorem finite_extraneousSet {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    (extraneousSet A b a).Finite :=
  (isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab).2
@[simp, grind =]
theorem extraneousSet_zero {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) : extraneousSet A b 0 = ∅ := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  rw [extraneousSet_def, virtualGenerator_zero hmin hmax hgcd,
    residueClassInt_zero_eq_vertexConeInt hmin hmax hb_pos]
  simp only [Nat.cast_zero, zero_zero_vadd_eq, Set.sdiff_self]

/-! ### Worked Example $A = \{0, 1, 7, 8\}$ at Residue $a = 4$ -/

private lemma mem_nsmul_zero_one_seven_eight :
    ∀ {h : ℕ} {x : ℤ}, x ∈ h • ({0, 1, 7, 8} : Finset ℤ) →
      ∃ c₀ c₁ c₇ c₈ : ℕ, c₀ + c₁ + c₇ + c₈ = h ∧ x = (c₁ : ℤ) + 7 * (c₇ : ℤ) + 8 * (c₈ : ℤ)
  | 0, _, hx => ⟨0, 0, 0, 0, rfl, by simpa using hx⟩
  | _ + 1, _, hx => by
    rw [add_nsmul, one_nsmul] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c₀, c₁, c₇, c₈, hsum, rfl⟩ := mem_nsmul_zero_one_seven_eight hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨c₀ + 1, c₁, c₇, c₈, by omega, by omega⟩
    · exact ⟨c₀, c₁ + 1, c₇, c₈, by omega, by omega⟩
    · exact ⟨c₀, c₁, c₇ + 1, c₈, by omega, by omega⟩
    · exact ⟨c₀, c₁, c₇, c₈ + 1, by omega, by omega⟩
/-- For $A = \{0, 1, 7, 8\}$ ($b = 8$), $\mathcal{S}_4 = ((4, 4) + \Lambda^+) \cup
((28, 4) + \Lambda^+)$. -/
theorem residueClassInt_zero_one_seven_eight_four :
    residueClassInt ({0, 1, 7, 8} : Finset ℤ) 8 4 =
      (((4 : ℤ), (4 : ℤ)) +ᵥ vertexConeInt 8) ∪ (((28 : ℤ), (4 : ℤ)) +ᵥ vertexConeInt 8) := by
  ext p; constructor
  · intro hp; rcases mem_residueClassInt_iff.mp hp with ⟨⟨h, hp2, hp1⟩, k, hk⟩
    obtain ⟨c₀, c₁, c₇, c₈, hsum, hx⟩ := mem_nsmul_zero_one_seven_eight hp1
    have h4 : 4 ≤ c₁ ∨ 4 ≤ c₇ := by
      rcases (by omega : c₇ = 0 ∨ c₇ = 1 ∨ c₇ = 2 ∨ c₇ = 3 ∨ 4 ≤ c₇) with
        rfl | rfl | rfl | rfl | hc₇ <;> omega
    exact h4.elim
      (fun _ ↦ Or.inl ((mem_vadd_vertexConeInt_iff (by omega)).mpr
        ⟨⟨k, hk⟩, by dsimp; omega, by dsimp; omega⟩))
      (fun _ ↦ Or.inr ((mem_vadd_vertexConeInt_iff (by omega)).mpr
        ⟨⟨k - 3, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega⟩))
  · have h44 : ((4 : ℤ), (4 : ℤ)) ∈ residueClassInt ({0, 1, 7, 8} : Finset ℤ) 8 4 :=
      mem_residueClassInt_iff.mpr ⟨⟨4, rfl, by
        simpa using list_sum_mem_nsmul (A := {0, 1, 7, 8}) (L := [1, 1, 1, 1]) (by simp)⟩,
        ⟨0, by omega⟩⟩
    have h284 : ((28 : ℤ), (4 : ℤ)) ∈ residueClassInt ({0, 1, 7, 8} : Finset ℤ) 8 4 :=
      mem_residueClassInt_iff.mpr ⟨⟨4, rfl, by
        simpa using list_sum_mem_nsmul (A := {0, 1, 7, 8}) (L := [7, 7, 7, 7]) (by simp)⟩,
        ⟨3, by omega⟩⟩
    rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact add_vertexConeInt_mem_residueClassInt (by simp) (by simp) h44 hv
    · exact add_vertexConeInt_mem_residueClassInt (by simp) (by simp) h284 hv
private lemma sdiff_four_one_zero_one_seven_eight :
    ((((4 : ℤ), (1 : ℤ)) +ᵥ vertexConeInt 8) \
      residueClassInt ({0, 1, 7, 8} : Finset ℤ) 8 4) =
      ({(4, 1), (4, 2), (4, 3), (12, 2), (12, 3), (12, 4), (20, 3), (20, 4), (20, 5)} :
        Set (ℤ × ℤ)) := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_union, residueClassInt_zero_one_seven_eight_four,
    mem_vadd_vertexConeInt_iff (by omega : (0 : ℤ) < 8), Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]; omega
/-- For $A = \{0, 1, 7, 8\}$ ($b = 8$), the virtual generator of $\mathcal{S}_4$ is $(4, 1)$. -/
theorem virtualGenerator_zero_one_seven_eight_four :
    virtualGenerator ({0, 1, 7, 8} : Finset ℤ) 8 4 = (4, 1) := by
  have hmin : IsLeast (({0, 1, 7, 8} : Finset ℤ) : Set ℤ) 0 := ⟨by simp, fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega⟩
  have hmax : IsGreatest (({0, 1, 7, 8} : Finset ℤ) : Set ℤ) 8 := ⟨by simp, fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega⟩
  have hgcd : ({0, 1, 7, 8} : Finset ℤ).gcd Int.natAbs = 1 := by decide
  rw [virtualGenerator_eq_iff hmin hmax hgcd (by omega) (by omega), isVirtualGenerator_def]
  push_cast; refine ⟨fun ⟨x, y⟩ hp ↦ ?_, by rw [sdiff_four_one_zero_one_seven_eight]; simp⟩
  simp only [residueClassInt_zero_one_seven_eight_four, Set.mem_union,
    mem_vadd_vertexConeInt_iff (by omega : (0 : ℤ) < 8)] at hp ⊢; omega
/-- For $A = \{0, 1, 7, 8\}$ ($b = 8$), the extraneous set $E_4$ consists of the nine points
$\{(4, 1), (4, 2), (4, 3), (12, 2), (12, 3), (12, 4), (20, 3), (20, 4), (20, 5)\}$. -/
theorem extraneousSet_zero_one_seven_eight_four :
    extraneousSet ({0, 1, 7, 8} : Finset ℤ) 8 4 =
      {(4, 1), (4, 2), (4, 3), (12, 2), (12, 3), (12, 4), (20, 3), (20, 4), (20, 5)} := by
  rw [extraneousSet_def, virtualGenerator_zero_one_seven_eight_four]
  simpa using sdiff_four_one_zero_one_seven_eight

/-! ### Height Bounds, Tangent Cone Cosets, and Reflection Symmetry -/

/-- The height $h_a$ of any virtual generator $(g_a, h_a)$ satisfies $h_a \le b - 1$. -/
theorem virtualGenerator_height_le {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    ((virtualGenerator A b a).2 : ℤ) ≤ b - 1 := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  obtain ⟨p₀, hp₀⟩ := residueClassInt_nonempty hmin hmax hgcd (a := a)
  obtain ⟨q, hq_min, _⟩ := exists_minimalResidue_le hmin hmax hp₀
  have hq_hbnd : q.2 ≤ b - 1 := minimalResidue_height_le hmin hmax hb_pos hq_min
  obtain ⟨v, ⟨m, n, rfl⟩, hqv⟩ :=
    (isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab).1 hq_min.1
  have hq2 := congrArg Prod.snd hqv; dsimp [HVAdd.hVAdd, VAdd.vadd] at hq2; linarith
/-- Every point $(n, h)$ in the extraneous set $E_a$ has height $h \le 2b - 5$. -/
theorem height_le_two_mul_sub_five_of_mem_extraneousSet {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b)
    {p : ℤ × ℤ} (hp : p ∈ extraneousSet A b a) : p.2 ≤ 2 * b - 5 := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [extraneousSet_zero hmin hmax hgcd] at hp; exact False.elim hp
  · have hvg := isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab
    let gh := virtualGenerator A b a
    obtain ⟨kv, hkv⟩ := vray_eventually_mem hvg
    obtain ⟨q₁, hq₁_min, mv₁, nv₁, hmv₁⟩ := exists_minimalResidue_le hmin hmax hkv
    have hq₁_in := (mem_vadd_vertexConeInt_iff hb_pos).mp (hvg.1 hq₁_min.1)
    have h1 := congrArg Prod.fst hmv₁; dsimp [gh] at h1 hq₁_in
    have hnv₁ : nv₁ = 0 := by nlinarith [hq₁_in.2.1]
    have hq₁_fst : q₁.1 = (gh.1 : ℤ) := by rw [hnv₁] at h1; dsimp [gh]; nlinarith
    have hq₁_hbnd : q₁.2 ≤ b - 1 := minimalResidue_height_le hmin hmax hb_pos hq₁_min
    obtain ⟨kd, hkd⟩ := dray_eventually_mem hvg
    obtain ⟨q₂, hq₂_min, md₂, nd₂, hmd₂⟩ := exists_minimalResidue_le hmin hmax hkd
    have hq₂_in := (mem_vadd_vertexConeInt_iff hb_pos).mp (hvg.1 hq₂_min.1)
    have hd1 := congrArg Prod.fst hmd₂; have hd2 := congrArg Prod.snd hmd₂; dsimp at hd1 hd2
    have hmd₂_zero : md₂ = 0 := by nlinarith [hq₂_in.2.2]
    have hq₂_rel : q₂.1 - (gh.1 : ℤ) = (q₂.2 - (gh.2 : ℤ)) * b := by
      rw [hmd₂_zero] at hd2; dsimp [gh]; nlinarith
    have hq₂_hbnd : q₂.2 ≤ b - 1 := minimalResidue_height_le hmin hmax hb_pos hq₂_min
    have hgh_pos : 1 ≤ (gh.2 : ℤ) := by
      have hq₂_cone_bnd := (coneInt_bounds hmin hmax hq₂_min.1.1).2.2
      rcases (mem_residueClassInt_iff.mp hq₂_min.1).2 with ⟨k₂, hk₂⟩
      linarith [(Nat.cast_nonneg gh.1 : (0 : ℤ) ≤ gh.1), show k₂ ≤ q₂.2 - 1 by nlinarith,
        show q₂.2 - (gh.2 : ℤ) ≤ k₂ by nlinarith]
    rw [extraneousSet_def] at hp; rcases hp with ⟨⟨v, ⟨m', n', rfl⟩, rfl⟩, hp_not⟩
    have hm'_lt : (m' : ℤ) ≤ q₁.2 - (gh.2 : ℤ) - 1 := by
      by_contra! hm'_ge; apply hp_not
      convert add_vertexConeInt_mem_residueClassInt hmin.1 hmax.1 hq₁_min.1
        ⟨((gh.2 : ℤ) + (m' : ℤ) - q₁.2).toNat, n', rfl⟩ using 1
      ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]
      · rw [hq₁_fst]
      · rw [Int.toNat_of_nonneg (by omega)]; ring
    have hn'_lt : (n' : ℤ) ≤ q₂.2 - (gh.2 : ℤ) - 1 := by
      by_contra! hn'_ge; apply hp_not
      convert add_vertexConeInt_mem_residueClassInt hmin.1 hmax.1 hq₂_min.1
        ⟨m', ((gh.2 : ℤ) + (n' : ℤ) - q₂.2).toNat, rfl⟩ using 1
      ext <;> dsimp [HVAdd.hVAdd, VAdd.vadd]
      · rw [Int.toNat_of_nonneg (by omega)]; linarith
      · rw [Int.toNat_of_nonneg (by omega)]; ring
    dsimp [HVAdd.hVAdd, VAdd.vadd]; linarith
/-- The virtual generator $(g_a, h_a)$ of $\mathcal{S}_a$ satisfies $g_a \equiv a \pmod{b}$. -/
theorem dvd_virtualGenerator_fst_sub {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    b ∣ (((virtualGenerator A b a).1 : ℤ) - a) := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  obtain ⟨p₀, hp₀⟩ := residueClassInt_nonempty hmin hmax hgcd (a := a)
  have hp₀_in := (mem_vadd_vertexConeInt_iff hb_pos).mp
    ((isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab).1 hp₀)
  rw [show ((virtualGenerator A b a).1 : ℤ) - a =
    (p₀.1 - a) - (p₀.1 - ((virtualGenerator A b a).1 : ℤ)) by ring]
  exact dvd_sub (mem_residueClassInt_iff.mp hp₀).2 hp₀_in.1
/-- Tangent cone decomposition $T_0(A) = \bigcup_{a = 0}^{b - 1} (g_a + b \cdot \mathbb{N})$. -/
theorem tangentConeInt_zero_eq_iUnion_virtualGenerator {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    tangentConeInt A 0 =
      ⋃ a ∈ Finset.Ico (0 : ℤ) b,
        {x : ℤ | ∃ n : ℕ, x = ((virtualGenerator A b a).1 : ℤ) + b * (n : ℤ)} := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  ext x; simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_ofPred_eq]; constructor
  · intro hx; obtain ⟨h, hx⟩ := mem_tangentConeInt_zero_iff.mp hx
    let a : ℤ := x % b
    have ha0 : 0 ≤ a := Int.emod_nonneg x hb_pos.ne'
    have hab : a < b := Int.emod_lt_of_pos x hb_pos
    have hres : (x, (h : ℤ)) ∈ residueClassInt A b a :=
      mem_residueClassInt_iff.mpr ⟨⟨h, rfl, hx⟩, ⟨x / b, by
        dsimp [a]; have := Int.emod_add_mul_ediv x b; linarith⟩⟩
    obtain ⟨⟨n, hn⟩, hle, _⟩ := (mem_vadd_vertexConeInt_iff hb_pos).mp
      ((isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab).1 hres)
    dsimp at hn hle; have hn0 : 0 ≤ n := by nlinarith
    exact ⟨a, ⟨ha0, hab⟩, n.toNat, by rw [Int.toNat_of_nonneg hn0]; linarith⟩
  · rintro ⟨a, ⟨ha0, hab⟩, n, rfl⟩
    obtain ⟨kv, hkv⟩ := vray_eventually_mem
      (isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab)
    rcases add_vertexConeInt_mem_coneInt hmin.1 hmax.1 hkv.1 ⟨0, n, rfl⟩ with ⟨H, _, hHmem⟩
    exact mem_tangentConeInt_zero_iff.mpr ⟨H, by convert hHmem using 1; dsimp; ring⟩
/-- The residue cosets $g_a + b \cdot \mathbb{N}$ in $T_0(A)$ are pairwise disjoint. -/
theorem pairwiseDisjoint_virtualGenerator_cosets {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    (Finset.Ico (0 : ℤ) b : Set ℤ).PairwiseDisjoint
      (fun a : ℤ ↦ {x : ℤ | ∃ n : ℕ, x = ((virtualGenerator A b a).1 : ℤ) + b * (n : ℤ)}) := by
  have hb_pos : 0 < b := pos_of_isLeast_zero_isGreatest_gcd_one hmin hmax hgcd
  intro a₁ ha₁ a₂ ha₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
  simp only [Finset.mem_coe, Finset.mem_Ico] at ha₁ ha₂
  rintro x ⟨n₁, hx₁⟩ ⟨n₂, hx₂⟩
  rcases dvd_virtualGenerator_fst_sub hmin hmax hgcd ha₁.1 ha₁.2 with ⟨k₁, hk₁⟩
  rcases dvd_virtualGenerator_fst_sub hmin hmax hgcd ha₂.1 ha₂.2 with ⟨k₂, hk₂⟩
  have hdiff : a₁ - a₂ = b * ((k₂ + (n₂ : ℤ)) - (k₁ + (n₁ : ℤ))) := by linarith
  have habs : |a₁ - a₂| < b := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  rcases eq_or_ne ((k₂ + (n₂ : ℤ)) - (k₁ + (n₁ : ℤ))) 0 with hz | hnz
  · rw [hz, mul_zero] at hdiff; exact hne (sub_eq_zero.mp hdiff)
  · have := Int.one_le_abs hnz; rw [hdiff, abs_mul, abs_of_pos hb_pos] at habs; nlinarith
/-- If $\min A = 0$, $\max A = b$, and $\gcd A = 1$, then $b - A$ satisfies the same bounds. -/
theorem reflect_standing_assumptions {A : Finset ℤ} {b : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) :
    IsLeast ((A.image (b - ·) : Finset ℤ) : Set ℤ) 0 ∧
      IsGreatest ((A.image (b - ·) : Finset ℤ) : Set ℤ) b ∧
      (A.image (b - ·)).gcd Int.natAbs = 1 := by
  refine ⟨⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, hmax.1, sub_self b⟩), ?_⟩,
    ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, hmin.1, sub_zero b⟩), ?_⟩, ?_⟩
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; linarith [hmax.2 ha]
  · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; linarith [hmin.2 ha]
  · refine Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun a ha ↦ ?_)
    let d : ℕ := (A.image (b - ·)).gcd Int.natAbs
    have hd1 : (d : ℤ) ∣ b := Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨0, hmin.1, sub_zero b⟩))
    have hd2 : (d : ℤ) ∣ (b - a) := Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    exact Int.ofNat_dvd_left.mp (by rw [show a = b - (b - a) by ring]; exact dvd_sub hd1 hd2)
private lemma nsmul_reflect_eq {A : Finset ℤ} (b : ℤ) (h : ℕ) (x : ℤ) :
    x ∈ h • A.image (b - ·) ↔ (h : ℤ) * b - x ∈ h • A := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]; constructor
    · intro hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      rw [show ((h + 1 : ℕ) : ℤ) * b - (u + (b - a)) = ((h : ℤ) * b - u) + a by push_cast; ring]
      exact Finset.add_mem_add ((ih u).mp hu) ha
    · intro hx; obtain ⟨u, hu, a, ha, hsum⟩ := Finset.mem_add.mp hx
      have hu' := (ih ((h : ℤ) * b - u)).mpr
        (by rw [show (h : ℤ) * b - ((h : ℤ) * b - u) = u by ring]; exact hu)
      rw [show x = ((h : ℤ) * b - u) + (b - a) by push_cast at hsum; linarith]
      exact Finset.add_mem_add hu' (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
/-- Reflection symmetry of virtual generators between $A$ and $b - A$ at $r = (b - a) \bmod b$:
$h'_r = h_a$ and $g'_r = b h_a - g_a$. -/
theorem virtualGenerator_reflect {A : Finset ℤ} {b a : ℤ}
    (hmin : IsLeast (A : Set ℤ) 0) (hmax : IsGreatest (A : Set ℤ) b)
    (hgcd : A.gcd Int.natAbs = 1) (ha0 : 0 ≤ a) (hab : a < b) :
    let gh := virtualGenerator A b a
    let gh' := virtualGenerator (A.image (b - ·)) b ((b - a) % b)
    gh'.2 = gh.2 ∧ (gh'.1 : ℤ) = b * (gh.2 : ℤ) - (gh.1 : ℤ) := by
  obtain ⟨hmin', hmax', hgcd'⟩ := reflect_standing_assumptions hmin hmax hgcd; dsimp only
  rcases ha0.eq_or_lt with rfl | ha_pos
  · rw [show (b - 0) % b = 0 by simp, virtualGenerator_zero hmin hmax hgcd,
      virtualGenerator_zero hmin' hmax' hgcd']; simp
  · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
    let gh := virtualGenerator A b a
    have hvg := isVirtualGenerator_virtualGenerator hmin hmax hgcd ha0 hab
    obtain ⟨kd, hkd⟩ := dray_eventually_mem hvg
    have hkd_bnd := (coneInt_bounds hmin hmax hkd.1).2.2; dsimp at hkd_bnd
    let g' : ℕ := (b * (gh.2 : ℤ) - (gh.1 : ℤ)).toNat
    have hg'_eq : (g' : ℤ) = b * (gh.2 : ℤ) - (gh.1 : ℤ) := Int.toNat_of_nonneg (by nlinarith)
    let Φ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.2 * b - p.1, p.2)
    have hΦ_inv : ∀ p, Φ (Φ p) = p := fun p ↦ by ext <;> dsimp [Φ]; ring
    have hΦ_inj : Function.Injective Φ := Function.LeftInverse.injective hΦ_inv
    have hΦ_res (p : ℤ × ℤ) :
        p ∈ residueClassInt (A.image (b - ·)) b (b - a) ↔ Φ p ∈ residueClassInt A b a := by
      simp only [mem_residueClassInt_iff, mem_coneInt_iff]
      exact ⟨fun ⟨⟨h, hp2, hp1⟩, k, hk⟩ ↦
        ⟨⟨h, hp2, by dsimp [Φ]; rw [hp2]; exact (nsmul_reflect_eq b h p.1).mp hp1⟩,
          ⟨p.2 - 1 - k, by dsimp [Φ]; linarith⟩⟩,
        fun ⟨⟨h, hp2, hp1⟩, k, hk⟩ ↦ by
          dsimp [Φ] at hp2 hp1 hk
          exact ⟨⟨h, hp2, (nsmul_reflect_eq b h p.1).mpr (hp2 ▸ hp1)⟩,
            ⟨p.2 - 1 - k, by linarith⟩⟩⟩
    have hΦ_cone_imp : ∀ {g₁ g₂ : ℤ} {p : ℤ × ℤ}, g₁ + g₂ = b * (gh.2 : ℤ) →
        p ∈ (g₁, (gh.2 : ℤ)) +ᵥ vertexConeInt b → Φ p ∈ (g₂, (gh.2 : ℤ)) +ᵥ vertexConeInt b := by
      rintro g₁ g₂ _ hg ⟨v, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨((m : ℤ) * b, (n + m : ℤ)), ⟨n, m, rfl⟩, ?_⟩
      ext <;> dsimp [Φ, HVAdd.hVAdd, VAdd.vadd]
      · linarith
      · ring
    have hΦ_cone (p : ℤ × ℤ) :
        p ∈ ((g' : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b ↔
          Φ p ∈ ((gh.1 : ℤ), (gh.2 : ℤ)) +ᵥ vertexConeInt b :=
      ⟨hΦ_cone_imp (by linarith), fun h ↦ hΦ_inv p ▸ hΦ_cone_imp (by linarith) h⟩
    have hvg' : IsVirtualGenerator (A.image (b - ·)) b (b - a) (g', gh.2) :=
      ⟨fun p hp ↦ (hΦ_cone p).mpr (hvg.1 ((hΦ_res p).mp hp)),
        (hvg.2.preimage hΦ_inj.injOn).subset fun p hp ↦
          ⟨(hΦ_cone p).mp hp.1, fun h ↦ hp.2 ((hΦ_res p).mpr h)⟩⟩
    rw [(virtualGenerator_eq_iff hmin' hmax' hgcd' (by linarith) (by linarith)).mpr hvg']
    exact ⟨rfl, hg'_eq⟩
private lemma mem_nsmul_zero_two_five :
    ∀ {h : ℕ} {x : ℤ}, x ∈ h • ({0, 2, 5} : Finset ℤ) →
      ∃ c₀ c₂ c₅ : ℕ, c₀ + c₂ + c₅ = h ∧ x = 2 * (c₂ : ℤ) + 5 * (c₅ : ℤ)
  | 0, _, hx => ⟨0, 0, 0, rfl, by simpa using hx⟩
  | _ + 1, _, hx => by
    rw [add_nsmul, one_nsmul] at hx; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c₀, c₂, c₅, hsum, rfl⟩ := mem_nsmul_zero_two_five hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨c₀ + 1, c₂, c₅, by omega, by omega⟩
    · exact ⟨c₀, c₂ + 1, c₅, by omega, by omega⟩
    · exact ⟨c₀, c₂, c₅ + 1, by omega, by omega⟩
/-- Standing assumptions $\min A = 0$, $\max A = 5$, and $\gcd A = 1$ for $A = \{0, 2, 5\}$. -/
theorem standing_zero_two_five :
    IsLeast (({0, 2, 5} : Finset ℤ) : Set ℤ) 0 ∧
      IsGreatest (({0, 2, 5} : Finset ℤ) : Set ℤ) 5 ∧
      ({0, 2, 5} : Finset ℤ).gcd Int.natAbs = 1 := by
  refine ⟨⟨by simp, fun x hx ↦ ?_⟩, ⟨by simp, fun x hx ↦ ?_⟩, by decide⟩ <;>
    (simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx;
     rcases hx with rfl | rfl | rfl <;> omega)
/-- For $A = \{0, 2, 5\}$ ($b = 5$) and $m < 5$, the virtual generator at $(2m) \bmod 5$ is
$(2m, m)$ with empty extraneous set. -/
theorem virtualGenerator_zero_two_five {m : ℕ} (hm : m < 5) :
    virtualGenerator ({0, 2, 5} : Finset ℤ) 5 ((2 * (m : ℤ)) % 5) = (2 * m, m) ∧
      extraneousSet ({0, 2, 5} : Finset ℤ) 5 ((2 * (m : ℤ)) % 5) = ∅ := by
  obtain ⟨hmin, hmax, hgcd⟩ := standing_zero_two_five
  have hres : residueClassInt ({0, 2, 5} : Finset ℤ) 5 ((2 * (m : ℤ)) % 5) =
      ((2 * (m : ℤ)), (m : ℤ)) +ᵥ vertexConeInt 5 := by
    ext p; constructor
    · intro hp; rcases mem_residueClassInt_iff.mp hp with ⟨⟨h, hp2, hp1⟩, k, hk⟩
      obtain ⟨c₀, c₂, c₅, hsum, hx⟩ := mem_nsmul_zero_two_five hp1
      let q : ℤ := (p.1 - 2 * (m : ℤ)) / 5
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        exact (mem_vadd_vertexConeInt_iff (by omega)).mpr
          ⟨⟨q, by dsimp [q]; omega⟩, by dsimp; omega, by dsimp; omega⟩
    · have hgen : ((2 * (m : ℤ)), (m : ℤ)) ∈
          residueClassInt ({0, 2, 5} : Finset ℤ) 5 ((2 * (m : ℤ)) % 5) :=
        mem_residueClassInt_iff.mpr ⟨⟨m, rfl, by
          have hmem := list_sum_mem_nsmul (A := {0, 2, 5}) (L := List.replicate m 2)
            (fun y hy ↦ by simp [List.eq_of_mem_replicate hy])
          simpa [mul_comm] using hmem⟩,
          ⟨(2 * (m : ℤ)) / 5, by have := Int.emod_add_mul_ediv (2 * (m : ℤ)) 5; omega⟩⟩
      rintro ⟨v, hv, rfl⟩; exact add_vertexConeInt_mem_residueClassInt (by simp) (by simp) hgen hv
  have hvg : IsVirtualGenerator ({0, 2, 5} : Finset ℤ) 5 ((2 * (m : ℤ)) % 5) (2 * m, m) := by
    rw [isVirtualGenerator_def]; push_cast; rw [hres, Set.sdiff_self]
    exact ⟨Set.Subset.rfl, Set.finite_empty⟩
  have heq := (virtualGenerator_eq_iff hmin hmax hgcd (by omega) (by omega)).mpr hvg
  refine ⟨heq, ?_⟩; rw [extraneousSet_def, heq]; push_cast; rw [hres, Set.sdiff_self]

/-- Concrete witness for the reflection sign relation of virtual generators on $A = \{0, 2, 5\}$
($b = 5$, $a = 4$): $(g_4, h_4) = (4, 2)$ and $(g'_1, h'_1) = (6, 2)$, so
$g'_{5 - 4} = 6 = 5 h_4 - g_4 \ne -6 = g_4 - 5 h_4$. -/
theorem prop_vgsym_paper_sign_discrepancy :
    let A : Finset ℤ := {0, 2, 5}
    let b : ℤ := 5
    IsLeast (A : Set ℤ) 0 ∧ IsGreatest (A : Set ℤ) b ∧ A.gcd Int.natAbs = 1 ∧
      virtualGenerator A b 4 = (4, 2) ∧
      virtualGenerator (A.image (b - ·)) b (b - 4) = (6, 2) ∧
      ((virtualGenerator (A.image (b - ·)) b (b - 4)).1 : ℤ) ≠
        ((virtualGenerator A b 4).1 : ℤ) - b * ((virtualGenerator A b 4).2 : ℤ) := by
  dsimp only; obtain ⟨hmin, hmax, hgcd⟩ := standing_zero_two_five
  have hvg4 : virtualGenerator ({0, 2, 5} : Finset ℤ) 5 4 = (4, 2) := by
    simpa using (virtualGenerator_zero_two_five (m := 2) (by omega)).1
  have href := virtualGenerator_reflect hmin hmax hgcd (a := 4) (by omega) (by omega)
  dsimp only at href; rw [show (5 - (4 : ℤ)) % 5 = 5 - 4 by decide, hvg4] at href
  have hvg1 : virtualGenerator (({0, 2, 5} : Finset ℤ).image (5 - ·)) 5 (5 - 4) = (6, 2) :=
    Prod.ext (by have := href.2; dsimp at this; omega) href.1
  exact ⟨hmin, hmax, hgcd, hvg4, hvg1, by rw [hvg4, hvg1]; decide⟩

end Papers.arxiv_2009_02140
end
