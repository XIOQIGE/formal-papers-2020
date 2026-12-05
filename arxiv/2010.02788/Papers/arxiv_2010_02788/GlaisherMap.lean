module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Herden, Mark R. Sepanski, Jonathan Stanfill, Cordell C. Hammon, Joel Henningsen,
Henry Ickes, Jorge Marchena Menendez, Taylor Poe, Indalecio Ruiz, and Edward L. Smith,
"Counting the parts divisible by k in all the partitions of n whose parts have multiplicity less
than k", arXiv:2010.02788 (v1), https://arxiv.org/abs/2010.02788v1. Original paper copyright (c)
2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Base-$k$ Glaisher Map on Multisets

This module implements the base-$k$ Glaisher expansion (`glaisherForward`) and contraction
(`glaisherBackward`) on multisets of positive integers (`arXiv:2010.02788v1`, Section 3.2),
establishing that they form mutually inverse operations between multisets with no part divisible
by $k$ and multisets in which every part appears with multiplicity strictly less than $k$.

## Main declarations

* `Papers.arxiv_2010_02788.glaisherForward`: base-$k$ expansion replacing each $x$ of
  multiplicity $m = \sum_j c_j k^j$ ($0 \le c_j < k$) with $c_j$ copies of $k^j x$.
* `Papers.arxiv_2010_02788.glaisherBackward`: inverse contraction replacing each $y = k^j x$
  ($k \nmid x$) with $k^j$ copies of $x$.
* `Papers.arxiv_2010_02788.glaisherForward_sum` and
  `Papers.arxiv_2010_02788.glaisherBackward_sum`: preservation of multiset sum.
* `Papers.arxiv_2010_02788.glaisherForward_pos`,
  `Papers.arxiv_2010_02788.glaisherBackward_pos`,
  `Papers.arxiv_2010_02788.glaisherForward_count_lt`, and
  `Papers.arxiv_2010_02788.glaisherBackward_not_dvd`: positivity, multiplicity-bound, and
  non-divisibility invariants.
* `Papers.arxiv_2010_02788.glaisherBackward_glaisherForward` and
  `Papers.arxiv_2010_02788.glaisherForward_glaisherBackward`: mutual inverse identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2010.02788v1`):
* Section 3.2 (base-$k$ expansion/contraction used in Theorem ):
  `glaisherForward`, `glaisherBackward`, `glaisherBackward_glaisherForward`,
  `glaisherForward_glaisherBackward`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_02788

open Finset Multiset

/-! ### Base-$k$ Decomposition and Multiset Maps -/

/-- Extract the largest power of `k` dividing `y` when `2 ≤ k` and `0 < y`: returns `(j, x)` such
that `y = k ^ j * x` and `¬ k ∣ x`. -/
private def stripBaseK (k y : ℕ) : ℕ × ℕ :=
  if 2 ≤ k then
    if y = 0 then (0, 0)
    else
      let rec go (fuel j x : ℕ) : ℕ × ℕ :=
        match fuel with
        | 0 => (j, x)
        | fuel' + 1 =>
          if k ∣ x then go fuel' (j + 1) (x / k) else (j, x)
      go y 0 y
  else (0, y)

private lemma stripBaseK_go_spec {k : ℕ} (hk : 2 ≤ k) :
    ∀ fuel j x, x ≤ fuel → 0 < x →
      let res := stripBaseK.go k fuel j x
      k ^ res.1 * res.2 = k ^ j * x ∧ ¬ k ∣ res.2
  | 0, _, _, hle, hpos => by omega
  | fuel' + 1, j, x, hle, hpos => by
    unfold stripBaseK.go
    split_ifs with hdvd
    · have hdiv_pos : 0 < x / k := Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
      have hdiv_lt : x / k < x := Nat.div_lt_self hpos (by omega)
      have ih := stripBaseK_go_spec hk fuel' (j + 1) (x / k) (by omega) hdiv_pos
      refine ⟨?_, ih.2⟩
      rw [ih.1, pow_succ, mul_assoc, Nat.mul_div_cancel' hdvd]
    · exact ⟨rfl, hdvd⟩

private lemma stripBaseK_spec {k y : ℕ} (hk : 2 ≤ k) (hy : 0 < y) :
    k ^ (stripBaseK k y).1 * (stripBaseK k y).2 = y ∧ ¬ k ∣ (stripBaseK k y).2 := by
  unfold stripBaseK
  rw [ite_eq_left hk, ite_eq_right hy.ne']
  have h := stripBaseK_go_spec hk y 0 y le_rfl hy
  simpa using h

private lemma stripBaseK_eq_of_eq {k j x : ℕ} (hk : 2 ≤ k) (hx : 0 < x) (hnd : ¬ k ∣ x) :
    stripBaseK k (k ^ j * x) = (j, x) := by
  have hpos : 0 < k ^ j * x := Nat.mul_pos (pow_pos (by omega) j) hx
  obtain ⟨heq, hnd'⟩ := stripBaseK_spec hk hpos
  set j' := (stripBaseK k (k ^ j * x)).1
  set x' := (stripBaseK k (k ^ j * x)).2
  have hjeq : j' = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : k ^ j = k ^ j' * k ^ (j - j') := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j') heq
      have hge1 : 1 ≤ j - j' := by omega
      have hkdvd : k ∣ k ^ (j - j') := dvd_pow_self k (by omega)
      exact hnd' (hcancel ▸ dvd_mul_of_dvd_left hkdvd x)
    · have hpow : k ^ j' = k ^ j * k ^ (j' - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j) heq
      have hkdvd : k ∣ k ^ (j' - j) := dvd_pow_self k (by omega)
      exact hnd (hcancel.symm ▸ dvd_mul_of_dvd_left hkdvd x')
  rw [hjeq] at heq
  have hxeq : x' = x := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j) heq
  exact Prod.ext hjeq hxeq

/-- Base-$k$ Glaisher expansion of a multiset `M`: each distinct base `x` with multiplicity
`m = ∑ j, c_j k^j` (`0 ≤ c_j < k`) is replaced by `c_j` copies of `k^j * x`. -/
def glaisherForward (k : ℕ) (M : Multiset ℕ) : Multiset ℕ :=
  M.toFinset.sum fun x ↦
    (Finset.range (Nat.digits k (M.count x)).length).sum fun j ↦
      Multiset.replicate ((Nat.digits k (M.count x))[j]?.getD 0) (k ^ j * x)

lemma glaisherForward_def (k : ℕ) (M : Multiset ℕ) :
    glaisherForward k M =
      M.toFinset.sum fun x ↦
        (Finset.range (Nat.digits k (M.count x)).length).sum fun j ↦
          Multiset.replicate ((Nat.digits k (M.count x))[j]?.getD 0) (k ^ j * x) := by
  unfold glaisherForward
  rfl

/-- Inverse Glaisher contraction of a multiset `N` of positive integers: each part `y = k^j * x`
with `¬ k ∣ x` is replaced by `k^j` copies of `x`. -/
def glaisherBackward (k : ℕ) (N : Multiset ℕ) : Multiset ℕ :=
  N.bind fun y ↦ Multiset.replicate (k ^ (stripBaseK k y).1) (stripBaseK k y).2

private lemma glaisherBackward_def (k : ℕ) (N : Multiset ℕ) :
    glaisherBackward k N =
      N.bind fun y ↦ Multiset.replicate (k ^ (stripBaseK k y).1) (stripBaseK k y).2 := by
  unfold glaisherBackward
  rfl

private lemma sum_range_getElem?_mul_pow (k : ℕ) (l : List ℕ) :
    ∑ j ∈ Finset.range l.length, l[j]?.getD 0 * k ^ j = Nat.ofDigits k l := by
  induction l with
  | nil => simp
  | cons d t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one,
      List.getElem?_cons_succ, ← ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring

/-- The base-$k$ Glaisher expansion preserves the multiset sum. -/
theorem glaisherForward_sum (k : ℕ) (M : Multiset ℕ) :
    (glaisherForward k M).sum = M.sum := by
  rw [glaisherForward_def, Multiset.sum_sum]
  trans ∑ x ∈ M.toFinset, M.count x * x
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Multiset.sum_sum]
    simp_rw [Multiset.sum_replicate, smul_eq_mul, ← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    rw [sum_range_getElem?_mul_pow, Nat.ofDigits_digits]
  · simp_rw [← smul_eq_mul]
    rw [← Finset.sum_multiset_count]

/-- The base-$k$ Glaisher expansion preserves positivity of parts for `2 ≤ k`. -/
theorem glaisherForward_pos {k : ℕ} (hk : 2 ≤ k) {M : Multiset ℕ}
    (hpos : ∀ x ∈ M, 0 < x) : ∀ y ∈ glaisherForward k M, 0 < y := by
  intro y hy
  rw [glaisherForward_def, Multiset.mem_sum] at hy
  obtain ⟨x, hx, hy⟩ := hy
  rw [Multiset.mem_sum] at hy
  obtain ⟨j, _, hy⟩ := hy
  rw [Multiset.mem_replicate] at hy
  rw [hy.2]
  exact Nat.mul_pos (pow_pos (by omega) j) (hpos x (Multiset.mem_toFinset.mp hx))

private lemma glaisherForward_count {k : ℕ} (hk : 2 ≤ k) {M : Multiset ℕ}
    (hpos : ∀ x ∈ M, 0 < x) (hnd : ∀ x ∈ M, ¬ k ∣ x) {y : ℕ} (hy : 0 < y) :
    (glaisherForward k M).count y =
      (Nat.digits k (M.count (stripBaseK k y).2))[(stripBaseK k y).1]?.getD 0 := by
  have heq_y := (stripBaseK_spec hk hy).1
  set j₀ := (stripBaseK k y).1
  set x₀ := (stripBaseK k y).2
  rw [glaisherForward_def, Multiset.count_sum']
  have hinner : ∀ x ∈ M.toFinset,
      Multiset.count y (∑ j ∈ Finset.range (Nat.digits k (M.count x)).length,
        Multiset.replicate ((Nat.digits k (M.count x))[j]?.getD 0) (k ^ j * x)) =
      if x = x₀ then (Nat.digits k (M.count x₀))[j₀]?.getD 0 else 0 := by
    intro x hx
    rw [Multiset.count_sum']
    have hx_mem : x ∈ M := Multiset.mem_toFinset.mp hx
    have hx_pos : 0 < x := hpos x hx_mem
    have hx_nd : ¬ k ∣ x := hnd x hx_mem
    have huniq : ∀ j, k ^ j * x = y ↔ j = j₀ ∧ x = x₀ := by
      intro j
      constructor
      · intro h
        have hs := stripBaseK_eq_of_eq hk hx_pos hx_nd (j := j)
        rw [h] at hs
        exact ⟨(Prod.mk.inj hs).1.symm, (Prod.mk.inj hs).2.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact heq_y
    split_ifs with hxx
    · subst hxx
      by_cases hj : j₀ < (Nat.digits k (M.count x₀)).length
      · rw [Finset.sum_eq_single j₀]
        · rw [Multiset.count_replicate, ite_eq_left heq_y]
        · intro j _ hne
          rw [Multiset.count_replicate, ite_eq_right]
          intro h
          exact hne ((huniq j).mp h).1
        · intro hnot
          exact absurd (Finset.mem_range.mpr hj) hnot
      · rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
        refine Finset.sum_eq_zero fun j hjm ↦ ?_
        rw [Multiset.count_replicate, ite_eq_right]
        intro h
        have hjeq := ((huniq j).mp h).1
        rw [Finset.mem_range, hjeq] at hjm
        exact hj hjm
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Multiset.count_replicate, ite_eq_right]
      intro h
      exact hxx ((huniq j).mp h).2
  rw [Finset.sum_congr rfl hinner]
  by_cases hx0_mem : x₀ ∈ M.toFinset
  · rw [Finset.sum_ite_eq' M.toFinset x₀, ite_eq_left hx0_mem]
  · rw [Finset.sum_ite_eq' M.toFinset x₀, ite_eq_right hx0_mem]
    have hc0 : M.count x₀ = 0 :=
      Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hx0_mem)
    dsimp only [x₀] at hc0
    rw [hc0, Nat.digits_zero]
    rfl

/-- Every part in `glaisherForward k M` appears with multiplicity strictly less than `k`. -/
theorem glaisherForward_count_lt {k : ℕ} (hk : 2 ≤ k) {M : Multiset ℕ}
    (hpos : ∀ x ∈ M, 0 < x) (hnd : ∀ x ∈ M, ¬ k ∣ x) (y : ℕ) :
    (glaisherForward k M).count y < k := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have h0 : 0 ∉ glaisherForward k M := fun h ↦ (glaisherForward_pos hk hpos 0 h).ne rfl
    rw [Multiset.count_eq_zero.mpr h0]
    omega
  · rw [glaisherForward_count hk hpos hnd hy]
    set l := Nat.digits k (M.count (stripBaseK k y).2)
    set j := (stripBaseK k y).1
    by_cases hj : j < l.length
    · rw [_root_.getElem?_pos l j hj, Option.getD_some]
      exact Nat.digits_lt_base hk (List.getElem_mem hj)
    · rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
      omega

/-- The inverse Glaisher contraction preserves the multiset sum for positive multisets. -/
theorem glaisherBackward_sum {k : ℕ} (hk : 2 ≤ k) {N : Multiset ℕ}
    (hpos : ∀ y ∈ N, 0 < y) : (glaisherBackward k N).sum = N.sum := by
  rw [glaisherBackward_def, Multiset.sum_bind]
  conv_rhs => rw [← Multiset.map_id' N]
  congr 1
  refine Multiset.map_congr rfl fun y hy ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, (stripBaseK_spec hk (hpos y hy)).1]

/-- The inverse Glaisher contraction preserves positivity of parts. -/
theorem glaisherBackward_pos {k : ℕ} (hk : 2 ≤ k) {N : Multiset ℕ}
    (hpos : ∀ y ∈ N, 0 < y) : ∀ x ∈ glaisherBackward k N, 0 < x := by
  intro x hx
  rw [glaisherBackward_def, Multiset.mem_bind] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [Multiset.mem_replicate] at hx
  rw [hx.2]
  have heq := (stripBaseK_spec hk (hpos y hy)).1
  by_contra h0
  have h0' : (stripBaseK k y).2 = 0 := by omega
  rw [h0', mul_zero] at heq
  exact (hpos y hy).ne' heq.symm

/-- Every part of `glaisherBackward k N` is not divisible by `k`. -/
theorem glaisherBackward_not_dvd {k : ℕ} (hk : 2 ≤ k) {N : Multiset ℕ}
    (hpos : ∀ y ∈ N, 0 < y) : ∀ x ∈ glaisherBackward k N, ¬ k ∣ x := by
  intro x hx
  rw [glaisherBackward_def, Multiset.mem_bind] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rw [Multiset.mem_replicate] at hx
  rw [hx.2]
  exact (stripBaseK_spec hk (hpos y hy)).2

private lemma glaisherBackward_count (k : ℕ) (N : Multiset ℕ) {x : ℕ} :
    (glaisherBackward k N).count x =
      ∑ y ∈ N.toFinset.filter (fun y ↦ (stripBaseK k y).2 = x),
        N.count y * k ^ (stripBaseK k y).1 := by
  rw [glaisherBackward_def, Multiset.count_bind, Finset.sum_multiset_map_count, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Multiset.count_replicate]
  split_ifs with h
  · rw [smul_eq_mul]
  · simp

/-- `glaisherBackward k` is a left inverse to `glaisherForward k` on multisets of positive integers
not divisible by `k`. -/
theorem glaisherBackward_glaisherForward {k : ℕ} (hk : 2 ≤ k) {M : Multiset ℕ}
    (hpos : ∀ x ∈ M, 0 < x) (hnd : ∀ x ∈ M, ¬ k ∣ x) :
    glaisherBackward k (glaisherForward k M) = M := by
  ext x
  by_cases hx_pos : 0 < x
  · by_cases hx_nd : ¬ k ∣ x
    · rw [glaisherBackward_count k (glaisherForward k M)]
      set l := Nat.digits k (M.count x)
      have hsub : (glaisherForward k M).toFinset.filter (fun y ↦ (stripBaseK k y).2 = x) ⊆
          (Finset.range l.length).image (fun j ↦ k ^ j * x) := by
        intro y hy
        rw [Finset.mem_filter, Multiset.mem_toFinset] at hy
        have hy_pos : 0 < y := glaisherForward_pos hk hpos y hy.1
        have hcnt := glaisherForward_count hk hpos hnd hy_pos
        rw [hy.2] at hcnt
        have hcnt_pos : 0 < (glaisherForward k M).count y := Multiset.count_pos.mpr hy.1
        rw [hcnt] at hcnt_pos
        have hjlt : (stripBaseK k y).1 < l.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge), Option.getD_none] at hcnt_pos
          omega
        rw [Finset.mem_image]
        exact ⟨(stripBaseK k y).1, Finset.mem_range.mpr hjlt,
          by rw [← hy.2]; exact (stripBaseK_spec hk hy_pos).1⟩
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · have hterm : ∀ j ∈ Finset.range l.length,
              (glaisherForward k M).count (k ^ j * x) * k ^ (stripBaseK k (k ^ j * x)).1 =
              l[j]?.getD 0 * k ^ j := by
            intro j _
            have hpos' : 0 < k ^ j * x := Nat.mul_pos (pow_pos (by omega) j) hx_pos
            rw [glaisherForward_count hk hpos hnd hpos', stripBaseK_eq_of_eq hk hx_pos hx_nd]
          rw [Finset.sum_congr rfl hterm, sum_range_getElem?_mul_pow, Nat.ofDigits_digits]
        · intro a _ b _ hab
          dsimp only at hab
          have h1 := stripBaseK_eq_of_eq hk hx_pos hx_nd (j := a)
          have h2 := stripBaseK_eq_of_eq hk hx_pos hx_nd (j := b)
          rw [hab] at h1
          exact (Prod.mk.inj (h1.symm.trans h2)).1
      · intro y hy hy_not
        rw [Finset.mem_filter, Multiset.mem_toFinset, not_and] at hy_not
        by_cases hmem : y ∈ glaisherForward k M
        · exfalso
          rw [Finset.mem_image] at hy
          have hy_eq : (stripBaseK k y).2 = x := by
            obtain ⟨j, _, rfl⟩ := hy
            exact (Prod.mk.inj (stripBaseK_eq_of_eq hk hx_pos hx_nd)).2
          exact hy_not hmem hy_eq
        · rw [Multiset.count_eq_zero.mpr hmem, zero_mul]
    · push Not at hx_nd
      have h1 : x ∉ glaisherBackward k (glaisherForward k M) := fun h ↦
        glaisherBackward_not_dvd hk (glaisherForward_pos hk hpos) x h hx_nd
      have h2 : x ∉ M := fun h ↦ hnd x h hx_nd
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  · have hx0 : x = 0 := by omega
    subst hx0
    have h1 : 0 ∉ glaisherBackward k (glaisherForward k M) := fun h ↦
      (glaisherBackward_pos hk (glaisherForward_pos hk hpos) 0 h).ne rfl
    have h2 : 0 ∉ M := fun h ↦ (hpos 0 h).ne rfl
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]

/-- `glaisherForward k` is a left inverse to `glaisherBackward k` on multisets of positive
integers whose multiplicities are strictly less than `k`. -/
theorem glaisherForward_glaisherBackward {k : ℕ} (hk : 2 ≤ k) {N : Multiset ℕ}
    (hpos : ∀ y ∈ N, 0 < y) (hlt : ∀ y ∈ N, N.count y < k) :
    glaisherForward k (glaisherBackward k N) = N := by
  ext y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have h1 : 0 ∉ glaisherForward k (glaisherBackward k N) := fun h ↦
      (glaisherForward_pos hk (glaisherBackward_pos hk hpos) 0 h).ne rfl
    have h2 : 0 ∉ N := fun h ↦ (hpos 0 h).ne rfl
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  · rw [glaisherForward_count hk (glaisherBackward_pos hk hpos)
      (glaisherBackward_not_dvd hk hpos) hy]
    set j₀ := (stripBaseK k y).1
    set x₀ := (stripBaseK k y).2
    have hspec := stripBaseK_spec hk hy
    have hx0_pos : 0 < x₀ := by
      by_contra h0
      have h0' : x₀ = 0 := by omega
      dsimp only [x₀] at h0'
      rw [h0', mul_zero] at hspec
      omega
    have hcnt : (glaisherBackward k N).count x₀ =
        ∑ z ∈ N.toFinset.filter (fun z ↦ (stripBaseK k z).2 = x₀),
          N.count z * k ^ (stripBaseK k z).1 :=
      glaisherBackward_count k N
    rw [hcnt]
    set S := N.toFinset.filter (fun z ↦ (stripBaseK k z).2 = x₀)
    have hB_exists : ∃ B : ℕ, j₀ < B ∧ ∀ z ∈ S, (stripBaseK k z).1 < B := by
      refine ⟨max (j₀ + 1) (S.sup (fun z ↦ (stripBaseK k z).1) + 1), by omega, fun z hz ↦ ?_⟩
      have hle : (stripBaseK k z).1 ≤ S.sup (fun w ↦ (stripBaseK k w).1) :=
        Finset.le_sup (f := fun w ↦ (stripBaseK k w).1) hz
      omega
    obtain ⟨B, hjB, hSB⟩ := hB_exists
    have hsum_eq : ∑ z ∈ S, N.count z * k ^ (stripBaseK k z).1 =
        ∑ j ∈ Finset.range B, N.count (k ^ j * x₀) * k ^ j := by
      symm
      have hre : ∑ j ∈ Finset.range B, N.count (k ^ j * x₀) * k ^ j =
          ∑ j ∈ (Finset.range B).filter (fun j ↦ k ^ j * x₀ ∈ N),
            N.count (k ^ j * x₀) * k ^ j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hm
        · rfl
        · rw [Multiset.count_eq_zero.mpr hm, zero_mul]
      rw [hre]
      refine Finset.sum_nbij' (fun j ↦ k ^ j * x₀) (fun z ↦ (stripBaseK k z).1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_filter, Multiset.mem_toFinset]
        exact ⟨hj.2, by rw [stripBaseK_eq_of_eq hk hx0_pos hspec.2 (j := j)]⟩
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_range]
        have hz_mem : z ∈ N := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
        have hz_eq : (stripBaseK k z).2 = x₀ := (Finset.mem_filter.mp hz).2
        refine ⟨hSB z hz, ?_⟩
        rw [← hz_eq, (stripBaseK_spec hk (hpos z hz_mem)).1]
        exact hz_mem
      · intro j _
        exact congrArg Prod.fst (stripBaseK_eq_of_eq hk hx0_pos hspec.2)
      · intro z hz
        have hz_mem : z ∈ N := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
        have hz_eq : (stripBaseK k z).2 = x₀ := (Finset.mem_filter.mp hz).2
        rw [← hz_eq]
        exact (stripBaseK_spec hk (hpos z hz_mem)).1
      · intro j _
        rw [stripBaseK_eq_of_eq hk hx0_pos hspec.2]
    rw [hsum_eq]
    have hgetD_sum : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j < m, f j < k) → ∀ j < m,
        (Nat.digits k (∑ i ∈ Finset.range m, f i * k ^ i))[j]?.getD 0 = f j := by
      intro m
      induction m with
      | zero => intro _ _ j hj; omega
      | succ m ih =>
        intro f hf j hj
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one]
        have hsum_mul : ∑ x ∈ Finset.range m, f (x + 1) * k ^ (x + 1) =
            k * ∑ x ∈ Finset.range m, f (x + 1) * k ^ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pow_succ]; ring
        rw [hsum_mul, add_comm]
        set Q := ∑ x ∈ Finset.range m, f (x + 1) * k ^ x
        set r := f 0
        have hr : r < k := hf 0 (by omega)
        by_cases hzero : r + k * Q = 0
        · have hr0 : r = 0 := by omega
          have hQ0 : Q = 0 := by
            have hkQ : k * Q = 0 := by omega
            exact (Nat.mul_eq_zero.mp hkQ).resolve_left (by omega)
          rw [hzero, Nat.digits_zero]
          rcases j with _ | j'
          · simpa using hr0.symm
          · have hfj : f (j' + 1) = 0 := by
              have hle : f (j' + 1) * k ^ j' ≤ Q :=
                Finset.single_le_sum (f := fun x ↦ f (x + 1) * k ^ x)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
              rw [hQ0] at hle
              have hmul0 : f (j' + 1) * k ^ j' = 0 := by omega
              exact (Nat.mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero j' (by omega))
            simpa using hfj.symm
        · have hdig : Nat.digits k (r + k * Q) = r :: Nat.digits k Q := by
            rw [Nat.digits_def' hk (Nat.pos_of_ne_zero hzero)]
            have hmod : (r + k * Q) % k = r := by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
            have hdiv : (r + k * Q) / k = Q := by
              rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
            rw [hmod, hdiv]
          rw [hdig]
          rcases j with _ | j'
          · simp only [List.getElem?_cons_zero, Option.getD_some]
            rfl
          · simp only [List.getElem?_cons_succ]
            exact ih (fun i ↦ f (i + 1)) (fun i hi ↦ hf (i + 1) (by omega)) j' (by omega)
    have hlt_f : ∀ j < B, N.count (k ^ j * x₀) < k := by
      intro j _
      by_cases hm : k ^ j * x₀ ∈ N
      · exact hlt _ hm
      · rw [Multiset.count_eq_zero.mpr hm]; omega
    rw [hgetD_sum B (fun j ↦ N.count (k ^ j * x₀)) hlt_f j₀ hjB, hspec.1]

end Papers.arxiv_2010_02788
