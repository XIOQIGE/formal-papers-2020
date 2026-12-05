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

public import Papers.arxiv_2004_07598.IntervalFunction
public import Papers.arxiv_2004_07598.Defs

import Papers.arxiv_2004_07598.QuadraticPhase

/-!
# Cyclic-Interval Decomposition of 4-AP Slices of `gowersF`

This module proves a general cyclic-interval decomposition theorem for $\{-1, 0, 1\}$-valued
functions on `ZMod N` without direct sign jumps, and applies it to the fixed-step slices $F_d(x)$
and fixed-basepoint slices $F_x(d)$ of $F(x) F(x + d) F(x + 2d) F(x + 3d)$ from Section 2 of
W. T. Gowers, *A uniform set with fewer than expected arithmetic progressions of length 4*
(`arXiv:2004.07598v2`):

1. **General no-sign-jump cyclic-interval decomposition**:
   Any function $h : \mathbb{Z}_N \to \{-1, 0, 1\}$ taking the value $0$ at some point and having no
   adjacent $+1$ to $-1$ sign jumps decomposes as a $\pm 1$-combination of pairwise disjoint
   cyclic intervals on which $h$ is nowhere zero, with the number of intervals bounded by
   `leftTransitionCount h` (`cyclic_interval_decomp_of_no_sign_jump`).
2. **Cyclic-interval preimages under progression steps**:
   For any `r > 0` and any `x, a : ZMod N`, at most `r` values of `d : ZMod N` satisfy
   `x + r * d ∈ cyclicInterval a r`, unconditionally across all moduli `N ≥ 1` (including when
   $\gcd(r, N) > 1$) (`card_filter_add_mul_mem_cyclicInterval_le`).
3. **Interval decompositions of $F_d$ and $F_x$**:
   For `6000 ≤ N`, every slice `x ↦ F x * F (x + d) * F (x + 2d) * F (x + 3d)` decomposes into at
   most `256` disjoint cyclic intervals of length at most `gowersBlockLen N`
   (`exists_interval_decomp_gowersF_d`), and every slice
   `d ↦ F x * F (x + d) * F (x + 2d) * F (x + 3d)` decomposes into at most `384` disjoint cyclic
   intervals of length at most `gowersBlockLen N` (`exists_interval_decomp_gowersF_x`).

## Main declarations

* `leftTransitionCount`, `cyclic_interval_decomp_of_no_sign_jump`,
  `isSignedIntervalComb_of_no_sign_jump`:
  general cyclic-interval decomposition of no-sign-jump $\{-1, 0, 1\}$ functions on `ZMod N`.
* `card_filter_add_mul_mem_cyclicInterval_le`:
  universal preimage bound `#{d | x + r * d ∈ cyclicInterval a r} ≤ r`.
* `card_gowersF_starts_le`, `card_gowersF_sub_nat_starts_le`:
  left-transition counts for `gowersF` and its `r`-shifted progression slices.
* `exists_interval_decomp_gowersF_d`, `exists_interval_decomp_gowersF_x`:
  $256$-interval decomposition of $F_d$ and $384$-interval decomposition of $F_x$.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 2, Lemma 4, lines 348–357 (slice $F_d$ as $\pm 1$-sum of at most $4 \times 64 = 256$
    disjoint intervals): `exists_interval_decomp_gowersF_d`.
  - Section 2, Lemma 4, lines 360–370 (slice $F_x$ as $\pm 1$-sum of at most
    $(1 + 2 + 3) \times 64 = 384$ disjoint intervals): `exists_interval_decomp_gowersF_x`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### General Cyclic-Interval Decomposition of No-Sign-Jump Functions -/

section GeneralDecomposition

/-- Number of left-transitions `y : ZMod N` where `h y ≠ 0` and `h (y - 1) = 0`. -/
noncomputable def leftTransitionCount {N : ℕ} [NeZero N] (h : ZMod N → ℝ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun y : ZMod N ↦ h y ≠ 0 ∧ h (y - 1) = 0)

private lemma leftTransitionCount_eq_card_filter {N : ℕ} [NeZero N] (h : ZMod N → ℝ)
    [DecidablePred fun y : ZMod N ↦ h y ≠ 0 ∧ h (y - 1) = 0] :
    leftTransitionCount h = #(Finset.univ.filter fun y : ZMod N ↦ h y ≠ 0 ∧ h (y - 1) = 0) := by
  unfold leftTransitionCount
  convert rfl

private lemma add_nat_ne_of_lt {N : ℕ} (y₀ : ZMod N) {j₁ j₂ : ℕ}
    (h1 : j₁ < N) (h2 : j₂ < N) (hne : j₁ ≠ j₂) :
    y₀ + (j₁ : ZMod N) ≠ y₀ + (j₂ : ZMod N) := by
  intro heq
  have hcast : (j₁ : ZMod N) = (j₂ : ZMod N) := add_left_cancel heq
  have hval : j₁ = j₂ := by
    rw [← ZMod.val_natCast_of_lt h1, hcast, ZMod.val_natCast_of_lt h2]
  exact hne hval

private lemma cyclicInterval_add_eq_image {N : ℕ} (y₀ : ZMod N) (s n : ℕ) (hsn : s ≤ n) :
    cyclicInterval (y₀ + (s : ZMod N)) (n - s) =
      (Finset.Ico s n).image (fun j : ℕ ↦ y₀ + (j : ZMod N)) := by
  ext z
  simp only [mem_cyclicInterval_iff, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨s + k, ⟨Nat.le_add_right s k, by omega⟩, ?_⟩
    push_cast
    ring
  · rintro ⟨j, ⟨hs, hn⟩, rfl⟩
    refine ⟨j - s, by omega, ?_⟩
    have hadd : s + (j - s) = j := by omega
    calc
      y₀ + (s : ZMod N) + ((j - s : ℕ) : ZMod N) = y₀ + ((s + (j - s) : ℕ) : ZMod N) := by
        push_cast
        ring
      _ = y₀ + (j : ZMod N) := by rw [hadd]

private lemma no_jump_run_const {N : ℕ} (h : ZMod N → ℝ)
    (hno : ∀ y : ZMod N, h (y - 1) ≠ 0 → h y ≠ 0 → h y = h (y - 1))
    (y₀ : ZMod N) {s n : ℕ}
    (hrun : ∀ j, s ≤ j → j < n → h (y₀ + (j : ZMod N)) ≠ 0) :
    ∀ j, s ≤ j → j < n → h (y₀ + (j : ZMod N)) = h (y₀ + (s : ZMod N)) := by
  intro j hle hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_lt : s + m < n := by omega
    have ih_eq := ih (Nat.le_add_right s m) hm_lt
    have hprev_ne : h (y₀ + ((s + m : ℕ) : ZMod N)) ≠ 0 :=
      hrun (s + m) (Nat.le_add_right s m) hm_lt
    have hcur_ne : h (y₀ + ((s + (m + 1) : ℕ) : ZMod N)) ≠ 0 :=
      hrun (s + (m + 1)) (Nat.le_add_right s (m + 1)) hlt
    have hstep :
        y₀ + ((s + (m + 1) : ℕ) : ZMod N) - 1 = y₀ + ((s + m : ℕ) : ZMod N) := by
      push_cast
      ring
    rw [hno _ (hstep ▸ hprev_ne) hcur_ne, hstep, ih_eq]

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.length_cons,
      Fin.val_zero, Fin.val_succ]
    rw [ih]
    rfl

private lemma pairwise_fin_of_list_pairwise {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {L : List α} (hL : L.Pairwise R) :
    Pairwise fun i j : Fin L.length ↦ R L[i.1] L[j.1] := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact List.pairwise_iff_getElem.mp hL i.1 j.1 i.2 j.2 hlt
  · exact hsym _ _ (List.pairwise_iff_getElem.mp hL j.1 i.1 j.2 i.2 hlt)

private lemma cyclic_interval_decomp_prefix {N : ℕ} [NeZero N] (h : ZMod N → ℝ)
    (hval : ∀ y : ZMod N, h y ∈ ({-1, 0, 1} : Set ℝ))
    (hno : ∀ y : ZMod N, h (y - 1) ≠ 0 → h y ≠ 0 → h y = h (y - 1))
    (y₀ : ZMod N) (h0 : h y₀ = 0) :
    ∀ (n : ℕ), n ≤ N → h (y₀ + (n : ZMod N)) = 0 →
      ∃ L : List (Finset (ZMod N) × ℝ),
        L.length ≤
          #(by classical exact Finset.univ.filter fun y : ZMod N ↦
            (∃ j < n, y = y₀ + (j : ZMod N)) ∧ h y ≠ 0 ∧ h (y - 1) = 0) ∧
        L.Pairwise (fun p q ↦ Disjoint p.1 q.1) ∧
        (∀ p ∈ L, ∃ (a : ZMod N) (len : ℕ), len ≤ N ∧ p.1 = cyclicInterval a len ∧
          p.1 ⊆ (Finset.range n).image (fun j : ℕ ↦ y₀ + (j : ZMod N)) ∧
          p.2 ∈ ({-1, 1} : Set ℝ) ∧
          ∀ j < len, h (a + (j : ZMod N)) ≠ 0) ∧
        ∀ j < n, h (y₀ + (j : ZMod N)) =
          (L.map fun p ↦ p.2 * (p.1 : Set (ZMod N)).indicator 1 (y₀ + (j : ZMod N))).sum := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN hun
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨[], by simp, List.Pairwise.nil, by simp, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · by_cases hlast : h (y₀ + ((n - 1 : ℕ) : ZMod N)) = 0
      · rcases ih (n - 1) (by omega) (by omega) hlast with ⟨L, hlen, hpair, hprop, hsum⟩
        refine ⟨L, ?_, hpair, ?_, ?_⟩
        · refine hlen.trans (Finset.card_le_card fun y hy ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rcases hy with ⟨⟨j, hj, rfl⟩, hne, hprev⟩
          exact ⟨⟨j, by omega, rfl⟩, hne, hprev⟩
        · intro p hp
          rcases hprop p hp with ⟨a, len, hlenN, hI, hsub, hε, hne⟩
          refine ⟨a, len, hlenN, hI, hsub.trans (Finset.image_subset_image ?_), hε, hne⟩
          intro j hj
          rw [Finset.mem_range] at hj ⊢
          omega
        · intro j hj
          rcases lt_or_eq_of_le (show j ≤ n - 1 by omega) with hj' | hj'
          · exact hsum j hj'
          · rw [hj', hlast]
            symm
            refine List.sum_eq_zero fun x hx ↦ ?_
            rcases List.mem_map.mp hx with ⟨p, hpL, rfl⟩
            rcases hprop p hpL with ⟨_, _, _, _, hsub, _, _⟩
            have hnot : y₀ + ((n - 1 : ℕ) : ZMod N) ∉ (p.1 : Set (ZMod N)) := by
              intro hmem
              rcases Finset.mem_image.mp (hsub (Finset.mem_coe.mp hmem)) with ⟨j', hj', heq⟩
              rw [Finset.mem_range] at hj'
              exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq
            simp [hnot]
      · let P : ℕ → Prop := fun m ↦ ∀ j, m ≤ j → j < n → h (y₀ + (j : ZMod N)) ≠ 0
        have hex : ∃ m, P m :=
          ⟨n - 1, fun j hle hlt ↦ by
            have hj_eq : j = n - 1 := by omega
            rwa [hj_eq]⟩
        let s : ℕ := Nat.find hex
        have hs_spec : P s := Nat.find_spec hex
        have hs_le : s ≤ n - 1 := Nat.find_min' hex fun j hle hlt ↦ by
          have hj_eq : j = n - 1 := by omega
          rwa [hj_eq]
        have hs_lt : s < n := by omega
        have hs_pos : 0 < s := by
          by_contra hs0
          have hs_eq : s = 0 := by omega
          have h0_ne : h (y₀ + ((0 : ℕ) : ZMod N)) ≠ 0 := hs_spec 0 (by omega) hn_pos
          simp only [Nat.cast_zero, add_zero] at h0_ne
          exact h0_ne h0
        have hus_prev : h (y₀ + ((s - 1 : ℕ) : ZMod N)) = 0 := by
          by_contra hne
          have hP_prev : P (s - 1) := by
            intro j hj_ge hj_lt
            rcases eq_or_lt_of_le hj_ge with rfl | hgt
            · exact hne
            · exact hs_spec j (by omega) hj_lt
          exact Nat.find_min hex (show s - 1 < s by omega) hP_prev
        rcases ih (s - 1) (by omega) (by omega) hus_prev with ⟨L', hlen', hpair', hprop', hsum'⟩
        let I_new : Finset (ZMod N) := cyclicInterval (y₀ + (s : ZMod N)) (n - s)
        let ε_new : ℝ := h (y₀ + (s : ZMod N))
        have hI_new_eq : I_new = (Finset.Ico s n).image (fun j : ℕ ↦ y₀ + (j : ZMod N)) :=
          cyclicInterval_add_eq_image y₀ s n (by omega)
        have hI_new_sub : I_new ⊆ (Finset.range n).image (fun j : ℕ ↦ y₀ + (j : ZMod N)) := by
          rw [hI_new_eq]
          refine Finset.image_subset_image fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [Finset.mem_range]
          omega
        have hε_ne : ε_new ≠ 0 := hs_spec s le_rfl hs_lt
        have hε_sign : ε_new ∈ ({-1, 1} : Set ℝ) := by
          have hs := hval (y₀ + (s : ZMod N))
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
          rcases hs with h1 | h0 | h1
          · exact Or.inl h1
          · exact absurd h0 hε_ne
          · exact Or.inr h1
        refine ⟨(I_new, ε_new) :: L', ?_, ?_, ?_, ?_⟩
        · let ys : ZMod N := y₀ + (s : ZMod N)
          let filtPrev : Finset (ZMod N) := Finset.univ.filter fun y : ZMod N ↦
            (∃ j < s - 1, y = y₀ + (j : ZMod N)) ∧ h y ≠ 0 ∧ h (y - 1) = 0
          let filtCur : Finset (ZMod N) := Finset.univ.filter fun y : ZMod N ↦
            (∃ j < n, y = y₀ + (j : ZMod N)) ∧ h y ≠ 0 ∧ h (y - 1) = 0
          have hys_mem : ys ∈ filtCur := by
            simp only [filtCur, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨s, hs_lt, rfl⟩, hε_ne, ?_⟩
            have hstep : ys - 1 = y₀ + ((s - 1 : ℕ) : ZMod N) := by
              have hs1 : 1 ≤ s := hs_pos
              dsimp only [ys]
              rw [Nat.cast_sub hs1, Nat.cast_one]
              ring
            rwa [hstep]
          have hys_not : ys ∉ filtPrev := by
            intro hmem
            simp only [filtPrev, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases hmem.1 with ⟨j, hj, heq⟩
            exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq.symm
          have hsub_ins : insert ys filtPrev ⊆ filtCur := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hys_mem
            · simp only [filtPrev, filtCur, Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
              rcases hy' with ⟨⟨j, hj, rfl⟩, hne, hprev⟩
              exact ⟨⟨j, by omega, rfl⟩, hne, hprev⟩
          have hcard_prev :
              #(by classical exact Finset.univ.filter fun y : ZMod N ↦
                (∃ j < s - 1, y = y₀ + (j : ZMod N)) ∧ h y ≠ 0 ∧ h (y - 1) = 0) = #filtPrev := by
            convert rfl
          have hcard_cur :
              #filtCur = #(by classical exact Finset.univ.filter fun y : ZMod N ↦
                (∃ j < n, y = y₀ + (j : ZMod N)) ∧ h y ≠ 0 ∧ h (y - 1) = 0) := by
            convert rfl
          rw [hcard_prev] at hlen'
          rw [← hcard_cur]
          calc
            ((I_new, ε_new) :: L').length = L'.length + 1 := rfl
            _ ≤ #filtPrev + 1 := Nat.add_le_add_right hlen' 1
            _ = #(insert ys filtPrev) := (Finset.card_insert_of_notMem hys_not).symm
            _ ≤ #filtCur := Finset.card_le_card hsub_ins
        · rw [List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, hpair'⟩
          rcases hprop' q hq with ⟨_, _, _, _, hq_sub, _, _⟩
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rw [hI_new_eq] at hz1
          rcases Finset.mem_image.mp hz1 with ⟨j1, hj1, rfl⟩
          rcases Finset.mem_image.mp (hq_sub hz2) with ⟨j2, hj2, heq⟩
          rw [Finset.mem_Ico] at hj1
          rw [Finset.mem_range] at hj2
          exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq.symm
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨y₀ + (s : ZMod N), n - s, by omega, rfl, hI_new_sub, hε_sign, ?_⟩
            intro j hj
            have hadd : y₀ + (s : ZMod N) + (j : ZMod N) = y₀ + ((s + j : ℕ) : ZMod N) := by
              push_cast
              ring
            rw [hadd]
            exact hs_spec (s + j) (by omega) (by omega)
          · rcases hprop' p hp' with ⟨a, len, hlenN, hI, hsub, hε, hne⟩
            refine ⟨a, len, hlenN, hI, hsub.trans (Finset.image_subset_image ?_), hε, hne⟩
            intro j hj
            rw [Finset.mem_range] at hj ⊢
            omega
        · intro j hj
          rw [List.map_cons, List.sum_cons]
          by_cases hj_lt : j < s - 1
          · have hnot : y₀ + (j : ZMod N) ∉ (I_new : Set (ZMod N)) := by
              intro hmem
              rw [Finset.mem_coe, hI_new_eq] at hmem
              rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
              rw [Finset.mem_Ico] at hj'
              exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq.symm
            rw [Set.indicator_of_notMem hnot, mul_zero, zero_add, hsum' j hj_lt]
          · by_cases hj_eq : j = s - 1
            · rw [hj_eq, hus_prev]
              have hnot_new : y₀ + ((s - 1 : ℕ) : ZMod N) ∉ (I_new : Set (ZMod N)) := by
                intro hmem
                rw [Finset.mem_coe, hI_new_eq] at hmem
                rcases Finset.mem_image.mp hmem with ⟨j', hj', heq⟩
                rw [Finset.mem_Ico] at hj'
                exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq.symm
              have hrest0 :
                  (L'.map fun p ↦ p.2 * (p.1 : Set (ZMod N)).indicator 1
                    (y₀ + ((s - 1 : ℕ) : ZMod N))).sum = 0 := by
                refine List.sum_eq_zero fun x hx ↦ ?_
                rcases List.mem_map.mp hx with ⟨p, hpL', rfl⟩
                rcases hprop' p hpL' with ⟨_, _, _, _, hsub, _, _⟩
                have hnot : y₀ + ((s - 1 : ℕ) : ZMod N) ∉ (p.1 : Set (ZMod N)) := by
                  intro hmem
                  rcases Finset.mem_image.mp (hsub (Finset.mem_coe.mp hmem)) with ⟨j', hj', heq⟩
                  rw [Finset.mem_range] at hj'
                  exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq
                simp [hnot]
              rw [Set.indicator_of_notMem hnot_new, mul_zero, zero_add, hrest0]
            · have hs_le_j : s ≤ j := by omega
              have hmem_new : y₀ + (j : ZMod N) ∈ (I_new : Set (ZMod N)) := by
                rw [Finset.mem_coe, hI_new_eq]
                exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hs_le_j, hj⟩, rfl⟩
              have hrest0 :
                  (L'.map fun p ↦ p.2 * (p.1 : Set (ZMod N)).indicator 1
                    (y₀ + (j : ZMod N))).sum = 0 := by
                refine List.sum_eq_zero fun x hx ↦ ?_
                rcases List.mem_map.mp hx with ⟨p, hpL', rfl⟩
                rcases hprop' p hpL' with ⟨_, _, _, _, hsub, _, _⟩
                have hnot : y₀ + (j : ZMod N) ∉ (p.1 : Set (ZMod N)) := by
                  intro hmem
                  rcases Finset.mem_image.mp (hsub (Finset.mem_coe.mp hmem)) with ⟨j', hj', heq⟩
                  rw [Finset.mem_range] at hj'
                  exact add_nat_ne_of_lt y₀ (by omega) (by omega) (by omega) heq
                simp [hnot]
              rw [Set.indicator_of_mem hmem_new, Pi.one_apply, mul_one, hrest0, add_zero]
              exact no_jump_run_const h hno y₀ hs_spec j hs_le_j hj

/-- General cyclic-interval decomposition for any $\{-1, 0, 1\}$-valued function `h : ZMod N → ℝ`
(`NeZero N`) that vanishes at some point and has no direct $+1$ to $-1$ sign jumps: `h` is a
$\pm 1$-linear combination of at most `leftTransitionCount h` pairwise disjoint cyclic intervals on
each of which `h` is everywhere nonzero. -/
theorem cyclic_interval_decomp_of_no_sign_jump {N : ℕ} [NeZero N] (h : ZMod N → ℝ)
    (hval : ∀ y : ZMod N, h y ∈ ({-1, 0, 1} : Set ℝ))
    (hzero : ∃ y₀ : ZMod N, h y₀ = 0)
    (hno : ∀ y : ZMod N, h (y - 1) ≠ 0 → h y ≠ 0 → h y = h (y - 1)) :
    ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
      k ≤ leftTransitionCount h ∧
      Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (∀ i, IsCyclicInterval (I i)) ∧
      (∀ i, ∃ (a : ZMod N) (len : ℕ), len ≤ N ∧ I i = cyclicInterval a len ∧
        ∀ j < len, h (a + (j : ZMod N)) ≠ 0) ∧
      (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
      ∀ y : ZMod N, h y = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 y := by
  classical
  rcases hzero with ⟨y₀, hy₀⟩
  have hN_eq : h (y₀ + (N : ZMod N)) = 0 := by simpa using hy₀
  rcases cyclic_interval_decomp_prefix h hval hno y₀ hy₀ N le_rfl hN_eq with
    ⟨L, hlen, hpair, hprop, hsum⟩
  refine ⟨L.length, fun i ↦ L[i.1].1, fun i ↦ L[i.1].2, ?_,
    pairwise_fin_of_list_pairwise (fun _ _ hd ↦ hd.symm) hpair, ?_, ?_, ?_, ?_⟩
  · rw [leftTransitionCount_eq_card_filter]
    refine hlen.trans (Finset.card_le_card fun y hy ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  · intro i
    rcases hprop L[i.1] (List.getElem_mem i.2) with ⟨a, len, hlenN, hI, _, _, _⟩
    exact isCyclicInterval_iff.mpr ⟨a, len, hlenN, hI⟩
  · intro i
    rcases hprop L[i.1] (List.getElem_mem i.2) with ⟨a, len, hlenN, hI, _, _, hne⟩
    exact ⟨a, len, hlenN, hI, hne⟩
  · intro i
    rcases hprop L[i.1] (List.getElem_mem i.2) with ⟨_, _, _, _, _, hε, _⟩
    exact hε
  · intro y
    have hy_j : ∃ j < N, y = y₀ + (j : ZMod N) :=
      ⟨(y - y₀).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    rcases hy_j with ⟨j, hj, rfl⟩
    rw [hsum j hj, list_map_sum_eq_fin_sum]

/-- `IsSignedIntervalComb` corollary of `cyclic_interval_decomp_of_no_sign_jump`. -/
theorem isSignedIntervalComb_of_no_sign_jump {N : ℕ} [NeZero N] (h : ZMod N → ℝ)
    (hval : ∀ y : ZMod N, h y ∈ ({-1, 0, 1} : Set ℝ))
    (hzero : ∃ y₀ : ZMod N, h y₀ = 0)
    (hno : ∀ y : ZMod N, h (y - 1) ≠ 0 → h y ≠ 0 → h y = h (y - 1)) :
    IsSignedIntervalComb h (leftTransitionCount h) 0 := by
  rcases cyclic_interval_decomp_of_no_sign_jump h hval hzero hno with
    ⟨k, I, ε, hk, hdisj, hInt, _, hε, hsum⟩
  exact isSignedIntervalComb_iff.mpr
    ⟨k, I, ε, hk, hdisj, hInt, fun i ↦ Nat.cast_nonneg (#(I i)), hε, hsum⟩

end GeneralDecomposition

/-! ### Cyclic-Interval Preimages and Left-Transition Counts -/

section TransitionCounts

/-- Universal preimage cardinality bound for progression steps hitting a cyclic interval:
for any `[NeZero N]`, `x, a : ZMod N`, and `r > 0`, at most `r` residues `d : ZMod N` satisfy
`x + r * d ∈ cyclicInterval a r`, regardless of whether `gcd r N = 1`. -/
theorem card_filter_add_mul_mem_cyclicInterval_le {N : ℕ} [NeZero N] (x a : ZMod N)
    {r : ℕ} (hr : 0 < r) :
    #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval a r) ≤ r := by
  classical
  let g : ℕ := Nat.gcd r N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N hr
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r N
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right r N
  let J : Finset ℕ :=
    (Finset.range r).filter fun j ↦ ∃ d : ZMod N, x + (r : ZMod N) * d = a + (j : ZMod N)
  have hS_sub :
      (Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval a r) ⊆
        J.biUnion fun j ↦
          Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d = a + (j : ZMod N) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rcases mem_cyclicInterval_iff.mp hd.2 with ⟨j, hj, heq⟩
    refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ d, heq.symm⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, d, heq.symm⟩
  have hJ_card : #J ≤ r / g := by
    rcases J.eq_empty_or_nonempty with hJ_emp | hJ_ne
    · rw [hJ_emp, Finset.card_empty]
      exact Nat.zero_le _
    · let j₀ : ℕ := J.min' hJ_ne
      have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJ_ne
      rcases (Finset.mem_filter.mp hj₀_mem).2 with ⟨d₀, hd₀⟩
      have hJ_sub : J ⊆ (Finset.range (r / g)).image (fun m ↦ j₀ + g * m) := by
        intro j hj
        have hj₀_le : j₀ ≤ j := Finset.min'_le J j hj
        have hj_lt : j < r := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        rcases (Finset.mem_filter.mp hj).2 with ⟨d, hd⟩
        have hdiff : (r : ZMod N) * (d - d₀) = ((j - j₀ : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hj₀_le]
          linear_combination hd - hd₀
        have hmod0 :
            ((((r : ℤ) * ((d - d₀).val : ℤ) - ((j - j₀ : ℕ) : ℤ) : ℤ) : ZMod N)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, hdiff, sub_self]
        have hN_dvd : (N : ℤ) ∣ ((r : ℤ) * ((d - d₀).val : ℤ) - ((j - j₀ : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hmod0
        have hg_dvd_Z : (g : ℤ) ∣ ((j - j₀ : ℕ) : ℤ) := by
          have hgN : (g : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hg_dvd_N
          have hgr : (g : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hg_dvd_r
          have hg_sub : (g : ℤ) ∣ ((r : ℤ) * ((d - d₀).val : ℤ) - ((j - j₀ : ℕ) : ℤ)) :=
            dvd_trans hgN hN_dvd
          have hg_mul : (g : ℤ) ∣ (r : ℤ) * ((d - d₀).val : ℤ) := dvd_mul_of_dvd_left hgr _
          simpa using dvd_sub hg_mul hg_sub
        have hg_dvd : g ∣ j - j₀ := Int.natCast_dvd.mp hg_dvd_Z
        rcases hg_dvd with ⟨m, hm⟩
        have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' hg_dvd_r
        have hsub_lt : j - j₀ < r := by omega
        have hm_lt : m < r / g := by nlinarith
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, by omega⟩
      exact (Finset.card_le_card hJ_sub).trans
        (Finset.card_image_le.trans_eq (Finset.card_range (r / g)))
  have hfiber_card : ∀ j ∈ J,
      #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d = a + (j : ZMod N)) ≤ g := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨d₀, hd₀⟩
    have hcard_inj :
        #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d = a + (j : ZMod N)) ≤
          #(Finset.univ.filter fun z : ZMod N ↦ ((r : ℤ) : ZMod N) * z = 0) := by
      refine Finset.card_le_card_of_injOn (fun d ↦ d - d₀) ?_ ?_
      · intro d hd
        rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Int.cast_natCast]
        linear_combination hd.2 - hd₀
      · intro d₁ _ d₂ _ h
        exact sub_left_inj.mp h
    refine hcard_inj.trans ?_
    rw [card_mul_eq_zero_int (N := N) (r : ℤ), Int.natAbs_natCast]
  calc
    #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval a r)
      ≤ #(J.biUnion fun j ↦
          Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d = a + (j : ZMod N)) :=
          Finset.card_le_card hS_sub
    _ ≤ ∑ j ∈ J,
          #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d = a + (j : ZMod N)) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, g := Finset.sum_le_sum hfiber_card
    _ = #J * g := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (r / g) * g := Nat.mul_le_mul_right g hJ_card
    _ = r := Nat.div_mul_cancel hg_dvd_r

private lemma exists_cyclicInterval_starts_of_gowersF_sub {N : ℕ} [NeZero N] (hN : 6000 ≤ N)
    (r : ℕ) :
    ∃ a : Fin 64 → ZMod N,
      ∀ z : ZMod N, gowersF N z ≠ 0 → gowersF N (z - (r : ZMod N)) = 0 →
        ∃ i : Fin 64, z ∈ cyclicInterval (a i) r := by
  rcases exists_gowersF_64_intervals hN with ⟨I, ε, hdisj, hInt, _, hε, _, hF_sum⟩
  choose a len hlen hI using fun i ↦ isCyclicInterval_iff.mp (hInt i)
  refine ⟨a, fun z hz hzr ↦ ?_⟩
  have hex : ∃ i : Fin 64, z ∈ I i := by
    by_contra hnot
    push Not at hnot
    apply hz
    rw [hF_sum z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : z ∉ (I i : Set (ZMod N)) := hnot i
    simp [hmem]
  rcases hex with ⟨i, hi⟩
  rw [hI i] at hi
  rcases mem_cyclicInterval_iff.mp hi with ⟨j, hj, rfl⟩
  refine ⟨i, mem_cyclicInterval_iff.mpr ⟨j, ?_, rfl⟩⟩
  by_contra hge
  have hrj : r ≤ j := Nat.le_of_not_lt hge
  have hjr_lt : j - r < len i := by omega
  have hmem_prev : a i + (j : ZMod N) - (r : ZMod N) ∈ I i := by
    rw [hI i, mem_cyclicInterval_iff]
    refine ⟨j - r, hjr_lt, ?_⟩
    have hsub : ((j - r : ℕ) : ZMod N) = (j : ZMod N) - (r : ZMod N) := Nat.cast_sub hrj
    rw [hsub]
    ring
  have hval_prev : gowersF N (a i + (j : ZMod N) - (r : ZMod N)) = ε i := by
    rw [hF_sum, Finset.sum_eq_single i]
    · have hmem' : a i + (j : ZMod N) - (r : ZMod N) ∈ (I i : Set (ZMod N)) := hmem_prev
      simp [hmem']
    · intro i' _ hi'
      have hnot' : a i + (j : ZMod N) - (r : ZMod N) ∉ (I i' : Set (ZMod N)) :=
        Finset.disjoint_left.mp (hdisj hi'.symm) hmem_prev
      simp [hnot']
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  rw [hval_prev] at hzr
  rcases Set.mem_insert_iff.mp (hε i) with h1 | h1
  · linarith
  · rw [Set.mem_singleton_iff] at h1
    linarith

/-- For `6000 ≤ N`, `gowersF N` has at most `64` left-transitions `leftTransitionCount (gowersF N)`.
-/
theorem card_gowersF_starts_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) :
    leftTransitionCount (gowersF N) ≤ 64 := by
  classical
  rw [leftTransitionCount_eq_card_filter]
  rcases exists_cyclicInterval_starts_of_gowersF_sub hN 1 with ⟨a, ha⟩
  have hsub :
      (Finset.univ.filter fun z : ZMod N ↦ gowersF N z ≠ 0 ∧ gowersF N (z - 1) = 0) ⊆
        Finset.univ.image a := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have h1 : gowersF N (z - ((1 : ℕ) : ZMod N)) = 0 := by simpa using hz.2.2
    rcases ha z hz.2.1 h1 with ⟨i, hi⟩
    rcases mem_cyclicInterval_iff.mp hi with ⟨j, hj, rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin 64))

/-- For `6000 ≤ N`, `x : ZMod N`, and `r > 0`, at most `64 * r` residues `d : ZMod N` satisfy
`gowersF N (x + r * d) ≠ 0` and `gowersF N (x + r * (d - 1)) = 0`. -/
theorem card_gowersF_sub_nat_starts_le {N : ℕ} [NeZero N] (hN : 6000 ≤ N) (x : ZMod N)
    {r : ℕ} (hr : 0 < r)
    [DecidablePred fun d : ZMod N ↦
      gowersF N (x + (r : ZMod N) * d) ≠ 0 ∧ gowersF N (x + (r : ZMod N) * (d - 1)) = 0] :
    #(Finset.univ.filter fun d : ZMod N ↦
        gowersF N (x + (r : ZMod N) * d) ≠ 0 ∧
          gowersF N (x + (r : ZMod N) * (d - 1)) = 0) ≤ 64 * r := by
  classical
  rcases exists_cyclicInterval_starts_of_gowersF_sub hN r with ⟨a, ha⟩
  let D : Finset (ZMod N) := Finset.univ.filter fun d : ZMod N ↦
    gowersF N (x + (r : ZMod N) * d) ≠ 0 ∧ gowersF N (x + (r : ZMod N) * (d - 1)) = 0
  have hD_eq :
      #(Finset.univ.filter fun d : ZMod N ↦
          gowersF N (x + (r : ZMod N) * d) ≠ 0 ∧
            gowersF N (x + (r : ZMod N) * (d - 1)) = 0) = #D := by
    convert rfl
  have hsub :
      D ⊆ Finset.univ.biUnion fun i : Fin 64 ↦
        Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval (a i) r := by
    intro d hd
    rw [Finset.mem_filter] at hd
    have hprev : gowersF N (x + (r : ZMod N) * d - (r : ZMod N)) = 0 := by
      have hring : x + (r : ZMod N) * d - (r : ZMod N) = x + (r : ZMod N) * (d - 1) := by ring
      rw [hring]
      exact hd.2.2
    rcases ha (x + (r : ZMod N) * d) hd.2.1 hprev with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hi⟩⟩
  rw [hD_eq]
  calc
    #D ≤ #(Finset.univ.biUnion fun i : Fin 64 ↦
          Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval (a i) r) :=
          Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 64,
          #(Finset.univ.filter fun d : ZMod N ↦ x + (r : ZMod N) * d ∈ cyclicInterval (a i) r) :=
          Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 64, r :=
          Finset.sum_le_sum fun i _ ↦ card_filter_add_mul_mem_cyclicInterval_le x (a i) hr
    _ = 64 * r := by simp

end TransitionCounts

/-! ### Interval Decompositions of `F_d` and `F_x` -/

section SliceDecompositions

private lemma prod_four_mem_signs {a b c d : ℝ}
    (ha : a ∈ ({-1, 0, 1} : Set ℝ)) (hb : b ∈ ({-1, 0, 1} : Set ℝ))
    (hc : c ∈ ({-1, 0, 1} : Set ℝ)) (hd : d ∈ ({-1, 0, 1} : Set ℝ)) :
    a * b * c * d ∈ ({-1, 0, 1} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> norm_num

/-- Decomposition of the fixed-step slice
`x ↦ gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d)`
into at most `256` pairwise disjoint cyclic intervals of cardinality at most `gowersBlockLen N`,
valid for all `6000 ≤ N` and `d : ZMod N`. -/
theorem exists_interval_decomp_gowersF_d {N : ℕ} (hN : 6000 ≤ N) (d : ZMod N) :
    ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
      k ≤ 256 ∧
      Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (∀ i, IsCyclicInterval (I i)) ∧
      (∀ i, #(I i) ≤ gowersBlockLen N) ∧
      (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
      ∀ x : ZMod N,
        gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d) =
          ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x := by
  classical
  have : NeZero N := ⟨by omega⟩
  let h : ZMod N → ℝ := fun x ↦
    gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d)
  have hval : ∀ x : ZMod N, h x ∈ ({-1, 0, 1} : Set ℝ) := fun x ↦
    prod_four_mem_signs (gowersF_mem_signs hN x) (gowersF_mem_signs hN (x + d))
      (gowersF_mem_signs hN (x + 2 * d)) (gowersF_mem_signs hN (x + 3 * d))
  have hzero : ∃ x₀ : ZMod N, h x₀ = 0 := ⟨0, by simp [h, gowersF_zero_at_zero hN]⟩
  have hno : ∀ x : ZMod N, h (x - 1) ≠ 0 → h x ≠ 0 → h x = h (x - 1) := by
    intro x hprev hcur
    have hcur0 : gowersF N x ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hcur1 : gowersF N (x + d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hcur2 : gowersF N (x + 2 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hcur3 : gowersF N (x + 3 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hprev0 : gowersF N (x - 1) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hprev1 : gowersF N (x - 1 + d) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hprev2 : gowersF N (x - 1 + 2 * d) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hprev3 : gowersF N (x - 1 + 3 * d) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hs1 : (x + d) - ((1 : ℕ) : ZMod N) = x - 1 + d := by push_cast; ring
    have hs2 : (x + 2 * d) - ((1 : ℕ) : ZMod N) = x - 1 + 2 * d := by push_cast; ring
    have hs3 : (x + 3 * d) - ((1 : ℕ) : ZMod N) = x - 1 + 3 * d := by push_cast; ring
    have h0 : gowersF N x = gowersF N (x - 1) := by
      simpa using gowersF_eq_of_sub_nat_ne_zero hN (r := 1) (by omega) hcur0 (by simpa using hprev0)
    have h1 : gowersF N (x + d) = gowersF N (x - 1 + d) := by
      have h1eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 1) (by omega) (x := x + d)
        hcur1 (hs1 ▸ hprev1)
      exact hs1 ▸ h1eq
    have h2 : gowersF N (x + 2 * d) = gowersF N (x - 1 + 2 * d) := by
      have h2eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 1) (by omega) (x := x + 2 * d)
        hcur2 (hs2 ▸ hprev2)
      exact hs2 ▸ h2eq
    have h3 : gowersF N (x + 3 * d) = gowersF N (x - 1 + 3 * d) := by
      have h3eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 1) (by omega) (x := x + 3 * d)
        hcur3 (hs3 ▸ hprev3)
      exact hs3 ▸ h3eq
    dsimp only [h]
    rw [h0, h1, h2, h3]
  rcases cyclic_interval_decomp_of_no_sign_jump h hval hzero hno with
    ⟨k, I, ε, hk, hdisj, hInt, hne_int, hε, hsum⟩
  have hcount : leftTransitionCount h ≤ 256 := by
    rw [leftTransitionCount_eq_card_filter]
    let S (m : ZMod N) : Finset (ZMod N) :=
      Finset.univ.filter fun x : ZMod N ↦
        gowersF N (x + m) ≠ 0 ∧ gowersF N ((x + m) - 1) = 0
    have hS_le : ∀ m : ZMod N, #(S m) ≤ 64 := fun m ↦ by
      have hcard : #(S m) =
          #(Finset.univ.filter fun z : ZMod N ↦ gowersF N z ≠ 0 ∧ gowersF N (z - 1) = 0) := by
        refine Finset.card_bij (fun x _ ↦ x + m)
          (fun x hx ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx)
          (fun _ _ _ _ heq ↦ add_right_cancel heq)
          (fun z hz ↦ ⟨z - m, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel] at hz ⊢
            exact hz, sub_add_cancel z m⟩)
      rw [hcard, ← leftTransitionCount_eq_card_filter]
      exact card_gowersF_starts_le hN
    have hsub :
        (Finset.univ.filter fun x : ZMod N ↦ h x ≠ 0 ∧ h (x - 1) = 0) ⊆
          S 0 ∪ (S d ∪ (S (2 * d) ∪ S (3 * d))) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨_, hcur, hprev⟩
      have h0 : gowersF N x ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h1 : gowersF N (x + d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h2 : gowersF N (x + 2 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h3 : gowersF N (x + 3 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have hp :
          gowersF N (x - 1) = 0 ∨ gowersF N ((x + d) - 1) = 0 ∨
            gowersF N ((x + 2 * d) - 1) = 0 ∨ gowersF N ((x + 3 * d) - 1) = 0 := by
        by_contra hnone
        push Not at hnone
        have hne : h (x - 1) ≠ 0 := by
          dsimp only [h]
          have hs1 : (x - 1) + d = (x + d) - 1 := by ring
          have hs2 : (x - 1) + 2 * d = (x + 2 * d) - 1 := by ring
          have hs3 : (x - 1) + 3 * d = (x + 3 * d) - 1 := by ring
          rw [hs1, hs2, hs3]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnone.1 hnone.2.1) hnone.2.2.1) hnone.2.2.2
        exact hne hprev
      simp only [Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
      rcases hp with h' | h' | h' | h'
      · exact Or.inl ⟨h0, h'⟩
      · exact Or.inr (Or.inl ⟨h1, h'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, h'⟩))
    calc
      #(Finset.univ.filter fun x : ZMod N ↦ h x ≠ 0 ∧ h (x - 1) = 0)
        ≤ #(S 0 ∪ (S d ∪ (S (2 * d) ∪ S (3 * d)))) := Finset.card_le_card hsub
      _ ≤ #(S 0) + (#(S d) + (#(S (2 * d)) + #(S (3 * d)))) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
              (Finset.card_union_le _ _) _)) _)
      _ ≤ 64 + (64 + (64 + 64)) :=
          Nat.add_le_add (hS_le 0) (Nat.add_le_add (hS_le d) (Nat.add_le_add (hS_le (2 * d))
            (hS_le (3 * d))))
      _ = 256 := by norm_num
  refine ⟨k, I, ε, hk.trans hcount, hdisj, hInt, fun i ↦ ?_, hε, hsum⟩
  rcases hne_int i with ⟨a, len, _, hI_eq, hne⟩
  rw [hI_eq]
  refine card_cyclicInterval_le_gowersBlockLen_of_gowersF_ne_zero hN fun j hj ↦ ?_
  intro hf0
  exact hne j hj (by simp [h, hf0])

/-- Decomposition of the fixed-basepoint slice
`d ↦ gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d)`
into at most `384` pairwise disjoint cyclic intervals of cardinality at most `gowersBlockLen N`,
valid for all `6000 ≤ N` and `x : ZMod N`. -/
theorem exists_interval_decomp_gowersF_x {N : ℕ} (hN : 6000 ≤ N) (x : ZMod N) :
    ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
      k ≤ 384 ∧
      Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
      (∀ i, IsCyclicInterval (I i)) ∧
      (∀ i, #(I i) ≤ gowersBlockLen N) ∧
      (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
      ∀ d : ZMod N,
        gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d) =
          ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 d := by
  classical
  have : NeZero N := ⟨by omega⟩
  let h : ZMod N → ℝ := fun d ↦
    gowersF N x * gowersF N (x + d) * gowersF N (x + 2 * d) * gowersF N (x + 3 * d)
  have hval : ∀ d : ZMod N, h d ∈ ({-1, 0, 1} : Set ℝ) := fun d ↦
    prod_four_mem_signs (gowersF_mem_signs hN x) (gowersF_mem_signs hN (x + d))
      (gowersF_mem_signs hN (x + 2 * d)) (gowersF_mem_signs hN (x + 3 * d))
  have hzero : ∃ d₀ : ZMod N, h d₀ = 0 :=
    ⟨-x, by simp [h, add_neg_cancel, gowersF_zero_at_zero hN]⟩
  have hno : ∀ d : ZMod N, h (d - 1) ≠ 0 → h d ≠ 0 → h d = h (d - 1) := by
    intro d hprev hcur
    have hcur1 : gowersF N (x + d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hcur2 : gowersF N (x + 2 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hcur3 : gowersF N (x + 3 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
    have hprev1 : gowersF N (x + (d - 1)) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hprev2 : gowersF N (x + 2 * (d - 1)) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hprev3 : gowersF N (x + 3 * (d - 1)) ≠ 0 := fun h' ↦ hprev (by simp [h, h'])
    have hs1 : (x + d) - ((1 : ℕ) : ZMod N) = x + (d - 1) := by push_cast; ring
    have hs2 : (x + 2 * d) - ((2 : ℕ) : ZMod N) = x + 2 * (d - 1) := by push_cast; ring
    have hs3 : (x + 3 * d) - ((3 : ℕ) : ZMod N) = x + 3 * (d - 1) := by push_cast; ring
    have h1 : gowersF N (x + d) = gowersF N (x + (d - 1)) := by
      have h1eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 1) (by omega) (x := x + d)
        hcur1 (hs1 ▸ hprev1)
      exact hs1 ▸ h1eq
    have h2 : gowersF N (x + 2 * d) = gowersF N (x + 2 * (d - 1)) := by
      have h2eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 2) (by omega) (x := x + 2 * d)
        hcur2 (hs2 ▸ hprev2)
      exact hs2 ▸ h2eq
    have h3 : gowersF N (x + 3 * d) = gowersF N (x + 3 * (d - 1)) := by
      have h3eq := gowersF_eq_of_sub_nat_ne_zero hN (r := 3) (by omega) (x := x + 3 * d)
        hcur3 (hs3 ▸ hprev3)
      exact hs3 ▸ h3eq
    dsimp only [h]
    rw [h1, h2, h3]
  rcases cyclic_interval_decomp_of_no_sign_jump h hval hzero hno with
    ⟨k, I, ε, hk, hdisj, hInt, hne_int, hε, hsum⟩
  have hcount : leftTransitionCount h ≤ 384 := by
    rw [leftTransitionCount_eq_card_filter]
    let T (r : ℕ) : Finset (ZMod N) :=
      Finset.univ.filter fun d : ZMod N ↦
        gowersF N (x + (r : ZMod N) * d) ≠ 0 ∧
          gowersF N (x + (r : ZMod N) * (d - 1)) = 0
    have hsub :
        (Finset.univ.filter fun d : ZMod N ↦ h d ≠ 0 ∧ h (d - 1) = 0) ⊆
          T 1 ∪ (T 2 ∪ T 3) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rcases hd with ⟨_, hcur, hprev⟩
      have hx_ne : gowersF N x ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h1 : gowersF N (x + d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h2 : gowersF N (x + 2 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have h3 : gowersF N (x + 3 * d) ≠ 0 := fun h' ↦ hcur (by simp [h, h'])
      have hp :
          gowersF N (x + (d - 1)) = 0 ∨ gowersF N (x + 2 * (d - 1)) = 0 ∨
            gowersF N (x + 3 * (d - 1)) = 0 := by
        by_contra hnone
        push Not at hnone
        exact absurd hprev (mul_ne_zero (mul_ne_zero (mul_ne_zero hx_ne hnone.1) hnone.2.1)
          hnone.2.2)
      simp only [Finset.mem_union, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.cast_one, one_mul, Nat.cast_ofNat]
      rcases hp with h' | h' | h'
      · exact Or.inl ⟨h1, h'⟩
      · exact Or.inr (Or.inl ⟨h2, h'⟩)
      · exact Or.inr (Or.inr ⟨h3, h'⟩)
    calc
      #(Finset.univ.filter fun d : ZMod N ↦ h d ≠ 0 ∧ h (d - 1) = 0)
        ≤ #(T 1 ∪ (T 2 ∪ T 3)) := Finset.card_le_card hsub
      _ ≤ #(T 1) + (#(T 2) + #(T 3)) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 64 * 1 + (64 * 2 + 64 * 3) :=
          Nat.add_le_add (card_gowersF_sub_nat_starts_le hN x (r := 1) (by norm_num))
            (Nat.add_le_add (card_gowersF_sub_nat_starts_le hN x (r := 2) (by norm_num))
              (card_gowersF_sub_nat_starts_le hN x (r := 3) (by norm_num)))
      _ = 384 := by norm_num
  refine ⟨k, I, ε, hk.trans hcount, hdisj, hInt, fun i ↦ ?_, hε, hsum⟩
  rcases hne_int i with ⟨a, len, hlenN, hI_eq, hne⟩
  have hle_shift : #(cyclicInterval (x + a) len) ≤ gowersBlockLen N := by
    refine card_cyclicInterval_le_gowersBlockLen_of_gowersF_ne_zero hN fun j hj hf0 ↦ ?_
    apply hne j hj
    have hring : x + (a + (j : ZMod N)) = x + a + (j : ZMod N) := by ring
    simp [h, hring, hf0]
  rw [hI_eq, card_cyclicInterval a hlenN, ← card_cyclicInterval (x + a) hlenN]
  exact hle_shift

end SliceDecompositions

end Papers.arxiv_2004_07598
