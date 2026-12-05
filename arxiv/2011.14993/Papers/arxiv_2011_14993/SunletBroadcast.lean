module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivakorn Sanguanmoo, "Domination broadcast:
   A case study on a combination of cycle graph and sunlet graph", arXiv:2011.14993,
   https://arxiv.org/abs/2011.14993v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14993.Broadcast
public import Papers.arxiv_2011_14993.SunletMetric

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Broadcast Domination on Sunlet Graphs and 3-Sunlet Graphs of Arbitrary Degree

This module formalizes under standard Lean axioms the natural-number eccentricity and radius
evaluations for sunlet and extended sunlet graphs, the complete classification of efficient
broadcasts and exact broadcast domination number of sunlet graphs $S_n$ ($n \ge 3$), and the
path-splitting lower bounds and exact broadcast domination number of extended 3-sunlet graphs
$S_3^m$ ($m \in \mathbb{N}$) from Sivakorn Sanguanmoo, *Domination broadcast: A case study on a
combination of cycle graph and sunlet graph* (`arXiv:2011.14993v1`).

## Main declarations

- `Papers.arxiv_2011_14993.natEccent_extSunletGraph_inl`,
  `Papers.arxiv_2011_14993.natEccent_extSunletGraph_inr`,
  `Papers.arxiv_2011_14993.natRadius_extSunletGraph`,
  `Papers.arxiv_2011_14993.natEccent_sunletGraph_inl`,
  `Papers.arxiv_2011_14993.natEccent_sunletGraph_inr`,
  `Papers.arxiv_2011_14993.natRadius_sunletGraph`,
  `Papers.arxiv_2011_14993.natRadius_sunletGraph_eq_div`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_le`:
  `ℕ`-valued vertex eccentricities and radii $\mathrm{rad}(S_m^n) = \lfloor m / 2 \rfloor + n$
  and $\mathrm{rad}(S_n) = \lceil (n + 1) / 2 \rceil = \lfloor n / 2 \rfloor + 1$, single-station
  base-vertex broadcasts, and the radius upper bound $\gamma_b(S_m^n) \le \lfloor m / 2 \rfloor + n$
  for $3 \le m$.
- `Papers.arxiv_2011_14993.receivesSignal_sunletGraph_inl_of_inr`,
  `Papers.arxiv_2011_14993.IsEfficientBroadcast.receivesSignal_sunletGraph_inl_iff_inr`,
  `Papers.arxiv_2011_14993.isEfficientBroadcast_sunletGraph_classification`,
  `existsUnique_pos_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph`:
  structural equivalence of base and pendant signal reception under efficient broadcasts on $S_n$
  ($3 \le n$), full classification into single-station broadcasts and the all-pendant unit
  broadcast `Sum.elim 0 (fun _ ↦ 1)` of cost $n$, and uniqueness of the active broadcast station
  for every optimal efficient broadcast on $S_n$.
- `Papers.arxiv_2011_14993.broadcastNumber_sunletGraph`,
  `Papers.arxiv_2011_14993.broadcastNumber_sunletGraph_eq_div`,
  `Papers.arxiv_2011_14993.broadcastNumber_sunletGraph_eq_natRadius`,
  `Papers.arxiv_2011_14993.broadcastNumber_sunletGraph_eight`,
  `Papers.arxiv_2011_14993.broadcastNumber_sunletGraph_ten`:
  exact evaluation $\gamma_b(S_n) = \lceil (n + 1) / 2 \rceil = \mathrm{rad}(S_n)$ for $3 \le n$,
  characterization of optimal efficient broadcasts on $S_n$, and concrete benchmarks on $S_8$ and
  $S_{10}$.
- `Papers.arxiv_2011_14993.div_three_le_sum_of_pathDist_domination`,
  `Papers.arxiv_2011_14993.extSunletBranch`,
  `Papers.arxiv_2011_14993.ReceivesSignal.inl_extSunletBranch_of_ne`,
  `Papers.arxiv_2011_14993.div_three_le_sum_of_extSunletTail_domination`,
  `Papers.arxiv_2011_14993.div_three_le_sum_of_extSunletTwoBranch_domination`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_three`,
  `Papers.arxiv_2011_14993.broadcastNumber_extSunletGraph_three_eq_natRadius`:
  general path-projection broadcast cost lower bound $\lceil k / 3 \rceil \le \sum_{v \in S} f(v)$,
  cross-branch base-vertex barrier for `extSunletGraph`, disconnected path-splitting lower bounds,
  and exact evaluation $\gamma_b(S_3^m) = m + 1 = \mathrm{rad}(S_3^m)$ for all $m \in \mathbb{N}$.

## Source correspondence

- Section 4, Corollary 2 & Figures 10–11 (lines 165–193): `natEccent_extSunletGraph_inl`,
  `natEccent_extSunletGraph_inr`, `natRadius_extSunletGraph`, `natEccent_sunletGraph_inl`,
  `natEccent_sunletGraph_inr`, `natRadius_sunletGraph`, `natRadius_sunletGraph_eq_div`,
  `natRadius_extSunletGraph_six_three`, and `broadcastNumber_extSunletGraph_le`.
- Section 5, Theorem 2, Claim 1 & Figures 18–20 (lines 309–349):
  `isEfficientBroadcast_sunletGraph_classification`,
  `existsUnique_pos_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph`,
  `broadcastNumber_sunletGraph`, `broadcastNumber_sunletGraph_eq_div`,
  `broadcastNumber_sunletGraph_eq_natRadius`, `broadcastNumber_sunletGraph_eight`,
  `broadcastNumber_sunletGraph_ten`, `isOptimalBroadcast_sunletGraph_ten_single`, and
  `isEfficientBroadcast_sunletGraph_ten_single`.
- Section 5, Theorem 3 & Figures 21–22 (lines 353–402):
  `div_three_le_sum_of_pathDist_domination`, `div_three_le_sum_of_extSunletTail_domination`,
  `div_three_le_sum_of_extSunletTwoBranch_domination`, `broadcastNumber_extSunletGraph_three`, and
  `broadcastNumber_extSunletGraph_three_eq_natRadius`.

## Formalization Notes

None in the theorem statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_14993

/-! ### Natural-number eccentricities, radii, and radius upper bounds on $S_m^n$ and $S_n$ -/

section NatRadiusAndUpperBounds

/-- Every base vertex `.inl i` of `extSunletGraph m n` (`3 ≤ m`) has natural-number eccentricity
`m / 2 + n`. -/
theorem natEccent_extSunletGraph_inl {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    natEccent (extSunletGraph m n) (.inl i) = m / 2 + n := by
  rw [natEccent_def, eccent_extSunletGraph_inl hm i, ENat.toNat_natCast]

/-- Every pendant vertex `.inr (i, j)` of `extSunletGraph m n` (`3 ≤ m`) has natural-number
eccentricity `j.val + 1 + m / 2 + n`. -/
theorem natEccent_extSunletGraph_inr {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) (j : Fin n) :
    natEccent (extSunletGraph m n) (.inr (i, j)) = j.val + 1 + m / 2 + n := by
  rw [natEccent_def, eccent_extSunletGraph_inr hm i j, ENat.toNat_natCast]

/-- The natural-number radius of `extSunletGraph m n` (`3 ≤ m`) is `m / 2 + n`. -/
theorem natRadius_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) :
    natRadius (extSunletGraph m n) = m / 2 + n := by
  rw [natRadius_def, radius_extSunletGraph hm, ENat.toNat_natCast]

/-- Every base vertex `.inl i` of `sunletGraph n` (`3 ≤ n`) has natural-number eccentricity
`n / 2 + 1`. -/
theorem natEccent_sunletGraph_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    natEccent (sunletGraph n) (.inl i) = n / 2 + 1 := by
  rw [natEccent_def, eccent_sunletGraph_inl hn i, ENat.toNat_natCast]

/-- Every pendant vertex `.inr i` of `sunletGraph n` (`3 ≤ n`) has natural-number eccentricity
`n / 2 + 2`. -/
theorem natEccent_sunletGraph_inr {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    natEccent (sunletGraph n) (.inr i) = n / 2 + 2 := by
  rw [natEccent_def, eccent_sunletGraph_inr hn i, ENat.toNat_natCast]

/-- Natural-number division form of the radius of `sunletGraph n` (`3 ≤ n`):
`natRadius (sunletGraph n) = n / 2 + 1`. -/
theorem natRadius_sunletGraph_eq_div {n : ℕ} (hn : 3 ≤ n) :
    natRadius (sunletGraph n) = n / 2 + 1 := by
  rw [natRadius_def, radius_sunletGraph hn, ENat.toNat_natCast]

/-- Rational-ceiling form of the radius of `sunletGraph n` (`3 ≤ n`):
`natRadius (sunletGraph n) = ⌈(n + 1) / 2⌉₊`. -/
theorem natRadius_sunletGraph {n : ℕ} (hn : 3 ≤ n) :
    natRadius (sunletGraph n) = ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [natRadius_sunletGraph_eq_div hn, ceil_add_one_div_two_eq]
  omega

/-- Concrete radius evaluation on $S_6^3$: `natRadius (extSunletGraph 6 3) = 6`. -/
theorem natRadius_extSunletGraph_six_three :
    natRadius (extSunletGraph 6 3) = 6 := by
  rw [natRadius_extSunletGraph (by omega : 3 ≤ 6)]

/-- Placing a single station of strength `m / 2 + n` at any base vertex `.inl i` of
`extSunletGraph m n` (`3 ≤ m`) yields a dominating broadcast. -/
theorem isDominatingBroadcast_extSunletGraph_single_inl {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    IsDominatingBroadcast (extSunletGraph m n) (Pi.single (.inl i) (m / 2 + n)) := by
  rw [isDominatingBroadcast_single_iff, eccent_extSunletGraph_inl hm i]
  exact ⟨by omega, le_rfl⟩

/-- Placing a single station of strength `m / 2 + n` at any base vertex `.inl i` of
`extSunletGraph m n` (`3 ≤ m`) yields an efficient broadcast. -/
theorem isEfficientBroadcast_extSunletGraph_single_inl {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    IsEfficientBroadcast (extSunletGraph m n) (Pi.single (.inl i) (m / 2 + n)) :=
  (isDominatingBroadcast_extSunletGraph_single_inl hm i).isEfficientBroadcast_single

/-- Radius upper bound on the broadcast domination number of `extSunletGraph m n` (`3 ≤ m`):
`broadcastNumber (extSunletGraph m n) ≤ m / 2 + n`. -/
theorem broadcastNumber_extSunletGraph_le {m n : ℕ} (hm : 3 ≤ m) :
    broadcastNumber (extSunletGraph m n) ≤ m / 2 + n := by
  have : Nontrivial (Fin m ⊕ Fin m × Fin n) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  rw [← natRadius_extSunletGraph hm]
  exact broadcastNumber_le_natRadius (connected_extSunletGraph (by omega))

/-- Placing a single station of strength `n / 2 + 1` at any base vertex `.inl i` of `sunletGraph n`
(`3 ≤ n`) yields a dominating broadcast. -/
theorem isDominatingBroadcast_sunletGraph_single_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    IsDominatingBroadcast (sunletGraph n) (Pi.single (.inl i) (n / 2 + 1)) := by
  rw [isDominatingBroadcast_single_iff, eccent_sunletGraph_inl hn i]
  exact ⟨by omega, le_rfl⟩

/-- Placing a single station of strength `n / 2 + 1` at any base vertex `.inl i` of `sunletGraph n`
(`3 ≤ n`) yields an efficient broadcast. -/
theorem isEfficientBroadcast_sunletGraph_single_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    IsEfficientBroadcast (sunletGraph n) (Pi.single (.inl i) (n / 2 + 1)) :=
  (isDominatingBroadcast_sunletGraph_single_inl hn i).isEfficientBroadcast_single

/-- Radius upper bound on the broadcast domination number of `sunletGraph n` (`3 ≤ n`):
`broadcastNumber (sunletGraph n) ≤ n / 2 + 1`. -/
theorem broadcastNumber_sunletGraph_le {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (sunletGraph n) ≤ n / 2 + 1 := by
  have : Nontrivial (Fin n ⊕ Fin n) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  rw [← natRadius_sunletGraph_eq_div hn]
  exact broadcastNumber_le_natRadius (connected_sunletGraph (by omega))

end NatRadiusAndUpperBounds

/-! ### Efficient broadcast classification and broadcast domination number of $S_n$ ($3 \le n$) -/

section SunletBroadcastNumber

/-- For `1 ≤ n` and any target distance `q ≤ n / 2`, every vertex `i : Fin n` has a vertex `j` on
the cycle at `cycleDist i j = q`. -/
private lemma exists_cycleDist_eq {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {q : ℕ} (hq : q ≤ n / 2) :
    ∃ j : Fin n, cycleDist i j = q := by
  have hi := i.isLt
  have hmod :
      (i.val + q) % n = if i.val + q < n then i.val + q else i.val + q - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc
        (i.val + q) % n = ((i.val + q - n) + n) % n := congrArg (· % n) (by omega)
        _ = (i.val + q - n) % n := Nat.add_mod_right _ _
        _ = i.val + q - n := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨(i.val + q) % n, Nat.mod_lt _ hn⟩, ?_⟩
  rw [cycleDist_eq_min_pathDist, pathDist_def]
  dsimp only
  rw [hmod]
  split_ifs <;> omega

/-- In `sunletGraph n` (`3 ≤ n`), any broadcast station `v` sending a signal to pendant vertex
`.inr i` also sends a signal to its adjacent base vertex `.inl i`. -/
theorem receivesSignal_sunletGraph_inl_of_inr {n : ℕ} (hn : 3 ≤ n) {f : Fin n ⊕ Fin n → ℕ}
    {v : Fin n ⊕ Fin n} {i : Fin n}
    (h : ReceivesSignal (sunletGraph n) f v (.inr i)) :
    ReceivesSignal (sunletGraph n) f v (.inl i) := by
  rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le] at h ⊢
  rcases h with ⟨hpos, hd⟩
  refine ⟨hpos, ?_⟩
  rcases v with j | j
  · simp only [sunletDist_inr_inl, sunletDist_inl_inl] at hd ⊢
    omega
  · simp only [sunletDist_inr_inr, sunletDist_inl_inr] at hd ⊢
    rcases eq_or_ne i j with rfl | hne
    · simp only [cycleDist_self]
      omega
    · simp only [hne, ↓reduceIte] at hd
      omega

/-- Under an efficient broadcast on `sunletGraph n` (`3 ≤ n`), a station `v` sends a signal to base
vertex `.inl i` if and only if `v` sends a signal to its pendant vertex `.inr i`. -/
theorem IsEfficientBroadcast.receivesSignal_sunletGraph_inl_iff_inr {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n → ℕ} (hf : IsEfficientBroadcast (sunletGraph n) f)
    (v : Fin n ⊕ Fin n) (i : Fin n) :
    ReceivesSignal (sunletGraph n) f v (.inl i) ↔
      ReceivesSignal (sunletGraph n) f v (.inr i) := by
  refine ⟨fun h_inl ↦ ?_, receivesSignal_sunletGraph_inl_of_inr hn⟩
  obtain ⟨w, hw_inr⟩ := hf.isDominatingBroadcast (.inr i)
  have hw_inl : ReceivesSignal (sunletGraph n) f w (.inl i) :=
    receivesSignal_sunletGraph_inl_of_inr hn hw_inr
  obtain rfl : v = w := hf.eq_of_receivesSignal h_inl hw_inl
  exact hw_inr

/-- Under an efficient broadcast on `sunletGraph n` (`3 ≤ n`), any active base station `.inl i`
(`0 < f (.inl i)`) must have strength at least `n / 2 + 1`. -/
theorem IsEfficientBroadcast.le_apply_inl_of_pos_sunletGraph {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n → ℕ} (hf : IsEfficientBroadcast (sunletGraph n) f) {i : Fin n}
    (hpos : 0 < f (.inl i)) : n / 2 + 1 ≤ f (.inl i) := by
  by_contra! hlt
  obtain ⟨j, hj⟩ := exists_cycleDist_eq (by omega) i (by omega : f (.inl i) ≤ n / 2)
  have h_inl : ReceivesSignal (sunletGraph n) f (.inl i) (.inl j) := by
    rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inl_inl,
      cycleDist_comm, hj]
    exact ⟨hpos, le_rfl⟩
  have h_inr : ReceivesSignal (sunletGraph n) f (.inl i) (.inr j) :=
    (hf.receivesSignal_sunletGraph_inl_iff_inr hn (.inl i) j).mp h_inl
  rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inr_inl,
    cycleDist_comm, hj] at h_inr
  omega

/-- Under an efficient broadcast on `sunletGraph n` (`3 ≤ n`), any pendant station `.inr i` of
strength `2 ≤ f (.inr i)` must have strength at least `n / 2 + 2`. -/
theorem IsEfficientBroadcast.le_apply_inr_of_two_le_sunletGraph {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n → ℕ} (hf : IsEfficientBroadcast (sunletGraph n) f) {i : Fin n}
    (h2 : 2 ≤ f (.inr i)) : n / 2 + 2 ≤ f (.inr i) := by
  by_contra! hlt
  let q : ℕ := f (.inr i) - 1
  obtain ⟨j, hj⟩ := exists_cycleDist_eq (by omega) i (by omega : q ≤ n / 2)
  have hne : j ≠ i := by
    rintro rfl
    rw [cycleDist_self] at hj
    omega
  have h_inl : ReceivesSignal (sunletGraph n) f (.inr i) (.inl j) := by
    rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inl_inr,
      cycleDist_comm, hj]
    exact ⟨by omega, by omega⟩
  have h_inr : ReceivesSignal (sunletGraph n) f (.inr i) (.inr j) :=
    (hf.receivesSignal_sunletGraph_inl_iff_inr hn (.inr i) j).mp h_inl
  rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inr_inr] at h_inr
  simp only [hne, ↓reduceIte, cycleDist_comm j i, hj] at h_inr
  omega

/-- If an efficient broadcast has a station `v₀` whose strength is at least `G.eccent v₀`, then
`v₀` is the unique active station in `G`. -/
private lemma existsUnique_pos_of_eccent_le {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsEfficientBroadcast G f) {v₀ : V} (hpos : 0 < f v₀) (hecc : G.eccent v₀ ≤ f v₀) :
    ∃! v : V, 0 < f v := by
  refine ⟨v₀, hpos, fun w hw ↦ ?_⟩
  have hww : ReceivesSignal G f w w := receivesSignal_self_iff.mpr hw
  have hv₀w : ReceivesSignal G f v₀ w := by
    rw [receivesSignal_iff, SimpleGraph.edist_comm]
    exact ⟨hpos, SimpleGraph.edist_le_eccent.trans hecc⟩
  exact hf.eq_of_receivesSignal hww hv₀w

/-- If `v₀` is the unique vertex at which `f` is positive, then `f = Pi.single v₀ (f v₀)`. -/
private lemma eq_single_of_forall_pos_imp_eq {V : Type*} [DecidableEq V] {f : V → ℕ} {v₀ : V}
    (huniq : ∀ w : V, 0 < f w → w = v₀) : f = Pi.single v₀ (f v₀) := by
  ext w
  by_cases hw : w = v₀
  · subst hw
    simp
  · have hzero : f w = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hw (huniq w hpos)
    simp [hw, hzero]

/-- Assigning strength `0` to every base vertex and strength `1` to every pendant vertex produces an
efficient broadcast on `sunletGraph n` (`3 ≤ n`). -/
theorem isEfficientBroadcast_sunletGraph_allPendant {n : ℕ} (hn : 3 ≤ n) :
    IsEfficientBroadcast (sunletGraph n) (Sum.elim (0 : Fin n → ℕ) (fun _ : Fin n ↦ 1)) := by
  rw [isEfficientBroadcast_iff]
  rintro (i | i)
  · refine ⟨.inr i, ?_, ?_⟩
    · dsimp only
      rw [receivesSignal_iff, edist_sunletGraph hn, sunletDist_inl_inr, cycleDist_self]
      simp
    · rintro (j | j) hj
      · rw [receivesSignal_iff] at hj
        simp at hj
      · rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inl_inr] at hj
        have hcd : cycleDist i j = 0 := by simpa using hj.2
        rw [cycleDist_eq_zero_iff.mp hcd]
  · refine ⟨.inr i, ?_, ?_⟩
    · dsimp only
      rw [receivesSignal_self_iff]
      simp
    · rintro (j | j) hj
      · rw [receivesSignal_iff] at hj
        simp at hj
      · rw [receivesSignal_iff, edist_sunletGraph hn, Nat.cast_le, sunletDist_inr_inr] at hj
        rcases eq_or_ne i j with rfl | hne
        · rfl
        · simp only [hne, ↓reduceIte, Sum.elim_inr] at hj
          omega

/-- The all-pendant unit broadcast `Sum.elim 0 (fun _ ↦ 1)` on `sunletGraph n` has total cost `n`.
-/
theorem broadcastCost_sunletGraph_allPendant (n : ℕ) :
    broadcastCost (Sum.elim (0 : Fin n → ℕ) (fun _ : Fin n ↦ 1)) = n := by
  rw [broadcastCost_def, Fintype.sum_sum_type]
  simp

/-- Complete classification of efficient broadcasts on `sunletGraph n` (`3 ≤ n`): every efficient
broadcast either has a unique active broadcast station or equals the all-pendant unit broadcast
`Sum.elim 0 (fun _ ↦ 1)`. -/
theorem isEfficientBroadcast_sunletGraph_classification {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n → ℕ} (hf : IsEfficientBroadcast (sunletGraph n) f) :
    (∃! v, 0 < f v) ∨ f = Sum.elim (0 : Fin n → ℕ) (fun _ : Fin n ↦ 1) := by
  by_cases hinl : ∃ i : Fin n, 0 < f (.inl i)
  · obtain ⟨i, hi⟩ := hinl
    have hle := hf.le_apply_inl_of_pos_sunletGraph hn hi
    refine Or.inl (existsUnique_pos_of_eccent_le hf hi ?_)
    rw [eccent_sunletGraph_inl hn i]
    exact Nat.cast_le.mpr hle
  · by_cases hinr2 : ∃ i : Fin n, 2 ≤ f (.inr i)
    · obtain ⟨i, hi⟩ := hinr2
      have hle := hf.le_apply_inr_of_two_le_sunletGraph hn hi
      refine Or.inl (existsUnique_pos_of_eccent_le (v₀ := .inr i) hf (by omega) ?_)
      rw [eccent_sunletGraph_inr hn i]
      exact Nat.cast_le.mpr hle
    · push Not at hinl hinr2
      refine Or.inr (funext ?_)
      rintro (i | i)
      · simpa using Nat.eq_zero_of_le_zero (hinl i)
      · obtain ⟨v, hv⟩ := hf.isDominatingBroadcast (.inr i)
        rcases v with j | j
        · exact absurd hv.pos (Nat.not_lt.mpr (hinl j))
        · have hfj1 : f (.inr j) = 1 := by
            have := hv.pos
            have := hinr2 j
            omega
          have hd : sunletDist (.inr i) (.inr j) ≤ 1 := by
            have hed := hv.edist_le
            rw [edist_sunletGraph hn, hfj1] at hed
            exact_mod_cast hed
          rcases eq_or_ne i j with rfl | hne
          · simpa using hfj1
          · rw [sunletDist_inr_inr] at hd
            simp only [hne, ↓reduceIte] at hd
            omega

/-- Every efficient broadcast on `sunletGraph n` (`3 ≤ n`) has broadcast cost at least `n / 2 + 1`.
-/
theorem le_broadcastCost_of_isEfficientBroadcast_sunletGraph {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n → ℕ} (hf : IsEfficientBroadcast (sunletGraph n) f) :
    n / 2 + 1 ≤ broadcastCost f := by
  rcases isEfficientBroadcast_sunletGraph_classification hn hf with ⟨v, hv, huniq⟩ | rfl
  · have hfeq : f = Pi.single v (f v) := eq_single_of_forall_pos_imp_eq huniq
    have hdom : IsDominatingBroadcast (sunletGraph n) (Pi.single v (f v)) :=
      hfeq ▸ hf.isDominatingBroadcast
    have hecc : (sunletGraph n).eccent v ≤ f v :=
      ((isDominatingBroadcast_single_iff (sunletGraph n) v (f v)).mp hdom).2
    have hrad : ((n / 2 + 1 : ℕ) : ℕ∞) ≤ f v := by
      rw [← radius_sunletGraph hn]
      exact SimpleGraph.radius_le_eccent.trans hecc
    exact (Nat.cast_le.mp hrad).trans (le_broadcastCost f v)
  · rw [broadcastCost_sunletGraph_allPendant]
    omega

/-- Natural-number division form of the broadcast domination number of `sunletGraph n` (`3 ≤ n`):
`broadcastNumber (sunletGraph n) = n / 2 + 1`. -/
theorem broadcastNumber_sunletGraph_eq_div {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (sunletGraph n) = n / 2 + 1 := by
  apply le_antisymm (broadcastNumber_sunletGraph_le hn)
  obtain ⟨f, hopt, heff⟩ := exists_isEfficientBroadcast_isOptimalBroadcast (sunletGraph n)
  rw [← hopt.broadcastCost_eq]
  exact le_broadcastCost_of_isEfficientBroadcast_sunletGraph hn heff

/-- The broadcast domination number of `sunletGraph n` (`3 ≤ n`) equals its natural-number radius.
-/
theorem broadcastNumber_sunletGraph_eq_natRadius {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (sunletGraph n) = natRadius (sunletGraph n) := by
  rw [broadcastNumber_sunletGraph_eq_div hn, natRadius_sunletGraph_eq_div hn]

/-- Exact broadcast domination number of the sunlet graph `sunletGraph n` for `3 ≤ n`:
`broadcastNumber (sunletGraph n) = ⌈(n + 1) / 2⌉₊`. -/
theorem broadcastNumber_sunletGraph {n : ℕ} (hn : 3 ≤ n) :
    broadcastNumber (sunletGraph n) = ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [broadcastNumber_sunletGraph_eq_natRadius hn, natRadius_sunletGraph hn]

/-- Every optimal and efficient broadcast on `sunletGraph n` (`3 ≤ n`) has a unique active broadcast
station. -/
theorem existsUnique_pos_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph {n : ℕ}
    (hn : 3 ≤ n) {f : Fin n ⊕ Fin n → ℕ}
    (hopt : IsOptimalBroadcast (sunletGraph n) f)
    (heff : IsEfficientBroadcast (sunletGraph n) f) :
    ∃! v, 0 < f v := by
  rcases isEfficientBroadcast_sunletGraph_classification hn heff with huniq | rfl
  · exact huniq
  · have hcost := hopt.broadcastCost_eq
    rw [broadcastCost_sunletGraph_allPendant, broadcastNumber_sunletGraph_eq_div hn] at hcost
    omega

/-- Placing a single station of strength `n / 2 + 1` at any base vertex `.inl i` of `sunletGraph n`
(`3 ≤ n`) is an optimal dominating broadcast. -/
theorem isOptimalBroadcast_sunletGraph_single_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    IsOptimalBroadcast (sunletGraph n) (Pi.single (.inl i) (n / 2 + 1)) := by
  rw [isOptimalBroadcast_iff, broadcastCost_single, broadcastNumber_sunletGraph_eq_div hn]
  exact ⟨isDominatingBroadcast_sunletGraph_single_inl hn i, rfl⟩

/-- Every optimal and efficient broadcast on `sunletGraph n` (`3 ≤ n`) is a single-station broadcast
of strength `n / 2 + 1` centered at a base vertex `.inl i`. -/
theorem exists_eq_single_inl_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph {n : ℕ}
    (hn : 3 ≤ n) {f : Fin n ⊕ Fin n → ℕ}
    (hopt : IsOptimalBroadcast (sunletGraph n) f)
    (heff : IsEfficientBroadcast (sunletGraph n) f) :
    ∃ i : Fin n, f = Pi.single (.inl i) (n / 2 + 1) := by
  obtain ⟨v, _, huniq⟩ :=
    existsUnique_pos_of_isOptimalBroadcast_isEfficientBroadcast_sunletGraph hn hopt heff
  have hfeq : f = Pi.single v (f v) := eq_single_of_forall_pos_imp_eq huniq
  have hfv : f v = n / 2 + 1 := by
    have hcost := hopt.broadcastCost_eq
    rw [hfeq, broadcastCost_single, broadcastNumber_sunletGraph_eq_div hn] at hcost
    exact hcost
  have hdom : IsDominatingBroadcast (sunletGraph n) (Pi.single v (f v)) :=
    hfeq ▸ hopt.isDominatingBroadcast
  have hecc : (sunletGraph n).eccent v ≤ f v :=
    ((isDominatingBroadcast_single_iff (sunletGraph n) v (f v)).mp hdom).2
  rcases v with i | i
  · exact ⟨i, by rw [hfeq, hfv]⟩
  · rw [eccent_sunletGraph_inr hn i, hfv, Nat.cast_le] at hecc
    omega

/-- Concrete benchmark on $S_8$: `broadcastNumber (sunletGraph 8) = 5`. -/
theorem broadcastNumber_sunletGraph_eight :
    broadcastNumber (sunletGraph 8) = 5 := by
  rw [broadcastNumber_sunletGraph_eq_div (by omega : 3 ≤ 8)]

/-- Concrete benchmark on $S_{10}$: `broadcastNumber (sunletGraph 10) = 6`. -/
theorem broadcastNumber_sunletGraph_ten :
    broadcastNumber (sunletGraph 10) = 6 := by
  rw [broadcastNumber_sunletGraph_eq_div (by omega : 3 ≤ 10)]

/-- Concrete optimal single-station broadcast `Pi.single (.inl 0) 6` on $S_{10}$. -/
theorem isOptimalBroadcast_sunletGraph_ten_single :
    IsOptimalBroadcast (sunletGraph 10) (Pi.single (.inl 0) 6) :=
  isOptimalBroadcast_sunletGraph_single_inl (by omega : 3 ≤ 10) 0

/-- Concrete efficient single-station broadcast `Pi.single (.inl 0) 6` on $S_{10}$. -/
theorem isEfficientBroadcast_sunletGraph_ten_single :
    IsEfficientBroadcast (sunletGraph 10) (Pi.single (.inl 0) 6) :=
  isEfficientBroadcast_sunletGraph_single_inl (by omega : 3 ≤ 10) 0

end SunletBroadcastNumber

/-! ### Path-projection lower bounds, cross-branch barriers, and $\gamma_b(S_3^m) = m + 1$ -/

section ExtSunletThreeBroadcastNumber

/-- Path-projection broadcast cost lower bound: if `k` vertices `emb : Fin k → V` in a graph `G`
receive broadcast signals from a finite station subset `S`, and each station `v ∈ S` projects to an
index `i₀ : Fin k` satisfying `pathDist j.val i₀.val ≤ G.dist (emb j) v` for all reachable `emb j`,
then `(k + 2) / 3 ≤ ∑ v ∈ S, f v`. -/
theorem div_three_le_sum_of_pathDist_domination {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (emb : Fin k → V) {f : V → ℕ} (S : Finset V)
    (hproj : ∀ v ∈ S, ∃ i₀ : Fin k, ∀ j : Fin k,
      G.Reachable (emb j) v → pathDist j.val i₀.val ≤ G.dist (emb j) v)
    (hdom : ∀ j : Fin k, ∃ v ∈ S, ReceivesSignal G f v (emb j)) :
    (k + 2) / 3 ≤ ∑ v ∈ S, f v := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  · classical
    let proj : {v // v ∈ S} → Fin k := fun v ↦ (hproj v.1 v.2).choose
    have hproj_spec : ∀ (v : {v // v ∈ S}) (j : Fin k),
        G.Reachable (emb j) v.1 → pathDist j.val (proj v).val ≤ G.dist (emb j) v.1 :=
      fun v ↦ (hproj v.1 v.2).choose_spec
    let g : Fin k → ℕ := fun i ↦ ∑ v ∈ S.attach.filter (fun v ↦ proj v = i), f v.1
    have hg_cost : broadcastCost g = ∑ v ∈ S, f v := by
      calc
        broadcastCost g
          = ∑ i : Fin k, ∑ v ∈ S.attach, if proj v = i then f v.1 else 0 := by
              rw [broadcastCost_def]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [g]
              rw [Finset.sum_filter]
        _ = ∑ v ∈ S.attach, ∑ i : Fin k, if proj v = i then f v.1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ S.attach, f v.1 := by simp
        _ = ∑ v ∈ S, f v := S.sum_attach f
    have hg_dom : IsDominatingBroadcast (SimpleGraph.pathGraph k) g := by
      rw [isDominatingBroadcast_iff]
      intro j
      obtain ⟨v, hvS, hv⟩ := hdom j
      let v' : {x // x ∈ S} := ⟨v, hvS⟩
      have hmem : v' ∈ S.attach.filter (fun w ↦ proj w = proj v') :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach S v', rfl⟩
      have hfv_le : f v ≤ g (proj v') :=
        Finset.single_le_sum (f := fun w : {x // x ∈ S} ↦ f w.1) (fun _ _ ↦ Nat.zero_le _) hmem
      refine ⟨proj v', ?_⟩
      rw [receivesSignal_iff, edist_pathGraph, Nat.cast_le]
      exact ⟨lt_of_lt_of_le hv.pos hfv_le,
        (hproj_spec v' j hv.reachable).trans (hv.dist_le.trans hfv_le)⟩
    have hball : ∀ (v : Fin k) (q : ℕ), 0 < q →
        (Finset.univ.filter (fun u : Fin k ↦ (SimpleGraph.pathGraph k).edist u v ≤ q)).card ≤
          2 * q + 1 :=
      fun v q _ ↦ card_ball_pathGraph_le k v q
    have hle := div_three_le_broadcastCost_of_card_ball_le hball hg_dom
    simpa only [Fintype.card_fin, hg_cost] using hle

/-- Branch index `i : Fin m` of a vertex in `extSunletGraph m n` (`.inl i ↦ i`,
`.inr (i, _) ↦ i`). -/
def extSunletBranch {m n : ℕ} : Fin m ⊕ Fin m × Fin n → Fin m
  | .inl i => i
  | .inr (i, _) => i

/-- Unfolding lemma for `extSunletBranch`. -/
theorem extSunletBranch_def {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) :
    extSunletBranch v = match v with | .inl i => i | .inr (i, _) => i :=
  rfl

@[simp, grind =]
theorem extSunletBranch_inl {m n : ℕ} (i : Fin m) :
    extSunletBranch (n := n) (.inl i) = i :=
  rfl

@[simp, grind =]
theorem extSunletBranch_inr {m n : ℕ} (p : Fin m × Fin n) :
    extSunletBranch (.inr p) = p.1 :=
  rfl

/-- Membership in `branchSet m n i` is equivalent to having `extSunletBranch v = i`. -/
theorem mem_branchSet_iff_extSunletBranch {m n : ℕ} (i : Fin m) (v : Fin m ⊕ Fin m × Fin n) :
    v ∈ branchSet m n i ↔ extSunletBranch v = i := by
  rcases v with i' | ⟨i', j⟩ <;> simp

/-- When `v` and `w` lie on distinct branches of `extSunletGraph m n`, both base vertices
`.inl (extSunletBranch v)` and `.inl (extSunletBranch w)` lie at `extSunletDist` from `v` at most
`extSunletDist w v`. -/
theorem extSunletDist_inl_extSunletBranch_le_of_ne {m n : ℕ}
    {v w : Fin m ⊕ Fin m × Fin n} (hne : extSunletBranch v ≠ extSunletBranch w) :
    extSunletDist (.inl (extSunletBranch v)) v ≤ extSunletDist w v ∧
      extSunletDist (.inl (extSunletBranch w)) v ≤ extSunletDist w v := by
  rcases v with i | ⟨i, j⟩ <;> rcases w with i' | ⟨i', j'⟩
  · simp only [extSunletBranch_inl, extSunletDist_inl_inl, cycleDist_self]
    exact ⟨Nat.zero_le _, le_rfl⟩
  · simp only [extSunletBranch_inl, extSunletBranch_inr, extSunletDist_inl_inl,
      extSunletDist_inr_inl, cycleDist_self]
    omega
  · simp only [extSunletBranch_inr, extSunletBranch_inl, extSunletDist_inl_inr, cycleDist_self]
    omega
  · simp only [extSunletBranch_inr] at hne ⊢
    simp only [extSunletDist_inl_inr, extSunletDist_inr_inr, hne.symm, ↓reduceIte, cycleDist_self]
    omega

/-- Cross-branch barrier for `extSunletGraph m n` (`3 ≤ m`): if station `v` sends a signal to a
vertex `w` on a different branch (`extSunletBranch v ≠ extSunletBranch w`), then `v` also sends
signals to both base vertices `.inl (extSunletBranch v)` and `.inl (extSunletBranch w)`. -/
theorem ReceivesSignal.inl_extSunletBranch_of_ne {m n : ℕ} (hm : 3 ≤ m)
    {f : Fin m ⊕ Fin m × Fin n → ℕ} {v w : Fin m ⊕ Fin m × Fin n}
    (hne : extSunletBranch v ≠ extSunletBranch w)
    (hr : ReceivesSignal (extSunletGraph m n) f v w) :
    ReceivesSignal (extSunletGraph m n) f v (.inl (extSunletBranch v)) ∧
      ReceivesSignal (extSunletGraph m n) f v (.inl (extSunletBranch w)) := by
  have hle := extSunletDist_inl_extSunletBranch_le_of_ne hne
  rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le] at hr
  refine ⟨?_, ?_⟩ <;> rw [receivesSignal_iff, edist_extSunletGraph hm, Nat.cast_le]
  · exact ⟨hr.1, hle.1.trans hr.2⟩
  · exact ⟨hr.1, hle.2.trans hr.2⟩

/-- Under `3 ≤ m`, signal reception on `extSunletGraph m n` implies `extSunletDist u v ≤ f v`. -/
theorem ReceivesSignal.extSunletDist_le {m n : ℕ} (hm : 3 ≤ m)
    {f : Fin m ⊕ Fin m × Fin n → ℕ} {v u : Fin m ⊕ Fin m × Fin n}
    (h : ReceivesSignal (extSunletGraph m n) f v u) : extSunletDist u v ≤ f v := by
  have hed := h.edist_le
  rw [edist_extSunletGraph hm] at hed
  exact_mod_cast hed

/-- Embedding of the outer `n - d` pendant vertices `.inr (u, ⟨d + r, _⟩)` along branch `u` of
`extSunletGraph m n`. -/
def extSunletTailEmb {m : ℕ} (n : ℕ) (u : Fin m) (d : ℕ) (r : Fin (n - d)) :
    Fin m ⊕ Fin m × Fin n :=
  .inr (u, ⟨d + r.val, by omega⟩)

/-- Unfolding lemma for `extSunletTailEmb`. -/
theorem extSunletTailEmb_def {m : ℕ} (n : ℕ) (u : Fin m) (d : ℕ) (r : Fin (n - d)) :
    extSunletTailEmb n u d r = .inr (u, ⟨d + r.val, by omega⟩) :=
  rfl

@[simp, grind =]
theorem extSunletBranch_extSunletTailEmb {m : ℕ} (n : ℕ) (u : Fin m) (d : ℕ) (r : Fin (n - d)) :
    extSunletBranch (extSunletTailEmb n u d r) = u :=
  rfl

/-- Every vertex `v` of `extSunletGraph m n` (`0 < n - d`) admits a 1-Lipschitz projection index
`i₀ : Fin (n - d)` onto the pendant tail `extSunletTailEmb n u d`. -/
private lemma exists_pathDist_le_extSunletTailEmb {m n : ℕ} (u : Fin m) (d : ℕ)
    (hpos : 0 < n - d) (v : Fin m ⊕ Fin m × Fin n) :
    ∃ i₀ : Fin (n - d), ∀ r : Fin (n - d),
      pathDist r.val i₀.val ≤ extSunletDist (extSunletTailEmb n u d r) v := by
  rcases v with i' | ⟨i', j'⟩
  · refine ⟨⟨0, hpos⟩, fun r ↦ ?_⟩
    simp only [extSunletTailEmb, extSunletDist_inr_inl, pathDist_def]
    omega
  · by_cases hsame : i' = u ∧ d ≤ j'.val
    · rcases hsame with ⟨rfl, hdj⟩
      refine ⟨⟨j'.val - d, by omega⟩, fun r ↦ ?_⟩
      simp only [extSunletTailEmb, extSunletDist_inr_inr, ↓reduceIte, pathDist_def]
      omega
    · refine ⟨⟨0, hpos⟩, fun r ↦ ?_⟩
      rcases eq_or_ne u i' with rfl | hne
      · have hlt : j'.val < d := by omega
        simp only [extSunletTailEmb, extSunletDist_inr_inr, ↓reduceIte, pathDist_def]
        omega
      · simp only [extSunletTailEmb, extSunletDist_inr_inr, hne, ↓reduceIte, pathDist_def]
        omega

/-- Tail domination cost lower bound on `extSunletGraph m n` (`3 ≤ m`): if every pendant vertex in
the outer tail `extSunletTailEmb n u d` of length `n - d` on branch `u` receives a signal from some
station in `S`, then `((n - d) + 2) / 3 ≤ ∑ v ∈ S, f v`. -/
theorem div_three_le_sum_of_extSunletTail_domination {m n : ℕ} (hm : 3 ≤ m) (u : Fin m) (d : ℕ)
    {f : Fin m ⊕ Fin m × Fin n → ℕ} (S : Finset (Fin m ⊕ Fin m × Fin n))
    (hdom : ∀ r : Fin (n - d), ∃ v ∈ S,
      ReceivesSignal (extSunletGraph m n) f v (extSunletTailEmb n u d r)) :
    ((n - d) + 2) / 3 ≤ ∑ v ∈ S, f v := by
  rcases Nat.eq_zero_or_pos (n - d) with hzero | hpos
  · simp [hzero]
  · refine div_three_le_sum_of_pathDist_domination (extSunletTailEmb n u d) S (fun v _ ↦ ?_) hdom
    obtain ⟨i₀, hi₀⟩ := exists_pathDist_le_extSunletTailEmb u d hpos v
    exact ⟨i₀, fun r _ ↦ by rw [dist_extSunletGraph hm]; exact hi₀ r⟩

/-- Embedding of the `(2 * n + 2)`-vertex path spanning two adjacent branches `u₁` and `u₂` of
`extSunletGraph m n`, ordered from the leaf of `u₁` through `.inl u₁` and `.inl u₂` to the leaf of
`u₂`. -/
def extSunletTwoBranchEmb {m : ℕ} (n : ℕ) (u₁ u₂ : Fin m) (t : Fin (2 * n + 2)) :
    Fin m ⊕ Fin m × Fin n :=
  if ht : t.val < n then .inr (u₁, ⟨n - 1 - t.val, by omega⟩)
  else if ht1 : t.val = n then .inl u₁
  else if ht2 : t.val = n + 1 then .inl u₂
  else .inr (u₂, ⟨t.val - (n + 2), by have := t.isLt; omega⟩)

/-- Unfolding lemma for `extSunletTwoBranchEmb`. -/
theorem extSunletTwoBranchEmb_def {m : ℕ} (n : ℕ) (u₁ u₂ : Fin m) (t : Fin (2 * n + 2)) :
    extSunletTwoBranchEmb n u₁ u₂ t =
      if ht : t.val < n then .inr (u₁, ⟨n - 1 - t.val, by omega⟩)
      else if ht1 : t.val = n then .inl u₁
      else if ht2 : t.val = n + 1 then .inl u₂
      else .inr (u₂, ⟨t.val - (n + 2), by have := t.isLt; omega⟩) :=
  rfl

/-- Every vertex of `extSunletTwoBranchEmb n u₁ u₂` lies on branch `u₁` or branch `u₂`. -/
theorem extSunletBranch_extSunletTwoBranchEmb {m : ℕ} (n : ℕ) (u₁ u₂ : Fin m)
    (t : Fin (2 * n + 2)) :
    extSunletBranch (extSunletTwoBranchEmb n u₁ u₂ t) = u₁ ∨
      extSunletBranch (extSunletTwoBranchEmb n u₁ u₂ t) = u₂ := by
  dsimp [extSunletTwoBranchEmb]
  split_ifs <;> simp

/-- When `cycleDist u₁ u₂ = 1`, `extSunletTwoBranchEmb n u₁ u₂` is an isometric path embedding into
`extSunletDist`. -/
theorem extSunletDist_extSunletTwoBranchEmb {m n : ℕ} {u₁ u₂ : Fin m}
    (hadj : cycleDist u₁ u₂ = 1) (t₁ t₂ : Fin (2 * n + 2)) :
    extSunletDist (extSunletTwoBranchEmb n u₁ u₂ t₁) (extSunletTwoBranchEmb n u₁ u₂ t₂) =
      pathDist t₁.val t₂.val := by
  have hne : u₁ ≠ u₂ := by
    rintro rfl
    rw [cycleDist_self] at hadj
    omega
  have hadj' : cycleDist u₂ u₁ = 1 := by rw [cycleDist_comm]; exact hadj
  have ht₁ := t₁.isLt
  have ht₂ := t₂.isLt
  dsimp [extSunletTwoBranchEmb]
  split_ifs <;>
    simp only [extSunletDist_inl_inl, extSunletDist_inl_inr, extSunletDist_inr_inl,
      extSunletDist_inr_inr, cycleDist_self, hadj, hadj', hne, hne.symm, ↓reduceIte, pathDist_def]
    <;> omega

/-- Every vertex on branch `u₁` or branch `u₂` lies in the range of `extSunletTwoBranchEmb n u₁ u₂`.
-/
private lemma exists_extSunletTwoBranchEmb_eq {m n : ℕ} {u₁ u₂ : Fin m}
    {v : Fin m ⊕ Fin m × Fin n} (hv : extSunletBranch v = u₁ ∨ extSunletBranch v = u₂) :
    ∃ t₀ : Fin (2 * n + 2), extSunletTwoBranchEmb n u₁ u₂ t₀ = v := by
  rcases v with i | ⟨i, j⟩
  · rcases hv with h1 | h2
    · obtain rfl : i = u₁ := h1
      refine ⟨⟨n, by omega⟩, ?_⟩
      dsimp [extSunletTwoBranchEmb]
      split_ifs <;> first | rfl | omega
    · obtain rfl : i = u₂ := h2
      refine ⟨⟨n + 1, by omega⟩, ?_⟩
      dsimp [extSunletTwoBranchEmb]
      split_ifs <;> first | rfl | omega
  · have hj := j.isLt
    rcases hv with h1 | h2
    · obtain rfl : i = u₁ := h1
      refine ⟨⟨n - 1 - j.val, by omega⟩, ?_⟩
      have hlt : n - 1 - j.val < n := by omega
      simp only [extSunletTwoBranchEmb, hlt, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq,
        true_and, Fin.ext_iff]
      omega
    · obtain rfl : i = u₂ := h2
      refine ⟨⟨n + 2 + j.val, by omega⟩, ?_⟩
      have hlt : ¬(n + 2 + j.val < n) := by omega
      have heq1 : ¬(n + 2 + j.val = n) := by omega
      have heq2 : ¬(n + 2 + j.val = n + 1) := by omega
      simp only [extSunletTwoBranchEmb, hlt, ↓reduceDIte, heq1, heq2,
        Sum.inr.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
      omega

/-- Two-branch path domination cost lower bound on `extSunletGraph m n` (`3 ≤ m`): if `u₁` and `u₂`
are adjacent base indices (`cycleDist u₁ u₂ = 1`) and every vertex along `extSunletTwoBranchEmb`
receives a signal from some station in `S` supported on branches `u₁` and `u₂`, then
`(2 * n + 4) / 3 ≤ ∑ v ∈ S, f v`. -/
theorem div_three_le_sum_of_extSunletTwoBranch_domination {m n : ℕ} (hm : 3 ≤ m)
    {u₁ u₂ : Fin m} (hadj : cycleDist u₁ u₂ = 1) {f : Fin m ⊕ Fin m × Fin n → ℕ}
    (S : Finset (Fin m ⊕ Fin m × Fin n))
    (hS : ∀ v ∈ S, extSunletBranch v = u₁ ∨ extSunletBranch v = u₂)
    (hdom : ∀ t : Fin (2 * n + 2), ∃ v ∈ S,
      ReceivesSignal (extSunletGraph m n) f v (extSunletTwoBranchEmb n u₁ u₂ t)) :
    (2 * n + 4) / 3 ≤ ∑ v ∈ S, f v := by
  refine div_three_le_sum_of_pathDist_domination (extSunletTwoBranchEmb n u₁ u₂) S
    (fun v hv ↦ ?_) hdom
  obtain ⟨t₀, rfl⟩ := exists_extSunletTwoBranchEmb_eq (hS v hv)
  refine ⟨t₀, fun t _ ↦ ?_⟩
  rw [dist_extSunletGraph hm, extSunletDist_extSunletTwoBranchEmb hadj]

private lemma fin3_cycleDist_eq_one : ∀ a b : Fin 3, a ≠ b → cycleDist a b = 1 := by
  decide

private lemma fin3_other_two (u₀ : Fin 3) :
    ∃ u₁ u₂ : Fin 3, u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ ∀ u : Fin 3, u = u₀ ∨ u = u₁ ∨ u = u₂ := by
  revert u₀
  decide

private lemma extSunletDist_inl_fin3_eq {m : ℕ} (X : Fin 3 ⊕ Fin 3 × Fin m) (u : Fin 3) :
    extSunletDist (.inl u) X =
      if u = extSunletBranch X then extSunletDist X (.inl (extSunletBranch X))
      else extSunletDist X (.inl (extSunletBranch X)) + 1 := by
  by_cases hu : u = extSunletBranch X
  · subst hu
    simp [extSunletDist_comm]
  · have hc : cycleDist u (extSunletBranch X) = 1 := fin3_cycleDist_eq_one u _ hu
    simp only [hu, ↓reduceIte]
    rcases X with i | ⟨i, j⟩
    · change cycleDist u i = cycleDist i i + 1
      rw [cycleDist_self, zero_add]
      exact hc
    · change cycleDist u i + (j.val + 1) = ((j.val + 1) + cycleDist i i) + 1
      rw [cycleDist_self]
      have hci : cycleDist u i = 1 := hc
      omega

private lemma sum_three_disjoint_le_broadcastCost {V : Type*} [Fintype V]
    (f : V → ℕ) (X : V) {S₁ S₂ : Finset V} (hX₁ : X ∉ S₁) (hX₂ : X ∉ S₂)
    (hdisj : Disjoint S₁ S₂) :
    f X + (∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v) ≤ broadcastCost f := by
  classical
  have hX : X ∉ S₁ ∪ S₂ := by simp [hX₁, hX₂]
  calc
    f X + (∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v)
      = f X + ((∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v)) := by omega
    _ = f X + ∑ v ∈ S₁ ∪ S₂, f v := by rw [Finset.sum_union hdisj]
    _ = ∑ v ∈ insert X (S₁ ∪ S₂), f v := (Finset.sum_insert hX).symm
    _ ≤ ∑ v ∈ Finset.univ, f v :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = broadcastCost f := (broadcastCost_def f).symm

private lemma sum_four_disjoint_le_broadcastCost {V : Type*} [Fintype V]
    (f : V → ℕ) (X : V) {S₀ S₁ S₂ : Finset V}
    (hX₀ : X ∉ S₀) (hX₁ : X ∉ S₁) (hX₂ : X ∉ S₂)
    (hd01 : Disjoint S₀ S₁) (hd02 : Disjoint S₀ S₂) (hd12 : Disjoint S₁ S₂) :
    f X + (∑ v ∈ S₀, f v) + (∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v) ≤ broadcastCost f := by
  classical
  have hd0_12 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩
  have hX : X ∉ S₀ ∪ (S₁ ∪ S₂) := by simp [hX₀, hX₁, hX₂]
  calc
    f X + (∑ v ∈ S₀, f v) + (∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v)
      = f X + ((∑ v ∈ S₀, f v) + ((∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v))) := by omega
    _ = f X + ((∑ v ∈ S₀, f v) + ∑ v ∈ S₁ ∪ S₂, f v) := by rw [Finset.sum_union hd12]
    _ = f X + ∑ v ∈ S₀ ∪ (S₁ ∪ S₂), f v := by rw [Finset.sum_union hd0_12]
    _ = ∑ v ∈ insert X (S₀ ∪ (S₁ ∪ S₂)), f v := (Finset.sum_insert hX).symm
    _ ≤ ∑ v ∈ Finset.univ, f v :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = broadcastCost f := (broadcastCost_def f).symm

/-- Single-base-reception path-splitting lower bound on `extSunletGraph 3 m`: if `f` is efficient
and station `X` sends a signal to `.inl (extSunletBranch X)` with strength `f X` equal to its base
distance (`0 < f X`), the remaining uncovered vertices split into an `(m - 2 * f X)`-pendant tail
and a `(2 * m + 2)`-vertex two-branch path, forcing `m + 1 ≤ broadcastCost f`. -/
private lemma le_broadcastCost_extSunletThree_of_eq_baseDist {m : ℕ}
    {f : Fin 3 ⊕ Fin 3 × Fin m → ℕ} (heff : IsEfficientBroadcast (extSunletGraph 3 m) f)
    {X : Fin 3 ⊕ Fin 3 × Fin m} (hk_pos : 0 < f X)
    (hX_u0 : ReceivesSignal (extSunletGraph 3 m) f X (.inl (extSunletBranch X)))
    (hkl : f X = extSunletDist X (.inl (extSunletBranch X))) :
    m + 1 ≤ broadcastCost f := by
  have hm3 : 3 ≤ 3 := le_rfl
  let k : ℕ := f X
  let u₀ : Fin 3 := extSunletBranch X
  obtain ⟨u₁, u₂, hu01, hu02, hu12, htri⟩ := fin3_other_two u₀
  obtain ⟨jX, hjX_eq, hjX_val⟩ : ∃ jX : Fin m, X = .inr (u₀, jX) ∧ jX.val + 1 = k := by
    rcases hX : X with i | ⟨i, jX⟩
    · have hl0 : k = 0 := by simpa [k, u₀, hX] using hkl
      omega
    · refine ⟨jX, by simp [u₀, hX], ?_⟩
      have hl_val : k = jX.val + 1 := by simpa [k, u₀, hX] using hkl
      omega
  let S₁ : Finset (Fin 3 ⊕ Fin 3 × Fin m) :=
    Finset.univ.filter (fun v ↦ extSunletBranch v = u₀ ∧ v ≠ X)
  let S₂ : Finset (Fin 3 ⊕ Fin 3 × Fin m) :=
    Finset.univ.filter (fun v ↦ extSunletBranch v = u₁ ∨ extSunletBranch v = u₂)
  have hS₁_dom : ∀ r : Fin (m - 2 * k), ∃ v ∈ S₁,
      ReceivesSignal (extSunletGraph 3 m) f v (extSunletTailEmb m u₀ (2 * k) r) := by
    intro r
    let w := extSunletTailEmb m u₀ (2 * k) r
    obtain ⟨Y, hYw⟩ := heff.isDominatingBroadcast w
    have hYX : Y ≠ X := by
      intro hYX_eq
      rw [hYX_eq] at hYw
      have hd : extSunletDist w X ≤ k := hYw.extSunletDist_le hm3
      rw [hjX_eq] at hd
      simp only [w, extSunletTailEmb, extSunletDist_inr_inr, ↓reduceIte, pathDist_def] at hd
      omega
    have hY_br : extSunletBranch Y = u₀ := by
      by_contra hne_br
      have hne' : extSunletBranch Y ≠ extSunletBranch w := by simpa [w] using hne_br
      have hY_u0 := (hYw.inl_extSunletBranch_of_ne hm3 hne').2
      rw [extSunletBranch_extSunletTailEmb] at hY_u0
      exact hYX (heff.eq_of_receivesSignal hY_u0 hX_u0)
    exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY_br, hYX⟩, hYw⟩
  have hS₂_dom : ∀ t : Fin (2 * m + 2), ∃ v ∈ S₂,
      ReceivesSignal (extSunletGraph 3 m) f v (extSunletTwoBranchEmb m u₁ u₂ t) := by
    intro t
    let w := extSunletTwoBranchEmb m u₁ u₂ t
    have hw_ne : extSunletBranch w ≠ u₀ := by
      rcases extSunletBranch_extSunletTwoBranchEmb m u₁ u₂ t with hw1 | hw2
      · rw [hw1]; exact hu01.symm
      · rw [hw2]; exact hu02.symm
    obtain ⟨Y, hYw⟩ := heff.isDominatingBroadcast w
    have hY_not_u0 : extSunletBranch Y ≠ u₀ := by
      intro hY0
      have hne_br : extSunletBranch Y ≠ extSunletBranch w := by rw [hY0]; exact hw_ne.symm
      obtain ⟨hY_self, hY_w⟩ := hYw.inl_extSunletBranch_of_ne hm3 hne_br
      rw [hY0] at hY_self
      have hYX : Y = X := heff.eq_of_receivesSignal hY_self hX_u0
      rw [hYX] at hY_w
      have hd : extSunletDist (.inl (extSunletBranch w)) X ≤ k := hY_w.extSunletDist_le hm3
      rw [extSunletDist_inl_fin3_eq X (extSunletBranch w)] at hd
      simp only [u₀] at hw_ne
      simp only [hw_ne, ↓reduceIte, ← hkl] at hd
      exact absurd hd (by omega)
    have hY_br : extSunletBranch Y = u₁ ∨ extSunletBranch Y = u₂ :=
      (htri (extSunletBranch Y)).resolve_left hY_not_u0
    exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY_br⟩, hYw⟩
  have hS₁_le : (m - 2 * k + 2) / 3 ≤ ∑ v ∈ S₁, f v :=
    div_three_le_sum_of_extSunletTail_domination hm3 u₀ (2 * k) S₁ hS₁_dom
  have hS₂_le : (2 * m + 4) / 3 ≤ ∑ v ∈ S₂, f v :=
    div_three_le_sum_of_extSunletTwoBranch_domination hm3 (fin3_cycleDist_eq_one u₁ u₂ hu12) S₂
      (fun v hv ↦ (Finset.mem_filter.mp hv).2) hS₂_dom
  have hX₁ : X ∉ S₁ := by simp [S₁]
  have hX₂ : X ∉ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬(u₀ = u₁ ∨ u₀ = u₂)
    push Not
    exact ⟨hu01, hu02⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (Finset.mem_filter.mp hv₁).2.1
    have h2 := (Finset.mem_filter.mp hv₂).2
    rw [h1] at h2
    exact h2.elim hu01 hu02
  have htot := sum_three_disjoint_le_broadcastCost f X hX₁ hX₂ hdisj
  change k + (∑ v ∈ S₁, f v) + (∑ v ∈ S₂, f v) ≤ broadcastCost f at htot
  omega

/-- All-base-reception path-splitting lower bound on `extSunletGraph 3 m`: if `f` is efficient and
station `X` satisfies `extSunletDist X (.inl (extSunletBranch X)) + 1 ≤ f X`, then `X` covers all
three base vertices and the uncovered pendants split into three independent branch tails, forcing
`m + 1 ≤ broadcastCost f`. -/
private lemma le_broadcastCost_extSunletThree_of_succ_baseDist_le {m : ℕ}
    {f : Fin 3 ⊕ Fin 3 × Fin m → ℕ} (heff : IsEfficientBroadcast (extSunletGraph 3 m) f)
    {X : Fin 3 ⊕ Fin 3 × Fin m}
    (hcase2 : extSunletDist X (.inl (extSunletBranch X)) + 1 ≤ f X) :
    m + 1 ≤ broadcastCost f := by
  have hm3 : 3 ≤ 3 := le_rfl
  let k : ℕ := f X
  let u₀ : Fin 3 := extSunletBranch X
  let l : ℕ := extSunletDist X (.inl (extSunletBranch X))
  obtain ⟨u₁, u₂, hu01, hu02, hu12, -⟩ := fin3_other_two u₀
  have hX_all : ∀ u : Fin 3, ReceivesSignal (extSunletGraph 3 m) f X (.inl u) := by
    intro u
    rw [receivesSignal_iff, edist_extSunletGraph hm3, Nat.cast_le, extSunletDist_inl_fin3_eq X u]
    refine ⟨by omega, ?_⟩
    change (if u = u₀ then l else l + 1) ≤ k
    split_ifs <;> omega
  have hsame_branch : ∀ {Y w : Fin 3 ⊕ Fin 3 × Fin m},
      ReceivesSignal (extSunletGraph 3 m) f Y w → Y ≠ X →
        extSunletBranch Y = extSunletBranch w := by
    intro Y w hYw hYX
    by_contra hne_br
    have hY_base := (hYw.inl_extSunletBranch_of_ne hm3 hne_br).1
    exact hYX (heff.eq_of_receivesSignal hY_base (hX_all (extSunletBranch Y)))
  let S : Fin 3 → Finset (Fin 3 ⊕ Fin 3 × Fin m) :=
    fun u ↦ Finset.univ.filter (fun v ↦ extSunletBranch v = u ∧ v ≠ X)
  have hS₀_dom : ∀ r : Fin (m - (k + l)), ∃ v ∈ S u₀,
      ReceivesSignal (extSunletGraph 3 m) f v (extSunletTailEmb m u₀ (k + l) r) := by
    intro r
    let w := extSunletTailEmb m u₀ (k + l) r
    obtain ⟨Y, hYw⟩ := heff.isDominatingBroadcast w
    have hYX : Y ≠ X := by
      intro hYX_eq
      rw [hYX_eq] at hYw
      have hd : extSunletDist w X ≤ k := hYw.extSunletDist_le hm3
      rcases hX : X with i | ⟨i, jX⟩
      · have hi : u₀ = i := by simp [u₀, hX]
        have hl0 : l = 0 := by simp [l, hX]
        rw [hX] at hd
        simp only [w, extSunletTailEmb, hi, hl0, extSunletDist_inr_inl, cycleDist_self] at hd
        omega
      · have hi : u₀ = i := by simp [u₀, hX]
        have hlj : l = jX.val + 1 := by simp [l, hX]
        rw [hX] at hd
        simp only [w, extSunletTailEmb, hi, extSunletDist_inr_inr, ↓reduceIte, pathDist_def] at hd
        omega
    exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, by simpa [w] using hsame_branch hYw hYX,
      hYX⟩, hYw⟩
  have hS_other_dom : ∀ {u : Fin 3}, u ≠ u₀ →
      ∀ r : Fin (m - (k - (l + 1))), ∃ v ∈ S u,
        ReceivesSignal (extSunletGraph 3 m) f v (extSunletTailEmb m u (k - (l + 1)) r) := by
    intro u hu r
    let w := extSunletTailEmb m u (k - (l + 1)) r
    obtain ⟨Y, hYw⟩ := heff.isDominatingBroadcast w
    have hYX : Y ≠ X := by
      intro hYX_eq
      rw [hYX_eq] at hYw
      have hd : extSunletDist w X ≤ k := hYw.extSunletDist_le hm3
      have hc : cycleDist u u₀ = 1 := fin3_cycleDist_eq_one u u₀ hu
      rcases hX : X with i | ⟨i, jX⟩
      · have hi : i = u₀ := by simp [u₀, hX]
        have hl0 : l = 0 := by simp [l, hX]
        rw [hX, hi] at hd
        simp only [w, extSunletTailEmb, hl0, extSunletDist_inr_inl, hc] at hd
        omega
      · have hi : i = u₀ := by simp [u₀, hX]
        have hlj : l = jX.val + 1 := by simp [l, hX]
        rw [hX, hi] at hd
        simp only [w, extSunletTailEmb, extSunletDist_inr_inr, hu, ↓reduceIte, hc] at hd
        omega
    exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, by simpa [w] using hsame_branch hYw hYX,
      hYX⟩, hYw⟩
  have hlen_eq : m - (k - (l + 1)) = m + l + 1 - k := by omega
  have hS₀_le : (m - (k + l) + 2) / 3 ≤ ∑ v ∈ S u₀, f v :=
    div_three_le_sum_of_extSunletTail_domination hm3 u₀ (k + l) (S u₀) hS₀_dom
  have hS₁_le : (m + l + 1 - k + 2) / 3 ≤ ∑ v ∈ S u₁, f v := by
    rw [← hlen_eq]
    exact div_three_le_sum_of_extSunletTail_domination hm3 u₁ (k - (l + 1)) (S u₁)
      (hS_other_dom hu01.symm)
  have hS₂_le : (m + l + 1 - k + 2) / 3 ≤ ∑ v ∈ S u₂, f v := by
    rw [← hlen_eq]
    exact div_three_le_sum_of_extSunletTail_domination hm3 u₂ (k - (l + 1)) (S u₂)
      (hS_other_dom hu02.symm)
  have hdisj_S : ∀ {a b : Fin 3}, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab (((Finset.mem_filter.mp hva).2.1).symm.trans (Finset.mem_filter.mp hvb).2.1)
  have htot := sum_four_disjoint_le_broadcastCost f X
    (by simp [S]) (by simp [S]) (by simp [S])
    (hdisj_S hu01) (hdisj_S hu02) (hdisj_S hu12)
  change k + (∑ v ∈ S u₀, f v) + (∑ v ∈ S u₁, f v) + (∑ v ∈ S u₂, f v) ≤ broadcastCost f at htot
  omega

/-- Exact broadcast domination number of the 3-sunlet graph of degree `m`:
`broadcastNumber (extSunletGraph 3 m) = m + 1` for every natural number `m`. -/
theorem broadcastNumber_extSunletGraph_three (m : ℕ) :
    broadcastNumber (extSunletGraph 3 m) = m + 1 := by
  have hm3 : 3 ≤ 3 := le_rfl
  apply le_antisymm
  · simpa [Nat.add_comm] using broadcastNumber_extSunletGraph_le (n := m) hm3
  · rcases Nat.eq_zero_or_pos m with rfl | _
    · have : Nonempty (Fin 3 ⊕ Fin 3 × Fin 0) := ⟨.inl 0⟩
      simpa using one_le_broadcastNumber_of_nonempty (extSunletGraph 3 0)
    · obtain ⟨f, hopt, heff⟩ := exists_isEfficientBroadcast_isOptimalBroadcast (extSunletGraph 3 m)
      rw [← hopt.broadcastCost_eq]
      obtain ⟨X, hX0⟩ := heff.isDominatingBroadcast (.inl 0)
      let l : ℕ := extSunletDist X (.inl (extSunletBranch X))
      have hl_le : l ≤ f X := by
        have hd0 : extSunletDist (.inl 0) X ≤ f X := hX0.extSunletDist_le hm3
        rw [extSunletDist_inl_fin3_eq X 0] at hd0
        change (if (0 : Fin 3) = extSunletBranch X then l else l + 1) ≤ f X at hd0
        split_ifs at hd0 <;> omega
      have hX_u0 : ReceivesSignal (extSunletGraph 3 m) f X (.inl (extSunletBranch X)) := by
        rw [receivesSignal_iff, edist_extSunletGraph hm3, Nat.cast_le, extSunletDist_inl_fin3_eq]
        exact ⟨hX0.pos, by simpa [l] using hl_le⟩
      rcases lt_or_ge (f X) (l + 1) with hcase1 | hcase2
      · exact le_broadcastCost_extSunletThree_of_eq_baseDist heff hX0.pos hX_u0 (by omega)
      · exact le_broadcastCost_extSunletThree_of_succ_baseDist_le heff hcase2

/-- The broadcast domination number of `extSunletGraph 3 m` equals its natural-number radius for
every `m : ℕ`. -/
theorem broadcastNumber_extSunletGraph_three_eq_natRadius (m : ℕ) :
    broadcastNumber (extSunletGraph 3 m) = natRadius (extSunletGraph 3 m) := by
  rw [broadcastNumber_extSunletGraph_three, natRadius_extSunletGraph (by omega : 3 ≤ 3)]
  omega

/-- Placing a single station of strength `m + 1` at any base vertex `.inl i` of `extSunletGraph 3 m`
is an optimal dominating broadcast. -/
theorem isOptimalBroadcast_extSunletGraph_three_single_inl (m : ℕ) (i : Fin 3) :
    IsOptimalBroadcast (extSunletGraph 3 m) (Pi.single (.inl i) (m + 1)) := by
  rw [isOptimalBroadcast_iff, broadcastCost_single, broadcastNumber_extSunletGraph_three]
  refine ⟨?_, rfl⟩
  have h1 : 3 / 2 + m = m + 1 := by omega
  rw [← h1]
  exact isDominatingBroadcast_extSunletGraph_single_inl (by omega : 3 ≤ 3) i

/-- Placing a single station of strength `m + 1` at any base vertex `.inl i` of `extSunletGraph 3 m`
is an efficient broadcast. -/
theorem isEfficientBroadcast_extSunletGraph_three_single_inl (m : ℕ) (i : Fin 3) :
    IsEfficientBroadcast (extSunletGraph 3 m) (Pi.single (.inl i) (m + 1)) := by
  have h1 : 3 / 2 + m = m + 1 := by omega
  rw [← h1]
  exact isEfficientBroadcast_extSunletGraph_single_inl (by omega : 3 ≤ 3) i

end ExtSunletThreeBroadcastNumber

end Papers.arxiv_2011_14993
