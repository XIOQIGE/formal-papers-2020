module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_06481.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Rational-Enumeration Helpers for Infinite Equity

Shared rational enumeration in `(0, 1)`, parity-block and cross-set pairing functions, finite
strictly monotone extraction from `Set.encard`, and factorial-block stream templates used in the
impossibility proofs of Section 4 (`\label{T1}`, `\label{T2}`, `\label{T3}`) of Ram S. Dubey and
Giorgio Laguzzi, *"Equitable preference relations on infinite utility streams"*
(`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».qn`, `infinite_qn_in_Ioo`, `not_exists_disjoint_Ioo`: fixed
  enumeration of `ℚ ∩ (0, 1)` and uncountability obstruction against disjoint open intervals
  indexed by `(0, 1)`.
- `Papers.«arxiv-2012.06481».isAN_involution_finset`: invariance of `AN`-respecting relations under
  finitely supported involutions on `ℕ`.
- `Papers.«arxiv-2012.06481».parityBlockPairing`, `crossPairing`: pairing functions built from
  adjacent parity blocks `(2n, 2n + 1)` and cross-set bijections `↥A ≃ ↥B`.
- `Papers.«arxiv-2012.06481».exists_strictMono_fin_of_encard`: extraction of `k` strictly increasing
  elements in `Y ⊆ ℝ` from `k ≤ Y.encard`.
- `Papers.«arxiv-2012.06481».boldL`, `boldU`, `boldLU`, `boldI`, `boldIPairing`, `t23Stream`,
  `no_swf_mono_of_six_elts_aux`, `no_swf_of_eight_elts_aux`: factorial-block partition of `ℕ` and
  abstract contradiction engines for Theorems 2 and 3.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4.1 (lines 744–830): rational enumeration and disjoint open-interval argument.
  - Section 4.2 & Appendix (lines 1185–1333): factorial-block partition `I ∪ L(r) ∪ U(r) = ℕ` and
    6-element / 8-element stream constructions.

## Formalization notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2012_06481

section RationalEnumeration

/-- Subset `ℚ ∩ (0, 1)` of `ℝ`. -/
def Q01 : Set ℝ :=
  {x : ℝ | ∃ r : ℚ, x = r ∧ 0 < r ∧ r < 1}

/-- Equivalence enumerating `ℚ ∩ (0, 1)`. -/
noncomputable def q01Equiv : ℕ ≃ ↥Q01 :=
  have : Countable ↥Q01 := by
    let f : ↥Q01 → ℚ := fun x ↦ x.2.choose
    have hinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (x.2.choose_spec.1.trans ((congrArg ((↑) : ℚ → ℝ) hxy).trans
        y.2.choose_spec.1.symm))
    exact hinj.countable
  have : Infinite ↥Q01 := by
    let f : ℕ → ↥Q01 := fun n ↦
      ⟨((1 / ((n : ℚ) + 2) : ℚ) : ℝ), 1 / ((n : ℚ) + 2), rfl, by positivity, by
        rw [div_lt_one (by positivity)]
        have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
        linarith⟩
    have hinj : Function.Injective f := by
      intro m n hmn
      have h1 : ((1 / ((m : ℚ) + 2) : ℚ) : ℝ) = ((1 / ((n : ℚ) + 2) : ℚ) : ℝ) :=
        congrArg Subtype.val hmn
      have h2 : (1 / ((m : ℚ) + 2) : ℚ) = 1 / ((n : ℚ) + 2) := Rat.cast_injective h1
      have hm : (0 : ℚ) < (m : ℚ) + 2 := by positivity
      have hn : (0 : ℚ) < (n : ℚ) + 2 := by positivity
      rw [one_div, one_div, inv_inj] at h2
      have hmn' : (m : ℚ) = n := by linarith
      exact Nat.cast_injective hmn'
    exact Infinite.of_injective f hinj
  (nonempty_equiv_of_countable (α := ℕ) (β := ↥Q01)).some

/-- Fixed enumeration of `ℚ ∩ (0, 1)` used across the Section 4 impossibility proofs. -/
noncomputable def qn (n : ℕ) : ℝ :=
  (q01Equiv n).1

/-- Every term `qn n` is strictly positive. -/
lemma qn_pos (n : ℕ) : 0 < qn n := by
  rcases (q01Equiv n).2 with ⟨r, hr, hr0, _⟩
  rw [qn, hr]
  exact Rat.cast_pos.mpr hr0

/-- Every term `qn n` is strictly less than `1`. -/
lemma qn_lt_one (n : ℕ) : qn n < 1 := by
  rcases (q01Equiv n).2 with ⟨r, hr, _, hr1⟩
  rw [qn, hr]
  exact_mod_cast hr1

/-- The rational enumeration `qn` is injective. -/
lemma qn_injective : Function.Injective qn := by
  intro m n hmn
  exact q01Equiv.injective (Subtype.ext hmn)

/-- For any `0 ≤ u < v ≤ 1`, there exists `n : ℕ` with `u < qn n < v`. -/
lemma exists_qn_btwn {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    ∃ n : ℕ, u < qn n ∧ qn n < v := by
  obtain ⟨r, hur, hrv⟩ := exists_rat_btwn huv
  have hr0 : (0 : ℚ) < r := Rat.cast_pos.mp (lt_of_le_of_lt hu hur)
  have hr1 : r < 1 := by exact_mod_cast lt_of_lt_of_le hrv hv
  let x : ↥Q01 := ⟨(r : ℝ), r, rfl, hr0, hr1⟩
  refine ⟨q01Equiv.symm x, ?_, ?_⟩
  · change u < (q01Equiv (q01Equiv.symm x)).1
    rw [q01Equiv.apply_symm_apply]
    exact hur
  · change (q01Equiv (q01Equiv.symm x)).1 < v
    rw [q01Equiv.apply_symm_apply]
    exact hrv

/-- For any `0 ≤ u < v ≤ 1`, infinitely many indices `n : ℕ` satisfy `u < qn n < v`. -/
lemma infinite_qn_in_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    {n : ℕ | u < qn n ∧ qn n < v}.Infinite := by
  intro hfin
  let F : Finset ℕ := hfin.toFinset
  by_cases hne : F.Nonempty
  · let M : ℝ := F.sup' hne qn
    have hMv : M < v := by
      rw [Finset.sup'_lt_iff]
      intro n hn
      exact ((hfin.mem_toFinset).mp hn).2
    have huM : max u M < v := max_lt huv hMv
    obtain ⟨n, hn1, hn2⟩ := exists_qn_btwn (le_trans hu (le_max_left u M)) hv huM
    have hn_mem : n ∈ F := hfin.mem_toFinset.mpr ⟨lt_of_le_of_lt (le_max_left u M) hn1, hn2⟩
    have hn_le : qn n ≤ M := Finset.le_sup' qn hn_mem
    have hlt : M < qn n := lt_of_le_of_lt (le_max_right u M) hn1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨n, hn1, hn2⟩ := exists_qn_btwn hu hv huv
    have hn_mem : n ∈ F := hfin.mem_toFinset.mpr ⟨hn1, hn2⟩
    rw [hne] at hn_mem
    exact (Finset.notMem_empty n hn_mem).elim

/-- Uncountability obstruction: there is no family of pairwise disjoint nonempty open intervals
`(f r, g r)` indexed by `r ∈ (0, 1)`. -/
lemma not_exists_disjoint_Ioo (f g : Set.Ioo (0 : ℝ) 1 → ℝ)
    (hfg : ∀ r, f r < g r) (hdisj : ∀ r s, r < s → g r < f s) : False := by
  classical
  let q : Set.Ioo (0 : ℝ) 1 → ℚ := fun r ↦ Classical.choose (exists_rat_btwn (hfg r))
  have hq : ∀ r, f r < (q r : ℝ) ∧ (q r : ℝ) < g r :=
    fun r ↦ Classical.choose_spec (exists_rat_btwn (hfg r))
  have hinj : Function.Injective q := by
    intro r s hrs
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · have h1 := (hq r).2
      have h2 := hdisj r s hlt
      have h3 := (hq s).1
      rw [hrs] at h1
      linarith
    · rfl
    · have h1 := (hq s).2
      have h2 := hdisj s r hgt
      have h3 := (hq r).1
      rw [← hrs] at h1
      linarith
  have hcount : Countable (Set.Ioo (0 : ℝ) 1) := hinj.countable
  open Cardinal in
  have hlt : Cardinal.aleph0 < #(Set.Ioo (0 : ℝ) 1) := by
    rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)]
    exact Cardinal.aleph0_lt_continuum
  have hunc : Uncountable (Set.Ioo (0 : ℝ) 1) := Cardinal.aleph0_lt_mk_iff.mp hlt
  exact hunc.not_countable hcount

end RationalEnumeration

section PairingHelpers

/-- Any SWR satisfying Finite Anonymity is indifferent between `y` and `y ∘ g` for every
finitely supported involution `g : ℕ → ℕ`. -/
lemma isAN_involution_finset {Y : Set ℝ} {R : (ℕ → Y) → (ℕ → Y) → Prop}
    (hSWR : IsPreorder (ℕ → Y) R) (hAN : IsAN R) (y : ℕ → Y) :
    ∀ (S : Finset ℕ) (g : ℕ → ℕ),
      (∀ k, g (g k) = k) → (∀ k, k ∉ S → g k = k) →
      AntisymmRel R y (fun k ↦ y (g k)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro g _ hsupp
    have heq : (fun k ↦ y (g k)) = y :=
      funext fun k ↦ congrArg y (hsupp k (Finset.notMem_empty k))
    rw [heq]
  | insert n S _ ih =>
    intro g hinv hsupp
    by_cases hgn : g n = n
    · refine ih g hinv fun k hk ↦ ?_
      by_cases hkn : k = n
      · exact hkn ▸ hgn
      · exact hsupp k (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hkn hk)
    · have hm_mem : g n ∈ insert n S := by
        by_contra hnot
        have hgm : g (g n) = g n := hsupp (g n) hnot
        rw [hinv n] at hgm
        exact hgn hgm.symm
      have hmS : g n ∈ S := (Finset.mem_insert.mp hm_mem).resolve_left hgn
      let g' : ℕ → ℕ := fun k ↦ g (Equiv.swap n (g n) k)
      have hg'_inv : ∀ k, g' (g' k) = k := by
        intro k
        dsimp only [g']
        by_cases hkn : k = n
        · rw [hkn, Equiv.swap_apply_left, hinv n, Equiv.swap_apply_left, hinv n]
        · by_cases hkm : k = g n
          · rw [hkm]; simp only [Equiv.swap_apply_right]
          · have hgkn : g k ≠ n := fun h ↦ hkm (by rw [← h, hinv k])
            have hgkm : g k ≠ g n := fun h ↦ hkn (by rw [← hinv k, h, hinv n])
            rw [Equiv.swap_apply_of_ne_of_ne hkn hkm,
              Equiv.swap_apply_of_ne_of_ne hgkn hgkm, hinv k]
      have hg'_supp : ∀ k, k ∉ S → g' k = k := by
        intro k hk
        dsimp only [g']
        by_cases hkn : k = n
        · rw [hkn, Equiv.swap_apply_left, hinv n]
        · have hkm : k ≠ g n := fun h ↦ hk (h ▸ hmS)
          have hk_ins : k ∉ insert n S := fun hmem ↦ (Finset.mem_insert.mp hmem).elim hkn hk
          rw [Equiv.swap_apply_of_ne_of_ne hkn hkm, hsupp k hk_ins]
      have h1 := ih g' hg'_inv hg'_supp
      have h2 := isAN_iff_swap.mp hAN (fun k ↦ y (g' k)) n (g n)
      have hcomp : (fun k ↦ y (g' (Equiv.swap n (g n) k))) = fun k ↦ y (g k) := by
        ext k
        simp [g']
      rw [hcomp] at h2
      exact ⟨hSWR.trans _ _ _ h1.1 h2.1, hSWR.trans _ _ _ h2.2 h1.2⟩

/-- Involution on `ℕ` swapping `2n` and `2n + 1` for every `n : ℕ`. -/
def paritySwap (t : ℕ) : ℕ :=
  if t % 2 = 0 then t + 1 else t - 1

/-- `paritySwap` preserves block index `t / 2`. -/
lemma paritySwap_div2 (t : ℕ) : paritySwap t / 2 = t / 2 := by
  dsimp only [paritySwap]
  split_ifs with h
  · omega
  · have ht1 : 1 ≤ t := by omega
    omega

/-- `paritySwap` is an involution on `ℕ`. -/
lemma paritySwap_invol (t : ℕ) : paritySwap (paritySwap t) = t := by
  dsimp only [paritySwap]
  split_ifs <;> omega

/-- Value of `paritySwap` on even indices. -/
lemma paritySwap_even {t : ℕ} (ht : t % 2 = 0) : paritySwap t = t + 1 := by
  simp [paritySwap, ht]

/-- Value of `paritySwap` on odd indices. -/
lemma paritySwap_odd {t : ℕ} (ht : t % 2 ≠ 0) : paritySwap t = t - 1 := by
  simp [paritySwap, ht]

/-- Distance `|paritySwap t - t|` is always `1`. -/
lemma paritySwap_dist (t : ℕ) : Int.natAbs ((paritySwap t : ℤ) - t) = 1 := by
  dsimp only [paritySwap]
  split_ifs with h
  · push_cast; omega
  · have ht1 : 1 ≤ t := by omega
    rw [Nat.cast_sub ht1]
    push_cast
    omega

/-- Pairing function swapping `(2n, 2n + 1)` for every block index `n ∈ A`. -/
def parityBlockPairing (A : Set ℕ) : PairingFn :=
  Order.PairingFn.ofInvolution {t : ℕ | t / 2 ∈ A} paritySwap
    (fun t ht ↦ by simp only [Set.mem_ofPred_eq] at ht ⊢; rwa [paritySwap_div2])
    (fun t _ ↦ paritySwap_invol t)

@[simp]
lemma dom_parityBlockPairing (A : Set ℕ) :
    (parityBlockPairing A).Dom = {t : ℕ | t / 2 ∈ A} :=
  rfl

@[simp]
lemma apply_parityBlockPairing (A : Set ℕ) (t : ℕ)
    (ht : t ∈ (parityBlockPairing A).Dom) :
    (parityBlockPairing A).apply t ht = paritySwap t :=
  rfl

/-- Every parity-block pairing moves indices by distance at most `1`. -/
lemma parityBlockPairing_bound_one (A : Set ℕ) (t : ℕ)
    (ht : t ∈ (parityBlockPairing A).Dom) :
    Int.natAbs (((parityBlockPairing A).apply t ht : ℤ) - t) ≤ 1 := by
  rw [apply_parityBlockPairing, paritySwap_dist]

/-- Every parity-block pairing is bounded (`PairingFn.IsBounded`). -/
lemma parityBlockPairing_isBounded (A : Set ℕ) : (parityBlockPairing A).IsBounded :=
  ⟨1, parityBlockPairing_bound_one A⟩

/-- When `A ⊆ ℕ` is infinite, `(parityBlockPairing A).Dom` is infinite. -/
lemma parityBlockPairing_infinite {A : Set ℕ} (hA : A.Infinite) :
    (parityBlockPairing A).Dom.Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun m n h ↦ by dsimp only at h; omega
  refine (hA.image hinj.injOn).mono ?_
  rintro t ⟨n, hn, rfl⟩
  simp [hn]

private lemma parityBlock_quad {Y : Set ℝ} (A : Set ℕ) (v u : ℕ → Y)
    (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (hP : ∀ x₀ y₀ y₁ x₁, P x₀ y₀ y₁ x₁ → P x₁ y₁ y₀ x₀)
    (hin : ∀ n ∈ A, P (u (2 * n)) (v (2 * n)) (v (2 * n + 1)) (u (2 * n + 1)))
    (t : ℕ) (ht : t ∈ (parityBlockPairing A).Dom) :
    P (u t) (v t)
      (v ((parityBlockPairing A).apply t ht)) (u ((parityBlockPairing A).apply t ht)) := by
  have h := hin (t / 2) ht
  rw [apply_parityBlockPairing]
  by_cases hpar : t % 2 = 0
  · have ht0 : t = 2 * (t / 2) := by omega
    have hsw1 : paritySwap t = 2 * (t / 2) + 1 := by rw [paritySwap_even hpar]; omega
    rw [hsw1]
    have h' : P (u (2 * (t / 2))) (v (2 * (t / 2))) (v (2 * (t / 2) + 1)) (u (2 * (t / 2) + 1)) →
        P (u t) (v t) (v (2 * (t / 2) + 1)) (u (2 * (t / 2) + 1)) := by
      rw [← ht0]
      exact id
    exact h' h
  · have ht1 : t = 2 * (t / 2) + 1 := by omega
    have hsw0 : paritySwap t = 2 * (t / 2) := by rw [paritySwap_odd hpar]; omega
    rw [hsw0]
    have h' : P (u (2 * (t / 2) + 1)) (v (2 * (t / 2) + 1)) (v (2 * (t / 2))) (u (2 * (t / 2))) →
        P (u t) (v t) (v (2 * (t / 2))) (u (2 * (t / 2))) := by
      rw [← ht1]
      exact id
    exact h' (hP _ _ _ _ h)

/-- Blockwise sufficient condition for `IsGEPair (parityBlockPairing A) v u`. -/
lemma isGEPair_parityBlock {Y : Set ℝ} (A : Set ℕ) (hne : A.Nonempty) (v u : ℕ → Y)
    (hin : ∀ n ∈ A,
      (u (2 * n) : ℝ) < v (2 * n) ∧ (v (2 * n) : ℝ) < v (2 * n + 1) ∧
        (v (2 * n + 1) : ℝ) < u (2 * n + 1))
    (hout : ∀ n ∉ A, v (2 * n) = u (2 * n) ∧ v (2 * n + 1) = u (2 * n + 1)) :
    IsGEPair (parityBlockPairing A) v u := by
  obtain ⟨n₀, hn₀⟩ := hne
  refine ⟨⟨2 * n₀, by simp [hn₀]⟩, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · exact parityBlock_quad A v u
      (fun x₀ y₀ y₁ x₁ ↦ (x₀ < y₀ ∧ y₀ < y₁ ∧ y₁ < x₁) ∨ (x₁ < y₁ ∧ y₁ < y₀ ∧ y₀ < x₀))
      (fun _ _ _ _ h ↦ h.symm) (fun n hn ↦ Or.inl (hin n hn)) t ht
  · rcases hout (k / 2) hk with ⟨h0, h1⟩
    by_cases hpar : k % 2 = 0
    · rwa [show k = 2 * (k / 2) by omega]
    · rwa [show k = 2 * (k / 2) + 1 by omega]

/-- Blockwise sufficient condition for `IsGPDPair (parityBlockPairing A) v u`. -/
lemma isGPDPair_parityBlock {Y : Set ℝ} (A : Set ℕ) (hne : A.Nonempty) (v u : ℕ → Y)
    (hin : ∀ n ∈ A, ∃ ε : ℝ, 0 < ε ∧
      (u (2 * n) : ℝ) + ε = v (2 * n) ∧ (v (2 * n) : ℝ) < v (2 * n + 1) ∧
        (v (2 * n + 1) : ℝ) = u (2 * n + 1) - ε)
    (hout : ∀ n ∉ A, v (2 * n) = u (2 * n) ∧ v (2 * n + 1) = u (2 * n + 1)) :
    IsGPDPair (parityBlockPairing A) v u := by
  obtain ⟨n₀, hn₀⟩ := hne
  refine ⟨⟨2 * n₀, by simp [hn₀]⟩, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨ε, hε, hquad⟩ := parityBlock_quad A v u
      (fun x₀ y₀ y₁ x₁ ↦ ∃ ε : ℝ, 0 < ε ∧
        ((x₀ + ε = y₀ ∧ y₀ < y₁ ∧ y₁ = x₁ - ε) ∨ (x₁ + ε = y₁ ∧ y₁ < y₀ ∧ y₀ = x₀ - ε)))
      (fun _ _ _ _ ⟨ε, hε, h⟩ ↦ ⟨ε, hε, h.symm⟩)
      (fun n hn ↦ let ⟨ε, hε, h⟩ := hin n hn; ⟨ε, hε, Or.inl h⟩) t ht
    exact ⟨ε, hε, hquad⟩
  · rcases hout (k / 2) hk with ⟨h0, h1⟩
    by_cases hpar : k % 2 = 0
    · rwa [show k = 2 * (k / 2) by omega]
    · rwa [show k = 2 * (k / 2) + 1 by omega]

/-- Pairing function on `A ∪ B` induced by a bijection `e : ↥A ≃ ↥B` between disjoint sets. -/
noncomputable def crossPairing (A B : Set ℕ) (hdisj : Disjoint A B)
    (e : ↥A ≃ ↥B) : PairingFn := by
  classical
  let f : ℕ → ℕ := fun n ↦
    if hA : n ∈ A then (e ⟨n, hA⟩).1
    else if hB : n ∈ B then (e.symm ⟨n, hB⟩).1
    else n
  refine Order.PairingFn.ofInvolution (A ∪ B) f (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rcases hn with hA | hB
    · simp only [f, hA, ↓reduceDIte]; exact Or.inr (e ⟨n, hA⟩).2
    · have hnA : n ∉ A := fun hA ↦ Set.disjoint_left.mp hdisj hA hB
      simp only [f, hnA, ↓reduceDIte, hB]; exact Or.inl (e.symm ⟨n, hB⟩).2
  · rcases hn with hA | hB
    · have hfnB : f n ∈ B := by simp only [f, hA, ↓reduceDIte]; exact (e ⟨n, hA⟩).2
      have hfnA : f n ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h hfnB
      have hsub : (⟨f n, hfnB⟩ : ↥B) = e ⟨n, hA⟩ := Subtype.ext (by simp only [f, hA, ↓reduceDIte])
      simp only [f, hfnA, ↓reduceDIte, hfnB, hsub, e.symm_apply_apply]
    · have hnA : n ∉ A := fun hA ↦ Set.disjoint_left.mp hdisj hA hB
      have hfnA : f n ∈ A := by simp only [f, hnA, ↓reduceDIte, hB]; exact (e.symm ⟨n, hB⟩).2
      have hsub : (⟨f n, hfnA⟩ : ↥A) = e.symm ⟨n, hB⟩ :=
        Subtype.ext (by simp only [f, hnA, ↓reduceDIte, hB])
      simp only [f, hfnA, ↓reduceDIte, hsub, e.apply_symm_apply]

@[simp]
lemma dom_crossPairing (A B : Set ℕ) (hdisj : Disjoint A B) (e : ↥A ≃ ↥B) :
    (crossPairing A B hdisj e).Dom = A ∪ B :=
  rfl

/-- Action of `crossPairing` on `a ∈ A`. -/
lemma apply_crossPairing_left (A B : Set ℕ) (hdisj : Disjoint A B) (e : ↥A ≃ ↥B)
    {a : ℕ} (ha : a ∈ A) (hdom : a ∈ (crossPairing A B hdisj e).Dom) :
    (crossPairing A B hdisj e).apply a hdom = (e ⟨a, ha⟩).1 := by
  classical
  change (if hA : a ∈ A then (e ⟨a, hA⟩).1
    else if hB : a ∈ B then (e.symm ⟨a, hB⟩).1 else a) = (e ⟨a, ha⟩).1
  simp [ha]

/-- Action of `crossPairing` on `b ∈ B`. -/
lemma apply_crossPairing_right (A B : Set ℕ) (hdisj : Disjoint A B) (e : ↥A ≃ ↥B)
    {b : ℕ} (hb : b ∈ B) (hdom : b ∈ (crossPairing A B hdisj e).Dom) :
    (crossPairing A B hdisj e).apply b hdom = (e.symm ⟨b, hb⟩).1 := by
  classical
  have hbA : b ∉ A := fun hA ↦ Set.disjoint_left.mp hdisj hA hb
  change (if hA : b ∈ A then (e ⟨b, hA⟩).1
    else if hB : b ∈ B then (e.symm ⟨b, hB⟩).1 else b) = (e.symm ⟨b, hb⟩).1
  simp [hbA, hb]

private lemma exists_finset_card_of_encard {Y : Set ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ Y.encard) :
    ∃ s : Finset ℝ, ↑s ⊆ Y ∧ s.card = k := by
  by_cases hfin : Y.Finite
  · have hnc : k ≤ hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card Y hfin]
      rw [← hfin.cast_ncard_eq] at hk
      exact Nat.cast_le.mp hk
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hnc
    exact ⟨s, fun x hx ↦ hfin.mem_toFinset.mp (hs hx), hscard⟩
  · have hinf : Y.Infinite := hfin
    exact hinf.exists_subset_card_eq k

private lemma pairwise_lt_of_le_nodup {l : List ℝ}
    (hle : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) (fun h ↦ hnodup.1 (h ▸ hb)),
      ih hle.2 hnodup.2⟩

private lemma exists_sorted_list_of_encard {Y : Set ℝ} (k : ℕ) (hk : (k : ℕ∞) ≤ Y.encard) :
    ∃ l : List ℝ, l.length = k ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ∈ Y := by
  obtain ⟨s, hsY, hscard⟩ := exists_finset_card_of_encard hk
  refine ⟨s.sort (· ≤ ·), by rw [Finset.length_sort, hscard],
    pairwise_lt_of_le_nodup (s.pairwise_sort (· ≤ ·)) (s.sort_nodup (· ≤ ·)),
    fun x hx ↦ hsY ((Finset.mem_sort _).mp hx)⟩

/-- Whenever `(k : ℕ∞) ≤ Y.encard`, `Y` contains `k` strictly increasing elements. -/
lemma exists_strictMono_fin_of_encard {Y : Set ℝ} (k : ℕ) (hk : (k : ℕ∞) ≤ Y.encard) :
    ∃ f : Fin k → Y, StrictMono f := by
  obtain ⟨l, hlen, hpair, hmem⟩ := exists_sorted_list_of_encard k hk
  refine ⟨fun i ↦ ⟨l[i.1]'(hlen ▸ i.2), hmem _ (List.getElem_mem _)⟩, fun i j hij ↦ ?_⟩
  exact List.pairwise_iff_getElem.mp hpair i.1 j.1 (hlen ▸ i.2) (hlen ▸ j.2) hij

end PairingHelpers

section FactorialPartitionAndStreams

/-- Rational-cut lower set `{n : ℕ | qn n < r}`. -/
def t1L (r : ℝ) : Set ℕ :=
  {n : ℕ | qn n < r}

/-- Rational-cut upper set `{n : ℕ | r ≤ qn n}`. -/
def t1U (r : ℝ) : Set ℕ :=
  {n : ℕ | r ≤ qn n}

/-- Shifted factorial `factBlk n = (n + 1)!`. -/
def factBlk (n : ℕ) : ℕ :=
  Nat.factorial (n + 1)

private lemma factBlk_strictMono : StrictMono factBlk :=
  strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [factBlk]
    rw [Nat.factorial_succ (n + 1)]
    have hpos : 0 < Nat.factorial (n + 1) := Nat.factorial_pos (n + 1)
    nlinarith

private lemma not_mem_range_factBlk (k : ℕ) :
    Nat.factorial (k + 2) + 1 ∉ Set.range factBlk := by
  rintro ⟨n, hn⟩
  dsimp [factBlk] at hn
  by_cases hle : n ≤ k + 1
  · have hle' : Nat.factorial (n + 1) ≤ Nat.factorial (k + 2) := Nat.factorial_le (by omega)
    omega
  · have hge : Nat.factorial (k + 3) ≤ Nat.factorial (n + 1) := Nat.factorial_le (by omega)
    have h2 : Nat.factorial 2 ≤ Nat.factorial (k + 2) := Nat.factorial_le (by omega)
    have h2v : Nat.factorial 2 = 2 := by decide
    rw [Nat.factorial_succ (k + 2)] at hge
    nlinarith

/-- Factorial-block lower set `L(r)` in `ℕ`. -/
noncomputable def boldL (r : ℝ) : Set ℕ :=
  {t : ℕ | ∃ n ∈ t1L r, t / 2 = factBlk n}

/-- Factorial-block upper set `U(r)` in `ℕ`. -/
noncomputable def boldU (r : ℝ) : Set ℕ :=
  {t : ℕ | ∃ n ∈ t1U r, t / 2 = factBlk n}

/-- Union `LU = {t : ℕ | ∃ n, t / 2 = (n + 1)!}` independent of `r`. -/
def boldLU : Set ℕ :=
  {t : ℕ | ∃ n : ℕ, t / 2 = factBlk n}

/-- Complementary index set `I = ℕ \ LU` independent of `r`. -/
def boldI : Set ℕ :=
  boldLUᶜ

/-- `boldL r ⊆ boldLU`. -/
lemma boldL_subset_boldLU (r : ℝ) : boldL r ⊆ boldLU :=
  fun _ ⟨n, _, h⟩ ↦ ⟨n, h⟩

/-- `boldU r ⊆ boldLU`. -/
lemma boldU_subset_boldLU (r : ℝ) : boldU r ⊆ boldLU :=
  fun _ ⟨n, _, h⟩ ↦ ⟨n, h⟩

/-- `boldL r` and `boldU r` are disjoint for every `r : ℝ`. -/
lemma disjoint_boldL_boldU (r : ℝ) : Disjoint (boldL r) (boldU r) := by
  rw [Set.disjoint_left]
  rintro t ⟨n₁, h1, e1⟩ ⟨n₂, h2, e2⟩
  have hn : n₁ = n₂ := factBlk_strictMono.injective (e1.symm.trans e2)
  subst hn
  have h1' : qn n₁ < r := h1
  have h2' : r ≤ qn n₁ := h2
  exact not_lt.mpr h2' h1'

/-- Monotonicity of `boldL` in `r`. -/
lemma boldL_mono {r s : ℝ} (hrs : r ≤ s) : boldL r ⊆ boldL s :=
  fun _ ⟨n, hn, h⟩ ↦ ⟨n, lt_of_lt_of_le hn hrs, h⟩

/-- Every element of `boldLU` belongs to `boldL r` or `boldU r`. -/
lemma mem_boldLU_cases (r : ℝ) {t : ℕ} (ht : t ∈ boldLU) :
    t ∈ boldL r ∨ t ∈ boldU r := by
  obtain ⟨n, hn⟩ := ht
  rcases lt_or_ge (qn n) r with h | h
  · exact Or.inl ⟨n, h, hn⟩
  · exact Or.inr ⟨n, h, hn⟩

/-- Both parity slices of `boldI` are infinite. -/
lemma boldI_parity_infinite (p : ℕ) (hp : p < 2) :
    (boldI ∩ {t : ℕ | t % 2 = p}).Infinite := by
  let f : ℕ → ℕ := fun k ↦ 2 * (Nat.factorial (k + 2) + 1) + p
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun k ↦ by
    have hpos : 0 < Nat.factorial (k + 2) := Nat.factorial_pos (k + 2)
    have hfac : Nat.factorial (k + 3) = (k + 3) * Nat.factorial (k + 2) :=
      Nat.factorial_succ (k + 2)
    have hlt : Nat.factorial (k + 2) < Nat.factorial (k + 3) := by nlinarith
    dsimp [f]
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hlt 1) (by omega)) p
  refine (Set.infinite_range_of_injective hmono.injective).mono ?_
  rintro t ⟨k, rfl⟩
  refine ⟨?_, by dsimp [f]; omega⟩
  rintro ⟨n, hn⟩
  rw [show f k / 2 = Nat.factorial (k + 2) + 1 by dsimp [f]; omega] at hn
  exact not_mem_range_factBlk k ⟨n, hn.symm⟩

/-- Both parity slices of `boldL s ∩ boldU r` are infinite for `r < s` in `(0, 1)`. -/
lemma boldBtwn_parity_infinite {r s : Set.Ioo (0 : ℝ) 1} (hrs : r < s) (p : ℕ)
    (hp : p < 2) : ((boldL s.1 ∩ boldU r.1) ∩ {t : ℕ | t % 2 = p}).Infinite := by
  have hinf := infinite_qn_in_Ioo r.2.1.le s.2.2.le hrs
  let f : ℕ → ℕ := fun n ↦ 2 * factBlk n + p
  have hmono : StrictMono f := fun m n hmn ↦ by
    have hlt := factBlk_strictMono hmn
    dsimp [f]; omega
  refine (hinf.image hmono.injective.injOn).mono ?_
  rintro t ⟨n, ⟨hun, hns⟩, rfl⟩
  exact ⟨⟨⟨n, hns, by dsimp [f]; omega⟩, ⟨n, le_of_lt hun, by dsimp [f]; omega⟩⟩,
    by dsimp [f]; omega⟩

/-- Parity-block pairing restricted to `boldI`. -/
def boldIPairing : PairingFn :=
  Order.PairingFn.ofInvolution boldI paritySwap
    (fun t ht ⟨n, hn⟩ ↦ ht ⟨n, by rwa [paritySwap_div2] at hn⟩)
    (fun t _ ↦ paritySwap_invol t)

/-- `boldIPairing` has infinite domain. -/
lemma boldIPairing_infinite : boldIPairing.Dom.Infinite :=
  (boldI_parity_infinite 0 (by omega)).mono Set.inter_subset_left

/-- Six-parameter stream template over `boldL r`, `boldU r`, and `boldI` by parity. -/
noncomputable def t23Stream {Y : Set ℝ} (uE uO vE vO iE iO : Y)
    (r : ℝ) (t : ℕ) : Y := by
  classical
  exact if t ∈ boldL r then (if t % 2 = 0 then vE else vO)
  else if t ∈ boldU r then (if t % 2 = 0 then uE else uO)
  else (if t % 2 = 0 then iE else iO)

private lemma t23Stream_L {Y : Set ℝ} (uE uO vE vO iE iO : Y) {r : ℝ} {t : ℕ}
    (ht : t ∈ boldL r) :
    t23Stream uE uO vE vO iE iO r t = if t % 2 = 0 then vE else vO := by
  classical
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim

private lemma t23Stream_U {Y : Set ℝ} (uE uO vE vO iE iO : Y) {r : ℝ} {t : ℕ}
    (ht : t ∈ boldU r) :
    t23Stream uE uO vE vO iE iO r t = if t % 2 = 0 then uE else uO := by
  classical
  have htL : t ∉ boldL r := fun h ↦ Set.disjoint_left.mp (disjoint_boldL_boldU r) h ht
  simp [t23Stream, htL, ht]

private lemma t23Stream_I {Y : Set ℝ} (uE uO vE vO iE iO : Y) {r : ℝ} {t : ℕ}
    (ht : t ∈ boldI) :
    t23Stream uE uO vE vO iE iO r t = if t % 2 = 0 then iE else iO := by
  classical
  have htL : t ∉ boldL r := fun h ↦ ht (boldL_subset_boldLU r h)
  have htU : t ∉ boldU r := fun h ↦ ht (boldU_subset_boldLU r h)
  simp [t23Stream, htL, htU]

private lemma t23Stream_LU_eq {Y : Set ℝ} (uE uO vE vO iE iO iE' iO' : Y) {r : ℝ} {t : ℕ}
    (ht : t ∈ boldLU) :
    t23Stream uE uO vE vO iE iO r t = t23Stream uE uO vE vO iE' iO' r t := by
  rcases mem_boldLU_cases r ht with hL | hU
  · rw [t23Stream_L _ _ _ _ _ _ hL, t23Stream_L _ _ _ _ _ _ hL]
  · rw [t23Stream_U _ _ _ _ _ _ hU, t23Stream_U _ _ _ _ _ _ hU]

/-- `IsGEPair boldIPairing` witness comparing `c, f` against `d, e` on `boldI`. -/
lemma t23_xr_lt_yr_ge {Y : Set ℝ} (uE uO vE vO c d e f : Y)
    (hcd : (c : ℝ) < d) (hde : (d : ℝ) < e) (hef : (e : ℝ) < f) (r : ℝ) :
    IsGEPair boldIPairing
      (t23Stream uE uO vE vO d e r) (t23Stream uE uO vE vO c f r) := by
  obtain ⟨t₀, ht₀⟩ := boldIPairing_infinite.nonempty
  refine ⟨⟨t₀, ht₀⟩, fun t ht ↦ ?_, fun k hk ↦ t23Stream_LU_eq _ _ _ _ d e c f (not_not.mp hk)⟩
  have htI : t ∈ boldI := ht
  have hswI : paritySwap t ∈ boldI := fun ⟨n, hn⟩ ↦ htI ⟨n, by rwa [paritySwap_div2] at hn⟩
  have hap : boldIPairing.apply t ht = paritySwap t := rfl
  rw [hap, t23Stream_I _ _ _ _ _ _ htI, t23Stream_I _ _ _ _ _ _ htI,
    t23Stream_I _ _ _ _ _ _ hswI, t23Stream_I _ _ _ _ _ _ hswI]
  change _ ∨ _
  by_cases hpar : t % 2 = 0
  · have hsw_par : paritySwap t % 2 ≠ 0 := by rw [paritySwap_even hpar]; omega
    simp only [hpar, ↓reduceIte, hsw_par]
    exact Or.inl ⟨hcd, hde, hef⟩
  · have hsw_par : paritySwap t % 2 = 0 := by rw [paritySwap_odd hpar]; omega
    simp only [hpar, ↓reduceIte, hsw_par]
    exact Or.inr ⟨hcd, hde, hef⟩

/-- `IsGPDPair boldIPairing` witness when `d - c = f - e`. -/
lemma t23_xr_lt_yr_gpd {Y : Set ℝ} (uE uO vE vO c d e f : Y)
    (hcd : (c : ℝ) < d) (hde : (d : ℝ) < e) (hstep : (d : ℝ) - c = (f : ℝ) - e) (r : ℝ) :
    IsGPDPair boldIPairing
      (t23Stream uE uO vE vO d e r) (t23Stream uE uO vE vO c f r) := by
  obtain ⟨t₀, ht₀⟩ := boldIPairing_infinite.nonempty
  refine ⟨⟨t₀, ht₀⟩, fun t ht ↦ ⟨(d : ℝ) - c, sub_pos.mpr hcd, ?_⟩,
    fun k hk ↦ t23Stream_LU_eq _ _ _ _ d e c f (not_not.mp hk)⟩
  have htI : t ∈ boldI := ht
  have hswI : paritySwap t ∈ boldI := fun ⟨n, hn⟩ ↦ htI ⟨n, by rwa [paritySwap_div2] at hn⟩
  have hap : boldIPairing.apply t ht = paritySwap t := rfl
  rw [hap, t23Stream_I _ _ _ _ _ _ htI, t23Stream_I _ _ _ _ _ _ htI,
    t23Stream_I _ _ _ _ _ _ hswI, t23Stream_I _ _ _ _ _ _ hswI]
  change _ ∨ _
  by_cases hpar : t % 2 = 0
  · have hsw_par : paritySwap t % 2 ≠ 0 := by rw [paritySwap_even hpar]; omega
    simp only [hpar, ↓reduceIte, hsw_par]
    exact Or.inl ⟨by linarith, hde, by linarith⟩
  · have hsw_par : paritySwap t % 2 = 0 := by rw [paritySwap_odd hpar]; omega
    simp only [hpar, ↓reduceIte, hsw_par]
    exact Or.inr ⟨by linarith, hde, by linarith⟩

private lemma t2_yr_lt_xs_aux {Y : Set ℝ} (a b c d e f : Y)
    (hab : (a : ℝ) < b) (hef : (e : ℝ) < f)
    (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    let x := t23Stream a a b b c f s.1
    let y := t23Stream a a b b d e r.1
    ∃ (α : PairingFn) (z : ℕ → Y),
      α.Dom.Infinite ∧
      (∀ t, (y t : ℝ) ≤ z t) ∧
      (∀ k ∉ α.Dom, x k = z k) ∧
      (∀ t (ht : t ∈ α.Dom),
        ((z t : ℝ) = a ∧ (x t : ℝ) = b ∧ (x (α.apply t ht) : ℝ) = c ∧
          (z (α.apply t ht) : ℝ) = d) ∨
        ((z (α.apply t ht) : ℝ) = a ∧ (x (α.apply t ht) : ℝ) = b ∧ (x t : ℝ) = c ∧
          (z t : ℝ) = d)) := by
  classical
  dsimp only
  let A : Set ℕ := boldI ∩ {t : ℕ | t % 2 = 0}
  let B : Set ℕ := (boldL s.1 ∩ boldU r.1) ∩ {t : ℕ | t % 2 = 0}
  have hAinf : A.Infinite := boldI_parity_infinite 0 (by omega)
  have hBinf : B.Infinite := boldBtwn_parity_infinite hrs 0 (by omega)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t htA htB ↦
    htA.1 (boldU_subset_boldLU r.1 htB.1.2)
  have : Infinite ↥A := Set.infinite_coe_iff.mpr hAinf
  have : Infinite ↥B := Set.infinite_coe_iff.mpr hBinf
  let eqv : ↥A ≃ ↥B := (nonempty_equiv_of_countable (α := ↥A) (β := ↥B)).some
  let α := crossPairing A B hdisj eqv
  let z : ℕ → Y := fun t ↦
    if t ∈ A ∪ B then t23Stream a a b b d e r.1 t else t23Stream a a b b c f s.1 t
  refine ⟨α, z, hAinf.mono Set.subset_union_left, ?_, ?_, ?_⟩
  · intro t
    dsimp only [z]
    split_ifs with hmem
    · exact le_rfl
    · by_cases htI : t ∈ boldI
      · have ht_odd : t % 2 ≠ 0 := fun hpar ↦ hmem (Or.inl ⟨htI, hpar⟩)
        rw [t23Stream_I _ _ _ _ _ _ htI, t23Stream_I _ _ _ _ _ _ htI]
        simp only [ht_odd, ↓reduceIte]
        exact le_of_lt hef
      · have htLU : t ∈ boldLU := not_not.mp htI
        rcases mem_boldLU_cases r.1 htLU with htLr | htUr <;>
          rcases mem_boldLU_cases s.1 htLU with htLs | htUs
        · rw [t23Stream_L _ _ _ _ _ _ htLr, t23Stream_L _ _ _ _ _ _ htLs]
        · exact False.elim (Set.disjoint_left.mp (disjoint_boldL_boldU s.1)
            (boldL_mono hrs.le htLr) htUs)
        · rw [t23Stream_U _ _ _ _ _ _ htUr, t23Stream_L _ _ _ _ _ _ htLs]
          split_ifs <;> exact le_of_lt hab
        · rw [t23Stream_U _ _ _ _ _ _ htUr, t23Stream_U _ _ _ _ _ _ htUs]
  · intro k hk
    rw [dom_crossPairing] at hk
    exact (ite_eq_right_iff.mpr fun hmem ↦ (hk hmem).elim).symm
  · intro t ht
    set u := α.apply t ht
    have ht' : t ∈ A ∪ B := ht
    rcases ht' with htA | htB
    · have hu_eq : u = (eqv ⟨t, htA⟩).1 := apply_crossPairing_left A B hdisj eqv htA ht
      have huB : u ∈ B := hu_eq ▸ (eqv ⟨t, htA⟩).2
      have hzt : z t = t23Stream a a b b d e r.1 t :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inl htA)).elim
      have hzu : z u = t23Stream a a b b d e r.1 u :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inr huB)).elim
      change (z t : ℝ) = a ∧ (t23Stream a a b b c f s.1 t : ℝ) = b ∧
          (t23Stream a a b b c f s.1 u : ℝ) = c ∧ (z u : ℝ) = d ∨
        (z u : ℝ) = a ∧ (t23Stream a a b b c f s.1 u : ℝ) = b ∧
          (t23Stream a a b b c f s.1 t : ℝ) = c ∧ (z t : ℝ) = d
      rw [hzt, hzu, t23Stream_U _ _ _ _ _ _ huB.1.2, t23Stream_L _ _ _ _ _ _ huB.1.1,
        t23Stream_I _ _ _ _ _ _ htA.1, t23Stream_I _ _ _ _ _ _ htA.1]
      have hu2 : u % 2 = 0 := huB.2
      have ht2 : t % 2 = 0 := htA.2
      exact Or.inr (by simp [hu2, ht2])
    · have hu_eq : u = (eqv.symm ⟨t, htB⟩).1 := apply_crossPairing_right A B hdisj eqv htB ht
      have huA : u ∈ A := hu_eq ▸ (eqv.symm ⟨t, htB⟩).2
      have hzt : z t = t23Stream a a b b d e r.1 t :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inr htB)).elim
      have hzu : z u = t23Stream a a b b d e r.1 u :=
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inl huA)).elim
      change (z t : ℝ) = a ∧ (t23Stream a a b b c f s.1 t : ℝ) = b ∧
          (t23Stream a a b b c f s.1 u : ℝ) = c ∧ (z u : ℝ) = d ∨
        (z u : ℝ) = a ∧ (t23Stream a a b b c f s.1 u : ℝ) = b ∧
          (t23Stream a a b b c f s.1 t : ℝ) = c ∧ (z t : ℝ) = d
      rw [hzt, hzu, t23Stream_U _ _ _ _ _ _ htB.1.2, t23Stream_L _ _ _ _ _ _ htB.1.1,
        t23Stream_I _ _ _ _ _ _ huA.1, t23Stream_I _ _ _ _ _ _ huA.1]
      have ht2 : t % 2 = 0 := htB.2
      have hu2 : u % 2 = 0 := huA.2
      exact Or.inl (by simp [ht2, hu2])

/-- Abstract contradiction engine for monotone SWFs on 6-element domains (Theorem 2). -/
lemma no_swf_mono_of_six_elts_aux {Y : Set ℝ} (a b c d e f : Y)
    (hab : (a : ℝ) < b) (hef : (e : ℝ) < f) (W : (ℕ → Y) → ℝ) (hMono : IsMonoSWF W)
    (P : PairingFn → (ℕ → Y) → (ℕ → Y) → Prop)
    (hW : ∀ u v, (∃ α, α.Dom.Infinite ∧ P α v u) → W u < W v)
    (hI : ∀ r : ℝ, P boldIPairing (t23Stream a a b b d e r) (t23Stream a a b b c f r))
    (hCross : ∀ (α : PairingFn) (z x : ℕ → Y), α.Dom.Nonempty →
      (∀ k ∉ α.Dom, x k = z k) →
      (∀ t (ht : t ∈ α.Dom),
        ((z t : ℝ) = a ∧ (x t : ℝ) = b ∧ (x (α.apply t ht) : ℝ) = c ∧
          (z (α.apply t ht) : ℝ) = d) ∨
        ((z (α.apply t ht) : ℝ) = a ∧ (x (α.apply t ht) : ℝ) = b ∧ (x t : ℝ) = c ∧
          (z t : ℝ) = d)) →
      P α x z) : False := by
  let x := fun q : Set.Ioo (0 : ℝ) 1 ↦ t23Stream a a b b c f q.1
  let y := fun q : Set.Ioo (0 : ℝ) 1 ↦ t23Stream a a b b d e q.1
  have h1 : ∀ r, W (x r) < W (y r) := fun r ↦
    hW (x r) (y r) ⟨boldIPairing, boldIPairing_infinite, hI r.1⟩
  have h2 : ∀ r s, r < s → W (y r) < W (x s) := by
    intro r s hrs
    obtain ⟨α, z, hinf, hle, hout, hquad⟩ := t2_yr_lt_xs_aux a b c d e f hab hef r s hrs
    have hWle : W (y r) ≤ W z := hMono z (y r) hle
    have hWlt : W z < W (x s) := hW z (x s) ⟨α, hinf, hCross α z (x s) hinf.nonempty hout hquad⟩
    linarith
  exact not_exists_disjoint_Ioo (fun r ↦ W (x r)) (fun r ↦ W (y r)) h1 h2

private lemma t3_yr_lt_xs_aux {Y : Set ℝ} (a b c d e f g h : Y)
    (r s : Set.Ioo (0 : ℝ) 1) (hrs : r < s) :
    let x := t23Stream a h b g c f s.1
    let y := t23Stream a h b g d e r.1
    ∃ α : PairingFn,
      α.Dom.Infinite ∧
      (∀ k ∉ α.Dom, x k = y k) ∧
      (∀ t (ht : t ∈ α.Dom),
        ((y t : ℝ) = a ∧ (x t : ℝ) = b ∧ (x (α.apply t ht) : ℝ) = c ∧
          (y (α.apply t ht) : ℝ) = d) ∨
        ((y (α.apply t ht) : ℝ) = a ∧ (x (α.apply t ht) : ℝ) = b ∧ (x t : ℝ) = c ∧
          (y t : ℝ) = d) ∨
        ((y t : ℝ) = e ∧ (x t : ℝ) = f ∧ (x (α.apply t ht) : ℝ) = g ∧
          (y (α.apply t ht) : ℝ) = h) ∨
        ((y (α.apply t ht) : ℝ) = e ∧ (x (α.apply t ht) : ℝ) = f ∧ (x t : ℝ) = g ∧
          (y t : ℝ) = h)) := by
  dsimp only
  let A₀ : Set ℕ := boldI ∩ {t : ℕ | t % 2 = 0}
  let A₁ : Set ℕ := boldI ∩ {t : ℕ | t % 2 = 1}
  let B₀ : Set ℕ := (boldL s.1 ∩ boldU r.1) ∩ {t : ℕ | t % 2 = 0}
  let B₁ : Set ℕ := (boldL s.1 ∩ boldU r.1) ∩ {t : ℕ | t % 2 = 1}
  have : Infinite ↥A₀ := Set.infinite_coe_iff.mpr (boldI_parity_infinite 0 (by omega))
  have : Infinite ↥A₁ := Set.infinite_coe_iff.mpr (boldI_parity_infinite 1 (by omega))
  have : Infinite ↥B₀ := Set.infinite_coe_iff.mpr (boldBtwn_parity_infinite hrs 0 (by omega))
  have : Infinite ↥B₁ := Set.infinite_coe_iff.mpr (boldBtwn_parity_infinite hrs 1 (by omega))
  let e₀ : ↥A₀ ≃ ↥B₀ := (nonempty_equiv_of_countable (α := ↥A₀) (β := ↥B₀)).some
  let e₁ : ↥A₁ ≃ ↥B₁ := (nonempty_equiv_of_countable (α := ↥A₁) (β := ↥B₁)).some
  let A := boldI
  let B := boldL s.1 ∩ boldU r.1
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t htA htB ↦
    htA (boldU_subset_boldLU r.1 htB.2)
  let toFun : ↥A → ↥B := fun ⟨t, ht⟩ ↦
    if hpar : t % 2 = 0 then ⟨(e₀ ⟨t, ht, hpar⟩).1, (e₀ ⟨t, ht, hpar⟩).2.1⟩
    else ⟨(e₁ ⟨t, ht, (Nat.mod_two_ne_zero.mp hpar)⟩).1,
      (e₁ ⟨t, ht, (Nat.mod_two_ne_zero.mp hpar)⟩).2.1⟩
  let invFun : ↥B → ↥A := fun ⟨t, ht⟩ ↦
    if hpar : t % 2 = 0 then ⟨(e₀.symm ⟨t, ht, hpar⟩).1, (e₀.symm ⟨t, ht, hpar⟩).2.1⟩
    else ⟨(e₁.symm ⟨t, ht, (Nat.mod_two_ne_zero.mp hpar)⟩).1,
      (e₁.symm ⟨t, ht, (Nat.mod_two_ne_zero.mp hpar)⟩).2.1⟩
  have hto_par : ∀ x : ↥A, (toFun x).1 % 2 = x.1 % 2 := by
    rintro ⟨t, ht⟩
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · simp only [toFun, hpar, ↓reduceDIte]; exact (e₀ ⟨t, ht, hpar⟩).2.2
    · have hne : t % 2 ≠ 0 := by omega
      simp only [toFun, hne, ↓reduceDIte]
      have h1 : (⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩ : ↥A₁) = ⟨t, ht, hpar⟩ := Subtype.ext rfl
      rw [h1, (e₁ ⟨t, ht, hpar⟩).2.2, hpar]
  have hinv_par : ∀ y : ↥B, (invFun y).1 % 2 = y.1 % 2 := by
    rintro ⟨t, ht⟩
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · simp only [invFun, hpar, ↓reduceDIte]; exact (e₀.symm ⟨t, ht, hpar⟩).2.2
    · have hne : t % 2 ≠ 0 := by omega
      simp only [invFun, hne, ↓reduceDIte]
      have h1 : (⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩ : ↥B₁) = ⟨t, ht, hpar⟩ := Subtype.ext rfl
      rw [h1, (e₁.symm ⟨t, ht, hpar⟩).2.2, hpar]
  let eqv : ↥A ≃ ↥B :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
        · have hpar' : (e₀ ⟨t, ht, hpar⟩).1 % 2 = 0 := (e₀ ⟨t, ht, hpar⟩).2.2
          dsimp only [toFun, invFun]
          simp only [hpar, ↓reduceDIte, hpar']
          exact congrArg Subtype.val (e₀.symm_apply_apply ⟨t, ht, hpar⟩)
        · have hne : t % 2 ≠ 0 := by omega
          have hne' : (e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1 % 2 ≠ 0 := by
            have hmem : (e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1 % 2 = 1 :=
              (e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).2.2
            omega
          dsimp only [toFun, invFun]
          simp only [hne, ↓reduceDIte, hne']
          have hsub : (⟨(e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1,
                (e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).2.1,
                Nat.mod_two_ne_zero.mp hne'⟩ : ↥B₁) =
                e₁ ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩ := Subtype.ext rfl
          rw [hsub]
          exact congrArg Subtype.val
            (e₁.symm_apply_apply ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩)
      right_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
        · have hpar' : (e₀.symm ⟨t, ht, hpar⟩).1 % 2 = 0 := (e₀.symm ⟨t, ht, hpar⟩).2.2
          dsimp only [toFun, invFun]
          simp only [hpar, ↓reduceDIte, hpar']
          exact congrArg Subtype.val (e₀.apply_symm_apply ⟨t, ht, hpar⟩)
        · have hne : t % 2 ≠ 0 := by omega
          have hne' : (e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1 % 2 ≠ 0 := by
            have hmem : (e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1 % 2 = 1 :=
              (e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).2.2
            omega
          dsimp only [toFun, invFun]
          simp only [hne, ↓reduceDIte, hne']
          have hsub : (⟨(e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).1,
                (e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩).2.1,
                Nat.mod_two_ne_zero.mp hne'⟩ : ↥A₁) =
                e₁.symm ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩ := Subtype.ext rfl
          rw [hsub]
          exact congrArg Subtype.val
            (e₁.apply_symm_apply ⟨t, ht, Nat.mod_two_ne_zero.mp hne⟩) }
  let α := crossPairing A B hdisj eqv
  refine ⟨α, boldIPairing_infinite.mono (by rw [dom_crossPairing]; exact Set.subset_union_left),
    ?_, ?_⟩
  · intro k hk
    rw [dom_crossPairing, Set.mem_union, not_or] at hk
    have hkLU : k ∈ boldLU := not_not.mp hk.1
    rcases mem_boldLU_cases r.1 hkLU with hkLr | hkUr
    · rw [t23Stream_L _ _ _ _ _ _ (boldL_mono hrs.le hkLr), t23Stream_L _ _ _ _ _ _ hkLr]
    · have hkUs : k ∈ boldU s.1 := (mem_boldLU_cases s.1 hkLU).resolve_left fun h ↦ hk.2 ⟨h, hkUr⟩
      rw [t23Stream_U _ _ _ _ _ _ hkUs, t23Stream_U _ _ _ _ _ _ hkUr]
  · intro t ht
    set u := α.apply t ht
    have ht' : t ∈ A ∪ B := ht
    change (t23Stream a h b g d e r.1 t : ℝ) = a ∧ (t23Stream a h b g c f s.1 t : ℝ) = b ∧
        (t23Stream a h b g c f s.1 u : ℝ) = c ∧ (t23Stream a h b g d e r.1 u : ℝ) = d ∨
      (t23Stream a h b g d e r.1 u : ℝ) = a ∧ (t23Stream a h b g c f s.1 u : ℝ) = b ∧
        (t23Stream a h b g c f s.1 t : ℝ) = c ∧ (t23Stream a h b g d e r.1 t : ℝ) = d ∨
      (t23Stream a h b g d e r.1 t : ℝ) = e ∧ (t23Stream a h b g c f s.1 t : ℝ) = f ∧
        (t23Stream a h b g c f s.1 u : ℝ) = g ∧ (t23Stream a h b g d e r.1 u : ℝ) = h ∨
      (t23Stream a h b g d e r.1 u : ℝ) = e ∧ (t23Stream a h b g c f s.1 u : ℝ) = f ∧
        (t23Stream a h b g c f s.1 t : ℝ) = g ∧ (t23Stream a h b g d e r.1 t : ℝ) = h
    rcases ht' with htA | htB
    · have hu_eq : u = (eqv ⟨t, htA⟩).1 := apply_crossPairing_left A B hdisj eqv htA ht
      have huB : u ∈ B := hu_eq ▸ (eqv ⟨t, htA⟩).2
      have hpar_eq : u % 2 = t % 2 := hu_eq ▸ hto_par ⟨t, htA⟩
      rw [t23Stream_U _ _ _ _ _ _ huB.2, t23Stream_L _ _ _ _ _ _ huB.1,
        t23Stream_I _ _ _ _ _ _ htA, t23Stream_I _ _ _ _ _ _ htA]
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hparu : u % 2 = 0 := hpar_eq.trans hpar
        exact Or.inr (Or.inl (by simp [hpar, hparu]))
      · have hne : t % 2 ≠ 0 := by omega
        have hneu : u % 2 ≠ 0 := by omega
        exact Or.inr (Or.inr (Or.inl (by simp [hne, hneu])))
    · have hu_eq : u = (eqv.symm ⟨t, htB⟩).1 := apply_crossPairing_right A B hdisj eqv htB ht
      have huA : u ∈ A := hu_eq ▸ (eqv.symm ⟨t, htB⟩).2
      have hpar_eq : u % 2 = t % 2 := hu_eq ▸ hinv_par ⟨t, htB⟩
      rw [t23Stream_U _ _ _ _ _ _ htB.2, t23Stream_L _ _ _ _ _ _ htB.1,
        t23Stream_I _ _ _ _ _ _ huA, t23Stream_I _ _ _ _ _ _ huA]
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hparu : u % 2 = 0 := hpar_eq.trans hpar
        exact Or.inl (by simp [hpar, hparu])
      · have hne : t % 2 ≠ 0 := by omega
        have hneu : u % 2 ≠ 0 := by omega
        exact Or.inr (Or.inr (Or.inr (by simp [hne, hneu])))

/-- Abstract contradiction engine for unrestricted SWFs on 8-element domains (Theorem 3). -/
lemma no_swf_of_eight_elts_aux {Y : Set ℝ} (a b c d e f g h : Y)
    (W : (ℕ → Y) → ℝ) (P : PairingFn → (ℕ → Y) → (ℕ → Y) → Prop)
    (hW : ∀ u v, (∃ α, α.Dom.Infinite ∧ P α v u) → W u < W v)
    (hI : ∀ r : ℝ, P boldIPairing (t23Stream a h b g d e r) (t23Stream a h b g c f r))
    (hCross : ∀ (α : PairingFn) (x y : ℕ → Y), α.Dom.Nonempty →
      (∀ k ∉ α.Dom, x k = y k) →
      (∀ t (ht : t ∈ α.Dom),
        ((y t : ℝ) = a ∧ (x t : ℝ) = b ∧ (x (α.apply t ht) : ℝ) = c ∧
          (y (α.apply t ht) : ℝ) = d) ∨
        ((y (α.apply t ht) : ℝ) = a ∧ (x (α.apply t ht) : ℝ) = b ∧ (x t : ℝ) = c ∧
          (y t : ℝ) = d) ∨
        ((y t : ℝ) = e ∧ (x t : ℝ) = f ∧ (x (α.apply t ht) : ℝ) = g ∧
          (y (α.apply t ht) : ℝ) = h) ∨
        ((y (α.apply t ht) : ℝ) = e ∧ (x (α.apply t ht) : ℝ) = f ∧ (x t : ℝ) = g ∧
          (y t : ℝ) = h)) →
      P α x y) : False := by
  let x := fun q : Set.Ioo (0 : ℝ) 1 ↦ t23Stream a h b g c f q.1
  let y := fun q : Set.Ioo (0 : ℝ) 1 ↦ t23Stream a h b g d e q.1
  have h1 : ∀ r, W (x r) < W (y r) := fun r ↦
    hW (x r) (y r) ⟨boldIPairing, boldIPairing_infinite, hI r.1⟩
  have h2 : ∀ r s, r < s → W (y r) < W (x s) := by
    intro r s hrs
    obtain ⟨α, hinf, hout, hquad⟩ := t3_yr_lt_xs_aux a b c d e f g h r s hrs
    exact hW (y r) (x s) ⟨α, hinf, hCross α (x s) (y r) hinf.nonempty hout hquad⟩
  exact not_exists_disjoint_Ioo (fun r ↦ W (x r)) (fun r ↦ W (y r)) h1 h2

end FactorialPartitionAndStreams

end Papers.arxiv_2012_06481
