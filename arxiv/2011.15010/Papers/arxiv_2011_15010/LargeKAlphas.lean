module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15010.MinorDefs

import Mathlib.Tactic.Linarith

/-!
# Exact Formulas and Uniqueness for $\alpha(k, n)$ When $n/2 < k \le n$

This module formalizes Section 3 (Lemma 3.1 and the $k = n - 1$ case) of Chengcheng Yang's
preprint *A Problem of Erd\"{o}s Concerning Lattice Cubes* (`arXiv:2011.15010`):

1. `diagOnesMatrix n t`: the $n \times n$ $\{0, 1\}$-matrix with $t$ ones on the main diagonal.
2. `alpha_eq_two_mul_sub_add_one`: for $1 \le k \le n$ with $n < 2k$ ($n/2 < k \le n$),
   $\alpha(k, n) = 2(n - k) + 1$.
3. `rowColEquiv_diagOnesMatrix_of_onesCount_eq`: any $n \times n$ $\{0, 1\}$-matrix with no
   $k \times k$ zero minor ($n/2 < k \le n$) and $2(n - k) + 1$ ones is equivalent to
   `diagOnesMatrix n (2 * (n - k) + 1)` up to permutations of rows and columns.
4. `alpha_sub_one`: $\alpha(n - 1, n) = 3$ for all $n \ge 3$.

## Main declarations

* `Papers.arxiv_2011_15010.diagOnesMatrix`: $n \times n$ matrix with $t$ ones on the main
  diagonal.
* `Papers.arxiv_2011_15010.alpha_eq_two_mul_sub_add_one`: $\alpha(k, n) = 2(n - k) + 1$ for
  $n/2 < k \le n$.
* `Papers.arxiv_2011_15010.rowColEquiv_diagOnesMatrix_of_onesCount_eq`: uniqueness up to row and
  column permutations for $n/2 < k \le n$.
* `Papers.arxiv_2011_15010.alpha_sub_one`: $\alpha(n - 1, n) = 3$ for $n \ge 3$.

## Source correspondence

* `part0.tex` (lines 8--94): $k = n - 1$ observation and Lemma 3.1
  for $n/2 < k \le n$ (value and uniqueness).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Large-$k$ Regime $n/2 < k \le n$ (Lemma 3.1) and $k = n - 1$ -/

section LargeKRegime

/-- The `n × n` matrix with `1`s in the first `t` main diagonal positions `(0, 0), ...,
(t - 1, t - 1)` and `0` elsewhere. When `t = 2 * (n - k) + 1`, this is the unique extremal
matrix for `n / 2 < k ≤ n` up to row and column permutations. -/
def diagOnesMatrix (n t : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i.1 < t ∧ i.1 = j.1 then 1 else 0

lemma diagOnesMatrix_apply (n t : ℕ) (i j : Fin n) :
    diagOnesMatrix n t i j = if i.1 < t ∧ i.1 = j.1 then 1 else 0 := rfl

/-- For all `n` and `t`, `diagOnesMatrix n t` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_diagOnesMatrix (n t : ℕ) : IsZeroOneMatrix (diagOnesMatrix n t) := by
  intro i j
  rw [diagOnesMatrix_apply]
  split_ifs <;> simp

/-- When `t ≤ n`, `diagOnesMatrix n t` has `t` entries equal to `1`. -/
lemma onesCount_diagOnesMatrix {n t : ℕ} (ht : t ≤ n) : onesCount (diagOnesMatrix n t) = t := by
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_diagOnesMatrix n t)]
  have hrow : ∀ i : Fin n, rowSum (diagOnesMatrix n t) i = if i.1 < t then 1 else 0 := by
    intro i
    rw [rowSum_def]
    by_cases hi : i.1 < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single i]
      · simp [diagOnesMatrix_apply, hi]
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [diagOnesMatrix_apply, hi, hne]
      · simp
    · rw [ite_eq_right (fun h ↦ absurd h hi)]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [diagOnesMatrix_apply, hi]
  simp only [hrow]
  rw [Finset.sum_boole]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < t).image Fin.val = Finset.range t := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  simp

/-- `diagOnesMatrix n (2 * (n - k) + 1)` has no `k × k` zero minor when `n < 2 * k` and
`k ≤ n`. -/
lemma hasNoZeroMinor_diagOnesMatrix {k n : ℕ} (hkn : k ≤ n) (hn2k : n < 2 * k) :
    HasNoZeroMinor k (diagOnesMatrix n (2 * (n - k) + 1)) := by
  intro R C hR hC
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < 2 * (n - k) + 1)
  have hTcard : #T = 2 * (n - k) + 1 := by
    have hbij : T.image Fin.val = Finset.range (2 * (n - k) + 1) := by
      ext y
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
    rw [← Finset.card_image_of_injective T Fin.val_injective, hbij, Finset.card_range]
  have hnonempty : (R ∩ C ∩ T).Nonempty := by
    have hRC : 2 * k - n ≤ #(R ∩ C) := by
      have hle : #(R ∪ C) ≤ n := by simpa using Finset.card_le_univ (R ∪ C)
      have hu := Finset.card_union_add_card_inter R C
      rw [hR, hC] at hu
      omega
    have hle : #((R ∩ C) ∪ T) ≤ n := by simpa using Finset.card_le_univ ((R ∩ C) ∪ T)
    have hu := Finset.card_union_add_card_inter (R ∩ C) T
    rw [hTcard] at hu
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hnonempty
  rw [Finset.mem_inter, Finset.mem_inter] at hi
  refine ⟨i, hi.1.1, i, hi.1.2, ?_⟩
  have hiT := (Finset.mem_filter.mp hi.2).2
  simp [diagOnesMatrix_apply, hiT]

/-- For `n / 2 < k ≤ n` (expressed cleanly in `ℕ` as `k ≤ n` and `n < 2 * k`), any `n × n`
$\{0, 1\}$-matrix with no `k × k` zero minor has at least `2 * (n - k) + 1` ones. -/
theorem two_mul_sub_add_one_le_onesCount {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn2k : n < 2 * k)
    {A : Matrix (Fin n) (Fin n) ℕ} (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    2 * (n - k) + 1 ≤ onesCount A := by
  by_contra! hlt
  have hle : onesCount A ≤ 2 * (n - k) := Nat.lt_succ_iff.mp hlt
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have h0 : onesCount A = 0 := by omega
    obtain ⟨i, _, j, _, hij⟩ := hA Finset.univ Finset.univ (Finset.card_fin k) (Finset.card_fin k)
    have h1 : A i j = 1 := (h01.ne_zero_iff_eq_one i j).mp hij
    have hpos : 0 < onesCount A := by
      rw [onesCount_def]
      exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    omega
  · let m := n - k
    have hm1 : 1 ≤ m := by omega
    have hm_le : 2 * m ≤ n - 1 := by omega
    let ones := Finset.univ.filter (fun p : Fin n × Fin n ↦ A p.1 p.2 = 1)
    let R₁ := ones.image Prod.fst
    let C₁ := ones.image Prod.snd
    have hR₁card : #R₁ ≤ 2 * m :=
      Finset.card_image_le.trans (by simpa [onesCount_def, ones] using hle)
    have hC₁card : #C₁ ≤ 2 * m :=
      Finset.card_image_le.trans (by simpa [onesCount_def, ones] using hle)
    have hR₁c : 2 * m - #R₁ ≤ #R₁ᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have hC₁c : 2 * m - #C₁ ≤ #C₁ᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨R₂, hR₂sub, hR₂card⟩ := Finset.exists_subset_card_eq hR₁c
    obtain ⟨C₂, hC₂sub, hC₂card⟩ := Finset.exists_subset_card_eq hC₁c
    let R := R₁ ∪ R₂
    let C := C₁ ∪ C₂
    have hdisjR : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_compl.mp (hR₂sub hx2)) hx1
    have hdisjC : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_compl.mp (hC₂sub hx2)) hx1
    have hRcard : #R = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisjR, hR₂card]; omega
    have hCcard : #C = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisjC, hC₂card]; omega
    let eR : Fin (2 * m) ≃ R := (Finset.orderIsoOfFin R hRcard).toEquiv
    let eC : Fin (2 * m) ≃ C := (Finset.orderIsoOfFin C hCcard).toEquiv
    let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ := Matrix.of fun a b ↦ A (eR a).1 (eC b).1
    have hB01 : IsZeroOneMatrix B := fun a b ↦ h01 (eR a).1 (eC b).1
    have hBcnt : onesCount B ≤ 2 * m := by
      rw [onesCount_def]
      let f : Fin (2 * m) × Fin (2 * m) → Fin n × Fin n := fun p ↦ ((eR p.1).1, (eC p.2).1)
      have hf_inj : Function.Injective f := by
        intro p q hpq
        ext
        · exact Fin.val_eq_of_eq (eR.injective (Subtype.ext (congrArg Prod.fst hpq)))
        · exact Fin.val_eq_of_eq (eC.injective (Subtype.ext (congrArg Prod.snd hpq)))
      have hsub : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1).image f ⊆
          ones := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      calc #(Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1)
          = #((Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1).image f) :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ #ones := Finset.card_le_card hsub
        _ = onesCount A := rfl
        _ ≤ 2 * m := hle
    have hBzero : ¬ HasNoZeroMinor m B := by
      by_cases hm_eq1 : m = 1
      · intro hB
        let e2 : Fin 2 ≃ Fin (2 * m) := finCongr (by omega)
        let B2 : Matrix (Fin 2) (Fin 2) ℕ := B.submatrix e2 e2
        have hB2_01 : IsZeroOneMatrix B2 := hB01.submatrix _ _
        have hB2 : HasNoZeroMinor 1 B2 := by
          intro R2 C2 hR2 hC2
          obtain ⟨a, ha, b, hb, hab⟩ := hB (R2.image e2) (C2.image e2)
            (by rw [Finset.card_image_of_injective _ e2.injective, hR2, hm_eq1])
            (by rw [Finset.card_image_of_injective _ e2.injective, hC2, hm_eq1])
          rw [Finset.mem_image] at ha hb
          obtain ⟨a', ha', rfl⟩ := ha
          obtain ⟨b', hb', rfl⟩ := hb
          exact ⟨a', ha', b', hb', hab⟩
        have hB22 : B2 = (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) := by
          ext a b
          obtain ⟨a', ha', b', hb', hab⟩ := hB2 {a} {b} rfl rfl
          rw [Finset.mem_singleton] at ha' hb'
          subst a' b'
          exact (hB2_01.ne_zero_iff_eq_one a b).mp hab
        have hcnt4 : onesCount B = 4 := by
          have hsub_cnt : onesCount B2 = onesCount B := by
            rw [onesCount_eq_sum hB2_01, onesCount_eq_sum hB01]
            rw [← Equiv.sum_comp e2]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Equiv.sum_comp e2]
            rfl
          have h4 : onesCount (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) = 4 := by
            have h01_one : IsZeroOneMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) :=
              fun _ _ ↦ Or.inr rfl
            rw [onesCount_eq_sum h01_one]
            decide
          rw [← hsub_cnt, hB22, h4]
        omega
      · intro hB
        have hge := three_mul_add_one_le_onesCount_of_hasNoZeroMinor_two_mul
          (show 2 ≤ m by omega) hB01 hB
        omega
    rw [hasNoZeroMinor_def] at hBzero
    push Not at hBzero
    obtain ⟨RB, CB, hRBcard, hCBcard, hBzero_sub⟩ := hBzero
    let R₀ := RB.image (fun a ↦ (eR a).1)
    let C₀ := CB.image (fun b ↦ (eC b).1)
    have hR₀sub : R₀ ⊆ R := by
      intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx; exact (eR a).2
    have hC₀sub : C₀ ⊆ C := by
      intro y hy; rw [Finset.mem_image] at hy; obtain ⟨b, _, rfl⟩ := hy; exact (eC b).2
    have hR₀card : #R₀ = m := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ eR.injective (Subtype.ext hab)),
        hRBcard]
    have hC₀card : #C₀ = m := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ eC.injective (Subtype.ext hab)),
        hCBcard]
    let R_big := R₀ ∪ Rᶜ
    let C_big := C₀ ∪ Cᶜ
    have hdisjR₀ : Disjoint R₀ Rᶜ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_compl.mp hx2) (hR₀sub hx1)
    have hdisjC₀ : Disjoint C₀ Cᶜ := Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (Finset.mem_compl.mp hy2) (hC₀sub hy1)
    have hRbig_card : #R_big = k := by
      rw [Finset.card_union_of_disjoint hdisjR₀, hR₀card, Finset.card_compl, Fintype.card_fin,
        hRcard]
      omega
    have hCbig_card : #C_big = k := by
      rw [Finset.card_union_of_disjoint hdisjC₀, hC₀card, Finset.card_compl, Fintype.card_fin,
        hCcard]
      omega
    obtain ⟨i, hiRbig, j, hjCbig, hij⟩ := hA R_big C_big hRbig_card hCbig_card
    have hij1 : A i j = 1 := (h01.ne_zero_iff_eq_one i j).mp hij
    have hiR₁ : i ∈ R₁ := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩, rfl⟩
    have hjC₁ : j ∈ C₁ := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩, rfl⟩
    have hiR : i ∈ R := Finset.mem_union_left R₂ hiR₁
    have hjC : j ∈ C := Finset.mem_union_left C₂ hjC₁
    rw [Finset.mem_union] at hiRbig hjCbig
    rcases hiRbig with hiR₀ | hiRc
    · rcases hjCbig with hjC₀ | hjCc
      · rw [Finset.mem_image] at hiR₀ hjC₀
        obtain ⟨a, ha, rfl⟩ := hiR₀
        obtain ⟨b, hb, rfl⟩ := hjC₀
        exact hij (hBzero_sub a ha b hb)
      · exact (Finset.mem_compl.mp hjCc) hjC
    · exact (Finset.mem_compl.mp hiRc) hiR

/-- Exact value of $\alpha(k, n)$ for $1 \le k \le n$ with $n < 2k$:
$\alpha(k, n) = 2(n - k) + 1$. -/
theorem alpha_eq_two_mul_sub_add_one {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn2k : n < 2 * k) :
    alpha k n = 2 * (n - k) + 1 := by
  apply le_antisymm
  · exact (alpha_le_onesCount (isZeroOneMatrix_diagOnesMatrix n (2 * (n - k) + 1))
      (hasNoZeroMinor_diagOnesMatrix hkn hn2k)).trans
      (onesCount_diagOnesMatrix (by omega)).le
  · obtain ⟨A, h01, hA, hcnt⟩ := exists_isZeroOneMatrix_onesCount_eq_alpha hk hkn
    rw [← hcnt]
    exact two_mul_sub_add_one_le_onesCount hk hkn hn2k h01 hA

/-- Exact value for $k = n - 1$ when $n \ge 3$: $\alpha(n - 1, n) = 3$. -/
theorem alpha_sub_one {n : ℕ} (hn : 3 ≤ n) : alpha (n - 1) n = 3 := by
  have h := alpha_eq_two_mul_sub_add_one (k := n - 1) (n := n) (by omega) (by omega) (by omega)
  have h2 : 2 * (n - (n - 1)) + 1 = 3 := by omega
  omega

/-- Extremal uniqueness for $1 \le k \le n$ with $n < 2k$: any $n \times n$ $\{0, 1\}$-matrix
with no $k \times k$ zero minor and exactly $2(n - k) + 1$ ones is row-and-column equivalent to
`diagOnesMatrix n (2 * (n - k) + 1)`. -/
theorem rowColEquiv_diagOnesMatrix_of_onesCount_eq {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn2k : n < 2 * k)
    {A : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A)
    (hcnt : onesCount A = 2 * (n - k) + 1) :
    RowColEquiv A (diagOnesMatrix n (2 * (n - k) + 1)) := by
  classical
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have hcnt1 : onesCount A = 1 := by simpa using hcnt
    let ones := Finset.univ.filter (fun p : Fin k × Fin k ↦ A p.1 p.2 = 1)
    have hcard : #ones = 1 := hcnt1
    obtain ⟨⟨i₀, j₀⟩, hset⟩ := Finset.card_eq_one.mp hcard
    have hmem : (i₀, j₀) ∈ ones := by rw [hset]; exact Finset.mem_singleton_self _
    have h1 : A i₀ j₀ = 1 := (Finset.mem_filter.mp hmem).2
    let σ := Equiv.swap (⟨0, hk⟩ : Fin k) i₀
    let τ := Equiv.swap (⟨0, hk⟩ : Fin k) j₀
    refine ⟨σ, τ, ?_⟩
    ext i j
    change diagOnesMatrix k (2 * (k - k) + 1) i j = A (σ i) (τ j)
    have hsub : 2 * (k - k) + 1 = 1 := by omega
    rw [hsub, diagOnesMatrix_apply]
    by_cases hi : i.1 = 0
    · by_cases hj : j.1 = 0
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
        have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
        rw [ite_eq_left ⟨by omega, by omega⟩, hi0, hj0]
        simp [σ, τ, h1]
      · rw [ite_eq_right (fun h ↦ hj (by omega))]
        rcases h01 (σ i) (τ j) with h0 | h1'
        · exact h0.symm
        · exfalso
          have hmem' : (σ i, τ j) ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩
          rw [hset, Finset.mem_singleton] at hmem'
          have hτj : τ j = j₀ := congrArg Prod.snd hmem'
          have : j = ⟨0, hk⟩ := τ.injective (by simpa [τ] using hτj)
          exact hj (congrArg Fin.val this)
    · rw [ite_eq_right (fun h ↦ hi (by omega))]
      rcases h01 (σ i) (τ j) with h0 | h1'
      · exact h0.symm
      · exfalso
        have hmem' : (σ i, τ j) ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩
        rw [hset, Finset.mem_singleton] at hmem'
        have hσi : σ i = i₀ := congrArg Prod.fst hmem'
        have : i = ⟨0, hk⟩ := σ.injective (by simpa [σ] using hσi)
        exact hi (congrArg Fin.val this)
  · let m := n - k
    have hm1 : 1 ≤ m := by omega
    have h2m1_le : 2 * m + 1 ≤ n := by omega
    let ones := Finset.univ.filter (fun p : Fin n × Fin n ↦ A p.1 p.2 = 1)
    let R₁ := ones.image Prod.fst
    let C₁ := ones.image Prod.snd
    have hones_card : #ones = 2 * m + 1 := hcnt
    have hnot_both : ¬ (#R₁ ≤ 2 * m ∧ #C₁ ≤ 2 * m) := by
      rintro ⟨hR₁le, hC₁le⟩
      have hR₁c : 2 * m - #R₁ ≤ #R₁ᶜ := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have hC₁c : 2 * m - #C₁ ≤ #C₁ᶜ := by rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨R₂, hR₂sub, hR₂card⟩ := Finset.exists_subset_card_eq hR₁c
      obtain ⟨C₂, hC₂sub, hC₂card⟩ := Finset.exists_subset_card_eq hC₁c
      let R := R₁ ∪ R₂
      let C := C₁ ∪ C₂
      have hdisjR : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp (hR₂sub hx2)) hx1
      have hdisjC : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp (hC₂sub hx2)) hx1
      have hRcard : #R = 2 * m := by rw [Finset.card_union_of_disjoint hdisjR, hR₂card]; omega
      have hCcard : #C = 2 * m := by rw [Finset.card_union_of_disjoint hdisjC, hC₂card]; omega
      let eR : Fin (2 * m) ≃ R := (Finset.orderIsoOfFin R hRcard).toEquiv
      let eC : Fin (2 * m) ≃ C := (Finset.orderIsoOfFin C hCcard).toEquiv
      let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℕ := Matrix.of fun a b ↦ A (eR a).1 (eC b).1
      have hB01 : IsZeroOneMatrix B := fun a b ↦ h01 (eR a).1 (eC b).1
      have hBcnt : onesCount B ≤ 2 * m + 1 := by
        rw [onesCount_def]
        let f : Fin (2 * m) × Fin (2 * m) → Fin n × Fin n := fun p ↦ ((eR p.1).1, (eC p.2).1)
        have hf_inj : Function.Injective f := by
          intro p q hpq
          ext
          · exact Fin.val_eq_of_eq (eR.injective (Subtype.ext (congrArg Prod.fst hpq)))
          · exact Fin.val_eq_of_eq (eC.injective (Subtype.ext (congrArg Prod.snd hpq)))
        have hsub : (Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1).image f ⊆
            ones := by
          intro q hq
          rw [Finset.mem_image] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        calc #(Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1)
            = #((Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) ↦ B p.1 p.2 = 1).image f) :=
              (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ #ones := Finset.card_le_card hsub
          _ = 2 * m + 1 := hones_card
      have hBzero : ¬ HasNoZeroMinor m B := by
        by_cases hm_eq1 : m = 1
        · intro hB
          let e2 : Fin 2 ≃ Fin (2 * m) := finCongr (by omega)
          let B2 : Matrix (Fin 2) (Fin 2) ℕ := B.submatrix e2 e2
          have hB2_01 : IsZeroOneMatrix B2 := hB01.submatrix _ _
          have hB2 : HasNoZeroMinor 1 B2 := by
            intro R2 C2 hR2 hC2
            obtain ⟨a, ha, b, hb, hab⟩ := hB (R2.image e2) (C2.image e2)
              (by rw [Finset.card_image_of_injective _ e2.injective, hR2, hm_eq1])
              (by rw [Finset.card_image_of_injective _ e2.injective, hC2, hm_eq1])
            rw [Finset.mem_image] at ha hb
            obtain ⟨a', ha', rfl⟩ := ha
            obtain ⟨b', hb', rfl⟩ := hb
            exact ⟨a', ha', b', hb', hab⟩
          have hB22 : B2 = (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) := by
            ext a b
            obtain ⟨a', ha', b', hb', hab⟩ := hB2 {a} {b} rfl rfl
            rw [Finset.mem_singleton] at ha' hb'
            subst a' b'
            exact (hB2_01.ne_zero_iff_eq_one a b).mp hab
          have hcnt4 : onesCount B = 4 := by
            have hsub_cnt : onesCount B2 = onesCount B := by
              rw [onesCount_eq_sum hB2_01, onesCount_eq_sum hB01]
              rw [← Equiv.sum_comp e2]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Equiv.sum_comp e2]
              rfl
            have h4 : onesCount (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) = 4 := by
              have h01_one : IsZeroOneMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) :=
                fun _ _ ↦ Or.inr rfl
              rw [onesCount_eq_sum h01_one]
              decide
            rw [← hsub_cnt, hB22, h4]
          omega
        · intro hB
          have hge := three_mul_add_one_le_onesCount_of_hasNoZeroMinor_two_mul
            (show 2 ≤ m by omega) hB01 hB
          omega
      rw [hasNoZeroMinor_def] at hBzero
      push Not at hBzero
      obtain ⟨RB, CB, hRBcard, hCBcard, hBzero_sub⟩ := hBzero
      let R₀ := RB.image (fun a ↦ (eR a).1)
      let C₀ := CB.image (fun b ↦ (eC b).1)
      have hR₀sub : R₀ ⊆ R := fun x hx ↦ by
        rw [Finset.mem_image] at hx; obtain ⟨a, _, rfl⟩ := hx; exact (eR a).2
      have hC₀sub : C₀ ⊆ C := fun y hy ↦ by
        rw [Finset.mem_image] at hy; obtain ⟨b, _, rfl⟩ := hy; exact (eC b).2
      have hR₀card : #R₀ = m := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ eR.injective (Subtype.ext hab)),
          hRBcard]
      have hC₀card : #C₀ = m := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦ eC.injective (Subtype.ext hab)),
          hCBcard]
      let R_big := R₀ ∪ Rᶜ
      let C_big := C₀ ∪ Cᶜ
      have hdisjR₀ : Disjoint R₀ Rᶜ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_compl.mp hx2) (hR₀sub hx1)
      have hdisjC₀ : Disjoint C₀ Cᶜ := Finset.disjoint_left.mpr fun y hy1 hy2 ↦
        (Finset.mem_compl.mp hy2) (hC₀sub hy1)
      have hRbig_card : #R_big = k := by
        rw [Finset.card_union_of_disjoint hdisjR₀, hR₀card, Finset.card_compl, Fintype.card_fin,
          hRcard]
        omega
      have hCbig_card : #C_big = k := by
        rw [Finset.card_union_of_disjoint hdisjC₀, hC₀card, Finset.card_compl, Fintype.card_fin,
          hCcard]
        omega
      obtain ⟨i, hiRbig, j, hjCbig, hij⟩ := hA R_big C_big hRbig_card hCbig_card
      have hij1 : A i j = 1 := (h01.ne_zero_iff_eq_one i j).mp hij
      have hiR₁ : i ∈ R₁ := Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩, rfl⟩
      have hjC₁ : j ∈ C₁ := Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩, rfl⟩
      have hiR : i ∈ R := Finset.mem_union_left R₂ hiR₁
      have hjC : j ∈ C := Finset.mem_union_left C₂ hjC₁
      rw [Finset.mem_union] at hiRbig hjCbig
      rcases hiRbig with hiR₀ | hiRc
      · rcases hjCbig with hjC₀ | hjCc
        · rw [Finset.mem_image] at hiR₀ hjC₀
          obtain ⟨a, ha, rfl⟩ := hiR₀
          obtain ⟨b, hb, rfl⟩ := hjC₀
          exact hij (hBzero_sub a ha b hb)
        · exact (Finset.mem_compl.mp hjCc) hjC
      · exact (Finset.mem_compl.mp hiRc) hiR
    have hcase2 : ∀ {B : Matrix (Fin n) (Fin n) ℕ},
        IsZeroOneMatrix B → HasNoZeroMinor k B → onesCount B = 2 * m + 1 →
        #((Finset.univ.filter (fun p : Fin n × Fin n ↦ B p.1 p.2 = 1)).image Prod.fst) =
          2 * m + 1 →
        #((Finset.univ.filter (fun p : Fin n × Fin n ↦ B p.1 p.2 = 1)).image Prod.snd) ≤
          2 * m →
        False := by
      intro B hB01 hBA hBcnt hRB_eq hCB_le
      let onesB := Finset.univ.filter (fun p : Fin n × Fin n ↦ B p.1 p.2 = 1)
      let RB := onesB.image Prod.fst
      let CB := onesB.image Prod.snd
      by_cases hCB_small : #CB ≤ m
      · have hCc : k ≤ #CBᶜ := by rw [Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq hCc
        have hRu : k ≤ #(Finset.univ : Finset (Fin n)) := by simp [hkn]
        obtain ⟨R₀, _, hR₀card⟩ := Finset.exists_subset_card_eq hRu
        obtain ⟨i, _, j, hjC₀, hij⟩ := hBA R₀ C₀ hR₀card hC₀card
        have hj1 : B i j = 1 := (hB01.ne_zero_iff_eq_one i j).mp hij
        have hjCB : j ∈ CB := Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, rfl⟩
        exact (Finset.mem_compl.mp (hC₀sub hjC₀)) hjCB
      · have hm_lt_p : m + 1 ≤ #CB := by omega
        let S_cols := CB.filter (fun j : Fin n ↦ colSum B j = 1)
        let M_cols := CB.filter (fun j : Fin n ↦ 2 ≤ colSum B j)
        have hCB_pos : ∀ j ∈ CB, 1 ≤ colSum B j := by
          intro j hj
          rw [Finset.mem_image] at hj
          obtain ⟨⟨i', j'⟩, hp, hj_eq⟩ := hj
          dsimp at hj_eq; subst hj_eq
          have h1 := (Finset.mem_filter.mp hp).2
          rw [colSum_eq_card_filter hB01 j']
          exact Finset.card_pos.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hCB_sum : ∑ j ∈ CB, colSum B j = 2 * m + 1 := by
          have hsum_out : ∀ j ∉ CB, colSum B j = 0 := by
            intro j hj
            rw [colSum_def]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rcases hB01 i j with h0 | h1
            · exact h0
            · exfalso; exact hj (Finset.mem_image.mpr ⟨(i, j),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
          have htot : onesCount B = ∑ j ∈ CB, colSum B j := by
            rw [onesCount_eq_sum_colSum hB01]
            exact (Finset.sum_subset (Finset.subset_univ CB) fun j _ hj ↦ hsum_out j hj).symm
          rw [← htot]; exact hBcnt
        have hCB_part : S_cols ∪ M_cols = CB := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, S_cols, M_cols]
          constructor
          · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
          · intro hj
            have h1 := hCB_pos j hj
            by_cases hcol1 : colSum B j = 1
            · exact Or.inl ⟨hj, hcol1⟩
            · exact Or.inr ⟨hj, by omega⟩
        have hdisjSM : Disjoint S_cols M_cols := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have a := (Finset.mem_filter.mp h1).2
          have b := (Finset.mem_filter.mp h2).2
          omega
        have hCBcards : #S_cols + #M_cols = #CB := by
          rw [← Finset.card_union_of_disjoint hdisjSM, hCB_part]
        have hScols_ge : 2 * #CB - (2 * m + 1) ≤ #S_cols := by
          have h1 : ∑ j ∈ S_cols, colSum B j = #S_cols := by
            calc ∑ j ∈ S_cols, colSum B j = ∑ _j ∈ S_cols, 1 := Finset.sum_congr rfl fun j hj ↦
                  (Finset.mem_filter.mp hj).2
              _ = #S_cols := by simp
          have h2 : 2 * #M_cols ≤ ∑ j ∈ M_cols, colSum B j := by
            calc 2 * #M_cols = ∑ _j ∈ M_cols, 2 := by simp [mul_comm]
              _ ≤ ∑ j ∈ M_cols, colSum B j := Finset.sum_le_sum fun j hj ↦
                  (Finset.mem_filter.mp hj).2
          rw [← hCB_part, Finset.sum_union hdisjSM] at hCB_sum
          omega
        have hpick_le : #CB - m ≤ #S_cols := by omega
        obtain ⟨C_pick, hCpick_sub, hCpick_card⟩ := Finset.exists_subset_card_eq hpick_le
        let C_big := C_pick ∪ CBᶜ
        have hdisj_big : Disjoint C_pick CBᶜ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_compl.mp hj2) (Finset.mem_filter.mp (hCpick_sub hj1)).1
        have hCbig_card : #C_big = k := by
          rw [Finset.card_union_of_disjoint hdisj_big, hCpick_card, Finset.card_compl,
            Fintype.card_fin]
          omega
        let R_hit := Finset.univ.filter fun i : Fin n ↦ ∃ j ∈ C_pick, B i j = 1
        have hRhit_le : #R_hit ≤ #CB - m := by
          have hsub : R_hit ⊆ C_pick.biUnion (fun j ↦ Finset.univ.filter fun i : Fin n ↦
              B i j = 1) := by
            intro i hi
            obtain ⟨_, j, hj, hij⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩⟩
          calc #R_hit ≤ #(C_pick.biUnion fun j ↦ Finset.univ.filter fun i : Fin n ↦
                  B i j = 1) :=
                Finset.card_le_card hsub
            _ ≤ ∑ j ∈ C_pick, #(Finset.univ.filter fun i : Fin n ↦ B i j = 1) :=
                Finset.card_biUnion_le
            _ = ∑ j ∈ C_pick, colSum B j :=
                Finset.sum_congr rfl fun j _ ↦ (colSum_eq_card_filter hB01 j).symm
            _ = ∑ _j ∈ C_pick, 1 := Finset.sum_congr rfl fun j hj ↦
                (Finset.mem_filter.mp (hCpick_sub hj)).2
            _ = #CB - m := by simp [hCpick_card]
        have hRcomp_ge : k ≤ #R_hitᶜ := by
          change #CB ≤ 2 * m at hCB_le
          rw [Finset.card_compl, Fintype.card_fin]; omega
        obtain ⟨R_big, hRbig_sub, hRbig_card⟩ := Finset.exists_subset_card_eq hRcomp_ge
        obtain ⟨i, hiRbig, j, hjCbig, hij⟩ := hBA R_big C_big hRbig_card hCbig_card
        have hij1 : B i j = 1 := (hB01.ne_zero_iff_eq_one i j).mp hij
        rw [Finset.mem_union] at hjCbig
        rcases hjCbig with hj_pick | hj_comp
        · exact (Finset.mem_compl.mp (hRbig_sub hiRbig))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj_pick, hij1⟩)
        · have hjCB : j ∈ CB := Finset.mem_image.mpr
            ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩, rfl⟩
          exact (Finset.mem_compl.mp hj_comp) hjCB
    have hR₁_le_ones : #R₁ ≤ 2 * m + 1 :=
      Finset.card_image_le.trans (by simpa [ones] using hones_card.le)
    have hC₁_le_ones : #C₁ ≤ 2 * m + 1 :=
      Finset.card_image_le.trans (by simpa [ones] using hones_card.le)
    have hR₁_eq : #R₁ = 2 * m + 1 := by
      by_contra hneR
      have hR₁le : #R₁ ≤ 2 * m := by omega
      have hC₁eq : #C₁ = 2 * m + 1 := by
        by_contra hneC
        exact hnot_both ⟨hR₁le, by omega⟩
      have hAT_R : #((Finset.univ.filter fun p : Fin n × Fin n ↦
          Aᵀ p.1 p.2 = 1).image Prod.fst) = 2 * m + 1 := by
        have himg : (Finset.univ.filter fun p : Fin n × Fin n ↦
            Aᵀ p.1 p.2 = 1).image Prod.fst = C₁ := by
          ext j
          rw [Finset.mem_image, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, b⟩, hp, rfl⟩
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
              rfl⟩
          · rintro ⟨⟨b, a⟩, hp, rfl⟩
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
              rfl⟩
        rw [himg, hC₁eq]
      have hAT_C : #((Finset.univ.filter fun p : Fin n × Fin n ↦
          Aᵀ p.1 p.2 = 1).image Prod.snd) ≤ 2 * m := by
        have himg : (Finset.univ.filter fun p : Fin n × Fin n ↦
            Aᵀ p.1 p.2 = 1).image Prod.snd = R₁ := by
          ext i
          rw [Finset.mem_image, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, b⟩, hp, rfl⟩
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
              rfl⟩
          · rintro ⟨⟨b, a⟩, hp, rfl⟩
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
              rfl⟩
        rw [himg]; exact hR₁le
      exact hcase2 h01.transpose hA.transpose (by rw [onesCount_transpose, hcnt]) hAT_R hAT_C
    have hC₁_eq : #C₁ = 2 * m + 1 := by
      by_contra hneC
      exact hcase2 h01 hA hcnt hR₁_eq (by change #C₁ ≤ 2 * m; omega)
    have hR₁_pos : ∀ i ∈ R₁, 1 ≤ rowSum A i := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨⟨i', j'⟩, hp, rfl⟩ := hi
      rw [rowSum_eq_card_filter h01 i']
      exact Finset.card_pos.mpr
        ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
    have hR₁_eq1 : ∀ i ∈ R₁, rowSum A i = 1 := by
      intro i hi
      by_contra hne
      have h2 : 2 ≤ rowSum A i := by have := hR₁_pos i hi; omega
      have hsum_out : ∀ x ∉ R₁, rowSum A x = 0 := fun x hx ↦ by
        rw [rowSum_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases h01 x j with h0 | h1
        · exact h0
        · exfalso; exact hx (Finset.mem_image.mpr ⟨(x, j),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      have htot : ∑ x ∈ R₁, rowSum A x = 2 * m + 1 := by
        have hs1 : ∑ x : Fin n, rowSum A x = ∑ x ∈ R₁, rowSum A x :=
          (Finset.sum_subset (Finset.subset_univ R₁) fun x _ hx ↦ hsum_out x hx).symm
        rw [← hs1, ← onesCount_eq_sum_rowSum h01, hcnt]
      have hgt : 2 * m + 1 < ∑ x ∈ R₁, rowSum A x := by
        calc 2 * m + 1 = ∑ _x ∈ R₁, 1 := by simp [hR₁_eq]
          _ < ∑ x ∈ R₁, rowSum A x :=
            Finset.sum_lt_sum (fun x hx ↦ hR₁_pos x hx) ⟨i, hi, by omega⟩
      omega
    let rEmb : Fin (2 * m + 1) ↪o Fin n := R₁.orderEmbOfFin hR₁_eq
    have hex_col : ∀ t : Fin (2 * m + 1), ∃ c : Fin n, A (rEmb t) c = 1 ∧
        ∀ j : Fin n, A (rEmb t) j = 1 → j = c := by
      intro t
      have htR : rEmb t ∈ R₁ := Finset.orderEmbOfFin_mem R₁ hR₁_eq t
      have hcard : #(Finset.univ.filter fun j : Fin n ↦ A (rEmb t) j = 1) = 1 := by
        rw [← rowSum_eq_card_filter h01 (rEmb t), hR₁_eq1 (rEmb t) htR]
      obtain ⟨c, hset⟩ := Finset.card_eq_one.mp hcard
      refine ⟨c, ?_, ?_⟩
      · have : c ∈ Finset.univ.filter (fun j : Fin n ↦ A (rEmb t) j = 1) := by
          rw [hset]; exact Finset.mem_singleton_self c
        exact (Finset.mem_filter.mp this).2
      · intro j hj
        have : j ∈ Finset.univ.filter (fun x : Fin n ↦ A (rEmb t) x = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hset, Finset.mem_singleton] at this
        exact this
    let cFn : Fin (2 * m + 1) → Fin n := fun t ↦ (hex_col t).choose
    have hcFn_one : ∀ t : Fin (2 * m + 1), A (rEmb t) (cFn t) = 1 := fun t ↦
      (hex_col t).choose_spec.1
    have hcFn_img : Finset.univ.image cFn = C₁ := by
      ext j
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(rEmb t, cFn t),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcFn_one t⟩, rfl⟩
      · intro hj
        rw [Finset.mem_image] at hj
        obtain ⟨⟨i, j'⟩, hp, hj_eq⟩ := hj
        dsimp at hj_eq; subst hj_eq
        have hiR : i ∈ R₁ := Finset.mem_image_of_mem Prod.fst hp
        have hi_range : i ∈ Set.range rEmb := by
          rw [Finset.range_orderEmbOfFin]; exact hiR
        obtain ⟨t, rfl⟩ := hi_range
        exact ⟨t, Finset.mem_univ t, ((hex_col t).choose_spec.2 j'
          (Finset.mem_filter.mp hp).2).symm⟩
    have hcFn_inj : Function.Injective cFn := by
      have hcard_eq : #(Finset.univ.image cFn) = #(Finset.univ : Finset (Fin (2 * m + 1))) := by
        rw [hcFn_img, hC₁_eq, Finset.card_fin]
      exact Finset.card_image_iff.mp (by rw [hcFn_img, hC₁_eq, Finset.card_fin])
        |> fun h a b hab ↦ h (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hRcomp : #(Finset.univ \ R₁) = n - (2 * m + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hR₁_eq]
    have hCcomp : #(Finset.univ \ C₁) = n - (2 * m + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hC₁_eq]
    let rComp := (Finset.univ \ R₁).orderEmbOfFin hRcomp
    let cComp := (Finset.univ \ C₁).orderEmbOfFin hCcomp
    let σ_fn : Fin n → Fin n := fun i ↦
      if hi : i.1 < 2 * m + 1 then rEmb ⟨i.1, hi⟩ else rComp ⟨i.1 - (2 * m + 1), by omega⟩
    let τ_fn : Fin n → Fin n := fun j ↦
      if hj : j.1 < 2 * m + 1 then cFn ⟨j.1, hj⟩ else cComp ⟨j.1 - (2 * m + 1), by omega⟩
    have hσ_inj : Function.Injective σ_fn := by
      intro a b hab
      dsimp [σ_fn] at hab
      by_cases ha : a.1 < 2 * m + 1 <;> by_cases hb : b.1 < 2 * m + 1
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        have heq := Fin.val_eq_of_eq (rEmb.injective hab)
        change a.1 = b.1 at heq
        exact Fin.ext heq
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        exfalso
        have h1 : rEmb ⟨a.1, ha⟩ ∈ R₁ := Finset.orderEmbOfFin_mem R₁ hR₁_eq _
        have h2 : rComp ⟨b.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ R₁ :=
          Finset.orderEmbOfFin_mem _ hRcomp _
        rw [← hab] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        exfalso
        have h1 : rEmb ⟨b.1, hb⟩ ∈ R₁ := Finset.orderEmbOfFin_mem R₁ hR₁_eq _
        have h2 : rComp ⟨a.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ R₁ :=
          Finset.orderEmbOfFin_mem _ hRcomp _
        rw [hab] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [dite_eq_right ha, dite_eq_right hb] at hab
        have heq := Fin.val_eq_of_eq (rComp.injective hab)
        change a.1 - (2 * m + 1) = b.1 - (2 * m + 1) at heq
        exact Fin.ext (by omega)
    have hτ_inj : Function.Injective τ_fn := by
      intro a b hab
      dsimp [τ_fn] at hab
      by_cases ha : a.1 < 2 * m + 1 <;> by_cases hb : b.1 < 2 * m + 1
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        have heq := Fin.val_eq_of_eq (hcFn_inj hab)
        change a.1 = b.1 at heq
        exact Fin.ext heq
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        exfalso
        have h1 : cFn ⟨a.1, ha⟩ ∈ C₁ := by
          rw [← hcFn_img]; exact Finset.mem_image_of_mem cFn (Finset.mem_univ _)
        have h2 : cComp ⟨b.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ C₁ :=
          Finset.orderEmbOfFin_mem _ hCcomp _
        rw [← hab] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        exfalso
        have h1 : cFn ⟨b.1, hb⟩ ∈ C₁ := by
          rw [← hcFn_img]; exact Finset.mem_image_of_mem cFn (Finset.mem_univ _)
        have h2 : cComp ⟨a.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ C₁ :=
          Finset.orderEmbOfFin_mem _ hCcomp _
        rw [hab] at h2
        exact (Finset.mem_sdiff.mp h2).2 h1
      · rw [dite_eq_right ha, dite_eq_right hb] at hab
        have heq := Fin.val_eq_of_eq (cComp.injective hab)
        change a.1 - (2 * m + 1) = b.1 - (2 * m + 1) at heq
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
    let τ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective τ_fn (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨σ, τ, ?_⟩
    ext i j
    change diagOnesMatrix n (2 * (n - k) + 1) i j = A (σ i) (τ j)
    have hσ : σ i = σ_fn i := rfl
    have hτ : τ j = τ_fn j := rfl
    rw [hσ, hτ, diagOnesMatrix_apply]
    change (if i.1 < 2 * m + 1 ∧ i.1 = j.1 then 1 else 0) = A (σ_fn i) (τ_fn j)
    by_cases hi : i.1 < 2 * m + 1
    · by_cases hij : i.1 = j.1
      · have hj : j.1 < 2 * m + 1 := by omega
        rw [ite_eq_left ⟨hi, hij⟩]
        dsimp [σ_fn, τ_fn]
        rw [dite_eq_left hi, dite_eq_left hj]
        have hjeq : (⟨j.1, hj⟩ : Fin (2 * m + 1)) = ⟨i.1, hi⟩ := Fin.ext hij.symm
        rw [hjeq]
        exact (hcFn_one ⟨i.1, hi⟩).symm
      · rw [ite_eq_right (fun h ↦ hij h.2)]
        dsimp [σ_fn, τ_fn]
        rw [dite_eq_left hi]
        rcases h01 (rEmb ⟨i.1, hi⟩) (if hj : j.1 < 2 * m + 1 then cFn ⟨j.1, hj⟩
            else cComp ⟨j.1 - (2 * m + 1), by omega⟩) with h0 | h1
        · exact h0.symm
        · exfalso
          have hun := (hex_col ⟨i.1, hi⟩).choose_spec.2 _ h1
          have hceq : (hex_col ⟨i.1, hi⟩).choose = cFn ⟨i.1, hi⟩ := rfl
          rw [hceq] at hun
          by_cases hj : j.1 < 2 * m + 1
          · rw [dite_eq_left hj] at hun
            have heq := Fin.val_eq_of_eq (hcFn_inj hun)
            change j.1 = i.1 at heq
            omega
          · rw [dite_eq_right hj] at hun
            have hmem1 : cFn ⟨i.1, hi⟩ ∈ C₁ := by
              rw [← hcFn_img]; exact Finset.mem_image_of_mem cFn (Finset.mem_univ _)
            have hmem2 : cComp ⟨j.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ C₁ :=
              Finset.orderEmbOfFin_mem _ hCcomp _
            rw [hun] at hmem2
            exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · rw [ite_eq_right (fun h ↦ hi h.1)]
      dsimp [σ_fn]
      rw [dite_eq_right hi]
      rcases h01 (rComp ⟨i.1 - (2 * m + 1), by omega⟩) (τ_fn j) with h0 | h1
      · exact h0.symm
      · exfalso
        have hmem1 : rComp ⟨i.1 - (2 * m + 1), by omega⟩ ∈ R₁ := Finset.mem_image.mpr
          ⟨(rComp ⟨i.1 - (2 * m + 1), by omega⟩, τ_fn j),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        have hmem2 : rComp ⟨i.1 - (2 * m + 1), by omega⟩ ∈ Finset.univ \ R₁ :=
          Finset.orderEmbOfFin_mem _ hRcomp _
        exact (Finset.mem_sdiff.mp hmem2).2 hmem1

end LargeKRegime

end Papers.arxiv_2011_15010
