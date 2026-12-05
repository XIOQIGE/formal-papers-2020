module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Pelletier-Ressayre
   hidden symmetry for Littlewood-Richardson coefficients", arXiv:2008.06128,
   https://arxiv.org/abs/2008.06128, DOI: https://doi.org/10.5070/c61055382. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Koike
public import Papers.arxiv_2008_06128.LaurentSchur

/-!
# Composite Hook Snakes, Pieri Set Differences, and Koike's Jacobi–Trudi Identity

Formalization of Subsections 4.4 ("Computing `s̄_α`"), 4.5 ("The sets `R_{μ,a,b}(γ)` and a
formula for `h_a^- h_b^+ s̄_μ`"), and 5.1 ("Aside: A Jacobi–Trudi formula for Schur Laurent
polynomials") of Darij Grinberg, *The Pelletier--Ressayre hidden symmetry for Littlewood--Richardson
coefficients* (`lrhspr.tex`).

## Main declarations (in `Papers.arxiv_2008_06128.PelletierRessayre`)

* **Composite hook snakes `b ⊖ a` and `s̄_α` (`def.ominus`, `prop.ominus.h`, `prop.ominus.s`,
  `cor.ominus.salpha`)**:
  `snakeOminusInt`, `snakeOminus`, `isSnake_snakeOminus`, `snakeOminus_eq_koikeTuple`,
  `hMinusLaurent_mul_hPlusLaurent`, `hMinusLaurent_mul_hPlusLaurent_nat`,
  `schurLaurentBar_snakeOminus`, `hookRectanglePartition`, `isNonnegSnake_hookRectanglePartition`,
  `schurLaurentBar_hookRectanglePartition`.
* **Double-Pieri intersection sets `R_{μ,a,b}(γ)` (`def.Rmab`, `lem.Rmab.0`, `lem.Rmab.formula`)**:
  `rmabSet`, `mem_rmabSet_iff`, `rmabSet_eq_empty_of_not_isSnake`,
  `card_rmabSet_eq_zero_of_not_isSnake`, `rmabSupport`,
  `hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar`,
  `hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar_finsum`.
* **Littlewood–Richardson coefficients (`eq.lrcoeff.def`, `cor.Rmab.lr`)**:
  `lrCoeff`, `lrCoeff_eq_natCard`, `lrCoeff_eq_zero_of_not_isSnake`,
  `lrCoeff_eq_zero_of_exists_neg`, `lrCoeff_zero_left`,
  `schurLaurentBar_mul_schurLaurentBar_eq_sum_lrCoeff`, `lrCoeff_hookRectanglePartition_eq`.
* **Koike's composite Jacobi–Trudi formula and elementary contragredient remark (`prop.jt`)**:
  `isSnake_koikeTuple`, `schurLaurentBar_koikeTuple`, `invertLaurent_esymmLaurent_eq_xProdZPow`.
* **Non-vacuity and sharpness witnesses**:
  `exists_hookSets_witness`, `exists_hookSets_n2_sharpness_witness`.

## Source correspondence

Corresponds to Subsections 4.4, 4.5, and 5.1 of `lrhspr.tex`:
* `def.ominus`: `snakeOminus`, `isSnake_snakeOminus`, `snakeOminus_eq_koikeTuple`.
* `prop.ominus.h`: `hMinusLaurent_mul_hPlusLaurent`, `hMinusLaurent_mul_hPlusLaurent_nat`.
* `prop.ominus.s`: `schurLaurentBar_snakeOminus`.
* `cor.ominus.salpha`: `hookRectanglePartition`, `isNonnegSnake_hookRectanglePartition`,
  `schurLaurentBar_hookRectanglePartition`.
* `def.Rmab`: `rmabSet`.
* `lem.Rmab.0`: `rmabSet_eq_empty_of_not_isSnake`, `card_rmabSet_eq_zero_of_not_isSnake`.
* `lem.Rmab.formula`: `hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar`,
  `hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar_finsum`.
* `eq.lrcoeff.def`: `lrCoeff`, `schurLaurentBar_mul_schurLaurentBar_eq_sum_lrCoeff`.
* `cor.Rmab.lr`: `lrCoeff_hookRectanglePartition_eq`.
* `prop.jt`: `isSnake_koikeTuple`, `schurLaurentBar_koikeTuple`.
* Remark in §5.1 after `prop.jt`: `invertLaurent_esymmLaurent_eq_xProdZPow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2008_06128.PelletierRessayre

open ExtendedSchur Finset

section CompositeSnakeOminus

/-- Integer-parameterized composite hook tuple `(b, 0^{n-2}, -a) : Fin n → ℤ`. -/
def snakeOminusInt (n : ℕ) (b a : ℤ) : Fin n → ℤ :=
  fun i ↦ if (i : ℕ) = 0 then b else if (i : ℕ) = n - 1 then -a else 0

/-- Unfolding lemma for `snakeOminusInt`. -/
theorem snakeOminusInt_def (n : ℕ) (b a : ℤ) :
    snakeOminusInt n b a =
      fun i : Fin n ↦ if (i : ℕ) = 0 then b else if (i : ℕ) = n - 1 then -a else 0 :=
  rfl

/-- Leading entry of `snakeOminusInt` when `1 ≤ n`. -/
@[simp, grind =]
theorem snakeOminusInt_zero {n : ℕ} (hn : 1 ≤ n) (b a : ℤ) :
    snakeOminusInt n b a ⟨0, hn⟩ = b := by
  simp [snakeOminusInt_def]

/-- Trailing entry of `snakeOminusInt` when `2 ≤ n`. -/
@[simp, grind =]
theorem snakeOminusInt_last {n : ℕ} (hn2 : 2 ≤ n) (b a : ℤ) :
    snakeOminusInt n b a ⟨n - 1, by omega⟩ = -a := by
  have hne : n - 1 ≠ 0 := by omega
  simp [snakeOminusInt_def, hne]

/-- Middle entries of `snakeOminusInt` vanish. -/
theorem snakeOminusInt_middle {n : ℕ} (b a : ℤ) {i : Fin n}
    (hi0 : (i : ℕ) ≠ 0) (hil : (i : ℕ) ≠ n - 1) :
    snakeOminusInt n b a i = 0 := by
  simp [snakeOminusInt_def, hi0, hil]

/-- For `2 ≤ n` and `b, a ≥ 0`, `snakeOminusInt n b a` is a snake. -/
theorem isSnake_snakeOminusInt {n : ℕ} (hn2 : 2 ≤ n) {b a : ℤ} (hb : 0 ≤ b) (ha : 0 ≤ a) :
    IsSnake (snakeOminusInt n b a) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [snakeOminusInt]
  split_ifs <;> omega

/-- Size `|b ⊖ a| = b - a` when `2 ≤ n`. -/
@[simp, grind =]
theorem snakeSize_snakeOminusInt {n : ℕ} (hn2 : 2 ≤ n) (b a : ℤ) :
    snakeSize (snakeOminusInt n b a) = b - a := by
  let i0 : Fin n := ⟨0, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have h0l : i0 ≠ il := fun h ↦ by
    have := congrArg Fin.val h
    simp only [i0, il] at this
    omega
  rw [snakeSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0l.symm, Finset.mem_univ il⟩)]
  have hmid : ∑ i ∈ (Finset.univ.erase i0).erase il, snakeOminusInt n b a i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    exact snakeOminusInt_middle b a (fun h ↦ hi.2.1 (Fin.ext h)) (fun h ↦ hi.1 (Fin.ext h))
  rw [hmid, add_zero, snakeOminusInt_zero (by omega), snakeOminusInt_last hn2, sub_eq_add_neg]

/-- The composite snake `b ⊖ a = (b, 0^{n-2}, -a)` for `a, b : ℕ` (`def.ominus`). -/
def snakeOminus (n b a : ℕ) : Fin n → ℤ :=
  fun i ↦ if (i : ℕ) = 0 then (b : ℤ) else if (i : ℕ) = n - 1 then -(a : ℤ) else 0

/-- Unfolding lemma for `snakeOminus`. -/
theorem snakeOminus_def (n b a : ℕ) :
    snakeOminus n b a =
      fun i : Fin n ↦ if (i : ℕ) = 0 then (b : ℤ) else if (i : ℕ) = n - 1 then -(a : ℤ) else 0 :=
  rfl

/-- Agreement between `snakeOminus` and `snakeOminusInt` on natural casts. -/
theorem snakeOminus_eq_snakeOminusInt (n b a : ℕ) :
    snakeOminus n b a = snakeOminusInt n (b : ℤ) (a : ℤ) :=
  rfl

/-- Leading entry of `snakeOminus` when `1 ≤ n`. -/
@[simp, grind =]
theorem snakeOminus_zero {n : ℕ} (hn : 1 ≤ n) (b a : ℕ) :
    snakeOminus n b a ⟨0, hn⟩ = b :=
  snakeOminusInt_zero hn b a

/-- Trailing entry of `snakeOminus` when `2 ≤ n`. -/
@[simp, grind =]
theorem snakeOminus_last {n : ℕ} (hn2 : 2 ≤ n) (b a : ℕ) :
    snakeOminus n b a ⟨n - 1, by omega⟩ = -(a : ℤ) :=
  snakeOminusInt_last hn2 b a

/-- Agreement between `snakeOminus n b a` and `ExtendedSchur.koikeTuple` of sizes `p = 1, q = 1`. -/
theorem snakeOminus_eq_koikeTuple {n : ℕ} (hn2 : 2 ≤ n) (b a : ℕ) :
    snakeOminus n b a = koikeTuple (p := 1) (q := 1) hn2 ![a] ![b] := by
  ext r
  have hr := r.isLt
  by_cases hr0 : (r : ℕ) = 0
  · have h1 : (r : ℕ) < 1 := by omega
    rw [koikeTuple_of_lt hn2 ![a] ![b] h1]
    simp [snakeOminus_def, hr0]
  · by_cases hrl : (r : ℕ) = n - 1
    · have hsub : n - 1 ≤ (r : ℕ) := by omega
      have hn1 : n - 1 ≠ 0 := by omega
      rw [koikeTuple_of_sub_le hn2 ![a] ![b] hsub]
      simp [snakeOminus_def, hrl, hn1]
    · have h1 : 1 ≤ (r : ℕ) := by omega
      have h2 : (r : ℕ) < n - 1 := by omega
      rw [koikeTuple_of_le_of_lt hn2 ![a] ![b] h1 h2]
      simp [snakeOminus_def, hr0, hrl]

/-- When `2 ≤ n`, `b ⊖ a` is a snake (`def.ominus`). -/
theorem isSnake_snakeOminus {n : ℕ} (hn2 : 2 ≤ n) (b a : ℕ) :
    IsSnake (snakeOminus n b a) :=
  isSnake_snakeOminusInt hn2 (Int.natCast_nonneg b) (Int.natCast_nonneg a)

private lemma snakeInterlaces_single_snakeOminusInt {n : ℕ} (hn2 : 2 ≤ n) {a b k : ℤ}
    (hk0 : 0 ≤ k) (hka : k ≤ a) (hkb : k ≤ b) :
    SnakeInterlaces (fun i : Fin n ↦ if (i : ℕ) = 0 then b else 0)
      (snakeOminusInt n (b - k) (a - k)) := by
  rw [snakeInterlaces_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have := i.isLt
    dsimp only [snakeOminusInt]
    split_ifs <;> omega
  · have hi0 : (⟨(i : ℕ) + 1, hi⟩ : Fin n).val ≠ 0 := by simp
    change (if (⟨(i : ℕ) + 1, hi⟩ : Fin n).val = 0 then b else 0) ≤
      snakeOminusInt n (b - k) (a - k) i
    rw [ite_eq_right hi0]
    dsimp only [snakeOminusInt]
    split_ifs with h0 h1
    · omega
    · exfalso; have : (i : ℕ) + 1 < n := hi; omega
    · exact le_rfl

private lemma snakeSize_single {n : ℕ} (hn : 1 ≤ n) (b : ℤ) :
    snakeSize (fun i : Fin n ↦ if (i : ℕ) = 0 then b else 0) = b := by
  let i0 : Fin n := ⟨0, hn⟩
  rw [snakeSize_def, Finset.sum_eq_single i0]
  · simp [i0]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hi0]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- **Product of `h_a^-` and `h_b^+`** (`prop.ominus.h`): for `2 ≤ n` and `a, b : ℤ`,
`h_a^- * h_b^+ = ∑_{k=0}^{min a b} s̄_{(b - k) ⊖ (a - k)}`. -/
theorem hMinusLaurent_mul_hPlusLaurent {n : ℕ} (hn2 : 2 ≤ n) {R : Type*} [CommRing R]
    (a b : ℤ) :
    hMinusLaurent n R a * hPlusLaurent n R b =
      ∑ k ∈ Finset.Icc (0 : ℤ) (min a b),
        schurLaurentBar n R (snakeOminusInt n (b - k) (a - k)) := by
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨ha0, hb0⟩ := hab
    have : NeZero n := ⟨by omega⟩
    let singleB : Fin n → ℤ := fun i ↦ if (i : ℕ) = 0 then b else 0
    have hsb : IsSnake singleB := fun i j hij ↦ by
      dsimp only [singleB]
      split_ifs with hj hi
      · exact le_rfl
      · exfalso; apply hi; have := Fin.le_def.mp hij; omega
      · exact hb0
      · exact le_rfl
    have hb_eq : hPlusLaurent n R b = schurLaurentBar n R singleB := by
      have hcast : singleB = fun i : Fin n ↦ if (i : ℕ) = 0 then (b.toNat : ℤ) else 0 := by
        ext i
        dsimp only [singleB]
        rw [Int.toNat_of_nonneg hb0]
      rw [← Int.toNat_of_nonneg hb0, ← schurLaurentBar_single_nat b.toNat, hcast]
    rw [hb_eq, hMinusLaurent_mul_schurLaurentBar hsb a]
    symm
    refine Finset.sum_nbij (fun k ↦ snakeOminusInt n (b - k) (a - k))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hk
      rw [mem_pieriMinusFinset_iff_snakeSize]
      refine ⟨isSnake_snakeOminusInt hn2 (by omega) (by omega),
        snakeInterlaces_single_snakeOminusInt hn2 hk.1 (by omega) (by omega), ?_⟩
      rw [snakeSize_single (by omega), snakeSize_snakeOminusInt hn2]
      ring
    · dsimp only at heq
      have h0 := congrFun heq ⟨0, by omega⟩
      rw [snakeOminusInt_zero (by omega), snakeOminusInt_zero (by omega)] at h0
      omega
    · rw [Finset.mem_coe, mem_pieriMinusFinset_iff_snakeSize] at hμ
      obtain ⟨_, hint, hsize⟩ := hμ
      rw [snakeInterlaces_iff] at hint
      have hμ0_le : μ ⟨0, by omega⟩ ≤ b := by
        have h := hint.1 ⟨0, by omega⟩
        dsimp only [singleB] at h
        simpa using h
      have h0_le_μ0 : 0 ≤ μ ⟨0, by omega⟩ := by
        have h := hint.2 ⟨0, by omega⟩ (by dsimp only; omega)
        change (if (0 + 1 : ℕ) = 0 then b else 0) ≤ μ ⟨0, by omega⟩ at h
        simpa using h
      have hμl_le : μ ⟨n - 1, by omega⟩ ≤ 0 := by
        have h := hint.1 ⟨n - 1, by omega⟩
        change μ ⟨n - 1, by omega⟩ ≤ if n - 1 = 0 then b else 0 at h
        have hl0 : n - 1 ≠ 0 := by omega
        simpa [hl0] using h
      have hmid : ∀ i : Fin n, (i : ℕ) ≠ 0 → (i : ℕ) ≠ n - 1 → μ i = 0 := by
        intro i hi0 hil
        have h1 : μ i ≤ singleB i := hint.1 i
        have h2 : singleB ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ ≤ μ i :=
          hint.2 i (by have := i.isLt; omega)
        change (if (i : ℕ) + 1 = 0 then b else 0) ≤ μ i at h2
        dsimp only [singleB] at h1
        simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h1 h2
        omega
      let i0 : Fin n := ⟨0, by omega⟩
      let il : Fin n := ⟨n - 1, by omega⟩
      have h0l : i0 ≠ il := fun h ↦ by
        have := congrArg Fin.val h
        simp only [i0, il] at this
        omega
      have hsum_μ : snakeSize μ = μ ⟨0, by omega⟩ + μ ⟨n - 1, by omega⟩ := by
        change snakeSize μ = μ i0 + μ il
        rw [snakeSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0l.symm, Finset.mem_univ il⟩)]
        have hzero : ∑ i ∈ (Finset.univ.erase i0).erase il, μ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          exact hmid i (fun h ↦ hi.2.1 (Fin.ext h)) (fun h ↦ hi.1 (Fin.ext h))
        rw [hzero, add_zero]
      rw [snakeSize_single (by omega), hsum_μ] at hsize
      refine ⟨b - μ ⟨0, by omega⟩,
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩), ?_⟩
      dsimp only
      ext i
      by_cases hi0 : (i : ℕ) = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        dsimp only [snakeOminusInt]
        rw [ite_eq_left hi0, hieq]
        ring
      · by_cases hil : (i : ℕ) = n - 1
        · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext hil
          dsimp only [snakeOminusInt]
          rw [ite_eq_right hi0, ite_eq_left hil, hieq]
          omega
        · rw [snakeOminusInt_middle _ _ hi0 hil, hmid i hi0 hil]
  · have hmin : min a b < 0 := by
      rcases not_and_or.mp hab with h | h <;> exact min_lt_iff.mpr (by omega)
    have hemp : Finset.Icc (0 : ℤ) (min a b) = ∅ := Finset.Icc_eq_empty_of_lt hmin
    rw [hemp, Finset.sum_empty]
    rcases not_and_or.mp hab with h | h
    · rw [hMinusLaurent_of_neg (not_le.mp h), zero_mul]
    · rw [hPlusLaurent_of_neg (not_le.mp h), mul_zero]

/-- Natural-number summation form of `hMinusLaurent_mul_hPlusLaurent` (`prop.ominus.h`). -/
theorem hMinusLaurent_mul_hPlusLaurent_nat {n : ℕ} (hn2 : 2 ≤ n) {R : Type*} [CommRing R]
    (a b : ℕ) :
    hMinusLaurent n R a * hPlusLaurent n R b =
      ∑ k ∈ Finset.range (min a b + 1),
        schurLaurentBar n R (snakeOminus n (b - k) (a - k)) := by
  rw [hMinusLaurent_mul_hPlusLaurent hn2 (a : ℤ) (b : ℤ)]
  refine Finset.sum_nbij (fun k : ℤ ↦ k.toNat) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq
    omega
  · rw [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨(k : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k, by omega⟩),
      Int.toNat_natCast k⟩
  · rw [Finset.mem_Icc] at hk
    congr 1
    have hka : k.toNat ≤ a := by omega
    have hkb : k.toNat ≤ b := by omega
    rw [snakeOminus_eq_snakeOminusInt]
    congr 1 <;> omega

/-- **Determinantal hook-snake identity** (`prop.ominus.s`): for `2 ≤ n` and `a, b : ℕ`,
`s̄_{b ⊖ a} = h_a^- h_b^+ - h_{a-1}^- h_{b-1}^+`. -/
theorem schurLaurentBar_snakeOminus {n : ℕ} (hn2 : 2 ≤ n) {R : Type*} [CommRing R] (a b : ℕ) :
    schurLaurentBar n R (snakeOminus n b a) =
      hMinusLaurent n R a * hPlusLaurent n R b -
        hMinusLaurent n R ((a : ℤ) - 1) * hPlusLaurent n R ((b : ℤ) - 1) := by
  rw [schurLaurentBar_def, snakeOminus_eq_koikeTuple hn2 b a,
    schurLaurent_koikeTuple_one_one hn2 a b]

/-- The partition `α = (a + b, a^{n-2})` represented as an `n`-tuple `(a + b, a, ..., a, 0)`
(`cor.ominus.salpha`). -/
def hookRectanglePartition (n a b : ℕ) : Fin n → ℕ :=
  fun i ↦ if (i : ℕ) = 0 then a + b else if (i : ℕ) = n - 1 then 0 else a

/-- Unfolding lemma for `hookRectanglePartition`. -/
theorem hookRectanglePartition_def (n a b : ℕ) :
    hookRectanglePartition n a b =
      fun i : Fin n ↦ if (i : ℕ) = 0 then a + b else if (i : ℕ) = n - 1 then 0 else a :=
  rfl

/-- Leading part of `hookRectanglePartition` when `1 ≤ n`. -/
@[simp, grind =]
theorem hookRectanglePartition_zero {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) :
    hookRectanglePartition n a b ⟨0, hn⟩ = a + b := by
  simp [hookRectanglePartition_def]

/-- Trailing part of `hookRectanglePartition` vanishes when `2 ≤ n`. -/
@[simp, grind =]
theorem hookRectanglePartition_last {n : ℕ} (hn2 : 2 ≤ n) (a b : ℕ) :
    hookRectanglePartition n a b ⟨n - 1, by omega⟩ = 0 := by
  have hne : n - 1 ≠ 0 := by omega
  simp [hookRectanglePartition_def, hne]

/-- Swapping `(a, b)` in `hookRectanglePartition` gives `(a + b, b^{n-2})`. -/
theorem hookRectanglePartition_swap_eq (n a b : ℕ) :
    hookRectanglePartition n b a =
      fun i : Fin n ↦ if (i : ℕ) = 0 then a + b else if (i : ℕ) = n - 1 then 0 else b := by
  ext i
  dsimp only [hookRectanglePartition]
  split_ifs <;> simp [Nat.add_comm]

/-- `hookRectanglePartition n a b` is a nonnegative snake (`cor.ominus.salpha`). -/
theorem isNonnegSnake_hookRectanglePartition (n a b : ℕ) :
    IsNonnegSnake (hookRectanglePartition n a b) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [hookRectanglePartition]
  split_ifs <;> omega

/-- Shifting `b ⊖ a` by `+ a` yields `hookRectanglePartition n a b`. -/
theorem snakeAddConst_snakeOminus {n : ℕ} (a b : ℕ) :
    snakeAddConst (snakeOminus n b a) a = fun i ↦ (hookRectanglePartition n a b i : ℤ) := by
  ext i
  dsimp only [snakeAddConst_apply, snakeOminus, hookRectanglePartition]
  split_ifs <;> push_cast <;> ring

/-- **Hook-rectangle Schur formula** (`cor.ominus.salpha`): for `2 ≤ n` and `a, b : ℕ`,
`s̄_{(a + b, a^{n-2})} = x_Π^a * (h_a^- h_b^+ - h_{a-1}^- h_{b-1}^+)`. -/
theorem schurLaurentBar_hookRectanglePartition {n : ℕ} (hn2 : 2 ≤ n) {R : Type*} [CommRing R]
    (a b : ℕ) :
    schurLaurentBar n R (fun i ↦ (hookRectanglePartition n a b i : ℤ)) =
      xProdZPow n R a *
        (hMinusLaurent n R a * hPlusLaurent n R b -
          hMinusLaurent n R ((a : ℤ) - 1) * hPlusLaurent n R ((b : ℤ) - 1)) := by
  rw [← snakeAddConst_snakeOminus a b, schurLaurentBar_add_const,
    schurLaurentBar_snakeOminus hn2]

end CompositeSnakeOminus

section HookSetsAndLR

/-- The finite set `R_{μ,a,b}(γ)` (`def.Rmab`) of all snakes `ν` satisfying `μ ⇀ ν`,
`|μ| - |ν| = a`, `γ ⇀ ν`, and `|γ| - |ν| = b`. -/
noncomputable def rmabSet {n : ℕ} (μ γ : Fin n → ℤ) (a b : ℤ) : Finset (Fin n → ℤ) :=
  @Finset.filter (Fin n → ℤ)
    (fun ν ↦ IsSnake ν ∧ SnakeInterlaces γ ν ∧ snakeSize γ - snakeSize ν = b)
    (Classical.decPred _) (pieriMinusFinset μ a)

/-- Unfolding lemma for `rmabSet`. -/
theorem rmabSet_def {n : ℕ} (μ γ : Fin n → ℤ) (a b : ℤ) :
    rmabSet μ γ a b =
      @Finset.filter (Fin n → ℤ)
        (fun ν ↦ IsSnake ν ∧ SnakeInterlaces γ ν ∧ snakeSize γ - snakeSize ν = b)
        (Classical.decPred _) (pieriMinusFinset μ a) :=
  rfl

/-- Membership characterization for `rmabSet` (`def.Rmab`). -/
@[simp, grind =]
theorem mem_rmabSet_iff {n : ℕ} {μ γ ν : Fin n → ℤ} {a b : ℤ} :
    ν ∈ rmabSet μ γ a b ↔
      IsSnake ν ∧ SnakeInterlaces μ ν ∧ snakeSize μ - snakeSize ν = a ∧
        SnakeInterlaces γ ν ∧ snakeSize γ - snakeSize ν = b := by
  rw [rmabSet_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_pieriMinusFinset_iff_snakeSize]
  tauto

/-- If `γ` is not a snake, then `R_{μ,a,b}(γ) = ∅` (`lem.Rmab.0`). -/
theorem rmabSet_eq_empty_of_not_isSnake {n : ℕ} {μ γ : Fin n → ℤ} (hγ : ¬ IsSnake γ)
    (a b : ℤ) :
    rmabSet μ γ a b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  exact hγ (snakeInterlaces_imp_isSnake (mem_rmabSet_iff.mp hν).2.2.2.1).1

/-- If `γ` is not a snake, then `|R_{μ,a,b}(γ)| = 0` (`lem.Rmab.0`). -/
theorem card_rmabSet_eq_zero_of_not_isSnake {n : ℕ} {μ γ : Fin n → ℤ} (hγ : ¬ IsSnake γ)
    (a b : ℤ) :
    (rmabSet μ γ a b).card = 0 := by
  rw [rmabSet_eq_empty_of_not_isSnake hγ a b, Finset.card_empty]

/-- If `μ` is not a snake, then `R_{μ,a,b}(γ) = ∅`. -/
theorem rmabSet_eq_empty_of_not_isSnake_left {n : ℕ} {μ γ : Fin n → ℤ} (hμ : ¬ IsSnake μ)
    (a b : ℤ) :
    rmabSet μ γ a b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  exact hμ (snakeInterlaces_imp_isSnake (mem_rmabSet_iff.mp hν).2.1).1

/-- Canonical finite superset of all `γ : Fin n → ℤ` for which `rmabSet μ γ a b` is nonempty. -/
noncomputable def rmabSupport {n : ℕ} (μ : Fin n → ℤ) (a b : ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact (pieriMinusFinset μ a).biUnion fun ν ↦ pieriPlusFinset ν b

/-- Unfolding lemma for `rmabSupport`. -/
theorem rmabSupport_def {n : ℕ} (μ : Fin n → ℤ) (a b : ℤ) :
    rmabSupport μ a b =
      (pieriMinusFinset μ a).biUnion fun ν ↦ pieriPlusFinset ν b :=
  rfl

/-- Every `γ ∈ rmabSupport μ a b` is a snake. -/
theorem isSnake_of_mem_rmabSupport {n : ℕ} {μ γ : Fin n → ℤ} {a b : ℤ}
    (hγ : γ ∈ rmabSupport μ a b) : IsSnake γ := by
  classical
  rw [rmabSupport_def, Finset.mem_biUnion] at hγ
  obtain ⟨_, _, hγ'⟩ := hγ
  exact (mem_pieriPlusFinset_iff_snakeSize.mp hγ').1

/-- Any `γ` with nonempty `rmabSet μ γ a b` belongs to `rmabSupport μ a b`. -/
theorem mem_rmabSupport_of_nonempty {n : ℕ} {μ γ : Fin n → ℤ} {a b : ℤ}
    (hne : (rmabSet μ γ a b).Nonempty) : γ ∈ rmabSupport μ a b := by
  classical
  obtain ⟨ν, hν⟩ := hne
  obtain ⟨hνs, hμν, ha, hγν, hb⟩ := mem_rmabSet_iff.mp hν
  have hγ : IsSnake γ := (snakeInterlaces_imp_isSnake hγν).1
  rw [rmabSupport_def, Finset.mem_biUnion]
  exact ⟨ν, mem_pieriMinusFinset_iff_snakeSize.mpr ⟨hνs, hμν, ha⟩,
    mem_pieriPlusFinset_iff_snakeSize.mpr ⟨hγ, hγν, hb⟩⟩

/-- Outside `rmabSupport μ a b`, `rmabSet μ γ a b` is empty. -/
theorem rmabSet_eq_empty_of_notMem_rmabSupport {n : ℕ} {μ γ : Fin n → ℤ} {a b : ℤ}
    (hnot : γ ∉ rmabSupport μ a b) : rmabSet μ γ a b = ∅ := by
  by_contra hne
  exact hnot (mem_rmabSupport_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne))

/-- **Double-Pieri expansion over any containing finset of snakes** (`lem.Rmab.formula`): for any
snake `μ`, any `a, b : ℤ`, and any finite set `s` containing `{γ // IsSnake γ}` with nonempty
`rmabSet μ γ.1 a b`, `h_a^- h_b^+ s̄_μ = ∑ γ ∈ s, |R_{μ,a,b}(γ)| • s̄_γ`. -/
theorem hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar {n : ℕ} {R : Type*} [CommRing R]
    {μ : Fin n → ℤ} (hμ : IsSnake μ) (a b : ℤ)
    {s : Finset {γ : Fin n → ℤ // IsSnake γ}}
    (hs : ∀ γ ∈ rmabSupport μ a b, ∀ hγ : IsSnake γ, (⟨γ, hγ⟩ : {x // IsSnake x}) ∈ s) :
    hMinusLaurent n R a * hPlusLaurent n R b * schurLaurentBar n R μ =
      ∑ γ ∈ s, (rmabSet μ γ.1 a b).card • schurLaurentBar n R γ.1 := by
  classical
  rw [mul_comm (hMinusLaurent n R a), mul_assoc, hMinusLaurent_mul_schurLaurentBar hμ a,
    Finset.mul_sum]
  have hstep : ∀ ν ∈ pieriMinusFinset μ a,
      hPlusLaurent n R b * schurLaurentBar n R ν =
        ∑ γ ∈ s, (if γ.1 ∈ pieriPlusFinset ν b then schurLaurentBar n R γ.1 else 0) := by
    intro ν hν
    have hνs : IsSnake ν := (mem_pieriMinusFinset_iff_snakeSize.mp hν).1
    rw [hPlusLaurent_mul_schurLaurentBar hνs b,
      ← Finset.sum_filter (p := fun γ : {γ : Fin n → ℤ // IsSnake γ} ↦
        γ.1 ∈ pieriPlusFinset ν b) (s := s) (fun γ ↦ schurLaurentBar n R γ.1)]
    refine (Finset.sum_nbij (fun γ : {x : Fin n → ℤ // IsSnake x} ↦ γ.1) (fun γ hγ ↦ ?_)
      (fun γ₁ _ γ₂ _ h ↦ Subtype.ext h) (fun γ hγ ↦ ?_) (fun _ _ ↦ rfl)).symm
    · exact (Finset.mem_filter.mp hγ).2
    · have hγ_mem : γ ∈ rmabSupport μ a b := by
        rw [rmabSupport_def, Finset.mem_biUnion]
        exact ⟨ν, hν, hγ⟩
      exact ⟨⟨γ, isSnake_of_mem_rmabSupport hγ_mem⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hs γ hγ_mem _, hγ⟩), rfl⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (pieriMinusFinset μ a).filter (fun ν ↦ γ.1 ∈ pieriPlusFinset ν b) =
      rmabSet μ γ.1 a b := by
    ext ν
    simp only [Finset.mem_filter, mem_pieriMinusFinset_iff_snakeSize,
      mem_pieriPlusFinset_iff_snakeSize, mem_rmabSet_iff]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, _, h5, h6⟩ ↦ ⟨h1, h2, h3, h5, h6⟩,
      fun ⟨h1, h2, h3, h5, h6⟩ ↦ ⟨⟨h1, h2, h3⟩, γ.2, h5, h6⟩⟩
  rw [hfilt, Finset.sum_const]

/-- **Double-Pieri `finsum` formula** (`lem.Rmab.formula`): for any snake `μ` and any `a, b : ℤ`,
`h_a^- h_b^+ s̄_μ = ∑ᶠ γ : {γ // IsSnake γ}, |R_{μ,a,b}(γ)| • s̄_γ`. -/
theorem hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar_finsum {n : ℕ} {R : Type*}
    [CommRing R] {μ : Fin n → ℤ} (hμ : IsSnake μ) (a b : ℤ) :
    hMinusLaurent n R a * hPlusLaurent n R b * schurLaurentBar n R μ =
      ∑ᶠ γ : {γ : Fin n → ℤ // IsSnake γ},
        (rmabSet μ γ.1 a b).card • schurLaurentBar n R γ.1 := by
  classical
  let s : Finset {γ : Fin n → ℤ // IsSnake γ} := (rmabSupport μ a b).subtype IsSnake
  rw [hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar (s := s) hμ a b fun γ hγ hγs ↦ by
    simpa [s] using hγ]
  symm
  refine finsum_eq_sum_of_support_subset _ fun γ hγ ↦ ?_
  rw [Function.mem_support] at hγ
  have hcard0 : (rmabSet μ γ.1 a b).card ≠ 0 := fun hc ↦ hγ (by rw [hc, zero_nsmul])
  have hne : (rmabSet μ γ.1 a b).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard0)
  simpa [s] using mem_rmabSupport_of_nonempty hne

/-- The **Littlewood–Richardson coefficient** `c^λ_{α, μ}` (`eq.lrcoeff.def`), equal to the number
of `TauCeti.LRTableau` of shape `λ / α` and content `μ` when `α, μ` are nonnegative snakes and
`λ : Fin n → ℤ` is a nonnegative snake, and `0` otherwise. -/
noncomputable def lrCoeff {n : ℕ} (α μ : Fin n → ℕ) (lam : Fin n → ℤ) : ℕ := by
  classical
  exact if h : IsNonnegSnake α ∧ IsNonnegSnake μ ∧
      ∃ ν : Fin n → ℕ, IsNonnegSnake ν ∧ lam = fun i ↦ (ν i : ℤ) then
    Nat.card (TauCeti.LRTableau
      (YoungDiagram.ofRowLensFin α h.1)
      (YoungDiagram.ofRowLensFin h.2.2.choose h.2.2.choose_spec.1)
      (YoungDiagram.ofRowLensFin μ h.2.1))
  else 0

/-- Characterization of `lrCoeff α μ ν` when `α, μ, ν` are all nonnegative snakes. -/
theorem lrCoeff_eq_natCard {n : ℕ} {α μ ν : Fin n → ℕ}
    (hα : IsNonnegSnake α) (hμ : IsNonnegSnake μ) (hν : IsNonnegSnake ν) :
    lrCoeff α μ (fun i ↦ (ν i : ℤ)) =
      Nat.card (TauCeti.LRTableau
        (YoungDiagram.ofRowLensFin α hα)
        (YoungDiagram.ofRowLensFin ν hν)
        (YoungDiagram.ofRowLensFin μ hμ)) := by
  classical
  have h : IsNonnegSnake α ∧ IsNonnegSnake μ ∧
      ∃ ν' : Fin n → ℕ, IsNonnegSnake ν' ∧ (fun i ↦ (ν i : ℤ)) = fun i ↦ (ν' i : ℤ) :=
    ⟨hα, hμ, ν, hν, rfl⟩
  rw [lrCoeff, dite_eq_left h]
  have hν_eq : h.2.2.choose = ν := by
    ext i
    have hi := congrFun h.2.2.choose_spec.2 i
    omega
  have h1 : Antitone h.2.2.choose := h.2.2.choose_spec.1
  have h2 : Antitone ν := hν
  have hD_eq : YoungDiagram.ofRowLensFin h.2.2.choose h.2.2.choose_spec.1 =
      YoungDiagram.ofRowLensFin ν hν := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    change (YoungDiagram.ofRowLensFin h.2.2.choose h1).rowLen i =
      (YoungDiagram.ofRowLensFin ν h2).rowLen i
    by_cases hi : i < n
    · rw [YoungDiagram.rowLen_ofRowLensFin h.2.2.choose h1 ⟨i, hi⟩,
        YoungDiagram.rowLen_ofRowLensFin ν h2 ⟨i, hi⟩]
      exact congrFun hν_eq ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le h.2.2.choose h1 (not_lt.mp hi),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ν h2 (not_lt.mp hi)]
  exact congrArg (fun D ↦ Nat.card (TauCeti.LRTableau
    (YoungDiagram.ofRowLensFin α hα) D (YoungDiagram.ofRowLensFin μ hμ))) hD_eq

private lemma ofRowLensFin_rowLen_ofPartition {n m : ℕ} (lam : m.Partition)
    (hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ n)
    (hanti : IsNonnegSnake fun i : Fin n ↦ (YoungDiagram.ofPartition lam).rowLen i) :
    YoungDiagram.ofRowLensFin (fun i : Fin n ↦ (YoungDiagram.ofPartition lam).rowLen i) hanti =
      YoungDiagram.ofPartition lam := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < n
  · exact YoungDiagram.rowLen_ofRowLensFin _ hanti ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hanti (not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol.trans (not_lt.mp hi))]

/-- Characterization of `lrCoeff α μ` at the row-length tuple of a bounded partition. -/
theorem lrCoeff_eq_natCard_ofPartition {n m : ℕ} {α μ : Fin n → ℕ}
    (hα : IsNonnegSnake α) (hμ : IsNonnegSnake μ) (lam : m.Partition)
    (hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ n) :
    lrCoeff α μ (fun i : Fin n ↦ ((YoungDiagram.ofPartition lam).rowLen i : ℤ)) =
      Nat.card (TauCeti.LRTableau
        (YoungDiagram.ofRowLensFin α hα)
        (YoungDiagram.ofPartition lam)
        (YoungDiagram.ofRowLensFin μ hμ)) := by
  have hanti : IsNonnegSnake fun i : Fin n ↦ (YoungDiagram.ofPartition lam).rowLen i :=
    fun _ _ hij ↦ (YoungDiagram.ofPartition lam).rowLen_anti _ _ hij
  rw [lrCoeff_eq_natCard hα hμ hanti, ofRowLensFin_rowLen_ofPartition lam hcol hanti]

/-- `lrCoeff α μ lam = 0` when `lam` is not a snake. -/
theorem lrCoeff_eq_zero_of_not_isSnake {n : ℕ} (α μ : Fin n → ℕ) {lam : Fin n → ℤ}
    (hlam : ¬ IsSnake lam) :
    lrCoeff α μ lam = 0 := by
  classical
  rw [lrCoeff, dite_eq_right]
  rintro ⟨_, _, ν, hν, hlam_eq⟩
  apply hlam
  rw [hlam_eq]
  exact isSnake_natCast_iff.mpr hν

/-- `lrCoeff α μ lam = 0` when `lam` has a negative entry. -/
theorem lrCoeff_eq_zero_of_exists_neg {n : ℕ} (α μ : Fin n → ℕ) {lam : Fin n → ℤ}
    (hneg : ∃ i : Fin n, lam i < 0) :
    lrCoeff α μ lam = 0 := by
  classical
  rw [lrCoeff, dite_eq_right]
  rintro ⟨_, _, ν, _, hlam_eq⟩
  obtain ⟨i, hi⟩ := hneg
  rw [hlam_eq] at hi
  dsimp only at hi
  omega

/-- `lrCoeff α μ lam = 0` when `|lam| ≠ ∑ α + ∑ μ`. -/
theorem lrCoeff_eq_zero_of_size_ne {n : ℕ} {α μ : Fin n → ℕ}
    (hα : IsNonnegSnake α) (hμ : IsNonnegSnake μ) {lam : Fin n → ℤ}
    (hne : snakeSize lam ≠ ((∑ i : Fin n, α i : ℕ) : ℤ) + ((∑ i : Fin n, μ i : ℕ) : ℤ)) :
    lrCoeff α μ lam = 0 := by
  classical
  by_cases h : IsNonnegSnake α ∧ IsNonnegSnake μ ∧
      ∃ ν : Fin n → ℕ, IsNonnegSnake ν ∧ lam = fun i ↦ (ν i : ℤ)
  · rw [lrCoeff, dite_eq_left h]
    let ν := h.2.2.choose
    have hν : IsNonnegSnake ν := h.2.2.choose_spec.1
    have hlam_eq : lam = fun i ↦ (ν i : ℤ) := h.2.2.choose_spec.2
    have hisEmp : IsEmpty (TauCeti.LRTableau
        (YoungDiagram.ofRowLensFin α hα)
        (YoungDiagram.ofRowLensFin ν hν)
        (YoungDiagram.ofRowLensFin μ hμ)) := ⟨fun T ↦ by
      have hcard := TauCeti.LRTableau.card_eq T
      rw [YoungDiagram.card_ofRowLensFin α hα, YoungDiagram.card_ofRowLensFin ν hν,
        YoungDiagram.card_ofRowLensFin μ hμ] at hcard
      apply hne
      rw [hlam_eq, snakeSize_def, ← Nat.cast_sum]
      exact_mod_cast hcard⟩
    exact @Nat.card_of_isEmpty _ hisEmp
  · rw [lrCoeff, dite_eq_right h]

private lemma ofRowLensFin_zero (n : ℕ) :
    YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) isNonnegSnake_zero = ⊥ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have h0 : Antitone (0 : Fin n → ℕ) := isNonnegSnake_zero
  change (YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) h0).rowLen i = (⊥ : YoungDiagram).rowLen i
  by_cases hi : i < n
  · rw [YoungDiagram.rowLen_ofRowLensFin _ h0 ⟨i, hi⟩, YoungDiagram.rowLen_bot]; rfl
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ h0 (not_lt.mp hi), YoungDiagram.rowLen_bot]

/-- Base benchmark check: `lrCoeff 0 μ lam` equals `1` if `lam` is `μ` and `0` otherwise. -/
theorem lrCoeff_zero_left {n : ℕ} {μ : Fin n → ℕ} (hμ : IsNonnegSnake μ) (lam : Fin n → ℤ) :
    lrCoeff 0 μ lam = if lam = fun i ↦ (μ i : ℤ) then 1 else 0 := by
  classical
  split_ifs with heq
  · subst heq
    rw [lrCoeff_eq_natCard isNonnegSnake_zero hμ hμ, ofRowLensFin_zero,
      TauCeti.natCard_lrTableau_bot_left]
    simp only [↓reduceIte]
  · by_cases hnn : ∀ i : Fin n, 0 ≤ lam i
    · by_cases hsnake : IsSnake lam
      · obtain ⟨ν, hν, hνeq⟩ := exists_isNonnegSnake_of_isSnake hsnake hnn
        rw [hνeq, lrCoeff_eq_natCard isNonnegSnake_zero hμ hν, ofRowLensFin_zero,
          TauCeti.natCard_lrTableau_bot_left]
        refine ite_eq_right fun hdiag ↦ False.elim (heq ?_)
        rw [hνeq]
        ext i
        congr 1
        have hν' : Antitone ν := hν
        have hμ' : Antitone μ := hμ
        have hrow := congrArg (fun Y : YoungDiagram ↦ Y.rowLen i) hdiag
        change (YoungDiagram.ofRowLensFin ν hν').rowLen (i : ℕ) =
          (YoungDiagram.ofRowLensFin μ hμ').rowLen (i : ℕ) at hrow
        rwa [YoungDiagram.rowLen_ofRowLensFin ν hν' i,
          YoungDiagram.rowLen_ofRowLensFin μ hμ' i] at hrow
      · exact lrCoeff_eq_zero_of_not_isSnake 0 μ hsnake
    · push Not at hnn
      exact lrCoeff_eq_zero_of_exists_neg 0 μ hnn

private lemma schurLaurentBar_mul_schurLaurentBar_sum_superset {n : ℕ} {R : Type*} [CommRing R]
    {α μ : Fin n → ℕ} (hα : IsNonnegSnake α) (hμ : IsNonnegSnake μ)
    {s : Finset {lam : Fin n → ℤ // IsSnake lam}}
    (hs : ∀ p : ((YoungDiagram.ofRowLensFin α hα).card +
        (YoungDiagram.ofRowLensFin μ hμ).card).Partition,
        (YoungDiagram.ofPartition p).colLen 0 ≤ n →
        (⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
          isSnake_rowLen_ofPartition _ p⟩ : {lam // IsSnake lam}) ∈ s) :
    schurLaurentBar n R (fun i ↦ (α i : ℤ)) * schurLaurentBar n R (fun i ↦ (μ i : ℤ)) =
      ∑ lam ∈ s, lrCoeff α μ lam.1 • schurLaurentBar n R lam.1 := by
  classical
  let αD := YoungDiagram.ofRowLensFin α hα
  let μD := YoungDiagram.ofRowLensFin μ hμ
  rw [schurLaurentBar_mul_schurLaurentBar_nonneg hα hμ]
  have hf_inj : Set.InjOn
      (fun p : (αD.card + μD.card).Partition ↦
        (⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
          isSnake_rowLen_ofPartition _ p⟩ : {lam // IsSnake lam}))
      {p | (YoungDiagram.ofPartition p).colLen 0 ≤ n} := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact injOn_rowLen_ofPartition _ hp₁ hp₂ (congrArg Subtype.val heq)
  let t : Finset {lam : Fin n → ℤ // IsSnake lam} :=
    (Finset.univ.filter fun p : (αD.card + μD.card).Partition ↦
      (YoungDiagram.ofPartition p).colLen 0 ≤ n).image
        (fun p ↦ ⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
          isSnake_rowLen_ofPartition _ p⟩)
  have ht_sub : t ⊆ s := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hs p (Finset.mem_filter.mp hp).2
  have hsum_t :
      (∑ p ∈ Finset.univ.filter (fun p : (αD.card + μD.card).Partition ↦
          (YoungDiagram.ofPartition p).colLen 0 ≤ n),
        Nat.card (TauCeti.LRTableau αD (YoungDiagram.ofPartition p) μD) •
          schurLaurentBar n R (fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ))) =
      ∑ lam ∈ t, lrCoeff α μ lam.1 • schurLaurentBar n R lam.1 := by
    have hsum_img : ∑ lam ∈ t, lrCoeff α μ lam.1 • schurLaurentBar n R lam.1 =
        ∑ p ∈ Finset.univ.filter (fun p : (αD.card + μD.card).Partition ↦
            (YoungDiagram.ofPartition p).colLen 0 ≤ n),
          lrCoeff α μ (fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ)) •
            schurLaurentBar n R (fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ)) :=
      Finset.sum_image fun p₁ hp₁ p₂ hp₂ heq ↦
        hf_inj (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
    rw [hsum_img]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [lrCoeff_eq_natCard_ofPartition hα hμ p (Finset.mem_filter.mp hp).2]
  rw [hsum_t]
  refine Finset.sum_subset ht_sub fun lam hlam_s hlam_t ↦ ?_
  suffices hc : lrCoeff α μ lam.1 = 0 by rw [hc, zero_nsmul]
  by_cases hnn : ∀ i : Fin n, 0 ≤ lam.1 i
  · obtain ⟨ν, hν, hνeq⟩ := exists_isNonnegSnake_of_isSnake lam.2 hnn
    by_cases hcard : snakeSize lam.1 = ((∑ i : Fin n, α i : ℕ) : ℤ) + ((∑ i : Fin n, μ i : ℕ) : ℤ)
    · exfalso
      apply hlam_t
      let νD := YoungDiagram.ofRowLensFin ν hν
      have hνD_col : νD.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le ν hν
      have hνD_card : νD.card = αD.card + μD.card := by
        rw [YoungDiagram.card_ofRowLensFin ν hν, YoungDiagram.card_ofRowLensFin α hα,
          YoungDiagram.card_ofRowLensFin μ hμ]
        have hsz : snakeSize lam.1 = ((∑ i : Fin n, ν i : ℕ) : ℤ) := by
          rw [hνeq, snakeSize_def, Nat.cast_sum]
        omega
      let p := νD.toPartition hνD_card
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
        simpa [p, YoungDiagram.ofPartition_toPartition] using hνD_col⟩, Subtype.ext ?_⟩
      ext i
      dsimp only
      have hν' : Antitone ν := hν
      change ((YoungDiagram.ofPartition p).rowLen (i : ℕ) : ℤ) = lam.1 i
      rw [show p = νD.toPartition hνD_card from rfl, YoungDiagram.ofPartition_toPartition]
      change ((YoungDiagram.ofRowLensFin ν hν').rowLen (i : ℕ) : ℤ) = lam.1 i
      rw [YoungDiagram.rowLen_ofRowLensFin ν hν' i, hνeq]
    · exact lrCoeff_eq_zero_of_size_ne hα hμ hcard
  · push Not at hnn
    exact lrCoeff_eq_zero_of_exists_neg α μ hnn

/-- **Littlewood–Richardson expansion** (`eq.lrcoeff.def`): for `α, μ ∈ Par[n]`,
`s̄_α * s̄_μ = ∑ᶠ λ : {λ // IsSnake λ}, c^λ_{α, μ} • s̄_λ`. -/
theorem schurLaurentBar_mul_schurLaurentBar_eq_sum_lrCoeff {n : ℕ} {R : Type*} [CommRing R]
    {α μ : Fin n → ℕ} (hα : IsNonnegSnake α) (hμ : IsNonnegSnake μ) :
    schurLaurentBar n R (fun i ↦ (α i : ℤ)) * schurLaurentBar n R (fun i ↦ (μ i : ℤ)) =
      ∑ᶠ lam : {lam : Fin n → ℤ // IsSnake lam},
        lrCoeff α μ lam.1 • schurLaurentBar n R lam.1 := by
  classical
  let s : Finset {lam : Fin n → ℤ // IsSnake lam} :=
    (Finset.univ.filter fun p : ((YoungDiagram.ofRowLensFin α hα).card +
        (YoungDiagram.ofRowLensFin μ hμ).card).Partition ↦
        (YoungDiagram.ofPartition p).colLen 0 ≤ n).image
      fun p ↦ ⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
        isSnake_rowLen_ofPartition _ p⟩
  rw [schurLaurentBar_mul_schurLaurentBar_sum_superset (s := s) hα hμ fun p hp ↦
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩]
  symm
  refine finsum_eq_sum_of_support_subset _ fun lam hlam ↦ ?_
  rw [Function.mem_support] at hlam
  have hne0 : lrCoeff α μ lam.1 ≠ 0 := fun h ↦ hlam (by rw [h, zero_nsmul])
  have hnn : ∀ i : Fin n, 0 ≤ lam.1 i := fun i ↦ by
    by_contra hlt
    exact hne0 (lrCoeff_eq_zero_of_exists_neg α μ ⟨i, not_le.mp hlt⟩)
  obtain ⟨ν, hν, hνeq⟩ := exists_isNonnegSnake_of_isSnake lam.2 hnn
  have hcard_eq : snakeSize lam.1 =
      ((∑ i : Fin n, α i : ℕ) : ℤ) + ((∑ i : Fin n, μ i : ℕ) : ℤ) := by
    by_contra hc
    exact hne0 (lrCoeff_eq_zero_of_size_ne hα hμ hc)
  let νD := YoungDiagram.ofRowLensFin ν hν
  have hνD_col : νD.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le ν hν
  have hνD_card : νD.card = (YoungDiagram.ofRowLensFin α hα).card +
      (YoungDiagram.ofRowLensFin μ hμ).card := by
    rw [YoungDiagram.card_ofRowLensFin ν hν, YoungDiagram.card_ofRowLensFin α hα,
      YoungDiagram.card_ofRowLensFin μ hμ]
    have hsz : snakeSize lam.1 = ((∑ i : Fin n, ν i : ℕ) : ℤ) := by
      rw [hνeq, snakeSize_def, Nat.cast_sum]
    omega
  refine Finset.mem_image.mpr ⟨νD.toPartition hνD_card,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [YoungDiagram.ofPartition_toPartition] using hνD_col⟩, Subtype.ext ?_⟩
  ext i
  dsimp only
  have hν' : Antitone ν := hν
  change ((YoungDiagram.ofPartition (νD.toPartition hνD_card)).rowLen (i : ℕ) : ℤ) = lam.1 i
  rw [YoungDiagram.ofPartition_toPartition]
  change ((YoungDiagram.ofRowLensFin ν hν').rowLen (i : ℕ) : ℤ) = lam.1 i
  rw [YoungDiagram.rowLen_ofRowLensFin ν hν' i, hνeq]

/-- **Main formula for hook-rectangle LR coefficients** (`cor.Rmab.lr`): for `2 ≤ n`, `μ ∈ Par[n]`,
`a, b : ℕ`, and `λ : Fin n → ℤ`,
`c^λ_{(a + b, a^{n-2}), μ} = |R_{μ,a,b}(λ - a)| - |R_{μ,a-1,b-1}(λ - a)|`. -/
theorem lrCoeff_hookRectanglePartition_eq {n : ℕ} (hn2 : 2 ≤ n)
    {μ : Fin n → ℕ} (hμ : IsNonnegSnake μ) (a b : ℕ) (lam : Fin n → ℤ) :
    (lrCoeff (hookRectanglePartition n a b) μ lam : ℤ) =
      ((rmabSet (fun i ↦ (μ i : ℤ)) (snakeSubConst lam a) a b).card : ℤ) -
        ((rmabSet (fun i ↦ (μ i : ℤ)) (snakeSubConst lam a)
          ((a : ℤ) - 1) ((b : ℤ) - 1)).card : ℤ) := by
  classical
  by_cases hlam : IsSnake lam
  · let α := hookRectanglePartition n a b
    have hα : IsNonnegSnake α := isNonnegSnake_hookRectanglePartition n a b
    let μZ : Fin n → ℤ := fun i ↦ (μ i : ℤ)
    have hμZ : IsSnake μZ := isSnake_natCast_iff.mpr hμ
    let sLR : Finset {s : Fin n → ℤ // IsSnake s} :=
      (Finset.univ.filter fun p : ((YoungDiagram.ofRowLensFin α hα).card +
          (YoungDiagram.ofRowLensFin μ hμ).card).Partition ↦
          (YoungDiagram.ofPartition p).colLen 0 ≤ n).image
        fun p ↦ ⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
          isSnake_rowLen_ofPartition _ p⟩
    let s1 : Finset {s : Fin n → ℤ // IsSnake s} :=
      ((rmabSupport μZ a b).subtype IsSnake).image
        fun γ ↦ ⟨snakeAddConst γ.1 a, γ.2.add_const a⟩
    let s2 : Finset {s : Fin n → ℤ // IsSnake s} :=
      ((rmabSupport μZ ((a : ℤ) - 1) ((b : ℤ) - 1)).subtype IsSnake).image
        fun γ ↦ ⟨snakeAddConst γ.1 a, γ.2.add_const a⟩
    let S : Finset {s : Fin n → ℤ // IsSnake s} := insert ⟨lam, hlam⟩ (sLR ∪ s1 ∪ s2)
    have hS_LR : ∀ p : ((YoungDiagram.ofRowLensFin α hα).card +
        (YoungDiagram.ofRowLensFin μ hμ).card).Partition,
        (YoungDiagram.ofPartition p).colLen 0 ≤ n →
        (⟨fun i : Fin n ↦ ((YoungDiagram.ofPartition p).rowLen i : ℤ),
          isSnake_rowLen_ofPartition _ p⟩ : {s // IsSnake s}) ∈ S := fun p hp ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)))
    have hLHS : schurLaurentBar n ℤ (fun i ↦ (α i : ℤ)) * schurLaurentBar n ℤ μZ =
        ∑ s ∈ S, (lrCoeff α μ s.1 : ℤ) • schurLaurentBar n ℤ s.1 := by
      rw [schurLaurentBar_mul_schurLaurentBar_sum_superset (s := S) hα hμ hS_LR]
      exact Finset.sum_congr rfl fun s _ ↦ (natCast_zsmul _ _).symm
    have hExpand : ∀ u v : ℤ,
        (∀ γ ∈ rmabSupport μZ u v, ∀ hγ : IsSnake γ,
          (⟨snakeAddConst γ a, hγ.add_const a⟩ : {x // IsSnake x}) ∈ S) →
        xProdZPow n ℤ a *
          (hMinusLaurent n ℤ u * hPlusLaurent n ℤ v * schurLaurentBar n ℤ μZ) =
          ∑ s ∈ S, ((rmabSet μZ (snakeSubConst s.1 a) u v).card : ℤ) •
            schurLaurentBar n ℤ s.1 := by
      intro u v hs_mem
      let Ssub : Finset {γ : Fin n → ℤ // IsSnake γ} :=
        S.image fun s ↦ ⟨snakeSubConst s.1 a, s.2.sub_const a⟩
      have hSsub_cov : ∀ γ ∈ rmabSupport μZ u v, ∀ hγ : IsSnake γ,
          (⟨γ, hγ⟩ : {x // IsSnake x}) ∈ Ssub := by
        intro γ hγ hγs
        refine Finset.mem_image.mpr ⟨⟨snakeAddConst γ a, hγs.add_const a⟩, hs_mem γ hγ hγs, ?_⟩
        ext i
        simp
      rw [hMinusLaurent_mul_hPlusLaurent_mul_schurLaurentBar (s := Ssub) hμZ u v hSsub_cov,
        Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun γ ↦ ⟨snakeAddConst γ.1 a, γ.2.add_const a⟩)
        (fun s ↦ ⟨snakeSubConst s.1 a, s.2.sub_const a⟩)
        (fun γ hγ ↦ ?_) (fun s hs ↦ Finset.mem_image.mpr ⟨s, hs, rfl⟩)
        (fun γ _ ↦ Subtype.ext (snakeSubConst_snakeAddConst γ.1 a))
        (fun s _ ↦ Subtype.ext (snakeAddConst_snakeSubConst s.1 a))
        (fun γ _ ↦ ?_)
      · obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hγ
        have hsub : s = ⟨snakeAddConst γ.1 a, γ.2.add_const a⟩ := by
          rw [← Subtype.ext (congrArg Subtype.val hs_eq)]
          exact Subtype.ext (snakeAddConst_snakeSubConst s.1 a).symm
        rwa [← hsub]
      · rw [mul_smul_comm, schurLaurentBar_add_const, natCast_zsmul,
          snakeSubConst_snakeAddConst]
    have hS1 : ∀ γ ∈ rmabSupport μZ a b, ∀ hγ : IsSnake γ,
        (⟨snakeAddConst γ a, hγ.add_const a⟩ : {x // IsSnake x}) ∈ S := fun γ hγ hγs ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨γ, hγs⟩, by simpa using hγ, rfl⟩)))
    have hS2 : ∀ γ ∈ rmabSupport μZ ((a : ℤ) - 1) ((b : ℤ) - 1), ∀ hγ : IsSnake γ,
        (⟨snakeAddConst γ a, hγ.add_const a⟩ : {x // IsSnake x}) ∈ S := fun γ hγ hγs ↦
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨γ, hγs⟩, by simpa using hγ, rfl⟩))
    have hRHS : schurLaurentBar n ℤ (fun i ↦ (α i : ℤ)) * schurLaurentBar n ℤ μZ =
        ∑ s ∈ S,
          (((rmabSet μZ (snakeSubConst s.1 a) a b).card : ℤ) -
            ((rmabSet μZ (snakeSubConst s.1 a) ((a : ℤ) - 1) ((b : ℤ) - 1)).card : ℤ)) •
            schurLaurentBar n ℤ s.1 := by
      have hE1 := hExpand a b hS1
      have hE2 := hExpand ((a : ℤ) - 1) ((b : ℤ) - 1) hS2
      rw [← mul_assoc] at hE1 hE2
      rw [schurLaurentBar_hookRectanglePartition hn2 a b, mul_sub, sub_mul, hE1, hE2,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ (sub_smul _ _ _).symm
    have hZero : ∑ s ∈ S,
        ((lrCoeff α μ s.1 : ℤ) -
          (((rmabSet μZ (snakeSubConst s.1 a) a b).card : ℤ) -
            ((rmabSet μZ (snakeSubConst s.1 a) ((a : ℤ) - 1) ((b : ℤ) - 1)).card : ℤ))) •
          schurLaurentBar n ℤ s.1 = 0 := by
      rw [Finset.sum_congr rfl (fun s _ ↦ sub_smul _ _ _), Finset.sum_sub_distrib,
        ← hLHS, ← hRHS, sub_self]
    have hCoeff := (linearIndependent_iff'.mp (linearIndependent_schurLaurentBar (n := n) (R := ℤ)))
      S _ hZero ⟨lam, hlam⟩ (Finset.mem_insert_self _ _)
    exact sub_eq_zero.mp hCoeff
  · have hsub : ¬ IsSnake (snakeSubConst lam a) := fun h ↦
      hlam (by simpa [snakeAddConst_snakeSubConst] using h.add_const a)
    rw [lrCoeff_eq_zero_of_not_isSnake _ _ hlam, card_rmabSet_eq_zero_of_not_isSnake hsub,
      card_rmabSet_eq_zero_of_not_isSnake hsub]
    rfl

end HookSetsAndLR

section KoikeAside

/-- Every composite tuple `ExtendedSchur.koikeTuple hpq a b` of partitions `a` and `b` is a snake
(`prop.jt`). -/
theorem isSnake_koikeTuple {n p q : ℕ} (hpq : p + q ≤ n)
    {a : Fin p → ℕ} {b : Fin q → ℕ} (ha : Antitone a) (hb : Antitone b) :
    IsSnake (koikeTuple hpq a b) :=
  antitone_koikeTuple hb ha

/-- **Koike's composite Jacobi–Trudi identity** (`prop.jt`): for any `p, q : ℕ` with `p + q ≤ n`
and any tuples `a : Fin p → ℕ`, `b : Fin q → ℕ`,
`s̄_{b ⊖ a} = (koikeMatrix n R a b).det`. -/
theorem schurLaurentBar_koikeTuple {n : ℕ} {R : Type*} [CommRing R] {p q : ℕ}
    (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    schurLaurentBar n R (koikeTuple hpq a b) = (koikeMatrix n R a b).det :=
  schurLaurent_koikeTuple hpq a b

/-- **Contragredient identity for elementary symmetric functions** (Remark in §5.1):
`e_k(x_1⁻¹, ..., x_n⁻¹) = x_Π⁻¹ * e_{n - k}(x_1, ..., x_n)` for all `k : ℤ`. -/
theorem invertLaurent_esymmLaurent_eq_xProdZPow {n : ℕ} {R : Type*} [CommRing R] (k : ℤ) :
    TauCeti.invertLaurent (TauCeti.esymmLaurent n R k) =
      xProdZPow n R (-1) * TauCeti.esymmLaurent n R ((n : ℤ) - k) := by
  rw [invertLaurent_esymmLaurent, xProdZPow_def]

end KoikeAside

section Witnesses

private theorem isNonnegSnake_fin3_100 : IsNonnegSnake (![1, 0, 0] : Fin 3 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Non-vacuity witness: for `n = 3`, `a = 1`, `b = 2`, `μ = ![1, 0, 0]`, and `lam = ![3, 2, 0]`,
`schurLaurentBar 3 R (snakeOminus 3 2 1) ≠ 0`, `schurLaurentBar_hookRectanglePartition` holds,
and `lrCoeff (hookRectanglePartition 3 1 2) ![1, 0, 0] ![3, 2, 0] = 1` via
`lrCoeff_hookRectanglePartition_eq`. -/
theorem exists_hookSets_witness {R : Type*} [CommRing R] [Nontrivial R] :
    schurLaurentBar 3 R (snakeOminus 3 2 1) ≠ 0 ∧
      schurLaurentBar 3 R (fun i ↦ (hookRectanglePartition 3 1 2 i : ℤ)) =
        xProdZPow 3 R 1 * (hMinusLaurent 3 R 1 * hPlusLaurent 3 R 2 -
          hMinusLaurent 3 R 0 * hPlusLaurent 3 R 1) ∧
      lrCoeff (hookRectanglePartition 3 1 2) ![1, 0, 0] ![3, 2, 0] = 1 := by
  have hne : schurLaurentBar 3 R (snakeOminus 3 2 1) ≠ 0 :=
    (linearIndependent_schurLaurentBar (n := 3) (R := R)).ne_zero
      ⟨snakeOminus 3 2 1, isSnake_snakeOminus (by decide) 2 1⟩
  have hsub : snakeSubConst (![3, 2, 0] : Fin 3 → ℤ) 1 = ![2, 1, -1] := by
    ext i
    fin_cases i <;> decide
  have hr1 : rmabSet (fun i : Fin 3 ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ℤ))
      ![2, 1, -1] 1 2 = {![1, 0, -1]} := by
    ext ν
    rw [Finset.mem_singleton, mem_rmabSet_iff]
    constructor
    · rintro ⟨_, hμν, ha, hγν, _⟩
      rw [snakeInterlaces_iff] at hμν hγν
      have hμ0 : ν 0 ≤ 1 := by simpa using hμν.1 0
      have hμ1 : ν 1 ≤ 0 := by simpa using hμν.1 1
      have hμ3 : (0 : ℤ) ≤ ν 0 := by simpa using hμν.2 0 (by decide)
      have hμ4 : (0 : ℤ) ≤ ν 1 := by simpa using hμν.2 1 (by decide)
      have hγ3 : (1 : ℤ) ≤ ν 0 := by simpa using hγν.2 0 (by decide)
      have hsum_mu : snakeSize (fun i : Fin 3 ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ℤ)) = 1 := by decide
      have hsum_nu : snakeSize ν = ν 0 + ν 1 + ν 2 := by
        rw [snakeSize_def, Fin.sum_univ_three]
      rw [hsum_mu, hsum_nu] at ha
      ext i
      fin_cases i <;> dsimp <;> omega
    · rintro rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · rw [snakeInterlaces_iff]
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i <;> decide
        · fin_cases i
          · simp
          · simp
          · exact absurd hi (by decide)
      · decide
      · rw [snakeInterlaces_iff]
        refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i <;> decide
        · fin_cases i
          · simp
          · simp
          · exact absurd hi (by decide)
      · decide
  have hr2 : rmabSet (fun i : Fin 3 ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ℤ))
      ![2, 1, -1] 0 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨_, hμν, ha, hγν, _⟩ := mem_rmabSet_iff.mp hν
    rw [snakeInterlaces_iff] at hμν hγν
    have hμ0 : ν 0 ≤ 1 := by simpa using hμν.1 0
    have hμ1 : ν 1 ≤ 0 := by simpa using hμν.1 1
    have hγ2 : ν 2 ≤ -1 := by simpa using hγν.1 2
    have hsum_mu : snakeSize (fun i : Fin 3 ↦ ((![1, 0, 0] : Fin 3 → ℕ) i : ℤ)) = 1 := by decide
    have hsum_nu : snakeSize ν = ν 0 + ν 1 + ν 2 := by
      rw [snakeSize_def, Fin.sum_univ_three]
    rw [hsum_mu, hsum_nu] at ha
    omega
  have hlr : (lrCoeff (hookRectanglePartition 3 1 2) ![1, 0, 0] ![3, 2, 0] : ℤ) = 1 := by
    rw [lrCoeff_hookRectanglePartition_eq (by decide) isNonnegSnake_fin3_100 1 2 ![3, 2, 0]]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℤ) - 1 = 1 from rfl, show (1 : ℤ) - 1 = 0 from rfl, hsub, hr1, hr2]
    norm_num
  refine ⟨hne, ?_, by omega⟩
  simpa using schurLaurentBar_hookRectanglePartition (n := 3) (R := R) (by decide) 1 2

/-- Hypothesis-sharpness witness: `2 ≤ n` cannot be dropped in
`schurLaurentBar_hookRectanglePartition` or `lrCoeff_hookRectanglePartition_eq`; at `n = 1`,
`a = 1`, `b = 1`, `μ = ![0]`, and `lam = ![2]`, both equalities fail over any nontrivial
commutative ring `R`. -/
theorem exists_hookSets_n2_sharpness_witness {R : Type*} [CommRing R] [Nontrivial R] :
    schurLaurentBar 1 R (fun i ↦ (hookRectanglePartition 1 1 1 i : ℤ)) ≠
      xProdZPow 1 R 1 * (hMinusLaurent 1 R 1 * hPlusLaurent 1 R 1 -
        hMinusLaurent 1 R 0 * hPlusLaurent 1 R 0) ∧
      (lrCoeff (hookRectanglePartition 1 1 1) ![0] ![2] : ℤ) ≠
        ((rmabSet (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ))
            (snakeSubConst ![2] 1) 1 1).card : ℤ) -
          ((rmabSet (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ))
            (snakeSubConst ![2] 1) 0 0).card : ℤ) := by
  have hL : schurLaurentBar 1 R (fun i ↦ (hookRectanglePartition 1 1 1 i : ℤ)) ≠ 0 := by
    have hanti : IsSnake (fun i : Fin 1 ↦ (hookRectanglePartition 1 1 1 i : ℤ)) :=
      isSnake_natCast_iff.mpr (isNonnegSnake_hookRectanglePartition 1 1 1)
    exact (linearIndependent_schurLaurentBar (n := 1) (R := R)).ne_zero ⟨_, hanti⟩
  have hplus1 : hPlusLaurent 1 R 1 = TauCeti.laurentVar (R := R) (0 : Fin 1) 1 := by
    rw [hPlusLaurent_of_nonneg (by decide), TauCeti.hsymmLaurent_def,
      show (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} from rfl, TauCeti.hsymmFinset_singleton]
  have hminus1 : hMinusLaurent 1 R 1 = TauCeti.laurentVar (R := R) (0 : Fin 1) (-1) := by
    rw [hMinusLaurent_def, hplus1, TauCeti.invertLaurent_laurentVar]
  have hR : xProdZPow 1 R 1 * (hMinusLaurent 1 R 1 * hPlusLaurent 1 R 1 -
      hMinusLaurent 1 R 0 * hPlusLaurent 1 R 0) = 0 := by
    rw [hminus1, hplus1, hMinusLaurent_zero, hPlusLaurent_zero,
      TauCeti.laurentVar_neg_mul_self, mul_one, sub_self, mul_zero]
  have hα_anti : IsNonnegSnake (hookRectanglePartition 1 1 1) :=
    isNonnegSnake_hookRectanglePartition 1 1 1
  have hμ_anti : IsNonnegSnake (![0] : Fin 1 → ℕ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have h2_anti : IsNonnegSnake (![2] : Fin 1 → ℕ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have hα_anti' : Antitone (hookRectanglePartition 1 1 1) := hα_anti
  have hμ_anti' : Antitone (![0] : Fin 1 → ℕ) := hμ_anti
  have h2_anti' : Antitone (![2] : Fin 1 → ℕ) := h2_anti
  have hbot : YoungDiagram.ofRowLensFin (![0] : Fin 1 → ℕ) hμ_anti = ⊥ := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    change (YoungDiagram.ofRowLensFin (![0] : Fin 1 → ℕ) hμ_anti').rowLen i =
      (⊥ : YoungDiagram).rowLen i
    by_cases hi : i < 1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ hμ_anti' ⟨i, hi⟩, YoungDiagram.rowLen_bot]
      obtain rfl : i = 0 := by omega
      rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hμ_anti' (not_lt.mp hi),
        YoungDiagram.rowLen_bot]
  have hdiag : YoungDiagram.ofRowLensFin (![2] : Fin 1 → ℕ) h2_anti =
      YoungDiagram.ofRowLensFin (hookRectanglePartition 1 1 1) hα_anti := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    change (YoungDiagram.ofRowLensFin (![2] : Fin 1 → ℕ) h2_anti').rowLen i =
      (YoungDiagram.ofRowLensFin (hookRectanglePartition 1 1 1) hα_anti').rowLen i
    by_cases hi : i < 1
    · rw [YoungDiagram.rowLen_ofRowLensFin _ h2_anti' ⟨i, hi⟩,
        YoungDiagram.rowLen_ofRowLensFin _ hα_anti' ⟨i, hi⟩]
      obtain rfl : i = 0 := by omega
      rfl
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ h2_anti' (not_lt.mp hi),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hα_anti' (not_lt.mp hi)]
  have hlr : lrCoeff (hookRectanglePartition 1 1 1) ![0] ![2] = 1 := by
    have hcast : (![2] : Fin 1 → ℤ) = fun i ↦ ((![2] : Fin 1 → ℕ) i : ℤ) := by
      ext i; fin_cases i; rfl
    rw [hcast, lrCoeff_eq_natCard hα_anti hμ_anti h2_anti, hbot,
      TauCeti.natCard_lrTableau_bot_right, ite_eq_left hdiag]
  have hsub : snakeSubConst (![2] : Fin 1 → ℤ) 1 = ![1] := by
    ext i; fin_cases i; decide
  have hr1 : rmabSet (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) ![1] 1 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨_, _, h1, _, h2⟩ := mem_rmabSet_iff.mp hν
    simp only [snakeSize_def, Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_zero] at h1 h2
    omega
  have hr0 : rmabSet (fun i : Fin 1 ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) ![1] 0 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨_, _, h1, _, h2⟩ := mem_rmabSet_iff.mp hν
    simp only [snakeSize_def, Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_zero] at h1 h2
    omega
  refine ⟨by rw [hR]; exact hL, ?_⟩
  rw [hlr, hsub, hr1, hr0]
  norm_num

end Witnesses

end Papers.arxiv_2008_06128.PelletierRessayre
