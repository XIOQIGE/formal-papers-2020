module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Barth, Dorothea Wagner, "Zipping
   Segment Trees", arXiv:2004.03206, https://arxiv.org/abs/2004.03206, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2020.25. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2004_03206.CanonicalZipTree
public import Papers.arxiv_2004_03206.RangeAnnotate
public import Papers.arxiv_2004_03206.Unzip
public import Papers.arxiv_2004_03206.Zip

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Expected Complexity of Zipping Segment Trees

This module formalizes Sections 3, 3.3, and 3.4 of Barth & Wagner (`main.tex:569-576`,
`812-875`) unconditionally under standard Lean axioms, without external probability axioms:

* **Geometric rank distribution** (`geomHalfPMF`, `geomHalf_mean`): rank `k` has probability
  `(1/2)^(k + 1)` with exact mean `1` (`main.tex:570-574`, `850-852`).
* **Bit-position rank generation** (`firstSetBit`, `card_firstSetBit_eq`, `firstSetBit_prob`):
  the position of the first `1`-bit in a uniformly random `w`-bit word matches `(1/2)^(k + 1)`
  for every `k < w` (`main.tex:854-856`).
* **Expected search-path depth** (`expectedDepth_le_log`): under i.i.d. geometric(`1/2`) ranks,
  every key has expected depth `≤ 3 * ln n` (`main.tex:574-575`, `826-827`).
* **Expected spine lengths & rebalancing cost** (`expectedLeftSpineLen_le_one`,
  `expectedRightSpineLen_le_one`, `expectedZipPathLen_le_two`,
  `expected_dynamic_zipUnionCopyCalls_le`, `expected_dynamic_insertUnzipUnionCopyCalls_le`):
  both zipped/unzipped spines have expected length `≤ 1`, so `zipPathLenAt` has expectation `≤ 2`,
  Algorithm 2 makes `≤ 10` expected union-copy calls, and Algorithm 1 makes `≤ 11` expected
  union-copy calls (`main.tex:814-823`).
* **Expected segment annotation cost** (`expected_dynamic_annotateRangeCalls_le`):
  `annotateRangeAlg` makes `≤ 6 * ln n + 2` expected `unionSets` calls (`main.tex:825-828`).
-/

public section

namespace Papers.arxiv_2004_03206

open ZipSegTree ENNReal

/-! ### Geometric Rank Distribution (`main.tex:570-574`, `850-852`) -/

section GeometricDistribution

/-- Probability mass of rank `k` under the geometric distribution with parameter `1/2`
(`P(rank = k) = (1/2)^(k + 1)`, `main.tex:573`). -/
@[expose] noncomputable def geomHalfWeight (k : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (k + 1)

/-- The geometric(`1/2`) weights sum to `1`. -/
theorem tsum_geomHalfWeight : (∑' k : ℕ, geomHalfWeight k) = 1 := by
  simp only [geomHalfWeight, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The geometric(`1/2`) rank distribution as a Mathlib `PMF ℕ` (`main.tex:573`). -/
@[expose] noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨geomHalfWeight, CompleteLattice.summable.hasSum_iff.mpr tsum_geomHalfWeight⟩

/-- Value of `geomHalfPMF` at `k`. -/
theorem geomHalfPMF_apply (k : ℕ) : geomHalfPMF k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := rfl

/-- Splitting an `ℝ≥0∞` series over `ℕ` at index `m`. -/
private theorem tsum_nat_split (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑ k ∈ Finset.range m, f k) + ∑' j : ℕ, f (j + m) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => le_iSup_of_le (m + N) ?_
    rw [Finset.sum_range_add]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]))
  · refine iSup_le fun N => le_iSup_of_le N ?_
    calc ∑ k ∈ Finset.range N, f k
        ≤ ∑ k ∈ Finset.range (m + N), f k :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N m))
      _ = (∑ k ∈ Finset.range m, f k) + ∑ j ∈ Finset.range N, f (j + m) := by
            rw [Finset.sum_range_add]
            exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm])

/-- Exact upper tail probability `P(rank ≥ m) = (1/2)^m`. -/
theorem geomHalf_tail (m : ℕ) :
    (∑' k : ℕ, if m ≤ k then geomHalfWeight k else 0) = (2⁻¹ : ℝ≥0∞) ^ m := by
  rw [← tsum_nat_split (fun k : ℕ => if m ≤ k then geomHalfWeight k else 0) m]
  have hfin : (∑ k ∈ Finset.range m, if m ≤ k then geomHalfWeight k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hlt : k < m := Finset.mem_range.mp hk
      simp [not_le.mpr hlt]
  rw [hfin, zero_add]
  have hshift :
      (fun j : ℕ => if m ≤ j + m then geomHalfWeight (j + m) else 0) =
      (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ m * geomHalfWeight j) := by
    funext j
    have hle : m ≤ j + m := Nat.le_add_left m j
    simp only [hle, ↓reduceIte, geomHalfWeight]
    rw [show j + m + 1 = m + (j + 1) by omega, pow_add]
  rw [hshift, ENNReal.tsum_mul_left, tsum_geomHalfWeight, mul_one]

/-- Exact strict lower tail probability `P(rank < m) = 1 - (1/2)^m`. -/
theorem geomHalf_lt_prob (m : ℕ) :
    (∑' k : ℕ, if k < m then geomHalfWeight k else 0) = 1 - (2⁻¹ : ℝ≥0∞) ^ m := by
  have hsplit :
      (∑' k : ℕ, if k < m then geomHalfWeight k else 0) +
      (∑' k : ℕ, if m ≤ k then geomHalfWeight k else 0) = 1 := by
    rw [← tsum_add]
    have hfun :
        (fun k : ℕ =>
          (if k < m then geomHalfWeight k else 0) +
          (if m ≤ k then geomHalfWeight k else 0)) = geomHalfWeight := by
      funext k
      by_cases h : k < m
      · have hnot : ¬ m ≤ k := not_le.mpr h
        simp [h, hnot]
      · have hge : m ≤ k := le_of_not_gt h
        simp [h, hge]
    rw [hfun, tsum_geomHalfWeight]
  rw [geomHalf_tail m] at hsplit
  have hne : (2⁻¹ : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  exact ENNReal.eq_sub_of_add_eq hne hsplit

/-- Exact non-strict lower tail probability `P(rank ≤ m) = 1 - (1/2)^(m + 1)`. -/
theorem geomHalf_le_prob (m : ℕ) :
    (∑' k : ℕ, if k ≤ m then geomHalfWeight k else 0) = 1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
  have hfun :
      (fun k : ℕ => if k ≤ m then geomHalfWeight k else 0) =
      (fun k : ℕ => if k < m + 1 then geomHalfWeight k else 0) := by
    funext k; simp
  rw [hfun, geomHalf_lt_prob (m + 1)]

/-- **Mean of the geometric rank distribution (`main.tex:573-574`, `850-851`)**:
`E[rank] = ∑' k, k * (1/2)^(k + 1) = 1`. -/
theorem geomHalf_mean : (∑' k : ℕ, (k : ℝ≥0∞) * geomHalfWeight k) = 1 := by
  have hrew : ∀ k : ℕ,
      (k : ℝ≥0∞) * geomHalfWeight k =
      ∑' m : ℕ, if m + 1 ≤ k then geomHalfWeight k else 0 := by
    intro k
    rw [← tsum_nat_split (fun m : ℕ => if m + 1 ≤ k then geomHalfWeight k else 0) k]
    have htail : (∑' j : ℕ, if j + k + 1 ≤ k then geomHalfWeight k else 0) = 0 := by
      simp [show ∀ j : ℕ, ¬ (j + k + 1 ≤ k) by intro j; omega]
    rw [htail, add_zero]
    have hfin :
        (∑ m ∈ Finset.range k, if m + 1 ≤ k then geomHalfWeight k else 0) =
        ∑ _m ∈ Finset.range k, geomHalfWeight k := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hlt : m < k := Finset.mem_range.mp hm
      simp [show m + 1 ≤ k by omega]
    rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hrew]
  rw [tsum_comm]
  have hinner : ∀ m : ℕ,
      (∑' k : ℕ, if m + 1 ≤ k then geomHalfWeight k else 0) = geomHalfWeight m := fun m => by
    rw [geomHalf_tail (m + 1), geomHalfWeight]
  simp_rw [hinner]
  exact tsum_geomHalfWeight

end GeometricDistribution

/-! ### Bit-Position Rank Generation (`main.tex:854-856`) -/

section BitRankGeneration

/-- Zero-indexed position of the least significant `1`-bit of `x` within a `w`-bit word
(returns `w` if the low `w` bits of `x` are all `0`, `main.tex:854-856`). -/
@[expose] def firstSetBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, x => if x % 2 = 1 then 0 else 1 + firstSetBit w (x / 2)

/-- For `k < w`, `firstSetBit w x = k` iff `x % 2^(k + 1) = 2^k`. -/
theorem firstSetBit_eq_iff {w k x : ℕ} (hk : k < w) :
    firstSetBit w x = k ↔ x % 2 ^ (k + 1) = 2 ^ k := by
  induction w generalizing k x with
  | zero => omega
  | succ w ih =>
    cases k with
    | zero =>
      simp only [firstSetBit, pow_zero]
      by_cases hodd : x % 2 = 1
      · simp [hodd]
      · simp [hodd]
    | succ k =>
      have hkw : k < w := by omega
      simp only [firstSetBit]
      by_cases hodd : x % 2 = 1
      · simp only [hodd, ↓reduceIte]
        constructor
        · omega
        · intro hmod
          have h2 : (x % 2 ^ (k + 2)) % 2 = 2 ^ (k + 1) % 2 := congrArg (· % 2) hmod
          have hdvd : 2 ∣ 2 ^ (k + 2) := dvd_pow_self 2 (by omega)
          rw [Nat.mod_mod_of_dvd x hdvd] at h2
          have heven : 2 ^ (k + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          omega
      · simp only [hodd, ↓reduceIte]
        rw [show (1 + firstSetBit w (x / 2) = k + 1) ↔ (firstSetBit w (x / 2) = k) by omega,
          ih hkw]
        have heven : x % 2 = 0 := by omega
        have hx : x = 2 * (x / 2) := by omega
        have hpow1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        conv_rhs => rw [hx, hpow1, hpow2, Nat.mul_mod_mul_left]
        constructor
        · intro h; rw [← hpow2, h, hpow2]
        · intro h; rw [← hpow2] at h; omega

/-- Exactly `2 ^ (w - k - 1)` words among all `2 ^ w` `w`-bit integers have their first `1`-bit
at position `k < w` (`main.tex:854-856`). -/
theorem card_firstSetBit_eq {w k : ℕ} (hk : k < w) :
    (Finset.univ.filter (fun x : Fin (2 ^ w) => firstSetBit w x.1 = k)).card =
      2 ^ (w - k - 1) := by
  let f : Fin (2 ^ (w - k - 1)) → Fin (2 ^ w) := fun m =>
    ⟨(2 * m.1 + 1) * 2 ^ k, by
      have hm : m.1 < 2 ^ (w - k - 1) := m.2
      have h2 : 2 * m.1 + 1 < 2 ^ (w - k) := by
        have hpow : 2 ^ (w - k) = 2 * 2 ^ (w - k - 1) := by
          conv_lhs => rw [show w - k = (w - k - 1) + 1 by omega]
          rw [pow_succ']
        omega
      calc (2 * m.1 + 1) * 2 ^ k < 2 ^ (w - k) * 2 ^ k :=
            Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2 ^ w := by rw [← pow_add, show w - k + k = w by omega]⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hval : (2 * a.1 + 1) * 2 ^ k = (2 * b.1 + 1) * 2 ^ k := congrArg Fin.val hab
    have hcancel := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k) hval
    exact Fin.ext (by omega)
  have himg :
      Finset.univ.filter (fun x : Fin (2 ^ w) => firstSetBit w x.1 = k) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      firstSetBit_eq_iff hk]
    constructor
    · intro hmod
      have hdiv_lt : x.1 / 2 ^ (k + 1) < 2 ^ (w - k - 1) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc x.1 < 2 ^ w := x.2
          _ = 2 ^ (w - k - 1) * 2 ^ (k + 1) := by
                rw [← pow_add, show w - k - 1 + (k + 1) = w by omega]
      refine ⟨⟨x.1 / 2 ^ (k + 1), hdiv_lt⟩, Fin.ext ?_⟩
      change (2 * (x.1 / 2 ^ (k + 1)) + 1) * 2 ^ k = x.1
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      calc (2 * (x.1 / 2 ^ (k + 1)) + 1) * 2 ^ k
          = (2 * 2 ^ k) * (x.1 / 2 ^ (k + 1)) + 2 ^ k := by ring
        _ = 2 ^ (k + 1) * (x.1 / 2 ^ (k + 1)) + x.1 % 2 ^ (k + 1) := by rw [← hpow, hmod]
        _ = x.1 := Nat.div_add_mod _ _
    · rintro ⟨m, rfl⟩
      change ((2 * m.1 + 1) * 2 ^ k) % 2 ^ (k + 1) = 2 ^ k
      have hrew : (2 * m.1 + 1) * 2 ^ k = 2 ^ (k + 1) * m.1 + 2 ^ k := by ring
      rw [hrew, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- **Bit-Position Rank Distribution Theorem (`main.tex:854-856`)**: drawing a uniform `w`-bit
integer and taking the position of its first `1`-bit yields rank `k` with exact probability
`(1/2)^(k + 1) = geomHalfWeight k` for every `k < w`. -/
theorem firstSetBit_prob {w k : ℕ} (hk : k < w) :
    ((Finset.univ.filter (fun x : Fin (2 ^ w) => firstSetBit w x.1 = k)).card : ℝ≥0∞) /
      (2 ^ w : ℝ≥0∞) = geomHalfWeight k := by
  rw [card_firstSetBit_eq hk, geomHalfWeight]
  have hpow : (2 ^ w : ℝ≥0∞) = (2 ^ (w - k - 1) : ℝ≥0∞) * (2 ^ (k + 1) : ℝ≥0∞) := by
    rw [← pow_add, show w - k - 1 + (k + 1) = w by omega]
  have hne0 : (2 ^ (w - k - 1) : ℝ≥0∞) ≠ 0 := by positivity
  have hnetop : (2 ^ (w - k - 1) : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  rw [Nat.cast_pow, Nat.cast_ofNat, hpow, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hne0)
    (Or.inl hnetop), mul_comm ((2 ^ (w - k - 1) : ℝ≥0∞)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel hne0 hnetop, mul_one, ENNReal.inv_pow]

end BitRankGeneration

/-! ### Product Distribution of `n` i.i.d. Geometric(`1/2`) Ranks -/

section ProductDistribution

/-- Joint probability weight of a rank vector `r : Fin n → ℕ` under `n` i.i.d. geometric(`1/2`)
draws. -/
@[expose] noncomputable def iidGeomWeight (n : ℕ) (r : Fin n → ℕ) : ℝ≥0∞ :=
  ∏ i : Fin n, geomHalfWeight (r i)

/-- Tonelli product-of-`tsum` identity over `Fin n → ℕ` in `ℝ≥0∞`. -/
theorem tsum_pi_prod {n : ℕ} (f : Fin n → ℕ → ℝ≥0∞) :
    (∑' r : Fin n → ℕ, ∏ i : Fin n, f i (r i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
    rw [tsum_eq_single Fin.elim0]
    · simp
    · intro r hr; exact (hr (funext fun i => i.elim0)).elim
  | succ n ih =>
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun r => (r 0, fun i => r i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun r => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by
          ext <;> simp }
    rw [← e.symm.tsum_eq]
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [tsum_prod']
    have hstep : ∀ a : ℕ,
        (∑' g : Fin n → ℕ, ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ => ℕ) a g i)) =
        f 0 a * ∏ i : Fin n, ∑' k : ℕ, f i.succ k := by
      intro a
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [ENNReal.tsum_mul_left, ih (fun i => f i.succ)]
    simp_rw [hstep]
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ]

/-- The i.i.d. geometric(`1/2`) rank weights on `Fin n → ℕ` sum to `1`. -/
theorem tsum_iidGeomWeight (n : ℕ) : (∑' r : Fin n → ℕ, iidGeomWeight n r) = 1 := by
  simp only [iidGeomWeight, tsum_pi_prod, tsum_geomHalfWeight, Finset.prod_const_one]

/-- The joint distribution of `n` i.i.d. geometric(`1/2`) ranks as a Mathlib `PMF`. -/
@[expose] noncomputable def iidGeomPMF (n : ℕ) : PMF (Fin n → ℕ) :=
  ⟨iidGeomWeight n, CompleteLattice.summable.hasSum_iff.mpr (tsum_iidGeomWeight n)⟩

/-- Expected value of a nonnegative random variable `X : (Fin n → ℕ) → ℝ≥0∞` under `n` i.i.d.
geometric(`1/2`) ranks. -/
@[expose] noncomputable def expectedValue {n : ℕ} (X : (Fin n → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' r : Fin n → ℕ, X r * iidGeomWeight n r

/-- Linearity of `expectedValue` for finite sums. -/
theorem expectedValue_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → (Fin n → ℕ) → ℝ≥0∞) :
    expectedValue (fun r => ∑ i ∈ s, X i r) = ∑ i ∈ s, expectedValue (X i) := by
  simp only [expectedValue, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- Expectation of a constant `c`. -/
theorem expectedValue_const {n : ℕ} (c : ℝ≥0∞) :
    expectedValue (n := n) (fun _ => c) = c := by
  simp only [expectedValue, ENNReal.tsum_mul_left, tsum_iidGeomWeight, mul_one]

/-- Monotonicity of `expectedValue`. -/
theorem expectedValue_mono {n : ℕ} {X Y : (Fin n → ℕ) → ℝ≥0∞} (h : ∀ r, X r ≤ Y r) :
    expectedValue X ≤ expectedValue Y :=
  tsum_le_tsum fun r => by gcongr; exact h r

/-- Scalar linearity of `expectedValue`. -/
theorem expectedValue_const_mul {n : ℕ} (c : ℝ≥0∞) (X : (Fin n → ℕ) → ℝ≥0∞) :
    expectedValue (fun r => c * X r) = c * expectedValue X := by
  simp only [expectedValue, mul_assoc, ENNReal.tsum_mul_left]

/-- Additivity of `expectedValue`. -/
theorem expectedValue_add {n : ℕ} (X Y : (Fin n → ℕ) → ℝ≥0∞) :
    expectedValue (fun r => X r + Y r) = expectedValue X + expectedValue Y := by
  simp only [expectedValue, add_mul, tsum_add]

/-- **Single-Coordinate Conditioning Lemma**: for a coordinate `i : Fin n` and any family of
predicates `Q k (r i) (r k)` satisfying `Q i m m`, the joint probability of `∀ k, Q k (r i) (r k)`
under `iidGeomWeight n` factors by conditioning on `m = r i`. -/
theorem tsum_iidGeom_cond_at {n : ℕ} (i : Fin n) (Q : Fin n → ℕ → ℕ → Prop)
    [∀ k m y, Decidable (Q k m y)] (hQi : ∀ m, Q i m m) :
    (∑' r : Fin n → ℕ, if ∀ k, Q k (r i) (r k) then iidGeomWeight n r else 0) =
      ∑' m : ℕ, geomHalfWeight m *
        ∏ k ∈ Finset.univ.erase i,
          ∑' y : ℕ, if Q k m y then geomHalfWeight y else 0 := by
  have hsplit : ∀ r : Fin n → ℕ,
      (if ∀ k, Q k (r i) (r k) then iidGeomWeight n r else 0) =
      ∑' m : ℕ, ∏ k : Fin n,
        (if k = i then (if r k = m then geomHalfWeight (r k) else 0)
         else (if Q k m (r k) then geomHalfWeight (r k) else 0)) := by
    intro r
    rw [tsum_eq_single (r i)]
    · by_cases hall : ∀ k, Q k (r i) (r k)
      · simp only [hall, implies_true, ↓reduceIte, iidGeomWeight]
        apply Finset.prod_congr rfl
        intro k _
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨k₀, hk₀⟩
        have hk₀i : k₀ ≠ i := fun h => by subst h; exact hk₀ (hQi (r k₀))
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀i, hk₀])
    · intro m hm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hm])
  simp_rw [hsplit]
  rw [tsum_comm]
  refine tsum_congr fun m => ?_
  rw [tsum_pi_prod (f := fun k y =>
    if k = i then (if y = m then geomHalfWeight y else 0)
    else (if Q k m y then geomHalfWeight y else 0))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_term :
      (∑' y : ℕ, if i = i then (if y = m then geomHalfWeight y else 0)
        else (if Q i m y then geomHalfWeight y else 0)) = geomHalfWeight m := by
    simp only [↓reduceIte, tsum_ite_eq]
  rw [hi_term]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp only [hki, ↓reduceIte]

end ProductDistribution

/-! ### Elementary Algebraic Harmonic & Spine Bounds -/

section AnalyticBounds

/-- Elementary algebraic inequality: for `0 ≤ a ≤ b ≤ 1`,
`(d + 1) * (b - a) * (1 - b)^d ≤ (1 - a)^(d + 1) - (1 - b)^(d + 1)`. -/
private theorem mul_sub_pow_le_pow_sub_pow {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) * (b - a) * (1 - b) ^ d ≤ (1 - a) ^ (d + 1) - (1 - b) ^ (d + 1) := by
  have hgeom := geom_sum₂_mul (1 - a) (1 - b) (d + 1)
  have hdiff : (1 - a) - (1 - b) = b - a := by ring
  rw [hdiff] at hgeom
  rw [← hgeom]
  have h1b_nonneg : 0 ≤ 1 - b := by linarith
  have h1b_le_1a : 1 - b ≤ 1 - a := by linarith
  have hba_nonneg : 0 ≤ b - a := by linarith
  have hsum :
      ((d + 1 : ℕ) : ℝ) * (1 - b) ^ d ≤
      ∑ i ∈ Finset.range (d + 1), (1 - a) ^ i * (1 - b) ^ (d + 1 - 1 - i) := by
    calc ((d + 1 : ℕ) : ℝ) * (1 - b) ^ d
        = ∑ _i ∈ Finset.range (d + 1), (1 - b) ^ d := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range (d + 1), (1 - a) ^ i * (1 - b) ^ (d + 1 - 1 - i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hexp : i + (d + 1 - 1 - i) = d := by omega
            calc (1 - b) ^ d
                = (1 - b) ^ i * (1 - b) ^ (d + 1 - 1 - i) := by rw [← pow_add, hexp]
              _ ≤ (1 - a) ^ i * (1 - b) ^ (d + 1 - 1 - i) := by
                    gcongr
  calc ((d + 1 : ℕ) : ℝ) * (b - a) * (1 - b) ^ d
      = (((d + 1 : ℕ) : ℝ) * (1 - b) ^ d) * (b - a) := by ring
    _ ≤ (∑ i ∈ Finset.range (d + 1), (1 - a) ^ i * (1 - b) ^ (d + 1 - 1 - i)) * (b - a) :=
          mul_le_mul_of_nonneg_right hsum hba_nonneg

/-- Telescoping finite-sum harmonic bound in `ℝ`:
`∑_{m < N} (1/2)^(m+1) * (1 - (1/2)^(m+1))^d ≤ 2 / (d + 1)`. -/
private theorem sum_geomHalf_one_sub_pow_le_real (d N : ℕ) :
    (∑ m ∈ Finset.range N, (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d) ≤
      2 / ((d + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  have hterm : ∀ m : ℕ,
      (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d * ((d + 1 : ℕ) : ℝ) ≤
      2 * ((1 - (2⁻¹ : ℝ) ^ (m + 2)) ^ (d + 1) - (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ (d + 1)) := by
    intro m
    have hab : (2⁻¹ : ℝ) ^ (m + 2) ≤ (2⁻¹ : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hb : (2⁻¹ : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcore := mul_sub_pow_le_pow_sub_pow hab hb d
    have hsub : (2⁻¹ : ℝ) ^ (m + 1) - (2⁻¹ : ℝ) ^ (m + 2) = 2⁻¹ * (2⁻¹ : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      ring
    rw [hsub] at hcore
    linarith
  calc (∑ m ∈ Finset.range N, (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d) *
        ((d + 1 : ℕ) : ℝ)
      = ∑ m ∈ Finset.range N,
          (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d * ((d + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_mul]
    _ ≤ ∑ m ∈ Finset.range N,
          2 * ((1 - (2⁻¹ : ℝ) ^ (m + 2)) ^ (d + 1) - (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ (d + 1)) :=
            Finset.sum_le_sum fun m _ => hterm m
    _ = 2 * ∑ m ∈ Finset.range N,
          ((1 - (2⁻¹ : ℝ) ^ (m + 2)) ^ (d + 1) - (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ (d + 1)) := by
            rw [← Finset.mul_sum]
    _ = 2 * ((1 - (2⁻¹ : ℝ) ^ (N + 1)) ^ (d + 1) - (1 - (2⁻¹ : ℝ) ^ 1) ^ (d + 1)) := by
            congr 1
            exact Finset.sum_range_sub (fun m => (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ (d + 1)) N
    _ ≤ 2 * (1 - 0) := by
            have h1 : (1 - (2⁻¹ : ℝ) ^ (N + 1)) ^ (d + 1) ≤ 1 := by
              refine pow_le_one₀ ?_ ?_
              · have : (2⁻¹ : ℝ) ^ (N + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
              · have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (N + 1) := by positivity
                linarith
            have h2 : (0 : ℝ) ≤ (1 - (2⁻¹ : ℝ) ^ 1) ^ (d + 1) := by
              have : (0 : ℝ) ≤ 1 - (2⁻¹ : ℝ) ^ 1 := by norm_num
              positivity
            linarith
    _ = 2 := by ring

/-- Exact `ℝ≥0∞` right-ancestor harmonic upper bound:
`∑' m, (1/2)^(m+1) * (1 - (1/2)^(m+1))^d ≤ 2 / (d + 1)`. -/
theorem tsum_geomHalf_one_sub_succ_pow_le (d : ℕ) :
    (∑' m : ℕ, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d) ≤
      2 * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hcast : ∀ m : ℕ,
      geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d =
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d) := by
    intro m
    have hpow_le : (2⁻¹ : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1_nonneg : (0 : ℝ) ≤ 1 - (2⁻¹ : ℝ) ^ (m + 1) := by linarith
    have hinv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [geomHalfWeight, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow h1_nonneg,
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity), hinv]
  simp_rw [hcast]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by
    have : (2⁻¹ : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (m + 1) := by linarith
    positivity)]
  calc ENNReal.ofReal
        (∑ m ∈ Finset.range N, (2⁻¹ : ℝ) ^ (m + 1) * (1 - (2⁻¹ : ℝ) ^ (m + 1)) ^ d)
      ≤ ENNReal.ofReal (2 / ((d + 1 : ℕ) : ℝ)) :=
          ENNReal.ofReal_le_ofReal (sum_geomHalf_one_sub_pow_le_real d N)
    _ = 2 * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_ofNat]

/-- Exact `ℝ≥0∞` left-ancestor harmonic upper bound (for `d ≥ 1`):
`∑' m, (1/2)^(m+1) * (1 - (1/2)^m)^d ≤ 1 / (d + 1)`. -/
theorem tsum_geomHalf_one_sub_pow_le {d : ℕ} (hd : 1 ≤ d) :
    (∑' m : ℕ, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d) ≤
      ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← tsum_nat_split (fun m : ℕ => geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d) 1]
  have hzero :
      (∑ m ∈ Finset.range 1, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d) = 0 := by
    simp [Nat.ne_of_gt hd]
  rw [hzero, zero_add]
  have hshift :
      (fun m : ℕ => geomHalfWeight (m + 1) * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d) =
      (fun m : ℕ => (2⁻¹ : ℝ≥0∞) * (geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d)) := by
    funext m
    simp only [geomHalfWeight]
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one, mul_assoc]
  rw [hshift, ENNReal.tsum_mul_left]
  calc (2⁻¹ : ℝ≥0∞) * ∑' m : ℕ, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d
      ≤ (2⁻¹ : ℝ≥0∞) * (2 * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          gcongr; exact tsum_geomHalf_one_sub_succ_pow_le d
    _ = ((2⁻¹ : ℝ≥0∞) * 2) * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by rw [mul_assoc]
    _ = ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Exact geometric-cancellation identity used for both left and right expected spine lengths:
for `0 < p ≤ 1` in `ℝ≥0∞`, `p * ∑' d, (1 - p)^d = 1`. -/
private theorem mul_tsum_one_sub_pow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    p * (∑' d : ℕ, (1 - p) ^ d) = 1 := by
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1]
  exact ENNReal.mul_inv_cancel hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)

/-- Bounding the sum of `((k : ℕ) : ℝ≥0∞)⁻¹` over `k ∈ Finset.Icc 2 n` by
`ENNReal.ofReal (Real.log n)`. -/
private theorem sum_inv_Icc_two_le_log (n : ℕ) :
    (∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹) ≤ ENNReal.ofReal (Real.log n) := by
  by_cases hn : n ≤ 1
  · have hempty : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    exact bot_le
  · have hn2 : 2 ≤ n := by omega
    have hcast :
        (∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have := (Finset.mem_Icc.mp hk).1; positivity
      rw [ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_natCast]
    rw [hcast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hharm : (harmonic n : ℝ) = 1 + ∑ k ∈ Finset.Icc 2 n, (k : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.add_sum_erase _ _ h1, Nat.cast_one, inv_one, Finset.Icc_erase_left]
      rfl
    have hbound := harmonic_le_one_add_log n
    linarith

end AnalyticBounds

/-! ### Expected Node Depth & Expected Spine Lengths (`main.tex:574-575`, `814-828`) -/

section MainExpectedBounds

variable {K : Type*} [LinearOrder K]

/-- Expected depth of key `x j` in `canonicalZipTree x r` under `n` i.i.d. geometric(`1/2`)
ranks (`main.tex:574-575`, `826-827`). -/
@[expose] noncomputable def expectedDepth {n : ℕ} (x : Fin n → K) (j : Fin n) : ℝ≥0∞ :=
  expectedValue (fun r => (nodeDepth (x j) (canonicalZipTree x r) : ℝ≥0∞))

/-- Expected left-spine length strictly below `x j` (`main.tex:815-823`). -/
@[expose] noncomputable def expectedLeftSpineLen {n : ℕ} (x : Fin n → K) (j : Fin n) : ℝ≥0∞ :=
  expectedValue (fun r => ((leftSpineKeysAt (x j) (canonicalZipTree x r)).length : ℝ≥0∞))

/-- Expected right-spine length strictly below `x j` (`main.tex:815-823`). -/
@[expose] noncomputable def expectedRightSpineLen {n : ℕ} (x : Fin n → K) (j : Fin n) : ℝ≥0∞ :=
  expectedValue (fun r => ((rightSpineKeysAt (x j) (canonicalZipTree x r)).length : ℝ≥0∞))

/-- Expected zipped/unzipped path length below `x j` (`main.tex:815-823`). -/
@[expose] noncomputable def expectedZipPathLen {n : ℕ} (x : Fin n → K) (j : Fin n) : ℝ≥0∞ :=
  expectedValue (fun r => (zipPathLenAt (x j) (canonicalZipTree x r) : ℝ≥0∞))

/-- Exact probability that `x i` (`i < j`) is a proper ancestor of `x j`. -/
private theorem prob_left_ancestor {n : ℕ} (i j : Fin n) :
    (∑' r : Fin n → ℕ,
      if ∀ k : Fin n, i < k → k ≤ j → r k < r i then iidGeomWeight n r else 0) =
    ∑' m : ℕ, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ (j.1 - i.1) := by
  let Q : Fin n → ℕ → ℕ → Prop := fun k m y => (i < k ∧ k ≤ j) → y < m
  have hQeq : ∀ r : Fin n → ℕ,
      (∀ k : Fin n, i < k → k ≤ j → r k < r i) ↔ (∀ k, Q k (r i) (r k)) := by
    intro r; constructor <;> intro h k hk
    · exact h k hk.1 hk.2
    · intro hkj; exact h k ⟨hk, hkj⟩
  have hQi : ∀ m, Q i m m := fun _ h => (lt_irrefl i h.1).elim
  simp_rw [hQeq]
  rw [tsum_iidGeom_cond_at i Q hQi]
  refine tsum_congr fun m => ?_
  congr 1
  let S : Finset (Fin n) := Finset.univ.filter (fun k => i < k ∧ k ≤ j)
  have hSsub : S ⊆ Finset.univ.erase i := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hk).2.1, Finset.mem_univ k⟩
  rw [← Finset.prod_subset hSsub]
  · have hconst : ∀ k ∈ S,
        (∑' y : ℕ, if Q k m y then geomHalfWeight y else 0) =
        1 - (2⁻¹ : ℝ≥0∞) ^ m := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hfun : (fun y => if Q k m y then geomHalfWeight y else 0) =
          (fun y => if y < m then geomHalfWeight y else 0) := by
        funext y; simp [Q, hk']
      rw [hfun, geomHalf_lt_prob m]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have hbij : S = (Finset.Ioc i.1 j.1).attach.image
        (fun a => (⟨a.1, lt_of_le_of_lt (Finset.mem_Ioc.mp a.2).2 j.2⟩ : Fin n)) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨k.1, Finset.mem_Ioc.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨Fin.mk_lt_mk.mpr (Finset.mem_Ioc.mp ha).1,
          Fin.mk_le_mk.mpr (Finset.mem_Ioc.mp ha).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ioc]
  · intro k _ hkS
    have hnot : ¬ (i < k ∧ k ≤ j) := by
      intro h; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp only [Q, hnot, false_implies, ↓reduceIte, tsum_geomHalfWeight]

/-- Exact probability that `x i` (`j < i`) is a proper ancestor of `x j`. -/
private theorem prob_right_ancestor {n : ℕ} (i j : Fin n) :
    (∑' r : Fin n → ℕ,
      if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then iidGeomWeight n r else 0) =
    ∑' m : ℕ, geomHalfWeight m * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ (i.1 - j.1) := by
  let Q : Fin n → ℕ → ℕ → Prop := fun k m y => (j ≤ k ∧ k < i) → y ≤ m
  have hQeq : ∀ r : Fin n → ℕ,
      (∀ k : Fin n, j ≤ k → k < i → r k ≤ r i) ↔ (∀ k, Q k (r i) (r k)) := by
    intro r; constructor <;> intro h k hk
    · exact h k hk.1 hk.2
    · intro hki; exact h k ⟨hk, hki⟩
  have hQi : ∀ m, Q i m m := fun _ h => (lt_irrefl i h.2).elim
  simp_rw [hQeq]
  rw [tsum_iidGeom_cond_at i Q hQi]
  refine tsum_congr fun m => ?_
  congr 1
  let S : Finset (Fin n) := Finset.univ.filter (fun k => j ≤ k ∧ k < i)
  have hSsub : S ⊆ Finset.univ.erase i := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2.2, Finset.mem_univ k⟩
  rw [← Finset.prod_subset hSsub]
  · have hconst : ∀ k ∈ S,
        (∑' y : ℕ, if Q k m y then geomHalfWeight y else 0) =
        1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hfun : (fun y => if Q k m y then geomHalfWeight y else 0) =
          (fun y => if y ≤ m then geomHalfWeight y else 0) := by
        funext y; simp [Q, hk']
      rw [hfun, geomHalf_le_prob m]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have hbij : S = (Finset.Ico j.1 i.1).attach.image
        (fun a => (⟨a.1, lt_trans (Finset.mem_Ico.mp a.2).2 i.2⟩ : Fin n)) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨k.1, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨Fin.mk_le_mk.mpr (Finset.mem_Ico.mp ha).1,
          Fin.mk_lt_mk.mpr (Finset.mem_Ico.mp ha).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  · intro k _ hkS
    have hnot : ¬ (j ≤ k ∧ k < i) := by
      intro h; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp only [Q, hnot, false_implies, ↓reduceIte, tsum_geomHalfWeight]

/-- **Expected Search-Path Depth Bound (`main.tex:574-575`, `826-827`)**: under `n` i.i.d.
geometric(`1/2`) ranks, the expected depth of every node `x j` is at most `3 * ln n`. -/
theorem expectedDepth_le_log {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (j : Fin n) :
    expectedDepth x j ≤ 3 * ENNReal.ofReal (Real.log n) := by
  have hdepth : ∀ r : Fin n → ℕ,
      (nodeDepth (x j) (canonicalZipTree x r) : ℝ≥0∞) =
      (∑ i ∈ Finset.univ.filter (· < j),
        if ∀ k : Fin n, i < k → k ≤ j → r k < r i then (1 : ℝ≥0∞) else 0) +
      (∑ i ∈ Finset.univ.filter (j < ·),
        if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then (1 : ℝ≥0∞) else 0) := by
    intro r
    rw [nodeDepth_canonical_eq_card hx r j, Nat.cast_add]
    congr 1
    · rw [Finset.sum_boole, Finset.filter_filter]
    · rw [Finset.sum_boole, Finset.filter_filter]
  unfold expectedDepth
  simp_rw [hdepth]
  rw [expectedValue_add, expectedValue_finset_sum, expectedValue_finset_sum]
  have hL :
      (∑ i ∈ Finset.univ.filter (· < j),
        expectedValue (fun r =>
          if ∀ k : Fin n, i < k → k ≤ j → r k < r i then (1 : ℝ≥0∞) else 0)) ≤
      ENNReal.ofReal (Real.log n) := by
    have hterm : ∀ i ∈ Finset.univ.filter (· < j),
        expectedValue (fun r =>
          if ∀ k : Fin n, i < k → k ≤ j → r k < r i then (1 : ℝ≥0∞) else 0) ≤
        ((j.1 - i.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro i hi
      have hij : i < j := (Finset.mem_filter.mp hi).2
      have hd : 1 ≤ j.1 - i.1 := by have : i.1 < j.1 := hij; omega
      have hev :
          expectedValue (fun r =>
            if ∀ k : Fin n, i < k → k ≤ j → r k < r i then (1 : ℝ≥0∞) else 0) =
          ∑' r : Fin n → ℕ,
            if ∀ k : Fin n, i < k → k ≤ j → r k < r i then iidGeomWeight n r else 0 := by
        unfold expectedValue
        refine tsum_congr fun r => ?_
        by_cases h : ∀ k : Fin n, i < k → k ≤ j → r k < r i <;> simp [h]
      rw [hev, prob_left_ancestor i j]
      exact tsum_geomHalf_one_sub_pow_le hd
    calc (∑ i ∈ Finset.univ.filter (· < j),
            expectedValue (fun r =>
              if ∀ k : Fin n, i < k → k ≤ j → r k < r i then (1 : ℝ≥0∞) else 0))
        ≤ ∑ i ∈ Finset.univ.filter (· < j), ((j.1 - i.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹ := by
            have hinj : Set.InjOn (fun i : Fin n => j.1 - i.1 + 1)
                (Finset.univ.filter (· < j) : Set (Fin n)) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' : a.1 < j.1 := (Finset.mem_filter.mp ha).2
              have hb' : b.1 < j.1 := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
            have hsub :
                (Finset.univ.filter (· < j)).image (fun i : Fin n => j.1 - i.1 + 1) ⊆
                Finset.Icc 2 n := by
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
              have hi' : i.1 < j.1 := (Finset.mem_filter.mp hi).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            calc (∑ i ∈ Finset.univ.filter (· < j), ((j.1 - i.1 + 1 : ℕ) : ℝ≥0∞)⁻¹)
                = ∑ k ∈ (Finset.univ.filter (· < j)).image (fun i : Fin n => j.1 - i.1 + 1),
                    (k : ℝ≥0∞)⁻¹ := (Finset.sum_image (f := fun k : ℕ => (k : ℝ≥0∞)⁻¹) hinj).symm
              _ ≤ ∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹ := Finset.sum_le_sum_of_subset hsub
      _ ≤ ENNReal.ofReal (Real.log n) := sum_inv_Icc_two_le_log n
  have hR :
      (∑ i ∈ Finset.univ.filter (j < ·),
        expectedValue (fun r =>
          if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then (1 : ℝ≥0∞) else 0)) ≤
      2 * ENNReal.ofReal (Real.log n) := by
    have hterm : ∀ i ∈ Finset.univ.filter (j < ·),
        expectedValue (fun r =>
          if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then (1 : ℝ≥0∞) else 0) ≤
        2 * ((i.1 - j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro i hi
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have hev :
          expectedValue (fun r =>
            if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then (1 : ℝ≥0∞) else 0) =
          ∑' r : Fin n → ℕ,
            if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then iidGeomWeight n r else 0 := by
        unfold expectedValue
        refine tsum_congr fun r => ?_
        by_cases h : ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i <;> simp [h]
      rw [hev, prob_right_ancestor i j]
      exact tsum_geomHalf_one_sub_succ_pow_le (i.1 - j.1)
    calc (∑ i ∈ Finset.univ.filter (j < ·),
            expectedValue (fun r =>
              if ∀ k : Fin n, j ≤ k → k < i → r k ≤ r i then (1 : ℝ≥0∞) else 0))
        ≤ ∑ i ∈ Finset.univ.filter (j < ·), 2 * ((i.1 - j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum hterm
      _ = 2 * ∑ i ∈ Finset.univ.filter (j < ·), ((i.1 - j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹ := by
            gcongr
            have hinj : Set.InjOn (fun i : Fin n => i.1 - j.1 + 1)
                (Finset.univ.filter (j < ·) : Set (Fin n)) := by
              intro a ha b hb hab
              dsimp only at hab
              have ha' : j.1 < a.1 := (Finset.mem_filter.mp ha).2
              have hb' : j.1 < b.1 := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
            have hsub :
                (Finset.univ.filter (j < ·)).image (fun i : Fin n => i.1 - j.1 + 1) ⊆
                Finset.Icc 2 n := by
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
              have hi' : j.1 < i.1 := (Finset.mem_filter.mp hi).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            calc (∑ i ∈ Finset.univ.filter (j < ·), ((i.1 - j.1 + 1 : ℕ) : ℝ≥0∞)⁻¹)
                = ∑ k ∈ (Finset.univ.filter (j < ·)).image (fun i : Fin n => i.1 - j.1 + 1),
                    (k : ℝ≥0∞)⁻¹ := (Finset.sum_image (f := fun k : ℕ => (k : ℝ≥0∞)⁻¹) hinj).symm
              _ ≤ ∑ k ∈ Finset.Icc 2 n, (k : ℝ≥0∞)⁻¹ := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 * ENNReal.ofReal (Real.log n) := by
            gcongr; exact sum_inv_Icc_two_le_log n
  calc _ ≤ ENNReal.ofReal (Real.log n) + 2 * ENNReal.ofReal (Real.log n) := add_le_add hL hR
    _ = 3 * ENNReal.ofReal (Real.log n) := by
          rw [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]

/-- Exact probability that `x i` (`i < j`) lies on the left spine strictly below `x j`. -/
private theorem prob_left_spine {n : ℕ} {i j : Fin n} (hij : i < j) :
    (∑' r : Fin n → ℕ,
      if (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j then
        iidGeomWeight n r else 0) =
    ∑' m : ℕ, geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ m *
      (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ (j.1 - i.1 - 1) := by
  let Q : Fin n → ℕ → ℕ → Prop :=
    fun k m y => ((i < k ∧ k < j) → y < m) ∧ (k = j → m ≤ y)
  have hQeq : ∀ r : Fin n → ℕ,
      ((∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j) ↔
      (∀ k, Q k (r i) (r k)) := by
    intro r
    constructor
    · rintro ⟨h1, h2⟩ k
      exact ⟨fun hk => h1 k hk.1 hk.2, fun hk => by subst hk; exact h2⟩
    · intro h
      exact ⟨fun k h1 h2 => (h k).1 ⟨h1, h2⟩, (h j).2 rfl⟩
  have hQi : ∀ m, Q i m m :=
    fun _ => ⟨fun h => (lt_irrefl i h.1).elim, fun h => (ne_of_lt hij h).elim⟩
  simp_rw [hQeq]
  rw [tsum_iidGeom_cond_at i Q hQi]
  refine tsum_congr fun m => ?_
  rw [mul_assoc]
  congr 1
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hj_term :
      (∑' y : ℕ, if Q j m y then geomHalfWeight y else 0) = (2⁻¹ : ℝ≥0∞) ^ m := by
    have hfun : (fun y => if Q j m y then geomHalfWeight y else 0) =
        (fun y => if m ≤ y then geomHalfWeight y else 0) := by
      funext y
      simp [Q]
    rw [hfun, geomHalf_tail m]
  rw [hj_term]
  congr 1
  let S : Finset (Fin n) := Finset.univ.filter (fun k => i < k ∧ k < j)
  have hSsub : S ⊆ (Finset.univ.erase i).erase j := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
    exact Finset.mem_erase.mpr ⟨ne_of_lt h2, Finset.mem_erase.mpr ⟨ne_of_gt h1, Finset.mem_univ k⟩⟩
  rw [← Finset.prod_subset hSsub]
  · have hconst : ∀ k ∈ S,
        (∑' y : ℕ, if Q k m y then geomHalfWeight y else 0) =
        1 - (2⁻¹ : ℝ≥0∞) ^ m := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
      have hkj : k ≠ j := ne_of_lt h2
      have hfun : (fun y => if Q k m y then geomHalfWeight y else 0) =
          (fun y => if y < m then geomHalfWeight y else 0) := by
        funext y; simp [Q, h1, h2, hkj]
      rw [hfun, geomHalf_lt_prob m]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have hbij : S = (Finset.Ioo i.1 j.1).attach.image
        (fun a => (⟨a.1, lt_trans (Finset.mem_Ioo.mp a.2).2 j.2⟩ : Fin n)) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨k.1, Finset.mem_Ioo.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨Fin.mk_lt_mk.mpr (Finset.mem_Ioo.mp ha).1,
          Fin.mk_lt_mk.mpr (Finset.mem_Ioo.mp ha).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ioo]
  · intro k hkmem hkS
    have hkj : k ≠ j := (Finset.mem_erase.mp hkmem).1
    have hnot : ¬ (i < k ∧ k < j) := fun h => hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp only [Q, hnot, hkj, false_implies, and_self, ↓reduceIte, tsum_geomHalfWeight]

/-- Exact probability that `x i` (`j < i`) lies on the right spine strictly below `x j`. -/
private theorem prob_right_spine {n : ℕ} {i j : Fin n} (hji : j < i) :
    (∑' r : Fin n → ℕ,
      if (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j then
        iidGeomWeight n r else 0) =
    ∑' m : ℕ, geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ (m + 1) *
      (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ (i.1 - j.1 - 1) := by
  let Q : Fin n → ℕ → ℕ → Prop :=
    fun k m y => ((j < k ∧ k < i) → y ≤ m) ∧ (k = j → m + 1 ≤ y)
  have hQeq : ∀ r : Fin n → ℕ,
      ((∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j) ↔
      (∀ k, Q k (r i) (r k)) := by
    intro r
    constructor
    · rintro ⟨h1, h2⟩ k
      exact ⟨fun hk => h1 k hk.1 hk.2, fun hk => by subst hk; omega⟩
    · intro h
      exact ⟨fun k h1 h2 => (h k).1 ⟨h1, h2⟩, by have := (h j).2 rfl; omega⟩
  have hQi : ∀ m, Q i m m :=
    fun _ => ⟨fun h => (lt_irrefl i h.2).elim, fun h => (ne_of_gt hji h).elim⟩
  simp_rw [hQeq]
  rw [tsum_iidGeom_cond_at i Q hQi]
  refine tsum_congr fun m => ?_
  rw [mul_assoc]
  congr 1
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨ne_of_lt hji, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hj_term :
      (∑' y : ℕ, if Q j m y then geomHalfWeight y else 0) = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    have hfun : (fun y => if Q j m y then geomHalfWeight y else 0) =
        (fun y => if m + 1 ≤ y then geomHalfWeight y else 0) := by
      funext y
      simp [Q]
    rw [hfun, geomHalf_tail (m + 1)]
  rw [hj_term]
  congr 1
  let S : Finset (Fin n) := Finset.univ.filter (fun k => j < k ∧ k < i)
  have hSsub : S ⊆ (Finset.univ.erase i).erase j := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
    exact Finset.mem_erase.mpr ⟨ne_of_gt h1, Finset.mem_erase.mpr ⟨ne_of_lt h2, Finset.mem_univ k⟩⟩
  rw [← Finset.prod_subset hSsub]
  · have hconst : ∀ k ∈ S,
        (∑' y : ℕ, if Q k m y then geomHalfWeight y else 0) =
        1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨h1, h2⟩
      have hkj : k ≠ j := ne_of_gt h1
      have hfun : (fun y => if Q k m y then geomHalfWeight y else 0) =
          (fun y => if y ≤ m then geomHalfWeight y else 0) := by
        funext y; simp [Q, h1, h2, hkj]
      rw [hfun, geomHalf_le_prob m]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    have hbij : S = (Finset.Ioo j.1 i.1).attach.image
        (fun a => (⟨a.1, lt_trans (Finset.mem_Ioo.mp a.2).2 i.2⟩ : Fin n)) := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨k.1, Finset.mem_Ioo.mpr ⟨h1, h2⟩⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨Fin.mk_lt_mk.mpr (Finset.mem_Ioo.mp ha).1,
          Fin.mk_lt_mk.mpr (Finset.mem_Ioo.mp ha).2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ioo]
  · intro k hkmem hkS
    have hkj : k ≠ j := (Finset.mem_erase.mp hkmem).1
    have hnot : ¬ (j < k ∧ k < i) := fun h => hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp only [Q, hnot, hkj, false_implies, and_self, ↓reduceIte, tsum_geomHalfWeight]

/-- **Expected Left Spine Bound (`main.tex:815-823`)**: the expected length of the left spine
below `x j` is at most `1`. -/
theorem expectedLeftSpineLen_le_one {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (j : Fin n) :
    expectedLeftSpineLen x j ≤ 1 := by
  have hlen : ∀ r : Fin n → ℕ,
      ((leftSpineKeysAt (x j) (canonicalZipTree x r)).length : ℝ≥0∞) =
      ∑ i ∈ Finset.univ.filter (· < j),
        if (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j then (1 : ℝ≥0∞) else 0 := by
    intro r
    rw [leftSpineLenAt_canonical_eq_card hx r j, Finset.sum_boole, Finset.filter_filter]
  unfold expectedLeftSpineLen
  simp_rw [hlen]
  rw [expectedValue_finset_sum]
  let g : ℕ → ℝ≥0∞ := fun d =>
    ∑' m : ℕ, geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (· < j),
        expectedValue (fun r =>
          if (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j then (1 : ℝ≥0∞) else 0)) =
      ∑ i ∈ Finset.univ.filter (· < j), g (j.1 - i.1 - 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i < j := (Finset.mem_filter.mp hi).2
    have hev :
        expectedValue (fun r =>
          if (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j then (1 : ℝ≥0∞) else 0) =
        ∑' r : Fin n → ℕ,
          if (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j then
            iidGeomWeight n r else 0 := by
      unfold expectedValue
      refine tsum_congr fun r => ?_
      by_cases h : (∀ k : Fin n, i < k → k < j → r k < r i) ∧ r i ≤ r j <;> simp [h]
    rw [hev, prob_left_spine hij]
  rw [hsum_eq]
  have hinj :
      Set.InjOn (fun i : Fin n => j.1 - i.1 - 1) (Finset.univ.filter (· < j) : Set (Fin n)) := by
    intro a ha b hb hab
    dsimp only at hab
    have haj : a.1 < j.1 := (Finset.mem_filter.mp ha).2
    have hbj : b.1 < j.1 := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  calc (∑ i ∈ Finset.univ.filter (· < j), g (j.1 - i.1 - 1))
      = ∑ d ∈ (Finset.univ.filter (· < j)).image (fun i : Fin n => j.1 - i.1 - 1), g d :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑' d : ℕ, g d := sum_le_tsum _
    _ = ∑' m : ℕ, ∑' d : ℕ,
          geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ m * (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d :=
          tsum_comm
    _ = ∑' m : ℕ, geomHalfWeight m * ((2⁻¹ : ℝ≥0∞) ^ m * ∑' d : ℕ, (1 - (2⁻¹ : ℝ≥0∞) ^ m) ^ d) := by
          refine tsum_congr fun m => ?_
          simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    _ = ∑' m : ℕ, geomHalfWeight m := by
          refine tsum_congr fun m => ?_
          have hp0 : (2⁻¹ : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (by simp)
          have hp1 : (2⁻¹ : ℝ≥0∞) ^ m ≤ 1 := pow_le_one' (by norm_num) m
          rw [mul_tsum_one_sub_pow hp0 hp1, mul_one]
    _ = 1 := tsum_geomHalfWeight

/-- **Expected Right Spine Bound (`main.tex:815-823`)**: the expected length of the right spine
below `x j` is at most `1`. -/
theorem expectedRightSpineLen_le_one {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (j : Fin n) :
    expectedRightSpineLen x j ≤ 1 := by
  have hlen : ∀ r : Fin n → ℕ,
      ((rightSpineKeysAt (x j) (canonicalZipTree x r)).length : ℝ≥0∞) =
      ∑ i ∈ Finset.univ.filter (j < ·),
        if (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j then (1 : ℝ≥0∞) else 0 := by
    intro r
    rw [rightSpineLenAt_canonical_eq_card hx r j, Finset.sum_boole, Finset.filter_filter]
  unfold expectedRightSpineLen
  simp_rw [hlen]
  rw [expectedValue_finset_sum]
  let g : ℕ → ℝ≥0∞ := fun d =>
    ∑' m : ℕ, geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ (m + 1) * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (j < ·),
        expectedValue (fun r =>
          if (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j then (1 : ℝ≥0∞) else 0)) =
      ∑ i ∈ Finset.univ.filter (j < ·), g (i.1 - j.1 - 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j < i := (Finset.mem_filter.mp hi).2
    have hev :
        expectedValue (fun r =>
          if (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j then (1 : ℝ≥0∞) else 0) =
        ∑' r : Fin n → ℕ,
          if (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j then
            iidGeomWeight n r else 0 := by
      unfold expectedValue
      refine tsum_congr fun r => ?_
      by_cases h : (∀ k : Fin n, j < k → k < i → r k ≤ r i) ∧ r i < r j <;> simp [h]
    rw [hev, prob_right_spine hji]
  rw [hsum_eq]
  have hinj :
      Set.InjOn (fun i : Fin n => i.1 - j.1 - 1) (Finset.univ.filter (j < ·) : Set (Fin n)) := by
    intro a ha b hb hab
    dsimp only at hab
    have hja : j.1 < a.1 := (Finset.mem_filter.mp ha).2
    have hjb : j.1 < b.1 := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega)
  calc (∑ i ∈ Finset.univ.filter (j < ·), g (i.1 - j.1 - 1))
      = ∑ d ∈ (Finset.univ.filter (j < ·)).image (fun i : Fin n => i.1 - j.1 - 1), g d :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑' d : ℕ, g d := sum_le_tsum _
    _ = ∑' m : ℕ, ∑' d : ℕ,
          geomHalfWeight m * (2⁻¹ : ℝ≥0∞) ^ (m + 1) * (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d :=
          tsum_comm
    _ = ∑' m : ℕ,
          geomHalfWeight m *
            ((2⁻¹ : ℝ≥0∞) ^ (m + 1) * ∑' d : ℕ, (1 - (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d) := by
          refine tsum_congr fun m => ?_
          simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    _ = ∑' m : ℕ, geomHalfWeight m := by
          refine tsum_congr fun m => ?_
          have hp0 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by simp)
          have hp1 : (2⁻¹ : ℝ≥0∞) ^ (m + 1) ≤ 1 := pow_le_one' (by norm_num) (m + 1)
          rw [mul_tsum_one_sub_pow hp0 hp1, mul_one]
    _ = 1 := tsum_geomHalfWeight

/-- **Expected Zipping / Unzipping Path Length Bound (Tarjan et al. 2019 Theorem 4,
`main.tex:814-823`)**: the expected total number of nodes on the zipped/unzipped spines below
`x j` is at most `2`. -/
theorem expectedZipPathLen_le_two {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (j : Fin n) :
    expectedZipPathLen x j ≤ 2 := by
  have hsum : expectedZipPathLen x j = expectedLeftSpineLen x j + expectedRightSpineLen x j := by
    unfold expectedZipPathLen expectedLeftSpineLen expectedRightSpineLen
    simp only [zipPathLenAt_eq_add, Nat.cast_add, expectedValue_add]
  rw [hsum]
  calc expectedLeftSpineLen x j + expectedRightSpineLen x j
      ≤ 1 + 1 := add_le_add (expectedLeftSpineLen_le_one hx j) (expectedRightSpineLen_le_one hx j)
    _ = 2 := by norm_num

end MainExpectedBounds

/-! ### Dynamic Algorithm Expected Complexity Bounds (`main.tex:817-828`) -/

section DynamicComplexityBridge

variable {K A : Type*} [LinearOrder K]

/-- Number of nodes on the unzipped search path when inserting `(k, rk)` into `t` via
`insertNodeAlg` (`main.tex:817-819`). -/
@[expose] def insertUnzipPathLen (k : K) (rk : ℕ) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node v rkv _ l _ r =>
      if k < v then
        if rkv < rk then
          unzipPathLen k (.node v rkv () (l.mapAnn fun _ => ()) () (r.mapAnn fun _ => ()))
        else insertUnzipPathLen k rk l
      else if v < k then
        if rkv ≤ rk then
          unzipPathLen k (.node v rkv () (l.mapAnn fun _ => ()) () (r.mapAnn fun _ => ()))
        else insertUnzipPathLen k rk r
      else 0

/-- Helper: `unzipPathLen` depends only on keys, not edge annotations. -/
private theorem unzipPathLen_mapAnn {B : Type*} (f : A → B) (k : K) (t : ZipSegTree K A) :
    unzipPathLen k (t.mapAnn f) = unzipPathLen k t := by
  induction t with
  | nil => rfl
  | node v rk lv l rv r ihl ihr =>
    simp only [mapAnn, unzipPathLen, ihl, ihr]

/-- Number of union-copy operations performed by Algorithm 1 during `insertNodeAlg`
(`main.tex:820-823`). -/
@[expose] def insertUnzipUnionCopyCalls (k : K) (rk : ℕ) (t : ZipSegTree K A) : ℕ :=
  4 * insertUnzipPathLen k rk t + 3

/-- The unzipping path length during `insertNodeAlg` equals `zipPathLenAt k` in the resulting
tree (`main.tex:817-823`). -/
theorem insertUnzipPathLen_eq_zipPathLenAt (e : A) (op : A → A → A) (k : K) (rk : ℕ)
    {t : ZipSegTree K A} (hk : k ∉ t.keys) :
    insertUnzipPathLen k rk t = zipPathLenAt k (insertNodeAlg e op k rk t) := by
  induction t with
  | nil =>
    simp [insertUnzipPathLen, insertNodeAlg, zipPathLenAt_node_self]
  | node v rkv lv l rv r ihl ihr =>
    have hkv : k ≠ v := fun h => hk (mem_keys_node.mpr (Or.inl h))
    have hkl : k ∉ l.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inl h)))
    have hkr : k ∉ r.keys := fun h => hk (mem_keys_node.mpr (Or.inr (Or.inr h)))
    rcases lt_or_gt_of_ne hkv with hlt | hgt
    · by_cases hr : rkv < rk
      · simp only [insertUnzipPathLen, insertNodeAlg, hlt, hr, ↓reduceIte]
        have hmap : unzipPathLen k
            (.node v rkv () (l.mapAnn fun _ => ()) () (r.mapAnn fun _ => ())) =
            unzipPathLen k (.node v rkv lv l rv r) :=
          unzipPathLen_mapAnn (fun _ => ()) k (.node v rkv lv l rv r)
        rw [hmap, unzipPathLen_eq_spine_sum e op k e hk, zipPathLenAt_node_self]
      · simp only [insertUnzipPathLen, insertNodeAlg, hlt, hr, ↓reduceIte]
        rw [zipPathLenAt_node_lt hlt]
        exact ihl hkl
    · have hnotlt : ¬ k < v := not_lt_of_gt hgt
      by_cases hr : rkv ≤ rk
      · simp only [insertUnzipPathLen, insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte]
        have hmap : unzipPathLen k
            (.node v rkv () (l.mapAnn fun _ => ()) () (r.mapAnn fun _ => ())) =
            unzipPathLen k (.node v rkv lv l rv r) :=
          unzipPathLen_mapAnn (fun _ => ()) k (.node v rkv lv l rv r)
        rw [hmap, unzipPathLen_eq_spine_sum e op k e hk, zipPathLenAt_node_self]
      · simp only [insertUnzipPathLen, insertNodeAlg, hnotlt, hgt, hr, ↓reduceIte]
        rw [zipPathLenAt_node_gt hgt]
        exact ihr hkr

/-- Number of union-copy operations performed by Algorithm 2 when deleting `k` from `t`
(`main.tex:820-823`). -/
@[expose] def deleteZipUnionCopyCalls (k : K) (t : ZipSegTree K A) : ℕ :=
  match subtreeAt k t with
  | .nil => 0
  | .node _ _ _ l _ r => zipUnionCopyCalls l r

/-- `deleteZipUnionCopyCalls k t ≤ 4 * zipPathLenAt k t + 2`. -/
theorem deleteZipUnionCopyCalls_le (k : K) (t : ZipSegTree K A) :
    deleteZipUnionCopyCalls k t ≤ 4 * zipPathLenAt k t + 2 := by
  unfold deleteZipUnionCopyCalls
  cases hs : subtreeAt k t with
  | nil => simp
  | node _ _ _ l _ r =>
    rw [zipPathLenAt_eq_of_subtreeAt_node hs]
    exact zipUnionCopyCalls_le l r

/-- **Expected Deletion Rebalancing Complexity (`main.tex:815-823`)**: for any family of
dynamically maintained `BSTOrdered` + `ZipRankValid` zipping segment trees `t r` storing
`{(x i, r i)}`, deleting `x j` via Algorithm 2 incurs expected at most `10` union-copy calls. -/
theorem expected_dynamic_deleteZipUnionCopyCalls_le {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (t : (Fin n → ℕ) → ZipSegTree K A)
    (ho : ∀ r, BSTOrdered (t r)) (hz : ∀ r, ZipRankValid (t r))
    (hent : ∀ r, (t r).entries = Finset.univ.image (fun i => (x i, r i))) (j : Fin n) :
    expectedValue (fun r => (deleteZipUnionCopyCalls (x j) (t r) : ℝ≥0∞)) ≤ 10 := by
  have hbound : ∀ r : Fin n → ℕ,
      (deleteZipUnionCopyCalls (x j) (t r) : ℝ≥0∞) ≤
      4 * (zipPathLenAt (x j) (canonicalZipTree x r) : ℝ≥0∞) + 2 := by
    intro r
    have hdyn := (dynamic_matches_canonical hx r (ho r) (hz r) (hent r) j).2.2.2
    have hle := deleteZipUnionCopyCalls_le (x j) (t r)
    rw [hdyn] at hle
    exact_mod_cast hle
  calc expectedValue (fun r => (deleteZipUnionCopyCalls (x j) (t r) : ℝ≥0∞))
      ≤ expectedValue (fun r => 4 * (zipPathLenAt (x j) (canonicalZipTree x r) : ℝ≥0∞) + 2) :=
          expectedValue_mono hbound
    _ = 4 * expectedZipPathLen x j + 2 := by
          rw [expectedValue_add, expectedValue_const_mul, expectedValue_const]
          rfl
    _ ≤ 4 * 2 + 2 := by
          gcongr; exact expectedZipPathLen_le_two hx j
    _ = 10 := by norm_num

/-- **Expected Insertion Rebalancing Complexity (`main.tex:815-823`)**: for any family of
dynamically maintained `BSTOrdered` + `ZipRankValid` zipping segment trees `t r` storing
`{(x i, r i) | i ≠ j}`, inserting `(x j, r j)` via Algorithm 1 (`insertNodeAlg`) incurs expected
at most `11` union-copy calls. -/
theorem expected_dynamic_insertUnzipUnionCopyCalls_le (e : A) (op : A → A → A)
    {n : ℕ} {x : Fin n → K} (hx : StrictMono x) (j : Fin n)
    (t : (Fin n → ℕ) → ZipSegTree K A)
    (ho : ∀ r, BSTOrdered (t r)) (hz : ∀ r, ZipRankValid (t r))
    (hent : ∀ r, (t r).entries = (Finset.univ.erase j).image (fun i => (x i, r i))) :
    expectedValue (fun r => (insertUnzipUnionCopyCalls (x j) (r j) (t r) : ℝ≥0∞)) ≤ 11 := by
  have hbound : ∀ r : Fin n → ℕ,
      (insertUnzipUnionCopyCalls (x j) (r j) (t r) : ℝ≥0∞) =
      4 * (zipPathLenAt (x j) (canonicalZipTree x r) : ℝ≥0∞) + 3 := by
    intro r
    have hnotmem : x j ∉ (t r).keys := by
      rw [keys_eq_image_fst, hent r, Finset.image_image]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hxi⟩
      exact (Finset.mem_erase.mp hi).1 (hx.injective hxi)
    let t' := insertNodeAlg e op (x j) (r j) (t r)
    have ho' : BSTOrdered t' := bstOrdered_insertNodeAlg e op (x j) (r j) (ho r) hnotmem
    have hz' : ZipRankValid t' := zipRankValid_insertNodeAlg e op (x j) (r j) (hz r) hnotmem
    have hent' : t'.entries = Finset.univ.image (fun i => (x i, r i)) := by
      rw [entries_insertNodeAlg e op (x j) (r j) hnotmem, hent r]
      ext q
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true, true_and]
      constructor
      · rintro (rfl | ⟨i, _, rfl⟩)
        · exact ⟨j, rfl⟩
        · exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases hij : i = j
        · subst hij; exact Or.inl rfl
        · exact Or.inr ⟨i, hij, rfl⟩
    have hdyn := (dynamic_matches_canonical hx r ho' hz' hent' j).2.2.2
    have hpath := insertUnzipPathLen_eq_zipPathLenAt e op (x j) (r j) hnotmem
    simp only [insertUnzipUnionCopyCalls, hpath]
    rw [show insertNodeAlg e op (x j) (r j) (t r) = t' from rfl, hdyn]
    push_cast
    rfl
  simp_rw [hbound]
  rw [expectedValue_add, expectedValue_const_mul, expectedValue_const]
  calc 4 * expectedZipPathLen x j + 3
      ≤ 4 * 2 + 3 := by gcongr; exact expectedZipPathLen_le_two hx j
    _ = 11 := by norm_num

/-- **Expected Segment Annotation Complexity (`main.tex:825-828`)**: for any family of
dynamically maintained `BSTOrdered` + `ZipRankValid` zipping segment trees `t r` storing
`{(x i, r i)}` and any two border indices `a < b`, annotating the segment `(x a, x b)` via
`annotateRangeAlg` incurs expected at most `6 * ln n + 2` calls to `unionSets`. -/
theorem expected_dynamic_annotateRangeCalls_le {n : ℕ} {x : Fin n → K} (hx : StrictMono x)
    (t : (Fin n → ℕ) → ZipSegTree K A)
    (ho : ∀ r, BSTOrdered (t r)) (hz : ∀ r, ZipRankValid (t r))
    (hent : ∀ r, (t r).entries = Finset.univ.image (fun i => (x i, r i)))
    {a b : Fin n} (hab : a < b) :
    expectedValue (fun r => (annotateRangeCalls (x a) (x b) (t r) : ℝ≥0∞)) ≤
      6 * ENNReal.ofReal (Real.log n) + 2 := by
  have hbound : ∀ r : Fin n → ℕ,
      (annotateRangeCalls (x a) (x b) (t r) : ℝ≥0∞) ≤
      (nodeDepth (x a) (canonicalZipTree x r) : ℝ≥0∞) +
      (nodeDepth (x b) (canonicalZipTree x r) : ℝ≥0∞) + 2 := by
    intro r
    have hda := (dynamic_matches_canonical hx r (ho r) (hz r) (hent r) a).1
    have hdb := (dynamic_matches_canonical hx r (ho r) (hz r) (hent r) b).1
    have hle := annotateRangeCalls_le_depths (hx hab) (t r)
    rw [hda, hdb] at hle
    exact_mod_cast hle
  calc expectedValue (fun r => (annotateRangeCalls (x a) (x b) (t r) : ℝ≥0∞))
      ≤ expectedValue (fun r =>
          (nodeDepth (x a) (canonicalZipTree x r) : ℝ≥0∞) +
          (nodeDepth (x b) (canonicalZipTree x r) : ℝ≥0∞) + 2) :=
          expectedValue_mono hbound
    _ = expectedDepth x a + expectedDepth x b + 2 := by
          rw [expectedValue_add, expectedValue_add, expectedValue_const]
          rfl
    _ ≤ 3 * ENNReal.ofReal (Real.log n) + 3 * ENNReal.ofReal (Real.log n) + 2 := by
          gcongr
          · exact expectedDepth_le_log hx a
          · exact expectedDepth_le_log hx b
    _ = 6 * ENNReal.ofReal (Real.log n) + 2 := by
          rw [← add_mul, show (3 : ℝ≥0∞) + 3 = 6 by norm_num]

/-- Non-vacuity witness for the complexity and bit-generation statements on concrete inputs:
a 3-key canonical zip tree and 4-bit `firstSetBit` rank generation. -/
theorem complexity_nonvacuity_witness :
    let x : Fin 3 → ℤ := fun i => (i.1 : ℤ)
    let r : Fin 3 → ℕ := ![0, 2, 1]
    StrictMono x ∧
    nodeDepth (x 0) (canonicalZipTree x r) = 1 ∧
    nodeDepth (x 1) (canonicalZipTree x r) = 0 ∧
    zipPathLenAt (x 1) (canonicalZipTree x r) = 2 ∧
    firstSetBit 4 0b1010 = 1 ∧
    (Finset.univ.filter (fun w : Fin (2 ^ 4) => firstSetBit 4 w.1 = 1)).card = 4 := by
  intro x r
  have hx : StrictMono x := fun a b h => Int.ofNat_lt.mpr h
  let t0 : ZipSegTree ℤ Unit :=
    .node 1 2 () (.node 0 0 () .nil () .nil) () (.node 2 1 () .nil () .nil)
  have ho : BSTOrdered t0 := by simp [t0, bstOrdered_node_iff, keys_node]
  have hz : ZipRankValid t0 := by simp [t0, zipRankValid_node, allRanks_node]
  have hent : t0.entries = Finset.univ.image (fun i : Fin 3 => (x i, r i)) := by
    ext q
    simp only [t0, entries_node, entries_nil, Finset.union_empty, Finset.mem_insert,
      Finset.mem_union, Finset.notMem_empty, or_false, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.exists_fin_succ, Fin.isValue]
    simp [x, r]
    tauto
  have h0 := (dynamic_matches_canonical hx r ho hz hent 0).1
  have h1 := dynamic_matches_canonical hx r ho hz hent 1
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; decide
  · rw [← h1.1]; decide
  · rw [← h1.2.2.2]; decide
  · decide
  · simpa using card_firstSetBit_eq (w := 4) (k := 1) (by omega)

end DynamicComplexityBridge

end Papers.arxiv_2004_03206
