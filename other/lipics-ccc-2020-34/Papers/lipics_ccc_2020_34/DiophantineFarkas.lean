module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Simultaneous Diophantine Approximation and Generalized Farkas Certificates

Formalization of Sections 2.3, 2.4, Lemma 22, and Remark 23 from Daniel Dadush and
Samarth Tiwari, "On the Complexity of Branching Proofs" (LIPIcs CCC 2020).

## Main results

- `simultaneous_diophantine_approx`, `exists_diophantineApprox`: Lemma 13 and existence of
  precision-`N` Diophantine approximations.
- `diophantineApprox_zero_coord`, `diophantineApprox_norm_le`: Remark 14.
- `empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert`, `exists_sparse_genFarkasCert`:
  Lemma 17 (existence and sparsity `≤ n + 1` of generalized Farkas certificates).
- `genFarkas_perturbed_empty`: Lemma 18 (perturbation lemma for generalized Farkas certificates).
- `diophantine_approx_impl`, `diophantine_approx_cases`: Lemma 22.
- `diophantine_flip_symmetry`: Remark 23.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-! ### Basic Norm and Rounding Helpers -/

theorem lInfNorm_neg {n : ℕ} (x : Fin n → ℝ) : lInfNorm (-x) = lInfNorm x := by
  apply le_antisymm
  · rw [lInfNorm_le_iff (lInfNorm_nonneg x)]
    intro i; simpa only [Pi.neg_apply, abs_neg] using abs_le_lInfNorm x i
  · rw [lInfNorm_le_iff (lInfNorm_nonneg (-x))]
    intro i; simpa only [Pi.neg_apply, abs_neg] using abs_le_lInfNorm (-x) i

theorem lInfNormInt_neg {n : ℕ} (a : Fin n → ℤ) : lInfNormInt (-a) = lInfNormInt a := by
  apply le_antisymm
  · rw [lInfNormInt_le_iff]
    intro i; simpa only [Pi.neg_apply, Int.natAbs_neg] using natAbs_le_lInfNormInt a i
  · rw [lInfNormInt_le_iff]
    intro i; simpa only [Pi.neg_apply, Int.natAbs_neg] using natAbs_le_lInfNormInt (-a) i

theorem lInfNorm_pos_of_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < lInfNorm a := by
  have ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_lInfNorm a i)

theorem exists_abs_eq_lInfNorm {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) :
    ∃ i : Fin n, |x i| = lInfNorm x := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ |x i|)
    Finset.univ_nonempty
  refine ⟨i₀, le_antisymm (abs_le_lInfNorm x i₀) ?_⟩
  rw [lInfNorm_le_iff (abs_nonneg _)]
  exact fun i ↦ hi₀ i (Finset.mem_univ i)

theorem lInfNorm_lt_iff {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ} {c : ℝ} :
    lInfNorm x < c ↔ ∀ i : Fin n, |x i| < c := by
  constructor
  · exact fun h i ↦ lt_of_le_of_lt (abs_le_lInfNorm x i) h
  · intro h
    obtain ⟨i₀, hi₀⟩ := exists_abs_eq_lInfNorm x
    exact hi₀ ▸ h i₀

theorem abs_dotProduct_le_lInfNorm_mul_l1Norm {n : ℕ} (u x : Fin n → ℝ) :
    |u ⬝ᵥ x| ≤ lInfNorm u * l1Norm x := by
  calc |u ⬝ᵥ x|
      = |∑ i : Fin n, u i * x i| := rfl
    _ ≤ ∑ i : Fin n, |u i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |u i| * |x i| := by
        congr 1; ext i; exact abs_mul _ _
    _ ≤ ∑ i : Fin n, lInfNorm u * |x i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_le_lInfNorm u i) (abs_nonneg _)
    _ = lInfNorm u * l1Norm x := by
        rw [← Finset.mul_sum]; rfl

private theorem abs_sub_round_le_abs_sub_int (x : ℝ) (k : ℤ) :
    |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
  by_cases h : |x - (k : ℝ)| < 1 / 2
  · have h1 : (k : ℝ) < x + 1 / 2 := by
      have := (abs_lt.mp h).1; linarith
    have h2 : x + 1 / 2 < (k : ℝ) + 1 := by
      have := (abs_lt.mp h).2; linarith
    have hfl : ⌊x + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt h1, h2⟩
    have hr : round x = k := by
      rw [round_eq, hfl]
    rw [hr]
  · push Not at h
    exact le_trans (abs_sub_round x) h

private theorem round_natAbs_le_of_abs_le {x : ℝ} {l : ℕ} (hx : |x| ≤ (l : ℝ)) :
    (round x).natAbs ≤ l := by
  have h1 : -(l : ℝ) ≤ x := (abs_le.mp hx).1
  have h2 : x ≤ (l : ℝ) := (abs_le.mp hx).2
  have hle : round x ≤ (l : ℤ) := by
    rw [round_eq]
    have : ⌊x + 1 / 2⌋ < (l : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  have hge : -(l : ℤ) ≤ round x := by
    rw [round_eq]
    exact Int.le_floor.mpr (by push_cast; linarith)
  omega

/-! ### Section 2.3: Simultaneous Diophantine Approximation (Lemma 13, Remark 14) -/

/-- Lemma 13: Dirichlet simultaneous Diophantine approximation for unit `ℓ∞`-norm vectors. -/
theorem simultaneous_diophantine_approx {n : ℕ} (a : Fin n → ℝ) (ha : lInfNorm a = 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ N ^ n ∧
      let a' : Fin n → ℤ := fun i ↦ round ((l : ℝ) * a i)
      lInfNorm (fun i ↦ (l : ℝ) * a i - (a' i : ℝ)) < 1 / (N : ℝ) ∧
      lInfNormInt a' = l ∧
      (∀ i : Fin n, a i = 0 → a' i = 0) := by
  have : Nonempty (Fin n) := by
    by_contra h
    have h0 : lInfNorm a ≤ 0 := (lInfNorm_le_iff le_rfl).mpr fun i ↦ absurd ⟨i⟩ h
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let box : Fin (N ^ n + 1) → (Fin n → Fin N) := fun k i ↦
    ⟨Nat.floor (Int.fract ((k.1 : ℝ) * a i) * (N : ℝ)), by
      have hfr : Int.fract ((k.1 : ℝ) * a i) < 1 := Int.fract_lt_one _
      have hmul : Int.fract ((k.1 : ℝ) * a i) * (N : ℝ) < (N : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))).mpr hmul⟩
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    simp [Fintype.card_pi]
  obtain ⟨k₁, k₂, hne_k, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne_k (Fin.ext h)
  obtain ⟨m₁, m₂, hm_lt, _hm_le, hm_eq⟩ :
      ∃ m₁ m₂ : Fin (N ^ n + 1), m₁.1 < m₂.1 ∧ m₂.1 ≤ N ^ n ∧ box m₁ = box m₂ := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact ⟨k₁, k₂, h, Nat.le_of_lt_succ k₂.2, hbox_eq⟩
    · exact ⟨k₂, k₁, h, Nat.le_of_lt_succ k₁.2, hbox_eq.symm⟩
  let l : ℕ := m₂.1 - m₁.1
  have hl_ge : 1 ≤ l := by omega
  have hl_le : l ≤ N ^ n := by omega
  refine ⟨l, hl_ge, hl_le, ?_, ?_, ?_⟩
  · rw [lInfNorm_lt_iff]
    intro i
    have hcoord : (box m₁ i).1 = (box m₂ i).1 := congrFun (congrArg (fun f j ↦ (f j).1) hm_eq) i
    set x₁ := Int.fract ((m₁.1 : ℝ) * a i)
    set x₂ := Int.fract ((m₂.1 : ℝ) * a i)
    have hfl₁ : (Nat.floor (x₁ * (N : ℝ)) : ℝ) ≤ x₁ * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have hfl₁' : x₁ * (N : ℝ) < (Nat.floor (x₁ * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl₂ : (Nat.floor (x₂ * (N : ℝ)) : ℝ) ≤ x₂ * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (Int.fract_nonneg _) (le_of_lt hNpos))
    have hfl₂' : x₂ * (N : ℝ) < (Nat.floor (x₂ * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_eq : (Nat.floor (x₁ * (N : ℝ)) : ℝ) = (Nat.floor (x₂ * (N : ℝ)) : ℝ) := by
      exact_mod_cast hcoord
    have habs_mul : |(x₂ - x₁) * (N : ℝ)| < 1 := by
      rw [sub_mul, abs_lt]
      constructor <;> linarith
    have habs_fr : |x₂ - x₁| < 1 / (N : ℝ) := by
      rw [abs_mul, abs_of_pos hNpos] at habs_mul
      exact (lt_div_iff₀ hNpos).mpr habs_mul
    have hl_cast : (l : ℝ) = (m₂.1 : ℝ) - (m₁.1 : ℝ) := by
      exact_mod_cast Nat.cast_sub (le_of_lt hm_lt)
    let k_int : ℤ := ⌊(m₂.1 : ℝ) * a i⌋ - ⌊(m₁.1 : ℝ) * a i⌋
    have hident : (l : ℝ) * a i - (k_int : ℝ) = x₂ - x₁ := by
      dsimp only [x₁, x₂, k_int]
      rw [Int.fract, Int.fract, hl_cast]
      push_cast
      ring
    calc |(l : ℝ) * a i - (round ((l : ℝ) * a i) : ℝ)|
        ≤ |(l : ℝ) * a i - (k_int : ℝ)| := abs_sub_round_le_abs_sub_int _ _
      _ = |x₂ - x₁| := by rw [hident]
      _ < 1 / (N : ℝ) := habs_fr
  · apply le_antisymm
    · rw [lInfNormInt_le_iff]
      intro i
      apply round_natAbs_le_of_abs_le
      have hai : |a i| ≤ 1 := ha ▸ abs_le_lInfNorm a i
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
      nlinarith
    · obtain ⟨i₀, hi₀⟩ := exists_abs_eq_lInfNorm a
      have hai₀ : |a i₀| = 1 := hi₀.trans ha
      have hnat : (round ((l : ℝ) * a i₀)).natAbs = l := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hai₀ with h1 | h1
        · rw [h1, mul_one, ← Int.cast_natCast l, round_intCast]
          exact Int.natAbs_natCast l
        · rw [h1, mul_neg_one, ← Int.cast_natCast l, ← Int.cast_neg, round_intCast,
            Int.natAbs_neg, Int.natAbs_natCast]
      calc l = (round ((l : ℝ) * a i₀)).natAbs := hnat.symm
        _ ≤ lInfNormInt (fun i ↦ round ((l : ℝ) * a i)) :=
          natAbs_le_lInfNormInt (fun i ↦ round ((l : ℝ) * a i)) i₀
  · intro i hi
    simp [hi]

/-- Definition 15 existence: every nonzero real vector admits a precision-`N` Diophantine
approximation for `N ≥ 1`. -/
theorem exists_diophantineApprox {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ a' : Fin n → ℤ, IsDiophantineApprox N a a' := by
  have hnorm_pos : 0 < lInfNorm a := lInfNorm_pos_of_ne_zero ha
  have : Nonempty (Fin n) := by
    by_contra h
    exact ha (funext fun i ↦ absurd ⟨i⟩ h)
  let u : Fin n → ℝ := fun i ↦ a i / lInfNorm a
  have hu : lInfNorm u = 1 := by
    apply le_antisymm
    · rw [lInfNorm_le_iff (by norm_num)]
      intro i
      rw [abs_div, abs_of_pos hnorm_pos]
      exact (div_le_one hnorm_pos).mpr (abs_le_lInfNorm a i)
    · obtain ⟨i₀, hi₀⟩ := exists_abs_eq_lInfNorm a
      have hu_i₀ : |u i₀| = 1 := by
        dsimp only [u]
        rw [abs_div, abs_of_pos hnorm_pos, hi₀, div_self (ne_of_gt hnorm_pos)]
      exact hu_i₀ ▸ abs_le_lInfNorm u i₀
  obtain ⟨l, hl_ge, hl_le, happrox, hnorm_eq, _⟩ := simultaneous_diophantine_approx u hu hN
  refine ⟨fun i ↦ round ((l : ℝ) * u i), ?_⟩
  rw [isDiophantineApprox_iff]
  refine ⟨hN, ha, ?_, ?_, ?_, ?_⟩
  · simpa only [hnorm_eq] using hl_ge
  · simpa only [hnorm_eq] using hl_le
  · intro i; simp only [hnorm_eq, u]
  · simpa only [hnorm_eq, u] using happrox

/-- Remark 14 (part 1): zero coordinates are preserved by Diophantine approximation. -/
theorem diophantineApprox_zero_coord {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') {i : Fin n} (hi : a i = 0) : a' i = 0 := by
  rw [isDiophantineApprox_iff] at h
  have hr := h.2.2.2.2.1 i
  rw [hi, zero_div, mul_zero, round_zero] at hr
  exact hr

/-- Remark 14 (part 2): `ℓ∞`-norm bound `1 ≤ ‖a'‖_∞ ≤ N^n`. -/
theorem diophantineApprox_norm_le {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') : 1 ≤ lInfNormInt a' ∧ lInfNormInt a' ≤ N ^ n := by
  rw [isDiophantineApprox_iff] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Helper for coordinate elimination: an `ℓ∞`-attaining coordinate of `a` is matched exactly
by its scaled Diophantine approximation. -/
theorem diophantineApprox_max_coord {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (h : IsDiophantineApprox N a a') {p : Fin n} (hp : |a p| = lInfNorm a) :
    a p - (lInfNorm a / (lInfNormInt a' : ℝ)) * (a' p : ℝ) = 0 := by
  rw [isDiophantineApprox_iff] at h
  obtain ⟨_, ha, hl_ge, _, hround, _⟩ := h
  have hnorm_pos : 0 < lInfNorm a := lInfNorm_pos_of_ne_zero ha
  have hl_pos : (0 : ℝ) < (lInfNormInt a' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hpm := abs_eq (le_of_lt hnorm_pos) |>.mp hp
  have hr := hround p
  rcases hpm with hpos | hneg
  · rw [hpos, div_self (ne_of_gt hnorm_pos), mul_one, ← Int.cast_natCast (lInfNormInt a'),
      round_intCast] at hr
    rw [hpos, hr, Int.cast_natCast, div_mul_cancel₀ _ (ne_of_gt hl_pos), sub_self]
  · rw [hneg, neg_div, div_self (ne_of_gt hnorm_pos), mul_neg_one,
      ← Int.cast_natCast (lInfNormInt a'), ← Int.cast_neg, round_intCast] at hr
    rw [hneg, hr, Int.cast_neg, Int.cast_natCast, mul_neg,
      div_mul_cancel₀ _ (ne_of_gt hl_pos), sub_self]

/-- Negating a vector negates its precision-`N` Diophantine approximation whenever `2 ≤ N`. -/
theorem diophantineApprox_neg {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (hN2 : 2 ≤ N) (h : IsDiophantineApprox N a a') :
    IsDiophantineApprox N (-a) (-a') := by
  rw [isDiophantineApprox_iff] at h ⊢
  obtain ⟨hN, ha, hl_ge, hl_le, _, herr⟩ := h
  have : Nonempty (Fin n) := by
    by_contra hne
    exact ha (funext fun i ↦ absurd ⟨i⟩ hne)
  have herr' : ∀ i : Fin n,
      |(lInfNormInt a' : ℝ) * (a i / lInfNorm a) - (a' i : ℝ)| < 1 / (N : ℝ) :=
    lInfNorm_lt_iff.mp herr
  have hinv_le : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    exact one_div_le_one_div_of_le (by norm_num) h2
  refine ⟨hN, neg_ne_zero.mpr ha, ?_, ?_, ?_, ?_⟩
  · simpa only [lInfNormInt_neg] using hl_ge
  · simpa only [lInfNormInt_neg] using hl_le
  · intro i
    rw [lInfNormInt_neg, lInfNorm_neg, Pi.neg_apply, Pi.neg_apply]
    have hi : |(lInfNormInt a' : ℝ) * (a i / lInfNorm a) - (a' i : ℝ)| < 1 / 2 :=
      lt_of_lt_of_le (herr' i) hinv_le
    have h1 : (-(a' i) : ℝ) < (lInfNormInt a' : ℝ) * (-a i / lInfNorm a) + 1 / 2 := by
      have := (abs_lt.mp hi).2; rw [neg_div, mul_neg]; linarith
    have h2 : (lInfNormInt a' : ℝ) * (-a i / lInfNorm a) + 1 / 2 < (-(a' i) : ℝ) + 1 := by
      have := (abs_lt.mp hi).1; rw [neg_div, mul_neg]; linarith
    have hfl : ⌊(lInfNormInt a' : ℝ) * (-a i / lInfNorm a) + 1 / 2⌋ = -(a' i) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨le_of_lt h1, h2⟩
    rw [round_eq, hfl]
  · rw [lInfNormInt_neg, lInfNorm_neg, lInfNorm_lt_iff]
    intro i
    simp only [Pi.neg_apply, Int.cast_neg]
    have hrew : (lInfNormInt a' : ℝ) * (-a i / lInfNorm a) - -(a' i : ℝ) =
        -((lInfNormInt a' : ℝ) * (a i / lInfNorm a) - (a' i : ℝ)) := by ring
    rw [hrew, abs_neg]
    exact herr' i

/-! ### Section 2.4: Generalized Farkas Certificates (Lemma 17 and Lemma 18) -/

private theorem sum_lam_mul_sub_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b lam : Fin m → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin m, lam i * ((A *ᵥ x) i - b i) = (Aᵀ *ᵥ lam) ⬝ᵥ x - lam ⬝ᵥ b := by
  have h1 : ∑ i : Fin m, lam i * ((A *ᵥ x) i - b i) =
      (∑ i : Fin m, lam i * (A *ᵥ x) i) - (∑ i : Fin m, lam i * b i) := by
    rw [← Finset.sum_sub_distrib]
    congr 1; ext i; ring
  rw [h1]
  have h2 : ∑ i : Fin m, lam i * (A *ᵥ x) i = (Aᵀ *ᵥ lam) ⬝ᵥ x := by
    change lam ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ lam) ⬝ᵥ x
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [h2]; rfl

/-- Conic Carathéodory theorem: every nonnegative linear combination of vectors in `ℝ^d` can be
rewritten as a nonnegative linear combination supported on at most `d` indices. -/
private theorem conic_caratheodory {d m : ℕ} (v : Fin m → (Fin d → ℝ)) :
    ∀ (k : ℕ) (lam : Fin m → ℝ),
      (∀ i, 0 ≤ lam i) →
      (Finset.univ.filter fun i ↦ lam i ≠ 0).card ≤ k →
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧
        (∑ i : Fin m, μ i • v i = ∑ i : Fin m, lam i • v i) ∧
        (Finset.univ.filter fun i ↦ μ i ≠ 0).card ≤ d := by
  intro k
  induction k with
  | zero =>
    intro lam hlam hcard
    exact ⟨lam, hlam, rfl, le_trans hcard (Nat.zero_le d)⟩
  | succ k ih =>
    intro lam hlam hcard
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ lam i ≠ 0
    by_cases hle : S.card ≤ d
    · exact ⟨lam, hlam, rfl, hle⟩
    · push Not at hle
      have hdep : ¬ LinearIndependent ℝ (fun i : S ↦ v i.1) := by
        intro hind
        have hfin := hind.fintype_card_le_finrank
        rw [Module.finrank_fin_fun, Fintype.card_coe] at hfin
        omega
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨g, hsum_g, j_ne, hj_ne⟩ := hdep
      let c₀ : Fin m → ℝ := fun i ↦ if hi : i ∈ S then g ⟨i, hi⟩ else 0
      have hc₀_sum : ∑ i : Fin m, c₀ i • v i = 0 := by
        calc ∑ i : Fin m, c₀ i • v i
            = ∑ i ∈ S, c₀ i • v i := by
              refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
              simp [c₀, hi]
          _ = ∑ i : S, g i • v i.1 := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [c₀, i.2]
          _ = 0 := hsum_g
      have hc₀_zero_out : ∀ i ∉ S, c₀ i = 0 := fun i hi ↦ by simp [c₀, hi]
      have hc₀_ne : c₀ j_ne.1 ≠ 0 := by simp [c₀, j_ne.2, hj_ne]
      obtain ⟨c, hc_sum, hc_out, j_pos, hj_S, hj_pos⟩ :
          ∃ c : Fin m → ℝ, (∑ i : Fin m, c i • v i = 0) ∧ (∀ i ∉ S, c i = 0) ∧
            ∃ j ∈ S, 0 < c j := by
        rcases lt_or_gt_of_ne hc₀_ne with hneg | hpos
        · refine ⟨-c₀, ?_, fun i hi ↦ by simp [hc₀_zero_out i hi], j_ne.1, j_ne.2, by simp [hneg]⟩
          simp [hc₀_sum]
        · exact ⟨c₀, hc₀_sum, hc₀_zero_out, j_ne.1, j_ne.2, hpos⟩
      let P : Finset (Fin m) := S.filter fun i ↦ 0 < c i
      have hP_ne : P.Nonempty := ⟨j_pos, Finset.mem_filter.mpr ⟨hj_S, hj_pos⟩⟩
      obtain ⟨i₀, hi₀_P, hi₀_min⟩ := Finset.exists_min_image P (fun i ↦ lam i / c i) hP_ne
      have hi₀_S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_P).1
      have hci₀_pos : 0 < c i₀ := (Finset.mem_filter.mp hi₀_P).2
      have hlam_i₀_pos : 0 < lam i₀ :=
        lt_of_le_of_ne (hlam i₀) (Ne.symm (Finset.mem_filter.mp hi₀_S).2)
      let t : ℝ := lam i₀ / c i₀
      have ht_pos : 0 < t := div_pos hlam_i₀_pos hci₀_pos
      let lam' : Fin m → ℝ := fun i ↦ lam i - t * c i
      have hlam'_nonneg : ∀ i, 0 ≤ lam' i := by
        intro i
        dsimp only [lam']
        by_cases hiS : i ∈ S
        · by_cases hci : 0 < c i
          · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨hiS, hci⟩
            have hle_t : t ≤ lam i / c i := hi₀_min i hiP
            have : t * c i ≤ lam i := (le_div_iff₀ hci).mp hle_t
            linarith
          · push Not at hci
            have : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hci
            linarith [hlam i]
        · have hli : lam i = 0 := by
            by_contra hne
            exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hli, hc_out i hiS, mul_zero, sub_zero]
      have hlam'_sum : ∑ i : Fin m, lam' i • v i = ∑ i : Fin m, lam i • v i := by
        have hsub : ∑ i : Fin m, lam' i • v i =
            (∑ i : Fin m, lam i • v i) - t • ∑ i : Fin m, c i • v i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [lam']
          rw [sub_smul, mul_smul]
        rw [hsub, hc_sum, smul_zero, sub_zero]
      have hS'_sub : (Finset.univ.filter fun i ↦ lam' i ≠ 0) ⊆ S.erase i₀ := by
        intro i hi
        have hli' : lam' i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hne_i₀ : i ≠ i₀ := by
          intro heq
          subst heq
          apply hli'
          dsimp only [lam', t]
          rw [div_mul_cancel₀ _ (ne_of_gt hci₀_pos), sub_self]
        have hiS : i ∈ S := by
          by_contra hnot
          apply hli'
          have hli : lam i = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [lam', hli, hc_out i hnot]
        exact Finset.mem_erase.mpr ⟨hne_i₀, hiS⟩
      have hcard' : (Finset.univ.filter fun i ↦ lam' i ≠ 0).card ≤ k := by
        have h1 := Finset.card_le_card hS'_sub
        rw [Finset.card_erase_of_mem hi₀_S] at h1
        have hS_le : S.card ≤ k + 1 := hcard
        omega
      obtain ⟨μ, hμ_nonneg, hμ_sum, hμ_card⟩ := ih lam' hlam'_nonneg hcard'
      exact ⟨μ, hμ_nonneg, hμ_sum.trans hlam'_sum, hμ_card⟩

/-- Lemma 17 (part 1): For compact convex `K ⊆ ℝ^n` and polyhedron `P = {x | Ax ≤ b}`,
`K ∩ P = ∅` if and only if a generalized Farkas certificate exists. -/
theorem empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert {m n : ℕ}
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    K ∩ A.halfspacePolyhedron b = ∅ ↔ ∃ lam : Fin m → ℝ, IsGenFarkasCert K A b lam := by
  constructor
  · intro hEmpty
    by_cases hKne : K.Nonempty
    · by_cases hPne : (A.halfspacePolyhedron b).Nonempty
      · have hdisj : Disjoint K (A.halfspacePolyhedron b) :=
          Set.disjoint_iff_inter_eq_empty.mpr hEmpty
        obtain ⟨f, u, v, hfK, huv, hfP⟩ :=
          geometric_hahn_banach_compact_closed hK_conv hK_comp
            (Matrix.convex_halfspacePolyhedron A b) (Matrix.isClosed_halfspacePolyhedron A b) hdisj
        let c : Fin n → ℝ := fun j ↦ -f (Pi.single j 1)
        have hf_eq : ∀ x : Fin n → ℝ, -f x = c ⬝ᵥ x := by
          intro x
          have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
            ext j; simp [Pi.single_apply]
          conv_lhs => rw [hx, map_sum]
          rw [← Finset.sum_neg_distrib]
          change ∑ j : Fin n, -(f (x j • Pi.single j 1)) = ∑ j : Fin n, (-f (Pi.single j 1)) * x j
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]; ring
        have hP_le : ∀ x : Fin n → ℝ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ -v := by
          intro x hx
          have hfx := hfP x hx
          rw [← hf_eq x]
          linarith
        obtain ⟨lam, hlam_nonneg, hlam_A, hlam_b⟩ :=
          (Matrix.farkas_affine hPne c (-v)).mp hP_le
        refine ⟨lam, ?_⟩
        rw [isGenFarkasCert_iff]
        refine ⟨fun i ↦ hlam_nonneg i, v - u, by linarith, fun x hxK ↦ ?_⟩
        rw [sum_lam_mul_sub_eq, hlam_A, ← hf_eq x]
        have hfx := hfK x hxK
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hPne
        have hno : ¬ ∃ x : Fin n → ℝ, A *ᵥ x ≤ b := by
          rintro ⟨x, hx⟩
          have : x ∈ A.halfspacePolyhedron b := hx
          rw [hPne] at this
          exact this
        have hdual := (Matrix.exists_mulVec_le_iff_not_exists_dual A b).not.mp hno
        push Not at hdual
        obtain ⟨lam, hlam_nonneg, hlam_A, hlam_b⟩ := hdual
        refine ⟨lam, ?_⟩
        rw [isGenFarkasCert_iff]
        refine ⟨fun i ↦ hlam_nonneg i, -(lam ⬝ᵥ b), by linarith, fun x _ ↦ ?_⟩
        rw [sum_lam_mul_sub_eq, hlam_A, zero_dotProduct, zero_sub]
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨0, ?_⟩
      rw [isGenFarkasCert_iff]
      exact ⟨fun _ ↦ le_rfl, 1, by norm_num, fun x hx ↦ by rw [hKne] at hx; exact hx.elim⟩
  · rintro ⟨lam, hcert⟩
    rw [isGenFarkasCert_iff] at hcert
    obtain ⟨hlam_nonneg, δ, hδ_pos, hδ⟩ := hcert
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxK hxP
    have hle : ∑ i : Fin m, lam i * ((A *ᵥ x) i - b i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hxi : (A *ᵥ x) i ≤ b i := hxP i
      exact mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (sub_nonpos.mpr hxi)
    linarith [hδ x hxK]

/-- Lemma 17 (part 2): Whenever `K ∩ {x | Ax ≤ b} = ∅` for compact convex `K ⊆ ℝ^n`, there exists
a generalized Farkas certificate with at most `n + 1` nonzero coordinates. -/
theorem exists_sparse_genFarkasCert {m n : ℕ}
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hEmpty : K ∩ A.halfspacePolyhedron b = ∅) :
    ∃ lam : Fin m → ℝ, IsGenFarkasCert K A b lam ∧
      (Finset.univ.filter fun j : Fin m ↦ lam j ≠ 0).card ≤ n + 1 := by
  obtain ⟨lam, hcert⟩ :=
    (empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert hK_comp hK_conv A b).mp hEmpty
  rw [isGenFarkasCert_iff] at hcert
  obtain ⟨hlam_nonneg, δ, hδ_pos, hδ⟩ := hcert
  let v : Fin m → (Fin (n + 1) → ℝ) := fun i ↦ Fin.snoc (fun j : Fin n ↦ A i j) (b i)
  obtain ⟨μ, hμ_nonneg, hμ_sum, hμ_card⟩ :=
    conic_caratheodory v m lam hlam_nonneg (by
      calc (Finset.univ.filter fun i : Fin m ↦ lam i ≠ 0).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp)
  have hA_eq : Aᵀ *ᵥ μ = Aᵀ *ᵥ lam := by
    ext j
    have hj := congrFun hμ_sum j.castSucc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Fin.snoc_castSucc] at hj
    simpa [mulVec, dotProduct, transpose_apply, mul_comm] using hj
  have hb_eq : μ ⬝ᵥ b = lam ⬝ᵥ b := by
    have hlast := congrFun hμ_sum (Fin.last n)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Fin.snoc_last] at hlast
    exact hlast
  refine ⟨μ, ?_, hμ_card⟩
  rw [isGenFarkasCert_iff]
  refine ⟨hμ_nonneg, δ, hδ_pos, fun x hxK ↦ ?_⟩
  rw [sum_lam_mul_sub_eq, hA_eq, hb_eq, ← sum_lam_mul_sub_eq]
  exact hδ x hxK

/-- Lemma 18: Perturbation lemma for generalized Farkas certificates. If `K ∩ {Ax ≤ b} = ∅`,
then for any perturbation `ε ∈ ℝ^m`, either `K ∩ {Ax ≤ b + ε} = ∅` or some coordinate `j` with
`ε j > 0` can be tightened by `(n + 1) * ε j` to restore infeasibility. -/
theorem genFarkas_perturbed_empty {m n : ℕ}
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (A : Matrix (Fin m) (Fin n) ℝ) (b ε : Fin m → ℝ)
    (hEmpty : K ∩ A.halfspacePolyhedron b = ∅) :
    K ∩ A.halfspacePolyhedron (b + ε) = ∅ ∨
      ∃ j : Fin m, 0 < ε j ∧
        K ∩ A.halfspacePolyhedron (b + ε - ((n + 1 : ℝ) * ε j) • Pi.single j 1) = ∅ := by
  by_cases hPert : K ∩ A.halfspacePolyhedron (b + ε) = ∅
  · exact Or.inl hPert
  · right
    obtain ⟨lam, hcert, hcard⟩ := exists_sparse_genFarkasCert hK_comp hK_conv A b hEmpty
    rw [isGenFarkasCert_iff] at hcert
    obtain ⟨hlam_nonneg, δ, hδ_pos, hδ⟩ := hcert
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ lam j ≠ 0
    have hex_pos : ∃ j ∈ S, 0 < lam j * ε j := by
      by_contra hno
      push Not at hno
      have hsum_le : ∑ j : Fin m, lam j * ε j ≤ 0 := by
        refine Finset.sum_nonpos fun j _ ↦ ?_
        by_cases hj : j ∈ S
        · exact hno j hj
        · have hlj : lam j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          rw [hlj, zero_mul]
      have hcert_eps : IsGenFarkasCert K A (b + ε) lam := by
        rw [isGenFarkasCert_iff]
        refine ⟨hlam_nonneg, δ, hδ_pos, fun x hxK ↦ ?_⟩
        have hrew : ∑ j : Fin m, lam j * ((A *ᵥ x) j - (b + ε) j) =
            (∑ j : Fin m, lam j * ((A *ᵥ x) j - b j)) - ∑ j : Fin m, lam j * ε j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.add_apply]; ring
        rw [hrew]
        linarith [hδ x hxK]
      exact hPert ((empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert
        hK_comp hK_conv A (b + ε)).mpr ⟨lam, hcert_eps⟩)
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj, _⟩ := hex_pos
      exact ⟨j, hj⟩
    obtain ⟨j₀, hj₀_S, hj₀_max⟩ := Finset.exists_max_image S (fun j ↦ lam j * ε j) hS_ne
    have hprod_pos : 0 < lam j₀ * ε j₀ := by
      obtain ⟨j, hj, hpos⟩ := hex_pos
      exact lt_of_lt_of_le hpos (hj₀_max j hj)
    have hlam_j₀_pos : 0 < lam j₀ :=
      lt_of_le_of_ne (hlam_nonneg j₀) (Ne.symm (Finset.mem_filter.mp hj₀_S).2)
    have hε_j₀_pos : 0 < ε j₀ := pos_of_mul_pos_right hprod_pos (le_of_lt hlam_j₀_pos)
    refine ⟨j₀, hε_j₀_pos, ?_⟩
    apply (empty_inter_halfspacePolyhedron_iff_exists_genFarkasCert hK_comp hK_conv A _).mpr
    refine ⟨lam, ?_⟩
    rw [isGenFarkasCert_iff]
    refine ⟨hlam_nonneg, δ, hδ_pos, fun x hxK ↦ ?_⟩
    have hsingle_sum :
        ∑ j : Fin m, lam j * (((n + 1 : ℝ) * ε j₀) • Pi.single j₀ (1 : ℝ)) j =
          (n + 1 : ℝ) * (lam j₀ * ε j₀) := by
      rw [Finset.sum_eq_single j₀]
      · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; ring
      · intro j _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hsum_eps : ∑ j : Fin m, lam j * ε j ≤ (n + 1 : ℝ) * (lam j₀ * ε j₀) := by
      calc ∑ j : Fin m, lam j * ε j
          = ∑ j ∈ S, lam j * ε j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
            have hlj : lam j = 0 := by
              by_contra hne
              exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            rw [hlj, zero_mul]
        _ ≤ ∑ _j ∈ S, lam j₀ * ε j₀ := Finset.sum_le_sum fun j hj ↦ hj₀_max j hj
        _ = (S.card : ℝ) * (lam j₀ * ε j₀) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n + 1 : ℝ) * (lam j₀ * ε j₀) := by
            have hcard_r : (S.card : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcard_r (le_of_lt hprod_pos)
    let rhs : Fin m → ℝ := b + ε - ((n + 1 : ℝ) * ε j₀) • Pi.single j₀ (1 : ℝ)
    have hrew :
        ∑ j : Fin m, lam j * ((A *ᵥ x) j - rhs j) =
          (∑ j : Fin m, lam j * ((A *ᵥ x) j - b j)) - (∑ j : Fin m, lam j * ε j) +
            ∑ j : Fin m, lam j * (((n + 1 : ℝ) * ε j₀) • Pi.single j₀ (1 : ℝ)) j := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [rhs, Pi.sub_apply, Pi.add_apply]; ring
    change δ ≤ ∑ j : Fin m, lam j * ((A *ᵥ x) j - rhs j)
    rw [hrew, hsingle_sum]
    linarith [hδ x hxK]

/-! ### Lemma 22 and Remark 23: Diophantine Approximation Implications and Domination -/

/-- Lemma 22 (part i): Halfspace implications on `l1Ball R` induced by a precision-`N`
Diophantine approximation `a'` of `a`, with scale factor `α = ‖a‖_∞ / ‖a'‖_∞`. -/
theorem diophantine_approx_impl {n R N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (hApprox : IsDiophantineApprox N a a') (b' : ℝ) :
    let α := lInfNorm a / (lInfNormInt a' : ℝ)
    (∀ x ∈ l1Ball (R : ℝ), intVec a' ⬝ᵥ x ≤ b' →
      a ⬝ᵥ x ≤ α * (b' + (R : ℝ) / (N : ℝ))) ∧
    (∀ x ∈ l1Ball (R : ℝ), b' ≤ intVec a' ⬝ᵥ x →
      α * (b' - (R : ℝ) / (N : ℝ)) ≤ a ⬝ᵥ x) := by
  rw [isDiophantineApprox_iff] at hApprox
  obtain ⟨hN, ha, hl_ge, _, _, herr⟩ := hApprox
  have hnorm_pos : 0 < lInfNorm a := lInfNorm_pos_of_ne_zero ha
  have hl_pos : (0 : ℝ) < (lInfNormInt a' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let α : ℝ := lInfNorm a / (lInfNormInt a' : ℝ)
  have hα_pos : 0 < α := div_pos hnorm_pos hl_pos
  have hdiff_eq : (fun i : Fin n ↦ a i / α - (a' i : ℝ)) =
      fun i : Fin n ↦ (lInfNormInt a' : ℝ) * (a i / lInfNorm a) - (a' i : ℝ) := by
    ext i
    dsimp only [α]
    field_simp [ne_of_gt hnorm_pos, ne_of_gt hl_pos]
  have herr_α : lInfNorm (fun i : Fin n ↦ a i / α - (a' i : ℝ)) < 1 / (N : ℝ) := by
    rwa [hdiff_eq]
  have hbound : ∀ x ∈ l1Ball (R : ℝ), |(a ⬝ᵥ x) / α - intVec a' ⬝ᵥ x| ≤ (R : ℝ) / (N : ℝ) := by
    intro x hx
    have hdot : (a ⬝ᵥ x) / α - intVec a' ⬝ᵥ x =
        (fun i : Fin n ↦ a i / α - (a' i : ℝ)) ⬝ᵥ x := by
      simp only [dotProduct, intVec_apply, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot]
    calc |(fun i : Fin n ↦ a i / α - (a' i : ℝ)) ⬝ᵥ x|
        ≤ lInfNorm (fun i : Fin n ↦ a i / α - (a' i : ℝ)) * l1Norm x :=
          abs_dotProduct_le_lInfNorm_mul_l1Norm _ _
      _ ≤ (1 / (N : ℝ)) * (R : ℝ) := by
          have h1 : lInfNorm (fun i : Fin n ↦ a i / α - (a' i : ℝ)) ≤ 1 / (N : ℝ) :=
            le_of_lt herr_α
          have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          exact mul_le_mul h1 hx (l1Norm_nonneg x) hN_nn
      _ = (R : ℝ) / (N : ℝ) := by ring
  constructor
  · intro x hx hle
    have h1 := (abs_le.mp (hbound x hx)).2
    have h2 : (a ⬝ᵥ x) / α ≤ b' + (R : ℝ) / (N : ℝ) := by linarith
    exact (div_le_iff₀ hα_pos).mp h2 |>.trans_eq (mul_comm _ _)
  · intro x hx hge
    have h1 := (abs_le.mp (hbound x hx)).1
    have h2 : b' - (R : ℝ) / (N : ℝ) ≤ (a ⬝ᵥ x) / α := by linarith
    have h3 := (le_div_iff₀ hα_pos).mp h2
    linarith [mul_comm α (b' - (R : ℝ) / (N : ℝ))]

/-- Remark 23 / Lemma 22 (ii): `(a', b')` is `R`-non-dominating for `(a, b)` at precision `N`. -/
def IsRNonDominating {n : ℕ} (N R : ℕ) (a : Fin n → ℝ) (b : ℝ)
    (a' : Fin n → ℤ) (b' : ℤ) : Prop :=
  -(R : ℝ) * lInfNorm a - 1 < b ∧ b < (R : ℝ) * lInfNorm a ∧
  b'.natAbs ≤ R * lInfNormInt a' ∧
  (Set.Ioo b (b + 1) ∩
    Set.Icc ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) - (R : ℝ) / (N : ℝ)))
            ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))).Nonempty

theorem isRNonDominating_iff {n : ℕ} {N R : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {a' : Fin n → ℤ} {b' : ℤ} :
    IsRNonDominating N R a b a' b' ↔
      -(R : ℝ) * lInfNorm a - 1 < b ∧ b < (R : ℝ) * lInfNorm a ∧
      b'.natAbs ≤ R * lInfNormInt a' ∧
      (Set.Ioo b (b + 1) ∩
        Set.Icc ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) - (R : ℝ) / (N : ℝ)))
                ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) +
                  (R : ℝ) / (N : ℝ)))).Nonempty := by
  unfold IsRNonDominating; rfl

/-- Remark 23 / Lemma 22 (ii): `(a', b')` `R`-dominates `(a, b)` at precision `N`. -/
def IsRDominating {n : ℕ} (N R : ℕ) (a : Fin n → ℝ) (b : ℝ)
    (a' : Fin n → ℤ) (b' : ℤ) : Prop :=
  ((-(R * lInfNormInt a' : ℤ) ≤ b' ∧ b' ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
    Set.Ioo b (b + 1) ⊆
      Set.Ioo ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))
              ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) + 1 - (R : ℝ) / (N : ℝ)))) ∨
   ((R : ℝ) * lInfNorm a ≤ b ∧ b' = (R * lInfNormInt a' : ℤ)) ∨
   (b + 1 ≤ -(R : ℝ) * lInfNorm a ∧ b' = -(R * lInfNormInt a' : ℤ) - 1))

theorem isRDominating_iff {n : ℕ} {N R : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {a' : Fin n → ℤ} {b' : ℤ} :
    IsRDominating N R a b a' b' ↔
      ((-(R * lInfNormInt a' : ℤ) ≤ b' ∧ b' ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
        Set.Ioo b (b + 1) ⊆
          Set.Ioo ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))
                  ((lInfNorm a / (lInfNormInt a' : ℝ)) * ((b' : ℝ) + 1 - (R : ℝ) / (N : ℝ)))) ∨
       ((R : ℝ) * lInfNorm a ≤ b ∧ b' = (R * lInfNormInt a' : ℤ)) ∨
       (b + 1 ≤ -(R : ℝ) * lInfNorm a ∧ b' = -(R * lInfNormInt a' : ℤ) - 1)) := by
  unfold IsRDominating; rfl

private theorem nonempty_Ioo_inter_Icc_iff {b L U : ℝ} (hLU : L ≤ U) :
    (Set.Ioo b (b + 1) ∩ Set.Icc L U).Nonempty ↔ L < b + 1 ∧ b < U := by
  constructor
  · rintro ⟨x, ⟨hbx, hxb1⟩, ⟨hLx, hxU⟩⟩
    exact ⟨lt_of_le_of_lt hLx hxb1, lt_of_lt_of_le hbx hxU⟩
  · rintro ⟨hL, hU⟩
    by_cases heq : L = U
    · exact ⟨L, ⟨by linarith, hL⟩, ⟨le_rfl, le_of_eq heq⟩⟩
    · have hlt : L < U := lt_of_le_of_ne hLU heq
      let x := (max b L + min (b + 1) U) / 2
      have hmax_lt_min : max b L < min (b + 1) U := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by linarith, hU⟩, ⟨hL, hlt⟩⟩
      refine ⟨x, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [x]
      · exact lt_of_le_of_lt (le_max_left b L) (by linarith)
      · exact lt_of_lt_of_le (by linarith) (min_le_left (b + 1) U)
      · exact le_trans (le_max_right b L) (by linarith)
      · exact le_trans (by linarith) (min_le_right (b + 1) U)

private theorem Ioo_subset_Ioo_iff_of_unit {b L U : ℝ} :
    Set.Ioo b (b + 1) ⊆ Set.Ioo L U ↔ L ≤ b ∧ b + 1 ≤ U := by
  constructor
  · intro hsub
    constructor
    · by_contra hgt
      push Not at hgt
      let x := min (b + 1 / 2) ((b + L) / 2)
      have hx : x ∈ Set.Ioo b (b + 1) := by
        refine ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hxL := (hsub hx).1
      have : x ≤ (b + L) / 2 := min_le_right _ _
      linarith
    · by_contra hlt
      push Not at hlt
      let x := max (b + 1 / 2) ((U + (b + 1)) / 2)
      have hx : x ∈ Set.Ioo b (b + 1) := by
        refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      have hxU := (hsub hx).2
      have : (U + (b + 1)) / 2 ≤ x := le_max_right _ _
      linarith
  · rintro ⟨hL, hU⟩ x ⟨hbx, hxb1⟩
    exact ⟨lt_of_le_of_lt hL hbx, lt_of_lt_of_le hxb1 hU⟩

theorem isRNonDominating_natAbs_le {n N R : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {a' : Fin n → ℤ} {b' : ℤ} (h : IsRNonDominating N R a b a' b') :
    b'.natAbs ≤ R * lInfNormInt a' + 1 := by
  rw [isRNonDominating_iff] at h
  have := h.2.2.1
  omega

theorem isRDominating_natAbs_le {n N R : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {a' : Fin n → ℤ} {b' : ℤ} (h : IsRDominating N R a b a' b') :
    b'.natAbs ≤ R * lInfNormInt a' + 1 := by
  rw [isRDominating_iff] at h
  rcases h with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- Lemma 22 (part ii, implication clause): In the `R`-dominating case, the integer disjunction
`(a' · x ≤ b' ∨ a' · x ≥ b' + 1)` implies `(a · x ≤ b ∨ a · x ≥ b + 1)` on `l1Ball R`. -/
theorem isRDominating_impl {n R N : ℕ} {a : Fin n → ℝ} {b : ℝ} {a' : Fin n → ℤ} {b' : ℤ}
    (hApprox : IsDiophantineApprox N a a') (hDom : IsRDominating N R a b a' b') :
    (∀ x ∈ l1Ball (R : ℝ), intVec a' ⬝ᵥ x ≤ (b' : ℝ) → a ⬝ᵥ x ≤ b) ∧
    (∀ x ∈ l1Ball (R : ℝ), (b' : ℝ) + 1 ≤ intVec a' ⬝ᵥ x → b + 1 ≤ a ⬝ᵥ x) := by
  rw [isRDominating_iff] at hDom
  rcases hDom with ⟨_, _, hsub⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩
  · obtain ⟨hL, hU⟩ := Ioo_subset_Ioo_iff_of_unit.mp hsub
    have ⟨himp1, _⟩ := diophantine_approx_impl (R := R) hApprox (b' : ℝ)
    have ⟨_, himp2⟩ := diophantine_approx_impl (R := R) hApprox ((b' : ℝ) + 1)
    constructor
    · intro x hx hle
      exact le_trans (himp1 x hx hle) hL
    · intro x hx hge
      have hge' := himp2 x hx hge
      linarith
  · constructor
    · intro x hx _
      have habs := abs_dotProduct_le_lInfNorm_mul_l1Norm a x
      have h1 : a ⬝ᵥ x ≤ lInfNorm a * l1Norm x := le_trans (le_abs_self _) habs
      have h2 : lInfNorm a * l1Norm x ≤ lInfNorm a * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hx (lInfNorm_nonneg a)
      linarith
    · intro x hx hge
      have habs := abs_dotProduct_le_lInfNorm_mul_l1Norm (intVec a') x
      have h1 : intVec a' ⬝ᵥ x ≤ lInfNorm (intVec a') * l1Norm x :=
        le_trans (le_abs_self _) habs
      rw [lInfNorm_intVec] at h1
      have h2 : (lInfNormInt a' : ℝ) * l1Norm x ≤ (lInfNormInt a' : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      push_cast at hge
      linarith
  · constructor
    · intro x hx hle
      have habs := abs_dotProduct_le_lInfNorm_mul_l1Norm (intVec a') x
      have h1 : -(lInfNorm (intVec a') * l1Norm x) ≤ intVec a' ⬝ᵥ x := (abs_le.mp habs).1
      rw [lInfNorm_intVec] at h1
      have h2 : (lInfNormInt a' : ℝ) * l1Norm x ≤ (lInfNormInt a' : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      push_cast at hle
      linarith
    · intro x hx _
      have habs := abs_dotProduct_le_lInfNorm_mul_l1Norm a x
      have h1 : -(lInfNorm a * l1Norm x) ≤ a ⬝ᵥ x := (abs_le.mp habs).1
      have h2 : lInfNorm a * l1Norm x ≤ lInfNorm a * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hx (lInfNorm_nonneg a)
      linarith

/-- Lemma 22 (part ii): When `R / N < 1 / 4` and `α = ‖a‖_∞ / ‖a'‖_∞ ≥ 2`, there is a unique
integer `b'` falling into exactly one of the `R`-non-dominating or `R`-dominating cases, and in
the `R`-dominating case the corresponding `⇒_R` implications hold. -/
theorem diophantine_approx_cases {n R N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (hApprox : IsDiophantineApprox N a a')
    (hRN : (R : ℝ) / (N : ℝ) < 1 / 4)
    (hα : 2 ≤ lInfNorm a / (lInfNormInt a' : ℝ))
    (b : ℝ) :
    ((∃! b' : ℤ, IsRNonDominating N R a b a' b') ∧
      ¬ ∃ b' : ℤ, IsRDominating N R a b a' b') ∨
    ((∃! b' : ℤ, IsRDominating N R a b a' b') ∧
      (¬ ∃ b' : ℤ, IsRNonDominating N R a b a' b') ∧
      ∀ b' : ℤ, IsRDominating N R a b a' b' →
        (∀ x ∈ l1Ball (R : ℝ), intVec a' ⬝ᵥ x ≤ (b' : ℝ) → a ⬝ᵥ x ≤ b) ∧
        (∀ x ∈ l1Ball (R : ℝ), (b' : ℝ) + 1 ≤ intVec a' ⬝ᵥ x → b + 1 ≤ a ⬝ᵥ x)) := by
  have hApprox' := hApprox
  rw [isDiophantineApprox_iff] at hApprox'
  obtain ⟨hN, ha, hl_ge, _, _, _⟩ := hApprox'
  have hnorm_pos : 0 < lInfNorm a := lInfNorm_pos_of_ne_zero ha
  have hl_pos : (0 : ℝ) < (lInfNormInt a' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set α : ℝ := lInfNorm a / (lInfNormInt a' : ℝ)
  have _hα_pos : 0 < α := by linarith
  have hRN_nn : 0 ≤ (R : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg R) (le_of_lt hN_pos)
  let L : ℤ → ℝ := fun k ↦ α * ((k : ℝ) - (R : ℝ) / (N : ℝ))
  let U : ℤ → ℝ := fun k ↦ α * ((k : ℝ) + (R : ℝ) / (N : ℝ))
  have hLU : ∀ k : ℤ, L k ≤ U k := fun k ↦ by
    dsimp only [L, U]; nlinarith
  have hgap : ∀ k : ℤ, U k + 1 < L (k + 1) := fun k ↦ by
    dsimp only [L, U]; push_cast; nlinarith
  have hM_mul : α * ((R * lInfNormInt a' : ℕ) : ℝ) = (R : ℝ) * lInfNorm a := by
    push_cast
    dsimp only [α]
    field_simp [ne_of_gt hl_pos]
  have hND_uniq : ∀ b₁ b₂ : ℤ,
      IsRNonDominating N R a b a' b₁ → IsRNonDominating N R a b a' b₂ → b₁ = b₂ := by
    intro b₁ b₂ h₁ h₂
    rw [isRNonDominating_iff] at h₁ h₂
    have hi₁ := (nonempty_Ioo_inter_Icc_iff (b := b) (hLU b₁)).mp h₁.2.2.2
    have hi₂ := (nonempty_Ioo_inter_Icc_iff (b := b) (hLU b₂)).mp h₂.2.2.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (b₁ + 1 : ℤ) ≤ b₂ := by omega
      have hL_le : L (b₁ + 1) ≤ L b₂ := by
        dsimp only [L]; have : ((b₁ + 1 : ℤ) : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hle
        nlinarith
      linarith [hgap b₁, hi₁.2, hi₂.1]
    · have hle : (b₂ + 1 : ℤ) ≤ b₁ := by omega
      have hL_le : L (b₂ + 1) ≤ L b₁ := by
        dsimp only [L]; have : ((b₂ + 1 : ℤ) : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hle
        nlinarith
      linarith [hgap b₂, hi₂.2, hi₁.1]
  have hDom1_bounds : ∀ k : ℤ,
      (-(R * lInfNormInt a' : ℤ) ≤ k ∧ k ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
        Set.Ioo b (b + 1) ⊆ Set.Ioo (U k) (L (k + 1))) →
      -(R : ℝ) * lInfNorm a - 1 < b ∧ b < (R : ℝ) * lInfNorm a := by
    rintro k ⟨hk_lo, hk_hi, hsub⟩
    obtain ⟨hUk, hLk1⟩ := Ioo_subset_Ioo_iff_of_unit.mp hsub
    have hk_lo_r : -((R * lInfNormInt a' : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
    have hk_hi_r : (k : ℝ) + 1 ≤ ((R * lInfNormInt a' : ℕ) : ℝ) := by
      have : k + 1 ≤ (R * lInfNormInt a' : ℤ) := by omega
      exact_mod_cast this
    constructor
    · have : -(R : ℝ) * lInfNorm a ≤ U k := by
        dsimp only [U]; nlinarith [hM_mul]
      linarith
    · have : L (k + 1) ≤ (R : ℝ) * lInfNorm a := by
        dsimp only [L]; push_cast; nlinarith [hM_mul]
      linarith
  have hDom_uniq : ∀ b₁ b₂ : ℤ,
      IsRDominating N R a b a' b₁ → IsRDominating N R a b a' b₂ → b₁ = b₂ := by
    intro b₁ b₂ h₁ h₂
    rw [isRDominating_iff] at h₁ h₂
    rcases h₁ with h1a | ⟨hb1, rfl⟩ | ⟨hb1, rfl⟩
    · have h1a' : -(R * lInfNormInt a' : ℤ) ≤ b₁ ∧ b₁ ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
          Set.Ioo b (b + 1) ⊆ Set.Ioo (U b₁) (L (b₁ + 1)) := by
        simpa only [U, L, Int.cast_add, Int.cast_one] using h1a
      have hb_mid := hDom1_bounds b₁ h1a'
      rcases h₂ with h2a | ⟨hb2, _⟩ | ⟨hb2, _⟩
      · have h2a' : Set.Ioo b (b + 1) ⊆ Set.Ioo (U b₂) (L (b₂ + 1)) := by
          simpa only [U, L, Int.cast_add, Int.cast_one] using h2a.2.2
        obtain ⟨hU1, hL1⟩ := Ioo_subset_Ioo_iff_of_unit.mp h1a'.2.2
        obtain ⟨hU2, hL2⟩ := Ioo_subset_Ioo_iff_of_unit.mp h2a'
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle : ((b₁ + 1 : ℤ) : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast (by omega : b₁ + 1 ≤ b₂)
          have : L (b₁ + 1) ≤ U b₂ := by dsimp only [L, U]; nlinarith
          linarith
        · have hle : ((b₂ + 1 : ℤ) : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : b₂ + 1 ≤ b₁)
          have : L (b₂ + 1) ≤ U b₁ := by dsimp only [L, U]; nlinarith
          linarith
      · linarith
      · linarith
    · rcases h₂ with h2a | ⟨_, rfl⟩ | ⟨hb2, _⟩
      · have h2a' : -(R * lInfNormInt a' : ℤ) ≤ b₂ ∧ b₂ ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
            Set.Ioo b (b + 1) ⊆ Set.Ioo (U b₂) (L (b₂ + 1)) := by
          simpa only [U, L, Int.cast_add, Int.cast_one] using h2a
        linarith [(hDom1_bounds b₂ h2a').2]
      · rfl
      · have : 0 ≤ (R : ℝ) * lInfNorm a := mul_nonneg (Nat.cast_nonneg R) (le_of_lt hnorm_pos)
        linarith
    · rcases h₂ with h2a | ⟨hb2, _⟩ | ⟨_, rfl⟩
      · have h2a' : -(R * lInfNormInt a' : ℤ) ≤ b₂ ∧ b₂ ≤ (R * lInfNormInt a' : ℤ) - 1 ∧
            Set.Ioo b (b + 1) ⊆ Set.Ioo (U b₂) (L (b₂ + 1)) := by
          simpa only [U, L, Int.cast_add, Int.cast_one] using h2a
        linarith [(hDom1_bounds b₂ h2a').1]
      · have : 0 ≤ (R : ℝ) * lInfNorm a := mul_nonneg (Nat.cast_nonneg R) (le_of_lt hnorm_pos)
        linarith
      · rfl
  have hDisj : ∀ b₁ b₂ : ℤ,
      IsRNonDominating N R a b a' b₁ → IsRDominating N R a b a' b₂ → False := by
    intro b₁ b₂ hND hDom
    rw [isRNonDominating_iff] at hND
    rw [isRDominating_iff] at hDom
    obtain ⟨hb_lo, hb_hi, _, hne⟩ := hND
    obtain ⟨hL1, hU1⟩ := (nonempty_Ioo_inter_Icc_iff (b := b) (hLU b₁)).mp hne
    rcases hDom with ⟨_, _, hsub⟩ | ⟨hb2, _⟩ | ⟨hb2, _⟩
    · have hsub' : Set.Ioo b (b + 1) ⊆ Set.Ioo (U b₂) (L (b₂ + 1)) := by
        simpa only [U, L, Int.cast_add, Int.cast_one] using hsub
      obtain ⟨hU2, hL2⟩ := Ioo_subset_Ioo_iff_of_unit.mp hsub'
      rcases le_or_gt b₁ b₂ with hle | hgt
      · have hU_le : U b₁ ≤ U b₂ := by
          dsimp only [U]
          have : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hle
          nlinarith
        linarith
      · have hle : ((b₂ + 1 : ℤ) : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast (by omega : b₂ + 1 ≤ b₁)
        have hL_le : L (b₂ + 1) ≤ L b₁ := by dsimp only [L]; nlinarith
        linarith
    · linarith
    · linarith
  by_cases hhi : (R : ℝ) * lInfNorm a ≤ b
  · right
    have hDom : IsRDominating N R a b a' (R * lInfNormInt a' : ℤ) := by
      rw [isRDominating_iff]; exact Or.inr (Or.inl ⟨hhi, rfl⟩)
    refine ⟨⟨(R * lInfNormInt a' : ℤ), hDom, fun y hy ↦ hDom_uniq y _ hy hDom⟩,
      fun ⟨y, hy⟩ ↦ hDisj y _ hy hDom, fun y hy ↦ isRDominating_impl hApprox hy⟩
  · push Not at hhi
    by_cases hlo : b + 1 ≤ -(R : ℝ) * lInfNorm a
    · right
      have hDom : IsRDominating N R a b a' (-(R * lInfNormInt a' : ℤ) - 1) := by
        rw [isRDominating_iff]; exact Or.inr (Or.inr ⟨hlo, rfl⟩)
      refine ⟨⟨-(R * lInfNormInt a' : ℤ) - 1, hDom, fun y hy ↦ hDom_uniq y _ hy hDom⟩,
        fun ⟨y, hy⟩ ↦ hDisj y _ hy hDom, fun y hy ↦ isRDominating_impl hApprox hy⟩
    · push Not at hlo
      let M : ℤ := (R * lInfNormInt a' : ℕ)
      let S : Finset ℤ := (Finset.Icc (-M) M).filter fun k ↦ b < U k
      have hM_mem : M ∈ S := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, le_rfl⟩, ?_⟩
        have hM_cast : (M : ℝ) = ((R * lInfNormInt a' : ℕ) : ℝ) := by
          dsimp only [M]; exact Int.cast_natCast _
        have : (R : ℝ) * lInfNorm a ≤ U M := by
          dsimp only [U]
          rw [hM_cast]
          nlinarith [hM_mul]
        linarith
      have hS_ne : S.Nonempty := ⟨M, hM_mem⟩
      let k₀ : ℤ := S.min' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
      have hk₀_Icc : -M ≤ k₀ ∧ k₀ ≤ M := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1
      have hk₀_U : b < U k₀ := (Finset.mem_filter.mp hk₀_mem).2
      by_cases hk₀_L : L k₀ < b + 1
      · left
        have hND : IsRNonDominating N R a b a' k₀ := by
          rw [isRNonDominating_iff]
          refine ⟨by linarith, hhi, ?_, ?_⟩
          · dsimp only [M] at hk₀_Icc; omega
          · exact (nonempty_Ioo_inter_Icc_iff (b := b) (hLU k₀)).mpr ⟨hk₀_L, hk₀_U⟩
        exact ⟨⟨k₀, hND, fun y hy ↦ hND_uniq y k₀ hy hND⟩, fun ⟨y, hy⟩ ↦ hDisj k₀ y hND hy⟩
      · push Not at hk₀_L
        right
        have hk₀_gt : -M < k₀ := by
          by_contra hle
          have heq : k₀ = -M := by omega
          rw [heq] at hk₀_L
          have hM_cast : ((-M : ℤ) : ℝ) = -((R * lInfNormInt a' : ℕ) : ℝ) := by
            dsimp only [M]; rw [Int.cast_neg, Int.cast_natCast]
          have hL_negM : L (-M) ≤ -(R : ℝ) * lInfNorm a := by
            dsimp only [L]
            rw [hM_cast]
            nlinarith [hM_mul]
          linarith
        have hprev_not : k₀ - 1 ∉ S := fun hmem ↦ by
          have := Finset.min'_le S (k₀ - 1) hmem
          omega
        have hprev_U : U (k₀ - 1) ≤ b := by
          by_contra hlt
          push Not at hlt
          apply hprev_not
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hlt⟩
        have hDom : IsRDominating N R a b a' (k₀ - 1) := by
          rw [isRDominating_iff]
          left
          refine ⟨by dsimp only [M] at hk₀_gt; omega, by dsimp only [M] at hk₀_Icc; omega, ?_⟩
          rw [Ioo_subset_Ioo_iff_of_unit]
          refine ⟨?_, ?_⟩
          · simpa only [U, Int.cast_sub, Int.cast_one] using hprev_U
          · have hrew : ((k₀ - 1 : ℤ) : ℝ) + 1 - (R : ℝ) / (N : ℝ) =
                (k₀ : ℝ) - (R : ℝ) / (N : ℝ) := by push_cast; ring
            rw [hrew]
            exact hk₀_L
        exact ⟨⟨k₀ - 1, hDom, fun y hy ↦ hDom_uniq y (k₀ - 1) hy hDom⟩,
          fun ⟨y, hy⟩ ↦ hDisj y (k₀ - 1) hy hDom, fun y hy ↦ isRDominating_impl hApprox hy⟩

private theorem Ioo_subset_flip (p q r s : ℝ) :
    Set.Ioo p q ⊆ Set.Ioo r s ↔ Set.Ioo (-q) (-p) ⊆ Set.Ioo (-s) (-r) := by
  constructor
  · intro h x ⟨hx1, hx2⟩
    have hmx : -x ∈ Set.Ioo r s := h ⟨by linarith, by linarith⟩
    exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩
  · intro h x ⟨hx1, hx2⟩
    have hmx : -x ∈ Set.Ioo (-s) (-r) := h ⟨by linarith, by linarith⟩
    exact ⟨by linarith [hmx.2], by linarith [hmx.1]⟩

private theorem Ioo_inter_Icc_flip (p q r s : ℝ) :
    (Set.Ioo p q ∩ Set.Icc r s).Nonempty ↔ (Set.Ioo (-q) (-p) ∩ Set.Icc (-s) (-r)).Nonempty := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Remark 23: Flip symmetry of `R`-domination and `R`-non-domination under
`(a, b) ↦ (-a, -b - 1)`. -/
theorem diophantine_flip_symmetry {n N R : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (a' : Fin n → ℤ) (b' : ℤ) :
    (IsRDominating N R a b a' b' ↔ IsRDominating N R (-a) (-b - 1) (-a') (-b' - 1)) ∧
    (IsRNonDominating N R a b a' b' ↔ IsRNonDominating N R (-a) (-b - 1) (-a') (-b')) := by
  constructor
  · rw [isRDominating_iff, isRDominating_iff, lInfNorm_neg, lInfNormInt_neg]
    set α := lInfNorm a / (lInfNormInt a' : ℝ)
    have hsub := Ioo_subset_flip b (b + 1)
      (α * ((b' : ℝ) + (R : ℝ) / (N : ℝ))) (α * ((b' : ℝ) + 1 - (R : ℝ) / (N : ℝ)))
    have heq1 : -b - 1 = -(b + 1) := by ring
    have heq2 : -b - 1 + 1 = -b := by ring
    have heq3 : α * (((-b' - 1 : ℤ) : ℝ) + (R : ℝ) / (N : ℝ)) =
        -(α * ((b' : ℝ) + 1 - (R : ℝ) / (N : ℝ))) := by push_cast; ring
    have heq4 : α * (((-b' - 1 : ℤ) : ℝ) + 1 - (R : ℝ) / (N : ℝ)) =
        -(α * ((b' : ℝ) + (R : ℝ) / (N : ℝ))) := by push_cast; ring
    have hsub' :
        Set.Ioo b (b + 1) ⊆
          Set.Ioo (α * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))
                  (α * ((b' : ℝ) + 1 - (R : ℝ) / (N : ℝ))) ↔
        Set.Ioo (-b - 1) (-b - 1 + 1) ⊆
          Set.Ioo (α * (((-b' - 1 : ℤ) : ℝ) + (R : ℝ) / (N : ℝ)))
                  (α * (((-b' - 1 : ℤ) : ℝ) + 1 - (R : ℝ) / (N : ℝ))) := by
      rw [heq2, heq1, heq3, heq4]
      exact hsub
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by omega, by omega, hsub'.mp h3⟩
      · exact Or.inr (Or.inr ⟨by linarith, by omega⟩)
      · exact Or.inr (Or.inl ⟨by linarith, by omega⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by omega, by omega, hsub'.mpr h3⟩
      · exact Or.inr (Or.inr ⟨by linarith, by omega⟩)
      · exact Or.inr (Or.inl ⟨by linarith, by omega⟩)
  · rw [isRNonDominating_iff, isRNonDominating_iff, lInfNorm_neg, lInfNormInt_neg]
    set α := lInfNorm a / (lInfNormInt a' : ℝ)
    have hinter := Ioo_inter_Icc_flip b (b + 1)
      (α * ((b' : ℝ) - (R : ℝ) / (N : ℝ))) (α * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))
    have heq1 : -b - 1 = -(b + 1) := by ring
    have heq2 : -b - 1 + 1 = -b := by ring
    have heq3 : α * (((-b' : ℤ) : ℝ) - (R : ℝ) / (N : ℝ)) =
        -(α * ((b' : ℝ) + (R : ℝ) / (N : ℝ))) := by push_cast; ring
    have heq4 : α * (((-b' : ℤ) : ℝ) + (R : ℝ) / (N : ℝ)) =
        -(α * ((b' : ℝ) - (R : ℝ) / (N : ℝ))) := by push_cast; ring
    have hinter' :
        (Set.Ioo b (b + 1) ∩
          Set.Icc (α * ((b' : ℝ) - (R : ℝ) / (N : ℝ)))
                  (α * ((b' : ℝ) + (R : ℝ) / (N : ℝ)))).Nonempty ↔
        (Set.Ioo (-b - 1) (-b - 1 + 1) ∩
          Set.Icc (α * (((-b' : ℤ) : ℝ) - (R : ℝ) / (N : ℝ)))
                  (α * (((-b' : ℤ) : ℝ) + (R : ℝ) / (N : ℝ)))).Nonempty := by
      rw [heq2, heq1, heq3, heq4]
      exact hinter
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by simpa only [Int.natAbs_neg] using h3, hinter'.mp h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by simpa only [Int.natAbs_neg] using h3, hinter'.mpr h4⟩

end

end Papers.lipics_ccc_2020_34
