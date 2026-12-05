module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_09260.EqualHovering
public import Papers.arxiv_2004_09260.FourierModes

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Orbit Stabilization Without Expansion and Theorem B (`arXiv:2004.09260v3`)

This module formalizes Section 5.6 (Theorem 5.11 and Corollary 5.12, `wobbly28.tex`, lines
1005–1053) and Theorem B (`wobbly28.tex`, lines 179–184) of Antoine Gournay,
*Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Non-degenerate rational tables (`RigidTable.IsNonDegenerateRational`)**: rational cyclic
   tables of denominator `n ≥ 4` whose mode multiplier `m(s)` is nonzero for every residue
   `s ∈ ZMod n` with `s ∉ {0, 1, -1}`.
2. **Discrete Fourier analysis on `ZMod n`**: orthogonality of roots of unity, Parseval's identity,
   diagonalization of the circulant foot-average operator `(C N)_j = ∑_E c_E N_{i_E + j}` by
   `-m(s)`, and the coercivity bound `‖N‖_∞ ≤ σ⁻¹ √n ‖C N‖_∞` on vectors orthogonal to affine
   functions.
3. **Theorem 5.11 (`RigidTable.orbit_stabilization`)**: for a rational non-degenerate table under
   the explicit slope bounds `t = √2 K L ≤ 1/2`, `λ' < 1`, `(n + 1) A η < 1`, the `n` wobbling
   values `w_AC(θ + 2π j / n)` cannot all share the same strict sign, so `T` can be stabilized.
4. **Corollary 5.12 (`hexagonalRigidTable_canBeStabilized`)**: the hexagonal table (`r = 1`, feet
   at `0, π/3, 2π/3, π`) can be stabilized on every terrain with Lipschitz constant `L ≤ 0.065`.
5. **Theorem B (`theorem_B`)**: combined statement of Part (a) (explicit uniform slope bound for
   every rational non-degenerate table) and Part (b) (Corollary 5.12 for the hexagonal table).

## Main declarations

* `Papers.arxiv_2004_09260.RigidTable.IsNonDegenerateRational`
* `Papers.arxiv_2004_09260.RigidTable.orbit_stabilization` (Theorem 5.11)
* `Papers.arxiv_2004_09260.hexagonalRigidTable_canBeStabilized` (Corollary 5.12)
* `Papers.arxiv_2004_09260.theorem_B` (Theorem B)
-/

public section

namespace Papers.arxiv_2004_09260

/-- A cyclic table `T` is rational and non-degenerate of denominator `n ≥ 4` if its unit feet lie
at vertices of a regular `n`-gon and `m(s) ≠ 0` for every residue `s ∈ ZMod n` other than
`0, 1, -1` (`§1.1`, `§5.6`). -/
@[expose]
def RigidTable.IsNonDegenerateRational (T : RigidTable) (n : ℕ) : Prop :=
  T.IsRational n ∧
    ∀ s : ZMod n, s ≠ 0 → s ≠ 1 → s ≠ -1 → T.modeMultiplier (s.val : ℤ) ≠ 0

/-! ### 1. Discrete Fourier Analysis on `ZMod n` -/

private noncomputable def zmodRoot (n : ℕ) (k : ZMod n) : ℂ :=
  rot (2 * Real.pi * (k.val : ℝ) / (n : ℝ))

private theorem norm_zmodRoot (n : ℕ) (k : ZMod n) : ‖zmodRoot n k‖ = 1 :=
  norm_rot _

private theorem zmodRoot_zero (n : ℕ) [NeZero n] : zmodRoot n 0 = 1 := by
  simp [zmodRoot]

private theorem zmodRoot_eq_rot_int {n : ℕ} [NeZero n] (m : ℤ) :
    zmodRoot n (m : ZMod n) = rot (2 * Real.pi * (m : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmod : (((m : ZMod n).val : ℤ) : ℤ) ≡ m [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
  have hdiff : 2 * Real.pi * (((m : ZMod n).val : ℝ)) / (n : ℝ) =
      2 * Real.pi * (m : ℝ) / (n : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have hq' : (((m : ZMod n).val : ℝ)) - (m : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hnum : 2 * Real.pi * ((m : ZMod n).val : ℝ) =
        2 * Real.pi * (m : ℝ) + (q : ℝ) * (2 * Real.pi) * (n : ℝ) := by
      have := congrArg (fun t ↦ 2 * Real.pi * t) hq'
      linarith
    field_simp [hn_pos.ne']
    linarith
  rw [zmodRoot, hdiff, rot_add, rot_eq, Complex.exp_mul_I]
  have hq2pi : Complex.exp ((q : ℝ) * (2 * Real.pi) * Complex.I) = 1 := by
    have : ((q : ℝ) * (2 * Real.pi) : ℂ) * Complex.I = (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hq1 : rot ((q : ℝ) * (2 * Real.pi)) = 1 := by
    rw [rot_eq]; exact_mod_cast hq2pi
  rw [← Complex.exp_mul_I, ← rot_eq, hq1, mul_one]

private theorem zmodRoot_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    zmodRoot n (a + b) = zmodRoot n a * zmodRoot n b := by
  have hab : (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod n) = a + b := by push_cast; simp
  rw [← hab, zmodRoot_eq_rot_int, zmodRoot, zmodRoot, ← rot_add]
  congr 1; push_cast; ring

private theorem zmodRoot_neg {n : ℕ} [NeZero n] (a : ZMod n) :
    zmodRoot n (-a) = star (zmodRoot n a) := by
  have hna : ((-(a.val : ℤ) : ℤ) : ZMod n) = -a := by push_cast; simp
  rw [← hna, zmodRoot_eq_rot_int, zmodRoot, ← rot_neg]
  congr 1; push_cast; ring

private theorem zmodRoot_mul_zpow {n : ℕ} [NeZero n] (a b : ZMod n) :
    zmodRoot n (a * b) = zmodRoot n b ^ (a.val : ℤ) := by
  have hab : (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod n) = a * b := by push_cast; simp
  rw [← hab, zmodRoot_eq_rot_int, zmodRoot, rot_eq, rot_eq, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

private theorem zmodRoot_ne_one {n : ℕ} [NeZero n] {s : ZMod n} (hs : s ≠ 0) :
    zmodRoot n s ≠ 1 := by
  have hs_pos : 0 < s.val := by
    by_contra h0
    apply hs
    have hv : s.val = 0 := Nat.eq_zero_of_not_pos h0
    rw [← ZMod.natCast_zmod_val s, hv, Nat.cast_zero]
  have hs_lt : s.val < n := s.val_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set θ := 2 * Real.pi * (s.val : ℝ) / (n : ℝ)
  have hθ0 : 0 < θ := by positivity
  have hθ2pi : θ < 2 * Real.pi := by
    rw [show θ = 2 * Real.pi * ((s.val : ℝ) / (n : ℝ)) by simp only [θ]; ring]
    have hlt1 : (s.val : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hs_lt)
    nlinarith [Real.pi_pos]
  intro h1
  have hre : Real.cos θ = 1 := by
    rw [zmodRoot, rot_eq] at h1
    have h := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h
    exact h
  have hcos_lt : Real.cos θ < 1 := by
    by_cases hle : θ ≤ Real.pi
    · have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hle⟩ hθ0
      simpa using h
    · push Not at hle
      have harg : 2 * Real.pi - θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg.1.le, harg.2.le⟩ harg.1
      rw [Real.cos_two_pi_sub] at h
      simpa using h
  linarith

private theorem sum_zmodRoot {n : ℕ} [NeZero n] (s : ZMod n) :
    ∑ j : ZMod n, zmodRoot n (s * j) = if s = 0 then (n : ℂ) else 0 := by
  by_cases hs : s = 0
  · subst hs
    simp [zmodRoot_zero]
  · simp only [hs, ↓reduceIte]
    have hshift : zmodRoot n s * (∑ j : ZMod n, zmodRoot n (s * j)) =
        ∑ j : ZMod n, zmodRoot n (s * j) := by
      rw [Finset.mul_sum]
      calc
        ∑ j : ZMod n, zmodRoot n s * zmodRoot n (s * j)
          = ∑ j : ZMod n, zmodRoot n (s * (j + 1)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_add, mul_one, add_comm, zmodRoot_add]
        _ = ∑ j : ZMod n, zmodRoot n (s * j) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ ↦ rfl
    have hmul : (zmodRoot n s - 1) * (∑ j : ZMod n, zmodRoot n (s * j)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (zmodRoot_ne_one hs))

private noncomputable def dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (s : ZMod n) : ℂ :=
  ∑ j : ZMod n, x j * star (zmodRoot n (s * j))

private theorem parseval_dft {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    ∑ s : ZMod n, ‖dft x s‖ ^ 2 = (n : ℝ) * ∑ j : ZMod n, ‖x j‖ ^ 2 := by
  have hcomplex : ∑ s : ZMod n, ((‖dft x s‖ ^ 2 : ℝ) : ℂ) =
      (n : ℂ) * ∑ j : ZMod n, ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
    have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnsq, dft, star_sum, star_mul', star_star]
    calc
      ∑ s : ZMod n, (∑ j : ZMod n, x j * star (zmodRoot n (s * j))) *
          (∑ k : ZMod n, star (x k) * zmodRoot n (s * k))
        = ∑ s : ZMod n, ∑ j : ZMod n, ∑ k : ZMod n,
            (x j * star (x k)) * zmodRoot n (s * (k - j)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_sub, sub_eq_add_neg, zmodRoot_add, zmodRoot_neg]
            ring
      _ = ∑ j : ZMod n, ∑ k : ZMod n,
            (x j * star (x k)) * (∑ s : ZMod n, zmodRoot n ((k - j) * s)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm s (k - j)]
      _ = ∑ j : ZMod n, ∑ k : ZMod n,
            (x j * star (x k)) * (if k - j = 0 then (n : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sum_zmodRoot]
      _ = ∑ j : ZMod n, (x j * star (x j)) * (n : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              have hne : k - j ≠ 0 := sub_ne_zero.mpr hkj
              simp [hne]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = (n : ℂ) * ∑ j : ZMod n, x j * star (x j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul] at hcomplex
  exact Complex.ofReal_injective hcomplex

private noncomputable def circulantOp (T : RigidTable) {n : ℕ} (idx : TableLeg → ZMod n)
    (N : ZMod n → ℝ) (j : ZMod n) : ℝ :=
  ∑ E : TableLeg, T.cWeight E * N (idx E + j)

private theorem dft_circulantOp (T : RigidTable) {n : ℕ} [NeZero n] {idx : TableLeg → ZMod n}
    (hidx : ∀ E : TableLeg, T.unitFoot E = zmodRoot n (idx E)) (N : ZMod n → ℝ) (s : ZMod n) :
    dft (fun j ↦ ((circulantOp T idx N j : ℝ) : ℂ)) s =
      -T.modeMultiplier (s.val : ℤ) * dft (fun j ↦ (N j : ℂ)) s := by
  have hmul : ∀ E : TableLeg,
      ∑ j : ZMod n, (N (idx E + j) : ℂ) * star (zmodRoot n (s * j)) =
        T.unitFoot E ^ (s.val : ℤ) * dft (fun j ↦ (N j : ℂ)) s := by
    intro E
    rw [hidx E, ← zmodRoot_mul_zpow s (idx E), dft, Finset.mul_sum]
    calc
      ∑ j : ZMod n, (N (idx E + j) : ℂ) * star (zmodRoot n (s * j))
        = ∑ j : ZMod n, zmodRoot n (s * idx E) *
            ((N (idx E + j) : ℂ) * star (zmodRoot n (s * (idx E + j)))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_add, zmodRoot_add, star_mul']
            have h1 : zmodRoot n (s * idx E) * star (zmodRoot n (s * idx E)) = 1 := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodRoot,
                one_pow, Complex.ofReal_one]
            linear_combination ((N (idx E + j) : ℂ) * star (zmodRoot n (s * j))) * h1.symm
      _ = ∑ k : ZMod n, zmodRoot n (s * idx E) * ((N k : ℂ) * star (zmodRoot n (s * k))) :=
            Fintype.sum_equiv (Equiv.addLeft (idx E)) _ _ fun _ ↦ rfl
  simp only [dft, circulantOp, Complex.ofReal_sum, Complex.ofReal_mul]
  calc
    ∑ j : ZMod n, (∑ E : TableLeg, (T.cWeight E : ℂ) * (N (idx E + j) : ℂ)) *
        star (zmodRoot n (s * j))
      = ∑ E : TableLeg, (T.cWeight E : ℂ) *
          (∑ j : ZMod n, (N (idx E + j) : ℂ) * star (zmodRoot n (s * j))) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun E _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ E : TableLeg, (T.cWeight E : ℂ) *
          (T.unitFoot E ^ (s.val : ℤ) * dft (fun j ↦ (N j : ℂ)) s) := by
          refine Finset.sum_congr rfl fun E _ ↦ by rw [hmul E]
    _ = (∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ (s.val : ℤ)) *
          dft (fun j ↦ (N j : ℂ)) s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun E _ ↦ by ring
    _ = -T.modeMultiplier (s.val : ℤ) * dft (fun j ↦ (N j : ℂ)) s := by
          rw [T.sum_cWeight_mul_unitFoot_zpow]

private theorem circulant_coercivity (T : RigidTable) {n : ℕ} [NeZero n]
    {idx : TableLeg → ZMod n} (hidx : ∀ E : TableLeg, T.unitFoot E = zmodRoot n (idx E))
    {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : ∀ s : ZMod n, s ≠ 0 → s ≠ 1 → s ≠ -1 → σ ≤ ‖T.modeMultiplier (s.val : ℤ)‖)
    {N : ZMod n → ℝ} (h0 : dft (fun j ↦ (N j : ℂ)) 0 = 0)
    (h1 : dft (fun j ↦ (N j : ℂ)) 1 = 0) (hm1 : dft (fun j ↦ (N j : ℂ)) (-1) = 0)
    {M : ℝ} (hM : 0 ≤ M) (hCN : ∀ j : ZMod n, |circulantOp T idx N j| ≤ M) :
    ∀ j : ZMod n, |N j| ≤ σ⁻¹ * Real.sqrt (n : ℝ) * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmode : ∀ s : ZMod n,
      σ ^ 2 * ‖dft (fun j ↦ (N j : ℂ)) s‖ ^ 2 ≤
        ‖dft (fun j ↦ ((circulantOp T idx N j : ℝ) : ℂ)) s‖ ^ 2 := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0; simp [h0]
    · by_cases hs1 : s = 1
      · subst hs1; simp [h1]
      · by_cases hsm1 : s = -1
        · subst hsm1; simp [hm1]
        · rw [dft_circulantOp T hidx N s, norm_mul, norm_neg, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le (hσ s hs0 hs1 hsm1) 2)
            (sq_nonneg _)
  have hsum_dft : σ ^ 2 * ∑ s : ZMod n, ‖dft (fun j ↦ (N j : ℂ)) s‖ ^ 2 ≤
      ∑ s : ZMod n, ‖dft (fun j ↦ ((circulantOp T idx N j : ℝ) : ℂ)) s‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦ hmode s
  rw [parseval_dft, parseval_dft] at hsum_dft
  have hsum_real : σ ^ 2 * ∑ j : ZMod n, N j ^ 2 ≤ ∑ j : ZMod n, circulantOp T idx N j ^ 2 := by
    have hnorm_eq : ∀ f : ZMod n → ℝ, ∑ j : ZMod n, ‖(f j : ℂ)‖ ^ 2 = ∑ j : ZMod n, f j ^ 2 := by
      intro f; refine Finset.sum_congr rfl fun j _ ↦ by simp [Complex.norm_real, sq_abs]
    rw [hnorm_eq, hnorm_eq] at hsum_dft
    have hcancel : (n : ℝ) * (σ ^ 2 * ∑ j : ZMod n, N j ^ 2) ≤
        (n : ℝ) * ∑ j : ZMod n, circulantOp T idx N j ^ 2 := by linarith
    exact le_of_mul_le_mul_left hcancel hn_pos
  have hsum_M : ∑ j : ZMod n, circulantOp T idx N j ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc
      ∑ j : ZMod n, circulantOp T idx N j ^ 2
        ≤ ∑ _j : ZMod n, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCN j) 2
      _ = (n : ℝ) * M ^ 2 := by simp
  intro j₀
  have hsq : |N j₀| ^ 2 ≤ (σ⁻¹ * Real.sqrt (n : ℝ) * M) ^ 2 := by
    have hle_sum : N j₀ ^ 2 ≤ ∑ j : ZMod n, N j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (N j)) (Finset.mem_univ j₀)
    have hmul : σ ^ 2 * N j₀ ^ 2 ≤ (n : ℝ) * M ^ 2 :=
      (mul_le_mul_of_nonneg_left hle_sum (sq_nonneg σ)).trans (hsum_real.trans hsum_M)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, inv_pow]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
    have : N j₀ ^ 2 ≤ (σ ^ 2)⁻¹ * ((n : ℝ) * M ^ 2) := (le_inv_mul_iff₀ hσ2).mpr hmul
    linarith
  have hrhs_nn : 0 ≤ σ⁻¹ * Real.sqrt (n : ℝ) * M := by positivity
  nlinarith [abs_nonneg (N j₀)]

/-! ### 2. Geometric Identities on the Regular `n`-gon -/

private theorem K_ge_sqrt_two_orbit (T : RigidTable) : Real.sqrt 2 ≤ T.K := by
  rw [RigidTable.K_eq]
  have hφ := T.diagAngle_mem_Ioc
  have hsin_pos : 0 < Real.sin (T.diagAngle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
  have hsin_le : Real.sin (T.diagAngle / 2) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [hφ.2])
  rw [Real.sin_pi_div_four] at hsin_le
  rw [le_div_iff₀ hsin_pos]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
  calc
    Real.sqrt 2 * Real.sin (T.diagAngle / 2) ≤ Real.sqrt 2 * (Real.sqrt 2 / 2) :=
      mul_le_mul_of_nonneg_left hsin_le hsq2.le
    _ = 1 := hmul

private theorem dMin_le_two_radius (T : RigidTable) : T.dMin ≤ 2 * T.radius := by
  calc
    T.dMin ≤ T.diag1 := min_le_left _ _
    _ = ‖T.foot .A - T.foot .C‖ := rfl
    _ ≤ ‖T.foot .A‖ + ‖T.foot .C‖ := norm_sub_le _ _
    _ = 2 * T.radius := by rw [T.norm_foot, T.norm_foot]; ring

private theorem norm_modeMultiplier_le_two (T : RigidTable) (k : ℤ) :
    ‖T.modeMultiplier k‖ ≤ 2 := by
  rw [RigidTable.modeMultiplier_eq, norm_neg]
  calc
    ‖∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E ^ k‖
      ≤ ∑ E : TableLeg, ‖(T.cWeight E : ℂ) * T.unitFoot E ^ k‖ := norm_sum_le _ _
    _ = ∑ E : TableLeg, |T.cWeight E| := by
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, T.norm_unitFoot, one_zpow,
          mul_one]
    _ = 2 := T.sum_abs_cWeight

private theorem sum_ngon_vertices_zero {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (r θ : ℝ) :
    ∑ i : ZMod n, r • (rot θ * zmodRoot n i) = 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h0
    have hd : n ∣ 1 := by
      have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)
      exact this
    have := Nat.le_of_dvd one_pos hd
    omega
  have hsum : ∑ i : ZMod n, zmodRoot n i = 0 := by
    have h := sum_zmodRoot (n := n) (1 : ZMod n)
    simpa [h1] using h
  have hfac : ∑ i : ZMod n, r • (rot θ * zmodRoot n i) =
      (r • rot θ) * ∑ i : ZMod n, zmodRoot n i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [Complex.real_smul]; ring
  rw [hfac, hsum, mul_zero]

private theorem sum_ngon_inner_smul {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (r θ : ℝ) (q : ℂ) :
    ∑ i : ZMod n, inner ℝ (r • (rot θ * zmodRoot n i)) q • (r • (rot θ * zmodRoot n i)) =
      (((n : ℝ) * r ^ 2 / 2) : ℝ) • q := by
  have h2ne : (2 : ZMod n) ≠ 0 := by
    intro h0
    have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsum2 : ∑ i : ZMod n, zmodRoot n i ^ 2 = 0 := by
    have h := sum_zmodRoot (n := n) (2 : ZMod n)
    simp only [h2ne, ↓reduceIte] at h
    have heq : ∀ i : ZMod n, zmodRoot n i ^ 2 = zmodRoot n (2 * i) := fun i ↦ by
      rw [two_mul, zmodRoot_add, sq]
    simp_rw [heq]
    exact h
  have hterm : ∀ i : ZMod n,
      inner ℝ (r • (rot θ * zmodRoot n i)) q • (r • (rot θ * zmodRoot n i)) =
        (((r ^ 2 / 2 : ℝ) : ℂ) * q) +
        (((r ^ 2 / 2 : ℝ) : ℂ) * (rot θ ^ 2 * star q)) * zmodRoot n i ^ 2 := by
    intro i
    set u := rot θ * zmodRoot n i
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_zmodRoot]
    have hu1 : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
        Complex.ofReal_one]
    have hre : ((inner ℝ (r • u) q : ℝ) : ℂ) =
        ((r / 2 : ℝ) : ℂ) * (star u * q + u * star q) := by
      rw [real_inner_smul_left, complex_inner_eq_re_star_mul]
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.add_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
        ring
      · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.add_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, add_zero]
        ring
    have houter : inner ℝ (r • u) q • (r • u) = ((inner ℝ (r • u) q : ℝ) : ℂ) * (r • u) :=
      Complex.real_smul
    rw [houter, hre, Complex.real_smul]
    have hu2 : u ^ 2 = rot θ ^ 2 * zmodRoot n i ^ 2 := by simp only [u]; ring
    push_cast
    linear_combination (((r : ℂ) ^ 2 / 2) * q) * hu1 + (((r : ℂ) ^ 2 / 2) * star q) * hu2
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum2, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-! ### 3. Theorem 5.11 (Finite-Orbit Stabilization Without Expansion) -/

/-- **Theorem 5.11** (`wobbly28.tex`, lines 1012–1045): for a rational non-degenerate table `T`
of denominator `n ≥ 4` with spectral gap `σ > 0`, let
`t = √2 K L`, `λ' = (4 / √3) (r / d_min) K L t`, `η = (4 / √3) r L t`, and
`A = 2 K √n / (σ d_min (1 - λ'))`.
If `t ≤ 1/2`, `λ' < 1`, and `(n + 1) A η < 1`, then for every angle `θ`, the `n` wobbling values
`w_AC(θ + 2π j / n)` (`j ∈ ZMod n`) cannot all have the same strict sign; in particular `T` can
be stabilized on `g`. -/
theorem RigidTable.orbit_stabilization (T : RigidTable) {n : ℕ}
    (hND : T.IsNonDegenerateRational n) {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ : ∀ s : ZMod n, s ≠ 0 → s ≠ 1 → s ≠ -1 → σ ≤ ‖T.modeMultiplier (s.val : ℤ)‖)
    {g : ℂ → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    (ht : Real.sqrt 2 * T.K * (L : ℝ) ≤ 1 / 2)
    (hlam' : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
      (Real.sqrt 2 * T.K * (L : ℝ)) < 1)
    (hAη : ((n : ℝ) + 1) *
      (2 * T.K * Real.sqrt (n : ℝ) /
        (σ * T.dMin * (1 - (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
          (Real.sqrt 2 * T.K * (L : ℝ))))) *
      ((4 / Real.sqrt 3) * T.radius * (L : ℝ) * (Real.sqrt 2 * T.K * (L : ℝ))) < 1) :
    (∀ (hL : T.SmallL L) (θ : ℝ),
      (∃ j : ZMod n, T.wobbleAC g hg hL (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) ≤ 0) ∧
      (∃ j : ZMod n, 0 ≤ T.wobbleAC g hg hL (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)))) ∧
    T.CanBeStabilized g := by
  rcases hND with ⟨⟨hn4, idx, hidx_raw⟩, _⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hidx : ∀ E : TableLeg, T.unitFoot E = zmodRoot n (idx E) := hidx_raw
  set t : ℝ := Real.sqrt 2 * T.K * (L : ℝ)
  set lam' : ℝ := (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) * t
  set η : ℝ := (4 / Real.sqrt 3) * T.radius * (L : ℝ) * t
  set A : ℝ := 2 * T.K * Real.sqrt (n : ℝ) / (σ * T.dMin * (1 - lam'))
  have hsq2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hK_pos := T.K_pos
  have hr_pos := T.radius_pos
  have hd_pos := T.dMin_pos
  have ht_nn : 0 ≤ t := by positivity
  have h1m_pos : 0 < 1 - lam' := sub_pos.mpr hlam'
  have hA_pos : 0 < A := by positivity
  have hη_nn : 0 ≤ η := by positivity
  have hSmall : T.SmallL L := by
    refine ⟨hL0, ?_, ?_⟩
    · have : (L : ℝ) * T.K ≤ t := by simp only [t]; nlinarith [mul_nonneg hL0 hK_pos.le]
      linarith
    · have hlam_le : (4 / Real.sqrt 3) * (T.radius / T.dMin) * ((L : ℝ) * T.K) ^ 2 ≤ lam' := by
        simp only [lam', t]
        have hfac : 0 ≤ (4 / Real.sqrt 3) * (T.radius / T.dMin) * ((L : ℝ) * T.K) ^ 2 := by
          positivity
        nlinarith
      linarith
  -- Auxiliary lower bound `1 / r ≤ A` so `η / r < 1`
  have hA_ge : 1 / T.radius ≤ A := by
    have h2_ne0 : (2 : ZMod n) ≠ 0 := by
      intro h0
      have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hd; omega
    have h2_ne1 : (2 : ZMod n) ≠ 1 := by
      intro h0
      have h1 : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h0
      have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h1
      have := Nat.le_of_dvd one_pos hd; omega
    have h2_nem1 : (2 : ZMod n) ≠ -1 := by
      intro h0
      have h3 : ((3 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h0
      have hd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp h3
      have := Nat.le_of_dvd (by norm_num) hd; omega
    have hσ_le2 : σ ≤ 2 := (hσ 2 h2_ne0 h2_ne1 h2_nem1).trans (norm_modeMultiplier_le_two T _)
    have hd_le : T.dMin ≤ 2 * T.radius := dMin_le_two_radius T
    have hlam'_nn : 0 ≤ lam' := by positivity
    have h1m_le1 : 1 - lam' ≤ 1 := by linarith
    have hsqn_ge2 : 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn4)
    have hK_ge : Real.sqrt 2 ≤ T.K := K_ge_sqrt_two_orbit T
    rw [div_le_div_iff₀ hr_pos (by positivity : 0 < σ * T.dMin * (1 - lam'))]
    have hden_le : σ * T.dMin * (1 - lam') ≤ 4 * T.radius := by
      calc
        σ * T.dMin * (1 - lam') ≤ σ * T.dMin * 1 :=
          mul_le_mul_of_nonneg_left h1m_le1 (by positivity)
        _ = σ * T.dMin := mul_one _
        _ ≤ 2 * (2 * T.radius) := mul_le_mul hσ_le2 hd_le hd_pos.le (by norm_num)
        _ = 4 * T.radius := by ring
    have hnum_ge : 4 * T.radius ≤ 2 * T.K * Real.sqrt (n : ℝ) * T.radius := by
      have : 4 ≤ 2 * T.K * Real.sqrt (n : ℝ) := by nlinarith
      nlinarith
    linarith
  have hη_div_lt : η / T.radius < 1 := by
    have h1 : η / T.radius ≤ A * η := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hA_ge) hη_nn
    have h2 : A * η ≤ ((n : ℝ) + 1) * A * η := by
      have : 1 ≤ (n : ℝ) + 1 := by linarith
      nlinarith [mul_nonneg hA_pos.le hη_nn]
    linarith
  -- Main orbit sign-change claim for any `θ` and any `hL : T.SmallL L`
  have horbit : ∀ (hL : T.SmallL L) (θ : ℝ),
      (∃ j : ZMod n, T.wobbleAC g hg hL (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)) ≤ 0) ∧
      (∃ j : ZMod n, 0 ≤ T.wobbleAC g hg hL (θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ))) := by
    intro hL θ
    let v : ZMod n → ℂ := fun i ↦ T.radius • (rot θ * zmodRoot n i)
    have hv_norm : ∀ i : ZMod n, ‖v i‖ = T.radius := fun i ↦ by
      simp [v, norm_zmodRoot, abs_of_pos hr_pos]
    let θj : ZMod n → ℝ := fun j ↦ θ + 2 * Real.pi * (j.val : ℝ) / (n : ℝ)
    have hrot_foot : ∀ (j : ZMod n) (E : TableLeg),
        rot (θj j) * T.foot E = v (idx E + j) := by
      intro j E
      rw [T.foot_eq_radius_smul_unitFoot E, hidx E]
      simp only [θj, v, Complex.real_smul, rot_add]
      rw [zmodRoot_add]
      change rot θ * zmodRoot n j * ((T.radius : ℂ) * zmodRoot n (idx E)) =
        (T.radius : ℂ) * (rot θ * (zmodRoot n (idx E) * zmodRoot n j))
      ring
    -- Step 1: Common tilt fixed point `q̄` via Banach contraction on `closedBall 0 t`
    let pMap : ℂ → ℂ := fun q ↦
      (2 / ((n : ℝ) * T.radius ^ 2)) • ∑ i : ZMod n, g (footHoriz (v i) q) • v i
    have hlip : ∀ x y : ℂ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := fun x y ↦ by
      simpa [Real.dist_eq, Complex.dist_eq] using hg.dist_le_mul x y
    have hp_norm : ∀ q : ℂ, ‖q‖ ≤ t → ‖pMap q‖ ≤ t := by
      intro q hq
      have hq1 : ‖q‖ ≤ 1 := hq.trans (by linarith)
      have hsum0 : ∑ i : ZMod n, g 0 • v i = 0 := by
        rw [← Finset.smul_sum, sum_ngon_vertices_zero hn4 T.radius θ, smul_zero]
      have hrew : ∑ i : ZMod n, g (footHoriz (v i) q) • v i =
          ∑ i : ZMod n, (g (footHoriz (v i) q) - g 0) • v i := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hsum0, sub_zero]
      have hbound : ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g 0) • v i‖ ≤
          (n : ℝ) * ((L : ℝ) * T.radius ^ 2) := by
        calc
          ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g 0) • v i‖
            ≤ ∑ i : ZMod n, ‖(g (footHoriz (v i) q) - g 0) • v i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : ZMod n, (L : ℝ) * T.radius ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, hv_norm i]
              have hx_le : ‖footHoriz (v i) q‖ ≤ T.radius := by
                rw [← hv_norm i]; exact norm_footHoriz_le (v i) q hq1
              have hgi : |g (footHoriz (v i) q) - g 0| ≤ (L : ℝ) * T.radius := by
                have := hlip (footHoriz (v i) q) 0
                rw [sub_zero] at this
                exact this.trans (mul_le_mul_of_nonneg_left hx_le hL0)
              calc
                |g (footHoriz (v i) q) - g 0| * T.radius ≤ ((L : ℝ) * T.radius) * T.radius :=
                  mul_le_mul_of_nonneg_right hgi hr_pos.le
                _ = (L : ℝ) * T.radius ^ 2 := by ring
          _ = (n : ℝ) * ((L : ℝ) * T.radius ^ 2) := by simp
      have hp_le_2L : ‖pMap q‖ ≤ 2 * (L : ℝ) := by
        rw [show pMap q = (2 / ((n : ℝ) * T.radius ^ 2)) •
          ∑ i : ZMod n, (g (footHoriz (v i) q) - g 0) • v i by simp only [pMap, hrew],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        calc
          (2 / ((n : ℝ) * T.radius ^ 2)) *
              ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g 0) • v i‖
            ≤ (2 / ((n : ℝ) * T.radius ^ 2)) * ((n : ℝ) * ((L : ℝ) * T.radius ^ 2)) :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = 2 * (L : ℝ) := by field_simp [hn_pos.ne', hr_pos.ne']
      have h2L_le_t : 2 * (L : ℝ) ≤ t := by
        have hK := K_ge_sqrt_two_orbit T
        have h2 : 2 ≤ Real.sqrt 2 * T.K := by
          have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg 2]
        simp only [t]
        nlinarith
      exact hp_le_2L.trans h2L_le_t
    have hp_lip : ∀ q q' : ℂ, ‖q‖ ≤ t → ‖q'‖ ≤ t →
        ‖pMap q - pMap q'‖ ≤ (η / T.radius) * ‖q - q'‖ := by
      intro q q' hq hq'
      have hdiff : pMap q - pMap q' = (2 / ((n : ℝ) * T.radius ^ 2)) •
          ∑ i : ZMod n, (g (footHoriz (v i) q) - g (footHoriz (v i) q')) • v i := by
        simp only [pMap, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum_le : ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g (footHoriz (v i) q')) • v i‖ ≤
          (n : ℝ) * ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) * T.radius) := by
        calc
          ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g (footHoriz (v i) q')) • v i‖
            ≤ ∑ i : ZMod n, ‖(g (footHoriz (v i) q) - g (footHoriz (v i) q')) • v i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : ZMod n,
              (L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) * T.radius := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, hv_norm i]
              have hshift := norm_tiltShift_sub_le (hv_norm i) ht hq hq'
              have hfh : ‖footHoriz (v i) q - footHoriz (v i) q'‖ =
                  ‖tiltShift (v i) q - tiltShift (v i) q'‖ := by
                rw [footHoriz_eq, footHoriz_eq,
                  show v i - tiltShift (v i) q - (v i - tiltShift (v i) q') =
                    -(tiltShift (v i) q - tiltShift (v i) q') by abel, norm_neg]
              have hg_diff : |g (footHoriz (v i) q) - g (footHoriz (v i) q')| ≤
                  (L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) :=
                (hlip _ _).trans (by rw [hfh]; exact mul_le_mul_of_nonneg_left hshift hL0)
              exact mul_le_mul_of_nonneg_right hg_diff hr_pos.le
          _ = (n : ℝ) * ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) * T.radius) := by
              simp
      calc
        (2 / ((n : ℝ) * T.radius ^ 2)) *
            ‖∑ i : ZMod n, (g (footHoriz (v i) q) - g (footHoriz (v i) q')) • v i‖
          ≤ (2 / ((n : ℝ) * T.radius ^ 2)) *
              ((n : ℝ) * ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖q - q'‖) * T.radius)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (η / T.radius) * ‖q - q'‖ := by
            simp only [η]; field_simp [hn_pos.ne', hr_pos.ne']; ring
    let pBall : Metric.closedBall (0 : ℂ) t → Metric.closedBall (0 : ℂ) t :=
      fun q ↦ ⟨pMap q.1, Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        have hq := q.2
        rw [Metric.mem_closedBall, dist_zero_right] at hq
        exact hp_norm q.1 hq)⟩
    let kContr : NNReal := ⟨η / T.radius, by positivity⟩
    have hContr : ContractingWith kContr pBall := by
      refine ⟨by exact_mod_cast hη_div_lt, lipschitzWith_iff_dist_le_mul.mpr fun q q' ↦ ?_⟩
      have hq := q.2
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      have hq' := q'.2
      rw [Metric.mem_closedBall, dist_zero_right] at hq'
      simp only [Subtype.dist_eq, Complex.dist_eq, pBall, kContr]
      exact hp_lip q.1 q'.1 hq hq'
    have : Nonempty (Metric.closedBall (0 : ℂ) t) := ⟨⟨0, Metric.mem_closedBall_self ht_nn⟩⟩
    have : CompleteSpace (Metric.closedBall (0 : ℂ) t) :=
      Metric.isClosed_closedBall.completeSpace_coe
    let qbar : ℂ := (hContr.fixedPoint pBall).1
    have hqbar_norm : ‖qbar‖ ≤ t := by
      have h := (hContr.fixedPoint pBall).2
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact h
    have hqbar_fix : pMap qbar = qbar := congrArg Subtype.val hContr.fixedPoint_isFixedPt
    -- Define `Ḡ`, `c̄`, and non-affine residual `N`
    let Gbar : ZMod n → ℝ := fun i ↦ g (footHoriz (v i) qbar)
    let cbar : ℝ := (1 / (n : ℝ)) * ∑ i : ZMod n, Gbar i
    let N : ZMod n → ℝ := fun i ↦ Gbar i - cbar - inner ℝ (v i) qbar
    have hN_sum0 : ∑ i : ZMod n, N i = 0 := by
      have hlin : ∑ i : ZMod n, inner ℝ (v i) qbar = 0 := by
        rw [← sum_inner, sum_ngon_vertices_zero hn4 T.radius θ, inner_zero_left]
      simp only [N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, hlin, sub_zero, cbar]
      field_simp [hn_pos.ne']; ring
    have hN_v0 : ∑ i : ZMod n, N i • v i = 0 := by
      have h1 : ∑ i : ZMod n, Gbar i • v i = (((n : ℝ) * T.radius ^ 2 / 2) : ℝ) • qbar := by
        have h := congrArg (fun z : ℂ ↦ (((n : ℝ) * T.radius ^ 2 / 2) : ℝ) • z) hqbar_fix
        simp only [pMap, smul_smul] at h
        have hmul1 : ((n : ℝ) * T.radius ^ 2 / 2) * (2 / ((n : ℝ) * T.radius ^ 2)) = 1 := by
          field_simp [hn_pos.ne', hr_pos.ne']
        rwa [hmul1, one_smul] at h
      have h2 : ∑ i : ZMod n, cbar • v i = 0 := by
        rw [← Finset.smul_sum, sum_ngon_vertices_zero hn4 T.radius θ, smul_zero]
      have h3 : ∑ i : ZMod n, inner ℝ (v i) qbar • v i =
          (((n : ℝ) * T.radius ^ 2 / 2) : ℝ) • qbar :=
        sum_ngon_inner_smul hn4 T.radius θ qbar
      simp only [N, sub_smul, Finset.sum_sub_distrib, h1, h2, h3, sub_zero, sub_self]
    have hN_dft0 : dft (fun j ↦ (N j : ℂ)) 0 = 0 := by
      simp only [dft, zero_mul, zmodRoot_zero, star_one, mul_one, ← Complex.ofReal_sum, hN_sum0,
        Complex.ofReal_zero]
    have hN_dftm1 : dft (fun j ↦ (N j : ℂ)) (-1) = 0 := by
      have hfac : ∑ i : ZMod n, N i • v i =
          (T.radius • rot θ) * ∑ i : ZMod n, (N i : ℂ) * zmodRoot n i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp only [v, Complex.real_smul]; ring
      rw [hfac] at hN_v0
      have hne : T.radius • rot θ ≠ 0 := by
        rw [← norm_pos_iff, norm_smul, norm_rot, mul_one, Real.norm_of_nonneg hr_pos.le]
        exact hr_pos
      have hsum_z : ∑ i : ZMod n, (N i : ℂ) * zmodRoot n i = 0 :=
        (mul_eq_zero.mp hN_v0).resolve_left hne
      simpa only [dft, neg_one_mul, zmodRoot_neg, star_star] using hsum_z
    have hN_dft1 : dft (fun j ↦ (N j : ℂ)) 1 = 0 := by
      have h := congrArg star hN_dftm1
      simp only [dft, neg_one_mul, zmodRoot_neg, star_star, star_sum, star_mul', star_zero] at h
      have hstarN : ∀ j : ZMod n, star (N j : ℂ) = (N j : ℂ) := fun j ↦ by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [hstarN] at h
      simp only [dft, one_mul]
      simpa only [mul_comm] using h
    -- Step 2: Wobbling vs circulant on `N`
    let qj : ZMod n → ℂ := fun j ↦ T.tiltAC g hg hL (θj j)
    let wj : ZMod n → ℝ := fun j ↦ T.wobbleAC g hg hL (θj j)
    let ej : ZMod n → ℝ := fun j ↦ wj j - circulantOp T idx Gbar j
    have hqj_le : ∀ j : ZMod n, ‖qj j‖ ≤ t := fun j ↦ by
      have h := T.norm_tiltAC_le hg hL (θj j)
      have h1 : (L : ℝ) * T.K ≤ t := by simp only [t]; nlinarith [mul_nonneg hL0 hK_pos.le]
      exact h.trans h1
    have hwj_eq : ∀ j : ZMod n, wj j = circulantOp T idx N j + ej j := by
      intro j
      have haff : circulantOp T idx Gbar j = circulantOp T idx N j := by
        have h1 : ∑ E : TableLeg, T.cWeight E * cbar = 0 := by
          rw [← Finset.sum_mul, T.sum_cWeight, zero_mul]
        have h2 : ∑ E : TableLeg, T.cWeight E * inner ℝ (v (idx E + j)) qbar = 0 := by
          have hv_sum : ∑ E : TableLeg, T.cWeight E • v (idx E + j) = 0 := by
            simp_rw [← hrot_foot j]
            have hfac : ∑ E : TableLeg, T.cWeight E • (rot (θj j) * T.foot E) =
                rot (θj j) * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.foot E := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun E _ ↦ by simp only [Complex.real_smul]; ring
            have hfoot_sum : ∑ E : TableLeg, (T.cWeight E : ℂ) * T.foot E = 0 := by
              simp_rw [T.foot_eq_radius_smul_unitFoot, Complex.real_smul]
              have : ∑ E : TableLeg, (T.cWeight E : ℂ) * ((T.radius : ℂ) * T.unitFoot E) =
                  (T.radius : ℂ) * ∑ E : TableLeg, (T.cWeight E : ℂ) * T.unitFoot E := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun E _ ↦ by ring
              rw [this, T.sum_cWeight_mul_unitFoot, mul_zero]
            rw [hfac, hfoot_sum, mul_zero]
          have : ∑ E : TableLeg, T.cWeight E * inner ℝ (v (idx E + j)) qbar =
              inner ℝ (∑ E : TableLeg, T.cWeight E • v (idx E + j)) qbar := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun E _ ↦ (real_inner_smul_left _ _ _).symm
          rw [this, hv_sum, inner_zero_left]
        simp only [circulantOp, N, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
      simp only [ej, haff]; ring
    have hej_le : ∀ j : ZMod n, |ej j| ≤ η * ‖qj j - qbar‖ := by
      intro j
      have hrew : ej j = ∑ E : TableLeg, T.cWeight E *
          (g (footHoriz (v (idx E + j)) (qj j)) - g (footHoriz (v (idx E + j)) qbar)) := by
        simp only [ej, wj, circulantOp, Gbar, T.wobbleAC_eq_sum hg hL (θj j),
          ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_congr rfl fun E _ ↦ by rw [hrot_foot j E]
      rw [hrew]
      calc
        |∑ E : TableLeg, T.cWeight E *
            (g (footHoriz (v (idx E + j)) (qj j)) - g (footHoriz (v (idx E + j)) qbar))|
          ≤ ∑ E : TableLeg, |T.cWeight E| *
              |g (footHoriz (v (idx E + j)) (qj j)) - g (footHoriz (v (idx E + j)) qbar)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun E _ ↦ abs_mul _ _
        _ ≤ ∑ E : TableLeg, |T.cWeight E| *
              ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖qj j - qbar‖)) := by
              refine Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hshift := norm_tiltShift_sub_le (hv_norm (idx E + j)) ht (hqj_le j) hqbar_norm
              have hfh : ‖footHoriz (v (idx E + j)) (qj j) - footHoriz (v (idx E + j)) qbar‖ =
                  ‖tiltShift (v (idx E + j)) (qj j) - tiltShift (v (idx E + j)) qbar‖ := by
                rw [footHoriz_eq, footHoriz_eq,
                  show v (idx E + j) - tiltShift (v (idx E + j)) (qj j) -
                    (v (idx E + j) - tiltShift (v (idx E + j)) qbar) =
                    -(tiltShift (v (idx E + j)) (qj j) - tiltShift (v (idx E + j)) qbar) by abel,
                  norm_neg]
              exact (hlip _ _).trans (by rw [hfh]; exact mul_le_mul_of_nonneg_left hshift hL0)
        _ = (∑ E : TableLeg, |T.cWeight E|) *
              ((L : ℝ) * ((2 / Real.sqrt 3) * T.radius * t * ‖qj j - qbar‖)) :=
              (Finset.sum_mul ..).symm
        _ = η * ‖qj j - qbar‖ := by rw [T.sum_abs_cWeight]; simp only [η]; ring
    -- Define `W = max_j |w_j|` and `D = max_j ‖q_j - q̄‖`
    let W : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : ZMod n ↦ |wj j|
    let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : ZMod n ↦ ‖qj j - qbar‖
    have hW_nn : 0 ≤ W :=
      (abs_nonneg (wj 0)).trans (Finset.le_sup' (fun j ↦ |wj j|) (Finset.mem_univ 0))
    have hD_nn : 0 ≤ D :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖qj j - qbar‖) (Finset.mem_univ 0))
    have hW_ge : ∀ j : ZMod n, |wj j| ≤ W := fun j ↦
      Finset.le_sup' (fun j ↦ |wj j|) (Finset.mem_univ j)
    have hD_ge : ∀ j : ZMod n, ‖qj j - qbar‖ ≤ D := fun j ↦
      Finset.le_sup' (fun j ↦ ‖qj j - qbar‖) (Finset.mem_univ j)
    have hN_inf : ∀ i : ZMod n, |N i| ≤ σ⁻¹ * Real.sqrt (n : ℝ) * (W + η * D) := by
      refine circulant_coercivity T hidx hσ_pos hσ hN_dft0 hN_dft1 hN_dftm1
        (by positivity) fun j ↦ ?_
      have h1 : circulantOp T idx N j = wj j - ej j := by linarith [hwj_eq j]
      rw [h1]
      calc
        |wj j - ej j| ≤ |wj j| + |ej j| := abs_sub _ _
        _ ≤ W + η * ‖qj j - qbar‖ := add_le_add (hW_ge j) (hej_le j)
        _ ≤ W + η * D := by linarith only [mul_le_mul_of_nonneg_left (hD_ge j) hη_nn]
    -- Step 3: `D ≤ A (W + η D)`
    have hD_le_rec : D ≤ A * (W + η * D) := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hcontr : ‖qj j - qbar‖ ≤ lam' * ‖qj j - qbar‖ + ‖T.hoverMap g (θj j) qbar - qbar‖ := by
        have hlip_Q := T.norm_hoverMap_sub_le hg (θj j) ht (hqj_le j) hqbar_norm
        calc
          ‖qj j - qbar‖
            = ‖T.hoverMap g (θj j) (qj j) - qbar‖ := by rw [T.hoverMap_tiltAC]
          _ = ‖(T.hoverMap g (θj j) (qj j) - T.hoverMap g (θj j) qbar) +
                (T.hoverMap g (θj j) qbar - qbar)‖ := by abel_nf
          _ ≤ ‖T.hoverMap g (θj j) (qj j) - T.hoverMap g (θj j) qbar‖ +
                ‖T.hoverMap g (θj j) qbar - qbar‖ := norm_add_le _ _
          _ ≤ lam' * ‖qj j - qbar‖ + ‖T.hoverMap g (θj j) qbar - qbar‖ := by
              simp only [lam']; linarith
      have hQbar : ‖T.hoverMap g (θj j) qbar - qbar‖ ≤
          2 * T.K / T.dMin * (σ⁻¹ * Real.sqrt (n : ℝ) * (W + η * D)) := by
        have hcross : (star (rot (θj j) * T.diagDir1) * (rot (θj j) * T.diagDir2)).im ≠ 0 := by
          rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
        have hqbar_solve : qbar = solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2)
            (inner ℝ (rot (θj j) * T.diagDir1) qbar) (inner ℝ (rot (θj j) * T.diagDir2) qbar) :=
          (solve2_eq_self hcross qbar).symm
        have hdiff_s : ∀ E₁ E₂ : TableLeg, ∀ d : ℝ, d = ‖T.foot E₁ - T.foot E₂‖ →
            (g (footHoriz (rot (θj j) * T.foot E₁) qbar) -
              g (footHoriz (rot (θj j) * T.foot E₂) qbar)) / d -
              inner ℝ (rot (θj j) * (d⁻¹ • (T.foot E₁ - T.foot E₂))) qbar =
              (N (idx E₁ + j) - N (idx E₂ + j)) / d := by
          intro E₁ E₂ d _
          rw [hrot_foot j E₁, hrot_foot j E₂]
          have hdir : rot (θj j) * (d⁻¹ • (T.foot E₁ - T.foot E₂)) =
              d⁻¹ • (v (idx E₁ + j) - v (idx E₂ + j)) := by
            rw [← hrot_foot j E₁, ← hrot_foot j E₂, Complex.real_smul, Complex.real_smul, mul_sub]
            ring
          rw [hdir, real_inner_smul_left, inner_sub_left, inv_mul_eq_div]
          simp only [N, Gbar]; ring
        have hsub : T.hoverMap g (θj j) qbar - qbar =
            solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2)
              ((N (idx .A + j) - N (idx .C + j)) / T.diag1)
              ((N (idx .B + j) - N (idx .D + j)) / T.diag2) := by
          calc
            T.hoverMap g (θj j) qbar - qbar
              = solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2)
                  ((g (footHoriz (rot (θj j) * T.foot .A) qbar) -
                    g (footHoriz (rot (θj j) * T.foot .C) qbar)) / T.diag1)
                  ((g (footHoriz (rot (θj j) * T.foot .B) qbar) -
                    g (footHoriz (rot (θj j) * T.foot .D) qbar)) / T.diag2) -
                solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2)
                  (inner ℝ (rot (θj j) * T.diagDir1) qbar)
                  (inner ℝ (rot (θj j) * T.diagDir2) qbar) := by
                  rw [RigidTable.hoverMap_eq]; exact congrArg (_ - ·) hqbar_solve
            _ = solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2)
                  ((N (idx .A + j) - N (idx .C + j)) / T.diag1)
                  ((N (idx .B + j) - N (idx .D + j)) / T.diag2) := by
                  rw [← solve2_linear_sub]
                  exact congrArg₂ (solve2 _ _) (hdiff_s .A .C T.diag1 rfl)
                    (hdiff_s .B .D T.diag2 rfl)
        rw [hsub]
        set M_N := σ⁻¹ * Real.sqrt (n : ℝ) * (W + η * D)
        have hMN_nn : 0 ≤ M_N := by positivity
        have hpair : ∀ E₁ E₂ : TableLeg, ∀ d : ℝ, T.dMin ≤ d →
            |(N (idx E₁ + j) - N (idx E₂ + j)) / d| ≤ 2 * M_N / T.dMin := by
          intro E₁ E₂ d hd
          have hd0 : 0 < d := hd_pos.trans_le hd
          rw [abs_div, abs_of_pos hd0]
          have htri : |N (idx E₁ + j) - N (idx E₂ + j)| ≤ 2 * M_N := by
            calc
              |N (idx E₁ + j) - N (idx E₂ + j)| ≤ |N (idx E₁ + j)| + |N (idx E₂ + j)| :=
                abs_sub _ _
              _ ≤ M_N + M_N := add_le_add (hN_inf _) (hN_inf _)
              _ = 2 * M_N := by ring
          exact div_le_div₀ (by positivity) htri hd_pos hd
        have hbound := T.norm_solve2_le (θj j) (by positivity : 0 ≤ 2 * M_N / T.dMin)
          (hpair .A .C T.diag1 (min_le_left _ _)) (hpair .B .D T.diag2 (min_le_right _ _))
        calc
          ‖solve2 (rot (θj j) * T.diagDir1) (rot (θj j) * T.diagDir2) _ _‖
            ≤ T.K * (2 * M_N / T.dMin) := hbound
          _ = 2 * T.K / T.dMin * M_N := by ring
      have hmul : ‖qj j - qbar‖ * (1 - lam') ≤
          2 * T.K / T.dMin * (σ⁻¹ * Real.sqrt (n : ℝ) * (W + η * D)) := by
        linarith only [hcontr, hQbar]
      have hdiv := (le_div_iff₀ h1m_pos).mpr hmul
      have heqA : (2 * T.K / T.dMin * (σ⁻¹ * Real.sqrt (n : ℝ) * (W + η * D))) / (1 - lam') =
          A * (W + η * D) := by
        simp only [A]; field_simp [hσ_pos.ne', hd_pos.ne', h1m_pos.ne']
      rwa [heqA] at hdiv
    have h1mAη : 0 < 1 - A * η := by
      have : 1 ≤ (n : ℝ) + 1 := by linarith only [hn_pos]
      nlinarith only [hAη, hA_pos, hη_nn, this]
    have hD_le : D ≤ A * W / (1 - A * η) := by
      rw [le_div_iff₀ h1mAη]
      linarith only [hD_le_rec]
    -- Step 4: Orbit sum `|∑_j w_j| ≤ n η D < W` (when `W > 0`)
    have hsum_w : ∑ j : ZMod n, wj j = ∑ j : ZMod n, ej j := by
      have hcirc0 : ∑ j : ZMod n, circulantOp T idx Gbar j = 0 := by
        simp only [circulantOp]
        rw [Finset.sum_comm]
        have hshift : ∀ E : TableLeg, ∑ j : ZMod n, Gbar (idx E + j) = ∑ i : ZMod n, Gbar i :=
          fun E ↦ Fintype.sum_equiv (Equiv.addLeft (idx E)) _ _ fun _ ↦ rfl
        have : ∑ E : TableLeg, ∑ j : ZMod n, T.cWeight E * Gbar (idx E + j) =
            (∑ E : TableLeg, T.cWeight E) * ∑ i : ZMod n, Gbar i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun E _ ↦ by rw [← Finset.mul_sum, hshift E]
        rw [this, T.sum_cWeight, zero_mul]
      have heq : ∀ j : ZMod n, wj j = circulantOp T idx Gbar j + ej j := fun j ↦ by
        simp only [ej]; ring
      simp_rw [heq, Finset.sum_add_distrib, hcirc0, zero_add]
    have hsum_bound : |∑ j : ZMod n, wj j| ≤ (n : ℝ) * η * D := by
      rw [hsum_w]
      calc
        |∑ j : ZMod n, ej j| ≤ ∑ j : ZMod n, |ej j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ZMod n, η * D := Finset.sum_le_sum fun j _ ↦
            (hej_le j).trans (mul_le_mul_of_nonneg_left (hD_ge j) hη_nn)
        _ = (n : ℝ) * η * D := by simp [mul_assoc]
    have hratio_lt : (n : ℝ) * A * η / (1 - A * η) < 1 := by
      rw [div_lt_one h1mAη]; linarith only [hAη]
    constructor
    · by_contra hall
      push Not at hall
      have hW_pos : 0 < W := (hall 0).trans_le ((le_abs_self _).trans (hW_ge 0))
      have hsum_ge_W : W ≤ ∑ j : ZMod n, wj j := by
        obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : ZMod n ↦ |wj j|)
        have h1 : W = wj jmax := by
          change Finset.univ.sup' Finset.univ_nonempty (fun j : ZMod n ↦ |wj j|) = wj jmax
          rw [hjmax, abs_of_pos (hall jmax)]
        rw [h1]
        exact Finset.single_le_sum (fun j _ ↦ (hall j).le) (Finset.mem_univ jmax)
      have hlt : |∑ j : ZMod n, wj j| < W := by
        calc
          |∑ j : ZMod n, wj j| ≤ (n : ℝ) * η * D := hsum_bound
          _ ≤ (n : ℝ) * η * (A * W / (1 - A * η)) :=
              mul_le_mul_of_nonneg_left hD_le (by positivity)
          _ = ((n : ℝ) * A * η / (1 - A * η)) * W := by ring
          _ < 1 * W := mul_lt_mul_of_pos_right hratio_lt hW_pos
          _ = W := one_mul W
      linarith only [hsum_ge_W, hlt, le_abs_self (∑ j : ZMod n, wj j)]
    · by_contra hall
      push Not at hall
      have hW_pos : 0 < W := by
        have : 0 < -wj 0 := neg_pos.mpr (hall 0)
        exact this.trans_le ((neg_le_abs _).trans (hW_ge 0))
      have hsum_ge_W : W ≤ -∑ j : ZMod n, wj j := by
        obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : ZMod n ↦ |wj j|)
        have h1 : W = -wj jmax := by
          change Finset.univ.sup' Finset.univ_nonempty (fun j : ZMod n ↦ |wj j|) = -wj jmax
          rw [hjmax, abs_of_neg (hall jmax)]
        rw [h1, ← Finset.sum_neg_distrib]
        exact Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr (hall j).le) (Finset.mem_univ jmax)
      have hlt : |∑ j : ZMod n, wj j| < W := by
        calc
          |∑ j : ZMod n, wj j| ≤ (n : ℝ) * η * D := hsum_bound
          _ ≤ (n : ℝ) * η * (A * W / (1 - A * η)) :=
              mul_le_mul_of_nonneg_left hD_le (by positivity)
          _ = ((n : ℝ) * A * η / (1 - A * η)) * W := by ring
          _ < 1 * W := mul_lt_mul_of_pos_right hratio_lt hW_pos
          _ = W := one_mul W
      linarith only [hsum_ge_W, hlt, neg_le_abs (∑ j : ZMod n, wj j)]
  refine ⟨horbit, ?_⟩
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := horbit hSmall 0
  set θ₁ := 0 + 2 * Real.pi * (j₁.val : ℝ) / (n : ℝ)
  set θ₂ := 0 + 2 * Real.pi * (j₂.val : ℝ) / (n : ℝ)
  have hzero : ∃ θ : ℝ, T.wobbleAC g hg hSmall θ = 0 := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc h12
        (T.continuous_wobbleAC hg hSmall).continuousOn ⟨hj₁, hj₂⟩
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' h21
        (T.continuous_wobbleAC hg hSmall).continuousOn ⟨hj₁, hj₂⟩
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hzero
  obtain ⟨q, c, hground⟩ := (T.four_feet_iff_wobbleAC_eq_zero hg hSmall θ).1.mpr hθ
  exact ⟨θ, q, c, hground⟩

/-! ### 4. Corollary 5.12 (Hexagonal Table) and Theorem B -/

/-- Exact geometric parameters of `hexagonalRigidTable`: `IsNonDegenerateRational 6`,
`d_min = √3`, `K = 2`, and spectral gap `σ = 2 / √3`. -/
theorem hexagonalRigidTable_params :
    hexagonalRigidTable.IsNonDegenerateRational 6 ∧
      hexagonalRigidTable.dMin = Real.sqrt 3 ∧
      hexagonalRigidTable.K = 2 ∧
      ∀ s : ZMod 6, s ≠ 0 → s ≠ 1 → s ≠ -1 →
        2 / Real.sqrt 3 ≤ ‖hexagonalRigidTable.modeMultiplier (s.val : ℤ)‖ := by
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hunit : ∀ E : TableLeg, hexagonalRigidTable.unitFoot E = hexagonalRigidTable.foot E := by
    intro E; simp [RigidTable.unitFoot_eq, hexagonalRigidTable_radius]
  have hrat : hexagonalRigidTable.IsRational 6 := by
    refine ⟨by norm_num, fun E ↦ match E with | .A => 0 | .B => 1 | .C => 2 | .D => 3, fun E ↦ ?_⟩
    rw [hunit]
    cases E
    · change rot 0 = rot (2 * Real.pi * ((0 : ℕ) : ℝ) / 6); congr 1; ring
    · change rot (Real.pi / 3) = rot (2 * Real.pi * ((1 : ℕ) : ℝ) / 6); congr 1; ring
    · change rot (2 * Real.pi / 3) = rot (2 * Real.pi * ((2 : ℕ) : ℝ) / 6); congr 1; ring
    · change rot Real.pi = rot (2 * Real.pi * ((3 : ℕ) : ℝ) / 6); congr 1; ring
  have hmul_val : ∀ k : ℤ, hexagonalRigidTable.modeMultiplier k =
      -(((1 / 3 : ℝ) : ℂ) + ((-(2 / 3) : ℝ) : ℂ) * rot (k * (Real.pi / 3)) +
        ((2 / 3 : ℝ) : ℂ) * rot (k * (2 * Real.pi / 3)) +
        ((-(1 / 3) : ℝ) : ℂ) * rot (k * Real.pi)) := by
    intro k
    have hpow : ∀ x : ℝ, rot x ^ k = rot (k * x) := fun x ↦ by
      rw [rot_eq, rot_eq, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    have huniv : (Finset.univ : Finset TableLeg) = {.A, .B, .C, .D} := rfl
    rw [RigidTable.modeMultiplier_eq, huniv]
    simp_rw [hunit]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton, RigidTable.cWeight_A, RigidTable.cWeight_B,
      RigidTable.cWeight_C, RigidTable.cWeight_D, hexagonalRigidTable_foot_A,
      hexagonalRigidTable_foot_B, hexagonalRigidTable_foot_C, hexagonalRigidTable_foot_D,
      hexagonalRigidTable_τ, hexagonalRigidTable_μ, rot_zero, one_zpow, hpow]
    push_cast; ring
  have hm2 : ‖hexagonalRigidTable.modeMultiplier 2‖ = 2 / Real.sqrt 3 := by
    rw [hmul_val 2]
    have h2eq : -(((1 / 3 : ℝ) : ℂ) + ((-(2 / 3) : ℝ) : ℂ) * rot ((2 : ℤ) * (Real.pi / 3)) +
        ((2 / 3 : ℝ) : ℂ) * rot ((2 : ℤ) * (2 * Real.pi / 3)) +
        ((-(1 / 3) : ℝ) : ℂ) * rot ((2 : ℤ) * Real.pi)) =
        (((2 * Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I) := by
      have h21 : (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
      have h43 : (2 : ℝ) * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
      apply Complex.ext
      · simp only [Int.cast_ofNat, rot_eq, Complex.neg_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          h21, h43, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_pi_div_three, Real.cos_two_pi]
        norm_num
      · simp only [Int.cast_ofNat, rot_eq, Complex.neg_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          h21, h43, Real.sin_pi_sub, Real.sin_add_pi, Real.sin_pi_div_three, Real.sin_two_pi]
        ring
    rw [h2eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3]
    rw [Real.sq_sqrt (by norm_num)]
  have hm3 : ‖hexagonalRigidTable.modeMultiplier 3‖ = 2 := by
    rw [hmul_val 3]
    have h3eq : -(((1 / 3 : ℝ) : ℂ) + ((-(2 / 3) : ℝ) : ℂ) * rot ((3 : ℤ) * (Real.pi / 3)) +
        ((2 / 3 : ℝ) : ℂ) * rot ((3 : ℤ) * (2 * Real.pi / 3)) +
        ((-(1 / 3) : ℝ) : ℂ) * rot ((3 : ℤ) * Real.pi)) = (-2 : ℂ) := by
      have h31 : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
      have h32 : (3 : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi := by ring
      have h33 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
      apply Complex.ext
      · simp only [Int.cast_ofNat, rot_eq, Complex.neg_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, h31, h32, h33, Real.cos_add_two_pi, Real.cos_pi,
          Real.cos_two_pi, Real.sin_add_two_pi, Real.sin_pi, Real.sin_two_pi, Complex.re_ofNat]
        norm_num
      · simp only [Int.cast_ofNat, rot_eq, Complex.neg_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, h31, h32, h33, Real.cos_add_two_pi, Real.cos_pi,
          Real.cos_two_pi, Real.sin_add_two_pi, Real.sin_pi, Real.sin_two_pi, Complex.im_ofNat]
        norm_num
    rw [h3eq]; norm_num
  have hm4 : ‖hexagonalRigidTable.modeMultiplier 4‖ = 2 / Real.sqrt 3 := by
    have hper : hexagonalRigidTable.modeMultiplier 4 = hexagonalRigidTable.modeMultiplier (-2) := by
      have h6 : ∀ E : TableLeg, hexagonalRigidTable.unitFoot E ^ (6 : ℤ) = 1 := by
        intro E; rw [hunit]
        cases E
        · simp [hexagonalRigidTable_foot_A, rot_zero]
        · simp only [hexagonalRigidTable_foot_B, rot_eq, ← Complex.exp_int_mul, Int.cast_ofNat]
          rw [show (6 : ℂ) * ((Real.pi / 3 : ℝ) * Complex.I) = 2 * Real.pi * Complex.I by
            push_cast; ring, Complex.exp_two_pi_mul_I]
        · simp only [hexagonalRigidTable_foot_C, rot_eq, ← Complex.exp_int_mul, Int.cast_ofNat]
          rw [show (6 : ℂ) * ((2 * Real.pi / 3 : ℝ) * Complex.I) =
            ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
        · simp only [hexagonalRigidTable_foot_D, rot_eq, ← Complex.exp_int_mul, Int.cast_ofNat]
          rw [show (6 : ℂ) * ((Real.pi : ℝ) * Complex.I) =
            ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      simp only [RigidTable.modeMultiplier_eq]
      congr 1; refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [show (4 : ℤ) = 6 + (-2) by norm_num, zpow_add₀ (hexagonalRigidTable.unitFoot_ne_zero E),
        h6 E, one_mul]
    rw [hper, hexagonalRigidTable.modeMultiplier_neg 2, Complex.star_def, Complex.norm_conj, hm2]
  have hσ_all : ∀ s : ZMod 6, s ≠ 0 → s ≠ 1 → s ≠ -1 →
      2 / Real.sqrt 3 ≤ ‖hexagonalRigidTable.modeMultiplier (s.val : ℤ)‖ := by
    intro s h0 h1 hm1
    fin_cases s
    · exact absurd rfl h0
    · exact absurd rfl h1
    · change 2 / Real.sqrt 3 ≤ ‖hexagonalRigidTable.modeMultiplier 2‖; rw [hm2]
    · change 2 / Real.sqrt 3 ≤ ‖hexagonalRigidTable.modeMultiplier 3‖; rw [hm3]
      have hsq3 : 1 < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith
    · change 2 / Real.sqrt 3 ≤ ‖hexagonalRigidTable.modeMultiplier 4‖; rw [hm4]
    · change (5 : ZMod 6) ≠ -1 at hm1; exact absurd rfl hm1
  have hnd : hexagonalRigidTable.IsNonDegenerateRational 6 := by
    refine ⟨hrat, fun s h0 h1 hm1 ↦ ?_⟩
    have hpos : 0 < ‖hexagonalRigidTable.modeMultiplier (s.val : ℤ)‖ :=
      lt_of_lt_of_le (by positivity) (hσ_all s h0 h1 hm1)
    exact norm_pos_iff.mp hpos
  have hd1 : hexagonalRigidTable.diag1 = Real.sqrt 3 := by
    rw [RigidTable.diag1_eq]
    have hsq : ‖hexagonalRigidTable.foot .A - hexagonalRigidTable.foot .C‖ ^ 2 = 3 := by
      rw [complex_norm_sq_eq]
      simp only [hexagonalRigidTable_foot_A, hexagonalRigidTable_foot_C, rot_eq, Complex.sub_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_zero,
        Real.sin_zero, h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hd2 : hexagonalRigidTable.diag2 = Real.sqrt 3 := by
    rw [RigidTable.diag2_eq]
    have hsq : ‖hexagonalRigidTable.foot .B - hexagonalRigidTable.foot .D‖ ^ 2 = 3 := by
      rw [complex_norm_sq_eq]
      simp only [hexagonalRigidTable_foot_B, hexagonalRigidTable_foot_D, rot_eq, Complex.sub_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  have hdmin : hexagonalRigidTable.dMin = Real.sqrt 3 := by
    rw [RigidTable.dMin_eq, hd1, hd2, min_self]
  have hK : hexagonalRigidTable.K = 2 := by
    have hinner : |inner ℝ hexagonalRigidTable.diagDir1 hexagonalRigidTable.diagDir2| = 1 / 2 := by
      rw [RigidTable.diagDir1_eq, RigidTable.diagDir2_eq, hd1, hd2, real_inner_smul_left,
        real_inner_smul_right]
      have hdot : inner ℝ (hexagonalRigidTable.foot .A - hexagonalRigidTable.foot .C)
          (hexagonalRigidTable.foot .B - hexagonalRigidTable.foot .D) = 3 / 2 := by
        rw [complex_inner_eq]
        simp only [hexagonalRigidTable_foot_A, hexagonalRigidTable_foot_B,
          hexagonalRigidTable_foot_C, hexagonalRigidTable_foot_D, rot_eq, Complex.sub_re,
          Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_zero,
          Real.sin_zero, h23, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
          Real.sin_pi_div_three, Real.cos_pi, Real.sin_pi]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [hdot, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [RigidTable.K_eq, RigidTable.diagAngle_eq, hinner, harc]
    have harg : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six]
    norm_num
  exact ⟨hnd, hdmin, hK, hσ_all⟩

/-- **Corollary 5.12** (`wobbly28.tex`, lines 1047–1052): the hexagonal table (`r = 1`, feet at
`0, π/3, 2π/3, π`) can be stabilized by rotation on every terrain with Lipschitz constant
`L ≤ 0.065`. -/
theorem hexagonalRigidTable_canBeStabilized {g : ℂ → ℝ} {L : NNReal} (hg : LipschitzWith L g)
    (hL : (L : ℝ) ≤ 0.065) :
    hexagonalRigidTable.CanBeStabilized g := by
  obtain ⟨hnd, hdmin, hK, hσ⟩ := hexagonalRigidTable_params
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hsq2_ub : Real.sqrt 2 < 1.415 := by
    have : (Real.sqrt 2) ^ 2 < 1.415 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hL2_ub : (L : ℝ) ^ 2 ≤ 0.065 ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have ht_le : Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ) ≤ 1 / 2 := by
    rw [hK]; nlinarith
  have hlam'_eq : (4 / Real.sqrt 3) * (hexagonalRigidTable.radius / hexagonalRigidTable.dMin) *
      hexagonalRigidTable.K * (L : ℝ) * (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ)) =
      16 * Real.sqrt 2 / 3 * (L : ℝ) ^ 2 := by
    rw [hdmin, hK, show hexagonalRigidTable.radius = 1 from rfl]
    have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
    field_simp [hsq3_ne]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hlam'_ub : 16 * Real.sqrt 2 / 3 * (L : ℝ) ^ 2 < 0.032 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hlam'_lt : (4 / Real.sqrt 3) * (hexagonalRigidTable.radius / hexagonalRigidTable.dMin) *
      hexagonalRigidTable.K * (L : ℝ) * (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ)) < 1 := by
    rw [hlam'_eq]; linarith
  have hAη_eq : ((6 : ℝ) + 1) *
      (2 * hexagonalRigidTable.K * Real.sqrt (6 : ℝ) /
        (2 / Real.sqrt 3 * hexagonalRigidTable.dMin *
          (1 - (4 / Real.sqrt 3) * (hexagonalRigidTable.radius / hexagonalRigidTable.dMin) *
            hexagonalRigidTable.K * (L : ℝ) *
            (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ))))) *
      ((4 / Real.sqrt 3) * hexagonalRigidTable.radius * (L : ℝ) *
        (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ))) =
      224 * (L : ℝ) ^ 2 / (1 - 16 * Real.sqrt 2 / 3 * (L : ℝ) ^ 2) := by
    rw [hlam'_eq, hdmin, hK, hsq6, show hexagonalRigidTable.radius = 1 from rfl]
    have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
    have h1m : 1 - 16 * Real.sqrt 2 / 3 * (L : ℝ) ^ 2 ≠ 0 := by linarith
    field_simp [hsq3_ne, h1m]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq2]
    ring
  have hAη_lt : ((6 : ℝ) + 1) *
      (2 * hexagonalRigidTable.K * Real.sqrt (6 : ℝ) /
        (2 / Real.sqrt 3 * hexagonalRigidTable.dMin *
          (1 - (4 / Real.sqrt 3) * (hexagonalRigidTable.radius / hexagonalRigidTable.dMin) *
            hexagonalRigidTable.K * (L : ℝ) *
            (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ))))) *
      ((4 / Real.sqrt 3) * hexagonalRigidTable.radius * (L : ℝ) *
        (Real.sqrt 2 * hexagonalRigidTable.K * (L : ℝ))) < 1 := by
    rw [hAη_eq, div_lt_one (by linarith)]
    nlinarith
  exact (hexagonalRigidTable.orbit_stabilization hnd (by positivity) hσ hg ht_le hlam'_lt
    hAη_lt).2

/-- **Theorem B** (`wobbly28.tex`, lines 179–184; combining Theorem 5.11 and Corollary 5.12):
(a) Every rational non-degenerate cyclic table admits an explicit slope threshold `L₀ > 0`
    depending only on the table such that `T` can be stabilized on every `L`-Lipschitz terrain
    with `L ≤ L₀`.
(b) In particular, the hexagonal table (`r = 1`, feet at `0, π/3, 2π/3, π`) can be stabilized on
    every terrain with Lipschitz constant `L ≤ 0.065`. -/
theorem theorem_B :
    (∀ (T : RigidTable) (n : ℕ), T.IsNonDegenerateRational n →
      ∃ L₀ > (0 : ℝ), ∀ {g : ℂ → ℝ} {L : NNReal},
        LipschitzWith L g → (L : ℝ) ≤ L₀ → T.CanBeStabilized g) ∧
    (∀ {g : ℂ → ℝ} {L : NNReal},
      LipschitzWith L g → (L : ℝ) ≤ 0.065 → hexagonalRigidTable.CanBeStabilized g) := by
  refine ⟨fun T n hND ↦ ?_, fun hg hL ↦ hexagonalRigidTable_canBeStabilized hg hL⟩
  rcases hND with ⟨hRat, hnondeg⟩
  have hn4 : 4 ≤ n := hRat.1
  have : NeZero n := ⟨by omega⟩
  let S : Finset (ZMod n) := Finset.univ.filter fun s : ZMod n ↦ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1
  have h2_mem : (2 : ZMod n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hd; omega
    · intro h0
      have h1 : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h0
      have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h1
      have := Nat.le_of_dvd one_pos hd; omega
    · intro h0
      have h3 : ((3 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h0
      have hd : n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 n).mp h3
      have := Nat.le_of_dvd (by norm_num) hd; omega
  have hS_ne : S.Nonempty := ⟨2, h2_mem⟩
  let σ : ℝ := S.inf' hS_ne fun s ↦ ‖T.modeMultiplier (s.val : ℤ)‖
  have hσ_pos : 0 < σ := by
    rw [Finset.lt_inf'_iff]
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact norm_pos_iff.mpr (hnondeg s hs.1 hs.2.1 hs.2.2)
  have hσ : ∀ s : ZMod n, s ≠ 0 → s ≠ 1 → s ≠ -1 → σ ≤ ‖T.modeMultiplier (s.val : ℤ)‖ := by
    intro s h0 h1 hm1
    have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, h0, h1, hm1⟩
    exact Finset.inf'_le (s := S) (fun s ↦ ‖T.modeMultiplier (s.val : ℤ)‖) hs
  have hK := T.K_pos; have hr := T.radius_pos; have hd := T.dMin_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let c1 : ℝ := 1 / (2 * Real.sqrt 2 * T.K)
  let c2 : ℝ := Real.sqrt (Real.sqrt 3 * T.dMin / (8 * Real.sqrt 2 * T.radius * T.K ^ 2))
  let c3 : ℝ := Real.sqrt (Real.sqrt 3 * σ * T.dMin /
    (32 * Real.sqrt 2 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) * T.radius * T.K ^ 2))
  have hc1_pos : 0 < c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  have hc3_pos : 0 < c3 := by positivity
  refine ⟨min c1 (min c2 c3), lt_min hc1_pos (lt_min hc2_pos hc3_pos), fun {g} {L} hg hL_le ↦ ?_⟩
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hLc1 : (L : ℝ) ≤ c1 := hL_le.trans (min_le_left _ _)
  have hLc2 : (L : ℝ) ≤ c2 := hL_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLc3 : (L : ℝ) ≤ c3 := hL_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : Real.sqrt 2 * T.K * (L : ℝ) ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * Real.sqrt 2 * T.K by positivity)).mp hLc1
    linarith
  have hlam'_le : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
      (Real.sqrt 2 * T.K * (L : ℝ)) ≤ 1 / 2 := by
    have hsq : (L : ℝ) ^ 2 ≤ Real.sqrt 3 * T.dMin / (8 * Real.sqrt 2 * T.radius * T.K ^ 2) := by
      have h1 := pow_le_pow_left₀ hL0 hLc2 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul := (le_div_iff₀ (show 0 < 8 * Real.sqrt 2 * T.radius * T.K ^ 2 by positivity)).mp hsq
    have hden : 0 < Real.sqrt 3 * T.dMin := by positivity
    rw [show (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
        (Real.sqrt 2 * T.K * (L : ℝ)) =
        (4 * Real.sqrt 2 * T.radius * T.K ^ 2 * (L : ℝ) ^ 2) / (Real.sqrt 3 * T.dMin) by ring,
      div_le_iff₀ hden]
    linarith
  have hlam' : (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
      (Real.sqrt 2 * T.K * (L : ℝ)) < 1 := by linarith
  have hAη : ((n : ℝ) + 1) *
      (2 * T.K * Real.sqrt (n : ℝ) /
        (σ * T.dMin * (1 - (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
          (Real.sqrt 2 * T.K * (L : ℝ))))) *
      ((4 / Real.sqrt 3) * T.radius * (L : ℝ) * (Real.sqrt 2 * T.K * (L : ℝ))) < 1 := by
    have hsq : (L : ℝ) ^ 2 ≤ Real.sqrt 3 * σ * T.dMin /
        (32 * Real.sqrt 2 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) * T.radius * T.K ^ 2) := by
      have h1 := pow_le_pow_left₀ hL0 hLc3 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hden_c3 :
        0 < 32 * Real.sqrt 2 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) * T.radius * T.K ^ 2 := by
      positivity
    have hmul := (le_div_iff₀ hden_c3).mp hsq
    have h1m_ge : 1 / 2 ≤ 1 - (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
        (Real.sqrt 2 * T.K * (L : ℝ)) := by linarith
    set lam' := (4 / Real.sqrt 3) * (T.radius / T.dMin) * T.K * (L : ℝ) *
      (Real.sqrt 2 * T.K * (L : ℝ))
    have h1m_pos : 0 < 1 - lam' := by linarith
    have heq : ((n : ℝ) + 1) * (2 * T.K * Real.sqrt (n : ℝ) / (σ * T.dMin * (1 - lam'))) *
        ((4 / Real.sqrt 3) * T.radius * (L : ℝ) * (Real.sqrt 2 * T.K * (L : ℝ))) =
        (8 * Real.sqrt 2 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) * T.radius * T.K ^ 2 * (L : ℝ) ^ 2) /
          (Real.sqrt 3 * σ * T.dMin * (1 - lam')) := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', hσ_pos.ne', hd.ne',
        h1m_pos.ne']
      ring
    rw [heq, div_lt_one (by positivity)]
    have hhalf : Real.sqrt 3 * σ * T.dMin / 2 ≤ Real.sqrt 3 * σ * T.dMin * (1 - lam') := by
      have : 0 < Real.sqrt 3 * σ * T.dMin := by positivity
      nlinarith
    have hquarter : 8 * Real.sqrt 2 * ((n : ℝ) + 1) * Real.sqrt (n : ℝ) * T.radius * T.K ^ 2 *
        (L : ℝ) ^ 2 ≤ Real.sqrt 3 * σ * T.dMin / 4 := by linarith
    have hpos3 : 0 < Real.sqrt 3 * σ * T.dMin := by positivity
    linarith
  exact (T.orbit_stabilization ⟨hRat, hnondeg⟩ hσ_pos hσ hg ht hlam' hAη).2

end Papers.arxiv_2004_09260
