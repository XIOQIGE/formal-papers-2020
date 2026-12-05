module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Eischen and Stephan Ramon Garcia,
   "A Gallery of Gaussian Periods", arXiv:2012.10015 (v1), https://arxiv.org/abs/2012.10015v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2012_10015.Defs

/-!
# Dihedral Symmetry of Gaussian Period Plot Sets

This module defines the canonical isometric left action of the dihedral group `DihedralGroup k`
(of order $2k$ for $k > 0$, see `DihedralGroup.card`) on $\mathbb{C}$, formalizes $k$-fold
dihedral symmetry for subsets of $\mathbb{C}$, proves that the Gaussian period plot set
$\mathsf{G}(n, \omega)$ has $\gcd(|\omega - 1|, n)$-fold dihedral symmetry (and hence $m$-fold
dihedral symmetry for every positive common divisor $m$), and verifies the concrete symmetry orders
for the three gallery examples of Figure 3.

## Main declarations

- **Dihedral action and $k$-fold symmetry**:
  - `Complex.dihedralAct`, `Complex.dihedralAct_def`, `Complex.dihedralAct_r`,
    `Complex.dihedralAct_sr`, `Complex.dihedralAct_one`, `Complex.dihedralAct_mul`,
    `Complex.dihedralAct_r_one`, `Complex.dihedralAct_sr_zero`, `Complex.dihedralAct_mul_r_one`,
    `Complex.norm_dihedralAct`.
  - `Complex.HasDihedralSymmetry`, `Complex.hasDihedralSymmetry_def`,
    `Complex.hasDihedralSymmetry_iff`, `Complex.HasDihedralSymmetry.of_dvd`.
- **Dihedral symmetry of $\mathsf{G}(n, \omega)$**:
  - `Complex.exp_two_pi_I_div_mul_gaussianPeriod`, `Complex.star_mem_gaussianPeriodSet`,
    `Complex.exp_two_pi_I_div_mul_mem_gaussianPeriodSet`,
    `Complex.hasDihedralSymmetry_gaussianPeriodSet_of_dvd`,
    `Complex.hasDihedralSymmetry_gaussianPeriodSet`.
- **Concrete symmetry examples**:
  - `Complex.gcd_29070_1189`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_29070_1189`,
  - `Complex.gcd_70091_21792`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_70091_21792`,
  - `Complex.gcd_255255_254`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_255255_254`.

## Source correspondence

Formalizes the dihedral symmetry section of `GaussianFinal.tex`
(`arXiv:2012.10015v1`, "Asymptotic behavior"):
- Definition of $k$-fold dihedral symmetry (invariance under `DihedralGroup k` of order $2k$,
  equivalently complex conjugation and rotation by $2\pi / k$):
  `Complex.dihedralAct`, `Complex.HasDihedralSymmetry`, `Complex.hasDihedralSymmetry_iff`,
  `Complex.HasDihedralSymmetry.of_dvd`.
- $\gcd(\omega - 1, n)$-fold dihedral symmetry of $\mathsf{G}(n, \omega)$:
  `Complex.exp_two_pi_I_div_mul_gaussianPeriod`,
  `Complex.hasDihedralSymmetry_gaussianPeriodSet_of_dvd`,
  `Complex.hasDihedralSymmetry_gaussianPeriodSet`.
- Concrete parameters (`\label{Figure:Rotate}`, `\label{Figure:Rotate:a}`,
  `\label{Figure:Rotate:c}`):
  - $n = 29070, \omega = 1189, \gcd(1188, 29070) = 18$:
    `Complex.gcd_29070_1189`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_29070_1189`.
  - $n = 70091, \omega = 21792, \gcd(21791, 70091) = 7$:
    `Complex.gcd_70091_21792`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_70091_21792`.
  - $n = 255255, \omega = 254, \gcd(253, 255255) = 11$:
    `Complex.gcd_255255_254`, `Complex.hasDihedralSymmetry_gaussianPeriodSet_255255_254`.
-/

public section

namespace Papers.arxiv_2012_10015

namespace Complex

/-! ### Canonical dihedral action and $k$-fold dihedral symmetry -/

/-- The canonical isometric left action of `DihedralGroup k` on `ℂ`: a rotation
`DihedralGroup.r i` acts by $z \mapsto e^{2 \pi i \cdot i / k} z$, and a reflection
`DihedralGroup.sr i` acts by $z \mapsto e^{-2 \pi i \cdot i / k} \overline{z}$. -/
noncomputable def dihedralAct (k : ℕ) : DihedralGroup k → ℂ → ℂ
  | DihedralGroup.r i, z =>
    Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * z
  | DihedralGroup.sr i, z =>
    Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * starRingEnd ℂ z

/-- Definitional unfolding of `Complex.dihedralAct`. -/
theorem dihedralAct_def (k : ℕ) (g : DihedralGroup k) (z : ℂ) :
    dihedralAct k g z =
      match g with
      | DihedralGroup.r i =>
        Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * z
      | DihedralGroup.sr i =>
        Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * starRingEnd ℂ z := by
  cases g <;> rfl

/-- Action of a rotation `DihedralGroup.r i` under `Complex.dihedralAct`. -/
@[simp, grind =]
theorem dihedralAct_r (k : ℕ) (i : ZMod k) (z : ℂ) :
    dihedralAct k (DihedralGroup.r i) z =
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * z := by
  rfl

/-- Action of a reflection `DihedralGroup.sr i` under `Complex.dihedralAct`. -/
@[simp, grind =]
theorem dihedralAct_sr (k : ℕ) (i : ZMod k) (z : ℂ) :
    dihedralAct k (DihedralGroup.sr i) z =
      Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ)) * starRingEnd ℂ z := by
  rfl

private lemma exp_two_pi_I_div_eq_of_zmod {k : ℕ} (hk : 0 < k) {a b : ℤ}
    (hab : (a : ZMod k) = (b : ZMod k)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (k : ℂ)) := by
  have hmod : a ≡ b [ZMOD (k : ℤ)] := (ZMod.intCast_eq_intCast_iff a b k).mp hab
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have ha : (a : ℂ) = (b : ℂ) + (t : ℂ) * (k : ℂ) := by
    have h1 : a = b + (k : ℤ) * t := by linarith
    push_cast [h1]
    ring
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [ha]
  have harg :
      2 * Real.pi * Complex.I * ((b : ℂ) + (t : ℂ) * (k : ℂ)) / (k : ℂ) =
        2 * Real.pi * Complex.I * (b : ℂ) / (k : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hk0]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma conj_exp_two_pi_I_div (k : ℕ) (a : ℤ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  ring

private lemma conj_exp_neg_two_pi_I_div (k : ℕ) (a : ℤ) :
    starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  ring

/-- The identity of `DihedralGroup k` acts trivially on `ℂ` under `Complex.dihedralAct`. -/
@[simp, grind =]
theorem dihedralAct_one (k : ℕ) (z : ℂ) : dihedralAct k 1 z = z := by
  rw [DihedralGroup.one_def, dihedralAct_r, ZMod.val_zero]
  simp

/-- For `0 < k`, `Complex.dihedralAct k` is a left group action of `DihedralGroup k` on `ℂ`. -/
theorem dihedralAct_mul {k : ℕ} (hk : 0 < k) (g h : DihedralGroup k) (z : ℂ) :
    dihedralAct k (g * h) z = dihedralAct k g (dihedralAct k h z) := by
  have : NeZero k := ⟨hk.ne'⟩
  cases g with
  | r i =>
    cases h with
    | r j =>
      simp only [DihedralGroup.r_mul_r, dihedralAct_r]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 1
      have harg :
          2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) +
              2 * Real.pi * Complex.I * (j.val : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * (((i.val : ℤ) + (j.val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      rw [harg]
      exact exp_two_pi_I_div_eq_of_zmod hk (by simp)
    | sr j =>
      simp only [DihedralGroup.r_mul_sr, dihedralAct_sr, dihedralAct_r]
      rw [← mul_assoc, ← Complex.exp_add]
      have hargL :
          -2 * Real.pi * Complex.I * ((j - i).val : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * ((-((j - i).val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      have hargR :
          2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) +
              -2 * Real.pi * Complex.I * (j.val : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      rw [hargL, hargR]
      congr 1
      exact exp_two_pi_I_div_eq_of_zmod hk (by simp [sub_eq_add_neg])
  | sr i =>
    cases h with
    | r j =>
      simp only [DihedralGroup.sr_mul_r, dihedralAct_sr, dihedralAct_r, map_mul]
      rw [show (j.val : ℂ) = (((j.val : ℤ) : ℂ)) from rfl, conj_exp_two_pi_I_div]
      rw [← mul_assoc, ← Complex.exp_add]
      have hargL :
          -2 * Real.pi * Complex.I * ((i + j).val : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * ((-((i + j).val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      have hargR :
          -2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) +
              -2 * Real.pi * Complex.I * ((j.val : ℤ) : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * ((-(i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      rw [hargL, hargR]
      congr 1
      exact exp_two_pi_I_div_eq_of_zmod hk (by simp [sub_eq_add_neg, add_comm])
    | sr j =>
      simp only [DihedralGroup.sr_mul_sr, dihedralAct_r, dihedralAct_sr, map_mul,
        Complex.conj_conj]
      rw [show (j.val : ℂ) = (((j.val : ℤ) : ℂ)) from rfl, conj_exp_neg_two_pi_I_div]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 1
      have harg :
          -2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) +
              2 * Real.pi * Complex.I * ((j.val : ℤ) : ℂ) / (k : ℂ) =
            2 * Real.pi * Complex.I * (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℂ) / (k : ℂ) := by
        push_cast
        ring
      rw [harg]
      exact exp_two_pi_I_div_eq_of_zmod hk (by simp)

/-- For `0 < k`, `DihedralGroup.r 1` acts under `Complex.dihedralAct k` as rotation by
$2\pi / k$. -/
theorem dihedralAct_mul_r_one {k : ℕ} (hk : 0 < k) (z : ℂ) :
    dihedralAct k (DihedralGroup.r (1 : ZMod k)) z =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * z := by
  have : NeZero k := ⟨hk.ne'⟩
  rw [dihedralAct_r]
  congr 1
  simpa using exp_two_pi_I_div_eq_of_zmod hk (a := ((1 : ZMod k).val : ℤ)) (b := 1) (by simp)

/-- For `1 < k`, `DihedralGroup.r 1` acts under `Complex.dihedralAct k` as rotation by
$2\pi / k$. -/
theorem dihedralAct_r_one {k : ℕ} (hk : 1 < k) (z : ℂ) :
    dihedralAct k (DihedralGroup.r 1) z =
      Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * z :=
  dihedralAct_mul_r_one (lt_trans Nat.zero_lt_one hk) z

/-- `DihedralGroup.sr 0` acts under `Complex.dihedralAct k` as complex conjugation. -/
theorem dihedralAct_sr_zero (k : ℕ) (z : ℂ) :
    dihedralAct k (DihedralGroup.sr 0) z = starRingEnd ℂ z := by
  rw [dihedralAct_sr, ZMod.val_zero]
  simp

/-- `Complex.dihedralAct k` preserves the norm on `ℂ`. -/
theorem norm_dihedralAct (k : ℕ) (g : DihedralGroup k) (z : ℂ) :
    ‖dihedralAct k g z‖ = ‖z‖ := by
  cases g with
  | r i =>
    rw [dihedralAct_r, norm_mul]
    have harg :
        2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) =
          ((2 * Real.pi * (i.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  | sr i =>
    rw [dihedralAct_sr, norm_mul, Complex.norm_conj]
    have harg :
        -2 * Real.pi * Complex.I * (i.val : ℂ) / (k : ℂ) =
          ((-2 * Real.pi * (i.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A subset `S ⊆ ℂ` has `k`-fold dihedral symmetry if it is invariant under the canonical
action of `DihedralGroup k` on `ℂ`. -/
def HasDihedralSymmetry (k : ℕ) (S : Set ℂ) : Prop :=
  ∀ g : DihedralGroup k, ∀ z ∈ S, dihedralAct k g z ∈ S

/-- Definitional unfolding of `Complex.HasDihedralSymmetry`. -/
theorem hasDihedralSymmetry_def (k : ℕ) (S : Set ℂ) :
    HasDihedralSymmetry k S ↔ ∀ g : DihedralGroup k, ∀ z ∈ S, dihedralAct k g z ∈ S := by
  rfl

/-- For `0 < k`, a subset `S ⊆ ℂ` has `k`-fold dihedral symmetry if and only if it is invariant
under complex conjugation and rotation by $2\pi / k$ about the origin. -/
theorem hasDihedralSymmetry_iff {k : ℕ} (hk : 0 < k) (S : Set ℂ) :
    HasDihedralSymmetry k S ↔
      (∀ z ∈ S, starRingEnd ℂ z ∈ S) ∧
        (∀ z ∈ S, Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) * z ∈ S) := by
  have : NeZero k := ⟨hk.ne'⟩
  constructor
  · intro h
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simpa [dihedralAct_sr_zero] using h (DihedralGroup.sr 0) z hz
    · simpa [dihedralAct_mul_r_one hk] using h (DihedralGroup.r 1) z hz
  · rintro ⟨hconj, hrot⟩
    have hpow : ∀ m : ℕ, ∀ z ∈ S, dihedralAct k ((DihedralGroup.r (1 : ZMod k)) ^ m) z ∈ S := by
      intro m
      induction m with
      | zero =>
        intro z hz
        simpa [dihedralAct_one k] using hz
      | succ m ih =>
        intro z hz
        rw [pow_succ', dihedralAct_mul hk, dihedralAct_mul_r_one hk]
        exact hrot _ (ih z hz)
    have hr : ∀ i : ZMod k, ∀ z ∈ S, dihedralAct k (DihedralGroup.r i) z ∈ S := by
      intro i z hz
      have hi : DihedralGroup.r i = (DihedralGroup.r (1 : ZMod k)) ^ i.val := by
        rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      rw [hi]
      exact hpow i.val z hz
    intro g z hz
    cases g with
    | r i => exact hr i z hz
    | sr i =>
      have hsr : DihedralGroup.sr i = DihedralGroup.r (-i) * DihedralGroup.sr 0 := by simp
      rw [hsr, dihedralAct_mul hk, dihedralAct_sr_zero]
      exact hr (-i) (starRingEnd ℂ z) (hconj z hz)

/-- If $0 < k \mid m$ with $0 < m$, then any set with `m`-fold dihedral symmetry also has
`k`-fold dihedral symmetry. (The positivity condition `0 < m` guards against the degenerate
`m = 0` division-by-zero case in `Complex.dihedralAct`.) -/
theorem HasDihedralSymmetry.of_dvd {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m)
    {S : Set ℂ} (hS : HasDihedralSymmetry m S) : HasDihedralSymmetry k S := by
  rcases ((hasDihedralSymmetry_iff hm S).mp hS) with ⟨hconj, hrot⟩
  rcases hkm with ⟨q, rfl⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hm
  have hpow : ∀ a : ℕ, ∀ z ∈ S,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / ((k * q : ℕ) : ℂ)) * z ∈ S := by
    intro a
    induction a with
    | zero =>
      intro z hz
      simpa using hz
    | succ a ih =>
      intro z hz
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ((a + 1 : ℕ) : ℂ) / ((k * q : ℕ) : ℂ)) * z =
            Complex.exp (2 * Real.pi * Complex.I / ((k * q : ℕ) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / ((k * q : ℕ) : ℂ)) * z) := by
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hexp]
      exact hrot _ (ih z hz)
  refine (hasDihedralSymmetry_iff hk S).mpr ⟨hconj, fun z hz ↦ ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have harg :
      2 * Real.pi * Complex.I / (k : ℂ) =
        2 * Real.pi * Complex.I * (q : ℂ) / ((k * q : ℕ) : ℂ) := by
    push_cast
    field_simp [hq0]
  rw [harg]
  exact hpow q z hz

/-! ### Dihedral symmetry of Gaussian period plot sets -/

/-- Multiplying `gaussianPeriod n ω k` by $e^{2\pi i / m}$ shifts the index `k` by `n / m`
whenever $0 < m \mid n$ and `(m : ℤ) ∣ ω - 1`. -/
theorem exp_two_pi_I_div_mul_gaussianPeriod {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ∣ n)
    {ω : ℤ} (hωm : (m : ℤ) ∣ ω - 1) (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * gaussianPeriod n ω k =
      gaussianPeriod n ω (k + (n / m : ℕ)) := by
  set q := n / m with hq_def
  have hmq : m * q = n := Nat.mul_div_cancel' hmn
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hmn) hm
  have hω_mod : ω ≡ 1 [ZMOD (m : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hωm.neg_right)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hn_cast : (n : ℂ) = (m : ℂ) * (q : ℂ) := by exact_mod_cast hmq.symm
  rw [gaussianPeriod_def, gaussianPeriod_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow_mod : ω ^ j ≡ 1 [ZMOD (m : ℤ)] := by simpa using hω_mod.pow j
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hpow_mod.symm
  have hωj : ω ^ j = 1 + (m : ℤ) * t := by linarith
  have hidx : ω ^ j * (k + (q : ℤ)) = ω ^ j * k + (q : ℤ) + t * (n : ℤ) := by
    calc ω ^ j * (k + (q : ℤ))
        = ω ^ j * k + ω ^ j * (q : ℤ) := by ring
      _ = ω ^ j * k + (1 + (m : ℤ) * t) * (q : ℤ) := by rw [hωj]
      _ = ω ^ j * k + (q : ℤ) + t * ((m * q : ℕ) : ℤ) := by push_cast; ring
      _ = ω ^ j * k + (q : ℤ) + t * (n : ℤ) := by rw [hmq]
  have harg :
      2 * Real.pi * Complex.I * ((ω ^ j * (k + (q : ℕ)) : ℤ) : ℂ) / (n : ℂ) =
        (2 * Real.pi * Complex.I / (m : ℂ) +
          2 * Real.pi * Complex.I * ((ω ^ j * k : ℤ) : ℂ) / (n : ℂ)) +
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [show ((ω ^ j * (k + (q : ℕ)) : ℤ) : ℂ) =
        ((ω ^ j * k : ℤ) : ℂ) + (q : ℂ) + (t : ℂ) * (n : ℂ) by exact_mod_cast hidx]
    rw [hn_cast]
    field_simp [hm0, hq0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]

/-- For `0 < n`, `gaussianPeriodSet n ω` is invariant under complex conjugation. -/
theorem star_mem_gaussianPeriodSet {n : ℕ} (hn : 0 < n) (ω : ℤ) {z : ℂ}
    (hz : z ∈ gaussianPeriodSet n ω) : starRingEnd ℂ z ∈ gaussianPeriodSet n ω := by
  rw [gaussianPeriodSet_eq_range_int hn ω] at hz
  rcases hz with ⟨k, rfl⟩
  rw [star_gaussianPeriod]
  exact gaussianPeriod_mem_gaussianPeriodSet hn ω (-k)

/-- For `0 < n` and any positive divisor `m` of `n` dividing `ω - 1`, `gaussianPeriodSet n ω`
is invariant under rotation by $2\pi / m$. -/
theorem exp_two_pi_I_div_mul_mem_gaussianPeriodSet {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hmn : m ∣ n) {ω : ℤ} (hωm : (m : ℤ) ∣ ω - 1) {z : ℂ}
    (hz : z ∈ gaussianPeriodSet n ω) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ gaussianPeriodSet n ω := by
  rw [gaussianPeriodSet_eq_range_int hn ω] at hz
  rcases hz with ⟨k, rfl⟩
  rw [exp_two_pi_I_div_mul_gaussianPeriod hn hm hmn hωm k]
  exact gaussianPeriod_mem_gaussianPeriodSet hn ω (k + (n / m : ℕ))

/-- For `0 < n` and any positive common divisor `m` of `ω - 1` and `n`, `gaussianPeriodSet n ω`
has `m`-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_gaussianPeriodSet_of_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hmn : m ∣ n) {ω : ℤ} (hωm : (m : ℤ) ∣ ω - 1) :
    HasDihedralSymmetry m (gaussianPeriodSet n ω) :=
  (hasDihedralSymmetry_iff hm (gaussianPeriodSet n ω)).mpr
    ⟨fun _ hz ↦ star_mem_gaussianPeriodSet hn ω hz,
     fun _ hz ↦ exp_two_pi_I_div_mul_mem_gaussianPeriodSet hn hm hmn hωm hz⟩

/-- For `0 < n` and any `ω : ℤ`, `gaussianPeriodSet n ω` has `gcd(|ω - 1|, n)`-fold dihedral
symmetry. -/
theorem hasDihedralSymmetry_gaussianPeriodSet {n : ℕ} (hn : 0 < n) (ω : ℤ) :
    HasDihedralSymmetry (Nat.gcd (ω - 1).natAbs n) (gaussianPeriodSet n ω) :=
  hasDihedralSymmetry_gaussianPeriodSet_of_dvd hn
    (Nat.gcd_pos_of_pos_right (ω - 1).natAbs hn)
    (Nat.gcd_dvd_right (ω - 1).natAbs n)
    (Int.natCast_dvd.mpr (Nat.gcd_dvd_left (ω - 1).natAbs n))

/-! ### Concrete dihedral symmetry examples -/

/-- Exact greatest common divisor $\gcd(1188, 29070) = 18$. -/
theorem gcd_29070_1189 : Nat.gcd (1189 - 1 : ℤ).natAbs 29070 = 18 := by
  norm_num

/-- The Gaussian period plot set $\mathsf{G}(29070, 1189)$ has $18$-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_gaussianPeriodSet_29070_1189 :
    HasDihedralSymmetry 18 (gaussianPeriodSet 29070 1189) := by
  rw [← gcd_29070_1189]
  exact hasDihedralSymmetry_gaussianPeriodSet (by positivity) 1189

/-- Exact greatest common divisor $\gcd(21791, 70091) = 7$. -/
theorem gcd_70091_21792 : Nat.gcd (21792 - 1 : ℤ).natAbs 70091 = 7 := by
  norm_num

/-- The Gaussian period plot set $\mathsf{G}(70091, 21792)$ has $7$-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_gaussianPeriodSet_70091_21792 :
    HasDihedralSymmetry 7 (gaussianPeriodSet 70091 21792) := by
  rw [← gcd_70091_21792]
  exact hasDihedralSymmetry_gaussianPeriodSet (by positivity) 21792

/-- Exact greatest common divisor $\gcd(253, 255255) = 11$. -/
theorem gcd_255255_254 : Nat.gcd (254 - 1 : ℤ).natAbs 255255 = 11 := by
  norm_num

/-- The Gaussian period plot set $\mathsf{G}(255255, 254)$ has $11$-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_gaussianPeriodSet_255255_254 :
    HasDihedralSymmetry 11 (gaussianPeriodSet 255255 254) := by
  rw [← gcd_255255_254]
  exact hasDihedralSymmetry_gaussianPeriodSet (by positivity) 254

end Complex

end Papers.arxiv_2012_10015
