module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anggha Nugraha, Maarten McKubre-Jordens,
   Hannes Diener, "Na\"ive Infinitesimal Analysis: Its Construction and Its Properties",
   arXiv:2009.11424, https://arxiv.org/abs/2009.11424. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.LaurentSeries

/-!
# Core Carrier and API for $\mathbb{R}^{Z_<}$

This module defines the paper's ordered field $\mathbb{R}^{Z_<}$ of left-finite bi-infinite real
sequences on the canonical Mathlib carrier `Lex (LaurentSeries ℝ)` (i.e., `Lex (HahnSeries ℤ ℝ)`),
together with its standard and nonstandard projections, order characterizations, classification of
infinitesimal/finite/infinite/appreciable numbers (Section 3, Definition 3.8), and monomial
infinitesimal strata $\Delta^m$ and $\Delta^{\underdownarrow{m}}$ (Section 4, Definition 4.4).
-/

public section

namespace Papers.arxiv_2009_11424

noncomputable section

/-- The ordered field $\mathbb{R}^{Z_<}$ of left-finite sequences $\mathbb{Z} \to \mathbb{R}$
with pointwise addition, Cauchy-product multiplication, and lexicographical order, realized on
Mathlib's canonical `Lex (LaurentSeries ℝ)` (= `Lex (HahnSeries ℤ ℝ)`). -/
public abbrev Rzl : Type := Lex (LaurentSeries ℝ)

/-! ### Coefficients, Embedding of `ℝ`, and Distinguished Elements -/

/-- The `z`-th coordinate of `x : Rzl` (`z = 0` is the standard/real part, `z > 0` are
infinitesimal coefficients of $\varepsilon^z$, and `z < 0` are infinite coefficients of
$\omega^{-z}$). -/
def coeff (x : Rzl) (z : ℤ) : ℝ :=
  (ofLex x).coeff z

theorem coeff_def (x : Rzl) (z : ℤ) : coeff x z = (ofLex x).coeff z := by rfl

theorem Rzl.ext {x y : Rzl} (h : ∀ z : ℤ, coeff x z = coeff y z) : x = y := by
  apply ofLex.injective
  ext z
  exact h z

attribute [scoped ext] Rzl.ext

@[simp] theorem coeff_zero (z : ℤ) : coeff 0 z = 0 := by simp [coeff]
@[simp] theorem coeff_one (z : ℤ) : coeff 1 z = if z = 0 then 1 else 0 := by
  simp [coeff, HahnSeries.coeff_one]
@[simp] theorem coeff_add (x y : Rzl) (z : ℤ) : coeff (x + y) z = coeff x z + coeff y z := by
  simp [coeff]
@[simp] theorem coeff_neg (x : Rzl) (z : ℤ) : coeff (-x) z = -coeff x z := by simp [coeff]
@[simp] theorem coeff_sub (x y : Rzl) (z : ℤ) : coeff (x - y) z = coeff x z - coeff y z := by
  simp [coeff]
@[simp] theorem coeff_ofLex (x : LaurentSeries ℝ) (z : ℤ) : coeff (toLex x) z = x.coeff z := by
  rfl

/-- Construct a single-term element `r · ε^z` in `Rzl`. -/
def single (z : ℤ) (r : ℝ) : Rzl :=
  toLex (HahnSeries.single z r)

theorem single_def (z : ℤ) (r : ℝ) : single z r = toLex (HahnSeries.single z r) := by rfl

@[simp]
theorem coeff_single (z : ℤ) (r : ℝ) (k : ℤ) :
    coeff (single z r) k = if k = z then r else 0 := by
  simp [coeff, single, HahnSeries.coeff_single, eq_comm]

@[simp]
theorem single_zero_coeff (z : ℤ) : single z 0 = 0 := by ext k; simp

theorem single_add (z : ℤ) (r s : ℝ) : single z (r + s) = single z r + single z s := by
  ext k; by_cases h : k = z <;> simp [h]

theorem single_neg (z : ℤ) (r : ℝ) : single z (-r) = -single z r := by
  ext k; by_cases h : k = z <;> simp [h]

theorem single_mul_single (z₁ z₂ : ℤ) (r₁ r₂ : ℝ) :
    single z₁ r₁ * single z₂ r₂ = single (z₁ + z₂) (r₁ * r₂) := by
  change toLex (HahnSeries.single z₁ r₁ * HahnSeries.single z₂ r₂) =
    toLex (HahnSeries.single (z₁ + z₂) (r₁ * r₂))
  rw [HahnSeries.single_mul_single]

theorem single_one_zero : single 0 1 = 1 := by ext k; simp

theorem single_pos_iff {z : ℤ} {r : ℝ} : 0 < single z r ↔ 0 < r := by
  rw [single_def, ← HahnSeries.leadingCoeff_pos_iff]
  simp [HahnSeries.leadingCoeff_of_single]

theorem single_nonneg_iff {z : ℤ} {r : ℝ} : 0 ≤ single z r ↔ 0 ≤ r := by
  rw [single_def, ← HahnSeries.leadingCoeff_nonneg_iff]
  simp [HahnSeries.leadingCoeff_of_single]

theorem single_lt_single_same {z : ℤ} {r s : ℝ} : single z r < single z s ↔ r < s := by
  rw [← sub_pos, sub_eq_add_neg, ← single_neg, ← single_add, single_pos_iff,
    ← sub_eq_add_neg, sub_pos]

theorem single_le_single_same {z : ℤ} {r s : ℝ} : single z r ≤ single z s ↔ r ≤ s := by
  rw [← sub_nonneg, sub_eq_add_neg, ← single_neg, ← single_add, single_nonneg_iff,
    ← sub_eq_add_neg, sub_nonneg]

theorem abs_single (z : ℤ) (r : ℝ) : |single z r| = single z |r| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg (single_nonneg_iff.mpr hr), abs_of_nonneg hr]
  · rw [abs_of_nonpos (by simpa [single_neg] using single_nonneg_iff.mpr (neg_nonneg.mpr hr)),
      abs_of_nonpos hr, single_neg]

/-- Canonical order-preserving ring embedding of `ℝ` into `Rzl` at coordinate `0`. -/
def ofReal : ℝ →+*o Rzl where
  toFun r := single 0 r
  map_one' := single_one_zero
  map_mul' r s := by simpa using (single_mul_single 0 0 r s).symm
  map_zero' := single_zero_coeff 0
  map_add' r s := single_add 0 r s
  monotone' _ _ h := single_le_single_same.mpr h

theorem ofReal_def (r : ℝ) : ofReal r = single 0 r := by rfl

@[simp]
theorem coeff_ofReal (r : ℝ) (z : ℤ) : coeff (ofReal r) z = if z = 0 then r else 0 :=
  coeff_single 0 r z

theorem ofReal_injective : Function.Injective ofReal := fun _ _ h => by
  simpa using congrArg (fun x => coeff x 0) h

@[simp] theorem ofReal_inj {r s : ℝ} : ofReal r = ofReal s ↔ r = s := ofReal_injective.eq_iff
@[simp] theorem ofReal_le_ofReal {r s : ℝ} : ofReal r ≤ ofReal s ↔ r ≤ s := single_le_single_same
@[simp] theorem ofReal_lt_ofReal {r s : ℝ} : ofReal r < ofReal s ↔ r < s := single_lt_single_same
@[simp] theorem ofReal_pos {r : ℝ} : 0 < ofReal r ↔ 0 < r := by
  simpa using (ofReal_lt_ofReal (r := 0) (s := r))
@[simp] theorem ofReal_nonneg {r : ℝ} : 0 ≤ ofReal r ↔ 0 ≤ r := by
  simpa using (ofReal_le_ofReal (r := 0) (s := r))
theorem ofReal_abs (r : ℝ) : ofReal |r| = |ofReal r| := (abs_single 0 r).symm
theorem ofReal_natCast (n : ℕ) : ofReal (n : ℝ) = (n : Rzl) := map_natCast ofReal n
theorem ofReal_intCast (z : ℤ) : ofReal (z : ℝ) = (z : Rzl) := map_intCast ofReal z
theorem ofReal_ratCast (q : ℚ) : ofReal (q : ℝ) = (q : Rzl) := map_ratCast ofReal q

@[simp]
theorem coeff_ofReal_mul (r : ℝ) (x : Rzl) (z : ℤ) :
    coeff (ofReal r * x) z = r * coeff x z := by
  change (HahnSeries.single (0 : ℤ) r * ofLex x).coeff z = r * (ofLex x).coeff z
  exact HahnSeries.coeff_single_zero_mul

/-- The canonical positive infinitesimal $\varepsilon = \langle \widehat{0}, 1, 0, \dots \rangle$.
-/
def eps : Rzl := single 1 1

theorem eps_def : eps = single 1 1 := by rfl

/-- The canonical positive infinity $\omega = \langle 1, \widehat{0}, 0, \dots \rangle$. -/
def omega : Rzl := single (-1) 1

theorem omega_def : omega = single (-1) 1 := by rfl

/-- Grossone $\text{\ding{172}} = \langle 1, \widehat{0}, 0, \dots \rangle = \omega$
(Section 3.3, Definition 3.25). -/
def grossone : Rzl := omega

theorem grossone_def : grossone = omega := by rfl

@[simp] theorem coeff_eps (z : ℤ) : coeff eps z = if z = 1 then 1 else 0 := coeff_single 1 1 z
@[simp] theorem coeff_omega (z : ℤ) : coeff omega z = if z = -1 then 1 else 0 :=
  coeff_single (-1) 1 z
@[simp] theorem eps_pos : 0 < eps := single_pos_iff.mpr one_pos
@[simp] theorem eps_ne_zero : eps ≠ 0 := eps_pos.ne'
@[simp] theorem omega_pos : 0 < omega := single_pos_iff.mpr one_pos
@[simp] theorem omega_ne_zero : omega ≠ 0 := omega_pos.ne'

@[simp]
theorem eps_mul_omega : eps * omega = 1 := by
  rw [eps_def, omega_def, single_mul_single]
  simp [single_one_zero]

@[simp]
theorem omega_mul_eps : omega * eps = 1 := by rw [mul_comm, eps_mul_omega]

@[simp] theorem inv_eps : eps⁻¹ = omega := inv_eq_of_mul_eq_one_right eps_mul_omega
@[simp] theorem inv_omega : omega⁻¹ = eps := inv_eq_of_mul_eq_one_right omega_mul_eps

theorem eps_pow (n : ℕ) : eps ^ n = single (n : ℤ) 1 := by
  induction n with
  | zero => simp [single_one_zero]
  | succ n ih =>
    rw [pow_succ, ih, eps_def, single_mul_single, one_mul, Nat.cast_succ]

theorem omega_pow (n : ℕ) : omega ^ n = single (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp [single_one_zero]
  | succ n ih =>
    rw [pow_succ, ih, omega_def, single_mul_single, one_mul]
    congr 1; omega

theorem eps_zpow (z : ℤ) : eps ^ z = single z 1 := by
  cases z with
  | ofNat n => simpa using eps_pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, inv_eps, omega_pow]
    congr 1

theorem ofReal_mul_eps_pow (r : ℝ) (n : ℕ) : ofReal r * eps ^ n = single (n : ℤ) r := by
  rw [ofReal_def, eps_pow, single_mul_single, zero_add, mul_one]

theorem ofReal_mul_eps_zpow (r : ℝ) (z : ℤ) : ofReal r * eps ^ z = single z r := by
  rw [ofReal_def, eps_zpow, single_mul_single, zero_add, mul_one]

@[simp]
theorem coeff_eps_zpow_mul (z : ℤ) (x : Rzl) (k : ℤ) :
    coeff (eps ^ z * x) k = coeff x (k - z) := by
  rw [eps_zpow]
  change (HahnSeries.single z (1 : ℝ) * ofLex x).coeff k = (ofLex x).coeff (k - z)
  rw [HahnSeries.coeff_single_mul, one_mul]

@[simp]
theorem coeff_eps_mul (x : Rzl) (k : ℤ) : coeff (eps * x) k = coeff x (k - 1) := by
  simpa using coeff_eps_zpow_mul 1 x k

@[simp]
theorem coeff_omega_mul (x : Rzl) (k : ℤ) : coeff (omega * x) k = coeff x (k + 1) := by
  have h := coeff_eps_zpow_mul (-1) x k
  rw [zpow_neg_one, inv_eps] at h
  simpa [sub_neg_eq_add] using h

/-- Construct an element of `Rzl` from a function `ℤ → ℝ` whose support is bounded below. -/
def ofSuppBddBelow (f : ℤ → ℝ) (hf : BddBelow (Function.support f)) : Rzl :=
  toLex (HahnSeries.ofSuppBddBelow f hf)

theorem ofSuppBddBelow_def (f : ℤ → ℝ) (hf : BddBelow (Function.support f)) :
    ofSuppBddBelow f hf = toLex (HahnSeries.ofSuppBddBelow f hf) := by rfl

@[simp]
theorem coeff_ofSuppBddBelow (f : ℤ → ℝ) (hf : BddBelow (Function.support f)) (z : ℤ) :
    coeff (ofSuppBddBelow f hf) z = f z := by rfl

/-- Construct an element of `Rzl` from a function `f : ℤ → ℝ` vanishing strictly below `k`. -/
def ofLeftFinite (f : ℤ → ℝ) (k : ℤ) (hk : ∀ z < k, f z = 0) : Rzl :=
  ofSuppBddBelow f ⟨k, fun z hz => not_lt.mp fun hlt => hz (hk z hlt)⟩

theorem ofLeftFinite_def (f : ℤ → ℝ) (k : ℤ) (hk : ∀ z < k, f z = 0) :
    ofLeftFinite f k hk =
      ofSuppBddBelow f ⟨k, fun z hz => not_lt.mp fun hlt => hz (hk z hlt)⟩ := by rfl

@[simp]
theorem coeff_ofLeftFinite (f : ℤ → ℝ) (k : ℤ) (hk : ∀ z < k, f z = 0) (z : ℤ) :
    coeff (ofLeftFinite f k hk) z = f z := by rfl

theorem exists_coeff_eq_zero_below (x : Rzl) : ∃ k : ℤ, ∀ z < k, coeff x z = 0 := by
  by_cases hx : ofLex x = 0
  · exact ⟨0, fun z _ => by simp [coeff, hx]⟩
  · exact ⟨(ofLex x).order, fun z hz => HahnSeries.coeff_eq_zero_of_lt_order hz⟩

/-! ### Standard and Nonstandard Part Projections (Section 5) -/

/-- The standard (real) part $\texttt{St}(\mathbf{x}) = x_0 \in \mathbb{R}$. -/
def st (x : Rzl) : ℝ := coeff x 0

theorem st_def (x : Rzl) : st x = coeff x 0 := by rfl

/-- The infinitesimal part $\texttt{Nst}_\varepsilon(\mathbf{x})$ (coordinates $z > 0$). -/
def nstEps (x : Rzl) : Rzl :=
  ofLeftFinite (fun z => if 0 < z then coeff x z else 0) 1 fun z hz => by
    simp [show ¬ (0 < z) by omega]

theorem nstEps_def (x : Rzl) :
    nstEps x = ofLeftFinite (fun z => if 0 < z then coeff x z else 0) 1 (fun z hz => by
      simp [show ¬ (0 < z) by omega]) := by rfl

/-- The infinite part $\texttt{Nst}_\omega(\mathbf{x})$ (coordinates $z < 0$). -/
def nstOmega (x : Rzl) : Rzl :=
  ofSuppBddBelow (fun z => if z < 0 then coeff x z else 0) <| by
    rcases exists_coeff_eq_zero_below x with ⟨k, hk⟩
    exact ⟨k, fun z hz => not_lt.mp fun hlt => hz (by simp [hk z hlt])⟩

theorem nstOmega_def (x : Rzl) :
    nstOmega x = ofSuppBddBelow (fun z => if z < 0 then coeff x z else 0) (by
      rcases exists_coeff_eq_zero_below x with ⟨k, hk⟩
      exact ⟨k, fun z hz => not_lt.mp fun hlt => hz (by simp [hk z hlt])⟩) := by rfl

/-- The non-infinitesimal part $\texttt{ni}_\varepsilon(\mathbf{x}) =
\texttt{Nst}_\omega(\mathbf{x}) + \texttt{St}(\mathbf{x})$ (coordinates $z \le 0$). -/
def niEps (x : Rzl) : Rzl :=
  nstOmega x + ofReal (st x)

theorem niEps_def (x : Rzl) : niEps x = nstOmega x + ofReal (st x) := by rfl

/-- The non-infinity part $\texttt{ni}_\omega(\mathbf{x}) =
\texttt{St}(\mathbf{x}) + \texttt{Nst}_\varepsilon(\mathbf{x})$ (coordinates $z \ge 0$). -/
def niOmega (x : Rzl) : Rzl :=
  ofReal (st x) + nstEps x

theorem niOmega_def (x : Rzl) : niOmega x = ofReal (st x) + nstEps x := by rfl

@[simp]
theorem coeff_nstEps (x : Rzl) (z : ℤ) :
    coeff (nstEps x) z = if 0 < z then coeff x z else 0 := by rfl

@[simp]
theorem coeff_nstOmega (x : Rzl) (z : ℤ) :
    coeff (nstOmega x) z = if z < 0 then coeff x z else 0 := by rfl

@[simp]
theorem coeff_niEps (x : Rzl) (z : ℤ) : coeff (niEps x) z = if z ≤ 0 then coeff x z else 0 := by
  simp only [niEps, coeff_add, coeff_nstOmega, coeff_ofReal, st]
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [not_lt.mpr h.le, not_le.mpr h, h.ne']

@[simp]
theorem coeff_niOmega (x : Rzl) (z : ℤ) : coeff (niOmega x) z = if 0 ≤ z then coeff x z else 0 := by
  simp only [niOmega, coeff_add, coeff_ofReal, coeff_nstEps, st]
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [not_lt.mpr h.le, not_le.mpr h, h.ne]
  · simp
  · simp [h, h.le, h.ne']

@[simp] theorem st_zero : st 0 = 0 := coeff_zero 0
@[simp] theorem st_one : st 1 = 1 := by simp [st]
@[simp] theorem st_ofReal (r : ℝ) : st (ofReal r) = r := by simp [st]
@[simp] theorem st_eps : st eps = 0 := by simp [st]
@[simp] theorem st_omega : st omega = 0 := by simp [st]
@[simp] theorem st_add (x y : Rzl) : st (x + y) = st x + st y := coeff_add x y 0
@[simp] theorem st_neg (x : Rzl) : st (-x) = -st x := coeff_neg x 0
@[simp] theorem st_sub (x y : Rzl) : st (x - y) = st x - st y := coeff_sub x y 0
@[simp] theorem st_ofReal_mul (c : ℝ) (x : Rzl) : st (ofReal c * x) = c * st x :=
  coeff_ofReal_mul c x 0

@[simp] theorem nstEps_add (x y : Rzl) : nstEps (x + y) = nstEps x + nstEps y := by
  ext z; by_cases h : 0 < z <;> simp [h]
@[simp] theorem nstEps_neg (x : Rzl) : nstEps (-x) = -nstEps x := by
  ext z; by_cases h : 0 < z <;> simp [h]
@[simp] theorem nstEps_sub (x y : Rzl) : nstEps (x - y) = nstEps x - nstEps y := by
  ext z; by_cases h : 0 < z <;> simp [h]
@[simp] theorem nstEps_ofReal_mul (c : ℝ) (x : Rzl) :
    nstEps (ofReal c * x) = ofReal c * nstEps x := by
  ext z; by_cases h : 0 < z <;> simp [h]

@[simp] theorem nstOmega_add (x y : Rzl) : nstOmega (x + y) = nstOmega x + nstOmega y := by
  ext z; by_cases h : z < 0 <;> simp [h]
@[simp] theorem nstOmega_neg (x : Rzl) : nstOmega (-x) = -nstOmega x := by
  ext z; by_cases h : z < 0 <;> simp [h]
@[simp] theorem nstOmega_sub (x y : Rzl) : nstOmega (x - y) = nstOmega x - nstOmega y := by
  ext z; by_cases h : z < 0 <;> simp [h]
@[simp] theorem nstOmega_ofReal_mul (c : ℝ) (x : Rzl) :
    nstOmega (ofReal c * x) = ofReal c * nstOmega x := by
  ext z; by_cases h : z < 0 <;> simp [h]

@[simp] theorem niEps_zero : niEps 0 = 0 := by ext z; simp
@[simp] theorem niEps_add (x y : Rzl) : niEps (x + y) = niEps x + niEps y := by
  ext z; by_cases h : z ≤ 0 <;> simp [h]
@[simp] theorem niEps_neg (x : Rzl) : niEps (-x) = -niEps x := by
  ext z; by_cases h : z ≤ 0 <;> simp [h]
@[simp] theorem niEps_sub (x y : Rzl) : niEps (x - y) = niEps x - niEps y := by
  ext z; by_cases h : z ≤ 0 <;> simp [h]
@[simp] theorem niEps_ofReal_mul (c : ℝ) (x : Rzl) :
    niEps (ofReal c * x) = ofReal c * niEps x := by
  ext z; by_cases h : z ≤ 0 <;> simp [h]

theorem decomp_rzl (x : Rzl) : nstOmega x + ofReal (st x) + nstEps x = x := by
  ext z
  simp only [coeff_add, coeff_nstOmega, coeff_ofReal, coeff_nstEps, st]
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp
  · simp [h, h.ne', not_lt.mpr h.le]

theorem decomp_niEps_add_nstEps (x : Rzl) : niEps x + nstEps x = x := decomp_rzl x

theorem decomp_nstOmega_add_niOmega (x : Rzl) : nstOmega x + niOmega x = x := by
  rw [niOmega_def, ← add_assoc, decomp_rzl]

/-! ### Lexicographical Order Characterizations -/

theorem lt_iff_lex (a b : Rzl) :
    a < b ↔ ∃ i : ℤ, (∀ j < i, coeff a j = coeff b j) ∧ coeff a i < coeff b i :=
  HahnSeries.lt_iff a b

theorem pos_iff_lex (a : Rzl) :
    0 < a ↔ ∃ i : ℤ, (∀ j < i, coeff a j = 0) ∧ 0 < coeff a i := by
  simp [lt_iff_lex, eq_comm]

theorem single_lt_single_of_gt {z₁ z₂ : ℤ} {r₁ r₂ : ℝ}
    (hz : z₂ < z₁) (hr₂ : 0 < r₂) : single z₁ r₁ < single z₂ r₂ := by
  rw [lt_iff_lex]
  refine ⟨z₂, fun j hj => ?_, ?_⟩
  · simp [show j ≠ z₁ by omega, show j ≠ z₂ by omega]
  · simp [show z₂ ≠ z₁ by omega, hr₂]

theorem abs_lt_single_of_coeff_zero {x : Rzl} {k : ℤ} {a : ℝ}
    (hbelow : ∀ j < k, coeff x j = 0) (hk : |coeff x k| < a) :
    |x| < single k a := by
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · rw [lt_iff_lex]
    exact ⟨k, fun j hj => by simp [hj.ne, hbelow j hj], by simp [(abs_lt.mp hk).1]⟩
  · rw [lt_iff_lex]
    exact ⟨k, fun j hj => by simp [hj.ne, hbelow j hj], by simp [(abs_lt.mp hk).2]⟩

theorem abs_lt_single_of_coeff_zero_le {x : Rzl} {k : ℤ} {a : ℝ}
    (hbelow : ∀ j ≤ k, coeff x j = 0) (ha : 0 < a) :
    |x| < single k a :=
  abs_lt_single_of_coeff_zero (fun j hj => hbelow j hj.le) (by simpa [hbelow k le_rfl] using ha)

theorem coeff_eq_zero_of_abs_lt_single {x : Rzl} {k : ℤ} {a : ℝ}
    (h : |x| < single k a) :
    (∀ j < k, coeff x j = 0) ∧ |coeff x k| ≤ a := by
  have ha : 0 < a := single_pos_iff.mp (lt_of_le_of_lt (abs_nonneg x) h)
  have h1 : ∀ j < k, coeff x j = 0 := by
    intro j hj
    by_contra hne
    have hord_x : (ofLex x).orderTop ≤ (j : WithTop ℤ) :=
      HahnSeries.orderTop_le_of_coeff_ne_zero hne
    have hord_s : (ofLex (single k a)).orderTop = (k : WithTop ℤ) :=
      HahnSeries.orderTop_single ha.ne'
    have hlt_ord : (ofLex x).orderTop < (ofLex (single k a)).orderTop := by
      rw [hord_s]
      exact lt_of_le_of_lt hord_x (WithTop.coe_lt_coe.mpr hj)
    have hgt : |single k a| < |x| := HahnSeries.abs_lt_abs_of_orderTop_ofLex hlt_ord
    rw [abs_of_pos (single_pos_iff.mpr ha)] at hgt
    exact not_lt_of_gt hgt h
  refine ⟨h1, ?_⟩
  rw [abs_le]
  have hneg : -single k a < x := (abs_lt.mp h).1
  have hpos : x < single k a := (abs_lt.mp h).2
  constructor
  · by_contra hlt
    push Not at hlt
    exact not_lt_of_gt hneg <| (lt_iff_lex _ _).mpr
      ⟨k, fun j hj => by simp [h1 j hj, hj.ne], by simpa using hlt⟩
  · by_contra hgt
    push Not at hgt
    exact not_lt_of_gt hpos <| (lt_iff_lex _ _).mpr
      ⟨k, fun j hj => by simp [h1 j hj, hj.ne], by simpa using hgt⟩

theorem exists_eps_pow_lt {r : Rzl} (hr : 0 < r) : ∃ n : ℕ, eps ^ n < r := by
  rw [pos_iff_lex] at hr
  rcases hr with ⟨i, hbelow, hi⟩
  set n : ℕ := (max 0 (i + 1)).toNat
  have hlt : i < (n : ℤ) := by omega
  refine ⟨n, ?_⟩
  rw [eps_pow, lt_iff_lex]
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have hne : j ≠ (n : ℤ) := by omega
    rw [coeff_single, ite_eq_right_iff.mpr fun h => False.elim (hne h), hbelow j hj]
  · rw [coeff_single, ite_eq_right_iff.mpr fun h => False.elim (hlt.ne h)]
    exact hi

theorem eps_pow_lt_ofReal_div_pnat (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (n : ℕ+) :
    ofReal a * eps ^ m < (1 : Rzl) / (n : Rzl) := by
  have hdiv : (1 : Rzl) / (n : Rzl) = single 0 (1 / (n : ℝ)) := by
    rw [← ofReal_def, map_div₀, map_one, ofReal_natCast]
  rw [ofReal_mul_eps_pow, hdiv]
  exact single_lt_single_of_gt (by omega) (by positivity)

/-! ### Infinitesimal, Finite, Infinite, and Appreciable Elements (Definition 3.8) -/

/-- An element `x` of a linearly ordered field is *infinitesimal* iff `|x| < 1 / n` for all
positive natural numbers `n` (Definition 3.8, `def:NumbersInWidehatR`). -/
def IsInfinitesimal {R : Type*} [Field R] [LinearOrder R] (x : R) : Prop :=
  ∀ n : ℕ+, |x| < (1 : R) / (n : R)

theorem isInfinitesimal_def {R : Type*} [Field R] [LinearOrder R] (x : R) :
    IsInfinitesimal x = ∀ n : ℕ+, |x| < (1 : R) / (n : R) := by rfl

/-- An element `x` of a linearly ordered field is *finite* iff `|x| < n` for some `n : ℕ`
(equivalently, `∃ r : ℝ, |x| < ofReal r` on `Rzl`; Definition 3.8). -/
def IsFinite {R : Type*} [Field R] [LinearOrder R] (x : R) : Prop :=
  ∃ n : ℕ, |x| < (n : R)

theorem isFinite_def {R : Type*} [Field R] [LinearOrder R] (x : R) :
    IsFinite x = ∃ n : ℕ, |x| < (n : R) := by rfl

/-- An element `x` of a linearly ordered field is *infinite* iff `n < |x|` for all `n : ℕ`
(equivalently, `∀ r : ℝ, ofReal r < |x|` on `Rzl`; Definition 3.8). -/
def IsInfinite {R : Type*} [Field R] [LinearOrder R] (x : R) : Prop :=
  ∀ n : ℕ, (n : R) < |x|

theorem isInfinite_def {R : Type*} [Field R] [LinearOrder R] (x : R) :
    IsInfinite x = ∀ n : ℕ, (n : R) < |x| := by rfl

/-- An element `x` is *appreciable* iff it is finite and not infinitesimal (Definition 3.8). -/
def IsAppreciable {R : Type*} [Field R] [LinearOrder R] (x : R) : Prop :=
  IsFinite x ∧ ¬ IsInfinitesimal x

theorem isAppreciable_def {R : Type*} [Field R] [LinearOrder R] (x : R) :
    IsAppreciable x = (IsFinite x ∧ ¬ IsInfinitesimal x) := by rfl

/-- The set $\Delta$ of all infinitesimals in an ordered field `R`. -/
def InfinitesimalSet (R : Type*) [Field R] [LinearOrder R] : Set R :=
  {x | IsInfinitesimal x}

@[simp]
theorem mem_infinitesimalSet_iff {R : Type*} [Field R] [LinearOrder R] {x : R} :
    x ∈ InfinitesimalSet R ↔ IsInfinitesimal x := by rfl

@[simp]
theorem isInfinitesimal_zero {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsInfinitesimal (0 : R) := fun n => by
  rw [abs_zero]
  exact div_pos one_pos (Nat.cast_pos.mpr n.pos)

theorem isInfinitesimal_neg {R : Type*} [Field R] [LinearOrder R]
    {x : R} (hx : IsInfinitesimal x) : IsInfinitesimal (-x) := fun n => by
  simpa [abs_neg] using hx n

theorem isInfinitesimal_add {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : R} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x + y) := fun n => by
  have h1 := hx (2 * n)
  have h2 := hy (2 * n)
  have hsum : (1 : R) / ((2 * n : ℕ+) : R) + (1 : R) / ((2 * n : ℕ+) : R) = (1 : R) / (n : R) := by
    have hn : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    push_cast
    field_simp [hn]
    ring
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ < (1 : R) / ((2 * n : ℕ+) : R) + (1 : R) / ((2 * n : ℕ+) : R) := add_lt_add h1 h2
    _ = (1 : R) / (n : R) := hsum

theorem isInfinitesimal_sub {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : R} (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) :
    IsInfinitesimal (x - y) := by
  rw [sub_eq_add_neg]
  exact isInfinitesimal_add hx (isInfinitesimal_neg hy)

theorem isInfinitesimal_real_iff {x : ℝ} : IsInfinitesimal x ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    rcases exists_nat_one_div_lt (abs_pos.mpr hne) with ⟨n, hn⟩
    have hlt := hx ⟨n + 1, Nat.succ_pos n⟩
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one] at hlt
    linarith
  · rintro rfl
    exact isInfinitesimal_zero

private theorem one_div_pnat_eq_single (n : ℕ+) :
    (1 : Rzl) / (n : Rzl) = single 0 (1 / (n : ℝ)) := by
  rw [← ofReal_def, map_div₀, map_one, ofReal_natCast]

theorem isInfinitesimal_iff_coeff {x : Rzl} :
    IsInfinitesimal x ↔ ∀ z ≤ 0, coeff x z = 0 := by
  constructor
  · intro hx
    have hlt1 : |x| < single 0 1 := by
      have := hx 1
      rw [one_div_pnat_eq_single] at this
      simpa using this
    have h1 := coeff_eq_zero_of_abs_lt_single hlt1
    intro z hz
    rcases lt_or_eq_of_le hz with hlt | rfl
    · exact h1.1 z hlt
    · by_contra hne
      rcases exists_nat_one_div_lt (abs_pos.mpr hne) with ⟨n, hn⟩
      set m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hlt' : |x| < single 0 (1 / ((n + 1 : ℕ) : ℝ)) := by
        have hm := hx m
        rw [one_div_pnat_eq_single m] at hm
        simpa [m] using hm
      have hle := (coeff_eq_zero_of_abs_lt_single hlt').2
      simp only [Nat.cast_add, Nat.cast_one] at hle
      linarith
  · intro h n
    rw [one_div_pnat_eq_single]
    exact abs_lt_single_of_coeff_zero_le h (by positivity)

theorem isInfinitesimal_iff_niEps {x : Rzl} : IsInfinitesimal x ↔ niEps x = 0 := by
  rw [isInfinitesimal_iff_coeff]
  constructor
  · intro h; ext z; by_cases hz : z ≤ 0 <;> simp [hz, h]
  · intro h z hz; simpa [hz] using congrArg (fun y => coeff y z) h

@[simp]
theorem isInfinitesimal_eps : IsInfinitesimal eps := by
  rw [isInfinitesimal_iff_coeff]
  intro z hz
  simp [show z ≠ 1 by omega]

theorem isInfinitesimal_nstEps (x : Rzl) : IsInfinitesimal (nstEps x) := by
  rw [isInfinitesimal_iff_coeff]
  intro z hz
  simp [show ¬ (0 < z) by omega]

theorem isFinite_iff_exists_real {x : Rzl} : IsFinite x ↔ ∃ r : ℝ, |x| < ofReal r := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn⟩
  · rintro ⟨r, hr⟩
    rcases exists_nat_gt r with ⟨n, hn⟩
    exact ⟨n, hr.trans (by simpa using ofReal_lt_ofReal.mpr hn)⟩

theorem isFinite_iff_coeff {x : Rzl} : IsFinite x ↔ ∀ z < 0, coeff x z = 0 := by
  rw [isFinite_iff_exists_real]
  constructor
  · rintro ⟨r, hr⟩; exact (coeff_eq_zero_of_abs_lt_single (k := 0) (a := r) hr).1
  · intro h; exact ⟨|coeff x 0| + 1, abs_lt_single_of_coeff_zero h (lt_add_one _)⟩

theorem isFinite_iff_nstOmega {x : Rzl} : IsFinite x ↔ nstOmega x = 0 := by
  rw [isFinite_iff_coeff]
  constructor
  · intro h; ext z; by_cases hz : z < 0 <;> simp [hz, h]
  · intro h z hz; simpa [hz] using congrArg (fun y => coeff y z) h

theorem isInfinite_iff_forall_real {x : Rzl} : IsInfinite x ↔ ∀ r : ℝ, ofReal r < |x| := by
  constructor
  · intro hx r
    rcases exists_nat_gt r with ⟨n, hn⟩
    exact (by simpa using ofReal_lt_ofReal.mpr hn : ofReal r < (n : Rzl)).trans (hx n)
  · intro hx n; simpa using hx (n : ℝ)

theorem isInfinite_iff_not_isFinite {x : Rzl} : IsInfinite x ↔ ¬ IsFinite x := by
  constructor
  · intro hinf ⟨n, hn⟩; exact not_lt_of_gt (hinf n) hn
  · intro hnf n
    by_contra hle
    push Not at hle
    exact hnf ⟨n + 1, lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self n)⟩

theorem isInfinite_iff_coeff {x : Rzl} : IsInfinite x ↔ ∃ z < 0, coeff x z ≠ 0 := by
  rw [isInfinite_iff_not_isFinite, isFinite_iff_coeff]
  push Not
  rfl

theorem isFinite_of_isInfinitesimal {x : Rzl} (hx : IsInfinitesimal x) : IsFinite x :=
  isFinite_iff_coeff.mpr fun z hz => isInfinitesimal_iff_coeff.mp hx z hz.le

theorem isFinite_ofReal (r : ℝ) : IsFinite (ofReal r) :=
  isFinite_iff_coeff.mpr fun z hz => by simp [hz.ne]

theorem isFinite_add {x y : Rzl} (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x + y) := by
  rw [isFinite_iff_coeff] at *; intro z hz; simp [hx z hz, hy z hz]

theorem isFinite_neg {x : Rzl} (hx : IsFinite x) : IsFinite (-x) := by
  rw [isFinite_iff_coeff] at *; intro z hz; simp [hx z hz]

theorem isFinite_sub {x y : Rzl} (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x - y) := by
  rw [sub_eq_add_neg]; exact isFinite_add hx (isFinite_neg hy)

theorem coeff_mul_eq_zero_of_below {x y : Rzl} {a b k : ℤ}
    (hx : ∀ z < a, coeff x z = 0) (hy : ∀ z < b, coeff y z = 0) (hk : k < a + b) :
    coeff (x * y) k = 0 := by
  change (ofLex x * ofLex y).coeff k = 0
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp).2.2
  by_cases h1 : p.1 < a
  · rw [show (ofLex x).coeff p.1 = 0 from hx p.1 h1, zero_mul]
  · rw [show (ofLex y).coeff p.2 = 0 from hy p.2 (by omega), mul_zero]

theorem isFinite_mul {x y : Rzl} (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x * y) := by
  rw [isFinite_iff_coeff] at *
  intro z hz
  exact coeff_mul_eq_zero_of_below hx hy (by omega)

theorem st_mul_of_isFinite {x y : Rzl} (hx : IsFinite x) (hy : IsFinite y) :
    st (x * y) = st x * st y := by
  rw [isFinite_iff_coeff] at hx hy
  change (ofLex x * ofLex y).coeff 0 = (ofLex x).coeff 0 * (ofLex y).coeff 0
  rw [HahnSeries.coeff_mul]
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈
      Finset.antidiagonal (ofLex x).isPWO_support (ofLex y).isPWO_support 0
  · rw [Finset.sum_eq_single (0, 0)]
    · intro p hp hne
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1 : 0 ≤ p.1 := not_lt.mp fun hlt => hp'.1 (hx p.1 hlt)
      have hp2 : 0 ≤ p.2 := not_lt.mp fun hlt => hp'.2.1 (hy p.2 hlt)
      exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · intro hnot; exact False.elim (hnot h0)
  · have hzero : (ofLex x).coeff 0 * (ofLex y).coeff 0 = 0 := by
      by_contra hne
      exact h0 (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hne,
        right_ne_zero_of_mul hne, add_zero 0⟩)
    rw [hzero]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    have hp1 : 0 ≤ p.1 := not_lt.mp fun hlt => hp'.1 (hx p.1 hlt)
    have hp2 : 0 ≤ p.2 := not_lt.mp fun hlt => hp'.2.1 (hy p.2 hlt)
    have hp0 : p = (0, 0) := Prod.ext (by omega) (by omega)
    subst hp0
    exact False.elim (h0 hp)

theorem isInfinitesimal_mul_of_isFinite {x y : Rzl}
    (hx : IsFinite x) (hy : IsInfinitesimal y) : IsInfinitesimal (x * y) := by
  rw [isInfinitesimal_iff_coeff]
  rw [isFinite_iff_coeff] at hx
  rw [isInfinitesimal_iff_coeff] at hy
  intro z hz
  exact coeff_mul_eq_zero_of_below (a := 0) (b := 1) hx (fun w hw => hy w (by omega)) (by omega)

theorem isAppreciable_iff_coeff {x : Rzl} :
    IsAppreciable x ↔ (∀ z < 0, coeff x z = 0) ∧ st x ≠ 0 := by
  rw [isAppreciable_def, isFinite_iff_coeff, isInfinitesimal_iff_coeff]
  constructor
  · rintro ⟨hfin, hni⟩
    refine ⟨hfin, fun h0 => hni fun z hz => ?_⟩
    rcases lt_or_eq_of_le hz with hlt | rfl
    · exact hfin z hlt
    · exact h0
  · rintro ⟨hfin, hst⟩
    exact ⟨hfin, fun hni => hst (hni 0 le_rfl)⟩

theorem isFinite_inv_of_isAppreciable {x : Rzl} (hx : IsAppreciable x) :
    IsFinite x⁻¹ ∧ st x⁻¹ = (st x)⁻¹ := by
  rcases isAppreciable_iff_coeff.mp hx with ⟨hfin, hst⟩
  have hne : x ≠ 0 := fun h0 => hst (by simp [h0])
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hne
  have hinv_fin : IsFinite x⁻¹ := by
    rw [isFinite_iff_coeff]
    by_contra hnot
    push Not at hnot
    have hne_inv : ofLex x⁻¹ ≠ 0 := fun h0 => by
      rcases hnot with ⟨z, _, hz⟩; exact hz (by simp [coeff, h0])
    set k := (ofLex x⁻¹).order
    have hk_lt : k < 0 := by
      rcases hnot with ⟨z, hz, hne_z⟩
      exact lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hne_z) hz
    have hcoeff_k : coeff x⁻¹ k ≠ 0 := by
      simpa [coeff, k] using (HahnSeries.coeff_order_eq_zero.not.mpr hne_inv)
    have hmul_k : coeff (x * x⁻¹) k = coeff x 0 * coeff x⁻¹ k := by
      change (ofLex x * ofLex x⁻¹).coeff k = (ofLex x).coeff 0 * (ofLex x⁻¹).coeff k
      rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0, k)]
      · intro p hp hne_p
        have hp' := Finset.mem_antidiagonal.mp hp
        have hp1 : 0 ≤ p.1 := not_lt.mp fun hlt => hp'.1 (hfin p.1 hlt)
        have hp2 : k ≤ p.2 := HahnSeries.order_le_of_coeff_ne_zero hp'.2.1
        exact False.elim (hne_p (Prod.ext (by omega) (by omega)))
      · intro hnot_mem
        exact False.elim (hnot_mem (Finset.mem_antidiagonal.mpr ⟨hst, hcoeff_k, zero_add k⟩))
    have h1k : coeff (x * x⁻¹) k = 0 := by rw [hxinv, coeff_one]; simp [hk_lt.ne]
    rw [h1k] at hmul_k
    exact mul_ne_zero hst hcoeff_k hmul_k.symm
  refine ⟨hinv_fin, ?_⟩
  have hmul : st x * st x⁻¹ = 1 := by
    rw [← st_mul_of_isFinite (isFinite_iff_coeff.mpr hfin) hinv_fin, hxinv, st_one]
  exact eq_inv_of_mul_eq_one_right hmul

theorem st_abs_of_isFinite {x : Rzl} (hx : IsFinite x) : st |x| = |st x| := by
  rw [isFinite_iff_coeff] at hx
  rcases lt_trichotomy (st x) 0 with hlt | heq | hgt
  · have hxneg : x < 0 :=
      (lt_iff_lex _ _).mpr ⟨0, fun j hj => by simp [hx j hj], by simpa [st] using hlt⟩
    rw [abs_of_neg hxneg, abs_of_neg hlt, st_neg]
  · have hinf : IsInfinitesimal x := isInfinitesimal_iff_coeff.mpr fun z hz =>
      (lt_or_eq_of_le hz).elim (hx z) (fun h => h ▸ heq)
    have habs_inf : IsInfinitesimal |x| := fun n => by simpa [abs_abs] using hinf n
    rw [heq, abs_zero]
    exact isInfinitesimal_iff_coeff.mp habs_inf 0 le_rfl
  · have hxpos : 0 < x := (pos_iff_lex _).mpr ⟨0, fun j hj => hx j hj, hgt⟩
    rw [abs_of_pos hxpos, abs_of_pos hgt]

theorem st_eq_of_isInfinitesimal_sub {x y : Rzl} (h : IsInfinitesimal (x - y)) : st x = st y := by
  simpa [st, sub_eq_zero] using isInfinitesimal_iff_coeff.mp h 0 le_rfl

/-! ### Monomial Infinitesimal Strata $\Delta^m$ and $\Delta^{\underdownarrow{m}}$ -/

/-- The `m`-th monomial stratum $\Delta^m = \{a_m \varepsilon^m : a_m \in \mathbb{R},\;
m \ge 1 \Rightarrow a_m \neq 0\}$ (Definition 4.4, `def:delta`). -/
def Delta (m : ℕ) : Set Rzl :=
  {x | ∃ a : ℝ, (1 ≤ m → a ≠ 0) ∧ x = ofReal a * eps ^ m}

theorem delta_def (m : ℕ) :
    Delta m = {x | ∃ a : ℝ, (1 ≤ m → a ≠ 0) ∧ x = ofReal a * eps ^ m} := by rfl

/-- The union stratum $\Delta^{\underdownarrow{m}} = \bigcup_{n \ge m} \Delta^n$
(Definition 4.4, `def:delta`). -/
def DeltaDown (m : ℕ) : Set Rzl :=
  ⋃ n ≥ m, Delta n

theorem deltaDown_def (m : ℕ) : DeltaDown m = ⋃ n ≥ m, Delta n := by rfl

@[simp]
theorem mem_delta_iff {m : ℕ} {x : Rzl} :
    x ∈ Delta m ↔ ∃ a : ℝ, (1 ≤ m → a ≠ 0) ∧ x = ofReal a * eps ^ m := by rfl

@[simp]
theorem mem_deltaDown_iff {m : ℕ} {x : Rzl} :
    x ∈ DeltaDown m ↔ ∃ n ≥ m, x ∈ Delta n := by simp [DeltaDown]

theorem mem_delta_pos_iff {m : ℕ} {x : Rzl} :
    (x ∈ Delta m ∧ 0 < x) ↔ ∃ a : ℝ, 0 < a ∧ x = ofReal a * eps ^ m := by
  constructor
  · rintro ⟨⟨a, _, rfl⟩, hpos⟩
    rw [ofReal_mul_eps_pow, single_pos_iff] at hpos
    exact ⟨a, hpos, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, fun _ => ha.ne', rfl⟩, ?_⟩
    rw [ofReal_mul_eps_pow, single_pos_iff]
    exact ha

theorem delta_pos_lt_of_lt {m n : ℕ} {x y : Rzl} (hmn : m < n)
    (hx : x ∈ Delta m) (hx0 : 0 < x) (hy : y ∈ Delta n) (hy0 : 0 < y) : y < x := by
  rcases mem_delta_pos_iff.mp ⟨hx, hx0⟩ with ⟨a, ha, rfl⟩
  rcases mem_delta_pos_iff.mp ⟨hy, hy0⟩ with ⟨b, _, rfl⟩
  rw [ofReal_mul_eps_pow, ofReal_mul_eps_pow]
  exact single_lt_single_of_gt (by exact_mod_cast hmn) ha

theorem eps_pow_mem_delta (m : ℕ) : eps ^ m ∈ Delta m := ⟨1, fun _ => one_ne_zero, by simp⟩

theorem eps_pow_pos (m : ℕ) : 0 < eps ^ m := by rw [eps_pow, single_pos_iff]; exact one_pos

end

end Papers.arxiv_2009_11424
