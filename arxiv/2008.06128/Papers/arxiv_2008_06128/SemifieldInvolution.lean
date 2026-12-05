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

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Birational Semifield Involution for the Pelletier--Ressayre Symmetry

Complete, `sorry`-free Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean
axioms of Section 3 ("A birational involution") of Darij Grinberg, *The Pelletier--Ressayre hidden
symmetry for Littlewood--Richardson coefficients* (`lrhspr.tex`).

## Main declarations (in `Papers.arxiv_2008_06128.BirationalInvolution`)

* **Nonempty finite sums and semifield examples**:
  `sumUpTo`, `sumUpTo_zero`, `sumUpTo_succ`, `sumUpTo_succ'`, `sumUpTo_congr`, `sumUpTo_add`,
  `mul_sumUpTo`, `sumUpTo_mul`, `sumUpTo_eq_finset_sum`, `map_sumUpTo`, `untrop_sumUpTo`.
* **Periodic indexing and cyclic products**:
  `periodicEntry`, `periodicEntry_fin`, `periodicEntry_add_nat`, `periodicEntry_sub_nat`,
  `periodicEntry_mod`, `periodicEntry_eq_of_mod_eq`, `prod_periodicEntry_eq`.
* **Birational involution `f_u`, intermediate sums `t_{r,j}`, and four-variable case**:
  `semifieldT`, `semifieldInvolution`, `semifieldT_three_fin4`, `semifieldInvolution_fin4`.
* **Stepwise identities for `t_{r,j}`, `t'_{r,j}`, and `f_u`**:
  `semifieldT_mod`, `semifieldT_add_nat`, `semifieldT_zero`,
  `periodicEntry_mul_semifieldT_add_prod`, `periodicEntry_u_mul_semifieldT_add_prod`,
  `semifieldT_comm_relation`, `semifieldT_three_term`, `semifieldT_bilinear`,
  `periodicEntry_semifieldInvolution`, `semifieldT_involution_div_eq`,
  `semifieldT_involution_n_sub_one_div_eq`, `periodicEntry_eq_of_semifieldInvolution`,
  `semifieldInvolution_eq_of_formula`.
* **Main theorem and equal-product fixed-point criterion**:
  `semifieldInvolution_involutive`, `prod_semifieldInvolution_mul`,
  `semifieldInvolution_step_invariant`, `prod_add_div_semifieldInvolution`,
  `semifieldInvolution_eq_self_of_prod_eq`.
* **Concrete intended-domain witnesses**:
  `exists_qplus_semifieldInvolution_nontrivial`,
  `exists_minTropical_semifieldInvolution_nontrivial`.

## Source correspondence

Corresponds to Section 3 of `lrhspr.tex`:
* `def.semifield`: `TauCeti.CoefficientSemifield`.
* `exa.semifield.Qplus`: `TauCeti.CoefficientSemifield.instUnits` on `ℚ≥0ˣ` and
  `exists_qplus_semifieldInvolution_nontrivial`.
* `exa.semifield.mintrop`: `MinTropical.instCoefficientSemifield` on `MinTropical G` and
  `exists_minTropical_semifieldInvolution_nontrivial`.
* `conv.semifield.notations`: `sumUpTo` and its distributive/additive API.
* `conv.bir.1`, `conv.bir.peri`: `[NeZero n]` and `periodicEntry`.
* `lem.aprod`: `prod_periodicEntry_eq`.
* `def.f`: `semifieldT`, `semifieldInvolution`.
* `exa.f.4`: `semifieldT_three_fin4`, `semifieldInvolution_fin4`.
* `lem.f.steps`: `(a)` `semifieldT_mod` / `semifieldT_add_nat`, `(b)` `semifieldT_zero`,
  `(c)` `periodicEntry_mul_semifieldT_add_prod`,
  `(d)` `periodicEntry_u_mul_semifieldT_add_prod`, `(e)` `semifieldT_comm_relation`,
  `(f)` `semifieldT_three_term`, `(g)` `semifieldT_bilinear`,
  `(h)` `periodicEntry_semifieldInvolution`, `(i)` `semifieldT_involution_div_eq`,
  `(j)` `semifieldT_involution_n_sub_one_div_eq`,
  `(k)` `periodicEntry_eq_of_semifieldInvolution`.
* `lem.f.back`, `lem.f.back-y`: `semifieldInvolution_eq_of_formula` (also used symmetrically at
  `y = semifieldInvolution u x`).
* `thm.f.full`: `(a)` `semifieldInvolution_involutive`,
  `(b)` `prod_semifieldInvolution_mul`, `(c)` `semifieldInvolution_step_invariant`,
  `(d)` `prod_add_div_semifieldInvolution`.
* `prop.f.equal-case`: `semifieldInvolution_eq_self_of_prod_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2008_06128.BirationalInvolution

section NonemptySums

/-- Nonempty finite sum `f 0 + f 1 + ⋯ + f r` in an additive commutative semigroup without a
zero element. -/
def sumUpTo {K : Type*} [AddCommSemigroup K] (f : ℕ → K) : ℕ → K
  | 0 => f 0
  | r + 1 => sumUpTo f r + f (r + 1)

/-- Base evaluation of `sumUpTo` at `0`. -/
@[simp, grind =]
theorem sumUpTo_zero {K : Type*} [AddCommSemigroup K] (f : ℕ → K) :
    sumUpTo f 0 = f 0 :=
  rfl

/-- Successor evaluation of `sumUpTo`, peeling off the top summand `f (r + 1)`. -/
@[simp, grind =]
theorem sumUpTo_succ {K : Type*} [AddCommSemigroup K] (f : ℕ → K) (r : ℕ) :
    sumUpTo f (r + 1) = sumUpTo f r + f (r + 1) :=
  rfl

/-- Left-peeling recurrence for `sumUpTo`: `sumUpTo f (r + 1) = f 0 + sumUpTo (f ∘ Nat.succ) r`. -/
theorem sumUpTo_succ' {K : Type*} [AddCommSemigroup K] (f : ℕ → K) (r : ℕ) :
    sumUpTo f (r + 1) = f 0 + sumUpTo (fun k ↦ f (k + 1)) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sumUpTo_succ, ih, add_assoc, ← sumUpTo_succ]

/-- Congruence for `sumUpTo` on indices `k ≤ r`. -/
theorem sumUpTo_congr {K : Type*} [AddCommSemigroup K] {f g : ℕ → K} {r : ℕ}
    (h : ∀ k ≤ r, f k = g k) :
    sumUpTo f r = sumUpTo g r := by
  induction r with
  | zero => exact h 0 le_rfl
  | succ r ih =>
    rw [sumUpTo_succ, sumUpTo_succ, ih (fun k hk ↦ h k (Nat.le_succ_of_le hk)), h (r + 1) le_rfl]

/-- Additivity of `sumUpTo` in the summand function. -/
theorem sumUpTo_add {K : Type*} [AddCommSemigroup K] (f g : ℕ → K) (r : ℕ) :
    sumUpTo (fun k ↦ f k + g k) r = sumUpTo f r + sumUpTo g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sumUpTo_succ, ih, sumUpTo_succ, sumUpTo_succ, add_add_add_comm]

/-- Left distributivity of multiplication over `sumUpTo`. -/
theorem mul_sumUpTo {K : Type*} [Mul K] [AddCommSemigroup K] [LeftDistribClass K]
    (a : K) (f : ℕ → K) (r : ℕ) :
    a * sumUpTo f r = sumUpTo (fun k ↦ a * f k) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sumUpTo_succ, mul_add, ih, sumUpTo_succ]

/-- Right distributivity of multiplication over `sumUpTo`. -/
theorem sumUpTo_mul {K : Type*} [Mul K] [AddCommSemigroup K] [RightDistribClass K]
    (f : ℕ → K) (r : ℕ) (a : K) :
    sumUpTo f r * a = sumUpTo (fun k ↦ f k * a) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sumUpTo_succ, add_mul, ih, sumUpTo_succ]

/-- Compatibility of `sumUpTo` with `Finset.sum` over `Finset.range (r + 1)` in an
`AddCommMonoid`. -/
theorem sumUpTo_eq_finset_sum {K : Type*} [AddCommMonoid K] (f : ℕ → K) (r : ℕ) :
    sumUpTo f r = ∑ k ∈ Finset.range (r + 1), f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [sumUpTo_succ, ih, Finset.sum_range_succ f (r + 1)]

/-- An additive homomorphism preserves `sumUpTo`. -/
theorem map_sumUpTo {F K L : Type*} [AddCommSemigroup K] [AddCommSemigroup L]
    [FunLike F K L] [AddHomClass F K L] (φ : F) (f : ℕ → K) (r : ℕ) :
    φ (sumUpTo f r) = sumUpTo (fun k ↦ φ (f k)) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sumUpTo_succ, map_add, ih, sumUpTo_succ]

/-- Unwrapping `sumUpTo` in `MinTropical G` yields the iterated minimum of unwrapped values. -/
theorem untrop_sumUpTo {G : Type*} [LinearOrder G] (f : ℕ → MinTropical G) :
    ∀ r : ℕ, (sumUpTo f r).untrop =
      Nat.rec (f 0).untrop (fun k acc ↦ min acc (f (k + 1)).untrop) r
  | 0 => rfl
  | r + 1 => by rw [sumUpTo_succ, MinTropical.untrop_add, untrop_sumUpTo f r]

end NonemptySums

section SemifieldExamples

-- Positive rationals `ℚ≥0ˣ` form a subtraction-free `TauCeti.CoefficientSemifield`.
example : TauCeti.CoefficientSemifield ℚ≥0ˣ := inferInstance

-- Min-tropicalization of any totally ordered abelian group forms a `TauCeti.CoefficientSemifield`.
example {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    TauCeti.CoefficientSemifield (MinTropical G) := inferInstance

end SemifieldExamples

section PeriodicIndexing

variable {n : ℕ} [NeZero n]

private lemma natMod_coe_mod_eq (i : ℤ) :
    ((Int.natMod i n : ℕ) : ℤ) % n = i % n := by
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne'), Int.emod_emod]

/-- Periodic `ℤ`-indexing of an `n`-tuple `a : Fin n → K`, taking index `i mod n` in
`{0, …, n - 1}`. -/
def periodicEntry {K : Type*} (a : Fin n → K) (i : ℤ) : K :=
  a ⟨Int.natMod i n, Int.natMod_lt (NeZero.ne n)⟩

/-- Equality of periodic entries under congruence modulo `n`. -/
theorem periodicEntry_eq_of_mod_eq {K : Type*} (a : Fin n → K) {i j : ℤ}
    (h : i % n = j % n) :
    periodicEntry a i = periodicEntry a j :=
  congrArg a (Fin.ext (by simp [Int.natMod, h]))

/-- Evaluating `periodicEntry` on a `Fin n` index recovers the tuple entry. -/
@[simp, grind =]
theorem periodicEntry_fin {K : Type*} (a : Fin n → K) (i : Fin n) :
    periodicEntry a (i : ℕ) = a i := by
  refine congrArg a (Fin.ext ?_)
  dsimp [Int.natMod]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]

/-- Shifting a periodic index by `+n` preserves `periodicEntry`. -/
@[simp, grind =]
theorem periodicEntry_add_nat {K : Type*} (a : Fin n → K) (i : ℤ) :
    periodicEntry a (i + n) = periodicEntry a i :=
  periodicEntry_eq_of_mod_eq a (Int.add_emod_right i n)

/-- Shifting a periodic index by `-n` preserves `periodicEntry`. -/
@[simp, grind =]
theorem periodicEntry_sub_nat {K : Type*} (a : Fin n → K) (i : ℤ) :
    periodicEntry a (i - n) = periodicEntry a i :=
  periodicEntry_eq_of_mod_eq a (Int.sub_emod_right i n)

/-- Reducing a periodic index modulo `n` preserves `periodicEntry`. -/
@[simp, grind =]
theorem periodicEntry_mod {K : Type*} (a : Fin n → K) (i : ℤ) :
    periodicEntry a (i % n) = periodicEntry a i :=
  periodicEntry_eq_of_mod_eq a (Int.emod_emod i n)

private lemma prod_range_periodic_shift {K : Type*} [CommMonoid K]
    (f : ℤ → K) (hf : ∀ j : ℤ, f (j + n) = f j) (k : ℤ) :
    (∏ i ∈ Finset.range n, f (k + i)) = ∏ i ∈ Finset.range n, f i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [hm]
  have hstep : ∀ p : ℤ,
      (∏ i ∈ Finset.range (m + 1), f (p + 1 + i)) =
        ∏ i ∈ Finset.range (m + 1), f (p + i) := by
    intro p
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    have hper : f (p + 1 + m) = f (p + ((0 : ℕ) : ℤ)) := by
      have h1 : p + 1 + (m : ℤ) = p + (n : ℤ) := by
        rw [hm]
        push_cast
        ring
      rw [h1, hf]
      simp
    have hshift : ∀ i ∈ Finset.range m, f (p + 1 + i) = f (p + (i + 1 : ℕ)) := by
      intro i _
      push_cast
      ring_nf
    rw [Finset.prod_congr rfl hshift, hper, mul_comm]
  induction k using Int.induction_on with
  | zero =>
    simp only [zero_add]
  | succ k ih =>
    have h1 : (∏ i ∈ Finset.range (m + 1), f ((k + 1 : ℤ) + i)) =
        ∏ i ∈ Finset.range (m + 1), f (k + i) := by
      simpa only [add_assoc] using hstep k
    exact h1.trans ih
  | pred k ih =>
    have h1 := hstep (-(k : ℤ) - 1)
    have h2 : ∀ i : ℕ, (-(k : ℤ) - 1 + 1 + (i : ℤ)) = -(k : ℤ) + (i : ℤ) := fun _ ↦ by ring
    simp_rw [h2] at h1
    rw [← ih, ← h1]

/-- Any block of `n` consecutive periodic entries has the same product as the full tuple. -/
theorem prod_periodicEntry_eq {K : Type*} [CommMonoid K] (a : Fin n → K) (k : ℤ) :
    (∏ i ∈ Finset.range n, periodicEntry a (k + 1 + i)) = ∏ i : Fin n, a i := by
  have hshift := prod_range_periodic_shift (periodicEntry a) (periodicEntry_add_nat a) (k + 1)
  have hrew : (∏ i ∈ Finset.range n, periodicEntry a (k + 1 + i)) =
      ∏ i ∈ Finset.range n, periodicEntry a i := by
    simpa only [add_assoc] using hshift
  rw [hrew, Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ periodicEntry_fin a i

end PeriodicIndexing

section SemifieldInvolutionDefs

variable {n : ℕ} [NeZero n] {K : Type*} [TauCeti.CoefficientSemifield K]

/-- Auxiliary polynomial/tropical sum `t_{r,j}` in the birational involution:
`∑_{k=0}^r (∏_{i=0}^{k-1} x_{j+1+i}) (∏_{i=k}^{r-1} u_{j+1+i})`. -/
def semifieldT (u x : Fin n → K) (r : ℕ) (j : ℤ) : K :=
  sumUpTo (fun k ↦ (∏ i ∈ Finset.range k, periodicEntry x (j + 1 + i)) *
    (∏ i ∈ Finset.Ico k r, periodicEntry u (j + 1 + i))) r

/-- Definitional unfolding of `semifieldT`. -/
theorem semifieldT_def (u x : Fin n → K) (r : ℕ) (j : ℤ) :
    semifieldT u x r j =
      sumUpTo (fun k ↦ (∏ i ∈ Finset.range k, periodicEntry x (j + 1 + i)) *
        (∏ i ∈ Finset.Ico k r, periodicEntry u (j + 1 + i))) r :=
  rfl

/-- The birational involution `f_u : K^n → K^n` on a coefficient semifield `K`. -/
def semifieldInvolution (u x : Fin n → K) : Fin n → K :=
  fun i : Fin n ↦ periodicEntry u (i : ℕ) *
      (periodicEntry u ((i : ℕ) - 1) * semifieldT u x (n - 1) ((i : ℕ) - 1)) /
    (periodicEntry x ((i : ℕ) + 1) * semifieldT u x (n - 1) ((i : ℕ) + 1))

/-- Definitional unfolding of `semifieldInvolution`. -/
theorem semifieldInvolution_def (u x : Fin n → K) :
    semifieldInvolution u x =
      fun i : Fin n ↦ periodicEntry u (i : ℕ) *
          (periodicEntry u ((i : ℕ) - 1) * semifieldT u x (n - 1) ((i : ℕ) - 1)) /
        (periodicEntry x ((i : ℕ) + 1) * semifieldT u x (n - 1) ((i : ℕ) + 1)) :=
  rfl

/-- Component evaluation of `semifieldInvolution` at an index `i : Fin n`. -/
@[simp, grind =]
theorem semifieldInvolution_apply (u x : Fin n → K) (i : Fin n) :
    semifieldInvolution u x i =
      u i * (periodicEntry u ((i : ℕ) - 1) * semifieldT u x (n - 1) ((i : ℕ) - 1)) /
        (periodicEntry x ((i : ℕ) + 1) * semifieldT u x (n - 1) ((i : ℕ) + 1)) := by
  rw [semifieldInvolution_def]
  dsimp
  rw [periodicEntry_fin]

end SemifieldInvolutionDefs

section FourVariableExample

variable {K : Type*} [TauCeti.CoefficientSemifield K]

omit [TauCeti.CoefficientSemifield K] in
private lemma periodicEntry_fin4_eval (a : Fin 4 → K) :
    periodicEntry a 0 = a 0 ∧ periodicEntry a 1 = a 1 ∧
      periodicEntry a 2 = a 2 ∧ periodicEntry a 3 = a 3 ∧
      periodicEntry a 4 = a 0 ∧ periodicEntry a 5 = a 1 ∧
      periodicEntry a 6 = a 2 ∧ periodicEntry a (-1) = a 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact periodicEntry_fin a 0
  · exact periodicEntry_fin a 1
  · exact periodicEntry_fin a 2
  · exact periodicEntry_fin a 3
  · rw [← periodicEntry_fin a 0]; exact periodicEntry_eq_of_mod_eq a rfl
  · rw [← periodicEntry_fin a 1]; exact periodicEntry_eq_of_mod_eq a rfl
  · rw [← periodicEntry_fin a 2]; exact periodicEntry_eq_of_mod_eq a rfl
  · rw [← periodicEntry_fin a 3]; exact periodicEntry_eq_of_mod_eq a rfl

/-- Explicit expansion of `semifieldT u x 3 j` for `j ∈ {0, 1, 2, 3}` in `Fin 4 → K`. -/
theorem semifieldT_three_fin4 (u x : Fin 4 → K) :
    semifieldT u x 3 0 =
        u 1 * u 2 * u 3 + x 1 * u 2 * u 3 + x 1 * x 2 * u 3 + x 1 * x 2 * x 3 ∧
      semifieldT u x 3 1 =
        u 2 * u 3 * u 0 + x 2 * u 3 * u 0 + x 2 * x 3 * u 0 + x 2 * x 3 * x 0 ∧
      semifieldT u x 3 2 =
        u 3 * u 0 * u 1 + x 3 * u 0 * u 1 + x 3 * x 0 * u 1 + x 3 * x 0 * x 1 ∧
      semifieldT u x 3 3 =
        u 0 * u 1 * u 2 + x 0 * u 1 * u 2 + x 0 * x 1 * u 2 + x 0 * x 1 * x 2 := by
  obtain ⟨_, hu1, hu2, hu3, hu4, hu5, hu6, _⟩ := periodicEntry_fin4_eval u
  obtain ⟨_, hx1, hx2, hx3, hx4, hx5, hx6, _⟩ := periodicEntry_fin4_eval x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp [semifieldT, sumUpTo]
    simp only [one_mul, Finset.Ico_self, Finset.prod_empty, mul_one,
      show Finset.Ico 0 3 = {0, 1, 2} from rfl,
      show Finset.Ico 1 3 = {1, 2} from rfl,
      show Finset.Ico 2 3 = {2} from rfl,
      show Finset.range 2 = {0, 1} from rfl,
      show Finset.range 3 = {0, 1, 2} from rfl]
    simp [Finset.prod_insert, hu1, hu2, hu3, hu4, hu5, hu6,
      hx1, hx2, hx3, hx4, hx5, hx6, mul_assoc]

/-- Explicit four-variable formula for `semifieldInvolution u x` on `Fin 4 → K`. -/
theorem semifieldInvolution_fin4 (u x : Fin 4 → K) :
    semifieldInvolution u x =
      ![u 0 * (u 3 * (u 0 * u 1 * u 2 + x 0 * u 1 * u 2 + x 0 * x 1 * u 2 + x 0 * x 1 * x 2)) /
          (x 1 * (u 2 * u 3 * u 0 + x 2 * u 3 * u 0 + x 2 * x 3 * u 0 + x 2 * x 3 * x 0)),
        u 1 * (u 0 * (u 1 * u 2 * u 3 + x 1 * u 2 * u 3 + x 1 * x 2 * u 3 + x 1 * x 2 * x 3)) /
          (x 2 * (u 3 * u 0 * u 1 + x 3 * u 0 * u 1 + x 3 * x 0 * u 1 + x 3 * x 0 * x 1)),
        u 2 * (u 1 * (u 2 * u 3 * u 0 + x 2 * u 3 * u 0 + x 2 * x 3 * u 0 + x 2 * x 3 * x 0)) /
          (x 3 * (u 0 * u 1 * u 2 + x 0 * u 1 * u 2 + x 0 * x 1 * u 2 + x 0 * x 1 * x 2)),
        u 3 * (u 2 * (u 3 * u 0 * u 1 + x 3 * u 0 * u 1 + x 3 * x 0 * u 1 + x 3 * x 0 * x 1)) /
          (x 0 * (u 1 * u 2 * u 3 + x 1 * u 2 * u 3 + x 1 * x 2 * u 3 + x 1 * x 2 * x 3))] := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := semifieldT_three_fin4 u x
  obtain ⟨hu0, hu1, hu2, hu3, hu4, _, _, hum1⟩ := periodicEntry_fin4_eval u
  obtain ⟨_, hx1, hx2, hx3, hx4, _, _, _⟩ := periodicEntry_fin4_eval x
  have htm1 : semifieldT u x 3 (-1) = semifieldT u x 3 3 := by
    refine sumUpTo_congr fun k _ ↦ ?_
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq _ (by omega)
  have ht4 : semifieldT u x 3 4 = semifieldT u x 3 0 := by
    refine sumUpTo_congr fun k _ ↦ ?_
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq _ (by omega)
  ext i
  fin_cases i
  · simp [semifieldInvolution_apply, htm1, hum1, hx1, ht3, ht1]
  · simp [semifieldInvolution_apply, hu0, hx2, ht0, ht2]
  · simp [semifieldInvolution_apply, hu1, hx3, ht1, ht3]
  · simp [semifieldInvolution_apply, hu2, hx4, ht2, ht4, ht0]

end FourVariableExample

section StepLemmas

variable {n : ℕ} [NeZero n] {K : Type*} [TauCeti.CoefficientSemifield K]

/-- Periodicity of `semifieldT u x r j` modulo `n` in the shift parameter `j`. -/
theorem semifieldT_mod (u x : Fin n → K) (r : ℕ) {j j' : ℤ} (h : j % n = j' % n) :
    semifieldT u x r j = semifieldT u x r j' := by
  refine sumUpTo_congr fun k _ ↦ ?_
  have hx : (∏ i ∈ Finset.range k, periodicEntry x (j + 1 + i)) =
      ∏ i ∈ Finset.range k, periodicEntry x (j' + 1 + i) := by
    refine Finset.prod_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq x ?_
    rw [add_assoc j, add_assoc j', Int.add_emod, h, ← Int.add_emod]
  have hu : (∏ i ∈ Finset.Ico k r, periodicEntry u (j + 1 + i)) =
      ∏ i ∈ Finset.Ico k r, periodicEntry u (j' + 1 + i) := by
    refine Finset.prod_congr rfl fun i _ ↦ periodicEntry_eq_of_mod_eq u ?_
    rw [add_assoc j, add_assoc j', Int.add_emod, h, ← Int.add_emod]
  rw [hx, hu]

/-- Shifting `j` by the period `n` leaves `semifieldT u x r j` unchanged. -/
@[simp, grind =]
theorem semifieldT_add_nat (u x : Fin n → K) (r : ℕ) (j : ℤ) :
    semifieldT u x r (j + n) = semifieldT u x r j :=
  semifieldT_mod u x r (Int.add_emod_right j n)

/-- Base value `semifieldT u x 0 j = 1`. -/
@[simp, grind =]
theorem semifieldT_zero (u x : Fin n → K) (j : ℤ) :
    semifieldT u x 0 j = 1 := by
  simp [semifieldT]

/-- Left-step recurrence for `semifieldT`:
`x_j * t_{r,j} + ∏_{i=0}^r u_{j+i} = t_{r+1, j-1}`. -/
theorem periodicEntry_mul_semifieldT_add_prod (u x : Fin n → K) (r : ℕ) (j : ℤ) :
    periodicEntry x j * semifieldT u x r j +
        (∏ i ∈ Finset.range (r + 1), periodicEntry u (j + i)) =
      semifieldT u x (r + 1) (j - 1) := by
  rw [semifieldT_def, semifieldT_def, sumUpTo_succ']
  have hshift : ∀ a : ℤ, (j - 1 + 1 + a) = j + a := fun a ↦ by ring
  simp_rw [hshift, Finset.prod_range_zero, one_mul, Nat.Ico_zero_eq_range]
  rw [add_comm, mul_sumUpTo]
  congr 1
  refine sumUpTo_congr fun k _ ↦ ?_
  rw [Finset.prod_range_succ']
  have h0 : (j + ((0 : ℕ) : ℤ)) = j := by simp
  have hx : (∏ i ∈ Finset.range k, periodicEntry x (j + (i + 1 : ℕ))) =
      ∏ i ∈ Finset.range k, periodicEntry x (j + 1 + i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hu : (∏ i ∈ Finset.Ico (k + 1) (r + 1), periodicEntry u (j + i)) =
      ∏ i ∈ Finset.Ico k r, periodicEntry u (j + 1 + i) := by
    rw [← Finset.prod_Ico_add']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  rw [h0, hx, hu, mul_left_comm, mul_assoc]

/-- Right-step recurrence for `semifieldT`:
`u_{j+r+1} * t_{r,j} + ∏_{i=0}^r x_{j+1+i} = t_{r+1, j}`. -/
theorem periodicEntry_u_mul_semifieldT_add_prod (u x : Fin n → K) (r : ℕ) (j : ℤ) :
    periodicEntry u (j + r + 1) * semifieldT u x r j +
        (∏ i ∈ Finset.range (r + 1), periodicEntry x (j + 1 + i)) =
      semifieldT u x (r + 1) j := by
  rw [semifieldT_def u x r j, semifieldT_def u x (r + 1) j, sumUpTo_succ,
    Finset.Ico_self, Finset.prod_empty, mul_one, mul_sumUpTo]
  congr 1
  refine sumUpTo_congr fun k hk ↦ ?_
  rw [Finset.prod_Ico_succ_top hk]
  have hu : j + 1 + (r : ℤ) = j + (r : ℤ) + 1 := by ring
  rw [hu, mul_left_comm, mul_comm (∏ i ∈ Finset.Ico k r, _)]

private lemma periodicEntry_u_mul_semifieldT_sub_one (u x : Fin n → K) {m : ℕ}
    (hm : n = m + 2) (z : ℤ) :
    periodicEntry u (z - 1) * semifieldT u x (m + 1) (z - 1) =
      periodicEntry u (z - 1) * (periodicEntry x z * semifieldT u x m z) +
        ∏ i : Fin n, u i := by
  rw [← periodicEntry_mul_semifieldT_add_prod u x m z, mul_add]
  congr 1
  have hprod : periodicEntry u (z - 1) *
      (∏ i ∈ Finset.range (m + 1), periodicEntry u (z + i)) =
      ∏ i ∈ Finset.range n, periodicEntry u ((z - 2) + 1 + i) := by
    have hrange : Finset.range n = Finset.range (m + 2) := congrArg Finset.range hm
    conv_rhs => rw [hrange, Finset.prod_range_succ']
    have h0 : z - 2 + 1 + ((0 : ℕ) : ℤ) = z - 1 := by ring
    have hrest : (∏ i ∈ Finset.range (m + 1), periodicEntry u (z - 2 + 1 + (i + 1 : ℕ))) =
        ∏ i ∈ Finset.range (m + 1), periodicEntry u (z + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [h0, hrest, mul_comm]
  rw [hprod, prod_periodicEntry_eq]

private lemma periodicEntry_x_mul_semifieldT_succ (u x : Fin n → K) {m : ℕ}
    (hm : n = m + 2) (z : ℤ) :
    periodicEntry x z * semifieldT u x (m + 1) z =
      periodicEntry x z * (periodicEntry u (z - 1) * semifieldT u x m z) +
        ∏ i : Fin n, x i := by
  have hu : periodicEntry u (z + m + 1) = periodicEntry u (z - 1) := by
    have h1 : z + (m : ℤ) + 1 = (z - 1) + (n : ℤ) := by
      rw [hm]
      push_cast
      ring
    rw [h1, periodicEntry_add_nat]
  rw [← periodicEntry_u_mul_semifieldT_add_prod u x m z, hu, mul_add]
  congr 1
  have hprod : periodicEntry x z *
      (∏ i ∈ Finset.range (m + 1), periodicEntry x (z + 1 + i)) =
      ∏ i ∈ Finset.range n, periodicEntry x ((z - 1) + 1 + i) := by
    have hrange : Finset.range n = Finset.range (m + 2) := congrArg Finset.range hm
    conv_rhs => rw [hrange, Finset.prod_range_succ']
    have h0 : z - 1 + 1 + ((0 : ℕ) : ℤ) = z := by ring
    have hrest : (∏ i ∈ Finset.range (m + 1), periodicEntry x (z - 1 + 1 + (i + 1 : ℕ))) =
        ∏ i ∈ Finset.range (m + 1), periodicEntry x (z + 1 + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [h0, hrest, mul_comm]
  rw [hprod, prod_periodicEntry_eq]

/-- Fundamental four-term commutation identity for `t_{n-1, ·}`:
`x_a t_{n-1,a} + u_{b-1} t_{n-1,b-1} = x_b t_{n-1,b} + u_{a-1} t_{n-1,a-1}`. -/
theorem semifieldT_comm_relation (u x : Fin n → K) (a b : ℤ) :
    periodicEntry x a * semifieldT u x (n - 1) a +
        periodicEntry u (b - 1) * semifieldT u x (n - 1) (b - 1) =
      periodicEntry x b * semifieldT u x (n - 1) b +
        periodicEntry u (a - 1) * semifieldT u x (n - 1) (a - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, semifieldT_zero, mul_one]
    have hx : periodicEntry x a = periodicEntry x b :=
      periodicEntry_eq_of_mod_eq x (by simp)
    have hu : periodicEntry u (b - 1) = periodicEntry u (a - 1) :=
      periodicEntry_eq_of_mod_eq u (by simp)
    rw [hx, hu]
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2
    have hm1 : n - 1 = m + 1 := by omega
    rw [hm1, periodicEntry_x_mul_semifieldT_succ u x hm a,
      periodicEntry_u_mul_semifieldT_sub_one u x hm b,
      periodicEntry_x_mul_semifieldT_succ u x hm b,
      periodicEntry_u_mul_semifieldT_sub_one u x hm a]
    have hcomm : ∀ z : ℤ,
        periodicEntry x z * (periodicEntry u (z - 1) * semifieldT u x m z) =
          periodicEntry u (z - 1) * (periodicEntry x z * semifieldT u x m z) :=
      fun z ↦ mul_left_comm _ _ _
    rw [hcomm a, hcomm b, add_add_add_comm, add_comm (periodicEntry u (a - 1) * _),
      ← add_add_add_comm]

/-- Three-term recurrence for `t_{n-1, ·}`:
`x_{i+1} t_{n-1, i+1} + u_{i-1} t_{n-1, i-1} = (x_i + u_i) t_{n-1, i}`. -/
theorem semifieldT_three_term (u x : Fin n → K) (i : ℤ) :
    periodicEntry x (i + 1) * semifieldT u x (n - 1) (i + 1) +
        periodicEntry u (i - 1) * semifieldT u x (n - 1) (i - 1) =
      (periodicEntry x i + periodicEntry u i) * semifieldT u x (n - 1) i := by
  have h := semifieldT_comm_relation u x (i + 1) i
  have hi : i + 1 - 1 = i := by ring
  rw [hi] at h
  rw [h, add_mul]

private lemma semifieldT_bilinear_succ (u x : Fin n → K) (j : ℤ) (p : ℕ) :
    semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) *
          (∏ i ∈ Finset.range (p + 1), periodicEntry x (j + 2 + i)) +
        periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x p (j + 1) =
      semifieldT u x (n - 1) (j + 1) * semifieldT u x (p + 1) j := by
  induction p generalizing j with
  | zero =>
    have ht1 : semifieldT u x 1 j = periodicEntry x (j + 1) + periodicEntry u (j + 1) := by
      dsimp [semifieldT, sumUpTo]
      simp [add_comm]
    simp only [Nat.zero_add, Nat.cast_one, semifieldT_zero, mul_one, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, add_zero]
    have h1 : j + 1 + 1 = (j + 1) + 1 := by ring
    have h2 : j + 2 = (j + 1) + 1 := by ring
    have h3 : j = (j + 1) - 1 := by ring
    rw [h1, h2, ht1, mul_comm (semifieldT u x (n - 1) (j + 1)),
      ← semifieldT_three_term u x (j + 1), ← h3]
    simp only [mul_comm]
  | succ p ih =>
    have hd := periodicEntry_u_mul_semifieldT_add_prod u x (p + 1) j
    have hxp : (∏ i ∈ Finset.range (p + 2), periodicEntry x (j + 1 + i)) =
        periodicEntry x (j + 1) *
          ∏ i ∈ Finset.range (p + 1), periodicEntry x (j + 2 + i) := by
      rw [Finset.prod_range_succ']
      have h0 : j + 1 + ((0 : ℕ) : ℤ) = j + 1 := by ring
      have hrest : (∏ i ∈ Finset.range (p + 1), periodicEntry x (j + 1 + (i + 1 : ℕ))) =
          ∏ i ∈ Finset.range (p + 1), periodicEntry x (j + 2 + i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring_nf
      rw [h0, hrest, mul_comm]
    set P : K := ∏ i ∈ Finset.range (p + 1), periodicEntry x (j + 2 + i)
    have hIH : semifieldT u x (n - 1) (j + 1) * semifieldT u x (p + 1) j =
        semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) * P +
          periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x p (j + 1) :=
      (ih j).symm
    have hcomm := semifieldT_comm_relation u x (j + 1) (j + ((p + 2 : ℕ) : ℤ) + 1)
    have ha1 : j + 1 - 1 = j := by ring
    have hb1 : j + ((p + 2 : ℕ) : ℤ) + 1 - 1 = j + ((p + 1 : ℕ) : ℤ) + 1 := by
      push_cast; ring
    rw [ha1, hb1] at hcomm
    have hcomm' : periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1) *
          semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) +
        periodicEntry x (j + 1) * semifieldT u x (n - 1) (j + 1) =
        periodicEntry x (j + ((p + 2 : ℕ) : ℤ) + 1) *
          semifieldT u x (n - 1) (j + ((p + 2 : ℕ) : ℤ) + 1) +
          periodicEntry u j * semifieldT u x (n - 1) j := by
      rw [add_comm (periodicEntry u _ * _), hcomm]
    have hd1 := periodicEntry_u_mul_semifieldT_add_prod u x p (j + 1)
    have hu1 : (j + 1) + (p : ℤ) + 1 = j + ((p + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    have hx1 : (∏ i ∈ Finset.range (p + 1), periodicEntry x ((j + 1) + 1 + i)) = P := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [hu1, hx1] at hd1
    have hprod2 : (∏ i ∈ Finset.range (p + 2), periodicEntry x (j + 2 + i)) =
        P * periodicEntry x (j + ((p + 2 : ℕ) : ℤ) + 1) := by
      rw [Finset.prod_range_succ]
      congr 2
      push_cast
      ring
    have he1 : semifieldT u x (n - 1) (j + ((p + 2 : ℕ) : ℤ) + 1) *
          (P * periodicEntry x (j + ((p + 2 : ℕ) : ℤ) + 1)) =
        (periodicEntry x (j + ((p + 2 : ℕ) : ℤ) + 1) *
          semifieldT u x (n - 1) (j + ((p + 2 : ℕ) : ℤ) + 1)) * P := by
      rw [mul_left_comm, mul_comm (semifieldT _ _ _ _), mul_comm P _]
    have he2 : periodicEntry u j * semifieldT u x (n - 1) j *
          (periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1) * semifieldT u x p (j + 1) + P) =
        (periodicEntry u j * semifieldT u x (n - 1) j) * P +
          periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1) *
            (periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x p (j + 1)) := by
      rw [mul_add, add_comm, mul_left_comm (periodicEntry u j * _)]
    have he3 : (periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1) *
            semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) +
          periodicEntry x (j + 1) * semifieldT u x (n - 1) (j + 1)) * P =
        periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1) *
            (semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) * P) +
          semifieldT u x (n - 1) (j + 1) * (periodicEntry x (j + 1) * P) := by
      rw [add_mul]
      congr 1
      · rw [mul_assoc]
      · rw [mul_comm (periodicEntry x (j + 1)), mul_assoc]
    have he4 := mul_add (periodicEntry u (j + ((p + 1 : ℕ) : ℤ) + 1))
      (semifieldT u x (n - 1) (j + ((p + 1 : ℕ) : ℤ) + 1) * P)
      (periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x p (j + 1))
    rw [hprod2, ← hd1, he1, he2, ← add_assoc, ← add_mul, ← hcomm', he3, add_right_comm, ← he4,
      ← hIH, ← mul_assoc, mul_comm (periodicEntry u _), mul_assoc (semifieldT u x (n - 1) (j + 1)),
      ← mul_add, ← hxp]
    exact congrArg (semifieldT u x (n - 1) (j + 1) * ·) hd

/-- Bilinear recurrence for `semifieldT`: for every `j : ℤ` and positive `q : ℕ`,
`t_{n-1, j+q+1} ∏_{i=0}^{q-1} x_{j+2+i} + u_j t_{n-1, j} t_{q-1, j+1} = t_{n-1, j+1} t_{q, j}`. -/
theorem semifieldT_bilinear (u x : Fin n → K) (j : ℤ) (q : ℕ) (hq : 0 < q) :
    semifieldT u x (n - 1) (j + q + 1) *
          (∏ i ∈ Finset.range q, periodicEntry x (j + 2 + i)) +
        periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x (q - 1) (j + 1) =
      semifieldT u x (n - 1) (j + 1) * semifieldT u x q j := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [hp]
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using semifieldT_bilinear_succ u x j p

/-- Periodic extension of `semifieldInvolution`: the defining formula holds at every `i : ℤ`. -/
theorem periodicEntry_semifieldInvolution (u x : Fin n → K) (i : ℤ) :
    periodicEntry (semifieldInvolution u x) i =
      periodicEntry u i * (periodicEntry u (i - 1) * semifieldT u x (n - 1) (i - 1)) /
        (periodicEntry x (i + 1) * semifieldT u x (n - 1) (i + 1)) := by
  let i₀ : Fin n := ⟨Int.natMod i n, Int.natMod_lt (NeZero.ne n)⟩
  have hmod : ((i₀ : ℕ) : ℤ) % n = i % n := natMod_coe_mod_eq i
  have hm1 : (((i₀ : ℕ) : ℤ) - 1) % n = (i - 1) % n := by
    rw [Int.sub_emod, hmod, ← Int.sub_emod]
  have hp1 : (((i₀ : ℕ) : ℤ) + 1) % n = (i + 1) % n := by
    rw [Int.add_emod, hmod, ← Int.add_emod]
  change semifieldInvolution u x i₀ = _
  rw [semifieldInvolution_apply, ← periodicEntry_fin u i₀,
    periodicEntry_eq_of_mod_eq u hmod,
    periodicEntry_eq_of_mod_eq u hm1,
    semifieldT_mod u x (n - 1) hm1,
    periodicEntry_eq_of_mod_eq x hp1,
    semifieldT_mod u x (n - 1) hp1]

/-- Ratio identity relating `semifieldT u (semifieldInvolution u x) q j` and
`semifieldT u x q j` for all `j : ℤ` and `q : ℕ`. -/
theorem semifieldT_involution_div_eq (u x : Fin n → K) (j : ℤ) (q : ℕ) :
    semifieldT u (semifieldInvolution u x) q j /
        (∏ i ∈ Finset.range q, periodicEntry u (j + 1 + i)) =
      (semifieldT u x (n - 1) (j + 1) / semifieldT u x (n - 1) (j + q + 1)) *
        (semifieldT u x q j / (∏ i ∈ Finset.range q, periodicEntry x (j + 2 + i))) := by
  induction q generalizing j with
  | zero =>
    simp [semifieldT_zero]
  | succ r ih =>
    let y := semifieldInvolution u x
    have hc := periodicEntry_mul_semifieldT_add_prod u y r (j + 1)
    have hjm : j + 1 - 1 = j := by ring
    have hprod_u : (∏ i ∈ Finset.range (r + 1), periodicEntry u (j + 1 + i)) =
        periodicEntry u (j + 1) * ∏ i ∈ Finset.range r, periodicEntry u (j + 2 + i) := by
      rw [Finset.prod_range_succ']
      have h0 : j + 1 + ((0 : ℕ) : ℤ) = j + 1 := by ring
      have hrest : (∏ i ∈ Finset.range r, periodicEntry u (j + 1 + (i + 1 : ℕ))) =
          ∏ i ∈ Finset.range r, periodicEntry u (j + 2 + i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring_nf
      rw [h0, hrest, mul_comm]
    have hprod_x : (∏ i ∈ Finset.range (r + 1), periodicEntry x (j + 2 + i)) =
        periodicEntry x (j + 2) * ∏ i ∈ Finset.range r, periodicEntry x (j + 3 + i) := by
      rw [Finset.prod_range_succ']
      have h0 : j + 2 + ((0 : ℕ) : ℤ) = j + 2 := by ring
      have hrest : (∏ i ∈ Finset.range r, periodicEntry x (j + 2 + (i + 1 : ℕ))) =
          ∏ i ∈ Finset.range r, periodicEntry x (j + 3 + i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast
        ring_nf
      rw [h0, hrest, mul_comm]
    rw [hjm] at hc
    set Pu' := ∏ i ∈ Finset.range r, periodicEntry u (j + 2 + i)
    set Px := ∏ i ∈ Finset.range (r + 1), periodicEntry x (j + 2 + i)
    set Px' := ∏ i ∈ Finset.range r, periodicEntry x (j + 3 + i)
    have hyj1 : periodicEntry y (j + 1) / periodicEntry u (j + 1) =
        (periodicEntry u j * semifieldT u x (n - 1) j) /
          (periodicEntry x (j + 2) * semifieldT u x (n - 1) (j + 2)) := by
      have hh := periodicEntry_semifieldInvolution u x (j + 1)
      have h1 : j + 1 - 1 = j := by ring
      have h2 : j + 1 + 1 = j + 2 := by ring
      rw [h1, h2] at hh
      rw [hh]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    have hIH : semifieldT u y r (j + 1) / Pu' =
        (semifieldT u x (n - 1) (j + 2) / semifieldT u x (n - 1) (j + ((r + 1 : ℕ) : ℤ) + 1)) *
          (semifieldT u x r (j + 1) / Px') := by
      have h := ih (j + 1)
      have h2 : (∏ i ∈ Finset.range r, periodicEntry x ((j + 1) + 2 + i)) = Px' := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring_nf
      have hj1 : (j + 1) + 1 = j + 2 := by ring
      have hjr : (j + 1) + (r : ℤ) + 1 = j + ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hj1, hjr, h2] at h
      exact h
    have hstep1 : semifieldT u y (r + 1) j / (periodicEntry u (j + 1) * Pu') =
        1 + (periodicEntry y (j + 1) / periodicEntry u (j + 1)) *
          (semifieldT u y r (j + 1) / Pu') := by
      rw [← hc, add_comm, TauCeti.CoefficientSemifield.add_div, ← hprod_u, div_self']
      congr 1
      rw [hprod_u]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    have hstep2 : (periodicEntry y (j + 1) / periodicEntry u (j + 1)) *
          (semifieldT u y r (j + 1) / Pu') =
        (periodicEntry u j * semifieldT u x (n - 1) j * semifieldT u x r (j + 1)) /
          (semifieldT u x (n - 1) (j + ((r + 1 : ℕ) : ℤ) + 1) * Px) := by
      rw [hyj1, hIH, hprod_x]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    have hbilin := semifieldT_bilinear u x j (r + 1) (Nat.succ_pos r)
    simp only [Nat.add_sub_cancel] at hbilin
    rw [hprod_u, hstep1, hstep2]
    set D := semifieldT u x (n - 1) (j + ((r + 1 : ℕ) : ℤ) + 1) * Px
    have h1D : (1 : K) = D / D := (div_self' D).symm
    rw [h1D, ← TauCeti.CoefficientSemifield.add_div, hbilin]
    dsimp only [D, Px]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

/-- Full-period ratio identity linking `t'_{n-1, j}` and `t_{n-1, j+1}`. -/
theorem semifieldT_involution_n_sub_one_div_eq (u x : Fin n → K) (j : ℤ) :
    semifieldT u (semifieldInvolution u x) (n - 1) j * periodicEntry u j /
        (∏ i : Fin n, u i) =
      semifieldT u x (n - 1) (j + 1) * periodicEntry x (j + 1) /
        (∏ i : Fin n, x i) := by
  have hi := semifieldT_involution_div_eq u x j (n - 1)
  have hn1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  have hper : semifieldT u x (n - 1) (j + ((n - 1 : ℕ) : ℤ) + 1) = semifieldT u x (n - 1) j := by
    rw [add_assoc, hn1, semifieldT_add_nat]
  rw [hper] at hi
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hm1 : n - 1 = m := by omega
  have hrange : Finset.range n = Finset.range (m + 1) := congrArg Finset.range hm
  have hU : (∏ i : Fin n, u i) =
      (∏ i ∈ Finset.range (n - 1), periodicEntry u (j + 1 + i)) * periodicEntry u j := by
    rw [← prod_periodicEntry_eq u j, hrange, hm1, Finset.prod_range_succ]
    congr 1
    have hjn : j + 1 + (m : ℤ) = j + (n : ℤ) := by
      rw [hm]
      push_cast
      ring
    rw [hjn, periodicEntry_add_nat]
  have hX : (∏ i : Fin n, x i) =
      periodicEntry x (j + 1) *
        ∏ i ∈ Finset.range (n - 1), periodicEntry x (j + 2 + i) := by
    rw [← prod_periodicEntry_eq x j, hrange, hm1, Finset.prod_range_succ']
    have h0 : j + 1 + ((0 : ℕ) : ℤ) = j + 1 := by ring
    have hrest : (∏ i ∈ Finset.range m, periodicEntry x (j + 1 + (i + 1 : ℕ))) =
        ∏ i ∈ Finset.range m, periodicEntry x (j + 2 + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring_nf
    rw [h0, hrest, mul_comm]
  rw [hU, hX]
  calc
    semifieldT u (semifieldInvolution u x) (n - 1) j * periodicEntry u j /
          ((∏ i ∈ Finset.range (n - 1), periodicEntry u (j + 1 + i)) * periodicEntry u j)
      = semifieldT u (semifieldInvolution u x) (n - 1) j /
          (∏ i ∈ Finset.range (n - 1), periodicEntry u (j + 1 + i)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel
    _ = (semifieldT u x (n - 1) (j + 1) / semifieldT u x (n - 1) j) *
          (semifieldT u x (n - 1) j /
            (∏ i ∈ Finset.range (n - 1), periodicEntry x (j + 2 + i))) := hi
    _ = semifieldT u x (n - 1) (j + 1) * periodicEntry x (j + 1) /
          (periodicEntry x (j + 1) *
            ∏ i ∈ Finset.range (n - 1), periodicEntry x (j + 2 + i)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel

/-- Recovery of `periodicEntry x i` from `y = semifieldInvolution u x` via the same formula. -/
theorem periodicEntry_eq_of_semifieldInvolution (u x : Fin n → K) (i : ℤ) :
    periodicEntry x i =
      periodicEntry u i *
          (periodicEntry u (i - 1) * semifieldT u (semifieldInvolution u x) (n - 1) (i - 1)) /
        (periodicEntry (semifieldInvolution u x) (i + 1) *
          semifieldT u (semifieldInvolution u x) (n - 1) (i + 1)) := by
  let y := semifieldInvolution u x
  have h1 := semifieldT_involution_n_sub_one_div_eq u x (i - 1)
  have h2 := semifieldT_involution_n_sub_one_div_eq u x (i + 1)
  have hm1 : i - 1 + 1 = i := by ring
  have hp1 : i + 1 + 1 = i + 2 := by ring
  rw [hm1] at h1
  rw [hp1] at h2
  have hy := periodicEntry_semifieldInvolution u x (i + 1)
  have hy1 : i + 1 - 1 = i := by ring
  have hy2 : i + 1 + 1 = i + 2 := by ring
  rw [hy1, hy2] at hy
  have hratio : semifieldT u y (n - 1) (i - 1) * periodicEntry u (i - 1) /
        semifieldT u y (n - 1) (i + 1) =
      periodicEntry u (i + 1) *
        (semifieldT u x (n - 1) i * periodicEntry x i /
          (semifieldT u x (n - 1) (i + 2) * periodicEntry x (i + 2))) := by
    have hdiv := congrArg₂ (· / ·) h1 h2
    have hleft : (semifieldT u y (n - 1) (i - 1) * periodicEntry u (i - 1) / ∏ k : Fin n, u k) /
          (semifieldT u y (n - 1) (i + 1) * periodicEntry u (i + 1) / ∏ k : Fin n, u k) =
        (semifieldT u y (n - 1) (i - 1) * periodicEntry u (i - 1) /
          semifieldT u y (n - 1) (i + 1)) / periodicEntry u (i + 1) := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    have hright : (semifieldT u x (n - 1) i * periodicEntry x i / ∏ k : Fin n, x k) /
          (semifieldT u x (n - 1) (i + 2) * periodicEntry x (i + 2) / ∏ k : Fin n, x k) =
        semifieldT u x (n - 1) i * periodicEntry x i /
          (semifieldT u x (n - 1) (i + 2) * periodicEntry x (i + 2)) := by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    rw [hleft, hright] at hdiv
    have hdiv' := div_eq_iff_eq_mul'.mp hdiv
    rw [mul_comm, mul_comm (periodicEntry u (i - 1))] at hdiv'
    exact hdiv'
  calc
    periodicEntry x i
      = (periodicEntry u (i + 1) *
            (semifieldT u x (n - 1) i * periodicEntry x i /
              (semifieldT u x (n - 1) (i + 2) * periodicEntry x (i + 2)))) *
          periodicEntry u i /
          (periodicEntry u (i + 1) *
            (periodicEntry u i * semifieldT u x (n - 1) i) /
            (periodicEntry x (i + 2) * semifieldT u x (n - 1) (i + 2))) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel
    _ = (semifieldT u y (n - 1) (i - 1) * periodicEntry u (i - 1) /
            semifieldT u y (n - 1) (i + 1)) * periodicEntry u i / periodicEntry y (i + 1) := by
          rw [← hratio, ← hy]
    _ = periodicEntry u i * (periodicEntry u (i - 1) * semifieldT u y (n - 1) (i - 1)) /
          (periodicEntry y (i + 1) * semifieldT u y (n - 1) (i + 1)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_div]
          abel

/-- Characterization of `semifieldInvolution u x` via explicit entrywise formulas. -/
theorem semifieldInvolution_eq_of_formula (u x z : Fin n → K) (q : ℤ → K)
    (hq : ∀ j : ℤ, q j = sumUpTo (fun k ↦
      (∏ i ∈ Finset.range k, periodicEntry x (j + 1 + i)) *
        (∏ i ∈ Finset.Ico k (n - 1), periodicEntry u (j + 1 + i))) (n - 1))
    (hz : ∀ i : Fin n, z i =
      periodicEntry u (i : ℕ) * (periodicEntry u ((i : ℕ) - 1) * q ((i : ℕ) - 1)) /
        (periodicEntry x ((i : ℕ) + 1) * q ((i : ℕ) + 1))) :
    semifieldInvolution u x = z := by
  ext i
  have hqt : ∀ j : ℤ, semifieldT u x (n - 1) j = q j := fun j ↦ (hq j).symm
  rw [semifieldInvolution_apply, hqt, hqt, hz i, periodicEntry_fin]

end StepLemmas

section MainTheorem

variable {n : ℕ} [NeZero n] {K : Type*} [TauCeti.CoefficientSemifield K]

/-- **Theorem (a)**: `semifieldInvolution u` is an involution (`f_u (f_u x) = x`). -/
theorem semifieldInvolution_involutive (u x : Fin n → K) :
    semifieldInvolution u (semifieldInvolution u x) = x := by
  refine semifieldInvolution_eq_of_formula u (semifieldInvolution u x) x
    (fun j ↦ semifieldT u (semifieldInvolution u x) (n - 1) j) (fun _ ↦ rfl) fun i ↦ ?_
  have hk := periodicEntry_eq_of_semifieldInvolution u x (i : ℕ)
  rw [periodicEntry_fin] at hk
  exact hk

/-- **Theorem (b)**: `(∏ i, f_u(x)_i) * (∏ i, x_i) = (∏ i, u_i) ^ 2`. -/
theorem prod_semifieldInvolution_mul (u x : Fin n → K) :
    (∏ i : Fin n, semifieldInvolution u x i) * (∏ i : Fin n, x i) =
      (∏ i : Fin n, u i) ^ 2 := by
  have hprod_y : (∏ i : Fin n, semifieldInvolution u x i) =
      (∏ i ∈ Finset.range n, periodicEntry u i) *
        (∏ i ∈ Finset.range n, periodicEntry u ((i : ℤ) - 1)) *
        (∏ i ∈ Finset.range n, semifieldT u x (n - 1) ((i : ℤ) - 1)) /
        ((∏ i ∈ Finset.range n, periodicEntry x ((i : ℤ) + 1)) *
          (∏ i ∈ Finset.range n, semifieldT u x (n - 1) ((i : ℤ) + 1))) := by
    have hprod_fin : (∏ i : Fin n, semifieldInvolution u x i) =
        ∏ i ∈ Finset.range n, periodicEntry (semifieldInvolution u x) i := by
      rw [Finset.prod_range]
      exact Finset.prod_congr rfl fun i _ ↦ (periodicEntry_fin _ i).symm
    rw [hprod_fin]
    simp_rw [periodicEntry_semifieldInvolution u x, Finset.prod_div_distrib,
      Finset.prod_mul_distrib]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  have hu0 : (∏ i ∈ Finset.range n, periodicEntry u i) = ∏ i : Fin n, u i := by
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ periodicEntry_fin u i
  have hu1 : (∏ i ∈ Finset.range n, periodicEntry u ((i : ℤ) - 1)) = ∏ i : Fin n, u i := by
    have h := prod_periodicEntry_eq u (-2)
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  have hx1 : (∏ i ∈ Finset.range n, periodicEntry x ((i : ℤ) + 1)) = ∏ i : Fin n, x i := by
    have h := prod_periodicEntry_eq x 0
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  have ht1 : (∏ i ∈ Finset.range n, semifieldT u x (n - 1) ((i : ℤ) - 1)) =
      ∏ i ∈ Finset.range n, semifieldT u x (n - 1) i := by
    have h := prod_range_periodic_shift (semifieldT u x (n - 1))
      (semifieldT_add_nat u x (n - 1)) (-1)
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  have ht2 : (∏ i ∈ Finset.range n, semifieldT u x (n - 1) ((i : ℤ) + 1)) =
      ∏ i ∈ Finset.range n, semifieldT u x (n - 1) i := by
    have h := prod_range_periodic_shift (semifieldT u x (n - 1))
      (semifieldT_add_nat u x (n - 1)) 1
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hprod_y, hu0, hu1, hx1, ht1, ht2, sq]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

private lemma periodicEntry_u_add_involution (u x : Fin n → K) (i : ℤ) :
    periodicEntry u i + periodicEntry (semifieldInvolution u x) i =
      periodicEntry u i / (periodicEntry x (i + 1) * semifieldT u x (n - 1) (i + 1)) *
        ((periodicEntry x i + periodicEntry u i) * semifieldT u x (n - 1) i) := by
  rw [periodicEntry_semifieldInvolution]
  set D := periodicEntry x (i + 1) * semifieldT u x (n - 1) (i + 1)
  calc
    periodicEntry u i +
        periodicEntry u i * (periodicEntry u (i - 1) * semifieldT u x (n - 1) (i - 1)) / D
      = periodicEntry u i * D / D +
          periodicEntry u i * (periodicEntry u (i - 1) * semifieldT u x (n - 1) (i - 1)) / D := by
        rw [mul_div_cancel_right]
    _ = (periodicEntry u i * D +
          periodicEntry u i * (periodicEntry u (i - 1) * semifieldT u x (n - 1) (i - 1))) / D :=
        (TauCeti.CoefficientSemifield.add_div _ _ D).symm
    _ = (periodicEntry u i * ((periodicEntry x i + periodicEntry u i) * semifieldT u x (n - 1) i)) /
          D := by
        rw [← mul_add, semifieldT_three_term]
    _ = periodicEntry u i / D *
          ((periodicEntry x i + periodicEntry u i) * semifieldT u x (n - 1) i) := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div]
        abel

/-- **Theorem (c)**: Step invariant `(u_i + x_i)(u_{i+1}⁻¹ + x_{i+1}⁻¹) =`
`(u_i + y_i)(u_{i+1}⁻¹ + y_{i+1}⁻¹)`. -/
theorem semifieldInvolution_step_invariant (u x : Fin n → K) (i : ℤ) :
    (periodicEntry u i + periodicEntry x i) *
        ((periodicEntry u (i + 1))⁻¹ + (periodicEntry x (i + 1))⁻¹) =
      (periodicEntry u i + periodicEntry (semifieldInvolution u x) i) *
        ((periodicEntry u (i + 1))⁻¹ +
          (periodicEntry (semifieldInvolution u x) (i + 1))⁻¹) := by
  let y := semifieldInvolution u x
  have hinv_y : (periodicEntry u (i + 1))⁻¹ + (periodicEntry y (i + 1))⁻¹ =
      (periodicEntry x (i + 1) + periodicEntry u (i + 1)) * semifieldT u x (n - 1) (i + 1) /
        (periodicEntry u (i + 1) * periodicEntry u i * semifieldT u x (n - 1) i) := by
    rw [TauCeti.CoefficientSemifield.inv_add_inv, periodicEntry_u_add_involution u x (i + 1)]
    have hy1 := periodicEntry_semifieldInvolution u x (i + 1)
    have him : i + 1 - 1 = i := by ring
    rw [him] at hy1
    rw [hy1]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [periodicEntry_u_add_involution u x i, hinv_y,
    TauCeti.CoefficientSemifield.inv_add_inv, add_comm (periodicEntry x i) (periodicEntry u i),
    add_comm (periodicEntry x (i + 1)) (periodicEntry u (i + 1))]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- **Theorem (d)**: `∏ i, (u i + x i) / x i = ∏ i, (u i + f_u(x) i) / u i`. -/
theorem prod_add_div_semifieldInvolution (u x : Fin n → K) :
    (∏ i : Fin n, (u i + x i) / x i) =
      ∏ i : Fin n, (u i + semifieldInvolution u x i) / u i := by
  have hterm : ∀ i : Fin n,
      (u i + semifieldInvolution u x i) / u i =
        (u i + x i) * semifieldT u x (n - 1) (i : ℕ) /
          (periodicEntry x ((i : ℕ) + 1) * semifieldT u x (n - 1) ((i : ℕ) + 1)) := by
    intro i
    have h := periodicEntry_u_add_involution u x (i : ℕ)
    rw [periodicEntry_fin, periodicEntry_fin, periodicEntry_fin, add_comm (x i) (u i)] at h
    rw [h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i]
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hx1 : (∏ i : Fin n, periodicEntry x ((i : ℕ) + 1)) = ∏ i : Fin n, x i := by
    rw [← Finset.prod_range (fun k : ℕ ↦ periodicEntry x ((k : ℤ) + 1))]
    have h := prod_periodicEntry_eq x 0
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  have ht0 : (∏ i : Fin n, semifieldT u x (n - 1) (i : ℕ)) =
      ∏ i ∈ Finset.range n, semifieldT u x (n - 1) i :=
    (Finset.prod_range (fun k : ℕ ↦ semifieldT u x (n - 1) (k : ℤ))).symm
  have ht1 : (∏ i : Fin n, semifieldT u x (n - 1) ((i : ℕ) + 1)) =
      ∏ i ∈ Finset.range n, semifieldT u x (n - 1) i := by
    rw [← Finset.prod_range (fun k : ℕ ↦ semifieldT u x (n - 1) ((k : ℤ) + 1))]
    have h := prod_range_periodic_shift (semifieldT u x (n - 1))
      (semifieldT_add_nat u x (n - 1)) 1
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [hx1, ht0, ht1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- **Equal-product fixed-point criterion**: if `∏ i, x i = ∏ i, u i`, then
`semifieldInvolution u x = x`. -/
theorem semifieldInvolution_eq_self_of_prod_eq (u x : Fin n → K)
    (hprod : (∏ i : Fin n, x i) = ∏ i : Fin n, u i) :
    semifieldInvolution u x = x := by
  by_cases hn1 : n = 1
  · subst hn1
    ext i
    fin_cases i
    simp only [semifieldInvolution_apply, Nat.sub_self, semifieldT_zero, mul_one]
    have h0 : u ⟨0, Nat.zero_lt_one⟩ = x ⟨0, Nat.zero_lt_one⟩ :=
      (by simpa using hprod : x 0 = u 0).symm
    have hu : periodicEntry u ((0 : ℕ) - 1) = u 0 := by
      rw [← periodicEntry_fin u 0]
      exact periodicEntry_eq_of_mod_eq u (by simp)
    have hx : periodicEntry x ((0 : ℕ) + 1) = x 0 := by
      rw [← periodicEntry_fin x 0]
      exact periodicEntry_eq_of_mod_eq x (by simp)
    rw [hu, hx]
    change u 0 * u 0 / x 0 = x 0
    have h0' : u 0 = x 0 := h0
    rw [h0', mul_div_cancel_right]
  · have hn2 : 2 ≤ n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn2
    have hm1 : n - 1 = m + 1 := by omega
    have hkey : ∀ i : ℤ,
        periodicEntry u (i - 1) * semifieldT u x (m + 1) (i - 1) =
          periodicEntry x i * semifieldT u x (m + 1) i := by
      intro i
      have hrange : Finset.range n = Finset.range (m + 2) := congrArg Finset.range hm
      have hLHS : periodicEntry u (i - 1) * semifieldT u x (m + 1) (i - 1) =
          (∏ j : Fin n, u j) + sumUpTo (fun k ↦
            (∏ j ∈ Finset.range (k + 1), periodicEntry x (i + j)) *
              (∏ j ∈ Finset.Ico (k + 1) (m + 2), periodicEntry u (i + j))) m := by
        rw [semifieldT_def, sumUpTo_succ']
        have hsh : ∀ a : ℤ, i - 1 + 1 + a = i + a := fun a ↦ by ring
        simp_rw [hsh, Finset.prod_range_zero, one_mul, Nat.Ico_zero_eq_range, mul_add]
        have hum : periodicEntry u (i - 1) = periodicEntry u (i + (m + 1 : ℕ)) := by
          have heq : (i - 1) + (n : ℤ) = i + ((m + 1 : ℕ) : ℤ) := by
            rw [hm]; push_cast; ring
          rw [← heq, periodicEntry_add_nat]
        have h0 : periodicEntry u (i - 1) *
            (∏ j ∈ Finset.range (m + 1), periodicEntry u (i + j)) = ∏ j : Fin n, u j := by
          rw [← prod_periodicEntry_eq u (i - 2)]
          conv_rhs => rw [hrange, Finset.prod_range_succ']
          have hz : i - 2 + 1 + ((0 : ℕ) : ℤ) = i - 1 := by ring
          have hr : (∏ j ∈ Finset.range (m + 1), periodicEntry u (i - 2 + 1 + (j + 1 : ℕ))) =
              ∏ j ∈ Finset.range (m + 1), periodicEntry u (i + j) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            push_cast; ring_nf
          rw [hz, hr, mul_comm]
        rw [h0, mul_sumUpTo]
        congr 1
        refine sumUpTo_congr fun k hk ↦ ?_
        rw [hum]
        have hk1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hk
        have hico : (∏ j ∈ Finset.Ico (k + 1) (m + 1), periodicEntry u (i + j)) *
            periodicEntry u (i + (m + 1 : ℕ)) =
            ∏ j ∈ Finset.Ico (k + 1) (m + 2), periodicEntry u (i + j) :=
          (Finset.prod_Ico_succ_top hk1 (fun j ↦ periodicEntry u (i + j))).symm
        rw [← hico, mul_comm (periodicEntry u _), ← mul_assoc]
      have hRHS : periodicEntry x i * semifieldT u x (m + 1) i =
          (∏ j : Fin n, x j) + sumUpTo (fun k ↦
            (∏ j ∈ Finset.range (k + 1), periodicEntry x (i + j)) *
              (∏ j ∈ Finset.Ico (k + 1) (m + 2), periodicEntry u (i + j))) m := by
        rw [semifieldT_def, sumUpTo_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
          mul_add, add_comm]
        have h0 : periodicEntry x i *
            (∏ j ∈ Finset.range (m + 1), periodicEntry x (i + 1 + j)) = ∏ j : Fin n, x j := by
          rw [← prod_periodicEntry_eq x (i - 1)]
          conv_rhs => rw [hrange, Finset.prod_range_succ']
          have hz : i - 1 + 1 + ((0 : ℕ) : ℤ) = i := by ring
          have hr : (∏ j ∈ Finset.range (m + 1), periodicEntry x (i - 1 + 1 + (j + 1 : ℕ))) =
              ∏ j ∈ Finset.range (m + 1), periodicEntry x (i + 1 + j) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            push_cast; ring_nf
          rw [hz, hr, mul_comm]
        rw [h0, mul_sumUpTo]
        congr 1
        refine sumUpTo_congr fun k _ ↦ ?_
        have hrx : periodicEntry x i * (∏ j ∈ Finset.range k, periodicEntry x (i + 1 + j)) =
            ∏ j ∈ Finset.range (k + 1), periodicEntry x (i + j) := by
          conv_rhs => rw [Finset.prod_range_succ']
          have hz : i + ((0 : ℕ) : ℤ) = i := by ring
          have hr : (∏ j ∈ Finset.range k, periodicEntry x (i + (j + 1 : ℕ))) =
              ∏ j ∈ Finset.range k, periodicEntry x (i + 1 + j) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            push_cast; ring_nf
          rw [hz, hr, mul_comm]
        have hico : (∏ j ∈ Finset.Ico k (m + 1), periodicEntry u (i + 1 + j)) =
            ∏ j ∈ Finset.Ico (k + 1) (m + 2), periodicEntry u (i + j) := by
          rw [← Finset.prod_Ico_add']
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          push_cast; ring_nf
        rw [← mul_assoc, hrx, hico]
      rw [hLHS, hRHS, hprod]
    ext i
    have hkey2 : periodicEntry x ((i : ℕ) + 1) * semifieldT u x (m + 1) ((i : ℕ) + 1) =
        periodicEntry u (i : ℕ) * semifieldT u x (m + 1) (i : ℕ) := by
      simpa using (hkey ((i : ℕ) + 1)).symm
    rw [semifieldInvolution_apply, hm1, hkey (i : ℕ), hkey2, periodicEntry_fin, periodicEntry_fin]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

end MainTheorem

section ConcreteWitnesses

private lemma semifieldInvolution_fin3_zero {K : Type*} [TauCeti.CoefficientSemifield K]
    (u x : Fin 3 → K) :
    semifieldInvolution u x 0 =
      u 0 * (u 2 * (u 0 * u 1 + x 0 * u 1 + x 0 * x 1)) /
        (x 1 * (u 2 * u 0 + x 2 * u 0 + x 2 * x 0)) := by
  have hpe : ∀ (a : Fin 3 → K),
      periodicEntry a (-1) = a 2 ∧ periodicEntry a 0 = a 0 ∧
      periodicEntry a 1 = a 1 ∧ periodicEntry a 2 = a 2 ∧ periodicEntry a 3 = a 0 := by
    intro a
    refine ⟨?_, periodicEntry_fin a 0, periodicEntry_fin a 1, periodicEntry_fin a 2, ?_⟩
    · rw [← periodicEntry_fin a 2]; exact periodicEntry_eq_of_mod_eq a rfl
    · rw [← periodicEntry_fin a 0]; exact periodicEntry_eq_of_mod_eq a rfl
  obtain ⟨hum1, hu0, hu1, hu2, hu3⟩ := hpe u
  obtain ⟨_, hx0, hx1, hx2, hx3⟩ := hpe x
  rw [semifieldInvolution_apply]
  dsimp [semifieldT, sumUpTo]
  simp only [zero_add, show Finset.Ico 0 2 = {0, 1} from rfl,
    show Finset.Ico 1 2 = {1} from rfl, show Finset.range 2 = {0, 1} from rfl]
  simp [Finset.prod_insert, hu0, hu1, hu2, hu3, hum1, hx0, hx1, hx2, hx3]

/-- Non-vacuity witness on the positive-rational semifield `ℚ≥0ˣ` for `n = 3`:
at `u = ![1, 2, 3]` and `x = ![2, 3, 4]`, we have `∏ x ≠ ∏ u`, `f_u(x) ≠ x`,
`f_u(f_u(x)) = x`, and `(∏ f_u(x)) * (∏ x) = (∏ u) ^ 2`. -/
theorem exists_qplus_semifieldInvolution_nontrivial :
    ∃ u x : Fin 3 → ℚ≥0ˣ,
      (∏ i : Fin 3, x i) ≠ ∏ i : Fin 3, u i ∧
      semifieldInvolution u x ≠ x ∧
      semifieldInvolution u (semifieldInvolution u x) = x ∧
      (∏ i : Fin 3, semifieldInvolution u x i) * (∏ i : Fin 3, x i) =
        (∏ i : Fin 3, u i) ^ 2 := by
  let u : Fin 3 → ℚ≥0ˣ :=
    ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
  let x : Fin 3 → ℚ≥0ˣ :=
    ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 4 (by norm_num)]
  refine ⟨u, x, ?_, ?_, semifieldInvolution_involutive u x, prod_semifieldInvolution_mul u x⟩
  · intro h
    have hv := congrArg (fun z : ℚ≥0ˣ ↦ (z : ℚ≥0)) h
    simp [u, x, Fin.prod_univ_three] at hv
  · intro h
    have h0 := congrArg (fun f : Fin 3 → ℚ≥0ˣ ↦ (f 0 : ℚ≥0)) h
    rw [semifieldInvolution_fin3_zero] at h0
    simp [u, x] at h0
    norm_num at h0

/-- Non-vacuity witness on the min-tropical semifield `MinTropical ℤ` for `n = 3`:
`semifieldInvolution u x ≠ x`, `(∏ x) * (∏ f_u(x)) = (∏ u) ^ 2` (and in underlying `ℤ`,
`(∑ x_i) + (∑ f_u(x)_i) = 2 * ∑ u_i`), and `f_u(f_u(x)) = x`. -/
theorem exists_minTropical_semifieldInvolution_nontrivial :
    ∃ u x : Fin 3 → MinTropical ℤ,
      semifieldInvolution u x ≠ x ∧
      semifieldInvolution u (semifieldInvolution u x) = x ∧
      (∏ i : Fin 3, x i) * (∏ i : Fin 3, semifieldInvolution u x i) =
        (∏ i : Fin 3, u i) ^ 2 ∧
      (∑ i : Fin 3, (x i).untrop) + (∑ i : Fin 3, (semifieldInvolution u x i).untrop) =
        2 * ∑ i : Fin 3, (u i).untrop := by
  let u : Fin 3 → MinTropical ℤ := ![MinTropical.trop 0, MinTropical.trop 1, MinTropical.trop 3]
  let x : Fin 3 → MinTropical ℤ := ![MinTropical.trop 1, MinTropical.trop 2, MinTropical.trop 5]
  have hprod : (∏ i : Fin 3, x i) * (∏ i : Fin 3, semifieldInvolution u x i) =
      (∏ i : Fin 3, u i) ^ 2 := by
    rw [mul_comm]
    exact prod_semifieldInvolution_mul u x
  have hsum : (∑ i : Fin 3, (x i).untrop) +
        (∑ i : Fin 3, (semifieldInvolution u x i).untrop) =
      2 * ∑ i : Fin 3, (u i).untrop := by
    have hu := congrArg MinTropical.untrop hprod
    simp only [MinTropical.untrop_mul, MinTropical.untrop_pow] at hu
    have hfin : ∀ f : Fin 3 → MinTropical ℤ,
        (∏ i : Fin 3, f i).untrop = ∑ i : Fin 3, (f i).untrop := by
      intro f
      simp [Fin.prod_univ_three, Fin.sum_univ_three, add_assoc]
    simpa [hfin] using hu
  refine ⟨u, x, ?_, semifieldInvolution_involutive u x, hprod, hsum⟩
  intro h
  have h0 := congrArg (fun f : Fin 3 → MinTropical ℤ ↦ (f 0).untrop) h
  rw [semifieldInvolution_fin3_zero] at h0
  simp [u, x] at h0

end ConcreteWitnesses

end Papers.arxiv_2008_06128.BirationalInvolution
