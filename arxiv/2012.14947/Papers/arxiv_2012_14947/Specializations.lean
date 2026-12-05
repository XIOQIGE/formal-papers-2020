module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Papers.arxiv_2012_14947.GeneralizedKFineBijection
public import Papers.arxiv_2012_14947.KaryTrees
public import Papers.arxiv_2012_14947.PeakParityTop

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Closed Formulas, Classical Specializations, Tree Bridges, and Figure Benchmarks

This module completes the formalization of *Colored Motzkin Paths of Higher Order*
(`arXiv:2012.14947`) under standard Lean axioms by establishing:

1. **Unscaled $k$-Dyck paths and Prodinger's closed formula**: the direct bijection with
   $(\vec{0}, \vec{0})$-colored order-$(k - 1)$ Motzkin paths, the vertex congruence
   $x \equiv y \pmod k$, the $2$-Dyck depth-$0$/depth-$1$ boundary strip bijection, and a Riordan
   / Lagrange–Bürmann derivation of Prodinger's formula
   $(kn + a + 1) D_{n,0}^{k,a} = (a + 1) \binom{kn + a + 1}{n}$ and $D_{n,0}^k = C_n^k$.
2. **Canonical Motzkin bridges, Callan peak-parity, and binomial-transform specializations**:
   direct equivalences and count/series bridges connecting `OrderMotzkinPath 1`,
   `classicalColoredMotzkinCount 1 1`, and `coloredMotzkinSeries` with
   `Combinatorics.MotzkinPath`, `Nat.motzkin`, and `PowerSeries.motzkinSeries`; the Catalan
   binomial transform of Motzkin numbers; and Callan's $k = 2$ identities for Riordan and shifted
   Motzkin numbers.
3. **Complete $k$-ary trees on `OrderedTree Unit` and Section 3.4 erratum**: $2$-ary tree Motzkin
   enumeration (`Nat.motzkin`), repaired complete $k$-ary tree identity
   $\lvert \mathcal{K}_{kn}^k \rvert = M_{kn,0}^{k-1}(\vec{0}, \vec{0}) = C_n^k$, and a
   counterexample to the printed claim $C_n^k = M_{n,0}^k(\vec{0}, \vec{0})$.
4. **Non-degenerate domain witnesses and figure/table checks**: concrete positive and negative
   witnesses for Figures 1–8.

## Main declarations

- `UnscaledKDyckPath`, `unscaledKDyckCount`, `unscaledKDyckEquivZeroColoredMotzkin`,
  `validKDyckFrom_mod_eq`, `kDyckTwoSuccEquivDepthOne`: unscaled $k$-Dyck paths and
  $2$-Dyck boundary strip equivalence.
- `coeff_raneyCatalanSeries_pow`, `kDyckCount_zero_semiheight_formula`,
  `kDyckCount_zero_semiheight_eq_div`, `kDyckCount_zero_zero_eq_raneyCatalan`:
  Lagrange–Bürmann proof of Prodinger's formula and $k$-Catalan enumeration.
- `orderMotzkinOneEquivLatticePath`, `classicalColoredMotzkinCount_one_one_eq_motzkin`,
  `coloredMotzkinSeries_one_one_eq_motzkinSeries`, `sum_choose_mul_natMotzkin_eq_catalan_succ`,
  `peakParityKDyckCount_two_zero_zero`, `peakParityKDyckCount_two_zero_one_eq_motzkin`:
  canonical Motzkin bridges, Catalan binomial-transform, and Callan specializations.
- `isCompleteKaryTree`, `karyTreeCount_two_eq_natMotzkin`, `completeKaryTreeCount_eq_raneyCatalan`,
  `erratum_complete_kary_tree_counterexample`: complete $k$-ary trees directly on
  `OrderedTree Unit`, $2$-ary Motzkin enumeration, and line-1007 erratum counterexample.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`):
- Section , Figure , Figure
  : `classicalColoredMotzkinCount_one_one_eq_motzkin`,
  `fig1_coloredMotzkin_card`, `fig2_motzkin_triangle_rows`.
- Section , Figure
  , Figure
  , Theorem
  :
  `orderMotzkinOneEquivLatticePath`, `orderMotzkinCount_one_eq_classical`,
  `coloredMotzkinSeries_one_one_eq_motzkinSeries`, `fig3_order2_coloredMotzkin_card`,
  `fig4_rowSumColorChangeEquiv_spec`, `sum_choose_mul_natMotzkin_eq_catalan_succ`.
- Subsection : `UnscaledKDyckPath`,
  `unscaledKDyckEquivZeroColoredMotzkin`, `validKDyckFrom_mod_eq`, `kDyckTwoSuccEquivDepthOne`,
  `kDyckCount_zero_semiheight_formula`, `kDyckCount_zero_zero_eq_raneyCatalan`.
- Subsection , Figure :
  `fig6_fine1_valid`, `fig6_fine2_valid_and_not_one`, `fig6_fine3_invalid_both`.
- Subsection , Figure
  : `peakParityKDyckCount_two_zero_zero`,
  `peakParityKDyckCount_two_zero_one_eq_motzkin`, `fig7_peakParityZeroEquiv_spec`.
- Subsection , Figure :
  `isCompleteKaryTree`, `karyTreeCount_two_eq_natMotzkin`, `completeKaryTreeCount_eq_raneyCatalan`,
  `erratum_complete_kary_tree_counterexample`, `fig8_karyTree_image`.

## Formalization Notes

In Subsection  (`main.tex:1007`), the introductory equality
$\lvert \mathcal{K}_{kn}^k \rvert = C_n^k = M_{n,0}^k(\vec{0}, \vec{0})$ misprints the order and
length on the right-hand side: complete $k$-ary trees with $kn$ edges correspond to
$M_{kn,0}^{k-1}(\vec{0}, \vec{0})$ (proved in `completeKaryTreeCount_eq_raneyCatalan`), whereas
$M_{n,0}^k(\vec{0}, \vec{0})$ enumerates order-$k$ paths of length $n$ (counterexample in
`erratum_complete_kary_tree_counterexample`).
-/

public section

namespace Papers.arxiv_2012_14947

open Finset PowerSeries

/-! ### Unscaled $k$-Dyck Paths, Congruence Modulo $k$, and $2$-Dyck Shift -/

/-- An unscaled $k$-Dyck path of length `L` and final height `H`: a lattice walk from `(0, 0)`
to `(L, H)` using steps $U = (1, 1)$ (`true`) and $D_{k-1} = (1, 1 - k)$ (`false`) that remains
weakly above `y = 0`. -/
@[ext]
structure UnscaledKDyckPath (k L H : ℕ) where
  /-- The sequence of `L` steps. -/
  steps : List Bool
  /-- The path has length `L`. -/
  length_steps : steps.length = L
  /-- Starting at height `0`, the path stays `≥ 0` and ends at `H`. -/
  valid : validKDyckFrom k 0 H steps
  deriving DecidableEq

namespace UnscaledKDyckPath

/-- Equivalence embedding `UnscaledKDyckPath k L H` into valid length-`L` vectors. -/
def equivSubtypeVector (k L H : ℕ) :
    UnscaledKDyckPath k L H ≃
      { v : List.Vector Bool L // validKDyckFrom k 0 H v.toList } where
  toFun P := ⟨⟨P.steps, P.length_steps⟩, P.valid⟩
  invFun v := ⟨v.1.toList, v.1.2, v.2⟩
  left_inv P := by cases P; rfl
  right_inv v := by rcases v with ⟨⟨_, _⟩, _⟩; rfl

instance instFintype (k L H : ℕ) : Fintype (UnscaledKDyckPath k L H) :=
  Fintype.ofEquiv _ (equivSubtypeVector k L H).symm

end UnscaledKDyckPath

/-- Cardinality of `UnscaledKDyckPath k L H`. -/
def unscaledKDyckCount (k L H : ℕ) : ℕ :=
  Fintype.card (UnscaledKDyckPath k L H)

/-- Defining formula for `unscaledKDyckCount`. -/
theorem unscaledKDyckCount_def (k L H : ℕ) :
    unscaledKDyckCount k L H = Fintype.card (UnscaledKDyckPath k L H) := by
  unfold unscaledKDyckCount
  rfl

/-- Every point reached along a valid $k$-Dyck walk (`2 ≤ k`) satisfies
`h + steps.length ≡ h_end (mod k)`. In particular, starting from `(0, 0)`, every vertex `(x, y)`
satisfies `x % k = y % k`. -/
theorem validKDyckFrom_mod_eq {k : ℕ} (hk : 2 ≤ k) {steps : List Bool} {h h_end : ℕ}
    (hval : validKDyckFrom k h h_end steps) :
    (h + steps.length) % k = h_end % k := by
  have hbal := validKDyckFrom_height_balance hk steps hval
  rw [← hbal, Nat.add_mul_mod_self_left]

/-- Every unscaled $k$-Dyck path (`2 ≤ k`) of length `L` and height `H` satisfies
`L % k = H % k`. -/
theorem unscaledKDyckPath_length_mod_eq {k L H : ℕ} (hk : 2 ≤ k) (P : UnscaledKDyckPath k L H) :
    L % k = H % k := by
  have hmod := validKDyckFrom_mod_eq hk P.valid
  simpa only [zero_add, P.length_steps] using hmod

private def toZeroColoredStep (k : ℕ) : Bool → ColoredStep (k - 1)
  | true => .up
  | false => .down ⟨k - 1, by omega⟩ 0

private def ofZeroColoredStep {k : ℕ} : ColoredStep (k - 1) → Bool
  | .up => true
  | .down _ _ => false

private theorem of_toZeroColoredStep (k : ℕ) (b : Bool) :
    ofZeroColoredStep (toZeroColoredStep k b) = b := by
  cases b <;> rfl

private theorem valid_map_toZeroColoredStep_iff {k : ℕ} (hk : 2 ≤ k) :
    ∀ (y H : ℕ) (steps : List Bool),
      validColoredMotzkinFrom (ℓ := k - 1) 0 0 y H (steps.map (toZeroColoredStep k)) ↔
        validKDyckFrom k y H steps
  | y, H, [] => by simp
  | y, H, true :: rest => by
    simp only [List.map_cons, toZeroColoredStep, validColoredMotzkinFrom_cons_up,
      validKDyckFrom_cons_true]
    exact valid_map_toZeroColoredStep_iff hk (y + 1) H rest
  | y, H, false :: rest => by
    have hnum : (MotzkinStep.down (⟨k - 1, by omega⟩ : Fin ((k - 1) + 1))).numColors
        (0 : Fin (k - 1) → ℕ) (0 : Fin (k - 1) → ℕ) (y - (k - 1)) = 1 := by
      rw [MotzkinStep.numColors_down_def]
      simp
    simp only [List.map_cons, toZeroColoredStep, validColoredMotzkinFrom_cons_down,
      validKDyckFrom_cons_false, hnum, Nat.zero_lt_one, true_and]
    exact and_congr_right fun _ ↦ valid_map_toZeroColoredStep_iff hk (y - (k - 1)) H rest

private theorem map_ofZeroColoredStep_valid {k : ℕ} (hk : 2 ≤ k) :
    ∀ (y H : ℕ) (cs : List (ColoredStep (k - 1))),
      validColoredMotzkinFrom 0 0 y H cs →
        validKDyckFrom k y H (cs.map ofZeroColoredStep) ∧
          (cs.map ofZeroColoredStep).map (toZeroColoredStep k) = cs
  | _, _, [], h => ⟨h, rfl⟩
  | y, H, .up :: rest, h => by
    simp only [validColoredMotzkinFrom_cons_up] at h
    obtain ⟨hv, hm⟩ := map_ofZeroColoredStep_valid hk (y + 1) H rest h
    exact ⟨hv, by simp [ofZeroColoredStep, toZeroColoredStep, hm]⟩
  | y, H, .down i c :: rest, h => by
    simp only [validColoredMotzkinFrom_cons_down] at h
    rcases h with ⟨hiy, hcol, hrest⟩
    have hi_eq : i.val = k - 1 := by
      by_contra hne
      have hlt : i.val < k - 1 := by omega
      rw [MotzkinStep.numColors_down_of_lt _ _ hlt] at hcol
      split_ifs at hcol <;> simp at hcol
    have hc0 : c = 0 := by
      have hge : ¬ i.val < k - 1 := by omega
      rw [MotzkinStep.numColors_down_of_ge _ _ hge] at hcol
      omega
    have hi_fin : i = ⟨k - 1, by omega⟩ := Fin.ext hi_eq
    rw [hi_eq] at hiy hrest
    rw [hi_fin, hc0]
    obtain ⟨hv, hm⟩ := map_ofZeroColoredStep_valid hk (y - (k - 1)) H rest hrest
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, ofZeroColoredStep, validKDyckFrom_cons_false]
      exact ⟨hiy, hv⟩
    · simp [ofZeroColoredStep, toZeroColoredStep, hm]

/-- Explicit bijection between unscaled $k$-Dyck paths of length `L` and height `H` (`2 ≤ k`) and
order-$(k - 1)$ $(\vec{0}, \vec{0})$-colored Motzkin paths of length `L` and height `H`. -/
def unscaledKDyckEquivZeroColoredMotzkin (k L H : ℕ) (hk : 2 ≤ k) :
    UnscaledKDyckPath k L H ≃ ColoredMotzkinPath (k - 1) 0 0 L H where
  toFun P :=
    { steps := P.steps.map (toZeroColoredStep k)
      length_steps := by rw [List.length_map, P.length_steps]
      valid := (valid_map_toZeroColoredStep_iff hk 0 H P.steps).mpr P.valid }
  invFun Q :=
    have hv := map_ofZeroColoredStep_valid hk 0 H Q.steps Q.valid
    { steps := Q.steps.map ofZeroColoredStep
      length_steps := by rw [List.length_map, Q.length_steps]
      valid := hv.1 }
  left_inv P := by
    ext1
    simp [List.map_map, Function.comp_def, of_toZeroColoredStep]
  right_inv Q := by
    ext1
    exact (map_ofZeroColoredStep_valid hk 0 H Q.steps Q.valid).2

/-- Cardinality agreement between unscaled $k$-Dyck paths and $(\vec{0}, \vec{0})$-colored
order-$(k - 1)$ Motzkin paths for `2 ≤ k`. -/
theorem unscaledKDyckCount_eq_zeroColoredMotzkinCount (k L H : ℕ) (hk : 2 ≤ k) :
    unscaledKDyckCount k L H = coloredMotzkinCount (k - 1) 0 0 L H := by
  rw [unscaledKDyckCount_def, coloredMotzkinCount_def]
  exact Fintype.card_congr (unscaledKDyckEquivZeroColoredMotzkin k L H hk)

/-- Unscaled $k$-Dyck paths of length `k * n` and height `k * m` coincide with depth-`0`
generalized $k$-Dyck paths of semilength `n` and semiheight `m`. -/
def unscaledKDyckEquivGeneralized (k n m : ℕ) :
    UnscaledKDyckPath k (k * n) (k * m) ≃ KGeneralizedDyckPath k 0 n m where
  toFun P := ⟨P.steps, P.length_steps, by simpa only [add_zero] using P.valid⟩
  invFun Q := ⟨Q.steps, Q.length_steps, by simpa only [add_zero] using Q.valid⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem two_dyck_strip_spec :
    ∀ (steps : List Bool) (n : ℕ),
      steps.length = 2 * (n + 1) →
      validKDyckFrom 2 0 0 steps →
        ∃ mid : List Bool,
          steps = true :: (mid ++ [false]) ∧ mid.length = 2 * n ∧ validKDyckFrom 2 1 1 mid
  | [], _, hlen, _ => by simp at hlen
  | false :: _, _, _, hval => by
    simp only [validKDyckFrom_cons_false] at hval
    omega
  | true :: rest, n, hlen, hval => by
    simp only [validKDyckFrom_cons_true] at hval
    rcases List.eq_nil_or_concat rest with rfl | ⟨mid, b, hrest⟩
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
    · rw [List.concat_eq_append] at hrest
      subst hrest
      rw [validKDyckFrom_append_iff] at hval
      rcases hval with ⟨hmid, hb⟩
      cases b with
      | true =>
        simp only [validKDyckFrom_cons_true, validKDyckFrom_nil] at hb
        omega
      | false =>
        simp only [validKDyckFrom_cons_false, validKDyckFrom_nil, zero_add] at hb
        have hend : kDyckEndHeight 2 1 mid = 1 := by omega
        simp only [zero_add] at hmid
        rw [hend] at hmid
        refine ⟨mid, rfl, ?_, hmid⟩
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen
        omega

/-- Deleting the mandatory initial `U` step and final `D_1` step gives an explicit bijection
$\mathcal{D}_{n+1,0}^2 \simeq \mathcal{D}_{n,0}^{2,1}$. -/
def kDyckTwoSuccEquivDepthOne (n : ℕ) :
    KGeneralizedDyckPath 2 0 (n + 1) 0 ≃ KGeneralizedDyckPath 2 1 n 0 where
  toFun P :=
    { steps := P.steps.tail.dropLast
      length_steps := by
        obtain ⟨mid, hst, hlen, _⟩ := two_dyck_strip_spec P.steps n P.length_steps P.valid
        rw [hst, List.tail_cons, List.dropLast_concat, hlen]
      valid := by
        obtain ⟨mid, hst, _, hval⟩ := two_dyck_strip_spec P.steps n P.length_steps P.valid
        rw [hst, List.tail_cons, List.dropLast_concat]
        simpa only [mul_zero, zero_add] using hval }
  invFun Q :=
    { steps := true :: (Q.steps ++ [false])
      length_steps := by
        simp only [List.length_cons, List.length_append, List.length_nil, Q.length_steps]
        ring
      valid := by
        have hq : validKDyckFrom 2 1 1 Q.steps := by
          simpa only [mul_zero, zero_add] using Q.valid
        simp only [mul_zero, add_zero, validKDyckFrom_cons_true, zero_add]
        rw [validKDyckFrom_append_iff, kDyckEndHeight_eq_of_valid 2 Q.steps hq]
        exact ⟨hq, by simp⟩ }
  left_inv P := by
    ext1
    obtain ⟨mid, hst, _, _⟩ := two_dyck_strip_spec P.steps n P.length_steps P.valid
    simp [hst]
  right_inv Q := by
    ext1
    simp

/-- Enumeration identity $D_{n+1, 0}^{2, 0} = D_{n, 0}^{2, 1}$ for all `n : ℕ`. -/
theorem kDyckCount_two_succ_eq_depth_one (n : ℕ) :
    kDyckCount 2 0 (n + 1) 0 = kDyckCount 2 1 n 0 := by
  rw [kDyckCount_def, Fintype.card_congr (kDyckTwoSuccEquivDepthOne n), kDyckCount_def]

/-! ### Prodinger's Closed Formula and $k$-Catalan Numbers -/

private theorem coeff_one_add_X_pow_int (N j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.X : PowerSeries ℤ) ^ N) = (Nat.choose N j : ℤ) := by
  have hpoly : (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) : PowerSeries ℤ) =
      (1 + PowerSeries.X : PowerSeries ℤ) ^ N := by
    simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ),
    Polynomial.coeff_X_add_one_pow]

/-- Raney's general power coefficient identity for the $k$-Fuss–Catalan series:
$(k n + p) [t^n] C_k(t)^p = p \binom{k n + p}{n}$ for all `k p n : ℕ`. -/
theorem coeff_raneyCatalanSeries_pow (k p n : ℕ) :
    (k * n + p) * PowerSeries.coeff n (PowerSeries.raneyCatalanSeries k ^ p) =
      p * Nat.choose (k * n + p) n := by
  cases p with
  | zero =>
    cases n with
    | zero => simp
    | succ m => simp [PowerSeries.coeff_one]
  | succ a =>
    cases n with
    | zero =>
      simp only [mul_zero, zero_add, Nat.choose_zero_right, mul_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        PowerSeries.constantCoeff_raneyCatalanSeries, one_pow, mul_one]
    | succ m =>
      let φ : PowerSeries ℤ := (1 + PowerSeries.X) ^ k
      have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
      let T : PowerSeries ℤ := PowerSeries.lagrangeSeries φ hφ
      have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
      have hT_eq : T = PowerSeries.X * φ.subst T :=
        PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ
      have hφ_subst : φ.subst T = (1 + T) ^ k := by
        rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs]
      have hG_eq : 1 + T = 1 + PowerSeries.X * (1 + T) ^ k := by
        rw [← hφ_subst, ← hT_eq]
      have hG_cast : (PowerSeries.raneyCatalanSeries k).map (Nat.castRingHom ℤ) = 1 + T :=
        ((PowerSeries.eq_map_raneyCatalanSeries_iff k).mpr hG_eq).symm
      let g : PowerSeries ℤ := (1 + PowerSeries.X) ^ (a + 1)
      have hg_subst : g.subst T = (1 + T) ^ (a + 1) := by
        rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs]
      have hderiv : PowerSeries.derivative g =
          (((a + 1 : ℕ) : PowerSeries ℤ)) * (1 + PowerSeries.X) ^ a := by
        dsimp only [g]
        rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, map_add, PowerSeries.derivative_one,
          PowerSeries.derivative_X, zero_add, mul_one]
      have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ g hφ m
      change (m + 1) • PowerSeries.coeff (m + 1) (g.subst T) =
          PowerSeries.coeff m (PowerSeries.derivative g * φ ^ (m + 1)) at hlag
      rw [hg_subst, ← hG_cast, ← map_pow, PowerSeries.coeff_map, Nat.coe_castRingHom,
        nsmul_eq_mul, hderiv, mul_assoc, ← pow_mul, ← pow_add,
        show a + k * (m + 1) = k * (m + 1) + a by omega,
        ← nsmul_eq_mul ((a + 1 : ℕ)) ((1 + PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1) + a)),
        map_nsmul, nsmul_eq_mul, coeff_one_add_X_pow_int] at hlag
      have hcho : (k * (m + 1) + a + 1) * Nat.choose (k * (m + 1) + a) m =
          (m + 1) * Nat.choose (k * (m + 1) + a + 1) (m + 1) :=
        (Nat.add_one_mul_choose_eq (k * (m + 1) + a) m).trans (mul_comm _ _)
      have hchoZ := congrArg (Nat.cast (R := ℤ)) hcho
      rw [Nat.cast_mul, Nat.cast_mul] at hchoZ
      let c : ℕ := PowerSeries.coeff (m + 1) (PowerSeries.raneyCatalanSeries k ^ (a + 1))
      have hnatZ :
          ((m + 1 : ℕ) : ℤ) * (((k * (m + 1) + (a + 1) : ℕ) : ℤ) * (c : ℤ)) =
            ((m + 1 : ℕ) : ℤ) *
              (((a + 1 : ℕ) : ℤ) * (Nat.choose (k * (m + 1) + (a + 1)) (m + 1) : ℤ)) := by
        calc
          ((m + 1 : ℕ) : ℤ) * (((k * (m + 1) + (a + 1) : ℕ) : ℤ) * (c : ℤ))
              = ((k * (m + 1) + (a + 1) : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) * (c : ℤ)) := by ring
          _ = ((k * (m + 1) + a + 1 : ℕ) : ℤ) *
                (((a + 1 : ℕ) : ℤ) * (Nat.choose (k * (m + 1) + a) m : ℤ)) := by
                rw [hlag, Nat.add_assoc]
          _ = ((a + 1 : ℕ) : ℤ) *
                (((k * (m + 1) + a + 1 : ℕ) : ℤ) * (Nat.choose (k * (m + 1) + a) m : ℤ)) := by
                ring
          _ = ((a + 1 : ℕ) : ℤ) *
                (((m + 1 : ℕ) : ℤ) * (Nat.choose (k * (m + 1) + a + 1) (m + 1) : ℤ)) := by
                rw [hchoZ]
          _ = ((m + 1 : ℕ) : ℤ) *
                (((a + 1 : ℕ) : ℤ) * (Nat.choose (k * (m + 1) + (a + 1)) (m + 1) : ℤ)) := by
                rw [Nat.add_assoc]; ring
      have hmulZ := mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℤ) ≠ 0) hnatZ
      exact Nat.cast_injective (R := ℤ) (by
        simpa only [Nat.cast_mul, Nat.add_assoc] using hmulZ)

/-- Equality between $D_{n,0}^{k,a}$ and `[t^n] C_k(t)^{a+1}` for `2 ≤ k` and `a ≤ k - 1`. -/
theorem kDyckCount_zero_semiheight_eq_coeff_raneyCatalanSeries_pow {k a : ℕ}
    (hk : 2 ≤ k) (ha : a ≤ k - 1) (n : ℕ) :
    kDyckCount k a n 0 = PowerSeries.coeff n (PowerSeries.raneyCatalanSeries k ^ (a + 1)) := by
  have hR := kDyck_riordan_d_and_h ℤ hk ha
  obtain ⟨hent, hDd, _⟩ := hR
  have h0 := hent n 0
  rw [RiordanArray.entry_zero_col, hDd, ← map_pow, PowerSeries.coeff_map,
    Nat.coe_castRingHom] at h0
  exact Nat.cast_injective h0

/-- **Prodinger's closed formula**: for `2 ≤ k`, `a ≤ k - 1`, and all `n : ℕ`,
$$(k n + a + 1) D_{n,0}^{k,a} = (a + 1) \binom{k n + a + 1}{n}.$$ -/
theorem kDyckCount_zero_semiheight_formula {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) (n : ℕ) :
    (k * n + a + 1) * kDyckCount k a n 0 = (a + 1) * Nat.choose (k * n + a + 1) n := by
  rw [kDyckCount_zero_semiheight_eq_coeff_raneyCatalanSeries_pow hk ha n]
  simpa only [Nat.add_assoc] using coeff_raneyCatalanSeries_pow k (a + 1) n

/-- Division form of Prodinger's closed formula:
$D_{n,0}^{k,a} = \frac{a + 1}{k n + a + 1} \binom{k n + a + 1}{n}$ for `2 ≤ k` and `a ≤ k - 1`. -/
theorem kDyckCount_zero_semiheight_eq_div {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k - 1) (n : ℕ) :
    kDyckCount k a n 0 = (a + 1) * Nat.choose (k * n + a + 1) n / (k * n + a + 1) := by
  have hpos : 0 < k * n + a + 1 := Nat.succ_pos _
  rw [← kDyckCount_zero_semiheight_formula hk ha n, mul_comm, Nat.mul_div_cancel _ hpos]

/-- Depth-`0` specialization: $D_{n,0}^{k,0} = C_n^k = \frac{1}{k n + 1}\binom{k n + 1}{n}$ for
all `2 ≤ k` and `n : ℕ`. -/
theorem kDyckCount_zero_zero_eq_raneyCatalan {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    kDyckCount k 0 n 0 = Nat.raneyCatalan k n := by
  rw [kDyckCount_zero_semiheight_eq_div hk (Nat.zero_le _) n, Nat.raneyCatalan_def]
  simp

/-! ### Classical Order-$1$, Motzkin Bridges, Catalan Transform, and Callan Specializations -/

private def latticeStepToOrderOne : Combinatorics.MotzkinStep → MotzkinStep 1
  | .up => .up
  | .level => .down 0
  | .down => .down 1

private def toLatticePath :
    ∀ {p y m : ℕ} (l : List (MotzkinStep 1)),
      l.length = p → validOrderMotzkinFrom y m l → Combinatorics.MotzkinPath p y m
  | 0, y, m, [], _, hv => by
    simp only [validOrderMotzkinFrom_nil] at hv
    subst hv
    exact .nil y
  | 0, _, _, _ :: _, hl, _ => by simp at hl
  | _ + 1, _, _, [], hl, _ => by simp at hl
  | _ + 1, y, m, .up :: rest, hl, hv =>
    .cons .up rfl (toLatticePath rest (by simpa using hl) hv)
  | _ + 1, y, m, .down i :: rest, hl, hv =>
    if hi0 : i.val = 0 then
      have hval : validOrderMotzkinFrom y m rest := by
        simpa only [hi0, Nat.sub_zero] using hv.2
      .cons .level rfl (toLatticePath rest (by simpa using hl) hval)
    else
      have hi1 : i.val = 1 := by have := i.isLt; omega
      have hy : Combinatorics.MotzkinStep.down.nextHeight? y = some (y - 1) := by
        rw [Combinatorics.MotzkinStep.nextHeight?_down, ite_eq_right (by have := hv.1; omega)]
      have hval : validOrderMotzkinFrom (y - 1) m rest := by
        simpa only [hi1] using hv.2
      .cons .down hy (toLatticePath rest (by simpa using hl) hval)

private def ofLatticePathList :
    ∀ {p y m : ℕ}, Combinatorics.MotzkinPath p y m → List (MotzkinStep 1)
  | _, _, _, .nil _ => []
  | _, _, _, .cons s _ tail => latticeStepToOrderOne s :: ofLatticePathList tail

private theorem length_ofLatticePathList :
    ∀ {p y m : ℕ} (ω : Combinatorics.MotzkinPath p y m), (ofLatticePathList ω).length = p
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ _ tail => by simp [ofLatticePathList, length_ofLatticePathList tail]

private theorem valid_ofLatticePathList :
    ∀ {p y m : ℕ} (ω : Combinatorics.MotzkinPath p y m),
      validOrderMotzkinFrom y m (ofLatticePathList ω)
  | _, _, _, .nil _ => rfl
  | _, j, _, .cons s hs tail => by
    have htail := valid_ofLatticePathList tail
    cases s with
    | up =>
      obtain rfl : j + 1 = _ := Option.some.inj hs
      exact htail
    | level =>
      obtain rfl : j = _ := Option.some.inj hs
      exact ⟨Nat.zero_le j, by simpa using htail⟩
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = _ := Option.some.inj hs
        exact ⟨Nat.succ_pos j', by simpa using htail⟩

private theorem ofLatticePathList_toLatticePath :
    ∀ (l : List (MotzkinStep 1)) {p y m : ℕ} (hl : l.length = p)
      (hv : validOrderMotzkinFrom y m l),
      ofLatticePathList (toLatticePath l hl hv) = l
  | [], p, y, m, hl, hv => by
    cases p with
    | zero =>
      have hvm : y = m := hv
      subst hvm
      rfl
    | succ _ => simp at hl
  | s :: rest, p, y, m, hl, hv => by
    cases p with
    | zero => simp at hl
    | succ p' =>
      cases s with
      | up =>
        simp only [toLatticePath, ofLatticePathList, latticeStepToOrderOne]
        congr 1
        exact ofLatticePathList_toLatticePath rest (by simpa using hl) hv
      | down i =>
        simp only [toLatticePath]
        split_ifs with hi0
        · simp only [ofLatticePathList, latticeStepToOrderOne]
          congr 1
          · exact congrArg MotzkinStep.down (Fin.ext hi0).symm
          · exact ofLatticePathList_toLatticePath rest (by simpa using hl) _
        · have hi1 : i.val = 1 := by have := i.isLt; omega
          simp only [ofLatticePathList, latticeStepToOrderOne]
          congr 1
          · exact congrArg MotzkinStep.down (Fin.ext hi1).symm
          · exact ofLatticePathList_toLatticePath rest (by simpa using hl) _

private theorem toLatticePath_ofLatticePathList :
    ∀ {p y m : ℕ} (ω : Combinatorics.MotzkinPath p y m),
      toLatticePath (ofLatticePathList ω) (length_ofLatticePathList ω)
        (valid_ofLatticePathList ω) = ω
  | _, _, _, .nil _ => rfl
  | _ + 1, j, _, .cons s hs tail => by
    have ih := toLatticePath_ofLatticePathList tail
    cases s with
    | up =>
      obtain rfl : j + 1 = _ := Option.some.inj hs
      simp only [ofLatticePathList, latticeStepToOrderOne, toLatticePath, ih]
    | level =>
      obtain rfl : j = _ := Option.some.inj hs
      simp only [ofLatticePathList, latticeStepToOrderOne, toLatticePath]
      split_ifs with h0
      · simp only [ih]
      · simp at h0
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = _ := Option.some.inj hs
        simp only [ofLatticePathList, latticeStepToOrderOne, toLatticePath]
        split_ifs with h0
        · simp at h0
        · simp only [ih]

/-- Canonical equivalence between order-$1$ uncolored Motzkin paths (`OrderMotzkinPath 1 n m`)
and `Combinatorics.MotzkinPath n 0 m` (`PaperLib.Combinatorics.LatticePath.Motzkin`). -/
def orderMotzkinOneEquivLatticePath (n m : ℕ) :
    OrderMotzkinPath 1 n m ≃ Combinatorics.MotzkinPath n 0 m where
  toFun P := toLatticePath P.steps P.length_steps P.valid
  invFun ω :=
    { steps := ofLatticePathList ω
      length_steps := length_ofLatticePathList ω
      valid := valid_ofLatticePathList ω }
  left_inv P := by
    ext1
    exact ofLatticePathList_toLatticePath P.steps P.length_steps P.valid
  right_inv ω := toLatticePath_ofLatticePathList ω

/-- Enumeration agreement between `orderMotzkinCount 1 n m` and
`Combinatorics.MotzkinPath n 0 m`. -/
theorem orderMotzkinCount_one_eq_card_motzkinPath (n m : ℕ) :
    orderMotzkinCount 1 n m = Fintype.card (Combinatorics.MotzkinPath n 0 m) := by
  rw [orderMotzkinCount_def]
  exact Fintype.card_congr (orderMotzkinOneEquivLatticePath n m)

/-- Uncolored order-$1$ Motzkin paths are in bijection with `(1, 1)`-colored order-$1$ Motzkin
paths. -/
def orderMotzkinEquivClassicalOne (n m : ℕ) :
    OrderMotzkinPath 1 n m ≃ ColoredMotzkinPath 1 (fun _ ↦ 1) (fun _ ↦ 1) n m :=
  orderMotzkinEquivOneColored 1 n m

/-- Cardinality agreement $M_{n,m}^1 = M_{n,m}(1, 1)$ between order-$1$ uncolored Motzkin paths
and classical `(1, 1)`-colored Motzkin paths. -/
theorem orderMotzkinCount_one_eq_classical (n m : ℕ) :
    orderMotzkinCount 1 n m = classicalColoredMotzkinCount 1 1 n m := by
  rw [orderMotzkinCount_def, classicalColoredMotzkinCount_def, coloredMotzkinCount_def]
  exact Fintype.card_congr (orderMotzkinEquivClassicalOne n m)

/-- Enumeration agreement between `classicalColoredMotzkinCount 1 1 n m` and the canonical lattice
path count `Fintype.card (Combinatorics.MotzkinPath n 0 m)`. -/
theorem classicalColoredMotzkinCount_one_one_eq_card_motzkinPath (n m : ℕ) :
    classicalColoredMotzkinCount 1 1 n m = Fintype.card (Combinatorics.MotzkinPath n 0 m) :=
  (orderMotzkinCount_one_eq_classical n m).symm.trans
    (orderMotzkinCount_one_eq_card_motzkinPath n m)

/-- Constant unit-weight `Combinatorics.motzkinWeightSum` equals path cardinality. -/
theorem card_motzkinPath_eq_motzkinWeightSum (n m : ℕ) :
    Fintype.card (Combinatorics.MotzkinPath n 0 m) =
      Combinatorics.motzkinWeightSum (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) n 0 m := by
  have hw : ∀ ω : Combinatorics.MotzkinPath n 0 m,
      ω.weight (fun _ ↦ (1 : ℕ)) (fun _ ↦ 1) = 1 := fun ω ↦ by
    rw [Combinatorics.MotzkinPath.weight_eq_prod]
    exact Finset.prod_eq_one fun t _ ↦ by cases ω.step t <;> rfl
  simp [Combinatorics.motzkinWeightSum_def, hw]

/-- Canonical bridge $M_{n,0}(1, 1) = \mathrm{Nat.motzkin}(n)$ identifying classical
`(1, 1)`-colored height-$0$ Motzkin counts with `Nat.motzkin`
(`PaperLib.Combinatorics.Enumerative.Motzkin`). -/
theorem classicalColoredMotzkinCount_one_one_eq_motzkin (n : ℕ) :
    classicalColoredMotzkinCount 1 1 n 0 = Nat.motzkin n := by
  refine Nat.eq_motzkin_of_rec
    (f := fun k ↦ classicalColoredMotzkinCount 1 1 k 0) ?_ ?_ (fun m ↦ ?_) n
  · simp [classicalColoredMotzkinCount_def]
  · rw [classicalColoredMotzkinCount_succ]
    simp [classicalColoredMotzkinCount_def]
  · rw [classicalColoredMotzkinCount_succ]
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, one_mul]
    congr 1
    rw [classicalColoredMotzkinCount_def, coloredMotzkinCount_succ_conv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [classicalColoredMotzkinCount_def]

/-- Order-$1$ uncolored height-$0$ Motzkin count equals `Nat.motzkin n`. -/
theorem orderMotzkinCount_one_eq_motzkin (n : ℕ) :
    orderMotzkinCount 1 n 0 = Nat.motzkin n :=
  (orderMotzkinCount_one_eq_classical n 0).trans (classicalColoredMotzkinCount_one_one_eq_motzkin n)

/-- Generating-series bridge $M_0^1((1), (1), t) = \mathrm{PowerSeries.motzkinSeries}\ R$ over
any semiring `R`. -/
theorem coloredMotzkinSeries_one_one_eq_motzkinSeries (R : Type*) [Semiring R] :
    coloredMotzkinSeries R 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 = PowerSeries.motzkinSeries R := by
  ext n
  rw [coeff_coloredMotzkinSeries, PowerSeries.coeff_motzkinSeries,
    ← classicalColoredMotzkinCount_def, classicalColoredMotzkinCount_one_one_eq_motzkin]

/-- The binomial transform of the Motzkin numbers $M_{i,0}(1, 1)$ is the shifted Catalan number
$C_{n+1} = \mathrm{catalan}(n + 1)$. -/
theorem sum_choose_mul_motzkin_eq_catalan_succ (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i * classicalColoredMotzkinCount 1 1 i 0 =
      catalan (n + 1) := by
  let α1 : Fin 1 → ℕ := fun _ ↦ 1
  let α2 : Fin 1 → ℕ := fun _ ↦ 2
  have hshift : shiftAlpha0 1 α1 = α2 := by
    ext i; fin_cases i; rfl
  have hka : kDyckAlpha 2 1 = α2 := by
    ext i; fin_cases i; simp [α2]
  have hkb : kDyckBeta 2 = α2 := by
    ext i; fin_cases i; simp [α2]
  calc
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i * classicalColoredMotzkinCount 1 1 i 0
        = ∑ i ∈ Finset.range (n + 1), Nat.choose n i * coloredMotzkinCount 1 α1 α1 i 0 := by
          simp only [classicalColoredMotzkinCount_def]; rfl
    _ = coloredMotzkinCount 1 α2 α2 n 0 := by
          rw [sum_choose_mul_coloredMotzkinCount (by decide : 1 ≤ 1) α1 α1 n 0, hshift]
    _ = kDyckCount 2 1 n 0 := by
          rw [kDyckCount_eq_coloredMotzkinCount (by decide : 2 ≤ 2) (by decide : 1 ≤ 2 - 1) n 0,
            hka, hkb]
    _ = kDyckCount 2 0 (n + 1) 0 := (kDyckCount_two_succ_eq_depth_one n).symm
    _ = Nat.raneyCatalan 2 (n + 1) :=
          kDyckCount_zero_zero_eq_raneyCatalan (by decide : 2 ≤ 2) (n + 1)
    _ = catalan (n + 1) := Nat.raneyCatalan_two (n + 1)

/-- Canonical `Nat.motzkin` form of the Catalan binomial transform:
$\sum_{i=0}^n \binom{n}{i} M_i = C_{n+1}$. -/
theorem sum_choose_mul_natMotzkin_eq_catalan_succ (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i * Nat.motzkin i = catalan (n + 1) := by
  simpa only [classicalColoredMotzkinCount_one_one_eq_motzkin] using
    sum_choose_mul_motzkin_eq_catalan_succ n

/-- Callan's first $k = 2$ identity: $2$-Dyck paths returning to height $0$ with all peaks at
even height are enumerated by the Riordan numbers $M_{n,0}(0, 1)$. -/
theorem peakParityKDyckCount_two_zero_zero (n : ℕ) :
    peakParityKDyckCount 2 0 0 n 0 = classicalColoredMotzkinCount 0 1 n 0 := by
  simpa [classicalColoredMotzkinCount_def] using
    peakParityKDyckCount_zero_zero 2 n 0 (by decide)

/-- Callan's second $k = 2$ identity: $2$-Dyck paths of semilength `n ≥ 1` returning to height
$0$ with all peaks at odd height are enumerated by the shifted Motzkin numbers
$M_{n-1,0}(1, 1)$. -/
theorem peakParityKDyckCount_two_zero_one {n : ℕ} (hn : 1 ≤ n) :
    peakParityKDyckCount 2 0 1 n 0 = classicalColoredMotzkinCount 1 1 (n - 1) 0 := by
  simpa [classicalColoredMotzkinCount_def] using
    peakParityKDyckCount_top_zero 2 n (by decide) hn

/-- Canonical `Nat.motzkin` form of Callan's second identity:
$\lvert \mathcal{D}_{n,0}^{2,0}(1) \rvert = M_{n-1}$. -/
theorem peakParityKDyckCount_two_zero_one_eq_motzkin {n : ℕ} (hn : 1 ≤ n) :
    peakParityKDyckCount 2 0 1 n 0 = Nat.motzkin (n - 1) :=
  (peakParityKDyckCount_two_zero_one hn).trans
    (classicalColoredMotzkinCount_one_one_eq_motzkin (n - 1))

/-! ### Complete $k$-ary Trees on `OrderedTree Unit` and Line-1007 Erratum -/

/-- An unlabeled rooted ordered tree `t : OrderedTree Unit` is a **complete $k$-ary tree** if every
vertex has either `0` children or `k` children. -/
@[expose] def isCompleteKaryTree (k : ℕ) : OrderedTree Unit → Prop
  | .node _ children =>
    (children.length = 0 ∨ children.length = k) ∧ ∀ c ∈ children, isCompleteKaryTree k c

/-- An `OrderedTree Unit` is complete $k$-ary if and only if it is `(k, {0})`-restricted. -/
theorem isCompleteKaryTree_iff_isRestrictedKaryTree (k : ℕ) :
    ∀ t : OrderedTree Unit, isCompleteKaryTree k t ↔ isRestrictedKaryTree k {0} t
  | .node _ cs => by
    unfold isCompleteKaryTree isRestrictedKaryTree
    constructor
    · rintro ⟨hdeg, hch⟩
      refine ⟨?_, fun c hc ↦ (isCompleteKaryTree_iff_isRestrictedKaryTree k c).mp (hch c hc)⟩
      rcases hdeg with h0 | hk
      · exact Or.inr (Finset.mem_singleton.mpr h0)
      · exact Or.inl hk
    · rintro ⟨hdeg, hch⟩
      refine ⟨?_, fun c hc ↦ (isCompleteKaryTree_iff_isRestrictedKaryTree k c).mpr (hch c hc)⟩
      rcases hdeg with hk | hmem
      · exact Or.inr hk
      · exact Or.inl (Finset.mem_singleton.mp hmem)

/-- Every complete $k$-ary tree on `OrderedTree Unit` has edge count divisible by `k`. -/
theorem dvd_treeEdgeCount_of_isCompleteKaryTree {k : ℕ} :
    ∀ {t : OrderedTree Unit}, isCompleteKaryTree k t → k ∣ treeEdgeCount t
  | .node _ cs, h => by
    unfold isCompleteKaryTree at h
    rcases h with ⟨hdeg, hch⟩
    rcases hdeg with h0 | hlen
    · rw [List.length_eq_zero_iff.mp h0, treeEdgeCount_node_nil]
      exact dvd_zero k
    · have hsum : k ∣ (cs.map treeEdgeCount).sum := dvd_sum_of_mem cs hch
      have hedge : treeEdgeCount (OrderedTree.node () cs) =
          cs.length + (cs.map treeEdgeCount).sum := by
        clear hlen hch hsum
        induction cs with
        | nil => simp
        | cons c cs' ih =>
          simp only [treeEdgeCount_node_cons, List.length_cons, List.map_cons, List.sum_cons]
            at ih ⊢
          omega
      rw [treeEdgeCount_node_unit, hedge, hlen]
      exact dvd_add dvd_rfl hsum
where
  dvd_sum_of_mem : ∀ (l : List (OrderedTree Unit)), (∀ c ∈ l, isCompleteKaryTree k c) →
      k ∣ (l.map treeEdgeCount).sum
    | [], _ => by simp
    | c :: cs, hc => by
      simp only [List.map_cons, List.sum_cons]
      exact dvd_add
        (dvd_treeEdgeCount_of_isCompleteKaryTree (hc c List.mem_cons_self))
        (dvd_sum_of_mem cs fun d hd ↦ hc d (List.mem_cons_of_mem c hd))

/-- Enumeration of $2$-ary trees with `n` edges by the classical Motzkin numbers:
$\lvert \mathcal{T}_n^2 \rvert = M_{n,0}(1, 1)$. -/
theorem karyTreeCount_two_eq_motzkin (n : ℕ) :
    karyTreeCount 2 n = classicalColoredMotzkinCount 1 1 n 0 := by
  simpa [classicalColoredMotzkinCount_def] using
    karyTreeCount_eq_coloredMotzkinCount 2 n (by decide)

/-- Canonical `Nat.motzkin` enumeration of $2$-ary trees:
$\lvert \mathcal{T}_n^2 \rvert = M_n$. -/
theorem karyTreeCount_two_eq_natMotzkin (n : ℕ) :
    karyTreeCount 2 n = Nat.motzkin n :=
  (karyTreeCount_two_eq_motzkin n).trans (classicalColoredMotzkinCount_one_one_eq_motzkin n)

/-- Every complete $k$-ary tree (`RestrictedKaryTree k {0} m`) has edge count divisible by `k`;
hence the count vanishes when `¬ k ∣ m`. -/
theorem restrictedKaryTreeCount_zero_eq_zero_of_not_dvd {k m : ℕ} (hm : ¬ k ∣ m) :
    restrictedKaryTreeCount k {0} m = 0 := by
  rw [restrictedKaryTreeCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun T ↦ ?_⟩
  have hcomp := (isCompleteKaryTree_iff_isRestrictedKaryTree k T.1).mpr T.2.1
  have hdvd := dvd_treeEdgeCount_of_isCompleteKaryTree hcomp
  rw [T.2.2] at hdvd
  exact hm hdvd

/-- Sharp enumeration chain for complete $k$-ary trees with $kn$ edges (`2 ≤ k`):
$\lvert \mathcal{K}_{kn}^k \rvert = M_{kn, 0}^{k-1}(\vec{0}, \vec{0}) = D_{n,0}^{k,0} = C_n^k$. -/
theorem completeKaryTreeCount_eq_raneyCatalan {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    restrictedKaryTreeCount k {0} (k * n) = coloredMotzkinCount (k - 1) 0 0 (k * n) 0 ∧
      coloredMotzkinCount (k - 1) 0 0 (k * n) 0 = kDyckCount k 0 n 0 ∧
      kDyckCount k 0 n 0 = Nat.raneyCatalan k n := by
  have hS : ({0} : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, Finset.mem_range]
    omega
  have hα : treeRestrictedAlpha k {0} = 0 := by
    ext i
    simp [treeRestrictedAlpha_apply]
  have h1 : restrictedKaryTreeCount k {0} (k * n) =
      coloredMotzkinCount (k - 1) 0 0 (k * n) 0 := by
    rw [restrictedKaryTreeCount_eq_coloredMotzkinCount k {0} (k * n) hk hS
      (Finset.mem_singleton_self 0), hα]
  have h2 : coloredMotzkinCount (k - 1) 0 0 (k * n) 0 = kDyckCount k 0 n 0 := by
    have he := Fintype.card_congr (unscaledKDyckEquivGeneralized k n 0)
    rw [Nat.mul_zero] at he
    rw [← unscaledKDyckCount_eq_zeroColoredMotzkinCount k (k * n) 0 hk, unscaledKDyckCount_def,
      he, kDyckCount_def]
  exact ⟨h1, h2, kDyckCount_zero_zero_eq_raneyCatalan hk n⟩

/-- Counterexample at $k = 2, n = 1$ refuting the printed introductory equality
$C_n^k = M_{n,0}^k(\vec{0}, \vec{0})$ (`main.tex:1007`): complete binary trees with $2$ edges
have count $\lvert \mathcal{K}_2^2 \rvert = C_1^2 = 1$, whereas $M_{1,0}^2(\vec{0}, \vec{0}) = 0$
(and $M_{2,0}^2(\vec{0}, \vec{0}) = 0$ as well, since order-$2$ $(\vec{0}, \vec{0})$-paths return
to height $0$ only at multiples of $3$). -/
theorem erratum_complete_kary_tree_counterexample :
    restrictedKaryTreeCount 2 {0} (2 * 1) = 1 ∧
      Nat.raneyCatalan 2 1 = 1 ∧
      coloredMotzkinCount 2 0 0 1 0 = 0 ∧
      coloredMotzkinCount 2 0 0 (2 * 1) 0 = 0 := by
  have hcomp := completeKaryTreeCount_eq_raneyCatalan (k := 2) (by decide) 1
  have hran : Nat.raneyCatalan 2 1 = 1 := by
    rw [Nat.raneyCatalan_two, catalan_one]
  have hm1 : coloredMotzkinCount 2 0 0 1 0 = 0 := by
    rw [← unscaledKDyckCount_eq_zeroColoredMotzkinCount 3 1 0 (by decide),
      unscaledKDyckCount_def, Fintype.card_eq_zero_iff]
    refine ⟨fun P ↦ ?_⟩
    have hmod := unscaledKDyckPath_length_mod_eq (by decide : 2 ≤ 3) P
    simp at hmod
  have hm2 : coloredMotzkinCount 2 0 0 (2 * 1) 0 = 0 := by
    rw [← unscaledKDyckCount_eq_zeroColoredMotzkinCount 3 2 0 (by decide),
      unscaledKDyckCount_def, Fintype.card_eq_zero_iff]
    refine ⟨fun P ↦ ?_⟩
    have hmod := unscaledKDyckPath_length_mod_eq (by decide : 2 ≤ 3) P
    simp at hmod
  refine ⟨hcomp.1.trans (hcomp.2.1.trans (hcomp.2.2.trans hran)), hran, hm1, hm2⟩

/-! ### Non-Degenerate Domain Witnesses, Figures, and Triangle Entries -/

private theorem classical_succ_zero (a b n : ℕ) :
    classicalColoredMotzkinCount a b (n + 1) 0 =
      a * classicalColoredMotzkinCount a b n 0 + classicalColoredMotzkinCount a b n 1 := by
  rw [classicalColoredMotzkinCount_succ]; simp

private theorem classical_succ_succ (a b n m : ℕ) :
    classicalColoredMotzkinCount a b (n + 1) (m + 1) =
      classicalColoredMotzkinCount a b n m +
        b * classicalColoredMotzkinCount a b n (m + 1) +
        classicalColoredMotzkinCount a b n (m + 2) := by
  rw [classicalColoredMotzkinCount_succ]; simp

/-- Enumeration for Figure 1: $\lvert \mathcal{M}_{3,0}(1, 2) \rvert = M_{3,0}(1, 2) = 5$. -/
theorem fig1_coloredMotzkin_card : classicalColoredMotzkinCount 1 2 3 0 = 5 := by
  simp only [classical_succ_zero, classical_succ_succ]
  simp only [classicalColoredMotzkinCount_def, coloredMotzkinCount_zero_zero,
    coloredMotzkinCount_zero_succ]

/-- Non-degenerate witness in `ColoredMotzkinPath 1 (fun _ ↦ 1) (fun _ ↦ 2) 3 0`
(the path $U L_2 D$ from Figure 1). -/
def fig1WitnessPath : ColoredMotzkinPath 1 (fun _ ↦ 1) (fun _ ↦ 2) 3 0 where
  steps := [.up, .down 0 1, .down 1 0]
  length_steps := rfl
  valid := by decide

/-- Figure 2: closed polynomial formulas for the first four rows (`n = 0, 1, 2, 3`) of the
classical `(a, b)`-colored Motzkin triangle. -/
theorem fig2_motzkin_triangle_rows (a b : ℕ) :
    classicalColoredMotzkinCount a b 0 0 = 1 ∧
      classicalColoredMotzkinCount a b 1 0 = a ∧
      classicalColoredMotzkinCount a b 1 1 = 1 ∧
      classicalColoredMotzkinCount a b 2 0 = a ^ 2 + 1 ∧
      classicalColoredMotzkinCount a b 2 1 = a + b ∧
      classicalColoredMotzkinCount a b 2 2 = 1 ∧
      classicalColoredMotzkinCount a b 3 0 = a ^ 3 + 2 * a + b ∧
      classicalColoredMotzkinCount a b 3 1 = a ^ 2 + a * b + b ^ 2 + 2 ∧
      classicalColoredMotzkinCount a b 3 2 = a + 2 * b ∧
      classicalColoredMotzkinCount a b 3 3 = 1 := by
  simp only [classical_succ_zero, classical_succ_succ]
  simp only [classicalColoredMotzkinCount_def, coloredMotzkinCount_zero_zero,
    coloredMotzkinCount_zero_succ]
  repeat' constructor <;> first | trivial | ring

/-- Enumeration for Figure 3: $M_{3,0}^2((1, 2), (3, 3)) = 12$. -/
theorem fig3_order2_coloredMotzkin_card :
    coloredMotzkinCount 2 (fun i : Fin 2 ↦ if i.val = 0 then 1 else 2) (fun _ ↦ 3) 3 0 = 12 := by
  simp only [coloredMotzkinCount_succ_zero, coloredMotzkinCount_succ_succ,
    coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num

/-- Figure 4 (left): explicit $9$-step order-$2$ `(1, 1)`-colored Motzkin path of height `2`. -/
def fig4MotzkinWitness : ColoredMotzkinPath 2 (fun _ ↦ 1) (fun _ ↦ 1) 9 2 where
  steps := [.up, .down 0 0, .up, .down 2 0, .up, .up, .down 1 0, .up, .down 0 0]
  length_steps := rfl
  valid := by decide

/-- Figure 4 (right): explicit image path in `ColoredMotzkinPath 2 (shiftAlpha0 2 (fun _ ↦ 1))
(fun _ ↦ 1) 9 0`. -/
def fig4ImageWitness : ColoredMotzkinPath 2 (shiftAlpha0 2 (fun _ ↦ 1)) (fun _ ↦ 1) 9 0 where
  steps := [.up, .down 0 0, .up, .down 2 0, .down 0 1, .up, .down 1 0, .down 0 1, .down 0 0]
  length_steps := rfl
  valid := by decide

/-- Verification of Figure 4: `rowSumColorChangeEquiv` maps `fig4MotzkinWitness` to
`fig4ImageWitness`. -/
theorem fig4_rowSumColorChangeEquiv_spec :
    (rowSumColorChangeEquiv (Nat.le_succ 1) (fun _ ↦ 1) 9 ⟨2, fig4MotzkinWitness⟩).steps =
      fig4ImageWitness.steps := by
  have h1 : validColoredMotzkinFrom (ℓ := 2) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
      [.up, .down 0 0, .up, .down 2 0] := by decide
  have hq1 : validColoredMotzkinFrom (ℓ := 2) (fun _ ↦ 1) (fun _ ↦ 1) 0 1
      [.up, .down 1 0, .up, .down 0 0] := by decide
  have h2 : validColoredMotzkinFrom (ℓ := 2) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
      [.up, .down 1 0] := by decide
  have hq2 : validColoredMotzkinFrom (ℓ := 2) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
      [.down 0 0] := by decide
  let q1 : ColoredMotzkinPath 2 (fun _ ↦ 1) (fun _ ↦ 1) 4 1 :=
    ⟨[.up, .down 1 0, .up, .down 0 0], rfl, hq1⟩
  let q2 : ColoredMotzkinPath 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 0 := ⟨[.down 0 0], rfl, hq2⟩
  have hs1 :
      (rowSumColorChangeEquiv (Nat.le_succ 1) (fun _ ↦ 1) 9 ⟨2, fig4MotzkinWitness⟩).steps =
        [.up, .down 0 0, .up, .down 2 0] ++ [.down 0 1] ++
          (rowSumColorChangeEquiv (Nat.le_succ 1) (fun _ ↦ 1) 4 ⟨1, q1⟩).steps :=
    rowSumColorChangeEquiv_succ_steps (Nat.le_succ 1) (fun _ ↦ 1)
      (by decide : 1 + 1 ≤ 9) fig4MotzkinWitness
      [.up, .down 0 0, .up, .down 2 0] [.up, .down 1 0, .up, .down 0 0] h1 hq1 rfl (by decide)
  have hs2 :
      (rowSumColorChangeEquiv (Nat.le_succ 1) (fun _ ↦ 1) 4 ⟨1, q1⟩).steps =
        [.up, .down 1 0] ++ [.down 0 1] ++
          (rowSumColorChangeEquiv (Nat.le_succ 1) (fun _ ↦ 1) 1 ⟨0, q2⟩).steps :=
    rowSumColorChangeEquiv_succ_steps (Nat.le_succ 1) (fun _ ↦ 1)
      (by decide : 0 + 1 ≤ 4) q1 [.up, .down 1 0] [.down 0 0] h2 hq2 rfl (by decide)
  rw [hs1, hs2, rowSumColorChangeEquiv_zero_steps]
  rfl

/-- Non-degenerate witness pair for Figure 5 (`k = 2, a = 1, n = 6, m = 0`): a height-$0$
order-$1$ Motzkin path colored with `kDyckAlpha 2 1 = (2)` and `kDyckBeta 2 = (2)`. -/
def fig5MotzkinWitness : ColoredMotzkinPath 1 (kDyckAlpha 2 1) (kDyckBeta 2) 6 0 where
  steps := [.down 0 0, .up, .down 0 1, .down 0 0, .down 1 0, .down 0 1]
  length_steps := rfl
  valid := by
    simp only [validColoredMotzkinFrom_cons_down, validColoredMotzkinFrom_cons_up,
      validColoredMotzkinFrom_nil, MotzkinStep.numColors_down_def, kDyckAlpha_apply,
      kDyckBeta_apply]
    norm_num

/-- The $12$-step generalized $2$-Dyck path of depth `1` from Figure 5. -/
def fig5KDyckWitness : KGeneralizedDyckPath 2 1 6 0 where
  steps := [true, false, true, true, false, true, true, false, false, false, false, true]
  length_steps := rfl
  valid := by decide

/-- Joint inhabitation of `kDyckEquivColoredMotzkin 2 1 6 0` at the Figure 5 witnesses. -/
theorem fig5_bijection_nonempty :
    Nonempty (ColoredMotzkinPath 1 (kDyckAlpha 2 1) (kDyckBeta 2) 6 0) ∧
      Nonempty (KGeneralizedDyckPath 2 1 6 0) :=
  ⟨⟨fig5MotzkinWitness⟩, ⟨fig5KDyckWitness⟩⟩

/-- Figure 6, Path 1: $U U U U D_2 D_2$ is both `(3, 1)`-Fine and `(3, 2)`-Fine. -/
def fig6Fine1Path : KGeneralizedFinePath 3 0 1 2 0 where
  steps := [true, true, true, true, false, false]
  length_steps := rfl
  valid := by decide
  noHill := by decide

/-- Positive benchmark check on Figure 6, Path 1: valid in both `(3, 1)`-Fine and
`(3, 2)`-Fine spaces. -/
theorem fig6_fine1_valid :
    validKDyckFrom 3 0 0 fig6Fine1Path.steps ∧
      noHillAtHeight 3 0 1 0 fig6Fine1Path.steps ∧
      noHillAtHeight 3 0 2 0 fig6Fine1Path.steps :=
  ⟨fig6Fine1Path.valid, fig6Fine1Path.noHill,
    noHillAtHeight_mono (by decide : 1 ≤ 2) fig6Fine1Path.noHill⟩

/-- Figure 6, Path 2: $U U U D_2 U D_2$ is `(3, 2)`-Fine but NOT `(3, 1)`-Fine. -/
def fig6Fine2Path : KGeneralizedFinePath 3 0 2 2 0 where
  steps := [true, true, true, false, true, false]
  length_steps := rfl
  valid := by decide
  noHill := by decide

/-- Mixed positive/negative benchmark check on Figure 6, Path 2. -/
theorem fig6_fine2_valid_and_not_one :
    noHillAtHeight 3 0 2 0 fig6Fine2Path.steps ∧
      ¬ noHillAtHeight 3 0 1 0 fig6Fine2Path.steps :=
  ⟨fig6Fine2Path.noHill, by decide⟩

/-- Figure 6, Path 3: $U U D_2 U U D_2$ is a valid $3$-Dyck path that is neither `(3, 2)`-Fine
nor `(3, 1)`-Fine. -/
theorem fig6_fine3_invalid_both :
    validKDyckFrom 3 0 0 [true, true, false, true, true, false] ∧
      ¬ noHillAtHeight 3 0 2 0 [true, true, false, true, true, false] ∧
      ¬ noHillAtHeight 3 0 1 0 [true, true, false, true, true, false] := by
  refine ⟨by decide, by decide, by decide⟩

/-- Figure 7: explicit $6$-step order-$2$ Motzkin path mapped by `peakParityZeroEquiv 3 0 6 0`
to the $18$-step peak-parity-$0$ $3$-Dyck path $U^3 D_2 U^5 D_2^2 U^4 D_2^3$. -/
def fig7MotzkinWitness :
    ColoredMotzkinPath 2 (peakParityZeroAlpha 3 0) (peakParityZeroBeta 3) 6 0 where
  steps := [.up, .down 0 0, .up, .down 1 0, .up, .down 2 0]
  length_steps := rfl
  valid := by decide

/-- Exact verification of the Figure 7 peak-parity bijection image. -/
theorem fig7_peakParityZeroEquiv_spec :
    (peakParityZeroEquiv 3 0 6 0 (by decide) (by decide) fig7MotzkinWitness).steps =
      [true, true, true, false, true, true, true, true, true, false, false,
        true, true, true, true, false, false, false] := by
  simp only [peakParityZeroEquiv_steps, fig7MotzkinWitness, List.flatMap_cons,
    List.flatMap_nil, motzkinStepToKDyckBlock_up, motzkinStepToKDyckBlock_down]
  decide

/-- Figure 8: explicit $10$-edge $3$-ary tree from the DFS traversal example on
`OrderedTree Unit`. -/
def fig8KaryTreeWitness : KaryTree 3 10 where
  val :=
    OrderedTree.node ()
      [ OrderedTree.node ()
          [OrderedTree.node () [], OrderedTree.node () [OrderedTree.node () []]],
        OrderedTree.node () [],
        OrderedTree.node ()
          [OrderedTree.node ()
            [OrderedTree.node () [], OrderedTree.node () [], OrderedTree.node () []]] ]
  property := by
    constructor
    · simp only [isKaryTree_node_cons, isKaryTree_node_nil, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num
    · simp only [treeEdgeCount_node_cons, treeEdgeCount_node_nil]

/-- Verification of Figure 8: `karyTreeEquivOrderMotzkin 3 10` maps `fig8KaryTreeWitness` to the
order-$2$ Motzkin path $(U, U, D_1, D_0, U, D_2, D_0, U, U, D_2)$. -/
theorem fig8_karyTree_image :
    (karyTreeEquivOrderMotzkin 3 10 (by decide) fig8KaryTreeWitness).steps =
      [.up, .up, .down 1, .down 0, .up, .down 2, .down 0, .up, .up, .down 2] := by
  rw [karyTreeEquivOrderMotzkin_steps]
  dsimp only [fig8KaryTreeWitness]
  simp (discharger := decide) only [orderedTreeToSteps_node_cons, orderedTreeToSteps_node_nil,
    childrenToSteps_cons_cons, childrenToSteps_singleton, List.cons_append, List.nil_append]
  rfl

/-- Non-degenerate witness in `RestrictedKaryTree 2 {0} 4` on `OrderedTree Unit`: a complete binary
tree with `4` edges (not just `0` or `2` edges). -/
def completeBinaryTreeFourEdges : RestrictedKaryTree 2 {0} 4 where
  val :=
    OrderedTree.node ()
      [ OrderedTree.node () [OrderedTree.node () [], OrderedTree.node () []],
        OrderedTree.node () [] ]
  property := by
    constructor
    · simp only [isRestrictedKaryTree_node_cons, isRestrictedKaryTree_node_nil,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, Finset.mem_singleton]
      norm_num
    · simp only [treeEdgeCount_node_cons, treeEdgeCount_node_nil]

end Papers.arxiv_2012_14947
