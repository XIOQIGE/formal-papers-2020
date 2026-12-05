module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Dahan Kassim, Nasser Eddine Tatar,
   "Convergence of solutions of fractional differential equations to power-type functions",
   arXiv:2011.09562, https://arxiv.org/abs/2011.09562. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.CaputoAsymptotics
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preliminaries on Weighted Spaces and Fractional Calculus (`arXiv:2011.09562v1`, Section 2)

Formalizes the weighted spaces and fractional calculus preliminaries of Kassim and Tatar
(`arXiv:2011.09562v1`, Section 2) on top of `MeasureTheory.riemannLiouvilleIntegral`,
`MeasureTheory.RiemannLiouvilleIntegrable`, `MeasureTheory.riemannLiouvilleDeriv`,
`MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.caputoDeriv`,
`MeasureTheory.caputoDerivOrder`, `MeasureTheory.MemWeightedContinuousOn`,
`MeasureTheory.MemWeightedContDiffOn`, and `AbsolutelyContinuousOnInterval`:

1. **Power-weighted spaces and half-line regularity**:
   - `MemWeightedSpace`, `memWeightedSpace_def`, `memWeightedSpace_iff`,
     `exists_memWeightedSpace`, `exists_not_memWeightedSpace`: the space $C_\eta[a, b]$ and
     positive/negative witnesses.
   - `MemWeightedContinuousHalfLine`, `memWeightedContinuousHalfLine_def`,
     `memWeightedContinuousHalfLine_iff`, `MemWeightedContinuousHalfLine.memWeightedSpace`:
     half-line weighted continuous functions $C_\eta[0, \infty)$.
   - `MemWeightedContDiffHalfLine`, `memWeightedContDiffHalfLine_def`,
     `memWeightedContDiffHalfLine_iff`,
     `MemWeightedContDiffHalfLine.memWeightedContinuousHalfLine`: half-line weighted $C^n$
     functions $C_\eta^n[0, \infty)$.
   - `LocallyAbsCont`, `locallyAbsCont_def`, `locallyAbsCont_iff`,
     `LocallyAbsCont.continuousOn_Ici`, `LocallyAbsCont.memWeightedContinuousHalfLine`: local
     absolute continuity $AC[0, \infty)$ and continuity on $[0, \infty)$.
2. **Repaired fractional power rules**:
   - `rlIntegral_sub_rpow_eq`, `caputoDeriv_sub_rpow_eq`, `caputoDeriv_one_eq_zero`,
     `caputoDerivOrder_sub_rpow_eq`, `caputoDerivOrder_one_eq_zero`.
3. **Semigroup and Riemann–Liouville / Caputo composition identities**:
   - `rlIntegral_semigroup_of_memWeightedSpace`: semigroup composition on $C_\eta[a, b]$.
   - `rlIntegral_rlDeriv_of_memWeightedContDiffOn`,
     `rlIntegral_rlDeriv_of_memWeightedContDiffOn_ext`: left-inverse defect for
     $I_{a^+}^\alpha D_{a^+}^\alpha$.
   - `rlIntegral_caputoDeriv_of_contDiffOn`, `rlIntegral_caputoDeriv_of_ac`,
     `rlIntegral_caputoDeriv_of_locallyAbsCont`, `rlIntegral_caputoDerivOrder_of_acOrder`,
     `rlIntegral_caputoDerivOrder_of_contDiffOn`, `rlIntegral_caputoDerivOrder_of_contDiff`:
     first-order and arbitrary-order Caputo–Volterra right-inverse identities.
   - `caputoDeriv_lower_order_of_memWeightedContDiffOn`,
     `caputoDeriv_lower_order_of_memWeightedContDiffHalfLine`,
     `caputoDeriv_lower_order_of_integrable`, `caputoDeriv_lower_order_of_contDiffOn`,
     `caputoDeriv_lower_order_ae_of_ac`: fractional integral representation of lower-order Caputo
     derivatives (including almost-everywhere validity on $AC[0, b]$).
4. **Asymptotic $L^1$ mean and repaired Caputo fractional L'Hôpital rule**:
   - `tendsto_rlIntegral_add_one_div_rpow`, `tendsto_div_rpow_of_tendsto_caputoDeriv`,
     `tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContinuousHalfLine`.

## Source correspondence

* `kassim.tex` (Section 2, `\label{sec2}`, lines 213–396):
  - `\label{def:2.1.4}`: `MemWeightedSpace`, `MemWeightedContinuousHalfLine`,
    `MemWeightedContDiffHalfLine`, `LocallyAbsCont`.
  - `\label{def:2.2.1}`: `MeasureTheory.riemannLiouvilleIntegral`,
    `MeasureTheory.RiemannLiouvilleIntegrable`.
  - `\label{def:2.2.3}`: `MeasureTheory.riemannLiouvilleDeriv`,
    `MeasureTheory.riemannLiouvilleDerivOrder`.
  - `\label{def:2.2.4}`: `MeasureTheory.caputoDeriv`, `MeasureTheory.caputoDerivOrder`.
  - `\label{pro:2.2.1}`: `rlIntegral_sub_rpow_eq`, `caputoDeriv_sub_rpow_eq`,
    `caputoDeriv_one_eq_zero`, `caputoDerivOrder_sub_rpow_eq`, `caputoDerivOrder_one_eq_zero`
    (with the exponent $(\tau - a)^{\alpha + \beta - 1}$ and the Caputo power-rule condition
    $\beta > n$).
  - `\label{lem:2.2.2}`: `rlIntegral_semigroup_of_memWeightedSpace`.
  - `\label{lem:2.2.5}`: `rlIntegral_rlDeriv_of_memWeightedContDiffOn`,
    `rlIntegral_rlDeriv_of_memWeightedContDiffOn_ext`.
  - `\label{lem:2.4.1}`: `rlIntegral_caputoDeriv_of_contDiffOn`,
    `rlIntegral_caputoDeriv_of_ac`, `rlIntegral_caputoDeriv_of_locallyAbsCont`,
    `rlIntegral_caputoDerivOrder_of_acOrder`, `rlIntegral_caputoDerivOrder_of_contDiffOn`,
    `rlIntegral_caputoDerivOrder_of_contDiff`.
  - `\label{lem:4.2.1}`: `caputoDeriv_lower_order_of_memWeightedContDiffOn`,
    `caputoDeriv_lower_order_of_memWeightedContDiffHalfLine`,
    `caputoDeriv_lower_order_of_integrable`, `caputoDeriv_lower_order_of_contDiffOn`,
    `caputoDeriv_lower_order_ae_of_ac`.
  - `\label{lem:3.1.2}`: `tendsto_rlIntegral_add_one_div_rpow`.
  - `\label{lem:4.1.1}`: `tendsto_div_rpow_of_tendsto_caputoDeriv`,
    `tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContinuousHalfLine` (including the
    limit-existence hypothesis $\lim_{\tau \to \infty} ({}^C D_{0^+}^\alpha x)(\tau) = L$).

See `Papers/arxiv-2011.09562/Errata.lean` for standing-assumption counterexamples to the
unrepaired statements corresponding to Lemma 2.5 and Lemma 2.11.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2011_09562

/-! ### 1. Power-Weighted Spaces and Half-Line Regularity -/

section WeightedSpaces

/-- Power-weighted continuous function space $C_\eta[a, b]$: $h : (a, b] \to \mathbb{R}$
belongs to $C_\eta[a, b]$ iff $\tau \mapsto (\tau - a)^\eta h(\tau)$ extends continuously to
$[a, b]$. -/
def MemWeightedSpace (η a b : ℝ) (h : ℝ → ℝ) : Prop :=
  MeasureTheory.MemWeightedContinuousOn η a b h

/-- Definitional unfolding of `MemWeightedSpace`. -/
lemma memWeightedSpace_def (η a b : ℝ) (h : ℝ → ℝ) :
    MemWeightedSpace η a b h = MeasureTheory.MemWeightedContinuousOn η a b h := rfl

/-- Characterization of `MemWeightedSpace` via `MeasureTheory.MemWeightedContinuousOn`. -/
@[simp, grind =]
theorem memWeightedSpace_iff {η a b : ℝ} {h : ℝ → ℝ} :
    MemWeightedSpace η a b h ↔ MeasureTheory.MemWeightedContinuousOn η a b h := Iff.rfl

/-- Positive non-vacuity witness for `MemWeightedSpace` across all weights and intervals. -/
theorem exists_memWeightedSpace (η a b : ℝ) :
    ∃ h : ℝ → ℝ, h ≠ 0 ∧ MemWeightedSpace η a b h :=
  exists_memWeightedContinuousOn η a b

/-- Negative non-tautology witness for `MemWeightedSpace` whenever $a < b$. -/
theorem exists_not_memWeightedSpace {η a b : ℝ} (hab : a < b) :
    ∃ h : ℝ → ℝ, ¬ MemWeightedSpace η a b h :=
  exists_not_memWeightedContinuousOn hab

/-- Half-line power-weighted continuous space $C_\eta[0, \infty)$: $h \in C_\eta[0, b]$ for every
$b > 0$. -/
def MemWeightedContinuousHalfLine (η : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ b > 0, MeasureTheory.MemWeightedContinuousOn η 0 b h

/-- Definitional unfolding of `MemWeightedContinuousHalfLine`. -/
lemma memWeightedContinuousHalfLine_def (η : ℝ) (h : ℝ → ℝ) :
    MemWeightedContinuousHalfLine η h =
      ∀ b > 0, MeasureTheory.MemWeightedContinuousOn η 0 b h := rfl

/-- Characterization of `MemWeightedContinuousHalfLine`. -/
@[simp, grind =]
theorem memWeightedContinuousHalfLine_iff {η : ℝ} {h : ℝ → ℝ} :
    MemWeightedContinuousHalfLine η h ↔
      ∀ b > 0, MeasureTheory.MemWeightedContinuousOn η 0 b h := Iff.rfl

/-- Restriction of $h \in C_\eta[0, \infty)$ to $C_\eta[0, b]$ for $b > 0$. -/
theorem MemWeightedContinuousHalfLine.memWeightedSpace {η b : ℝ} {h : ℝ → ℝ}
    (hh : MemWeightedContinuousHalfLine η h) (hb : 0 < b) :
    MemWeightedSpace η 0 b h :=
  hh b hb

/-- Half-line power-weighted $C^n$ space $C_\eta^n[0, \infty)$: $h \in C_\eta^n[0, b]$ for every
$b > 0$. -/
def MemWeightedContDiffHalfLine (n : ℕ) (η : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ b > 0, MeasureTheory.MemWeightedContDiffOn n η 0 b h

/-- Definitional unfolding of `MemWeightedContDiffHalfLine`. -/
lemma memWeightedContDiffHalfLine_def (n : ℕ) (η : ℝ) (h : ℝ → ℝ) :
    MemWeightedContDiffHalfLine n η h =
      ∀ b > 0, MeasureTheory.MemWeightedContDiffOn n η 0 b h := rfl

/-- Characterization of `MemWeightedContDiffHalfLine`. -/
@[simp, grind =]
theorem memWeightedContDiffHalfLine_iff {n : ℕ} {η : ℝ} {h : ℝ → ℝ} :
    MemWeightedContDiffHalfLine n η h ↔
      ∀ b > 0, MeasureTheory.MemWeightedContDiffOn n η 0 b h := Iff.rfl

/-- Every function in $C_\eta^1[0, \infty)$ with $\eta \ge 0$ belongs to $C_\eta[0, \infty)$. -/
theorem MemWeightedContDiffHalfLine.memWeightedContinuousHalfLine {η : ℝ} {h : ℝ → ℝ}
    (hη : 0 ≤ η) (hh : MemWeightedContDiffHalfLine 1 η h) :
    MemWeightedContinuousHalfLine η h :=
  fun b hb ↦ MemWeightedContinuousOn.of_continuousOn hη
    (memWeightedContDiffOn_one_iff.mp (hh b hb)).1

/-- Local absolute continuity on $[0, \infty)$: $h \in AC[0, b]$ for every $b > 0$. -/
def LocallyAbsCont (h : ℝ → ℝ) : Prop :=
  ∀ b > 0, AbsolutelyContinuousOnInterval h 0 b

/-- Definitional unfolding of `LocallyAbsCont`. -/
lemma locallyAbsCont_def (h : ℝ → ℝ) :
    LocallyAbsCont h = ∀ b > 0, AbsolutelyContinuousOnInterval h 0 b := rfl

/-- Characterization of `LocallyAbsCont`. -/
@[simp, grind =]
theorem locallyAbsCont_iff {h : ℝ → ℝ} :
    LocallyAbsCont h ↔ ∀ b > 0, AbsolutelyContinuousOnInterval h 0 b := Iff.rfl

/-- Every locally absolutely continuous function on $[0, \infty)$ is continuous on $[0, \infty)$. -/
theorem LocallyAbsCont.continuousOn_Ici {h : ℝ → ℝ} (hh : LocallyAbsCont h) :
    ContinuousOn h (Ici 0) := by
  intro x hx
  have hbx : 0 < x + 1 := by linarith [mem_Ici.mp hx]
  have hcont : ContinuousOn h (Icc 0 (x + 1)) := by
    simpa only [uIcc_of_le hbx.le] using (hh (x + 1) hbx).continuousOn
  have hnhds : Icc 0 (x + 1) ∈ 𝓝[Ici 0] x :=
    mem_nhdsWithin.mpr
      ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact (hcont x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Every locally absolutely continuous function on $[0, \infty)$ belongs to $C_\eta[0, \infty)$
for $\eta \ge 0$. -/
theorem LocallyAbsCont.memWeightedContinuousHalfLine {η : ℝ} {h : ℝ → ℝ}
    (hη : 0 ≤ η) (hh : LocallyAbsCont h) :
    MemWeightedContinuousHalfLine η h :=
  fun _ _ ↦ MemWeightedContinuousOn.of_continuousOn hη
    (hh.continuousOn_Ici.mono Icc_subset_Ici_self)

/-- Left-sided Caputo fractional derivative of order $\beta \in [0, 1)$ with ceiling
$n = -[-\beta]$: equals $f(\tau)$ at $\beta = 0$ ($n = 0$) and
$({}^C D_{a^+}^\beta f)(\tau) = (I_{a^+}^{1 - \beta} f')(\tau)$ for $0 < \beta < 1$ ($n = 1$). -/
noncomputable def caputoDerivUnitOrder (β a : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if β = 0 then f τ else caputoDeriv β a f τ

/-- Definitional unfolding of `caputoDerivUnitOrder`. -/
lemma caputoDerivUnitOrder_def (β a : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    caputoDerivUnitOrder β a f τ = if β = 0 then f τ else caputoDeriv β a f τ := rfl

/-- At order $\beta = 0$, `caputoDerivUnitOrder 0 a f τ = f τ`. -/
@[simp, grind =]
theorem caputoDerivUnitOrder_zero (a : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    caputoDerivUnitOrder 0 a f τ = f τ := by
  dsimp only [caputoDerivUnitOrder_def]
  exact ite_eq_left rfl

/-- For $\beta \ne 0$, `caputoDerivUnitOrder β a f τ = caputoDeriv β a f τ`. -/
@[simp, grind =]
theorem caputoDerivUnitOrder_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (a : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    caputoDerivUnitOrder β a f τ = caputoDeriv β a f τ := by
  dsimp only [caputoDerivUnitOrder_def]
  exact ite_eq_right hβ

/-- For $0 < \beta$, `caputoDerivUnitOrder β a f τ = caputoDeriv β a f τ`. -/
theorem caputoDerivUnitOrder_of_pos {β : ℝ} (hβ : 0 < β) (a : ℝ) (f : ℝ → ℝ) (τ : ℝ) :
    caputoDerivUnitOrder β a f τ = caputoDeriv β a f τ :=
  caputoDerivUnitOrder_of_ne_zero hβ.ne' a f τ

end WeightedSpaces

/-! ### 2. Repaired Fractional Power Rules -/

section PowerRules

/-- Repaired Riemann–Liouville fractional power integral rule: for $\alpha > 0$, $\beta > 0$, and
$a < \tau$,
$(I_{a^+}^\alpha (s \mapsto (s - a)^{\beta - 1}))(\tau) =
\frac{\Gamma(\beta)}{\Gamma(\beta + \alpha)} (\tau - a)^{\alpha + \beta - 1}$. -/
theorem rlIntegral_sub_rpow_eq {α β a τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (haτ : a < τ) :
    riemannLiouvilleIntegral α a (fun s ↦ (s - a) ^ (β - 1)) τ =
      (Real.Gamma β / Real.Gamma (β + α)) * (τ - a) ^ (α + β - 1) := by
  rw [riemannLiouvilleIntegral_sub_rpow hα (by linarith) haτ,
    show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = β + α by ring,
    show α + (β - 1) = α + β - 1 by ring]

/-- Repaired Caputo fractional power differentiation rule: for $0 \le \alpha < 1$, $\beta > 1$, and
$a < \tau$,
$({}^C D_{a^+}^\alpha (s \mapsto (s - a)^{\beta - 1}))(\tau) =
\frac{\Gamma(\beta)}{\Gamma(\beta - \alpha)} (\tau - a)^{\beta - \alpha - 1}$. -/
theorem caputoDeriv_sub_rpow_eq {α β a τ : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) (haτ : a < τ) :
    caputoDeriv α a (fun s ↦ (s - a) ^ (β - 1)) τ =
      (Real.Gamma β / Real.Gamma (β - α)) * (τ - a) ^ (β - α - 1) := by
  rw [caputoDeriv_sub_rpow hα1 (sub_pos.mpr hβ) haτ,
    show β - 1 + 1 = β by ring, show β - 1 - α = β - α - 1 by ring]

/-- The Caputo fractional derivative of the constant function $1$ vanishes identically. -/
theorem caputoDeriv_one_eq_zero (α a τ : ℝ) :
    caputoDeriv α a (fun _ : ℝ ↦ (1 : ℝ)) τ = 0 :=
  caputoDeriv_const α a 1 τ

private lemma gamma_add_nat_eq_prod (n : ℕ) {z : ℝ} (hz : ∀ k < n, z + (k : ℝ) ≠ 0) :
    Real.Gamma (z + (n : ℝ)) = (∏ k ∈ Finset.range n, (z + (k : ℝ))) * Real.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (hz n (Nat.lt_succ_self n)),
      ih fun k hk ↦ hz k (Nat.lt_succ_of_lt hk), Finset.prod_range_succ]
    ring

/-- Repaired higher-order Caputo fractional power differentiation rule: for $\alpha < n < \beta$
(in particular $n - 1 \le \alpha < n < \beta$ with $n \ge 1$) and $a < \tau$,
$({}^C D_{a^+}^{n, \alpha} (s \mapsto (s - a)^{\beta - 1}))(\tau) =
\frac{\Gamma(\beta)}{\Gamma(\beta - \alpha)} (\tau - a)^{\beta - \alpha - 1}$. -/
theorem caputoDerivOrder_sub_rpow_eq {n : ℕ} {α β a τ : ℝ}
    (hα_hi : α < (n : ℝ)) (hβ : (n : ℝ) < β) (haτ : a < τ) :
    caputoDerivOrder n α a (fun s : ℝ ↦ (s - a) ^ (β - 1)) τ =
      (Real.Gamma β / Real.Gamma (β - α)) * (τ - a) ^ (β - α - 1) := by
  rw [caputoDerivOrder_def]
  have hcongr : riemannLiouvilleIntegral ((n : ℝ) - α) a
        (iteratedDeriv n (fun s : ℝ ↦ (s - a) ^ (β - 1))) τ =
      riemannLiouvilleIntegral ((n : ℝ) - α) a
        ((∏ k ∈ Finset.range n, ((β - 1) - (k : ℝ))) •
          fun s : ℝ ↦ (s - a) ^ ((β - 1) - (n : ℝ))) τ :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by
      simpa [smul_eq_mul] using iteratedDeriv_sub_rpow n (β - 1) hs.1
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα_hi) (by linarith) haτ]
  have hgam : Real.Gamma β =
      (∏ k ∈ Finset.range n, (β - (n : ℝ) + (k : ℝ))) * Real.Gamma (β - (n : ℝ)) := by
    simpa [sub_add_cancel] using gamma_add_nat_eq_prod n (z := β - (n : ℝ)) fun k _ ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hprod : (∏ k ∈ Finset.range n, ((β - 1) - (k : ℝ))) =
      ∏ k ∈ Finset.range n, (β - (n : ℝ) + (k : ℝ)) := by
    rw [← Finset.prod_range_reflect (fun k ↦ β - (n : ℝ) + (k : ℝ)) n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)),
      Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hk)), Nat.cast_one]
    ring
  rw [show ((β - 1) - (n : ℝ)) + 1 = β - (n : ℝ) by ring,
    show ((n : ℝ) - α) + ((β - 1) - (n : ℝ)) + 1 = β - α by ring,
    show ((n : ℝ) - α) + ((β - 1) - (n : ℝ)) = β - α - 1 by ring,
    hprod, ← mul_assoc, ← mul_div_assoc, ← hgam]

/-- The higher-order Caputo fractional derivative of order $n \ge 1$ of the constant function $1$
vanishes identically. -/
theorem caputoDerivOrder_one_eq_zero {n : ℕ} (hn : 1 ≤ n) (α a τ : ℝ) :
    caputoDerivOrder n α a (fun _ : ℝ ↦ (1 : ℝ)) τ = 0 :=
  caputoDerivOrder_const hn α a 1 τ

end PowerRules

/-! ### 3. Semigroup and Fractional Composition Identities -/

section Composition

/-- Semigroup property of the left-sided Riemann–Liouville fractional integral on
$C_\eta[a, b]$: for $0 \le \eta < 1$, $\alpha > 0$, $\beta > 0$, $h \in C_\eta[a, b]$, and
$\tau \in (a, b]$,
$(I_{a^+}^\beta (I_{a^+}^\alpha h))(\tau) = (I_{a^+}^{\beta + \alpha} h)(\tau)$. -/
theorem rlIntegral_semigroup_of_memWeightedSpace
    {η α β a b τ : ℝ} {h : ℝ → ℝ}
    (_hη0 : 0 ≤ η) (hη1 : η < 1) (hα : 0 < α) (hβ : 0 < β)
    (hh : MemWeightedSpace η a b h) (hτ : τ ∈ Ioc a b) :
    riemannLiouvilleIntegral β a (riemannLiouvilleIntegral α a h) τ =
      riemannLiouvilleIntegral (β + α) a h τ :=
  riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hβ hα hη1 hh (Ioc_subset_Icc_self hτ)

/-- Composition of the Riemann–Liouville fractional integral and derivative on weighted spaces:
for $0 < \alpha < 1$, $0 \le \eta < 1$, $h \in C_\eta[a, b]$ with
$I_{a^+}^{1 - \alpha} h \in C_\eta^1[a, b]$ and right-hand limit $y_a$ at $a^+$, and
$\tau \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^\alpha h))(\tau) =
h(\tau) - \frac{(\tau - a)^{\alpha - 1}}{\Gamma(\alpha)} y_a$. -/
theorem rlIntegral_rlDeriv_of_memWeightedContDiffOn
    {α η a b τ y_a : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (hh : MemWeightedSpace η a b h)
    (hI : MemWeightedContDiffOn 1 η a b (riemannLiouvilleIntegral (1 - α) a h))
    (hlim : Tendsto (riemannLiouvilleIntegral (1 - α) a h) (𝓝[>] a) (𝓝 y_a))
    (hτ : τ ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a h) τ =
      h τ - ((τ - a) ^ (α - 1) / Real.Gamma α) * y_a :=
  riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn
    hα0 hα1 hη1 hh hI hlim hτ

/-- Continuous-extension form of `rlIntegral_rlDeriv_of_memWeightedContDiffOn`: if
$g \in C_\eta^1[a, b]$ agrees with $I_{a^+}^{1 - \alpha} h$ on $(a, b]$, then for every
$\tau \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^\alpha h))(\tau) =
h(\tau) - \frac{(\tau - a)^{\alpha - 1}}{\Gamma(\alpha)} g(a)$. -/
theorem rlIntegral_rlDeriv_of_memWeightedContDiffOn_ext
    {α η a b τ : ℝ} {h g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (hh : MemWeightedSpace η a b h)
    (hg : MemWeightedContDiffOn 1 η a b g)
    (hge : EqOn g (riemannLiouvilleIntegral (1 - α) a h) (Ioc a b))
    (hτ : τ ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDeriv α a h) τ =
      h τ - ((τ - a) ^ (α - 1) / Real.Gamma α) * g a :=
  riemannLiouvilleIntegral_riemannLiouvilleDeriv_of_memWeightedContDiffOn_ext
    hα0 hα1 hη1 hh hg hge hτ

/-- Caputo–Volterra right-inverse identity for $C^1$ functions: for $0 < \alpha < 1$,
$h \in C^1([a, b])$, and $\tau \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha h))(\tau) = h(\tau) - h(a)$. -/
theorem rlIntegral_caputoDeriv_of_contDiffOn
    {α a b τ : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : ContDiffOn ℝ 1 h (Icc a b)) (hτ : τ ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDeriv α a h) τ = h τ - h a :=
  riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hh hτ

/-- Caputo–Volterra right-inverse identity for absolutely continuous functions: for
$0 < \alpha < 1$, $a \le \tau$, and $h \in AC[a, \tau]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha h))(\tau) = h(\tau) - h(a)$. -/
theorem rlIntegral_caputoDeriv_of_ac
    {α a τ : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (haτ : a ≤ τ) (hh : AbsolutelyContinuousOnInterval h a τ) :
    riemannLiouvilleIntegral α a (caputoDeriv α a h) τ = h τ - h a :=
  riemannLiouvilleIntegral_caputoDeriv_of_absolutelyContinuousOnInterval hα0 hα1 haτ hh

/-- Caputo–Volterra right-inverse identity on $[0, \infty)$ for locally absolutely continuous
functions: for $0 < \alpha < 1$, $\tau \ge 0$, and $h \in AC[0, \infty)$,
$(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha h))(\tau) = h(\tau) - h(0)$. -/
theorem rlIntegral_caputoDeriv_of_locallyAbsCont
    {α τ : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 ≤ τ) (hh : LocallyAbsCont h) :
    riemannLiouvilleIntegral α 0 (caputoDeriv α 0 h) τ = h τ - h 0 := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp
  · exact rlIntegral_caputoDeriv_of_ac hα0 hα1 hτ_pos.le (hh τ hτ_pos)

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {n : ℕ} {a b s : ℝ} {h : ℝ → ℝ}
    (hs : s ∈ Ioo a b) :
    iteratedDerivWithin n h (Icc a b) s = iteratedDeriv n h s := by
  have hset : Icc a b =ᶠ[𝓝 s] univ := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact ⟨fun _ ↦ trivial, fun _ ↦ Ioo_subset_Icc_self hu⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set hset n,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_univ]

private lemma riemannLiouvilleIntegral_finset_sum_eval {α a y : ℝ} (s : Finset ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j ∈ s, RiemannLiouvilleIntegrable α a (f j) y) :
    RiemannLiouvilleIntegrable α a (fun t ↦ ∑ j ∈ s, f j t) y ∧
      riemannLiouvilleIntegral α a (fun t ↦ ∑ j ∈ s, f j t) y =
        ∑ j ∈ s, riemannLiouvilleIntegral α a (f j) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, riemannLiouvilleIntegral_zero α a y⟩
  | @insert k s hk ih =>
    have hfk : RiemannLiouvilleIntegrable α a (f k) y := hf k (Finset.mem_insert_self k s)
    obtain ⟨hfs, heq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun t ↦ ∑ j ∈ insert k s, f j t) = f k + fun t ↦ ∑ j ∈ s, f j t := by
      ext t; simp [Finset.sum_insert hk]
    rw [hfun]
    refine ⟨hfk.add hfs, ?_⟩
    rw [riemannLiouvilleIntegral_add hfk hfs, heq, Finset.sum_insert hk]

private lemma continuousOn_finset_sum_Ioc
    {a b : ℝ} (c e : ℕ → ℝ) (s : Finset ℕ) :
    ContinuousOn (fun t : ℝ ↦ ∑ j ∈ s, c j * (t - a) ^ e j) (Ioc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert j s hj ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert j s, c i * (t - a) ^ e i) =
        (fun t : ℝ ↦ c j * (t - a) ^ e j) + fun t : ℝ ↦ ∑ i ∈ s, c i * (t - a) ^ e i := by
      ext t; simp [Finset.sum_insert hj]
    rw [hfun]
    exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
      fun t ht ↦ Or.inl (sub_pos.mpr (mem_Ioc.mp ht).1).ne')).add ih

private lemma taylor_remainder_of_memWeightedContDiffOn
    {k : ℕ} {η a b y : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hη1 : η < 1)
    (hg : MemWeightedContDiffOn (k + 1 + 1) η a b g) (hy : y ∈ Icc a b) :
    g y = (∑ j ∈ Finset.range (k + 1 + 1),
        ((y - a) ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j g (Icc a b) a) +
      riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
        (iteratedDeriv (k + 1 + 1) g) y := by
  obtain ⟨hg_cd, hg_diff, hg_mem⟩ := hg
  have hm_cont : ContinuousOn (iteratedDerivWithin (k + 1) g (Icc a b)) (Icc a b) :=
    hg_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hm_diff : ∀ x ∈ Ioo a b,
      HasDerivAt (iteratedDerivWithin (k + 1) g (Icc a b))
        (iteratedDeriv (k + 1 + 1) g x) x := by
    intro x hx
    have hev : iteratedDerivWithin (k + 1) g (Icc a b) =ᶠ[𝓝 x] iteratedDeriv (k + 1) g :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun u hu ↦
        iteratedDerivWithin_Icc_eq_iteratedDeriv hu
    rw [iteratedDeriv_succ]
    exact (hg_diff x hx).hasDerivAt.congr_of_eventuallyEq hev
  have hm1_int : IntervalIntegrable (iteratedDeriv (k + 1 + 1) g) volume a b :=
    hg_mem.intervalIntegrable hη1 (right_mem_Icc.mpr hab.le)
  have hgm_ftc : ∀ t ∈ Icc a b,
      iteratedDerivWithin (k + 1) g (Icc a b) t =
        iteratedDerivWithin (k + 1) g (Icc a b) a +
          ∫ s in a..t, iteratedDeriv (k + 1 + 1) g s := by
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hm_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hm_diff x ⟨hx.1, hx.2.trans_le ht.2⟩) (hm1_int.mono_set hsub)
    linarith
  rcases hy.1.eq_or_lt with rfl | hay
  · rw [riemannLiouvilleIntegral_same, add_zero]
    refine ((Finset.sum_eq_single 0 ?_ ?_).trans ?_).symm
    · intro j _ hj; rw [sub_self, zero_pow hj, zero_div, zero_mul]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos (k + 1))))
    · rw [sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        iteratedDerivWithin_zero]
  · have hsub : uIcc a y ⊆ uIcc a b := by
      rw [uIcc_of_le hay.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hy.2
    have hm_eq : EqOn (iteratedDerivWithin (k + 1) g (Icc a y))
        (iteratedDerivWithin (k + 1) g (Icc a b)) (Icc a y) := fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset (Icc_subset_Icc_right hy.2)
          (uniqueDiffOn_Icc hay) (uniqueDiffOn_Icc hab) hg_cd hx]
    have hm_ac :
        AbsolutelyContinuousOnInterval (iteratedDerivWithin (k + 1) g (uIcc a y)) a y := by
      have hint_ac :=
        (hm1_int.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral
          (left_mem_uIcc (a := a) (b := y))
      have hconst_ac :=
        ((LipschitzWith.const
          (iteratedDerivWithin (k + 1) g (Icc a b) a)).lipschitzOnWith
            (s := uIcc a y)).absolutelyContinuousOnInterval
      have hconst_ac' : AbsolutelyContinuousOnInterval
          (fun _ : ℝ ↦ iteratedDerivWithin (k + 1) g (Icc a b) a) a y := by
        simpa only [uIcc_of_le hay.le] using hconst_ac
      have hint_ac' : AbsolutelyContinuousOnInterval
          (fun t : ℝ ↦ ∫ s in a..t, iteratedDeriv (k + 1 + 1) g s) a y := by
        simpa only [uIcc_of_le hay.le] using hint_ac
      exact (hconst_ac'.add hint_ac').congr fun x hx ↦ by
        rw [uIcc_of_le hay.le] at hx
        simp only [uIcc_of_le hay.le]
        exact ((hm_eq hx).trans (hgm_ftc x ⟨hx.1, hx.2.trans hy.2⟩)).symm
    have htay := taylor_integral_remainder_of_absolutelyContinuous
      (uIcc_of_le hay.le ▸ hg_cd.mono (Icc_subset_Icc_right hy.2)) hm_ac
    have hsum_eq : taylorWithinEval g (k + 1) (uIcc a y) a y =
        ∑ j ∈ Finset.range (k + 1 + 1),
          ((y - a) ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j g (Icc a b) a := by
      rw [uIcc_of_le hay.le, taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hset : Icc a y =ᶠ[𝓝 a] Icc a b := by
        filter_upwards [Iio_mem_nhds hay] with u hu
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hy.2⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hu).le⟩⟩
      rw [smul_eq_mul, inv_mul_eq_div, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset j, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    have hint_rem : (∫ s in a..y, ((y - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          iteratedDerivWithin (k + 1 + 1) g (uIcc a y) s) =
        riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
          (iteratedDeriv (k + 1 + 1) g) y := by
      rw [uIcc_of_le hay.le, intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, smul_eq_mul, iteratedDerivWithin_Icc_eq_iteratedDeriv hs]
    rw [hsum_eq, hint_rem] at htay
    exact eq_add_of_sub_eq' htay

/-- Arbitrary-order composition of the Riemann–Liouville fractional integral and derivative on
weighted $C^n$ spaces (continuous-extension form): for $n \ge 1$, $n - 1 < \alpha < n$,
$0 \le \eta < 1$, $h \in C_\eta[a, b]$, $g \in C_\eta^n[a, b]$ agreeing with
$I_{a^+}^{n - \alpha} h$ on $(a, b]$, and $\tau \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^{n, \alpha} h))(\tau) =
h(\tau) - \sum_{i = 1}^{n} \frac{g_{[a, b]}^{(n - i)}(a)}{\Gamma(\alpha - i + 1)}
(\tau - a)^{\alpha - i}$. -/
theorem rlIntegral_rlDerivOrder_of_memWeightedContDiffOn_ext
    {n : ℕ} {α η a b τ : ℝ} {h g : ℝ → ℝ}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hh : MemWeightedSpace η a b h)
    (hg : MemWeightedContDiffOn n η a b g)
    (hge : EqOn g (riemannLiouvilleIntegral ((n : ℝ) - α) a h) (Ioc a b))
    (hτ : τ ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDerivOrder n α a h) τ =
      h τ - ∑ i ∈ Finset.Icc 1 n,
        (iteratedDerivWithin (n - i) g (Icc a b) a / Real.Gamma (α - (i : ℝ) + 1)) *
          (τ - a) ^ (α - (i : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hab : a < b := hτ.1.trans_le hτ.2
  cases m with
  | zero =>
    have h1 := rlIntegral_rlDeriv_of_memWeightedContDiffOn_ext
      (by simpa using hα_lo) (by simpa using hα_hi) hη0 hη1 hh
      (by simpa using hg) (by simpa using hge) hτ
    have hn1 : Nat.succ 0 = 1 := rfl
    rw [hn1]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.cast_one,
      iteratedDerivWithin_zero]
    rw [show riemannLiouvilleDerivOrder 1 α a h = riemannLiouvilleDeriv α a h from
      funext (riemannLiouvilleDerivOrder_one α a h), h1, sub_add_cancel]
    ring
  | succ k =>
    have hα0 : 0 < α := by
      have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (k + 1)
      linarith
    have hηα : η < α := by
      have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (k + 1)
      linarith
    have hg_mem : MemWeightedContinuousOn η a b (iteratedDeriv (k + 1 + 1) g) := hg.2.2
    have hg_taylor : ∀ y ∈ Icc a b,
        g y = (∑ j ∈ Finset.range (k + 1 + 1),
            ((y - a) ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j g (Icc a b) a) +
          riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
            (iteratedDeriv (k + 1 + 1) g) y :=
      fun y hy ↦ taylor_remainder_of_memWeightedContDiffOn hab hη1 hg hy
    let α₀ : ℝ := α - ((k + 1 : ℕ) : ℝ)
    have hα₀_pos : 0 < α₀ := by
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (k + 1)
      dsimp [α₀]; linarith
    have h1α₀ : 1 - α₀ = ((k + 1 + 1 : ℕ) : ℝ) - α := by
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (k + 1)
      dsimp [α₀]; linarith
    let R : ℝ → ℝ := riemannLiouvilleIntegral α a (iteratedDeriv (k + 1 + 1) g)
    have hR_cont : ContinuousOn R (Icc a b) :=
      continuousOn_Icc_riemannLiouvilleIntegral_of_lt hα0 hη1 hηα hg_mem
    have hprim_eq : ∀ y ∈ Icc a b,
        (∫ s in a..y, h s) =
          (∑ j ∈ Finset.range (k + 1 + 1),
            (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ) + 1)) *
              (y - a) ^ (α₀ + (j : ℝ))) +
          ∫ s in a..y, R s := by
      intro y hy
      rcases hy.1.eq_or_lt with rfl | hay
      · simp only [intervalIntegral.integral_same, sub_self, add_zero]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hexp : α₀ + (j : ℝ) ≠ 0 := by
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        rw [Real.zero_rpow hexp, mul_zero]
      · have hlhs : (∫ s in a..y, h s) = riemannLiouvilleIntegral α₀ a g y := by
          have hcomp := riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn
            hα₀_pos (by linarith : 0 < 1 - α₀) hη1 hh (Ioc_subset_Icc_self ⟨hay, hy.2⟩)
          rw [add_sub_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hay.le] at hcomp
          rw [← hcomp]
          refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
          rw [hge ⟨hs.1, hs.2.le.trans hy.2⟩, ← h1α₀]
        have hterm_int : ∀ j ∈ Finset.range (k + 1 + 1),
            RiemannLiouvilleIntegrable α₀ a
              (fun t ↦ ((t - a) ^ j / (j.factorial : ℝ)) *
                iteratedDerivWithin j g (Icc a b) a) y := fun j _ ↦
          ContinuousOn.riemannLiouvilleIntegrable hα₀_pos
            ((((continuousOn_id.sub continuousOn_const).pow j).div_const _).mul continuousOn_const)
        obtain ⟨hsum_int, hsum_rl⟩ := riemannLiouvilleIntegral_finset_sum_eval
          (Finset.range (k + 1 + 1)) _ hterm_int
        have hrem_mem : MemWeightedContinuousOn η a b
            (riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
              (iteratedDeriv (k + 1 + 1) g)) :=
          memWeightedContinuousOn_riemannLiouvilleIntegral (by positivity) hη1 hg_mem
        have hrem_int : RiemannLiouvilleIntegrable α₀ a
            (riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
              (iteratedDeriv (k + 1 + 1) g)) y :=
          riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα₀_pos hη1 hrem_mem
            (Ioc_subset_Icc_self ⟨hay, hy.2⟩)
        have hrhs_split : riemannLiouvilleIntegral α₀ a g y =
            (∑ j ∈ Finset.range (k + 1 + 1),
              riemannLiouvilleIntegral α₀ a
                (fun t ↦ ((t - a) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin j g (Icc a b) a) y) +
            riemannLiouvilleIntegral α₀ a
              (riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
                (iteratedDeriv (k + 1 + 1) g)) y := by
          rw [riemannLiouvilleIntegral_congr (fun s hs ↦
              hg_taylor s (Ioc_subset_Icc_self ⟨hs.1, hs.2.le.trans hy.2⟩))]
          change riemannLiouvilleIntegral α₀ a
              ((fun t ↦ ∑ j ∈ Finset.range (k + 1 + 1),
                  ((t - a) ^ j / (j.factorial : ℝ)) * iteratedDerivWithin j g (Icc a b) a) +
                riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
                  (iteratedDeriv (k + 1 + 1) g)) y = _
          rw [riemannLiouvilleIntegral_add hsum_int hrem_int, hsum_rl]
        have hsum_eval : (∑ j ∈ Finset.range (k + 1 + 1),
              riemannLiouvilleIntegral α₀ a
                (fun t ↦ ((t - a) ^ j / (j.factorial : ℝ)) *
                  iteratedDerivWithin j g (Icc a b) a) y) =
            ∑ j ∈ Finset.range (k + 1 + 1),
              (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ) + 1)) *
                (y - a) ^ (α₀ + (j : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcongr : (fun t : ℝ ↦ ((t - a) ^ j / (j.factorial : ℝ)) *
                iteratedDerivWithin j g (Icc a b) a) =
              (iteratedDerivWithin j g (Icc a b) a / (j.factorial : ℝ)) •
                fun t : ℝ ↦ (t - a) ^ (j : ℝ) := by
            ext t; simp [smul_eq_mul, Real.rpow_natCast]; ring
          rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
            riemannLiouvilleIntegral_sub_rpow hα₀_pos
              (by linarith [Nat.cast_nonneg (α := ℝ) j]) hay,
            Real.Gamma_nat_eq_factorial]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
        have hrem_eval : riemannLiouvilleIntegral α₀ a
              (riemannLiouvilleIntegral ((k + 1 + 1 : ℕ) : ℝ) a
                (iteratedDeriv (k + 1 + 1) g)) y =
            ∫ s in a..y, R s := by
          rw [riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hα₀_pos (by positivity)
              hη1 hg_mem (Ioc_subset_Icc_self ⟨hay, hy.2⟩),
            show α₀ + ((k + 1 + 1 : ℕ) : ℝ) = α + 1 by
              have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := Nat.cast_succ (k + 1)
              dsimp [α₀]; linarith,
            riemannLiouvilleIntegral_add_one_eq_primitive hα0 hay.le
              ((hg_mem.intervalIntegrable hη1 (right_mem_Icc.mpr hab.le)).mono_set (by
                rw [uIcc_of_le hay.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hy.2))]
        rw [hlhs, hrhs_split, hsum_eval, hrem_eval]
    have hIoo : ∀ y ∈ Ioo a b, h y =
        (∑ j ∈ Finset.range (k + 1 + 1),
          (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
            (y - a) ^ (α₀ + (j : ℝ) - 1)) + R y := by
      intro y hy
      have hya : 0 < y - a := sub_pos.mpr hy.1
      have hd_lhs : HasDerivAt (fun t ↦ ∫ s in a..t, h s) (h y) y :=
        intervalIntegral.integral_hasDerivAt_right
          (hh.intervalIntegrable hη1 (Ioo_subset_Icc_self hy))
          ((hh.continuousOn_Ioc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter
            isOpen_Ioo y hy)
          ((hh.continuousOn_Ioc.mono Ioo_subset_Ioc_self).continuousAt
            (isOpen_Ioo.mem_nhds hy))
      have hd_sum : HasDerivAt
          (fun t ↦ ∑ j ∈ Finset.range (k + 1 + 1),
            (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ) + 1)) *
              (t - a) ^ (α₀ + (j : ℝ)))
          (∑ j ∈ Finset.range (k + 1 + 1),
            (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
              (y - a) ^ (α₀ + (j : ℝ) - 1)) y := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hj_pos : 0 < α₀ + (j : ℝ) := by
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        have hp := ((hasDerivAt_id' y).sub_const a).rpow_const (p := α₀ + (j : ℝ)) (Or.inl hya.ne')
        refine (hp.const_mul
          (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ) + 1))).congr_deriv ?_
        rw [Real.Gamma_add_one hj_pos.ne']
        field_simp [hj_pos.ne']
      have hd_rem : HasDerivAt (fun t ↦ ∫ s in a..t, R s) (R y) y :=
        intervalIntegral.integral_hasDerivAt_right
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hy.1.le]; exact hR_cont.mono (Icc_subset_Icc_right hy.2.le)))
          ((hR_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          ((hR_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hy))
      have hev : (fun t ↦ ∫ s in a..t, h s) =ᶠ[𝓝 y]
          (fun t ↦ (∑ j ∈ Finset.range (k + 1 + 1),
              (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ) + 1)) *
                (t - a) ^ (α₀ + (j : ℝ))) +
            ∫ s in a..t, R s) :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) fun t ht ↦ hprim_eq t (Ioo_subset_Icc_self ht)
      exact hd_lhs.unique ((hd_sum.add hd_rem).congr_of_eventuallyEq hev)
    have hIoc : ∀ y ∈ Ioc a b, h y =
        (∑ j ∈ Finset.range (k + 1 + 1),
          (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
            (y - a) ^ (α₀ + (j : ℝ) - 1)) + R y := by
      intro y hy
      rcases lt_or_eq_of_le hy.2 with hyb | hyb_eq
      · exact hIoo y ⟨hy.1, hyb⟩
      · rw [hyb_eq]
        have hcont_rhs : ContinuousOn
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (k + 1 + 1),
                (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
                  (t - a) ^ (α₀ + (j : ℝ) - 1)) + R t) (Ioc a b) :=
          (continuousOn_finset_sum_Ioc
            (fun j ↦ iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ)))
            (fun j ↦ α₀ + (j : ℝ) - 1) (Finset.range (k + 1 + 1))).add
            (hR_cont.mono Ioc_subset_Icc_self)
        have hnhds : Ioc a b ∈ 𝓝[<] b :=
          mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self
        have hlim1 : Tendsto h (𝓝[<] b) (𝓝 (h b)) :=
          (hh.continuousOn_Ioc b ⟨hab, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
        have hlim2 : Tendsto
            (fun t : ℝ ↦ (∑ j ∈ Finset.range (k + 1 + 1),
                (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
                  (t - a) ^ (α₀ + (j : ℝ) - 1)) + R t)
            (𝓝[<] b)
            (𝓝 ((∑ j ∈ Finset.range (k + 1 + 1),
                (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
                  (b - a) ^ (α₀ + (j : ℝ) - 1)) + R b)) :=
          (hcont_rhs b ⟨hab, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
        exact tendsto_nhds_unique hlim1 (hlim2.congr'
          (eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun t ht ↦ (hIoo t ht).symm))
    have hR_eq : R τ =
        riemannLiouvilleIntegral α a (riemannLiouvilleDerivOrder (k + 1 + 1) α a h) τ := by
      dsimp only [R]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hev : g =ᶠ[𝓝 s] riemannLiouvilleIntegral (((k + 1 + 1 : ℕ) : ℝ) - α) a h :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2.trans_le hτ.2⟩) fun u hu ↦
          hge (Ioo_subset_Ioc_self hu)
      rw [riemannLiouvilleDerivOrder_def, hev.iteratedDeriv_eq (k + 1 + 1)]
    have hsum_reindex : (∑ j ∈ Finset.range (k + 1 + 1),
          (iteratedDerivWithin j g (Icc a b) a / Real.Gamma (α₀ + (j : ℝ))) *
            (τ - a) ^ (α₀ + (j : ℝ) - 1)) =
        ∑ i ∈ Finset.Icc 1 (k + 1 + 1),
          (iteratedDerivWithin (k + 1 + 1 - i) g (Icc a b) a / Real.Gamma (α - (i : ℝ) + 1)) *
            (τ - a) ^ (α - (i : ℝ)) := by
      refine Finset.sum_bij (fun j _ ↦ k + 1 + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj_lt : j < k + 1 + 1 := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ h_eq
        have h1 : j₁ < k + 1 + 1 := Finset.mem_range.mp hj₁
        have h2 : j₂ < k + 1 + 1 := Finset.mem_range.mp hj₂
        omega
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
        exact ⟨k + 1 + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hj_lt : j < k + 1 + 1 := Finset.mem_range.mp hj
        have hsub1 : k + 1 + 1 - (k + 1 + 1 - j) = j := by omega
        have hcast_i : ((k + 1 + 1 - j : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 - (j : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [hsub1, hcast_i]
        have h1 : α - (((k + 1 : ℕ) : ℝ) + 1 - (j : ℝ)) + 1 = α₀ + (j : ℝ) := by
          dsimp [α₀]; ring
        have h2 : α - (((k + 1 : ℕ) : ℝ) + 1 - (j : ℝ)) = α₀ + (j : ℝ) - 1 := by
          dsimp [α₀]; ring
        rw [h1, h2]
    have hfinal := hIoc τ hτ
    rw [hR_eq, hsum_reindex] at hfinal
    linarith

/-- Arbitrary-order composition of the Riemann–Liouville fractional integral and derivative on
weighted $C^n$ spaces: for $n \ge 1$, $n - 1 < \alpha < n$, $0 \le \eta < 1$,
$h \in C_\eta[a, b]$ with $I_{a^+}^{n - \alpha} h \in C_\eta^n[a, b]$, and $\tau \in (a, b]$,
$(I_{a^+}^\alpha (D_{a^+}^{n, \alpha} h))(\tau) =
h(\tau) - \sum_{i = 1}^{n} \frac{(I_{a^+}^{n - \alpha} h)_{[a, b]}^{(n - i)}(a)}
{\Gamma(\alpha - i + 1)} (\tau - a)^{\alpha - i}$. -/
theorem rlIntegral_rlDerivOrder_of_memWeightedContDiffOn
    {n : ℕ} {α η a b τ : ℝ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ))
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hh : MemWeightedSpace η a b h)
    (hI : MemWeightedContDiffOn n η a b (riemannLiouvilleIntegral ((n : ℝ) - α) a h))
    (hτ : τ ∈ Ioc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleDerivOrder n α a h) τ =
      h τ - ∑ i ∈ Finset.Icc 1 n,
        (iteratedDerivWithin (n - i) (riemannLiouvilleIntegral ((n : ℝ) - α) a h) (Icc a b) a /
          Real.Gamma (α - (i : ℝ) + 1)) * (τ - a) ^ (α - (i : ℝ)) :=
  rlIntegral_rlDerivOrder_of_memWeightedContDiffOn_ext hn hα_lo hα_hi hη0 hη1 hh hI
    (fun _ _ ↦ rfl) hτ

/-- Higher-order Caputo–Volterra right-inverse identity for $h \in AC^n([a, b])$: for $n \ge 1$,
$0 < \alpha < n$, $h \in C^{n - 1}([a, b])$ with $h_{[a, b]}^{(n - 1)} \in AC[a, b]$, and
$\tau \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} h))(\tau) =
h(\tau) - \sum_{k = 0}^{n - 1} \frac{h_{[a, b]}^{(k)}(a)}{k!} (\tau - a)^k$. -/
theorem rlIntegral_caputoDerivOrder_of_acOrder
    {n : ℕ} {α a b τ : ℝ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (hh_cd : ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) h (Icc a b))
    (hh_ac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) h (Icc a b)) a b)
    (hτ : τ ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDerivOrder n α a h) τ =
      h τ - ∑ k ∈ Finset.range n,
        ((τ - a) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc a b) a := by
  rcases hτ.1.eq_or_lt with rfl | haτ
  · rw [riemannLiouvilleIntegral_same]
    have hsum : (∑ k ∈ Finset.range n,
          ((a - a) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc a b) a) = h a := by
      refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
      · intro k _ hk
        rw [sub_self, zero_pow hk, zero_div, zero_mul]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr hn))
      · rw [sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          iteratedDerivWithin_zero]
    rw [hsum, sub_self]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hm_sub] at hh_cd hh_ac
    have hab : a < b := haτ.trans_le hτ.2
    have hm_eq : EqOn (iteratedDerivWithin m h (Icc a τ))
        (iteratedDerivWithin m h (Icc a b)) (Icc a τ) := by
      intro x hx
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset (Icc_subset_Icc_right hτ.2)
          (uniqueDiffOn_Icc haτ) (uniqueDiffOn_Icc hab) hh_cd hx]
    have hh_ac_τ :
        AbsolutelyContinuousOnInterval (iteratedDerivWithin m h (uIcc a τ)) a τ := by
      have hsub : uIcc a τ ⊆ uIcc a b := by
        rw [uIcc_of_le haτ.le, uIcc_of_le hab.le]
        exact Icc_subset_Icc_right hτ.2
      rw [uIcc_of_le haτ.le]
      exact (hh_ac.mono hsub).congr (by rw [uIcc_of_le haτ.le]; exact hm_eq.symm)
    have hh_cd_τ : ContDiffOn ℝ m h (uIcc a τ) := by
      rw [uIcc_of_le haτ.le]
      exact hh_cd.mono (Icc_subset_Icc_right hτ.2)
    have htay := taylor_integral_remainder_of_absolutelyContinuous hh_cd_τ hh_ac_τ
    have hd_ae : deriv (iteratedDerivWithin m h (Icc a b)) =ᵐ[volume.restrict (Ι a b)]
        iteratedDeriv (m + 1) h := by
      rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hev : iteratedDerivWithin m h (Icc a b) =ᶠ[𝓝 s] iteratedDeriv m h :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦
          iteratedDerivWithin_Icc_eq_iteratedDeriv hu
      rw [hev.deriv_eq, iteratedDeriv_succ]
    have hint_dn : IntervalIntegrable (iteratedDeriv (m + 1) h) volume a τ := by
      have hsub : uIcc a τ ⊆ uIcc a b := by
        rw [uIcc_of_le haτ.le, uIcc_of_le hab.le]
        exact Icc_subset_Icc_right hτ.2
      exact (hh_ac.intervalIntegrable_deriv.congr_ae hd_ae).mono_set hsub
    have hcomp := riemannLiouvilleIntegral_comp_of_intervalIntegrable hα0 (sub_pos.mpr hαn)
      (by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
        linarith)
      haτ.le hint_dn
    have hsum_eq : taylorWithinEval h m (uIcc a τ) a τ =
        ∑ k ∈ Finset.range (m + 1),
          ((τ - a) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc a b) a := by
      rw [uIcc_of_le haτ.le, taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset : Icc a τ =ᶠ[𝓝 a] Icc a b := by
        filter_upwards [Iio_mem_nhds haτ] with u hu
        exact ⟨fun h ↦ ⟨h.1, h.2.trans hτ.2⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hu).le⟩⟩
      rw [smul_eq_mul, inv_mul_eq_div, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hset k, ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    have hint_rem : (∫ s in a..τ, ((τ - s) ^ m / (m.factorial : ℝ)) *
          iteratedDerivWithin (m + 1) h (uIcc a τ) s) =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a (iteratedDeriv (m + 1) h) τ := by
      rw [uIcc_of_le haτ.le, intervalIntegral.integral_of_le haτ.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
        Real.Gamma_nat_eq_factorial, smul_eq_mul, iteratedDerivWithin_Icc_eq_iteratedDeriv hs]
    rw [hsum_eq, hint_rem] at htay
    have hlhs : riemannLiouvilleIntegral α a (caputoDerivOrder (m + 1) α a h) τ =
        riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) a (iteratedDeriv (m + 1) h) τ := by
      rw [show caputoDerivOrder (m + 1) α a h =
          riemannLiouvilleIntegral (((m + 1 : ℕ) : ℝ) - α) a (iteratedDeriv (m + 1) h) from
          funext (caputoDerivOrder_def (m + 1) α a h), hcomp, add_sub_cancel]
    rw [hlhs, ← htay]

/-- Higher-order Caputo–Volterra right-inverse identity for $C^n([a, b])$ functions: for $n \ge 1$,
$0 < \alpha < n$, $h \in C^n([a, b])$, and $\tau \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} h))(\tau) =
h(\tau) - \sum_{k = 0}^{n - 1} \frac{h_{[a, b]}^{(k)}(a)}{k!} (\tau - a)^k$. -/
theorem rlIntegral_caputoDerivOrder_of_contDiffOn
    {n : ℕ} {α a b τ : ℝ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (hh : ContDiffOn ℝ n h (Icc a b)) (hτ : τ ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDerivOrder n α a h) τ =
      h τ - ∑ k ∈ Finset.range n,
        ((τ - a) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc a b) a := by
  rcases hτ.1.eq_or_lt with rfl | haτ
  · rw [riemannLiouvilleIntegral_same]
    have hsum : (∑ k ∈ Finset.range n,
          ((a - a) ^ k / (k.factorial : ℝ)) * iteratedDerivWithin k h (Icc a b) a) = h a := by
      refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
      · intro k _ hk
        rw [sub_self, zero_pow hk, zero_div, zero_mul]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr hn))
      · rw [sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
          iteratedDerivWithin_zero]
    rw [hsum, sub_self]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    have hab : a < b := haτ.trans_le hτ.2
    have hh_cd : ContDiffOn ℝ ((m.succ - 1 : ℕ) : WithTop ℕ∞) h (Icc a b) :=
      hh.of_le (by exact_mod_cast Nat.sub_le m.succ 1)
    have hh_succ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      (uniqueDiffOn_Icc hab)).mp hh
    have hh_cd1 : ContDiffOn ℝ 1 (iteratedDerivWithin m h (Icc a b)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact hh_succ.2
    have hh_ac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (m.succ - 1) h (Icc a b))
        a b := by
      simpa only [Nat.succ_sub_one] using hh_cd1.absolutelyContinuousOnInterval
    exact rlIntegral_caputoDerivOrder_of_acOrder hn hα0 hαn hh_cd hh_ac hτ

/-- Global $C^n$ form of `rlIntegral_caputoDerivOrder_of_contDiffOn`: for $n \ge 1$,
$0 < \alpha < n$, $h \in C^n(\mathbb{R})$, and $a \le \tau$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^{n, \alpha} h))(\tau) =
h(\tau) - \sum_{k = 0}^{n - 1} \frac{h^{(k)}(a)}{k!} (\tau - a)^k$. -/
theorem rlIntegral_caputoDerivOrder_of_contDiff
    {n : ℕ} {α a τ : ℝ} {h : ℝ → ℝ}
    (hn : 1 ≤ n) (hα0 : 0 < α) (hαn : α < (n : ℝ))
    (hh : ContDiff ℝ n h) (haτ : a ≤ τ) :
    riemannLiouvilleIntegral α a (caputoDerivOrder n α a h) τ =
      h τ - ∑ k ∈ Finset.range n,
        ((τ - a) ^ k / (k.factorial : ℝ)) * iteratedDeriv k h a := by
  have hmain := rlIntegral_caputoDerivOrder_of_contDiffOn hn hα0 hαn
    hh.contDiffOn (right_mem_Icc.mpr haτ)
  rcases haτ.eq_or_lt with rfl | haτ_lt
  · rw [hmain]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [zero_pow hk]
  · rw [hmain]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
      exact_mod_cast (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc haτ_lt)
      ((hh.of_le hk_le).contDiffAt) (left_mem_Icc.mpr haτ)]

/-- Lower-order Caputo fractional derivative representation under pointwise kernel integrability:
for $0 < \beta < \alpha < 1$, if $h'$ is Riemann–Liouville integrable of order $1 - \alpha$ at
$\tau$, then
$({}^C D_{0^+}^\beta h)(\tau) = (I_{0^+}^{\alpha - \beta} ({}^C D_{0^+}^\alpha h))(\tau)$. -/
theorem caputoDeriv_lower_order_of_integrable
    {α β τ : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hint : RiemannLiouvilleIntegrable (1 - α) 0 (deriv h) τ) :
    caputoDeriv β 0 h τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 h) τ := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_of_le hτ, riemannLiouvilleIntegral_of_le hτ]
  · exact caputoDeriv_eq_riemannLiouvilleIntegral_caputoDeriv hβ hβα hα hτ.le (Or.inr hint)

/-- Lower-order Caputo fractional derivative representation on weighted $C^1$ spaces: for
$0 < \beta < \alpha < 1$, $h \in AC[0, b]$, ${}^C D_{0^+}^\alpha h \in C_{1 - \alpha}^1[0, b]$,
and $\tau \in [0, b]$,
$({}^C D_{0^+}^\beta h)(\tau) = (I_{0^+}^{\alpha - \beta} ({}^C D_{0^+}^\alpha h))(\tau)$. -/
theorem caputoDeriv_lower_order_of_memWeightedContDiffOn
    {α β b τ : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hh : AbsolutelyContinuousOnInterval h 0 b)
    (hcap : MemWeightedContDiffOn 1 (1 - α) 0 b (caputoDeriv α 0 h))
    (hτ : τ ∈ Icc 0 b) :
    caputoDeriv β 0 h τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 h) τ := by
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_of_le le_rfl,
      riemannLiouvilleIntegral_of_le le_rfl]
  · exact ((riemannLiouvilleIntegrable_of_caputoDeriv_memWeightedContDiffOn_of_eqOn
      (hβ.trans hβα) hα (hτ_pos.trans_le hτ.2) hh hcap (fun _ _ ↦ rfl)).2.2.2
      β ⟨hβ, hβα⟩ τ hτ).2

/-- Half-line lower-order Caputo fractional derivative representation on $C_{1 - \alpha}^1$: for
$0 < \beta < \alpha < 1$, $h \in AC[0, \infty)$, and
${}^C D_{0^+}^\alpha h \in C_{1 - \alpha}^1[0, \infty)$,
$({}^C D_{0^+}^\beta h)(\tau) = (I_{0^+}^{\alpha - \beta} ({}^C D_{0^+}^\alpha h))(\tau)$
for every $\tau \in \mathbb{R}$. -/
theorem caputoDeriv_lower_order_of_memWeightedContDiffHalfLine
    {α β τ : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hh : LocallyAbsCont h)
    (hcap : MemWeightedContDiffHalfLine 1 (1 - α) (caputoDeriv α 0 h)) :
    caputoDeriv β 0 h τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 h) τ := by
  rcases le_or_gt τ 0 with hτ | hτ
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_of_le hτ, riemannLiouvilleIntegral_of_le hτ]
  · exact caputoDeriv_lower_order_of_memWeightedContDiffOn hβ hβα hα
      (hh τ hτ) (hcap τ hτ) ⟨hτ.le, le_rfl⟩

/-- Lower-order Caputo fractional derivative representation for $C^1$ functions: for
$0 < \beta < \alpha < 1$, $h \in C^1([0, b])$, and $\tau \in [0, b]$,
$({}^C D_{0^+}^\beta h)(\tau) = (I_{0^+}^{\alpha - \beta} ({}^C D_{0^+}^\alpha h))(\tau)$. -/
theorem caputoDeriv_lower_order_of_contDiffOn
    {α β b τ : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (hh : ContDiffOn ℝ 1 h (Icc 0 b))
    (hτ : τ ∈ Icc 0 b) :
    caputoDeriv β 0 h τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 h) τ := by
  rcases hτ.1.eq_or_lt with rfl | hτ_pos
  · rw [caputoDeriv_def, riemannLiouvilleIntegral_of_le le_rfl,
      riemannLiouvilleIntegral_of_le le_rfl]
  · have hab : 0 < b := hτ_pos.trans_le hτ.2
    have hg_cont : ContinuousOn (derivWithin h (Icc 0 b)) (Icc 0 b) :=
      hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hg_int : RiemannLiouvilleIntegrable (1 - α) 0 (derivWithin h (Icc 0 b)) τ :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα)
        (hg_cont.mono (Icc_subset_Icc_right hτ.2))
    have hint : RiemannLiouvilleIntegrable (1 - α) 0 (deriv h) τ := by
      rw [riemannLiouvilleIntegrable_iff] at hg_int ⊢
      refine hg_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hτ.2))]
    exact caputoDeriv_lower_order_of_integrable hβ hβα hα hint

/-- Almost-everywhere lower-order Caputo fractional derivative representation on `AC[0, b]`: for
$0 < \beta < \alpha < 1$, $b > 0$, and $h \in AC[0, b]$,
$({}^C D_{0^+}^\beta h)(\tau) = (I_{0^+}^{\alpha - \beta} ({}^C D_{0^+}^\alpha h))(\tau)$
for almost every $\tau \in (0, b)$. -/
theorem caputoDeriv_lower_order_ae_of_ac
    {α β b : ℝ} {h : ℝ → ℝ}
    (hβ : 0 < β) (hβα : β < α) (hα : α < 1) (hb : 0 < b)
    (hh : AbsolutelyContinuousOnInterval h 0 b) :
    ∀ᵐ τ ∂(volume.restrict (Ioo 0 b)),
      caputoDeriv β 0 h τ = riemannLiouvilleIntegral (α - β) 0 (caputoDeriv α 0 h) τ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 b)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((p.1 - p.2) ^ (1 - α - 1) / Real.Gamma (1 - α)) * deriv h p.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hd_int : IntegrableOn (deriv h) (Ioo 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hh.intervalIntegrable_deriv
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm : Measurable fun p : ℝ × ℝ ↦
        (p.1 - p.2) ^ (1 - α - 1) / Real.Gamma (1 - α) :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact hm.aestronglyMeasurable.mul
      (hd_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK_slice_s : ∀ s ∈ Ioo 0 b, ∀ τ ∈ Ioo 0 b,
      K (τ, s) = (Ioo s b).indicator
        (fun τ ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * deriv h s) τ := by
    intro s _ τ hτ
    dsimp only [K]
    by_cases hst : s < τ
    · rw [indicator_of_mem (s := S) hst, indicator_of_mem (s := Ioo s b) ⟨hst, hτ.2⟩]
    · rw [indicator_of_notMem (s := S) hst, indicator_of_notMem (s := Ioo s b) fun h ↦ hst h.1]
  have hK_slice_τ : ∀ τ ∈ Ioo 0 b, ∀ s ∈ Ioo 0 b,
      K (τ, s) = (Ioo 0 τ).indicator
        (fun s ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h s) s := by
    intro τ _ s hs
    dsimp only [K]
    by_cases hst : s < τ
    · rw [indicator_of_mem (s := S) hst, indicator_of_mem (s := Ioo 0 τ) ⟨hs.1, hst⟩, smul_eq_mul]
    · rw [indicator_of_notMem (s := S) hst, indicator_of_notMem (s := Ioo 0 τ) fun h ↦ hst h.2]
  have hker_int : ∀ s ∈ Ioo 0 b,
      IntegrableOn (fun τ : ℝ ↦ (τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) (Ioo s b) := by
    intro s hs
    have h0 : IntervalIntegrable (fun τ : ℝ ↦ (τ - s) ^ (1 - α - 1)) volume s b := by
      simpa [sub_self, sub_add_cancel] using
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < 1 - α - 1) (a := 0) (b := b - s)).comp_sub_right s
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp h0).div_const _
  have hker_val : ∀ s ∈ Ioo 0 b,
      (∫ τ in Ioo s b, (τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) =
        ((b - s) ^ (1 - α) / (1 - α)) / Real.Gamma (1 - α) := by
    intro s hs
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
      intervalIntegral.integral_div]
    have hc := intervalIntegral.integral_comp_sub_right
      (fun w : ℝ ↦ w ^ (1 - α - 1)) s (a := s) (b := b)
    simp only [sub_self] at hc
    rw [hc, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - α - 1)),
      show 1 - α - 1 + 1 = 1 - α by ring, Real.zero_rpow h1α.ne', sub_zero]
  let I_ker : ℝ := (b ^ (1 - α) / (1 - α)) / Real.Gamma (1 - α)
  have hI_ker_nn : 0 ≤ I_ker := by positivity
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s b ⊆ Ioo 0 b := Ioo_subset_Ioo_left hs.1.le
      have hint : Integrable
          ((Ioo s b).indicator
            fun τ ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * deriv h s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hker_int s hs).mul_const (deriv h s)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (hK_slice_s s hs τ hτ).symm)
    · have hdom : Integrable (fun s : ℝ ↦ I_ker * |deriv h s|) μ :=
        hd_int.norm.const_mul I_ker
      have hmeas_g : AEStronglyMeasurable
          (fun s : ℝ ↦ (((b - s) ^ (1 - α) / (1 - α)) / Real.Gamma (1 - α)) * |deriv h s|) μ :=
        ((((measurable_const.sub measurable_id).pow_const _).div_const _).div_const
          _).aestronglyMeasurable.mul hd_int.norm.aestronglyMeasurable
      have hg_int : Integrable
          (fun s : ℝ ↦ (((b - s) ^ (1 - α) / (1 - α)) / Real.Gamma (1 - α)) * |deriv h s|) μ := by
        refine hdom.mono' hmeas_g ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2.le
        have hle_pow : (b - s) ^ (1 - α) ≤ b ^ (1 - α) :=
          Real.rpow_le_rpow hbs (sub_le_self b hs.1.le) h1α.le
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
        dsimp only [I_ker]
        gcongr
      refine hg_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s b ⊆ Ioo 0 b := Ioo_subset_Ioo_left hs.1.le
      calc ((((b - s) ^ (1 - α) / (1 - α)) / Real.Gamma (1 - α)) * |deriv h s|)
          = (∫ τ in Ioo s b, (τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * |deriv h s| := by
            rw [hker_val s hs]
        _ = ∫ τ in Ioo s b, ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * |deriv h s| :=
            (integral_mul_const _ _).symm
        _ = ∫ τ, (Ioo s b).indicator
              (fun τ ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) * |deriv h s|) τ ∂μ := by
            rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        _ = ∫ τ, ‖K (τ, s)‖ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [hK_slice_s s hs τ hτ, norm_indicator_eq_indicator_norm]
            by_cases hmem : τ ∈ Ioo s b
            · have hτs : 0 < τ - s := sub_pos.mpr hmem.1
              rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
                abs_of_pos (div_pos (Real.rpow_pos_of_pos hτs _) hG)]
            · simp [indicator_of_notMem hmem]
  have hK_slice : ∀ᵐ τ ∂μ, Integrable (fun s ↦ K (τ, s)) μ :=
    ((integrable_prod_iff hK_meas).mp hK_int).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hK_slice] with τ hτ hτ_int
  have hrl_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv h) τ := by
    rw [riemannLiouvilleIntegrable_iff]
    have hsub : Ioo 0 τ ⊆ Ioo 0 b := Ioo_subset_Ioo_right hτ.2.le
    have hind : Integrable
        ((Ioo 0 τ).indicator
          (fun s ↦ ((τ - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv h s)) μ :=
      hτ_int.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hK_slice_τ τ hτ s hs)
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsub] at hind
    exact hind
  exact caputoDeriv_lower_order_of_integrable hβ hβα hα hrl_int

end Composition

/-! ### 4. Asymptotic $L^1$ Mean and Repaired Caputo L'Hôpital Rule -/

section Asymptotics

/-- Large-time fractional integral scaling limit: for $\alpha > 0$ and $f \in L^1((0, \infty))$,
$\lim_{\tau \to \infty} \frac{1}{\tau^\alpha} (I_{0^+}^{\alpha + 1} f)(\tau) =
\frac{1}{\Gamma(\alpha + 1)} \int_{(0, \infty)} f(s)\,\mathrm{d}s$. -/
theorem tendsto_rlIntegral_add_one_div_rpow
    {α : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun τ : ℝ ↦ riemannLiouvilleIntegral (α + 1) 0 f τ / τ ^ α)
      atTop (𝓝 ((∫ s in Ioi 0, f s) / Real.Gamma (α + 1))) :=
  tendsto_riemannLiouvilleIntegral_add_one_div_rpow hα hf

/-- Repaired Caputo fractional L'Hôpital rule: for $0 < \alpha < 1$, $0 \le \eta < 1$,
$x \in AC[0, \infty)$, and ${}^C D_{0^+}^\alpha x \in C_\eta^1[0, \infty)$, if
$\lim_{\tau \to \infty} ({}^C D_{0^+}^\alpha x)(\tau) = L$, then
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} = \frac{L}{\Gamma(1 + \alpha)}$. -/
theorem tendsto_div_rpow_of_tendsto_caputoDeriv
    {α η L : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hx : LocallyAbsCont x)
    (hcap : MemWeightedContDiffHalfLine 1 η (caputoDeriv α 0 x))
    (hlim : Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α))) :=
  tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContDiffOn
    hα0 hα1 hη0 hη1 hx hcap hlim

/-- Weighted-continuous version of the repaired Caputo fractional L'Hôpital rule: for
$0 < \alpha < 1$, $0 \le \eta < 1$, $x \in AC[0, \infty)$, and
${}^C D_{0^+}^\alpha x \in C_\eta[0, \infty)$, if
$\lim_{\tau \to \infty} ({}^C D_{0^+}^\alpha x)(\tau) = L$, then
$\lim_{\tau \to \infty} \frac{x(\tau)}{\tau^\alpha} = \frac{L}{\Gamma(1 + \alpha)}$. -/
theorem tendsto_div_rpow_of_tendsto_caputoDeriv_of_memWeightedContinuousHalfLine
    {α η L : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hx : LocallyAbsCont x)
    (hcap : MemWeightedContinuousHalfLine η (caputoDeriv α 0 x))
    (hlim : Tendsto (caputoDeriv α 0 x) atTop (𝓝 L)) :
    Tendsto (fun τ : ℝ ↦ x τ / τ ^ α) atTop (𝓝 (L / Real.Gamma (1 + α))) :=
  MeasureTheory.tendsto_div_rpow_of_tendsto_caputoDeriv hα0 hα1 hη0 hη1 hx hcap hlim

end Asymptotics

end Papers.arxiv_2011_09562
