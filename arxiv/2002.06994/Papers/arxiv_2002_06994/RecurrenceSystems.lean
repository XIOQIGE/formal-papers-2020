module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Separating Bohr denseness
from measurable recurrence", arXiv:2002.06994 (published in Discrete Analysis, 2021:9, 20pp,
DOI: 10.19086/da.26859), https://arxiv.org/abs/2002.06994. Original paper copyright (c) 2020-2021
John T. Griesmer, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Dynamics.LatticeDensity.ShiftSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Measure-Preserving Systems, $\delta$-Nonrecurrence, and Rohlin Tower Extensions

This module develops the ergodic-theoretic and combinatorial foundations of $\delta$-nonrecurrence
and measurable recurrence for subsets of $\mathbb{Z}$, following Griesmer (`arXiv:2002.06994v3`):

1. **Integer iterates of invertible measurable transformations** (`zpow`): group
   powers $T^n : X \simeq^{\mathrm{m}} X$ ($n \in \mathbb{Z}$) with direct-image recurrence sets
   $D \cap T^n D$ (`(zpow T n) '' D`).
2. **Upper Banach density bridge and $\delta$-nonrecurrence** (`IsDeltaNonrecurrent`):
   identification of `Dynamics.upperBanachDensityInt` with
   $\limsup_{n \to \infty} \sup_{k \in \mathbb{Z}} |A \cap \{k + 1, \dots, k + n\}| / n$, the
   exact density $d^*(2\mathbb{Z}) = 1 / 2$, and $\delta$-nonrecurrence of the odd integers for
   every $\delta < 1 / 2$.
3. **Measurable recurrence and correspondence principles** (`IsMeasurableRecurrenceSet`,
   `exists_measurePreserving_of_upperBanachDensityInt`,
   `exists_set_upperBanachDensityInt_ge_measureReal`,
   `isDeltaNonrecurrent_iff_exists_measurePreserving`,
   `isDeltaNonrecurrent_iff_forall_interval_card_ge`,
   `exists_measurePreserving_iff_forall_interval_card_ge`): forward Furstenberg correspondence
   on the binary shift orbit closure, converse correspondence via the pointwise ergodic theorem,
   and finite-interval density equivalence, yielding the three-way characterization of
   $\delta$-nonrecurrence (Lemma 2.1) and measurable recurrence.
4. **Finite-subset compactness for $\delta$-nonrecurrence**
   (`isDeltaNonrecurrent_of_forall_finite_subset`): if $\delta < \delta'$ and every finite
   subset of $S \subseteq \mathbb{Z}$ is $\delta'$-nonrecurrent, then $S$ is $\delta$-nonrecurrent,
   proved via weak-$*$ compactness of shift-invariant probability measures on $2^{\mathbb{Z}}$.
5. **Rohlin towers and pair-extension of $\delta$-nonrecurrent sets** (`IsRohlinTower`,
   `RohlinWitnessesDeltaNonrecurrence`,
   `isDeltaNonrecurrent_union_add_of_rohlinTower`): extending a $\delta$-nonrecurrent set
   $S$ to $S \cup (S + S')$ along nested Rohlin towers $E \subseteq E'$ with
   $S' = \{n \in \mathbb{Z} \mid T^n E \subseteq E'\}$.
6. **Finite-interval witnesses and elementary nonrecurrence closure**
   (`exists_interval_subset_of_isDeltaNonrecurrent`,
   `exists_prime_interval_subset_of_isDeltaNonrecurrent`,
   `not_isMeasurableRecurrenceSet_union`,
   `not_isMeasurableRecurrenceSet_diff_zero_of_finite`).

## Main declarations

- `zpow`, `measurePreserving_zpow`,
  `image_zpow_eq_preimage`, `measure_image_zpow`,
  `measureReal_image_zpow`: integer iterates of measurable self-equivalences and
  measure preservation of direct images $T^n D$.
- `bddAbove_range_ncard_inter_Ioc_div`,
  `Dynamics.upperBanachDensityInt_eq_limsup_sup`, `even_upperBanachDensityInt`,
  `IsDeltaNonrecurrent`, `odd_isDeltaNonrecurrent`: upper Banach density
  $\limsup$-$\sup$ formula, $d^*(2\mathbb{Z}) = 1 / 2$, and $\delta$-nonrecurrence of odd integers.
- `IsMeasurableRecurrenceSet`,
  `exists_measurePreserving_of_upperBanachDensityInt`,
  `exists_point_tendsto_hitting_density_ge_measureReal`,
  `exists_set_upperBanachDensityInt_ge_measureReal`,
  `isDeltaNonrecurrent_iff_exists_measurePreserving`,
  `isDeltaNonrecurrent_iff_forall_interval_card_ge`,
  `exists_measurePreserving_iff_forall_interval_card_ge`,
  `not_isMeasurableRecurrenceSet_iff_isDeltaNonrecurrent_zero`: measurable recurrence and
  dynamical/interval correspondence principles (Lemma 2.1).
- `isDeltaNonrecurrent_of_forall_finite_subset`: compactness of $\delta$-nonrecurrence
  from finite subsets.
- `IsRohlinTower`, `RohlinWitnessesDeltaNonrecurrence`,
  `RohlinWitnessesDeltaNonrecurrence.isDeltaNonrecurrent`,
  `isDeltaNonrecurrent_add_of_rohlinTower`,
  `isDeltaNonrecurrent_union_add_of_rohlinTower`: Rohlin towers and extension of
  $\delta$-nonrecurrent sets by nested tower return sets.
- `exists_interval_subset_of_isDeltaNonrecurrent`,
  `exists_prime_interval_subset_of_isDeltaNonrecurrent`: finite-interval and prime-length
  realizations of $\delta$-nonrecurrence.
- `not_isMeasurableRecurrenceSet_union`,
  `not_isMeasurableRecurrenceSet_diff_zero_of_finite`: closure of measurable nonrecurrence
  under binary unions and punctured finite sets.

## Source correspondence

Corresponds to `griesmer2021.tex` (`arXiv:2002.06994v3`,
published in *Discrete Analysis*, 2021:9, 20pp):
- Section 1.1 (lines 125–143): `Dynamics.upperBanachDensityInt_eq_limsup_sup`,
  `IsDeltaNonrecurrent`.
- Section 2.1 (`\label{sec:Systems}`, lines 171–175): `zpow`, `IsMeasurableRecurrenceSet`,
  `exists_measurePreserving_of_upperBanachDensityInt`,
  `exists_set_upperBanachDensityInt_ge_measureReal`.
- Lemma 2.1 (`\label{lem:nonrecurrenceForms}`, lines 177–187 and Section 9 `\label{sec:Appendix}`,
  lines 748–790): `isDeltaNonrecurrent_iff_exists_measurePreserving`,
  `isDeltaNonrecurrent_iff_forall_interval_card_ge`,
  `exists_measurePreserving_iff_forall_interval_card_ge`,
  `not_isMeasurableRecurrenceSet_iff_isDeltaNonrecurrent_zero`.
- Lemma 2.2 (`\label{lem:DensityCompactness}`, lines 191–193 and Section 9 `\label{sec:Appendix}`,
  lines 792–800): `isDeltaNonrecurrent_of_forall_finite_subset`.
- Sections 2.2–2.3 and Lemma 2.3 (`\label{lem:RohlinExtend}`, lines 197–233): `IsRohlinTower`,
  `RohlinWitnessesDeltaNonrecurrence`, `RohlinWitnessesDeltaNonrecurrence.isDeltaNonrecurrent`,
  `isDeltaNonrecurrent_add_of_rohlinTower`, `isDeltaNonrecurrent_union_add_of_rohlinTower`.
- Example 3.1 (`\label{ex:Odd}`, density part, lines 263–265): `even_upperBanachDensityInt`,
  `odd_isDeltaNonrecurrent`.
- Lemma 4.5 (`\label{lem:WitnessesExist}`, lines 380–388):
  `exists_interval_subset_of_isDeltaNonrecurrent`,
  `exists_prime_interval_subset_of_isDeltaNonrecurrent`.
- Lemma 4.6 (`\label{lem:Elementary}`, lines 420–427): `not_isMeasurableRecurrenceSet_union`,
  `not_isMeasurableRecurrenceSet_diff_zero_of_finite`.

## Formalization notes

- Lemma 2.1 (`\label{lem:nonrecurrenceForms}`), Lemma 2.2 (`\label{lem:DensityCompactness}`),
  Lemma 2.3 (`\label{lem:RohlinExtend}`), and Lemma 4.5 (`\label{lem:WitnessesExist}`) hold for
  arbitrary real $\delta$ without restricting to $\delta \ge 0$ or $\delta > 0$, and Lemma 2.3
  holds without requiring $S$ to be finite. In Lemma 2.1(i), the notation typo
  $\mu(D \cap T^s D) = \varnothing$ is formalized as set disjointness $D \cap T^s D = \varnothing$
  with explicit measurability of $D$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Integer Iterates of Invertible Measurable Transformations -/

namespace Papers.arxiv_2002_06994

open Dynamics


section Iterates

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The $n$-th integer iterate $T^n : X \simeq^{\mathrm{m}} X$ of a measurable self-equivalence
$T : X \simeq^{\mathrm{m}} X$, defined via the permutation group power
`(T.toEquiv : Equiv.Perm X) ^ n`. -/
def zpow (T : X ≃ᵐ X) (n : ℤ) : X ≃ᵐ X where
  toEquiv := (T.toEquiv : Equiv.Perm X) ^ n
  measurable_toFun := by
    cases n with
    | ofNat k =>
        change Measurable (((T.toEquiv : Equiv.Perm X) ^ k : Equiv.Perm X) : X → X)
        rw [Equiv.Perm.coe_pow]; exact T.measurable.iterate k
    | negSucc k =>
        change Measurable ((((T.toEquiv : Equiv.Perm X)⁻¹) ^ (k + 1) : Equiv.Perm X) : X → X)
        rw [Equiv.Perm.coe_pow]; exact T.symm.measurable.iterate (k + 1)
  measurable_invFun := by
    change Measurable ((((T.toEquiv : Equiv.Perm X) ^ n)⁻¹ : Equiv.Perm X) : X → X)
    rw [← _root_.zpow_neg]
    cases -n with
    | ofNat k =>
        change Measurable (((T.toEquiv : Equiv.Perm X) ^ k : Equiv.Perm X) : X → X)
        rw [Equiv.Perm.coe_pow]; exact T.measurable.iterate k
    | negSucc k =>
        change Measurable ((((T.toEquiv : Equiv.Perm X)⁻¹) ^ (k + 1) : Equiv.Perm X) : X → X)
        rw [Equiv.Perm.coe_pow]; exact T.symm.measurable.iterate (k + 1)

/-- Underlying permutation identity for `zpow`. -/
lemma zpow_def (T : X ≃ᵐ X) (n : ℤ) :
    (zpow T n).toEquiv = ((T.toEquiv : Equiv.Perm X) ^ n : Equiv.Perm X) := rfl

@[simp, grind =]
theorem toEquiv_zpow (T : X ≃ᵐ X) (n : ℤ) :
    (zpow T n).toEquiv = ((T.toEquiv : Equiv.Perm X) ^ n : Equiv.Perm X) := rfl

@[simp, grind =]
theorem zpow_zero (T : X ≃ᵐ X) : zpow T 0 = MeasurableEquiv.refl X := by ext x; rfl

@[simp, grind =]
theorem zpow_one (T : X ≃ᵐ X) : zpow T 1 = T :=
  MeasurableEquiv.toEquiv_injective (_root_.zpow_one (T.toEquiv : Equiv.Perm X))

@[simp, grind =]
theorem zpow_neg_one (T : X ≃ᵐ X) : zpow T (-1) = T.symm :=
  MeasurableEquiv.toEquiv_injective (_root_.zpow_neg_one (T.toEquiv : Equiv.Perm X))

@[simp, grind =]
theorem zpow_natCast_apply (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    zpow T (n : ℤ) x = (T^[n]) x := by
  change (((T.toEquiv : Equiv.Perm X) ^ (n : ℤ) : Equiv.Perm X) : X → X) x = (T^[n]) x
  rw [_root_.zpow_natCast, Equiv.Perm.coe_pow]; rfl

/-- Group law for integer iterates of a measurable self-equivalence:
$T^{m + n} = T^n \mathbin{\mathrm{trans}} T^m$. -/
theorem zpow_add (T : X ≃ᵐ X) (m n : ℤ) :
    zpow T (m + n) = (zpow T n).trans (zpow T m) := by
  apply MeasurableEquiv.toEquiv_injective
  change (T.toEquiv : Equiv.Perm X) ^ (m + n) =
    ((T.toEquiv : Equiv.Perm X) ^ m) * ((T.toEquiv : Equiv.Perm X) ^ n)
  exact _root_.zpow_add (T.toEquiv : Equiv.Perm X) m n

/-- Pointwise addition law for `zpow`: $T^{m + n}(x) = T^m(T^n(x))$. -/
theorem zpow_add_apply (T : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpow T (m + n) x = zpow T m (zpow T n x) := by rw [zpow_add]; rfl

@[simp, grind =]
theorem zpow_apply_zpow_apply (T : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpow T m (zpow T n x) = zpow T (m + n) x := (zpow_add_apply T m n x).symm

/-- Pointwise subtraction law for `zpow`: $T^{m - n}(x) = T^m(T^{-n}(x))$. -/
theorem zpow_sub_apply (T : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpow T (m - n) x = zpow T m (zpow T (-n) x) := by rw [sub_eq_add_neg, zpow_add_apply]

/-- Inversion law for `zpow`: $T^{-n} = (T^n)^{-1}$. -/
theorem zpow_neg (T : X ≃ᵐ X) (n : ℤ) : zpow T (-n) = (zpow T n).symm := by
  apply MeasurableEquiv.toEquiv_injective
  change (T.toEquiv : Equiv.Perm X) ^ (-n) = ((T.toEquiv : Equiv.Perm X) ^ n)⁻¹
  exact _root_.zpow_neg (T.toEquiv : Equiv.Perm X) n

@[simp, grind =]
theorem symm_zpow (T : X ≃ᵐ X) (n : ℤ) : (zpow T n).symm = zpow T (-n) := (zpow_neg T n).symm

@[simp, grind =]
theorem zpow_symm (T : X ≃ᵐ X) (n : ℤ) : zpow T.symm n = zpow T (-n) := by
  apply MeasurableEquiv.toEquiv_injective
  change ((T.toEquiv : Equiv.Perm X)⁻¹) ^ n = (T.toEquiv : Equiv.Perm X) ^ (-n)
  rw [inv_zpow, ← _root_.zpow_neg]

/-- Direct-image versus preimage identity for `zpow`:
$T^n(D) = (T^{-n})^{-1}(D)$. -/
theorem image_zpow_eq_preimage (T : X ≃ᵐ X) (n : ℤ) (D : Set X) :
    (zpow T n) '' D = (zpow T (-n)) ⁻¹' D := by
  rw [(zpow T n).image_eq_preimage_symm, symm_zpow]

/-- Addition law for direct images under `zpow`:
$T^{m + n}(D) = T^m(T^n(D))$. -/
theorem image_zpow_add (T : X ≃ᵐ X) (m n : ℤ) (D : Set X) :
    (zpow T (m + n)) '' D = (zpow T m) '' ((zpow T n) '' D) := by
  ext x; simp only [Set.mem_image, exists_exists_and_eq_and, zpow_apply_zpow_apply]

@[simp, grind =]
theorem image_zpow_image_zpow (T : X ≃ᵐ X) (m n : ℤ) (D : Set X) :
    (zpow T m) '' ((zpow T n) '' D) = (zpow T (m + n)) '' D := (image_zpow_add T m n D).symm

@[simp, grind =]
theorem prodCongr_zpow (T₁ : X ≃ᵐ X) (T₂ : Y ≃ᵐ Y) (n : ℤ) :
    zpow (T₁.prodCongr T₂) n = (zpow T₁ n).prodCongr (zpow T₂ n) := by
  induction n with
  | zero => ext ⟨x, y⟩ <;> rfl
  | succ k ih =>
      rw [zpow_add, zpow_add, zpow_add, ih, zpow_one, zpow_one, zpow_one]; ext ⟨x, y⟩ <;> rfl
  | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_add, ih, zpow_neg_one, zpow_neg_one,
        zpow_neg_one]; ext ⟨x, y⟩ <;> rfl

/-- Direct images of measurable sets under `zpow` are measurable. -/
theorem measurableSet_image_zpow {D : Set X} (hD : MeasurableSet D) (T : X ≃ᵐ X)
    (n : ℤ) : MeasurableSet ((zpow T n) '' D) := (zpow T n).measurableSet_image.mpr hD

end Iterates

section MeasurePreservingIterates

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}

/-- Every integer iterate `zpow T n` of a measure-preserving measurable equivalence preserves
`μ`. -/
theorem measurePreserving_zpow (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (zpow T n) μ μ := by
  induction n with
  | zero => rw [zpow_zero]; exact MeasurePreserving.id μ
  | succ k ih => rw [zpow_add, zpow_one]; exact hT.trans ih
  | pred k ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; exact (hT.symm T).trans ih

/-- Measure invariance of direct images $T^n(D)$ under a measure-preserving measurable
equivalence. -/
@[simp, grind =]
theorem measure_image_zpow (hT : MeasurePreserving T μ μ) (n : ℤ) (D : Set X) :
    μ ((zpow T n) '' D) = μ D :=
  (image_zpow_eq_preimage T n D).symm ▸ (measurePreserving_zpow hT (-n)).measure_preimage_equiv D

/-- Real-measure invariance of direct images $T^n(D)$ under a measure-preserving measurable
equivalence. -/
@[simp, grind =]
theorem measureReal_image_zpow (hT : MeasurePreserving T μ μ) (n : ℤ) (D : Set X) :
    μ.real ((zpow T n) '' D) = μ.real D := by simp [Measure.real, measure_image_zpow hT n D]

end MeasurePreservingIterates


/-! ### 2. Upper Banach Density Bridge and $\delta$-Nonrecurrence -/


section UpperBanachDensityBridge

private lemma ncard_inter_Ioc_eq_intIntervalCount (A : Set ℤ) (k : ℤ) (n : ℕ) :
    (A ∩ Set.Ioc k (k + (n : ℤ))).ncard = intIntervalCount A (k + 1) n := by
  have heq : Set.Ioc k (k + (n : ℤ)) = Set.Ico (k + 1) (k + 1 + (n : ℤ)) := by
    ext m; simp only [Set.mem_Ioc, Set.mem_Ico]; omega
  rw [heq, intIntervalCount_eq_ncard]

/-- For every subset $A \subseteq \mathbb{Z}$ and window length $n \in \mathbb{N}$, the shifted
window densities $|A \cap \{k + 1, \dots, k + n\}| / n$ are bounded above by $1$. -/
theorem bddAbove_range_ncard_inter_Ioc_div (A : Set ℤ) (n : ℕ) :
    BddAbove (Set.range fun k : ℤ ↦ ((A ∩ Set.Ioc k (k + (n : ℤ))).ncard : ℝ) / (n : ℝ)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hle : (A ∩ Set.Ioc k (k + (n : ℤ))).ncard ≤ n :=
      (ncard_inter_Ioc_eq_intIntervalCount A k n).symm ▸ intIntervalCount_le A (k + 1) n
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hle)

private lemma iSup_ncard_inter_Ioc_div_eq (A : Set ℤ) (n : ℕ) :
    (⨆ k : ℤ, (((A ∩ Set.Ioc k (k + (n : ℤ))).ncard : ℝ) / (n : ℝ))) =
      (maxIntIntervalCount A n : ℝ) / (n : ℝ) := by
  refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
  · rw [ncard_inter_Ioc_eq_intIntervalCount]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (intIntervalCount_le_maxIntIntervalCount A (k + 1) n)) (Nat.cast_nonneg n)
  · obtain ⟨a, ha⟩ := exists_intIntervalCount_eq_maxIntIntervalCount A n
    have hval : (((A ∩ Set.Ioc (a - 1) (a - 1 + (n : ℤ))).ncard : ℝ) / (n : ℝ)) =
        (maxIntIntervalCount A n : ℝ) / (n : ℝ) := by
      rw [ncard_inter_Ioc_eq_intIntervalCount, sub_add_cancel, ha]
    exact hval ▸ le_ciSup (bddAbove_range_ncard_inter_Ioc_div A n) (a - 1)

/-- Fekete convergence of $\sup_{k \in \mathbb{Z}} |A \cap \{k + 1, \dots, k + n\}| / n$ to
`upperBanachDensityInt A` as $n \to \infty$, providing both `IsBoundedUnder` and
`IsCoboundedUnder` witnesses for `Filter.limsup`. -/
theorem tendsto_iSup_ncard_inter_Ioc_div (A : Set ℤ) :
    Tendsto (fun n : ℕ ↦ ⨆ k : ℤ, (((A ∩ Set.Ioc k (k + (n : ℤ))).ncard : ℝ) / (n : ℝ)))
      atTop (𝓝 (upperBanachDensityInt A)) := by
  simp_rw [iSup_ncard_inter_Ioc_div_eq]; exact tendsto_maxIntIntervalCount_div A

/-- Upper Banach density on $\mathbb{Z}$ agrees with the $\limsup$-$\sup$ formula
$d^*(A) = \limsup_{n \to \infty} \sup_{k \in \mathbb{Z}} |A \cap \{k + 1, \dots, k + n\}| / n$. -/
theorem upperBanachDensityInt_eq_limsup_sup (A : Set ℤ) :
    upperBanachDensityInt A =
      Filter.limsup (fun n : ℕ ↦ ⨆ k : ℤ, (((A ∩ Set.Ioc k (k + n)).ncard : ℝ) / (n : ℝ)))
        Filter.atTop :=
  (tendsto_iSup_ncard_inter_Ioc_div A).limsup_eq.symm

private lemma intIntervalCount_even_two_mul (a : ℤ) (m : ℕ) :
    intIntervalCount {n : ℤ | Even n} a (2 * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.mul_succ, intIntervalCount_add, ih]
      suffices intIntervalCount {n : ℤ | Even n} (a + ↑(2 * m)) 2 = 1 by rw [this]
      classical
      set b : ℤ := a + ↑(2 * m)
      rw [intIntervalCount_def]
      have hpair : Finset.Ico b (b + (2 : ℕ)) = {b, b + 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hpair, Finset.filter_insert, Finset.filter_singleton]
      by_cases hb : Even b
      · have hnb : ¬ Even (b + 1) := by rw [Int.even_add_one, not_not]; exact hb
        simp [hb, hnb]
      · simp [hb, Int.even_add_one.mpr hb]

/-- The set $2\mathbb{Z}$ of even integers has upper Banach density $1 / 2$. -/
theorem even_upperBanachDensityInt :
    upperBanachDensityInt {n : ℤ | Even n} = 1 / 2 := by
  have hmax : ∀ m : ℕ, maxIntIntervalCount {n : ℤ | Even n} (2 * m) = m := fun m ↦ by
    rw [maxIntIntervalCount_def]
    refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦
        ha ▸ (intIntervalCount_even_two_mul a m).le) ?_
    have hle := intIntervalCount_le_maxIntIntervalCount {n : ℤ | Even n} 0 (2 * m)
    rwa [intIntervalCount_even_two_mul, maxIntIntervalCount_def] at hle
  have hsubseq : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id_eq]; omega) tendsto_id
  have hlim1 : Tendsto (fun m : ℕ ↦ (maxIntIntervalCount {n : ℤ | Even n} (2 * (m + 1)) : ℝ) /
      ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 (upperBanachDensityInt {n : ℤ | Even n})) :=
    (tendsto_maxIntIntervalCount_div {n : ℤ | Even n}).comp hsubseq
  have hconst : (fun m : ℕ ↦ (maxIntIntervalCount {n : ℤ | Even n} (2 * (m + 1)) : ℝ) /
      ((2 * (m + 1) : ℕ) : ℝ)) = fun _ ↦ (1 / 2 : ℝ) := by
    ext m; rw [hmax (m + 1)]; have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  exact tendsto_nhds_unique (hconst ▸ hlim1) tendsto_const_nhds

end UpperBanachDensityBridge

section DeltaNonrecurrence

/-- A subset $S \subseteq \mathbb{Z}$ is $\delta$-nonrecurrent if there exists a subset
$A \subseteq \mathbb{Z}$ with upper Banach density $d^*(A) > \delta$ such that
$(A - A) \cap S = \varnothing$. -/
def IsDeltaNonrecurrent (δ : ℝ) (S : Set ℤ) : Prop :=
  ∃ A : Set ℤ, δ < upperBanachDensityInt A ∧ Disjoint (A - A) S

/-- Definitional expansion of `IsDeltaNonrecurrent`. -/
lemma isDeltaNonrecurrent_def (δ : ℝ) (S : Set ℤ) :
    IsDeltaNonrecurrent δ S = (∃ A : Set ℤ, δ < upperBanachDensityInt A ∧ Disjoint (A - A) S) := rfl

@[simp, grind =]
lemma isDeltaNonrecurrent_iff {δ : ℝ} {S : Set ℤ} :
    IsDeltaNonrecurrent δ S ↔ ∃ A : Set ℤ, δ < upperBanachDensityInt A ∧ Disjoint (A - A) S :=
  Iff.rfl

/-- Monotonicity of `IsDeltaNonrecurrent` in the threshold: if $S$ is $\delta_2$-nonrecurrent and
$\delta_1 \le \delta_2$, then $S$ is $\delta_1$-nonrecurrent. -/
theorem IsDeltaNonrecurrent.mono_left {δ₁ δ₂ : ℝ} {S : Set ℤ}
    (h : IsDeltaNonrecurrent δ₂ S) (hδ : δ₁ ≤ δ₂) : IsDeltaNonrecurrent δ₁ S :=
  let ⟨A, hA, hdisj⟩ := h; ⟨A, hδ.trans_lt hA, hdisj⟩

/-- Antitonicity of `IsDeltaNonrecurrent` under subset inclusion: every subset of a
$\delta$-nonrecurrent set is $\delta$-nonrecurrent. -/
theorem IsDeltaNonrecurrent.anti_right {δ : ℝ} {S₁ S₂ : Set ℤ}
    (h : IsDeltaNonrecurrent δ S₂) (hS : S₁ ⊆ S₂) : IsDeltaNonrecurrent δ S₁ :=
  let ⟨A, hA, hdisj⟩ := h; ⟨A, hA, hdisj.mono_right hS⟩

/-- Every $\delta$-nonrecurrent set with $\delta \ge 0$ avoids $0$. -/
theorem IsDeltaNonrecurrent.zero_notMem {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℤ}
    (h : IsDeltaNonrecurrent δ S) : (0 : ℤ) ∉ S := by
  obtain ⟨A, hA, hdisj⟩ := h
  have hne : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, upperBanachDensityInt_empty] at hA
    exact lt_irrefl 0 (lt_of_le_of_lt hδ hA)
  exact let ⟨a, ha⟩ := hne; Set.disjoint_left.mp hdisj ⟨a, ha, a, ha, sub_self a⟩

/-- For every $\delta < 1 / 2$, the set $2\mathbb{Z} + 1$ of odd integers is
$\delta$-nonrecurrent, witnessed by $A = 2\mathbb{Z}$. -/
theorem odd_isDeltaNonrecurrent {δ : ℝ} (hδ : δ < 1 / 2) :
    IsDeltaNonrecurrent δ {n : ℤ | Odd n} := by
  refine ⟨{n : ℤ | Even n}, even_upperBanachDensityInt ▸ hδ, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ ⟨l, hl⟩; dsimp only at hl; omega

end DeltaNonrecurrence

/-! ### 3. Measurable Recurrence and Dynamical Correspondence Principles -/

section MeasurableRecurrence

/-- A subset $S \subseteq \mathbb{Z}$ is a set of measurable recurrence if for every probability
space $(X, \mu)$, every measure-preserving invertible transformation $T : X \simeq^{\mathrm{m}} X$,
and every measurable set $D \subseteq X$ with $\mu(D) > 0$, there exists $n \in S$ such that
$D \cap T^n D \neq \varnothing$. -/
def IsMeasurableRecurrenceSet (S : Set ℤ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
    MeasurePreserving T μ μ →
    ∀ D : Set X, MeasurableSet D → 0 < μ D → ∃ n ∈ S, (D ∩ (zpow T n) '' D).Nonempty

/-- Definitional expansion of `IsMeasurableRecurrenceSet`. -/
lemma isMeasurableRecurrenceSet_def (S : Set ℤ) :
    IsMeasurableRecurrenceSet S =
      (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
        MeasurePreserving T μ μ →
        ∀ D : Set X, MeasurableSet D → 0 < μ D → ∃ n ∈ S, (D ∩ (zpow T n) '' D).Nonempty) := rfl

@[simp, grind =]
lemma isMeasurableRecurrenceSet_iff {S : Set ℤ} :
    IsMeasurableRecurrenceSet S ↔
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X),
        MeasurePreserving T μ μ →
        ∀ D : Set X, MeasurableSet D → 0 < μ D → ∃ n ∈ S, (D ∩ (zpow T n) '' D).Nonempty := Iff.rfl

/-- Supersets of measurable recurrence sets are measurable recurrence sets. -/
theorem IsMeasurableRecurrenceSet.mono {S T : Set ℤ}
    (hS : IsMeasurableRecurrenceSet S) (hST : S ⊆ T) : IsMeasurableRecurrenceSet T :=
  fun X _ μ _ φ hφ D hD hμD ↦
    let ⟨n, hnS, hne⟩ := hS X μ φ hφ D hD hμD; ⟨n, hST hnS, hne⟩

private noncomputable def orbitShiftHomeomorph (E : Set (Fin 1 → ℤ)) :
    orbitClosure E ≃ₜ orbitClosure E where
  toFun x := (fun _ : Fin 1 ↦ (1 : ℤ)) +ᵥ x
  invFun x := (fun _ : Fin 1 ↦ (-1 : ℤ)) +ᵥ x
  left_inv x := by
    dsimp only; rw [vadd_vadd, show (fun _ : Fin 1 ↦ (-1 : ℤ)) + (fun _ ↦ 1) = 0 by ext; simp,
      zero_vadd]
  right_inv x := by
    dsimp only; rw [vadd_vadd, show (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = 0 by ext; simp,
      zero_vadd]
  continuous_toFun := continuous_const_vadd _
  continuous_invFun := continuous_const_vadd _

private lemma orbitShift_zpow_apply (E : Set (Fin 1 → ℤ)) (n : ℤ) (x : orbitClosure E) :
    zpow (orbitShiftHomeomorph E).toMeasurableEquiv n x = (fun _ : Fin 1 ↦ n) +ᵥ x := by
  induction n with
  | zero => exact (zero_vadd (Fin 1 → ℤ) x).symm
  | succ k ih =>
      rw [add_comm, zpow_add_apply, zpow_one, ih]
      change (fun _ : Fin 1 ↦ (1 : ℤ)) +ᵥ ((fun _ : Fin 1 ↦ (k : ℤ)) +ᵥ x) = _
      rw [vadd_vadd]; rfl
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add_apply, zpow_neg_one, ih]
      change (fun _ : Fin 1 ↦ (-1 : ℤ)) +ᵥ ((fun _ : Fin 1 ↦ -(k : ℤ)) +ᵥ x) = _
      rw [vadd_vadd]; rfl

private lemma orbitClosure_correspondence_one (A : Set ℤ) :
    let E : Set (Fin 1 → ℤ) := {v : Fin 1 → ℤ | v 0 ∈ A}
    ∃ ν : Measure (orbitClosure E),
      IsProbabilityMeasure ν ∧
      MeasurePreserving (orbitShiftHomeomorph E).toMeasurableEquiv ν ν ∧
      ν.real (originCylinder E) = upperBanachDensityInt A ∧
      {n : ℤ | (originCylinder E ∩
        (zpow (orbitShiftHomeomorph E).toMeasurableEquiv n) '' originCylinder E).Nonempty} ⊆
        A - A := by
  intro E
  obtain ⟨ν, herg, hprob, hEq, -, -, -⟩ := furstenberg_correspondence_ZN E
  let _ : VAddInvariantMeasure (Fin 1 → ℤ) (orbitClosure E) ν := herg.toVAddInvariantMeasure
  let T : orbitClosure E ≃ᵐ orbitClosure E := (orbitShiftHomeomorph E).toMeasurableEquiv
  have hT_mp : MeasurePreserving T ν ν := ⟨T.measurable, by
    ext s hs; rw [Measure.map_apply T.measurable hs]
    exact VAddInvariantMeasure.measure_preimage_vadd (fun _ : Fin 1 ↦ (1 : ℤ)) hs⟩
  have hclopen : IsClopen (originCylinder E) := isClopen_originCylinder E
  refine ⟨ν, hprob, hT_mp, hEq.symm ▸ upperBanachDensityZN_one_eq_upperBanachDensityInt A ▸ rfl,
    fun n hn ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hn
  have himg : (zpow T n) '' originCylinder E =
      ((fun _ : Fin 1 ↦ -n) +ᵥ ·) ⁻¹' originCylinder E := by
    rw [image_zpow_eq_preimage]; ext x; simp only [Set.mem_preimage, T, orbitShift_zpow_apply]
  have hopen : IsOpen (originCylinder E ∩ (zpow T n) '' originCylinder E) :=
    himg ▸ hclopen.isOpen.inter (hclopen.isOpen.preimage (continuous_const_vadd _))
  obtain ⟨_, ⟨a, rfl⟩, ha1, ha2⟩ := (dense_orbit_originPoint E).exists_mem_open hopen hn
  rw [himg, Set.mem_preimage, vadd_vadd] at ha2
  change a ∈ hittingSet (N := 1) (originCylinder E) (originPoint E) at ha1
  change ((fun _ : Fin 1 ↦ -n) + a) ∈ hittingSet (N := 1) (originCylinder E) (originPoint E) at ha2
  rw [hittingSet_originCylinder_originPoint] at ha1 ha2
  exact ⟨a 0, ha1, -n + a 0, ha2, by ring⟩

/-- **Forward correspondence principle for difference sets**: for every subset
$A \subseteq \mathbb{Z}$, there exists a probability space $(X, \mu)$, an invertible
measure-preserving transformation $T : X \simeq^{\mathrm{m}} X$, and a measurable set
$D \subseteq X$ with $\mu(D) = d^*(A)$ such that
$\{n \in \mathbb{Z} \mid D \cap T^n D \neq \varnothing\} \subseteq A - A$. -/
theorem exists_measurePreserving_of_upperBanachDensityInt (A : Set ℤ) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (T : X ≃ᵐ X),
      MeasurePreserving T μ μ ∧
      ∃ D : Set X, MeasurableSet D ∧ μ.real D = upperBanachDensityInt A ∧
        {n : ℤ | (D ∩ (zpow T n) '' D).Nonempty} ⊆ A - A :=
  let E : Set (Fin 1 → ℤ) := {v : Fin 1 → ℤ | v 0 ∈ A}
  let ⟨ν, hprob, hT_mp, hEq, hsub⟩ := orbitClosure_correspondence_one A
  ⟨orbitClosure E, inferInstance, ν, hprob, (orbitShiftHomeomorph E).toMeasurableEquiv,
    hT_mp, originCylinder E, (isClopen_originCylinder E).isOpen.measurableSet, hEq, hsub⟩

/-- **Converse correspondence principle (pointwise hitting-density form)**: on any probability
space $(X, \mu)$ with a measure-preserving equivalence $T : X \simeq^{\mathrm{m}} X$ and measurable
set $D \subseteq X$, there exist $x \in X$ and $L \ge \mu(D)$ such that the hitting-time set
$B = \{n \in \mathbb{Z} \mid T^n x \in D\}$ has asymptotic natural density
$\lim_{N \to \infty} |B \cap [0, N)| / N = L$ and satisfies
$B - B \subseteq \{n \in \mathbb{Z} \mid D \cap T^n D \neq \varnothing\}$. -/
theorem exists_point_tendsto_hitting_density_ge_measureReal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {D : Set X} (hD : MeasurableSet D) :
    ∃ (x : X) (L : ℝ),
      μ.real D ≤ L ∧
      Tendsto (fun N : ℕ ↦
        ((({n : ℤ | zpow T n x ∈ D} ∩ Set.Ico (0 : ℤ) N).ncard : ℝ) / (N : ℝ)))
        atTop (𝓝 L) ∧
      {n : ℤ | zpow T n x ∈ D} - {n : ℤ | zpow T n x ∈ D} ⊆
        {n : ℤ | (D ∩ (zpow T n) '' D).Nonempty} := by
  let f : X → ℝ := D.indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hD
  let g : X → ℝ := μ[f | MeasurableSpace.invariants (T : X → X)]
  have hg_int : Integrable g μ := integrable_condExp
  have hgf_int_eq : ∫ x, g x ∂μ = μ.real D :=
    (integral_condExp (MeasurableSpace.invariants_le (T : X → X))).trans <| by
      simpa [f] using integral_indicator_const (1 : ℝ) hD
  have hae := hT.ae_tendsto_bochner_birkhoffAverage_condExp hf_int
  have hex : ∃ x : X, μ.real D ≤ g x ∧
      Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (T : X → X) f N x) atTop (𝓝 (g x)) := by
    by_contra! hlt
    let u : X → ℝ := fun x ↦ μ.real D - g x
    have hu_int : Integrable u μ := (integrable_const (μ.real D)).sub hg_int
    have hu_pos : ∀ᵐ x ∂μ, 0 < u x := hae.mono fun x hx ↦
      (lt_or_ge (g x) (μ.real D)).elim sub_pos.mpr fun hgx ↦ absurd hx (hlt x hgx)
    have hu_int_zero : ∫ x, u x ∂μ = 0 := by
      dsimp only [u]
      rw [integral_sub (integrable_const (μ.real D)) hg_int, hgf_int_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hu_zero : u =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hu_pos.mono fun _ hx ↦ hx.le) hu_int).mp hu_int_zero
    have hfalse : ∀ᵐ _ : X ∂μ, False := (hu_pos.and hu_zero).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
    have huniv_zero : μ Set.univ = 0 := by simpa using ae_iff.mp hfalse
    rw [measure_univ] at huniv_zero
    exact one_ne_zero huniv_zero
  obtain ⟨x, hxg, hconv⟩ := hex
  let B : Set ℤ := {n : ℤ | zpow T n x ∈ D}
  have hba_eq : ∀ N : ℕ, birkhoffAverage ℝ (T : X → X) f N x =
      ((B ∩ Set.Ico (0 : ℤ) N).ncard : ℝ) / (N : ℝ) := fun N ↦ by
    classical
    have hset : B ∩ Set.Ico (0 : ℤ) N =
        (((Finset.Ico (0 : ℤ) N).filter (fun n : ℤ ↦ zpow T n x ∈ D) : Finset ℤ) : Set ℤ) := by
      ext n; simp only [B, Set.mem_inter_iff, Set.mem_Ico, Finset.coe_filter, Finset.mem_Ico,
        Set.mem_ofPred_eq]; tauto
    have hcard : ((Finset.range N).filter (fun k : ℕ ↦ ((T : X → X)^[k]) x ∈ D)).card =
        ((Finset.Ico (0 : ℤ) N).filter (fun n : ℤ ↦ zpow T n x ∈ D)).card :=
      Finset.card_bij (fun k _ ↦ (k : ℤ))
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_filter, Finset.mem_Ico, zpow_natCast_apply]
          exact ⟨⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk.1⟩, hk.2⟩)
        (fun _ _ _ _ h ↦ Nat.cast_inj.mp h)
        (fun n hn ↦ by
          rw [Finset.mem_filter, Finset.mem_Ico] at hn
          refine ⟨n.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
            Int.toNat_of_nonneg hn.1.1⟩
          rw [← zpow_natCast_apply, Int.toNat_of_nonneg hn.1.1]
          exact hn.2)
    rw [hset, Set.ncard_coe_finset, ← hcard]
    simp only [birkhoffAverage, birkhoffSum, f, Set.indicator_apply, Finset.sum_boole,
      smul_eq_mul, inv_mul_eq_div]
  refine ⟨x, g x, hxg, by simpa only [hba_eq] using hconv, ?_⟩
  rintro n ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [Set.mem_ofPred_eq] at hm₁ hm₂ ⊢
  exact ⟨zpow T m₁ x, hm₁, zpow T m₂ x, hm₂, by rw [zpow_apply_zpow_apply, sub_add_cancel]⟩

/-- **Converse correspondence principle for upper Banach density**: on any probability space
$(X, \mu)$ with a measure-preserving equivalence $T : X \simeq^{\mathrm{m}} X$ and measurable set
$D \subseteq X$, there exists $B \subseteq \mathbb{Z}$ with $d^*(B) \ge \mu(D)$ such that
$B - B \subseteq \{n \in \mathbb{Z} \mid D \cap T^n D \neq \varnothing\}$. -/
theorem exists_set_upperBanachDensityInt_ge_measureReal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {D : Set X} (hD : MeasurableSet D) :
    ∃ B : Set ℤ,
      μ.real D ≤ upperBanachDensityInt B ∧
      B - B ⊆ {n : ℤ | (D ∩ (zpow T n) '' D).Nonempty} := by
  obtain ⟨x, L, hLD, hconv, hBB⟩ :=
    exists_point_tendsto_hitting_density_ge_measureReal μ hT hD
  let B : Set ℤ := {n : ℤ | zpow T n x ∈ D}
  have hLB : L ≤ upperBanachDensityInt B := by
    refine le_of_tendsto_of_tendsto hconv (tendsto_maxIntIntervalCount_div B)
      (Eventually.of_forall fun N ↦ ?_)
    have hle : (B ∩ Set.Ico (0 : ℤ) N).ncard ≤ maxIntIntervalCount B N := by
      have h0 : 0 + (N : ℤ) = (N : ℤ) := zero_add (N : ℤ)
      rw [← h0, ← intIntervalCount_eq_ncard]
      exact intIntervalCount_le_maxIntIntervalCount B 0 N
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg N)
  exact ⟨B, hLD.trans hLB, hBB⟩

/-- Universe-polymorphic criterion for $\delta$-nonrecurrence from a measure-preserving system: if
$(X, \mu, T)$ is a probability-preserving invertible system and $D \subseteq X$ is measurable with
$\mu(D) > \delta$ and $D \cap T^n D = \varnothing$ for all $n \in S$, then $S$ is
$\delta$-nonrecurrent. -/
theorem isDeltaNonrecurrent_of_measurePreserving
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {D : Set X} (hD : MeasurableSet D)
    {δ : ℝ} (hδ : δ < μ.real D) {S : Set ℤ}
    (hdisj : ∀ n ∈ S, Disjoint D ((zpow T n) '' D)) :
    IsDeltaNonrecurrent δ S := by
  obtain ⟨B, hBD, hBB⟩ := exists_set_upperBanachDensityInt_ge_measureReal μ hT hD
  refine ⟨B, hδ.trans_le hBD, Set.disjoint_left.mpr fun n hnB hnS ↦ ?_⟩
  have hne : (D ∩ (zpow T n) '' D).Nonempty := hBB hnB
  exact (Set.disjoint_iff_inter_eq_empty.mp (hdisj n hnS)) ▸ hne |>.ne_empty rfl

/-- **Dynamical characterization of $\delta$-nonrecurrence**: a subset $S \subseteq \mathbb{Z}$ is
$\delta$-nonrecurrent if and only if there exists a probability space $(X, \mu)$, a
measure-preserving equivalence $T : X \simeq^{\mathrm{m}} X$, and a measurable set $D \subseteq X$
with $\mu(D) > \delta$ such that $D \cap T^n D = \varnothing$ for all $n \in S$. -/
theorem isDeltaNonrecurrent_iff_exists_measurePreserving {S : Set ℤ} {δ : ℝ} :
    IsDeltaNonrecurrent δ S ↔
      ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X ≃ᵐ X),
        MeasurePreserving T μ μ ∧
        ∃ D : Set X, MeasurableSet D ∧ δ < μ.real D ∧
          ∀ n ∈ S, Disjoint D ((zpow T n) '' D) := by
  constructor
  · rintro ⟨A, hA, hdisj⟩
    obtain ⟨X, hX, μ, hprob, T, hT, D, hD, hμD, hsub⟩ :=
      exists_measurePreserving_of_upperBanachDensityInt A
    refine ⟨X, hX, μ, hprob, T, hT, D, hD, hμD.symm ▸ hA, fun n hnS ↦ ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne ↦ Set.disjoint_left.mp hdisj (hsub hne) hnS
  · rintro ⟨X, _, μ, _, T, hT, D, hD, hδ, hdisj⟩
    exact isDeltaNonrecurrent_of_measurePreserving μ hT hD hδ hdisj

/-- A subset $S \subseteq \mathbb{Z}$ fails to be a set of measurable recurrence if and only if it
is $0$-nonrecurrent. -/
theorem not_isMeasurableRecurrenceSet_iff_isDeltaNonrecurrent_zero {S : Set ℤ} :
    ¬ IsMeasurableRecurrenceSet S ↔ IsDeltaNonrecurrent 0 S := by
  rw [isDeltaNonrecurrent_iff_exists_measurePreserving, isMeasurableRecurrenceSet_iff]
  push Not
  constructor
  · rintro ⟨X, hX, μ, hprob, T, hT, D, hD, hμD, hdisj⟩
    exact ⟨X, hX, μ, hprob, T, hT, D, hD,
      ENNReal.toReal_pos hμD.ne' (measure_ne_top μ D),
      fun n hn ↦ Set.disjoint_iff_inter_eq_empty.mpr (hdisj n hn)⟩
  · rintro ⟨X, hX, μ, hprob, T, hT, D, hD, hμD, hdisj⟩
    exact ⟨X, hX, μ, hprob, T, hT, D, hD, ((ENNReal.toReal_pos_iff).mp hμD).1,
      fun n hn ↦ Set.disjoint_iff_inter_eq_empty.mp (hdisj n hn)⟩

/-- Universe-polymorphic elimination for `IsMeasurableRecurrenceSet`: a set of measurable
recurrence meets the return-times set of every positive-measure measurable set on any probability
space `(X, μ)` in any universe. -/
theorem IsMeasurableRecurrenceSet.exists_inter_zpow_nonempty {S : Set ℤ}
    (hS : IsMeasurableRecurrenceSet S)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {D : Set X} (hD : MeasurableSet D)
    (hμD : 0 < μ D) :
    ∃ n ∈ S, (D ∩ (zpow T n) '' D).Nonempty := by
  by_contra! hempty
  have hnonrec : IsDeltaNonrecurrent 0 S :=
    isDeltaNonrecurrent_of_measurePreserving μ hT hD
      (ENNReal.toReal_pos hμD.ne' (measure_ne_top μ D))
      fun n hn ↦ Set.disjoint_iff_inter_eq_empty.mpr (hempty n hn)
  exact not_isMeasurableRecurrenceSet_iff_isDeltaNonrecurrent_zero.mpr hnonrec hS

end MeasurableRecurrence

/-! ### 4. Compactness of $\delta$-Nonrecurrence from Finite Subsets -/

section DensityCompactness

private def fullBinaryShift : (ℤ → Bool) ≃ₜ (ℤ → Bool) where
  toFun x k := x (k + 1)
  invFun x k := x (k - 1)
  left_inv x := funext fun k ↦ by simp
  right_inv x := funext fun k ↦ by simp
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k ↦ continuous_apply (k - 1)

private lemma fullBinaryShift_zpow_apply (n : ℤ) (x : ℤ → Bool) (k : ℤ) :
    (zpow fullBinaryShift.toMeasurableEquiv n x) k = x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ m ih =>
      rw [add_comm, zpow_add_apply, zpow_one, Homeomorph.toMeasurableEquiv_coe]
      change zpow fullBinaryShift.toMeasurableEquiv (m : ℤ) x (k + 1) = x (k + (1 + (m : ℤ)))
      rw [ih, add_assoc]
  | pred m ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add_apply, zpow_neg_one,
        Homeomorph.toMeasurableEquiv_symm_coe]
      change zpow fullBinaryShift.toMeasurableEquiv (-(m : ℤ)) x (k - 1) = x (k + (-1 + -(m : ℤ)))
      rw [ih]; congr 1; omega

private lemma abs_apply_le_mul_norm_continuousMap_boolShift
    (L : C(ℤ → Bool, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ f : C(ℤ → Bool, ℝ), 0 ≤ f → 0 ≤ L f) (g : C(ℤ → Bool, ℝ)) :
    |L g| ≤ L 1 * ‖g‖ := by
  have h1 : 0 ≤ L (‖g‖ • (1 : C(ℤ → Bool, ℝ)) - g) := hpos _ fun x ↦ sub_nonneg.mpr <| by
    simpa [Real.norm_eq_abs] using (le_abs_self (g x)).trans (g.norm_coe_le_norm x)
  have h2 : 0 ≤ L (g + ‖g‖ • (1 : C(ℤ → Bool, ℝ))) := hpos _ fun x ↦ by
    have h : -(‖g‖ • (1 : C(ℤ → Bool, ℝ))) x ≤ g x := by
      simpa [Real.norm_eq_abs] using neg_le_of_abs_le (g.norm_coe_le_norm x)
    dsimp at h ⊢; linarith
  rw [map_sub, map_smul, smul_eq_mul] at h1; rw [map_add, map_smul, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def measureToWeakDualBoolShift (ν : Measure (ℤ → Bool))
    [IsProbabilityMeasure ν] : WeakDual ℝ C(ℤ → Bool, ℝ) := by
  let L : C(ℤ → Bool, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f x ∂ν
      map_add' := fun f g ↦
        integral_add (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace f))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace g))
      map_smul' := fun c f ↦ integral_smul c f }
  exact StrongDual.toWeakDual (L.mkContinuous 1 fun g ↦ by
    have habs := abs_apply_le_mul_norm_continuousMap_boolShift L
      (fun _ hf ↦ integral_nonneg fun x ↦ hf x) g
    have h1 : L 1 = 1 := by change ∫ _ : ℤ → Bool, (1 : ℝ) ∂ν = 1; simp
    simpa [Real.norm_eq_abs, h1] using habs)

private lemma isCompact_weakDualBoolShiftStates :
    IsCompact {ψ : WeakDual ℝ C(ℤ → Bool, ℝ) |
      ψ 1 = 1 ∧ ∀ f : C(ℤ → Bool, ℝ), 0 ≤ f → 0 ≤ ψ f} := by
  let K : Set (WeakDual ℝ C(ℤ → Bool, ℝ)) :=
    {ψ : WeakDual ℝ C(ℤ → Bool, ℝ) | ψ 1 = 1 ∧ ∀ f : C(ℤ → Bool, ℝ), 0 ≤ f → 0 ≤ ψ f}
  have hsub : K ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(ℤ → Bool, ℝ)) 1 := by
    rintro ψ ⟨hψ1, hψpos⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
    have habs := abs_apply_le_mul_norm_continuousMap_boolShift
      (WeakDual.toStrongDual ψ).toLinearMap hψpos g
    simpa [Real.norm_eq_abs, show (WeakDual.toStrongDual ψ).toLinearMap 1 = 1 from hψ1] using
      habs
  have hclosed : IsClosed K := by
    have heq : {ψ : WeakDual ℝ C(ℤ → Bool, ℝ) | ∀ g : C(ℤ → Bool, ℝ), 0 ≤ g → 0 ≤ ψ g} =
        ⋂ g : C(ℤ → Bool, ℝ), ⋂ (_ : 0 ≤ g), {ψ : WeakDual ℝ C(ℤ → Bool, ℝ) | 0 ≤ ψ g} := by
      ext ψ; simp
    exact (isClosed_eq (WeakDual.eval_continuous 1) continuous_const).inter
      (heq ▸ isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (WeakDual.eval_continuous g))
  exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(ℤ → Bool, ℝ)) 1).of_isClosed_subset
    hclosed hsub

private lemma isClopen_eval_eq_true (k : ℤ) : IsClopen {x : ℤ → Bool | x k = true} := by
  change IsClopen ((fun x : ℤ → Bool ↦ x k) ⁻¹' ({true} : Set Bool))
  exact ⟨(isClosed_discrete _).preimage (continuous_apply k),
    (isOpen_discrete _).preimage (continuous_apply k)⟩

private lemma exists_boolShift_measure_of_finite_subset {F : Finset ℤ} {δ' : ℝ}
    (hF : IsDeltaNonrecurrent δ' (F : Set ℤ)) :
    ∃ μ : Measure (ℤ → Bool),
      IsProbabilityMeasure μ ∧
      MeasurePreserving fullBinaryShift.toMeasurableEquiv μ μ ∧
      δ' ≤ μ.real {x : ℤ → Bool | x 0 = true} ∧
      ∀ s ∈ F, μ ({x : ℤ → Bool | x 0 = true} ∩
        (zpow fullBinaryShift.toMeasurableEquiv s) '' {x : ℤ → Bool | x 0 = true}) = 0 := by
  obtain ⟨A, hA, hdisj⟩ := hF
  let E : Set (Fin 1 → ℤ) := {v : Fin 1 → ℤ | v 0 ∈ A}
  obtain ⟨ν, hprob, hT₀_mp, hEq, hsubA⟩ := orbitClosure_correspondence_one A
  let ι : orbitClosure E → (ℤ → Bool) := fun ω k ↦ (ω : (Fin 1 → ℤ) → Bool) (fun _ ↦ k)
  have hι_cont : Continuous ι :=
    continuous_pi fun k ↦ (continuous_apply (fun _ : Fin 1 ↦ k)).comp continuous_subtype_val
  let μ : Measure (ℤ → Bool) := Measure.map ι ν
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hι_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let T₀ : orbitClosure E ≃ᵐ orbitClosure E := (orbitShiftHomeomorph E).toMeasurableEquiv
  have hcomm : (fullBinaryShift.toMeasurableEquiv : (ℤ → Bool) → (ℤ → Bool)) ∘ ι = ι ∘ T₀ := by
    ext ω k
    change (ω : (Fin 1 → ℤ) → Bool) (fun _ ↦ k + 1) =
      ((((fun _ : Fin 1 ↦ (1 : ℤ)) +ᵥ ω : orbitClosure E) : (Fin 1 → ℤ) → Bool)) (fun _ ↦ k)
    rw [coe_vadd_subshift, SymbolicDynamics.FullShift.shift_apply]
    exact congrArg (ω : (Fin 1 → ℤ) → Bool) (funext fun _ ↦ add_comm k 1)
  have hμ_mp : MeasurePreserving fullBinaryShift.toMeasurableEquiv μ μ :=
    ⟨fullBinaryShift.toMeasurableEquiv.measurable, by
      dsimp only [μ]
      rw [Measure.map_map fullBinaryShift.toMeasurableEquiv.measurable hι_cont.measurable, hcomm,
        ← Measure.map_map hι_cont.measurable T₀.measurable, hT₀_mp.map_eq]⟩
  let C₀ : Set (ℤ → Bool) := {x : ℤ → Bool | x 0 = true}
  have hC₀_meas : MeasurableSet C₀ := (isClopen_eval_eq_true 0).isOpen.measurableSet
  refine ⟨μ, hμ_prob, hμ_mp, ?_, fun s hsF ↦ ?_⟩
  · have hμC₀ : μ.real C₀ = upperBanachDensityInt A := by
      rw [Measure.real, Measure.map_apply hι_cont.measurable hC₀_meas]; exact hEq
    exact hA.le.trans_eq hμC₀.symm
  · have hinter_meas : MeasurableSet (C₀ ∩ (zpow fullBinaryShift.toMeasurableEquiv s) '' C₀) :=
      hC₀_meas.inter (measurableSet_image_zpow hC₀_meas _ s)
    rw [Measure.map_apply hι_cont.measurable hinter_meas]
    have hpre_sub : ι ⁻¹' (C₀ ∩ (zpow fullBinaryShift.toMeasurableEquiv s) '' C₀) ⊆
        originCylinder E ∩ (zpow T₀ s) '' originCylinder E := by
      intro ω hω
      rw [Set.mem_preimage, Set.mem_inter_iff, image_zpow_eq_preimage, Set.mem_preimage] at hω
      refine ⟨hω.1, ?_⟩
      rw [image_zpow_eq_preimage, Set.mem_preimage]
      dsimp only [T₀]
      rw [orbitShift_zpow_apply, mem_originCylinder_iff, coe_vadd_subshift,
        SymbolicDynamics.FullShift.shift_apply]
      have h2 : (zpow fullBinaryShift.toMeasurableEquiv (-s) (ι ω)) 0 = true := hω.2
      rw [fullBinaryShift_zpow_apply, zero_add] at h2
      simpa [ι] using h2
    have hempty : ι ⁻¹' (C₀ ∩ (zpow fullBinaryShift.toMeasurableEquiv s) '' C₀) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        Set.disjoint_left.mp hdisj (hsubA (hne.mono hpre_sub)) hsF
    rw [hempty, measure_empty]

private lemma eq_of_mapClusterPt_and_tendsto_real {α : Type*} {f : α → ℝ} {l : Filter α}
    {x y : ℝ} (hcl : MapClusterPt x l f) (ht : Tendsto f l (𝓝 y)) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have h1 : ∀ᶠ a in l, f a ∈ Metric.ball y (|x - y| / 2) := ht (Metric.ball_mem_nhds y hpos)
  have h2 : ∃ᶠ a in l, f a ∈ Metric.ball x (|x - y| / 2) :=
    mapClusterPt_iff_frequently.mp hcl _ (Metric.ball_mem_nhds x hpos)
  obtain ⟨a, ha1, ha2⟩ := (h2.and_eventually h1).exists
  rw [Metric.mem_ball, Real.dist_eq] at ha1 ha2
  have htri : |x - y| ≤ |f a - x| + |f a - y| := by
    calc |x - y| = |(f a - y) - (f a - x)| := by congr 1; ring
      _ ≤ |f a - y| + |f a - x| := abs_sub _ _
      _ = |f a - x| + |f a - y| := add_comm _ _
  linarith

private lemma isDeltaNonrecurrent_of_boolShift_tendsto {ι : Type*} (l : Filter ι) [l.NeBot]
    (μF : ι → Measure (ℤ → Bool)) (hprob : ∀ i, IsProbabilityMeasure (μF i))
    {S : Set ℤ} {δ δ' : ℝ} (hδ' : δ < δ')
    (hge : ∀ i, δ' ≤ (μF i).real {x : ℤ → Bool | x 0 = true})
    (hinv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto (fun i ↦ (∫ x, f (fullBinaryShift x) ∂μF i) - ∫ x, f x ∂μF i) l (𝓝 0))
    (hnull : ∀ s ∈ S, (fun i ↦ μF i ({x : ℤ → Bool | x 0 = true} ∩
      (zpow fullBinaryShift.toMeasurableEquiv s) '' {x : ℤ → Bool | x 0 = true})) =ᶠ[l] 0) :
    IsDeltaNonrecurrent δ S := by
  classical
  let T : (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fullBinaryShift.toMeasurableEquiv
  let C₀ : Set (ℤ → Bool) := {x : ℤ → Bool | x 0 = true}
  have hC₀_clopen : IsClopen C₀ := isClopen_eval_eq_true 0
  have hC₀_meas : MeasurableSet C₀ := hC₀_clopen.isOpen.measurableSet
  let u : ι → WeakDual ℝ C(ℤ → Bool, ℝ) := fun i ↦ @measureToWeakDualBoolShift (μF i) (hprob i)
  have hu_mem : ∀ i : ι, u i ∈ {ψ : WeakDual ℝ C(ℤ → Bool, ℝ) |
      ψ 1 = 1 ∧ ∀ f : C(ℤ → Bool, ℝ), 0 ≤ f → 0 ≤ ψ f} := fun i ↦ by
    let _ := hprob i
    exact ⟨by change ∫ _ : ℤ → Bool, (1 : ℝ) ∂(μF i) = 1; simp,
      fun _ hf ↦ integral_nonneg fun x ↦ hf x⟩
  obtain ⟨ψ, ⟨hψ1, hψpos⟩, hψ_cl⟩ :=
    isCompact_weakDualBoolShiftStates.exists_mapClusterPt (f := l) (u := u)
      (Filter.tendsto_principal.mpr (Eventually.of_forall hu_mem))
  let L : C(ℤ → Bool, ℝ) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual ψ).toLinearMap
  obtain ⟨μ, _, _, hμ_int⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L
      (by simpa [L] using hψ1 ▸ zero_lt_one) (fun f hf ↦ hψpos f hf)
  have hμ_eq : ∀ f : C(ℤ → Bool, ℝ), ∫ x, f x ∂μ = ψ f := fun f ↦ by
    have h1 : L 1 = 1 := hψ1
    simpa [L, h1] using hμ_int f
  have hψ_inv : ∀ f : C(ℤ → Bool, ℝ), ψ (f.comp ⟨fullBinaryShift, fullBinaryShift.continuous⟩) =
      ψ f := fun f ↦ by
    let f' : C(ℤ → Bool, ℝ) := f.comp ⟨fullBinaryShift, fullBinaryShift.continuous⟩
    let Φ : WeakDual ℝ C(ℤ → Bool, ℝ) → ℝ := fun φ ↦ φ f' - φ f
    have hcl_val : MapClusterPt (Φ ψ) l (Φ ∘ u) :=
      hψ_cl.continuousAt_comp
        ((WeakDual.eval_continuous f').sub (WeakDual.eval_continuous f)).continuousAt
    exact sub_eq_zero.mp (eq_of_mapClusterPt_and_tendsto_real hcl_val (hinv f))
  have hT_mp : MeasurePreserving T μ μ := by
    refine ⟨T.measurable, ?_⟩
    have : TopologicalSpace.MetrizableSpace (ℤ → Bool) :=
      TopologicalSpace.metrizableSpace_of_t3_secondCountable (ℤ → Bool)
    have : IsFiniteMeasure (Measure.map T μ) := Measure.isFiniteMeasure_map μ T
    have : (Measure.map T μ).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Measure.map T μ)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let fc : C(ℤ → Bool, ℝ) := f.toContinuousMap
    calc ∫ x, fc x ∂(Measure.map T μ)
        = ∫ x, fc (T x) ∂μ :=
          integral_map T.measurable.aemeasurable fc.continuous.aestronglyMeasurable
      _ = ψ (fc.comp ⟨fullBinaryShift, fullBinaryShift.continuous⟩) := by
          simpa [T] using hμ_eq (fc.comp ⟨fullBinaryShift, fullBinaryShift.continuous⟩)
      _ = ψ fc := hψ_inv fc
      _ = ∫ x, fc x ∂μ := (hμ_eq fc).symm
  let indC₀ : C(ℤ → Bool, ℝ) :=
    ⟨C₀.indicator (fun _ ↦ (1 : ℝ)), hC₀_clopen.continuous_indicator continuous_const⟩
  have hμC₀_ge : δ' ≤ μ.real C₀ := by
    rw [show μ.real C₀ = ψ indC₀ from (by
      simpa [indC₀] using (integral_indicator_const (1 : ℝ) hC₀_meas).symm : μ.real C₀ =
        ∫ x, indC₀ x ∂μ).trans (hμ_eq indC₀)]
    have hcl_C₀ : MapClusterPt (ψ indC₀) l (fun i ↦ u i indC₀) :=
      hψ_cl.continuousAt_comp (WeakDual.eval_continuous indC₀).continuousAt
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi_ball⟩ :=
      (mapClusterPt_iff_frequently.mp hcl_C₀ _ (Metric.ball_mem_nhds (ψ indC₀) hε)).exists
    let _ := hprob i
    have huF : u i indC₀ = (μF i).real C₀ := by
      change ∫ x, C₀.indicator (fun _ ↦ (1 : ℝ)) x ∂(μF i) = (μF i).real C₀
      simpa using integral_indicator_const (1 : ℝ) hC₀_meas
    rw [Metric.mem_ball, Real.dist_eq, huF] at hi_ball
    linarith [hge i, (abs_lt.mp hi_ball).2]
  have hμ_inter_zero : ∀ s ∈ S, μ (C₀ ∩ (zpow T s) '' C₀) = 0 := fun s hsS ↦ by
    let Es : Set (ℤ → Bool) := C₀ ∩ (zpow T s) '' C₀
    have hEs_eq : Es = C₀ ∩ {x : ℤ → Bool | x (-s) = true} := by
      ext x; simp only [Es, C₀, T, Set.mem_inter_iff, image_zpow_eq_preimage,
        Set.mem_preimage, Set.mem_ofPred_eq, fullBinaryShift_zpow_apply, zero_add]
    have hEs_clopen : IsClopen Es := hEs_eq ▸ hC₀_clopen.inter (isClopen_eval_eq_true (-s))
    have hEs_meas : MeasurableSet Es := hEs_clopen.isOpen.measurableSet
    let indEs : C(ℤ → Bool, ℝ) :=
      ⟨Es.indicator (fun _ ↦ (1 : ℝ)), hEs_clopen.continuous_indicator continuous_const⟩
    have hcl_Es : MapClusterPt (ψ indEs) l (fun i ↦ u i indEs) :=
      hψ_cl.continuousAt_comp (WeakDual.eval_continuous indEs).continuousAt
    have hev_zero : (fun i ↦ u i indEs) =ᶠ[l] fun _ ↦ (0 : ℝ) := (hnull s hsS).mono fun i hi ↦ by
      let _ := hprob i
      have hi' : μF i Es = 0 := hi
      change ∫ x, Es.indicator (fun _ ↦ (1 : ℝ)) x ∂(μF i) = 0
      rw [integral_indicator_const (1 : ℝ) hEs_meas, Measure.real, hi', ENNReal.toReal_zero,
        zero_smul]
    have hreal_zero : μ.real Es = 0 := by
      rw [show μ.real Es = ∫ x, indEs x ∂μ from by
        simpa [indEs] using (integral_indicator_const (1 : ℝ) hEs_meas).symm, hμ_eq indEs]
      exact eq_of_mapClusterPt_and_tendsto_real hcl_Es (tendsto_const_nhds.congr' hev_zero.symm)
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal_zero
    exact hreal_zero.resolve_right (measure_ne_top μ Es)
  let N₀ : Set (ℤ → Bool) := ⋃ s ∈ S, (C₀ ∩ (zpow T s) '' C₀)
  have hS_cnt : S.Countable := S.to_countable
  have hN₀_zero : μ N₀ = 0 := (measure_biUnion_null_iff hS_cnt).mpr hμ_inter_zero
  let D : Set (ℤ → Bool) := C₀ \ N₀
  have hD_meas : MeasurableSet D :=
    hC₀_meas.diff (MeasurableSet.biUnion hS_cnt fun s _ ↦
      hC₀_meas.inter (measurableSet_image_zpow hC₀_meas T s))
  have hD_real : μ.real D = μ.real C₀ := by simp [D, Measure.real, measure_sdiff_null hN₀_zero]
  exact isDeltaNonrecurrent_of_measurePreserving μ hT_mp hD_meas (hD_real ▸ hδ'.trans_le hμC₀_ge)
    fun s hsS ↦ Set.disjoint_left.mpr fun y hyD hyTD ↦
      hyD.2 (Set.mem_biUnion hsS ⟨hyD.1, Set.image_mono Set.sdiff_subset hyTD⟩)

/-- **Finite-subset compactness for $\delta$-nonrecurrence**: if $\delta < \delta'$ and every
finite subset of $S \subseteq \mathbb{Z}$ is $\delta'$-nonrecurrent, then $S$ is
$\delta$-nonrecurrent. -/
theorem isDeltaNonrecurrent_of_forall_finite_subset {S : Set ℤ} {δ δ' : ℝ}
    (hδ' : δ < δ') (hfin : ∀ F ⊆ S, F.Finite → IsDeltaNonrecurrent δ' F) :
    IsDeltaNonrecurrent δ S := by
  classical
  let Idx := {F : Finset ℤ // (F : Set ℤ) ⊆ S}
  have : Nonempty Idx := ⟨⟨∅, by simp⟩⟩
  have : IsDirected Idx (· ≤ ·) := ⟨fun F₁ F₂ ↦
    ⟨⟨F₁.1 ∪ F₂.1, by rw [Finset.coe_union]; exact Set.union_subset F₁.2 F₂.2⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  choose μF hμF_prob hμF_mp hμF_ge hμF_null using fun F : Idx ↦
    exists_boolShift_measure_of_finite_subset (hfin (F.1 : Set ℤ) F.2 F.1.finite_toSet)
  refine isDeltaNonrecurrent_of_boolShift_tendsto (atTop : Filter Idx) μF hμF_prob hδ' hμF_ge
    (fun f ↦ ?_) (fun s hsS ↦ ?_)
  · have hzero : (fun F : Idx ↦ (∫ x, f (fullBinaryShift x) ∂μF F) - ∫ x, f x ∂μF F) =
        fun _ ↦ 0 := by
      ext F
      have hmp := hμF_mp F
      change (∫ x, f (fullBinaryShift.toMeasurableEquiv x) ∂μF F) - ∫ x, f x ∂μF F = 0
      rw [← integral_map hmp.measurable.aemeasurable f.continuous.aestronglyMeasurable,
        hmp.map_eq, sub_self]
    rw [hzero]
    exact tendsto_const_nhds
  · refine (eventually_ge_atTop (⟨{s}, by simp [hsS]⟩ : Idx)).mono fun F hF ↦ ?_
    exact hμF_null F s (hF (Finset.mem_singleton_self s))

private lemma isDeltaNonrecurrent_of_forall_interval_card_ge {S : Set ℤ} {δ : ℝ}
    (h : ∃ δ' : ℝ, δ < δ' ∧ ∀ n : ℕ, ∃ A ⊆ Set.Ico (0 : ℤ) n,
      δ' * (n : ℝ) ≤ (A.ncard : ℝ) ∧ Disjoint (A - A) S) :
    IsDeltaNonrecurrent δ S := by
  classical
  obtain ⟨δ', hδ', hall⟩ := h
  choose An hAn_sub hAn_card hAn_disj using hall
  let T : (ℤ → Bool) ≃ᵐ (ℤ → Bool) := fullBinaryShift.toMeasurableEquiv
  let y : ℕ → (ℤ → Bool) := fun m k ↦ decide (k ∈ An (m + 1))
  let μF : ℕ → Measure (ℤ → Bool) := fun m ↦
    (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (m + 1), Measure.dirac (zpow T (k : ℤ) (y m))
  have hprob : ∀ m : ℕ, IsProbabilityMeasure (μF m) := fun m ↦ ⟨by
    simp only [μF, smul_apply, sum_apply, smul_eq_mul, measure_univ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩
  let C₀ : Set (ℤ → Bool) := {x : ℤ → Bool | x 0 = true}
  have hC₀_meas : MeasurableSet C₀ := (isClopen_eval_eq_true 0).isOpen.measurableSet
  have hdirac_C₀ : ∀ m k : ℕ,
      (Measure.dirac (zpow T (k : ℤ) (y m))) C₀ = if (k : ℤ) ∈ An (m + 1) then 1 else 0 :=
    fun m k ↦ by
      rw [Measure.dirac_apply' _ hC₀_meas]
      by_cases hk : (k : ℤ) ∈ An (m + 1)
      · rw [ite_eq_left hk]
        refine (Set.indicator_of_mem ?_ _).trans (Pi.one_apply _)
        change (zpow T (k : ℤ) (y m)) 0 = true; simp [T, y, fullBinaryShift_zpow_apply, hk]
      · rw [ite_eq_right hk]
        refine Set.indicator_of_notMem ?_ _
        change (zpow T (k : ℤ) (y m)) 0 ≠ true; simp [T, y, fullBinaryShift_zpow_apply, hk]
  have hge : ∀ m : ℕ, δ' ≤ (μF m).real C₀ := fun m ↦ by
    have hcard_eq : (An (m + 1)).ncard =
        ((Finset.range (m + 1)).filter fun k : ℕ ↦ (k : ℤ) ∈ An (m + 1)).card := by
      have heq : An (m + 1) =
          (((Finset.range (m + 1)).filter fun k : ℕ ↦ (k : ℤ) ∈ An (m + 1)).image
            (Nat.cast : ℕ → ℤ) : Set ℤ) := by
        ext z
        simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_range, Set.mem_image,
          Set.mem_ofPred_eq]
        refine ⟨fun hz ↦ ?_, fun ⟨k, ⟨_, hk⟩, hk_eq⟩ ↦ hk_eq ▸ hk⟩
        have hzI := hAn_sub (m + 1) hz
        rw [Set.mem_Ico] at hzI
        exact ⟨z.toNat, ⟨by omega, by rwa [Int.toNat_of_nonneg hzI.1]⟩, Int.toNat_of_nonneg hzI.1⟩
      conv_lhs => rw [heq]
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective]
    have hμC₀ : (μF m).real C₀ = ((An (m + 1)).ncard : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      simp only [μF, Measure.real, smul_apply, sum_apply, smul_eq_mul, hdirac_C₀]
      rw [Finset.sum_boole, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, hcard_eq, inv_mul_eq_div]
    rw [hμC₀]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr (hAn_card (m + 1))
  have hinv : ∀ f : C(ℤ → Bool, ℝ),
      Tendsto (fun m : ℕ ↦ (∫ x, f (fullBinaryShift x) ∂μF m) - ∫ x, f x ∂μF m) atTop (𝓝 0) :=
    fun f ↦ by
      have hdiff : ∀ m : ℕ,
          |(∫ x, f (fullBinaryShift x) ∂μF m) - ∫ x, f x ∂μF m| ≤
            (2 * ‖f‖) / ((m : ℝ) + 1) := fun m ↦ by
        have hint : ∀ (g : C(ℤ → Bool, ℝ)),
            ∫ x, g x ∂μF m =
              ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), g (zpow T (k : ℤ) (y m)) := fun g ↦ by
          have hint_m : ∀ k ∈ Finset.range (m + 1),
              Integrable g (Measure.dirac (zpow T (k : ℤ) (y m))) := fun k _ ↦
            g.continuous.integrable_of_hasCompactSupport (.of_compactSpace g)
          simp only [μF]
          rw [integral_smul_measure, integral_finsetSum_measure hint_m, smul_eq_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          push_cast; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ integral_dirac _ _
        let f' : C(ℤ → Bool, ℝ) := f.comp ⟨fullBinaryShift, fullBinaryShift.continuous⟩
        have hf'_step : ∀ k : ℕ,
            f' (zpow T (k : ℤ) (y m)) = f (zpow T ((k + 1 : ℕ) : ℤ) (y m)) := fun k ↦ by
          change f (fullBinaryShift (zpow T (k : ℤ) (y m))) = _
          have h1 : fullBinaryShift (zpow T (k : ℤ) (y m)) = zpow T 1 (zpow T (k : ℤ) (y m)) := by
            rw [zpow_one]; rfl
          rw [h1, zpow_apply_zpow_apply, add_comm 1 (k : ℤ)]; push_cast; rfl
        have hEq : ∫ x, f (fullBinaryShift x) ∂μF m = ∫ x, f' x ∂μF m := rfl
        rw [hEq, hint f', hint f, ← mul_sub]
        have hsum_sub : (∑ k ∈ Finset.range (m + 1), f' (zpow T (k : ℤ) (y m))) -
            (∑ k ∈ Finset.range (m + 1), f (zpow T (k : ℤ) (y m))) =
            f (zpow T ((m + 1 : ℕ) : ℤ) (y m)) - f (zpow T (0 : ℤ) (y m)) := by
          simp_rw [hf'_step]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_range_sub (fun k : ℕ ↦ f (zpow T (k : ℤ) (y m))) (m + 1)
        rw [hsum_sub, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
          inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc |f (zpow T ((m + 1 : ℕ) : ℤ) (y m)) - f (zpow T (0 : ℤ) (y m))|
            ≤ |f (zpow T ((m + 1 : ℕ) : ℤ) (y m))| + |f (zpow T (0 : ℤ) (y m))| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring
      have hlim : Tendsto (fun m : ℕ ↦ (2 * ‖f‖) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp (tendsto_add_atTop_nat 1)).congr
          fun m ↦ by simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun m ↦ abs_nonneg _) hdiff hlim)
  have hnull : ∀ s ∈ S, (fun m : ℕ ↦ μF m (C₀ ∩ (zpow T s) '' C₀)) =ᶠ[atTop] 0 := fun s hsS ↦
    Eventually.of_forall fun m ↦ by
      have hk : ∀ k ∈ Finset.range (m + 1),
          (Measure.dirac (zpow T (k : ℤ) (y m))) (C₀ ∩ (zpow T s) '' C₀) = 0 := fun k _ ↦ by
        have hmeas : MeasurableSet (C₀ ∩ (zpow T s) '' C₀) :=
          hC₀_meas.inter (measurableSet_image_zpow hC₀_meas T s)
        rw [Measure.dirac_apply' _ hmeas]
        by_cases hmem : zpow T (k : ℤ) (y m) ∈ C₀ ∩ (zpow T s) '' C₀
        · refine False.elim ?_
          have hmem1 : (zpow T (k : ℤ) (y m)) 0 = true := hmem.1
          rw [fullBinaryShift_zpow_apply, zero_add] at hmem1
          have h1 : (k : ℤ) ∈ An (m + 1) := by simpa [y] using hmem1
          have hmem2 := hmem.2
          rw [image_zpow_eq_preimage, Set.mem_preimage] at hmem2
          have hmem2' : (zpow T (-s) (zpow T (k : ℤ) (y m))) 0 = true := hmem2
          rw [zpow_apply_zpow_apply, fullBinaryShift_zpow_apply, zero_add] at hmem2'
          have h2 : -s + (k : ℤ) ∈ An (m + 1) := by simpa [y] using hmem2'
          exact Set.disjoint_left.mp (hAn_disj (m + 1))
            ⟨(k : ℤ), h1, -s + (k : ℤ), h2, by ring⟩ hsS
        · rw [Set.indicator_of_notMem hmem]
      simp only [μF, smul_apply, sum_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_eq_zero hk, mul_zero]
  exact isDeltaNonrecurrent_of_boolShift_tendsto atTop μF hprob hδ' hge hinv hnull

/-- **Lemma 2.1 (`\label{lem:nonrecurrenceForms}`, (ii) $\leftrightarrow$ (iii))**: a subset
$S \subseteq \mathbb{Z}$ is $\delta$-nonrecurrent if and only if there exists $\delta' > \delta$
such that every interval $\{0, \dots, n - 1\}$ contains a subset $A_n$ of size at least
$\delta' n$ whose difference set is disjoint from $S$. -/
theorem isDeltaNonrecurrent_iff_forall_interval_card_ge {S : Set ℤ} {δ : ℝ} :
    IsDeltaNonrecurrent δ S ↔
      ∃ δ' : ℝ, δ < δ' ∧ ∀ n : ℕ, ∃ A ⊆ Set.Ico (0 : ℤ) n,
        δ' * (n : ℝ) ≤ (A.ncard : ℝ) ∧ Disjoint (A - A) S := by
  constructor
  · rintro ⟨A, hA, hdisj⟩
    refine ⟨(δ + upperBanachDensityInt A) / 2, by linarith, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, Set.empty_subset _, by simp, by simp⟩
    · obtain ⟨a, ha⟩ := exists_intIntervalCount_ge_mul_upperBanachDensityInt (S := A) hn
      let An : Set ℤ := {k : ℤ | k + a ∈ A} ∩ Set.Ico (0 : ℤ) n
      refine ⟨An, Set.inter_subset_right, ?_, ?_⟩
      · have hcard : An.ncard = intIntervalCount A a n := by
          rw [intIntervalCount_eq_ncard]
          refine Set.ncard_congr (fun k _ ↦ k + a) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ add_right_cancel h) fun m hm ↦ ?_
          · exact ⟨hk.1, by have := hk.2; rw [Set.mem_Ico] at this ⊢; omega⟩
          · refine ⟨m - a, ⟨by simpa using hm.1, ?_⟩, sub_add_cancel m a⟩
            have := hm.2; rw [Set.mem_Ico] at this ⊢; omega
        rw [hcard]
        have hmul : (δ + upperBanachDensityInt A) / 2 * (n : ℝ) ≤ upperBanachDensityInt A * n :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        exact hmul.trans ha
      · refine hdisj.mono_left ?_
        rintro _ ⟨k₁, hk₁, k₂, hk₂, rfl⟩
        exact ⟨k₁ + a, hk₁.1, k₂ + a, hk₂.1, by ring⟩
  · exact isDeltaNonrecurrent_of_forall_interval_card_ge

/-- **Lemma 2.1 (`\label{lem:nonrecurrenceForms}`, (i) $\leftrightarrow$ (iii))**: dynamical
existence of a probability-preserving system with a $\delta$-heavy $S$-nonreturning set is
equivalent to uniform linear-size finite-interval $S$-difference-avoiding sets at some density
$\delta' > \delta$. -/
theorem exists_measurePreserving_iff_forall_interval_card_ge {S : Set ℤ} {δ : ℝ} :
    (∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (T : X ≃ᵐ X),
        MeasurePreserving T μ μ ∧
        ∃ D : Set X, MeasurableSet D ∧ δ < μ.real D ∧
          ∀ n ∈ S, Disjoint D ((zpow T n) '' D)) ↔
      ∃ δ' : ℝ, δ < δ' ∧ ∀ n : ℕ, ∃ A ⊆ Set.Ico (0 : ℤ) n,
        δ' * (n : ℝ) ≤ (A.ncard : ℝ) ∧ Disjoint (A - A) S :=
  isDeltaNonrecurrent_iff_exists_measurePreserving.symm.trans
    isDeltaNonrecurrent_iff_forall_interval_card_ge

end DensityCompactness

/-! ### 5. Rohlin Towers and Pair-Extension of $\delta$-Nonrecurrent Sets -/

section RohlinTowers

/-- A measurable set $E \subseteq X$ is the base of a Rohlin tower of height $N$ for an invertible
transformation $T : X \simeq^{\mathrm{m}} X$ if $E$ is measurable and the levels
$E, T E, \dots, T^{N - 1} E$ are pairwise disjoint. -/
def IsRohlinTower {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (N : ℕ) (E : Set X) : Prop :=
  MeasurableSet E ∧ Set.PairwiseDisjoint (Set.Ico (0 : ℤ) N) (fun n : ℤ ↦ (zpow T n) '' E)

/-- Definitional expansion of `IsRohlinTower`. -/
lemma isRohlinTower_def {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (N : ℕ) (E : Set X) :
    IsRohlinTower T N E = (MeasurableSet E ∧
      Set.PairwiseDisjoint (Set.Ico (0 : ℤ) N) (fun n : ℤ ↦ (zpow T n) '' E)) := rfl

@[simp, grind =]
lemma isRohlinTower_iff {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {N : ℕ} {E : Set X} :
    IsRohlinTower T N E ↔ MeasurableSet E ∧
      Set.PairwiseDisjoint (Set.Ico (0 : ℤ) N) (fun n : ℤ ↦ (zpow T n) '' E) := Iff.rfl

/-- The base $E$ of a Rohlin tower is measurable. -/
theorem IsRohlinTower.measurableSet {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {N : ℕ}
    {E : Set X} (h : IsRohlinTower T N E) : MeasurableSet E := h.1

/-- The levels $T^n E$ ($0 \le n < N$) of a Rohlin tower are pairwise disjoint. -/
theorem IsRohlinTower.pairwiseDisjoint {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {N : ℕ}
    {E : Set X} (h : IsRohlinTower T N E) :
    Set.PairwiseDisjoint (Set.Ico (0 : ℤ) N) (fun n : ℤ ↦ (zpow T n) '' E) := h.2

/-- Every measurable subset $E \subseteq E'$ of the base of a Rohlin tower of height $N$ is itself
the base of a Rohlin tower of height $N$. -/
theorem IsRohlinTower.mono {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {N : ℕ}
    {E E' : Set X} (h' : IsRohlinTower T N E') (hE : MeasurableSet E) (hsub : E ⊆ E') :
    IsRohlinTower T N E :=
  ⟨hE, fun _ hm _ hn hmn ↦ (h'.2 hm hn hmn).mono (Set.image_mono hsub) (Set.image_mono hsub)⟩

private lemma measurableSet_and_measureReal_biUnion_rohlinTower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {N : ℕ} {E : Set X} (hτ : IsRohlinTower T N E)
    {A : Set ℤ} (hA : A ⊆ Set.Ico (0 : ℤ) N) :
    MeasurableSet (⋃ n ∈ A, (zpow T n) '' E) ∧
      μ.real (⋃ n ∈ A, (zpow T n) '' E) = (A.ncard : ℝ) * μ.real E := by
  classical
  have hAfin : A.Finite := (Set.finite_Ico (0 : ℤ) N).subset hA
  refine ⟨hAfin.measurableSet_biUnion fun n _ ↦ measurableSet_image_zpow hτ.measurableSet T n, ?_⟩
  have hset : (⋃ n ∈ A, (zpow T n) '' E) = ⋃ n ∈ hAfin.toFinset, (zpow T n) '' E := by
    ext x; simp
  have hpwd : (hAfin.toFinset : Set ℤ).PairwiseDisjoint (fun n : ℤ ↦ (zpow T n) '' E) := by
    rw [Set.Finite.coe_toFinset]; exact hτ.pairwiseDisjoint.subset hA
  have hμ : μ (⋃ n ∈ hAfin.toFinset, (zpow T n) '' E) = hAfin.toFinset.card • μ E := by
    rw [measure_biUnion_finset hpwd (fun n _ ↦ measurableSet_image_zpow hτ.measurableSet T n)]
    simp [measure_image_zpow hT]
  rw [hset, Measure.real, hμ, ENNReal.toReal_nsmul, ← Measure.real,
    ← Set.ncard_eq_toFinset_card A hAfin, nsmul_eq_mul]

/-- A Rohlin tower of height $N$ and base $E$ witnesses the $\delta$-nonrecurrence of
$S \subseteq \mathbb{Z}$ with respect to $\mu$ if there exists $A \subseteq [0, N)$ such that
$A + S \subseteq [0, N)$, $A \cap (A + S) = \varnothing$, and $|A|\,\mu(E) > \delta$. -/
def RohlinWitnessesDeltaNonrecurrence {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) (N : ℕ) (E : Set X) (δ : ℝ) (S : Set ℤ) : Prop :=
  IsRohlinTower T N E ∧
    ∃ A : Set ℤ, A ⊆ Set.Ico (0 : ℤ) N ∧ A + S ⊆ Set.Ico (0 : ℤ) N ∧
      Disjoint A (A + S) ∧ δ < (A.ncard : ℝ) * μ.real E

/-- Definitional expansion of `RohlinWitnessesDeltaNonrecurrence`. -/
lemma rohlinWitnessesDeltaNonrecurrence_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) (N : ℕ) (E : Set X) (δ : ℝ) (S : Set ℤ) :
    RohlinWitnessesDeltaNonrecurrence μ T N E δ S =
      (IsRohlinTower T N E ∧
        ∃ A : Set ℤ, A ⊆ Set.Ico (0 : ℤ) N ∧ A + S ⊆ Set.Ico (0 : ℤ) N ∧
          Disjoint A (A + S) ∧ δ < (A.ncard : ℝ) * μ.real E) := rfl

@[simp, grind =]
lemma rohlinWitnessesDeltaNonrecurrence_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} {N : ℕ} {E : Set X} {δ : ℝ} {S : Set ℤ} :
    RohlinWitnessesDeltaNonrecurrence μ T N E δ S ↔
      IsRohlinTower T N E ∧
        ∃ A : Set ℤ, A ⊆ Set.Ico (0 : ℤ) N ∧ A + S ⊆ Set.Ico (0 : ℤ) N ∧
          Disjoint A (A + S) ∧ δ < (A.ncard : ℝ) * μ.real E := Iff.rfl

/-- Projection to the underlying `IsRohlinTower` hypothesis of
`RohlinWitnessesDeltaNonrecurrence`. -/
theorem RohlinWitnessesDeltaNonrecurrence.isRohlinTower {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} {N : ℕ} {E : Set X} {δ : ℝ} {S : Set ℤ}
    (h : RohlinWitnessesDeltaNonrecurrence μ T N E δ S) : IsRohlinTower T N E := h.1

private lemma disjoint_biUnion_rohlinTower_zpow
    {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {N : ℕ} {E' : Set X}
    (hτ' : IsRohlinTower T N E') {A S : Set ℤ}
    (hA : A ⊆ Set.Ico (0 : ℤ) N) (hAS : A + S ⊆ Set.Ico (0 : ℤ) N)
    (hdisjA : Disjoint A (A + S)) {s : ℤ} (hs : s ∈ S) :
    Disjoint (⋃ n ∈ A, (zpow T n) '' E') ((zpow T s) '' (⋃ n ∈ A, (zpow T n) '' E')) := by
  rw [Set.disjoint_left]
  rintro x hx₁ ⟨y, hy, rfl⟩
  obtain ⟨a₁, ha₁, hx_a₁⟩ := Set.mem_iUnion₂.mp hx₁
  obtain ⟨a₂, ha₂, hy_a₂⟩ := Set.mem_iUnion₂.mp hy
  have hx_a₂ : zpow T s y ∈ (zpow T (a₂ + s)) '' E' :=
    add_comm a₂ s ▸ image_zpow_add T s a₂ E' ▸ Set.mem_image_of_mem _ hy_a₂
  have ha₂s_mem : a₂ + s ∈ A + S := ⟨a₂, ha₂, s, hs, rfl⟩
  have hne : a₁ ≠ a₂ + s := fun heq ↦ Set.disjoint_left.mp hdisjA ha₁ (heq ▸ ha₂s_mem)
  exact Set.disjoint_left.mp (hτ'.pairwiseDisjoint (hA ha₁) (hAS ha₂s_mem) hne) hx_a₁ hx_a₂

/-- If a Rohlin tower witnesses the $\delta$-nonrecurrence of $S$ on a probability-preserving
system, then $S$ is $\delta$-nonrecurrent. -/
theorem RohlinWitnessesDeltaNonrecurrence.isDeltaNonrecurrent
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {N : ℕ} {E : Set X} {δ : ℝ} {S : Set ℤ}
    (h : RohlinWitnessesDeltaNonrecurrence μ T N E δ S) :
    IsDeltaNonrecurrent δ S := by
  obtain ⟨hτ, A, hA, hAS, hdisjA, hmeas⟩ := h
  obtain ⟨hD_meas, hD_real⟩ := measurableSet_and_measureReal_biUnion_rohlinTower hT hτ hA
  exact isDeltaNonrecurrent_of_measurePreserving μ hT hD_meas (hD_real.symm ▸ hmeas) fun s hs ↦
    disjoint_biUnion_rohlinTower_zpow hτ hA hAS hdisjA hs

/-- **Rohlin tower pair-extension (sumset form)**: if $E \subseteq E'$ are bases of Rohlin towers
of height $N$ on a probability-preserving system $(X, \mu, T)$ and the tower over $E$ witnesses the
$\delta$-nonrecurrence of $S$, then $S + \{n \in \mathbb{Z} \mid T^n E \subseteq E'\}$ is
$\delta$-nonrecurrent. -/
theorem isDeltaNonrecurrent_add_of_rohlinTower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {N : ℕ} {E E' : Set X} {δ : ℝ} {S : Set ℤ}
    (hτ : RohlinWitnessesDeltaNonrecurrence μ T N E δ S)
    (hτ' : IsRohlinTower T N E') (hEE' : E ⊆ E') :
    IsDeltaNonrecurrent δ (S + {n : ℤ | (zpow T n) '' E ⊆ E'}) := by
  obtain ⟨hτE, A, hA, hAS, hdisjA, hmeas⟩ := hτ
  let D : Set X := ⋃ a ∈ A, (zpow T a) '' E
  let D' : Set X := ⋃ a ∈ A, (zpow T a) '' E'
  obtain ⟨hD_meas, hD_real⟩ := measurableSet_and_measureReal_biUnion_rohlinTower hT hτE hA
  have hDD' : D ⊆ D' := Set.biUnion_mono rfl.subset fun a _ ↦ Set.image_mono hEE'
  refine isDeltaNonrecurrent_of_measurePreserving μ hT hD_meas (hD_real.symm ▸ hmeas) ?_
  rintro _ ⟨s, hs, s', hs', rfl⟩
  rw [Set.mem_ofPred_eq] at hs'
  have hs'D : (zpow T s') '' D ⊆ D' := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hy_a⟩ := Set.mem_iUnion₂.mp hy
    have hmem : zpow T s' y ∈ (zpow T a) '' ((zpow T s') '' E) := by
      rw [image_zpow_image_zpow, add_comm, ← image_zpow_image_zpow]
      exact Set.mem_image_of_mem _ hy_a
    exact Set.mem_biUnion ha (Set.image_mono hs' hmem)
  have hss'D : (zpow T (s + s')) '' D ⊆ (zpow T s) '' D' :=
    (image_zpow_add T s s' D).symm ▸ Set.image_mono hs'D
  exact (disjoint_biUnion_rohlinTower_zpow hτ' hA hAS hdisjA hs).mono hDD' hss'D

/-- **Rohlin tower pair-extension**: if $E \subseteq E'$ are bases of Rohlin towers of height $N$
on a probability-preserving system $(X, \mu, T)$ and the tower over $E$ witnesses the
$\delta$-nonrecurrence of $S$, then
$S \cup (S + \{n \in \mathbb{Z} \mid T^n E \subseteq E'\})$ is $\delta$-nonrecurrent. -/
theorem isDeltaNonrecurrent_union_add_of_rohlinTower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {N : ℕ} {E E' : Set X} {δ : ℝ} {S : Set ℤ}
    (hτ : RohlinWitnessesDeltaNonrecurrence μ T N E δ S)
    (hτ' : IsRohlinTower T N E') (hEE' : E ⊆ E') :
    IsDeltaNonrecurrent δ (S ∪ (S + {n : ℤ | (zpow T n) '' E ⊆ E'})) := by
  have hsub : S ∪ (S + {n : ℤ | (zpow T n) '' E ⊆ E'}) ⊆
      S + {n : ℤ | (zpow T n) '' E ⊆ E'} :=
    Set.union_subset
      (fun s hs ↦ ⟨s, hs, 0, by rintro _ ⟨x, hx, rfl⟩; exact hEE' hx, add_zero s⟩) Subset.rfl
  exact (isDeltaNonrecurrent_add_of_rohlinTower hT hτ hτ' hEE').anti_right hsub

end RohlinTowers

/-! ### 6. Finite-Interval Realizations of $\delta$-Nonrecurrence -/

section DensityIntervals

/-- **Finite-interval realization of $\delta$-nonrecurrence**: if $S \subseteq \mathbb{Z}$ is
finite and $\delta$-nonrecurrent, then for all sufficiently large $N \in \mathbb{N}$ there exists
$A \subseteq \{0, \dots, N - 1\}$ with $|A| > \delta N$, $A \cap (A + S) = \varnothing$, and
$A + S \subseteq \{0, \dots, N - 1\}$. -/
theorem exists_interval_subset_of_isDeltaNonrecurrent {δ : ℝ} {S : Set ℤ} (hS : S.Finite)
    (hrec : IsDeltaNonrecurrent δ S) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ A ⊆ Set.Ico (0 : ℤ) N,
      δ * (N : ℝ) < (A.ncard : ℝ) ∧ Disjoint A (A + S) ∧ A + S ⊆ Set.Ico (0 : ℤ) N := by
  obtain ⟨X, _, μ, _, T, hT, D, hD, hδD, hdisjD⟩ :=
    isDeltaNonrecurrent_iff_exists_measurePreserving.mp hrec
  obtain ⟨x, L, hLD, hconv, hBB⟩ :=
    exists_point_tendsto_hitting_density_ge_measureReal μ hT hD
  let B : Set ℤ := {n : ℤ | zpow T n x ∈ D}
  have hδL : δ < L := hδD.trans_le hLD
  let ε : ℝ := L - δ
  have hε : 0 < ε := sub_pos.mpr hδL
  have hdisjBS : Disjoint B (B + S) := Set.disjoint_left.mpr fun m hmB ⟨b, hbB, s, hsS, hms⟩ ↦ by
    have hm' : b + s ∈ B := by simpa [hms] using hmB
    have hne : (D ∩ (zpow T s) '' D).Nonempty :=
      hBB ⟨b + s, hm', b, hbB, add_sub_cancel_left b s⟩
    exact Set.disjoint_left.mp (hdisjD s hsS) hne.some_mem.1 hne.some_mem.2
  let M : ℕ := hS.toFinset.sup Int.natAbs
  have hs_bound : ∀ s ∈ S, -(M : ℤ) ≤ s ∧ s ≤ (M : ℤ) := fun s hs ↦ by
    have hle : s.natAbs ≤ M := Finset.le_sup (hS.mem_toFinset.mpr hs)
    omega
  filter_upwards [eventually_ge_atTop (max 1 (2 * M)),
    hconv.eventually (lt_mem_nhds (by linarith : L - ε / 2 < L)),
    (tendsto_const_div_atTop_nhds_zero_nat ((2 * M : ℕ) : ℝ)).eventually
      (gt_mem_nhds (half_pos hε))] with N hN1 hN2 hN3
  have h2MN : 2 * M ≤ N := (le_max_right 1 (2 * M)).trans hN1
  let A : Set ℤ := B ∩ Set.Ico (M : ℤ) ((N : ℤ) - (M : ℤ))
  have hA_sub : A ⊆ Set.Ico (0 : ℤ) N := fun z hz ↦ by
    have hzI := hz.2; rw [Set.mem_Ico] at hzI ⊢; omega
  have hAS_disj : Disjoint A (A + S) :=
    hdisjBS.mono Set.inter_subset_left (Set.add_subset_add_right Set.inter_subset_left)
  have hAS_sub : A + S ⊆ Set.Ico (0 : ℤ) N := by
    rintro _ ⟨a, ha, s, hs, rfl⟩
    dsimp only; have haI := ha.2; have hsb := hs_bound s hs; rw [Set.mem_Ico] at haI ⊢; omega
  have hB_cover : B ∩ Set.Ico (0 : ℤ) N ⊆
      A ∪ (Set.Ico (0 : ℤ) M ∪ Set.Ico ((N : ℤ) - (M : ℤ)) N) := fun z ⟨hzB, hzI⟩ ↦ by
    rw [Set.mem_Ico] at hzI
    by_cases hleft : z < (M : ℤ)
    · exact Or.inr (Or.inl ⟨hzI.1, hleft⟩)
    · by_cases hright : z < (N : ℤ) - (M : ℤ)
      · exact Or.inl ⟨hzB, ⟨by omega, hright⟩⟩
      · exact Or.inr (Or.inr ⟨by omega, hzI.2⟩)
  have h2MN : 2 * M ≤ N := (le_max_right 1 (2 * M)).trans hN1
  have hcard_l : (Set.Ico (0 : ℤ) M).ncard = M := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]; omega
  have hcard_r : (Set.Ico ((N : ℤ) - (M : ℤ)) N).ncard = M := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]; omega
  have hncard_le : (B ∩ Set.Ico (0 : ℤ) N).ncard ≤ A.ncard + 2 * M := by
    have hfin_cov : (A ∪ (Set.Ico (0 : ℤ) M ∪ Set.Ico ((N : ℤ) - (M : ℤ)) N)).Finite :=
      ((Set.finite_Ico (0 : ℤ) N).subset hA_sub).union
        ((Set.finite_Ico _ _).union (Set.finite_Ico _ _))
    calc (B ∩ Set.Ico (0 : ℤ) N).ncard
        ≤ (A ∪ (Set.Ico (0 : ℤ) M ∪ Set.Ico ((N : ℤ) - (M : ℤ)) N)).ncard :=
          Set.ncard_le_ncard hB_cover hfin_cov
      _ ≤ A.ncard + ((Set.Ico (0 : ℤ) M).ncard + (Set.Ico ((N : ℤ) - (M : ℤ)) N).ncard) :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
      _ = A.ncard + 2 * M := by rw [hcard_l, hcard_r]; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left 1 (2 * M)).trans hN1)
  have hdiv_gt : δ < (A.ncard : ℝ) / (N : ℝ) := by
    have hreal_le : ((B ∩ Set.Ico (0 : ℤ) N).ncard : ℝ) ≤ (A.ncard : ℝ) + ((2 * M : ℕ) : ℝ) := by
      exact_mod_cast hncard_le
    have hdiv_ge : ((B ∩ Set.Ico (0 : ℤ) N).ncard : ℝ) / (N : ℝ) -
        ((2 * M : ℕ) : ℝ) / (N : ℝ) ≤ (A.ncard : ℝ) / (N : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith [sub_sub_cancel L δ]
  exact ⟨A, hA_sub, (lt_div_iff₀ hN_pos).mp hdiv_gt, hAS_disj, hAS_sub⟩

/-- **Prime-length interval realization of $\delta$-nonrecurrence**: if $S \subseteq \mathbb{Z}$ is
finite and $\delta$-nonrecurrent, then there exist a prime $p$ and $A \subseteq \{0, \dots, p - 1\}$
with $|A| > \delta p$, $A \cap (A + S) = \varnothing$, and $A + S \subseteq \{0, \dots, p - 1\}$. -/
theorem exists_prime_interval_subset_of_isDeltaNonrecurrent {δ : ℝ} {S : Set ℤ} (hS : S.Finite)
    (hrec : IsDeltaNonrecurrent δ S) :
    ∃ p : ℕ, Nat.Prime p ∧ ∃ A ⊆ Set.Ico (0 : ℤ) p,
      δ * (p : ℝ) < (A.ncard : ℝ) ∧ Disjoint A (A + S) ∧ A + S ⊆ Set.Ico (0 : ℤ) p := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (exists_interval_subset_of_isDeltaNonrecurrent hS hrec)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N₀
  exact ⟨p, hp_prime, hN₀ p hp_ge⟩

end DensityIntervals

/-! ### 7. Elementary Closure Properties of Measurable Nonrecurrence -/

section ElementaryNonrecurrence

/-- If neither $R \subseteq \mathbb{Z}$ nor $S \subseteq \mathbb{Z}$ is a set of measurable
recurrence, then $R \cup S$ is not a set of measurable recurrence. -/
theorem not_isMeasurableRecurrenceSet_union {R S : Set ℤ}
    (hR : ¬ IsMeasurableRecurrenceSet R) (hS : ¬ IsMeasurableRecurrenceSet S) :
    ¬ IsMeasurableRecurrenceSet (R ∪ S) := by
  rw [isMeasurableRecurrenceSet_iff] at hR hS
  push Not at hR hS
  obtain ⟨X₁, _, μ₁, _, T₁, hT₁, D₁, hD₁, hμ₁, hdisj₁⟩ := hR
  obtain ⟨X₂, _, μ₂, _, T₂, hT₂, D₂, hD₂, hμ₂, hdisj₂⟩ := hS
  intro hrec
  let μ : Measure (X₁ × X₂) := μ₁.prod μ₂
  let T : (X₁ × X₂) ≃ᵐ (X₁ × X₂) := T₁.prodCongr T₂
  have hμD_pos : 0 < μ (D₁ ×ˢ D₂) := by
    dsimp only [μ]; rw [Measure.prod_prod]; exact ENNReal.mul_pos hμ₁.ne' hμ₂.ne'
  obtain ⟨n, hn, ⟨⟨y₁, y₂⟩, hyD, ⟨z₁, z₂⟩, hzD, hTz⟩⟩ :=
    hrec (X₁ × X₂) μ T (hT₁.prod hT₂) (D₁ ×ˢ D₂) (hD₁.prod hD₂) hμD_pos
  have hTz' : (zpow T₁ n z₁, zpow T₂ n z₂) = (y₁, y₂) := by
    dsimp only [T] at hTz; rw [prodCongr_zpow] at hTz; exact hTz
  rcases hn with hnR | hnS
  · exact Set.eq_empty_iff_forall_notMem.mp (hdisj₁ n hnR) y₁
      ⟨hyD.1, z₁, hzD.1, (Prod.mk.inj hTz').1⟩
  · exact Set.eq_empty_iff_forall_notMem.mp (hdisj₂ n hnS) y₂
      ⟨hyD.2, z₂, hzD.2, (Prod.mk.inj hTz').2⟩

private def zmodAddOneMeasurableEquiv (N : ℕ) [NeZero N] : ZMod N ≃ᵐ ZMod N where
  toEquiv := Equiv.addRight (1 : ZMod N)
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma zmodAddOneMeasurableEquiv_zpow_apply (N : ℕ) [NeZero N] (n : ℤ) (x : ZMod N) :
    zpow (zmodAddOneMeasurableEquiv N) n x = x + (n : ZMod N) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [add_comm, zpow_add_apply, zpow_one, ih]
      dsimp [zmodAddOneMeasurableEquiv]; push_cast; ring
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add_apply, zpow_neg_one, ih]
      dsimp [zmodAddOneMeasurableEquiv]; push_cast; ring

/-- For every finite set $S \subseteq \mathbb{Z}$, the punctured set $S \setminus \{0\}$ is not a
set of measurable recurrence. -/
theorem not_isMeasurableRecurrenceSet_diff_zero_of_finite {S : Set ℤ} (hS : S.Finite) :
    ¬ IsMeasurableRecurrenceSet (S \ {0}) := by
  let N : ℕ := 1 + hS.toFinset.sup Int.natAbs
  have hN_pos : 0 < N := by omega
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  let μ : Measure (ZMod N) := ((N : ℝ≥0∞)⁻¹) • ∑ i : ZMod N, Measure.dirac i
  have hμ_sing : ∀ j : ZMod N, μ {j} = (N : ℝ≥0∞)⁻¹ := fun j ↦ by
    rw [smul_apply, sum_apply, smul_eq_mul, Finset.sum_eq_single j]
    · rw [Measure.dirac_apply' _ (MeasurableSet.singleton j), Set.indicator_of_mem rfl,
        Pi.one_apply, mul_one]
    · intro b _ hbj
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton j),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hbj)]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  let _ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, sum_apply, smul_eq_mul, measure_univ, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)⟩
  let T : ZMod N ≃ᵐ ZMod N := zmodAddOneMeasurableEquiv N
  have hT_mp : MeasurePreserving T μ μ := ⟨T.measurable, Measure.ext_of_singleton fun j ↦ by
    rw [Measure.map_apply T.measurable (MeasurableSet.singleton j), hμ_sing]
    have hpre : T ⁻¹' {j} = {j - 1} := by
      ext x; change x + 1 = j ↔ x = j - 1; rw [eq_sub_iff_add_eq]
    rw [hpre, hμ_sing]⟩
  have hμ0_pos : 0 < μ {(0 : ZMod N)} := hμ_sing 0 ▸ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top N)
  intro hrec
  obtain ⟨n, ⟨hnS, hn0⟩, y, hy0, z, hz0, hTz⟩ :=
    hrec (ZMod N) μ T hT_mp {(0 : ZMod N)} (MeasurableSet.singleton 0) hμ0_pos
  rw [Set.mem_singleton_iff] at hy0 hz0 hn0
  subst hy0 hz0
  have hn_zmod : (n : ZMod N) = 0 := by
    have h := zmodAddOneMeasurableEquiv_zpow_apply N n 0
    rw [zero_add] at h
    exact h.symm.trans hTz
  have hge : N ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) <| by
    simpa only [Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd n N).mp hn_zmod)
  have hle : n.natAbs ≤ hS.toFinset.sup Int.natAbs := Finset.le_sup (hS.mem_toFinset.mpr hnS)
  omega

end ElementaryNonrecurrence

end Papers.arxiv_2002_06994
