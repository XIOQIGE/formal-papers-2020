module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Conglomerated filters, statistical measures, and representations by ultrafilters",
   arXiv:2012.02866v1, https://arxiv.org/abs/2012.02866v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.Analytic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2012_02866.Defs

import PaperLib.Order.Filter.BoundedUltralimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Measurability of Statistical Filters and Non-Representability by Countable Ultrafilter Families

This module formalizes under standard Lean axioms the product-measure measurability results on
Cantor space $2^{\mathbb{N}} = (\mathbb{N} \to \mathrm{Bool})$, Sierpiński's outer-measure theorem
for free ultrafilters, Talagrand's outer-measure and non-measurability theorem for countable
intersections of free ultrafilters, and the Strong Law of Large Numbers construction of
$\nu$-measurable shift-invariant statistical filters that cannot be represented as countable
intersections of ultrafilters, from Vladimir Kadets and Dmytro Seliutin, *Conglomerated filters,
statistical measures, and representations by ultrafilters* (`arXiv:2012.02866v1`,
`main.tex`).

## Main declarations

- **Fair-coin product measure on Cantor space**:
  - `coinBoolMeasure`, `coinBoolMeasure_def`, `coinBoolMeasure_singleton_false`,
    `coinBoolMeasure_singleton_true`, `coinBoolMeasure_singleton`, `coinBoolMeasure_univ`,
    `isProbabilityMeasure_coinBoolMeasure`: the fair Bernoulli probability measure
    $p(\{\mathrm{false}\}) = p(\{\mathrm{true}\}) = \tfrac{1}{2}$ on `Bool`.
  - `cantorCoinMeasure`, `cantorCoinMeasure_def`, `isProbabilityMeasure_cantorCoinMeasure`,
    `measurePreserving_bitCompl_cantorCoinMeasure`, `cantorCoinMeasure_preimage_bitCompl`: the
    standard product probability measure $\nu$ on `ℕ → Bool` (whose outer-measure evaluation on
    arbitrary subsets is $\nu^*$, and whose null-measurable sets `MeasureTheory.NullMeasurableSet`
    form the completed $\sigma$-algebra $\Sigma$ of $\nu$-measurable sets) and measure preservation
    of coordinatewise complementation $A \mapsto \mathbb{N} \setminus A$.
- **Sierpiński's theorem and Talagrand's countable-intersection theorem**:
  - `cantorCoinMeasure_ultrafilter_eq_one`,
    `cantorCoinMeasure_negligibleIdeal_ultrafilter_eq_one`, `not_nullMeasurableSet_ultrafilter`,
    `not_measurableSet_ultrafilter`: Sierpiński's theorem $\nu^*(\mathfrak{U}) = 1$,
    $\nu^*(\mathcal{I}(\mathfrak{U})) = 1$, and $\nu$-non-measurability for every free ultrafilter
    $\mathfrak{U}$ on `ℕ`.
  - `cantorCoinMeasure_countable_ultrafilterInter_eq_one`,
    `cantorCoinMeasure_negligibleIdeal_countable_ultrafilterInter_eq_one`,
    `not_nullMeasurableSet_countable_ultrafilterInter`,
    `not_measurableSet_countable_ultrafilterInter`: Talagrand's theorem $\nu^*(\mathfrak{F}) = 1$,
    $\nu^*(\mathcal{I}(\mathfrak{F})) = 1$, and $\nu$-non-measurability for every filter
    $\mathfrak{F}$ represented as a non-empty countable intersection of free ultrafilters on `ℕ`.
- **Cesàro ultrafilter statistical measures and non-representability**:
  - `cesaroUltrafilterMeasure`, `cesaroUltrafilterMeasure_apply`,
    `cesaroUltrafilterMeasure_image_succ`,
    `mem_statisticalFilter_cesaroUltrafilterMeasure_image_succ_iff`: the shift-invariant
    statistical measure $\mu_{\mathfrak{U}}(A) = \lim_{\mathfrak{U}} \frac{1}{n + 1} \sum_{k=0}^n
    \mathbf{1}_A(k)$ associated with a free ultrafilter $\mathfrak{U}$ on `ℕ`.
  - `cantorCoinMeasure_cesaroUltrafilterMeasure_eq_half`,
    `nullMeasurableSet_cesaroUltrafilterMeasure_eq_half`,
    `cantorCoinMeasure_statisticalFilter_cesaroUltrafilterMeasure_eq_zero`,
    `nullMeasurableSet_statisticalFilter_cesaroUltrafilterMeasure`: Strong Law of Large Numbers
    evaluation $\nu(\{A \in 2^{\mathbb{N}} \mid \mu_{\mathfrak{U}}(A) = \tfrac{1}{2}\}) = 1$,
    yielding $\nu(\mathfrak{F}_{\mu_{\mathfrak{U}}}) = 0$ and $\nu$-measurability of
    $\mathfrak{F}_{\mu_{\mathfrak{U}}}$.
  - `not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure`,
    `not_exists_countable_ultrafilterInter_eq_cesaroUltrafilterMeasure`,
    `exists_statisticalMeasure_not_countable_ultrafilterRep`,
    `exists_shiftInvariant_statisticalMeasure_not_countable_ultrafilterRep`: no filter of the form
    $\mathfrak{F}_{\mu_{\mathfrak{U}}}$ admits a countable ultrafilter representation, providing
    shift-invariant statistical filters not representable as countable intersections of
    ultrafilters.

## Source correspondence

Corresponds to `main.tex`:
- Section 4.2 (lines 592–598): `coinBoolMeasure`, `cantorCoinMeasure`,
  `measurePreserving_bitCompl_cantorCoinMeasure`, `cantorCoinMeasure_ultrafilter_eq_one`,
  `cantorCoinMeasure_countable_ultrafilterInter_eq_one`,
  `cantorCoinMeasure_negligibleIdeal_countable_ultrafilterInter_eq_one`,
  `not_nullMeasurableSet_countable_ultrafilterInter`.
- Section 4.2, lines 599–603 and Corollary 4.5 (`\label{cor-stat-not-cinter}`, lines 605–608):
  `cesaroUltrafilterMeasure`, `cantorCoinMeasure_cesaroUltrafilterMeasure_eq_half`,
  `cantorCoinMeasure_statisticalFilter_cesaroUltrafilterMeasure_eq_zero`,
  `nullMeasurableSet_statisticalFilter_cesaroUltrafilterMeasure`,
  `not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure`,
  `exists_statisticalMeasure_not_countable_ultrafilterRep`.
- Section 4.3 (line 618): `cesaroUltrafilterMeasure_image_succ`,
  `mem_statisticalFilter_cesaroUltrafilterMeasure_image_succ_iff`,
  `exists_shiftInvariant_statisticalMeasure_not_countable_ultrafilterRep`.
-/

@[expose] public section

namespace Papers.arxiv_2012_02866

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Fair-coin product measure on Cantor space -/

/-- The fair Bernoulli probability measure on `Bool`, assigning mass $\tfrac{1}{2}$ to `false` and
mass $\tfrac{1}{2}$ to `true`. -/
noncomputable def coinBoolMeasure : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac false + MeasureTheory.Measure.dirac true)

/-- Definitional formula for `coinBoolMeasure`. -/
theorem coinBoolMeasure_def :
    coinBoolMeasure =
      (1 / 2 : ENNReal) • (MeasureTheory.Measure.dirac false + MeasureTheory.Measure.dirac true) :=
  rfl

/-- `coinBoolMeasure` assigns mass `1 / 2` to `{false}`. -/
@[simp]
theorem coinBoolMeasure_singleton_false : coinBoolMeasure {false} = 1 / 2 := by
  simp [coinBoolMeasure_def]

/-- `coinBoolMeasure` assigns mass `1 / 2` to `{true}`. -/
@[simp]
theorem coinBoolMeasure_singleton_true : coinBoolMeasure {true} = 1 / 2 := by
  simp [coinBoolMeasure_def]

/-- `coinBoolMeasure` assigns mass `1 / 2` to each singleton `{b}` in `Bool`. -/
theorem coinBoolMeasure_singleton (b : Bool) : coinBoolMeasure {b} = 1 / 2 := by
  cases b <;> simp

/-- `coinBoolMeasure` assigns total mass `1` to `Set.univ`. -/
theorem coinBoolMeasure_univ : coinBoolMeasure Set.univ = 1 := by
  rw [coinBoolMeasure_def]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  have h12 : (1 : ENNReal) + 1 = 2 := one_add_one_eq_two
  rw [h12]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `coinBoolMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_coinBoolMeasure :
    MeasureTheory.IsProbabilityMeasure coinBoolMeasure :=
  ⟨coinBoolMeasure_univ⟩

private lemma measurable_from_discrete {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] (f : α → β) :
    Measurable f :=
  fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _

private lemma measurePreserving_not_coinBoolMeasure :
    MeasureTheory.MeasurePreserving Bool.not coinBoolMeasure coinBoolMeasure where
  measurable := measurable_from_discrete Bool.not
  map_eq := by
    classical
    ext s _
    rw [Measure.map_apply (measurable_from_discrete Bool.not)
      (DiscreteMeasurableSpace.forall_measurableSet s)]
    rw [coinBoolMeasure_def, smul_apply, add_apply, smul_apply, add_apply,
      Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
      simp [Set.indicator, hf, ht, add_comm]

/-- The standard fair-coin product probability measure $\nu$ on Cantor space `ℕ → Bool`. Since
`MeasureTheory.Measure` extends `MeasureTheory.OuterMeasure`, evaluating `cantorCoinMeasure s` on
an arbitrary subset `s : Set (ℕ → Bool)` computes the outer measure $\nu^*(s)$, and
`MeasureTheory.NullMeasurableSet s cantorCoinMeasure` characterizes $\nu$-measurability. -/
noncomputable def cantorCoinMeasure : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ coinBoolMeasure)

/-- Definitional formula for `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_def :
    cantorCoinMeasure = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ coinBoolMeasure) :=
  rfl

/-- `cantorCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance isProbabilityMeasure_cantorCoinMeasure :
    MeasureTheory.IsProbabilityMeasure cantorCoinMeasure := by
  rw [cantorCoinMeasure_def]
  infer_instance

/-- Coordinatewise Boolean negation `ω ↦ (fun n ↦ !ω n)` (representing set complementation
$A \mapsto \mathbb{N} \setminus A$ on $2^{\mathbb{N}}$) preserves `cantorCoinMeasure`. -/
theorem measurePreserving_bitCompl_cantorCoinMeasure :
    MeasureTheory.MeasurePreserving (fun ω : ℕ → Bool ↦ fun n : ℕ ↦ !ω n)
      cantorCoinMeasure cantorCoinMeasure where
  measurable := by fun_prop
  map_eq := by
    rw [cantorCoinMeasure_def,
      Measure.infinitePi_map_pi (fun _ : ℕ ↦ coinBoolMeasure)
        (fun _ ↦ measurable_from_discrete Bool.not)]
    simp only [measurePreserving_not_coinBoolMeasure.map_eq]

/-- Coordinatewise Boolean negation preserves the outer measure `cantorCoinMeasure s` of every
(not necessarily measurable) subset `s : Set (ℕ → Bool)`. -/
theorem cantorCoinMeasure_preimage_bitCompl (s : Set (ℕ → Bool)) :
    cantorCoinMeasure ((fun ω : ℕ → Bool ↦ fun n : ℕ ↦ !ω n) ⁻¹' s) = cantorCoinMeasure s := by
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    MeasurableEquiv.ofInvolutive (fun ω : ℕ → Bool ↦ fun n : ℕ ↦ !ω n)
      (fun ω ↦ by ext n; simp) (by fun_prop)
  have hmap : cantorCoinMeasure.map e = cantorCoinMeasure :=
    measurePreserving_bitCompl_cantorCoinMeasure.map_eq
  have happly : (cantorCoinMeasure.map e) s = cantorCoinMeasure (e ⁻¹' s) := e.map_apply s
  rw [hmap] at happly
  exact happly.symm

/-! ### 2. Step A: Outer measure `1` on `ℕ → Fin q` for free ultrafilters -/

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (ν : ι → Measure α) (s : Set α) :
    (∑ i ∈ I, ν i) s = ∑ i ∈ I, ν i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private noncomputable def unifFin (q : ℕ) : Measure (Fin q) :=
  (q : ENNReal)⁻¹ • ∑ a : Fin q, Measure.dirac a

private lemma unifFin_singleton (q : ℕ) (b : Fin q) :
    unifFin q {b} = (q : ENNReal)⁻¹ := by
  classical
  rw [unifFin, smul_apply, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b
    (fun a _ hab ↦ ite_eq_right_iff.mpr fun h ↦ (hab h).elim)
    (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
  simp

private instance isProbabilityMeasure_unifFin (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (unifFin q) where
  measure_univ := by
    rw [unifFin, smul_apply, measure_finset_sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne q)) (ENNReal.natCast_ne_top q)

private lemma unifFin_compl_singleton_zero (q : ℕ) [NeZero q] :
    unifFin q ({0}ᶜ : Set (Fin q)) = ((q - 1 : ℕ) : ENNReal) / (q : ENNReal) := by
  classical
  rw [unifFin, smul_apply, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _),
    Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
  have hsum : (∑ a : Fin q, if a ≠ 0 then (1 : ENNReal) else 0) =
      ((q - 1 : ℕ) : ENNReal) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun a : Fin q ↦ a ≠ 0) = Finset.univ.erase 0 := by
      ext a
      simp [and_comm]
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin q)),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, mul_comm, div_eq_mul_inv]

private lemma measurePreserving_sub_unifFin (q : ℕ) [NeZero q] (a : Fin q) :
    MeasurePreserving (fun b : Fin q ↦ b - a) (unifFin q) (unifFin q) where
  measurable := measurable_from_discrete (fun b : Fin q ↦ b - a)
  map_eq := by
    ext s _
    have hs : MeasurableSet s := DiscreteMeasurableSpace.forall_measurableSet s
    rw [Measure.map_apply (measurable_from_discrete _) hs]
    rw [unifFin, smul_apply, measure_finset_sum_apply, smul_apply, measure_finset_sum_apply]
    simp only [Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hs.preimage (measurable_from_discrete _)), smul_eq_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight a) (fun c : Fin q ↦ s.indicator (1 : Fin q → ENNReal) c)

private noncomputable def finSeqMeasure (q : ℕ) : Measure (ℕ → Fin q) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifFin q)

private instance isProbabilityMeasure_finSeqMeasure (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (finSeqMeasure q) := by
  dsimp [finSeqMeasure]
  infer_instance

private def zeroCoordSet (q : ℕ) [NeZero q] (U : Ultrafilter ℕ) : Set (ℕ → Fin q) :=
  {x : ℕ → Fin q | {n : ℕ | x n = 0} ∈ U}

private def patchPrefix {q : ℕ} (N : ℕ) (v : Fin N → Fin q) (x : ℕ → Fin q) : ℕ → Fin q :=
  fun n ↦ if h : n < N then v ⟨n, h⟩ else x n

private lemma measurable_patchPrefix {q : ℕ} (N : ℕ) (v : Fin N → Fin q) :
    Measurable (patchPrefix N v) := by
  refine Measurable.of_eval fun n ↦ ?_
  dsimp [patchPrefix]
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply n

private def shiftSeq {q : ℕ} (a : Fin q) (x : ℕ → Fin q) : ℕ → Fin q :=
  fun n ↦ x n - a

private lemma measurePreserving_shiftSeq (q : ℕ) [NeZero q] (a : Fin q) :
    MeasurePreserving (shiftSeq a) (finSeqMeasure q) (finSeqMeasure q) where
  measurable := Measurable.of_eval fun n ↦
    (measurable_from_discrete (fun b : Fin q ↦ b - a)).comp (measurable_pi_apply n)
  map_eq := by
    change Measure.map (fun (x : ℕ → Fin q) (n : ℕ) ↦ x n - a)
      (Measure.infinitePi (fun _ : ℕ ↦ unifFin q)) =
        Measure.infinitePi (fun _ : ℕ ↦ unifFin q)
    rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ unifFin q)
      (fun _ ↦ measurable_from_discrete (fun b : Fin q ↦ b - a))]
    simp only [(measurePreserving_sub_unifFin q a).map_eq]

private lemma exists_mem_ultrafilter_of_biUnion_mem {α ι : Type*} (U : Ultrafilter α)
    {I : Finset ι} {A : ι → Set α} (h : (⋃ i ∈ I, A i) ∈ U) :
    ∃ i ∈ I, A i ∈ U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty] at h
    exact (U.empty_notMem h).elim
  | insert a s ha ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x
      simp
    rw [hunion, Ultrafilter.union_mem_iff] at h
    rcases h with hAa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hAa⟩
    · obtain ⟨i, hi, hAi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hAi⟩

private lemma finSeqMeasure_zeroCoordSet_eq_one (q : ℕ) [NeZero q] {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    finSeqMeasure q (zeroCoordSet q U) = 1 := by
  let μ := finSeqMeasure q
  let S := zeroCoordSet q U
  let E : Set (ℕ → Fin q) := toMeasurable μ S
  have hSE : S ⊆ E := subset_toMeasurable μ S
  have hE_meas : MeasurableSet E := measurableSet_toMeasurable μ S
  let Estar : Set (ℕ → Fin q) := ⋂ (N : ℕ) (v : Fin N → Fin q), patchPrefix N v ⁻¹' E
  have hEstar_meas : MeasurableSet Estar :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun v ↦
      hE_meas.preimage (measurable_patchPrefix N v)
  have hEstar_sub_E : Estar ⊆ E := by
    intro x hx
    have hx0 := Set.mem_iInter.mp (Set.mem_iInter.mp hx 0) Fin.elim0
    have hpatch0 : patchPrefix 0 Fin.elim0 x = x := by
      ext n
      simp [patchPrefix]
    rwa [Set.mem_preimage, hpatch0] at hx0
  have hS_sub_Estar : S ⊆ Estar := by
    intro x hx
    refine Set.mem_iInter.mpr fun N ↦ Set.mem_iInter.mpr fun v ↦ ?_
    apply hSE
    have hcompl : (Set.Iio N)ᶜ ∈ U :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU (Set.Iio N) (Set.finite_lt_nat N)
    change {n : ℕ | patchPrefix N v x n = 0} ∈ U
    refine Filter.mem_of_superset (Filter.inter_mem hx hcompl) ?_
    rintro n ⟨hx0, hnN⟩
    change x n = 0 at hx0
    have hge : ¬ n < N := hnN
    simp [patchPrefix, hge, hx0]
  have htail : ∀ (N : ℕ) {x y : ℕ → Fin q}, (∀ n : ℕ, N ≤ n → x n = y n) →
      x ∈ Estar → y ∈ Estar := by
    intro N x y hxy hx
    refine Set.mem_iInter.mpr fun M ↦ Set.mem_iInter.mpr fun w ↦ ?_
    let K : ℕ := max M N
    let u : Fin K → Fin q := fun i ↦ patchPrefix M w y i.1
    have hEq : patchPrefix K u x = patchPrefix M w y := by
      ext n
      by_cases hnK : n < K
      · simp [patchPrefix, hnK, u]
      · have hMK : ¬ n < M := fun hnM ↦ hnK (lt_of_lt_of_le hnM (le_max_left M N))
        have hNK : N ≤ n := (le_max_right M N).trans (le_of_not_gt hnK)
        simp [patchPrefix, hnK, hMK, hxy n hNK]
    have hxK := Set.mem_iInter.mp (Set.mem_iInter.mp hx K) u
    rwa [Set.mem_preimage, hEq] at hxK
  -- Zero-one law for `Estar` via independence from every prefix `Set.Iio N`.
  have h01 : μ Estar = 0 ∨ μ Estar = 1 := by
    let m : ℕ → MeasurableSpace (ℕ → Fin q) :=
      fun N ↦ MeasurableSpace.comap (Set.Iio N).domRestrict MeasurableSpace.pi
    have hm_le : ∀ N : ℕ, m N ≤ MeasurableSpace.pi :=
      fun N ↦ (Set.measurable_restrict (Set.Iio N)).comap_le
    have hm1_le : MeasurableSpace.generateFrom {Estar} ≤ MeasurableSpace.pi :=
      MeasurableSpace.generateFrom_singleton_le hEstar_meas
    have hm_mono : Monotone m := by
      intro N M hNM
      let proj : (↥(Set.Iio M) → Fin q) → (↥(Set.Iio N) → Fin q) :=
        fun z i ↦ z ⟨i.1, lt_of_lt_of_le i.2 hNM⟩
      have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply _
      have hcomp : (Set.Iio N).domRestrict (π := fun _ : ℕ ↦ Fin q) =
          proj ∘ (Set.Iio M).domRestrict := rfl
      dsimp only [m]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hproj.comap_le
    have hm_indep : ∀ N : ℕ, Indep (m N) (MeasurableSpace.generateFrom {Estar}) μ := by
      intro N
      have hdisj : Disjoint (Set.Iio N) (Set.Ici N) :=
        Set.disjoint_left.mpr fun _ (hlt : _ < N) (hge : N ≤ _) ↦ not_lt_of_ge hge hlt
      have hind : Indep (m N)
          (MeasurableSpace.comap (Set.Ici N).domRestrict MeasurableSpace.pi) μ :=
        TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ unifFin q) hdisj
      let extTail : (↥(Set.Ici N) → Fin q) → (ℕ → Fin q) :=
        fun z n ↦ if hn : N ≤ n then z ⟨n, hn⟩ else 0
      have hext_meas : Measurable extTail := by
        refine Measurable.of_eval fun n ↦ ?_
        dsimp [extTail]
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
      have hEstar_tail : Estar = (Set.Ici N).domRestrict ⁻¹' (extTail ⁻¹' Estar) := by
        ext x
        have hagree : ∀ n : ℕ, N ≤ n → x n = extTail ((Set.Ici N).domRestrict x) n := by
          intro n hn
          simp [extTail, hn]
        exact ⟨fun hx ↦ htail N hagree hx, fun hx ↦ htail N (fun n hn ↦ (hagree n hn).symm) hx⟩
      have hm1_tail : MeasurableSpace.generateFrom {Estar} ≤
          MeasurableSpace.comap (Set.Ici N).domRestrict MeasurableSpace.pi := by
        refine MeasurableSpace.generateFrom_singleton_le ?_
        exact ⟨extTail ⁻¹' Estar, hEstar_meas.preimage hext_meas, hEstar_tail.symm⟩
      exact indep_of_indep_of_le_right hind hm1_tail
    have hpi_le : (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin q)) ≤ ⨆ N : ℕ, m N := by
      refine iSup_le fun n ↦ ?_
      have hcoord : (fun x : ℕ → Fin q ↦ x n) =
          (fun z : ↥(Set.Iio (n + 1)) → Fin q ↦ z ⟨n, Nat.lt_succ_self n⟩) ∘
            (Set.Iio (n + 1)).domRestrict := rfl
      rw [hcoord, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans (le_iSup m (n + 1))
    have hind_all : Indep (⨆ N : ℕ, m N) (MeasurableSpace.generateFrom {Estar}) μ :=
      indep_iSup_of_monotone hm_indep hm_le hm1_le hm_mono
    have hind_self : IndepSet Estar Estar μ :=
      indep_of_indep_of_le_left hind_all (hm1_le.trans hpi_le)
    exact measure_eq_zero_or_one_of_indepSet_self hind_self
  have hcover : (Set.univ : Set (ℕ → Fin q)) ⊆ ⋃ a : Fin q, shiftSeq a ⁻¹' Estar := by
    intro x _
    have huniv : (⋃ a ∈ (Finset.univ : Finset (Fin q)), {n : ℕ | x n = a}) ∈ U := by
      have heq : (⋃ a ∈ (Finset.univ : Finset (Fin q)), {n : ℕ | x n = a}) = Set.univ := by
        ext n
        simp
      rw [heq]
      exact Filter.univ_mem
    obtain ⟨a, -, ha⟩ := exists_mem_ultrafilter_of_biUnion_mem U huniv
    refine Set.mem_iUnion.mpr ⟨a, hS_sub_Estar ?_⟩
    change {n : ℕ | x n - a = 0} ∈ U
    simpa only [sub_eq_zero] using ha
  have hne_zero : μ Estar ≠ 0 := by
    intro h0
    have hshift0 : ∀ a : Fin q, μ (shiftSeq a ⁻¹' Estar) = 0 := fun a ↦ by
      rw [(measurePreserving_shiftSeq q a).measure_preimage hEstar_meas.nullMeasurableSet, h0]
    have h1 : (1 : ENNReal) ≤ 0 := by
      calc (1 : ENNReal)
          = μ Set.univ := measure_univ.symm
        _ ≤ μ (⋃ a : Fin q, shiftSeq a ⁻¹' Estar) := measure_mono hcover
        _ ≤ ∑ a : Fin q, μ (shiftSeq a ⁻¹' Estar) := measure_iUnion_fintype_le μ _
        _ = 0 := by simp [hshift0]
    exact one_ne_zero (le_antisymm h1 zero_le)
  have hEstar_one : μ Estar = 1 := h01.resolve_left hne_zero
  have hE_one : μ E = 1 := le_antisymm prob_le_one (hEstar_one ▸ measure_mono hEstar_sub_E)
  simpa only [E, measure_toMeasurable] using hE_one

/-! ### 3. Step B: Outer measure `1` of countable products in `Measure.infinitePi` -/

private def glueAt {α : ℕ → Type*} (m : ℕ) (w y : ∀ k : ℕ, α k) : ∀ k : ℕ, α k :=
  fun k ↦ if k < m then w k else y k

private lemma continuous_glueAt {α : ℕ → Type*} [∀ k, TopologicalSpace (α k)] (m : ℕ)
    (w : ∀ k : ℕ, α k) :
    Continuous (glueAt m w) := by
  refine continuous_pi fun k ↦ ?_
  dsimp [glueAt]
  split_ifs
  · exact continuous_const
  · exact continuous_apply k

private lemma glueAt_update_eq {α : ℕ → Type*} (m : ℕ) (w y : ∀ k : ℕ, α k) (z : α m) :
    glueAt m w (Function.update y m z) = glueAt (m + 1) (Function.update w m z) y := by
  ext k
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hlt' : k < m + 1 := Nat.lt_succ_of_lt hlt
    have hne : k ≠ m := ne_of_lt hlt
    simp [glueAt, hlt, hlt', Function.update_of_ne hne]
  · simp [glueAt]
  · have hnot1 : ¬ k < m := not_lt_of_gt hgt
    have hnot2 : ¬ k < m + 1 := not_lt.mpr (Nat.succ_le_of_lt hgt)
    have hne : k ≠ m := ne_of_gt hgt
    simp [glueAt, hnot1, hnot2, Function.update_of_ne hne]

private lemma infinitePi_apply_eq_lintegral_update {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (μ : ∀ k : ℕ, Measure (α k)) [∀ k, IsProbabilityMeasure (μ k)] (m : ℕ)
    {E : Set (∀ k : ℕ, α k)} (hE : MeasurableSet E) :
    ∃ f : α m → ENNReal, Measurable f ∧
      (∀ z : α m, f z = Measure.infinitePi μ ((fun y ↦ Function.update y m z) ⁻¹' E)) ∧
      Measure.infinitePi μ E = ∫⁻ z, f z ∂(μ m) := by
  let P : Measure (∀ k : ℕ, α k) := Measure.infinitePi μ
  obtain ⟨z₀⟩ : Nonempty (α m) := nonempty_of_isProbabilityMeasure (μ m)
  let S : Set ℕ := {m}
  let T : Set ℕ := ({m} : Set ℕ)ᶜ
  have hST : Disjoint S T := disjoint_compl_right
  let f₁ : (∀ i : S, α i.1) → α m := fun u ↦ u ⟨m, Set.mem_singleton m⟩
  let f₂ : (∀ i : T, α i.1) → ∀ k : ℕ, α k :=
    fun u k ↦ if hk : k = m then hk ▸ z₀ else u ⟨k, hk⟩
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k = m
    · subst hk
      simp [f₂, measurable_const]
    · simp only [f₂, hk, ↓reduceDIte]
      exact measurable_pi_apply (⟨k, hk⟩ : T)
  let kill : (∀ k : ℕ, α k) → ∀ k : ℕ, α k := f₂ ∘ T.domRestrict
  have hkill_meas : Measurable kill := hf₂.comp (Set.measurable_restrict T)
  have hproj_eq : f₁ ∘ S.domRestrict = (fun y : ∀ k : ℕ, α k ↦ y m) := rfl
  have hind : IndepFun (fun y : ∀ k : ℕ, α k ↦ y m) kill P := by
    rw [← hproj_eq]
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi μ hST).comp hf₁ hf₂
  have hprod_map : P.map (fun y ↦ (y m, kill y)) = (μ m).prod (P.map kill) := by
    rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply m).aemeasurable hkill_meas.aemeasurable,
      Measure.infinitePi_map_eval]
  let upd : α m × (∀ k : ℕ, α k) → ∀ k : ℕ, α k := fun p ↦ Function.update p.2 m p.1
  have hupd_meas : Measurable upd := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k = m
    · subst hk
      have heq : (fun p : α k × (∀ j : ℕ, α j) ↦ upd p k) = Prod.fst := by
        ext p
        simp [upd]
      rw [heq]
      exact measurable_fst
    · have heq : (fun p : α m × (∀ j : ℕ, α j) ↦ upd p k) =
          (fun f : ∀ j : ℕ, α j ↦ f k) ∘ Prod.snd := by
        ext p
        simp [upd, Function.update_of_ne hk]
      rw [heq]
      exact (measurable_pi_apply k).comp measurable_snd
  have hreconstruct : (upd ∘ fun y : ∀ k : ℕ, α k ↦ (y m, kill y)) = id := by
    ext y k
    by_cases hk : k = m
    · subst hk
      simp [upd]
    · simp [upd, kill, f₂, hk]
  have hmap_upd : ((μ m).prod (P.map kill)).map upd = P := by
    rw [← hprod_map, Measure.map_map hupd_meas ((measurable_pi_apply m).prodMk hkill_meas),
      hreconstruct, Measure.map_id]
  let ν : Measure (∀ k : ℕ, α k) := P.map kill
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hkill_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let B : Set (α m × (∀ k : ℕ, α k)) := upd ⁻¹' E
  have hB_meas : MeasurableSet B := hE.preimage hupd_meas
  let f : α m → ENNReal := fun z ↦ ν (Prod.mk z ⁻¹' B)
  have hf_meas : Measurable f := measurable_measure_prodMk_left hB_meas
  refine ⟨f, hf_meas, fun z ↦ ?_, ?_⟩
  · have hslice_meas : MeasurableSet (Prod.mk z ⁻¹' B) := hB_meas.preimage measurable_prodMk_left
    dsimp only [f, ν, P]
    rw [Measure.map_apply hkill_meas hslice_meas]
    congr 1
    ext y
    simp only [B, Set.mem_preimage, upd]
    have heq : Function.update (kill y) m z = Function.update y m z := by
      ext k
      by_cases hk : k = m
      · subst hk
        simp
      · simp [kill, f₂, hk]
    rw [heq]
  · calc P E
        = (((μ m).prod ν).map upd) E := by rw [hmap_upd]
      _ = ((μ m).prod ν) B := Measure.map_apply hupd_meas hE
      _ = ∫⁻ z, f z ∂(μ m) := Measure.prod_apply hB_meas

private lemma infinitePi_pi_univ_eq_one_of_forall_eq_one {α : ℕ → Type*}
    [∀ k, TopologicalSpace (α k)] [∀ k, PseudoMetrizableSpace (α k)]
    [∀ k, SecondCountableTopology (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, BorelSpace (α k)]
    (μ : ∀ k : ℕ, Measure (α k)) [∀ k, IsProbabilityMeasure (μ k)]
    (S : ∀ k : ℕ, Set (α k)) (hS : ∀ k : ℕ, μ k (S k) = 1) :
    Measure.infinitePi μ {x : ∀ k : ℕ, α k | ∀ k : ℕ, x k ∈ S k} = 1 := by
  let _ : ∀ k : ℕ, UniformSpace (α k) := fun k ↦ pseudoMetrizableSpaceUniformity (α k)
  have _ : ∀ k : ℕ, (uniformity (α k)).IsCountablyGenerated :=
    fun k ↦ pseudoMetrizableSpaceUniformity_countably_generated (α k)
  have : PseudoMetrizableSpace (∀ k : ℕ, α k) :=
    ⟨⟨Pi.uniformSpace α, rfl, by rw [Pi.uniformity]; infer_instance⟩⟩
  let P : Measure (∀ k : ℕ, α k) := Measure.infinitePi μ
  let T : Set (∀ k : ℕ, α k) := {x : ∀ k : ℕ, α k | ∀ k : ℕ, x k ∈ S k}
  let M : Set (∀ k : ℕ, α k) := (toMeasurable P T)ᶜ
  have hM_meas : MeasurableSet M := (measurableSet_toMeasurable P T).compl
  have hM_disj : ∀ x ∈ M, ¬ ∀ k : ℕ, x k ∈ S k :=
    fun x hx hall ↦ hx (subset_toMeasurable P T hall)
  have hM_zero : P M = 0 := by
    by_contra hpos_iff
    have hM_pos : 0 < P M := pos_iff_ne_zero.mpr hpos_iff
    obtain ⟨K, hKM, hK_closed, hK_pos⟩ :=
      hM_meas.exists_lt_isClosed_of_ne_top (measure_ne_top P M) hM_pos
    obtain ⟨w₀⟩ : Nonempty (∀ k : ℕ, α k) := nonempty_of_isProbabilityMeasure P
    have hstep : ∀ (m : ℕ) (w : ∀ k : ℕ, α k), 0 < P (glueAt m w ⁻¹' K) →
        ∃ z ∈ S m, 0 < P (glueAt (m + 1) (Function.update w m z) ⁻¹' K) := by
      intro m w hw
      have hEm : MeasurableSet (glueAt m w ⁻¹' K) :=
        hK_closed.measurableSet.preimage (continuous_glueAt m w).measurable
      obtain ⟨f, hf_meas, hf_eq, hPlint⟩ := infinitePi_apply_eq_lintegral_update μ m hEm
      let A : Set (α m) := f ⁻¹' Set.Ioi 0
      have hA_meas : MeasurableSet A := measurableSet_Ioi.preimage hf_meas
      have hA_pos : 0 < μ m A := by
        by_contra hA0_not
        have hA0 : μ m A = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hA0_not)
        have hae : f =ᵐ[μ m] 0 := by
          rw [Filter.EventuallyEq, ae_iff]
          have hsub : {z : α m | ¬ f z = 0} ⊆ A := fun z hz ↦ pos_iff_ne_zero.mpr hz
          exact measure_mono_null hsub hA0
        have hzero : ∫⁻ z, f z ∂(μ m) = 0 := by
          rw [lintegral_congr_ae hae]
          simp
        exact hw.ne' (hPlint.trans hzero)
      have hAS_ne : (A ∩ S m).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : S m ⊆ Aᶜ := Set.subset_compl_iff_disjoint_left.mpr
          (Set.disjoint_iff_inter_eq_empty.mpr hemp)
        have hAc_lt : μ m Aᶜ < 1 := by
          rw [prob_compl_eq_one_sub hA_meas]
          exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hA_pos.ne'
        have hle : (1 : ENNReal) ≤ μ m Aᶜ := hS m ▸ measure_mono hsub
        exact not_lt_of_ge hle hAc_lt
      obtain ⟨z, hzA, hzS⟩ := hAS_ne
      refine ⟨z, hzS, ?_⟩
      have hfz : 0 < f z := hzA
      rw [hf_eq z] at hfz
      have hpre : (fun y ↦ Function.update y m z) ⁻¹' (glueAt m w ⁻¹' K) =
          glueAt (m + 1) (Function.update w m z) ⁻¹' K := by
        ext y
        simp [Set.mem_preimage, glueAt_update_eq]
      rwa [hpre] at hfz
    -- Construct the recursive approximations `state m`.
    let state : ∀ m : ℕ, {w : ∀ k : ℕ, α k // 0 < P (glueAt m w ⁻¹' K)} :=
      Nat.rec
        ⟨w₀, by
          have hg0 : glueAt 0 w₀ = id := by ext y k; simp [glueAt]
          simpa only [hg0, Set.preimage_id] using hK_pos⟩
        (fun m ih ↦
          let h := hstep m ih.1 ih.2
          ⟨Function.update ih.1 m h.choose, h.choose_spec.2⟩)
    have hstate_succ : ∀ m : ℕ, (state (m + 1)).1 m ∈ S m := fun m ↦ by
      dsimp [state]
      simpa using (hstep m (state m).1 (state m).2).choose_spec.1
    have hstate_preserve : ∀ {i m : ℕ}, i < m → (state m).1 i = (state (i + 1)).1 i := by
      intro i m him
      induction m with
      | zero => exact (Nat.not_lt_zero i him).elim
      | succ m ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
        · have hupd : (state (m + 1)).1 i = (state m).1 i := by
            dsimp [state]
            exact Function.update_of_ne (ne_of_lt hlt) _ _
          exact hupd.trans (ih hlt)
        · rfl
    let x : ∀ k : ℕ, α k := fun i ↦ (state (i + 1)).1 i
    have hxS : ∀ k : ℕ, x k ∈ S k := hstate_succ
    have hglue_eq : ∀ m : ℕ, glueAt m x = glueAt m (state m).1 := by
      intro m
      ext y k
      by_cases hkm : k < m
      · simp [glueAt, hkm, x, hstate_preserve hkm]
      · simp [glueAt, hkm]
    have hex_seq : ∀ m : ℕ, ∃ y : ∀ k : ℕ, α k, glueAt m x y ∈ K := by
      intro m
      have hpos_m : 0 < P (glueAt m x ⁻¹' K) := by
        rw [hglue_eq m]
        exact (state m).2
      by_contra! hnot
      have hemp : glueAt m x ⁻¹' K = ∅ := Set.eq_empty_iff_forall_notMem.mpr hnot
      rw [hemp, measure_empty] at hpos_m
      exact lt_irrefl 0 hpos_m
    choose y hyK using hex_seq
    have htend : Tendsto (fun m : ℕ ↦ glueAt m x (y m)) atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop k] with m hkm
      simp [glueAt, hkm]
    have hxK : x ∈ K := hK_closed.mem_of_tendsto htend (Eventually.of_forall hyK)
    exact hM_disj x (hKM hxK) hxS
  have htoM : P (toMeasurable P T) = 1 := by
    have hcompl0 : 1 - P (toMeasurable P T) = 0 := by
      rw [← prob_compl_eq_one_sub (measurableSet_toMeasurable P T)]
      exact hM_zero
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl0)
  rwa [measure_toMeasurable] at htoM

/-! ### 4. Step C: Pushforward to Cantor space, Sierpiński's theorem, and Talagrand's theorem -/

private abbrev talagrandModulus (k : ℕ) : ℕ := (k + 2) ^ 2

private instance neZero_talagrandModulus (k : ℕ) : NeZero (talagrandModulus k) :=
  ⟨by dsimp [talagrandModulus]; positivity⟩

private noncomputable def colMeasure : Measure (∀ k : ℕ, Fin (talagrandModulus k)) :=
  Measure.infinitePi (fun k : ℕ ↦ unifFin (talagrandModulus k))

private instance isProbabilityMeasure_colMeasure : IsProbabilityMeasure colMeasure := by
  dsimp [colMeasure]
  infer_instance

private noncomputable def colHasZero (z : ∀ k : ℕ, Fin (talagrandModulus k)) : Bool :=
  @decide (∃ k : ℕ, z k = 0) (Classical.propDecidable _)

private lemma measurable_bool_of_measurableSet_true {Ω : Type*} [MeasurableSpace Ω] {g : Ω → Bool}
    (hg : MeasurableSet {z : Ω | g z = true}) :
    Measurable g := by
  classical
  intro s _
  have hdecomp : g ⁻¹' s =
      (if true ∈ s then {z : Ω | g z = true} else ∅) ∪
        (if false ∈ s then {z : Ω | g z = true}ᶜ else ∅) := by
    ext z
    cases hgz : g z <;> simp [hgz]
  rw [hdecomp]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hg
    · exact MeasurableSet.empty
  · split_ifs
    · exact hg.compl
    · exact MeasurableSet.empty

private lemma measurable_colHasZero : Measurable colHasZero := by
  refine measurable_bool_of_measurableSet_true ?_
  have heq : {z : ∀ k : ℕ, Fin (talagrandModulus k) | colHasZero z = true} =
      ⋃ k : ℕ, (fun z : ∀ j : ℕ, Fin (talagrandModulus j) ↦ z k) ⁻¹' {0} := by
    ext z
    simp [colHasZero]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (DiscreteMeasurableSpace.forall_measurableSet _).preimage (measurable_pi_apply k)

private lemma prod_talagrandFactor_eq (N : ℕ) :
    ∏ k ∈ Finset.range N, (((k : ℝ) + 1) * ((k : ℝ) + 3)) / (((k : ℝ) + 2) ^ 2) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

private lemma colMeasure_colHasZero_false :
    colMeasure (colHasZero ⁻¹' {false}) = 1 / 2 := by
  let C : ℕ → Set (∀ k : ℕ, Fin (talagrandModulus k)) :=
    fun N ↦ Set.pi (Finset.range N : Set ℕ) (fun k ↦ ({0}ᶜ : Set (Fin (talagrandModulus k))))
  have hC_meas : ∀ N : ℕ, MeasurableSet (C N) := fun N ↦
    MeasurableSet.pi (Finset.countable_toSet _) fun k _ ↦
      DiscreteMeasurableSpace.forall_measurableSet _
  have hC_anti : Antitone C := fun M N hMN z hz k hk ↦
    hz k (Finset.mem_coe.mpr (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hk)) hMN)))
  have hC_inter : (⋂ N : ℕ, C N) = colHasZero ⁻¹' {false} := by
    ext z
    simp only [Set.mem_iInter, C, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
      Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage, colHasZero,
      decide_eq_false_iff_not, not_exists]
    exact ⟨fun h k ↦ h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ ↦ h k⟩
  have hC_eval : ∀ N : ℕ,
      colMeasure (C N) = ENNReal.ofReal (((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) := by
    intro N
    dsimp [colMeasure, C]
    rw [Measure.infinitePi_pi _ (fun k _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
    have hfactor : ∀ k : ℕ,
        unifFin (talagrandModulus k) ({0}ᶜ : Set (Fin (talagrandModulus k))) =
          ENNReal.ofReal ((((k : ℝ) + 1) * ((k : ℝ) + 3)) / (((k : ℝ) + 2) ^ 2)) := by
      intro k
      rw [unifFin_compl_singleton_zero (talagrandModulus k)]
      have hnum_nat : talagrandModulus k - 1 = (k + 1) * (k + 3) := by
        dsimp [talagrandModulus]
        have hge : 1 ≤ (k + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        zify [hge]
        ring
      have hpos_den : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
      rw [hnum_nat, ENNReal.ofReal_div_of_pos hpos_den]
      have hn : ENNReal.ofReal (((k : ℝ) + 1) * ((k : ℝ) + 3)) =
          (((k + 1) * (k + 3) : ℕ) : ENNReal) := by
        have hcast : (((k + 1) * (k + 3) : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 3) := by
          push_cast
          ring
        rw [← hcast, ENNReal.ofReal_natCast]
      have hd : ENNReal.ofReal (((k : ℝ) + 2) ^ 2) =
          ((talagrandModulus k : ℕ) : ENNReal) := by
        have hcast : ((talagrandModulus k : ℕ) : ℝ) = ((k : ℝ) + 2) ^ 2 := by
          dsimp [talagrandModulus]
          push_cast
          ring
        rw [← hcast, ENNReal.ofReal_natCast]
      rw [hn, hd]
    simp_rw [hfactor]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by positivity), prod_talagrandFactor_eq]
  have htend1 : Tendsto (fun N : ℕ ↦ colMeasure (C N)) atTop
      (𝓝 (colMeasure (colHasZero ⁻¹' {false}))) := by
    rw [← hC_inter]
    exact tendsto_measure_iInter_atTop (fun N ↦ (hC_meas N).nullMeasurableSet) hC_anti
      ⟨0, measure_ne_top _ _⟩
  have htend_real : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1))) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    have hdiv : Tendsto (fun N : ℕ ↦ 2 * ((N : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + (2 * ((N : ℝ) + 1))⁻¹) atTop
        (𝓝 ((1 / 2 : ℝ) + 0)) :=
      tendsto_const_nhds.add hdiv.inv_tendsto_atTop
    rw [add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    field_simp
    ring
  have htend2 : Tendsto (fun N : ℕ ↦ colMeasure (C N)) atTop (𝓝 (1 / 2 : ENNReal)) := by
    simp_rw [hC_eval]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    rw [← hhalf]
    exact ENNReal.tendsto_ofReal htend_real
  exact tendsto_nhds_unique htend1 htend2

private lemma map_colHasZero_colMeasure :
    colMeasure.map colHasZero = coinBoolMeasure := by
  classical
  let ν := colMeasure.map colHasZero
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_colHasZero MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfalse : ν {false} = 1 / 2 := by
    rw [Measure.map_apply measurable_colHasZero (DiscreteMeasurableSpace.forall_measurableSet _)]
    exact colMeasure_colHasZero_false
  have htrue : ν {true} = 1 / 2 := by
    have hcompl : ({false}ᶜ : Set Bool) = {true} := by
      ext b
      cases b <;> simp
    rw [← hcompl, prob_compl_eq_one_sub (DiscreteMeasurableSpace.forall_measurableSet _), hfalse]
    have h1 : (1 : ENNReal) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
    have hne : (1 / 2 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero
    nth_rw 1 [h1]
    exact ENNReal.add_sub_cancel_right hne
  ext s _
  change ν s = coinBoolMeasure s
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · have hs : s = {false} ∪ {true} := by ext b; cases b <;> simp [hf, ht]
    have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
    rw [hs, measure_union hdisj (DiscreteMeasurableSpace.forall_measurableSet _),
      measure_union hdisj (DiscreteMeasurableSpace.forall_measurableSet _),
      hfalse, htrue, coinBoolMeasure_singleton_false, coinBoolMeasure_singleton_true]
  · have hs : s = {false} := by ext b; cases b <;> simp [hf, ht]
    rw [hs, hfalse, coinBoolMeasure_singleton_false]
  · have hs : s = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hs, htrue, coinBoolMeasure_singleton_true]
  · have hs : s = ∅ := by ext b; cases b <;> simp [hf, ht]
    rw [hs, measure_empty, measure_empty]

private noncomputable def talagrandMap
    (x : ∀ k : ℕ, ℕ → Fin (talagrandModulus k)) : ℕ → Bool :=
  fun n ↦ colHasZero (fun k ↦ x k n)

private lemma map_talagrandMap_eq_cantorCoinMeasure :
    (Measure.infinitePi (fun k : ℕ ↦ finSeqMeasure (talagrandModulus k))).map talagrandMap =
      cantorCoinMeasure := by
  let X₁ : ℕ → ℕ → Type := fun k _ ↦ Fin (talagrandModulus k)
  let X₂ : ℕ → ℕ → Type := fun _ k ↦ Fin (talagrandModulus k)
  let Y : ((_ : ℕ) × ℕ) → Type := fun p ↦ Fin (talagrandModulus p.2)
  let e : ((_ : ℕ) × ℕ) ≃ ((_ : ℕ) × ℕ) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let swapEquiv : (∀ k : ℕ, ℕ → Fin (talagrandModulus k)) ≃ᵐ
      (ℕ → ∀ k : ℕ, Fin (talagrandModulus k)) :=
    ((MeasurableEquiv.piCurry X₁).symm.trans (MeasurableEquiv.piCongrLeft Y e)).trans
      (MeasurableEquiv.piCurry X₂)
  have hswap_apply : ∀ (x : ∀ k : ℕ, ℕ → Fin (talagrandModulus k)) (n k : ℕ),
      swapEquiv x n k = x k n := by
    intro x n k
    change MeasurableEquiv.piCurry X₂
      (MeasurableEquiv.piCongrLeft Y e ((MeasurableEquiv.piCurry X₁).symm x)) n k = x k n
    have h1 : MeasurableEquiv.piCurry X₂
        (MeasurableEquiv.piCongrLeft Y e ((MeasurableEquiv.piCurry X₁).symm x)) n k =
        MeasurableEquiv.piCongrLeft Y e ((MeasurableEquiv.piCurry X₁).symm x) (e ⟨k, n⟩) := rfl
    rw [h1, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hswap_map :
      (Measure.infinitePi (fun k : ℕ ↦ finSeqMeasure (talagrandModulus k))).map swapEquiv =
        Measure.infinitePi (fun _ : ℕ ↦ colMeasure) := by
    dsimp [swapEquiv, finSeqMeasure, colMeasure]
    rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
      ← Measure.map_map (MeasurableEquiv.measurable _)
        ((MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _)),
      ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
      Measure.infinitePi_map_piCurry_symm (fun k _ : ℕ ↦ unifFin (talagrandModulus k))]
    change Measure.map (⇑(MeasurableEquiv.piCurry X₂))
      (Measure.map (⇑(MeasurableEquiv.piCongrLeft Y e))
        (Measure.infinitePi fun i : (_ : ℕ) × ℕ ↦ unifFin (talagrandModulus (e i).2))) = _
    rw [Measure.infinitePi_map_piCongrLeft
        (fun p : (_ : ℕ) × ℕ ↦ unifFin (talagrandModulus p.2)) e,
      Measure.infinitePi_map_piCurry (fun _ k : ℕ ↦ unifFin (talagrandModulus k))]
  have htal_eq : talagrandMap = (fun (y : ℕ → ∀ k : ℕ, Fin (talagrandModulus k)) (n : ℕ) ↦
      colHasZero (y n)) ∘ swapEquiv := by
    funext x n
    have hcol_eq : (fun k : ℕ ↦ x k n) = swapEquiv x n :=
      funext fun k ↦ (hswap_apply x n k).symm
    simp [talagrandMap, hcol_eq]
  have hcol_pi : Measurable (fun (y : ℕ → ∀ k : ℕ, Fin (talagrandModulus k)) (n : ℕ) ↦
      colHasZero (y n)) :=
    Measurable.of_eval fun n ↦ measurable_colHasZero.comp (measurable_pi_apply n)
  rw [htal_eq, ← Measure.map_map hcol_pi swapEquiv.measurable, hswap_map,
    Measure.infinitePi_map_pi (fun _ : ℕ ↦ colMeasure) (fun _ ↦ measurable_colHasZero)]
  simp only [map_colHasZero_colMeasure, cantorCoinMeasure_def]

/-- **Talagrand's theorem on countable intersections of free ultrafilters**: for every non-empty
countable collection `W : Set (Ultrafilter ℕ)` of free ultrafilters on `ℕ`, the Cantor-space code
`(ultrafilterInter W).cantorSet` has outer measure `1` under `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_countable_ultrafilterInter_eq_one {W : Set (Ultrafilter ℕ)}
    (hW_ne : W.Nonempty) (hW_cnt : W.Countable) (hW_free : ∀ U ∈ W, U.IsFree) :
    cantorCoinMeasure (ultrafilterInter W).cantorSet = 1 := by
  obtain ⟨U, rfl⟩ := hW_cnt.exists_eq_range hW_ne
  have hU_free : ∀ k : ℕ, (U k).IsFree := fun k ↦ hW_free (U k) (Set.mem_range_self k)
  let S : ∀ k : ℕ, Set (ℕ → Fin (talagrandModulus k)) :=
    fun k ↦ zeroCoordSet (talagrandModulus k) (U k)
  have hS_one : ∀ k : ℕ, finSeqMeasure (talagrandModulus k) (S k) = 1 :=
    fun k ↦ finSeqMeasure_zeroCoordSet_eq_one (talagrandModulus k) (hU_free k)
  let P := Measure.infinitePi (fun k : ℕ ↦ finSeqMeasure (talagrandModulus k))
  have hprod_one : P {x : ∀ k : ℕ, ℕ → Fin (talagrandModulus k) | ∀ k : ℕ, x k ∈ S k} = 1 :=
    infinitePi_pi_univ_eq_one_of_forall_eq_one
      (fun k ↦ finSeqMeasure (talagrandModulus k)) S hS_one
  let M : Set (ℕ → Bool) :=
    toMeasurable cantorCoinMeasure (ultrafilterInter (Set.range U)).cantorSet
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hsub_M : {x : ∀ k : ℕ, ℕ → Fin (talagrandModulus k) | ∀ k : ℕ, x k ∈ S k} ⊆
      talagrandMap ⁻¹' M := by
    intro x hx
    apply subset_toMeasurable cantorCoinMeasure (ultrafilterInter (Set.range U)).cantorSet
    rw [Filter.mem_cantorSet_iff, mem_ultrafilterInter_iff]
    rintro _ ⟨k, rfl⟩
    refine Filter.mem_of_superset (hx k) ?_
    intro n hxn
    simp only [Set.mem_ofPred_eq, talagrandMap, colHasZero, decide_eq_true_eq]
    exact ⟨k, hxn⟩
  have htal_meas : Measurable talagrandMap :=
    Measurable.of_eval fun n ↦ measurable_colHasZero.comp
      (Measurable.of_eval fun k ↦ (measurable_pi_apply n).comp (measurable_pi_apply k))
  have hge_one : (1 : ENNReal) ≤ cantorCoinMeasure (ultrafilterInter (Set.range U)).cantorSet := by
    calc (1 : ENNReal)
        = P {x | ∀ k : ℕ, x k ∈ S k} := hprod_one.symm
      _ ≤ P (talagrandMap ⁻¹' M) := measure_mono hsub_M
      _ = (P.map talagrandMap) M := (Measure.map_apply htal_meas hM_meas).symm
      _ = cantorCoinMeasure M := by rw [map_talagrandMap_eq_cantorCoinMeasure]
      _ = cantorCoinMeasure (ultrafilterInter (Set.range U)).cantorSet :=
        measure_toMeasurable (ultrafilterInter (Set.range U)).cantorSet
  exact le_antisymm prob_le_one hge_one

/-- For every non-empty countable collection `W` of free ultrafilters on `ℕ`, the Cantor-space
code of the negligible ideal `(ultrafilterInter W).negligibleIdeal` also has outer measure `1`
under `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_negligibleIdeal_countable_ultrafilterInter_eq_one
    {W : Set (Ultrafilter ℕ)} (hW_ne : W.Nonempty) (hW_cnt : W.Countable)
    (hW_free : ∀ U ∈ W, U.IsFree) :
    cantorCoinMeasure {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ (ultrafilterInter W).negligibleIdeal} =
      1 := by
  have hpre : {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ (ultrafilterInter W).negligibleIdeal} =
      (fun ω : ℕ → Bool ↦ fun n : ℕ ↦ !ω n) ⁻¹' (ultrafilterInter W).cantorSet := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Filter.mem_negligibleIdeal_iff,
      Filter.mem_cantorSet_iff]
    have hcompl : ({n : ℕ | ω n = true})ᶜ = {n : ℕ | (!ω n) = true} := by
      ext n
      cases ω n <;> simp
    rw [hcompl]
  rw [hpre, cantorCoinMeasure_preimage_bitCompl]
  exact cantorCoinMeasure_countable_ultrafilterInter_eq_one hW_ne hW_cnt hW_free

/-- **Non-measurability of countable ultrafilter intersections**: for every non-empty countable
collection `W` of free ultrafilters on `ℕ`, `(ultrafilterInter W).cantorSet` is not
`cantorCoinMeasure`-measurable (`¬ NullMeasurableSet`). -/
theorem not_nullMeasurableSet_countable_ultrafilterInter {W : Set (Ultrafilter ℕ)}
    (hW_ne : W.Nonempty) (hW_cnt : W.Countable) (hW_free : ∀ U ∈ W, U.IsFree) :
    ¬ MeasureTheory.NullMeasurableSet (ultrafilterInter W).cantorSet cantorCoinMeasure := by
  intro hnull
  have hneBot : (ultrafilterInter W).NeBot :=
    (Filter.isFree_iff.mp (isFree_ultrafilterInter hW_ne hW_free)).1
  let Iset : Set (ℕ → Bool) :=
    {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ (ultrafilterInter W).negligibleIdeal}
  have hsub : Iset ⊆ ((ultrafilterInter W).cantorSet)ᶜ := by
    intro ω hωI hωF
    rw [Filter.mem_cantorSet_iff] at hωF
    have hωc : ({n : ℕ | ω n = true})ᶜ ∈ ultrafilterInter W :=
      Filter.mem_negligibleIdeal_iff.mp hωI
    have hemp : (∅ : Set ℕ) ∈ ultrafilterInter W := by
      simpa only [Set.inter_compl_self] using Filter.inter_mem hωF hωc
    exact hneBot.ne (Filter.empty_mem_iff_bot.mp hemp)
  have hcompl_zero : cantorCoinMeasure ((ultrafilterInter W).cantorSet)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub₀ hnull,
      cantorCoinMeasure_countable_ultrafilterInter_eq_one hW_ne hW_cnt hW_free, tsub_self]
  have hone : (1 : ENNReal) ≤ 0 := by
    calc (1 : ENNReal)
        = cantorCoinMeasure Iset :=
          (cantorCoinMeasure_negligibleIdeal_countable_ultrafilterInter_eq_one
            hW_ne hW_cnt hW_free).symm
      _ ≤ cantorCoinMeasure ((ultrafilterInter W).cantorSet)ᶜ := measure_mono hsub
      _ = 0 := hcompl_zero
  exact one_ne_zero (le_antisymm hone zero_le)

/-- For every non-empty countable collection `W` of free ultrafilters on `ℕ`,
`(ultrafilterInter W).cantorSet` is not Borel measurable in `ℕ → Bool`. -/
theorem not_measurableSet_countable_ultrafilterInter {W : Set (Ultrafilter ℕ)}
    (hW_ne : W.Nonempty) (hW_cnt : W.Countable) (hW_free : ∀ U ∈ W, U.IsFree) :
    ¬ MeasurableSet (ultrafilterInter W).cantorSet :=
  fun hm ↦ not_nullMeasurableSet_countable_ultrafilterInter hW_ne hW_cnt hW_free
    hm.nullMeasurableSet

/-- **Sierpiński's theorem**: for every free ultrafilter `U` on `ℕ`, the Cantor-space code
`(U : Filter ℕ).cantorSet` has outer measure `1` under `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_ultrafilter_eq_one (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cantorCoinMeasure (U : Filter ℕ).cantorSet = 1 := by
  rw [← ultrafilterInter_singleton U]
  exact cantorCoinMeasure_countable_ultrafilterInter_eq_one
    (Set.singleton_nonempty U) (Set.countable_singleton U)
    (fun V hV ↦ (Set.mem_singleton_iff.mp hV) ▸ hU)

/-- For every free ultrafilter `U` on `ℕ`, the Cantor-space code of its negligible (dual) ideal
has outer measure `1` under `cantorCoinMeasure`. -/
theorem cantorCoinMeasure_negligibleIdeal_ultrafilter_eq_one (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cantorCoinMeasure {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ (U : Filter ℕ).negligibleIdeal} =
      1 := by
  rw [← ultrafilterInter_singleton U]
  exact cantorCoinMeasure_negligibleIdeal_countable_ultrafilterInter_eq_one
    (Set.singleton_nonempty U) (Set.countable_singleton U)
    (fun V hV ↦ (Set.mem_singleton_iff.mp hV) ▸ hU)

/-- For every free ultrafilter `U` on `ℕ`, `(U : Filter ℕ).cantorSet` is not
`cantorCoinMeasure`-measurable (`¬ NullMeasurableSet`). -/
theorem not_nullMeasurableSet_ultrafilter (U : Ultrafilter ℕ) (hU : U.IsFree) :
    ¬ MeasureTheory.NullMeasurableSet (U : Filter ℕ).cantorSet cantorCoinMeasure := by
  rw [← ultrafilterInter_singleton U]
  exact not_nullMeasurableSet_countable_ultrafilterInter
    (Set.singleton_nonempty U) (Set.countable_singleton U)
    (fun V hV ↦ (Set.mem_singleton_iff.mp hV) ▸ hU)

/-- For every free ultrafilter `U` on `ℕ`, `(U : Filter ℕ).cantorSet` is not Borel measurable in
`ℕ → Bool`. -/
theorem not_measurableSet_ultrafilter (U : Ultrafilter ℕ) (hU : U.IsFree) :
    ¬ MeasurableSet (U : Filter ℕ).cantorSet :=
  fun hm ↦ not_nullMeasurableSet_ultrafilter U hU hm.nullMeasurableSet

/-! ### 5. Cesàro ultrafilter statistical measures and non-representability -/

private noncomputable def cesaroSeq (A : Set ℕ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), A.indicator (1 : ℕ → ℝ) k) / ((n : ℝ) + 1)

private lemma cesaroSeq_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ cesaroSeq A n := by
  dsimp [cesaroSeq]
  exact div_nonneg
    (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) k)
    (by positivity)

private lemma cesaroSeq_le_one (A : Set ℕ) (n : ℕ) : cesaroSeq A n ≤ 1 := by
  dsimp [cesaroSeq]
  rw [div_le_one (by positivity)]
  calc ∑ k ∈ Finset.range (n + 1), A.indicator (1 : ℕ → ℝ) k
      ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) k
    _ = (n : ℝ) + 1 := by simp

private lemma isBounded_range_cesaroSeq (A : Set ℕ) :
    Bornology.IsBounded (Set.range (cesaroSeq A)) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (cesaroSeq_nonneg A n)]
  exact cesaroSeq_le_one A n

private lemma tendsto_one_div_natCast_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hdiv.inv_tendsto_atTop.congr fun n ↦ (one_div ((n : ℝ) + 1)).symm

/-- The *Cesàro ultrafilter statistical measure*
$\mu_{\mathfrak{U}}(A) = \lim_{n \to \mathfrak{U}} \frac{1}{n + 1} \sum_{k=0}^n \mathbf{1}_A(k)$
associated with a free ultrafilter `U` on `ℕ`. -/
noncomputable def cesaroUltrafilterMeasure (U : Ultrafilter ℕ) (hU : U.IsFree) :
    StatisticalMeasure where
  toFun A := (U : Filter ℕ).limUnder (fun n : ℕ ↦
    (∑ k ∈ Finset.range (n + 1), A.indicator (1 : ℕ → ℝ) k) / ((n : ℝ) + 1))
  nonneg' A := by
    change 0 ≤ (U : Filter ℕ).limUnder (cesaroSeq A)
    exact ge_of_tendsto ((isBounded_range_cesaroSeq A).tendsto_limUnder_ultrafilter U)
      (Filter.Eventually.of_forall (cesaroSeq_nonneg A))
  add_disjoint' A B hAB := by
    change (U : Filter ℕ).limUnder (cesaroSeq (A ∪ B)) =
      (U : Filter ℕ).limUnder (cesaroSeq A) + (U : Filter ℕ).limUnder (cesaroSeq B)
    have hpt : cesaroSeq (A ∪ B) = fun n : ℕ ↦ cesaroSeq A n + cesaroSeq B n := by
      ext n
      dsimp [cesaroSeq]
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦
        congr_fun (Set.indicator_union_of_disjoint hAB (1 : ℕ → ℝ)) k
    rw [hpt]
    exact (((isBounded_range_cesaroSeq A).tendsto_limUnder_ultrafilter U).add
      ((isBounded_range_cesaroSeq B).tendsto_limUnder_ultrafilter U)).limUnder_eq
  univ' := by
    have hconst : (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (Set.univ : Set ℕ).indicator (1 : ℕ → ℝ) k) /
          ((n : ℝ) + 1)) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  singleton' k := by
    change (U : Filter ℕ).limUnder (cesaroSeq {k}) = 0
    have htend0 : Tendsto (cesaroSeq {k}) atTop (𝓝 0) := by
      refine squeeze_zero (cesaroSeq_nonneg {k}) (fun n ↦ ?_) tendsto_one_div_natCast_add_one
      dsimp [cesaroSeq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      by_cases hkn : k ∈ Finset.range (n + 1)
      · rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hjk) _)
          (fun hk ↦ (hk hkn).elim)]
        simp
      · rw [Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (fun hjk ↦ hkn (by rwa [← Set.mem_singleton_iff.mp hjk])) _]
        exact zero_le_one
    exact hU.limUnder_eq_of_tendsto_atTop htend0

/-- Pointwise evaluation formula for `cesaroUltrafilterMeasure`. -/
@[simp]
theorem cesaroUltrafilterMeasure_apply (U : Ultrafilter ℕ) (hU : U.IsFree) (A : Set ℕ) :
    cesaroUltrafilterMeasure U hU A = (U : Filter ℕ).limUnder (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), A.indicator (1 : ℕ → ℝ) k) / ((n : ℝ) + 1)) :=
  rfl

/-- **Shift-invariance of `cesaroUltrafilterMeasure`**: translating a subset `A ⊆ ℕ` by `+ 1`
leaves its Cesàro ultrafilter statistical measure unchanged. -/
theorem cesaroUltrafilterMeasure_image_succ (U : Ultrafilter ℕ) (hU : U.IsFree) (A : Set ℕ) :
    cesaroUltrafilterMeasure U hU ((· + 1) '' A) = cesaroUltrafilterMeasure U hU A := by
  change (U : Filter ℕ).limUnder (cesaroSeq ((· + 1) '' A)) =
    (U : Filter ℕ).limUnder (cesaroSeq A)
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ cesaroSeq A n - cesaroSeq ((· + 1) '' A) n)
      atTop (𝓝 0) := by
    have hident : ∀ n : ℕ, cesaroSeq A n - cesaroSeq ((· + 1) '' A) n =
        A.indicator (1 : ℕ → ℝ) n / ((n : ℝ) + 1) := by
      intro n
      dsimp [cesaroSeq]
      have hshift_sum : ∑ k ∈ Finset.range (n + 1), ((· + 1) '' A).indicator (1 : ℕ → ℝ) k =
          ∑ j ∈ Finset.range n, A.indicator (1 : ℕ → ℝ) j := by
        rw [Finset.sum_range_succ']
        have hzero : ((· + 1) '' A).indicator (1 : ℕ → ℝ) 0 = 0 := by simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ A <;> simp [hj]
      rw [hshift_sum, Finset.sum_range_succ, ← sub_div, add_sub_cancel_left]
    simp_rw [hident]
    refine squeeze_zero
      (fun n ↦ div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n) (by positivity))
      (fun n ↦ div_le_div_of_nonneg_right
        (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) n) (by positivity))
      tendsto_one_div_natCast_add_one
  have hlim_diff : (U : Filter ℕ).limUnder
      (fun n : ℕ ↦ cesaroSeq A n - cesaroSeq ((· + 1) '' A) n) = 0 :=
    hU.limUnder_eq_of_tendsto_atTop hdiff_tendsto
  have hlim_sub : (U : Filter ℕ).limUnder
      (fun n : ℕ ↦ cesaroSeq A n - cesaroSeq ((· + 1) '' A) n) =
        (U : Filter ℕ).limUnder (cesaroSeq A) -
          (U : Filter ℕ).limUnder (cesaroSeq ((· + 1) '' A)) :=
    (((isBounded_range_cesaroSeq A).tendsto_limUnder_ultrafilter U).sub
      ((isBounded_range_cesaroSeq ((· + 1) '' A)).tendsto_limUnder_ultrafilter U)).limUnder_eq
  linarith

/-- Shift-invariance of the statistical filter generated by `cesaroUltrafilterMeasure U hU`:
`(· + 1) '' A` belongs to `statisticalFilter (cesaroUltrafilterMeasure U hU)` if and only if `A`
does. -/
theorem mem_statisticalFilter_cesaroUltrafilterMeasure_image_succ_iff (U : Ultrafilter ℕ)
    (hU : U.IsFree) (A : Set ℕ) :
    (· + 1) '' A ∈ statisticalFilter (cesaroUltrafilterMeasure U hU) ↔
      A ∈ statisticalFilter (cesaroUltrafilterMeasure U hU) := by
  rw [mem_statisticalFilter_iff, mem_statisticalFilter_iff, cesaroUltrafilterMeasure_image_succ]

private lemma ae_tendsto_cesaroSeq_half :
    ∀ᵐ ω ∂cantorCoinMeasure,
      Tendsto (cesaroSeq {n : ℕ | ω n = true}) atTop (𝓝 (1 / 2 : ℝ)) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf_int : Integrable f coinBoolMeasure :=
    (integrable_const (1 : ℝ)).mono' (measurable_from_discrete f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [f])
  have hf_integral : ∫ b, f b ∂coinBoolMeasure = 1 / 2 := by
    rw [integral_fintype hf_int]
    simp [f, Measure.real]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi coinBoolMeasure hf_int
  rw [← cantorCoinMeasure_def, hf_integral] at hslln
  filter_upwards [hslln] with ω hω
  have hshift := hω.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr fun n ↦ ?_
  dsimp [Function.comp_apply, cesaroSeq]
  have hsum : ∑ i ∈ Finset.range (n + 1), f (ω i) =
      ∑ i ∈ Finset.range (n + 1), {m : ℕ | ω m = true}.indicator (1 : ℕ → ℝ) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : ω i <;> simp [f, h]
  rw [hsum, Nat.cast_add, Nat.cast_one, inv_mul_eq_div]

private lemma cantorCoinMeasure_compl_cesaroEqHalf_eq_zero (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cantorCoinMeasure
      {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2}ᶜ = 0 := by
  have hae : ∀ᵐ ω ∂cantorCoinMeasure,
      ω ∈ {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2} := by
    filter_upwards [ae_tendsto_cesaroSeq_half] with ω hω
    exact hU.limUnder_eq_of_tendsto_atTop hω
  exact ae_iff.mp hae

/-- By the Strong Law of Large Numbers, the set of sequences `ω : ℕ → Bool` whose indicator set
`{n : ℕ | ω n = true}` has `cesaroUltrafilterMeasure U hU` equal to `1 / 2` has full
`cantorCoinMeasure` measure `1`. -/
theorem cantorCoinMeasure_cesaroUltrafilterMeasure_eq_half (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cantorCoinMeasure
      {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2} = 1 := by
  let H : Set (ℕ → Bool) :=
    {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2}
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal)
      = cantorCoinMeasure (H ∪ Hᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ cantorCoinMeasure H + cantorCoinMeasure Hᶜ := measure_union_le H Hᶜ
    _ = cantorCoinMeasure H := by rw [cantorCoinMeasure_compl_cesaroEqHalf_eq_zero U hU, add_zero]

/-- The full-measure set `{ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n | ω n = true} = 1 / 2}`
is `cantorCoinMeasure`-measurable (`NullMeasurableSet`). -/
theorem nullMeasurableSet_cesaroUltrafilterMeasure_eq_half (U : Ultrafilter ℕ) (hU : U.IsFree) :
    MeasureTheory.NullMeasurableSet
      {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2}
      cantorCoinMeasure :=
  (NullMeasurableSet.of_null (cantorCoinMeasure_compl_cesaroEqHalf_eq_zero U hU)).of_compl

/-- For every free ultrafilter `U` on `ℕ`, the Cantor-space code of the statistical filter
`statisticalFilter (cesaroUltrafilterMeasure U hU)` has `cantorCoinMeasure` equal to `0`. -/
theorem cantorCoinMeasure_statisticalFilter_cesaroUltrafilterMeasure_eq_zero
    (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cantorCoinMeasure (statisticalFilter (cesaroUltrafilterMeasure U hU)).cantorSet = 0 := by
  have hsub : (statisticalFilter (cesaroUltrafilterMeasure U hU)).cantorSet ⊆
      {ω : ℕ → Bool | cesaroUltrafilterMeasure U hU {n : ℕ | ω n = true} = 1 / 2}ᶜ := by
    intro ω hωF hωH
    rw [Filter.mem_cantorSet_iff, mem_statisticalFilter_iff] at hωF
    have h12 : (1 : ℝ) = 1 / 2 := hωF.symm.trans hωH
    norm_num at h12
  exact measure_mono_null hsub (cantorCoinMeasure_compl_cesaroEqHalf_eq_zero U hU)

/-- For every free ultrafilter `U` on `ℕ`, the Cantor-space code of the statistical filter
`statisticalFilter (cesaroUltrafilterMeasure U hU)` is `cantorCoinMeasure`-measurable
(`NullMeasurableSet`). -/
theorem nullMeasurableSet_statisticalFilter_cesaroUltrafilterMeasure
    (U : Ultrafilter ℕ) (hU : U.IsFree) :
    MeasureTheory.NullMeasurableSet
      (statisticalFilter (cesaroUltrafilterMeasure U hU)).cantorSet cantorCoinMeasure :=
  NullMeasurableSet.of_null
    (cantorCoinMeasure_statisticalFilter_cesaroUltrafilterMeasure_eq_zero U hU)

/-- **Non-representability of Cesàro ultrafilter statistical filters by countable ultrafilter
collections**: for every free ultrafilter `U` on `ℕ`, the filter
`statisticalFilter (cesaroUltrafilterMeasure U hU)` has no countable ultrafilter representation. -/
theorem not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure
    (U : Ultrafilter ℕ) (hU : U.IsFree) :
    ¬ ∃ W : Set (Ultrafilter ℕ),
      W.Countable ∧ IsUltrafilterRep W (statisticalFilter (cesaroUltrafilterMeasure U hU)) := by
  rintro ⟨W, hW_cnt, hrep⟩
  rw [isUltrafilterRep_iff] at hrep
  rcases hrep with ⟨hW_free, hW_eq⟩
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · rw [ultrafilterInter_empty] at hW_eq
    have hneBot : (statisticalFilter (cesaroUltrafilterMeasure U hU)).NeBot :=
      (Filter.isFree_iff.mp (isFree_statisticalFilter _)).1
    exact hneBot.ne hW_eq.symm
  · have hnot_null := not_nullMeasurableSet_countable_ultrafilterInter hW_ne hW_cnt hW_free
    rw [hW_eq] at hnot_null
    exact hnot_null (nullMeasurableSet_statisticalFilter_cesaroUltrafilterMeasure U hU)

/-- Stronger unconditional form without assuming freeness of members of `W`: no countable
collection `W : Set (Ultrafilter ℕ)` (whether or not its members are assumed free) has intersection
`ultrafilterInter W` equal to `statisticalFilter (cesaroUltrafilterMeasure U hU)`. -/
theorem not_exists_countable_ultrafilterInter_eq_cesaroUltrafilterMeasure
    (U : Ultrafilter ℕ) (hU : U.IsFree) :
    ¬ ∃ W : Set (Ultrafilter ℕ),
      W.Countable ∧ ultrafilterInter W = statisticalFilter (cesaroUltrafilterMeasure U hU) := by
  rintro ⟨W, hW_cnt, hW_eq⟩
  apply not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure U hU
  refine ⟨W, hW_cnt, isUltrafilterRep_iff.mpr ⟨fun V hVW ↦ ?_, hW_eq⟩⟩
  rw [Ultrafilter.isFree_iff_compl_mem_of_finite]
  intro s hs
  have hF_free : (statisticalFilter (cesaroUltrafilterMeasure U hU)).IsFree :=
    isFree_statisticalFilter _
  have hsc : sᶜ ∈ ultrafilterInter W := by
    rw [hW_eq]
    exact hF_free.compl_mem_of_finite hs
  exact mem_ultrafilterInter_iff.mp hsc V hVW

/-- There exists a shift-invariant statistical measure `μ` whose generated free filter
`statisticalFilter μ` cannot be represented as the intersection of a countable collection of free
ultrafilters. -/
theorem exists_shiftInvariant_statisticalMeasure_not_countable_ultrafilterRep :
    ∃ μ : StatisticalMeasure, (∀ A : Set ℕ, μ ((· + 1) '' A) = μ A) ∧
      ¬ ∃ W : Set (Ultrafilter ℕ), W.Countable ∧ IsUltrafilterRep W (statisticalFilter μ) :=
  ⟨cesaroUltrafilterMeasure (Filter.hyperfilter ℕ) (Ultrafilter.isFree_hyperfilter ℕ),
    cesaroUltrafilterMeasure_image_succ (Filter.hyperfilter ℕ) (Ultrafilter.isFree_hyperfilter ℕ),
    not_exists_countable_ultrafilterRep_cesaroUltrafilterMeasure
      (Filter.hyperfilter ℕ) (Ultrafilter.isFree_hyperfilter ℕ)⟩

/-- **Existence of statistical filters without countable ultrafilter representations**: there
exists a statistical measure `μ` whose generated free filter `statisticalFilter μ` cannot be
represented as a countable intersection of free ultrafilters. -/
theorem exists_statisticalMeasure_not_countable_ultrafilterRep :
    ∃ μ : StatisticalMeasure,
      ¬ ∃ W : Set (Ultrafilter ℕ), W.Countable ∧ IsUltrafilterRep W (statisticalFilter μ) :=
  let ⟨μ, _, hnot⟩ := exists_shiftInvariant_statisticalMeasure_not_countable_ultrafilterRep
  ⟨μ, hnot⟩

end Papers.arxiv_2012_02866
