module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Vuksanovic, A. J. Hildebrand, "On
   cyclic and nontransitive probabilities", arXiv:2012.05198v3, https://arxiv.org/abs/2012.05198v3,
   DOI: https://doi.org/10.2140/involve.2021.14.327. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05198.Defs
public import Papers.arxiv_2012_05198.Auxiliary
public import Papers.arxiv_2012_05198.TripleProb
public import Papers.arxiv_2012_05198.OrderStatistics

import Papers.arxiv_2012_05198.TupleAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Uniform

/-!
# Motivating Examples, Density Support Properties, and Concluding Remarks

Formalization of the motivating concrete dice and tuple examples from the Introduction of
Vuksanovic and Hildebrand (`arXiv:2012.05198v3`), the strict positivity of $f_1$ on $[0, \omega)$
and global reflection symmetry $f_2(1 - x) = f_2(x)$, and the proved mathematical claims from
Section 6 (*Concluding Remarks*): utility representations (`eq:xij-representation`) and
Theorem 2 exponential rate bounds for $1 - p_n$.

## Main declarations

* `efronFaces`, `isNontransitiveTuple_efron`: explicit probability-space realization of the
  Efron dice (`eq:efron-dice`, `eq:efron-dice-probabilities`), showing $(2/3, 2/3, 2/3, 2/3)$ is
  nontransitive and cyclic.
* `moserFaces`, `isNontransitiveTriple_moser`: explicit probability-space realization of the
  Moon–Moser dice (`eq:moser-dice`, `eq:moser-dice-probabilities`), showing $(5/9, 5/9, 5/9)$ is
  nontransitive and cyclic.
* `isCyclicTuple_half`: $(1/2, \dots, 1/2)$ is cyclic for every $n \ge 3$ via i.i.d. uniform
  continuous random variables on $[0, 1]$.
* `not_isCyclicTuple_one`: $(1, \dots, 1)$ is not cyclic for any $n \ge 3$.
* `minCyclicDensity_pos_on_Ico`, `midCyclicDensity_symm`: positivity of $f_1$ on $[0, \omega)$
  and full reflection symmetry $f_2(1 - x) = f_2(x)$.
* `IsUtilityRepresentable`, `isUtilityRepresentable_def`, `IsUtilityRepresentable.mem_Icc`,
  `IsUtilityRepresentable.diag_eq_zero`, `IsUtilityRepresentable.eq_one_sub`,
  `isUtilityRepresentable_three_iff`, `upperUtilityMatrix3`, `upperUtilityMatrix3_def`,
  `utilityRepresentableThreeSet`, `mem_utilityRepresentableThreeSet_iff`,
  `volume_real_utilityRepresentableThreeSet`, `isUtilityRepresentable_moser`: utility
  representations (`eq:xij-representation`), necessary symmetries, characterization by cyclic
  triples for $n = 3$, volume equality with $p_3$, and the Moon–Moser witness.
* `neg_log_one_sub_cyclicProb_div_bounds`, `eventually_exp_bounds_one_sub_cyclicProb`:
  Theorem 2 exponential rate bounds on $-\ln(1 - p_n) / n$ and $1 - p_n$.

## Source correspondence

* `efronFaces`, `isNontransitiveTuple_efron`: equations `eq:efron-dice`,
  `eq:efron-dice-probabilities` in `cyclic-triples-final3.tex`.
* `moserFaces`, `isNontransitiveTriple_moser`: equations `eq:moser-dice`,
  `eq:moser-dice-probabilities`.
* `isCyclicTuple_half`, `not_isCyclicTuple_one`: Section 1 (lines 273–284).
* `minCyclicDensity_pos_on_Ico`, `midCyclicDensity_symm`: Section 1 (lines 458–503).
* `neg_log_one_sub_cyclicProb_div_bounds`, `eventually_exp_bounds_one_sub_cyclicProb`:
  Section 6 (lines 1766–1770).
* `IsUtilityRepresentable`, `IsUtilityRepresentable.diag_eq_zero`,
  `IsUtilityRepresentable.eq_one_sub`, `isUtilityRepresentable_three_iff`,
  `upperUtilityMatrix3`, `utilityRepresentableThreeSet`,
  `volume_real_utilityRepresentableThreeSet`, `isUtilityRepresentable_moser`: Section 6
  (`eq:xij-representation`, lines 1791–1818).
-/

public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Explicit finite-dice helper -/

private lemma cyclicSucc_ne_self_ex {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicSucc i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicSucc_eq_add_one]
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - i) h
  have h1v := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1v
  omega

private lemma isProbMeasure_uniformOfFinset_univ (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin k))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hk_ne : ((Finset.univ : Finset (Fin k)).card : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_fin, NeZero.ne k]
  have hk_top : ((Finset.univ : Finset (Fin k)).card : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [mem_univ, Finset.filter_true]
  exact ENNReal.div_self hk_ne hk_top

private lemma uniformPi_twoCoord_prob {n k : ℕ} [NeZero k] (i j : Fin n) (hij : i ≠ j)
    (a b : Fin k) :
    (Measure.pi (fun _ : Fin n ↦
      Measure.uniformOfFinset (Finset.univ : Finset (Fin k))))
      {ω : Fin n → Fin k | ω i = a ∧ ω j = b} = ((k : ℝ≥0∞)⁻¹) * ((k : ℝ≥0∞)⁻¹) := by
  let μ : Measure (Fin k) := Measure.uniformOfFinset Finset.univ
  have : IsProbabilityMeasure μ := isProbMeasure_uniformOfFinset_univ k
  let s : Fin n → Set (Fin k) := fun m ↦ if m = i then {a} else if m = j then {b} else univ
  have hset : {ω : Fin n → Fin k | ω i = a ∧ ω j = b} = Set.univ.pi s := by
    ext ω
    simp only [mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
    constructor
    · rintro ⟨ha, hb⟩ m
      split_ifs with hm1 hm2
      · exact hm1 ▸ ha
      · exact hm2 ▸ hb
      · exact trivial
    · intro hm
      have h1 : ω i ∈ ({a} : Set (Fin k)) := by simpa using hm i
      have h2 : ω j ∈ ({b} : Set (Fin k)) := by
        have hj' := hm j
        simp only [Ne.symm hij, ↓reduceIte] at hj'
        exact hj'
      exact ⟨h1, h2⟩
  rw [hset, Measure.pi_pi]
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∀ m ∈ (Finset.univ.erase i).erase j, μ (s m) = 1 := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hmj, hmi_mem⟩
    rcases Finset.mem_erase.mp hmi_mem with ⟨hmi, _⟩
    simp only [s, hmi, hmj, ↓reduceIte]
    exact measure_univ
  rw [Finset.prod_eq_one hrest, mul_one]
  have hi_val : μ (s i) = (k : ℝ≥0∞)⁻¹ := by
    simp [s, μ, Fintype.card_fin]
  have hj_val : μ (s j) = (k : ℝ≥0∞)⁻¹ := by
    simp [s, Ne.symm hij, μ, Fintype.card_fin]
  rw [hi_val, hj_val]

private lemma uniformPi_event_real {n k : ℕ} [NeZero k]
    (i j : Fin n) (hij : i ≠ j) (R : Fin k → Fin k → Prop) [DecidableRel R] :
    (Measure.pi (fun _ : Fin n ↦
      Measure.uniformOfFinset (Finset.univ : Finset (Fin k)))).real
      {ω : Fin n → Fin k | R (ω i) (ω j)} =
      ((Finset.univ.filter (fun p : Fin k × Fin k ↦ R p.1 p.2)).card : ℝ) /
        ((k * k : ℕ) : ℝ) := by
  let S : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ R p.1 p.2)
  have hdecomp : {ω : Fin n → Fin k | R (ω i) (ω j)} =
      ⋃ p ∈ S, {ω : Fin n → Fin k | ω i = p.1 ∧ ω j = p.2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop, S]
    constructor
    · intro hR; exact ⟨(ω i, ω j), hR, rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, hR, rfl, rfl⟩; exact hR
  have hdisj : (S : Set (Fin k × Fin k)).PairwiseDisjoint
      (fun p : Fin k × Fin k ↦ {ω : Fin n → Fin k | ω i = p.1 ∧ ω j = p.2}) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  have hm : ∀ p ∈ S, MeasurableSet {ω : Fin n → Fin k | ω i = p.1 ∧ ω j = p.2} :=
    fun _ _ ↦ (MeasurableSet.singleton _).preimage (measurable_pi_apply i) |>.inter
      ((MeasurableSet.singleton _).preimage (measurable_pi_apply j))
  rw [Measure.real, hdecomp, measure_biUnion_finset hdisj hm]
  simp_rw [uniformPi_twoCoord_prob i j hij]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  ring

private lemma isCyclicTuple_of_uniformDice {n k : ℕ} [NeZero k] (hn : 3 ≤ n)
    (f : Fin n → Fin k → ℝ) (x : Fin n → ℝ)
    (hdisj : ∀ i j, i ≠ j → ∀ a b : Fin k, f i a ≠ f j b)
    (hprob : ∀ i : Fin n,
      ((Finset.univ.filter (fun p : Fin k × Fin k ↦
        f i p.1 < f (cyclicSucc i) p.2)).card : ℝ) / ((k * k : ℕ) : ℝ) = x i) :
    IsCyclicTuple x := by
  have hx01 : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 := by
    intro i
    rw [← hprob i]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    have hcard : (Finset.univ.filter (fun p : Fin k × Fin k ↦
        f i p.1 < f (cyclicSucc i) p.2)).card ≤ k * k := by
      calc _ ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
        _ = k * k := by simp [Fintype.card_prod, Fintype.card_fin]
    have hk2 : (0 : ℝ) < (k * k : ℕ) := by
      exact_mod_cast Nat.mul_pos (NeZero.pos k) (NeZero.pos k)
    exact (div_le_one hk2).mpr (by exact_mod_cast hcard)
  let μ : Measure (Fin k) := Measure.uniformOfFinset Finset.univ
  have hμ : IsProbabilityMeasure μ := isProbMeasure_uniformOfFinset_univ k
  let P : Measure (Fin n → Fin k) := Measure.pi (fun _ ↦ μ)
  have hP : IsProbabilityMeasure P := inferInstance
  let U : Fin n → (Fin n → Fin k) → ℝ := fun i ω ↦ f i (ω i)
  refine ⟨hn, hx01, Fin n → Fin k, inferInstance, P, hP, U, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_pi (fun i ↦ (measurable_of_countable (fun a : Fin k ↦ a)).aemeasurable)).comp
      f (fun i ↦ measurable_of_countable (f i))
  · exact fun i ↦ (measurable_of_countable (f i)).comp (measurable_pi_apply i)
  · intro i j hij
    have hmt : {ω : Fin n → Fin k | U i ω = U j ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, U]
      exact hdisj i j hij (ω i) (ω j)
    rw [hmt, measure_empty]
  · intro i
    have hne : i ≠ cyclicSucc i := (cyclicSucc_ne_self_ex hn i).symm
    have hev := uniformPi_event_real i (cyclicSucc i) hne (fun a b ↦ f i a < f (cyclicSucc i) b)
    exact hev.trans (hprob i)

/-! ### Efron and Moon–Moser dice (`eq:efron-dice`, `eq:moser-dice`) -/

/-- Face values of the four Efron dice:
$A = \{0, 0, 4, 4, 4, 4\}$, $B = \{1, 1, 1, 5, 5, 5\}$, $C = \{2, 2, 2, 2, 6, 6\}$, and
$D = \{3, 3, 3, 3, 3, 3\}$. -/
@[expose] def efronFaces : Fin 4 → Fin 6 → ℝ :=
  ![![0, 0, 4, 4, 4, 4], ![1, 1, 1, 5, 5, 5], ![2, 2, 2, 2, 6, 6], ![3, 3, 3, 3, 3, 3]]

/-- Definitional unfolding of `efronFaces`. -/
theorem efronFaces_def :
    efronFaces =
      ![![0, 0, 4, 4, 4, 4], ![1, 1, 1, 5, 5, 5], ![2, 2, 2, 2, 6, 6], ![3, 3, 3, 3, 3, 3]] :=
  rfl

private def efronFacesNat : Fin 4 → Fin 6 → ℕ :=
  ![![0, 0, 4, 4, 4, 4], ![1, 1, 1, 5, 5, 5], ![2, 2, 2, 2, 6, 6], ![3, 3, 3, 3, 3, 3]]

private lemma efronFaces_eq_nat (i : Fin 4) (a : Fin 6) :
    efronFaces i a = (efronFacesNat i a : ℝ) := by
  fin_cases i <;> fin_cases a <;> norm_num [efronFaces, efronFacesNat]

/-- The Efron dice realize the nontransitive $4$-tuple $(2/3, 2/3, 2/3, 2/3)$. -/
theorem isNontransitiveTuple_efron :
    IsNontransitiveTuple (fun _ : Fin 4 ↦ (2 / 3 : ℝ)) := by
  refine ⟨isCyclicTuple_of_uniformDice (by decide) efronFaces _ ?_ ?_, fun _ ↦ by norm_num⟩
  · intro i j hij a b
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
      fin_cases a <;> fin_cases b <;> norm_num [efronFaces]
  · intro i
    have hfilt : Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦
        efronFaces i p.1 < efronFaces (cyclicSucc i) p.2) =
        Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦
          efronFacesNat i p.1 < efronFacesNat (cyclicSucc i) p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, efronFaces_eq_nat, Nat.cast_lt]
    rw [hfilt]
    have hcard : ∀ j : Fin 4, (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦
        efronFacesNat j p.1 < efronFacesNat (cyclicSucc j) p.2)).card = 24 := by
      decide
    rw [hcard i]
    norm_num

/-- Face values of the three Moon–Moser dice:
$A = \{1, 5, 9\}$, $B = \{2, 6, 7\}$, $C = \{3, 4, 8\}$. -/
@[expose] def moserFaces : Fin 3 → Fin 3 → ℝ :=
  ![![1, 5, 9], ![2, 6, 7], ![3, 4, 8]]

/-- Definitional unfolding of `moserFaces`. -/
theorem moserFaces_def : moserFaces = ![![1, 5, 9], ![2, 6, 7], ![3, 4, 8]] :=
  rfl

private def moserFacesNat : Fin 3 → Fin 3 → ℕ :=
  ![![1, 5, 9], ![2, 6, 7], ![3, 4, 8]]

private lemma moserFaces_eq_nat (i : Fin 3) (a : Fin 3) :
    moserFaces i a = (moserFacesNat i a : ℝ) := by
  fin_cases i <;> fin_cases a <;> norm_num [moserFaces, moserFacesNat]

/-- The Moon–Moser dice realize the nontransitive triple $(5/9, 5/9, 5/9)$. -/
theorem isNontransitiveTriple_moser :
    IsNontransitiveTriple (5 / 9 : ℝ) (5 / 9) (5 / 9) := by
  rw [isNontransitiveTriple_iff, isCyclicTriple_iff]
  refine ⟨isCyclicTuple_of_uniformDice (by decide) moserFaces ![5 / 9, 5 / 9, 5 / 9] ?_ ?_,
    by norm_num, by norm_num, by norm_num⟩
  · intro i j hij a b
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
      fin_cases a <;> fin_cases b <;> norm_num [moserFaces]
  · intro i
    have hfilt : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
        moserFaces i p.1 < moserFaces (cyclicSucc i) p.2) =
        Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
          moserFacesNat i p.1 < moserFacesNat (cyclicSucc i) p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, moserFaces_eq_nat, Nat.cast_lt]
    rw [hfilt]
    have hcard : ∀ j : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
        moserFacesNat j p.1 < moserFacesNat (cyclicSucc j) p.2)).card = 5 := by
      decide
    rw [hcard i]
    fin_cases i <;> norm_num

/-! ### Continuous uniform $(1/2, \dots, 1/2)$ and non-cyclic $(1, \dots, 1)$ -/

/-- For every $n \ge 3$, the tuple $(1/2, \dots, 1/2)$ is cyclic, witnessed by i.i.d. uniform
random variables on $[0, 1]$. -/
theorem isCyclicTuple_half {n : ℕ} (hn : 3 ≤ n) :
    IsCyclicTuple (fun _ : Fin n ↦ (1 / 2 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by
    simp [μ, Real.volume_Icc]
  have hμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ μ)
  have hP : IsProbabilityMeasure P := inferInstance
  let U : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hIndep : iIndepFun U P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hmap_pair : ∀ {i j : Fin n}, i ≠ j →
      Measure.map (fun ω : Fin n → ℝ ↦ (ω i, ω j)) P = μ.prod μ := by
    intro i j hij
    have hind : IndepFun (U i) (U j) P := hIndep.indepFun hij
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable] at hind
    have hmi : Measure.map (U i) P = μ := (measurePreserving_eval (fun _ ↦ μ) i).map_eq
    have hmj : Measure.map (U j) P = μ := (measurePreserving_eval (fun _ ↦ μ) j).map_eq
    rw [hind, hmi, hmj]
  have htie : ∀ i j : Fin n, i ≠ j → P {ω | U i ω = U j ω} = 0 := by
    intro i j hij
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hDm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hpre : {ω : Fin n → ℝ | U i ω = U j ω} = (fun ω ↦ (ω i, ω j)) ⁻¹' D := rfl
    rw [hpre, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hDm,
      hmap_pair hij, Measure.prod_apply hDm]
    have hzero : ∀ x : ℝ, μ (Prod.mk x ⁻¹' D) = 0 := by
      intro x
      have hprex : Prod.mk x ⁻¹' D = {x} := by ext y; simp [D, eq_comm]
      rw [hprex]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le)
    simp [hzero]
  refine ⟨hn, fun _ ↦ by norm_num, Fin n → ℝ, inferInstance, P, hP, U, hIndep,
    fun i ↦ measurable_pi_apply i, htie, fun i ↦ ?_⟩
  have hne : i ≠ cyclicSucc i := (cyclicSucc_ne_self_ex hn i).symm
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let G : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hLm : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hGm : MeasurableSet G := measurableSet_lt measurable_snd measurable_fst
  have hswap : μ.prod μ G = μ.prod μ L := by
    have hpre : Prod.swap ⁻¹' L = G := by ext ⟨a, b⟩; rfl
    rw [← hpre, ← Measure.map_apply measurable_swap hLm, Measure.prod_swap]
  have hpreL : {ω : Fin n → ℝ | U i ω < U (cyclicSucc i) ω} =
      (fun ω ↦ (ω i, ω (cyclicSucc i))) ⁻¹' L := rfl
  have hpreG : {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω} =
      (fun ω ↦ (ω i, ω (cyclicSucc i))) ⁻¹' G := rfl
  have hp_eq : P {ω | U i ω < U (cyclicSucc i) ω} = P {ω | U (cyclicSucc i) ω < U i ω} := by
    rw [hpreL, hpreG,
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply (cyclicSucc i))) hLm,
      ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply (cyclicSucc i))) hGm,
      hmap_pair hne, hswap]
  have hdisj : Disjoint {ω : Fin n → ℝ | U i ω < U (cyclicSucc i) ω}
      {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
  have hunion : P ({ω : Fin n → ℝ | U i ω < U (cyclicSucc i) ω} ∪
      {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω}) = 1 := by
    have hcompl : ({ω : Fin n → ℝ | U i ω < U (cyclicSucc i) ω} ∪
        {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω})ᶜ =
        {ω : Fin n → ℝ | U i ω = U (cyclicSucc i) ω} := by
      ext ω
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
    have hm_u : MeasurableSet ({ω : Fin n → ℝ | U i ω < U (cyclicSucc i) ω} ∪
        {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω}) :=
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply (cyclicSucc i))).union
        (measurableSet_lt (measurable_pi_apply (cyclicSucc i)) (measurable_pi_apply i))
    have hsum := measure_add_measure_compl hm_u (μ := P)
    rw [hcompl, htie i (cyclicSucc i) hne, add_zero, measure_univ] at hsum
    exact hsum
  have hmG : MeasurableSet {ω : Fin n → ℝ | U (cyclicSucc i) ω < U i ω} :=
    measurableSet_lt (measurable_pi_apply (cyclicSucc i)) (measurable_pi_apply i)
  rw [measure_union hdisj hmG, ← hp_eq] at hunion
  have hreal := congrArg ENNReal.toReal hunion
  simp only [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ENNReal.toReal_one] at hreal
  rw [Measure.real]
  linarith

/-- For every $n \ge 3$ (and in fact for all $n$), the all-ones tuple $(1, \dots, 1)$ is not
cyclic. -/
theorem not_isCyclicTuple_one {n : ℕ} :
    ¬ IsCyclicTuple (fun _ : Fin n ↦ (1 : ℝ)) := by
  rintro ⟨hn, _, Ω, mΩ, P, hP, U, _, hMeas, _, hProb⟩
  let B : Set Ω := ⋃ i : Fin n, {ω | U (cyclicSucc i) ω ≤ U i ω}
  have hB_null : P B = 0 := by
    rw [measure_iUnion_null_iff]
    intro i
    have hi : P.real {ω | U i ω < U (cyclicSucc i) ω} = 1 := hProb i
    have hm : MeasurableSet {ω | U i ω < U (cyclicSucc i) ω} :=
      measurableSet_lt (hMeas i) (hMeas (cyclicSucc i))
    have hcompl_eq : {ω | U (cyclicSucc i) ω ≤ U i ω} =
        {ω | U i ω < U (cyclicSucc i) ω}ᶜ := by
      ext ω; simp [not_lt]
    rw [hcompl_eq]
    have hreal : P.real ({ω | U i ω < U (cyclicSucc i) ω}ᶜ) = 0 := by
      rw [Measure.real, measure_compl hm (measure_ne_top P _), measure_univ,
        ENNReal.toReal_sub_of_le (prob_le_one) (by simp), ENNReal.toReal_one, ← Measure.real, hi,
        sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal
  have h_not_univ : B ≠ univ := by
    intro h
    have h1 : P univ = 1 := measure_univ
    rw [← h, hB_null] at h1
    exact zero_ne_one h1
  have hω : ∃ ω : Ω, ω ∉ B := by
    by_contra hall
    push Not at hall
    exact h_not_univ (eq_univ_iff_forall.mpr hall)
  rcases hω with ⟨ω, hω⟩
  simp only [B, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hω
  have hstep : ∀ k : ℕ, 1 ≤ k →
      U ⟨0, by omega⟩ ω < U ⟨k % n, Nat.mod_lt _ (by omega)⟩ ω := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have : NeZero n := ⟨by omega⟩
      have hsucc : cyclicSucc ⟨k % n, Nat.mod_lt _ (by omega)⟩ =
          ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [cyclicSucc_eq_add_one]
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod]
      have hlt := hω ⟨k % n, Nat.mod_lt _ (by omega)⟩
      rw [hsucc] at hlt
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hlt
      · exact (ih hkpos).trans hlt
  have hcontra := hstep n (by omega)
  simp only [Nat.mod_self] at hcontra
  exact lt_irrefl _ hcontra

/-! ### Support positivity and symmetry of cyclic order-statistic densities -/

private theorem minCyclicDensity_apply_ex (x : ℝ) :
    minCyclicDensity x =
      if 0 ≤ x ∧ x ≤ (3 - Real.sqrt 5) / 2 then
        (3 / cyclicProb 3) *
          (x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) - (1 - x) * Real.log (1 - x))
      else if (3 - Real.sqrt 5) / 2 < x ∧ x ≤ 1 / 2 then
        (3 / cyclicProb 3) * (x ^ 2 - 3 * x + 1 - (1 - x) * Real.log (1 - x))
      else if 1 / 2 < x ∧ x ≤ (Real.sqrt 5 - 1) / 2 then
        (3 / cyclicProb 3) *
          (x ^ 2 + x - 1 + (1 - x) * Real.log (1 - x) - 2 * (1 - x) * Real.log x)
      else 0 :=
  rfl

/-- The density $f_1(x)$ is strictly positive on $[0, \omega)$. -/
theorem minCyclicDensity_pos_on_Ico {x : ℝ} (hx0 : 0 ≤ x) (hxω : x < goldenOmega) :
    0 < minCyclicDensity x := by
  have hp3 : 0 < 3 / cyclicProb 3 := div_pos (by norm_num) cyclicProb_three_pos
  have hx1 : x < 1 := hxω.trans goldenOmega_lt_one
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_le : 1 - x ≤ 1 := sub_le_self 1 hx0
  have hlog2_gt : 1 / 2 < Real.log 2 := by
    have hsqrt : Real.sqrt (Real.exp 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have hexp : Real.exp (1 / 2) < 2 := by
      have hhalf : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
        rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, ← Real.exp_nat_mul]
        norm_num
      rwa [hhalf]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp
    rwa [Real.log_exp] at hlog
  rw [minCyclicDensity_apply_ex]
  split_ifs with h1 h2 h3
  · have hquad : 0 ≤ x ^ 2 - 3 * x + 1 := by
      have hfac : x ^ 2 - 3 * x + 1 =
          (x - (3 - Real.sqrt 5) / 2) * (x - (3 + Real.sqrt 5) / 2) := by
        have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hneg : x - (3 + Real.sqrt 5) / 2 < 0 := by
        have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
        linarith [h1.2]
      rw [hfac]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.2) hneg.le
    have hnum : (x ^ 3 - 3 * x ^ 2) * (2 - x) + (1 - x) =
        (x ^ 2 - 3 * x + 1) * (1 + 2 * x - x ^ 2) := by ring
    have hden_pos : 0 < 2 - x := by linarith
    have hpoly : 0 ≤ x ^ 3 - 3 * x ^ 2 + (1 - x) / (2 - x) := by
      have hmul : 0 ≤ (x ^ 3 - 3 * x ^ 2) * (2 - x) + (1 - x) := by
        rw [hnum]
        have h2 : 0 ≤ 1 + 2 * x - x ^ 2 := by nlinarith
        exact mul_nonneg hquad h2
      rw [← mul_div_cancel_right₀ (x ^ 3 - 3 * x ^ 2) hden_pos.ne', ← add_div]
      exact div_nonneg hmul hden_pos.le
    have hlog_nn : 0 ≤ -(1 - x) * Real.log (1 - x) := by
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x_pos.le h1x_le
      nlinarith
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · rw [sub_zero, Real.log_one]
      have hval : (0 : ℝ) ^ 3 - 3 * 0 ^ 2 + 1 / (2 - 0) - 1 * 0 = 1 / 2 := by
        norm_num
      rw [hval]
      exact mul_pos hp3 (by norm_num)
    · have hlog_neg : Real.log (1 - x) < 0 := Real.log_neg h1x_pos (by linarith)
      have hstrict : 0 < -(1 - x) * Real.log (1 - x) := by nlinarith
      nlinarith
  · let g : ℝ → ℝ := fun t ↦ t ^ 2 - 3 * t + 1 - (1 - t) * Real.log (1 - t)
    have hderiv : ∀ t ∈ Ico x (1 / 2), HasDerivAt g (2 * t - 2 + Real.log (1 - t)) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h_sub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h_poly := (((hasDerivAt_id t).pow 2).sub ((hasDerivAt_id t).const_mul 3)).add_const 1
      have h_log := h_sub.mul ((Real.hasDerivAt_log h1t).comp t h_sub)
      refine ((h_poly.sub h_log).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp [g])).congr_deriv ?_
      dsimp
      field_simp [h1t]
      ring
    have hanti : AntitoneOn g (Icc x (1 / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x (1 / 2))
        (f' := fun t ↦ 2 * t - 2 + Real.log (1 - t)) ?_ ?_ ?_
      · exact (((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).add
          continuous_const).continuousOn.sub
          ((continuous_const.sub continuous_id).continuousOn.mul
            (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
              fun t ht ↦ ne_of_gt (by linarith [ht.2])))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have h1t_pos : 0 < 1 - t := by linarith [ht.2]
        have h1t_le : 1 - t ≤ 1 := by linarith [hx0, ht.1]
        have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t_pos.le h1t_le
        linarith [ht.2]
    have hg_ge : g (1 / 2) ≤ g x := hanti ⟨le_rfl, h2.2⟩ ⟨h2.2, le_rfl⟩ h2.2
    have hg_half : 0 < g (1 / 2) := by
      dsimp only [g]
      have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
        rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
      rw [hlog_half]
      linarith
    have hg_pos : 0 < g x := lt_of_lt_of_le hg_half hg_ge
    exact mul_pos hp3 (by dsimp [g] at hg_pos; linarith)
  · let h : ℝ → ℝ := fun t ↦
      t ^ 2 + t - 1 + (1 - t) * Real.log (1 - t) - 2 * (1 - t) * Real.log t
    have hderiv : ∀ t ∈ Ioo (1 / 2) goldenOmega,
        HasDerivAt h (2 * t - 2 / t + 2 + (2 * Real.log t - Real.log (1 - t))) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2, goldenOmega_lt_one]
      have h_sub := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h_poly := (((hasDerivAt_id t).pow 2).add (hasDerivAt_id t)).sub_const 1
      have h_log1 := h_sub.mul ((Real.hasDerivAt_log h1t).comp t h_sub)
      have h_log2 := (h_sub.const_mul 2).mul (Real.hasDerivAt_log ht0)
      refine (((h_poly.add h_log1).sub h_log2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp [h])).congr_deriv ?_
      dsimp
      field_simp [ht0, h1t]
      ring
    have hcont : ContinuousOn h (Icc x goldenOmega) := by
      refine ((((continuous_id.pow 2).add continuous_id).sub continuous_const).continuousOn.add
        ((continuous_const.sub continuous_id).continuousOn.mul
          (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
            fun t ht ↦ ne_of_gt (by dsimp; linarith [ht.2, goldenOmega_lt_one])))).sub ?_
      exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.mul
        (Real.continuousOn_log.comp continuousOn_id
          fun t ht ↦ ne_of_gt (by linarith [h3.1, ht.1]))
    have h_strict : StrictAntiOn h (Icc x goldenOmega) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x goldenOmega) hcont ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [h3.1, ht.1]
      have h1t : 0 < 1 - t := by linarith [ht.2, goldenOmega_lt_one]
      have hquad_neg : t ^ 2 + t - 1 < 0 := by
        have hfac : t ^ 2 + t - 1 = (t - goldenOmega) * (t + goldenOmega + 1) := by
          have hω := goldenOmega_sq; nlinarith
        rw [hfac]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by linarith [goldenOmega_pos])
      have hrat_neg : 2 * t - 2 / t + 2 < 0 := by
        have hdiv : 2 * t - 2 / t + 2 = 2 * (t ^ 2 + t - 1) / t := by
          field_simp [ht0.ne']; ring
        rw [hdiv]
        exact div_neg_of_neg_of_pos (by linarith) ht0
      have hlog_neg : 2 * Real.log t - Real.log (1 - t) < 0 := by
        have hlog := Real.log_lt_log (pow_pos ht0 2) (by linarith : t ^ 2 < 1 - t)
        rw [Real.log_pow] at hlog
        norm_num at hlog
        linarith
      rw [(hderiv t ⟨h3.1.trans ht.1, ht.2⟩).deriv]
      linarith
    have hh_gt : h goldenOmega < h x := h_strict ⟨le_rfl, hxω.le⟩ ⟨hxω.le, le_rfl⟩ hxω
    have hh_ω : h goldenOmega = 0 := by
      dsimp only [h]
      have hω_sq := goldenOmega_sq
      rw [← hω_sq, Real.log_pow]
      norm_num
      linarith
    have hh_pos : 0 < h x := hh_ω ▸ hh_gt
    exact mul_pos hp3 hh_pos
  · exfalso
    rw [goldenOmega_def] at hxω
    by_cases ha : x ≤ (3 - Real.sqrt 5) / 2
    · exact h1 ⟨hx0, ha⟩
    · push Not at ha
      by_cases hb : x ≤ 1 / 2
      · exact h2 ⟨ha, hb⟩
      · push Not at hb
        exact h3 ⟨hb, hxω.le⟩

/-- Global reflection symmetry $f_2(1 - x) = f_2(x)$ for all $x \in \mathbb{R}$. -/
theorem midCyclicDensity_symm (x : ℝ) :
    midCyclicDensity (1 - x) = midCyclicDensity x := by
  rcases lt_trichotomy x (1 / 2 : ℝ) with hx_lt | rfl | hx_gt
  · have h1 : 1 / 2 < 1 - x := by linarith
    by_cases h0 : 0 ≤ x
    · exact (midCyclicDensity_one_sub h1 (by linarith)).trans (by simp only [sub_sub_cancel])
    · push Not at h0
      have hout1 : (1 - x) ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
      have hout2 : x ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
      rw [midCyclicDensity_eq_zero_of_notMem hout1, midCyclicDensity_eq_zero_of_notMem hout2]
  · simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  · by_cases h1 : x ≤ 1
    · exact (midCyclicDensity_one_sub hx_gt h1).symm
    · push Not at h1
      have hout1 : (1 - x) ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have hout2 : x ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
      rw [midCyclicDensity_eq_zero_of_notMem hout1, midCyclicDensity_eq_zero_of_notMem hout2]

/-! ### Concluding remarks: utility representations (`eq:xij-representation`) -/

private lemma probReal_lt_compl {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Fin n → Ω → ℝ}
    (hMeas : ∀ i, Measurable (U i))
    (hTie : ∀ i j, i ≠ j → P {ω | U i ω = U j ω} = 0)
    {i j : Fin n} (hij : i ≠ j) :
    P.real {ω | U j ω < U i ω} = 1 - P.real {ω | U i ω < U j ω} := by
  set A : Set Ω := {ω | U i ω < U j ω}
  set B : Set Ω := {ω | U j ω < U i ω}
  set E : Set Ω := {ω | U i ω = U j ω}
  have hAm : MeasurableSet A := measurableSet_lt (hMeas i) (hMeas j)
  have hEm : MeasurableSet E := measurableSet_eq_fun (hMeas i) (hMeas j)
  have hAc : Aᶜ = B ∪ E := by
    ext ω
    simp only [A, B, E, mem_compl_iff, mem_ofPred_eq, not_lt, mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hdisj : Disjoint B E := by
    rw [disjoint_left]
    intro ω hB hE
    simp only [B, E, mem_ofPred_eq] at hB hE
    linarith
  have hE0 : P.real E = 0 := by
    simp only [E, Measure.real, hTie i j hij, ENNReal.toReal_zero]
  have hcomp : P.real A + P.real Aᶜ = 1 := probReal_add_probReal_compl hAm
  have hunion : P.real (B ∪ E) = P.real B + P.real E := by
    simp only [Measure.real, measure_union hdisj hEm]
    exact ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P E)
  rw [hAc, hunion, hE0, add_zero] at hcomp
  linarith

/-- An $n \times n$ array $x_{ij} \in [0, 1]$ admits an independent *utility representation* if
there exist independent real-valued random variables $U_1, \dots, U_n$ on a probability space
with $\mathbb{P}(U_i = U_j) = 0$ for all $i \ne j$ and $\mathbb{P}(U_j > U_i) = x_{ij}$ for
all $i, j \in \mathrm{Fin}\, n$. -/
def IsUtilityRepresentable {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, x i j ∈ Icc (0 : ℝ) 1) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : Fin n → Ω → ℝ),
      iIndepFun U P ∧ (∀ i, Measurable (U i)) ∧
        (∀ i j, i ≠ j → P {ω | U i ω = U j ω} = 0) ∧
        (∀ i j, P.real {ω | U i ω < U j ω} = x i j)

/-- Unfolding lemma for `IsUtilityRepresentable`. -/
theorem isUtilityRepresentable_def {n : ℕ} {x : Fin n → Fin n → ℝ} :
    IsUtilityRepresentable x ↔
      (∀ i j, x i j ∈ Icc (0 : ℝ) 1) ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (U : Fin n → Ω → ℝ),
          iIndepFun U P ∧ (∀ i, Measurable (U i)) ∧
            (∀ i j, i ≠ j → P {ω | U i ω = U j ω} = 0) ∧
            (∀ i j, P.real {ω | U i ω < U j ω} = x i j) :=
  Iff.rfl

/-- Every entry of a utility-representable array lies in $[0, 1]$. -/
theorem IsUtilityRepresentable.mem_Icc {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUtilityRepresentable x) (i j : Fin n) :
    x i j ∈ Icc (0 : ℝ) 1 :=
  hx.1 i j

/-- Diagonal entries of a utility-representable array vanish: $x_{ii} = 0$. -/
theorem IsUtilityRepresentable.diag_eq_zero {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUtilityRepresentable x) (i : Fin n) :
    x i i = 0 := by
  obtain ⟨_, Ω, _, P, _, U, _, _, _, hProb⟩ := hx
  have hemp : {ω : Ω | U i ω < U i ω} = ∅ := by
    ext ω
    simp
  rw [← hProb i i, hemp, Measure.real, measure_empty, ENNReal.toReal_zero]

/-- Off-diagonal entries of a utility-representable array satisfy $x_{ji} = 1 - x_{ij}$ for
$i \ne j$. -/
theorem IsUtilityRepresentable.eq_one_sub {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUtilityRepresentable x) {i j : Fin n} (hij : i ≠ j) :
    x j i = 1 - x i j := by
  obtain ⟨_, Ω, _, P, _, U, _, hMeas, hTie, hProb⟩ := hx
  rw [← hProb i j, ← hProb j i]
  exact probReal_lt_compl hMeas hTie hij

/-- For $n = 3$, an array $x : \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 3 \to \mathbb{R}$ admits a
utility representation if and only if $x_{ii} = 0$ for all $i$, $x_{ji} = 1 - x_{ij}$ for
$i \ne j$, and the triple $(x_{01}, x_{12}, 1 - x_{02})$ is cyclic. -/
theorem isUtilityRepresentable_three_iff (x : Fin 3 → Fin 3 → ℝ) :
    IsUtilityRepresentable x ↔
      (∀ i, x i i = 0) ∧ (∀ i j, i ≠ j → x j i = 1 - x i j) ∧
        IsCyclicTriple (x 0 1) (x 1 2) (1 - x 0 2) := by
  have hcs0 : cyclicSucc (0 : Fin 3) = 1 := by rw [cyclicSucc_eq_add_one]; decide
  have hcs1 : cyclicSucc (1 : Fin 3) = 2 := by rw [cyclicSucc_eq_add_one]; decide
  have hcs2 : cyclicSucc (2 : Fin 3) = 0 := by rw [cyclicSucc_eq_add_one]; decide
  constructor
  · intro hx
    have hdiag : ∀ i, x i i = 0 := hx.diag_eq_zero
    have hskew : ∀ i j, i ≠ j → x j i = 1 - x i j := fun _ _ hij ↦ hx.eq_one_sub hij
    have hx01 := hx.mem_Icc
    obtain ⟨_, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := hx
    refine ⟨hdiag, hskew, ?_⟩
    rw [isCyclicTriple_iff]
    refine ⟨le_rfl, fun i ↦ ?_, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, fun i ↦ ?_⟩
    · fin_cases i
      · simpa using hx01 0 1
      · simpa using hx01 1 2
      · rw [← hskew 0 2 (by decide)]
        simpa using hx01 2 0
    · fin_cases i
      · change P.real {ω | U 0 ω < U (cyclicSucc (0 : Fin 3)) ω} = x 0 1
        rw [hcs0]; exact hProb 0 1
      · change P.real {ω | U 1 ω < U (cyclicSucc (1 : Fin 3)) ω} = x 1 2
        rw [hcs1]; exact hProb 1 2
      · change P.real {ω | U 2 ω < U (cyclicSucc (2 : Fin 3)) ω} = 1 - x 0 2
        rw [hcs2, ← hskew 0 2 (by decide)]; exact hProb 2 0
  · rintro ⟨hdiag, hskew, hcyc⟩
    rw [isCyclicTriple_iff] at hcyc
    obtain ⟨_, hmem, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, hProb⟩ := hcyc
    have h01 : x 0 1 ∈ Icc (0 : ℝ) 1 := by simpa using hmem 0
    have h12 : x 1 2 ∈ Icc (0 : ℝ) 1 := by simpa using hmem 1
    have h20 : 1 - x 0 2 ∈ Icc (0 : ℝ) 1 := by simpa using hmem 2
    have h02 : x 0 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h20.2], by linarith [h20.1]⟩
    have hx_mem : ∀ i j : Fin 3, x i j ∈ Icc (0 : ℝ) 1 := by
      intro i j
      fin_cases i <;> fin_cases j
      · change x 0 0 ∈ Icc 0 1; rw [hdiag 0]; exact ⟨le_rfl, zero_le_one⟩
      · exact h01
      · exact h02
      · change x 1 0 ∈ Icc 0 1; rw [hskew 0 1 (by decide)]
        exact ⟨by linarith [h01.2], by linarith [h01.1]⟩
      · change x 1 1 ∈ Icc 0 1; rw [hdiag 1]; exact ⟨le_rfl, zero_le_one⟩
      · exact h12
      · change x 2 0 ∈ Icc 0 1; rw [hskew 0 2 (by decide)]; exact h20
      · change x 2 1 ∈ Icc 0 1; rw [hskew 1 2 (by decide)]
        exact ⟨by linarith [h12.2], by linarith [h12.1]⟩
      · change x 2 2 ∈ Icc 0 1; rw [hdiag 2]; exact ⟨le_rfl, zero_le_one⟩
    refine ⟨hx_mem, Ω, mΩ, P, hP, U, hIndep, hMeas, hTie, fun i j ↦ ?_⟩
    have hdiagP : ∀ k : Fin 3, P.real {ω | U k ω < U k ω} = 0 := fun k ↦ by
      have hemp : {ω : Ω | U k ω < U k ω} = ∅ := by
        ext ω
        simp
      rw [hemp, Measure.real, measure_empty, ENNReal.toReal_zero]
    have hp01 : P.real {ω | U 0 ω < U 1 ω} = x 0 1 := by
      have h0 := hProb 0; rw [hcs0] at h0; exact h0
    have hp12 : P.real {ω | U 1 ω < U 2 ω} = x 1 2 := by
      have h1 := hProb 1; rw [hcs1] at h1; exact h1
    have hp20 : P.real {ω | U 2 ω < U 0 ω} = 1 - x 0 2 := by
      have h2 := hProb 2; rw [hcs2] at h2; exact h2
    fin_cases i <;> fin_cases j
    · change P.real {ω | U 0 ω < U 0 ω} = x 0 0; rw [hdiag 0]; exact hdiagP 0
    · exact hp01
    · change P.real {ω | U 0 ω < U 2 ω} = x 0 2
      rw [probReal_lt_compl hMeas hTie (by decide : (2 : Fin 3) ≠ 0), hp20]
      ring
    · change P.real {ω | U 1 ω < U 0 ω} = x 1 0
      rw [probReal_lt_compl hMeas hTie (by decide : (0 : Fin 3) ≠ 1), hp01,
        hskew 0 1 (by decide)]
    · change P.real {ω | U 1 ω < U 1 ω} = x 1 1; rw [hdiag 1]; exact hdiagP 1
    · exact hp12
    · change P.real {ω | U 2 ω < U 0 ω} = x 2 0
      rw [hskew 0 2 (by decide)]; exact hp20
    · change P.real {ω | U 2 ω < U 1 ω} = x 2 1
      rw [probReal_lt_compl hMeas hTie (by decide : (1 : Fin 3) ≠ 2), hp12,
        hskew 1 2 (by decide)]
    · change P.real {ω | U 2 ω < U 2 ω} = x 2 2; rw [hdiag 2]; exact hdiagP 2

/-- Canonical skew-symmetric $3 \times 3$ matrix determined by the upper-triangular entries
$(x_{12}, x_{23}, x_{13})$. -/
@[expose] def upperUtilityMatrix3 (x12 x23 x13 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x12, x13], ![1 - x12, 0, x23], ![1 - x13, 1 - x23, 0]]

/-- Definitional unfolding of `upperUtilityMatrix3`. -/
theorem upperUtilityMatrix3_def (x12 x23 x13 : ℝ) :
    upperUtilityMatrix3 x12 x23 x13 =
      ![![0, x12, x13], ![1 - x12, 0, x23], ![1 - x13, 1 - x23, 0]] :=
  rfl

/-- The set of upper-triangular triples $(x_{12}, x_{23}, x_{13}) \in \mathbb{R}^3$ whose
associated matrix `upperUtilityMatrix3 x12 x23 x13` admits a utility representation. -/
def utilityRepresentableThreeSet : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | IsUtilityRepresentable (upperUtilityMatrix3 p.1 p.2.1 p.2.2)}

/-- Membership in `utilityRepresentableThreeSet`. -/
@[simp]
theorem mem_utilityRepresentableThreeSet_iff {p : ℝ × ℝ × ℝ} :
    p ∈ utilityRepresentableThreeSet ↔
      IsUtilityRepresentable (upperUtilityMatrix3 p.1 p.2.1 p.2.2) :=
  Iff.rfl

/-- The Lebesgue volume of $3$-variable utility-representable triples equals $p_3$. -/
theorem volume_real_utilityRepresentableThreeSet :
    volume.real utilityRepresentableThreeSet = cyclicProb 3 := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2.1, 1 - p.2.2)
  have hpre : f ⁻¹' cyclicTripleSet = utilityRepresentableThreeSet := by
    ext p
    simp only [mem_preimage, mem_cyclicTripleSet_iff, mem_utilityRepresentableThreeSet_iff,
      isUtilityRepresentable_three_iff, f]
    have hdiag : ∀ i : Fin 3, upperUtilityMatrix3 p.1 p.2.1 p.2.2 i i = 0 := fun i ↦ by
      fin_cases i <;> rfl
    have hskew : ∀ i j : Fin 3, i ≠ j →
        upperUtilityMatrix3 p.1 p.2.1 p.2.2 j i =
          1 - upperUtilityMatrix3 p.1 p.2.1 p.2.2 i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
        simp [upperUtilityMatrix3]
    have h01 : upperUtilityMatrix3 p.1 p.2.1 p.2.2 0 1 = p.1 := rfl
    have h12 : upperUtilityMatrix3 p.1 p.2.1 p.2.2 1 2 = p.2.1 := rfl
    have h02 : upperUtilityMatrix3 p.1 p.2.1 p.2.2 0 2 = p.2.2 := rfl
    rw [h01, h12, h02]
    exact ⟨fun h ↦ ⟨hdiag, hskew, h⟩, fun h ↦ h.2.2⟩
  have hone_sub : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
    have hneg : MeasurePreserving (fun t : ℝ ↦ (-1 : ℝ) * t) volume volume := by
      refine ⟨measurable_const_mul (-1 : ℝ), ?_⟩
      rw [Real.map_volume_mul_left (by norm_num)]
      norm_num
    have hcomp := (measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg
    rwa [show ((fun t : ℝ ↦ (1 : ℝ) + t) ∘ fun t : ℝ ↦ (-1 : ℝ) * t) = (fun t : ℝ ↦ 1 - t) by
      ext t; dsimp; ring] at hcomp
  have hmp : MeasurePreserving f volume volume := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod hone_sub)
  have hvol : volume utilityRepresentableThreeSet = volume cyclicTripleSet := by
    rw [← hpre]
    exact hmp.measure_preimage measurableSet_cyclicTripleSet.nullMeasurableSet
  rw [cyclicProb_three_eq, Measure.real, Measure.real, hvol]

/-- Explicit Moon–Moser witness showing `IsUtilityRepresentable` is non-vacuous. -/
theorem isUtilityRepresentable_moser :
    IsUtilityRepresentable (upperUtilityMatrix3 (5 / 9) (5 / 9) (4 / 9)) := by
  rw [isUtilityRepresentable_three_iff]
  refine ⟨fun i ↦ by fin_cases i <;> rfl, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
      norm_num [upperUtilityMatrix3]
  · change IsCyclicTriple (5 / 9 : ℝ) (5 / 9) (1 - 4 / 9)
    rw [show (1 : ℝ) - 4 / 9 = 5 / 9 by norm_num]
    exact (isNontransitiveTriple_iff.mp isNontransitiveTriple_moser).1

/-! ### Concluding remarks: Theorem 2 exponential rate bounds (`1766–1770`) -/

/-- Logarithmic rate bounds on $-\ln(1 - p_n) / n$ implied by Theorem 2 for $n \ge 4$:
$$\ln(\pi / 2) - \frac{\ln 3}{n} \le \frac{-\ln(1 - p_n)}{n} \le \ln 4 - \frac{\ln 2}{n}.$$ -/
theorem neg_log_one_sub_cyclicProb_div_bounds {n : ℕ} (hn : 4 ≤ n) :
    Real.log (Real.pi / 2) - Real.log 3 / n ≤ -Real.log (1 - cyclicProb n) / n ∧
      -Real.log (1 - cyclicProb n) / n ≤ Real.log 4 - Real.log 2 / n := by
  have hbounds := cyclicProb_bounds hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlow : 2 * (1 / 4 : ℝ) ^ n ≤ 1 - cyclicProb n := by linarith [hbounds.2]
  have hhigh : 1 - cyclicProb n ≤ 3 * (2 / Real.pi) ^ n := by linarith [hbounds.1]
  have hlow_pos : 0 < 2 * (1 / 4 : ℝ) ^ n := by positivity
  have hprob_pos : 0 < 1 - cyclicProb n := lt_of_lt_of_le hlow_pos hlow
  have hlog_low : Real.log (2 * (1 / 4 : ℝ) ^ n) ≤ Real.log (1 - cyclicProb n) :=
    Real.log_le_log hlow_pos hlow
  have hlog_high : Real.log (1 - cyclicProb n) ≤ Real.log (3 * (2 / Real.pi) ^ n) :=
    Real.log_le_log hprob_pos hhigh
  have hlog_lhs : Real.log (2 * (1 / 4 : ℝ) ^ n) = Real.log 2 - n * Real.log 4 := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero n (by norm_num)), Real.log_pow,
      one_div, Real.log_inv]
    ring
  have hlog_rhs : Real.log (3 * (2 / Real.pi) ^ n) =
      Real.log 3 - n * Real.log (Real.pi / 2) := by
    have h2pi_ne : (2 / Real.pi) ^ n ≠ 0 :=
      pow_ne_zero n (div_pos (by norm_num) Real.pi_pos).ne'
    rw [Real.log_mul (by norm_num) h2pi_ne, Real.log_pow,
      show (2 / Real.pi : ℝ) = (Real.pi / 2)⁻¹ by ring, Real.log_inv]
    ring
  rw [hlog_lhs] at hlog_low
  rw [hlog_rhs] at hlog_high
  constructor
  · rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith
  · rw [div_le_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith

/-- Exponential asymptotic sandwich for $1 - p_n$ implied by Theorem 2: for every
$\varepsilon > 0$,
$$e^{-(1 + \varepsilon)(\ln 4) n} \le 1 - p_n \le e^{-(1 - \varepsilon)\ln(\pi / 2) n}$$
for all sufficiently large $n$. -/
theorem eventually_exp_bounds_one_sub_cyclicProb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(1 + ε) * Real.log 4 * n) ≤ 1 - cyclicProb n ∧
        1 - cyclicProb n ≤ Real.exp (-(1 - ε) * Real.log (Real.pi / 2) * n) := by
  have hpi_gt : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hc2_pos : 0 < Real.log (Real.pi / 2) := Real.log_pos hpi_gt
  have hden_pos : 0 < ε * Real.log (Real.pi / 2) := mul_pos hε hc2_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log 3 / (ε * Real.log (Real.pi / 2)))
  refine Filter.eventually_atTop.mpr ⟨max 4 M, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 M) hn
  have hnM : M ≤ n := le_trans (le_max_right 4 M) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrate := neg_log_one_sub_cyclicProb_div_bounds hn4
  have hprob_pos : 0 < 1 - cyclicProb n := by
    have hlow : 2 * (1 / 4 : ℝ) ^ n ≤ 1 - cyclicProb n := by linarith [(cyclicProb_bounds hn4).2]
    exact lt_of_lt_of_le (by positivity) hlow
  have hexp_eq : 1 - cyclicProb n = Real.exp (Real.log (1 - cyclicProb n)) :=
    (Real.exp_log hprob_pos).symm
  rw [hexp_eq]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hdiv_nn : 0 ≤ Real.log 2 / n := div_nonneg hlog2_nn hn_pos.le
    have h1 : -Real.log (1 - cyclicProb n) / n ≤ (1 + ε) * Real.log 4 := by
      have hmul_nn : 0 ≤ ε * Real.log 4 := mul_nonneg hε.le hlog4_nn
      linarith [hrate.2]
    have h2 : -Real.log (1 - cyclicProb n) ≤ (1 + ε) * Real.log 4 * n :=
      (div_le_iff₀ hn_pos).mp h1
    linarith
  · have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hnM
    have hlt : Real.log 3 / (ε * Real.log (Real.pi / 2)) < n := lt_of_lt_of_le hM hMn
    have hlog3_le : Real.log 3 / n ≤ ε * Real.log (Real.pi / 2) := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact ((div_lt_iff₀ hden_pos).mp hlt).le
    have h1 : (1 - ε) * Real.log (Real.pi / 2) ≤ -Real.log (1 - cyclicProb n) / n := by
      linarith [hrate.1]
    have h2 : (1 - ε) * Real.log (Real.pi / 2) * n ≤ -Real.log (1 - cyclicProb n) :=
      (le_div_iff₀ hn_pos).mp h1
    linarith

end Papers.arxiv_2012_05198
