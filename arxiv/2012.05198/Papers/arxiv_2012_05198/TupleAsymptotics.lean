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
public import Papers.arxiv_2012_05198.AlternatingPerm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Asymptotic Bounds for Cyclic $n$-Tuples

Upper and lower bounds on the probability $p_n = \mathrm{vol}(C_n)$ that a random $n$-tuple in
$[0, 1]^n$ is cyclic, culminating in Theorem 2 (`thm:main2`) and $\lim_{n \to \infty} p_n = 1$
(`arXiv:2012.05198v3`).

## Main declarations

* `exists_le_three_quarters_of_isCyclicTuple`: every cyclic $n$-tuple has a coordinate at most
  $3/4$.
* `not_isCyclicTuple_of_gt_three_quarters`, `not_isCyclicTuple_of_lt_one_quarter`,
  `cyclicProb_le`: upper bound $p_n \le 1 - 2(1/4)^n$ for $n \ge 3$.
* `isCyclicTuple_of_adjacent_sums`: Lemma 4.1 (`lem:up-down-construction`), giving cyclic
  realizability whenever $x_i + x_{i+1} \ge 1$ and $x_{i+2} + x_{i+3} \le 1$ for some index $i$.
* `isCyclicTuple_of_not_subcritical_not_supercritical`: Lemma 4.2 (`lem:non-cyclic-condition`),
  showing $[0, 1]^n \setminus (D_n^{(I)} \cup D_n^{(II)}) \subseteq C_n$.
* `measurableSet_subcriticalSumSet`, `measurableSet_supercriticalSumSet`,
  `measurableSet_subcriticalMinSumSet`,
  `volume_real_subcriticalSumSet_eq_supercriticalSumSet`,
  `volume_real_subcriticalSumSet_eq_mul_min`, `cyclicProb_ge_one_sub_two_mul_min`: Lemma 4.3
  (`lem:vol-Dn`).
* `volume_real_subcriticalMinSumSet`: Lemma 4.4 (`lem:vol-Dn-formula`), proving
  $\mathrm{vol}(D_n^*) = A_{n-1} / (2n (n-1)!)$ for $n \ge 2$.
* `cyclicProb_bounds`, `tendsto_cyclicProb_one`: Theorem 2 (`thm:main2`), showing
  $1 - 3(2/\pi)^n \le p_n \le 1 - 2(1/4)^n$ for $n \ge 4$ and $p_n \to 1$ as $n \to \infty$.

## Source correspondence

* Upper bound of Theorem 2 (`thm:main2`): `cyclic-triples-final3.tex`
  (lines 357–367, 1049–1064).
* `isCyclicTuple_of_adjacent_sums`: Lemma 4.1 (`lem:up-down-construction`,
  `eq:pairwise-sum-condition3`, `eq:Ui-construction`).
* `isCyclicTuple_of_not_subcritical_not_supercritical`: Lemma 4.2 (`lem:non-cyclic-condition`,
  `eq:pairwise-sum-condition1`, `eq:pairwise-sum-condition2`).
* `volume_real_subcriticalSumSet_eq_supercriticalSumSet`,
  `volume_real_subcriticalSumSet_eq_mul_min`, `cyclicProb_ge_one_sub_two_mul_min`: Lemma 4.3
  (`lem:vol-Dn`, `eq:Dn-symmetry1`, `eq:Dn-symmetry2`, `eq:Cn-lower-bound`).
* `volume_real_subcriticalMinSumSet`: Lemma 4.4 (`lem:vol-Dn-formula`, `eq:vol-Dn-formula`).
* `cyclicProb_bounds`, `tendsto_cyclicProb_one`: Theorem 2 (`thm:main2`,
  `eq:vol-cyclic-n-tuples`).
-/

public section

namespace Papers.arxiv_2012_05198

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

/-! ### Index and measure helpers -/

private theorem cyclicSucc_ne_self' {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicSucc i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicSucc_eq_add_one]
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - i) h
  have h1v := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h1v
  omega

private theorem cyclicSucc_add_right {n : ℕ} [NeZero n] (i k : Fin n) :
    cyclicSucc (i + k) = cyclicSucc i + k := by
  simp only [cyclicSucc_eq_add_one]
  abel

private theorem val_cyclicSucc_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (cyclicSucc i).val = i.val + 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  rw [cyclicSucc_eq_add_one, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt hi]

private theorem val_cyclicSucc_last {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) :
    (cyclicSucc i).val = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  rw [cyclicSucc_eq_add_one, Fin.val_add, Fin.val_one']
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [Nat.mod_eq_of_lt (by omega : 1 < n), hi, Nat.mod_self]

private theorem volume_eq_of_subset_of_diff_subset_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B N : Set α} (hBA : B ⊆ A) (hdiff : A \ B ⊆ N) (hN : μ N = 0) :
    μ A = μ B := by
  refine le_antisymm ?_ (measure_mono hBA)
  have hsub : A ⊆ B ∪ N := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr (hdiff ⟨hx, hxB⟩)
  calc μ A ≤ μ (B ∪ N) := measure_mono hsub
    _ ≤ μ B + μ N := measure_union_le B N
    _ = μ B := by simp [hN]

private theorem volume_eq_coord_zero {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    (volume : Measure (Fin m → ℝ)) {u | u j = u k} = 0 := by
  let S : Submodule ℝ (Fin m → ℝ) :=
    { carrier := {u | u j = u k}
      add_mem' := fun hu hv ↦ by simp only [mem_ofPred_eq, Pi.add_apply] at hu hv ⊢; rw [hu, hv]
      zero_mem' := rfl
      smul_mem' := fun c u hu ↦ by
        simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢; rw [hu] }
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single j (1 : ℝ) : Fin m → ℝ) ∈ S := htop ▸ Submodule.mem_top
    change (Pi.single j (1 : ℝ) : Fin m → ℝ) j = (Pi.single j (1 : ℝ) : Fin m → ℝ) k at hmem
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm] at hmem
  exact Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) S hne

private theorem volume_preserving_one_sub :
    MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
  have hneg : MeasurePreserving (fun t : ℝ ↦ (-1 : ℝ) * t) volume volume := by
    refine ⟨measurable_const_mul (-1 : ℝ), ?_⟩
    rw [Real.map_volume_mul_left (by norm_num)]
    norm_num
  have hcomp := (measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg
  rwa [show ((fun t : ℝ ↦ (1 : ℝ) + t) ∘ fun t : ℝ ↦ (-1 : ℝ) * t) = (fun t : ℝ ↦ 1 - t) by
    ext t; dsimp; ring] at hcomp

/-! ### Upper bound on cyclic probabilities -/

private theorem exists_median_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    ∃ t : ℝ, 1 / 2 ≤ P.real {ω | X ω ≤ t} ∧ 1 / 2 ≤ P.real {ω | t ≤ X ω} := by
  let S : Set ℝ := {t : ℝ | 1 / 2 ≤ P.real {ω | X ω ≤ t}}
  have hle_mono : ∀ {a b : ℝ}, a ≤ b → P.real {ω | X ω ≤ a} ≤ P.real {ω | X ω ≤ b} :=
    fun hab ↦ ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦
      le_trans (mem_ofPred_eq.mp hω) hab)
  have hbdd : BddBelow S := by
    have hanti : Antitone (fun m : ℕ ↦ {ω | X ω ≤ -(m : ℝ)}) := fun a b hab ω hω ↦ by
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      exact le_trans (mem_ofPred_eq.mp hω) (by linarith)
    have hinter : (⋂ m : ℕ, {ω | X ω ≤ -(m : ℝ)}) = ∅ := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨m, hm⟩ := exists_nat_gt (-X ω); exact ⟨m, by linarith⟩
    have ht := tendsto_measure_iInter_atTop
      (fun m : ℕ ↦ (measurableSet_le hX measurable_const).nullMeasurableSet)
      hanti ⟨0, measure_ne_top P _⟩
    rw [hinter, measure_empty] at ht
    have htend := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [ENNReal.toReal_zero] at htend
    obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    change P.real {ω | X ω ≤ -(M : ℝ)} < 1 / 2 at hM
    refine ⟨-(M : ℝ), fun t ht ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hS : 1 / 2 ≤ P.real {ω | X ω ≤ t} := ht
    linarith [hle_mono hlt.le]
  have hne : S.Nonempty := by
    have hmono : Monotone (fun m : ℕ ↦ {ω | X ω ≤ (m : ℝ)}) := fun a b hab ω hω ↦
      le_trans (mem_ofPred_eq.mp hω) (Nat.cast_le.mpr hab)
    have hunion : (⋃ m : ℕ, {ω | X ω ≤ (m : ℝ)}) = univ := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]; exact exists_nat_ge (X ω)
    have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hunion, measure_univ] at ht
    have htend := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    rw [ENNReal.toReal_one] at htend
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    change 1 / 2 < P.real {ω | X ω ≤ (N : ℝ)} at hN
    exact ⟨(N : ℝ), hN.le⟩
  refine ⟨sInf S, ?_, ?_⟩
  · have hanti : Antitone (fun k : ℕ ↦ {ω | X ω ≤ sInf S + 1 / ((k : ℝ) + 1)}) :=
      fun a b hab ω hω ↦ le_trans (mem_ofPred_eq.mp hω)
        (add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
    have hinter : (⋂ k : ℕ, {ω | X ω ≤ sInf S + 1 / ((k : ℝ) + 1)}) = {ω | X ω ≤ sInf S} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_, fun h k ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; linarith [h k]
      · have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have ht := tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (measurableSet_le hX measurable_const).nullMeasurableSet)
      hanti ⟨0, measure_ne_top P _⟩
    rw [hinter] at ht
    refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)))
    have hS : 1 / 2 ≤ P.real {ω | X ω ≤ s} := hs
    exact hS.trans (hle_mono hslt.le)
  · have hmono : Monotone (fun k : ℕ ↦ {ω | X ω ≤ sInf S - 1 / ((k : ℝ) + 1)}) :=
      fun a b hab ω hω ↦ le_trans (mem_ofPred_eq.mp hω)
        (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) _)
    have hunion : (⋃ k : ℕ, {ω | X ω ≤ sInf S - 1 / ((k : ℝ) + 1)}) = {ω | X ω < sInf S} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨k, by linarith⟩
    have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
    rw [hunion] at ht
    have hlt_le : P.real {ω | X ω < sInf S} ≤ 1 / 2 := by
      refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hnot : sInf S - 1 / ((k : ℝ) + 1) ∉ S := notMem_of_lt_csInf (by linarith) hbdd
      exact (not_le.mp hnot).le
    have hcompl : {ω | sInf S ≤ X ω} = {ω | X ω < sInf S}ᶜ := by ext ω; simp [not_lt]
    have hsum := probReal_add_probReal_compl (μ := P) (s := {ω | X ω < sInf S})
      (measurableSet_lt hX measurable_const)
    rw [← hcompl] at hsum
    linarith

/-- Every cyclic $n$-tuple has at least one coordinate at most $3/4$. -/
theorem exists_le_three_quarters_of_isCyclicTuple {n : ℕ} {x : Fin n → ℝ}
    (hx : IsCyclicTuple x) : ∃ i : Fin n, x i ≤ 3 / 4 := by
  obtain ⟨hn, _, Ω, mΩ, P, hP, U, hIndep, hMeas, _, hProb⟩ := hx
  have hmed : ∀ i : Fin n, ∃ t : ℝ,
      1 / 2 ≤ P.real {ω | U i ω ≤ t} ∧ 1 / 2 ≤ P.real {ω | t ≤ U i ω} :=
    fun i ↦ exists_median_of_measurable (hMeas i)
  choose t ht_le ht_ge using hmed
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) t
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let j := cyclicSucc k
  have hjk : j ≠ k := cyclicSucc_ne_self' hn k
  have htk : t j ≤ t k := hkmax j (Finset.mem_univ j)
  have hsub : U j ⁻¹' Iic (t j) ∩ U k ⁻¹' Ici (t k) ⊆ {ω | U j ω ≤ U k ω} := by
    intro ω ⟨h1, h2⟩
    simp only [mem_preimage, mem_Iic, mem_Ici, mem_ofPred_eq] at h1 h2 ⊢
    linarith
  have hmul : P.real (U j ⁻¹' Iic (t j) ∩ U k ⁻¹' Ici (t k)) =
      P.real (U j ⁻¹' Iic (t j)) * P.real (U k ⁻¹' Ici (t k)) := by
    have hm := (hIndep.indepFun hjk).measure_inter_preimage_eq_mul
      (Iic (t j)) (Ici (t k)) measurableSet_Iic measurableSet_Ici
    simp only [Measure.real, hm, ENNReal.toReal_mul]
  have hmono : P.real (U j ⁻¹' Iic (t j) ∩ U k ⁻¹' Ici (t k)) ≤ P.real {ω | U j ω ≤ U k ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hquart : (1 / 4 : ℝ) ≤ P.real {ω | U j ω ≤ U k ω} := by
    have h1 : 1 / 2 ≤ P.real (U j ⁻¹' Iic (t j)) := ht_le j
    have h2 : 1 / 2 ≤ P.real (U k ⁻¹' Ici (t k)) := ht_ge k
    nlinarith
  have hcompl : {ω | U j ω ≤ U k ω} = {ω | U k ω < U j ω}ᶜ := by ext ω; simp [not_lt]
  have hsum := probReal_add_probReal_compl (μ := P) (measurableSet_lt (hMeas k) (hMeas j))
  rw [← hcompl] at hsum
  have hx_eq : P.real {ω | U k ω < U j ω} = x k := hProb k
  exact ⟨k, by linarith⟩

/-- No $n$-tuple with all coordinates strictly greater than $3/4$ is cyclic. -/
theorem not_isCyclicTuple_of_gt_three_quarters {n : ℕ} (_hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 3 / 4 < x i) : ¬ IsCyclicTuple x := by
  intro hc
  obtain ⟨i, hi⟩ := exists_le_three_quarters_of_isCyclicTuple hc
  linarith [hx i]

/-- No $n$-tuple with all coordinates strictly less than $1/4$ is cyclic. -/
theorem not_isCyclicTuple_of_lt_one_quarter {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, x i < 1 / 4) : ¬ IsCyclicTuple x := by
  intro hc
  exact not_isCyclicTuple_of_gt_three_quarters hn (fun i ↦ by linarith [hx i]) hc.compl

/-- Upper bound $p_n \le 1 - 2(1/4)^n$ on the cyclic tuple probability for all $n \ge 3$. -/
theorem cyclicProb_le {n : ℕ} (hn : 3 ≤ n) :
    cyclicProb n ≤ 1 - 2 * (1 / 4 : ℝ) ^ n := by
  let Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  let A : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Ioc (3 / 4 : ℝ) 1
  let B : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Ico (0 : ℝ) (1 / 4)
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcQ : cyclicSet n ⊆ Q := fun x hx i _ ↦ hx.mem_Icc i
  have hAQ : A ⊆ Q := fun x hx i _ ↦ ⟨by linarith [(hx i (mem_univ i)).1], (hx i (mem_univ i)).2⟩
  have hBQ : B ⊆ Q := fun x hx i _ ↦ ⟨(hx i (mem_univ i)).1, by linarith [(hx i (mem_univ i)).2]⟩
  have hdisjAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    have h0A := hxA ⟨0, by omega⟩ (mem_univ _)
    have h0B := hxB ⟨0, by omega⟩ (mem_univ _)
    linarith [h0A.1, h0B.2]
  have hdisjCA : Disjoint (cyclicSet n) A := by
    rw [disjoint_left]
    intro x hxC hxA
    exact not_isCyclicTuple_of_gt_three_quarters hn (fun i ↦ (hxA i (mem_univ i)).1) hxC
  have hdisjCB : Disjoint (cyclicSet n) B := by
    rw [disjoint_left]
    intro x hxC hxB
    exact not_isCyclicTuple_of_lt_one_quarter hn (fun i ↦ (hxB i (mem_univ i)).2) hxC
  have hvol_le : volume (cyclicSet n) + (volume A + volume B) ≤ volume Q := by
    rw [← measure_union hdisjAB hBm,
      ← measure_union (Disjoint.union_right hdisjCA hdisjCB) (hAm.union hBm)]
    exact measure_mono (union_subset hcQ (union_subset hAQ hBQ))
  have hvolQ : volume Q = 1 := by
    simp only [Q, volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one]
  have hvolA : volume A = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    simp only [A, Real.volume_pi_Ioc]
    norm_num [ENNReal.ofReal_pow]
  have hvolB : volume B = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    simp only [B, Real.volume_pi_Ico]
    norm_num [ENNReal.ofReal_pow]
  have hc_lt : volume (cyclicSet n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvolQ]; exact ENNReal.one_ne_top) (measure_mono hcQ)
  have hA_lt : volume A ≠ ⊤ := by rw [hvolA]; exact ENNReal.ofReal_ne_top
  have hB_lt : volume B ≠ ⊤ := by rw [hvolB]; exact ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono (by rw [hvolQ]; exact ENNReal.one_ne_top) hvol_le
  rw [ENNReal.toReal_add hc_lt (ENNReal.add_ne_top.mpr ⟨hA_lt, hB_lt⟩),
    ENNReal.toReal_add hA_lt hB_lt, hvolQ, hvolA, hvolB, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  change cyclicProb n + ((1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n) ≤ 1 at hreal
  linarith

/-! ### Lemma 4.1: Explicit construction from adjacent pair sums -/

private theorem ite_of_true {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

private theorem ite_of_false {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

private noncomputable def discreteCoordMeasure (s : Finset ℤ) (w : ℤ → ℝ) : Measure ℤ :=
  s.sum (fun k ↦ ENNReal.ofReal (w k) • Measure.dirac k)

private theorem discreteCoordMeasure_apply (s : Finset ℤ) (w : ℤ → ℝ) (A : Set ℤ) :
    discreteCoordMeasure s w A =
      s.sum (fun k ↦ ENNReal.ofReal (w k) * A.indicator 1 k) := by
  simp [discreteCoordMeasure]

private theorem discreteCoordMeasure_singleton (s : Finset ℤ) (w : ℤ → ℝ) {k : ℤ}
    (hk : k ∈ s) :
    discreteCoordMeasure s w {k} = ENNReal.ofReal (w k) := by
  rw [discreteCoordMeasure_apply, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlk)]
  · intro hk'
    exact False.elim (hk' hk)

private theorem discreteCoordMeasure_univ (s : Finset ℤ) {w : ℤ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : s.sum w = 1) :
    discreteCoordMeasure s w univ = 1 := by
  rw [discreteCoordMeasure_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw0 k), hw1, ENNReal.ofReal_one]

private theorem discreteCoordMeasure_compl_supp (s : Finset ℤ) (w : ℤ → ℝ) :
    discreteCoordMeasure s w (s : Set ℤ)ᶜ = 0 := by
  rw [discreteCoordMeasure_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k ∉ ((s : Set ℤ)ᶜ) := by simpa using hk
  rw [Set.indicator_of_notMem hk', mul_zero]

private theorem isCyclicTuple_of_weights {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx01 : ∀ i, x i ∈ Icc (0 : ℝ) 1) (supp : Fin n → Finset ℤ) (w : Fin n → ℤ → ℝ)
    (hw0 : ∀ i k, 0 ≤ w i k)
    (hw1 : ∀ i, (supp i).sum (w i) = 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (supp i) (supp j))
    (hx_eq : ∀ i : Fin n, (supp i).sum (fun k ↦
      (supp (cyclicSucc i)).sum (fun l ↦
        if k < l then w i k * w (cyclicSucc i) l else 0)) = x i) :
    IsCyclicTuple x := by
  let μ : Fin n → Measure ℤ := fun i ↦ discreteCoordMeasure (supp i) (w i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    ⟨discreteCoordMeasure_univ (supp i) (hw0 i) (hw1 i)⟩
  let P : Measure (Fin n → ℤ) := Measure.pi μ
  have hP : IsProbabilityMeasure P := inferInstance
  let U : Fin n → (Fin n → ℤ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hpair : ∀ {i j : Fin n}, i ≠ j → ∀ {k l : ℤ}, k ∈ supp i → l ∈ supp j →
      P {ω | ω i = k ∧ ω j = l} = ENNReal.ofReal (w i k * w j l) := by
    intro i j hij k l hk hl
    let s : Fin n → Set ℤ := fun m ↦ if m = i then {k} else if m = j then {l} else univ
    have hset : {ω : Fin n → ℤ | ω i = k ∧ ω j = l} = Set.univ.pi s := by
      ext ω
      simp only [mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
      constructor
      · rintro ⟨rfl, rfl⟩ m
        split_ifs with hmi hmj
        · subst hmi; simp
        · subst hmj; simp
        · simp
      · intro hm
        exact ⟨by simpa using hm i, by simpa [hij.symm] using hm j⟩
    rw [hset, Measure.pi_pi]
    have hprod_rest : ∏ m ∈ (Finset.univ.erase i).erase j, μ m (s m) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [s, hmi, hmj]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hprod : (∏ m : Fin n, μ m (s m)) = μ i {k} * μ j {l} := by
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ μ m (s m)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ μ m (s m)) hj_mem, hprod_rest,
        mul_one]
      simp [s, hij.symm]
    rw [hprod]
    simp only [μ, discreteCoordMeasure_singleton _ _ hk, discreteCoordMeasure_singleton _ _ hl,
      ENNReal.ofReal_mul (hw0 i k)]
  have hN_null : ∀ m : Fin n, P {ω | ω m ∉ supp m} = 0 := by
    intro m
    let s : Fin n → Set ℤ := fun r ↦ if r = m then ((supp m : Set ℤ))ᶜ else univ
    have hs : {ω : Fin n → ℤ | ω m ∉ supp m} = Set.univ.pi s := by
      ext ω
      simp only [mem_ofPred_eq, mem_pi, mem_univ, forall_true_left, s]
      refine ⟨fun hm r ↦ ?_, fun hr ↦ by simpa [s] using hr m⟩
      split_ifs with hr
      · exact hr ▸ hm
      · exact mem_univ _
    rw [hs, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ m)]
    simp only [s, μ, ↓reduceIte]
    exact discreteCoordMeasure_compl_supp (supp m) (w m)
  have hlt_formula : ∀ {i j : Fin n}, i ≠ j →
      P.real {ω | U i ω < U j ω} =
        (supp i).sum (fun k ↦ (supp j).sum (fun l ↦ if k < l then w i k * w j l else 0)) := by
    intro i j hij
    let P_pairs := (supp i ×ˢ supp j).filter (fun p : ℤ × ℤ ↦ p.1 < p.2)
    let E_good : Set (Fin n → ℤ) := ⋃ p ∈ P_pairs, {ω | ω i = p.1 ∧ ω j = p.2}
    have hsub1 : {ω | U i ω < U j ω} ⊆
        E_good ∪ ({ω | ω i ∉ supp i} ∪ {ω | ω j ∉ supp j}) := by
      intro ω hlt
      by_cases hi : ω i ∈ supp i
      · by_cases hj : ω j ∈ supp j
        · apply Or.inl
          simp only [E_good, mem_iUnion, exists_prop]
          refine ⟨(ω i, ω j), ?_, rfl, rfl⟩
          simp only [P_pairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hi, hj⟩, Int.cast_lt.mp (mem_ofPred_eq.mp hlt)⟩
        · exact Or.inr (Or.inr hj)
      · exact Or.inr (Or.inl hi)
    have hsub2 : E_good ⊆ {ω | U i ω < U j ω} := by
      intro ω hω
      simp only [E_good, mem_iUnion, exists_prop] at hω
      obtain ⟨p, hp, hpi, hpj⟩ := hω
      simp only [P_pairs, Finset.mem_filter] at hp
      simp only [U, mem_ofPred_eq, hpi, hpj, Int.cast_lt]
      exact hp.2
    have hPe : P {ω | U i ω < U j ω} = P E_good := by
      refine le_antisymm ?_ (measure_mono hsub2)
      calc P {ω | U i ω < U j ω}
          ≤ P (E_good ∪ ({ω | ω i ∉ supp i} ∪ {ω | ω j ∉ supp j})) := measure_mono hsub1
        _ ≤ P E_good + (P {ω | ω i ∉ supp i} + P {ω | ω j ∉ supp j}) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
        _ = P E_good := by simp [hN_null i, hN_null j]
    have hdisj_pairs : (P_pairs : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun p : ℤ × ℤ ↦ {ω : Fin n → ℤ | ω i = p.1 ∧ ω j = p.2}) := by
      intro p _ q _ hpq
      change Disjoint _ _
      rw [disjoint_left]
      intro ω ⟨hpi, hpj⟩ ⟨hqi, hqj⟩
      exact hpq (Prod.ext (hpi.symm.trans hqi) (hpj.symm.trans hqj))
    rw [Measure.real, hPe, measure_biUnion_finset hdisj_pairs
      (fun p _ ↦ (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)),
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top P _), ← Finset.sum_product',
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_product] at hp
    split_ifs with hlt
    · rw [hpair hij hp.1 hp.2, ENNReal.toReal_ofReal (mul_nonneg (hw0 i p.1) (hw0 j p.2))]
    · rfl
  refine ⟨hn, hx01, Fin n → ℤ, inferInstance, P, hP, U, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (fun _ ↦ measurable_from_top.aemeasurable)
  · exact fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
  · intro i j hij
    have hsub : {ω | U i ω = U j ω} ⊆ {ω | ω i ∉ supp i} ∪ {ω | ω j ∉ supp j} := by
      intro ω heq
      by_cases hi : ω i ∈ supp i
      · by_cases hj : ω j ∈ supp j
        · have hEq : ω i = ω j := Int.cast_inj.mp (mem_ofPred_eq.mp heq)
          exact absurd (hEq ▸ hj) (Finset.disjoint_left.mp (hdisj i j hij) hi)
        · exact Or.inr hj
      · exact Or.inl hi
    exact measure_mono_null hsub (measure_union_null (hN_null i) (hN_null j))
  · intro i
    exact (hlt_formula (cyclicSucc_ne_self' hn i).symm).trans (hx_eq i)

private def upDownSupport (n : ℕ) (j : Fin n) : Finset ℤ :=
  if j.val = 0 then {0, (n : ℤ) + 1}
  else if j.val = 1 then {-2, 2}
  else if j.val = n - 2 then {-((n : ℤ) - 1), (n : ℤ) - 1, (n : ℤ) + 2}
  else if j.val = n - 1 then {(n : ℤ)}
  else {-((j.val : ℤ) + 1), (j.val : ℤ) + 1}

private theorem upDownSupport_zero {n : ℕ} {j : Fin n} (hj : j.val = 0) :
    upDownSupport n j = {0, (n : ℤ) + 1} := by
  dsimp only [upDownSupport]; rw [ite_of_true hj]

private theorem upDownSupport_one {n : ℕ} {j : Fin n} (hj : j.val = 1) :
    upDownSupport n j = {-2, 2} := by
  dsimp only [upDownSupport]; rw [ite_of_false (by omega), ite_of_true hj]

private theorem upDownSupport_n_sub_two {n : ℕ} (hn : 4 ≤ n) {j : Fin n} (hj : j.val = n - 2) :
    upDownSupport n j = {-((n : ℤ) - 1), (n : ℤ) - 1, (n : ℤ) + 2} := by
  dsimp only [upDownSupport]
  rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_true hj]

private theorem upDownSupport_n_sub_one {n : ℕ} (hn : 4 ≤ n) {j : Fin n} (hj : j.val = n - 1) :
    upDownSupport n j = {(n : ℤ)} := by
  dsimp only [upDownSupport]
  rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega), ite_of_true hj]

private theorem upDownSupport_mid {n : ℕ} {j : Fin n}
    (hj0 : j.val ≠ 0) (hj1 : j.val ≠ 1) (hj2 : j.val ≠ n - 2) (hj3 : j.val ≠ n - 1) :
    upDownSupport n j = {-((j.val : ℤ) + 1), (j.val : ℤ) + 1} := by
  dsimp only [upDownSupport]
  rw [ite_of_false hj0, ite_of_false hj1, ite_of_false hj2, ite_of_false hj3]

private noncomputable def upDownWeight {n : ℕ} (hn : 4 ≤ n) (y : Fin n → ℝ) (q : ℝ)
    (j : Fin n) (k : ℤ) : ℝ :=
  if j.val = 0 then
    if k = 0 then 1 - y ⟨n - 1, by omega⟩
    else if k = (n : ℤ) + 1 then y ⟨n - 1, by omega⟩ else 0
  else if j.val = 1 then
    if k = -2 then 1 - q else if k = 2 then q else 0
  else if j.val = n - 2 then
    if k = -((n : ℤ) - 1) then 1 - y ⟨n - 3, by omega⟩
    else if k = (n : ℤ) - 1 then y ⟨n - 3, by omega⟩ + y ⟨n - 2, by omega⟩ - 1
    else if k = (n : ℤ) + 2 then 1 - y ⟨n - 2, by omega⟩ else 0
  else if j.val = n - 1 then
    if k = (n : ℤ) then 1 else 0
  else
    if k = -((j.val : ℤ) + 1) then 1 - y ⟨j.val - 1, by omega⟩
    else if k = (j.val : ℤ) + 1 then y ⟨j.val - 1, by omega⟩ else 0

private theorem isCyclicTuple_of_adjacent_sums_aux {n : ℕ} (hn : 4 ≤ n) {y : Fin n → ℝ}
    (hy01 : ∀ i, y i ∈ Icc (0 : ℝ) 1)
    (hs1 : 1 ≤ y ⟨n - 3, by omega⟩ + y ⟨n - 2, by omega⟩)
    (hs2 : y ⟨n - 1, by omega⟩ + y ⟨0, by omega⟩ ≤ 1) :
    IsCyclicTuple y := by
  let q : ℝ :=
    if y ⟨n - 1, by omega⟩ = 1 then 0 else y ⟨0, by omega⟩ / (1 - y ⟨n - 1, by omega⟩)
  have hq0 : 0 ≤ q := by
    dsimp [q]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hy01 _).1 (sub_nonneg.mpr (hy01 _).2)
  have hq1 : q ≤ 1 := by
    dsimp [q]; split_ifs with h1
    · norm_num
    · rw [div_le_one (sub_pos.mpr (lt_of_le_of_ne (hy01 _).2 h1))]; linarith
  have hq_mul : q * (1 - y ⟨n - 1, by omega⟩) = y ⟨0, by omega⟩ := by
    dsimp [q]; split_ifs with h1
    · have : y ⟨0, by omega⟩ = 0 := by linarith [(hy01 ⟨0, by omega⟩).1]
      linarith
    · have hne : 1 - y ⟨n - 1, by omega⟩ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      field_simp [hne]
  have hw0 : ∀ j k, 0 ≤ upDownWeight hn y q j k := fun j k ↦ by
    dsimp only [upDownWeight]
    split_ifs <;> linarith [(hy01 ⟨n - 1, by omega⟩).1, (hy01 ⟨n - 1, by omega⟩).2,
      (hy01 ⟨n - 3, by omega⟩).2, (hy01 ⟨n - 2, by omega⟩).2,
      (hy01 ⟨j.val - 1, by omega⟩).1, (hy01 ⟨j.val - 1, by omega⟩).2, hq0, hq1, hs1]
  have hsupp_mem : ∀ (j : Fin n) (k : ℤ), k ∈ upDownSupport n j →
      (j.val = 0 ∧ (k = 0 ∨ k = (n : ℤ) + 1)) ∨
      (j.val = 1 ∧ (k = -2 ∨ k = 2)) ∨
      (j.val = n - 2 ∧ (k = -((n : ℤ) - 1) ∨ k = (n : ℤ) - 1 ∨ k = (n : ℤ) + 2)) ∨
      (j.val = n - 1 ∧ k = (n : ℤ)) ∨
      (2 ≤ j.val ∧ j.val ≤ n - 3 ∧ (k = -((j.val : ℤ) + 1) ∨ k = (j.val : ℤ) + 1)) := by
    intro j k hk
    have hj : j.val < n := j.isLt
    dsimp only [upDownSupport] at hk
    split_ifs at hk <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hk <;> omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (upDownSupport n i) (upDownSupport n j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    rcases hsupp_mem i k hki with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ |
        ⟨hi1, hi2, hi3⟩ <;>
      rcases hsupp_mem j k hkj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ |
        ⟨hj1, hj2, hj3⟩ <;>
      exact hij (Fin.ext (by omega))
  have hw0_a {j : Fin n} (h : j.val = 0) :
      upDownWeight hn y q j 0 = 1 - y ⟨n - 1, by omega⟩ := by
    dsimp only [upDownWeight]; rw [ite_of_true h, ite_of_true rfl]
  have hw0_b {j : Fin n} (h : j.val = 0) :
      upDownWeight hn y q j ((n : ℤ) + 1) = y ⟨n - 1, by omega⟩ := by
    dsimp only [upDownWeight]; rw [ite_of_true h, ite_of_false (by omega), ite_of_true rfl]
  have hw1_a {j : Fin n} (h : j.val = 1) : upDownWeight hn y q j (-2) = 1 - q := by
    dsimp only [upDownWeight]; rw [ite_of_false (by omega), ite_of_true h, ite_of_true rfl]
  have hw1_b {j : Fin n} (h : j.val = 1) : upDownWeight hn y q j 2 = q := by
    dsimp only [upDownWeight]
    rw [ite_of_false (by omega), ite_of_true h, ite_of_false (by omega), ite_of_true rfl]
  have hwn2_a {j : Fin n} (h : j.val = n - 2) :
      upDownWeight hn y q j (-((n : ℤ) - 1)) = 1 - y ⟨n - 3, by omega⟩ := by
    dsimp only [upDownWeight]
    rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_true h, ite_of_true rfl]
  have hwn2_b {j : Fin n} (h : j.val = n - 2) :
      upDownWeight hn y q j ((n : ℤ) - 1) = y ⟨n - 3, by omega⟩ + y ⟨n - 2, by omega⟩ - 1 := by
    dsimp only [upDownWeight]; rw [ite_of_false (by omega), ite_of_false (by omega),
      ite_of_true h, ite_of_false (by omega), ite_of_true rfl]
  have hwn2_c {j : Fin n} (h : j.val = n - 2) :
      upDownWeight hn y q j ((n : ℤ) + 2) = 1 - y ⟨n - 2, by omega⟩ := by
    dsimp only [upDownWeight]; rw [ite_of_false (by omega), ite_of_false (by omega),
      ite_of_true h, ite_of_false (by omega), ite_of_false (by omega), ite_of_true rfl]
  have hwn1 {j : Fin n} (h : j.val = n - 1) : upDownWeight hn y q j (n : ℤ) = 1 := by
    dsimp only [upDownWeight]; rw [ite_of_false (by omega), ite_of_false (by omega),
      ite_of_false (by omega), ite_of_true h, ite_of_true rfl]
  have hwm_a {j : Fin n} (h0 : j.val ≠ 0) (h1 : j.val ≠ 1) (h2 : j.val ≠ n - 2)
      (h3 : j.val ≠ n - 1) :
      upDownWeight hn y q j (-((j.val : ℤ) + 1)) = 1 - y ⟨j.val - 1, by omega⟩ := by
    dsimp only [upDownWeight]
    rw [ite_of_false h0, ite_of_false h1, ite_of_false h2, ite_of_false h3, ite_of_true rfl]
  have hwm_b {j : Fin n} (h0 : j.val ≠ 0) (h1 : j.val ≠ 1) (h2 : j.val ≠ n - 2)
      (h3 : j.val ≠ n - 1) :
      upDownWeight hn y q j ((j.val : ℤ) + 1) = y ⟨j.val - 1, by omega⟩ := by
    dsimp only [upDownWeight]; rw [ite_of_false h0, ite_of_false h1, ite_of_false h2,
      ite_of_false h3, ite_of_false (by omega), ite_of_true rfl]
  have hw1 : ∀ j : Fin n, (upDownSupport n j).sum (upDownWeight hn y q j) = 1 := fun j ↦ by
    have hj : j.val < n := j.isLt
    by_cases h0 : j.val = 0
    · rw [upDownSupport_zero h0, Finset.sum_pair (by omega), hw0_a h0, hw0_b h0]; ring
    · by_cases h1 : j.val = 1
      · rw [upDownSupport_one h1, Finset.sum_pair (by omega), hw1_a h1, hw1_b h1]; ring
      · by_cases h2 : j.val = n - 2
        · rw [upDownSupport_n_sub_two hn h2,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_pair (by omega), hwn2_a h2, hwn2_b h2, hwn2_c h2]; ring
        · by_cases h3 : j.val = n - 1
          · rw [upDownSupport_n_sub_one hn h3, Finset.sum_singleton, hwn1 h3]
          · rw [upDownSupport_mid h0 h1 h2 h3, Finset.sum_pair (by omega),
              hwm_a h0 h1 h2 h3, hwm_b h0 h1 h2 h3]; ring
  have hx_eq : ∀ j : Fin n, (upDownSupport n j).sum (fun k ↦
      (upDownSupport n (cyclicSucc j)).sum (fun l ↦
        if k < l then upDownWeight hn y q j k * upDownWeight hn y q (cyclicSucc j) l else 0)) =
      y j := fun j ↦ by
    have hj : j.val < n := j.isLt
    by_cases h0 : j.val = 0
    · have hsucc : (cyclicSucc j).val = 1 := by rw [val_cyclicSucc_lt (by omega), h0]
      rw [upDownSupport_zero h0, upDownSupport_one hsucc, Finset.sum_pair (by omega),
        Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
      simp only [show ¬((0 : ℤ) < -2) by omega, show (0 : ℤ) < 2 by omega,
        show ¬((n : ℤ) + 1 < -2) by omega, show ¬((n : ℤ) + 1 < 2) by omega, ↓reduceIte,
        zero_add, add_zero]
      rw [hw0_a h0, hw1_b hsucc, mul_comm, hq_mul,
        show (⟨0, by omega⟩ : Fin n) = j from Fin.ext h0.symm]
    · by_cases h1 : j.val = 1
      · have hsucc : (cyclicSucc j).val = 2 := by rw [val_cyclicSucc_lt (by omega), h1]
        rw [upDownSupport_one h1, Finset.sum_pair (by omega)]
        by_cases hn4 : n = 4
        · subst hn4
          have hs4 : (cyclicSucc j).val = 4 - 2 := by omega
          rw [upDownSupport_n_sub_two (by decide) hs4,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_pair (by omega),
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_pair (by omega)]
          rw [hw1_a h1, hw1_b h1, hwn2_a hs4, hwn2_b hs4, hwn2_c hs4]
          norm_num; rw [show (1 : Fin 4) = j from Fin.ext (by simp [h1])]; ring
        · have hn5 : 5 ≤ n := by omega
          rw [upDownSupport_mid (by omega) (by omega) (by omega) (by omega),
            Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
          simp only [show ¬((-2 : ℤ) < -(((cyclicSucc j).val : ℤ) + 1)) by omega,
            show (-2 : ℤ) < ((cyclicSucc j).val : ℤ) + 1 by omega,
            show ¬((2 : ℤ) < -(((cyclicSucc j).val : ℤ) + 1)) by omega,
            show (2 : ℤ) < ((cyclicSucc j).val : ℤ) + 1 by omega, ↓reduceIte, zero_add]
          rw [hw1_a h1, hw1_b h1,
            hwm_b (j := cyclicSucc j) (by omega) (by omega) (by omega) (by omega),
            show (⟨(cyclicSucc j).val - 1, by omega⟩ : Fin n) = j from
              Fin.ext (by dsimp only; omega)]
          ring
      · by_cases h2 : j.val = n - 2
        · have hsucc : (cyclicSucc j).val = n - 1 := by rw [val_cyclicSucc_lt (by omega), h2]; omega
          rw [upDownSupport_n_sub_two hn h2, upDownSupport_n_sub_one hn hsucc,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.sum_pair (by omega), Finset.sum_singleton, Finset.sum_singleton,
            Finset.sum_singleton]
          simp only [show -((n : ℤ) - 1) < (n : ℤ) by omega, show (n : ℤ) - 1 < (n : ℤ) by omega,
            show ¬((n : ℤ) + 2 < (n : ℤ)) by omega, ↓reduceIte,
            hwn2_a h2, hwn2_b h2, hwn1 hsucc, add_zero,
            show (⟨n - 2, by omega⟩ : Fin n) = j from Fin.ext h2.symm]
          ring
        · by_cases h3 : j.val = n - 1
          · have hsucc : (cyclicSucc j).val = 0 := val_cyclicSucc_last (by omega)
            rw [upDownSupport_n_sub_one hn h3, upDownSupport_zero hsucc,
              Finset.sum_singleton, Finset.sum_pair (by omega)]
            simp only [show ¬((n : ℤ) < 0) by omega, show (n : ℤ) < (n : ℤ) + 1 by omega,
              ↓reduceIte, hwn1 h3, hw0_b hsucc, zero_add,
              show (⟨n - 1, by omega⟩ : Fin n) = j from Fin.ext h3.symm]
            ring
          · have hn5 : 5 ≤ n := by omega
            have hsucc : (cyclicSucc j).val = j.val + 1 := val_cyclicSucc_lt (by omega)
            rw [upDownSupport_mid h0 h1 h2 h3, Finset.sum_pair (by omega)]
            by_cases hj3 : j.val = n - 3
            · have hs2 : (cyclicSucc j).val = n - 2 := by omega
              rw [upDownSupport_n_sub_two hn hs2,
                Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                Finset.sum_pair (by omega),
                Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                Finset.sum_pair (by omega)]
              simp only [show ¬(-((j.val : ℤ) + 1) < -((n : ℤ) - 1)) by omega,
                show -((j.val : ℤ) + 1) < (n : ℤ) - 1 by omega,
                show -((j.val : ℤ) + 1) < (n : ℤ) + 2 by omega,
                show ¬((j.val : ℤ) + 1 < -((n : ℤ) - 1)) by omega,
                show (j.val : ℤ) + 1 < (n : ℤ) - 1 by omega,
                show (j.val : ℤ) + 1 < (n : ℤ) + 2 by omega, ↓reduceIte,
                hwm_a h0 h1 h2 h3, hwm_b h0 h1 h2 h3, hwn2_b hs2, hwn2_c hs2, zero_add,
                show (⟨n - 3, by omega⟩ : Fin n) = j from Fin.ext hj3.symm]
              ring
            · rw [upDownSupport_mid (by omega) (by omega) (by omega) (by omega),
                Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
              simp only [show ¬(-((j.val : ℤ) + 1) < -(((cyclicSucc j).val : ℤ) + 1)) by omega,
                show -((j.val : ℤ) + 1) < ((cyclicSucc j).val : ℤ) + 1 by omega,
                show ¬((j.val : ℤ) + 1 < -(((cyclicSucc j).val : ℤ) + 1)) by omega,
                show (j.val : ℤ) + 1 < ((cyclicSucc j).val : ℤ) + 1 by omega, ↓reduceIte, zero_add]
              rw [hwm_a h0 h1 h2 h3, hwm_b h0 h1 h2 h3,
                hwm_b (j := cyclicSucc j) (by omega) (by omega) (by omega) (by omega),
                show (⟨(cyclicSucc j).val - 1, by omega⟩ : Fin n) = j from
                  Fin.ext (by dsimp only; omega)]
              ring
  exact isCyclicTuple_of_weights (by omega) hy01 (upDownSupport n) (upDownWeight hn y q)
    hw0 hw1 hdisj hx_eq

/-- Any $n$-tuple $x \in [0, 1]^n$ ($n \ge 3$) having some index $i$ with $x_i + x_{i+1} \ge 1$ and
$x_{i+2} + x_{i+3} \le 1$ is cyclic. -/
theorem isCyclicTuple_of_adjacent_sums {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∃ i : Fin n, 1 ≤ x i + x (cyclicSucc i) ∧
      x (cyclicSucc (cyclicSucc i)) + x (cyclicSucc (cyclicSucc (cyclicSucc i))) ≤ 1) :
    IsCyclicTuple x := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i₀, hi1, hi2⟩ := hi
  by_cases hn3 : n = 3
  · subst hn3
    let y : Fin 3 → ℝ := fun j ↦ x (i₀ + j)
    have hy01 : ∀ j : Fin 3, y j ∈ Icc (0 : ℝ) 1 := fun j ↦ hx01 (i₀ + j)
    have hsucc1 : cyclicSucc i₀ = i₀ + 1 := cyclicSucc_eq_add_one i₀
    have hsucc2 : cyclicSucc (cyclicSucc i₀) = i₀ + 2 := by
      rw [cyclicSucc_eq_add_one, cyclicSucc_eq_add_one, add_assoc,
        show (1 + 1 : Fin 3) = 2 from rfl]
    have hsucc3 : cyclicSucc (cyclicSucc (cyclicSucc i₀)) = i₀ + 0 := by
      rw [hsucc2, cyclicSucc_eq_add_one, add_assoc, show (2 + 1 : Fin 3) = 0 from rfl]
    have hy01_sum : 1 ≤ y 0 + y 1 := by simpa [y, hsucc1] using hi1
    have hy20_sum : y 2 + y 0 ≤ 1 := by rw [hsucc3, hsucc2] at hi2; simpa [y] using hi2
    have htri : IsCyclicTriple (y 0) (y 1) (y 2) := by
      rw [isCyclicTriple_iff_trybula (hy01 0) (hy01 1) (hy01 2)]
      refine ⟨min_le_of_right_le (min_le_of_right_le ?_), min_le_of_left_le ?_⟩
      · change y 2 + y 0 * y 1 ≤ 1; nlinarith [(hy01 0).1, (hy01 1).2, hy20_sum]
      · change 1 - y 0 + (1 - y 1) * (1 - y 2) ≤ 1
        nlinarith [(hy01 1).2, (hy01 2).1, (hy01 2).2, hy01_sum]
    have hy_cyc : IsCyclicTuple y := by
      have heq : ![y 0, y 1, y 2] = y := by ext j; fin_cases j <;> rfl
      simpa [heq] using htri
    have hx_cyc := hy_cyc.cyclicShift (-i₀)
    have heq : (fun j : Fin 3 ↦ y (j + (-i₀))) = x := by ext j; simp [y]
    rwa [heq] at hx_cyc
  · have hn4 : 4 ≤ n := by omega
    let anchor : Fin n := ⟨n - 3, by omega⟩
    let k : Fin n := i₀ - anchor
    let y : Fin n → ℝ := fun j ↦ x (j + k)
    have ha0 : anchor + k = i₀ := add_sub_cancel anchor i₀
    have ha1 : (⟨n - 2, by omega⟩ : Fin n) = cyclicSucc anchor := by
      ext; rw [val_cyclicSucc_lt (by dsimp only [anchor]; omega)]; dsimp only [anchor]; omega
    have ha2 : (⟨n - 1, by omega⟩ : Fin n) = cyclicSucc (cyclicSucc anchor) := by
      ext; rw [← ha1, val_cyclicSucc_lt (by dsimp only; omega)]; dsimp only; omega
    have ha3 : (⟨0, by omega⟩ : Fin n) = cyclicSucc (cyclicSucc (cyclicSucc anchor)) := by
      ext; rw [← ha2, val_cyclicSucc_last (by dsimp only; omega)]
    have hs1 : 1 ≤ y ⟨n - 3, by omega⟩ + y ⟨n - 2, by omega⟩ := by
      change 1 ≤ x (anchor + k) + x (⟨n - 2, by omega⟩ + k)
      rw [ha1, ← cyclicSucc_add_right, ha0]; exact hi1
    have hs2 : y ⟨n - 1, by omega⟩ + y ⟨0, by omega⟩ ≤ 1 := by
      change x (⟨n - 1, by omega⟩ + k) + x (⟨0, by omega⟩ + k) ≤ 1
      rw [ha2, ha3, ← cyclicSucc_add_right, ← cyclicSucc_add_right, ← cyclicSucc_add_right,
        ← cyclicSucc_add_right, ← cyclicSucc_add_right, ha0]; exact hi2
    have hy_cyc := isCyclicTuple_of_adjacent_sums_aux hn4 (fun j ↦ hx01 (j + k)) hs1 hs2
    have hx_cyc := hy_cyc.cyclicShift (-k)
    have heq : (fun j : Fin n ↦ y (j + (-k))) = x := by ext j; simp [y]
    rwa [heq] at hx_cyc

/-! ### Lemma 4.2: Complement of subcritical and supercritical sum regions -/

/-- Any $n$-tuple $x \in [0, 1]^n$ ($n \ge 3$) belonging to neither `subcriticalSumSet n` nor
`supercriticalSumSet n` is cyclic. -/
theorem isCyclicTuple_of_not_subcritical_not_supercritical {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → ℝ} (hx01 : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (h1 : x ∉ subcriticalSumSet n) (h2 : x ∉ supercriticalSumSet n) :
    IsCyclicTuple x := by
  have : NeZero n := ⟨by omega⟩
  let s : Fin n → ℝ := fun i ↦ x i + x (cyclicSucc i)
  have hge : ∃ a : Fin n, 1 ≤ s a := by by_contra hnot; push Not at hnot; exact h1 ⟨hx01, hnot⟩
  have hle : ∃ b : Fin n, s b ≤ 1 := by by_contra hnot; push Not at hnot; exact h2 ⟨hx01, hnot⟩
  obtain ⟨a, ha⟩ := hge
  obtain ⟨b, hb⟩ := hle
  suffices hpair : ∃ i : Fin n, 1 ≤ s i ∧ s (cyclicSucc (cyclicSucc i)) ≤ 1 from
    isCyclicTuple_of_adjacent_sums hn hx01 hpair
  by_contra hno
  push Not at hno
  have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)])
  have hstep : ∀ i : Fin n, 1 ≤ s i → 1 < s (i + 2) := fun i hi ↦ by
    have hlt := hno i hi
    rwa [cyclicSucc_eq_add_one, cyclicSucc_eq_add_one, add_assoc, h11] at hlt
  let shift (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt _ (by omega)⟩
  have hshift_add : ∀ a b : ℕ, shift (a + b) = shift a + shift b := fun a b ↦
    Fin.ext (by simp [shift, Fin.val_add, Nat.add_mod])
  have hshift_2 : shift 2 = 2 := Fin.ext (by
    simp [shift, Nat.mod_eq_of_lt (by omega : 2 < n)])
  have hiter : ∀ (k : ℕ) (i : Fin n), 1 ≤ s i → 1 ≤ k → 1 < s (i + shift (2 * k)) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k ih =>
      intro i hi _
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa [hshift_2] using hstep i hi
      · have hnext := hstep (i + shift (2 * k)) (ih i hi (Nat.pos_of_ne_zero hk0)).le
        have hidx : i + shift (2 * (k + 1)) = i + shift (2 * k) + 2 := by
          rw [Nat.mul_add, Nat.mul_one, hshift_add, hshift_2, add_assoc]
        rwa [hidx]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hpar_step : ∀ (i j : Fin n), i.val % 2 = j.val % 2 → 1 ≤ s i → 1 < s j := by
      intro i j hij hi
      have hdiff_even : (j - i).val % 2 = 0 := by
        rcases le_or_gt i.val j.val with hle' | hlt'
        · rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hle')]; omega
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt')]; omega
      have hj_eq : i + shift (2 * ((j - i).val / 2 + m)) = j := by
        have hmod : (2 * ((j - i).val / 2 + m)) % n = (j - i).val := by
          rw [show 2 * ((j - i).val / 2 + m) = (j - i).val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (j - i).isLt]
        have hcast : shift (2 * ((j - i).val / 2 + m)) = j - i :=
          Fin.ext (by dsimp only [shift]; exact hmod)
        rw [hcast, add_sub_cancel]
      rw [← hj_eq]; exact hiter ((j - i).val / 2 + m) i hi (by omega)
    let E : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ Even i.val)
    let O : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ¬ Even i.val)
    have hsucc_par : ∀ i : Fin n, Even (cyclicSucc i).val ↔ ¬ Even i.val := fun i ↦ by
      by_cases hi1 : i.val + 1 < n
      · rw [val_cyclicSucc_lt hi1, Nat.even_add_one]
      · rw [val_cyclicSucc_last (by omega)]; simp only [Even.zero, true_iff, Nat.even_iff]; omega
    have hbij_sum : ∀ {A B : Finset (Fin n)}, (∀ i, i ∈ A ↔ cyclicSucc i ∈ B) →
        ∀ f : Fin n → ℝ, ∑ i ∈ A, f (cyclicSucc i) = ∑ i ∈ B, f i := fun hAB f ↦
      Finset.sum_bij (fun i _ ↦ cyclicSucc i) (fun i hi ↦ (hAB i).mp hi)
        (fun _ _ _ _ h ↦ by
          rw [cyclicSucc_eq_add_one, cyclicSucc_eq_add_one] at h; exact add_right_cancel h)
        (fun j _ ↦ ⟨j - 1, (hAB (j - 1)).mpr (by rwa [cyclicSucc_eq_add_one, sub_add_cancel]),
          by rw [cyclicSucc_eq_add_one, sub_add_cancel]⟩)
        (fun _ _ ↦ rfl)
    have hEO_mem : ∀ i : Fin n, i ∈ E ↔ cyclicSucc i ∈ O := fun i ↦ by
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and, hsucc_par, not_not]
    have hOE_mem : ∀ i : Fin n, i ∈ O ↔ cyclicSucc i ∈ E := fun i ↦ by
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and, hsucc_par]
    have hsumE : ∑ i ∈ E, s i = ∑ i : Fin n, x i := by
      rw [Finset.sum_add_distrib, hbij_sum hEO_mem x]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ Even i.val) x
    have hsumO : ∑ i ∈ O, s i = ∑ i : Fin n, x i := by
      rw [Finset.sum_add_distrib, hbij_sum hOE_mem x, add_comm]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ Even i.val) x
    have hcardEO : (E.card : ℝ) = O.card := by simpa using hbij_sum hEO_mem (fun _ ↦ (1 : ℝ))
    have hE_ne : E.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Even.zero⟩⟩
    have hO_ne : O.Nonempty := ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hcontra : ∀ {S₁ S₂ : Finset (Fin n)}, S₁.Nonempty → (S₁.card : ℝ) = S₂.card →
        (∀ j ∈ S₁, 1 < s j) → (∀ j ∈ S₂, s j ≤ 1) →
        ∑ j ∈ S₁, s j = ∑ i : Fin n, x i → ∑ j ∈ S₂, s j = ∑ i : Fin n, x i → False := by
      intro S₁ S₂ hne hcard hgt hle' hs1 hs2
      have h1' : (S₁.card : ℝ) < ∑ j ∈ S₁, s j := by
        simpa using Finset.sum_lt_sum_of_nonempty (f := fun _ ↦ (1 : ℝ)) (g := s) hne hgt
      have h2' : ∑ j ∈ S₂, s j ≤ (S₂.card : ℝ) := by simpa using Finset.sum_le_sum hle'
      linarith
    by_cases hpar_ab : a.val % 2 = b.val % 2
    · exact absurd (hpar_step a b hpar_ab ha) (not_lt.mpr hb)
    · have hlt_of_par : ∀ j : Fin n, j.val % 2 = a.val % 2 → 1 < s j := fun j hj ↦
        hpar_step a j hj.symm ha
      have hle_of_par : ∀ j : Fin n, j.val % 2 ≠ a.val % 2 → s j ≤ 1 := fun j hj ↦ by
        by_contra hn'; push Not at hn'
        exact absurd (hpar_step j b (by omega) hn'.le) (not_lt.mpr hb)
      by_cases haE : Even a.val
      · exact hcontra hE_ne hcardEO
          (fun j hj ↦ hlt_of_par j
            (by have := (Finset.mem_filter.mp hj).2; simp only [Nat.even_iff] at haE this; omega))
          (fun j hj ↦ hle_of_par j
            (by have := (Finset.mem_filter.mp hj).2; simp only [Nat.even_iff] at haE this; omega))
          hsumE hsumO
      · exact hcontra hO_ne hcardEO.symm
          (fun j hj ↦ hlt_of_par j
            (by have := (Finset.mem_filter.mp hj).2; simp only [Nat.even_iff] at haE this; omega))
          (fun j hj ↦ hle_of_par j
            (by have := (Finset.mem_filter.mp hj).2; simp only [Nat.even_iff] at haE this; omega))
          hsumO hsumE
  · let k : ℕ := (b - a).val * (m + 1) + n
    have hidx : a + shift (2 * k) = b := by
      have hmod : (2 * k) % n = (b - a).val := by
        have h1 : 2 * k = (b - a).val + n * ((b - a).val + 2) := by dsimp [k]; nlinarith [hm]
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (b - a).isLt]
      have hcast : shift (2 * k) = b - a := Fin.ext (by dsimp only [shift]; exact hmod)
      rw [hcast, add_sub_cancel]
    have hlt := hiter k a ha (by omega)
    rw [hidx] at hlt; linarith

/-! ### Lemma 4.3: Symmetries and volume bounds for `subcriticalSumSet` -/

/-- `subcriticalSumSet n` is Borel measurable. -/
theorem measurableSet_subcriticalSumSet {n : ℕ} : MeasurableSet (subcriticalSumSet n) := by
  have heq : subcriticalSumSet n = (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) ∩
      ⋂ i : Fin n, {x : Fin n → ℝ | x i + x (cyclicSucc i) < 1} := by
    ext x
    simp only [mem_subcriticalSumSet_iff, mem_ofPred_eq, mem_inter_iff, mem_pi, mem_univ,
      forall_true_left, mem_iInter]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_lt ((measurable_pi_apply i).add (measurable_pi_apply (cyclicSucc i)))
        measurable_const)

/-- `supercriticalSumSet n` is Borel measurable. -/
theorem measurableSet_supercriticalSumSet {n : ℕ} : MeasurableSet (supercriticalSumSet n) := by
  have heq : supercriticalSumSet n = (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) ∩
      ⋂ i : Fin n, {x : Fin n → ℝ | 1 < x i + x (cyclicSucc i)} := by
    ext x
    simp only [mem_supercriticalSumSet_iff, mem_ofPred_eq, mem_inter_iff, mem_pi, mem_univ,
      forall_true_left, mem_iInter]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const
        ((measurable_pi_apply i).add (measurable_pi_apply (cyclicSucc i))))

/-- `subcriticalMinSumSet n` is Borel measurable. -/
theorem measurableSet_subcriticalMinSumSet {n : ℕ} [NeZero n] :
    MeasurableSet (subcriticalMinSumSet n) := by
  have heq : subcriticalMinSumSet n =
      subcriticalSumSet n ∩ ⋂ i : Fin n, {x : Fin n → ℝ | x 0 ≤ x i} := by
    ext x; simp [mem_subcriticalMinSumSet_iff]
  rw [heq]
  exact measurableSet_subcriticalSumSet.inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply i))

/-- Symmetry $\mathrm{vol}(D_n^{(I)}) = \mathrm{vol}(D_n^{(II)})$ between the subcritical and
supercritical adjacent-sum regions. -/
theorem volume_real_subcriticalSumSet_eq_supercriticalSumSet {n : ℕ} :
    volume.real (subcriticalSumSet n) = volume.real (supercriticalSumSet n) := by
  let complMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ 1 - x i
  have hmp : MeasurePreserving complMap volume volume :=
    volume_preserving_pi (α' := fun _ ↦ ℝ) (β' := fun _ ↦ ℝ)
      (fun _ ↦ volume_preserving_one_sub)
  have hpre : complMap ⁻¹' supercriticalSumSet n = subcriticalSumSet n := by
    ext x
    simp only [mem_preimage, mem_supercriticalSumSet_iff, mem_subcriticalSumSet_iff, complMap,
      mem_Icc]
    constructor
    · rintro ⟨h01, hlt⟩
      exact ⟨fun i ↦ ⟨by linarith [(h01 i).2], by linarith [(h01 i).1]⟩,
        fun i ↦ by linarith [hlt i]⟩
    · rintro ⟨h01, hlt⟩
      exact ⟨fun i ↦ ⟨by linarith [(h01 i).2], by linarith [(h01 i).1]⟩,
        fun i ↦ by linarith [hlt i]⟩
  have hvol : volume (subcriticalSumSet n) = volume (supercriticalSumSet n) := by
    rw [← hpre]
    exact hmp.measure_preimage measurableSet_supercriticalSumSet.nullMeasurableSet
  simp only [Measure.real, hvol]

/-- Cyclic slice decomposition $\mathrm{vol}(D_n^{(I)}) = n \cdot \mathrm{vol}(D_n^*)$. -/
theorem volume_real_subcriticalSumSet_eq_mul_min {n : ℕ} [NeZero n] :
    volume.real (subcriticalSumSet n) = (n : ℝ) * volume.real (subcriticalMinSumSet n) := by
  let slice : Fin n → Set (Fin n → ℝ) := fun k ↦
    {x | x ∈ subcriticalSumSet n ∧ ∀ i : Fin n, x k ≤ x i}
  have hslice_meas : ∀ k : Fin n, MeasurableSet (slice k) := fun k ↦ by
    have heq : slice k = subcriticalSumSet n ∩ ⋂ i : Fin n, {x : Fin n → ℝ | x k ≤ x i} := by
      ext x; simp [slice]
    rw [heq]
    exact measurableSet_subcriticalSumSet.inter
      (MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_pi_apply k) (measurable_pi_apply i))
  have hslice_vol : ∀ k : Fin n, volume (slice k) = volume (subcriticalMinSumSet n) := by
    intro k
    let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Equiv.addRight k)).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) (Equiv.addRight k)).symm
    have hpre : e ⁻¹' subcriticalMinSumSet n = slice k := by
      ext x
      have he_apply : ∀ i : Fin n, e x i = x (i + k) := fun i ↦ rfl
      simp only [mem_preimage, mem_subcriticalMinSumSet_iff, mem_subcriticalSumSet_iff, slice,
        mem_ofPred_eq, he_apply, zero_add]
      constructor
      · rintro ⟨⟨h01, hlt⟩, hmin⟩
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · simpa using h01 (i - k)
        · have h1 := hlt (i - k)
          rwa [← cyclicSucc_add_right, sub_add_cancel] at h1
        · simpa using hmin (i - k)
      · rintro ⟨⟨h01, hlt⟩, hmin⟩
        refine ⟨⟨fun i ↦ h01 (i + k), fun i ↦ ?_⟩, fun i ↦ hmin (i + k)⟩
        rw [← cyclicSucc_add_right]
        exact hlt (i + k)
    rw [← hpre]
    exact hmp.measure_preimage measurableSet_subcriticalMinSumSet.nullMeasurableSet
  have hunion : subcriticalSumSet n = ⋃ k : Fin n, slice k := by
    ext x
    simp only [mem_iUnion, slice, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk, _⟩ ↦ hk⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ x ⟨0, Finset.mem_univ _⟩
    exact ⟨k, hx, fun i ↦ hk i (Finset.mem_univ i)⟩
  have hinter_null : ∀ j k : Fin n, j ≠ k → volume (slice j ∩ slice k) = 0 := by
    intro j k hjk
    refine measure_mono_null (fun x ⟨hj, hk⟩ ↦ ?_) (volume_eq_coord_zero hjk)
    exact le_antisymm (hj.2 k) (hk.2 j)
  have hsum_finset : ∀ s : Finset (Fin n),
      volume (⋃ k ∈ s, slice k) = ∑ k ∈ s, volume (slice k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      have hsm : MeasurableSet (⋃ k ∈ s, slice k) :=
        MeasurableSet.biUnion s.countable_toSet fun k _ ↦ hslice_meas k
      have hinter : volume (slice a ∩ ⋃ k ∈ s, slice k) = 0 := by
        rw [inter_iUnion₂]
        simp only [measure_iUnion_null_iff]
        intro k hk
        exact hinter_null a k (fun heq ↦ has (heq ▸ hk))
      have hadd := measure_union_add_inter (μ := volume) (slice a) hsm
      rw [hinter, add_zero] at hadd
      rw [hadd, ih]
  have htot : volume (subcriticalSumSet n) = (n : ENNReal) * volume (subcriticalMinSumSet n) := by
    have huniv := hsum_finset Finset.univ
    simp only [Finset.mem_univ, iUnion_true] at huniv
    rw [← hunion] at huniv
    simp only [hslice_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at huniv
    exact huniv
  simp only [Measure.real, htot, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Lower bound $p_n \ge 1 - 2n\,\mathrm{vol}(D_n^*)$ on the cyclic probability for $n \ge 3$. -/
theorem cyclicProb_ge_one_sub_two_mul_min {n : ℕ} (hn : 3 ≤ n) :
    1 - 2 * (n : ℝ) * volume.real (@subcriticalMinSumSet n ⟨by omega⟩) ≤ cyclicProb n := by
  let _ : NeZero n := ⟨by omega⟩
  let Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) 1
  have hsub : Q ⊆ cyclicSet n ∪ (subcriticalSumSet n ∪ supercriticalSumSet n) := by
    intro x hx
    by_cases h1 : x ∈ subcriticalSumSet n
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : x ∈ supercriticalSumSet n
      · exact Or.inr (Or.inr h2)
      · exact Or.inl (isCyclicTuple_of_not_subcritical_not_supercritical hn
          (fun i ↦ hx i (mem_univ i)) h1 h2)
  have hvol_le : volume Q ≤ volume (cyclicSet n) +
      (volume (subcriticalSumSet n) + volume (supercriticalSumSet n)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_union_le _ _) _))
  have hvolQ : volume Q = 1 := by
    simp only [Q, volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one]
  have hQ_fin : ∀ S : Set (Fin n → ℝ), S ⊆ Q → volume S ≠ ⊤ := fun S hS ↦
    ne_top_of_le_ne_top (by rw [hvolQ]; exact ENNReal.one_ne_top) (measure_mono hS)
  have hc_lt : volume (cyclicSet n) ≠ ⊤ := hQ_fin _ fun x hx i _ ↦ hx.mem_Icc i
  have h1_lt : volume (subcriticalSumSet n) ≠ ⊤ := hQ_fin _ fun x hx i _ ↦ hx.1 i
  have h2_lt : volume (supercriticalSumSet n) ≠ ⊤ := hQ_fin _ fun x hx i _ ↦ hx.1 i
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hc_lt, ENNReal.add_ne_top.mpr ⟨h1_lt, h2_lt⟩⟩) hvol_le
  rw [hvolQ, ENNReal.toReal_one,
    ENNReal.toReal_add hc_lt (ENNReal.add_ne_top.mpr ⟨h1_lt, h2_lt⟩),
    ENNReal.toReal_add h1_lt h2_lt] at hreal
  change 1 ≤ cyclicProb n +
    (volume.real (subcriticalSumSet n) + volume.real (supercriticalSumSet n)) at hreal
  rw [← volume_real_subcriticalSumSet_eq_supercriticalSumSet,
    volume_real_subcriticalSumSet_eq_mul_min] at hreal
  linarith

/-! ### Lemma 4.4: Exact volume of `subcriticalMinSumSet` -/

private def subcritRescaledSet (m : ℕ) : Set (Fin m → ℝ) :=
  {y | (∀ j : Fin m, 0 ≤ y j) ∧
    (∀ j : Fin m, j.val = 0 → y j < 1) ∧
    (∀ j : Fin m, ∀ hj : j.val + 1 < m, y ⟨j.val + 1, hj⟩ < 1 - y j)}

private theorem measurableSet_subcritRescaledSet (m : ℕ) :
    MeasurableSet (subcritRescaledSet m) := by
  have heq : subcritRescaledSet m =
      (⋂ j : Fin m, {y : Fin m → ℝ | 0 ≤ y j}) ∩
      (⋂ j : Fin m, ⋂ (_ : j.val = 0), {y : Fin m → ℝ | y j < 1}) ∩
      (⋂ j : Fin m, ⋂ (hj : j.val + 1 < m),
        {y : Fin m → ℝ | y ⟨j.val + 1, hj⟩ < 1 - y j}) := by
    ext y
    simp only [subcritRescaledSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [heq]
  exact ((MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) measurable_const)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
      measurableSet_lt (measurable_pi_apply (⟨j.val + 1, hj⟩ : Fin m))
        (measurable_const.sub (measurable_pi_apply j)))

private theorem subcritRescaledSet_mem_Ico {m : ℕ} {y : Fin m → ℝ}
    (hy : y ∈ subcritRescaledSet m) (j : Fin m) : y j ∈ Ico (0 : ℝ) 1 := by
  refine ⟨hy.1 j, ?_⟩
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · exact hy.2.1 j hj0
  · have hprev := hy.2.2 ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
    have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    rw [heq] at hprev
    linarith [hy.1 ⟨j.val - 1, by omega⟩]

private def strictAltSet (m : ℕ) : Set (Fin m → ℝ) :=
  {u | (∀ j : Fin m, u j ∈ Ioo (0 : ℝ) 1) ∧
    ∀ (j : ℕ) (hj : j + 1 < m),
      if Even j then u ⟨j, by omega⟩ < u ⟨j + 1, hj⟩
      else u ⟨j + 1, hj⟩ < u ⟨j, by omega⟩}

private def permChamber (m : ℕ) (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {u | (∀ j : Fin m, u j ∈ Ioo (0 : ℝ) 1) ∧ ∀ j k : Fin m, σ j < σ k → u j < u k}

private theorem measurableSet_permChamber (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MeasurableSet (permChamber m σ) := by
  have heq : permChamber m σ = (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) ∩
      ⋂ j : Fin m, ⋂ k : Fin m, ⋂ (_ : σ j < σ k), {u : Fin m → ℝ | u j < u k} := by
    ext u; simp [permChamber]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k))

private theorem injective_of_mem_permChamber {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {u : Fin m → ℝ} (hu : u ∈ permChamber m σ) : Function.Injective u := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne (σ.injective.ne hne) with hlt | hgt
  · exact absurd hjk (ne_of_lt (hu.2 j k hlt))
  · exact absurd hjk.symm (ne_of_lt (hu.2 k j hgt))

private theorem permChamber_pairwiseDisjoint (m : ℕ) :
    (Set.univ : Set (Equiv.Perm (Fin m))).PairwiseDisjoint (permChamber m) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, disjoint_left]
  intro u hu1 hu2
  have hinj := injective_of_mem_permChamber hu1
  have h1 : σ₁ = Equiv.Perm.standardize u hinj :=
    Equiv.Perm.standardize_eq_of_isOrderIsomorphic hinj fun j k ↦
      ⟨fun h ↦ hu1.2 j k h, fun h ↦ by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
        · exact lt_irrefl _ ((σ₁.injective heq) ▸ h)
        · exact lt_asymm h (hu1.2 k j hlt)⟩
  have h2 : σ₂ = Equiv.Perm.standardize u hinj :=
    Equiv.Perm.standardize_eq_of_isOrderIsomorphic hinj fun j k ↦
      ⟨fun h ↦ hu2.2 j k h, fun h ↦ by
        by_contra hnot
        rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
        · exact lt_irrefl _ ((σ₂.injective heq) ▸ h)
        · exact lt_asymm h (hu2.2 k j hlt)⟩
  exact hne (h1.trans h2.symm)

private theorem volume_permChamber_eq (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (volume : Measure (Fin m → ℝ)) (permChamber m σ) = volume (permChamber m 1) := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm).symm
  have hpre : e ⁻¹' permChamber m 1 = permChamber m σ := by
    ext u
    have he_apply : ∀ j : Fin m, e u j = u (σ.symm j) := fun j ↦ rfl
    simp only [mem_preimage, permChamber, mem_ofPred_eq, he_apply, Equiv.Perm.coe_one, id_eq]
    exact ⟨fun ⟨hu01, hord⟩ ↦ ⟨fun j ↦ by simpa using hu01 (σ j),
      fun j k hlt ↦ by simpa using hord (σ j) (σ k) hlt⟩,
      fun ⟨hu01, hord⟩ ↦ ⟨fun j ↦ hu01 (σ.symm j),
      fun j k hlt ↦ hord (σ.symm j) (σ.symm k) (by simpa using hlt)⟩⟩
  rw [← hpre]
  exact hmp.measure_preimage (measurableSet_permChamber m 1).nullMeasurableSet

private theorem volume_subcritRescaledSet_eq (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) (subcritRescaledSet m) =
      ENNReal.ofReal ((Nat.eulerZigzag m : ℝ) / (m.factorial : ℝ)) := by
  let f : Fin m → ℝ → ℝ := fun i t ↦ if Even i.val then t else 1 - t
  let parityReflect : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ f i (y i)
  have hmp_ref : MeasurePreserving parityReflect volume volume :=
    volume_preserving_pi (ι := Fin m) (α' := fun _ ↦ ℝ) (β' := fun _ ↦ ℝ) (f := f) fun i ↦ by
      dsimp only [f]
      split_ifs
      · exact MeasurePreserving.id volume
      · exact volume_preserving_one_sub
  let E_star : Set (Fin m → ℝ) := parityReflect ⁻¹' subcritRescaledSet m
  have hvol_ref : volume E_star = volume (subcritRescaledSet m) :=
    hmp_ref.measure_preimage (measurableSet_subcritRescaledSet m).nullMeasurableSet
  have hpar_iff : ∀ (u : Fin m → ℝ) (j : ℕ) (hj : j + 1 < m),
      (parityReflect u ⟨j + 1, hj⟩ < 1 - parityReflect u ⟨j, by omega⟩) ↔
        if Even j then u ⟨j, by omega⟩ < u ⟨j + 1, hj⟩
        else u ⟨j + 1, hj⟩ < u ⟨j, by omega⟩ := by
    intro u j hj
    dsimp only [parityReflect, f]
    by_cases hev : Even j
    · have hodd : ¬ Even (j + 1) := by simp only [Nat.even_iff] at hev ⊢; omega
      simp only [hev, hodd, ↓reduceIte]; constructor <;> intro h <;> linarith
    · have hev1 : Even (j + 1) := by simp only [Nat.even_iff] at hev ⊢; omega
      simp only [hev, hev1, ↓reduceIte]; constructor <;> intro h <;> linarith
  have hstrict_sub : strictAltSet m ⊆ E_star := by
    intro u ⟨hu01, halt⟩
    refine ⟨fun j ↦ ?_, fun j hj0 ↦ ?_, fun j hj ↦ (hpar_iff u j.val hj).mpr (halt j.val hj)⟩
    · dsimp only [parityReflect, f]; split_ifs <;> linarith [(hu01 j).1, (hu01 j).2]
    · dsimp only [parityReflect, f]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hj0 ▸ Even.zero)))]
      exact (hu01 j).2
  let badBdry : Set (Fin m → ℝ) :=
    ⋃ j : Fin m, ({u : Fin m → ℝ | u j = 0} ∪ {u : Fin m → ℝ | u j = 1})
  have hbadBdry_null : volume badBdry = 0 := by
    rw [measure_iUnion_null_iff]; intro j
    have hhyp : ∀ c : ℝ, (volume : Measure (Fin m → ℝ)) {u | u j = c} = 0 := fun c ↦ by
      rw [MeasureTheory.volume_pi]
      exact Measure.pi_hyperplane (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) j c
    exact measure_union_null (hhyp 0) (hhyp 1)
  have hdiff_bdry : E_star \ strictAltSet m ⊆ badBdry := by
    intro u ⟨huE, huNot⟩
    have hu01 : ∀ j : Fin m, u j ∈ Icc (0 : ℝ) 1 := fun j ↦ by
      have hy := subcritRescaledSet_mem_Ico huE j
      dsimp only [parityReflect, f] at hy
      split_ifs at hy <;> exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    by_contra hnot; apply huNot
    refine ⟨fun j ↦ ?_, fun j hj ↦ (hpar_iff u j hj).mp (huE.2.2 ⟨j, by omega⟩ hj)⟩
    simp only [badBdry, mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hnot
    exact ⟨lt_of_le_of_ne (hu01 j).1 (Ne.symm (hnot j).1), lt_of_le_of_ne (hu01 j).2 (hnot j).2⟩
  have hvol_strict : volume E_star = volume (strictAltSet m) :=
    volume_eq_of_subset_of_diff_subset_null hstrict_sub hdiff_bdry hbadBdry_null
  let badDiag : Set (Fin m → ℝ) :=
    ⋃ p : Fin m × Fin m, ⋃ (_ : p.1 ≠ p.2), {u : Fin m → ℝ | u p.1 = u p.2}
  have hbadDiag_null : volume badDiag = 0 := by
    rw [measure_iUnion_null_iff]; intro p; rw [measure_iUnion_null_iff]; exact volume_eq_coord_zero
  have hinj_of_not_badDiag : ∀ u ∉ badDiag, Function.Injective u := fun u hnot j k hjk ↦ by
    by_contra hne; apply hnot
    simp only [badDiag, mem_iUnion, mem_ofPred_eq, exists_prop]; exact ⟨(j, k), hne, hjk⟩
  let openCube : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1
  have hch_sub_cube : (⋃ σ : Equiv.Perm (Fin m), permChamber m σ) ⊆ openCube := fun u hu i _ ↦ by
    simp only [mem_iUnion] at hu; obtain ⟨σ, hσ⟩ := hu; exact hσ.1 i
  have hdiff_cube : openCube \ (⋃ σ : Equiv.Perm (Fin m), permChamber m σ) ⊆ badDiag := by
    intro u ⟨hu01, huNot⟩; by_contra hnot
    have hinj := hinj_of_not_badDiag u hnot
    apply huNot; simp only [mem_iUnion]
    exact ⟨Equiv.Perm.standardize u hinj, fun i ↦ hu01 i (mem_univ i),
      fun j k hlt ↦ (Equiv.Perm.standardize_lt_iff u hinj j k).mp hlt⟩
  have hvol_cube : volume openCube = 1 := by simp [openCube, Real.volume_pi_Ioo]
  have hvol_ch_sum : volume (⋃ σ : Equiv.Perm (Fin m), permChamber m σ) =
      (m.factorial : ENNReal) * volume (permChamber m 1) := by
    have hunion : (⋃ σ : Equiv.Perm (Fin m), permChamber m σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), permChamber m σ := by simp
    rw [hunion, measure_biUnion_finset (by simpa using permChamber_pairwiseDisjoint m)
      (fun σ _ ↦ measurableSet_permChamber m σ)]
    simp only [volume_permChamber_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  have hvol_ch1 : (m.factorial : ENNReal) * volume (permChamber m 1) = 1 := by
    rw [← hvol_ch_sum, ← hvol_cube]
    exact (volume_eq_of_subset_of_diff_subset_null hch_sub_cube hdiff_cube hbadDiag_null).symm
  have hch_one : volume (permChamber m 1) = ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
    have hfac0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch_ne_top : volume (permChamber m 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvol_cube]; exact ENNReal.one_ne_top)
        (measure_mono (t := openCube) fun u hu i _ ↦ hu.1 i)
    have hreal := congrArg ENNReal.toReal hvol_ch1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
    have hval : (volume (permChamber m 1)).toReal = 1 / (m.factorial : ℝ) := by
      field_simp [hfac0] at hreal ⊢; linarith
    rw [← ENNReal.ofReal_toReal hch_ne_top, hval]
  let _ := Equiv.Perm.instDecidablePredIsUpDown m
  let upSet : Finset (Equiv.Perm (Fin m)) := Equiv.Perm.upDownPerms m
  have hup_sub : (⋃ σ ∈ upSet, permChamber m σ) ⊆ strictAltSet m := by
    intro u hu; simp only [mem_iUnion, exists_prop] at hu; obtain ⟨σ, hσ, huσ⟩ := hu
    refine ⟨huσ.1, fun j hj ↦ ?_⟩
    have h1 := (Equiv.Perm.mem_upDownPerms_iff.mp hσ) j hj
    by_cases hev : Even j
    · simp only [hev, ↓reduceIte] at h1 ⊢; exact huσ.2 ⟨j, by omega⟩ ⟨j + 1, hj⟩ h1
    · simp only [hev, ↓reduceIte] at h1 ⊢; exact huσ.2 ⟨j + 1, hj⟩ ⟨j, by omega⟩ h1
  have hdiff_up : strictAltSet m \ (⋃ σ ∈ upSet, permChamber m σ) ⊆ badDiag := by
    intro u ⟨huAlt, huNot⟩; by_contra hnot
    have hinj := hinj_of_not_badDiag u hnot
    let σ := Equiv.Perm.standardize u hinj
    have hσ_ud : σ ∈ upSet := by
      rw [Equiv.Perm.mem_upDownPerms_iff]; intro j hj
      have h1 := huAlt.2 j hj
      by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at h1 ⊢ <;>
        exact (Equiv.Perm.standardize_lt_iff u hinj _ _).mpr h1
    apply huNot; simp only [mem_iUnion, exists_prop]
    exact ⟨σ, hσ_ud, huAlt.1, fun j k hlt ↦ (Equiv.Perm.standardize_lt_iff u hinj j k).mp hlt⟩
  have hvol_strict_up : volume (strictAltSet m) = volume (⋃ σ ∈ upSet, permChamber m σ) :=
    volume_eq_of_subset_of_diff_subset_null hup_sub hdiff_up hbadDiag_null
  have hvol_up : volume (⋃ σ ∈ upSet, permChamber m σ) =
      ENNReal.ofReal ((Nat.eulerZigzag m : ℝ) / (m.factorial : ℝ)) := by
    rw [measure_biUnion_finset ((permChamber_pairwiseDisjoint m).subset (Set.subset_univ _))
      (fun σ _ ↦ measurableSet_permChamber m σ)]
    simp only [volume_permChamber_eq, hch_one, Finset.sum_const, nsmul_eq_mul]
    have hcard : upSet.card = Nat.eulerZigzag m := Nat.eulerZigzag_def m
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  rw [← hvol_ref, hvol_strict, hvol_strict_up, hvol_up]

private theorem integral_one_sub_two_mul_pow (m : ℕ) :
    ∫ x₀ in (0 : ℝ)..(1 / 2), (1 - 2 * x₀) ^ m = 1 / (2 * ((m : ℝ) + 1)) := by
  have heq : (fun x₀ : ℝ ↦ (1 - 2 * x₀) ^ m) = (fun x₀ : ℝ ↦ (-2 * x₀ + 1) ^ m) := by
    ext x₀; ring
  rw [heq, intervalIntegral.integral_comp_mul_add (f := fun y : ℝ ↦ y ^ m) (by norm_num) 1]
  norm_num
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-- Exact Lebesgue volume of $D_n^*$ for all $n \ge 2$:
$$\mathrm{vol}(D_n^*) = \frac{A_{n-1}}{2n\,(n-1)!},$$
where $A_{n-1} = \mathrm{eulerZigzag}(n - 1)$ counts up-down permutations of length $n - 1$. -/
theorem volume_real_subcriticalMinSumSet {n : ℕ} (hn : 2 ≤ n) :
    volume.real (@subcriticalMinSumSet n ⟨by omega⟩) =
      (Nat.eulerZigzag (n - 1) : ℝ) / ((2 * (n : ℝ)) * ((n - 1).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hsub_add : m + 1 - 1 = m := by omega
  rw [hsub_add]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  let S : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' subcriticalMinSumSet (m + 1)
  have hS_meas : MeasurableSet S := measurableSet_subcriticalMinSumSet.preimage e.symm.measurable
  have hvol_S : volume (subcriticalMinSumSet (m + 1)) = (volume.prod volume) S :=
    (hmp.measure_preimage measurableSet_subcriticalMinSumSet.nullMeasurableSet).symm
  have hslice_mem : ∀ (x₀ : ℝ) (y : Fin m → ℝ),
      (x₀, y) ∈ S ↔ x₀ ∈ Ico (0 : ℝ) (1 / 2) ∧
        (∀ j : Fin m, x₀ ≤ y j) ∧
        (y 0 < 1 - x₀) ∧
        (∀ (j : Fin m) (hj : j.val + 1 < m), y ⟨j.val + 1, hj⟩ < 1 - y j) := by
    intro x₀ y
    have hcons : e.symm (x₀, y) = Fin.cons x₀ y :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons x₀ y
    have h0succ : cyclicSucc (0 : Fin (m + 1)) = (0 : Fin m).succ := by
      ext; rw [val_cyclicSucc_lt (by rw [Fin.val_zero]; omega), Fin.val_zero, Fin.val_succ,
        Fin.val_zero]
    have h1succ : (1 : Fin (m + 1)) = (0 : Fin m).succ := by
      ext; rw [Fin.val_one', Fin.val_succ, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [S, mem_preimage, hcons, mem_subcriticalMinSumSet_iff, mem_subcriticalSumSet_iff,
      mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h01, hlt⟩, hmin⟩
      have hx0_half : x₀ < 1 / 2 := by
        have h1 := hlt 0; have h0le1 := hmin 1
        rw [h0succ] at h1; rw [h1succ] at h0le1
        simp only [Fin.cons_zero, Fin.cons_succ] at h1 h0le1; linarith
      refine ⟨⟨(h01 0).1, hx0_half⟩, fun j ↦ by simpa using hmin j.succ, ?_, fun j hj ↦ ?_⟩
      · have h1 := hlt 0; rw [h0succ] at h1
        simp only [Fin.cons_zero, Fin.cons_succ] at h1; linarith
      · have h1 := hlt j.succ
        have hjsucc : cyclicSucc j.succ = (⟨j.val + 1, hj⟩ : Fin m).succ := by
          ext; rw [val_cyclicSucc_lt (by simp only [Fin.val_succ]; omega)]; simp
        rw [hjsucc] at h1; simp only [Fin.cons_succ] at h1; linarith
    · rintro ⟨⟨hx0, hx0_half⟩, hy_ge, hy0_lt, hy_step⟩
      let v : Fin (m + 1) → ℝ := Fin.cons x₀ y
      have hmin : ∀ i : Fin (m + 1), v 0 ≤ v i := by
        rw [Fin.forall_fin_succ]
        refine ⟨le_rfl, fun j ↦ ?_⟩
        simp only [v, Fin.cons_zero, Fin.cons_succ]
        exact hy_ge j
      have h01 : ∀ i : Fin (m + 1), v i ∈ Icc (0 : ℝ) 1 := by
        rw [Fin.forall_fin_succ]
        refine ⟨by simp only [v, Fin.cons_zero, mem_Icc]; exact ⟨hx0, by linarith⟩, fun j ↦ ?_⟩
        simp only [v, Fin.cons_succ, mem_Icc]
        refine ⟨by linarith [hy_ge j], ?_⟩
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [show j = 0 from Fin.ext hj0]; linarith
        · have hst := hy_step ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [heq] at hst; linarith [hy_ge ⟨j.val - 1, by omega⟩]
      refine ⟨⟨h01, ?_⟩, hmin⟩
      rw [Fin.forall_fin_succ]
      refine ⟨by rw [h0succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith, fun j ↦ ?_⟩
      by_cases hj : j.val + 1 < m
      · have hjsucc : cyclicSucc j.succ = (⟨j.val + 1, hj⟩ : Fin m).succ := by
          ext; rw [val_cyclicSucc_lt (by simp only [Fin.val_succ]; omega)]; simp
        rw [hjsucc]; simp only [Fin.cons_succ]; linarith [hy_step j hj]
      · have hjsucc : cyclicSucc j.succ = 0 :=
          Fin.ext (val_cyclicSucc_last (by simp only [Fin.val_succ]; omega))
        rw [hjsucc]; simp only [Fin.cons_succ, Fin.cons_zero]
        by_cases hm_eq : m = 1
        · rw [show j = 0 from Fin.ext (by omega)]; linarith
        · have hst := hy_step ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          rw [heq] at hst; linarith [hy_ge ⟨j.val - 1, by omega⟩]
  have hslice_vol : ∀ x₀ : ℝ, volume (Prod.mk x₀ ⁻¹' S) = (Ico (0 : ℝ) (1 / 2)).indicator
      (fun t ↦ ENNReal.ofReal ((1 - 2 * t) ^ m) * volume (subcritRescaledSet m)) x₀ := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ico (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hx₀]
      have hpos : 0 < 1 - 2 * x₀ := by linarith [hx₀.1, hx₀.2]
      let T : (Fin m → ℝ) → (Fin m → ℝ) := fun z j ↦ x₀ + (1 - 2 * x₀) * z j
      have himg : Prod.mk x₀ ⁻¹' S = T '' subcritRescaledSet m := by
        ext y; simp only [mem_preimage, hslice_mem, hx₀, true_and, mem_image]
        constructor
        · rintro ⟨hy_ge, hy0_lt, hy_step⟩
          refine ⟨fun j ↦ (y j - x₀) / (1 - 2 * x₀), ⟨fun j ↦ div_nonneg (sub_nonneg.mpr
            (hy_ge j)) hpos.le, fun j hj0 ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
          · rw [show j = 0 from Fin.ext hj0, div_lt_one hpos]; linarith
          · rw [div_lt_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            linarith [hy_step j hj]
          · ext j; dsimp only [T]; rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
        · rintro ⟨z, hz, rfl⟩
          refine ⟨fun j ↦ by dsimp only [T]; nlinarith [hz.1 j, hpos],
            by dsimp only [T]; have hz0 : z 0 < 1 := hz.2.1 0 rfl; nlinarith,
            fun j hj ↦ by dsimp only [T]; have hst := hz.2.2 j hj; nlinarith⟩
      have hsplit : T '' subcritRescaledSet m =
          (fun w : Fin m → ℝ ↦ (fun _ ↦ x₀) + w) '' ((1 - 2 * x₀) • subcritRescaledSet m) := by
        ext y; simp only [mem_image, mem_smul_set]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨(1 - 2 * x₀) • z, ⟨z, hz, rfl⟩,
            by rw [← hy]; ext j; simp [T]⟩,
          fun ⟨w, ⟨z, hz, hw⟩, hy⟩ ↦ ⟨z, hz, by rw [← hy, ← hw]; ext j; simp [T]⟩⟩
      have hadd_vol : ∀ K : Set (Fin m → ℝ),
          volume ((fun w : Fin m → ℝ ↦ (fun _ ↦ x₀) + w) '' K) = volume K := fun K ↦ by
        let eAdd := Equiv.addLeft (fun _ : Fin m ↦ x₀)
        change volume (eAdd '' K) = volume K
        rw [Equiv.image_eq_preimage_symm]
        have hsymm : (eAdd.symm : (Fin m → ℝ) → (Fin m → ℝ)) = fun w ↦ (-(fun _ ↦ x₀)) + w := by
          ext w j; simp [eAdd]
        rw [hsymm]; exact measure_preimage_add volume (-(fun _ ↦ x₀)) K
      rw [himg, hsplit, hadd_vol, Measure.addHaar_smul_of_nonneg _ hpos.le,
        Module.finrank_pi, Fintype.card_fin]
    · rw [indicator_of_notMem hx₀]
      have hemp : Prod.mk x₀ ⁻¹' S = ∅ := by
        ext y; simp only [mem_preimage, hslice_mem, hx₀, false_and, mem_empty_iff_false]
      rw [hemp, measure_empty]
  have hprod : (volume.prod volume) S =
      (∫⁻ x₀ in Ico (0 : ℝ) (1 / 2), ENNReal.ofReal ((1 - 2 * x₀) ^ m) ∂volume) *
        volume (subcritRescaledSet m) := by
    rw [Measure.prod_apply hS_meas]; simp_rw [hslice_vol]
    rw [lintegral_indicator measurableSet_Ico]
    exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const m))
  have hint_enn : ∫⁻ x₀ in Ico (0 : ℝ) (1 / 2), ENNReal.ofReal ((1 - 2 * x₀) ^ m) ∂volume =
      ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have hf_int : Integrable (fun x₀ : ℝ ↦ (1 - 2 * x₀) ^ m) (volume.restrict (Ioc 0 (1 / 2))) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow m).integrableOn_Ioc
    have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))] fun x₀ ↦ (1 - 2 * x₀) ^ m :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x₀ hx₀ ↦
        pow_nonneg (by linarith [hx₀.1, hx₀.2]) m
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_one_sub_two_mul_pow m]
  rw [Measure.real, hvol_S, hprod, hint_enn, volume_subcritRescaledSet_eq,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by positivity))]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  push_cast; field_simp

/-! ### Theorem 2: Exponential bounds and convergence to 1 -/

/-- Exponential lower and upper bounds on the cyclic tuple probability for all $n \ge 4$:
$$1 - 3 \left(\frac{2}{\pi}\right)^n \le p_n \le 1 - 2 \left(\frac{1}{4}\right)^n.$$ -/
theorem cyclicProb_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 - 3 * (2 / Real.pi) ^ n ≤ cyclicProb n ∧ cyclicProb n ≤ 1 - 2 * (1 / 4 : ℝ) ^ n := by
  refine ⟨?_, cyclicProb_le (by omega)⟩
  have hge := cyclicProb_ge_one_sub_two_mul_min (by omega : 3 ≤ n)
  have hvol := volume_real_subcriticalMinSumSet (by omega : 2 ≤ n)
  have handre := eulerZigzag_div_factorial_le (by omega : 1 ≤ n - 1)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at handre
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 2 * (n : ℝ) * volume.real (@subcriticalMinSumSet n ⟨by omega⟩) =
      (Nat.eulerZigzag (n - 1) : ℝ) / ((n - 1).factorial : ℝ) := by
    rw [hvol]
    field_simp [hn_ne]
  rw [hmul] at hge
  linarith

/-- As $n \to \infty$, the cyclic probability $p_n$ converges to $1$. -/
theorem tendsto_cyclicProb_one :
    Filter.Tendsto cyclicProb Filter.atTop (nhds 1) := by
  have hpi_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hpi_nn : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  have ht_low : Filter.Tendsto (fun n : ℕ ↦ 1 - 3 * (2 / Real.pi) ^ n)
      Filter.atTop (nhds 1) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hpi_nn hpi_lt
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  have ht_high : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * (1 / 4 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_high ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ (cyclicProb_bounds hn).1⟩
  · exact Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ (cyclicProb_bounds hn).2⟩

end Papers.arxiv_2012_05198
