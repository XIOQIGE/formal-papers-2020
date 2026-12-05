module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence

/-!
# Low-Discrepancy State-Space Sampling and Rescaled Halton Sequences

This module formalizes deterministic low-discrepancy sampling of bounded Euclidean state domains
for Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu, *"Data-driven approximation for feasible
regions in nonlinear model predictive control"*, `arXiv:2012.03428` (2020-12-06).

All spatial domains and sample sequences live in `EuclideanSpace ℝ (Fin n)`. Specifically:

1. **Axis-aligned half-open Euclidean boxes and Lebesgue volume**:
   `eucHalfOpenBox u v` models $\prod_{i=0}^{n-1} [u_i, v_i) \subseteq \mathbb{R}^n$ on
   `EuclideanSpace ℝ (Fin n)`, with measurability (`measurableSet_eucHalfOpenBox`), exact
   real-valued Lebesgue volume $\prod_i (v_i - u_i)$ (`volume_real_eucHalfOpenBox`), strict
   positivity when $u_i < v_i$ (`volume_real_eucHalfOpenBox_pos`), closure identification with the
   closed box (`closure_eucHalfOpenBox_of_lt`), and closed-box Lebesgue volume
   (`volume_real_closedBox`).
2. **Normalized box discrepancy on bounded Euclidean domains**:
   `sampleCount`, `localBoxDiscrepancyRatio`, and `boxDiscrepancy` formalize the extreme box
   discrepancy $\mathscr{D}_N(\{x_k\}_{k=1}^N)$ over axis-aligned half-open subboxes of $X$,
   together with supremum boundedness (`bddAbove_localBoxDiscrepancyRatio`), unit-interval bounds
   (`boxDiscrepancy_nonneg`, `boxDiscrepancy_le_one`), and lower bounds on subbox sample counts
   (`localBoxDiscrepancyRatio_le_boxDiscrepancy`, `sampleCount_ge_of_boxDiscrepancy`).
3. **Low-discrepancy sequences, uniform subbox occupancy, and affine Halton sequences**:
   `IsLowDiscrepancySeq X pts` formalizes sequences in $X$ with $\mathscr{D}_N \to 0$, implies
   simultaneous eventual occupancy of every finite family of non-degenerate subboxes
   (`eventually_forall_sampleCount_ge`), and is instantiated constructively on every non-degenerate
   hypercube $\prod_i [a_i, b_i]$ by `affineHaltonSeq a b` via `NumberTheory.Discrepancy.haltonSeq`
   (`boxDiscrepancy_affineHaltonSeq_le_seqExtremeDiscrepancy`,
   `isLowDiscrepancySeq_affineHaltonSeq`).

## Main declarations

* `Papers.arxiv_2012_03428.eucHalfOpenBox`,
  `Papers.arxiv_2012_03428.measurableSet_eucHalfOpenBox`,
  `Papers.arxiv_2012_03428.volume_real_eucHalfOpenBox`,
  `Papers.arxiv_2012_03428.volume_real_eucHalfOpenBox_pos`,
  `Papers.arxiv_2012_03428.closure_eucHalfOpenBox_of_lt`,
  `Papers.arxiv_2012_03428.volume_real_closedBox`: half-open and closed boxes in
  `EuclideanSpace ℝ (Fin n)`, volume, and closure.
* `Papers.arxiv_2012_03428.sampleCount`,
  `Papers.arxiv_2012_03428.sampleCount_le`,
  `Papers.arxiv_2012_03428.localBoxDiscrepancyRatio`,
  `Papers.arxiv_2012_03428.boxDiscrepancy`,
  `Papers.arxiv_2012_03428.bddAbove_localBoxDiscrepancyRatio`,
  `Papers.arxiv_2012_03428.boxDiscrepancy_nonneg`,
  `Papers.arxiv_2012_03428.boxDiscrepancy_le_one`,
  `Papers.arxiv_2012_03428.localBoxDiscrepancyRatio_le_boxDiscrepancy`,
  `Papers.arxiv_2012_03428.sampleCount_ge_of_boxDiscrepancy`: empirical sample counts and
  normalized box discrepancy on Euclidean state domains.
* `Papers.arxiv_2012_03428.IsLowDiscrepancySeq`,
  `Papers.arxiv_2012_03428.eventually_forall_sampleCount_ge`,
  `Papers.arxiv_2012_03428.affineHaltonSeq`,
  `Papers.arxiv_2012_03428.affineHaltonSeq_mem_closedBox`,
  `Papers.arxiv_2012_03428.boxDiscrepancy_affineHaltonSeq_le_seqExtremeDiscrepancy`,
  `Papers.arxiv_2012_03428.isLowDiscrepancySeq_affineHaltonSeq`,
  `Papers.arxiv_2012_03428.not_isLowDiscrepancySeq_const`: low-discrepancy sequences, uniform
  eventual sample occupancy, affine Halton sequences, and non-constancy witness.

## Source correspondence

* Section 3.1, Definition 4 (`root.tex`, lines 284–290):
  `eucHalfOpenBox`, `sampleCount`, `localBoxDiscrepancyRatio`, `boxDiscrepancy`,
  `localBoxDiscrepancyRatio_le_boxDiscrepancy`, and `sampleCount_ge_of_boxDiscrepancy`.
* Section 3.1, Eq. (10) (`\label{data:set}`, lines 292–295) and Assumption 5
  (`\label{low:discrepancy:sequence}`, lines 298–300): `IsLowDiscrepancySeq`,
  `eventually_forall_sampleCount_ge`, `affineHaltonSeq`, and
  `isLowDiscrepancySeq_affineHaltonSeq`.

## Formalization notes

* In Section 3.1, Definition 4 (`root.tex`, lines 284–290, citing Chakrabarty et al. 2016), the
  supremum subscript is printed as $X \in \mathscr{T}$ while the summand inside the absolute value
  writes $\mathbb{S}$, and $\mathscr{T}$ is written as a single product $\prod_{k=1}^M [a_k, b_k)$
  with upper index $M = \mathrm{Card}_{\mathbb{X}}(\mathbb{S})$ rather than the family of all
  $n$-dimensional axis-aligned half-open subboxes $\mathbb{S} = \prod_{i=1}^n [u_i, v_i) \subseteq
  \mathbb{X}$. Following Niederreiter (1988) and Chakrabarty et al. (2016), `boxDiscrepancy` takes
  the supremum over all half-open boxes `eucHalfOpenBox u v ⊆ X` in `EuclideanSpace ℝ (Fin n)`
  with $u_i \le v_i$ (guarded to $0$ when $N = 0$ or $\lambda(X) \le 0$).
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open MeasureTheory NumberTheory.Discrepancy Set
open scoped BigOperators ENNReal

/-! ### 1. Half-Open Euclidean Boxes and Lebesgue Volume -/

/-- The axis-aligned half-open box $\prod_{i=0}^{n-1} [u_i, v_i)$ in `EuclideanSpace ℝ (Fin n)`. -/
def eucHalfOpenBox {n : ℕ} (u v : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ico (u i) (v i)}

/-- Definitional equality for `eucHalfOpenBox`. -/
theorem eucHalfOpenBox_def {n : ℕ} (u v : Fin n → ℝ) :
    eucHalfOpenBox u v = {x | ∀ i, x i ∈ Set.Ico (u i) (v i)} := rfl

@[simp, grind =] theorem mem_eucHalfOpenBox {n : ℕ} {u v : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eucHalfOpenBox u v ↔ ∀ i, x i ∈ Set.Ico (u i) (v i) := Iff.rfl

private lemma eucHalfOpenBox_eq_preimage_axisBox {n : ℕ} (u v : Fin n → ℝ) :
    eucHalfOpenBox u v = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' axisBox u v := by
  ext x; simp [mem_eucHalfOpenBox, mem_axisBox]

/-- Every axis-aligned half-open box `eucHalfOpenBox u v` is measurable. -/
@[measurability] theorem measurableSet_eucHalfOpenBox {n : ℕ} (u v : Fin n → ℝ) :
    MeasurableSet (eucHalfOpenBox u v) := by
  rw [eucHalfOpenBox_eq_preimage_axisBox]
  exact (PiLp.volume_preserving_ofLp (Fin n)).measurable (measurableSet_axisBox u v)

/-- Real-valued Lebesgue volume of `eucHalfOpenBox u v` when $u_i \le v_i$ for all $i$. -/
theorem volume_real_eucHalfOpenBox {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i ≤ v i) :
    MeasureTheory.volume.real (eucHalfOpenBox u v) = ∏ i, (v i - u i) := by
  rw [measureReal_def, eucHalfOpenBox_eq_preimage_axisBox,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (measurableSet_axisBox u v).nullMeasurableSet,
    ← measureReal_def, volume_real_axisBox huv]

/-- Strict positivity of the Lebesgue volume of `eucHalfOpenBox u v` when $u_i < v_i$ for all
$i$. -/
theorem volume_real_eucHalfOpenBox_pos {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i < v i) :
    0 < MeasureTheory.volume.real (eucHalfOpenBox u v) := by
  rw [volume_real_eucHalfOpenBox (fun i ↦ (huv i).le)]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (huv i)

/-- The closure of a non-degenerate half-open box `eucHalfOpenBox u v` ($u_i < v_i$ for all $i$)
equals the corresponding closed box $\prod_i [u_i, v_i]$. -/
theorem closure_eucHalfOpenBox_of_lt {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ i, u i < v i) :
    closure (eucHalfOpenBox u v) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (u i) (v i)} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph
  have hpre : eucHalfOpenBox u v = e ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ico (u i) (v i)) := by
    ext x; simp [e, mem_eucHalfOpenBox]
  rw [hpre, ← e.preimage_closure, closure_pi_set]
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ by rw [closure_Ico (huv i).ne]; rfl

/-- Real-valued Lebesgue volume of a closed coordinate box $\prod_i [a_i, b_i]$ in
`EuclideanSpace ℝ (Fin n)` when $a_i \le b_i$ for all $i$. -/
theorem volume_real_closedBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) :
    MeasureTheory.volume.real
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} = ∏ i, (b i - a i) := by
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} =
      (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  have hmeas : MeasurableSet (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [measureReal_def, hpre,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))]

/-- Finiteness of Lebesgue volume for closed coordinate boxes $\prod_i [a_i, b_i]$ when
$a_i < b_i$ for all $i$. -/
theorem volume_closedBox_ne_top {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    MeasureTheory.volume
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} ≠ ⊤ := by
  have hpos : 0 < MeasureTheory.volume.real
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
    rw [volume_real_closedBox fun i ↦ (hab i).le]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  intro htop
  rw [measureReal_def, htop, ENNReal.toReal_top] at hpos
  exact lt_irrefl 0 hpos

/-! ### 2. Box Discrepancy on Bounded Euclidean State Domains -/

/-- Number of sample points among $x_1, \dots, x_N$ lying in a subset $S$. -/
noncomputable def sampleCount {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℕ := by
  classical exact ((Finset.Icc 1 N).filter (fun k ↦ pts k ∈ S)).card

/-- Definitional equality for `sampleCount`. -/
theorem sampleCount_def {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    sampleCount pts N S = (@Finset.filter ℕ (fun k ↦ pts k ∈ S)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card := rfl

@[simp, grind =] theorem sampleCount_eq_card_filter {n : ℕ}
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    [DecidablePred (fun k ↦ pts k ∈ S)] :
    sampleCount pts N S = ((Finset.Icc 1 N).filter (fun k ↦ pts k ∈ S)).card := by
  rw [sampleCount_def]; exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

/-- The sample count among $x_1, \dots, x_N$ never exceeds $N$. -/
theorem sampleCount_le {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    sampleCount pts N S ≤ N := by
  classical
  simpa [sampleCount_eq_card_filter, Nat.card_Icc] using
    Finset.card_filter_le (Finset.Icc 1 N) (fun k ↦ pts k ∈ S)

/-- Monotonicity of `sampleCount` with respect to set inclusion. -/
theorem sampleCount_mono {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T) :
    sampleCount pts N S ≤ sampleCount pts N T := by
  classical
  rw [sampleCount_eq_card_filter, sampleCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hST (Finset.mem_filter.mp hk).2⟩

/-- Subadditivity of `sampleCount` over a finite indexed union. -/
theorem sampleCount_iUnion_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (S : ι → Set (EuclideanSpace ℝ (Fin n))) :
    sampleCount pts N (⋃ j ∈ s, S j) ≤ ∑ j ∈ s, sampleCount pts N (S j) := by
  classical
  simp only [sampleCount_eq_card_filter]
  calc ((Finset.Icc 1 N).filter fun k ↦ pts k ∈ ⋃ j ∈ s, S j).card
      ≤ (s.biUnion fun j ↦ (Finset.Icc 1 N).filter fun k ↦ pts k ∈ S j).card := by
        refine Finset.card_le_card fun k hk ↦ ?_
        rw [Finset.mem_filter, Set.mem_iUnion₂] at hk
        rcases hk with ⟨hkI, j, hj, hkj⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hkI, hkj⟩⟩
    _ ≤ ∑ j ∈ s, ((Finset.Icc 1 N).filter fun k ↦ pts k ∈ S j).card :=
        Finset.card_biUnion_le

/-- Absolute deviation between the empirical sample fraction in $S$ and the relative Lebesgue
volume $\lambda(S) / \lambda(X)$. -/
noncomputable def localBoxDiscrepancyRatio {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  |(sampleCount pts N S : ℝ) / (N : ℝ) - MeasureTheory.volume.real S / MeasureTheory.volume.real X|

/-- Definitional equality for `localBoxDiscrepancyRatio`. -/
theorem localBoxDiscrepancyRatio_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    localBoxDiscrepancyRatio X pts N S =
      |(sampleCount pts N S : ℝ) / (N : ℝ) -
        MeasureTheory.volume.real S / MeasureTheory.volume.real X| := rfl

/-- Nonnegativity of `localBoxDiscrepancyRatio`. -/
theorem localBoxDiscrepancyRatio_nonneg {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ localBoxDiscrepancyRatio X pts N S := abs_nonneg _

/-- For every subset $S \subseteq X$, `localBoxDiscrepancyRatio X pts N S ≤ 1`. -/
theorem localBoxDiscrepancyRatio_le_one {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hSX : S ⊆ X) :
    localBoxDiscrepancyRatio X pts N S ≤ 1 := by
  rw [localBoxDiscrepancyRatio_def]
  have ha0 : 0 ≤ (sampleCount pts N S : ℝ) / (N : ℝ) := by positivity
  have ha1 : (sampleCount pts N S : ℝ) / (N : ℝ) ≤ 1 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast sampleCount_le pts N S)
  have hb0 : 0 ≤ MeasureTheory.volume.real S / MeasureTheory.volume.real X :=
    div_nonneg measureReal_nonneg measureReal_nonneg
  have hb1 : MeasureTheory.volume.real S / MeasureTheory.volume.real X ≤ 1 := by
    by_cases hX0 : MeasureTheory.volume.real X ≤ 0
    · have hXeq : MeasureTheory.volume.real X = 0 := le_antisymm hX0 measureReal_nonneg
      simp [hXeq]
    · push Not at hX0
      have hXtop : MeasureTheory.volume X ≠ ⊤ := fun htop ↦ by
        simp [measureReal_def, htop] at hX0
      exact (div_le_one hX0).mpr (measureReal_mono hSX hXtop)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Normalized extreme box discrepancy $\mathscr{D}_N(\{x_k\}_{k=1}^N)$ over all axis-aligned
half-open boxes $[u, v) \subseteq X$ (guarded to $0$ when $N = 0$ or $\lambda(X) \le 0$). -/
noncomputable def boxDiscrepancy {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) : ℝ :=
  if N = 0 ∨ MeasureTheory.volume.real X ≤ 0 then 0
  else sSup {r : ℝ | ∃ u v : Fin n → ℝ, (∀ i, u i ≤ v i) ∧ eucHalfOpenBox u v ⊆ X ∧
    r = localBoxDiscrepancyRatio X pts N (eucHalfOpenBox u v)}

/-- Definitional equality for `boxDiscrepancy`. -/
theorem boxDiscrepancy_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    boxDiscrepancy X pts N =
      if N = 0 ∨ MeasureTheory.volume.real X ≤ 0 then 0
      else sSup {r : ℝ | ∃ u v : Fin n → ℝ, (∀ i, u i ≤ v i) ∧ eucHalfOpenBox u v ⊆ X ∧
        r = localBoxDiscrepancyRatio X pts N (eucHalfOpenBox u v)} := rfl

@[simp, grind =] theorem boxDiscrepancy_zero {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) :
    boxDiscrepancy X pts 0 = 0 := by simp [boxDiscrepancy_def]

private lemma eucHalfOpenBox_zero_subset_of_volume_real_pos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : 0 < MeasureTheory.volume.real X) :
    eucHalfOpenBox (0 : Fin n → ℝ) 0 ⊆ X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : X.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hX
    obtain ⟨x₀, hx₀⟩ := hne
    intro x _
    exact Subsingleton.elim x x₀ ▸ hx₀
  · intro x hx
    exact False.elim (by simpa using mem_eucHalfOpenBox.mp hx ⟨0, hn⟩)

/-- Boundedness above (by $1$) of the local box discrepancy ratios over all subboxes of $X$. -/
theorem bddAbove_localBoxDiscrepancyRatio {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    BddAbove {r : ℝ | ∃ u v : Fin n → ℝ, (∀ i, u i ≤ v i) ∧ eucHalfOpenBox u v ⊆ X ∧
      r = localBoxDiscrepancyRatio X pts N (eucHalfOpenBox u v)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨u, v, _, hsub, rfl⟩
  exact localBoxDiscrepancyRatio_le_one pts N hsub

/-- Nonnegativity of `boxDiscrepancy X pts N`. -/
theorem boxDiscrepancy_nonneg {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    0 ≤ boxDiscrepancy X pts N := by
  rw [boxDiscrepancy_def]
  split_ifs
  · exact le_rfl
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨u, v, _, _, rfl⟩
    exact localBoxDiscrepancyRatio_nonneg X pts N _

/-- Upper bound `boxDiscrepancy X pts N ≤ 1`. -/
theorem boxDiscrepancy_le_one {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    boxDiscrepancy X pts N ≤ 1 := by
  rw [boxDiscrepancy_def]
  split_ifs with hguard
  · exact zero_le_one
  · push Not at hguard
    refine csSup_le ⟨localBoxDiscrepancyRatio X pts N (eucHalfOpenBox 0 0), 0, 0,
      fun _ ↦ le_rfl, eucHalfOpenBox_zero_subset_of_volume_real_pos hguard.2, rfl⟩ ?_
    rintro _ ⟨u, v, _, hsub, rfl⟩
    exact localBoxDiscrepancyRatio_le_one pts N hsub

/-- Every axis-aligned half-open subbox $[u, v) \subseteq X$ has local discrepancy ratio bounded
above by `boxDiscrepancy X pts N` whenever $N \ge 1$ and $\lambda(X) > 0$. -/
theorem localBoxDiscrepancyRatio_le_boxDiscrepancy {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (pts : ℕ → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (hN : 1 ≤ N) (hX : 0 < MeasureTheory.volume.real X) {u v : Fin n → ℝ}
    (huv : ∀ i, u i ≤ v i) (hsub : eucHalfOpenBox u v ⊆ X) :
    localBoxDiscrepancyRatio X pts N (eucHalfOpenBox u v) ≤ boxDiscrepancy X pts N := by
  rw [boxDiscrepancy_def]
  split_ifs with hguard
  · rcases hguard with rfl | hle
    · omega
    · linarith
  · exact le_csSup (bddAbove_localBoxDiscrepancyRatio X pts N) ⟨u, v, huv, hsub, rfl⟩

/-- Upper bound on the empirical fraction of sample points in $[u, v) \subseteq X$ in terms of
relative volume and `boxDiscrepancy X pts N`. -/
theorem div_sampleCount_le_of_boxDiscrepancy {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (pts : ℕ → EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (hN : 1 ≤ N) (hX : 0 < MeasureTheory.volume.real X) {u v : Fin n → ℝ}
    (huv : ∀ i, u i ≤ v i) (hsub : eucHalfOpenBox u v ⊆ X) :
    (sampleCount pts N (eucHalfOpenBox u v) : ℝ) / (N : ℝ) ≤
      MeasureTheory.volume.real (eucHalfOpenBox u v) / MeasureTheory.volume.real X +
        boxDiscrepancy X pts N := by
  have hle := localBoxDiscrepancyRatio_le_boxDiscrepancy pts hN hX huv hsub
  rw [localBoxDiscrepancyRatio_def, abs_le] at hle
  linarith [hle.2]

/-- Lower bound on the number of sample points in $[u, v) \subseteq X$ in terms of relative volume
and `boxDiscrepancy X pts N`. -/
theorem sampleCount_ge_of_boxDiscrepancy {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (hX : 0 < MeasureTheory.volume.real X) {u v : Fin n → ℝ}
    (huv : ∀ i, u i ≤ v i) (hsub : eucHalfOpenBox u v ⊆ X) :
    (N : ℝ) * (MeasureTheory.volume.real (eucHalfOpenBox u v) / MeasureTheory.volume.real X -
      boxDiscrepancy X pts N) ≤ (sampleCount pts N (eucHalfOpenBox u v) : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hle := localBoxDiscrepancyRatio_le_boxDiscrepancy pts (Nat.one_le_iff_ne_zero.mpr hN)
      hX huv hsub
    rw [localBoxDiscrepancyRatio_def, abs_le] at hle
    have hdiv : MeasureTheory.volume.real (eucHalfOpenBox u v) / MeasureTheory.volume.real X -
        boxDiscrepancy X pts N ≤
        (sampleCount pts N (eucHalfOpenBox u v) : ℝ) / (N : ℝ) := by linarith [hle.1]
    exact (mul_le_mul_of_nonneg_left hdiv hNpos.le).trans_eq (mul_div_cancel₀ _ hNpos.ne')

/-! ### 3. Low-Discrepancy Sequences and Rescaled Halton Existence -/

/-- A $1$-indexed sequence `pts : ℕ → EuclideanSpace ℝ (Fin n)` is a low-discrepancy sequence on
$X$ if $x_k \in X$ for all $k \ge 1$ and `boxDiscrepancy X pts N → 0` as $N \to \infty$. -/
def IsLowDiscrepancySeq {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k ≥ 1, pts k ∈ X) ∧ Filter.Tendsto (boxDiscrepancy X pts) Filter.atTop (nhds 0)

/-- Definitional equality for `IsLowDiscrepancySeq`. -/
theorem isLowDiscrepancySeq_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsLowDiscrepancySeq X pts =
      ((∀ k ≥ 1, pts k ∈ X) ∧ Filter.Tendsto (boxDiscrepancy X pts) Filter.atTop (nhds 0)) := rfl

@[simp, grind =] theorem isLowDiscrepancySeq_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsLowDiscrepancySeq X pts ↔
      (∀ k ≥ 1, pts k ∈ X) ∧ Filter.Tendsto (boxDiscrepancy X pts) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Every positive-index point of a low-discrepancy sequence on $X$ belongs to $X$. -/
theorem IsLowDiscrepancySeq.mem {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsLowDiscrepancySeq X pts) {k : ℕ} (hk : 1 ≤ k) :
    pts k ∈ X := h.1 k hk

/-- The box discrepancy of a low-discrepancy sequence tends to $0$ as $N \to \infty$. -/
theorem IsLowDiscrepancySeq.tendsto_boxDiscrepancy {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} (h : IsLowDiscrepancySeq X pts) :
    Filter.Tendsto (boxDiscrepancy X pts) Filter.atTop (nhds 0) := h.2

/-- For any finite family of non-degenerate half-open boxes $[u_j, v_j) \subseteq X$ inside a
finite-volume domain $X$ and any threshold $m \in \mathbb{N}$, a low-discrepancy sequence on $X$
eventually places at least $m$ sample points in every box $[u_j, v_j)$ simultaneously. -/
theorem eventually_forall_sampleCount_ge {n : ℕ} {ι : Type*} [Finite ι]
    {X : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpts : IsLowDiscrepancySeq X pts) (hX : MeasureTheory.volume X ≠ ⊤)
    {u v : ι → Fin n → ℝ} (huv : ∀ j i, u j i < v j i)
    (hsub : ∀ j, eucHalfOpenBox (u j) (v j) ⊆ X) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ι, m ≤ sampleCount pts N (eucHalfOpenBox (u j) (v j)) := by
  refine Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun j ↦ ?_)
  have hbox_pos : 0 < MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j)) :=
    volume_real_eucHalfOpenBox_pos (huv j)
  have hX_pos : 0 < MeasureTheory.volume.real X :=
    hbox_pos.trans_le (measureReal_mono (hsub j) hX)
  set p : ℝ := MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j)) / MeasureTheory.volume.real X
  have hp_pos : 0 < p := div_pos hbox_pos hX_pos
  have hev_disc : ∀ᶠ N : ℕ in Filter.atTop, boxDiscrepancy X pts N < p / 2 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpts.2 (p / 2) (half_pos hp_pos)
    refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
    have hd := hN₁ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (boxDiscrepancy_nonneg X pts N)] at hd
  have hev_large : ∀ᶠ N : ℕ in Filter.atTop, (m : ℝ) ≤ (N : ℝ) * (p / 2) := by
    refine (Filter.eventually_ge_atTop ⌈(m : ℝ) / (p / 2)⌉₊).mono fun N hN ↦ ?_
    have hle : (m : ℝ) / (p / 2) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN)
    exact (div_le_iff₀ (half_pos hp_pos)).mp hle
  refine (hev_disc.and hev_large).mono fun N ⟨hdisc, hlarge⟩ ↦ ?_
  have hcnt := sampleCount_ge_of_boxDiscrepancy pts N hX_pos (fun i ↦ (huv j i).le) (hsub j)
  have hm_real : (m : ℝ) ≤ (sampleCount pts N (eucHalfOpenBox (u j) (v j)) : ℝ) :=
    hlarge.trans ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)).trans hcnt)
  exact_mod_cast hm_real

/-- The affine-rescaled $n$-dimensional Halton sequence mapping $[0, 1)^n$ into the box
$\prod_{i=0}^{n-1} [a_i, b_i)$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def affineHaltonSeq {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ a i + (b i - a i) * haltonSeq n k i)

/-- Definitional equality for `affineHaltonSeq`. -/
theorem affineHaltonSeq_def {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) :
    affineHaltonSeq a b k = WithLp.toLp 2 (fun i ↦ a i + (b i - a i) * haltonSeq n k i) := rfl

@[simp, grind =] theorem affineHaltonSeq_apply {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    affineHaltonSeq a b k i = a i + (b i - a i) * haltonSeq n k i := rfl

/-- When $a_i < b_i$ for all $i$, every point of `affineHaltonSeq a b` lies in the half-open box
`eucHalfOpenBox a b`. -/
theorem affineHaltonSeq_mem_eucHalfOpenBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (k : ℕ) :
    affineHaltonSeq a b k ∈ eucHalfOpenBox a b := by
  rw [mem_eucHalfOpenBox]
  intro i
  have h0 : 0 ≤ haltonSeq n k i := by rw [haltonSeq_def]; exact radicalInverse_nonneg _ _
  have h1 : haltonSeq n k i < 1 := by rw [haltonSeq_def]; exact radicalInverse_lt_one _ _
  have hba : 0 < b i - a i := sub_pos.mpr (hab i)
  rw [Set.mem_Ico, affineHaltonSeq_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- When $a_i \le b_i$ for all $i$, every point of `affineHaltonSeq a b` lies in the closed box
$\prod_i [a_i, b_i]$. -/
theorem affineHaltonSeq_mem_closedBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (k : ℕ) :
    affineHaltonSeq a b k ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  intro i
  have h0 : 0 ≤ haltonSeq n k i := by rw [haltonSeq_def]; exact radicalInverse_nonneg _ _
  have h1 : haltonSeq n k i < 1 := by rw [haltonSeq_def]; exact radicalInverse_lt_one _ _
  have hba : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  rw [Set.mem_Icc, affineHaltonSeq_apply]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma bounds_of_eucHalfOpenBox_subset_closedBox {n : ℕ} {a b u v : Fin n → ℝ}
    (huv : ∀ i, u i < v i)
    (hsub : eucHalfOpenBox u v ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)}) :
    ∀ i, a i ≤ u i ∧ v i ≤ b i := by
  have hu_mem : WithLp.toLp 2 u ∈ eucHalfOpenBox u v :=
    mem_eucHalfOpenBox.mpr fun j ↦ ⟨le_rfl, huv j⟩
  intro i
  have hau : a i ≤ u i := (hsub hu_mem i).1
  have hub : u i ≤ b i := (hsub hu_mem i).2
  refine ⟨hau, ?_⟩
  by_contra hvb
  push Not at hvb
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Function.update u i ((b i + v i) / 2))
  have hy_mem : y ∈ eucHalfOpenBox u v := by
    rw [mem_eucHalfOpenBox]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simp only [y, Function.update_self, Set.mem_Ico]
      exact ⟨by linarith, by linarith⟩
    · simp only [y, Function.update_of_ne hji, Set.mem_Ico]
      exact ⟨le_rfl, huv j⟩
  have hy_le : y i ≤ b i := (hsub hy_mem i).2
  simp only [y, Function.update_self] at hy_le
  linarith

/-- For $a_i < b_i$, the box discrepancy of `affineHaltonSeq a b` on the closed box
$\prod_i [a_i, b_i]$ is bounded above by `seqExtremeDiscrepancy (haltonSeq n) N`. -/
theorem boxDiscrepancy_affineHaltonSeq_le_seqExtremeDiscrepancy {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (N : ℕ) :
    boxDiscrepancy {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)}
      (affineHaltonSeq a b) N ≤ seqExtremeDiscrepancy (haltonSeq n) N := by
  classical
  set X : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hvolX : MeasureTheory.volume.real X = ∏ i, (b i - a i) :=
      volume_real_closedBox (fun i ↦ (hab i).le)
    have hvolX_pos : 0 < MeasureTheory.volume.real X := by
      rw [hvolX]; exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
    rw [boxDiscrepancy_def]
    split_ifs with hguard
    · rcases hguard with h0 | hle
      · exact absurd h0 hN
      · linarith
    refine csSup_le ⟨localBoxDiscrepancyRatio X (affineHaltonSeq a b) N (eucHalfOpenBox 0 0), 0, 0,
      fun _ ↦ le_rfl, eucHalfOpenBox_zero_subset_of_volume_real_pos hvolX_pos, rfl⟩ ?_
    rintro _ ⟨u, v, huv, hsub, rfl⟩
    by_cases hstrict : ∀ i, u i < v i
    · have hbds := bounds_of_eucHalfOpenBox_subset_closedBox hstrict hsub
      let u' : Fin n → ℝ := fun i ↦ (u i - a i) / (b i - a i)
      let v' : Fin n → ℝ := fun i ↦ (v i - a i) / (b i - a i)
      have hba_pos (i : Fin n) : 0 < b i - a i := sub_pos.mpr (hab i)
      have hu'_mem : u' ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (hbds i).1) (hba_pos i).le,
         fun i ↦ (div_le_one (hba_pos i)).mpr (by linarith [(hbds i).2, hstrict i])⟩
      have hv'_mem : v' ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨fun i ↦ div_nonneg (by linarith [(hbds i).1, hstrict i]) (hba_pos i).le,
         fun i ↦ (div_le_one (hba_pos i)).mpr (by linarith [(hbds i).2])⟩
      have huv' (i : Fin n) : u' i ≤ v' i :=
        div_le_div_of_nonneg_right (by linarith [huv i]) (hba_pos i).le
      have hcnt_eq : sampleCount (affineHaltonSeq a b) N (eucHalfOpenBox u v) =
          ((Finset.Icc 1 N).filter fun k ↦ haltonSeq n k ∈ axisBox u' v').card := by
        rw [sampleCount_eq_card_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, mem_eucHalfOpenBox, mem_axisBox, affineHaltonSeq_apply,
          Set.mem_Ico]
        refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
        · exact ⟨(div_le_iff₀ (hba_pos i)).mpr (by linarith [hi.1]),
            (lt_div_iff₀ (hba_pos i)).mpr (by linarith [hi.2])⟩
        · exact ⟨by linarith [(div_le_iff₀ (hba_pos i)).mp hi.1],
            by linarith [(lt_div_iff₀ (hba_pos i)).mp hi.2]⟩
      have hvol_eq : MeasureTheory.volume.real (eucHalfOpenBox u v) / MeasureTheory.volume.real X =
          MeasureTheory.volume.real (axisBox u' v') := by
        rw [volume_real_eucHalfOpenBox huv, hvolX, volume_real_axisBox huv',
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [u', v']
        field_simp [(hba_pos i).ne']
        ring
      rw [localBoxDiscrepancyRatio_def, hcnt_eq, hvol_eq]
      exact abs_div_card_filter_axisBox_sub_volume_le_seqExtremeDiscrepancy (haltonSeq n)
        (Nat.one_le_iff_ne_zero.mpr hN) hu'_mem hv'_mem huv'
    · push Not at hstrict
      obtain ⟨i₀, hi₀⟩ := hstrict
      have hempty : eucHalfOpenBox u v = ∅ := by
        ext z
        simp only [mem_eucHalfOpenBox, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
        intro hz
        linarith [(hz i₀).1, (hz i₀).2]
      have hcnt0 : sampleCount (affineHaltonSeq a b) N (eucHalfOpenBox u v) = 0 := by
        rw [hempty, sampleCount_eq_card_filter]; simp
      rw [localBoxDiscrepancyRatio_def, hcnt0, hempty]
      simp only [Nat.cast_zero, zero_div, measureReal_empty, sub_self, abs_zero]
      exact seqExtremeDiscrepancy_nonneg (haltonSeq n) N

/-- For $a_i < b_i$, `affineHaltonSeq a b` is a low-discrepancy sequence on the closed box
$\prod_i [a_i, b_i]$ in `EuclideanSpace ℝ (Fin n)`. -/
theorem isLowDiscrepancySeq_affineHaltonSeq {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    IsLowDiscrepancySeq {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)}
      (affineHaltonSeq a b) :=
  ⟨fun k _ ↦ affineHaltonSeq_mem_closedBox (fun i ↦ (hab i).le) k,
    squeeze_zero (boxDiscrepancy_nonneg _ _)
      (boxDiscrepancy_affineHaltonSeq_le_seqExtremeDiscrepancy hab)
      ((isUniformlyDistributedCube_iff_tendsto_seqExtremeDiscrepancy (haltonSeq n)).mp
        (isUniformlyDistributedCube_haltonSeq n))⟩

/-- Negative benchmark: in positive dimension $n \ge 1$, no constant sequence is a low-discrepancy
sequence on a non-degenerate closed box $\prod_i [a_i, b_i]$ ($a_i < b_i$). -/
theorem not_isLowDiscrepancySeq_const {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (c : EuclideanSpace ℝ (Fin n)) :
    ¬ IsLowDiscrepancySeq {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (a i) (b i)}
      (fun _ ↦ c) := by
  intro hlow
  set X : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  let i₀ : Fin n := ⟨0, hn⟩
  let m₀ : ℝ := (a i₀ + b i₀) / 2
  let u₁ : Fin n → ℝ := a
  let v₁ : Fin n → ℝ := Function.update b i₀ m₀
  let u₂ : Fin n → ℝ := Function.update a i₀ m₀
  let v₂ : Fin n → ℝ := b
  have hu₁v₁ (i : Fin n) : u₁ i < v₁ i := by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [u₁, v₁, Function.update_self, m₀]; linarith [hab i₀]
    · simp only [u₁, v₁, Function.update_of_ne hi]; exact hab i
  have hu₂v₂ (i : Fin n) : u₂ i < v₂ i := by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [u₂, v₂, Function.update_self, m₀]; linarith [hab i₀]
    · simp only [u₂, v₂, Function.update_of_ne hi]; exact hab i
  have hsub₁ : eucHalfOpenBox u₁ v₁ ⊆ X := fun x hx i ↦ by
    have hxi := mem_eucHalfOpenBox.mp hx i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [u₁, v₁, Function.update_self, Set.mem_Ico, m₀] at hxi
      exact ⟨hxi.1, by linarith [hxi.2, hab i₀]⟩
    · simp only [u₁, v₁, Function.update_of_ne hi, Set.mem_Ico] at hxi
      exact ⟨hxi.1, hxi.2.le⟩
  have hsub₂ : eucHalfOpenBox u₂ v₂ ⊆ X := fun x hx i ↦ by
    have hxi := mem_eucHalfOpenBox.mp hx i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [u₂, v₂, Function.update_self, Set.mem_Ico, m₀] at hxi
      exact ⟨by linarith [hxi.1, hab i₀], hxi.2.le⟩
    · simp only [u₂, v₂, Function.update_of_ne hi, Set.mem_Ico] at hxi
      exact ⟨hxi.1, hxi.2.le⟩
  have hXfin : MeasureTheory.volume X ≠ ⊤ := volume_closedBox_ne_top hab
  by_cases hc : c i₀ < m₀
  · obtain ⟨N₀, hN₀⟩ := eventually_forall_sampleCount_ge (ι := Unit) hlow hXfin
      (u := fun _ ↦ u₂) (v := fun _ ↦ v₂) (fun _ ↦ hu₂v₂) (fun _ ↦ hsub₂) 1
    have h1 := hN₀ N₀ le_rfl ()
    have hc_not : c ∉ eucHalfOpenBox u₂ v₂ := fun hmem ↦ by
      have hi := mem_eucHalfOpenBox.mp hmem i₀
      simp only [u₂, v₂, Function.update_self, Set.mem_Ico] at hi
      linarith
    have h0 : sampleCount (fun _ ↦ c) N₀ (eucHalfOpenBox u₂ v₂) = 0 := by
      classical rw [sampleCount_eq_card_filter]; simp [hc_not]
    omega
  · obtain ⟨N₀, hN₀⟩ := eventually_forall_sampleCount_ge (ι := Unit) hlow hXfin
      (u := fun _ ↦ u₁) (v := fun _ ↦ v₁) (fun _ ↦ hu₁v₁) (fun _ ↦ hsub₁) 1
    have h1 := hN₀ N₀ le_rfl ()
    have hc_not : c ∉ eucHalfOpenBox u₁ v₁ := fun hmem ↦ by
      have hi := mem_eucHalfOpenBox.mp hmem i₀
      simp only [u₁, v₁, Function.update_self, Set.mem_Ico] at hi
      linarith
    have h0 : sampleCount (fun _ ↦ c) N₀ (eucHalfOpenBox u₁ v₁) = 0 := by
      classical rw [sampleCount_eq_card_filter]; simp [hc_not]
    omega

end Papers.arxiv_2012_03428
