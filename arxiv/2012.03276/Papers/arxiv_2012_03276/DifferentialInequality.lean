module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Aoun, "Short proof of the sharpness
   of the phase transition for the random-cluster model with $q=2$", arXiv:2012.03276,
   https://arxiv.org/abs/2012.03276. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2012_03276.DomainMonotonicity
public import PaperLib.Probability.Percolation.PivotalRusso

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Repaired Differential Inequalities (Lemmas 2 & 3) and Errata Counterexamples

Exact derivative formula (repaired Lemma 3), pivotal lower bound for increasing events,
exterior-exploration differential inequality for box crossings (repaired Lemma 2), and concrete
finite-volume counterexamples for Yacine Aoun (2020), *Short proof of the sharpness of the phase
transition for the random-cluster model with $q=2$* (`arXiv:2012.03276`):

- `hasDerivAt_rcSetMeasure_real`, `deriv_rcSetMeasure_real_eq`, `deriv_rcSetMeasure_real_eq_cov`:
  repaired Lemma 3 expressing $\frac{d}{dp}\mu_{S, p, q}(A)$ both in conditional-probability form
  with the variance factor $\mu_{S,p,q}(\omega_e = 1)\mu_{S,p,q}(\omega_e = 0)/(p(1 - p))$ and in
  covariance form $\sum_{e \in E(S)} (\mu_{S,p,q}(A \cap \{\omega_e = 1\}) -
  \mu_{S,p,q}(\omega_e = 1)\mu_{S,p,q}(A)) / (p(1 - p))$.
- `deriv_rcSetMeasure_real_ge_div_q_sum_pivotal`: repaired pivotal inequality
  $\frac{1}{q}\sum_{e \in E(S)} \mu_{S,p,q}(\mathrm{Piv}_e(A)) \le \frac{d}{dp}\mu_{S,p,q}(A)$
  for $q \ge 1$, $p \in (0, 1)$, and every increasing event $A$.
- `box_crossing_deriv_ge`: repaired Lemma 2 establishing
  $\frac{1}{qp}(1 - \mu_{\Lambda_n,p,q}(0 \leftrightarrow \partial \Lambda_n)) \le
  \frac{d}{dp}\mu_{\Lambda_n,p,q}(0 \leftrightarrow \partial \Lambda_n)$ for $q \ge 1$ and
  $p \in (\tilde{p}_c(q), 1)$ via Aoun's exterior exploration set $\gamma(\omega)$.
- `not_deriv_rcBoxMeasure_eq_unweighted_sum_cond` and `not_box_crossing_deriv_ge_unscaled`:
  exact finite-volume counterexamples on $d = 1, n = 1, q = 2$ disproving the two unscaled
  formulas in Section 2 of the source paper.

## Main declarations
- `Papers.«arxiv-2012.03276».hasDerivAt_rcSetMeasure_real`,
  `Papers.«arxiv-2012.03276».deriv_rcSetMeasure_real_eq`,
  `Papers.«arxiv-2012.03276».deriv_rcSetMeasure_real_eq_cov`.
- `Papers.«arxiv-2012.03276».not_deriv_rcBoxMeasure_eq_unweighted_sum_cond`.
- `Papers.«arxiv-2012.03276».deriv_rcSetMeasure_real_ge_div_q_sum_pivotal`.
- `Papers.«arxiv-2012.03276».box_crossing_deriv_ge`.
- `Papers.«arxiv-2012.03276».not_box_crossing_deriv_ge_unscaled`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 2 (`Proof of Theorem 1`,
  lines 88–142): Lemma 3 (lines 95–100), pivotal lower bound (lines 102–113), and Lemma 2
  (lines 88–93 and 114–142).
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Topology

/-! ### Repaired Lemma 3: exact derivative of finite-volume random-cluster probabilities -/

section RepairedLemma3

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (p : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) p) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f i r) (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j p) p := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const p (1 : ℝ)
  | @insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun r ↦ ∏ i ∈ insert a s, f i r) = fun r ↦ f a r * ∏ i ∈ s, f i r :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [hfun]; convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h ↦ ha (by subst h; exact hi)),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private noncomputable def edgeScore (p : ℝ) (b : Bool) : ℝ :=
  if b then 1 / p else -(1 / (1 - p))

private lemma hasDerivAt_edgeFactor (b : Bool) {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) :
    HasDerivAt (fun r : ℝ ↦ if b then r else 1 - r)
      (edgeScore p b * (if b then p else 1 - p)) p := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, edgeScore]
    refine ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv ?_
    field_simp [hp1]; ring
  · simp only [↓reduceIte, edgeScore]
    refine (hasDerivAt_id p).congr_deriv ?_; field_simp [hp0]

private lemma hasDerivAt_weightedFKWeight_const {V E : Type*} [Fintype E]
    (ends : E → Sym2 V) (q : ℝ) {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (ω : E → Bool) :
    HasDerivAt (fun r : ℝ ↦ weightedFKWeight ends q (fun _ ↦ r) ω)
      ((∑ e : E, edgeScore p (ω e)) * weightedFKWeight ends q (fun _ ↦ p) ω) p := by
  classical
  have hprod := hasDerivAt_finset_prod (Finset.univ : Finset E)
    (fun e r ↦ if ω e then r else 1 - r)
    (fun e ↦ edgeScore p (ω e) * (if ω e then p else 1 - p)) p
    (fun e _ ↦ hasDerivAt_edgeFactor (ω e) hp0 hp1)
  have hwt : (fun r : ℝ ↦ weightedFKWeight ends q (fun _ ↦ r) ω) =
      fun r : ℝ ↦ (∏ e : E, if ω e then r else 1 - r) * q ^ multiComponentCount ends ω :=
    funext fun r ↦ weightedFKWeight_def ends q (fun _ ↦ r) ω
  rw [hwt]; convert hprod.mul_const (q ^ multiComponentCount ends ω) using 1
  rw [weightedFKWeight_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have herase : (if ω e then p else 1 - p) *
      ∏ j ∈ (Finset.univ : Finset E).erase e, (if ω j then p else 1 - p) =
      ∏ j : E, if ω j then p else 1 - p :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ if ω j then p else 1 - p) (Finset.mem_univ e)
  calc edgeScore p (ω e) * ((∏ j : E, if ω j then p else 1 - p) * q ^ multiComponentCount ends ω)
      = edgeScore p (ω e) * ((if ω e then p else 1 - p) *
          ∏ j ∈ Finset.univ.erase e, if ω j then p else 1 - p) *
        q ^ multiComponentCount ends ω := by rw [herase]; ring
    _ = (edgeScore p (ω e) * (if ω e then p else 1 - p) *
          ∏ j ∈ Finset.univ.erase e, if ω j then p else 1 - p) *
        q ^ multiComponentCount ends ω := by ring

private lemma hasDerivAt_weightedFKNum_const {V E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (q : ℝ) {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (B : Set (E → Bool)) :
    HasDerivAt
      (fun r : ℝ ↦ ∑ ω : E → Bool, B.indicator (weightedFKWeight ends q (fun _ ↦ r)) ω)
      (∑ e : E,
        ((1 / p) * ∑ ω : E → Bool,
            (B ∩ {ω' | ω' e = true}).indicator (weightedFKWeight ends q (fun _ ↦ p)) ω -
          (1 / (1 - p)) * ∑ ω : E → Bool,
            (B ∩ {ω' | ω' e = false}).indicator (weightedFKWeight ends q (fun _ ↦ p)) ω)) p := by
  have hterm : ∀ ω ∈ (Finset.univ : Finset (E → Bool)),
      HasDerivAt (fun r : ℝ ↦ B.indicator (weightedFKWeight ends q (fun _ ↦ r)) ω)
        (B.indicator (fun ω' ↦
          (∑ e : E, edgeScore p (ω' e)) * weightedFKWeight ends q (fun _ ↦ p) ω') ω) p := by
    intro ω _; by_cases hω : ω ∈ B
    · simpa [hω] using hasDerivAt_weightedFKWeight_const ends q hp0 hp1 ω
    · simpa [hω] using hasDerivAt_const p (0 : ℝ)
  convert HasDerivAt.fun_sum hterm using 1
  have hinner (ω : E → Bool) :
      B.indicator (fun ω' ↦
        (∑ e : E, edgeScore p (ω' e)) * weightedFKWeight ends q (fun _ ↦ p) ω') ω =
      ∑ e : E, edgeScore p (ω e) * B.indicator (weightedFKWeight ends q (fun _ ↦ p)) ω := by
    by_cases hω : ω ∈ B <;> simp [hω, Finset.sum_mul]
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases he : ω e = true <;> by_cases hB : ω ∈ B <;> simp [he, hB, edgeScore, sub_eq_add_neg]

private lemma rcSetMeasure_real_eval_pos {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (e : latticeSubgraphEdges d S) (b : Bool) :
    0 < (rcSetMeasure d S p q).real {ω | ω e = b} := by
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hp1.le⟩
  rw [rcSetMeasure_def, weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp)]
  refine div_pos (Finset.sum_pos' (fun ω _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ weightedFKWeight_nonneg _ hq.le (fun _ ↦ hp) _) _)
    ⟨fun _ ↦ b, Finset.mem_univ _, by
      rw [Set.indicator_of_mem rfl]; exact weightedFKWeight_pos _ hq (fun _ ↦ ⟨hp0, hp1⟩) _⟩)
    (weightedFKPartition_pos _ hq (fun _ ↦ hp))

private lemma rcSetMeasure_real_eval_true_add_false {d : ℕ} (S : Finset (Fin d → ℤ))
    {q p : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) (e : latticeSubgraphEdges d S) :
    (rcSetMeasure d S p q).real {ω | ω e = true} +
      (rcSetMeasure d S p q).real {ω | ω e = false} = 1 := by
  let _ : IsProbabilityMeasure (rcSetMeasure d S p q) := isProbabilityMeasure_rcSetMeasure S hq hp
  have hm : MeasurableSet ({ω : latticeSubgraphEdges d S → Bool | ω e = true}) :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hcompl : ({ω : latticeSubgraphEdges d S → Bool | ω e = false}) =
      ({ω : latticeSubgraphEdges d S → Bool | ω e = true})ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub hm]; ring

private lemma rcSetMeasure_real_inter_eval_true_add_false {d : ℕ} (S : Finset (Fin d → ℤ))
    {q p : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1)
    (A : Set (latticeSubgraphEdges d S → Bool)) (e : latticeSubgraphEdges d S) :
    (rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) +
      (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false}) = (rcSetMeasure d S p q).real A := by
  let _ : IsProbabilityMeasure (rcSetMeasure d S p q) := isProbabilityMeasure_rcSetMeasure S hq hp
  have hm : MeasurableSet (A ∩ {ω : latticeSubgraphEdges d S → Bool | ω e = false}) :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hdisj : Disjoint (A ∩ {ω : latticeSubgraphEdges d S → Bool | ω e = true})
      (A ∩ {ω : latticeSubgraphEdges d S → Bool | ω e = false}) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have ht : ω e = true := h1.2; have hf : ω e = false := h2.2; rw [ht] at hf; cases hf
  rw [← measureReal_union hdisj hm]; congr 1; ext ω
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨by rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA, fun hA ↦ by cases he : ω e <;> simp [hA]⟩

/-- **Repaired Lemma 3 (covariance form, `HasDerivAt`)**: for $q > 0$, $p \in (0, 1)$, and any
event $A$ on $E(S)$,
$\frac{d}{dp}\mu_{S, p, q}(A) = \sum_{e \in E(S)} \frac{\mu_{S, p, q}(A \cap \{\omega_e = 1\}) -
\mu_{S, p, q}(\omega_e = 1)\mu_{S, p, q}(A)}{p(1 - p)}$. -/
theorem hasDerivAt_rcSetMeasure_real_cov {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (A : Set (latticeSubgraphEdges d S → Bool)) :
    HasDerivAt (fun r ↦ (rcSetMeasure d S r q).real A)
      (∑ e : latticeSubgraphEdges d S,
        ((rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) -
          (rcSetMeasure d S p q).real {ω | ω e = true} *
            (rcSetMeasure d S p q).real A) / (p * (1 - p))) p := by
  classical
  let ends := latticeSubgraphEnds d S
  have hp0' : p ≠ 0 := hp0.ne'; have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hp1.le⟩
  have hZ_pos : 0 < weightedFKPartition ends q (fun _ ↦ p) :=
    weightedFKPartition_pos ends hq (fun _ ↦ hp)
  have hZ : HasDerivAt (fun r : ℝ ↦ weightedFKPartition ends q (fun _ ↦ r))
      (∑ e : latticeSubgraphEdges d S,
        ((1 / p) * ∑ ω, ({ω' | ω' e = true} : Set _).indicator
            (weightedFKWeight ends q (fun _ ↦ p)) ω -
          (1 / (1 - p)) * ∑ ω, ({ω' | ω' e = false} : Set _).indicator
            (weightedFKWeight ends q (fun _ ↦ p)) ω)) p := by
    convert hasDerivAt_weightedFKNum_const ends q hp0' hp1' Set.univ using 1
    · ext r; simp [weightedFKPartition_def]
    · simp only [Set.univ_inter]
  have hev : (fun r ↦ (rcSetMeasure d S r q).real A) =ᶠ[𝓝 p]
      fun r ↦ (∑ ω, A.indicator (weightedFKWeight ends q (fun _ ↦ r)) ω) /
        weightedFKPartition ends q (fun _ ↦ r) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with r hr
    rw [rcSetMeasure_def, weightedFKMeasure_real_apply ends hq.le (fun _ ↦ ⟨hr.1.le, hr.2.le⟩)]
  have hdiv := (hasDerivAt_weightedFKNum_const ends q hp0' hp1' A).fun_div hZ hZ_pos.ne'
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  set Z := weightedFKPartition ends q (fun _ ↦ p)
  have hprob (B : Set (latticeSubgraphEdges d S → Bool)) :
      (∑ ω, B.indicator (weightedFKWeight ends q (fun _ ↦ p)) ω) =
        (rcSetMeasure d S p q).real B * Z := by
    rw [rcSetMeasure_def, weightedFKMeasure_real_apply ends hq.le (fun _ ↦ hp),
      div_mul_cancel₀ _ hZ_pos.ne']
  simp_rw [hprob]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hpart_e := rcSetMeasure_real_eval_true_add_false S hq hp e
  have hpart_Ae := rcSetMeasure_real_inter_eval_true_add_false S hq hp A e
  set a1 := (rcSetMeasure d S p q).real (A ∩ {ω | ω e = true})
  set a0 := (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false})
  set b1 := (rcSetMeasure d S p q).real {ω | ω e = true}
  set b0 := (rcSetMeasure d S p q).real {ω | ω e = false}
  set a := (rcSetMeasure d S p q).real A
  have hb0 : b0 = 1 - b1 := by linarith
  have ha0 : a0 = a - a1 := by linarith
  rw [hb0, ha0]; field_simp [Z, hZ_pos.ne', hp0', hp1']; ring

/-- **Repaired Lemma 3 (conditional-probability form, `HasDerivAt`)**: for $q > 0$, $p \in (0, 1)$,
and any event $A$ on $E(S)$,
$\frac{d}{dp}\mu_{S, p, q}(A) = \sum_{e \in E(S)}
\frac{\mu_{S, p, q}(\omega_e = 1)\mu_{S, p, q}(\omega_e = 0)}{p(1 - p)}
\bigl(\mu_{S, p, q}(A \mid \omega_e = 1) - \mu_{S, p, q}(A \mid \omega_e = 0)\bigr)$. -/
theorem hasDerivAt_rcSetMeasure_real {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (A : Set (latticeSubgraphEdges d S → Bool)) :
    HasDerivAt (fun r ↦ (rcSetMeasure d S r q).real A)
      (∑ e : latticeSubgraphEdges d S,
        (((rcSetMeasure d S p q).real {ω | ω e = true} *
            (rcSetMeasure d S p q).real {ω | ω e = false}) / (p * (1 - p))) *
          ((rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) /
              (rcSetMeasure d S p q).real {ω | ω e = true} -
            (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false}) /
              (rcSetMeasure d S p q).real {ω | ω e = false})) p := by
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hp1.le⟩
  refine (hasDerivAt_rcSetMeasure_real_cov S hq hp0 hp1 A).congr_deriv ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hb1_pos := rcSetMeasure_real_eval_pos S hq hp0 hp1 e true
  have hb0_pos := rcSetMeasure_real_eval_pos S hq hp0 hp1 e false
  have hpart_e := rcSetMeasure_real_eval_true_add_false S hq hp e
  have hpart_Ae := rcSetMeasure_real_inter_eval_true_add_false S hq hp A e
  set a1 := (rcSetMeasure d S p q).real (A ∩ {ω | ω e = true})
  set a0 := (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false})
  set b1 := (rcSetMeasure d S p q).real {ω | ω e = true}
  set b0 := (rcSetMeasure d S p q).real {ω | ω e = false}
  set a := (rcSetMeasure d S p q).real A
  have hb0 : b0 = 1 - b1 := by linarith
  have ha0 : a0 = a - a1 := by linarith
  field_simp [hb1_pos.ne', hb0_pos.ne', hp0.ne', (sub_ne_zero.mpr hp1.ne')]
  rw [hb0, ha0]; ring

/-- **Repaired Lemma 3 (`deriv` in conditional-probability form)**. -/
theorem deriv_rcSetMeasure_real_eq {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (A : Set (latticeSubgraphEdges d S → Bool)) :
    deriv (fun r ↦ (rcSetMeasure d S r q).real A) p =
      ∑ e : latticeSubgraphEdges d S,
        (((rcSetMeasure d S p q).real {ω | ω e = true} *
            (rcSetMeasure d S p q).real {ω | ω e = false}) / (p * (1 - p))) *
          ((rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) /
              (rcSetMeasure d S p q).real {ω | ω e = true} -
            (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false}) /
              (rcSetMeasure d S p q).real {ω | ω e = false}) :=
  (hasDerivAt_rcSetMeasure_real S hq hp0 hp1 A).deriv

/-- **Repaired Lemma 3 (`deriv` in covariance form)**. -/
theorem deriv_rcSetMeasure_real_eq_cov {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (A : Set (latticeSubgraphEdges d S → Bool)) :
    deriv (fun r ↦ (rcSetMeasure d S r q).real A) p =
      ∑ e : latticeSubgraphEdges d S,
        ((rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) -
          (rcSetMeasure d S p q).real {ω | ω e = true} *
            (rcSetMeasure d S p q).real A) / (p * (1 - p)) :=
  (hasDerivAt_rcSetMeasure_real_cov S hq hp0 hp1 A).deriv

end RepairedLemma3

/-! ### Repaired pivotal lower bound for increasing events -/

section PivotalLowerBound

private lemma weightedFKWeight_setCoord_ratio_bounds {V E : Type*} [Finite V] [Fintype E]
    (ends : E → Sym2 V) {q p : ℝ} (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    (ω : E → Bool) (e : E) :
    (1 - p) * weightedFKWeight ends q (fun _ ↦ p) (setCoord ω e true) ≤
      p * weightedFKWeight ends q (fun _ ↦ p) (setCoord ω e false) ∧
    p * weightedFKWeight ends q (fun _ ↦ p) (setCoord ω e false) ≤
      q * (1 - p) * weightedFKWeight ends q (fun _ ↦ p) (setCoord ω e true) := by
  classical
  have hprod_b (b : Bool) : (∏ e' : E, if setCoord ω e b e' then p else 1 - p) =
      (if b then p else 1 - p) *
        ∏ e' ∈ (Finset.univ : Finset E).erase e, (if ω e' then p else 1 - p) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), setCoord_same]; congr 1
    exact Finset.prod_congr rfl fun e' he' ↦ by rw [setCoord_of_ne _ _ (Finset.ne_of_mem_erase he')]
  have hprod_nn : 0 ≤ ∏ e' ∈ (Finset.univ : Finset E).erase e, (if ω e' then p else 1 - p) :=
    Finset.prod_nonneg fun e' _ ↦ by cases ω e' <;> [exact (sub_pos.mpr hp1).le; exact hp0.le]
  have hq_le1 : q ^ multiComponentCount ends (setCoord ω e true) ≤
      q ^ multiComponentCount ends (setCoord ω e false) :=
    pow_le_pow_right₀ hq (multiComponentCount_anti ends
      ((setCoord_false_le ω e).trans (le_setCoord_true ω e)))
  have hq_le2 : q ^ multiComponentCount ends (setCoord ω e false) ≤
      q * q ^ multiComponentCount ends (setCoord ω e true) := by
    calc q ^ multiComponentCount ends (setCoord ω e false)
        ≤ q ^ (multiComponentCount ends (setCoord ω e true) + 1) :=
          pow_le_pow_right₀ hq (multiComponentCount_setCoord_false_le_true_add_one ends ω e)
      _ = q * q ^ multiComponentCount ends (setCoord ω e true) := by rw [pow_succ]; ring
  rw [weightedFKWeight_def, weightedFKWeight_def, hprod_b true, hprod_b false]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hq_le1
      (mul_nonneg (mul_nonneg (sub_pos.mpr hp1).le hp0.le) hprod_nn); linarith
  · have := mul_le_mul_of_nonneg_left hq_le2
      (mul_nonneg (mul_nonneg hp0.le (sub_pos.mpr hp1).le) hprod_nn); linarith

private lemma rcSetMeasure_real_marginal_bounds {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1) (e : latticeSubgraphEdges d S) :
    p / q ≤ (rcSetMeasure d S p q).real {ω | ω e = true} ∧
      1 - p ≤ (rcSetMeasure d S p q).real {ω | ω e = false} := by
  classical
  let ends := latticeSubgraphEnds d S
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hp1.le⟩
  have hZ_pos : 0 < weightedFKPartition ends q (fun _ ↦ p) :=
    weightedFKPartition_pos ends hq_pos (fun _ ↦ hp)
  have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : latticeSubgraphEdges d S → Bool ↦ ω e = true),
      weightedFKWeight ends q (fun _ ↦ p) (setCoord ω e false) =
      ∑ ω ∈ Finset.univ.filter (fun ω : latticeSubgraphEdges d S → Bool ↦ ω e = false),
        weightedFKWeight ends q (fun _ ↦ p) ω := by
    refine Finset.sum_bij (fun ω _ ↦ setCoord ω e false)
      (fun ω _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, setCoord_same ω e false⟩)
      (fun ω₁ h₁ ω₂ h₂ heq ↦ ?_)
      (fun ω hω ↦ ⟨setCoord ω e true,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, setCoord_same ω e true⟩, ?_⟩)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      ext e'; by_cases hee : e' = e
      · subst hee; exact h₁.trans h₂.symm
      · have h := congr_fun heq e'; rwa [setCoord_of_ne _ _ hee, setCoord_of_ne _ _ hee] at h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [setCoord_idem, ← hω, setCoord_self]
  have hprob (b : Bool) : (rcSetMeasure d S p q).real {ω | ω e = b} =
      (∑ ω ∈ Finset.univ.filter (fun ω : latticeSubgraphEdges d S → Bool ↦ ω e = b),
        weightedFKWeight ends q (fun _ ↦ p) ω) / weightedFKPartition ends q (fun _ ↦ p) := by
    rw [rcSetMeasure_def, weightedFKMeasure_real_apply ends hq_pos.le (fun _ ↦ hp),
      Finset.sum_filter]
    congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω e = b <;> simp [h]
  have hrel1 : (1 - p) * (rcSetMeasure d S p q).real {ω | ω e = true} ≤
      p * (rcSetMeasure d S p q).real {ω | ω e = false} := by
    rw [hprob true, hprob false, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hZ_pos, ← hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have h1 := (weightedFKWeight_setCoord_ratio_bounds ends hq hp0 hp1 ω e).1
    rwa [show setCoord ω e true = ω by rw [← hω, setCoord_self]] at h1
  have hrel2 : p * (rcSetMeasure d S p q).real {ω | ω e = false} ≤
      q * (1 - p) * (rcSetMeasure d S p q).real {ω | ω e = true} := by
    rw [hprob false, hprob true, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hZ_pos, ← hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have h2 := (weightedFKWeight_setCoord_ratio_bounds ends hq hp0 hp1 ω e).2
    rwa [show setCoord ω e true = ω by rw [← hω, setCoord_self]] at h2
  have hsum1 := rcSetMeasure_real_eval_true_add_false S hq_pos hp e
  have hnn_q : 0 ≤ (q - 1) * (rcSetMeasure d S p q).real {ω | ω e = true} :=
    mul_nonneg (sub_nonneg.mpr hq) measureReal_nonneg
  have hexp : (1 - p) * (1 - (rcSetMeasure d S p q).real {ω | ω e = false}) =
      1 - p - (1 - p) * (rcSetMeasure d S p q).real {ω | ω e = false} := by ring
  refine ⟨by rw [div_le_iff₀ hq_pos]; nlinarith [hp0, hp1], ?_⟩
  have hsub1 : (rcSetMeasure d S p q).real {ω | ω e = true} =
      1 - (rcSetMeasure d S p q).real {ω | ω e = false} := by linarith
  rw [hsub1, hexp] at hrel1; linarith

private lemma rcSetMeasure_real_cond_diff_ge_pivotal {d : ℕ} (S : Finset (Fin d → ℤ)) {q p : ℝ}
    (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    {A : Set (latticeSubgraphEdges d S → Bool)} (hA : IsUpperSet A)
    (e : latticeSubgraphEdges d S) :
    (rcSetMeasure d S p q).real (pivotalSet A e) ≤
      (rcSetMeasure d S p q).real (A ∩ {ω | ω e = true}) /
          (rcSetMeasure d S p q).real {ω | ω e = true} -
        (rcSetMeasure d S p q).real (A ∩ {ω | ω e = false}) /
          (rcSetMeasure d S p q).real {ω | ω e = false} := by
  let ends := latticeSubgraphEnds d S
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp : p ∈ Set.Icc 0 1 := ⟨hp0.le, hp1.le⟩
  let _ : IsProbabilityMeasure (rcSetMeasure d S p q) :=
    isProbabilityMeasure_rcSetMeasure S hq_pos hp
  let U1 : Set (latticeSubgraphEdges d S → Bool) := {ω | setCoord ω e true ∈ A}
  let U0 : Set (latticeSubgraphEdges d S → Bool) := {ω | setCoord ω e false ∈ A}
  have hU_up (b : Bool) : IsUpperSet {ω : latticeSubgraphEdges d S → Bool | setCoord ω e b ∈ A} :=
    fun ω₁ ω₂ hle hb ↦ hA (fun e' ↦ by
      by_cases hee : e' = e
      · subst hee; simp
      · simpa [setCoord_of_ne _ _ hee] using hle e') hb
  have hopen := weightedFKMeasure_real_cond_allOpen_ge ends hq (fun _ ↦ hp) ({e} : Finset _)
    (fun e' he' ↦ by simp only [Finset.mem_singleton] at he'; subst he'; exact hp0) (hU_up true)
  have hclosed := weightedFKMeasure_real_cond_allClosed_le ends hq (fun _ ↦ hp) ({e} : Finset _)
    (fun e' he' ↦ by simp only [Finset.mem_singleton] at he'; subst he'; exact hp1) (hU_up false)
  have hB1_eq : ({ω : latticeSubgraphEdges d S → Bool | ∀ e' ∈ ({e} : Finset _), ω e' = true}) =
      {ω | ω e = true} := by ext ω; simp
  have hB0_eq : ({ω : latticeSubgraphEdges d S → Bool | ∀ e' ∈ ({e} : Finset _), ω e' = false}) =
      {ω | ω e = false} := by ext ω; simp
  have hmB1 : MeasurableSet ({ω : latticeSubgraphEdges d S → Bool | ω e = true}) :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hmB0 : MeasurableSet ({ω : latticeSubgraphEdges d S → Bool | ω e = false}) :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  rw [hB1_eq] at hopen; rw [hB0_eq] at hclosed
  rw [← rcSetMeasure_def] at hopen hclosed
  simp only [measureReal_def, cond_apply hmB1, ENNReal.toReal_mul, ENNReal.toReal_inv] at hopen
  simp only [measureReal_def, cond_apply hmB0, ENNReal.toReal_mul, ENNReal.toReal_inv] at hclosed
  have hinter (b : Bool) :
      {ω : latticeSubgraphEdges d S → Bool | ω e = b} ∩ {ω | setCoord ω e b ∈ A} =
        A ∩ {ω | ω e = b} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨he, hb⟩ ↦ ⟨?_, he⟩, fun ⟨hAω, he⟩ ↦ ⟨he, ?_⟩⟩
    · rwa [show setCoord ω e b = ω by rw [← he, setCoord_self]] at hb
    · rwa [show setCoord ω e b = ω by rw [← he, setCoord_self]]
  rw [hinter true] at hopen; rw [hinter false] at hclosed
  have hsub : U0 ⊆ U1 := fun ω h0 ↦ hA ((setCoord_false_le ω e).trans (le_setCoord_true ω e)) h0
  have hdiff : U1 \ U0 = pivotalSet A e := by ext ω; rfl
  have hmU1 : MeasurableSet U1 :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hmU0 : MeasurableSet U0 :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d S)).symm ▸ trivial
  have hunion_u := measureReal_union (μ := rcSetMeasure d S p q)
    disjoint_sdiff_self_right (hmU1.diff hmU0)
  rw [Set.union_sdiff_cancel hsub, hdiff] at hunion_u
  simp only [measureReal_def, div_eq_inv_mul] at hopen hclosed hunion_u ⊢
  linarith

/-- **Repaired pivotal differential inequality**: for $q \ge 1$, $p \in (0, 1)$, and any
increasing event $A$ on $E(S)$,
$\frac{1}{q}\sum_{e \in E(S)} \mu_{S, p, q}(\mathrm{Piv}_e(A)) \le
\frac{d}{dp}\mu_{S, p, q}(A)$. -/
theorem deriv_rcSetMeasure_real_ge_div_q_sum_pivotal {d : ℕ} (S : Finset (Fin d → ℤ))
    {q p : ℝ} (hq : 1 ≤ q) (hp0 : 0 < p) (hp1 : p < 1)
    {A : Set (latticeSubgraphEdges d S → Bool)} (hA : IsUpperSet A) :
    (1 / q) * ∑ e : latticeSubgraphEdges d S,
        (rcSetMeasure d S p q).real (pivotalSet A e) ≤
      deriv (fun r ↦ (rcSetMeasure d S r q).real A) p := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [deriv_rcSetMeasure_real_eq S hq_pos hp0 hp1 A, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  obtain ⟨hm1, hm0⟩ := rcSetMeasure_real_marginal_bounds S hq hp0 hp1 e
  have hdiff := rcSetMeasure_real_cond_diff_ge_pivotal S hq hp0 hp1 hA e
  have hpref : 1 / q ≤ ((rcSetMeasure d S p q).real {ω | ω e = true} *
      (rcSetMeasure d S p q).real {ω | ω e = false}) / (p * (1 - p)) := by
    have hp_prod : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    rw [div_le_div_iff₀ hq_pos hp_prod]
    have hmul : (p / q) * (1 - p) ≤ (rcSetMeasure d S p q).real {ω | ω e = true} *
        (rcSetMeasure d S p q).real {ω | ω e = false} :=
      mul_le_mul hm1 hm0 (sub_pos.mpr hp1).le (by positivity)
    have hcancel : 1 * (p * (1 - p)) = ((p / q) * (1 - p)) * q := by field_simp [hq_pos.ne']
    rw [hcancel]; exact mul_le_mul_of_nonneg_right hmul hq_pos.le
  exact mul_le_mul hpref hdiff measureReal_nonneg (by positivity)

end PivotalLowerBound

/-! ### Exterior exploration and repaired Lemma 2 -/

section RepairedLemma2

private noncomputable def boxExteriorExploration (d n : ℕ)
    (ω : latticeSubgraphEdges d (boxVertices d n) → Bool) : Finset (Fin d → ℤ) := by
  classical
  exact (boxVertices d n).filter fun z ↦
    ¬ ∃ (hz : z ∈ boxVertices d n) (y : Fin d → ℤ) (hy : y ∈ boxInnerBoundary d n),
      (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Reachable
        ⟨z, hz⟩ ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩

private lemma mem_boxExteriorExploration {d n : ℕ}
    {ω : latticeSubgraphEdges d (boxVertices d n) → Bool} {z : Fin d → ℤ} :
    z ∈ boxExteriorExploration d n ω ↔
      ∃ hz : z ∈ boxVertices d n,
        ∀ (y : Fin d → ℤ) (hy : y ∈ boxInnerBoundary d n),
          ¬ (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Reachable
            ⟨z, hz⟩ ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩ := by
  classical
  simp only [boxExteriorExploration, Finset.mem_filter, not_exists]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun y hy hr ↦ h hz y hy hr⟩,
    fun ⟨hz, h⟩ ↦ ⟨hz, fun hz' y hy hr ↦ h y hy hr⟩⟩

private lemma boxExteriorExploration_subset_sdiff (d n : ℕ)
    (ω : latticeSubgraphEdges d (boxVertices d n) → Bool) :
    boxExteriorExploration d n ω ⊆ boxVertices d n \ boxInnerBoundary d n := by
  intro z hz; obtain ⟨hzB, hno⟩ := mem_boxExteriorExploration.mp hz
  exact Finset.mem_sdiff.mpr ⟨hzB, fun hzI ↦ hno z hzI (Reachable.refl _)⟩

private lemma zero_mem_boxExteriorExploration_iff (d n : ℕ)
    (ω : latticeSubgraphEdges d (boxVertices d n) → Bool) :
    (0 : Fin d → ℤ) ∈ boxExteriorExploration d n ω ↔ ω ∉ rcBoxBoundaryConnEvent d n := by
  simp only [mem_boxExteriorExploration, mem_rcBoxBoundaryConnEvent, not_exists]
  exact ⟨fun ⟨_, h⟩ y hy hr ↦ h y hy hr, fun h ↦ ⟨zero_mem_boxVertices d n, h⟩⟩

private lemma reachable_sup_edge_imp {V : Type*} (H : SimpleGraph V) (u v a b : V)
    (hr : (H ⊔ SimpleGraph.edge u v).Reachable a b) (hnr : ¬ H.Reachable a b) :
    (H.Reachable a u ∧ H.Reachable v b) ∨ (H.Reachable a v ∧ H.Reachable u b) := by
  have hgen : ∀ x y, (H ⊔ SimpleGraph.edge u v).Reachable x y →
      H.Reachable x y ∨
        (H.Reachable x u ∧ H.Reachable v y) ∨ (H.Reachable x v ∧ H.Reachable u y) := by
    intro x y hxy; rw [reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail z w _ hzw ih =>
      rw [sup_adj, SimpleGraph.edge_adj] at hzw
      rcases hzw with hH | ⟨⟨hzu, hwv⟩ | ⟨hzv, hwu⟩, _⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans hH.reachable)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hH.reachable⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hH.reachable⟩)
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨hzu ▸ h1, by rw [hwv]⟩)
        · exact Or.inr (Or.inl ⟨h1, by rw [hwv]⟩)
        · exact Or.inl (hwv.symm ▸ h1)
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨hzv ▸ h1, by rw [hwu]⟩)
        · exact Or.inl (hwu.symm ▸ h1)
        · exact Or.inr (Or.inr ⟨h1, by rw [hwu]⟩)
  exact (hgen a b hr).resolve_left hnr

private lemma multiOpenGraph_setCoord_true_eq_sup_edge {V E : Type*}
    (ends : E → Sym2 V) (ω : E → Bool) (e : E) {u v : V} (he : ends e = s(u, v)) :
    multiOpenGraph ends (setCoord ω e true) = multiOpenGraph ends ω ⊔ SimpleGraph.edge u v := by
  classical
  ext x y; simp only [multiOpenGraph_adj, sup_adj, SimpleGraph.edge_adj]
  refine ⟨fun ⟨hxy, e', he', hω⟩ ↦ ?_, ?_⟩
  · by_cases hee : e' = e
    · subst e'; exact Or.inr ⟨Sym2.eq_iff.mp (he'.symm.trans he), hxy⟩
    · rw [setCoord_of_ne _ true hee] at hω; exact Or.inl ⟨hxy, e', he', hω⟩
  · rintro (⟨hxy, e', he', hω⟩ | ⟨hp, hxy⟩)
    · by_cases hee : e' = e
      · subst e'; exact ⟨hxy, e, he', setCoord_same _ _ _⟩
      · exact ⟨hxy, e', he', by rwa [setCoord_of_ne _ true hee]⟩
    · exact ⟨hxy, e, he.trans (Sym2.eq_iff.mpr hp).symm, setCoord_same _ _ _⟩

private lemma adj_mem_boxVertices_of_mem_sdiff {d n : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ boxVertices d n \ boxInnerBoundary d n) (hadj : (intLatticeGraph d).Adj x y) :
    y ∈ boxVertices d n := by
  rw [Finset.mem_sdiff, mem_boxVertices, mem_boxInnerBoundary] at hx; rw [mem_boxVertices]
  have hstep := intLInfDist_le_add_one_of_adj y hadj
  rw [intLInfDist_self, intLInfDist_comm] at hstep
  have h1 := intLInfDist_triangle (0 : Fin d → ℤ) x y
  rw [intLInfDist_zero_left, intLInfDist_zero_left] at h1; omega

private def boxEdgeOfOriented {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ boxVertices d n \ boxInnerBoundary d n)
    (b : {b : (Fin d → ℤ) × (Fin d → ℤ) // b ∈ intLatticeOrientedBoundary d S}) :
    latticeSubgraphEdges d (boxVertices d n) :=
  have hb := mem_intLatticeOrientedBoundary.mp b.2
  ⟨s(⟨b.1.1, (Finset.mem_sdiff.mp (hS hb.1)).1⟩,
      ⟨b.1.2, adj_mem_boxVertices_of_mem_sdiff (hS hb.1) hb.2.2⟩),
    (mem_latticeSubgraphEdges_mk _ _).mpr hb.2.2⟩

private lemma boxEdgeOfOriented_injective {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ boxVertices d n \ boxInnerBoundary d n) :
    Function.Injective (boxEdgeOfOriented hS) := by
  rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
  have hb₁ := mem_intLatticeOrientedBoundary.mp h₁; have hb₂ := mem_intLatticeOrientedBoundary.mp h₂
  have hs : s(x₁, y₁) = s(x₂, y₂) := by
    simpa [boxEdgeOfOriented] using congrArg (Sym2.map Subtype.val ∘ Subtype.val) heq
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (hb₂.2.1 hb₁.1)

private def embedToBox {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n)
    (e : latticeSubgraphEdges d S) : latticeSubgraphEdges d (boxVertices d n) :=
  ⟨Sym2.map (fun x : S ↦ (⟨x.1, hS x.2⟩ : boxVertices d n)) e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with
    | _ u v => rw [mem_latticeSubgraphEdges_mk] at he; simpa [Sym2.map_mk] using he⟩

private lemma embedToBox_injective {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n) :
    Function.Injective (embedToBox hS) := by
  rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
  exact Subtype.ext (Sym2.map.injective
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)) (congrArg Subtype.val h))

private noncomputable def extendToBox {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n)
    (ω₁ : latticeSubgraphEdges d S → Bool)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) // e ∉ Set.range (embedToBox hS)} → Bool) :
    latticeSubgraphEdges d (boxVertices d n) → Bool := by
  classical
  exact fun e ↦ if he : e ∈ Set.range (embedToBox hS) then ω₁ he.choose else η ⟨e, he⟩

private lemma extendToBox_embed {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n)
    (ω₁ : latticeSubgraphEdges d S → Bool)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) // e ∉ Set.range (embedToBox hS)} → Bool)
    (e₁ : latticeSubgraphEdges d S) : extendToBox hS ω₁ η (embedToBox hS e₁) = ω₁ e₁ := by
  classical
  have he : embedToBox hS e₁ ∈ Set.range (embedToBox hS) := ⟨e₁, rfl⟩
  simp only [extendToBox, he, ↓reduceDIte]
  exact congrArg ω₁ (embedToBox_injective hS he.choose_spec)

private lemma extendToBox_of_notMem {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n)
    (ω₁ : latticeSubgraphEdges d S → Bool)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) // e ∉ Set.range (embedToBox hS)} → Bool)
    (e : latticeSubgraphEdges d (boxVertices d n)) (he : e ∉ Set.range (embedToBox hS)) :
    extendToBox hS ω₁ η e = η ⟨e, he⟩ := by
  classical
  simp only [extendToBox, he, ↓reduceDIte]

private lemma notMem_range_embedToBox {d n : ℕ} {S : Finset (Fin d → ℤ)} (hS : S ⊆ boxVertices d n)
    (e : latticeSubgraphEdges d (boxVertices d n)) {u v : boxVertices d n}
    (he : latticeSubgraphEnds d (boxVertices d n) e = s(u, v)) (hu : u.1 ∉ S) :
    e ∉ Set.range (embedToBox hS) := by
  rintro ⟨⟨e₁, _⟩, rfl⟩; induction e₁ using Sym2.ind with
  | _ p q =>
    simp only [latticeSubgraphEnds_apply, embedToBox, Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hu (congrArg Subtype.val h1 ▸ p.2)
    · exact hu (congrArg Subtype.val h2 ▸ q.2)

private noncomputable def boxSplitEquiv {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ boxVertices d n) :
    (latticeSubgraphEdges d (boxVertices d n) → Bool) ≃
      (latticeSubgraphEdges d S → Bool) ×
        ({e : latticeSubgraphEdges d (boxVertices d n) //
          e ∉ Set.range (embedToBox hS)} → Bool) where
  toFun ω := (fun e ↦ ω (embedToBox hS e), fun e ↦ ω e.1)
  invFun p := extendToBox hS p.1 p.2
  left_inv ω := funext fun e ↦ by
    classical
    dsimp only [extendToBox]; split_ifs with he
    · exact congrArg ω he.choose_spec
    · rfl
  right_inv p := Prod.ext (funext fun e ↦ extendToBox_embed hS p.1 p.2 e)
    (funext fun e ↦ extendToBox_of_notMem hS p.1 p.2 e.1 e.2)

private lemma pivotal_rcBoxBoundaryConnEvent_iff_of_exploration_eq {d n : ℕ}
    {S : Finset (Fin d → ℤ)} (h0S : (0 : Fin d → ℤ) ∈ S)
    (hS : S ⊆ boxVertices d n \ boxInnerBoundary d n)
    (hS_box : S ⊆ boxVertices d n := hS.trans Finset.sdiff_subset)
    {ω : latticeSubgraphEdges d (boxVertices d n) → Bool}
    (hγ : boxExteriorExploration d n ω = S) (e : latticeSubgraphEdges d (boxVertices d n)) :
    ω ∈ pivotalSet (rcBoxBoundaryConnEvent d n) e ↔
      ∃ (b : {b : (Fin d → ℤ) × (Fin d → ℤ) // b ∈ intLatticeOrientedBoundary d S}),
        boxEdgeOfOriented hS b = e ∧
          (fun e₁ ↦ ω (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 b.1.1 := by
  classical
  let Λ := boxVertices d n; let ends := latticeSubgraphEnds d Λ; let H := multiOpenGraph ends ω
  have hnotA : ω ∉ rcBoxBoundaryConnEvent d n :=
    (zero_mem_boxExteriorExploration_iff d n ω).mp (hγ ▸ h0S)
  constructor
  · intro hpiv; obtain ⟨htrue, _⟩ := mem_pivotalSet.mp hpiv
    obtain ⟨u, v, he⟩ : ∃ u v : Λ, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
    obtain ⟨y₀, hy₀, hr_sup⟩ := mem_rcBoxBoundaryConnEvent.mp htrue
    rw [multiOpenGraph_setCoord_true_eq_sup_edge ends ω e he] at hr_sup
    have hnr : ¬ H.Reachable ⟨0, zero_mem_boxVertices d n⟩
        ⟨y₀, boxInnerBoundary_subset_boxVertices d n hy₀⟩ :=
      fun hr ↦ hnotA (mem_rcBoxBoundaryConnEvent.mpr ⟨y₀, hy₀, hr⟩)
    suffices hdir : ∀ (a c : Λ), H.Reachable ⟨0, zero_mem_boxVertices d n⟩ a →
        H.Reachable c ⟨y₀, boxInnerBoundary_subset_boxVertices d n hy₀⟩ → ends e = s(a, c) →
        ∃ (b : {b : (Fin d → ℤ) × (Fin d → ℤ) // b ∈ intLatticeOrientedBoundary d S}),
          boxEdgeOfOriented hS b = e ∧
            (fun e₁ ↦ ω (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 b.1.1 by
      rcases reachable_sup_edge_imp H u v _ _ hr_sup hnr with ⟨h0u, hvy⟩ | ⟨h0v, huy⟩
      · exact hdir u v h0u hvy he
      · exact hdir v u h0v huy (he.trans Sym2.eq_swap)
    intro a c h0a hcy heac
    have hwalk : ∀ w : Λ, H.Reachable ⟨0, zero_mem_boxVertices d n⟩ w →
        w.1 ∈ S ∧ (fun e₁ ↦ ω (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 w.1 := by
      intro w h0w; rw [reachable_iff_reflTransGen] at h0w
      induction h0w with
      | refl => exact ⟨h0S, h0S, h0S, Reachable.refl _⟩
      | @tail p q h0p hpq ih =>
        obtain ⟨hpS, _, _, h0p_S⟩ := ih
        have h0p' : H.Reachable ⟨0, zero_mem_boxVertices d n⟩ p := by
          rw [reachable_iff_reflTransGen]; exact h0p
        have hqS : q.1 ∈ S := by
          rw [← hγ, mem_boxExteriorExploration]
          exact ⟨q.2, fun z hz hrz ↦
            hnotA (mem_rcBoxBoundaryConnEvent.mpr ⟨z, hz, h0p'.trans (hpq.reachable.trans hrz)⟩)⟩
        rcases hpq with ⟨hne, e', he', hω'⟩
        dsimp only [ends] at he'; rw [latticeSubgraphEnds_apply] at he'
        let e₁ : latticeSubgraphEdges d S :=
          ⟨s(⟨p.1, hpS⟩, ⟨q.1, hqS⟩),
            (mem_latticeSubgraphEdges_mk _ _).mpr
              ((mem_latticeSubgraphEdges_mk p q).mp (he' ▸ e'.2))⟩
        have he_eq : embedToBox hS_box e₁ = e' :=
          Subtype.ext (by simp [e₁, embedToBox, Sym2.map_mk, he'])
        have hadj_S : (multiOpenGraph (latticeSubgraphEnds d S)
            (fun e₁ ↦ ω (embedToBox hS_box e₁))).Adj ⟨p.1, hpS⟩ ⟨q.1, hqS⟩ := by
          refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S → Fin d → ℤ) h)),
            e₁, rfl, ?_⟩
          dsimp only; rw [he_eq]; exact hω'
        exact ⟨hqS, h0S, hqS, h0p_S.trans hadj_S.reachable⟩
    obtain ⟨haS, hconn_a⟩ := hwalk a h0a
    have hcS : c.1 ∉ S := by
      rw [← hγ, mem_boxExteriorExploration]; rintro ⟨_, hno⟩; exact hno y₀ hy₀ hcy
    have hbS : (a.1, c.1) ∈ intLatticeOrientedBoundary d S :=
      mem_intLatticeOrientedBoundary.mpr ⟨haS, hcS,
        (mem_latticeSubgraphEdges_mk a c).mp (heac ▸ e.2)⟩
    exact ⟨⟨(a.1, c.1), hbS⟩, Subtype.ext heac.symm, hconn_a⟩
  · rintro ⟨⟨⟨x, y⟩, hb⟩, rfl, _, hxS, h0x⟩
    rw [mem_pivotalSet]; have hb' := mem_intLatticeOrientedBoundary.mp hb
    have hxΛ : x ∈ Λ := hS_box hxS
    have hyΛ : y ∈ Λ := adj_mem_boxVertices_of_mem_sdiff (hS hxS) hb'.2.2
    refine ⟨?_, fun hmem ↦
      hnotA (isUpperSet_rcBoxBoundaryConnEvent d n (setCoord_false_le ω _) hmem)⟩
    obtain ⟨z, hz, hyz⟩ : ∃ (z : Fin d → ℤ) (hz : z ∈ boxInnerBoundary d n),
        H.Reachable ⟨y, hyΛ⟩ ⟨z, boxInnerBoundary_subset_boxVertices d n hz⟩ := by
      by_contra! hno; exact (hγ.symm ▸ hb'.2.1 : y ∉ boxExteriorExploration d n ω)
        (mem_boxExteriorExploration.mpr ⟨hyΛ, hno⟩)
    have h0x_Λ : H.Reachable ⟨0, zero_mem_boxVertices d n⟩ ⟨x, hxΛ⟩ := by
      generalize hs₀ : (⟨0, h0S⟩ : S) = s₀ at h0x; generalize hs₁ : (⟨x, hxS⟩ : S) = s₁ at h0x
      have hs₀' : (⟨s₀.1, hS_box s₀.2⟩ : Λ) = ⟨0, zero_mem_boxVertices d n⟩ := by rw [← hs₀]
      have hs₁' : (⟨s₁.1, hS_box s₁.2⟩ : Λ) = ⟨x, hxΛ⟩ := by rw [← hs₁]
      rw [← hs₀', ← hs₁']; clear hs₀ hs₁ hs₀' hs₁'
      rw [reachable_iff_reflTransGen] at h0x ⊢
      induction h0x with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q _ hpq ih =>
        rcases hpq with ⟨hne, e₁, he₁, hω₁⟩
        refine ih.tail ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : Λ → Fin d → ℤ) h)),
          embedToBox hS_box e₁, ?_, hω₁⟩
        change Sym2.map (fun x : S ↦ (⟨x.1, hS_box x.2⟩ : Λ)) e₁.1 = _
        rw [latticeSubgraphEnds_apply] at he₁; rw [he₁, Sym2.map_mk]
    rw [mem_rcBoxBoundaryConnEvent,
      multiOpenGraph_setCoord_true_eq_sup_edge ends ω (boxEdgeOfOriented hS ⟨(x, y), hb⟩) rfl]
    refine ⟨z, hz, (h0x_Λ.mono le_sup_left).trans ?_⟩
    have hadj_xy : (H ⊔ SimpleGraph.edge ⟨x, hxΛ⟩ ⟨y, hyΛ⟩).Adj ⟨x, hxΛ⟩ ⟨y, hyΛ⟩ :=
      (sup_adj (x := H) (y := SimpleGraph.edge ⟨x, hxΛ⟩ ⟨y, hyΛ⟩) _ _).mpr
        (Or.inr ⟨by simp, fun h ↦ hb'.2.2.ne (congrArg Subtype.val h)⟩)
    exact hadj_xy.reachable.trans (hyz.mono le_sup_left)

private lemma closed_crossing_of_exploration_eq {d n : ℕ} {S : Finset (Fin d → ℤ)}
    {ω : latticeSubgraphEdges d (boxVertices d n) → Bool} (hγ : boxExteriorExploration d n ω = S)
    (e : latticeSubgraphEdges d (boxVertices d n)) {u v : boxVertices d n}
    (he : latticeSubgraphEnds d (boxVertices d n) e = s(u, v))
    (huS : u.1 ∈ S) (hvS : v.1 ∉ S) : ω e = false := by
  by_contra hopen; have htrue : ω e = true := Bool.eq_true_of_not_eq_false hopen
  obtain ⟨z, hz, hvz⟩ : ∃ (z : Fin d → ℤ) (hz : z ∈ boxInnerBoundary d n),
      (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Reachable
        v ⟨z, boxInnerBoundary_subset_boxVertices d n hz⟩ := by
    by_contra! hno; exact (hγ.symm ▸ hvS : v.1 ∉ boxExteriorExploration d n ω)
      (mem_boxExteriorExploration.mpr ⟨v.2, hno⟩)
  have hadj : (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω).Adj u v :=
    ⟨fun h ↦ hvS (congrArg Subtype.val h ▸ huS), e, he, htrue⟩
  exact (mem_boxExteriorExploration.mp (hγ.symm ▸ huS : u.1 ∈ boxExteriorExploration d n ω)).2
    z hz (hadj.reachable.trans hvz)

private lemma boxExteriorExploration_extendToBox_iff {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ boxVertices d n \ boxInnerBoundary d n)
    (hS_box : S ⊆ boxVertices d n := hS.trans Finset.sdiff_subset)
    (ω₁ : latticeSubgraphEdges d S → Bool)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) //
      e ∉ Set.range (embedToBox hS_box)} → Bool) :
    boxExteriorExploration d n (extendToBox hS_box ω₁ η) = S ↔
      boxExteriorExploration d n (extendToBox hS_box (fun _ ↦ false) η) = S := by
  suffices hgen : ∀ (ωa ωb : latticeSubgraphEdges d S → Bool),
      boxExteriorExploration d n (extendToBox hS_box ωa η) = S →
      boxExteriorExploration d n (extendToBox hS_box ωb η) = S from
    ⟨hgen ω₁ (fun _ ↦ false), hgen (fun _ ↦ false) ω₁⟩
  intro ωa ωb hγa
  let ω_a := extendToBox hS_box ωa η; let ω_b := extendToBox hS_box ωb η
  let Hb := multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω_b
  have hno_cross : ∀ u v : boxVertices d n, Hb.Adj u v → (u.1 ∈ S ↔ v.1 ∈ S) := by
    intro u v ⟨_, e, he, hopen⟩
    by_cases hr : e ∈ Set.range (embedToBox hS_box)
    · obtain ⟨⟨e₁, _⟩, rfl⟩ := hr
      induction e₁ using Sym2.ind with
      | _ p q =>
        simp only [latticeSubgraphEnds_apply, embedToBox, Sym2.map_mk] at he
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [congrArg Subtype.val h1.symm, congrArg Subtype.val h2.symm, p.2, q.2]
        · simp [congrArg Subtype.val h2.symm, congrArg Subtype.val h1.symm, p.2, q.2]
    · have hopen_a : ω_a e = true := by
        simpa [ω_a, ω_b, extendToBox_of_notMem hS_box _ η e hr] using hopen
      refine ⟨fun huS ↦ ?_, fun hvS ↦ ?_⟩
      · by_contra hvS; have hcl := closed_crossing_of_exploration_eq hγa e he huS hvS
        change ω_a e = false at hcl; rw [hcl] at hopen_a; cases hopen_a
      · by_contra huS
        have hcl := closed_crossing_of_exploration_eq hγa e (he.trans Sym2.eq_swap) hvS huS
        change ω_a e = false at hcl; rw [hcl] at hopen_a; cases hopen_a
  have hstay : ∀ p q : boxVertices d n, Hb.Reachable p q → p.1 ∈ S → q.1 ∈ S := by
    intro p q hpq hpS; rw [reachable_iff_reflTransGen] at hpq
    induction hpq with
    | refl => exact hpS
    | @tail a b _ hab ih => exact (hno_cross a b hab).mp ih
  ext z; simp only [mem_boxExteriorExploration]
  constructor
  · rintro ⟨hzB, hno⟩; by_contra hzS
    obtain ⟨y, hy, hry⟩ : ∃ (y : Fin d → ℤ) (hy : y ∈ boxInnerBoundary d n),
        (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) ω_a).Reachable
          ⟨z, hzB⟩ ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩ := by
      by_contra! hno_a; exact (hγa.symm ▸ hzS : z ∉ boxExteriorExploration d n ω_a)
        (mem_boxExteriorExploration.mpr ⟨hzB, hno_a⟩)
    refine hno y hy ?_
    generalize hy_pt : (⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩ : boxVertices d n) = yv
      at hry
    have hy_notS : yv.1 ∉ S := by
      rw [← hy_pt]; exact fun hyS ↦ (Finset.mem_sdiff.mp (hS hyS)).2 hy
    clear hy_pt; rw [reachable_iff_reflTransGen] at hry ⊢
    induction hry with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      rcases hpq with ⟨hne', e', he', hω'⟩
      have hr' := notMem_range_embedToBox hS_box e' (he'.trans Sym2.eq_swap) hy_notS
      have hω'_b : ω_b e' = true := by
        simpa [ω_a, ω_b, extendToBox_of_notMem hS_box _ η e' hr'] using hω'
      have hp_notS : p.1 ∉ S :=
        fun hpS ↦ hy_notS ((hno_cross p q ⟨hne', e', he', hω'_b⟩).mp hpS)
      exact (ih hp_notS).tail ⟨hne', e', he', hω'_b⟩
  · intro hzS; refine ⟨hS_box hzS, fun y hy hr ↦ ?_⟩
    exact (fun hyS ↦ (Finset.mem_sdiff.mp (hS hyS)).2 hy)
      (hstay ⟨z, hS_box hzS⟩ ⟨y, boxInnerBoundary_subset_boxVertices d n hy⟩ hr hzS)

private noncomputable def outCompCount {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS_box : S ⊆ boxVertices d n)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) //
      e ∉ Set.range (embedToBox hS_box)} → Bool) : ℕ :=
  Nat.card ((multiOpenGraph (latticeSubgraphEnds d (boxVertices d n))
    (extendToBox hS_box (fun _ ↦ false) η)).induce
    {u : boxVertices d n | u.1 ∉ S}).ConnectedComponent

private lemma weightedFKWeight_extendToBox_of_exploration_eq {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS_box : S ⊆ boxVertices d n) (q p : ℝ) (ω₁ : latticeSubgraphEdges d S → Bool)
    (η : {e : latticeSubgraphEdges d (boxVertices d n) //
      e ∉ Set.range (embedToBox hS_box)} → Bool)
    (hγ : boxExteriorExploration d n (extendToBox hS_box ω₁ η) = S) :
    weightedFKWeight (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p)
        (extendToBox hS_box ω₁ η) =
      weightedFKWeight (latticeSubgraphEnds d S) q (fun _ ↦ p) ω₁ *
        ((∏ e : {e : latticeSubgraphEdges d (boxVertices d n) //
            e ∉ Set.range (embedToBox hS_box)}, if η e then p else 1 - p) *
          q ^ outCompCount hS_box η) := by
  classical
  let Λ := boxVertices d n
  let ends_n := latticeSubgraphEnds d Λ; let ends_S := latticeSubgraphEnds d S
  let ω := extendToBox hS_box ω₁ η; let H := multiOpenGraph ends_n ω
  let H₀ := multiOpenGraph ends_n (extendToBox hS_box (fun _ ↦ false) η)
  let H₁ := multiOpenGraph ends_S ω₁
  have hno_cross : ∀ u v : Λ, H.Adj u v → (u.1 ∈ S ↔ v.1 ∈ S) := by
    intro u v ⟨_, e, he, hopen⟩
    refine ⟨fun huS ↦ ?_, fun hvS ↦ ?_⟩
    · by_contra hvS; have hcl := closed_crossing_of_exploration_eq hγ e he huS hvS
      change ω e = false at hcl; rw [hcl] at hopen; cases hopen
    · by_contra huS
      have hcl := closed_crossing_of_exploration_eq hγ e (he.trans Sym2.eq_swap) hvS huS
      change ω e = false at hcl; rw [hcl] at hopen; cases hopen
  let toCC : (H.induce {u : Λ | u.1 ∈ S}).ConnectedComponent ⊕
      (H.induce {u : Λ | u.1 ∉ S}).ConnectedComponent → H.ConnectedComponent :=
    fun
      | Sum.inl c => Quot.lift (fun u ↦ H.connectedComponentMk u.1)
          (fun _ _ hr ↦ ConnectedComponent.sound (hr.map ⟨Subtype.val, fun h ↦ h⟩)) c
      | Sum.inr c => Quot.lift (fun u ↦ H.connectedComponentMk u.1)
          (fun _ _ hr ↦ ConnectedComponent.sound (hr.map ⟨Subtype.val, fun h ↦ h⟩)) c
  let invCC : H.ConnectedComponent →
      (H.induce {u : Λ | u.1 ∈ S}).ConnectedComponent ⊕
        (H.induce {u : Λ | u.1 ∉ S}).ConnectedComponent :=
    Quot.lift (fun u : Λ ↦
      if hu : u.1 ∈ S then Sum.inl ((H.induce {u : Λ | u.1 ∈ S}).connectedComponentMk ⟨u, hu⟩)
      else Sum.inr ((H.induce {u : Λ | u.1 ∉ S}).connectedComponentMk ⟨u, hu⟩))
      (fun u v hr ↦ by
        rw [reachable_iff_reflTransGen] at hr
        induction hr with
        | refl => rfl
        | @tail a b _ hab ih =>
          by_cases ha : a.1 ∈ S
          · have hb : b.1 ∈ S := (hno_cross a b hab).mp ha
            simp only [ha, hb, ↓reduceDIte] at ih ⊢
            exact ih.trans (congrArg Sum.inl (ConnectedComponent.sound (show
              (H.induce {u : Λ | u.1 ∈ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable))
          · have hb : b.1 ∉ S := fun hb' ↦ ha ((hno_cross a b hab).mpr hb')
            simp only [ha, hb, ↓reduceDIte] at ih ⊢
            exact ih.trans (congrArg Sum.inr (ConnectedComponent.sound (show
              (H.induce {u : Λ | u.1 ∉ S}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable)))
  have hcard_split : multiComponentCount ends_n ω =
      Nat.card (H.induce {u : Λ | u.1 ∈ S}).ConnectedComponent +
        Nat.card (H.induce {u : Λ | u.1 ∉ S}).ConnectedComponent := by
    rw [multiComponentCount_def, ← Nat.card_sum]
    refine (Nat.card_congr
      { toFun := toCC, invFun := invCC
        left_inv := fun
          | Sum.inl c => c.ind fun u ↦ by
            change (if h : u.1.1 ∈ S then
              Sum.inl ((H.induce {u : Λ | u.1 ∈ S}).connectedComponentMk ⟨u.1, h⟩)
              else _) = Sum.inl _; split_ifs with h <;> first | rfl | exact absurd u.2 h
          | Sum.inr c => c.ind fun u ↦ by
            change (if h : u.1.1 ∈ S then _ else
              Sum.inr ((H.induce {u : Λ | u.1 ∉ S}).connectedComponentMk ⟨u.1, h⟩)) = Sum.inr _
            split_ifs with h <;> first | rfl | exact absurd h u.2
        right_inv := fun c => c.ind fun u ↦ by
          change toCC (if hu : u.1 ∈ S then
            Sum.inl ((H.induce {u : Λ | u.1 ∈ S}).connectedComponentMk ⟨u, hu⟩)
            else Sum.inr ((H.induce {u : Λ | u.1 ∉ S}).connectedComponentMk ⟨u, hu⟩)) =
            H.connectedComponentMk u
          split_ifs <;> rfl }).symm
  have hiso_in : H₁ ≃g H.induce {u : Λ | u.1 ∈ S} :=
    { toFun := fun s ↦ ⟨⟨s.1, hS_box s.2⟩, s.2⟩, invFun := fun u ↦ ⟨u.1.1, u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b; simp only [H₁, H, induce_adj, multiOpenGraph_adj]
        constructor
        · rintro ⟨hne, e, he, hωe⟩
          dsimp only [ends_n] at he; rw [latticeSubgraphEnds_apply] at he
          let e₁ : latticeSubgraphEdges d S :=
            ⟨s(a, b), (mem_latticeSubgraphEdges_mk a b).mpr
              ((mem_latticeSubgraphEdges_mk (⟨a.1, hS_box a.2⟩ : Λ)
                ⟨b.1, hS_box b.2⟩).mp (he ▸ e.2))⟩
          have he₁_eq : embedToBox hS_box e₁ = e :=
            Subtype.ext (by simp [e₁, embedToBox, Sym2.map_mk, he])
          refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S → Fin d → ℤ) h)),
            e₁, rfl, ?_⟩
          rw [← extendToBox_embed hS_box ω₁ η e₁, he₁_eq]; exact hωe
        · rintro ⟨hne, e₁, he₁, hω₁⟩
          refine ⟨fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), embedToBox hS_box e₁, ?_, ?_⟩
          · dsimp only [ends_n, ends_S] at he₁ ⊢
            rw [latticeSubgraphEnds_apply] at he₁ ⊢; simp [embedToBox, he₁, Sym2.map_mk]
          · exact (extendToBox_embed hS_box ω₁ η e₁).trans hω₁ }
  have hiso_out : H.induce {u : Λ | u.1 ∉ S} ≃g H₀.induce {u : Λ | u.1 ∉ S} :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b; simp only [H, H₀, induce_adj, multiOpenGraph_adj]
        refine ⟨fun ⟨hne, e, he, hωe⟩ ↦ ⟨hne, e, he, ?_⟩,
          fun ⟨hne, e, he, hωe⟩ ↦ ⟨hne, e, he, ?_⟩⟩
        all_goals
          have hr := notMem_range_embedToBox hS_box e he a.2
          simpa [ω, extendToBox_of_notMem hS_box _ η e hr] using hωe }
  have hcomp_in : Nat.card (H.induce {u : Λ | u.1 ∈ S}).ConnectedComponent =
      multiComponentCount ends_S ω₁ := by
    rw [multiComponentCount_def]; exact (Nat.card_congr hiso_in.connectedComponentEquiv).symm
  have hcomp_out : Nat.card (H.induce {u : Λ | u.1 ∉ S}).ConnectedComponent =
      outCompCount hS_box η := Nat.card_congr hiso_out.connectedComponentEquiv
  have hprod_split : (∏ e : latticeSubgraphEdges d Λ, if ω e then p else 1 - p) =
      (∏ e₁ : latticeSubgraphEdges d S, if ω₁ e₁ then p else 1 - p) *
        (∏ e : {e : latticeSubgraphEdges d Λ // e ∉ Set.range (embedToBox hS_box)},
          if η e then p else 1 - p) := by
    let R := Set.range (embedToBox hS_box)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ R)]
    congr 1
    · refine (Finset.prod_bij (fun e₁ _ ↦ embedToBox hS_box e₁)
        (fun e₁ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₁, rfl⟩⟩)
        (fun _ _ _ _ h ↦ embedToBox_injective hS_box h)
        (fun e he ↦ by
          obtain ⟨e₁, rfl⟩ := (Finset.mem_filter.mp he).2; exact ⟨e₁, Finset.mem_univ _, rfl⟩)
        (fun e₁ _ ↦ by simp only [ω, extendToBox_embed])).symm
    · exact (Finset.prod_bij
        (fun (e : {e : latticeSubgraphEdges d Λ // e ∉ R}) _ ↦ e.1)
        (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
        (fun e _ ↦ by simp only [ω, extendToBox_of_notMem hS_box ω₁ η e.1 e.2, Subtype.eta])).symm
  rw [weightedFKWeight_def, weightedFKWeight_def, hcard_split, hcomp_in, hcomp_out,
    pow_add, hprod_split]; ring

private lemma rcBoxMeasure_real_conn_inter_exploration_eq {d n : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ boxVertices d n \ boxInnerBoundary d n)
    (hS_box : S ⊆ boxVertices d n := hS.trans Finset.sdiff_subset)
    {q p : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) (x : Fin d → ℤ) :
    (rcBoxMeasure d n p q).real
        ({ω | (fun e₁ ↦ ω (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 x} ∩
          {ω | boxExteriorExploration d n ω = S}) =
      (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 x) *
        (rcBoxMeasure d n p q).real {ω | boxExteriorExploration d n ω = S} := by
  classical
  have hZn_pos : 0 < weightedFKPartition (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p) :=
    weightedFKPartition_pos _ hq (fun _ ↦ hp)
  have hZS_pos : 0 < weightedFKPartition (latticeSubgraphEnds d S) q (fun _ ↦ p) :=
    weightedFKPartition_pos _ hq (fun _ ↦ hp)
  let E_out := {e : latticeSubgraphEdges d (boxVertices d n) // e ∉ Set.range (embedToBox hS_box)}
  let _ : Fintype E_out := Fintype.ofFinite E_out
  set C_out : (E_out → Bool) → ℝ := fun η ↦
    if boxExteriorExploration d n (extendToBox hS_box (fun _ ↦ false) η) = S then
      (∏ e : E_out, if η e then p else 1 - p) * q ^ outCompCount hS_box η
    else 0 with hC_out_def
  have hfact (ω₁ : latticeSubgraphEdges d S → Bool) (η : E_out → Bool) :
      ({ω | boxExteriorExploration d n ω = S} : Set _).indicator
          (weightedFKWeight (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p))
          (extendToBox hS_box ω₁ η) =
        weightedFKWeight (latticeSubgraphEnds d S) q (fun _ ↦ p) ω₁ * C_out η := by
    by_cases hη : boxExteriorExploration d n (extendToBox hS_box (fun _ ↦ false) η) = S
    · have hη₁ : boxExteriorExploration d n (extendToBox hS_box ω₁ η) = S :=
        (boxExteriorExploration_extendToBox_iff hS hS_box ω₁ η).mpr hη
      rw [Set.indicator_of_mem hη₁, hC_out_def]; dsimp only; simp only [hη, ↓reduceIte]
      rw [weightedFKWeight_extendToBox_of_exploration_eq hS_box q p ω₁ η hη₁]
      congr 2; exact Finset.prod_congr
        (congrArg (@Finset.univ E_out) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
    · have hη₁ : extendToBox hS_box ω₁ η ∉ ({ω | boxExteriorExploration d n ω = S} : Set _) :=
        fun h ↦ hη ((boxExteriorExploration_extendToBox_iff hS hS_box ω₁ η).mp h)
      rw [Set.indicator_of_notMem hη₁, hC_out_def]
      dsimp only; simp only [hη, ↓reduceIte, mul_zero]
  have hsum_γ : (∑ ω : latticeSubgraphEdges d (boxVertices d n) → Bool,
      ({ω' | boxExteriorExploration d n ω' = S} : Set _).indicator
        (weightedFKWeight (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p)) ω) =
      weightedFKPartition (latticeSubgraphEnds d S) q (fun _ ↦ p) *
        ∑ η : E_out → Bool, C_out η := by
    rw [← (boxSplitEquiv hS_box).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [boxSplitEquiv, Equiv.coe_fn_symm_mk, hfact, ← Finset.mul_sum, ← Finset.sum_mul,
      weightedFKPartition_def]; rfl
  let E_inter : Set (latticeSubgraphEdges d (boxVertices d n) → Bool) :=
    {ω' | (fun e₁ ↦ ω' (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 x} ∩
      {ω' | boxExteriorExploration d n ω' = S}
  have hsum_inter : (∑ ω : latticeSubgraphEdges d (boxVertices d n) → Bool,
      E_inter.indicator
        (weightedFKWeight (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p)) ω) =
      (∑ ω₁ : latticeSubgraphEdges d S → Bool,
        (rcSetConnEvent d S 0 x).indicator
          (weightedFKWeight (latticeSubgraphEnds d S) q (fun _ ↦ p)) ω₁) *
        ∑ η : E_out → Bool, C_out η := by
    rw [← (boxSplitEquiv hS_box).symm.sum_comp, Fintype.sum_prod_type]
    have hterm (ω₁ : latticeSubgraphEdges d S → Bool) (η : E_out → Bool) :
        E_inter.indicator
          (weightedFKWeight (latticeSubgraphEnds d (boxVertices d n)) q (fun _ ↦ p))
          (extendToBox hS_box ω₁ η) =
          (rcSetConnEvent d S 0 x).indicator
            (weightedFKWeight (latticeSubgraphEnds d S) q (fun _ ↦ p)) ω₁ * C_out η := by
      have hmem12 : extendToBox hS_box ω₁ η ∈ E_inter ↔
          ω₁ ∈ rcSetConnEvent d S 0 x ∧
            extendToBox hS_box ω₁ η ∈ {ω' | boxExteriorExploration d n ω' = S} := by
        simp only [E_inter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [funext fun e₁ ↦ extendToBox_embed hS_box ω₁ η e₁]
      by_cases h1 : ω₁ ∈ rcSetConnEvent d S 0 x
      · rw [Set.indicator_of_mem h1, ← hfact ω₁ η]
        by_cases h2 : extendToBox hS_box ω₁ η ∈ {ω' | boxExteriorExploration d n ω' = S}
        · rw [Set.indicator_of_mem (hmem12.mpr ⟨h1, h2⟩), Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem (fun h ↦ h2 (hmem12.mp h).2), Set.indicator_of_notMem h2]
      · rw [Set.indicator_of_notMem h1, zero_mul,
          Set.indicator_of_notMem (fun h ↦ h1 (hmem12.mp h).1)]
    simp_rw [boxSplitEquiv, Equiv.coe_fn_symm_mk, hterm, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
  change _ = (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 x) *
    (rcBoxMeasure d n p q).real {ω | boxExteriorExploration d n ω = S}
  rw [rcBoxMeasure_def d n p q, rcSetMeasure_def, rcSetMeasure_def,
    weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp),
    weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp),
    weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp), hsum_inter, hsum_γ]
  field_simp [hZn_pos.ne', hZS_pos.ne']

/-- **Repaired Lemma 2 (box-crossing differential inequality)**: for $q \ge 1$ and
$p \in (\tilde{p}_c(q), 1)$,
$\frac{1}{qp}\bigl(1 - \mu_{\Lambda_n, p, q}(0 \overset{\Lambda_n}{\leftrightarrow}
\partial \Lambda_n)\bigr) \le
\frac{d}{dp}\mu_{\Lambda_n, p, q}(0 \overset{\Lambda_n}{\leftrightarrow}
\partial \Lambda_n)$. -/
theorem box_crossing_deriv_ge {d n : ℕ} {q p : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Ioo 0 1)
    (hgt : rcTildeCritProb d q < p) :
    (1 / (q * p)) * (1 - (rcBoxMeasure d n p q).real (rcBoxBoundaryConnEvent d n)) ≤
      deriv (fun r ↦ (rcBoxMeasure d n r q).real (rcBoxBoundaryConnEvent d n)) p := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  let Λ := boxVertices d n; let A := rcBoxBoundaryConnEvent d n
  let _ : IsProbabilityMeasure (rcBoxMeasure d n p q) :=
    isProbabilityMeasure_rcBoxMeasure hq_pos hp_icc
  have hm_top (E : Set (latticeSubgraphEdges d Λ → Bool)) : MeasurableSet E :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d Λ)).symm ▸ trivial
  have hstep1 := deriv_rcSetMeasure_real_ge_div_q_sum_pivotal Λ hq hp.1 hp.2
    (isUpperSet_rcBoxBoundaryConnEvent d n)
  let 𝒮 : Finset (Finset (Fin d → ℤ)) :=
    (Λ \ boxInnerBoundary d n).powerset.filter fun S ↦ (0 : Fin d → ℤ) ∈ S
  have hAc_part : Aᶜ = ⋃ S ∈ 𝒮, {ω | boxExteriorExploration d n ω = S} := by
    ext ω; dsimp only [A]
    simp only [Set.mem_compl_iff, Set.mem_iUnion, 𝒮, Finset.mem_filter,
      Finset.mem_powerset, Set.mem_ofPred_eq]
    rw [← zero_mem_boxExteriorExploration_iff]
    exact ⟨fun h0 ↦ ⟨boxExteriorExploration d n ω, ⟨boxExteriorExploration_subset_sdiff d n ω, h0⟩,
      rfl⟩, by rintro ⟨S, ⟨_, h0S⟩, rfl⟩; exact h0S⟩
  have hdisj : (𝒮 : Set (Finset (Fin d → ℤ))).PairwiseDisjoint
      fun S ↦ {ω | boxExteriorExploration d n ω = S} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hpiv_ge : ∑ e : latticeSubgraphEdges d Λ, (rcBoxMeasure d n p q).real (pivotalSet A e) ≥
      ∑ S ∈ 𝒮, ∑ e : latticeSubgraphEdges d Λ,
        (rcBoxMeasure d n p q).real (pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S}) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun e _ ↦ ?_
    have hunion : pivotalSet A e ∩ Aᶜ =
        ⋃ S ∈ 𝒮, (pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S}) := by
      rw [hAc_part, Set.inter_iUnion₂]
    have hdisj_e : (𝒮 : Set (Finset (Fin d → ℤ))).PairwiseDisjoint
        fun S ↦ pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S} :=
      fun S₁ h₁ S₂ h₂ hne ↦ Set.disjoint_of_subset_right Set.inter_subset_right
        (Set.disjoint_of_subset_left Set.inter_subset_right (hdisj h₁ h₂ hne))
    have hmeas_sum := measureReal_biUnion_finset (μ := rcBoxMeasure d n p q) hdisj_e
      (fun S _ ↦ hm_top _) (fun _ _ ↦ measure_ne_top _ _)
    rw [← hmeas_sum, ← hunion]; exact measureReal_mono Set.inter_subset_left
  have hS_sum : ∀ S ∈ 𝒮, ∑ e : latticeSubgraphEdges d Λ,
      (rcBoxMeasure d n p q).real (pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S}) =
      (1 / p) * rcPhi d p q S *
        (rcBoxMeasure d n p q).real {ω | boxExteriorExploration d n ω = S} := by
    intro S hSmem; obtain ⟨hS_pow, h0S⟩ := Finset.mem_filter.mp hSmem
    have hS : S ⊆ Λ \ boxInnerBoundary d n := Finset.mem_powerset.mp hS_pow
    have hS_box : S ⊆ Λ := hS.trans Finset.sdiff_subset
    let B_S : Finset (latticeSubgraphEdges d Λ) := Finset.univ.image (boxEdgeOfOriented hS)
    have hsub_sum : ∑ e : latticeSubgraphEdges d Λ,
        (rcBoxMeasure d n p q).real (pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S}) =
        ∑ e ∈ B_S, (rcBoxMeasure d n p q).real
          (pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S}) := by
      symm; refine Finset.sum_subset (Finset.subset_univ B_S) fun e _ henot ↦ ?_
      have hemp : pivotalSet A e ∩ {ω | boxExteriorExploration d n ω = S} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hpiv hγ
        obtain ⟨b, hb_eq, _⟩ :=
          (pivotal_rcBoxBoundaryConnEvent_iff_of_exploration_eq h0S hS hS_box hγ e).mp hpiv
        exact henot (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb_eq⟩)
      rw [hemp, measureReal_empty]
    rw [hsub_sum, Finset.sum_image (fun _ _ _ _ h ↦ boxEdgeOfOriented_injective hS h)]
    have hterm_b (b : {b : (Fin d → ℤ) × (Fin d → ℤ) // b ∈ intLatticeOrientedBoundary d S}) :
        (rcBoxMeasure d n p q).real
            (pivotalSet A (boxEdgeOfOriented hS b) ∩ {ω | boxExteriorExploration d n ω = S}) =
          (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 b.1.1) *
            (rcBoxMeasure d n p q).real {ω | boxExteriorExploration d n ω = S} := by
      have hev_eq : pivotalSet A (boxEdgeOfOriented hS b) ∩
          {ω | boxExteriorExploration d n ω = S} =
          {ω | (fun e₁ ↦ ω (embedToBox hS_box e₁)) ∈ rcSetConnEvent d S 0 b.1.1} ∩
            {ω | boxExteriorExploration d n ω = S} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hpiv, hγ⟩ ↦ ⟨?_, hγ⟩, fun ⟨hconn, hγ⟩ ↦ ⟨?_, hγ⟩⟩
        · obtain ⟨b', hb'_eq, hconn⟩ :=
            (pivotal_rcBoxBoundaryConnEvent_iff_of_exploration_eq h0S hS hS_box hγ _).mp hpiv
          rwa [← boxEdgeOfOriented_injective hS hb'_eq]
        · exact (pivotal_rcBoxBoundaryConnEvent_iff_of_exploration_eq h0S hS hS_box hγ _).mpr
            ⟨b, rfl, hconn⟩
      rw [hev_eq]; exact rcBoxMeasure_real_conn_inter_exploration_eq hS hS_box hq_pos hp_icc b.1.1
    simp_rw [hterm_b, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort (intLatticeOrientedBoundary d S)
      (fun b ↦ (rcSetMeasure d S p q).real (rcSetConnEvent d S 0 b.1)), rcPhi_def]
    field_simp [hp.1.ne']
  have htot : (1 / p) * (1 - (rcBoxMeasure d n p q).real A) ≤
      ∑ e : latticeSubgraphEdges d Λ, (rcBoxMeasure d n p q).real (pivotalSet A e) := by
    have hAc_meas : 1 - (rcBoxMeasure d n p q).real A =
        ∑ S ∈ 𝒮, (rcBoxMeasure d n p q).real {ω | boxExteriorExploration d n ω = S} := by
      rw [← probReal_compl_eq_one_sub (hm_top A), hAc_part]
      exact measureReal_biUnion_finset (μ := rcBoxMeasure d n p q) hdisj
        (fun S _ ↦ hm_top _) (fun _ _ ↦ measure_ne_top _ _)
    rw [hAc_meas, Finset.mul_sum]; refine (Finset.sum_le_sum fun S hSmem ↦ ?_).trans hpiv_ge
    rw [hS_sum S hSmem]
    have h1 := mul_le_mul_of_nonneg_left
      (rcPhi_ge_one_of_gt_rcTildeCritProb hp_icc hgt (Finset.mem_filter.mp hSmem).2)
      (one_div_nonneg.mpr hp.1.le)
    rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 measureReal_nonneg
  calc (1 / (q * p)) * (1 - (rcBoxMeasure d n p q).real A)
      = (1 / q) * ((1 / p) * (1 - (rcBoxMeasure d n p q).real A)) := by ring
    _ ≤ (1 / q) * ∑ e : latticeSubgraphEdges d Λ, (rcBoxMeasure d n p q).real (pivotalSet A e) :=
        mul_le_mul_of_nonneg_left htot (one_div_nonneg.mpr hq_pos.le)
    _ ≤ deriv (fun r ↦ (rcBoxMeasure d n r q).real A) p := hstep1
end RepairedLemma2

/-! ### Exact $d = 1, n = 1, q = 2$ calculations and errata counterexamples -/

section ErrataCounterexamples

private def boxOneOneVert (k : Fin 3) : boxVertices 1 1 :=
  ⟨fun _ ↦ (k.1 : ℤ) - 1, by
    rw [mem_boxVertices, intLInfNorm_le_iff]; intro i; fin_cases i; fin_cases k <;> decide⟩

private def boxOneOneEdgeL : latticeSubgraphEdges 1 (boxVertices 1 1) :=
  ⟨s(boxOneOneVert 0, boxOneOneVert 1), by
    rw [mem_latticeSubgraphEdges_mk, intLatticeGraph_adj_iff_exists_unique_coord]
    exact ⟨0, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim, by decide⟩⟩

private def boxOneOneEdgeR : latticeSubgraphEdges 1 (boxVertices 1 1) :=
  ⟨s(boxOneOneVert 1, boxOneOneVert 2), by
    rw [mem_latticeSubgraphEdges_mk, intLatticeGraph_adj_iff_exists_unique_coord]
    exact ⟨0, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim, by decide⟩⟩

private lemma boxOneOneEdgeL_ne_edgeR : boxOneOneEdgeL ≠ boxOneOneEdgeR := by
  intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    exact absurd (congrArg (fun u : boxVertices 1 1 ↦ u.1 0) h) (by decide)

private lemma boxOneOneVert_cases (u : boxVertices 1 1) :
    u = boxOneOneVert 0 ∨ u = boxOneOneVert 1 ∨ u = boxOneOneVert 2 := by
  have hu := intLInfNorm_le_iff.mp (mem_boxVertices.mp u.2) 0
  have hval : u.1 0 = -1 ∨ u.1 0 = 0 ∨ u.1 0 = 1 := by omega
  rcases hval with h | h | h
  · left; apply Subtype.ext; ext i; fin_cases i; simpa [boxOneOneVert] using h
  · right; left; apply Subtype.ext; ext i; fin_cases i; simpa [boxOneOneVert] using h
  · right; right; apply Subtype.ext; ext i; fin_cases i; simpa [boxOneOneVert] using h

private lemma boxOneOneEdge_cases (e : latticeSubgraphEdges 1 (boxVertices 1 1)) :
    e = boxOneOneEdgeL ∨ e = boxOneOneEdgeR := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v =>
    have hadj := (mem_latticeSubgraphEdges_mk u v).mp he
    have hstep := intLInfDist_le_add_one_of_adj v.1 hadj
    rcases boxOneOneVert_cases u with rfl | rfl | rfl <;>
      rcases boxOneOneVert_cases v with rfl | rfl | rfl <;>
      first | exact False.elim (hadj.ne rfl) | exact absurd hstep (by decide) |
        exact Or.inl rfl | exact Or.inl (Subtype.ext Sym2.eq_swap) |
        exact Or.inr rfl | exact Or.inr (Subtype.ext Sym2.eq_swap)

private def boxOneOneCfgEquiv :
    (latticeSubgraphEdges 1 (boxVertices 1 1) → Bool) ≃ Bool × Bool where
  toFun ω := (ω boxOneOneEdgeL, ω boxOneOneEdgeR)
  invFun p e := if e = boxOneOneEdgeL then p.1 else p.2
  left_inv ω := funext fun e ↦ by
    rcases boxOneOneEdge_cases e with rfl | rfl <;> simp [boxOneOneEdgeL_ne_edgeR.symm]
  right_inv p := by ext <;> simp [boxOneOneEdgeL_ne_edgeR.symm]

private lemma card_cc_of_surj_fin {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : V → Fin k) (hf : Function.Surjective f)
    (hiff : ∀ u v : V, G.Reachable u v ↔ f u = f v) :
    Nat.card G.ConnectedComponent = k := by
  let e : G.ConnectedComponent ≃ Fin k :=
    { toFun := Quot.lift f fun _ _ hr ↦ (hiff _ _).mp hr
      invFun := fun i ↦ G.connectedComponentMk (hf i).choose
      left_inv := fun c ↦ c.ind fun u ↦ ConnectedComponent.sound
        ((hiff _ _).mpr (hf (f u)).choose_spec)
      right_inv := fun i ↦ (hf i).choose_spec }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma multiComponentCount_boxOneOne (b₁ b₂ : Bool) :
    multiComponentCount (latticeSubgraphEnds 1 (boxVertices 1 1))
      (boxOneOneCfgEquiv.symm (b₁, b₂)) =
      (if b₁ then 0 else 1) + (if b₂ then 0 else 1) + 1 := by
  let ends := latticeSubgraphEnds 1 (boxVertices 1 1)
  let H := multiOpenGraph ends (boxOneOneCfgEquiv.symm (b₁, b₂))
  have hadj01 : H.Adj (boxOneOneVert 0) (boxOneOneVert 1) ↔ b₁ = true := by
    simp only [H, multiOpenGraph_adj]
    refine ⟨fun ⟨_, e, he, hω⟩ ↦ ?_, fun hb ↦ ⟨by decide, boxOneOneEdgeL, rfl, by
      simpa [boxOneOneCfgEquiv] using hb⟩⟩
    rcases boxOneOneEdge_cases e with rfl | rfl
    · simpa [boxOneOneCfgEquiv] using hω
    · rcases Sym2.eq_iff.mp (he : s(boxOneOneVert 1, boxOneOneVert 2) =
          s(boxOneOneVert 0, boxOneOneVert 1)) with ⟨h, _⟩ | ⟨_, h⟩ <;>
        exact absurd (congrArg (fun u : boxVertices 1 1 ↦ u.1 0) h) (by decide)
  have hadj12 : H.Adj (boxOneOneVert 1) (boxOneOneVert 2) ↔ b₂ = true := by
    simp only [H, multiOpenGraph_adj]
    refine ⟨fun ⟨_, e, he, hω⟩ ↦ ?_, fun hb ↦ ⟨by decide, boxOneOneEdgeR, rfl, by
      simpa [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm] using hb⟩⟩
    rcases boxOneOneEdge_cases e with rfl | rfl
    · rcases Sym2.eq_iff.mp (he : s(boxOneOneVert 0, boxOneOneVert 1) =
          s(boxOneOneVert 1, boxOneOneVert 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd (congrArg (fun u : boxVertices 1 1 ↦ u.1 0) h) (by decide)
    · simpa [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm] using hω
  have hno02 : ¬ H.Adj (boxOneOneVert 0) (boxOneOneVert 2) := by
    simp only [H, multiOpenGraph_adj, not_and, not_exists]
    intro _ e he _; rcases boxOneOneEdge_cases e with rfl | rfl
    · rcases Sym2.eq_iff.mp (he : s(boxOneOneVert 0, boxOneOneVert 1) =
          s(boxOneOneVert 0, boxOneOneVert 2)) with ⟨_, h⟩ | ⟨h, _⟩ <;>
        exact absurd (congrArg (fun u : boxVertices 1 1 ↦ u.1 0) h) (by decide)
    · rcases Sym2.eq_iff.mp (he : s(boxOneOneVert 1, boxOneOneVert 2) =
          s(boxOneOneVert 0, boxOneOneVert 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd (congrArg (fun u : boxVertices 1 1 ↦ u.1 0) h) (by decide)
  let G : SimpleGraph (Fin 3) := H.comap boxOneOneVert
  have hiso : G ≃g H :=
    { toFun := boxOneOneVert
      invFun := fun u ↦ ⟨(u.1 0 + 1).toNat, by
        have hu := intLInfNorm_le_iff.mp (mem_boxVertices.mp u.2) 0; omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun u ↦ by rcases boxOneOneVert_cases u with rfl | rfl | rfl <;> rfl
      map_rel_iff' := Iff.rfl }
  rw [multiComponentCount_def]; change Nat.card H.ConnectedComponent = _
  rw [← Nat.card_congr hiso.connectedComponentEquiv]
  have hstep_f {k : ℕ} (f : Fin 3 → Fin k)
      (h01 : b₁ = true → f 0 = f 1) (h12 : b₂ = true → f 1 = f 2)
      {a b : Fin 3} (hab : G.Adj a b) : f a = f b := by
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim (G.loopless.irrefl _ hab) | exact h01 (hadj01.mp hab) |
        exact (h01 (hadj01.mp hab.symm)).symm | exact h12 (hadj12.mp hab) |
        exact (h12 (hadj12.mp hab.symm)).symm | exact False.elim (hno02 hab) |
        exact False.elim (hno02 hab.symm)
  have hreach_f {k : ℕ} (f : Fin 3 → Fin k)
      (h01 : b₁ = true → f 0 = f 1) (h12 : b₂ = true → f 1 = f 2)
      {i j : Fin 3} (hr : G.Reachable i j) : f i = f j := by
    rw [reachable_iff_reflTransGen] at hr
    exact hr.recOn rfl (fun _ hab ih ↦ ih.trans (hstep_f f h01 h12 hab))
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine card_cc_of_surj_fin G 3 id Function.surjective_id fun i j ↦
      ⟨hreach_f id (by simp) (by simp), fun h ↦ by subst h; exact Reachable.refl _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have g12 : G.Adj 1 2 := hadj12.mpr rfl
    refine card_cc_of_surj_fin G 2 (![0, 1, 1]) (fun k ↦ by
      fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩) fun i j ↦
      ⟨hreach_f (![0, 1, 1]) (by simp) (fun _ ↦ rfl), fun heq ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact Reachable.refl _ | exact g12.reachable |
        exact g12.symm.reachable | exact absurd heq (by decide)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have g01 : G.Adj 0 1 := hadj01.mpr rfl
    refine card_cc_of_surj_fin G 2 (![0, 0, 1]) (fun k ↦ by
      fin_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩) fun i j ↦
      ⟨hreach_f (![0, 0, 1]) (fun _ ↦ rfl) (by simp), fun heq ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact Reachable.refl _ | exact g01.reachable |
        exact g01.symm.reachable | exact absurd heq (by decide)
  · simp only [↓reduceIte]
    have g01 : G.Adj 0 1 := hadj01.mpr rfl; have g12 : G.Adj 1 2 := hadj12.mpr rfl
    refine card_cc_of_surj_fin G 1 (fun _ ↦ 0) (fun k ↦ ⟨0, by fin_cases k; rfl⟩)
      fun i j ↦ ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact Reachable.refl _ | exact g01.reachable | exact g01.symm.reachable |
        exact g12.reachable | exact g12.symm.reachable |
        exact g01.reachable.trans g12.reachable | exact (g01.reachable.trans g12.reachable).symm

private lemma weightedFKWeight_boxOneOne (r : ℝ) (b₁ b₂ : Bool) :
    weightedFKWeight (latticeSubgraphEnds 1 (boxVertices 1 1)) 2 (fun _ ↦ r)
        (boxOneOneCfgEquiv.symm (b₁, b₂)) =
      (if b₁ then r else 1 - r) * (if b₂ then r else 1 - r) *
        (2 : ℝ) ^ ((if b₁ then 0 else 1) + (if b₂ then 0 else 1) + 1) := by
  rw [weightedFKWeight_def, multiComponentCount_boxOneOne]; congr 1
  have huniv : (Finset.univ : Finset (latticeSubgraphEdges 1 (boxVertices 1 1))) =
      {boxOneOneEdgeL, boxOneOneEdgeR} := by
    ext e; simpa using boxOneOneEdge_cases e
  rw [huniv, Finset.prod_pair boxOneOneEdgeL_ne_edgeR]
  simp [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm]

private lemma weightedFKPartition_boxOneOne (r : ℝ) :
    weightedFKPartition (latticeSubgraphEnds 1 (boxVertices 1 1)) 2 (fun _ ↦ r) =
      2 * (2 - r) ^ 2 := by
  rw [weightedFKPartition_def, ← boxOneOneCfgEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, weightedFKWeight_boxOneOne]
  simp only [Bool.false_eq_true, ↓reduceIte]; ring

private lemma rcBoxMeasure_boxOneOne_real {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (E : Set (latticeSubgraphEdges 1 (boxVertices 1 1) → Bool))
    (pE : Bool → Bool → Prop) [∀ b₁ b₂, Decidable (pE b₁ b₂)]
    (hpE : ∀ b₁ b₂, boxOneOneCfgEquiv.symm (b₁, b₂) ∈ E ↔ pE b₁ b₂) :
    (rcBoxMeasure 1 1 r 2).real E =
      (∑ b₁ : Bool, ∑ b₂ : Bool, if pE b₁ b₂ then
        (if b₁ then r else 1 - r) * (if b₂ then r else 1 - r) *
          (2 : ℝ) ^ ((if b₁ then 0 else 1) + (if b₂ then 0 else 1) + 1) else 0) /
      (2 * (2 - r) ^ 2) := by
  classical
  rw [rcBoxMeasure_def, rcSetMeasure_def, weightedFKMeasure_real_apply _ (by norm_num) (fun _ ↦ hr),
    weightedFKPartition_boxOneOne, ← boxOneOneCfgEquiv.symm.sum_comp, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by
    rw [Set.indicator_apply, if_congr (hpE b₁ b₂) rfl rfl, weightedFKWeight_boxOneOne]

private lemma rcBoxMeasure_boxOneOne_edgeL {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (rcBoxMeasure 1 1 r 2).real {ω | ω boxOneOneEdgeL = true} = r / (2 - r) := by
  rw [rcBoxMeasure_boxOneOne_real hr _ (fun b₁ _ ↦ b₁ = true)
    (fun b₁ b₂ ↦ by simp [boxOneOneCfgEquiv])]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  field_simp [show (2 : ℝ) - r ≠ 0 by linarith [hr.2]]; ring

private lemma rcBoxMeasure_boxOneOne_edgeR {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (rcBoxMeasure 1 1 r 2).real {ω | ω boxOneOneEdgeR = true} = r / (2 - r) := by
  rw [rcBoxMeasure_boxOneOne_real hr _ (fun _ b₂ ↦ b₂ = true)
    (fun b₁ b₂ ↦ by simp [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm])]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  field_simp [show (2 : ℝ) - r ≠ 0 by linarith [hr.2]]; ring

private lemma rcBoxMeasure_boxOneOne_both {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (rcBoxMeasure 1 1 r 2).real
      ({ω | ω boxOneOneEdgeL = true} ∩ {ω | ω boxOneOneEdgeR = true}) = r ^ 2 / (2 - r) ^ 2 := by
  rw [rcBoxMeasure_boxOneOne_real hr _ (fun b₁ b₂ ↦ b₁ = true ∧ b₂ = true)
    (fun b₁ b₂ ↦ by simp [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm])]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, and_self, true_and, false_and]
  field_simp [show (2 : ℝ) - r ≠ 0 by linarith [hr.2]]; ring

private lemma rcBoxBoundaryConnEvent_boxOneOne :
    rcBoxBoundaryConnEvent 1 1 =
      {ω | ω boxOneOneEdgeL = true} ∪ {ω | ω boxOneOneEdgeR = true} := by
  ext ω; simp only [mem_rcBoxBoundaryConnEvent, Set.mem_union, Set.mem_ofPred_eq]
  have heq0 : (⟨0, zero_mem_boxVertices 1 1⟩ : boxVertices 1 1) = boxOneOneVert 1 := by
    apply Subtype.ext; ext i; fin_cases i; simp [boxOneOneVert]
  constructor
  · rintro ⟨y, hy, hr⟩; by_contra! hboth
    have hcfg : ω = boxOneOneCfgEquiv.symm (false, false) :=
      boxOneOneCfgEquiv.injective (Prod.ext (Bool.eq_false_iff.mpr hboth.1)
        (Bool.eq_false_iff.mpr hboth.2))
    rw [hcfg, heq0, reachable_iff_reflTransGen] at hr
    cases hr with
    | refl => rw [mem_boxInnerBoundary] at hy; exact absurd hy (by decide)
    | @tail u v _ hadj =>
      rcases hadj with ⟨_, e, _, hω⟩
      rcases boxOneOneEdge_cases e with rfl | rfl <;>
        simp [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm] at hω
  · rintro (hL | hR)
    · refine ⟨(boxOneOneVert 0).1, by rw [mem_boxInnerBoundary]; decide, ?_⟩
      rw [heq0]; exact (show (multiOpenGraph _ ω).Adj (boxOneOneVert 1) (boxOneOneVert 0) from
        ⟨by decide, boxOneOneEdgeL, Sym2.eq_swap, hL⟩).reachable
    · refine ⟨(boxOneOneVert 2).1, by rw [mem_boxInnerBoundary]; decide, ?_⟩
      rw [heq0]; exact (show (multiOpenGraph _ ω).Adj (boxOneOneVert 1) (boxOneOneVert 2) from
        ⟨by decide, boxOneOneEdgeR, rfl, hR⟩).reachable

private lemma rcBoxMeasure_boxOneOne_boundaryConn {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (rcBoxMeasure 1 1 r 2).real (rcBoxBoundaryConnEvent 1 1) =
      1 - 4 * (1 - r) ^ 2 / (2 - r) ^ 2 := by
  rw [rcBoxBoundaryConnEvent_boxOneOne,
    rcBoxMeasure_boxOneOne_real hr _ (fun b₁ b₂ ↦ b₁ = true ∨ b₂ = true)
      (fun b₁ b₂ ↦ by simp [boxOneOneCfgEquiv, boxOneOneEdgeL_ne_edgeR.symm])]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, or_self, true_or, false_or]
  field_simp [show (2 : ℝ) - r ≠ 0 by linarith [hr.2]]; ring

/-- **First source erratum counterexample**: on $d = 1, n = 1, q = 2, p = 1/2$, for the increasing
single-edge event $A = \{\omega_{e_L} = 1\}$, the true derivative is $8/9$ whereas Aoun's
unscaled sum $\sum_{e \in E(\Lambda_1)} (\mu(A \mid \omega_e = 1) - \mu(A \mid \omega_e = 0))$
equals $1 \ne 8/9$. -/
theorem not_deriv_rcBoxMeasure_eq_unweighted_sum_cond :
    ∃ A : Set (latticeSubgraphEdges 1 (boxVertices 1 1) → Bool),
      IsUpperSet A ∧
      deriv (fun r ↦ (rcBoxMeasure 1 1 r 2).real A) (1 / 2) ≠
        ∑ e : latticeSubgraphEdges 1 (boxVertices 1 1),
          ((rcBoxMeasure 1 1 (1 / 2) 2).real (A ∩ {ω | ω e = true}) /
              (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω e = true} -
            (rcBoxMeasure 1 1 (1 / 2) 2).real (A ∩ {ω | ω e = false}) /
              (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω e = false}) := by
  refine ⟨{ω | ω boxOneOneEdgeL = true},
    fun _ _ hle h1 ↦ Bool.le_iff_imp.mp (hle boxOneOneEdgeL) h1, ?_⟩
  have hev : (fun r ↦ (rcBoxMeasure 1 1 r 2).real {ω | ω boxOneOneEdgeL = true}) =ᶠ[𝓝 (1 / 2)]
      fun r : ℝ ↦ r / (2 - r) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with r hr using rcBoxMeasure_boxOneOne_edgeL ⟨hr.1.le, hr.2.le⟩
  have hd2 := (hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).sub (hasDerivAt_id (1 / 2))
  have hderiv : deriv (fun r ↦ (rcBoxMeasure 1 1 r 2).real {ω | ω boxOneOneEdgeL = true})
      (1 / 2) = 8 / 9 := by
    rw [hev.deriv_eq]; exact ((hasDerivAt_id (1 / 2)).fun_div hd2 (by norm_num)).deriv.trans
      (by norm_num)
  have huniv : (Finset.univ : Finset (latticeSubgraphEdges 1 (boxVertices 1 1))) =
      {boxOneOneEdgeL, boxOneOneEdgeR} := by
    ext e; simp [boxOneOneEdge_cases e]
  have hhp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hL : (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω boxOneOneEdgeL = true} = 1 / 3 := by
    rw [rcBoxMeasure_boxOneOne_edgeL hhp]; norm_num
  have hR : (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω boxOneOneEdgeR = true} = 1 / 3 := by
    rw [rcBoxMeasure_boxOneOne_edgeR hhp]; norm_num
  have hboth : (rcBoxMeasure 1 1 (1 / 2) 2).real
      ({ω | ω boxOneOneEdgeL = true} ∩ {ω | ω boxOneOneEdgeR = true}) = 1 / 9 := by
    rw [rcBoxMeasure_boxOneOne_both hhp]; norm_num
  have hL_f : (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω boxOneOneEdgeL = false} = 2 / 3 := by
    have := rcSetMeasure_real_eval_true_add_false (boxVertices 1 1) (by norm_num : (0 : ℝ) < 2)
      hhp boxOneOneEdgeL; rw [rcBoxMeasure_def] at hL ⊢; linarith
  have hR_f : (rcBoxMeasure 1 1 (1 / 2) 2).real {ω | ω boxOneOneEdgeR = false} = 2 / 3 := by
    have := rcSetMeasure_real_eval_true_add_false (boxVertices 1 1) (by norm_num : (0 : ℝ) < 2)
      hhp boxOneOneEdgeR; rw [rcBoxMeasure_def] at hR ⊢; linarith
  have hLR_f : (rcBoxMeasure 1 1 (1 / 2) 2).real
      ({ω | ω boxOneOneEdgeL = true} ∩ {ω | ω boxOneOneEdgeR = false}) = 2 / 9 := by
    have := rcSetMeasure_real_inter_eval_true_add_false (boxVertices 1 1)
      (by norm_num : (0 : ℝ) < 2) hhp {ω | ω boxOneOneEdgeL = true} boxOneOneEdgeR
    rw [rcBoxMeasure_def] at hL hboth ⊢; linarith
  have hemp : ({ω : latticeSubgraphEdges 1 (boxVertices 1 1) → Bool | ω boxOneOneEdgeL = true} ∩
      {ω | ω boxOneOneEdgeL = false}) = ∅ := by ext ω; simp
  rw [hderiv, huniv, Finset.sum_pair boxOneOneEdgeL_ne_edgeR, Set.inter_self, hemp,
    measureReal_empty, hL, hL_f, hR, hR_f, hboth, hLR_f]; norm_num

/-- **Second source erratum counterexample**: on $d = 1, n = 1, q = 2, p = 1/3$, the true
derivative of $\mu_{\Lambda_1, p, 2}(0 \leftrightarrow \partial \Lambda_1)$ equals
$144/125$, which is strictly smaller than Aoun's unscaled lower bound
$(1/p)(1 - \mu_{\Lambda_1, 1/3, 2}(0 \leftrightarrow \partial \Lambda_1)) = 48/25$ (whereas the
repaired lower bound $(1/(qp))(1 - \mu) = 24/25 \le 144/125$ holds). -/
theorem not_box_crossing_deriv_ge_unscaled :
    ¬ ((1 / (1 / 3 : ℝ)) * (1 - (rcBoxMeasure 1 1 (1 / 3) 2).real (rcBoxBoundaryConnEvent 1 1)) ≤
        deriv (fun r ↦ (rcBoxMeasure 1 1 r 2).real (rcBoxBoundaryConnEvent 1 1)) (1 / 3)) := by
  have hev : (fun r ↦ (rcBoxMeasure 1 1 r 2).real (rcBoxBoundaryConnEvent 1 1)) =ᶠ[𝓝 (1 / 3)]
      fun r : ℝ ↦ 1 - 4 * (1 - r) ^ 2 / (2 - r) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
      with r hr using rcBoxMeasure_boxOneOne_boundaryConn ⟨hr.1.le, hr.2.le⟩
  have hd1 := (hasDerivAt_const (1 / 3 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 3))
  have hd2 := (hasDerivAt_const (1 / 3 : ℝ) (2 : ℝ)).sub (hasDerivAt_id (1 / 3))
  have hderiv : deriv (fun r ↦ (rcBoxMeasure 1 1 r 2).real (rcBoxBoundaryConnEvent 1 1))
      (1 / 3) = 144 / 125 := by
    rw [hev.deriv_eq]; exact ((hasDerivAt_const (1 / 3 : ℝ) (1 : ℝ)).sub
      (((hd1.pow 2).const_mul 4).fun_div (hd2.pow 2) (by norm_num))).deriv.trans (by norm_num)
  have hval : (rcBoxMeasure 1 1 (1 / 3) 2).real (rcBoxBoundaryConnEvent 1 1) = 9 / 25 := by
    rw [rcBoxMeasure_boxOneOne_boundaryConn (by constructor <;> norm_num)]; norm_num
  rw [hderiv, hval]; norm_num

end ErrataCounterexamples
end Papers.arxiv_2012_03276
