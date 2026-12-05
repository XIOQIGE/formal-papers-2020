module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration
public import Papers.arxiv_2008_10097.EdgeOrbits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Dense Erdős–Rényi Conditioning and Second-Moment Reduction

This module formalizes the conditioning construction, uniform concentration lemma, and
conditioned second-moment reduction in Appendix A.3 of
*Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097`):

1. **Dense conditioning parameters and edge counts**: `erAlpha`, `erDenseGamma`, `erDenseZeta`,
   induced subset edge set `erSubEdges`, subgraph counts `erSubEdgeCount`,
   `erSubRelabelEdgeCount`, `erSubOverlapCount`, and the conditioning events
   `erDenseGoodSubsetEvent` (`ℰ_S`) and `erDenseGoodEvent` (`ℰ`).
2. **Uniform high-probability conditioning (`lmm:cond_high_prob_dense_ER`)**: binomial laws of
   `erSubEdgeCount`, `erSubRelabelEdgeCount`, and `erSubOverlapCount`, explicit union bound
   `erPlantedJointMeasure_real_compl_erDenseGoodEvent_le`, and asymptotic `1 - o(1)` limit
   `tendsto_erPlantedJointMeasure_real_erDenseGoodEvent_one`.
3. **Conditioned second-moment reduction**: decomposition `erDenseCondSecondMoment_le` at
   `n₁ ≤ ⌊α n⌋₊` vs `n₁ > ⌊α n⌋₊`.

## Source correspondence

Source file: `main.tex`:
- , , ,
  , : `erAlpha`, `erDenseGamma`,
  `erDenseZeta`, `erSubEdges`, `erSubEdgeCount`, `erSubRelabelEdgeCount`, `erSubOverlapCount`,
  `erDenseGoodSubsetEvent`, `erDenseGoodEvent`.
- : `erPlantedJointMeasure_real_compl_erDenseGoodEvent_le`,
  `tendsto_erPlantedJointMeasure_real_erDenseGoodEvent_one`.
- `main.tex:8933-8980`: `erDenseCondSecondMoment_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermFinDense (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPermFinDense (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Dense Conditioning Parameters, Subset Edge Counts, and Events -/

section ParametersAndEvents

/-- Dense Erdős–Rényi KL-like threshold exponent `α(p) = p * (log (1 / p) - 1 + p)`. -/
noncomputable def erAlpha (p : ℝ) : ℝ := p * (Real.log (1 / p) - 1 + p)

theorem erAlpha_def (p : ℝ) : erAlpha p = p * (Real.log (1 / p) - 1 + p) := by
  unfold erAlpha; rfl

private lemma half_sq_one_sub_le_log_inv_sub_one_add {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - p) ^ 2 / 2 ≤ Real.log (1 / p) - 1 + p := by
  let g : ℝ → ℝ := fun x ↦ -Real.log x - 1 + x - (1 - x) ^ 2 / 2
  have hcont : ContinuousOn g (Set.Icc p 1) :=
    ((((continuousOn_id' (Set.Icc p 1)).log fun _ hx ↦ (hp0.trans_le hx.1).ne').neg.sub
      continuousOn_const).add (continuousOn_id' _)).sub
      (((continuousOn_const.sub (continuousOn_id' _)).pow 2).div_const 2)
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt g (-(1 - x) ^ 2 / x) x :=
    ((((Real.hasDerivAt_log hx.ne').neg.sub (hasDerivAt_const x 1)).add (hasDerivAt_id x)).sub
      ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2).div_const 2)).congr_deriv
      (by dsimp only [Pi.sub_apply, id_eq]; field_simp [hx.ne']; ring)
  have hanti : AntitoneOn g (Set.Icc p 1) := antitoneOn_of_deriv_nonpos (convex_Icc p 1) hcont
    (by rw [interior_Icc]; exact fun x hx ↦
      (hderiv x (hp0.trans hx.1)).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro x hx; rw [(hderiv x (hp0.trans hx.1)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (hp0.trans hx.1).le)
  have hgp : g 1 ≤ g p := hanti ⟨le_rfl, hp1⟩ ⟨hp1, le_rfl⟩ hp1
  simp only [g, Real.log_one, neg_zero, zero_sub, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hgp
  rw [one_div, Real.log_inv]; linarith

theorem mul_one_sub_sq_div_two_le_erAlpha {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (1 - p) ^ 2 / 2 ≤ erAlpha p := by
  rw [erAlpha_def, show p * (1 - p) ^ 2 / 2 = p * ((1 - p) ^ 2 / 2) by ring]
  exact mul_le_mul_of_nonneg_left (half_sq_one_sub_le_log_inv_sub_one_add hp0 hp1) hp0.le

theorem erAlpha_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ erAlpha p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [erAlpha_def]
  · exact le_trans (by positivity) (mul_one_sub_sq_div_two_le_erAlpha hp_pos hp1)

theorem erAlpha_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < erAlpha p :=
  lt_of_lt_of_le (by have := sub_pos.mpr hp1; positivity)
    (mul_one_sub_sq_div_two_le_erAlpha hp0 hp1.le)

theorem erAlpha_le_mul_log {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erAlpha p ≤ p * Real.log (1 / p) := by
  rw [erAlpha_def]; exact mul_le_mul_of_nonneg_left (by linarith) hp0

private lemma mul_log_one_div_le_two_sqrt_sub {p : ℝ} (hp0 : 0 < p) :
    p * Real.log (1 / p) ≤ 2 * √p - 2 * p := by
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp0
  have hlog : Real.log (1 / p) = 2 * Real.log ((√p)⁻¹) := by
    rw [one_div]; nth_rw 1 [← Real.sq_sqrt hp0.le]; rw [← inv_pow, Real.log_pow, Nat.cast_ofNat]
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hsp)
  calc p * Real.log (1 / p) = 2 * p * Real.log ((√p)⁻¹) := by rw [hlog]; ring
    _ ≤ 2 * p * ((√p)⁻¹ - 1) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * √p ^ 2 * ((√p)⁻¹ - 1) := by rw [Real.sq_sqrt hp0.le]
    _ = 2 * √p - 2 * √p ^ 2 := by field_simp [hsp.ne']
    _ = 2 * √p - 2 * p := by rw [Real.sq_sqrt hp0.le]

theorem erAlpha_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : erAlpha p ≤ 1 / 2 := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · norm_num [erAlpha_def]
  · have := mul_log_one_div_le_two_sqrt_sub hp_pos
    have hsq : √p - p ≤ 1 / 4 := by nlinarith [sq_nonneg (√p - 1 / 2), Real.sq_sqrt hp0]
    rw [erAlpha_def]; nlinarith

theorem erAlpha_le_two_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : erAlpha p ≤ 2 * √p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [erAlpha_def]
  · exact (erAlpha_le_mul_log hp0 hp1).trans
      ((mul_log_one_div_le_two_sqrt_sub hp_pos).trans (by linarith))

/-- Lambert `W` fluctuation ratio `γ(k) = 2 log (2 e n / k) / ((k - 1) p s^2)`. -/
noncomputable def erDenseGamma (p s : ℝ) (n k : ℕ) : ℝ :=
  2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) / (((k : ℝ) - 1) * p * s ^ 2)

theorem erDenseGamma_def (p s : ℝ) (n k : ℕ) :
    erDenseGamma p s n k =
      2 * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) / (((k : ℝ) - 1) * p * s ^ 2) := by
  unfold erDenseGamma; rfl

theorem erDenseGamma_nonneg {p s : ℝ} (hp : 0 ≤ p) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 ≤ erDenseGamma p s n k := by
  rw [erDenseGamma_def]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have harg : 1 ≤ 2 * Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    rw [one_le_div hk_pos]
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    nlinarith [Real.one_le_exp zero_le_one]
  have := Real.log_nonneg harg
  positivity

/-- Upper truncation threshold `ζ(k)` for `e_{A ∧ B^π}(S)`. -/
noncomputable def erDenseZeta (p s : ℝ) (n k : ℕ) : ℝ :=
  (k.choose 2 : ℝ) * p * s ^ 2 *
    Real.exp (1 + Real.lambertW ((erDenseGamma p s n k - 1) / Real.exp 1))

theorem erDenseZeta_def (p s : ℝ) (n k : ℕ) :
    erDenseZeta p s n k = (k.choose 2 : ℝ) * p * s ^ 2 *
      Real.exp (1 + Real.lambertW ((erDenseGamma p s n k - 1) / Real.exp 1)) := by
  unfold erDenseZeta; rfl

theorem erDenseZeta_nonneg {p s : ℝ} (hp : 0 ≤ p) (n k : ℕ) : 0 ≤ erDenseZeta p s n k := by
  rw [erDenseZeta_def]; positivity

/-- Off-diagonal unordered pairs inside a vertex subset `S : Finset V`. -/
def erSubEdges {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset (OffDiagSym2 V) :=
  Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ S

theorem erSubEdges_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    erSubEdges S = Finset.univ.filter fun e : OffDiagSym2 V ↦ ∀ v ∈ e.1, v ∈ S := by
  unfold erSubEdges; rfl

@[simp, grind =]
theorem mem_erSubEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    {e : OffDiagSym2 V} : e ∈ erSubEdges S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp [erSubEdges_def]

@[simp, grind =]
theorem card_erSubEdges {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    #(erSubEdges S) = (#S).choose 2 := by
  have hcard : #(erSubEdges S) = Fintype.card (OffDiagSym2 S) := by
    refine (Finset.card_bij (fun (e : OffDiagSym2 S) _ ↦
        ⟨e.1.map Subtype.val, (Sym2.isDiag_map Subtype.val_injective).not.mpr e.2⟩)
      (fun e _ ↦ mem_erSubEdges_iff.mpr fun v hv ↦ by
        rcases Sym2.mem_map.mp hv with ⟨w, -, rfl⟩; exact w.2)
      (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h ↦ by
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        have h' : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by simpa using congrArg Subtype.val h
        rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [Subtype.ext h1, Subtype.ext h2]
        · simp [Sym2.eq_swap, Subtype.ext h1, Subtype.ext h2])
      (fun ⟨z, hz⟩ he ↦ ?_)).symm.trans Finset.card_univ
    rw [mem_erSubEdges_iff] at he
    induction z using Sym2.ind with | _ u v =>
    refine ⟨⟨s(⟨u, he u (by simp)⟩, ⟨v, he v (by simp)⟩), fun hd ↦ hz ?_⟩,
      Finset.mem_univ _, Subtype.ext (by simp)⟩
    simpa [Sym2.mk_isDiag_iff, Subtype.ext_iff] using hd
  rw [hcard, Sym2.card_subtype_not_diag, Fintype.card_coe]

/-- Number of edges `e_A(S)` of `A` induced on `S`. -/
def erSubEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (A : OffDiagSym2 V → Bool) : ℕ :=
  ∑ e ∈ erSubEdges S, if A e then 1 else 0

theorem erSubEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (A : OffDiagSym2 V → Bool) :
    erSubEdgeCount S A = ∑ e ∈ erSubEdges S, if A e then 1 else 0 := by
  unfold erSubEdgeCount; rfl

/-- Number of edges `e_{B^π}(S)` of `relabelGraph π B` induced on `S`. -/
def erSubRelabelEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (B : OffDiagSym2 V → Bool) : ℕ :=
  erSubEdgeCount S (relabelGraph π B)

theorem erSubRelabelEdgeCount_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (B : OffDiagSym2 V → Bool) :
    erSubRelabelEdgeCount S π B = erSubEdgeCount S (relabelGraph π B) := by
  unfold erSubRelabelEdgeCount; rfl

@[simp, grind =]
theorem erSubRelabelEdgeCount_one {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (B : OffDiagSym2 V → Bool) : erSubRelabelEdgeCount S 1 B = erSubEdgeCount S B := by
  rw [erSubRelabelEdgeCount_def, relabelGraph_one]

/-- Number of common edges `e_{A ∧ B^π}(S)` induced on `S`. -/
def erSubOverlapCount {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → Bool) : ℕ :=
  ∑ e ∈ erSubEdges S, if A e && B (graphEdgePerm π e) then 1 else 0

theorem erSubOverlapCount_def {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → Bool) :
    erSubOverlapCount S π A B =
      ∑ e ∈ erSubEdges S, if A e && B (graphEdgePerm π e) then 1 else 0 := by
  unfold erSubOverlapCount; rfl

theorem erSubOverlapCount_eq_relabel {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → Bool) :
    erSubOverlapCount S π A B = erSubOverlapCount S 1 A (relabelGraph π B) := by
  simp only [erSubOverlapCount_def, graphEdgePerm_one, Equiv.Perm.one_apply, relabelGraph_apply]

theorem erSubOverlapCount_le {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (π : Equiv.Perm V) (A B : OffDiagSym2 V → Bool) :
    erSubOverlapCount S π A B ≤ (#S).choose 2 := by
  rw [erSubOverlapCount_def, ← card_erSubEdges S, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e _ ↦ by cases A e && B (graphEdgePerm π e) <;> simp

/-- Subset conditioning event `ℰ_S`. -/
noncomputable def erDenseGoodSubsetEvent (V : Type*) [Fintype V] [DecidableEq V]
    (p s : unitInterval) (S : Finset V) :
    Set (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :=
  {x |
    let m : ℝ := ((#S).choose 2 : ℝ)
    let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
      Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ)))
    m * (p : ℝ) * (s : ℝ) - t ≤ (erSubEdgeCount S x.1.1 : ℝ) ∧
    m * (p : ℝ) * (s : ℝ) - t ≤ (erSubRelabelEdgeCount S x.2 x.1.2 : ℝ) ∧
    (erSubOverlapCount S x.2 x.1.1 x.1.2 : ℝ) ≤
      erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)}

theorem erDenseGoodSubsetEvent_def (V : Type*) [Fintype V] [DecidableEq V]
    (p s : unitInterval) (S : Finset V) :
    erDenseGoodSubsetEvent V p s S =
      {x |
        let m : ℝ := ((#S).choose 2 : ℝ)
        let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
          Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ)))
        m * (p : ℝ) * (s : ℝ) - t ≤ (erSubEdgeCount S x.1.1 : ℝ) ∧
        m * (p : ℝ) * (s : ℝ) - t ≤ (erSubRelabelEdgeCount S x.2 x.1.2 : ℝ) ∧
        (erSubOverlapCount S x.2 x.1.1 x.1.2 : ℝ) ≤
          erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)} := by
  unfold erDenseGoodSubsetEvent; rfl

@[simp, grind =]
theorem mem_erDenseGoodSubsetEvent_iff {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} {S : Finset V}
    {x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V} :
    x ∈ erDenseGoodSubsetEvent V p s S ↔
      (((#S).choose 2 : ℝ) * (p : ℝ) * (s : ℝ) -
        √(2 * ((#S).choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
          Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ))) ≤
          (erSubEdgeCount S x.1.1 : ℝ) ∧
      ((#S).choose 2 : ℝ) * (p : ℝ) * (s : ℝ) -
        √(2 * ((#S).choose 2 : ℝ) * (p : ℝ) * (s : ℝ) * (#S : ℝ) *
          Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ))) ≤
          (erSubRelabelEdgeCount S x.2 x.1.2 : ℝ) ∧
      (erSubOverlapCount S x.2 x.1.1 x.1.2 : ℝ) ≤
        erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#S)) := by
  rw [erDenseGoodSubsetEvent_def]; rfl

theorem erDenseGoodSubsetEvent_relabel_iff {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (S : Finset V)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) (π : Equiv.Perm V) :
    (q, π) ∈ erDenseGoodSubsetEvent V p s S ↔
      ((q.1, relabelGraph π q.2), (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s S := by
  simp only [mem_erDenseGoodSubsetEvent_iff, erSubRelabelEdgeCount_def, relabelGraph_one,
    ← erSubOverlapCount_eq_relabel]

theorem erDenseGoodSubsetEvent_of_card_lt_two {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) {S : Finset V} (hS : #S < 2)
    (x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :
    x ∈ erDenseGoodSubsetEvent V p s S := by
  have hc0 : (#S).choose 2 = 0 := Nat.choose_eq_zero_of_lt hS
  have he0 : erSubEdges S = ∅ := Finset.card_eq_zero.mp ((card_erSubEdges S).trans hc0)
  rw [mem_erDenseGoodSubsetEvent_iff, erDenseZeta_def, hc0]
  simp [erSubEdgeCount_def, erSubRelabelEdgeCount_def, erSubOverlapCount_def, he0]

/-- Dense Erdős–Rényi conditioning event `ℰ = ⋂_{α n ≤ |S|, 2 ≤ |S|} ℰ_S`. -/
noncomputable def erDenseGoodEvent (V : Type*) [Fintype V] [DecidableEq V]
    (p s : unitInterval) :
    Set (((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V) :=
  ⋂ S ∈ Finset.univ.filter (fun S : Finset V ↦
      erAlpha (p : ℝ) * (Fintype.card V : ℝ) ≤ (#S : ℝ) ∧ 2 ≤ #S),
    erDenseGoodSubsetEvent V p s S

theorem erDenseGoodEvent_def (V : Type*) [Fintype V] [DecidableEq V] (p s : unitInterval) :
    erDenseGoodEvent V p s =
      ⋂ S ∈ Finset.univ.filter (fun S : Finset V ↦
          erAlpha (p : ℝ) * (Fintype.card V : ℝ) ≤ (#S : ℝ) ∧ 2 ≤ #S),
        erDenseGoodSubsetEvent V p s S := by
  unfold erDenseGoodEvent; rfl

@[simp, grind =]
theorem mem_erDenseGoodEvent_iff {V : Type*} [Fintype V] [DecidableEq V] {p s : unitInterval}
    {x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V} :
    x ∈ erDenseGoodEvent V p s ↔
      ∀ S : Finset V, erAlpha (p : ℝ) * (Fintype.card V : ℝ) ≤ (#S : ℝ) → 2 ≤ #S →
        x ∈ erDenseGoodSubsetEvent V p s S := by
  simp [erDenseGoodEvent_def]

theorem mem_erDenseGoodSubsetEvent_of_mem_erDenseGoodEvent {V : Type*} [Fintype V]
    [DecidableEq V] {p s : unitInterval}
    {x : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) × Equiv.Perm V}
    (hx : x ∈ erDenseGoodEvent V p s) {S : Finset V}
    (hS : erAlpha (p : ℝ) * (Fintype.card V : ℝ) ≤ (#S : ℝ)) :
    x ∈ erDenseGoodSubsetEvent V p s S := by
  by_cases h2 : 2 ≤ #S
  · exact (mem_erDenseGoodEvent_iff.mp hx) S hS h2
  · exact erDenseGoodSubsetEvent_of_card_lt_two p s (not_le.mp h2) x

theorem measurableSet_erDenseGoodSubsetEvent (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) (S : Finset V) :
    MeasurableSet (erDenseGoodSubsetEvent V p s S) :=
  (erDenseGoodSubsetEvent V p s S).toFinite.measurableSet

theorem measurableSet_erDenseGoodEvent (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) :
    MeasurableSet (erDenseGoodEvent V p s) :=
  (erDenseGoodEvent V p s).toFinite.measurableSet

end ParametersAndEvents

/-! ### 2. High-Probability Conditioning Lemma (`lmm:cond_high_prob_dense_ER`) -/

section HighProbConditioning

private lemma hasLaw_erSub_sum_pi_pair {V : Type*} [Fintype V] [DecidableEq V]
    (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    (π : Equiv.Perm V) (S : Finset V) (g : Bool × Bool → Bool) {r : unitInterval}
    (hg : ν.map g = bernoulliMeasure true false r) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        ∑ e ∈ erSubEdges S, if g (q.1 e, q.2 (graphEdgePerm π e)) then (1 : ℕ) else 0)
      Bin((#S).choose 2, r)
      ((Measure.pi fun _ : OffDiagSym2 V ↦ ν).map
        (fun f : OffDiagSym2 V → Bool × Bool ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))) := by
  let U := erSubEdges S
  let β : Bool → ℕ := fun b ↦ if b then 1 else 0
  have hβ_law : (bernoulliMeasure true false r).map β = bernoulliMeasure (1 : ℕ) 0 r := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton k)]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [show β ⁻¹' {1} = {true} by ext (_ | _) <;> simp [β],
        bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton true) rfl (by simp),
        bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton 1) rfl (by simp)]
    · rcases eq_or_ne k 0 with rfl | hk0
      · rw [show β ⁻¹' {0} = {false} by ext (_ | _) <;> simp [β],
          bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton false)
            (by simp) rfl,
          bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton 0) (by simp) rfl]
      · rw [show β ⁻¹' {k} = ∅ by ext (_ | _) <;> simp [β, hk0.symm, hk1.symm], measure_empty,
          bernoulliMeasure_apply_of_notMem_of_notMem r (measurableSet_singleton k)
            hk1.symm hk0.symm]
  have hψ_law : ν.map (β ∘ g) = bernoulliMeasure (1 : ℕ) 0 r := by
    rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hg, hβ_law]
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  have hcomp : ((fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        ∑ e ∈ U, β (g (q.1 e, q.2 (graphEdgePerm π e)))) ∘
      (fun f : OffDiagSym2 V → Bool × Bool ↦
        (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2))) =
      (fun w : U → ℕ ↦ ∑ e : U, w e) ∘
        (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e : U ↦ β (g (f e.1))) := by
    funext f; dsimp only [Function.comp_apply]; rw [← Finset.sum_attach U]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [show (graphEdgePerm π)⁻¹ (graphEdgePerm π e.1) = e.1 from Equiv.symm_apply_apply _ _]
  have hm1 : Measurable (fun w : U → ℕ ↦ ∑ e : U, w e) :=
    Finset.measurable_sum Finset.univ fun e _ ↦ measurable_pi_apply e
  have hm2 : Measurable (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e : U ↦ β (g (f e.1))) :=
    measurable_pi_iff.mpr fun e ↦ (measurable_of_finite (β ∘ g)).comp (measurable_pi_apply e.1)
  rw [hcomp, ← Measure.map_map hm1 hm2]
  have hpi : (Measure.pi fun _ : OffDiagSym2 V ↦ ν).map
      (fun f : OffDiagSym2 V → Bool × Bool ↦ fun e : U ↦ β (g (f e.1))) =
      Measure.pi fun _ : U ↦ bernoulliMeasure (1 : ℕ) 0 r := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    let t' : OffDiagSym2 V → Set (Bool × Bool) :=
      fun e ↦ if h : e ∈ U then (β ∘ g) ⁻¹' t ⟨e, h⟩ else Set.univ
    have hpre : (fun (f : OffDiagSym2 V → Bool × Bool) (e : U) ↦ β (g (f e.1))) ⁻¹'
        Set.univ.pi t = Set.univ.pi t' := by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, t']
      exact ⟨fun hf e ↦ by
          split_ifs with he
          · exact hf ⟨e, he⟩
          · exact Set.mem_univ _,
        fun hf ⟨e, he⟩ ↦ by simpa [he] using hf e⟩
    have hprod1 : ∏ e ∈ Finset.univ.filter (fun e : OffDiagSym2 V ↦ e ∉ U), ν (t' e) = 1 :=
      Finset.prod_eq_one fun e he ↦ by simp [t', (Finset.mem_filter.mp he).2]
    rw [Measure.map_apply hm2 (MeasurableSet.univ_pi ht), hpre, Measure.pi_pi,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (OffDiagSym2 V))
        (fun e ↦ e ∈ U) (fun e ↦ ν (t' e)),
      hprod1, mul_one, show (Finset.univ.filter fun e : OffDiagSym2 V ↦ e ∈ U) = U by ext e; simp,
      ← Finset.prod_attach U]
    exact Finset.prod_congr rfl fun e _ ↦ by
      simp only [t', e.2, ↓reduceDIte, ← hψ_law, Measure.map_apply (measurable_of_finite _) (ht e)]
  rw [hpi, (hasLaw_sum_pi_bernoulliMeasure U r).map_eq, Fintype.card_coe, card_erSubEdges S]

theorem hasLaw_erSubEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) (S : Finset V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ erSubEdgeCount S q.1)
      Bin((#S).choose 2, unitIntervalMul p s) (erPlantedCondMeasure V p s π) := by
  rw [erPlantedCondMeasure_def]
  convert hasLaw_erSub_sum_pi_pair (correlatedBernoulli p s) π S Prod.fst
    (correlatedBernoulli_map_fst p s)
  simp [erSubEdgeCount_def]

theorem hasLaw_erSubRelabelEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) (S : Finset V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        erSubRelabelEdgeCount S π q.2)
      Bin((#S).choose 2, unitIntervalMul p s) (erPlantedCondMeasure V p s π) := by
  rw [erPlantedCondMeasure_def]
  convert hasLaw_erSub_sum_pi_pair (correlatedBernoulli p s) π S Prod.snd
    (correlatedBernoulli_map_snd p s)
  simp only [erSubRelabelEdgeCount_def, erSubEdgeCount_def, relabelGraph_apply]; rfl

theorem hasLaw_erSubOverlapCount {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) (S : Finset V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        erSubOverlapCount S π q.1 q.2)
      Bin((#S).choose 2, unitIntervalMul (unitIntervalMul p s) s)
      (erPlantedCondMeasure V p s π) := by
  rw [erPlantedCondMeasure_def]
  convert hasLaw_erSub_sum_pi_pair (correlatedBernoulli p s) π S (fun x ↦ x.1 && x.2)
    (correlatedBernoulli_map_and p s)
  simp [erSubOverlapCount_def]

theorem hasLaw_erSubOverlapCount_null {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (S : Finset V) :
    HasLaw (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦
        erSubOverlapCount S 1 q.1 q.2)
      Bin((#S).choose 2, unitIntervalMul (unitIntervalMul p s) (unitIntervalMul p s))
      (erNullMeasure V p s) := by
  set ps := unitIntervalMul p s
  set r := unitIntervalMul ps ps
  have hand : ((bernoulliMeasure true false ps).prod (bernoulliMeasure true false ps)).map
      (fun x : Bool × Bool ↦ x.1 && x.2) = bernoulliMeasure true false r := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
    cases b
    · rw [show (fun x : Bool × Bool ↦ x.1 && x.2) ⁻¹' {false} = ({(true, true)} : Set _)ᶜ by
          ext ⟨_ | _, _ | _⟩ <;> simp,
        measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        bernoulliMeasure_apply_of_mem_of_notMem ps (measurableSet_singleton true) rfl (by simp),
        bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton false) (by simp) rfl,
        ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_sub]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (NNReal.eq <| by rw [NNReal.coe_sub (by exact_mod_cast r.2.2)]; rfl)
    · rw [show (fun x : Bool × Bool ↦ x.1 && x.2) ⁻¹' {true} = {(true, true)} by
          ext ⟨_ | _, _ | _⟩ <;> simp,
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        bernoulliMeasure_apply_of_mem_of_notMem ps (measurableSet_singleton true) rfl (by simp),
        bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton true) rfl (by simp),
        ← ENNReal.coe_mul]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext rfl)
  have hnull_eq :
      (Measure.pi fun _ : OffDiagSym2 V ↦
          (bernoulliMeasure true false ps).prod (bernoulliMeasure true false ps)).map
        (fun f : OffDiagSym2 V → Bool × Bool ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm (1 : Equiv.Perm V))⁻¹ e)).2)) =
      erNullMeasure V p s := by
    have hfun : (fun f : OffDiagSym2 V → Bool × Bool ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm (1 : Equiv.Perm V))⁻¹ e)).2)) =
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)) := by
      funext f; ext e
      · rfl
      · simp only [graphEdgePerm_one, inv_one, Equiv.Perm.one_apply]; rfl
    rw [hfun, erNullMeasure_def]
    exact (measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
      (fun _ ↦ bernoulliMeasure true false ps)
      (fun _ ↦ bernoulliMeasure true false ps)).map_eq
  have hlaw := hasLaw_erSub_sum_pi_pair
    ((bernoulliMeasure true false ps).prod (bernoulliMeasure true false ps))
    1 S (fun x ↦ x.1 && x.2) hand
  rw [hnull_eq] at hlaw; convert hlaw; simp [erSubOverlapCount_def]

private lemma choose_le_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hfac_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hdiv_le_fac : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp hfac_le]
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    calc (n.choose k : ℝ) * (k.factorial : ℝ)
        = (n.descFactorial k : ℝ) := by
          exact_mod_cast (mul_comm (n.choose k) k.factorial).trans
            (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      _ ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have hcomb := (mul_le_mul_of_nonneg_left hdiv_le_fac (Nat.cast_nonneg _)).trans hdesc
  rw [← le_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k)] at hcomb
  refine hcomb.trans_eq ?_
  rw [div_pow, div_pow, mul_pow]; field_simp [(Real.exp_pos 1).ne', hk_pos.ne']

private lemma bin_zero_real_gt_zero_eq_zero (m : ℕ) {q : unitInterval} (hq : (q : ℝ) = 0)
    {c : ℝ} (hc : 0 ≤ c) : Bin(m, q).real {k : ℕ | c < (k : ℝ)} = 0 := by
  have hq0 : q = 0 := Subtype.ext hq; subst hq0
  have h0 : Bin(m, (0 : unitInterval)).real {0} = 1 := by
    have h := binomial_real_Iic_eq_sum m 0 0
    rw [show (Set.Iic (0 : ℕ) : Set ℕ) = {0} by ext k; simp] at h; simp
  have h0c : Bin(m, (0 : unitInterval)).real ({0}ᶜ) = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), h0, sub_self]
  refine le_antisymm ((measureReal_mono (s₂ := ({0} : Set ℕ)ᶜ) (fun k hk hmem ↦ by
    change c < (k : ℝ) at hk
    have hk0 : k = 0 := by simpa using hmem
    rw [hk0] at hk; norm_num at hk; linarith) (measure_ne_top _ _)).trans_eq h0c)
    measureReal_nonneg

private lemma compl_erDenseGoodSubsetEvent_cond_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (π : Equiv.Perm V) {S : Finset V}
    (hS2 : 2 ≤ #S) (hSn : #S ≤ Fintype.card V) :
    (erPlantedCondMeasure V p s π).real {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S}
      ≤ 3 * Real.exp (-((#S : ℝ) *
        Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#S : ℝ)))) := by
  set n := Fintype.card V; set k := #S; set m := k.choose 2
  set L : ℝ := (k : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_pos : 0 < m := Nat.choose_pos hS2
  have hratio_gt1 : 1 < 2 * Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    rw [one_lt_div hk_pos]
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hSn
    nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hL_pos : 0 < L := mul_pos hk_pos (Real.log_pos hratio_gt1)
  let t : ℝ := √(2 * (m : ℝ) * (p : ℝ) * (s : ℝ) * L)
  have ht_eq : √(2 * (m : ℝ) * (p : ℝ) * (s : ℝ) * (k : ℝ) *
      Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ))) = t := by dsimp [t, L]; congr 1; ring
  have hsub_union : {q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) |
        (q, π) ∉ erDenseGoodSubsetEvent V p s S} ⊆
      {q | (erSubEdgeCount S q.1 : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t} ∪
      {q | (erSubRelabelEdgeCount S π q.2 : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t} ∪
      {q | erDenseZeta (p : ℝ) (s : ℝ) n k < (erSubOverlapCount S π q.1 q.2 : ℝ)} := by
    intro q hq
    simp only [Set.mem_ofPred_eq, mem_erDenseGoodSubsetEvent_iff, not_and, not_le] at hq
    by_cases h1 : (erSubEdgeCount S q.1 : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : (erSubRelabelEdgeCount S π q.2 : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (hq (ht_eq ▸ not_lt.mp h1) (ht_eq ▸ not_lt.mp h2))
  have h_edge_le : ∀ {X : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℕ},
      HasLaw X Bin(m, unitIntervalMul p s) (erPlantedCondMeasure V p s π) →
      (erPlantedCondMeasure V p s π).real {q | (X q : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t} ≤
        Real.exp (-L) := by
    intro X hX
    rcases (mul_nonneg p.2.1 s.2.1).eq_or_lt with hps0 | hps_pos
    · have ht0 : t = 0 := by dsimp [t]; rw [mul_assoc (2 * (m : ℝ)), ← hps0]; simp
      have : {q | (X q : ℝ) < (m : ℝ) * (p : ℝ) * (s : ℝ) - t} = ∅ := by
        ext q; simp [ht0, mul_assoc, ← hps0]
      rw [this, measureReal_empty]; exact (Real.exp_pos _).le
    · set μ : ℝ := (m : ℝ) * (p : ℝ) * (s : ℝ)
      have hμ_pos : 0 < μ := by
        dsimp [μ]; rw [mul_assoc]; exact mul_pos (Nat.cast_pos.mpr hm_pos) hps_pos
      set δ : ℝ := √(2 * L / μ)
      have hsub : {q | (X q : ℝ) < μ - t} ⊆
          {q | (X q : ℝ) ≤ (1 - δ) * ((m : ℝ) * ((unitIntervalMul p s : unitInterval) : ℝ))} := by
        intro q hq
        have hδμ : δ * μ = t := by
          dsimp [δ, t]; nth_rw 2 [← Real.sqrt_sq hμ_pos.le]
          rw [← Real.sqrt_mul (by positivity)]; congr 1
          field_simp [hμ_pos.ne']; dsimp [μ]
        change (X q : ℝ) < μ - t at hq
        change (X q : ℝ) ≤ (1 - δ) * ((m : ℝ) * ((p : ℝ) * (s : ℝ)))
        nlinarith [show μ = (m : ℝ) * ((p : ℝ) * (s : ℝ)) by dsimp [μ]; ring]
      have hprob : (erPlantedCondMeasure V p s π).real
          {q | (X q : ℝ) ≤ (1 - δ) * ((m : ℝ) * ((unitIntervalMul p s : unitInterval) : ℝ))} =
          Bin(m, unitIntervalMul p s).real
            {j : ℕ | (j : ℝ) ≤ (1 - δ) *
              ((m : ℝ) * ((unitIntervalMul p s : unitInterval) : ℝ))} := by
        rw [← hX.map_eq, map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]
        congr 1
      refine (measureReal_mono hsub).trans
        (hprob.trans_le ((binomial_chernoff_left m _ (Real.sqrt_nonneg _)).trans ?_))
      rw [Real.sq_sqrt (by positivity), coe_unitIntervalMul, ← mul_assoc (m : ℝ)]
      change Real.exp (-(2 * L / μ / 2) * μ) ≤ Real.exp (-L)
      rw [show -(2 * L / μ / 2) * μ = -L by field_simp [hμ_pos.ne']]
  have h1 := h_edge_le (hasLaw_erSubEdgeCount p s π S)
  have h2 := h_edge_le (hasLaw_erSubRelabelEdgeCount p s π S)
  have h3 : (erPlantedCondMeasure V p s π).real
      {q | erDenseZeta (p : ℝ) (s : ℝ) n k < (erSubOverlapCount S π q.1 q.2 : ℝ)} ≤
      Real.exp (-L) := by
    set r := unitIntervalMul (unitIntervalMul p s) s
    have hr_coe : (r : ℝ) = (p : ℝ) * (s : ℝ) ^ 2 := by simp only [r, coe_unitIntervalMul]; ring
    have hprob : (erPlantedCondMeasure V p s π).real
        {q | erDenseZeta (p : ℝ) (s : ℝ) n k < (erSubOverlapCount S π q.1 q.2 : ℝ)} =
        Bin(m, r).real {j : ℕ | erDenseZeta (p : ℝ) (s : ℝ) n k < (j : ℝ)} := by
      rw [← (hasLaw_erSubOverlapCount p s π S).map_eq,
        map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]; congr 1
    rw [hprob]
    rcases (mul_nonneg p.2.1 (sq_nonneg (s : ℝ))).eq_or_lt with hr0 | hr_pos
    · rw [bin_zero_real_gt_zero_eq_zero m (hr_coe.trans hr0.symm) (erDenseZeta_nonneg p.2.1 n k)]
      exact (Real.exp_pos _).le
    · have hsub : {j : ℕ | erDenseZeta (p : ℝ) (s : ℝ) n k < (j : ℝ)} ⊆
          {j : ℕ | ((m : ℝ) * (r : ℝ)) * Real.exp (1 + Real.lambertW
            (L / (Real.exp 1 * ((m : ℝ) * (r : ℝ))) - Real.exp (-1))) ≤ (j : ℝ)} := by
        intro j hj; change erDenseZeta (p : ℝ) (s : ℝ) n k < (j : ℝ) at hj
        have harg : L / (Real.exp 1 * ((m : ℝ) * (r : ℝ))) - Real.exp (-1) =
            (erDenseGamma (p : ℝ) (s : ℝ) n k - 1) / Real.exp 1 := by
          have hm_id : (2 : ℝ) * (m : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
            have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two k)
            push_cast at h; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h; exact h
          have hp0 : (p : ℝ) ≠ 0 := fun hp' ↦ by simp [hp'] at hr_pos
          have hs0 : (s : ℝ) ≠ 0 := fun hs' ↦ by simp [hs'] at hr_pos
          have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))
          rw [hr_coe, erDenseGamma_def, Real.exp_neg, ← one_div]; dsimp [L]
          field_simp [Real.exp_ne_zero 1, hk_pos.ne', hk1, hp0, hs0, (Nat.cast_pos.mpr hm_pos).ne']
          linear_combination -Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)) * hm_id
        have hζ_eq : (m : ℝ) * (r : ℝ) * Real.exp (1 + Real.lambertW
            (L / (Real.exp 1 * ((m : ℝ) * (r : ℝ))) - Real.exp (-1))) =
            erDenseZeta (p : ℝ) (s : ℝ) n k := by
          rw [harg, hr_coe, erDenseZeta_def]; dsimp [m]; ring
        change (m : ℝ) * (r : ℝ) * Real.exp _ ≤ (j : ℝ)
        rw [hζ_eq]; exact hj.le
      exact (measureReal_mono hsub).trans
        (binomial_chernoff_right_lambertW hm_pos (hr_coe ▸ hr_pos) hL_pos)
  have hu := (measureReal_mono hsub_union).trans
    ((measureReal_union_le (μ := erPlantedCondMeasure V p s π) _ _).trans
      (add_le_add (measureReal_union_le (μ := erPlantedCondMeasure V p s π) _ _) le_rfl))
  linarith

/-- **Non-asymptotic dense ER conditioning lemma (`lmm:cond_high_prob_dense_ER`)**:
`P((A, B, π) ∉ ℰ) ≤ 6 * exp (-log 2 * α n)`. -/
theorem erPlantedJointMeasure_real_compl_erDenseGoodEvent_le (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) :
    (erPlantedJointMeasure V p s).real (erDenseGoodEvent V p s)ᶜ ≤
      6 * Real.exp (-(Real.log 2) * erAlpha (p : ℝ) * (Fintype.card V : ℝ)) := by
  set n := Fintype.card V; set k₀ := max 2 ⌈erAlpha (p : ℝ) * (n : ℝ)⌉₊
  have hc_eq : (erPlantedJointMeasure V p s).real (erDenseGoodEvent V p s)ᶜ =
      ∫ π : Equiv.Perm V,
        (erPlantedCondMeasure V p s π).real {q | (q, π) ∉ erDenseGoodEvent V p s}
        ∂Equiv.Perm.uniformMeasure V := by
    rw [measureReal_def, erPlantedJointMeasure_def,
      Measure.bind_apply (measurableSet_erDenseGoodEvent V p s).compl
        (measurable_of_finite _).aemeasurable,
      Equiv.Perm.integral_uniformMeasure, lintegral_fintype, smul_eq_mul]
    simp_rw [Equiv.Perm.uniformMeasure_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_erDenseGoodEvent V p s).compl,
      Set.preimage_compl]
    rw [ENNReal.toReal_sum fun π _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.sum_mul,
      mul_comm]
    congr 1
  have hcond_le : ∀ π : Equiv.Perm V,
      (erPlantedCondMeasure V p s π).real {q | (q, π) ∉ erDenseGoodEvent V p s} ≤
      6 * Real.exp (-(Real.log 2) * erAlpha (p : ℝ) * (n : ℝ)) := by
    intro π
    let F_sub : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦
      erAlpha (p : ℝ) * (n : ℝ) ≤ (#S : ℝ) ∧ 2 ≤ #S
    have hsub : {q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) |
          (q, π) ∉ erDenseGoodEvent V p s} ⊆
        ⋃ S ∈ F_sub, {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, mem_erDenseGoodEvent_iff, not_forall] at hq
      obtain ⟨S, hSa, hS2, hqS⟩ := hq
      exact Set.mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSa, hS2⟩, hqS⟩
    have hsum_S := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le (μ := erPlantedCondMeasure V p s π) _ _)
    have hsplit : ∑ S ∈ F_sub, (erPlantedCondMeasure V p s π).real
          {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S} =
        ∑ k ∈ Finset.Icc k₀ n, ∑ S ∈ F_sub.filter (fun S ↦ #S = k),
          (erPlantedCondMeasure V p s π).real
            {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S} := by
      refine (Finset.sum_fiberwise_of_maps_to (fun S hS ↦ ?_) _).symm
      obtain ⟨hSa, hS2⟩ := (Finset.mem_filter.mp hS).2
      exact Finset.mem_Icc.mpr ⟨max_le hS2 (Nat.ceil_le.mpr hSa), Finset.card_le_univ S⟩
    have hk_bound : ∀ k ∈ Finset.Icc k₀ n,
        (∑ S ∈ F_sub.filter (fun S ↦ #S = k),
          (erPlantedCondMeasure V p s π).real
            {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S}) ≤ 3 * (1 / 2 : ℝ) ^ k := by
      intro k hk; obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
      have hk2 : 2 ≤ k := (le_max_left _ _).trans hk_lo
      have hcard_le : #(F_sub.filter (fun S ↦ #S = k)) ≤ n.choose k := by
        have hps : F_sub.filter (fun S ↦ #S = k) ⊆ Finset.univ.powersetCard k := fun S hS ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
        exact (Finset.card_le_card hps).trans_eq
          (by rw [Finset.card_powersetCard, Finset.card_univ])
      have hterm : ∀ S ∈ F_sub.filter (fun S ↦ #S = k),
          (erPlantedCondMeasure V p s π).real {q | (q, π) ∉ erDenseGoodSubsetEvent V p s S} ≤
          3 * Real.exp (-((k : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)))) :=
        fun S hS ↦ by
          have hSk : #S = k := (Finset.mem_filter.mp hS).2
          have hle := compl_erDenseGoodSubsetEvent_cond_prob_le p s π (hSk ▸ hk2) (hSk ▸ hk_hi)
          rwa [hSk] at hle
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard_le)
        (by positivity)).trans ?_
      have hk_pos : (0 : ℝ) < k := by positivity
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hexp_eq : Real.exp (-((k : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (k : ℝ)))) =
          (1 / 2 : ℝ) ^ k * ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k)⁻¹ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
          show 2 * Real.exp 1 * (n : ℝ) / (k : ℝ) = 2 * (Real.exp 1 * (n : ℝ) / (k : ℝ)) by ring,
          mul_pow, mul_inv, ← inv_pow, ← one_div]
      rw [← mul_assoc, mul_comm (n.choose k : ℝ) 3, mul_assoc, hexp_eq]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_three
      rw [mul_comm ((1 / 2 : ℝ) ^ k), ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr
        (choose_le_exp_div_pow n k (by omega)))
    have hgeom : ∑ k ∈ Finset.Icc k₀ n, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k₀ := by
      by_cases hkn : k₀ ≤ n
      · have hIcc : Finset.Icc k₀ n =
            Finset.image (fun j ↦ k₀ + j) (Finset.range (n + 1 - k₀)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - k₀, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by omega⟩
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        simp only [pow_add, ← Finset.mul_sum]
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n + 1 - k₀),
          show ((1 / 2 : ℝ) ^ (n + 1 - k₀) - 1) / (1 / 2 - 1) =
            2 * (1 - (1 / 2 : ℝ) ^ (n + 1 - k₀)) by ring]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1 - k₀) := by positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k₀]
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hpow_exp : (1 / 2 : ℝ) ^ k₀ ≤
        Real.exp (-(Real.log 2) * erAlpha (p : ℝ) * (n : ℝ)) := by
      have hk₀_ge : erAlpha (p : ℝ) * (n : ℝ) ≤ (k₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈erAlpha (p : ℝ) * (n : ℝ)⌉₊)
      have h12 : (1 / 2 : ℝ) ^ k₀ = Real.exp (-(Real.log 2) * (k₀ : ℝ)) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log two_pos, one_div], ← Real.exp_nat_mul]; ring_nf
      rw [h12, Real.exp_le_exp]; have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    calc (erPlantedCondMeasure V p s π).real {q | (q, π) ∉ erDenseGoodEvent V p s}
        ≤ ∑ k ∈ Finset.Icc k₀ n, 3 * (1 / 2 : ℝ) ^ k :=
          (hsum_S.trans_eq hsplit).trans (Finset.sum_le_sum hk_bound)
      _ = 3 * ∑ k ∈ Finset.Icc k₀ n, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * (1 / 2 : ℝ) ^ k₀ := by linarith
      _ ≤ 6 * Real.exp (-(Real.log 2) * erAlpha (p : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_exp (by norm_num)
  rw [hc_eq]
  exact (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (integrable_const _) hcond_le).trans_eq (by simp)

/-- Lower bound `1 - 6 * exp (-log 2 * α n) ≤ P(ℰ)`. -/
theorem one_sub_le_erPlantedJointMeasure_real_erDenseGoodEvent (V : Type*) [Fintype V]
    [DecidableEq V] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (p s : unitInterval) :
    1 - 6 * Real.exp (-(Real.log 2) * erAlpha (p : ℝ) * (Fintype.card V : ℝ)) ≤
      (erPlantedJointMeasure V p s).real (erDenseGoodEvent V p s) := by
  have hcompl := erPlantedJointMeasure_real_compl_erDenseGoodEvent_le V p s
  rw [probReal_compl_eq_one_sub (measurableSet_erDenseGoodEvent V p s)] at hcompl
  linarith

/-- **Asymptotic Lemma `lmm:cond_high_prob_dense_ER`**:
if `α n → ∞`, then `P((A, B, π) ∈ ℰ) → 1`. -/
theorem tendsto_erPlantedJointMeasure_real_erDenseGoodEvent_one
    {p s : ℕ → unitInterval}
    (hα : Tendsto (fun n : ℕ ↦ erAlpha (p n : ℝ) * (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (erPlantedJointMeasure (Fin n) (p n) (s n)).real (erDenseGoodEvent (Fin n) (p n) (s n)))
      atTop (𝓝 1) := by
  have harg : Tendsto (fun n : ℕ ↦ -(Real.log 2) * erAlpha (p n : ℝ) * (n : ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      (hα.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).congr
      fun n ↦ by dsimp only [Function.comp_apply]; ring
  have hexp0 : Tendsto (fun n : ℕ ↦
      6 * Real.exp (-(Real.log 2) * erAlpha (p n : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hexp0.const_sub 1)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  refine Eventually.of_forall fun n ↦ ?_
  have h := one_sub_le_erPlantedJointMeasure_real_erDenseGoodEvent (Fin n) (p n) (s n)
  rw [Fintype.card_fin] at h; simpa only [neg_mul] using h

end HighProbConditioning

/-! ### 3. Conditioned Second-Moment Reduction (`main.tex:8933-8980`) -/

section SecondMomentReduction

/-- Set of fixed points `F = {v : V | σ v = v}` of `σ : Equiv.Perm V`. -/
def erFixedPoints {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) : Finset V :=
  Finset.univ.filter fun v ↦ σ v = v

theorem erFixedPoints_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    erFixedPoints σ = Finset.univ.filter fun v ↦ σ v = v := by
  unfold erFixedPoints; rfl

@[simp, grind =]
theorem mem_erFixedPoints_iff {V : Type*} [Fintype V] [DecidableEq V] {σ : Equiv.Perm V}
    {v : V} : v ∈ erFixedPoints σ ↔ σ v = v := by
  simp [erFixedPoints_def]

theorem card_erFixedPoints_eq_nodeOrbitCount_one {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : #(erFixedPoints σ) = nodeOrbitCount σ 1 := by
  rw [erFixedPoints_def, nodeOrbitCount_def,
    ← one_mul #{c ∈ Finset.univ.image σ.cycleOrbit | #c = 1}, ← card_filter_orbit_eq σ 1]
  congr 1; ext v; simp [Equiv.Perm.cycleLength_eq_one_iff]

/-- The finset `𝒪_1(F)` of Type-I fixed-point edge orbits
`{{e} : e ∈ erSubEdges (erFixedPoints σ)}`. -/
def erFixedEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    Finset (Finset (OffDiagSym2 V)) :=
  (erSubEdges (erFixedPoints σ)).image fun e ↦ {e}

theorem erFixedEdgeOrbits_def {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    erFixedEdgeOrbits σ = (erSubEdges (erFixedPoints σ)).image fun e ↦ {e} := by
  unfold erFixedEdgeOrbits; rfl

private lemma graphEdgePerm_eq_self_of_mem_erSubEdges {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {e : OffDiagSym2 V} (he : e ∈ erSubEdges (erFixedPoints σ)) :
    graphEdgePerm σ e = e := by
  rw [mem_erSubEdges_iff] at he
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with | _ u v =>
  have hu : σ u = u := mem_erFixedPoints_iff.mp (he u (by simp))
  have hv : σ v = v := mem_erFixedPoints_iff.mp (he v (by simp))
  exact Subtype.ext (by change s(u, v).map σ = s(u, v); simp [hu, hv])

private lemma edgeOrbit_eq_singleton_of_mem_erSubEdges {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {e : OffDiagSym2 V} (he : e ∈ erSubEdges (erFixedPoints σ)) :
    edgeOrbit σ e = {e} := by
  ext e'; rw [mem_edgeOrbit_iff, Finset.mem_singleton]
  have hfix := graphEdgePerm_eq_self_of_mem_erSubEdges he
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ Function.IsFixedPt.perm_zpow hfix m,
    fun he' ↦ he' ▸ Equiv.Perm.SameCycle.rfl⟩

theorem erFixedEdgeOrbits_subset_allEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) : erFixedEdgeOrbits σ ⊆ allEdgeOrbits σ := by
  intro O hO
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (erFixedEdgeOrbits_def σ ▸ hO)
  exact allEdgeOrbits_def σ ▸ Finset.mem_image.mpr
    ⟨e, Finset.mem_univ _, edgeOrbit_eq_singleton_of_mem_erSubEdges he⟩

theorem card_erFixedEdgeOrbits {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    #(erFixedEdgeOrbits σ) = (nodeOrbitCount σ 1).choose 2 := by
  rw [erFixedEdgeOrbits_def, Finset.card_image_of_injective _ (fun _ _ h ↦
    Finset.singleton_injective h), card_erSubEdges, card_erFixedPoints_eq_nodeOrbitCount_one]

private lemma mem_erFixedEdgeOrbits_iff_edgeOrbit {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {e : OffDiagSym2 V} :
    edgeOrbit σ e ∈ erFixedEdgeOrbits σ ↔ e ∈ erSubEdges (erFixedPoints σ) := by
  rw [erFixedEdgeOrbits_def, Finset.mem_image]
  refine ⟨fun ⟨e', he', heq⟩ ↦ ?_,
    fun he ↦ ⟨e, he, (edgeOrbit_eq_singleton_of_mem_erSubEdges he).symm⟩⟩
  exact (Finset.mem_singleton.mp (heq ▸ self_mem_edgeOrbit σ e)) ▸ he'

private lemma prod_erFixedEdgeOrbits_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V)
    (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
    (∏ O ∈ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) =
      ∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2 := by
  rw [erFixedEdgeOrbits_def, Finset.prod_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [orbitFactor_def, Finset.prod_singleton, edgePairFactor_def,
    graphEdgePerm_eq_self_of_mem_erSubEdges he, sq]

private lemma erPlantedCondMeasure_dense_cond_eq_withDensity {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (hE0 : erPlantedJointMeasure V p s (erDenseGoodEvent V p s) ≠ 0) :
    let P_joint := erPlantedJointMeasure V p s
    let E := erDenseGoodEvent V p s
    let P' := (P_joint[|E]).map Prod.fst
    let L : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → Equiv.Perm V → ℝ :=
      fun q π ↦ ∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))
    let dens : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
      (P_joint.real E)⁻¹ *
        ∫ π : Equiv.Perm V, E.indicator (fun x ↦ L x.1 x.2) (q, π) ∂Equiv.Perm.uniformMeasure V
    P' = (erNullMeasure V p s).withDensity (fun q ↦ ENNReal.ofReal (dens q)) := by
  intro P_joint E P' L dens; classical
  have hmE : MeasurableSet E := measurableSet_erDenseGoodEvent V p s
  have hPpos : 0 < P_joint.real E := ENNReal.toReal_pos hE0 (measure_ne_top P_joint _)
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ erEdgeLR_nonneg p s _ _
  refine Measure.ext fun T hT ↦ ?_
  rw [Measure.map_apply measurable_fst hT, cond_apply hmE, withDensity_apply _ hT]
  have h_inter : P_joint (E ∩ Prod.fst ⁻¹' T) =
      ∫⁻ π : Equiv.Perm V,
        ∫⁻ q in T, ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π))
          ∂erNullMeasure V p s ∂Equiv.Perm.uniformMeasure V := by
    dsimp only [P_joint]
    rw [erPlantedJointMeasure_def, Measure.bind_apply (hmE.inter (measurable_fst hT))
      (measurable_of_finite _).aemeasurable]
    refine lintegral_congr fun π ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hmE.inter (measurable_fst hT)),
      erPlantedCondMeasure_eq_withDensity V hp hps π, withDensity_apply _ MeasurableSet.of_discrete,
      show (fun q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool) ↦ (q, π)) ⁻¹'
        (E ∩ Prod.fst ⁻¹' T) = T ∩ {q | (q, π) ∈ E} by ext q; simp [and_comm],
      ← lintegral_indicator (hT.inter MeasurableSet.of_discrete), ← lintegral_indicator hT]
    refine lintegral_congr fun q ↦ ?_
    by_cases hqT : q ∈ T <;> by_cases hqE : (q, π) ∈ E <;> simp [hqT, hqE, L]
  rw [h_inter, ← lintegral_const_mul _ (measurable_of_finite _), lintegral_fintype]
  have hc_eq : (P_joint E)⁻¹ = ENNReal.ofReal ((P_joint.real E)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hPpos, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P_joint _)]
  simp_rw [Equiv.Perm.uniformMeasure_singleton]
  have hsum_comm :
      (∑ π : Equiv.Perm V, ((P_joint E)⁻¹ * ∫⁻ q in T,
          ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π)) ∂erNullMeasure V p s) *
        (((Fintype.card V).factorial : ℝ≥0∞)⁻¹)) =
      ∫⁻ q in T, ∑ π : Equiv.Perm V,
        (((Fintype.card V).factorial : ℝ≥0∞)⁻¹ * (P_joint E)⁻¹) *
          ENNReal.ofReal (E.indicator (fun x ↦ L x.1 x.2) (q, π)) ∂erNullMeasure V p s := by
    rw [Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_comm _ (((Fintype.card V).factorial : ℝ≥0∞)⁻¹), ← mul_assoc,
        ← lintegral_const_mul _ (measurable_of_finite _)]]
    exact (lintegral_finsetSum _ fun _ _ ↦ measurable_const.mul (measurable_of_finite _)).symm
  rw [hsum_comm]
  refine setLIntegral_congr_fun hT fun q _ ↦ ?_
  dsimp only [dens]
  rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hPpos.le),
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    ENNReal.ofReal_natCast, ← hc_eq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hL_nn x.1 x.2) _),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_prod_erSubEdges_split {V : Type*} [Fintype V] [DecidableEq V]
    (p s : unitInterval) (σ : Equiv.Perm V) :
    let F := erFixedPoints σ
    let U := erSubEdges F
    let f₁ : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
      (∏ e ∈ U, erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
        ({q | (q, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s F}.indicator
          (fun _ ↦ (1 : ℝ)) q)
    let f₂ : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
      ∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q
    ∫ q, f₂ q * f₁ q ∂(erNullMeasure V p s) =
      (∫ q, f₂ q ∂(erNullMeasure V p s)) * ∫ q, f₁ q ∂(erNullMeasure V p s) := by
  intro F U f₁ f₂; classical
  set Q := erNullMeasure V p s
  set μ₀ := bernoulliMeasure true false (unitIntervalMul p s)
  let P_U : OffDiagSym2 V → Prop := fun e ↦ e ∈ U
  let φ := (MeasurableEquiv.arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OffDiagSym2 V ↦ Bool × Bool) P_U)
  let M₁ := @Measure.pi {e : OffDiagSym2 V // P_U e} (fun _ ↦ Bool × Bool)
    (Subtype.fintype P_U) _ (fun _ ↦ μ₀.prod μ₀)
  let M₂ := Measure.pi fun _ : {e : OffDiagSym2 V // ¬ P_U e} ↦ μ₀.prod μ₀
  have hmp : MeasurePreserving φ Q (M₁.prod M₂) := by
    dsimp only [φ, Q, M₁, M₂]; rw [erNullMeasure_def]
    exact (measurePreserving_piEquivPiSubtypeProd (fun _ : OffDiagSym2 V ↦ μ₀.prod μ₀)
        P_U).comp ((measurePreserving_arrowProdEquivProdArrow Bool Bool (OffDiagSym2 V)
          (fun _ ↦ μ₀) (fun _ ↦ μ₀)).symm)
  let g₁ : ({e : OffDiagSym2 V // P_U e} → Bool × Bool) → ℝ := fun w ↦
    let cA := ∑ e : {e : OffDiagSym2 V // P_U e}, if (w e).1 then (1 : ℕ) else 0
    let cB := ∑ e : {e : OffDiagSym2 V // P_U e}, if (w e).2 then (1 : ℕ) else 0
    let cAB := ∑ e : {e : OffDiagSym2 V // P_U e}, if (w e).1 && (w e).2 then (1 : ℕ) else 0
    let m : ℝ := ((#F).choose 2 : ℝ)
    let t : ℝ := √(2 * m * (p : ℝ) * (s : ℝ) * (#F : ℝ) *
      Real.log (2 * Real.exp 1 * (Fintype.card V : ℝ) / (#F : ℝ)))
    (∏ e : {e : OffDiagSym2 V // P_U e}, erEdgeLR p s (w e).1 (w e).2 ^ 2) *
      if m * (p : ℝ) * (s : ℝ) - t ≤ (cA : ℝ) ∧ m * (p : ℝ) * (s : ℝ) - t ≤ (cB : ℝ) ∧
        (cAB : ℝ) ≤ erDenseZeta (p : ℝ) (s : ℝ) (Fintype.card V) (#F) then 1 else 0
  let g₂ : ({e : OffDiagSym2 V // ¬ P_U e} → Bool × Bool) → ℝ := fun w ↦
    ∏ e : {e : OffDiagSym2 V // ¬ P_U e},
      erEdgeLR p s (w e).1 (w ⟨graphEdgePerm σ e.1, fun hmem ↦ by
        change graphEdgePerm σ e.1 ∈ U at hmem
        have hfix : graphEdgePerm σ e.1 = e.1 := graphEdgePerm_eq_self_of_mem_erSubEdges (by
          rw [mem_erSubEdges_iff] at hmem ⊢; intro v hv
          have hmem' : σ v ∈ (graphEdgePerm σ e.1).1 := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
          exact mem_erFixedPoints_iff.mpr
            (σ.injective (mem_erFixedPoints_iff.mp (hmem (σ v) hmem'))))
        exact e.2 (hfix ▸ hmem)⟩).2 * erEdgeLR p s (w e).1 (w e).2
  have hf₁_eq : ∀ q, f₁ q = g₁ (φ q).1 := fun q ↦ by
    have hprod : ∏ e ∈ U, erEdgeLR p s (q.1 e) (q.2 e) ^ 2 =
        ∏ e : {e : OffDiagSym2 V // P_U e}, erEdgeLR p s ((φ q).1 e).1 ((φ q).1 e).2 ^ 2 := by
      rw [← Finset.prod_attach U]; rfl
    have hcA : erSubEdgeCount F q.1 =
        ∑ e : {e : OffDiagSym2 V // P_U e}, if ((φ q).1 e).1 then 1 else 0 := by
      rw [erSubEdgeCount_def, ← Finset.sum_attach U]; rfl
    have hcB : erSubRelabelEdgeCount F 1 q.2 =
        ∑ e : {e : OffDiagSym2 V // P_U e}, if ((φ q).1 e).2 then 1 else 0 := by
      rw [erSubRelabelEdgeCount_one, erSubEdgeCount_def, ← Finset.sum_attach U]; rfl
    have hcAB : erSubOverlapCount F 1 q.1 q.2 =
        ∑ e : {e : OffDiagSym2 V // P_U e}, if ((φ q).1 e).1 && ((φ q).1 e).2 then 1 else 0 := by
      rw [erSubOverlapCount_def, ← Finset.sum_attach U]
      simp only [graphEdgePerm_one, Equiv.Perm.one_apply]; rfl
    dsimp only [f₁, g₁]; rw [hprod, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, mem_erDenseGoodSubsetEvent_iff, hcA, hcB, hcAB]
  have hf₂_eq : ∀ q, f₂ q = g₂ (φ q).2 := fun q ↦ by
    have hmaps : ∀ e ∈ Uᶜ, edgeOrbit σ e ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ := fun e he ↦ by
      rw [Finset.mem_compl] at he; rw [Finset.mem_sdiff]
      exact ⟨allEdgeOrbits_def σ ▸ Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩,
        fun hmem ↦ he (mem_erFixedEdgeOrbits_iff_edgeOrbit.mp hmem)⟩
    have horb_prod : (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q)
        = ∏ e ∈ Uᶜ, edgePairFactor (erEdgeLR p s) σ q e := by
      rw [← Finset.prod_fiberwise_of_maps_to hmaps (edgePairFactor (erEdgeLR p s) σ q)]
      refine Finset.prod_congr rfl fun O hO ↦ ?_
      obtain ⟨hO_all, hO_nfix⟩ := Finset.mem_sdiff.mp hO
      rw [allEdgeOrbits_def] at hO_all; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO_all
      have hfib : Uᶜ.filter (fun e ↦ edgeOrbit σ e = edgeOrbit σ e₀) = edgeOrbit σ e₀ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_compl, edgeOrbit_eq_iff_sameCycle,
          mem_edgeOrbit_iff, Equiv.Perm.sameCycle_comm]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heU ↦ hO_nfix ((edgeOrbit_eq_iff_sameCycle.mpr h.symm) ▸
          mem_erFixedEdgeOrbits_iff_edgeOrbit.mpr heU), h⟩⟩
      rw [hfib, orbitFactor_def]
    have hcomp_prod : ∏ e ∈ Uᶜ, edgePairFactor (erEdgeLR p s) σ q e =
        ∏ e : {e : OffDiagSym2 V // ¬ P_U e}, edgePairFactor (erEdgeLR p s) σ q e.1 := by
      rw [← Finset.prod_attach (Uᶜ)]
      exact Finset.prod_bij (fun e _ ↦ ⟨e.1, Finset.mem_compl.mp e.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨a, _⟩ _ ⟨b, _⟩ _ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl)
        (fun ⟨e, he⟩ _ ↦ ⟨⟨e, Finset.mem_compl.mpr he⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    dsimp only [f₂, g₂]; rw [horb_prod, hcomp_prod]; rfl
  have hL : ∫ q, f₂ q * f₁ q ∂Q = (∫ z₂, g₂ z₂ ∂M₂) * ∫ z₁, g₁ z₁ ∂M₁ := by
    rw [show (fun q ↦ f₂ q * f₁ q) = fun q ↦ g₂ (φ q).2 * g₁ (φ q).1 from
        funext fun q ↦ by simp [hf₁_eq, hf₂_eq],
      hmp.integral_comp' (fun z : _ × _ ↦ g₂ z.2 * g₁ z.1), integral_prod _ Integrable.of_finite]
    simp_rw [integral_mul_const]; exact integral_const_mul _ _
  have h1 : ∫ q, f₁ q ∂Q = ∫ z₁, g₁ z₁ ∂M₁ := by
    rw [show f₁ = fun q ↦ g₁ (φ q).1 from funext hf₁_eq,
      hmp.integral_comp' (fun z : _ × _ ↦ g₁ z.1), integral_prod _ Integrable.of_finite]
    simp [integral_const]
  have h2 : ∫ q, f₂ q ∂Q = ∫ z₂, g₂ z₂ ∂M₂ := by
    rw [show f₂ = fun q ↦ g₂ (φ q).2 from funext hf₂_eq,
      hmp.integral_comp' (fun z : _ × _ ↦ g₂ z.2), integral_prod _ Integrable.of_finite]
    simp [integral_const]
  rw [hL, h1, h2]

private lemma integral_prod_nonFixedEdgeOrbits_eq {V : Type*} [Fintype V] [DecidableEq V]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1) (σ : Equiv.Perm V) :
    ∫ q, (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q)
        ∂(erNullMeasure V p s) =
      ∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O)) := by
  have hind := (iIndepFun_orbitFactor (V := V) (bernoulliMeasure true false (unitIntervalMul p s))
    (L := erEdgeLR p s) (measurable_of_finite _) σ).precomp
    (g := fun O : {O : Finset (OffDiagSym2 V) // O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ} ↦
      (⟨O.1, (Finset.mem_sdiff.mp O.2).1⟩ : allEdgeOrbits σ))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : allEdgeOrbits σ → _) h))
  have hprod_eq : (fun q ↦ ∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ,
      orbitFactor (erEdgeLR p s) σ O q) =
      fun q ↦ ∏ O : {O : Finset (OffDiagSym2 V) // O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ},
        orbitFactor (erEdgeLR p s) σ O.1 q :=
    funext fun q ↦ (Finset.prod_coe_sort (allEdgeOrbits σ \ erFixedEdgeOrbits σ) _).symm
  rw [hprod_eq, erNullMeasure_def V p s,
    hind.integral_fun_prod_eq_prod_integral (fun _ ↦ Integrable.of_finite.aestronglyMeasurable),
    ← erNullMeasure_def V p s]
  dsimp only
  rw [Finset.prod_coe_sort (allEdgeOrbits σ \ erFixedEdgeOrbits σ)
    (fun O ↦ ∫ q, orbitFactor (erEdgeLR p s) σ O q ∂erNullMeasure V p s)]
  refine Finset.prod_congr rfl fun O hO ↦ ?_
  have hOall : O ∈ allEdgeOrbits σ := (Finset.mem_sdiff.mp hO).1
  rw [allEdgeOrbits_def] at hOall; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hOall
  simpa [erNullMeasure_def] using er_integral_orbitFactor hp hps σ e₀

/-- **Conditioned second-moment reduction for dense Erdős–Rényi** (`main.tex:8935-8980`). -/
theorem erDenseCondSecondMoment_le (V : Type*) [Fintype V] [DecidableEq V]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    {p s : unitInterval} (hp : 0 < (p : ℝ)) (hps : (p : ℝ) * (s : ℝ) < 1)
    (hE0 : erPlantedJointMeasure V p s (erDenseGoodEvent V p s) ≠ 0) :
    let P_joint := erPlantedJointMeasure V p s
    let E := erDenseGoodEvent V p s
    let P' := (P_joint[|E]).map Prod.fst
    let Q := erNullMeasure V p s
    P' ≪ Q ∧
    Integrable (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) Q ∧
    ∫ q, (P'.rnDeriv Q q).toReal ^ 2 ∂Q ≤
      ((P_joint.real E)⁻¹) ^ 2 *
        ∫ σ : Equiv.Perm V,
          (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p : ℝ) * (Fintype.card V : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))
           else
            (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) *
              ∫ q, (∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
                ({q | (q, (1 : Equiv.Perm V)) ∈
                  erDenseGoodSubsetEvent V p s (erFixedPoints σ)}.indicator
                  (fun _ ↦ (1 : ℝ)) q) ∂Q)
          ∂Equiv.Perm.uniformMeasure V := by
  intro P_joint E P' Q; classical
  let L : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → Equiv.Perm V → ℝ :=
    fun q π ↦ ∏ e : OffDiagSym2 V, erEdgeLR p s (q.1 e) (q.2 (graphEdgePerm π e))
  let c : ℝ := (P_joint.real E)⁻¹
  let dens : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun q ↦
    c * ∫ π : Equiv.Perm V, E.indicator (fun x ↦ L x.1 x.2) (q, π) ∂Equiv.Perm.uniformMeasure V
  have hP'eq : P' = Q.withDensity (fun q ↦ ENNReal.ofReal (dens q)) :=
    erPlantedCondMeasure_dense_cond_eq_withDensity hp hps hE0
  have hL_nn : ∀ q π, 0 ≤ L q π := fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ erEdgeLR_nonneg p s _ _
  have hdens_nn : ∀ q, 0 ≤ dens q := fun q ↦ mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg fun π ↦ Set.indicator_nonneg (fun _ _ ↦ hL_nn q π) _)
  have hrn_real : (fun q ↦ (P'.rnDeriv Q q).toReal ^ 2) =ᵐ[Q] fun q ↦ dens q ^ 2 := by
    filter_upwards [hP'eq ▸ Measure.rnDeriv_withDensity Q (measurable_of_finite _)] with q hq
    rw [hq, ENNReal.toReal_ofReal (hdens_nn q)]
  refine ⟨hP'eq ▸ withDensity_absolutelyContinuous Q _, Integrable.of_finite, ?_⟩
  rw [integral_congr_ae hrn_real]
  let g : Equiv.Perm V → ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) → ℝ := fun π q ↦
    E.indicator (fun x ↦ L x.1 x.2) (q, π)
  have hsq_eq : ∀ q, dens q ^ 2 =
      c ^ 2 * ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := fun q ↦ by
    dsimp only [dens]; rw [mul_pow]; congr 1
    rw [Equiv.Perm.integral_uniformMeasure, sq, Equiv.Perm.integral_uniformMeasure,
      smul_eq_mul, smul_eq_mul]
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ by dsimp only [g]; ring
  simp_rw [hsq_eq]; rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  have hQ_fubini :
      (∫ q, ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, g π q * g π' q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V ∂Q) =
      ∫ π : Equiv.Perm V, ∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine congrArg _ (Finset.sum_congr rfl fun π _ ↦ ?_)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hshift_π : ∀ π : Equiv.Perm V,
      (∫ π' : Equiv.Perm V, ∫ q, g π q * g π' q ∂Q ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q ∂Equiv.Perm.uniformMeasure V := fun π ↦ by
    have hmp : MeasurePreserving (fun σ : Equiv.Perm V ↦ π * σ)
        (Equiv.Perm.uniformMeasure V) (Equiv.Perm.uniformMeasure V) :=
      ⟨measurable_of_finite _, Equiv.Perm.map_mulLeft_uniformMeasure π⟩
    conv_lhs => rw [← hmp.map_eq, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
  have hswap :
      (∫ π : Equiv.Perm V, ∫ σ : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
          ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V) =
      ∫ σ : Equiv.Perm V, ∫ π : Equiv.Perm V, ∫ q, g π q * g (π * σ) q ∂Q
        ∂Equiv.Perm.uniformMeasure V ∂Equiv.Perm.uniformMeasure V := by
    simp_rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [hQ_fubini]; simp_rw [hshift_π]; rw [hswap]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  have hinner_le : ∀ π : Equiv.Perm V, (∫ q, g π q * g (π * σ) q ∂Q) ≤
      if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p : ℝ) * (Fintype.card V : ℝ)⌋₊ then
        ∏ O ∈ allEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))
      else
        (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O))) *
          ∫ q, (∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
            ({q | (q, (1 : Equiv.Perm V)) ∈
              erDenseGoodSubsetEvent V p s (erFixedPoints σ)}.indicator
              (fun _ ↦ (1 : ℝ)) q) ∂Q := fun π ↦ by
    let T : ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) ≃ᵐ
        ((OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :=
      (MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ Bool) (graphEdgePerm π)⁻¹)
    have hT_apply (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
        T q = (q.1, relabelGraph π q.2) := by
      ext e <;> [rfl; (change (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ Bool)
        (graphEdgePerm π)⁻¹) q.2 e = _; rw [MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast]; rfl)]
    have hmp_B : MeasurePreserving T Q Q := by
      dsimp only [Q, T]; rw [erNullMeasure_def]
      exact (MeasurePreserving.id _).prod (measurePreserving_piCongrLeft
        (fun _ : OffDiagSym2 V ↦ bernoulliMeasure true false (unitIntervalMul p s))
        (graphEdgePerm π)⁻¹)
    have hprod_eq (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
        L q π * L q (π * σ) = ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q) := by
      rw [← prod_orbitFactor_eq (erEdgeLR p s) σ (T q), hT_apply]
      dsimp only [L]; simp_rw [edgePairFactor_def]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [relabelGraph_apply, relabelGraph_apply, graphEdgePerm_mul, Equiv.Perm.mul_apply, mul_comm]
    have hg_le (π' : Equiv.Perm V) (q) : g π' q ≤ L q π' := by
      dsimp only [g]
      by_cases h : (q, π') ∈ E
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact hL_nn q π'
    split_ifs with hcase
    · have hpt1 (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
          g π q * g (π * σ) q ≤ ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q) := by
        rw [← hprod_eq q]
        exact mul_le_mul (hg_le π q) (hg_le (π * σ) q)
          (Set.indicator_nonneg (fun x _ ↦ hL_nn x.1 x.2) _) (hL_nn q π)
      calc ∫ q, g π q * g (π * σ) q ∂Q
          ≤ ∫ q, ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q) ∂Q :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt1
        _ = ∫ q, ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q ∂Q :=
            hmp_B.integral_comp' (fun q ↦ ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q)
        _ = ∏ O ∈ allEdgeOrbits σ, (1 + erCorr p s ^ (2 * #O)) := by
            simp_rw [← prod_orbitFactor_eq]
            dsimp only [Q]; rw [erNullMeasure_def, integral_prod_orbitFactor_eq _
              (measurable_of_finite _) σ]
            refine Finset.prod_congr rfl fun O hO ↦ ?_
            rw [allEdgeOrbits_def] at hO; obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp hO
            simpa [erNullMeasure_def] using er_integral_orbitFactor hp hps σ e₀
    · have hα_lt : erAlpha (p : ℝ) * (Fintype.card V : ℝ) < (#(erFixedPoints σ) : ℝ) := by
        rw [card_erFixedPoints_eq_nodeOrbitCount_one]
        exact (Nat.floor_lt (mul_nonneg (erAlpha_nonneg p.2.1 p.2.2) (Nat.cast_nonneg _))).mp
          (not_le.mp hcase)
      have hpt2 (q : (OffDiagSym2 V → Bool) × (OffDiagSym2 V → Bool)) :
          g π q * g (π * σ) q ≤
            (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q)) *
            ((∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s ((T q).1 e) ((T q).2 e) ^ 2) *
              ({r | (r, (1 : Equiv.Perm V)) ∈
                erDenseGoodSubsetEvent V p s (erFixedPoints σ)}.indicator
                (fun _ ↦ (1 : ℝ)) (T q))) := by
        have hsplit_orb : ∏ O ∈ allEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q) =
            (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O (T q)) *
              (∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s ((T q).1 e) ((T q).2 e) ^ 2) := by
          rw [← prod_erFixedEdgeOrbits_eq p s σ (T q),
            ← Finset.prod_sdiff (erFixedEdgeOrbits_subset_allEdgeOrbits σ), mul_comm]
        rw [← mul_assoc, ← hsplit_orb, ← hprod_eq q]; dsimp only [g]
        by_cases h1 : (q, π) ∈ E
        · have hsub_F : T q ∈ {r | (r, (1 : Equiv.Perm V)) ∈
              erDenseGoodSubsetEvent V p s (erFixedPoints σ)} := by
            change (T q, (1 : Equiv.Perm V)) ∈ erDenseGoodSubsetEvent V p s (erFixedPoints σ)
            rw [hT_apply, ← erDenseGoodSubsetEvent_relabel_iff]
            exact mem_erDenseGoodSubsetEvent_of_mem_erDenseGoodEvent h1 hα_lt.le
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem hsub_F, mul_one]
          exact mul_le_mul_of_nonneg_left (hg_le (π * σ) q) (hL_nn q π)
        · rw [Set.indicator_of_notMem h1, zero_mul]
          exact mul_nonneg (mul_nonneg (hL_nn q π) (hL_nn q (π * σ)))
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      calc ∫ q, g π q * g (π * σ) q ∂Q
          ≤ ∫ q, (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ,
                orbitFactor (erEdgeLR p s) σ O (T q)) *
              ((∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s ((T q).1 e) ((T q).2 e) ^ 2) *
                ({r | (r, (1 : Equiv.Perm V)) ∈
                  erDenseGoodSubsetEvent V p s (erFixedPoints σ)}.indicator
                  (fun _ ↦ (1 : ℝ)) (T q))) ∂Q :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt2
        _ = _ := by
            rw [hmp_B.integral_comp' (fun q ↦
                (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, orbitFactor (erEdgeLR p s) σ O q) *
                ((∏ e ∈ erSubEdges (erFixedPoints σ), erEdgeLR p s (q.1 e) (q.2 e) ^ 2) *
                  ({r | (r, (1 : Equiv.Perm V)) ∈
                    erDenseGoodSubsetEvent V p s (erFixedPoints σ)}.indicator
                    (fun _ ↦ (1 : ℝ)) q))),
              integral_prod_erSubEdges_split p s σ,
              integral_prod_nonFixedEdgeOrbits_eq hp hps σ]
  exact (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) hinner_le).trans_eq (by simp [integral_const])

end SecondMomentReduction
end Papers.arxiv_2008_10097
