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

public import «Papers».arxiv_2012_03276.Defs
public import PaperLib.Probability.StatisticalMechanics.RandomCurrent
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.LinearCombination

/-!
# Modified Simon's Inequality for the $q = 2$ Random-Cluster Model

Formalization of Lemma 1 (Modified Simon's inequality) from Yacine Aoun (2020), *Short proof of
the sharpness of the phase transition for the random-cluster model with $q=2$* (`arXiv:2012.03276`):

- Elementary hyperbolic tangent bound $\tanh(-\tfrac{1}{2}\log(1 - p)) = \frac{p}{2 - p} \le p$
  for $p \in [0, 1)$, matching the FK–Ising edge probability $p = 1 - e^{-2J}$.
- Induced sub-multigraphs `subMultigraphEdges`, `subMultigraphEnds` and boundary edge endpoints
  `multigraphBoundaryEdges`, `boundaryInVertex`, `boundaryOutVertex`.
- `simon_inequality_multigraph`: Simon's inequality for finite ferromagnetic multigraph Ising
  models via the random-current switching lemma (`ProbabilityTheory.switching_lemma`), single-edge
  parity decomposition (`tsum_odd_pow_div_factorial_eq_sinh` and
  `tsum_even_pow_div_factorial_eq_cosh`), and boundary exit in `doubleCurrentOpenGraph`.
- `modified_simons_inequality_finite`: finite-volume modified Simon's inequality for
  $\mu_{\Lambda, p, 2}$ on nested finite sets $S \subseteq T \subseteq \mathbb{Z}^d$ with
  $0 \in S$ and $z \in T \setminus S$, for all $p \in [0, 1]$.

## Main declarations
- `Papers.«arxiv-2012.03276».tanh_neg_half_log_one_sub_le`.
- `Papers.«arxiv-2012.03276».subMultigraphEdges`, `Papers.«arxiv-2012.03276».subMultigraphEnds`,
  `Papers.«arxiv-2012.03276».multigraphBoundaryEdges`,
  `Papers.«arxiv-2012.03276».boundaryInVertex`, `Papers.«arxiv-2012.03276».boundaryOutVertex`.
- `Papers.«arxiv-2012.03276».simon_inequality_multigraph`.
- `Papers.«arxiv-2012.03276».modified_simons_inequality_finite`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 2 (`Proof of Theorem 1`, lines
  69–76): Lemma 1 (Modified Simon's inequality) and the remark
  $\tanh(-\frac{1}{2}\log(1 - p)) \le p$.
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Nat

/-! ### Hyperbolic tangent and FK–Ising coupling estimates -/

section TanhBound

/-- Exact algebraic identity $\tanh(-\tfrac{1}{2}\log(1 - p)) = \frac{p}{2 - p}$ for $p < 1$. -/
theorem tanh_neg_half_log_one_sub_eq {p : ℝ} (hp1 : p < 1) :
    Real.tanh (-(1 / 2 : ℝ) * Real.log (1 - p)) = p / (2 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set j : ℝ := -(1 / 2 : ℝ) * Real.log (1 - p)
  have hexp_neg2 : Real.exp (-2 * j) = 1 - p := by
    rw [show -2 * j = Real.log (1 - p) by dsimp [j]; ring, Real.exp_log h1p]
  have hexp_mul : Real.exp j * Real.exp (-j) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp (-j) * Real.exp (-j) = 1 - p := by
    rw [← Real.exp_add, show -j + -j = -2 * j by ring, hexp_neg2]
  have hden : Real.exp j + Real.exp (-j) ≠ 0 :=
    (add_pos (Real.exp_pos j) (Real.exp_pos (-j))).ne'
  have h1 : (Real.exp j - Real.exp (-j)) * (2 - p) = p * (Real.exp j + Real.exp (-j)) := by
    linear_combination -2 * Real.exp j * hsq + 2 * Real.exp (-j) * hexp_mul
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff hden (by linarith)]
  exact h1

/-- For $p \in [0, 1)$, $\tanh(-\tfrac{1}{2}\log(1 - p)) \le p$. -/
theorem tanh_neg_half_log_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Real.tanh (-(1 / 2 : ℝ) * Real.log (1 - p)) ≤ p := by
  rw [tanh_neg_half_log_one_sub_eq hp1, div_le_iff₀ (by linarith)]
  nlinarith

/-- For $p \in [0, 1)$, setting $J_e = -\tfrac{1}{2}\log(1 - p)$ recovers
`fkIsingEdgeProb J = p`. -/
theorem fkIsingEdgeProb_neg_half_log_one_sub {E : Type*} {p : ℝ} (hp1 : p < 1) :
    fkIsingEdgeProb (fun _ : E ↦ -(1 / 2 : ℝ) * Real.log (1 - p)) = fun _ ↦ p := by
  funext e
  rw [fkIsingEdgeProb_def, show -2 * (-(1 / 2 : ℝ) * Real.log (1 - p)) = Real.log (1 - p) by ring,
    Real.exp_log (sub_pos.mpr hp1)]
  ring

private lemma cosh_sub_one_le_tanh_mul_sinh (x : ℝ) :
    Real.cosh x - 1 ≤ Real.tanh x * Real.sinh x := by
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsq : Real.sinh x * Real.sinh x = Real.cosh x ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq x
  have hc_ge : 1 ≤ Real.cosh x := by nlinarith [sq_nonneg (Real.sinh x)]
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ hc_pos]
  nlinarith

end TanhBound

/-! ### Induced sub-multigraphs and boundary edge endpoints -/

section SubMultigraphAndBoundary

variable {V E : Type*}

/-- Subtype of multigraph edges whose endpoints both belong to `S : Finset V`. -/
abbrev subMultigraphEdges (ends : E → Sym2 V) (S : Finset V) : Type _ :=
  {e : E // ∀ x ∈ ends e, x ∈ S}

/-- Restriction of an unordered pair in `Sym2 V` whose vertices lie in `S` to `Sym2 S`. -/
def sym2Restrict (S : Finset V) (s : Sym2 V) (hs : ∀ x ∈ s, x ∈ S) : Sym2 S :=
  Quot.hrecOn (motive := fun s ↦ (∀ x ∈ s, x ∈ S) → Sym2 S) s
    (fun p hp ↦ s(⟨p.1, hp p.1 (Sym2.mem_mk_left _ _)⟩, ⟨p.2, hp p.2 (Sym2.mem_mk_right _ _)⟩))
    (fun p q h ↦ by
      cases h with
      | refl => rfl
      | swap x y =>
        refine Function.hfunext (propext (forall_congr' fun z ↦ ?_)) fun _ _ _ ↦
          heq_of_eq Sym2.eq_swap
        simp only [Sym2.mem_iff]; tauto)
    hs

/-- Endpoint map of the induced sub-multigraph on `S : Finset V`. -/
def subMultigraphEnds (ends : E → Sym2 V) (S : Finset V)
    (e : subMultigraphEdges ends S) : Sym2 S :=
  sym2Restrict S (ends e.1) e.2

/-- Definitional unfolding of `subMultigraphEnds`. -/
theorem subMultigraphEnds_def (ends : E → Sym2 V) (S : Finset V)
    (e : subMultigraphEdges ends S) :
    subMultigraphEnds ends S e = sym2Restrict S (ends e.1) e.2 := rfl

/-- When `ends e.1 = s(u, v)` with `hu : u ∈ S` and `hv : v ∈ S`, `subMultigraphEnds` evaluates
to `s(⟨u, hu⟩, ⟨v, hv⟩)`. -/
theorem subMultigraphEnds_eq_mk {ends : E → Sym2 V} {S : Finset V}
    (e : subMultigraphEdges ends S) {u v : V} (he : ends e.1 = s(u, v))
    (hu : u ∈ S) (hv : v ∈ S) :
    subMultigraphEnds ends S e = s(⟨u, hu⟩, ⟨v, hv⟩) := by
  have haux : ∀ (s : Sym2 V) (hs : ∀ x ∈ s, x ∈ S), s = s(u, v) →
      sym2Restrict S s hs = s(⟨u, hu⟩, ⟨v, hv⟩) := by
    rintro s hs rfl
    rfl
  exact haux (ends e.1) e.2 he

/-- Finset of edges of a finite multigraph with one endpoint in `S` and one endpoint outside `S`. -/
def multigraphBoundaryEdges [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e : E ↦ ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S

/-- Definitional unfolding of `multigraphBoundaryEdges`. -/
theorem multigraphBoundaryEdges_def [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (S : Finset V) :
    multigraphBoundaryEdges ends S =
      Finset.univ.filter fun e : E ↦ ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S := rfl

@[simp, grind =]
theorem mem_multigraphBoundaryEdges [Fintype V] [Fintype E] [DecidableEq V]
    {ends : E → Sym2 V} {S : Finset V} {e : E} :
    e ∈ multigraphBoundaryEdges ends S ↔ ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S := by
  simp [multigraphBoundaryEdges_def]

/-- The unique endpoint inside `S` of a boundary edge of `S`. -/
noncomputable def boundaryInVertex (ends : E → Sym2 V) (S : Finset V) (e : E)
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) : S :=
  ⟨he.choose, he.choose_spec.choose_spec.2.1⟩

/-- The unique endpoint outside `S` of a boundary edge of `S`. -/
noncomputable def boundaryOutVertex (ends : E → Sym2 V) (S : Finset V) (e : E)
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) : V :=
  he.choose_spec.choose

/-- `boundaryOutVertex` lies outside `S`. -/
theorem boundaryOutVertex_notMem (ends : E → Sym2 V) (S : Finset V) (e : E)
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) :
    boundaryOutVertex ends S e he ∉ S :=
  he.choose_spec.choose_spec.2.2

/-- Every boundary edge has endpoints `s((boundaryInVertex ...).1, boundaryOutVertex ...)`. -/
theorem ends_eq_boundaryVertices (ends : E → Sym2 V) (S : Finset V) (e : E)
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) :
    ends e = s((boundaryInVertex ends S e he).1, boundaryOutVertex ends S e he) :=
  he.choose_spec.choose_spec.1

/-- Uniqueness of the inner and outer endpoints of a boundary edge. -/
theorem boundaryVertices_eq_of_ends {ends : E → Sym2 V} {S : Finset V} {e : E}
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) {u v : V}
    (huv : ends e = s(u, v)) (hu : u ∈ S) (hv : v ∉ S) :
    boundaryInVertex ends S e he = ⟨u, hu⟩ ∧ boundaryOutVertex ends S e he = v := by
  have h1 := (ends_eq_boundaryVertices ends S e he).symm.trans huv
  rcases Sym2.eq_iff.mp h1 with ⟨h_in, h_out⟩ | ⟨h_in, h_out⟩
  · exact ⟨Subtype.ext h_in, h_out⟩
  · exact absurd (h_in ▸ (boundaryInVertex ends S e he).2) hv

private def boundaryEdgeToExt (ends : E → Sym2 V) (S : Finset V) (e : E)
    (he : ∃ u v, ends e = s(u, v) ∧ u ∈ S ∧ v ∉ S) :
    {e' : E // ¬ ∀ x ∈ ends e', x ∈ S} :=
  ⟨e, fun hall ↦ by
    obtain ⟨u, w, heq, _, hw⟩ := he
    exact hw (hall w (heq ▸ Sym2.mem_mk_right u w))⟩

end SubMultigraphAndBoundary

/-! ### Simon's inequality for finite ferromagnetic multigraph Ising models -/

section SimonMultigraph

private lemma norm_ite_zero_le (P : Prop) [Decidable P] (x : ℝ) :
    ‖if P then x else 0‖ ≤ ‖x‖ := by
  split_ifs <;> simp

private lemma summable_ite_of_nonneg {α : Type*} (P : α → Prop) [DecidablePred P]
    {f : α → ℝ} (hnn : ∀ a, 0 ≤ f a) (hs : Summable f) :
    Summable fun a ↦ if P a then f a else 0 :=
  Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> [exact hnn a; exact le_rfl])
    (fun a ↦ by split_ifs <;> [exact le_rfl; exact hnn a]) hs

private lemma summable_prod_norm {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable fun a ↦ ‖f a‖) (hg : Summable fun b ↦ ‖g b‖) :
    Summable fun p : α × β ↦ ‖f p.1 * g p.2‖ :=
  (summable_mul_of_summable_norm
    (hf.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
    (hg.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun _ ↦
    (norm_mul _ _).symm

private lemma summable_currentWeight_prod_norm {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (J₁ : E₁ → ℝ) (J₂ : E₂ → ℝ) :
    Summable fun p : (E₁ → ℕ) × (E₂ → ℕ) ↦ ‖currentWeight J₁ p.1 * currentWeight J₂ p.2‖ :=
  summable_prod_norm (summable_currentWeight_norm J₁) (summable_currentWeight_norm J₂)

private lemma summable_finset_sum_of_nonneg {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hnn : ∀ i ∈ s, ∀ a, 0 ≤ f i a) (hs : ∀ i ∈ s, Summable (f i)) :
    Summable fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hs i (Finset.mem_insert_self i s)).add
      (ih (fun j hj ↦ hnn j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)))

private lemma symmDiff_singleton_pair {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    symmDiff ({x} : Finset α) {y} = {x, y} := by
  ext z; simp only [Finset.mem_symmDiff, mem_singleton, mem_insert]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
  · rintro (rfl | rfl) <;> simp [hxy, Ne.symm hxy]

private lemma fkMultiIsingExpect_twoPoint_eq_div {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (x y : V) :
    fkMultiIsingExpect ends J (fun σ ↦ isingSpin (σ x) * isingSpin (σ y)) =
      currentPartition ends J (symmDiff {x} {y}) / currentPartition ends J ∅ := by
  have hprod : ∀ σ : V → Bool,
      isingSpin (σ x) * isingSpin (σ y) = isingSpinProd (symmDiff {x} {y}) σ := fun σ ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [← sq]
    · rw [symmDiff_singleton_pair hxy, isingSpinProd_def, Finset.prod_pair hxy]
  have hexp : fkMultiIsingExpect ends J (fun σ ↦ isingSpin (σ x) * isingSpin (σ y)) =
      multigraphIsingExpect ends J (isingSpinProd (symmDiff {x} {y})) := by
    rw [fkMultiIsingExpect_def, multigraphIsingExpect_def]
    simp_rw [multigraphBoltzmannWeight_def, fkMultiBoltzmannWeight_def, fkEdgeSpinProd_def,
      hprod, mul_comm]
    congr 1 <;>
      exact Finset.sum_congr (congr_arg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _))
        fun _ _ ↦ rfl
  rw [hexp, multigraphIsingExpect_isingSpinProd_eq_div]

private lemma currentSources_subMultigraph_iff {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) (S : Finset V) (n : subMultigraphEdges ends S → ℕ)
    (B : Finset V) :
    currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n = B ↔
      B ⊆ S ∧ currentSources (subMultigraphEnds ends S) n = B.subtype (· ∈ S) := by
  have hsub : currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n ⊆ S := by
    intro x hx
    rw [mem_currentSources_iff, currentDegree_def] at hx
    by_contra hxS
    have hzero : ∀ e : subMultigraphEdges ends S, edgeIncidence x (ends e.1) = 0 := fun e ↦ by
      have ⟨a, b, hab⟩ : ∃ a b, ends e.1 = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) (ends e.1)
      have ha : a ∈ S := e.2 a (hab ▸ Sym2.mem_mk_left a b)
      have hb : b ∈ S := e.2 b (hab ▸ Sym2.mem_mk_right a b)
      rw [hab, edgeIncidence_mk]
      simp [show a ≠ x from fun h ↦ hxS (h ▸ ha), show b ≠ x from fun h ↦ hxS (h ▸ hb)]
    simp [hzero] at hx
  have hdeg : ∀ u : S, currentDegree (subMultigraphEnds ends S) n u =
      currentDegree (fun e : subMultigraphEdges ends S ↦ ends e.1) n u.1 := fun u ↦ by
    simp only [currentDegree_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have ⟨a, b, hab⟩ : ∃ a b, ends e.1 = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) (ends e.1)
    have ha : a ∈ S := e.2 a (hab ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ S := e.2 b (hab ▸ Sym2.mem_mk_right a b)
    rw [subMultigraphEnds_eq_mk e hab ha hb, hab, edgeIncidence_mk, edgeIncidence_mk]
    simp [Subtype.ext_iff]
  constructor
  · intro hB
    refine ⟨hB ▸ hsub, ?_⟩
    ext u
    rw [← hB]
    simp only [mem_currentSources_iff, hdeg u, Finset.mem_subtype]
  · rintro ⟨hBS, hB⟩
    ext x
    by_cases hx : x ∈ S
    · have hu := Finset.ext_iff.mp hB ⟨x, hx⟩
      simpa [mem_currentSources_iff, hdeg ⟨x, hx⟩, hx] using hu
    · exact ⟨fun h ↦ absurd (hsub h) hx, fun h ↦ absurd (hBS h) hx⟩

private lemma currentPartition_split_subMultigraph {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) (J : E → ℝ) (S : Finset V) (A : Finset V) :
    currentPartition ends J A =
      ∑' n_ext : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ,
        if symmDiff A
            (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) n_ext) ⊆ S
        then currentWeight (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ J e.1) n_ext *
          currentPartition (subMultigraphEnds ends S) (fun e : subMultigraphEdges ends S ↦ J e.1)
            ((symmDiff A
              (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) n_ext)).subtype
              (· ∈ S))
        else 0 := by
  classical
  let P : E → Prop := fun e ↦ ∀ x ∈ ends e, x ∈ S
  let eqvE : subMultigraphEdges ends S ⊕ {e : E // ¬ P e} ≃ E := Equiv.sumCompl P
  let eqvN : (E → ℕ) ≃ (subMultigraphEdges ends S ⊕ {e : E // ¬ P e} → ℕ) :=
    Equiv.arrowCongr eqvE.symm (Equiv.refl ℕ)
  have hpart_eq : currentPartition ends J A =
      currentPartition (Sum.elim (fun e : subMultigraphEdges ends S ↦ ends e.1)
        (fun e : {e : E // ¬ P e} ↦ ends e.1))
        (Sum.elim (fun e : subMultigraphEdges ends S ↦ J e.1)
          (fun e : {e : E // ¬ P e} ↦ J e.1)) A := by
    rw [currentPartition_def, currentPartition_def, ← eqvN.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hwt : currentWeight J n = currentWeight
        (Sum.elim (fun e : subMultigraphEdges ends S ↦ J e.1)
          (fun e : {e : E // ¬ P e} ↦ J e.1)) (eqvN n) := by
      rw [currentWeight_def, currentWeight_def, ← eqvE.prod_comp]
      exact Finset.prod_congr rfl fun e _ ↦ by cases e <;> simp [eqvN, eqvE]
    have hsrc : currentSources ends n = currentSources
        (Sum.elim (fun e : subMultigraphEdges ends S ↦ ends e.1)
          (fun e : {e : E // ¬ P e} ↦ ends e.1)) (eqvN n) := by
      ext x
      simp only [mem_currentSources_iff, currentDegree_def]
      have hsum_eq : ∑ e : subMultigraphEdges ends S ⊕ {e : E // ¬ P e},
            eqvN n e * edgeIncidence x (Sum.elim (fun e : subMultigraphEdges ends S ↦ ends e.1)
              (fun e : {e : E // ¬ P e} ↦ ends e.1) e) =
          ∑ e : E, n e * edgeIncidence x (ends e) := by
        rw [← eqvE.sum_comp (fun e : E ↦ n e * edgeIncidence x (ends e))]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        cases e <;> simp [eqvN, eqvE]
      exact iff_of_eq (congr_arg Odd hsum_eq.symm)
    rw [hwt, hsrc]
  rw [hpart_eq, currentPartition_sum_split]
  let swapN : (subMultigraphEdges ends S → ℕ) × ({e : E // ¬ P e} → ℕ) ≃
      ({e : E // ¬ P e} → ℕ) × (subMultigraphEdges ends S → ℕ) := Equiv.prodComm _ _
  have h1 : (∑' n₁ : subMultigraphEdges ends S → ℕ,
        currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) n₁ *
          currentPartition (fun e : {e : E // ¬ P e} ↦ ends e.1)
            (fun e : {e : E // ¬ P e} ↦ J e.1)
            (symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁))) =
      ∑' p : (subMultigraphEdges ends S → ℕ) × ({e : E // ¬ P e} → ℕ),
        if currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) p.2 =
            symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) p.1)
        then currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) p.1 *
          currentWeight (fun e : {e : E // ¬ P e} ↦ J e.1) p.2
        else 0 := by
    rw [(Summable.of_norm_bounded (summable_currentWeight_prod_norm _ _) fun _ ↦
      norm_ite_zero_le _ _).tsum_prod]
    refine tsum_congr fun n₁ ↦ ?_
    rw [currentPartition_def, ← tsum_mul_left]
    exact tsum_congr fun n₂ ↦ by split_ifs <;> ring
  have h2 : (∑' n₂ : {e : E // ¬ P e} → ℕ,
        if symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂) ⊆ S
        then currentWeight (fun e : {e : E // ¬ P e} ↦ J e.1) n₂ *
          currentPartition (subMultigraphEnds ends S) (fun e : subMultigraphEdges ends S ↦ J e.1)
            ((symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂)).subtype
              (· ∈ S))
        else 0) =
      ∑' p : ({e : E // ¬ P e} → ℕ) × (subMultigraphEdges ends S → ℕ),
        if currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) p.1 =
            symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) p.2)
        then currentWeight (fun e : {e : E // ¬ P e} ↦ J e.1) p.1 *
          currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) p.2
        else 0 := by
    rw [(Summable.of_norm_bounded (summable_currentWeight_prod_norm _ _) fun _ ↦
      norm_ite_zero_le _ _).tsum_prod]
    refine tsum_congr fun n₂ ↦ ?_
    by_cases hsub : symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂) ⊆ S
    · simp only [hsub, ↓reduceIte, currentPartition_def, ← tsum_mul_left]
      refine tsum_congr fun n₁ ↦ ?_
      have hiff : currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂ =
            symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁) ↔
          currentSources (subMultigraphEnds ends S) n₁ =
            (symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂)).subtype
              (· ∈ S) := by
        constructor
        · intro h
          have h' : currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁ =
              symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂) := by
            rw [h, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
          exact ((currentSources_subMultigraph_iff ends S n₁ _).mp h').2
        · intro h
          have h' := (currentSources_subMultigraph_iff ends S n₁ _).mpr ⟨hsub, h⟩
          rw [h', ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
      by_cases hc : currentSources (subMultigraphEnds ends S) n₁ =
          (symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂)).subtype (· ∈ S)
      · simp [hiff.mpr hc, hc]
      · simp [mt hiff.mp hc, hc]
    · simp only [hsub, ↓reduceIte]
      symm
      have hz : ∀ n₁, (if currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂ =
            symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁)
          then currentWeight (fun e : {e : E // ¬ P e} ↦ J e.1) n₂ *
            currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) n₁
          else 0) = 0 := fun n₁ ↦ by
        by_cases h : currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂ =
            symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁)
        · exfalso; apply hsub
          have h' : currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) n₁ =
              symmDiff A (currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) n₂) := by
            rw [h, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
          exact ((currentSources_subMultigraph_iff ends S n₁ _).mp h').1
        · simp [h]
      simp_rw [hz, tsum_zero]
  rw [h1, h2, ← swapN.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp only [swapN, Equiv.prodComm_apply, Prod.swap]
  by_cases hc : currentSources (fun e : {e : E // ¬ P e} ↦ ends e.1) p.2 =
      symmDiff A (currentSources (fun e : subMultigraphEdges ends S ↦ ends e.1) p.1) <;>
    simp [hc, mul_comm]

private lemma exists_boundary_exit_doubleCurrent {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S)
    (n_ext : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) (m₁ m₂ : subMultigraphEdges ends S → ℕ)
    (hF : IsEvenComponentIntersect (doubleCurrentOpenGraph (subMultigraphEnds ends S) m₁ m₂)
      (symmDiff {⟨v₀, hv₀⟩}
        ((currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) n_ext).subtype
          (· ∈ S)))) :
    ∃ e ∈ (multigraphBoundaryEdges ends S).attach,
      (doubleCurrentOpenGraph (subMultigraphEnds ends S) m₁ m₂).Reachable ⟨v₀, hv₀⟩
        (boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)) ∧
      0 < n_ext (boundaryEdgeToExt ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)) := by
  classical
  let ends_ext : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} → Sym2 V := fun e ↦ ends e.1
  let H_S := doubleCurrentOpenGraph (subMultigraphEnds ends S) m₁ m₂
  let v₀' : S := ⟨v₀, hv₀⟩
  let B_S : Finset S := symmDiff {v₀'} ((currentSources ends_ext n_ext).subtype (· ∈ S))
  have hex_src : ∃ u : S, H_S.Reachable v₀' u ∧ u.1 ∈ currentSources ends_ext n_ext := by
    by_cases hv_src : v₀ ∈ currentSources ends_ext n_ext
    · exact ⟨v₀', Reachable.refl v₀', hv_src⟩
    · have hv_B : v₀' ∈ B_S := by simp [B_S, v₀', Finset.mem_symmDiff, hv_src]
      let C := Finset.univ.filter fun u : S ↦
        H_S.connectedComponentMk u = H_S.connectedComponentMk v₀' ∧ u ∈ B_S
      have hC_even : Even C.card := by convert hF (H_S.connectedComponentMk v₀')
      have hv_C : v₀' ∈ C := by simp [C, hv_B]
      have hC_gt1 : 1 < C.card := lt_of_le_of_ne (Finset.card_pos.mpr ⟨v₀', hv_C⟩)
        (fun h1 : 1 = C.card ↦ Nat.not_even_one (h1 ▸ hC_even))
      obtain ⟨u, huC, huv⟩ := Finset.exists_mem_ne hC_gt1 v₀'
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at huC
      have hu_src : u.1 ∈ currentSources ends_ext n_ext := by
        have hmem := huC.2
        simp only [B_S, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_subtype, huv] at hmem
        rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1.elim
        · exact h2
      exact ⟨u, (ConnectedComponent.eq.mp huC.1).symm, hu_src⟩
  obtain ⟨u, hreach, hu_src⟩ := hex_src
  rw [mem_currentSources_iff, currentDegree_def] at hu_src
  have hsum_pos : 0 < ∑ e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S},
      n_ext e * edgeIncidence u.1 (ends_ext e) :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hu_src
  obtain ⟨e, _, he_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
  have he_ne0 := Nat.ne_of_gt he_pos
  have hne_pos : 0 < n_ext e := Nat.pos_of_ne_zero (left_ne_zero_of_mul he_ne0)
  have hinc_pos : 0 < edgeIncidence u.1 (ends_ext e) :=
    Nat.pos_of_ne_zero (right_ne_zero_of_mul he_ne0)
  have ⟨a, b, hab⟩ : ∃ a b, ends e.1 = s(a, b) := Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) (ends e.1)
  have hu_mem : u.1 ∈ s(a, b) := by
    by_contra hnot
    simp only [Sym2.mem_iff, not_or] at hnot
    dsimp only [ends_ext] at hinc_pos
    rw [hab, edgeIncidence_mk] at hinc_pos
    simp [Ne.symm hnot.1, Ne.symm hnot.2] at hinc_pos
  have hex_bdy : ∃ x y, ends e.1 = s(x, y) ∧ x ∈ S ∧ y ∉ S := by
    rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
    · refine ⟨u.1, b, hab, u.2, fun hbS ↦ e.2 fun x hx ↦ ?_⟩
      rw [hab, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact u.2; exact hbS]
    · refine ⟨u.1, a, hab.trans Sym2.eq_swap, u.2, fun haS ↦ e.2 fun x hx ↦ ?_⟩
      rw [hab, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact haS; exact u.2]
  have he_mem : e.1 ∈ multigraphBoundaryEdges ends S := mem_multigraphBoundaryEdges.mpr hex_bdy
  refine ⟨⟨e.1, he_mem⟩, Finset.mem_attach _ _, ?_, ?_⟩
  · rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
    · have hbS : b ∉ S := fun hbS ↦ e.2 fun x hx ↦ by
        rw [hab, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> [exact u.2; exact hbS]
      rwa [(boundaryVertices_eq_of_ends (mem_multigraphBoundaryEdges.mp he_mem) hab u.2 hbS).1]
    · have haS : a ∉ S := fun haS ↦ e.2 fun x hx ↦ by
        rw [hab, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> [exact haS; exact u.2]
      rwa [(boundaryVertices_eq_of_ends (mem_multigraphBoundaryEdges.mp he_mem)
        (hab.trans Sym2.eq_swap) u.2 haS).1]
  · convert hne_pos using 1
    exact congr_arg n_ext (Subtype.ext rfl)

private def simonTripleCondL {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (S : Finset V) (v₀ z : V)
    (t : ({e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) ×
      (subMultigraphEdges ends S → ℕ) × (subMultigraphEdges ends S → ℕ)) : Prop :=
  symmDiff ({v₀, z} : Finset V)
    (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1) ⊆ S ∧
  currentSources (subMultigraphEnds ends S) t.2.1 =
    (symmDiff ({v₀, z} : Finset V)
      (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1)).subtype (· ∈ S) ∧
  currentSources (subMultigraphEnds ends S) t.2.2 = ∅ ∧
  IsEvenComponentIntersect (doubleCurrentOpenGraph (subMultigraphEnds ends S) t.2.1 t.2.2)
    ((symmDiff ({v₀, z} : Finset V)
      (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1)).subtype (· ∈ S))

private def simonTripleCondEdge {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) (z : V)
    (e : ↥(multigraphBoundaryEdges ends S))
    (t : ({e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) ×
      (subMultigraphEdges ends S → ℕ) × (subMultigraphEdges ends S → ℕ)) : Prop :=
  simonTripleCondL ends S v₀ z t ∧
  (doubleCurrentOpenGraph (subMultigraphEnds ends S) t.2.1 t.2.2).Reachable ⟨v₀, hv₀⟩
    (boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)) ∧
  0 < t.1 (boundaryEdgeToExt ends S e.1 (mem_multigraphBoundaryEdges.mp e.2))

private lemma currentPartition_sub_mul_eq_tsum {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (S : Finset V)
    (A_S : Finset S) (A_ext : Finset V)
    [DecidablePred fun t : ({e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) ×
        (subMultigraphEdges ends S → ℕ) × (subMultigraphEdges ends S → ℕ) ↦
      symmDiff A_ext
        (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1) ⊆ S ∧
      currentSources (subMultigraphEnds ends S) t.2.1 =
        symmDiff A_S
          ((symmDiff A_ext
            (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1)).subtype
            (· ∈ S)) ∧
      currentSources (subMultigraphEnds ends S) t.2.2 = ∅ ∧
      IsEvenComponentIntersect
        (doubleCurrentOpenGraph (subMultigraphEnds ends S) t.2.1 t.2.2) A_S] :
    currentPartition (subMultigraphEnds ends S) (fun e : subMultigraphEdges ends S ↦ J e.1) A_S *
        currentPartition ends J A_ext =
      ∑' t : ({e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) ×
          (subMultigraphEdges ends S → ℕ) × (subMultigraphEdges ends S → ℕ),
        if symmDiff A_ext
              (currentSources (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1) ⊆ S ∧
            currentSources (subMultigraphEnds ends S) t.2.1 =
              symmDiff A_S
                ((symmDiff A_ext
                  (currentSources
                    (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ ends e.1) t.1)).subtype
                  (· ∈ S)) ∧
            currentSources (subMultigraphEnds ends S) t.2.2 = ∅ ∧
            IsEvenComponentIntersect
              (doubleCurrentOpenGraph (subMultigraphEnds ends S) t.2.1 t.2.2) A_S then
          currentWeight (fun e : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ J e.1) t.1 *
            currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) t.2.1 *
            currentWeight (fun e : subMultigraphEdges ends S ↦ J e.1) t.2.2
        else 0 := by
  classical
  let E_in := subMultigraphEdges ends S
  let ends_S := subMultigraphEnds ends S
  let J_S : E_in → ℝ := fun e' ↦ J e'.1
  let E_ext := {e' : E // ¬ ∀ x ∈ ends e', x ∈ S}
  let J_ext : E_ext → ℝ := fun e' ↦ J e'.1
  let Triple := (E_ext → ℕ) × (E_in → ℕ) × (E_in → ℕ)
  let wtTriple (t : Triple) : ℝ :=
    currentWeight J_ext t.1 * currentWeight J_S t.2.1 * currentWeight J_S t.2.2
  have hwt_nn : ∀ t : Triple, 0 ≤ wtTriple t := fun t ↦
    mul_nonneg (mul_nonneg (currentWeight_nonneg (fun e' ↦ hJ e'.1) t.1)
      (currentWeight_nonneg (fun e' ↦ hJ e'.1) t.2.1))
      (currentWeight_nonneg (fun e' ↦ hJ e'.1) t.2.2)
  have hsumm : Summable wtTriple :=
    ((summable_prod_norm (summable_currentWeight_norm J_ext)
      (summable_currentWeight_prod_norm J_S J_S)).congr fun t ↦ by
      dsimp only [wtTriple]; rw [← mul_assoc]).of_norm
  rw [mul_comm, currentPartition_split_subMultigraph ends J S A_ext, ← tsum_mul_right,
    (summable_ite_of_nonneg _ hwt_nn hsumm).tsum_prod]
  refine tsum_congr fun n_ext ↦ ?_
  by_cases hsub : symmDiff A_ext (currentSources (fun e : E_ext ↦ ends e.1) n_ext) ⊆ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    set B_S := (symmDiff A_ext (currentSources (fun e : E_ext ↦ ends e.1) n_ext)).subtype (· ∈ S)
    have hsw := switching_lemma ends_S J_S A_S B_S
    calc (currentWeight (fun e : E_ext ↦ J e.1) n_ext * currentPartition ends_S J_S B_S) *
          currentPartition ends_S J_S A_S
        = currentWeight (fun e : E_ext ↦ J e.1) n_ext *
            (currentPartition ends_S J_S A_S * currentPartition ends_S J_S B_S) := by ring
      _ = currentWeight (fun e : E_ext ↦ J e.1) n_ext *
            ∑' p : (E_in → ℕ) × (E_in → ℕ),
              if currentSources ends_S p.1 = symmDiff A_S B_S ∧
                  currentSources ends_S p.2 = ∅ ∧
                  IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S p.1 p.2) A_S then
                currentWeight J_S p.1 * currentWeight J_S p.2
              else 0 := by rw [hsw]; congr 1; exact tsum_congr fun p ↦ by split_ifs <;> rfl
      _ = ∑' p : (E_in → ℕ) × (E_in → ℕ),
            if symmDiff A_ext (currentSources (fun e : E_ext ↦ ends e.1) n_ext) ⊆ S ∧
                currentSources ends_S p.1 = symmDiff A_S B_S ∧
                currentSources ends_S p.2 = ∅ ∧
                IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S p.1 p.2) A_S then
              wtTriple (n_ext, p)
            else 0 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun p ↦ ?_
          dsimp only [wtTriple, J_ext, J_S]
          simp only [mul_ite, mul_zero, mul_assoc]
          by_cases h1 : currentSources ends_S p.1 = symmDiff A_S B_S ∧
              currentSources ends_S p.2 = ∅ ∧
              IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S p.1 p.2) A_S
          · have h2 : symmDiff A_ext (currentSources (fun e : E_ext ↦ ends e.1) n_ext) ⊆ S ∧
                currentSources ends_S p.1 = symmDiff A_S B_S ∧
                currentSources ends_S p.2 = ∅ ∧
                IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S p.1 p.2) A_S := ⟨hsub, h1⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          · have h2 : ¬(symmDiff A_ext (currentSources (fun e : E_ext ↦ ends e.1) n_ext) ⊆ S ∧
                currentSources ends_S p.1 = symmDiff A_S B_S ∧
                currentSources ends_S p.2 = ∅ ∧
                IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S p.1 p.2) A_S) :=
              fun h ↦ h1 h.2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      _ = _ := tsum_congr fun _ ↦ by split_ifs <;> rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub, zero_mul]
    symm
    refine (tsum_congr fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hsub).trans tsum_zero

private lemma simon_inequality_multigraph_edge_step {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (S : Finset V)
    {v₀ z : V} (hv₀ : v₀ ∈ S) (hz : z ∉ S) (e : ↥(multigraphBoundaryEdges ends S))
    [DecidablePred (simonTripleCondEdge ends S hv₀ z e)] :
    (∑' t : ({e : E // ¬ ∀ x ∈ ends e, x ∈ S} → ℕ) ×
        (subMultigraphEdges ends S → ℕ) × (subMultigraphEdges ends S → ℕ),
      if simonTripleCondEdge ends S hv₀ z e t then
        currentWeight (fun e' : {e : E // ¬ ∀ x ∈ ends e, x ∈ S} ↦ J e'.1) t.1 *
          currentWeight (fun e' : subMultigraphEdges ends S ↦ J e'.1) t.2.1 *
          currentWeight (fun e' : subMultigraphEdges ends S ↦ J e'.1) t.2.2
      else 0) ≤
    Real.tanh (J e.1) *
      currentPartition (subMultigraphEnds ends S) (fun e' ↦ J e'.1)
        (symmDiff {⟨v₀, hv₀⟩}
          {boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)}) *
      currentPartition ends J
        (symmDiff {boundaryOutVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)} {z}) := by
  classical
  let E_in := subMultigraphEdges ends S
  let ends_S := subMultigraphEnds ends S
  let J_S : E_in → ℝ := fun e' ↦ J e'.1
  let E_ext := {e' : E // ¬ ∀ x ∈ ends e', x ∈ S}
  let ends_ext : E_ext → Sym2 V := fun e' ↦ ends e'.1
  let J_ext : E_ext → ℝ := fun e' ↦ J e'.1
  have hJ_S : ∀ e', 0 ≤ J_S e' := fun e' ↦ hJ e'.1
  have hJ_ext : ∀ e', 0 ≤ J_ext e' := fun e' ↦ hJ e'.1
  let Triple := (E_ext → ℕ) × (E_in → ℕ) × (E_in → ℕ)
  let wtTriple (t : Triple) : ℝ :=
    currentWeight J_ext t.1 * currentWeight J_S t.2.1 * currentWeight J_S t.2.2
  have hwtTriple_nn : ∀ t : Triple, 0 ≤ wtTriple t := fun t ↦
    mul_nonneg (mul_nonneg (currentWeight_nonneg hJ_ext t.1) (currentWeight_nonneg hJ_S t.2.1))
      (currentWeight_nonneg hJ_S t.2.2)
  have hsummTriple : Summable wtTriple :=
    ((summable_prod_norm (summable_currentWeight_norm J_ext)
      (summable_currentWeight_prod_norm J_S J_S)).congr fun t ↦ by
      dsimp only [wtTriple]; rw [← mul_assoc]).of_norm
  have he_bdy := mem_multigraphBoundaryEdges.mp e.2
  let u₀ : S := boundaryInVertex ends S e.1 he_bdy
  let w₀ : V := boundaryOutVertex ends S e.1 he_bdy
  have hw₀S : w₀ ∉ S := boundaryOutVertex_notMem ends S e.1 he_bdy
  have he_ends : ends e.1 = s(u₀.1, w₀) := ends_eq_boundaryVertices ends S e.1 he_bdy
  let e₀ : E_ext := boundaryEdgeToExt ends S e.1 he_bdy
  let E_rest := {e' : E_ext // e' ≠ e₀}
  let ends_rest : E_rest → Sym2 V := fun e' ↦ ends_ext e'.1
  let J_rest : E_rest → ℝ := fun e' ↦ J_ext e'.1
  let splitExt : (E_ext → ℕ) ≃ ℕ × (E_rest → ℕ) :=
    ⟨fun n ↦ (n e₀, fun e' ↦ n e'.1),
     fun p e' ↦ if h : e' = e₀ then p.1 else p.2 ⟨e', h⟩,
     fun n ↦ funext fun e' ↦ by by_cases h : e' = e₀ <;> simp [h],
     fun ⟨r, n'⟩ ↦ Prod.ext (by simp) (funext fun e' ↦ by simp [e'.2])⟩
  let Core := (E_rest → ℕ) × (E_in → ℕ) × (E_in → ℕ)
  let wtCore (c : Core) : ℝ :=
    currentWeight J_rest c.1 * currentWeight J_S c.2.1 * currentWeight J_S c.2.2
  have hwtCore_nn : ∀ c : Core, 0 ≤ wtCore c := fun c ↦
    mul_nonneg (mul_nonneg (currentWeight_nonneg (fun e' ↦ hJ_ext e'.1) c.1)
      (currentWeight_nonneg hJ_S c.2.1)) (currentWeight_nonneg hJ_S c.2.2)
  have hsummCore : Summable wtCore :=
    ((summable_prod_norm (summable_currentWeight_norm J_rest)
      (summable_currentWeight_prod_norm J_S J_S)).congr fun c ↦ by
      dsimp only [wtCore]; rw [← mul_assoc]).of_norm
  let pack (p : ℕ × Core) : Triple := (splitExt.symm (p.1, p.2.1), p.2.2)
  let packEquiv : ℕ × Core ≃ Triple :=
    ⟨pack, fun t ↦ ((splitExt t.1).1, (splitExt t.1).2, t.2),
     fun ⟨r, n', m₁, m₂⟩ ↦ by simp [pack], fun ⟨n_ext, m₁, m₂⟩ ↦ by simp [pack]⟩
  have hwt_pack : ∀ (r : ℕ) (c : Core),
      wtTriple (pack (r, c)) = (J e.1 ^ r / (r ! : ℝ)) * wtCore c := fun r c ↦ by
    dsimp only [wtTriple, wtCore, pack]
    rw [currentWeight_def, currentWeight_def, currentWeight_def, currentWeight_def,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
    simp only [splitExt, Equiv.coe_fn_symm_mk]
    have hrest : ∏ e' ∈ Finset.univ.erase e₀,
          J_ext e' ^ (if h : e' = e₀ then r else c.1 ⟨e', h⟩) /
            ((if h : e' = e₀ then r else c.1 ⟨e', h⟩)! : ℝ) =
        ∏ e' : E_rest, J_rest e' ^ c.1 e' / ((c.1 e')! : ℝ) :=
      Finset.prod_bij (fun e' he' ↦ ⟨e', (Finset.mem_erase.mp he').1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun e' _ ↦ ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩)
        (fun e' he' ↦ by simp [J_rest, (Finset.mem_erase.mp he').1])
    rw [hrest]; simp only [↓reduceDIte, J_ext, e₀, boundaryEdgeToExt]; ring
  have hsrc_pack : ∀ (r : ℕ) (n' : E_rest → ℕ),
      currentSources ends_ext (splitExt.symm (r, n')) =
        if Odd r then symmDiff {u₀.1, w₀} (currentSources ends_rest n')
        else currentSources ends_rest n' := fun r n' ↦ by
    have huw : u₀.1 ≠ w₀ := fun h ↦ hw₀S (h ▸ u₀.2)
    ext x; simp only [mem_currentSources_iff, currentDegree_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have hrest : ∑ e' ∈ Finset.univ.erase e₀,
          splitExt.symm (r, n') e' * edgeIncidence x (ends_ext e') =
        ∑ e' : E_rest, n' e' * edgeIncidence x (ends_rest e') :=
      Finset.sum_bij (fun e' he' ↦ ⟨e', (Finset.mem_erase.mp he').1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun e' _ ↦ ⟨e'.1, Finset.mem_erase.mpr ⟨e'.2, Finset.mem_univ _⟩, rfl⟩)
        (fun e' he' ↦ by simp [splitExt, ends_rest, (Finset.mem_erase.mp he').1])
    rw [hrest]
    simp only [splitExt, ends_ext, e₀, boundaryEdgeToExt, he_ends, edgeIncidence_mk]
    by_cases hr : Odd r
    · simp only [hr, ↓reduceIte, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxu : u₀.1 = x <;> by_cases hxw : w₀ = x
      · exact (huw (hxu.trans hxw.symm)).elim
      · subst hxu; simp [hxw, Nat.odd_add, hr, ← Nat.not_odd_iff_even, currentDegree_def]
      · subst hxw; simp [hxu, Nat.odd_add, hr, ← Nat.not_odd_iff_even, currentDegree_def]
      · simp only [hxu, hxw, ↓reduceIte, add_zero, mul_zero, zero_add]
        simp [Ne.symm hxu, Ne.symm hxw, mem_currentSources_iff, currentDegree_def]
    · simp only [hr, ↓reduceIte]
      by_cases hxu : u₀.1 = x <;> by_cases hxw : w₀ = x
      · exact (huw (hxu.trans hxw.symm)).elim
      · subst hxu; simp [hxw, Nat.odd_add, hr, currentDegree_def]
      · subst hxw; simp [hxu, Nat.odd_add, hr, currentDegree_def]
      · simp [hxu, hxw, currentDegree_def]
  let condR (t : Triple) : Prop :=
    symmDiff (symmDiff {w₀} {z}) (currentSources ends_ext t.1) ⊆ S ∧
    currentSources ends_S t.2.1 =
      symmDiff (symmDiff {⟨v₀, hv₀⟩} {u₀})
        ((symmDiff (symmDiff {w₀} {z}) (currentSources ends_ext t.1)).subtype (· ∈ S)) ∧
    currentSources ends_S t.2.2 = ∅ ∧
    IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S t.2.1 t.2.2)
      (symmDiff {⟨v₀, hv₀⟩} {u₀})
  have hRHS_eq : currentPartition ends_S J_S (symmDiff {⟨v₀, hv₀⟩} {u₀}) *
        currentPartition ends J (symmDiff {w₀} {z}) =
      ∑' t : Triple, if condR t then wtTriple t else 0 := by
    rw [currentPartition_sub_mul_eq_tsum ends hJ S]
  have hflip_imp : ∀ (r₁ r₂ : ℕ) (c : Core),
      (Odd r₁ ↔ ¬ Odd r₂) → simonTripleCondEdge ends S hv₀ z e (pack (r₁, c)) →
        condR (pack (r₂, c)) := by
    intro r₁ r₂ c hpar hce
    have hsrc_flip : currentSources ends_ext (pack (r₂, c)).1 =
        symmDiff {u₀.1, w₀} (currentSources ends_ext (pack (r₁, c)).1) := by
      dsimp only [pack]; rw [hsrc_pack r₁ c.1, hsrc_pack r₂ c.1]
      by_cases hr₁ : Odd r₁
      · simp [hr₁, hpar.mp hr₁]
      · have hr₂ : Odd r₂ := by_contra fun h ↦ hr₁ (hpar.mpr h)
        simp [hr₁, hr₂]
    have hsymm_eq : symmDiff (symmDiff {w₀} {z}) (currentSources ends_ext (pack (r₂, c)).1) =
        symmDiff (symmDiff {v₀} {u₀.1})
          (symmDiff ({v₀, z} : Finset V) (currentSources ends_ext (pack (r₁, c)).1)) := by
      rw [hsrc_flip]; ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxw : x = w₀ <;> by_cases hxz : x = z <;> by_cases hxu : x = u₀.1 <;>
        by_cases hxv : x = v₀ <;> by_cases hxs : x ∈ currentSources ends_ext (pack (r₁, c)).1
      all_goals first
        | exact absurd (hxw.symm.trans hxu) (fun h ↦ hw₀S (h ▸ u₀.2))
        | exact absurd (hxw.symm.trans hxv) (fun h ↦ hw₀S (h ▸ hv₀))
        | exact absurd (hxz.symm.trans hxu) (fun h ↦ hz (h ▸ u₀.2))
        | exact absurd (hxz.symm.trans hxv) (fun h ↦ hz (h ▸ hv₀))
        | simp_all
    have hsub_vu : symmDiff ({v₀} : Finset V) {u₀.1} ⊆ S := by
      intro x hx; simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hv₀; exact u₀.2]
    have hF_pair : IsEvenComponentIntersect
        (doubleCurrentOpenGraph ends_S c.2.1 c.2.2) (symmDiff {⟨v₀, hv₀⟩} {u₀}) := by
      by_cases hvu : (⟨v₀, hv₀⟩ : S) = u₀
      · rw [hvu, symmDiff_self, Finset.bot_eq_empty]; exact isEvenComponentIntersect_empty _
      · rw [symmDiff_singleton_pair hvu]
        exact (isEvenComponentIntersect_pair_iff _ hvu).mpr hce.2.1
    refine ⟨?_, ?_, hce.1.2.2.1, hF_pair⟩
    · rw [hsymm_eq]; intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hsub_vu h1
      · exact hce.1.1 h2
    · rw [hsymm_eq]
      have hsub_eq : (symmDiff (symmDiff {v₀} {u₀.1})
            (symmDiff ({v₀, z} : Finset V)
              (currentSources ends_ext (pack (r₁, c)).1))).subtype (· ∈ S) =
          symmDiff (symmDiff {⟨v₀, hv₀⟩} {u₀})
            ((symmDiff ({v₀, z} : Finset V)
              (currentSources ends_ext (pack (r₁, c)).1)).subtype (· ∈ S)) := by
        ext x; simp only [Finset.mem_subtype, Finset.mem_symmDiff, Finset.mem_singleton,
          Subtype.ext_iff]
      rw [hsub_eq, hce.1.2.1, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  have hpow_summ : Summable fun r : ℕ ↦ ‖J e.1 ^ r / (r ! : ℝ)‖ :=
    (NormedSpace.expSeries_div_hasSum_exp |J e.1|).summable.congr fun r ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (hJ e.1),
        abs_of_nonneg (Nat.cast_nonneg (r !))]
  have hpair_summ : Summable fun p : ℕ × Core ↦ ‖(J e.1 ^ p.1 / (p.1 ! : ℝ)) * wtCore p.2‖ :=
    summable_prod_norm hpow_summ hsummCore.norm
  let P_odd (c : Core) : Prop := simonTripleCondEdge ends S hv₀ z e (pack (1, c))
  let P_even (c : Core) : Prop := simonTripleCondEdge ends S hv₀ z e (pack (2, c))
  have hcond_split : ∀ (r : ℕ) (c : Core), simonTripleCondEdge ends S hv₀ z e (pack (r, c)) ↔
      (Odd r ∧ P_odd c) ∨ (Even r ∧ 0 < r ∧ P_even c) := fun r c ↦ by
    have hr0 : (pack (r, c)).1 e₀ = r := by simp [pack, splitExt]
    by_cases hr_pos : 0 < r
    · by_cases hodd : Odd r
      · have hsrc1 : currentSources ends_ext (pack (r, c)).1 =
            currentSources ends_ext (pack (1, c)).1 := by
          dsimp only [pack]; rw [hsrc_pack r c.1, hsrc_pack 1 c.1]; simp [hodd]
        have h1 : (pack (1, c)).1 e₀ = 1 := by simp [pack, splitExt]
        dsimp only [simonTripleCondEdge, simonTripleCondL, P_odd]
        rw [hr0, h1, hsrc1]; dsimp only [pack, ends_ext]
        simp only [hr_pos, hodd, Nat.not_even_iff_odd.mpr hodd, Nat.zero_lt_one,
          false_and, or_false, and_true, true_and]; rfl
      · have hev : Even r := Nat.not_odd_iff_even.mp hodd
        have hsrc2 : currentSources ends_ext (pack (r, c)).1 =
            currentSources ends_ext (pack (2, c)).1 := by
          dsimp only [pack]; rw [hsrc_pack r c.1, hsrc_pack 2 c.1]; simp [hodd]
        have h2 : (pack (2, c)).1 e₀ = 2 := by simp [pack, splitExt]
        dsimp only [simonTripleCondEdge, simonTripleCondL, P_even]
        rw [hr0, h2, hsrc2]; dsimp only [pack, ends_ext]
        simp only [hr_pos, hodd, hev, Nat.zero_lt_two,
          false_and, false_or, and_true, true_and]; rfl
    · have hnot_odd : ¬ Odd r := fun ho ↦ hr_pos ho.pos
      dsimp only [simonTripleCondEdge]; rw [hr0]; simp [hr_pos, hnot_odd]
  have hmul_ite : ∀ (P1 P2 : Prop) [Decidable P1] [Decidable P2] (a b : ℝ),
      ‖(if P1 then a else 0) * (if P2 then b else 0)‖ ≤ ‖a * b‖ := fun P1 P2 _ _ a b ↦ by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (norm_ite_zero_le _ _) (norm_ite_zero_le _ _) (norm_nonneg _) (norm_nonneg _)
  have hpow_ite : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      Summable fun r : ℕ ↦ ‖if Q r then J e.1 ^ r / (r ! : ℝ) else 0‖ := fun Q _ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_ite_zero_le _ _) hpow_summ
  have hsummCore_ite : ∀ (Q : Core → Prop) [DecidablePred Q],
      Summable fun c : Core ↦ ‖if Q c then wtCore c else 0‖ := fun Q _ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun c ↦ by
        by_cases hq : Q c
        · simp only [hq, ↓reduceIte, Real.norm_of_nonneg (hwtCore_nn c), le_rfl]
        · simp only [hq, ↓reduceIte, norm_zero, hwtCore_nn c])
      hsummCore
  have hsplit_sum :
      (∑' t : Triple, if simonTripleCondEdge ends S hv₀ z e t then wtTriple t else 0) =
      (∑' c : Core, if P_odd c then wtCore c else 0) * Real.sinh (J e.1) +
      (∑' c : Core, if P_even c then wtCore c else 0) * (Real.cosh (J e.1) - 1) := by
    rw [← packEquiv.tsum_eq]
    dsimp only [packEquiv, Equiv.coe_fn_mk]
    have hterm : ∀ p : ℕ × Core,
        (if simonTripleCondEdge ends S hv₀ z e (pack p) then wtTriple (pack p) else 0) =
          (if Odd p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
            (if P_odd p.2 then wtCore p.2 else 0) +
          (if Even p.1 ∧ 0 < p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
            (if P_even p.2 then wtCore p.2 else 0) := fun ⟨r, c⟩ ↦ by
      rw [hwt_pack]
      by_cases hodd : Odd r
      · have hev : ¬ Even r := Nat.not_even_iff_odd.mpr hodd
        by_cases hp1 : P_odd c
        · simp [(hcond_split r c).mpr (Or.inl ⟨hodd, hp1⟩), hodd, hev, hp1]
        · have hce : ¬ simonTripleCondEdge ends S hv₀ z e (pack (r, c)) := fun h ↦ by
            rcases (hcond_split r c).mp h with ⟨_, h1⟩ | ⟨h2, _⟩
            · exact hp1 h1
            · exact hev h2
          simp [hce, hodd, hev, hp1]
      · have hev : Even r := Nat.not_odd_iff_even.mp hodd
        by_cases hpos : 0 < r
        · by_cases hp2 : P_even c
          · simp [(hcond_split r c).mpr (Or.inr ⟨hev, hpos, hp2⟩), hodd, hev, hpos, hp2]
          · have hce : ¬ simonTripleCondEdge ends S hv₀ z e (pack (r, c)) := fun h ↦ by
              rcases (hcond_split r c).mp h with ⟨h1, _⟩ | ⟨_, _, h2⟩
              · exact hodd h1
              · exact hp2 h2
            simp [hce, hodd, hev, hpos, hp2]
        · have hce : ¬ simonTripleCondEdge ends S hv₀ z e (pack (r, c)) := fun h ↦ by
            rcases (hcond_split r c).mp h with ⟨h1, _⟩ | ⟨_, h2, _⟩
            · exact hodd h1
            · exact hpos h2
          simp [hce, hodd, hev, hpos]
    have hs1 : Summable fun p : ℕ × Core ↦
        (if Odd p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
          (if P_odd p.2 then wtCore p.2 else 0) :=
      Summable.of_norm_bounded hpair_summ fun _ ↦ hmul_ite _ _ _ _
    have hs2 : Summable fun p : ℕ × Core ↦
        (if Even p.1 ∧ 0 < p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
          (if P_even p.2 then wtCore p.2 else 0) :=
      Summable.of_norm_bounded hpair_summ fun _ ↦ hmul_ite _ _ _ _
    have hcosh_sub : (∑' r : ℕ, if Even r ∧ 0 < r then J e.1 ^ r / (r ! : ℝ) else 0) =
        Real.cosh (J e.1) - 1 := by
      have hts := tsum_congr (L := SummationFilter.unconditional ℕ) fun r : ℕ ↦
          show (if Even r then J e.1 ^ r / (r ! : ℝ) else 0) =
            (if Even r ∧ 0 < r then J e.1 ^ r / (r ! : ℝ) else 0) + (if r = 0 then 1 else 0) by
        rcases r with _ | r <;> simp
      rw [tsum_even_pow_div_factorial_eq_cosh,
        (Summable.of_norm_bounded hpow_summ fun _ ↦ norm_ite_zero_le _ _).tsum_add
          ((hasSum_ite_eq 0 (1 : ℝ)).summable), tsum_ite_eq] at hts
      linarith
    simp_rw [hterm]
    rw [hs1.tsum_add hs2, ← tsum_odd_pow_div_factorial_eq_sinh (J e.1), ← hcosh_sub,
      mul_comm _ (∑' r : ℕ, if Odd r then _ else _),
      mul_comm _ (∑' r : ℕ, if Even r ∧ 0 < r then _ else _),
      tsum_mul_tsum_of_summable_norm (hpow_ite _) (hsummCore_ite _),
      tsum_mul_tsum_of_summable_norm (hpow_ite _) (hsummCore_ite _)]
  rw [hsplit_sum, mul_assoc (Real.tanh (J e.1)), hRHS_eq, ← packEquiv.tsum_eq, ← tsum_mul_left]
  have hS2_nn : 0 ≤ ∑' c : Core, if P_even c then wtCore c else 0 :=
    tsum_nonneg fun c ↦ by split_ifs <;> [exact hwtCore_nn c; exact le_rfl]
  have hstep1 : (∑' c : Core, if P_odd c then wtCore c else 0) * Real.sinh (J e.1) +
        (∑' c : Core, if P_even c then wtCore c else 0) * (Real.cosh (J e.1) - 1) ≤
      Real.tanh (J e.1) *
        ((∑' c : Core, if P_odd c then wtCore c else 0) * Real.cosh (J e.1) +
          (∑' c : Core, if P_even c then wtCore c else 0) * Real.sinh (J e.1)) := by
    have hsinh_eq : Real.sinh (J e.1) = Real.tanh (J e.1) * Real.cosh (J e.1) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    have h1 : (∑' c : Core, if P_odd c then wtCore c else 0) * Real.sinh (J e.1) =
        Real.tanh (J e.1) *
          ((∑' c : Core, if P_odd c then wtCore c else 0) * Real.cosh (J e.1)) := by
      rw [hsinh_eq]; ring
    have h2 : (∑' c : Core, if P_even c then wtCore c else 0) * (Real.cosh (J e.1) - 1) ≤
        Real.tanh (J e.1) *
          ((∑' c : Core, if P_even c then wtCore c else 0) * Real.sinh (J e.1)) := by
      calc (∑' c : Core, if P_even c then wtCore c else 0) * (Real.cosh (J e.1) - 1)
          ≤ (∑' c : Core, if P_even c then wtCore c else 0) *
              (Real.tanh (J e.1) * Real.sinh (J e.1)) :=
            mul_le_mul_of_nonneg_left (cosh_sub_one_le_tanh_mul_sinh _) hS2_nn
        _ = Real.tanh (J e.1) *
              ((∑' c : Core, if P_even c then wtCore c else 0) * Real.sinh (J e.1)) := by ring
    linarith
  have hstep2 : (∑' c : Core, if P_odd c then wtCore c else 0) * Real.cosh (J e.1) +
        (∑' c : Core, if P_even c then wtCore c else 0) * Real.sinh (J e.1) ≤
      ∑' p : ℕ × Core, if condR (pack p) then wtTriple (pack p) else 0 := by
    have hsA : Summable fun p : ℕ × Core ↦
        (if Even p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
          (if P_odd p.2 then wtCore p.2 else 0) :=
      Summable.of_norm_bounded hpair_summ fun _ ↦ hmul_ite _ _ _ _
    have hsB : Summable fun p : ℕ × Core ↦
        (if Odd p.1 then J e.1 ^ p.1 / (p.1 ! : ℝ) else 0) *
          (if P_even p.2 then wtCore p.2 else 0) :=
      Summable.of_norm_bounded hpair_summ fun _ ↦ hmul_ite _ _ _ _
    have hsR : Summable fun p : ℕ × Core ↦ if condR (pack p) then wtTriple (pack p) else 0 :=
      summable_ite_of_nonneg (fun p ↦ condR (pack p)) (fun p ↦ hwtTriple_nn _)
        (hsummTriple.comp_injective packEquiv.injective)
    rw [← tsum_even_pow_div_factorial_eq_cosh (J e.1), ← tsum_odd_pow_div_factorial_eq_sinh (J e.1),
      mul_comm _ (∑' r : ℕ, if Even r then _ else _),
      mul_comm _ (∑' r : ℕ, if Odd r then _ else _),
      tsum_mul_tsum_of_summable_norm (hpow_ite _) (hsummCore_ite _),
      tsum_mul_tsum_of_summable_norm (hpow_ite _) (hsummCore_ite _),
      ← hsA.tsum_add hsB]
    refine Summable.tsum_le_tsum (fun ⟨r, c⟩ ↦ ?_) (hsA.add hsB) hsR
    rw [hwt_pack]
    by_cases hev : Even r
    · have hodd : ¬ Odd r := Nat.not_odd_iff_even.mpr hev
      by_cases hp1 : P_odd c
      · simp [hev, hodd, hp1, hflip_imp 1 r c ⟨fun _ ↦ hodd, fun _ ↦ odd_one⟩ hp1]
      · by_cases hR : condR (pack (r, c)) <;>
          simp [hev, hodd, hp1, hR, mul_nonneg (div_nonneg (pow_nonneg (hJ e.1) r)
            (Nat.cast_nonneg _)) (hwtCore_nn c)]
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      by_cases hp2 : P_even c
      · simp [hev, hodd, hp2,
          hflip_imp 2 r c ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd hodd h⟩ hp2]
      · by_cases hR : condR (pack (r, c)) <;>
          simp [hev, hodd, hp2, hR, mul_nonneg (div_nonneg (pow_nonneg (hJ e.1) r)
            (Nat.cast_nonneg _)) (hwtCore_nn c)]
  have htanh_nn : 0 ≤ Real.tanh (J e.1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hJ e.1])))
      (by norm_num)) (Real.cosh_pos _).le
  rw [tsum_mul_left]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 htanh_nn)

private lemma even_sum_iff_even_card_odd {α : Type*} (S : Finset α) (f : α → ℕ) :
    Even (∑ x ∈ S, f x) ↔ Even (S.filter fun x ↦ Odd (f x)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases hodd : Odd (f a)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h,
        Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_of_mem_filter a h)),
        Nat.even_add, Nat.even_add_one, ← Nat.not_odd_iff_even, ih]
      tauto
    · have hev : Even (f a) := Nat.not_odd_iff_even.mp hodd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Nat.even_add, ih]
      tauto

private lemma isEvenComponentIntersect_currentSources {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (ends : E → Sym2 V) (n : E → ℕ) :
    IsEvenComponentIntersect (currentOpenGraph ends n) (currentSources ends n) := by
  classical
  let H := currentOpenGraph ends n
  rw [isEvenComponentIntersect_iff]; intro c
  let S : Finset V := Finset.univ.filter fun x : V ↦ H.connectedComponentMk x = c
  have hsum_even : Even (∑ x ∈ S, currentDegree ends n x) := by
    simp_rw [currentDegree_def]; rw [Finset.sum_comm]
    refine Finset.even_sum _ fun e _ ↦ ?_; rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos (n e) with h0 | hpos
    · simp [h0]
    · refine Even.mul_left ?_ (n e)
      obtain ⟨u, v, he⟩ : ∃ u v : V, ends e = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ends e)
      rw [he]; by_cases huv : u = v
      · subst huv; simp_rw [edgeIncidence_diag]
        exact Finset.even_sum _ fun _ _ ↦ by split_ifs <;> simp
      · have hcon : H.connectedComponentMk u = H.connectedComponentMk v :=
          ConnectedComponent.eq.mpr (show H.Adj u v from ⟨huv, e, he, hpos⟩).reachable
        have hsame : u ∈ S ↔ v ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcon]
        simp only [edgeIncidence_mk, Finset.sum_add_distrib, Finset.sum_ite_eq]
        by_cases hu : u ∈ S
        · have hv : v ∈ S := hsame.mp hu
          simp [hu, hv]
        · have hv : v ∉ S := fun hv ↦ hu (hsame.mpr hv)
          simp [hu, hv]
  convert (even_sum_iff_even_card_odd S (currentDegree ends n)).mp hsum_even using 2
  ext x; simp [S, H, and_comm]

/-- **Simon's inequality on finite ferromagnetic multigraphs**: for every finite multigraph
`(V, E, ends)` with couplings $J_e \ge 0$, vertex subset $S \subseteq V$, and vertices $v_0 \in S$
and $z \notin S$,
$$\langle \sigma_{v_0} \sigma_z \rangle_{G, J} \le
  \sum_{e = \{u, w\} \in \partial_E S} \tanh(J_e)\,
    \langle \sigma_{v_0} \sigma_u \rangle_{G_S, J_S}\,
    \langle \sigma_w \sigma_z \rangle_{G, J}.$$ -/
theorem simon_inequality_multigraph {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (S : Finset V)
    {v₀ z : V} (hv₀ : v₀ ∈ S) (hz : z ∉ S) :
    fkMultiIsingExpect ends J (fun σ ↦ isingSpin (σ v₀) * isingSpin (σ z)) ≤
      ∑ e ∈ (multigraphBoundaryEdges ends S).attach,
        Real.tanh (J e.1) *
          fkMultiIsingExpect (subMultigraphEnds ends S) (fun e' ↦ J e'.1)
            (fun σ ↦ isingSpin (σ ⟨v₀, hv₀⟩) *
              isingSpin (σ (boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)))) *
          fkMultiIsingExpect ends J
            (fun σ ↦ isingSpin (σ (boundaryOutVertex ends S e.1
              (mem_multigraphBoundaryEdges.mp e.2))) * isingSpin (σ z)) := by
  classical
  let E_in := subMultigraphEdges ends S
  let ends_S := subMultigraphEnds ends S
  let J_S : E_in → ℝ := fun e ↦ J e.1
  let E_ext := {e : E // ¬ ∀ x ∈ ends e, x ∈ S}
  let ends_ext : E_ext → Sym2 V := fun e ↦ ends e.1
  let J_ext : E_ext → ℝ := fun e ↦ J e.1
  have hJ_S : ∀ e, 0 ≤ J_S e := fun e ↦ hJ e.1
  have hJ_ext : ∀ e, 0 ≤ J_ext e := fun e ↦ hJ e.1
  have hZ_pos : 0 < currentPartition ends J ∅ := currentPartition_empty_pos ends hJ
  have hZS_pos : 0 < currentPartition ends_S J_S ∅ := currentPartition_empty_pos ends_S hJ_S
  rw [fkMultiIsingExpect_twoPoint_eq_div]
  simp_rw [fkMultiIsingExpect_twoPoint_eq_div]
  rw [symmDiff_singleton_pair (x := v₀) (y := z) (fun h ↦ hz (h ▸ hv₀)), div_le_iff₀ hZ_pos]
  have hrhs_rew : (∑ e ∈ (multigraphBoundaryEdges ends S).attach,
        Real.tanh (J e.1) *
          (currentPartition ends_S J_S
            (symmDiff {⟨v₀, hv₀⟩}
              {boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)}) /
            currentPartition ends_S J_S ∅) *
          (currentPartition ends J
            (symmDiff {boundaryOutVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)} {z}) /
            currentPartition ends J ∅)) * currentPartition ends J ∅ =
      (∑ e ∈ (multigraphBoundaryEdges ends S).attach,
        Real.tanh (J e.1) *
          currentPartition ends_S J_S
            (symmDiff {⟨v₀, hv₀⟩}
              {boundaryInVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)}) *
          currentPartition ends J
            (symmDiff {boundaryOutVertex ends S e.1 (mem_multigraphBoundaryEdges.mp e.2)} {z})) /
        currentPartition ends_S J_S ∅ := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hZ_pos.ne', hZS_pos.ne']
  rw [hrhs_rew, le_div_iff₀ hZS_pos]
  let Triple := (E_ext → ℕ) × (E_in → ℕ) × (E_in → ℕ)
  let wtTriple (t : Triple) : ℝ :=
    currentWeight J_ext t.1 * currentWeight J_S t.2.1 * currentWeight J_S t.2.2
  have hwtTriple_nn : ∀ t : Triple, 0 ≤ wtTriple t := fun t ↦
    mul_nonneg (mul_nonneg (currentWeight_nonneg hJ_ext t.1) (currentWeight_nonneg hJ_S t.2.1))
      (currentWeight_nonneg hJ_S t.2.2)
  have hsummTriple : Summable wtTriple :=
    ((summable_prod_norm (summable_currentWeight_norm J_ext)
      (summable_currentWeight_prod_norm J_S J_S)).congr fun t ↦ by
      dsimp only [wtTriple]; rw [← mul_assoc]).of_norm
  have hLHS_eq : currentPartition ends J {v₀, z} * currentPartition ends_S J_S ∅ =
      ∑' t : Triple, if simonTripleCondL ends S v₀ z t then wtTriple t else 0 := by
    rw [mul_comm, currentPartition_sub_mul_eq_tsum ends hJ S]
    refine tsum_congr fun t ↦ ?_
    have hemp_symm (B : Finset S) : symmDiff (∅ : Finset S) B = B := by
      rw [← Finset.bot_eq_empty, bot_symmDiff]
    have hcond_iff : (symmDiff {v₀, z} (currentSources ends_ext t.1) ⊆ S ∧
        currentSources ends_S t.2.1 =
          symmDiff (∅ : Finset S)
            ((symmDiff {v₀, z} (currentSources ends_ext t.1)).subtype (· ∈ S)) ∧
        currentSources ends_S t.2.2 = ∅ ∧
        IsEvenComponentIntersect (doubleCurrentOpenGraph ends_S t.2.1 t.2.2) ∅) ↔
        simonTripleCondL ends S v₀ z t := by
      dsimp only [simonTripleCondL]
      rw [hemp_symm]
      refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3, ?_⟩,
        fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3, isEvenComponentIntersect_empty _⟩⟩
      rw [← h2]
      exact isEvenComponentIntersect_mono
        (by
          rw [doubleCurrentOpenGraph_def]
          exact currentOpenGraph_mono ends_S fun _ ↦ Nat.le_add_right _ _)
        (isEvenComponentIntersect_currentSources ends_S t.2.1)
    dsimp only [wtTriple, ends_ext, J_ext, ends_S, J_S]
    by_cases ht : simonTripleCondL ends S v₀ z t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond_iff.mpr ht) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond_iff.mp h) ht,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  have hpoint : ∀ t : Triple, (if simonTripleCondL ends S v₀ z t then wtTriple t else 0) ≤
      ∑ e ∈ (multigraphBoundaryEdges ends S).attach,
        if simonTripleCondEdge ends S hv₀ z e t then wtTriple t else 0 := by
    intro t
    by_cases ht : simonTripleCondL ends S v₀ z t
    · simp only [ht, ↓reduceIte]
      have hBS_eq : (symmDiff ({v₀, z} : Finset V) (currentSources ends_ext t.1)).subtype (· ∈ S) =
          symmDiff {⟨v₀, hv₀⟩} ((currentSources ends_ext t.1).subtype (· ∈ S)) := by
        ext u; simp only [Finset.mem_subtype, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff]
        have huz : u.1 ≠ z := fun h ↦ hz (h ▸ u.2)
        tauto
      have hF' := ht.2.2.2; rw [hBS_eq] at hF'
      obtain ⟨e, he_att, hreach, hpos⟩ :=
        exists_boundary_exit_doubleCurrent ends hv₀ t.1 t.2.1 t.2.2 hF'
      have hce : simonTripleCondEdge ends S hv₀ z e t := ⟨ht, hreach, hpos⟩
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hce h).symm.trans_le
        (Finset.single_le_sum
          (f := fun e' ↦ if simonTripleCondEdge ends S hv₀ z e' t then wtTriple t else 0)
          (fun e' _ ↦ by split_ifs <;> [exact hwtTriple_nn t; exact le_rfl]) he_att)
    · simp only [ht, ↓reduceIte]
      exact Finset.sum_nonneg fun e _ ↦ by simp [simonTripleCondEdge, ht]
  have hsummEdge : ∀ e ∈ (multigraphBoundaryEdges ends S).attach,
      Summable fun t : Triple ↦ if simonTripleCondEdge ends S hv₀ z e t then wtTriple t else 0 :=
    fun e _ ↦ summable_ite_of_nonneg _ hwtTriple_nn hsummTriple
  rw [hLHS_eq]
  refine (Summable.tsum_le_tsum hpoint (summable_ite_of_nonneg _ hwtTriple_nn hsummTriple)
    (summable_finset_sum_of_nonneg _ _ (fun e _ t ↦ by
      split_ifs <;> [exact hwtTriple_nn t; exact le_rfl]) hsummEdge)).trans ?_
  rw [Summable.tsum_finsetSum hsummEdge]
  exact Finset.sum_le_sum fun e _ ↦ simon_inequality_multigraph_edge_step ends hJ S hv₀ hz e

end SimonMultigraph

/-! ### Modified Simon's inequality on finite subsets of $\mathbb{Z}^d$ -/

section ModifiedSimonFinite

private lemma fkMultiIsingExpect_congr_equiv {V₁ V₂ E₁ E₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₁] [Fintype E₂]
    (ends₁ : E₁ → Sym2 V₁) (ends₂ : E₂ → Sym2 V₂) (J₁ : E₁ → ℝ) (J₂ : E₂ → ℝ)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (hends : ∀ e : E₁, ends₂ (eE e) = (ends₁ e).map eV) (hJ : ∀ e : E₁, J₂ (eE e) = J₁ e)
    (f : (V₂ → Bool) → ℝ) :
    fkMultiIsingExpect ends₂ J₂ f = fkMultiIsingExpect ends₁ J₁ (fun σ ↦ f (σ ∘ eV.symm)) := by
  let eSpin : (V₁ → Bool) ≃ (V₂ → Bool) := Equiv.arrowCongr eV (Equiv.refl Bool)
  have hboltz : ∀ σ : V₁ → Bool,
      fkMultiBoltzmannWeight ends₂ J₂ (eSpin σ) = fkMultiBoltzmannWeight ends₁ J₁ σ := fun σ ↦ by
    simp only [fkMultiBoltzmannWeight_def]; congr 1; rw [← eE.sum_comp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hJ e, hends e]; congr 1
    induction ends₁ e using Sym2.ind with | _ u v => simp [eSpin]
  rw [fkMultiIsingExpect_def, fkMultiIsingExpect_def, ← eSpin.sum_comp, ← eSpin.sum_comp]
  simp_rw [hboltz]; rfl

private lemma weightedFKMeasure_real_const_one {V E : Type*} [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) {q : ℝ} (hq : 0 < q) (U : Set (E → Bool)) :
    (weightedFKMeasure ends q (fun _ ↦ 1)).real U =
      U.indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ true) := by
  have hp : ∀ _ : E, (1 : ℝ) ∈ Set.Icc 0 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hwt_zero : ∀ ω : E → Bool, ω ≠ (fun _ ↦ true) →
      weightedFKWeight ends q (fun _ ↦ 1) ω = 0 := by
    intro ω hne
    obtain ⟨e, he⟩ : ∃ e : E, ω e ≠ true := by by_contra! hall; exact hne (funext hall)
    rw [weightedFKWeight_def, Finset.prod_eq_zero (Finset.mem_univ e), zero_mul]
    simp [Bool.eq_false_iff.mpr he]
  have hwt_pos : 0 < weightedFKWeight ends q (fun _ ↦ 1) (fun _ ↦ true) := by
    rw [weightedFKWeight_def]; simp [pow_pos hq]
  rw [weightedFKMeasure_real_apply ends hq.le hp, weightedFKPartition_def,
    Finset.sum_eq_single (fun _ ↦ true) (fun ω _ hne ↦ by simp [hwt_zero ω hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single (fun _ ↦ true) (fun ω _ hne ↦ hwt_zero ω hne)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  by_cases hmem : (fun _ ↦ true) ∈ U
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, div_self hwt_pos.ne']
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_div]

private lemma exists_first_boundary_exit_of_walk {d : ℕ} {S T : Finset (Fin d → ℤ)}
    {a b : T} (ha : a.1 ∈ S) (hb : b.1 ∉ S)
    (w : (multiOpenGraph (latticeSubgraphEnds d T) (fun _ ↦ true)).Walk a b) :
    ∃ e ∈ intLatticeOrientedBoundary d S,
      e.2 ∈ T ∧
      (fun _ ↦ true) ∈ rcSetConnEvent d S a.1 e.1 ∧
      (fun _ ↦ true) ∈ rcSetConnEvent d T e.2 b.1 := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons u c b hadj w' ih =>
    by_cases hc : c.1 ∈ S
    · obtain ⟨e, he_bdy, heT, ha_e, he_b⟩ := ih hc hb
      refine ⟨e, he_bdy, heT, ?_, he_b⟩
      obtain ⟨_, he1, hreach⟩ := ha_e
      have hadj_S := (multiOpenGraph_latticeSubgraphEnds_true_adj ⟨u.1, ha⟩ ⟨c.1, hc⟩).mpr
        ((multiOpenGraph_latticeSubgraphEnds_true_adj u c).mp hadj)
      exact ⟨ha, he1, hadj_S.reachable.trans hreach⟩
    · refine ⟨(u.1, c.1), mem_intLatticeOrientedBoundary.mpr
        ⟨ha, hc, (multiOpenGraph_latticeSubgraphEnds_true_adj u c).mp hadj⟩,
        c.2, ⟨ha, ha, Reachable.refl _⟩, ⟨c.2, b.2, w'.reachable⟩⟩

private def latticeSubFinset {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T) : Finset T :=
  Finset.map
    ⟨fun x : S ↦ (⟨x.1, hST x.2⟩ : T),
     fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → Fin d → ℤ) h)⟩
    S.attach

private lemma mem_latticeSubFinset {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T) (u : T) :
    u ∈ latticeSubFinset hST ↔ u.1 ∈ S := by
  constructor
  · intro h; rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    exact (congrArg Subtype.val hx : x.1 = u.1) ▸ x.2
  · intro hu; exact Finset.mem_map.mpr ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private def latticeVertexEquivSub {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T) :
    S ≃ latticeSubFinset hST where
  toFun x := ⟨⟨x.1, hST x.2⟩, (mem_latticeSubFinset hST _).mpr x.2⟩
  invFun u := ⟨u.1.1, (mem_latticeSubFinset hST u.1).mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sym2_exists_mk {α : Type*} (s : Sym2 α) : ∃ a b, s = s(a, b) :=
  Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) s

private def latticeEdgeEquivSub {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T) :
    latticeSubgraphEdges d S ≃
      subMultigraphEdges (latticeSubgraphEnds d T) (latticeSubFinset hST) where
  toFun e :=
    ⟨⟨e.1.map fun x : S ↦ (⟨x.1, hST x.2⟩ : T), by
        obtain ⟨a, b, hab⟩ := sym2_exists_mk e.1
        have he := e.2; rw [hab, mem_latticeSubgraphEdges_mk] at he
        rw [hab, Sym2.map_mk, mem_latticeSubgraphEdges_mk]; exact he⟩,
      fun u hu ↦ by
        obtain ⟨a, b, hab⟩ := sym2_exists_mk e.1
        rw [latticeSubgraphEnds_apply] at hu; dsimp only at hu
        rw [hab, Sym2.map_mk, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl <;> exact (mem_latticeSubFinset hST _).mpr (by simp)⟩
  invFun e :=
    ⟨Sym2.map (latticeVertexEquivSub hST).symm (subMultigraphEnds (latticeSubgraphEnds d T) _ e), by
      obtain ⟨u, v, huv⟩ := sym2_exists_mk (latticeSubgraphEnds d T e.1)
      have huS := e.2 u (huv ▸ Sym2.mem_mk_left u v)
      have hvS := e.2 v (huv ▸ Sym2.mem_mk_right u v)
      rw [subMultigraphEnds_eq_mk e huv huS hvS, Sym2.map_mk, mem_latticeSubgraphEdges_mk]
      have hmem := e.1.2; rw [← latticeSubgraphEnds_apply, huv, mem_latticeSubgraphEdges_mk] at hmem
      exact hmem⟩
  left_inv e := Subtype.ext (by
    dsimp only; obtain ⟨a, b, hab⟩ := sym2_exists_mk e.1
    have h1 : latticeSubgraphEnds d T
        ⟨e.1.map fun x : S ↦ (⟨x.1, hST x.2⟩ : T), by
          have he := e.2; rw [hab, mem_latticeSubgraphEdges_mk] at he
          rw [hab, Sym2.map_mk, mem_latticeSubgraphEdges_mk]; exact he⟩ =
        s(⟨a.1, hST a.2⟩, ⟨b.1, hST b.2⟩) := by
      rw [latticeSubgraphEnds_apply]; dsimp only; rw [hab, Sym2.map_mk]
    rw [subMultigraphEnds_eq_mk _ h1
      ((mem_latticeSubFinset hST _).mpr a.2) ((mem_latticeSubFinset hST _).mpr b.2),
      Sym2.map_mk, hab]; rfl)
  right_inv e := Subtype.ext (Subtype.ext (by
    dsimp only; obtain ⟨u, v, huv⟩ := sym2_exists_mk (latticeSubgraphEnds d T e.1)
    rw [subMultigraphEnds_eq_mk e huv (e.2 u (huv ▸ Sym2.mem_mk_left u v))
      (e.2 v (huv ▸ Sym2.mem_mk_right u v))]
    exact huv.symm))

private lemma latticeEdgeEquivSub_ends {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T)
    (e : latticeSubgraphEdges d S) :
    subMultigraphEnds (latticeSubgraphEnds d T) _ (latticeEdgeEquivSub hST e) =
      (latticeSubgraphEnds d S e).map (latticeVertexEquivSub hST) := by
  obtain ⟨a, b, hab⟩ := sym2_exists_mk e.1
  have h1 : latticeSubgraphEnds d T (latticeEdgeEquivSub hST e).1 =
      s(⟨a.1, hST a.2⟩, ⟨b.1, hST b.2⟩) := by
    change e.1.map _ = _; rw [hab, Sym2.map_mk]
  rw [subMultigraphEnds_eq_mk _ h1
    ((mem_latticeSubFinset hST _).mpr a.2) ((mem_latticeSubFinset hST _).mpr b.2),
    latticeSubgraphEnds_apply, hab, Sym2.map_mk]; rfl

private lemma modified_simons_inequality_finite_of_lt_one {d : ℕ} {S T : Finset (Fin d → ℤ)}
    (hST : S ⊆ T) {z : Fin d → ℤ} (h0S : (0 : Fin d → ℤ) ∈ S) (hzS : z ∉ S) (hzT : z ∈ T)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (rcSetMeasure d T p 2).real (rcSetConnEvent d T 0 z) ≤
      p * ∑ e ∈ intLatticeOrientedBoundary d S,
        (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
          (rcSetMeasure d T p 2).real (rcSetConnEvent d T e.2 z) := by
  have h0T : (0 : Fin d → ℤ) ∈ T := hST h0S
  let j : ℝ := -Real.log (1 - p) / 2
  have hj : 0 ≤ j := by
    have hlog := Real.log_nonpos (sub_nonneg.mpr hp1.le) (sub_le_self 1 hp0)
    dsimp only [j]; linarith
  have hj_eq : -(1 / 2 : ℝ) * Real.log (1 - p) = j := by dsimp only [j]; ring
  have hp_eq : fkIsingEdgeProb (fun _ : latticeSubgraphEdges d T ↦ j) = fun _ ↦ p := by
    rw [← hj_eq]; exact fkIsingEdgeProb_neg_half_log_one_sub hp1
  have hpS_eq : fkIsingEdgeProb (fun _ : latticeSubgraphEdges d S ↦ j) = fun _ ↦ p := by
    rw [← hj_eq]; exact fkIsingEdgeProb_neg_half_log_one_sub hp1
  have hconnT : ∀ a b : T,
      (rcSetMeasure d T p 2).real (rcSetConnEvent d T a.1 b.1) =
        fkMultiIsingExpect (latticeSubgraphEnds d T) (fun _ ↦ j)
          (fun σ ↦ isingSpin (σ a) * isingSpin (σ b)) := fun a b ↦ by
    rw [rcSetMeasure_def, ← hp_eq,
      fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable _ (fun _ ↦ hj) a b]
    congr 1; ext ω; simp only [mem_rcSetConnEvent, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨a.2, b.2, hr⟩⟩
  have hconnS : ∀ a b : S,
      (rcSetMeasure d S p 2).real (rcSetConnEvent d S a.1 b.1) =
        fkMultiIsingExpect (latticeSubgraphEnds d S) (fun _ ↦ j)
          (fun σ ↦ isingSpin (σ a) * isingSpin (σ b)) := fun a b ↦ by
    rw [rcSetMeasure_def, ← hpS_eq,
      fkMultiIsingExpect_twoPoint_eq_weightedFKMeasure_reachable _ (fun _ ↦ hj) a b]
    congr 1; ext ω; simp only [mem_rcSetConnEvent, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨a.2, b.2, hr⟩⟩
  let S_T : Finset T := latticeSubFinset hST
  have h0_ST : (⟨0, h0T⟩ : T) ∈ S_T := (mem_latticeSubFinset hST _).mpr h0S
  have hz_ST : (⟨z, hzT⟩ : T) ∉ S_T := fun h ↦ hzS ((mem_latticeSubFinset hST _).mp h)
  have hsimon := simon_inequality_multigraph (latticeSubgraphEnds d T) (fun _ ↦ hj) S_T h0_ST hz_ST
  rw [hconnT ⟨0, h0T⟩ ⟨z, hzT⟩]
  classical
  let B_T := (intLatticeOrientedBoundary d S).filter fun b ↦ b.2 ∈ T
  have hsum_bij : (∑ e ∈ (multigraphBoundaryEdges (latticeSubgraphEnds d T) S_T).attach,
        Real.tanh j *
          fkMultiIsingExpect (subMultigraphEnds (latticeSubgraphEnds d T) S_T) (fun _ ↦ j)
            (fun σ ↦ isingSpin (σ ⟨⟨0, h0T⟩, h0_ST⟩) *
              isingSpin (σ (boundaryInVertex (latticeSubgraphEnds d T) S_T e.1
                (mem_multigraphBoundaryEdges.mp e.2)))) *
          fkMultiIsingExpect (latticeSubgraphEnds d T) (fun _ ↦ j)
            (fun σ ↦ isingSpin (σ (boundaryOutVertex (latticeSubgraphEnds d T) S_T e.1
              (mem_multigraphBoundaryEdges.mp e.2))) * isingSpin (σ ⟨z, hzT⟩))) =
      ∑ b ∈ B_T,
        Real.tanh j *
          (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 b.1) *
          (rcSetMeasure d T p 2).real (rcSetConnEvent d T b.2 z) := by
    refine Finset.sum_bij
      (fun e _ ↦
        ((boundaryInVertex (latticeSubgraphEnds d T) S_T e.1
            (mem_multigraphBoundaryEdges.mp e.2)).1.1,
         (boundaryOutVertex (latticeSubgraphEnds d T) S_T e.1
            (mem_multigraphBoundaryEdges.mp e.2)).1))
      (fun e _ ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_) (fun b hb ↦ ?_) (fun e _ ↦ ?_)
    · have he_bdy := mem_multigraphBoundaryEdges.mp e.2
      let u := boundaryInVertex (latticeSubgraphEnds d T) S_T e.1 he_bdy
      let w := boundaryOutVertex (latticeSubgraphEnds d T) S_T e.1 he_bdy
      have hadj : (intLatticeGraph d).Adj u.1.1 w.1 := by
        have hmem := e.1.2
        rw [← latticeSubgraphEnds_apply,
          ends_eq_boundaryVertices (latticeSubgraphEnds d T) S_T e.1 he_bdy] at hmem
        exact (mem_latticeSubgraphEdges_mk u.1 w).mp hmem
      exact Finset.mem_filter.mpr ⟨mem_intLatticeOrientedBoundary.mpr
        ⟨(mem_latticeSubFinset hST u.1).mp u.2,
         fun h ↦ boundaryOutVertex_notMem (latticeSubgraphEnds d T) S_T e.1 he_bdy
           ((mem_latticeSubFinset hST w).mpr h), hadj⟩, w.2⟩
    · apply Subtype.ext; apply Subtype.ext
      rw [← latticeSubgraphEnds_apply, ← latticeSubgraphEnds_apply,
        ends_eq_boundaryVertices (latticeSubgraphEnds d T) S_T e₁.1
          (mem_multigraphBoundaryEdges.mp e₁.2),
        ends_eq_boundaryVertices (latticeSubgraphEnds d T) S_T e₂.1
          (mem_multigraphBoundaryEdges.mp e₂.2)]
      exact congrArg₂ Sym2.mk (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    · obtain ⟨hb_bdy, hyT⟩ := Finset.mem_filter.mp hb
      obtain ⟨hxS, hyS, hadj⟩ := mem_intLatticeOrientedBoundary.mp hb_bdy
      let u : S_T := ⟨⟨b.1, hST hxS⟩, (mem_latticeSubFinset hST _).mpr hxS⟩
      let w : T := ⟨b.2, hyT⟩
      have hw_ST : w ∉ S_T := fun h ↦ hyS ((mem_latticeSubFinset hST w).mp h)
      let e : latticeSubgraphEdges d T := ⟨s(u.1, w), (mem_latticeSubgraphEdges_mk u.1 w).mpr hadj⟩
      have he_mem : e ∈ multigraphBoundaryEdges (latticeSubgraphEnds d T) S_T :=
        mem_multigraphBoundaryEdges.mpr ⟨u.1, w, rfl, u.2, hw_ST⟩
      obtain ⟨hin, hout⟩ := boundaryVertices_eq_of_ends
        (mem_multigraphBoundaryEdges.mp he_mem) rfl u.2 hw_ST
      exact ⟨⟨e, he_mem⟩, Finset.mem_attach _ _,
        Prod.ext (congrArg (fun x : S_T ↦ x.1.1) hin) (congrArg Subtype.val hout)⟩
    · have he_bdy := mem_multigraphBoundaryEdges.mp e.2
      let u := boundaryInVertex (latticeSubgraphEnds d T) S_T e.1 he_bdy
      let w := boundaryOutVertex (latticeSubgraphEnds d T) S_T e.1 he_bdy
      rw [hconnS ⟨0, h0S⟩ ⟨u.1.1, (mem_latticeSubFinset hST u.1).mp u.2⟩, hconnT w ⟨z, hzT⟩]
      congr 2
      rw [fkMultiIsingExpect_congr_equiv _ _ _ _ (latticeVertexEquivSub hST)
        (latticeEdgeEquivSub hST) (latticeEdgeEquivSub_ends hST) (fun _ ↦ rfl)]
      congr 1
  refine hsimon.trans ?_
  rw [hsum_bij, Finset.mul_sum]
  refine (Finset.sum_le_sum fun b _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      mul_nonneg hp0 (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  rw [← hj_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tanh_neg_half_log_one_sub_le hp0 hp1) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- **Lemma 1 (Modified Simon's inequality, finite-volume form)**: for any $d \in \mathbb{N}$,
finite subsets $S \subseteq T \subseteq \mathbb{Z}^d$ with $0 \in S$ and $z \in T \setminus S$,
and $p \in [0, 1]$,
$$\mu_{T, p, 2}(0 \overset{T}{\leftrightarrow} z) \le
  p \sum_{(x, y) \in \Delta S} \mu_{S, p, 2}(0 \overset{S}{\leftrightarrow} x)\,
    \mu_{T, p, 2}(y \overset{T}{\leftrightarrow} z).$$ -/
theorem modified_simons_inequality_finite {d : ℕ} {S T : Finset (Fin d → ℤ)} (hST : S ⊆ T)
    {z : Fin d → ℤ} (h0S : (0 : Fin d → ℤ) ∈ S) (hzS : z ∉ S) (hzT : z ∈ T)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (rcSetMeasure d T p 2).real (rcSetConnEvent d T 0 z) ≤
      p * ∑ e ∈ intLatticeOrientedBoundary d S,
        (rcSetMeasure d S p 2).real (rcSetConnEvent d S 0 e.1) *
          (rcSetMeasure d T p 2).real (rcSetConnEvent d T e.2 z) := by
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · rw [one_mul]
    have hT_one : ∀ u v : Fin d → ℤ,
        (rcSetMeasure d T 1 2).real (rcSetConnEvent d T u v) =
          (rcSetConnEvent d T u v).indicator (fun _ ↦ (1 : ℝ))
            (fun _ : latticeSubgraphEdges d T ↦ true) := fun u v ↦ by
      rw [rcSetMeasure_def]
      exact weightedFKMeasure_real_const_one (E := latticeSubgraphEdges d T)
        (latticeSubgraphEnds d T) zero_lt_two (rcSetConnEvent d T u v)
    have hS_one : ∀ u v : Fin d → ℤ,
        (rcSetMeasure d S 1 2).real (rcSetConnEvent d S u v) =
          (rcSetConnEvent d S u v).indicator (fun _ ↦ (1 : ℝ))
            (fun _ : latticeSubgraphEdges d S ↦ true) := fun u v ↦ by
      rw [rcSetMeasure_def]
      exact weightedFKMeasure_real_const_one (E := latticeSubgraphEdges d S)
        (latticeSubgraphEnds d S) zero_lt_two (rcSetConnEvent d S u v)
    rw [hT_one 0 z]
    by_cases hconn : (fun _ : latticeSubgraphEdges d T ↦ true) ∈ rcSetConnEvent d T 0 z
    · rw [Set.indicator_of_mem hconn]
      obtain ⟨h0T', hzT', ⟨w⟩⟩ := hconn
      obtain ⟨e₀, he₀_bdy, _, h0_e1, he2_z⟩ :=
        exists_first_boundary_exit_of_walk (a := ⟨0, h0T'⟩) (b := ⟨z, hzT'⟩) h0S hzS w
      have hterm1 : (rcSetMeasure d S 1 2).real (rcSetConnEvent d S 0 e₀.1) *
          (rcSetMeasure d T 1 2).real (rcSetConnEvent d T e₀.2 z) = 1 := by
        rw [hS_one 0 e₀.1, hT_one e₀.2 z, Set.indicator_of_mem h0_e1,
          Set.indicator_of_mem he2_z, mul_one]
      exact hterm1.symm.trans_le
        (Finset.single_le_sum
          (f := fun e : (Fin d → ℤ) × (Fin d → ℤ) ↦
            (rcSetMeasure d S 1 2).real (rcSetConnEvent d S 0 e.1) *
              (rcSetMeasure d T 1 2).real (rcSetConnEvent d T e.2 z))
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) he₀_bdy)
    · rw [Set.indicator_of_notMem hconn]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact modified_simons_inequality_finite_of_lt_one hST h0S hzS hzT hp.1 hp1

end ModifiedSimonFinite

end Papers.arxiv_2012_03276
