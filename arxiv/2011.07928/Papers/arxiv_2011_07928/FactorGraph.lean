module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2011_07928.PosteriorInference

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ASL Factor Graph and Exact Sum-Product Message Passing

Formalization under standard Lean axioms of the bipartite factor graph `\mathcal{G}`, hierarchical
prior and observation factor potentials, forward and backward sum-product message updates, and
exact marginalization theorems for the accurate structure learning (ASL) model from Mei, Gao, Wu,
Chen, Zhang, Ng, and Di Renzo (`arXiv:2011.07928v1`).

## Main declarations

- **Factor graph & acyclicity**:
  `AslFactorNode`, `aslFactorAdj`, `aslFactorGraph`, and `aslFactorGraph_isAcyclic`.
- **Factor potentials & joint weights**:
  `aslFactorH`, `aslFactorF`, `spikeSlabMeasure_eq_aslFactor`, `aslFactorG`,
  `aslSlotFactorWeight`, `aslDeviceJointWeight`, and `aslGlobalJointWeight`.
- **Sum-product messages & exact marginalization**:
  `aslForwardMsg`, `aslForwardMsg_eq_factorRatio`, `aslBackwardMsg`, `aslExtrinsicJointWeight`,
  `aslBackwardMsg_eq_extrinsicMarginal`, `aslFullActivePosterior_eq`, `aslPosteriorRatio`,
  `aslPosteriorRatio_eq_inv_one_add`, `aslPosteriorMeasure`, `aslBayesMessageProduct_eq`,
  `aslPosteriorMean`, `aslPosteriorVar`, `integral_aslPosteriorMeasure_id`,
  `integral_aslPosteriorMeasure_normSq_sub`, `aslPosteriorRatio_eq_exactMarginal`,
  `aslGlobalMarginal_eq_deviceMarginal`, `aslBackwardMsg_finOne`, and
  `aslPosteriorRatio_finOne_eq_ssl`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section III-C-2, Fig. 3: hierarchical ASL priors, joint factorization,
    and marginal posterior.
  - Appendix B: sum-product forward message,
    backward extrinsic message, factor-to-symbol message, and message-product posterior.

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2011_07928

noncomputable section

private lemma integrable_finset_sum_smul_dirac' {α ι E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (s : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i ∈ s, c i ≠ ⊤) (x : ι → α) (f : α → E) :
    Integrable f (∑ i ∈ s, c i • Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrable_dirac (f := f) (a := x i) eNorm_lt_top).smul_measure
      (hc i (Finset.mem_insert_self i s))).add_measure
      (ih fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_smul_dirac' {α ι E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (c : ι → ℝ≥0∞) (hc : ∀ i ∈ s, c i ≠ ⊤) (x : ι → α) (f : α → E) :
    ∫ y, f y ∂(∑ i ∈ s, c i • Measure.dirac (x i)) = ∑ i ∈ s, (c i).toReal • f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, integral_add_measure
      ((integrable_dirac (f := f) (a := x i) eNorm_lt_top).smul_measure
        (hc i (Finset.mem_insert_self i s)))
      (integrable_finset_sum_smul_dirac' s c (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)) x f),
      integral_smul_measure, integral_dirac,
      ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-! ### ASL Factor Graph and Factor Potentials -/

/-- Vertex type of the bipartite factor graph `\mathcal{G}` for the ASL model. -/
inductive AslFactorNode (K T : ℕ) : Type
  | varAlpha (k : Fin K) : AslFactorNode K T
  | varX (k : Fin K) (t : Fin T) : AslFactorNode K T
  | varR (k : Fin K) (t : Fin T) : AslFactorNode K T
  | facH (k : Fin K) : AslFactorNode K T
  | facF (k : Fin K) (t : Fin T) : AslFactorNode K T
  | facG (k : Fin K) (t : Fin T) : AslFactorNode K T
  deriving DecidableEq, Fintype

/-- Adjacency predicate for the bipartite ASL factor graph. -/
def aslFactorAdj {K T : ℕ} : AslFactorNode K T → AslFactorNode K T → Prop
  | .varR k t, .facG k' t' => k = k' ∧ t = t'
  | .facG k t, .varR k' t' => k = k' ∧ t = t'
  | .facG k t, .varX k' t' => k = k' ∧ t = t'
  | .varX k t, .facG k' t' => k = k' ∧ t = t'
  | .varX k t, .facF k' t' => k = k' ∧ t = t'
  | .facF k t, .varX k' t' => k = k' ∧ t = t'
  | .facF k _, .varAlpha k' => k = k'
  | .varAlpha k, .facF k' _ => k = k'
  | .varAlpha k, .facH k' => k = k'
  | .facH k, .varAlpha k' => k = k'
  | _, _ => False

/-- Bipartite factor graph `\mathcal{G}` of the ASL model on `AslFactorNode K T`. -/
def aslFactorGraph (K T : ℕ) : SimpleGraph (AslFactorNode K T) where
  Adj := aslFactorAdj
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [aslFactorAdj]⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [aslFactorAdj] at h⟩

/-- Definitional equality for adjacency in `aslFactorGraph`. -/
lemma aslFactorGraph_def {K T : ℕ} (u v : AslFactorNode K T) :
    (aslFactorGraph K T).Adj u v = aslFactorAdj u v := rfl

@[simp, grind =] lemma aslFactorGraph_adj_varR_facG {K T : ℕ} (k k' : Fin K) (t t' : Fin T) :
    (aslFactorGraph K T).Adj (.varR k t) (.facG k' t') ↔ k = k' ∧ t = t' := Iff.rfl

@[simp, grind =] lemma aslFactorGraph_adj_facG_varX {K T : ℕ} (k k' : Fin K) (t t' : Fin T) :
    (aslFactorGraph K T).Adj (.facG k t) (.varX k' t') ↔ k = k' ∧ t = t' := Iff.rfl

@[simp, grind =] lemma aslFactorGraph_adj_varX_facF {K T : ℕ} (k k' : Fin K) (t t' : Fin T) :
    (aslFactorGraph K T).Adj (.varX k t) (.facF k' t') ↔ k = k' ∧ t = t' := Iff.rfl

@[simp, grind =] lemma aslFactorGraph_adj_facF_varAlpha {K T : ℕ} (k k' : Fin K) (t : Fin T) :
    (aslFactorGraph K T).Adj (.facF k t) (.varAlpha k') ↔ k = k' := Iff.rfl

@[simp, grind =] lemma aslFactorGraph_adj_varAlpha_facH {K T : ℕ} (k k' : Fin K) :
    (aslFactorGraph K T).Adj (.varAlpha k) (.facH k') ↔ k = k' := Iff.rfl

private lemma not_reachable_del_of_closed {V : Type*} (H : SimpleGraph V) (x y : V) (S : Set V)
    (hS : ∀ a ∈ S, ∀ b, H.Adj a b → s(a, b) ≠ s(x, y) → b ∈ S) (hx : x ∈ S) (hy : y ∉ S) :
    H.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have hmem : ∀ {u v : V} (q : (H.deleteEdges {s(x, y)}).Walk u v), u ∈ S → v ∈ S := by
    intro u v q hu
    induction q with
    | nil => exact hu
    | cons hadj _ ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
      exact ih (hS _ hu _ hadj.1 hadj.2)
  exact hy (hmem p hx)

private lemma aslFactorGraph_isBridge_alpha_facH {K T : ℕ} (k : Fin K) :
    (aslFactorGraph K T).IsBridge s(.varAlpha k, .facH k) ∧
      (aslFactorGraph K T).IsBridge s(.facH k, .varAlpha k) := by
  have h : (aslFactorGraph K T).IsBridge s(.varAlpha k, .facH k) := by
    refine not_reachable_del_of_closed (aslFactorGraph K T) (.varAlpha k) (.facH k)
      {w | w ≠ .facH k} ?_ (by simp) (by simp)
    rintro a ha b hadj hne hb; subst hb; rw [aslFactorGraph_def] at hadj
    cases a with
    | varAlpha k' => obtain rfl := hadj; exact absurd rfl hne
    | _ => simp [aslFactorAdj] at hadj
  exact ⟨h, Sym2.eq_swap ▸ h⟩

private lemma aslFactorGraph_isBridge_slot {K T : ℕ} (k : Fin K) (t : Fin T) :
    ((aslFactorGraph K T).IsBridge s(.varR k t, .facG k t) ∧
      (aslFactorGraph K T).IsBridge s(.facG k t, .varR k t)) ∧
    ((aslFactorGraph K T).IsBridge s(.facG k t, .varX k t) ∧
      (aslFactorGraph K T).IsBridge s(.varX k t, .facG k t)) ∧
    ((aslFactorGraph K T).IsBridge s(.varX k t, .facF k t) ∧
      (aslFactorGraph K T).IsBridge s(.facF k t, .varX k t)) ∧
    ((aslFactorGraph K T).IsBridge s(.facF k t, .varAlpha k) ∧
      (aslFactorGraph K T).IsBridge s(.varAlpha k, .facF k t)) := by
  have hadjR : ∀ b, (aslFactorGraph K T).Adj (.varR k t) b → b = .facG k t := by
    intro b h; rw [aslFactorGraph_def] at h
    cases b with | facG _ _ => rcases h with ⟨rfl, rfl⟩; rfl | _ => simp [aslFactorAdj] at h
  have hadjG : ∀ b, (aslFactorGraph K T).Adj (.facG k t) b → b = .varR k t ∨ b = .varX k t := by
    intro b h; rw [aslFactorGraph_def] at h
    cases b with
    | varR _ _ => rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    | varX _ _ => rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl
    | _ => simp [aslFactorAdj] at h
  have hadjX : ∀ b, (aslFactorGraph K T).Adj (.varX k t) b → b = .facG k t ∨ b = .facF k t := by
    intro b h; rw [aslFactorGraph_def] at h
    cases b with
    | facG _ _ => rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    | facF _ _ => rcases h with ⟨rfl, rfl⟩; exact Or.inr rfl
    | _ => simp [aslFactorAdj] at h
  have hadjF : ∀ b, (aslFactorGraph K T).Adj (.facF k t) b →
      b = .varX k t ∨ b = .varAlpha k := by
    intro b h; rw [aslFactorGraph_def] at h
    cases b with
    | varX _ _ => rcases h with ⟨rfl, rfl⟩; exact Or.inl rfl
    | varAlpha _ => obtain rfl := h; exact Or.inr rfl
    | _ => simp [aslFactorAdj] at h
  have hRG : (aslFactorGraph K T).IsBridge s(.varR k t, .facG k t) := by
    refine not_reachable_del_of_closed (aslFactorGraph K T) (.varR k t) (.facG k t)
      {w | w = .varR k t} ?_ rfl (by simp)
    rintro a rfl b h hne; rcases hadjR b h with rfl; exact absurd rfl hne
  have hGX : (aslFactorGraph K T).IsBridge s(.facG k t, .varX k t) := by
    refine not_reachable_del_of_closed (aslFactorGraph K T) (.facG k t) (.varX k t)
      {w | w = .varR k t ∨ w = .facG k t} ?_ (Or.inr rfl) (by simp)
    rintro a (rfl | rfl) b h hne
    · exact Or.inr (hadjR b h)
    · rcases hadjG b h with rfl | rfl <;> [exact Or.inl rfl; exact absurd rfl hne]
  have hXF : (aslFactorGraph K T).IsBridge s(.varX k t, .facF k t) := by
    refine not_reachable_del_of_closed (aslFactorGraph K T) (.varX k t) (.facF k t)
      {w | w = .varR k t ∨ w = .facG k t ∨ w = .varX k t} ?_ (Or.inr (Or.inr rfl)) (by simp)
    rintro a (rfl | rfl | rfl) b h hne
    · exact Or.inr (Or.inl (hadjR b h))
    · rcases hadjG b h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl)]
    · rcases hadjX b h with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact absurd rfl hne]
  have hFA : (aslFactorGraph K T).IsBridge s(.facF k t, .varAlpha k) := by
    refine not_reachable_del_of_closed (aslFactorGraph K T) (.facF k t) (.varAlpha k)
      {w | w = .varR k t ∨ w = .facG k t ∨ w = .varX k t ∨ w = .facF k t}
      ?_ (Or.inr (Or.inr (Or.inr rfl))) (by simp)
    rintro a (rfl | rfl | rfl | rfl) b h hne
    · exact Or.inr (Or.inl (hadjR b h))
    · rcases hadjG b h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))]
    · rcases hadjX b h with rfl | rfl <;>
        [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
    · rcases hadjF b h with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact absurd rfl hne]
  exact ⟨⟨hRG, Sym2.eq_swap ▸ hRG⟩, ⟨hGX, Sym2.eq_swap ▸ hGX⟩,
    ⟨hXF, Sym2.eq_swap ▸ hXF⟩, ⟨hFA, Sym2.eq_swap ▸ hFA⟩⟩

/-- The ASL factor graph `aslFactorGraph K T` is acyclic. -/
theorem aslFactorGraph_isAcyclic (K T : ℕ) : (aslFactorGraph K T).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro u v huv; rw [aslFactorGraph_def] at huv
  cases u with
  | varAlpha k => cases v with
    | facF k' t' => obtain rfl := huv; exact (aslFactorGraph_isBridge_slot k t').2.2.2.2
    | facH k' => obtain rfl := huv; exact (aslFactorGraph_isBridge_alpha_facH k).1
    | _ => simp [aslFactorAdj] at huv
  | varX k t => cases v with
    | facG k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).2.1.2
    | facF k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).2.2.1.1
    | _ => simp [aslFactorAdj] at huv
  | varR k t => cases v with
    | facG k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).1.1
    | _ => simp [aslFactorAdj] at huv
  | facH k => cases v with
    | varAlpha k' => obtain rfl := huv; exact (aslFactorGraph_isBridge_alpha_facH k).2
    | _ => simp [aslFactorAdj] at huv
  | facF k t => cases v with
    | varX k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).2.2.1.2
    | varAlpha k' => obtain rfl := huv; exact (aslFactorGraph_isBridge_slot k t).2.2.2.1
    | _ => simp [aslFactorAdj] at huv
  | facG k t => cases v with
    | varR k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).1.2
    | varX k' t' => obtain ⟨rfl, rfl⟩ := huv; exact (aslFactorGraph_isBridge_slot k t).2.1.1
    | _ => simp [aslFactorAdj] at huv

/-- Prior activity factor potential `\hbar_k(\alpha_k)`. -/
def aslFactorH (lam : ℝ) (α : Bool) : ℝ := if α then lam else 1 - lam

/-- Definitional equality for `aslFactorH`. -/
lemma aslFactorH_def (lam : ℝ) (α : Bool) : aslFactorH lam α = if α then lam else 1 - lam := rfl

@[simp, grind =] lemma aslFactorH_false (lam : ℝ) : aslFactorH lam false = 1 - lam := rfl
@[simp, grind =] lemma aslFactorH_true (lam : ℝ) : aslFactorH lam true = lam := rfl

/-- Conditional symbol distribution factor `f_{k,t}(x_{k,t} | \alpha_k)`. -/
def aslFactorF {L : ℕ} (a : Fin L → ℂ) (α : Bool) : Measure ℂ :=
  if α then (1 / (L : ENNReal)) • ∑ l : Fin L, Measure.dirac (a l) else Measure.dirac 0

/-- Definitional equality for `aslFactorF`. -/
lemma aslFactorF_def {L : ℕ} (a : Fin L → ℂ) (α : Bool) :
    aslFactorF a α =
      if α then (1 / (L : ENNReal)) • ∑ l : Fin L, Measure.dirac (a l) else Measure.dirac 0 := rfl

@[simp, grind =] lemma aslFactorF_false {L : ℕ} (a : Fin L → ℂ) :
    aslFactorF a false = Measure.dirac 0 := rfl
@[simp, grind =] lemma aslFactorF_true {L : ℕ} (a : Fin L → ℂ) :
    aslFactorF a true = (1 / (L : ENNReal)) • ∑ l : Fin L, Measure.dirac (a l) := rfl

/-- Marginalizing `aslFactorF` against `aslFactorH` recovers `spikeSlabMeasure`. -/
theorem spikeSlabMeasure_eq_aslFactor {L : ℕ} (a : Fin L → ℂ) (lam : ℝ) :
    (ENNReal.ofReal (aslFactorH lam false)) • aslFactorF a false +
      (ENNReal.ofReal (aslFactorH lam true)) • aslFactorF a true =
      spikeSlabMeasure a lam := by
  simp only [aslFactorH_false, aslFactorH_true, aslFactorF_false, aslFactorF_true,
    spikeSlabMeasure_def, one_div, smul_smul, ← div_eq_mul_inv]

/-- Observation likelihood factor `g_{k,t}(r_{k,t}, x_{k,t}) = \mathcal{CN}(x_{k,t}; r_{k,t},
\tau_t)`. -/
def aslFactorG (r x : ℂ) (tau : ℝ) : ℝ := complexGaussianPdf r x tau

/-- Definitional equality for `aslFactorG`. -/
lemma aslFactorG_def (r x : ℂ) (tau : ℝ) : aslFactorG r x tau = complexGaussianPdf r x tau := rfl

/-- Per-slot factor weight on `Option (Fin L)`. -/
def aslSlotFactorWeight {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    (α : Bool) (s : Option (Fin L)) : ℝ :=
  match α, s with
  | false, none => aslFactorG r 0 tau
  | false, some _ => 0
  | true, none => 0
  | true, some l => (1 / (L : ℝ)) * aslFactorG r (a l) tau

/-- Definitional equality for `aslSlotFactorWeight`. -/
lemma aslSlotFactorWeight_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    (α : Bool) (s : Option (Fin L)) :
    aslSlotFactorWeight a r tau α s =
      match α, s with
      | false, none => aslFactorG r 0 tau
      | false, some _ => 0
      | true, none => 0
      | true, some l => (1 / (L : ℝ)) * aslFactorG r (a l) tau := rfl

@[simp, grind =] lemma aslSlotFactorWeight_false_none {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    aslSlotFactorWeight a r tau false none = aslFactorG r 0 tau := rfl
@[simp, grind =] lemma aslSlotFactorWeight_false_some {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    (l : Fin L) : aslSlotFactorWeight a r tau false (some l) = 0 := rfl
@[simp, grind =] lemma aslSlotFactorWeight_true_none {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    aslSlotFactorWeight a r tau true none = 0 := rfl
@[simp, grind =] lemma aslSlotFactorWeight_true_some {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    (l : Fin L) :
    aslSlotFactorWeight a r tau true (some l) = (1 / (L : ℝ)) * aslFactorG r (a l) tau := rfl

/-- Single-device joint factor weight across all `T` OFDM symbols in a slot. -/
def aslDeviceJointWeight {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (α : Bool) (s : Fin T → Option (Fin L)) : ℝ :=
  aslFactorH lam α * ∏ t : Fin T, aslSlotFactorWeight a (r t) (tau t) α (s t)

/-- Definitional equality for `aslDeviceJointWeight`. -/
lemma aslDeviceJointWeight_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (α : Bool) (s : Fin T → Option (Fin L)) :
    aslDeviceJointWeight a r tau lam α s =
      aslFactorH lam α * ∏ t : Fin T, aslSlotFactorWeight a (r t) (tau t) α (s t) := rfl

/-- Global multi-device joint factor weight across `K` devices and `T` slots. -/
def aslGlobalJointWeight {K L T : ℕ} (a : Fin L → ℂ) (R : Fin K → Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : Fin K → ℝ)
    (alpha : Fin K → Bool) (S : Fin K → Fin T → Option (Fin L)) : ℝ :=
  ∏ k : Fin K, aslDeviceJointWeight a (R k) tau (lam k) (alpha k) (S k)

/-- Definitional equality for `aslGlobalJointWeight`. -/
lemma aslGlobalJointWeight_def {K L T : ℕ} (a : Fin L → ℂ) (R : Fin K → Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : Fin K → ℝ)
    (alpha : Fin K → Bool) (S : Fin K → Fin T → Option (Fin L)) :
    aslGlobalJointWeight a R tau lam alpha S =
      ∏ k : Fin K, aslDeviceJointWeight a (R k) tau (lam k) (alpha k) (S k) := rfl

/-! ### ASL Sum-Product Messages and Exact Marginalization Theorems -/

/-- Forward message `\eta_{k,t} = 1 - [1 + (1 / L) \sum_l q_{k,t,l}]^{-1}`. -/
def aslForwardMsg {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) : ℝ :=
  1 - (1 + (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l)⁻¹

/-- Definitional equality for `aslForwardMsg`. -/
lemma aslForwardMsg_def {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    aslForwardMsg a r tau =
      1 - (1 + (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l)⁻¹ := rfl

private lemma aslForwardMsg_eq_sum_div {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (hL : 0 < L) :
    let Q := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
    aslForwardMsg a r tau = Q / ((L : ℝ) + Q) := by
  set Q : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hden : (L : ℝ) + Q ≠ 0 := by positivity
  rw [aslForwardMsg_def]
  change 1 - (1 + (1 / (L : ℝ)) * Q)⁻¹ = Q / ((L : ℝ) + Q)
  field_simp [hL0, hden]; ring

private lemma one_sub_aslForwardMsg_eq_sum_div {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ)
    (hL : 0 < L) :
    let Q := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
    1 - aslForwardMsg a r tau = (L : ℝ) / ((L : ℝ) + Q) := by
  set Q : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le
  have hden : (L : ℝ) + Q ≠ 0 := by positivity
  have h1 : aslForwardMsg a r tau = Q / ((L : ℝ) + Q) := aslForwardMsg_eq_sum_div a r tau hL
  rw [h1]; field_simp [hden]; ring

/-- For `0 < L`, `aslForwardMsg a r tau ∈ (0, 1)`. -/
theorem aslForwardMsg_mem_Ioo {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) (hL : 0 < L) :
    aslForwardMsg a r tau ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq : 0 < ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    Finset.sum_pos (fun l _ ↦ awgnLikelihoodRatio_pos a r tau l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs : 0 < (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hL)) hq
  have hinv_pos : 0 < (1 + (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l)⁻¹ :=
    inv_pos.mpr (by linarith)
  have hinv_lt : (1 + (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a r tau l)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by linarith)
  rw [aslForwardMsg_def]; exact ⟨by linarith, by linarith⟩

/-- For all `L : \mathbb{N}`, `aslForwardMsg a r tau ∈ [0, 1]`. -/
theorem aslForwardMsg_mem_Icc {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    aslForwardMsg a r tau ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [aslForwardMsg_def]
  · exact ⟨(aslForwardMsg_mem_Ioo a r tau hL).1.le, (aslForwardMsg_mem_Ioo a r tau hL).2.le⟩

/-- Backward (extrinsic) message `\xi_{k,t}` aggregating all other time slots `t' \ne t`. -/
def aslBackwardMsg {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) : ℝ :=
  let eta : Fin T → ℝ := fun t' ↦ aslForwardMsg a (r t') (tau t')
  let num := lam * ∏ t' ∈ Finset.univ.erase t, eta t'
  num / ((1 - lam) * ∏ t' ∈ Finset.univ.erase t, (1 - eta t') + num)

/-- Definitional equality for `aslBackwardMsg`. -/
lemma aslBackwardMsg_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslBackwardMsg a r tau lam t =
      let eta : Fin T → ℝ := fun t' ↦ aslForwardMsg a (r t') (tau t')
      let num := lam * ∏ t' ∈ Finset.univ.erase t, eta t'
      num / ((1 - lam) * ∏ t' ∈ Finset.univ.erase t, (1 - eta t') + num) := rfl

/-- For `lam ∈ [0, 1]`, `aslBackwardMsg a r tau lam t ∈ [0, 1]`. -/
theorem aslBackwardMsg_mem_Icc {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    aslBackwardMsg a r tau lam t ∈ Set.Icc (0 : ℝ) 1 := by
  have hnum : 0 ≤ lam * ∏ t' ∈ Finset.univ.erase t, aslForwardMsg a (r t') (tau t') :=
    mul_nonneg hlam.1 (Finset.prod_nonneg fun t' _ ↦ (aslForwardMsg_mem_Icc a (r t') (tau t')).1)
  have hrem : 0 ≤ (1 - lam) *
      ∏ t' ∈ Finset.univ.erase t, (1 - aslForwardMsg a (r t') (tau t')) :=
    mul_nonneg (sub_nonneg.mpr hlam.2)
      (Finset.prod_nonneg fun t' _ ↦ sub_nonneg.mpr (aslForwardMsg_mem_Icc a (r t') (tau t')).2)
  rw [aslBackwardMsg_def]
  exact ⟨div_nonneg hnum (add_nonneg hrem hnum),
    div_le_one_of_le₀ (le_add_of_nonneg_left hrem) (add_nonneg hrem hnum)⟩

/-- For `0 < L` and `lam ∈ (0, 1)`, `aslBackwardMsg a r tau lam t ∈ (0, 1)`. -/
theorem aslBackwardMsg_mem_Ioo {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hL : 0 < L) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    aslBackwardMsg a r tau lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnum : 0 < lam * ∏ t' ∈ Finset.univ.erase t, aslForwardMsg a (r t') (tau t') :=
    mul_pos hlam.1 (Finset.prod_pos fun t' _ ↦ (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).1)
  have hrem : 0 < (1 - lam) *
      ∏ t' ∈ Finset.univ.erase t, (1 - aslForwardMsg a (r t') (tau t')) :=
    mul_pos (sub_pos.mpr hlam.2)
      (Finset.prod_pos fun t' _ ↦ sub_pos.mpr (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).2)
  rw [aslBackwardMsg_def]
  exact ⟨div_pos hnum (add_pos hrem hnum), (div_lt_one (add_pos hrem hnum)).mpr (by linarith)⟩

/-- For `T = 1`, `aslBackwardMsg` reduces to `lam`. -/
theorem aslBackwardMsg_finOne {L : ℕ} (a : Fin L → ℂ) (r : Fin 1 → ℂ)
    (tau : Fin 1 → ℝ) (lam : ℝ) (t : Fin 1) :
    aslBackwardMsg a r tau lam t = lam := by
  have herase : (Finset.univ : Finset (Fin 1)).erase t = ∅ := by
    ext t'; simp [Subsingleton.elim t' t]
  rw [aslBackwardMsg_def, herase]; simp

/-- Posterior sparsity ratio `\pi'_{k,t}` for the ASL model. -/
def aslPosteriorRatio {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) : ℝ :=
  sslPosteriorRatio a (r t) (tau t) (aslBackwardMsg a r tau lam t)

/-- Definitional equality for `aslPosteriorRatio`. -/
lemma aslPosteriorRatio_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslPosteriorRatio a r tau lam t =
      sslPosteriorRatio a (r t) (tau t) (aslBackwardMsg a r tau lam t) := rfl

@[simp, grind =] lemma aslPosteriorRatio_eq_sslPosteriorRatio {L T : ℕ} (a : Fin L → ℂ)
    (r : Fin T → ℂ) (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslPosteriorRatio a r tau lam t =
      sslPosteriorRatio a (r t) (tau t) (aslBackwardMsg a r tau lam t) := rfl

/-- Reciprocal-odds representation `\pi'_{k,t} = [1 + (1 - \xi_{k,t}) / ((\xi_{k,t} / L)
\sum_l q_{k,t,l})]^{-1}` whenever `0 < L` and `lam ∈ (0, 1)`. -/
theorem aslPosteriorRatio_eq_inv_one_add {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hL : 0 < L) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    aslPosteriorRatio a r tau lam t =
      (1 + (1 - aslBackwardMsg a r tau lam t) /
        ((aslBackwardMsg a r tau lam t / (L : ℝ)) *
          ∑ l : Fin L, awgnLikelihoodRatio a (r t) (tau t) l))⁻¹ :=
  sslPosteriorRatio_eq_inv_one_add a (r t) (tau t) hL (aslBackwardMsg_mem_Ioo a r tau t hL hlam).1

/-- For `lam ∈ [0, 1]`, `aslPosteriorRatio a r tau lam t ∈ [0, 1]`. -/
theorem aslPosteriorRatio_mem_Icc {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    aslPosteriorRatio a r tau lam t ∈ Set.Icc (0 : ℝ) 1 :=
  sslPosteriorRatio_mem_Icc a (r t) (tau t) (aslBackwardMsg_mem_Icc a r tau t hlam)

/-- For `0 < L` and `lam ∈ (0, 1)`, `aslPosteriorRatio a r tau lam t ∈ (0, 1)`. -/
theorem aslPosteriorRatio_mem_Ioo {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hL : 0 < L) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    aslPosteriorRatio a r tau lam t ∈ Set.Ioo (0 : ℝ) 1 :=
  sslPosteriorRatio_mem_Ioo a (r t) (tau t) hL (aslBackwardMsg_mem_Ioo a r tau t hL hlam)

/-- For `T = 1`, `aslPosteriorRatio` reduces identically to `sslPosteriorRatio`. -/
theorem aslPosteriorRatio_finOne_eq_ssl {L : ℕ} (a : Fin L → ℂ) (r : Fin 1 → ℂ)
    (tau : Fin 1 → ℝ) (lam : ℝ) (t : Fin 1) :
    aslPosteriorRatio a r tau lam t = sslPosteriorRatio a (r t) (tau t) lam := by
  rw [aslPosteriorRatio_eq_sslPosteriorRatio, aslBackwardMsg_finOne]

/-- Marginal posterior measure `p(x_{k,t} | r_k)` in the ASL model. -/
def aslPosteriorMeasure {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) : Measure ℂ :=
  sslPosteriorMeasure a (r t) (tau t) (aslBackwardMsg a r tau lam t)

/-- Definitional equality for `aslPosteriorMeasure`. -/
lemma aslPosteriorMeasure_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslPosteriorMeasure a r tau lam t =
      sslPosteriorMeasure a (r t) (tau t) (aslBackwardMsg a r tau lam t) := rfl

/-- Exact message-product Bayes identity: normalizing the product of the factor-to-variable
message `spikeSlabMeasure a (aslBackwardMsg ...)` and variable-to-factor Gaussian likelihood
`complexGaussianPdf (r t) · (tau t)` yields `aslPosteriorMeasure`. -/
theorem aslBayesMessageProduct_eq {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    {tau : Fin T → ℝ} {lam : ℝ} (t : Fin T)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (htau : 0 < tau t) (hL : 0 < L) :
    let msgFtoX := spikeSlabMeasure a (aslBackwardMsg a r tau lam t)
    let unnorm := msgFtoX.withDensity (fun x ↦ ENNReal.ofReal (complexGaussianPdf (r t) x (tau t)))
    (unnorm Set.univ)⁻¹ • unnorm = aslPosteriorMeasure a r tau lam t :=
  sslBayesPosterior_eq a (r t) (aslBackwardMsg_mem_Icc a r tau t hlam) htau hL

/-- Posterior mean `\mu_{k,t} = \pi'_{k,t} (\sum_l a_l q_{k,t,l}) / (\sum_l q_{k,t,l})` in ASL. -/
def aslPosteriorMean {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) : ℂ :=
  sslPosteriorMean a (r t) (tau t) (aslBackwardMsg a r tau lam t)

/-- Definitional equality for `aslPosteriorMean`. -/
lemma aslPosteriorMean_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslPosteriorMean a r tau lam t =
      sslPosteriorMean a (r t) (tau t) (aslBackwardMsg a r tau lam t) := rfl

/-- Posterior variance `\gamma_{k,t}` under `aslPosteriorMeasure`. -/
def aslPosteriorVar {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) : ℝ :=
  sslPosteriorVar a (r t) (tau t) (aslBackwardMsg a r tau lam t)

/-- Definitional equality for `aslPosteriorVar`. -/
lemma aslPosteriorVar_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) :
    aslPosteriorVar a r tau lam t =
      sslPosteriorVar a (r t) (tau t) (aslBackwardMsg a r tau lam t) := rfl

/-- Mean of `aslPosteriorMeasure` equals `aslPosteriorMean`. -/
theorem integral_aslPosteriorMeasure_id {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, x ∂(aslPosteriorMeasure a r tau lam t) = aslPosteriorMean a r tau lam t :=
  integral_sslPosteriorMeasure_id a (r t) (tau t) hL (aslBackwardMsg_mem_Icc a r tau t hlam)

/-- Centered second moment of `aslPosteriorMeasure` equals `aslPosteriorVar`. -/
theorem integral_aslPosteriorMeasure_normSq_sub {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hL : 0 < L) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x : ℂ, ‖x - aslPosteriorMean a r tau lam t‖ ^ 2 ∂(aslPosteriorMeasure a r tau lam t) =
      aslPosteriorVar a r tau lam t :=
  integral_sslPosteriorMeasure_normSq_sub a (r t) (tau t) hL (aslBackwardMsg_mem_Icc a r tau t hlam)

/-- Nonnegativity of `aslPosteriorVar` for `lam ∈ [0, 1]`. -/
theorem aslPosteriorVar_nonneg {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ aslPosteriorVar a r tau lam t :=
  sslPosteriorVar_nonneg a (r t) (tau t) (aslBackwardMsg_mem_Icc a r tau t hlam)

/-- Exact forward sum-product message derivation. -/
theorem aslForwardMsg_eq_factorRatio {L : ℕ} (a : Fin L → ℂ) (r : ℂ) {tau : ℝ}
    (hL : 0 < L) (htau : 0 < tau) :
    aslForwardMsg a r tau =
      (∫ x, aslFactorG r x tau ∂(aslFactorF a true)) /
        (∫ x, aslFactorG r x tau ∂(aslFactorF a false) +
          ∫ x, aslFactorG r x tau ∂(aslFactorF a true)) := by
  have hsum : (∑ l : Fin L, Measure.dirac (a l)) =
      ∑ l : Fin L, (1 : ℝ≥0∞) • Measure.dirac (a l) := by simp
  have hcTop : ∀ l ∈ (Finset.univ : Finset (Fin L)), (1 : ℝ≥0∞) ≠ ⊤ := fun _ _ ↦ by simp
  have h0 : ∫ x, aslFactorG r x tau ∂(aslFactorF a false) = aslFactorG r 0 tau := by
    rw [aslFactorF_false, integral_dirac]
  have hg0 : 0 < aslFactorG r 0 tau := complexGaussianPdf_pos r 0 htau
  have hsum_g : ∑ l : Fin L, aslFactorG r (a l) tau =
      aslFactorG r 0 tau * ∑ l : Fin L, awgnLikelihoodRatio a r tau l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdiv : complexGaussianPdf r (a l) tau =
        complexGaussianPdf r 0 tau * awgnLikelihoodRatio a r tau l := by
      rw [← complexGaussianPdf_div_zero a r htau l,
        mul_div_cancel₀ _ (complexGaussianPdf_pos r 0 htau).ne']
    exact hdiv
  let Q : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have h1 : ∫ x, aslFactorG r x tau ∂(aslFactorF a true) = aslFactorG r 0 tau * Q / (L : ℝ) := by
    rw [aslFactorF_true, hsum, integral_smul_measure,
      integral_finset_sum_smul_dirac' Finset.univ _ hcTop]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul, one_mul]
    rw [hsum_g]
    change (1 / (L : ℝ)) * (aslFactorG r 0 tau * Q) = aslFactorG r 0 tau * Q / (L : ℝ)
    ring
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hLQ : (L : ℝ) + Q ≠ 0 := by positivity
  have hden2 : aslFactorG r 0 tau + aslFactorG r 0 tau * Q / (L : ℝ) ≠ 0 := by
    have : aslFactorG r 0 tau + aslFactorG r 0 tau * Q / (L : ℝ) =
        aslFactorG r 0 tau * ((L : ℝ) + Q) / (L : ℝ) := by field_simp [hL0]
    rw [this]; exact div_ne_zero (mul_ne_zero hg0.ne' hLQ) hL0
  rw [h0, h1, aslForwardMsg_eq_sum_div a r tau hL]
  change Q / ((L : ℝ) + Q) = _
  rw [div_eq_div_iff hLQ hden2]; field_simp [hL0]

private lemma sum_aslSlotFactorWeight_false {L : ℕ} (a : Fin L → ℂ) (r : ℂ) (tau : ℝ) :
    ∑ o : Option (Fin L), aslSlotFactorWeight a r tau false o = aslFactorG r 0 tau := by
  simp [Fintype.sum_option]

private lemma sum_aslSlotFactorWeight_true_eq_ratio {L : ℕ} (a : Fin L → ℂ) (r : ℂ)
    {tau : ℝ} (hL : 0 < L) (htau : 0 < tau) :
    ∑ o : Option (Fin L), aslSlotFactorWeight a r tau true o =
      aslFactorG r 0 tau * (aslForwardMsg a r tau / (1 - aslForwardMsg a r tau)) := by
  have hsum_o : (∑ o : Option (Fin L), aslSlotFactorWeight a r tau true o) =
      (1 / (L : ℝ)) * ∑ l : Fin L, aslFactorG r (a l) tau := by
    rw [Fintype.sum_option, aslSlotFactorWeight_true_none, zero_add]
    simp only [aslSlotFactorWeight_true_some]; exact (Finset.mul_sum _ _ _).symm
  have hsum_g : ∑ l : Fin L, aslFactorG r (a l) tau =
      aslFactorG r 0 tau * ∑ l : Fin L, awgnLikelihoodRatio a r tau l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdiv : complexGaussianPdf r (a l) tau =
        complexGaussianPdf r 0 tau * awgnLikelihoodRatio a r tau l := by
      rw [← complexGaussianPdf_div_zero a r htau l,
        mul_div_cancel₀ _ (complexGaussianPdf_pos r 0 htau).ne']
    exact hdiv
  set Q := ∑ l : Fin L, awgnLikelihoodRatio a r tau l
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun l _ ↦ (awgnLikelihoodRatio_pos a r tau l).le
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hLQ : (L : ℝ) + Q ≠ 0 := by positivity
  have h1 : aslForwardMsg a r tau = Q / ((L : ℝ) + Q) := aslForwardMsg_eq_sum_div a r tau hL
  have h2 : 1 - aslForwardMsg a r tau = (L : ℝ) / ((L : ℝ) + Q) :=
    one_sub_aslForwardMsg_eq_sum_div a r tau hL
  rw [h1] at h2
  rw [hsum_o, hsum_g, h1, h2]
  field_simp [hL0, hLQ]

private lemma asl_subset_active_ratio {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (I : Finset (Fin T))
    (hL : 0 < L) (htau : ∀ t', 0 < tau t') (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let eta : Fin T → ℝ := fun t' ↦ aslForwardMsg a (r t') (tau t')
    let w0 := (1 - lam) *
      ∏ t' ∈ I, ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') false o
    let w1 := lam *
      ∏ t' ∈ I, ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o
    w1 / (w0 + w1) =
      (lam * ∏ t' ∈ I, eta t') /
        ((1 - lam) * ∏ t' ∈ I, (1 - eta t') + lam * ∏ t' ∈ I, eta t') := by
  intro eta w0 w1
  let P0 : ℝ := ∏ t' ∈ I, aslFactorG (r t') 0 (tau t')
  let D : ℝ := ∏ t' ∈ I, (1 - eta t')
  let E1 : ℝ := ∏ t' ∈ I, eta t'
  have hP0 : P0 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t' _ ↦ (complexGaussianPdf_pos (r t') 0 (htau t')).ne'
  have hD : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t' _ ↦
      (sub_pos.mpr (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).2).ne'
  have hw0 : w0 = (1 - lam) * P0 := by
    dsimp [w0, P0]
    exact congrArg _
      (Finset.prod_congr rfl fun t' _ ↦ sum_aslSlotFactorWeight_false a (r t') (tau t'))
  have hw1 : w1 = lam * (P0 * E1 / D) := by
    dsimp [w1]; congr 1
    have hprod : ∏ t' ∈ I, ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o =
        ∏ t' ∈ I, (aslFactorG (r t') 0 (tau t') * (eta t' / (1 - eta t'))) :=
      Finset.prod_congr rfl fun t' _ ↦ sum_aslSlotFactorWeight_true_eq_ratio a (r t') hL (htau t')
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    change P0 * (E1 / D) = P0 * E1 / D; ring
  have hden2 : (1 - lam) * D + lam * E1 ≠ 0 := by
    have h0 : 0 ≤ (1 - lam) * D := mul_nonneg (sub_nonneg.mpr hlam.2)
      (Finset.prod_nonneg fun t' _ ↦
        (sub_pos.mpr (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).2).le)
    rcases eq_or_lt_of_le hlam.1 with h0' | hlam_pos
    · rw [← h0']; simp [D, hD]
    · exact ne_of_gt (add_pos_of_nonneg_of_pos h0 (mul_pos hlam_pos
        (Finset.prod_pos fun t' _ ↦ (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).1)))
  rw [hw0, hw1]; field_simp [hP0, hD, hden2]; dsimp [D, E1]; ring

/-- Leave-one-out extrinsic joint factor weight excluding slot `t`. -/
def aslExtrinsicJointWeight {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) (α : Bool) (s : Fin T → Option (Fin L)) : ℝ :=
  aslFactorH lam α * ∏ t' ∈ Finset.univ.erase t, aslSlotFactorWeight a (r t') (tau t') α (s t')

/-- Definitional equality for `aslExtrinsicJointWeight`. -/
lemma aslExtrinsicJointWeight_def {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : ℝ) (t : Fin T) (α : Bool) (s : Fin T → Option (Fin L)) :
    aslExtrinsicJointWeight a r tau lam t α s =
      aslFactorH lam α *
        ∏ t' ∈ Finset.univ.erase t, aslSlotFactorWeight a (r t') (tau t') α (s t') := rfl

private lemma sum_prod_option_at {T L : ℕ} (w : Fin T → Option (Fin L) → ℝ)
    (t : Fin T) (o0 : Option (Fin L)) :
    (∑ s : Fin T → Option (Fin L), if s t = o0 then ∏ t' : Fin T, w t' (s t') else 0) =
      w t o0 * ∏ t' ∈ Finset.univ.erase t, ∑ o : Option (Fin L), w t' o := by
  let u : Fin T → Option (Fin L) → ℝ := fun t' o ↦
    if t' = t then (if o = o0 then w t' o else 0) else w t' o
  have hterm : ∀ s : Fin T → Option (Fin L),
      (if s t = o0 then ∏ t' : Fin T, w t' (s t') else 0) = ∏ t' : Fin T, u t' (s t') := by
    intro s
    rw [← Finset.mul_prod_erase Finset.univ (fun t' ↦ u t' (s t')) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun t' ↦ w t' (s t')) (Finset.mem_univ t)]
    have hprod_eq : ∏ t' ∈ Finset.univ.erase t, u t' (s t') =
        ∏ t' ∈ Finset.univ.erase t, w t' (s t') :=
      Finset.prod_congr rfl fun t' ht' ↦ by simp [u, Finset.ne_of_mem_erase ht']
    rw [hprod_eq]; by_cases hst : s t = o0 <;> simp [u, hst]
  simp_rw [hterm, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun t' ↦ ∑ o : Option (Fin L), u t' o)
    (Finset.mem_univ t)]
  have hsum_t : (∑ o : Option (Fin L), u t o) = w t o0 := by simp [u]
  have hprod_sum : ∏ t' ∈ Finset.univ.erase t, (∑ o : Option (Fin L), u t' o) =
      ∏ t' ∈ Finset.univ.erase t, ∑ o : Option (Fin L), w t' o :=
    Finset.prod_congr rfl fun t' ht' ↦ Finset.sum_congr rfl fun o _ ↦ by
      simp [u, Finset.ne_of_mem_erase ht']
  rw [hsum_t, hprod_sum]

/-- Exact backward sum-product message derivation: `aslBackwardMsg` equals the leave-one-out
extrinsic marginal posterior probability `\Pr(\alpha_k = 1 \mid \{r_{k,t'}\}_{t' \ne t})`. -/
theorem aslBackwardMsg_eq_extrinsicMarginal {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T)
    (hL : 0 < L) (htau : ∀ t', 0 < tau t') (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let num := ∑ s : Fin T → Option (Fin L),
      if s t = none then aslExtrinsicJointWeight a r tau lam t true s else 0
    let den := ∑ α : Bool, ∑ s : Fin T → Option (Fin L),
      if s t = none then aslExtrinsicJointWeight a r tau lam t α s else 0
    num / den = aslBackwardMsg a r tau lam t := by
  intro num den
  have hextr : ∀ α : Bool, (∑ s : Fin T → Option (Fin L),
      if s t = none then aslExtrinsicJointWeight a r tau lam t α s else 0) =
      aslFactorH lam α * ∏ t' ∈ Finset.univ.erase t,
        ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') α o := by
    intro α
    let w : Fin T → Option (Fin L) → ℝ := fun t' o ↦
      if t' = t then 1 else aslSlotFactorWeight a (r t') (tau t') α o
    have hrew : ∀ s : Fin T → Option (Fin L),
        (if s t = none then aslExtrinsicJointWeight a r tau lam t α s else 0) =
          aslFactorH lam α * (if s t = none then ∏ t' : Fin T, w t' (s t') else 0) := by
      intro s
      rw [← Finset.mul_prod_erase Finset.univ (fun t' ↦ w t' (s t')) (Finset.mem_univ t)]
      have hpeq : ∏ t' ∈ Finset.univ.erase t, w t' (s t') =
          ∏ t' ∈ Finset.univ.erase t, aslSlotFactorWeight a (r t') (tau t') α (s t') :=
        Finset.prod_congr rfl fun t' ht' ↦ by simp [w, Finset.ne_of_mem_erase ht']
      rw [hpeq, aslExtrinsicJointWeight_def]; by_cases hst : s t = none <;> simp [w, hst]
    simp_rw [hrew, ← Finset.mul_sum, sum_prod_option_at w t none]
    have hpeq2 : ∏ t' ∈ Finset.univ.erase t, (∑ o : Option (Fin L), w t' o) =
        ∏ t' ∈ Finset.univ.erase t,
          ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') α o :=
      Finset.prod_congr rfl fun t' ht' ↦ Finset.sum_congr rfl fun o _ ↦ by
        simp [w, Finset.ne_of_mem_erase ht']
    rw [hpeq2]; simp [w]
  have hden : den = (∑ s : Fin T → Option (Fin L),
      if s t = none then aslExtrinsicJointWeight a r tau lam t false s else 0) + num :=
    (Fintype.sum_bool _).trans (add_comm _ _)
  have hnum : num = lam * ∏ t' ∈ Finset.univ.erase t,
      ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o :=
    (hextr true).trans (by rw [aslFactorH_true])
  rw [hden, hextr false, hnum, aslFactorH_false]
  exact asl_subset_active_ratio a r tau (Finset.univ.erase t) hL htau hlam

/-- Exact full active posterior theorem for `\Pr(\alpha_k = 1 \mid r_k)`. -/
theorem aslFullActivePosterior_eq {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ}
    (hL : 0 < L) (htau : ∀ t', 0 < tau t') (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let eta : Fin T → ℝ := fun t ↦ aslForwardMsg a (r t) (tau t)
    let num := ∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam true s
    let den := ∑ α : Bool, ∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam α s
    num / den =
      (lam * ∏ t : Fin T, eta t) /
        ((1 - lam) * ∏ t : Fin T, (1 - eta t) + lam * ∏ t : Fin T, eta t) := by
  intro eta num den
  have hsum : ∀ α : Bool, (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam α s) =
      aslFactorH lam α *
        ∏ t : Fin T, ∑ o : Option (Fin L), aslSlotFactorWeight a (r t) (tau t) α o :=
    fun α ↦ by simp_rw [aslDeviceJointWeight_def, ← Finset.mul_sum, ← Fintype.prod_sum]
  have hden : den =
      (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam false s) + num :=
    (Fintype.sum_bool _).trans (add_comm _ _)
  have hnum : num =
      lam * ∏ t : Fin T, ∑ o : Option (Fin L), aslSlotFactorWeight a (r t) (tau t) true o :=
    (hsum true).trans (by rw [aslFactorH_true])
  rw [hden, hsum false, hnum, aslFactorH_false]
  exact asl_subset_active_ratio a r tau Finset.univ hL htau hlam

/-- Exact sum-product marginalization theorem for `x_{k,t} \ne 0` and conditional symbol
posterior weights given `x_{k,t} \ne 0`. -/
theorem aslPosteriorRatio_eq_exactMarginal {L T : ℕ} (a : Fin L → ℂ) (r : Fin T → ℂ)
    (tau : Fin T → ℝ) {lam : ℝ} (t : Fin T)
    (hL : 0 < L) (htau : ∀ t', 0 < tau t') (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    let totalW := ∑ α : Bool, ∑ s : Fin T → Option (Fin L),
      aslDeviceJointWeight a r tau lam α s
    let activeW := ∑ α : Bool, ∑ s : Fin T → Option (Fin L),
      if (s t).isSome then aslDeviceJointWeight a r tau lam α s else 0
    let symbolW (l : Fin L) := ∑ α : Bool, ∑ s : Fin T → Option (Fin L),
      if s t = some l then aslDeviceJointWeight a r tau lam α s else 0
    activeW / totalW = aslPosteriorRatio a r tau lam t ∧
      ∀ l : Fin L, symbolW l / activeW =
        awgnLikelihoodRatio a (r t) (tau t) l /
          ∑ l' : Fin L, awgnLikelihoodRatio a (r t) (tau t) l' := by
  intro totalW activeW symbolW
  let eta : Fin T → ℝ := fun t' ↦ aslForwardMsg a (r t') (tau t')
  let P0 : ℝ := ∏ t' : Fin T, aslFactorG (r t') 0 (tau t')
  let Dt : ℝ := ∏ t' ∈ Finset.univ.erase t, (1 - eta t')
  let Et1 : ℝ := ∏ t' ∈ Finset.univ.erase t, eta t'
  let qSum : ℝ := ∑ l : Fin L, awgnLikelihoodRatio a (r t) (tau t) l
  let S : ℝ := (1 / (L : ℝ)) * qSum
  have hP0_pos : 0 < P0 := Finset.prod_pos fun t' _ ↦ complexGaussianPdf_pos (r t') 0 (htau t')
  have hDt_pos : 0 < Dt :=
    Finset.prod_pos fun t' _ ↦ sub_pos.mpr (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).2
  have hEt1_pos : 0 < Et1 :=
    Finset.prod_pos fun t' _ ↦ (aslForwardMsg_mem_Ioo a (r t') (tau t') hL).1
  have hqSum : 0 < qSum := Finset.sum_pos
    (fun l _ ↦ awgnLikelihoodRatio_pos a (r t) (tau t) l) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hS : 0 < S := mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hL)) hqSum
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hP0_split : P0 = aslFactorG (r t) 0 (tau t) *
      ∏ t' ∈ Finset.univ.erase t, aslFactorG (r t') 0 (tau t') :=
    (Finset.mul_prod_erase Finset.univ (fun t' ↦ aslFactorG (r t') 0 (tau t'))
      (Finset.mem_univ t)).symm
  have hrem_true : (∏ t' ∈ Finset.univ.erase t,
      ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o) =
      (∏ t' ∈ Finset.univ.erase t, aslFactorG (r t') 0 (tau t')) * (Et1 / Dt) := by
    have hprod : ∏ t' ∈ Finset.univ.erase t,
        ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o =
        ∏ t' ∈ Finset.univ.erase t, (aslFactorG (r t') 0 (tau t') * (eta t' / (1 - eta t'))) :=
      Finset.prod_congr rfl fun t' _ ↦ sum_aslSlotFactorWeight_true_eq_ratio a (r t') hL (htau t')
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have hfalse_total : (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam false s) =
      (1 - lam) * P0 := by
    simp_rw [aslDeviceJointWeight_def, ← Finset.mul_sum, ← Fintype.prod_sum, aslFactorH_false]
    exact congrArg _
      (Finset.prod_congr rfl fun t' _ ↦ sum_aslSlotFactorWeight_false a (r t') (tau t'))
  have htrue_total : (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam true s) =
      lam * P0 * S * (Et1 / Dt) := by
    simp_rw [aslDeviceJointWeight_def, ← Finset.mul_sum, ← Fintype.prod_sum, aslFactorH_true]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun t' ↦ ∑ o : Option (Fin L), aslSlotFactorWeight a (r t') (tau t') true o)
        (Finset.mem_univ t),
      Fintype.sum_option, aslSlotFactorWeight_true_none, zero_add]
    simp only [aslSlotFactorWeight_true_some]
    have hmul_sum : (∑ l : Fin L, (1 / (L : ℝ)) * aslFactorG (r t) (a l) (tau t)) =
        (1 / (L : ℝ)) * ∑ l : Fin L, aslFactorG (r t) (a l) (tau t) := (Finset.mul_sum _ _ _).symm
    rw [hmul_sum, hrem_true]
    have hsum_g :
        ∑ l : Fin L, aslFactorG (r t) (a l) (tau t) = aslFactorG (r t) 0 (tau t) * qSum := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      change complexGaussianPdf (r t) (a l) (tau t) =
        complexGaussianPdf (r t) 0 (tau t) * awgnLikelihoodRatio a (r t) (tau t) l
      rw [← complexGaussianPdf_div_zero a (r t) (htau t) l,
        mul_div_cancel₀ _ (complexGaussianPdf_pos (r t) 0 (htau t)).ne']
    rw [hsum_g, hP0_split]; dsimp [S]; ring
  have hactive_eq : activeW = lam * P0 * S * (Et1 / Dt) := by
    have hzero : ∀ (α : Bool) (s : Fin T → Option (Fin L)),
        (s t).isSome ≠ α → aslDeviceJointWeight a r tau lam α s = 0 := by
      intro α s hne
      rw [aslDeviceJointWeight_def, ← Finset.mul_prod_erase Finset.univ
        (fun t' ↦ aslSlotFactorWeight a (r t') (tau t') α (s t')) (Finset.mem_univ t)]
      cases α <;> cases hst : s t <;> simp_all
    have hsplit : activeW =
        (∑ s : Fin T → Option (Fin L),
          if (s t).isSome then aslDeviceJointWeight a r tau lam false s else 0) +
        (∑ s : Fin T → Option (Fin L),
          if (s t).isSome then aslDeviceJointWeight a r tau lam true s else 0) :=
      (Fintype.sum_bool _).trans (add_comm _ _)
    have h0 : (∑ s : Fin T → Option (Fin L),
        if (s t).isSome then aslDeviceJointWeight a r tau lam false s else 0) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        split_ifs with h
        · exact hzero false s (by simp [h])
        · rfl
    have h1 : (∑ s : Fin T → Option (Fin L),
        if (s t).isSome then aslDeviceJointWeight a r tau lam true s else 0) =
        ∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a r tau lam true s :=
      Finset.sum_congr rfl fun s _ ↦ by
        split_ifs with h
        · rfl
        · exact (hzero true s (by simp [h])).symm
    rw [hsplit, h0, h1, zero_add, htrue_total]
  have htotal_eq : totalW = (1 - lam) * P0 + lam * P0 * S * (Et1 / Dt) :=
    ((Fintype.sum_bool _).trans (add_comm _ _)).trans (by rw [hfalse_total, htrue_total])
  have hxi : aslBackwardMsg a r tau lam t = (lam * Et1) / ((1 - lam) * Dt + lam * Et1) := rfl
  have hpi_eq := sslPosteriorRatio_eq_div a (r t) (tau t) (aslBackwardMsg a r tau lam t)
  have hS_eq : (1 / (L : ℝ)) * ∑ l : Fin L, awgnLikelihoodRatio a (r t) (tau t) l = S := rfl
  rw [hS_eq] at hpi_eq
  constructor
  · rw [hactive_eq, htotal_eq, aslPosteriorRatio_eq_sslPosteriorRatio, hpi_eq, hxi]
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    have hlam0 : 0 < lam := hlam.1
    have hden_xi_pos : 0 < (1 - lam) * Dt + lam * Et1 := by positivity
    have h1sub_xi : 1 - (lam * Et1) / ((1 - lam) * Dt + lam * Et1) =
        ((1 - lam) * Dt) / ((1 - lam) * Dt + lam * Et1) := by
      field_simp [hden_xi_pos.ne']; ring
    rw [h1sub_xi]
    have hden_l : (1 - lam) * P0 + lam * P0 * S * (Et1 / Dt) ≠ 0 := by positivity
    have hden_r : (1 - lam) * Dt / ((1 - lam) * Dt + lam * Et1) +
        lam * Et1 / ((1 - lam) * Dt + lam * Et1) * S ≠ 0 := by positivity
    rw [div_eq_div_iff hden_l hden_r]
    field_simp [hDt_pos.ne', hden_xi_pos.ne']
  · intro l
    have hsym : symbolW l =
        lam * P0 * ((1 / (L : ℝ)) * awgnLikelihoodRatio a (r t) (tau t) l) * (Et1 / Dt) := by
      have hsplit : symbolW l =
          (∑ s : Fin T → Option (Fin L),
            if s t = some l then aslDeviceJointWeight a r tau lam false s else 0) +
          (∑ s : Fin T → Option (Fin L),
            if s t = some l then aslDeviceJointWeight a r tau lam true s else 0) :=
        (Fintype.sum_bool _).trans (add_comm _ _)
      have hrew : ∀ (α : Bool) (s : Fin T → Option (Fin L)),
          (if s t = some l then aslDeviceJointWeight a r tau lam α s else 0) =
            aslFactorH lam α *
              (if s t = some l then ∏ t' : Fin T, aslSlotFactorWeight a (r t') (tau t') α (s t')
                else 0) := by
        intro α s; rw [aslDeviceJointWeight_def]; split_ifs <;> ring
      have hsum0 : (∑ s : Fin T → Option (Fin L),
          if s t = some l then ∏ t' : Fin T, aslSlotFactorWeight a (r t') (tau t') false (s t')
          else 0) = _ :=
        sum_prod_option_at (fun t' o ↦ aslSlotFactorWeight a (r t') (tau t') false o) t (some l)
      have hsum1 : (∑ s : Fin T → Option (Fin L),
          if s t = some l then ∏ t' : Fin T, aslSlotFactorWeight a (r t') (tau t') true (s t')
          else 0) = _ :=
        sum_prod_option_at (fun t' o ↦ aslSlotFactorWeight a (r t') (tau t') true o) t (some l)
      rw [hsplit]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [hsum0, hsum1]
      simp only [aslFactorH_false, aslSlotFactorWeight_false_some, zero_mul, mul_zero, zero_add,
        aslFactorH_true, aslSlotFactorWeight_true_some, hrem_true]
      have hgl : aslFactorG (r t) (a l) (tau t) =
          aslFactorG (r t) 0 (tau t) * awgnLikelihoodRatio a (r t) (tau t) l := by
        have hdiv : complexGaussianPdf (r t) (a l) (tau t) =
            complexGaussianPdf (r t) 0 (tau t) * awgnLikelihoodRatio a (r t) (tau t) l := by
          rw [← complexGaussianPdf_div_zero a (r t) (htau t) l,
            mul_div_cancel₀ _ (complexGaussianPdf_pos (r t) 0 (htau t)).ne']
        exact hdiv
      rw [hgl, hP0_split]; ring
    rw [hsym, hactive_eq]; dsimp [S, qSum]
    field_simp [hP0_pos.ne', hDt_pos.ne', hEt1_pos.ne', hL0, hlam.1.ne', hqSum.ne']

private lemma sum_pi_prod_fin {K : ℕ} {A B : Fin K → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (B k)] (f : ∀ k, A k → B k → ℝ) :
    (∑ a : ∀ k, A k, ∑ b : ∀ k, B k, ∏ k : Fin K, f k (a k) (b k)) =
      ∏ k : Fin K, ∑ x : A k, ∑ y : B k, f k x y := by
  simp_rw [← Fintype.prod_sum]
  exact (Fintype.prod_sum fun k (x : A k) ↦ ∑ y : B k, f k x y).symm

/-- Global multi-device marginalization theorem across `K` devices and `T` slots. -/
theorem aslGlobalMarginal_eq_deviceMarginal {K L T : ℕ} (a : Fin L → ℂ) (R : Fin K → Fin T → ℂ)
    (tau : Fin T → ℝ) (lam : Fin K → ℝ) (k0 : Fin K) (t : Fin T)
    (hL : 0 < L) (htau : ∀ t', 0 < tau t') (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1) :
    let globalTotal := ∑ alpha : Fin K → Bool, ∑ S : Fin K → Fin T → Option (Fin L),
      aslGlobalJointWeight a R tau lam alpha S
    let globalSlotActive := ∑ alpha : Fin K → Bool, ∑ S : Fin K → Fin T → Option (Fin L),
      if (S k0 t).isSome then aslGlobalJointWeight a R tau lam alpha S else 0
    globalSlotActive / globalTotal = aslPosteriorRatio a (R k0) tau (lam k0) t := by
  intro globalTotal globalSlotActive
  let Zk : Fin K → ℝ := fun k ↦
    ∑ α : Bool, ∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a (R k) tau (lam k) α s
  have hZk_pos : ∀ k, 0 < Zk k := by
    intro k
    have hfalse : 0 < ∑ s : Fin T → Option (Fin L),
        aslDeviceJointWeight a (R k) tau (lam k) false s := by
      simp_rw [aslDeviceJointWeight_def, ← Finset.mul_sum, ← Fintype.prod_sum, aslFactorH_false]
      refine mul_pos (sub_pos.mpr (hlam k).2) (Finset.prod_pos fun t' _ ↦ ?_)
      rw [sum_aslSlotFactorWeight_false]; exact complexGaussianPdf_pos (R k t') 0 (htau t')
    have htrue : 0 ≤ ∑ s : Fin T → Option (Fin L),
        aslDeviceJointWeight a (R k) tau (lam k) true s :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hlam k).1.le (Finset.prod_nonneg fun t' _ ↦
        match s t' with
        | none => by simp
        | some l => mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg L : (0 : ℝ) ≤ L))
            (complexGaussianPdf_pos (R k t') (a l) (htau t')).le)
    have hsplit : Zk k =
        (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a (R k) tau (lam k) false s) +
        (∑ s : Fin T → Option (Fin L), aslDeviceJointWeight a (R k) tau (lam k) true s) :=
      (Fintype.sum_bool _).trans (add_comm _ _)
    linarith
  have htotal_eq : globalTotal = ∏ k : Fin K, Zk k :=
    sum_pi_prod_fin fun k α s ↦ aslDeviceJointWeight a (R k) tau (lam k) α s
  let Ak0 : ℝ := ∑ α : Bool, ∑ s : Fin T → Option (Fin L),
    if (s t).isSome then aslDeviceJointWeight a (R k0) tau (lam k0) α s else 0
  let g : Fin K → Bool → (Fin T → Option (Fin L)) → ℝ := fun k α s ↦
    if k = k0 then
      (if (s t).isSome then aslDeviceJointWeight a (R k) tau (lam k) α s else 0)
    else aslDeviceJointWeight a (R k) tau (lam k) α s
  have hactive_prod : ∀ (alpha : Fin K → Bool) (S : Fin K → Fin T → Option (Fin L)),
      (if (S k0 t).isSome then aslGlobalJointWeight a R tau lam alpha S else 0) =
        ∏ k : Fin K, g k (alpha k) (S k) := by
    intro alpha S
    have hrest : ∏ k ∈ Finset.univ.erase k0, g k (alpha k) (S k) =
        ∏ k ∈ Finset.univ.erase k0, aslDeviceJointWeight a (R k) tau (lam k) (alpha k) (S k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [g, Finset.ne_of_mem_erase hk]
    rw [aslGlobalJointWeight_def, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ aslDeviceJointWeight a (R k) tau (lam k) (alpha k) (S k)) (Finset.mem_univ k0),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (alpha k) (S k)) (Finset.mem_univ k0),
      hrest]
    dsimp [g]; by_cases hst : (S k0 t).isSome <;> simp [hst]
  have hactive_eq : globalSlotActive = Ak0 * ∏ k ∈ Finset.univ.erase k0, Zk k := by
    dsimp [globalSlotActive]; simp_rw [hactive_prod]
    have hrest : ∏ k ∈ Finset.univ.erase k0, (∑ x : Bool, ∑ y : Fin T → Option (Fin L), g k x y) =
        ∏ k ∈ Finset.univ.erase k0, Zk k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [g, Zk, Finset.ne_of_mem_erase hk]
    rw [sum_pi_prod_fin g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0), hrest]
    have hk0 : (∑ x : Bool, ∑ y : Fin T → Option (Fin L), g k0 x y) = Ak0 := by simp [g, Ak0]
    rw [hk0]
  have hprod_erase : ∏ k ∈ Finset.univ.erase k0, Zk k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hZk_pos k).ne'
  rw [hactive_eq, htotal_eq, ← Finset.mul_prod_erase Finset.univ Zk (Finset.mem_univ k0),
    mul_div_mul_right _ _ hprod_erase]
  exact (aslPosteriorRatio_eq_exactMarginal a (R k0) tau t hL htau (hlam k0)).1

end

end Papers.arxiv_2011_07928
