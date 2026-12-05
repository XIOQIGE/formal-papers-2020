module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Sohet, Yezekael Hayel, Olivier
   Beaude, Alban Jeandin, "Hierarchical coupled driving-and-charging model of electric vehicles,
   stations and grid operators", arXiv:2012.06392 (v2), https://arxiv.org/abs/2012.06392, DOI:
   https://doi.org/10.1109/TSG.2021.3107896. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Find

/-!
# Abstract Iterative Bounding Algorithm for Bilevel Optimization

This module formalizes the abstract upper-middle iterative bounding algorithm for optimistic
bilevel problems, its finite-termination and optimality guarantees, and the simulated annealing
acceptance probability used for the relaxed subproblems.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

open Filter Topology

/-! ### Optimal Middle-Level Value Function -/

/-- The optimal middle-level value function `P ↦ sup_{α ∈ ASet} midObj α P`. -/
noncomputable def optMidVal (ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (P : ℝ) : ℝ :=
  sSup ((fun α ↦ midObj α P) '' ASet)

/-- Unfolding identity for `optMidVal`. -/
theorem optMidVal_def (ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) :
    optMidVal ASet midObj = fun P ↦ sSup ((fun α ↦ midObj α P) '' ASet) := by rfl

/-- Pointwise evaluation of `optMidVal`. -/
@[simp]
theorem optMidVal_apply (ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (P : ℝ) :
    optMidVal ASet midObj P = sSup ((fun α ↦ midObj α P) '' ASet) := by rfl

/-- Any maximizer of `midObj · P` on `ASet` attains `optMidVal ASet midObj P`. -/
theorem isMaxOn_eq_optMidVal {ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {P α : ℝ}
    (hα : α ∈ ASet) (hmax : IsMaxOn (fun a ↦ midObj a P) ASet α) :
    midObj α P = optMidVal ASet midObj P := by
  rw [optMidVal_apply]
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨α, hα, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hmax ha

/-- Pointwise upper bound by `optMidVal` when the image is bounded above. -/
theorem le_optMidVal {ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {P α : ℝ}
    (hbdd : BddAbove ((fun a ↦ midObj a P) '' ASet)) (hα : α ∈ ASet) :
    midObj α P ≤ optMidVal ASet midObj P := by
  rw [optMidVal_apply]
  exact le_csSup hbdd ⟨α, hα, rfl⟩

/-- Compactness and continuity yield boundedness above for the middle-level image. -/
theorem bddAbove_mid_of_isCompact {ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {P : ℝ}
    (hAcmp : IsCompact ASet) (hcont : ContinuousOn (fun α ↦ midObj α P) ASet) :
    BddAbove ((fun a ↦ midObj a P) '' ASet) :=
  (hAcmp.image_of_continuousOn hcont).bddAbove

/-- Existence of a middle-level maximizer attaining `optMidVal` on a nonempty compact set. -/
theorem exists_isMaxOn_mid {ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {P : ℝ}
    (hAne : ASet.Nonempty) (hAcmp : IsCompact ASet)
    (hcont : ContinuousOn (fun α ↦ midObj α P) ASet) :
    ∃ α ∈ ASet, IsMaxOn (fun a ↦ midObj a P) ASet α ∧ midObj α P = optMidVal ASet midObj P := by
  obtain ⟨α, hα, hmax⟩ := hAcmp.exists_isMaxOn hAne hcont
  exact ⟨α, hα, hmax, isMaxOn_eq_optMidVal hα hmax⟩

private theorem continuousOn_mid_slice {ASet PSet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {P : ℝ}
    (hP : P ∈ PSet) (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet)) :
    ContinuousOn (fun α ↦ midObj α P) ASet := by
  have hcomp : ContinuousOn ((fun q : ℝ × ℝ ↦ midObj q.1 q.2) ∘ fun α ↦ (α, P)) ASet :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ha ↦ ⟨ha, hP⟩)
  exact hcomp

/-- Continuity of the optimal middle-level value function on `PSet` when `ASet` is nonempty and
compact and `midObj` is jointly continuous on `ASet ×ˢ PSet`. -/
theorem continuousOn_optMidVal {ASet PSet : Set ℝ} {midObj : ℝ → ℝ → ℝ}
    (hAne : ASet.Nonempty) (hAcmp : IsCompact ASet)
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet)) :
    ContinuousOn (optMidVal ASet midObj) PSet := by
  classical
  rw [Metric.continuousOn_iff]
  intro P₀ hP₀ ε hε
  have hball : ∀ a ∈ ASet, ∃ r > 0, ∀ a' ∈ ASet, ∀ P ∈ PSet,
      dist a' a < r → dist P P₀ < r → dist (midObj a' P) (midObj a P₀) < ε / 2 := by
    intro a ha
    have hca := (Metric.continuousOn_iff.mp hcont) (a, P₀) ⟨ha, hP₀⟩ (ε / 2) (half_pos hε)
    obtain ⟨r, hr, hdist⟩ := hca
    refine ⟨r, hr, fun a' ha' P hP ha'a hPP₀ ↦ hdist (a', P) ⟨ha', hP⟩ ?_⟩
    rw [Prod.dist_eq]
    exact max_lt ha'a hPP₀
  choose r hr_pos hr_bound using hball
  have hcover : ASet ⊆ ⋃ a : ASet, Metric.ball (a : ℝ) (r a a.2) := by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hr_pos a ha)⟩
  obtain ⟨s, hs⟩ := hAcmp.elim_finite_subcover (fun a : ASet ↦ Metric.ball (a : ℝ) (r a a.2))
    (fun _ ↦ Metric.isOpen_ball) hcover
  have hsne : s.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    rcases Set.mem_iUnion₂.mp (hs ha₀) with ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  let δ : ℝ := s.inf' hsne (fun b ↦ r b b.2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hsne).mpr (fun b _ ↦ hr_pos b b.2)
  refine ⟨δ, hδ, fun P hP hPP₀ ↦ ?_⟩
  have hclose : ∀ a ∈ ASet, |midObj a P - midObj a P₀| < ε := by
    intro a ha
    rcases Set.mem_iUnion₂.mp (hs ha) with ⟨b, hb, hab⟩
    have hδb : δ ≤ r b b.2 := Finset.inf'_le (fun c : ASet ↦ r c c.2) hb
    have h1 : dist (midObj a P) (midObj b P₀) < ε / 2 :=
      hr_bound b b.2 a ha P hP (Metric.mem_ball.mp hab) (lt_of_lt_of_le hPP₀ hδb)
    have h2 : dist (midObj a P₀) (midObj b P₀) < ε / 2 :=
      hr_bound b b.2 a ha P₀ hP₀ (Metric.mem_ball.mp hab)
        (by simpa [dist_self] using hr_pos b b.2)
    have htri : dist (midObj a P) (midObj a P₀) < ε := by
      calc dist (midObj a P) (midObj a P₀)
          ≤ dist (midObj a P) (midObj b P₀) + dist (midObj b P₀) (midObj a P₀) :=
            dist_triangle _ _ _
        _ = dist (midObj a P) (midObj b P₀) + dist (midObj a P₀) (midObj b P₀) := by
            rw [dist_comm (midObj b P₀)]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    simpa [Real.dist_eq] using htri
  obtain ⟨a₁, ha₁, _, hmax₁⟩ :=
    exists_isMaxOn_mid hAne hAcmp (continuousOn_mid_slice hP hcont)
  obtain ⟨a₀, ha₀, _, hmax₀⟩ :=
    exists_isMaxOn_mid hAne hAcmp (continuousOn_mid_slice hP₀ hcont)
  have hbddP : BddAbove ((fun a ↦ midObj a P) '' ASet) :=
    bddAbove_mid_of_isCompact hAcmp (continuousOn_mid_slice hP hcont)
  have hbddP₀ : BddAbove ((fun a ↦ midObj a P₀) '' ASet) :=
    bddAbove_mid_of_isCompact hAcmp (continuousOn_mid_slice hP₀ hcont)
  have hup : optMidVal ASet midObj P - optMidVal ASet midObj P₀ < ε := by
    have h1 : midObj a₁ P - midObj a₁ P₀ < ε := (abs_lt.mp (hclose a₁ ha₁)).2
    have h2 : midObj a₁ P₀ ≤ optMidVal ASet midObj P₀ := le_optMidVal hbddP₀ ha₁
    linarith
  have hlo : optMidVal ASet midObj P₀ - optMidVal ASet midObj P < ε := by
    have h1 : midObj a₀ P₀ - midObj a₀ P < ε := by
      have := (abs_lt.mp (hclose a₀ ha₀)).1
      linarith
    have h2 : midObj a₀ P ≤ optMidVal ASet midObj P := le_optMidVal hbddP ha₀
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Relaxed and Exact Bilevel Optimality -/

/-- Feasibility for the `ε`-relaxed bilevel problem: `P ∈ PSet`, `α ∈ ASet`, and
`midObj α P ≥ optMidVal ASet midObj P - ε`. Setting `ε = 0` yields exact bilevel feasibility. -/
def IsBilevelEpsFeasible (PSet ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (ε : ℝ) (P α : ℝ) : Prop :=
  P ∈ PSet ∧ α ∈ ASet ∧ optMidVal ASet midObj P - ε ≤ midObj α P

/-- Unfolding characterization of `IsBilevelEpsFeasible`. -/
@[simp]
theorem isBilevelEpsFeasible_iff (PSet ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (ε P α : ℝ) :
    IsBilevelEpsFeasible PSet ASet midObj ε P α ↔
      P ∈ PSet ∧ α ∈ ASet ∧ optMidVal ASet midObj P - ε ≤ midObj α P := by rfl

/-- Increasing the relaxation tolerance preserves bilevel feasibility. -/
theorem isBilevelEpsFeasible_mono {PSet ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {ε₁ ε₂ P α : ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsBilevelEpsFeasible PSet ASet midObj ε₁ P α) :
    IsBilevelEpsFeasible PSet ASet midObj ε₂ P α := by
  rw [isBilevelEpsFeasible_iff] at h ⊢
  exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩

/-- Global optimality for the `ε`-relaxed optimistic bilevel problem. Setting `ε = 0` gives an
exact optimistic bilevel solution. -/
def IsBilevelEpsSol (PSet ASet : Set ℝ) (upObj midObj : ℝ → ℝ → ℝ) (ε : ℝ) (P α : ℝ) : Prop :=
  IsBilevelEpsFeasible PSet ASet midObj ε P α ∧
    ∀ P' α', IsBilevelEpsFeasible PSet ASet midObj ε P' α' → upObj P' α' ≤ upObj P α

/-- Unfolding characterization of `IsBilevelEpsSol`. -/
@[simp]
theorem isBilevelEpsSol_iff (PSet ASet : Set ℝ) (upObj midObj : ℝ → ℝ → ℝ) (ε P α : ℝ) :
    IsBilevelEpsSol PSet ASet upObj midObj ε P α ↔
      IsBilevelEpsFeasible PSet ASet midObj ε P α ∧
        ∀ P' α', IsBilevelEpsFeasible PSet ASet midObj ε P' α' → upObj P' α' ≤ upObj P α := by rfl

/-! ### Relaxed Subproblem of the Iterative Bounding Algorithm -/

/-- Feasible set of the relaxed upper-middle subproblem at iteration `k` with cuts `αBar l`
(`l < k`) and tolerance `εmid / 3`. -/
def mitsosRelaxedFeasible (PSet ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (εmid : ℝ)
    (αBar : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ PSet ∧ q.2 ∈ ASet ∧ ∀ l < k, midObj (αBar l) q.1 - εmid / 3 ≤ midObj q.2 q.1}

/-- Unfolding identity for `mitsosRelaxedFeasible`. -/
theorem mitsosRelaxedFeasible_def (PSet ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (εmid : ℝ)
    (αBar : ℕ → ℝ) (k : ℕ) :
    mitsosRelaxedFeasible PSet ASet midObj εmid αBar k =
      {q | q.1 ∈ PSet ∧ q.2 ∈ ASet ∧
        ∀ l < k, midObj (αBar l) q.1 - εmid / 3 ≤ midObj q.2 q.1} := by rfl

/-- Membership characterization for `mitsosRelaxedFeasible`. -/
@[simp]
theorem mem_mitsosRelaxedFeasible (PSet ASet : Set ℝ) (midObj : ℝ → ℝ → ℝ) (εmid : ℝ)
    (αBar : ℕ → ℝ) (k : ℕ) (q : ℝ × ℝ) :
    q ∈ mitsosRelaxedFeasible PSet ASet midObj εmid αBar k ↔
      q.1 ∈ PSet ∧ q.2 ∈ ASet ∧
        ∀ l < k, midObj (αBar l) q.1 - εmid / 3 ≤ midObj q.2 q.1 := by rfl

/-- Every `(εmid / 3)`-feasible bilevel point lies in the relaxed subproblem feasible set,
provided all cuts lie in `ASet` and `midObj · P` is bounded above on `ASet`. -/
theorem bilevelEpsFeasible_subset_mitsosRelaxedFeasible {PSet ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ}
    {εmid P α : ℝ} {αBar : ℕ → ℝ} {k : ℕ}
    (hαBar : ∀ l < k, αBar l ∈ ASet)
    (hBdd : BddAbove ((fun a ↦ midObj a P) '' ASet))
    (hfeas : IsBilevelEpsFeasible PSet ASet midObj (εmid / 3) P α) :
    (P, α) ∈ mitsosRelaxedFeasible PSet ASet midObj εmid αBar k := by
  rw [isBilevelEpsFeasible_iff] at hfeas
  rw [mem_mitsosRelaxedFeasible]
  refine ⟨hfeas.1, hfeas.2.1, fun l hl ↦ ?_⟩
  have hle : midObj (αBar l) P ≤ optMidVal ASet midObj P := le_optMidVal hBdd (hαBar l hl)
  linarith [hfeas.2.2]

/-- The relaxed subproblem feasible set is nonempty when `PSet` and `ASet` are nonempty, `ASet`
is compact, `0 ≤ εmid`, cuts lie in `ASet`, and `midObj · P` is continuous on `ASet`. -/
theorem mitsosRelaxedFeasible_nonempty {PSet ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ}
    {εmid : ℝ} {αBar : ℕ → ℝ} {k : ℕ}
    (hPne : PSet.Nonempty) (hAne : ASet.Nonempty) (hAcmp : IsCompact ASet)
    (hε : 0 ≤ εmid) (hαBar : ∀ l < k, αBar l ∈ ASet)
    (hcont : ∀ P ∈ PSet, ContinuousOn (fun α ↦ midObj α P) ASet) :
    (mitsosRelaxedFeasible PSet ASet midObj εmid αBar k).Nonempty := by
  obtain ⟨P, hP⟩ := hPne
  obtain ⟨α, hα, hmax, _⟩ := exists_isMaxOn_mid hAne hAcmp (hcont P hP)
  refine ⟨(P, α), ?_⟩
  rw [mem_mitsosRelaxedFeasible]
  refine ⟨hP, hα, fun l hl ↦ ?_⟩
  have hle : midObj (αBar l) P ≤ midObj α P := hmax (hαBar l hl)
  linarith

/-- The relaxed subproblem feasible set is compact when `PSet` and `ASet` are compact, cuts lie
in `ASet`, and `midObj` is jointly continuous on `ASet ×ˢ PSet`. -/
theorem mitsosRelaxedFeasible_isCompact {PSet ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ}
    {εmid : ℝ} {αBar : ℕ → ℝ} {k : ℕ}
    (hPcmp : IsCompact PSet) (hAcmp : IsCompact ASet)
    (hαBar : ∀ l < k, αBar l ∈ ASet)
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet)) :
    IsCompact (mitsosRelaxedFeasible PSet ASet midObj εmid αBar k) := by
  have hprod : IsCompact (PSet ×ˢ ASet) := hPcmp.prod hAcmp
  have hsub : mitsosRelaxedFeasible PSet ASet midObj εmid αBar k ⊆ PSet ×ˢ ASet := by
    intro q hq
    rw [mem_mitsosRelaxedFeasible] at hq
    exact ⟨hq.1, hq.2.1⟩
  have heq : mitsosRelaxedFeasible PSet ASet midObj εmid αBar k =
      (PSet ×ˢ ASet) ∩ ⋂ l ∈ Finset.range k,
        {q : ℝ × ℝ | (q ∈ PSet ×ˢ ASet) ∧
          midObj (αBar l) q.1 - εmid / 3 ≤ midObj q.2 q.1} := by
    ext q
    simp only [mem_mitsosRelaxedFeasible, Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter,
      Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hP, hA, hcut⟩
      exact ⟨⟨hP, hA⟩, fun l hl ↦ ⟨⟨hP, hA⟩, hcut l hl⟩⟩
    · rintro ⟨⟨hP, hA⟩, hcut⟩
      exact ⟨hP, hA, fun l hl ↦ (hcut l hl).2⟩
  refine hprod.of_isClosed_subset ?_ hsub
  rw [heq]
  refine hprod.isClosed.inter ?_
  refine isClosed_biInter (fun l hl ↦ ?_)
  have hl' : l < k := Finset.mem_range.mp hl
  have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.2 q.1) (PSet ×ˢ ASet) :=
    hcont.comp continuous_swap.continuousOn (fun q hq ↦ ⟨hq.2, hq.1⟩)
  have h2' : ContinuousOn (fun q : ℝ × ℝ ↦ midObj (αBar l) q.1) (PSet ×ˢ ASet) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_fst) (fun _ hq ↦ ⟨hαBar l hl', hq.1⟩)
  have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ midObj (αBar l) q.1 - εmid / 3) (PSet ×ˢ ASet) :=
    h2'.sub continuousOn_const
  have hdiff : ContinuousOn (fun q : ℝ × ℝ ↦
      midObj q.2 q.1 - (midObj (αBar l) q.1 - εmid / 3)) (PSet ×ˢ ASet) := h1.sub h2
  have hset : {q : ℝ × ℝ | q ∈ PSet ×ˢ ASet ∧
      midObj (αBar l) q.1 - εmid / 3 ≤ midObj q.2 q.1} =
      (PSet ×ˢ ASet) ∩ (fun q : ℝ × ℝ ↦
        midObj q.2 q.1 - (midObj (αBar l) q.1 - εmid / 3)) ⁻¹' Set.Ici 0 := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, sub_nonneg]
  rw [hset]
  exact hdiff.preimage_isClosed_of_isClosed hprod.isClosed isClosed_Ici

/-- Existence of a global maximizer of `upObj` over the relaxed subproblem feasible set. -/
theorem exists_mitsosRelaxedSol {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ}
    {εmid : ℝ} {αBar : ℕ → ℝ} {k : ℕ}
    (hPne : PSet.Nonempty) (hAne : ASet.Nonempty)
    (hPcmp : IsCompact PSet) (hAcmp : IsCompact ASet)
    (hε : 0 ≤ εmid) (hαBar : ∀ l < k, αBar l ∈ ASet)
    (hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet))
    (hcontUp : ContinuousOn (fun q : ℝ × ℝ ↦ upObj q.1 q.2) (PSet ×ˢ ASet)) :
    ∃ q ∈ mitsosRelaxedFeasible PSet ASet midObj εmid αBar k,
      IsMaxOn (fun q ↦ upObj q.1 q.2)
        (mitsosRelaxedFeasible PSet ASet midObj εmid αBar k) q := by
  have hcmp := mitsosRelaxedFeasible_isCompact (εmid := εmid) hPcmp hAcmp hαBar hcontMid
  have hne := mitsosRelaxedFeasible_nonempty hPne hAne hAcmp hε hαBar
    (fun P hP ↦ continuousOn_mid_slice hP hcontMid)
  have hsub : mitsosRelaxedFeasible PSet ASet midObj εmid αBar k ⊆ PSet ×ˢ ASet := by
    intro q hq
    rw [mem_mitsosRelaxedFeasible] at hq
    exact ⟨hq.1, hq.2.1⟩
  exact hcmp.exists_isMaxOn hne (hcontUp.mono hsub)

/-! ### Execution Trace, Existence, Termination, and Optimality -/

/-- A valid execution trace of the iterative bounding algorithm for bilevel optimization. -/
structure MitsosRun (PSet ASet : Set ℝ) (upObj midObj : ℝ → ℝ → ℝ) (εmid : ℝ) where
  /-- Sequence of upper-level iterates. -/
  P : ℕ → ℝ
  /-- Sequence of middle-level iterates. -/
  α : ℕ → ℝ
  /-- Sequence of optimal middle-level responses defining the cuts. -/
  αBar : ℕ → ℝ
  /-- Every upper-level iterate belongs to `PSet`. -/
  mem_P : ∀ k, P k ∈ PSet
  /-- Every middle-level iterate belongs to `ASet`. -/
  mem_α : ∀ k, α k ∈ ASet
  /-- Each cut `αBar k` maximizes `midObj · (P k)` over `ASet`. -/
  αBar_isMax : ∀ k, IsMaxOn (fun a ↦ midObj a (P k)) ASet (αBar k) ∧ αBar k ∈ ASet
  /-- For `k ≥ 1`, iterate `(P k, α k)` satisfies all previous cuts up to `εmid / 3`. -/
  step_feasible : ∀ k, 1 ≤ k →
    ∀ l < k, midObj (αBar l) (P k) - εmid / 3 ≤ midObj (α k) (P k)
  /-- For `k ≥ 1`, iterate `(P k, α k)` maximizes `upObj` on the relaxed feasible set. -/
  step_optimal : ∀ k, 1 ≤ k →
    ∀ q ∈ mitsosRelaxedFeasible PSet ASet midObj εmid αBar k,
      upObj q.1 q.2 ≤ upObj (P k) (α k)

/-- The stopping criterion at iteration `K` of a `MitsosRun`: the iterate `(P K, α K)` achieves
middle-level value within `εmid` of the optimal middle-level response `αBar K`. -/
def MitsosStopsAt {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    (run : MitsosRun PSet ASet upObj midObj εmid) (K : ℕ) : Prop :=
  midObj (run.αBar K) (run.P K) - εmid ≤ midObj (run.α K) (run.P K)

/-- Unfolding characterization of `MitsosStopsAt`. -/
@[simp]
theorem mitsosStopsAt_iff {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    (run : MitsosRun PSet ASet upObj midObj εmid) (K : ℕ) :
    MitsosStopsAt run K ↔ midObj (run.αBar K) (run.P K) - εmid ≤ midObj (run.α K) (run.P K) := by
  rfl

/-- At every iteration, the cut response `αBar k` attains `optMidVal ASet midObj (P k)`. -/
theorem MitsosRun.αBar_eq_optMidVal {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    (run : MitsosRun PSet ASet upObj midObj εmid) (k : ℕ) :
    midObj (run.αBar k) (run.P k) = optMidVal ASet midObj (run.P k) :=
  isMaxOn_eq_optMidVal (run.αBar_isMax k).2 (run.αBar_isMax k).1

private theorem mitsosRelaxedFeasible_congr {PSet ASet : Set ℝ} {midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    {αBar₁ αBar₂ : ℕ → ℝ} {k : ℕ} (h : ∀ l < k, αBar₁ l = αBar₂ l) :
    mitsosRelaxedFeasible PSet ASet midObj εmid αBar₁ k =
      mitsosRelaxedFeasible PSet ASet midObj εmid αBar₂ k := by
  ext q
  simp only [mem_mitsosRelaxedFeasible]
  constructor
  · rintro ⟨hP, hA, hcut⟩
    exact ⟨hP, hA, fun l hl ↦ by rw [← h l hl]; exact hcut l hl⟩
  · rintro ⟨hP, hA, hcut⟩
    exact ⟨hP, hA, fun l hl ↦ by rw [h l hl]; exact hcut l hl⟩

private structure MitsosPrefix (PSet ASet : Set ℝ) (upObj midObj : ℝ → ℝ → ℝ) (εmid : ℝ)
    (P₀ α₀ : ℝ) (n : ℕ) where
  seq : ℕ → ℝ × ℝ × ℝ
  mem_P : ∀ k < n, (seq k).1 ∈ PSet
  mem_α : ∀ k < n, (seq k).2.1 ∈ ASet
  αBar_isMax : ∀ k < n,
    IsMaxOn (fun a ↦ midObj a (seq k).1) ASet (seq k).2.2 ∧ (seq k).2.2 ∈ ASet
  step_feasible : ∀ k < n, 1 ≤ k →
    ∀ l < k, midObj (seq l).2.2 (seq k).1 - εmid / 3 ≤ midObj (seq k).2.1 (seq k).1
  step_optimal : ∀ k < n, 1 ≤ k →
    ∀ q ∈ mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ (seq l).2.2) k,
      upObj q.1 q.2 ≤ upObj (seq k).1 (seq k).2.1
  init_eq : 0 < n → (seq 0).1 = P₀ ∧ (seq 0).2.1 = α₀

/-- Existence of a valid execution trace starting from any initial point `(P₀, α₀) ∈ PSet × ASet`
under compactness and continuity assumptions. -/
theorem exists_mitsosRun {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid P₀ α₀ : ℝ}
    (hPcmp : IsCompact PSet) (hAcmp : IsCompact ASet) (hAne : ASet.Nonempty)
    (hP₀ : P₀ ∈ PSet) (hα₀ : α₀ ∈ ASet) (hε : 0 ≤ εmid)
    (hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet))
    (hcontUp : ContinuousOn (fun q : ℝ × ℝ ↦ upObj q.1 q.2) (PSet ×ˢ ASet)) :
    ∃ run : MitsosRun PSet ASet upObj midObj εmid, run.P 0 = P₀ ∧ run.α 0 = α₀ := by
  classical
  have hstep : ∀ n (pref : MitsosPrefix PSet ASet upObj midObj εmid P₀ α₀ n),
      ∃ pref' : MitsosPrefix PSet ASet upObj midObj εmid P₀ α₀ (n + 1),
        ∀ k < n, pref'.seq k = pref.seq k := by
    intro n pref
    by_cases hn : n = 0
    · subst hn
      obtain ⟨aBar₀, haBar₀, hmax₀, _⟩ :=
        exists_isMaxOn_mid hAne hAcmp (continuousOn_mid_slice hP₀ hcontMid)
      refine ⟨{
        seq := fun _ ↦ (P₀, α₀, aBar₀)
        mem_P := fun _ _ ↦ hP₀
        mem_α := fun _ _ ↦ hα₀
        αBar_isMax := fun _ _ ↦ ⟨hmax₀, haBar₀⟩
        step_feasible := fun _ hk h1 ↦ by omega
        step_optimal := fun _ hk h1 ↦ by omega
        init_eq := fun _ ↦ ⟨rfl, rfl⟩
      }, fun _ hk ↦ by omega⟩
    · let αBarFn : ℕ → ℝ := fun l ↦ (pref.seq l).2.2
      have hαBarMem : ∀ l < n, αBarFn l ∈ ASet := fun l hl ↦ (pref.αBar_isMax l hl).2
      obtain ⟨q, hqmem, hqmax⟩ := exists_mitsosRelaxedSol ⟨P₀, hP₀⟩ hAne hPcmp hAcmp
        hε hαBarMem hcontMid hcontUp
      rw [mem_mitsosRelaxedFeasible] at hqmem
      obtain ⟨aBar, haBar, hmax, _⟩ :=
        exists_isMaxOn_mid hAne hAcmp (continuousOn_mid_slice hqmem.1 hcontMid)
      let seq' : ℕ → ℝ × ℝ × ℝ := fun k ↦ if k = n then (q.1, q.2, aBar) else pref.seq k
      have hagree : ∀ k < n, seq' k = pref.seq k :=
        fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hk)
      refine ⟨{
        seq := seq'
        mem_P := fun k hk ↦ by
          by_cases hkn : k = n
          · subst k; simpa [seq'] using hqmem.1
          · have hlt : k < n := by omega
            rw [hagree k hlt]; exact pref.mem_P k hlt
        mem_α := fun k hk ↦ by
          by_cases hkn : k = n
          · subst k; simpa [seq'] using hqmem.2.1
          · have hlt : k < n := by omega
            rw [hagree k hlt]; exact pref.mem_α k hlt
        αBar_isMax := fun k hk ↦ by
          by_cases hkn : k = n
          · subst k; simpa [seq'] using ⟨hmax, haBar⟩
          · have hlt : k < n := by omega
            rw [hagree k hlt]; exact pref.αBar_isMax k hlt
        step_feasible := fun k hk hk1 l hlk ↦ by
          by_cases hkn : k = n
          · subst k
            have hl_eq : (seq' l).2.2 = αBarFn l := congrArg (fun t ↦ t.2.2) (hagree l hlk)
            simpa [seq', hl_eq] using hqmem.2.2 l hlk
          · have hlt : k < n := by omega
            rw [hagree k hlt, hagree l (lt_trans hlk hlt)]
            exact pref.step_feasible k hlt hk1 l hlk
        step_optimal := fun k hk hk1 q' hq' ↦ by
          by_cases hkn : k = n
          · subst k
            have hcongr : mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ (seq' l).2.2) n =
                mitsosRelaxedFeasible PSet ASet midObj εmid αBarFn n :=
              mitsosRelaxedFeasible_congr (fun l hl ↦ congrArg (fun t ↦ t.2.2) (hagree l hl))
            rw [hcongr] at hq'
            simpa [seq'] using hqmax hq'
          · have hlt : k < n := by omega
            have hcongr : mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ (seq' l).2.2) k =
                mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ (pref.seq l).2.2) k :=
              mitsosRelaxedFeasible_congr (fun l hl ↦
                congrArg (fun t ↦ t.2.2) (hagree l (lt_trans hl hlt)))
            rw [hcongr] at hq'
            rw [hagree k hlt]
            exact pref.step_optimal k hlt hk1 q' hq'
        init_eq := fun _ ↦ by
          have h0 : 0 < n := by omega
          rw [hagree 0 h0]
          exact pref.init_eq h0
      }, hagree⟩
  let emptyPref : MitsosPrefix PSet ASet upObj midObj εmid P₀ α₀ 0 := {
    seq := fun _ ↦ (P₀, α₀, α₀)
    mem_P := fun _ hk ↦ by omega
    mem_α := fun _ hk ↦ by omega
    αBar_isMax := fun _ hk ↦ by omega
    step_feasible := fun _ hk _ ↦ by omega
    step_optimal := fun _ hk _ ↦ by omega
    init_eq := fun h0 ↦ by omega
  }
  let build : (n : ℕ) → MitsosPrefix PSet ASet upObj midObj εmid P₀ α₀ n :=
    Nat.rec emptyPref (fun n prev ↦ Classical.choose (hstep n prev))
  have hbuild_agree : ∀ n k, k < n → (build (n + 1)).seq k = (build n).seq k :=
    fun n ↦ Classical.choose_spec (hstep n (build n))
  have hbuild_stable : ∀ m n k, k < n → n ≤ m → (build m).seq k = (build n).seq k := by
    intro m n k hkn hnm
    induction hnm with
    | refl => rfl
    | @step m' hnm' ih =>
      rw [hbuild_agree m' k (lt_of_lt_of_le hkn hnm'), ih]
  let S : ℕ → ℝ × ℝ × ℝ := fun k ↦ (build (k + 1)).seq k
  have hS_eq : ∀ n k, k < n → (build n).seq k = S k :=
    fun n k hkn ↦ hbuild_stable n (k + 1) k (Nat.lt_succ_self k) hkn
  refine ⟨{
    P := fun k ↦ (S k).1
    α := fun k ↦ (S k).2.1
    αBar := fun k ↦ (S k).2.2
    mem_P := fun k ↦ (build (k + 1)).mem_P k (Nat.lt_succ_self k)
    mem_α := fun k ↦ (build (k + 1)).mem_α k (Nat.lt_succ_self k)
    αBar_isMax := fun k ↦ (build (k + 1)).αBar_isMax k (Nat.lt_succ_self k)
    step_feasible := fun k hk1 l hlk ↦ by
      have h := (build (k + 1)).step_feasible k (Nat.lt_succ_self k) hk1 l hlk
      rw [hS_eq (k + 1) l (Nat.lt_succ_of_lt hlk)] at h
      exact h
    step_optimal := fun k hk1 q hq ↦ by
      have hcongr : mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ (S l).2.2) k =
          mitsosRelaxedFeasible PSet ASet midObj εmid (fun l ↦ ((build (k + 1)).seq l).2.2) k :=
        mitsosRelaxedFeasible_congr (fun l hl ↦
          (congrArg (fun t ↦ t.2.2) (hS_eq (k + 1) l (Nat.lt_succ_of_lt hl))).symm)
      rw [hcongr] at hq
      exact (build (k + 1)).step_optimal k (Nat.lt_succ_self k) hk1 q hq
  }, ?_⟩
  exact (build 1).init_eq Nat.zero_lt_one

/-- Finite termination of the iterative bounding algorithm: for any positive tolerance `εmid`
and jointly continuous `midObj` on compact `ASet ×ˢ PSet`, every execution trace reaches the
stopping criterion at some positive iteration `K ≥ 1`. -/
theorem mitsos_finite_termination {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    (hPcmp : IsCompact PSet) (hAcmp : IsCompact ASet) (hAne : ASet.Nonempty)
    (hε : 0 < εmid)
    (hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet))
    (run : MitsosRun PSet ASet upObj midObj εmid) :
    ∃ K : ℕ, 1 ≤ K ∧ MitsosStopsAt run K := by
  have hcontOpt : ContinuousOn (optMidVal ASet midObj) PSet :=
    continuousOn_optMidVal hAne hAcmp hcontMid
  have hucMid : UniformContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet) :=
    (hAcmp.prod hPcmp).uniformContinuousOn_of_continuous hcontMid
  have hucOpt : UniformContinuousOn (optMidVal ASet midObj) PSet :=
    hPcmp.uniformContinuousOn_of_continuous hcontOpt
  have hε3 : 0 < εmid / 3 := by linarith
  obtain ⟨δ₁, hδ₁, hMid_uc⟩ := Metric.uniformContinuousOn_iff.mp hucMid (εmid / 3) hε3
  obtain ⟨δ₂, hδ₂, hOpt_uc⟩ := Metric.uniformContinuousOn_iff.mp hucOpt (εmid / 3) hε3
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨Plim, _, u, hu_mono, hu_tend⟩ := hPcmp.tendsto_subseq run.mem_P
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (δ / 2) (half_pos hδ)
  let k : ℕ := u N
  let K : ℕ := u (N + 1)
  have hkK : k < K := hu_mono (Nat.lt_succ_self N)
  have hK1 : 1 ≤ K := by omega
  have hdistP : dist (run.P k) (run.P K) < δ := by
    have h1 : dist (run.P k) Plim < δ / 2 := hN N le_rfl
    have h2 : dist (run.P K) Plim < δ / 2 := hN (N + 1) (Nat.le_succ N)
    calc dist (run.P k) (run.P K)
        ≤ dist (run.P k) Plim + dist Plim (run.P K) := dist_triangle _ _ _
      _ = dist (run.P k) Plim + dist (run.P K) Plim := by rw [dist_comm Plim]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  have hdistProd : dist (run.αBar k, run.P k) (run.αBar k, run.P K) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_lt_of_le hdistP (min_le_left _ _)
  have hmid_diff :
      dist (midObj (run.αBar k) (run.P k)) (midObj (run.αBar k) (run.P K)) < εmid / 3 :=
    hMid_uc (run.αBar k, run.P k) ⟨(run.αBar_isMax k).2, run.mem_P k⟩
      (run.αBar k, run.P K) ⟨(run.αBar_isMax k).2, run.mem_P K⟩ hdistProd
  have hopt_diff : dist (optMidVal ASet midObj (run.P k)) (optMidVal ASet midObj (run.P K)) <
      εmid / 3 :=
    hOpt_uc (run.P k) (run.mem_P k) (run.P K) (run.mem_P K)
      (lt_of_lt_of_le hdistP (min_le_right _ _))
  have hmid_lb : midObj (run.αBar k) (run.P k) - εmid / 3 ≤ midObj (run.αBar k) (run.P K) := by
    rw [Real.dist_eq] at hmid_diff
    linarith [(abs_lt.mp hmid_diff).2]
  have hopt_lb : optMidVal ASet midObj (run.P K) - εmid / 3 ≤ optMidVal ASet midObj (run.P k) := by
    rw [Real.dist_eq] at hopt_diff
    linarith [(abs_lt.mp hopt_diff).1]
  have hcut : midObj (run.αBar k) (run.P K) - εmid / 3 ≤ midObj (run.α K) (run.P K) :=
    run.step_feasible K hK1 k hkK
  have hEqk : midObj (run.αBar k) (run.P k) = optMidVal ASet midObj (run.P k) :=
    run.αBar_eq_optMidVal k
  have hEqK : midObj (run.αBar K) (run.P K) = optMidVal ASet midObj (run.P K) :=
    run.αBar_eq_optMidVal K
  refine ⟨K, hK1, ?_⟩
  rw [mitsosStopsAt_iff]
  linarith

/-- Existence of a unique earliest stopping iteration for every execution trace. -/
theorem mitsos_exists_first_stop {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ} {εmid : ℝ}
    (hPcmp : IsCompact PSet) (hAcmp : IsCompact ASet) (hAne : ASet.Nonempty)
    (hε : 0 < εmid)
    (hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ midObj q.1 q.2) (ASet ×ˢ PSet))
    (run : MitsosRun PSet ASet upObj midObj εmid) :
    ∃ K : ℕ, MitsosStopsAt run K ∧ ∀ j < K, ¬ MitsosStopsAt run j := by
  classical
  have hex : ∃ K, MitsosStopsAt run K := by
    obtain ⟨K, _, hK⟩ := mitsos_finite_termination hPcmp hAcmp hAne hε hcontMid run
    exact ⟨K, hK⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩

/-- Feasibility and dominance guarantees at any positive stopping iteration `K ≥ 1`:
(1) `(P K, α K)` is `εmid`-feasible for the relaxed bilevel problem;
(2) `(P K, α K)` dominates every `(εmid / 3)`-feasible point in upper-level objective;
(3) `(P K, α K)` dominates every exact bilevel-feasible point in upper-level objective. -/
theorem mitsos_output_feasible_and_dominates {PSet ASet : Set ℝ} {upObj midObj : ℝ → ℝ → ℝ}
    {εmid : ℝ} {run : MitsosRun PSet ASet upObj midObj εmid} {K : ℕ}
    (hstop : MitsosStopsAt run K) (hK : 1 ≤ K) (hε : 0 ≤ εmid)
    (hBdd : ∀ P' ∈ PSet, BddAbove ((fun a ↦ midObj a P') '' ASet)) :
    IsBilevelEpsFeasible PSet ASet midObj εmid (run.P K) (run.α K) ∧
      (∀ P' α', IsBilevelEpsFeasible PSet ASet midObj (εmid / 3) P' α' →
        upObj P' α' ≤ upObj (run.P K) (run.α K)) ∧
      (∀ P' α', IsBilevelEpsFeasible PSet ASet midObj 0 P' α' →
        upObj P' α' ≤ upObj (run.P K) (run.α K)) := by
  have hfeasK : IsBilevelEpsFeasible PSet ASet midObj εmid (run.P K) (run.α K) := by
    rw [isBilevelEpsFeasible_iff]
    rw [mitsosStopsAt_iff, run.αBar_eq_optMidVal K] at hstop
    exact ⟨run.mem_P K, run.mem_α K, hstop⟩
  have hdom3 : ∀ P' α', IsBilevelEpsFeasible PSet ASet midObj (εmid / 3) P' α' →
      upObj P' α' ≤ upObj (run.P K) (run.α K) := by
    intro P' α' hfeas'
    have hmem : (P', α') ∈ mitsosRelaxedFeasible PSet ASet midObj εmid run.αBar K :=
      bilevelEpsFeasible_subset_mitsosRelaxedFeasible
        (fun l _ ↦ (run.αBar_isMax l).2) (hBdd P' hfeas'.1) hfeas'
    exact run.step_optimal K hK (P', α') hmem
  have hdom0 : ∀ P' α', IsBilevelEpsFeasible PSet ASet midObj 0 P' α' →
      upObj P' α' ≤ upObj (run.P K) (run.α K) := fun P' α' hfeas' ↦
    hdom3 P' α' (isBilevelEpsFeasible_mono (by linarith) hfeas')
  exact ⟨hfeasK, hdom3, hdom0⟩

/-- Abstract counterexample for `K = 0`: when an initial point `(P₀, α₀)` already meets the
stopping criterion `MitsosStopsAt run 0`, the loop exits immediately without maximizing `upObj`,
so `(run.P 0, run.α 0)` need not be an `εmid`-optimal bilevel solution `IsBilevelEpsSol`. -/
theorem mitsos_zero_stop_not_isBilevelEpsSol :
    ∃ run : MitsosRun (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
        (fun P _ ↦ P) (fun _ _ ↦ (0 : ℝ)) 1,
      run.P 0 = 0 ∧ run.α 0 = 4 ∧ MitsosStopsAt run 0 ∧
        ¬ IsBilevelEpsSol (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
          (fun P _ ↦ P) (fun _ _ ↦ (0 : ℝ)) 1 (run.P 0) (run.α 0) := by
  have hP₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hP₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hα₀ : (4 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  obtain ⟨run, hP0, hα0⟩ := exists_mitsosRun (PSet := Set.Icc (0 : ℝ) 1)
    (ASet := Set.Icc (0 : ℝ) 4) (upObj := fun P _ ↦ P) (midObj := fun _ _ ↦ (0 : ℝ))
    (εmid := 1) isCompact_Icc isCompact_Icc ⟨4, hα₀⟩
    hP₀ hα₀ zero_le_one continuousOn_const continuous_fst.continuousOn
  have hmax : ∀ _ : ℝ, IsMaxOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc (0 : ℝ) 4) 4 :=
    fun _ _ _ ↦ le_rfl
  refine ⟨run, hP0, hα0, ?_, ?_⟩
  · rw [mitsosStopsAt_iff]
    linarith
  · intro hsol
    rw [isBilevelEpsSol_iff, hP0] at hsol
    have hfeas : IsBilevelEpsFeasible (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
        (fun _ _ ↦ (0 : ℝ)) 1 1 4 := by
      rw [isBilevelEpsFeasible_iff, ← isMaxOn_eq_optMidVal hα₀ (hmax 1)]
      exact ⟨hP₁, hα₀, by linarith⟩
    have hle := hsol.2 1 4 hfeas
    change (1 : ℝ) ≤ 0 at hle
    linarith

/-- Abstract counterexample for `K ≥ 1`: because Step (i) enforces `εmid / 3` cuts while
`IsBilevelEpsFeasible` allows `εmid`, an execution trace not stopping at `K = 0` terminates at
some `K ≥ 1` whose output fails to satisfy `IsBilevelEpsSol ... εmid`. -/
theorem mitsos_pos_stop_not_isBilevelEpsSol :
    ∃ run : MitsosRun (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
        (fun _ α ↦ α) (fun α _ ↦ -α) 3,
      ¬ MitsosStopsAt run 0 ∧
      ∃ K : ℕ, 1 ≤ K ∧ MitsosStopsAt run K ∧
        ¬ IsBilevelEpsSol (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
          (fun _ α ↦ α) (fun α _ ↦ -α) 3 (run.P K) (run.α K) := by
  have hP₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  have h3 : (3 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  have hα₀ : (4 : ℝ) ∈ Set.Icc (0 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have hAne : (Set.Icc (0 : ℝ) 4).Nonempty := ⟨0, h0⟩
  have hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ -q.1) (Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 1) :=
    continuous_fst.neg.continuousOn
  have hcontUp : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 4) :=
    continuous_snd.continuousOn
  obtain ⟨run, hP0, hα0⟩ := exists_mitsosRun (PSet := Set.Icc (0 : ℝ) 1)
    (ASet := Set.Icc (0 : ℝ) 4) (upObj := fun _ α ↦ α) (midObj := fun α _ ↦ -α)
    (εmid := 3) isCompact_Icc isCompact_Icc hAne hP₀ hα₀ (by norm_num) hcontMid hcontUp
  have hmax0 : ∀ _ : ℝ, IsMaxOn (fun a : ℝ ↦ -a) (Set.Icc (0 : ℝ) 4) 0 := by
    intro _ a ha
    change -a ≤ -0
    linarith [ha.1]
  have hstop0 : ¬ MitsosStopsAt run 0 := by
    rw [mitsosStopsAt_iff, run.αBar_eq_optMidVal 0, hP0, hα0,
      ← isMaxOn_eq_optMidVal h0 (hmax0 0)]
    linarith
  obtain ⟨K, hK1, hstopK⟩ := mitsos_finite_termination isCompact_Icc isCompact_Icc hAne
    (by norm_num) hcontMid run
  refine ⟨run, hstop0, K, hK1, hstopK, ?_⟩
  intro hsol
  rw [isBilevelEpsSol_iff] at hsol
  have hcut := run.step_feasible K hK1 0 (by omega)
  have hαBar0 : -(run.αBar 0) = 0 := by
    have h1 := run.αBar_eq_optMidVal 0
    rw [← isMaxOn_eq_optMidVal h0 (hmax0 (run.P 0))] at h1
    change -(run.αBar 0) = -0 at h1
    linarith
  have hfeas3 : IsBilevelEpsFeasible (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 4)
      (fun α _ ↦ -α) 3 0 3 := by
    rw [isBilevelEpsFeasible_iff, ← isMaxOn_eq_optMidVal h0 (hmax0 0)]
    exact ⟨hP₀, h3, by linarith⟩
  have hle := hsol.2 0 3 hfeas3
  change (3 : ℝ) ≤ run.α K at hle
  change -(run.αBar 0) - 3 / 3 ≤ -(run.α K) at hcut
  linarith

/-! ### Simulated Annealing Acceptance Probability -/

/-- Geometric cooling schedule `K(n) = (99 / 100)^n` for simulated annealing. -/
noncomputable def saCooling (n : ℕ) : ℝ := (99 / 100 : ℝ) ^ n

/-- Unfolding identity for `saCooling`. -/
theorem saCooling_def : saCooling = fun n ↦ (99 / 100 : ℝ) ^ n := by rfl

/-- Pointwise evaluation of `saCooling`. -/
@[simp]
theorem saCooling_apply (n : ℕ) : saCooling n = (99 / 100 : ℝ) ^ n := by rfl

/-- Simulated annealing acceptance probability for moving from last accepted value `upLast`
to candidate value `upVal` at iteration `n`. -/
noncomputable def saAcceptProb (upVal upLast : ℝ) (n : ℕ) : ℝ :=
  min 1 (Real.exp ((upVal - upLast) / (|upLast| * saCooling n)))

/-- Unfolding identity for `saAcceptProb`. -/
theorem saAcceptProb_def (upVal upLast : ℝ) :
    saAcceptProb upVal upLast =
      fun n ↦ min 1 (Real.exp ((upVal - upLast) / (|upLast| * saCooling n))) := by rfl

/-- Pointwise evaluation of `saAcceptProb`. -/
@[simp]
theorem saAcceptProb_apply (upVal upLast : ℝ) (n : ℕ) :
    saAcceptProb upVal upLast n =
      min 1 (Real.exp ((upVal - upLast) / (|upLast| * saCooling n))) := by rfl

/-- The geometric cooling factor is strictly positive at every iteration. -/
theorem saCooling_pos (n : ℕ) : 0 < saCooling n := by
  rw [saCooling_apply]
  positivity

/-- The geometric cooling schedule is antitone in the iteration index. -/
theorem saCooling_antitone : Antitone saCooling := by
  intro m n hmn
  rw [saCooling_apply, saCooling_apply]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

/-- For a nonzero reference value `upLast ≠ 0`, the acceptance probability lies in `(0, 1]` at
every iteration. -/
theorem saAcceptProb_mem_Ioc (upVal upLast : ℝ) (hne : upLast ≠ 0) (n : ℕ) :
    0 < saAcceptProb upVal upLast n ∧ saAcceptProb upVal upLast n ≤ 1 := by
  have hden : 0 < |upLast| * saCooling n := mul_pos (abs_pos.mpr hne) (saCooling_pos n)
  rcases le_or_gt upLast upVal with h | hlt
  · have hexp_ge : 1 ≤ Real.exp ((upVal - upLast) / (|upLast| * saCooling n)) :=
      Real.one_le_exp (div_nonneg (sub_nonneg.mpr h) hden.le)
    rw [saAcceptProb_apply, min_eq_left hexp_ge]
    exact ⟨zero_lt_one, le_rfl⟩
  · have hexp_lt : Real.exp ((upVal - upLast) / (|upLast| * saCooling n)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hlt) hden)
    rw [saAcceptProb_apply, min_eq_right hexp_lt.le]
    exact ⟨Real.exp_pos _, hexp_lt.le⟩

/-- For a nonzero reference value `upLast ≠ 0`, any non-worsening candidate is accepted with
probability `1`. -/
theorem saAcceptProb_eq_one_of_ge {upVal upLast : ℝ} (h : upLast ≤ upVal)
    (hne : upLast ≠ 0) (n : ℕ) :
    saAcceptProb upVal upLast n = 1 := by
  rw [saAcceptProb_apply, min_eq_left]
  have hnum : 0 ≤ upVal - upLast := sub_nonneg.mpr h
  have hden : 0 < |upLast| * saCooling n := mul_pos (abs_pos.mpr hne) (saCooling_pos n)
  exact Real.one_le_exp (div_nonneg hnum hden.le)

/-- For a strictly worse candidate with nonzero reference value, the acceptance probability is
antitone in the iteration count. -/
theorem saAcceptProb_antitone_of_lt {upVal upLast : ℝ} (hlt : upVal < upLast) (hne : upLast ≠ 0) :
    Antitone (saAcceptProb upVal upLast) := by
  intro m n hmn
  rw [saAcceptProb_apply, saAcceptProb_apply]
  refine min_le_min_left 1 (Real.exp_le_exp.mpr ?_)
  have habs : 0 < |upLast| := abs_pos.mpr hne
  have hcn : 0 < |upLast| * saCooling n := mul_pos habs (saCooling_pos n)
  have hcle : |upLast| * saCooling n ≤ |upLast| * saCooling m :=
    mul_le_mul_of_nonneg_left (saCooling_antitone hmn) (le_of_lt habs)
  have hpos : 0 < upLast - upVal := sub_pos.mpr hlt
  have hdiv : (upLast - upVal) / (|upLast| * saCooling m) ≤
      (upLast - upVal) / (|upLast| * saCooling n) :=
    div_le_div_of_nonneg_left (le_of_lt hpos) hcn hcle
  have hneg : -(upLast - upVal) / (|upLast| * saCooling n) ≤
      -(upLast - upVal) / (|upLast| * saCooling m) := by
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  have heq : upVal - upLast = -(upLast - upVal) := by ring
  rw [heq]
  exact hneg

end Papers.arxiv_2012_06392

end
