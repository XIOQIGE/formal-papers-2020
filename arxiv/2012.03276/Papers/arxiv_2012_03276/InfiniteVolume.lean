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
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence

/-!
# Infinite-Volume Free-Boundary Random-Cluster Measure on $\mathbb{Z}^d$

Construction and properties of the infinite-volume free-boundary random-cluster measure
$\mu_{\mathbb{Z}^d, p, q}$ as a weak-$*$ cluster point of the finite-volume box measures
$\mu_{\Lambda_n, p, q}$ (`ProbabilityTheory.exists_mapClusterPt_probabilityMeasure`):

- `embedBoxEdge`, `restrictBoxConfig`, `zeroExtendBoxConfig`: canonical restriction and
  zero-extension between `(intLatticeGraph d).edgeSet → Bool` and
  `latticeSubgraphEdges d (boxVertices d n) → Bool`.
- `rcInfMeasure d p q`: infinite-volume probability measure on `(intLatticeGraph d).edgeSet → Bool`
  for $1 \le q$ and $p \in [0, 1]$.
- `rcBoxMeasure_real_le_rcInfMeasure_real_of_isUpperSet`: cylinder upper-set domination
  $\mu_{\Lambda_n, p, q}(A) \le \mu_{\mathbb{Z}^d, p, q}(\pi_{\Lambda_n}^{-1}(A))$.
- `rcBoxMeasure_real_conn_le_rcInfMeasure`, `rcInfMeasure_real_conn_le_of_eventually_box`, and
  `rcInfMeasure_real_conn_translate`: finite-volume domination, weak-limit transfer, and
  translation invariance of $\mu_{\mathbb{Z}^d, p, q}(x \leftrightarrow y)$.
- `rcInfClusterEvent`, `rcCritProb`, `le_rcInfMeasure_real_infCluster_of_eventually_box`, and
  `rcInfMeasure_real_infCluster_le_sum_boundary`: infinite-cluster event
  $\{0 \leftrightarrow \infty\}$, critical parameter $p_c(q)$, finite-box crossing lower bound, and
  union bound over $\partial \Lambda_n$.

## Main declarations
- `Papers.«arxiv-2012.03276».embedBoxEdge`, `Papers.«arxiv-2012.03276».restrictBoxConfig`,
  `Papers.«arxiv-2012.03276».zeroExtendBoxConfig`.
- `Papers.«arxiv-2012.03276».rcInfMeasure`,
  `Papers.«arxiv-2012.03276».isProbabilityMeasure_rcInfMeasure`.
- `Papers.«arxiv-2012.03276».rcInfConnEvent`, `Papers.«arxiv-2012.03276».rcInfClusterEvent`,
  `Papers.«arxiv-2012.03276».rcCritProb`.
- `Papers.«arxiv-2012.03276».rcBoxMeasure_real_le_rcInfMeasure_real_of_isUpperSet`,
  `Papers.«arxiv-2012.03276».rcBoxMeasure_real_conn_le_rcInfMeasure`,
  `Papers.«arxiv-2012.03276».rcInfMeasure_real_conn_le_of_eventually_box`,
  `Papers.«arxiv-2012.03276».rcInfMeasure_real_conn_translate`,
  `Papers.«arxiv-2012.03276».le_rcInfMeasure_real_infCluster_of_eventually_box`,
  `Papers.«arxiv-2012.03276».rcInfMeasure_real_infCluster_le_sum_boundary`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 1 (`Introduction`, lines 23–40) and
  Section 2 (`Proof of Theorem 1`, lines 77–94): infinite-volume weak limit $\mu_{\mathbb{Z}^d, p}$,
  two-point connectivity $\mu_{\mathbb{Z}^d, p}(x \leftrightarrow y)$, infinite cluster
  $\mu_{\mathbb{Z}^d, p}(0 \leftrightarrow \infty)$, and $p_c$.
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Filter Finset MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal Topology

/-! ### Box embeddings, projections, and zero-extensions -/

section BoxProjection

/-- Monotonicity of $\ell_\infty$ boxes `boxVertices d n` in `n`. -/
theorem boxVertices_subset_of_le (d : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    boxVertices d n ⊆ boxVertices d m := by
  intro x hx
  simp only [mem_boxVertices] at hx ⊢
  exact hx.trans hnm

/-- Embed an edge of `boxVertices d n` into `(intLatticeGraph d).edgeSet`. -/
def embedBoxEdge (d n : ℕ) (e : latticeSubgraphEdges d (boxVertices d n)) :
    (intLatticeGraph d).edgeSet :=
  ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk] at he
      simpa [Sym2.map_mk] using he⟩

/-- `embedBoxEdge d n` is injective. -/
theorem embedBoxEdge_injective (d n : ℕ) : Function.Injective (embedBoxEdge d n) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  apply Subtype.ext
  have hval : Sym2.map (Subtype.val : boxVertices d n → Fin d → ℤ) e₁ =
      Sym2.map (Subtype.val : boxVertices d n → Fin d → ℤ) e₂ := congrArg Subtype.val h
  exact Sym2.map.injective (fun _ _ hxy ↦ Subtype.ext hxy) hval

/-- Restrict a full-lattice edge configuration to `boxVertices d n`. -/
def restrictBoxConfig (d n : ℕ) (ω : (intLatticeGraph d).edgeSet → Bool) :
    latticeSubgraphEdges d (boxVertices d n) → Bool :=
  fun e ↦ ω (embedBoxEdge d n e)

/-- `restrictBoxConfig d n` is continuous in the product topology. -/
theorem continuous_restrictBoxConfig (d n : ℕ) : Continuous (restrictBoxConfig d n) :=
  continuous_pi fun e ↦ continuous_apply (embedBoxEdge d n e)

/-- `restrictBoxConfig d n` is measurable. -/
theorem measurable_restrictBoxConfig (d n : ℕ) : Measurable (restrictBoxConfig d n) :=
  (continuous_restrictBoxConfig d n).measurable

/-- Extend a box configuration on `boxVertices d n` to `(intLatticeGraph d).edgeSet → Bool` by
setting all edges outside `boxVertices d n` to `false`. -/
noncomputable def zeroExtendBoxConfig (d n : ℕ)
    (ωₙ : latticeSubgraphEdges d (boxVertices d n) → Bool) :
    (intLatticeGraph d).edgeSet → Bool := by
  classical
  exact fun e ↦ if he : e ∈ Set.range (embedBoxEdge d n) then ωₙ he.choose else false

/-- `zeroExtendBoxConfig d n` is measurable. -/
theorem measurable_zeroExtendBoxConfig (d n : ℕ) : Measurable (zeroExtendBoxConfig d n) := by
  classical
  refine Measurable.of_eval fun e ↦ ?_
  by_cases he : e ∈ Set.range (embedBoxEdge d n)
  · simp only [zeroExtendBoxConfig, he, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [zeroExtendBoxConfig, he, ↓reduceDIte]
    exact measurable_const

/-- Restricting a zero-extended box configuration recovers the original box configuration. -/
@[simp]
theorem restrict_zeroExtendBoxConfig (d n : ℕ)
    (ωₙ : latticeSubgraphEdges d (boxVertices d n) → Bool) :
    restrictBoxConfig d n (zeroExtendBoxConfig d n ωₙ) = ωₙ := by
  classical
  funext e
  have he : embedBoxEdge d n e ∈ Set.range (embedBoxEdge d n) := ⟨e, rfl⟩
  simp only [restrictBoxConfig, zeroExtendBoxConfig, he, ↓reduceDIte]
  exact congrArg ωₙ (embedBoxEdge_injective d n he.choose_spec)

/-- Compatibility of `restrictBoxConfig` with `restrictSubgraphConfig` for nested boxes
`n ≤ m`. -/
theorem restrictSubgraphConfig_restrictBoxConfig (d : ℕ) {n m : ℕ} (hnm : n ≤ m)
    (ω : (intLatticeGraph d).edgeSet → Bool) :
    restrictSubgraphConfig (boxVertices_subset_of_le d hnm) (restrictBoxConfig d m ω) =
      restrictBoxConfig d n ω := by
  funext e
  dsimp only [restrictSubgraphConfig, restrictBoxConfig]
  congr 1
  apply Subtype.ext
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => simp [embedBoxEdge, embedSubgraphEdge, Sym2.map_mk]

/-- Pushforward of `rcBoxMeasure d n p q` to `(intLatticeGraph d).edgeSet → Bool` via
`zeroExtendBoxConfig d n`. -/
noncomputable def rcBoxPushforwardProb (d n : ℕ) (p q : ℝ) (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    ProbabilityMeasure ((intLatticeGraph d).edgeSet → Bool) :=
  ⟨(rcBoxMeasure d n p q).map (zeroExtendBoxConfig d n), ⟨by
    let _ : IsProbabilityMeasure (rcBoxMeasure d n p q) := isProbabilityMeasure_rcBoxMeasure hq hp
    rw [Measure.map_apply (measurable_zeroExtendBoxConfig d n) MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ⟩⟩

/-- Real probability of a cylinder preimage `restrictBoxConfig d n ⁻¹' A` under
`rcBoxPushforwardProb d n p q`. -/
theorem rcBoxPushforwardProb_real_preimage (d n : ℕ) {p q : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1)
    (A : Set (latticeSubgraphEdges d (boxVertices d n) → Bool)) :
    ((rcBoxPushforwardProb d n p q hq hp : Measure ((intLatticeGraph d).edgeSet → Bool))).real
        (restrictBoxConfig d n ⁻¹' A) =
      (rcBoxMeasure d n p q).real A := by
  have hmA : MeasurableSet A :=
    (measurableSpace_pi_bool_eq_top (ι := latticeSubgraphEdges d (boxVertices d n))).symm ▸ trivial
  have hpre : zeroExtendBoxConfig d n ⁻¹' (restrictBoxConfig d n ⁻¹' A) = A := by
    ext ωₙ; simp [Set.mem_preimage]
  rw [rcBoxPushforwardProb, ProbabilityMeasure.coe_mk,
    Measure.real_def, Measure.map_apply (measurable_zeroExtendBoxConfig d n)
      ((measurable_restrictBoxConfig d n) hmA), hpre, Measure.real_def]

end BoxProjection

/-! ### Infinite-volume free-boundary random-cluster measure -/

section InfiniteVolumeMeasure

/-- Weak-$*$ cluster point probability measure used to define `rcInfMeasure`. -/
noncomputable def rcInfMeasureProb (d : ℕ) (p q : ℝ) (hq : 1 ≤ q)
    (hp : p ∈ Set.Icc 0 1) : ProbabilityMeasure ((intLatticeGraph d).edgeSet → Bool) :=
  (exists_mapClusterPt_probabilityMeasure (L := Filter.atTop)
    (fun n ↦ rcBoxPushforwardProb d n p q (zero_lt_one.trans_le hq) hp)).choose

/-- Infinite-volume free-boundary random-cluster measure $\mu_{\mathbb{Z}^d, p, q}$ on
`(intLatticeGraph d).edgeSet → Bool`, chosen as a weak-$*$ cluster point of the finite-volume box
measures $\mu_{\Lambda_n, p, q}$ as $n \to \infty$ (and `0` outside $1 \le q, p \in [0, 1]$). -/
noncomputable def rcInfMeasure (d : ℕ) (p q : ℝ) :
    Measure ((intLatticeGraph d).edgeSet → Bool) := by
  classical
  exact if h : 1 ≤ q ∧ p ∈ Set.Icc 0 1 then (rcInfMeasureProb d p q h.1 h.2 : Measure _) else 0

/-- For $1 \le q$ and $p \in [0, 1]$, `rcInfMeasure d p q` is a probability measure. -/
theorem isProbabilityMeasure_rcInfMeasure {d : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (rcInfMeasure d p q) := by
  classical
  simp only [rcInfMeasure, hq, hp, and_self, ↓reduceDIte]
  exact (rcInfMeasureProb d p q hq hp).prop

/-- Coercion of `rcInfMeasureProb` to `Measure` equals `rcInfMeasure`. -/
@[simp]
theorem coe_rcInfMeasureProb {d : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    (rcInfMeasureProb d p q hq hp : Measure ((intLatticeGraph d).edgeSet → Bool)) =
      rcInfMeasure d p q := by
  classical
  simp [rcInfMeasure, hq, hp]

/-- `rcInfMeasureProb d p q hq hp` is a weak-$*$ cluster point of `rcBoxPushforwardProb d n p q`
as $n \to \infty$. -/
theorem rcInfMeasure_mapClusterPt {d : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    MapClusterPt (rcInfMeasureProb d p q hq hp)
      Filter.atTop (fun n ↦ rcBoxPushforwardProb d n p q (zero_lt_one.trans_le hq) hp) :=
  (exists_mapClusterPt_probabilityMeasure (L := Filter.atTop)
    (fun n ↦ rcBoxPushforwardProb d n p q (zero_lt_one.trans_le hq) hp)).choose_spec

/-- **Cylinder upper-set domination**: for $1 \le q$, $p \in [0, 1]$, and every increasing box event
$A$ on $\Lambda_n$,
$\mu_{\Lambda_n, p, q}(A) \le \mu_{\mathbb{Z}^d, p, q}(\pi_{\Lambda_n}^{-1}(A))$. -/
theorem rcBoxMeasure_real_le_rcInfMeasure_real_of_isUpperSet (d n : ℕ) {p q : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1)
    {A : Set (latticeSubgraphEdges d (boxVertices d n) → Bool)} (hA : IsUpperSet A) :
    (rcBoxMeasure d n p q).real A ≤
      (rcInfMeasure d p q).real (restrictBoxConfig d n ⁻¹' A) := by
  have hcl : IsClopen (restrictBoxConfig d n ⁻¹' A) :=
    (isClopen_discrete A).preimage (continuous_restrictBoxConfig d n)
  have hev : ∀ᶠ m in Filter.atTop,
      (rcBoxMeasure d n p q).real A ≤
        ((rcBoxPushforwardProb d m p q (zero_lt_one.trans_le hq) hp :
          Measure ((intLatticeGraph d).edgeSet → Bool))).real (restrictBoxConfig d n ⁻¹' A) := by
    refine Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩
    have hpre : restrictBoxConfig d n ⁻¹' A =
        restrictBoxConfig d m ⁻¹'
          (restrictSubgraphConfig (boxVertices_subset_of_le d hnm) ⁻¹' A) := by
      ext ω
      simp [Set.mem_preimage, restrictSubgraphConfig_restrictBoxConfig d hnm ω]
    rw [hpre, rcBoxPushforwardProb_real_preimage]
    exact rcSetMeasure_real_mono_of_isUpperSet (boxVertices_subset_of_le d hnm) hq hp hA
  rw [← coe_rcInfMeasureProb hq hp]
  exact le_clusterPt_measureReal_of_isClopen (rcInfMeasure_mapClusterPt hq hp) hcl hev

end InfiniteVolumeMeasure

/-! ### Two-point connectivity and translation invariance in $\mathbb{Z}^d$ -/

section InfiniteVolumeConnectivity

/-- Infinite-volume two-point connectivity event $\{x \leftrightarrow y\}$ on
`(intLatticeGraph d).edgeSet → Bool`. -/
def rcInfConnEvent (d : ℕ) (x y : Fin d → ℤ) : Set ((intLatticeGraph d).edgeSet → Bool) :=
  (intLatticeGraph d).bondConnEvent x y

/-- Definitional unfolding of `rcInfConnEvent`. -/
theorem rcInfConnEvent_def (d : ℕ) (x y : Fin d → ℤ) :
    rcInfConnEvent d x y = (intLatticeGraph d).bondConnEvent x y := rfl

@[simp, grind =]
theorem mem_rcInfConnEvent {d : ℕ} {x y : Fin d → ℤ} {ω : (intLatticeGraph d).edgeSet → Bool} :
    ω ∈ rcInfConnEvent d x y ↔ ((intLatticeGraph d).bondOpenGraph ω).Reachable x y := Iff.rfl

private lemma walk_lift_box_to_inf {d n : ℕ} {ω : (intLatticeGraph d).edgeSet → Bool}
    {u v : boxVertices d n}
    (w : (multiOpenGraph (latticeSubgraphEnds d (boxVertices d n)) (restrictBoxConfig d n ω)).Walk
      u v) :
    ((intLatticeGraph d).bondOpenGraph ω).Reachable u.1 v.1 := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    refine Adj.reachable ?_ |>.trans ih
    rcases hadj with ⟨hne, e, he, hω⟩
    rw [latticeSubgraphEnds_apply] at he
    have hab : (intLatticeGraph d).Adj a.1 b.1 := by
      have he' := e.2
      rw [he, mem_latticeSubgraphEdges_mk] at he'
      exact he'
    refine ⟨hab, ?_⟩
    have heq : (⟨s(a.1, b.1), hab⟩ : (intLatticeGraph d).edgeSet) = embedBoxEdge d n e := by
      apply Subtype.ext
      change s(a.1, b.1) = Sym2.map Subtype.val e.1
      rw [he, Sym2.map_mk]
    rwa [heq]

private lemma walk_embed_subgraph {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    {ω₂ : latticeSubgraphEdges d S₂ → Bool} {u v : S₁}
    (w : (multiOpenGraph (latticeSubgraphEnds d S₁) (restrictSubgraphConfig hS ω₂)).Walk u v) :
    (multiOpenGraph (latticeSubgraphEnds d S₂) ω₂).Reachable ⟨u.1, hS u.2⟩ ⟨v.1, hS v.2⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    refine Adj.reachable ?_ |>.trans ih
    rcases hadj with ⟨hne, e, he, hω⟩
    rw [latticeSubgraphEnds_apply] at he
    refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S₂ → Fin d → ℤ) h)),
      embedSubgraphEdge hS e, ?_, ?_⟩
    · simp [embedSubgraphEdge, latticeSubgraphEnds_apply, he, Sym2.map_mk]
    · exact hω

private lemma walk_restrict_inf_to_box {d n : ℕ} {ω : (intLatticeGraph d).edgeSet → Bool}
    {x y : Fin d → ℤ} (w : ((intLatticeGraph d).bondOpenGraph ω).Walk x y)
    (hw : ∀ z ∈ w.support, z ∈ boxVertices d n) :
    restrictBoxConfig d n ω ∈ rcSetConnEvent d (boxVertices d n) x y := by
  induction w with
  | @nil u =>
    have hu : u ∈ boxVertices d n := hw u (by simp)
    exact ⟨hu, hu, Reachable.refl _⟩
  | @cons a b c hadj w' ih =>
    have ha : a ∈ boxVertices d n := hw a (by simp)
    have hb : b ∈ boxVertices d n :=
      hw b (List.mem_cons_of_mem a (Walk.start_mem_support w'))
    obtain ⟨_, hc, hr⟩ := ih fun z hz ↦ hw z (List.mem_cons_of_mem a hz)
    refine ⟨ha, hc, (Adj.reachable ?_).trans hr⟩
    rcases hadj with ⟨hadj_lat, hω⟩
    have hne : (⟨a, ha⟩ : boxVertices d n) ≠ ⟨b, hb⟩ := fun h ↦
      (intLatticeGraph d).ne_of_adj hadj_lat (congrArg Subtype.val h)
    have he : s((⟨a, ha⟩ : boxVertices d n), ⟨b, hb⟩) ∈
        latticeSubgraphEdges d (boxVertices d n) := by
      rw [mem_latticeSubgraphEdges_mk]; exact hadj_lat
    refine ⟨hne, ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩, ?_, ?_⟩
    · simp [latticeSubgraphEnds_apply]
    · simpa [restrictBoxConfig, embedBoxEdge, Sym2.map_mk] using hω

/-- Cylinder preimage of `rcSetConnEvent` is contained in `rcInfConnEvent`. -/
theorem preimage_rcSetConnEvent_subset_rcInfConnEvent (d n : ℕ) (x y : Fin d → ℤ) :
    restrictBoxConfig d n ⁻¹' (rcSetConnEvent d (boxVertices d n) x y) ⊆ rcInfConnEvent d x y := by
  rintro ω ⟨_, _, ⟨w⟩⟩
  exact walk_lift_box_to_inf w

/-- `rcInfConnEvent d x y` is the increasing countable union of the box connectivity cylinders
`restrictBoxConfig d n ⁻¹' (rcSetConnEvent d (boxVertices d n) x y)`. -/
theorem rcInfConnEvent_eq_iUnion (d : ℕ) (x y : Fin d → ℤ) :
    rcInfConnEvent d x y =
      ⋃ n : ℕ, restrictBoxConfig d n ⁻¹' (rcSetConnEvent d (boxVertices d n) x y) := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_preimage]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨n, h⟩ ↦ preimage_rcSetConnEvent_subset_rcInfConnEvent d n x y h⟩
  classical
  let N : ℕ := w.support.toFinset.sup intLInfNorm
  refine ⟨N, walk_restrict_inf_to_box w fun z hz ↦ ?_⟩
  rw [mem_boxVertices]
  exact Finset.le_sup (f := intLInfNorm) (List.mem_toFinset.mpr hz)

/-- Finite-volume box connectivity is bounded above by infinite-volume connectivity:
$\mu_{\Lambda_n, p, q}(x \overset{\Lambda_n}{\leftrightarrow} y) \le
\mu_{\mathbb{Z}^d, p, q}(x \leftrightarrow y)$. -/
theorem rcBoxMeasure_real_conn_le_rcInfMeasure (d n : ℕ) (x y : Fin d → ℤ) {p q : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    (rcBoxMeasure d n p q).real (rcSetConnEvent d (boxVertices d n) x y) ≤
      (rcInfMeasure d p q).real (rcInfConnEvent d x y) := by
  let _ : IsProbabilityMeasure (rcInfMeasure d p q) := isProbabilityMeasure_rcInfMeasure hq hp
  calc (rcBoxMeasure d n p q).real (rcSetConnEvent d (boxVertices d n) x y)
    _ ≤ (rcInfMeasure d p q).real
          (restrictBoxConfig d n ⁻¹' (rcSetConnEvent d (boxVertices d n) x y)) :=
        rcBoxMeasure_real_le_rcInfMeasure_real_of_isUpperSet d n hq hp
          (isUpperSet_rcSetConnEvent d (boxVertices d n) x y)
    _ ≤ (rcInfMeasure d p q).real (rcInfConnEvent d x y) :=
        measureReal_mono (preimage_rcSetConnEvent_subset_rcInfConnEvent d n x y)

/-- Asymptotic finite-volume box upper bounds pass to `rcInfConnEvent`: if
$\mu_{\Lambda_m, p, q}(x \overset{\Lambda_m}{\leftrightarrow} y) \le c$ eventually as
$m \to \infty$, then $\mu_{\mathbb{Z}^d, p, q}(x \leftrightarrow y) \le c$. -/
theorem rcInfMeasure_real_conn_le_of_eventually_box (d : ℕ) (x y : Fin d → ℤ) {p q c : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1)
    (hev : ∀ᶠ m in Filter.atTop,
      (rcBoxMeasure d m p q).real (rcSetConnEvent d (boxVertices d m) x y) ≤ c) :
    (rcInfMeasure d p q).real (rcInfConnEvent d x y) ≤ c := by
  let _ : IsProbabilityMeasure (rcInfMeasure d p q) := isProbabilityMeasure_rcInfMeasure hq hp
  let E : ℕ → Set ((intLatticeGraph d).edgeSet → Bool) := fun k ↦
    restrictBoxConfig d k ⁻¹' (rcSetConnEvent d (boxVertices d k) x y)
  have hE_mono : Monotone E := fun k m hkm ω hω ↦ by
    have hpre : E k = restrictBoxConfig d m ⁻¹'
        (restrictSubgraphConfig (boxVertices_subset_of_le d hkm) ⁻¹'
          (rcSetConnEvent d (boxVertices d k) x y)) := by
      ext ω'; simp [E, Set.mem_preimage, restrictSubgraphConfig_restrictBoxConfig d hkm ω']
    rw [hpre, Set.mem_preimage] at hω
    obtain ⟨hxk, hyk, ⟨w⟩⟩ := hω
    exact ⟨boxVertices_subset_of_le d hkm hxk, boxVertices_subset_of_le d hkm hyk,
      walk_embed_subgraph (boxVertices_subset_of_le d hkm) w⟩
  have htend_enn := tendsto_measure_iUnion_atTop (μ := rcInfMeasure d p q) hE_mono
  have htend : Tendsto (fun k ↦ (rcInfMeasure d p q).real (E k)) Filter.atTop
      (𝓝 ((rcInfMeasure d p q).real (rcInfConnEvent d x y))) := by
    rw [rcInfConnEvent_eq_iUnion]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
  refine le_of_tendsto' htend fun k ↦ ?_
  have hcl : IsClopen (E k) :=
    (isClopen_discrete _).preimage (continuous_restrictBoxConfig d k)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hev_k : ∀ᶠ m in Filter.atTop,
      ((rcBoxPushforwardProb d m p q (zero_lt_one.trans_le hq) hp :
        Measure ((intLatticeGraph d).edgeSet → Bool))).real (E k) ≤ c := by
    refine Filter.eventually_atTop.mpr ⟨max k M, fun m hm ↦ ?_⟩
    have hkm : k ≤ m := (le_max_left k M).trans hm
    have hMm : M ≤ m := (le_max_right k M).trans hm
    calc ((rcBoxPushforwardProb d m p q (zero_lt_one.trans_le hq) hp :
          Measure ((intLatticeGraph d).edgeSet → Bool))).real (E k)
      _ ≤ ((rcBoxPushforwardProb d m p q (zero_lt_one.trans_le hq) hp :
            Measure ((intLatticeGraph d).edgeSet → Bool))).real (E m) :=
          measureReal_mono (hE_mono hkm)
      _ = (rcBoxMeasure d m p q).real (rcSetConnEvent d (boxVertices d m) x y) :=
          rcBoxPushforwardProb_real_preimage d m (zero_lt_one.trans_le hq) hp _
      _ ≤ c := hM m hMm
  rw [← coe_rcInfMeasureProb hq hp]
  exact clusterPt_measureReal_le_of_isClopen (rcInfMeasure_mapClusterPt hq hp) hcl hev_k

/-- **Translation invariance of infinite-volume two-point connectivity**: for $1 \le q$,
$p \in [0, 1]$, and all $t, x, y \in \mathbb{Z}^d$,
$\mu_{\mathbb{Z}^d, p, q}(x \leftrightarrow y) =
\mu_{\mathbb{Z}^d, p, q}(x + t \leftrightarrow y + t)$. -/
theorem rcInfMeasure_real_conn_translate (d : ℕ) (t x y : Fin d → ℤ) {p q : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    (rcInfMeasure d p q).real (rcInfConnEvent d x y) =
      (rcInfMeasure d p q).real (rcInfConnEvent d (x + t) (y + t)) := by
  have hle : ∀ (s a b : Fin d → ℤ),
      (rcInfMeasure d p q).real (rcInfConnEvent d a b) ≤
        (rcInfMeasure d p q).real (rcInfConnEvent d (a + s) (b + s)) := by
    intro s a b
    refine rcInfMeasure_real_conn_le_of_eventually_box d a b hq hp ?_
    refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
    let m := n + intLInfNorm s
    have hsub : (boxVertices d n).image (· + s) ⊆ boxVertices d m := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_boxVertices] at hu ⊢
      have htri : intLInfNorm (u + s) ≤ intLInfNorm u + intLInfNorm s := by
        have h1 := intLInfDist_triangle (0 : Fin d → ℤ) u (u + s)
        simpa only [intLInfDist_def, zero_sub, intLInfNorm_neg, sub_add_cancel_left] using h1
      omega
    calc (rcBoxMeasure d n p q).real (rcSetConnEvent d (boxVertices d n) a b)
      _ = (rcSetMeasure d ((boxVertices d n).image (· + s)) p q).real
            (rcSetConnEvent d ((boxVertices d n).image (· + s)) (a + s) (b + s)) :=
          rcSetMeasure_real_conn_translate (boxVertices d n) s a b (zero_lt_one.trans_le hq) hp
      _ ≤ (rcBoxMeasure d m p q).real
            (restrictSubgraphConfig hsub ⁻¹'
              rcSetConnEvent d ((boxVertices d n).image (· + s)) (a + s) (b + s)) :=
          rcSetMeasure_real_mono_of_isUpperSet hsub hq hp
            (isUpperSet_rcSetConnEvent d _ (a + s) (b + s))
      _ ≤ (rcBoxMeasure d m p q).real (rcSetConnEvent d (boxVertices d m) (a + s) (b + s)) := by
          let _ : IsProbabilityMeasure (rcBoxMeasure d m p q) :=
            isProbabilityMeasure_rcBoxMeasure (zero_lt_one.trans_le hq) hp
          refine measureReal_mono ?_
          rintro ω ⟨ha, hb, ⟨w⟩⟩
          exact ⟨hsub ha, hsub hb, walk_embed_subgraph hsub w⟩
      _ ≤ (rcInfMeasure d p q).real (rcInfConnEvent d (a + s) (b + s)) :=
          rcBoxMeasure_real_conn_le_rcInfMeasure d m (a + s) (b + s) hq hp
  refine le_antisymm (hle t x y) ?_
  have hback := hle (-t) (x + t) (y + t)
  simpa [add_neg_cancel_right] using hback

end InfiniteVolumeConnectivity

/-! ### Infinite cluster event $\{0 \leftrightarrow \infty\}$ and critical probability $p_c(q)$ -/

section InfiniteClusterAndCritProb

/-- Infinite open-cluster event $\{0 \leftrightarrow \infty\}$ on
`(intLatticeGraph d).edgeSet → Bool`, defined as
$\bigcap_{n \ge 0} \{0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n\}$. -/
def rcInfClusterEvent (d : ℕ) : Set ((intLatticeGraph d).edgeSet → Bool) :=
  ⋂ n : ℕ, restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n)

/-- Definitional unfolding of `rcInfClusterEvent`. -/
theorem rcInfClusterEvent_def (d : ℕ) :
    rcInfClusterEvent d =
      ⋂ n : ℕ, restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n) := rfl

private noncomputable def walk_lift_box_to_inf_walk {d m : ℕ}
    {ω : (intLatticeGraph d).edgeSet → Bool} {u v : boxVertices d m}
    (w : (multiOpenGraph (latticeSubgraphEnds d (boxVertices d m)) (restrictBoxConfig d m ω)).Walk
      u v) :
    ((intLatticeGraph d).bondOpenGraph ω).Walk u.1 v.1 := by
  induction w with
  | nil => exact Walk.nil
  | @cons a b c hadj _ ih =>
    let e := hadj.2.choose
    have he : latticeSubgraphEnds d (boxVertices d m) e = s(a, b) := hadj.2.choose_spec.1
    have hωe : restrictBoxConfig d m ω e = true := hadj.2.choose_spec.2
    rw [latticeSubgraphEnds_apply] at he
    have hab : (intLatticeGraph d).Adj a.1 b.1 := by
      have he' := e.2; rw [he, mem_latticeSubgraphEdges_mk] at he'; exact he'
    have heq : (⟨s(a.1, b.1), hab⟩ : (intLatticeGraph d).edgeSet) = embedBoxEdge d m e := by
      apply Subtype.ext; change s(a.1, b.1) = Sym2.map Subtype.val e.1; rw [he, Sym2.map_mk]
    exact Walk.cons ⟨hab, by rwa [heq]⟩ ih

private lemma exists_boundary_prefix_walk {d n : ℕ} {ω : (intLatticeGraph d).edgeSet → Bool}
    {x y : Fin d → ℤ} (w : ((intLatticeGraph d).bondOpenGraph ω).Walk x y)
    (hx : intLInfNorm x ≤ n) (hy : n ≤ intLInfNorm y) :
    ∃ z ∈ boxInnerBoundary d n,
      ∃ w' : ((intLatticeGraph d).bondOpenGraph ω).Walk x z,
        ∀ u ∈ w'.support, u ∈ boxVertices d n := by
  induction w with
  | @nil v =>
    have hvn : v ∈ boxInnerBoundary d n := mem_boxInnerBoundary.mpr (le_antisymm hx hy)
    exact ⟨v, hvn, Walk.nil, fun u hu ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hu
      subst hu; exact boxInnerBoundary_subset_boxVertices d n hvn⟩
  | @cons a b c hadj w' ih =>
    by_cases hb : n ≤ intLInfNorm b
    · have hstep : intLInfNorm b ≤ intLInfNorm a + 1 := by
        simpa [intLInfDist_zero_left] using
          intLInfDist_le_add_one_of_adj (0 : Fin d → ℤ) hadj.1.symm
      rcases eq_or_lt_of_le hb with hbn | hbn
      · have hb_bdy : b ∈ boxInnerBoundary d n := mem_boxInnerBoundary.mpr hbn.symm
        refine ⟨b, hb_bdy, Walk.cons hadj Walk.nil, fun u hu ↦ ?_⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hu
        rcases hu with rfl | rfl
        · exact mem_boxVertices.mpr hx
        · exact boxInnerBoundary_subset_boxVertices d n hb_bdy
      · have han : intLInfNorm a = n := by omega
        have ha_bdy : a ∈ boxInnerBoundary d n := mem_boxInnerBoundary.mpr han
        exact ⟨a, ha_bdy, Walk.nil, fun u hu ↦ by
          rw [Walk.support_nil, List.mem_singleton] at hu
          subst hu; exact boxInnerBoundary_subset_boxVertices d n ha_bdy⟩
    · obtain ⟨z, hz_bdy, wz, hwz⟩ := ih (by omega) hy
      refine ⟨z, hz_bdy, Walk.cons hadj wz, fun u hu ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact mem_boxVertices.mpr hx
      · exact hwz u hu'

private lemma antitone_boxBoundaryPreimage (d : ℕ) :
    Antitone (fun n : ℕ ↦ restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n)) := by
  intro n m hnm ω hω
  simp only [Set.mem_preimage, mem_rcBoxBoundaryConnEvent] at hω ⊢
  obtain ⟨y, hy, ⟨w⟩⟩ := hω
  have hy_norm : intLInfNorm y = m := mem_boxInnerBoundary.mp hy
  obtain ⟨z, hz_bdy, wz, hwz⟩ := exists_boundary_prefix_walk
    (walk_lift_box_to_inf_walk w) (by simp) (hy_norm ▸ hnm)
  obtain ⟨_, _, hr⟩ := walk_restrict_inf_to_box wz hwz
  exact ⟨z, hz_bdy, hr⟩

/-- `rcInfClusterEvent d` is measurable. -/
theorem measurableSet_rcInfClusterEvent (d : ℕ) : MeasurableSet (rcInfClusterEvent d) := by
  refine MeasurableSet.iInter fun n ↦ ?_
  have hcl : IsClopen (restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n)) :=
    (isClopen_discrete _).preimage (continuous_restrictBoxConfig d n)
  exact hcl.isOpen.measurableSet

/-- Finite-box boundary crossing lower bounds transfer to `rcInfClusterEvent`: if
$c \le \mu_{\Lambda_n, p, q}(0 \overset{\Lambda_n}{\leftrightarrow} \partial \Lambda_n)$
eventually as $n \to \infty$, then $c \le \mu_{\mathbb{Z}^d, p, q}(0 \leftrightarrow \infty)$. -/
theorem le_rcInfMeasure_real_infCluster_of_eventually_box (d : ℕ) {p q c : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1)
    (hev : ∀ᶠ n in Filter.atTop,
      c ≤ (rcBoxMeasure d n p q).real (rcBoxBoundaryConnEvent d n)) :
    c ≤ (rcInfMeasure d p q).real (rcInfClusterEvent d) := by
  let _ : IsProbabilityMeasure (rcInfMeasure d p q) := isProbabilityMeasure_rcInfMeasure hq hp
  have htend_enn := tendsto_measure_iInter_atTop (μ := rcInfMeasure d p q)
    (fun n ↦
      ((isClopen_discrete _).preimage
        (continuous_restrictBoxConfig d n)).isOpen.measurableSet.nullMeasurableSet)
    (antitone_boxBoundaryPreimage d) ⟨0, measure_ne_top _ _⟩
  have htend : Tendsto
      (fun n ↦ (rcInfMeasure d p q).real
        (restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n)))
      Filter.atTop (𝓝 ((rcInfMeasure d p q).real (rcInfClusterEvent d))) := by
    rw [rcInfClusterEvent_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
  exact ge_of_tendsto htend (hev.mono fun n hn ↦
    hn.trans (rcBoxMeasure_real_le_rcInfMeasure_real_of_isUpperSet d n hq hp
      (isUpperSet_rcBoxBoundaryConnEvent d n)))

/-- Union bound over $\partial \Lambda_n$: for every $n \in \mathbb{N}$, $1 \le q$, and
$p \in [0, 1]$,
$\mu_{\mathbb{Z}^d, p, q}(0 \leftrightarrow \infty) \le
\sum_{y \in \partial \Lambda_n} \mu_{\mathbb{Z}^d, p, q}(0 \leftrightarrow y)$. -/
theorem rcInfMeasure_real_infCluster_le_sum_boundary (d n : ℕ) {p q : ℝ}
    (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1) :
    (rcInfMeasure d p q).real (rcInfClusterEvent d) ≤
      ∑ y ∈ boxInnerBoundary d n, (rcInfMeasure d p q).real (rcInfConnEvent d 0 y) := by
  let _ : IsProbabilityMeasure (rcInfMeasure d p q) := isProbabilityMeasure_rcInfMeasure hq hp
  have hsub : rcInfClusterEvent d ⊆ ⋃ y ∈ boxInnerBoundary d n, rcInfConnEvent d 0 y := by
    intro ω hω
    have hn : ω ∈ restrictBoxConfig d n ⁻¹' (rcBoxBoundaryConnEvent d n) :=
      Set.mem_iInter.mp hω n
    obtain ⟨y, hy, ⟨w⟩⟩ := mem_rcBoxBoundaryConnEvent.mp hn
    exact Set.mem_biUnion hy (walk_lift_box_to_inf w)
  calc (rcInfMeasure d p q).real (rcInfClusterEvent d)
    _ ≤ (rcInfMeasure d p q).real (⋃ y ∈ boxInnerBoundary d n, rcInfConnEvent d 0 y) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ y ∈ boxInnerBoundary d n, (rcInfMeasure d p q).real (rcInfConnEvent d 0 y) :=
        measureReal_biUnion_finset_le (boxInnerBoundary d n) (fun y ↦ rcInfConnEvent d 0 y)

/-- Critical probability $p_c(q) = \sup\{p \in [0, 1] : \mu_{\mathbb{Z}^d, p, q}(0 \leftrightarrow
\infty) = 0\}$. -/
noncomputable def rcCritProb (d : ℕ) (q : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ (rcInfMeasure d p q).real (rcInfClusterEvent d) = 0}

/-- Definitional unfolding of `rcCritProb`. -/
theorem rcCritProb_def (d : ℕ) (q : ℝ) :
    rcCritProb d q =
      sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ (rcInfMeasure d p q).real (rcInfClusterEvent d) = 0} := rfl

end InfiniteClusterAndCritProb

end Papers.arxiv_2012_03276
