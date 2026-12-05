module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.OrbitScattering
public import PaperLib.Analysis.MetricGraph.Sobolev

/-!
# Concrete Quantum Graph Models and Small-Loop Attachment

Concrete compact connected rayless metric multigraph models from Sections 1, 3, and 5 of
`arXiv:2002.02911v2` (`main.tex`), formalized on `MetricGraph`:

1. **Small-loop attachment** (`attachLoop`): attaches a self-loop of length `η > 0` at `v₀`,
   preserving connectedness, decreasing `|V| - |BEdge|` by `1`, adding `η` to `totalLen`, and
   giving `minOrbitLength = min η G.minOrbitLength`.
2. **Lasso graph** (`lassoGraph`, `lassoUnit`): `2` vertices, `2` edges, `χ = 0`,
   `totalLen = ℓ₁ + ℓ₂`, `minOrbitLength = min ℓ₁ (2 * ℓ₂)`, and `lassoUnit` (`ℓ₁ = 1`, `ℓ₂ = 5`,
   `ρ = 12`).
3. **Equilateral complete graphs** (`completeGraph`, `k5Graph`, `k7Graph`): `K_n` with `n` vertices,
   `n.choose 2` edges of length `L > 0`, and `minOrbitLength = 2 * L` for `2 ≤ n`.
4. **Comparison graphs** (`k5PendantGraph`, `k33Graph`): equilateral `K_5` with one edge detached to
   a pendant vertex (`χ = -4`), and equilateral `K_{3,3}` (`χ = -3`).

## Main declarations

- `Papers.arxiv_2002_02911.attachLoop`, `Papers.arxiv_2002_02911.isConnected_attachLoop`,
  `Papers.arxiv_2002_02911.card_sub_card_option`, `Papers.arxiv_2002_02911.totalLen_attachLoop`,
  `Papers.arxiv_2002_02911.minOrbitLength_attachLoop_eq`
- `Papers.arxiv_2002_02911.lassoGraph`, `Papers.arxiv_2002_02911.lassoUnit`,
  `Papers.arxiv_2002_02911.completeGraph`, `Papers.arxiv_2002_02911.k5Graph`,
  `Papers.arxiv_2002_02911.k7Graph`, `Papers.arxiv_2002_02911.k5PendantGraph`,
  `Papers.arxiv_2002_02911.k33Graph`

## Source correspondence

- `main.tex`: lines 142--145, 376--378 (`attachLoop`),
  lines 622--640 (: `lassoGraph`, `lassoUnit`, `k5Graph`),
  lines 688--690 (: `k5PendantGraph`, `k33Graph`),
  lines 722--723 (`k7Graph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02911

open MetricGraph


section AttachLoop

variable {V BEdge : Type*}

/-- Attach a self-loop `none` of positive length `η` at vertex `v₀` of a rayless metric
multigraph `G`, copying each existing bounded edge `e` of `G` at `some e`. -/
@[expose] def attachLoop (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η) :
    MetricGraph V (Option BEdge) Empty where
  src
    | none => v₀
    | some e => G.src e
  tgt
    | none => v₀
    | some e => G.tgt e
  edgeLenPos
    | none => ⟨η, hη⟩
    | some e => G.edgeLenPos e
  rayOrigin := Empty.elim

/-- Definitional unfolding of `attachLoop G v₀ η hη`. -/
lemma attachLoop_def (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η) :
    attachLoop G v₀ η hη =
      ⟨fun | none => v₀ | some e => G.src e,
       fun | none => v₀ | some e => G.tgt e,
       fun | none => ⟨η, hη⟩ | some e => G.edgeLenPos e, Empty.elim⟩ := rfl

/-- Source of the attached loop `none` in `attachLoop G v₀ η hη` is `v₀`. -/
@[simp, grind =] lemma attachLoop_src_none (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) : (attachLoop G v₀ η hη).src none = v₀ := rfl

/-- Source of a copied edge `some e` in `attachLoop G v₀ η hη` is `G.src e`. -/
@[simp, grind =] lemma attachLoop_src_some (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (e : BEdge) : (attachLoop G v₀ η hη).src (some e) = G.src e := rfl

/-- Target of the attached loop `none` in `attachLoop G v₀ η hη` is `v₀`. -/
@[simp, grind =] lemma attachLoop_tgt_none (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) : (attachLoop G v₀ η hη).tgt none = v₀ := rfl

/-- Target of a copied edge `some e` in `attachLoop G v₀ η hη` is `G.tgt e`. -/
@[simp, grind =] lemma attachLoop_tgt_some (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (e : BEdge) : (attachLoop G v₀ η hη).tgt (some e) = G.tgt e := rfl

/-- Length of the attached loop `none` in `attachLoop G v₀ η hη` is `η`. -/
@[simp, grind =] lemma attachLoop_edgeLen_none (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) : (attachLoop G v₀ η hη).edgeLen none = η := rfl

/-- Length of a copied edge `some e` in `attachLoop G v₀ η hη` is `G.edgeLen e`. -/
@[simp, grind =] lemma attachLoop_edgeLen_some (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (e : BEdge) : (attachLoop G v₀ η hη).edgeLen (some e) = G.edgeLen e := rfl

private def walkAttachLoop (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η) :
    ∀ {u v : V}, G.Walk u v → (attachLoop G v₀ η hη).Walk u v
  | _, _, .nil u => .nil u
  | _, _, .consFwd e hs ht p =>
      .consFwd (some e) hs ht (walkAttachLoop G v₀ η hη p)
  | _, _, .consBwd e ht hs p =>
      .consBwd (some e) ht hs (walkAttachLoop G v₀ η hη p)

/-- Attaching a self-loop preserves `IsPreconnected`. -/
theorem isPreconnected_attachLoop (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (hG : G.IsPreconnected) : (attachLoop G v₀ η hη).IsPreconnected := fun u v ↦
  let ⟨p⟩ := hG u v
  ⟨walkAttachLoop G v₀ η hη p⟩

/-- Attaching a self-loop to a connected rayless metric multigraph yields a connected graph. -/
theorem isConnected_attachLoop (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (hG : G.IsConnected) : (attachLoop G v₀ η hη).IsConnected :=
  ⟨hG.nonempty, isPreconnected_attachLoop G v₀ η hη hG.isPreconnected⟩

/-- Attaching a self-loop preserves `IsCompactGraph`. -/
theorem isCompactGraph_attachLoop (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (hG : G.IsCompactGraph) : (attachLoop G v₀ η hη).IsCompactGraph := by
  rw [isCompactGraph_iff] at hG ⊢
  have := hG.1
  have := hG.2
  exact ⟨inferInstance, inferInstance⟩

/-- Attaching a self-loop to a connected finite-edge rayless graph yields a finite metric graph. -/
theorem isFiniteGraph_attachLoop [Finite BEdge] (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (hG : G.IsConnected) : (attachLoop G v₀ η hη).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_attachLoop G v₀ η hη hG, ⟨.inl none⟩, inferInstance, inferInstance⟩

/-- Attaching one self-loop to a connected finite metric graph increases `bettiNumber` by `1`. -/
theorem bettiNumber_attachLoop [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) (hG : G.IsConnected) :
    (attachLoop G v₀ η hη).bettiNumber = G.bettiNumber + 1 := by
  have h1 := (attachLoop G v₀ η hη).bettiNumber_add_card_vertex_eq
    (isConnected_attachLoop G v₀ η hη hG)
  have h2 := G.bettiNumber_add_card_vertex_eq hG
  rw [Fintype.card_option] at h1
  omega

/-- Attaching one self-loop decreases the vertex-minus-edge count by `1`. -/
theorem card_sub_card_option [Fintype V] [Fintype BEdge] :
    (Fintype.card V : ℤ) - (Fintype.card (Option BEdge) : ℤ) =
      ((Fintype.card V : ℤ) - (Fintype.card BEdge : ℤ)) - 1 := by
  rw [Fintype.card_option]
  omega

/-- Attaching a self-loop of length `η` adds `η` to `G.totalLen`. -/
theorem totalLen_attachLoop [Fintype BEdge] (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) : (attachLoop G v₀ η hη).totalLen = G.totalLen + η := by
  rw [totalLen_def, totalLen_def, Fintype.sum_option, attachLoop_edgeLen_none]
  have hsum : ∑ e : BEdge, (attachLoop G v₀ η hη).edgeLen (some e) = ∑ e : BEdge, G.edgeLen e :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum, add_comm]

/-- The minimal periodic-orbit length of `attachLoop G v₀ η hη` is at most `η`. -/
theorem minOrbitLength_attachLoop_le (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) : (attachLoop G v₀ η hη).minOrbitLength ≤ η := by
  have hloop : (attachLoop G v₀ η hη).src none = (attachLoop G v₀ η hη).tgt none := by
    rw [attachLoop_src_none, attachLoop_tgt_none]
  have hle := (attachLoop G v₀ η hη).minOrbitLength_le
    (PeriodicOrbit.mk (ClosedStepList.singleLoop (attachLoop G v₀ η hη) none hloop false))
  rw [orbitLength_mk, ClosedStepList.singleLoop_length, attachLoop_edgeLen_none] at hle
  exact hle

private lemma attachLoop_stepSrc_some (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (s : BEdge × Bool) :
    (attachLoop G v₀ η hη).stepSrc (some s.1, s.2) = G.stepSrc s := by
  rcases s with ⟨e, false | true⟩
  · rw [stepSrc_false, stepSrc_false, attachLoop_src_some]
  · rw [stepSrc_true, stepSrc_true, attachLoop_tgt_some]

private lemma attachLoop_stepTgt_some (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) (s : BEdge × Bool) :
    (attachLoop G v₀ η hη).stepTgt (some s.1, s.2) = G.stepTgt s := by
  rcases s with ⟨e, false | true⟩
  · rw [stepTgt_false, stepTgt_false, attachLoop_tgt_some]
  · rw [stepTgt_true, stepTgt_true, attachLoop_src_some]

private def liftClosedStepList (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ) (hη : 0 < η)
    (c : G.ClosedStepList) : (attachLoop G v₀ η hη).ClosedStepList where
  steps := c.steps.map fun s ↦ (some s.1, s.2)
  nonempty := by simpa using c.nonempty
  isClosed p hp := by
    rw [← List.map_rotate, List.zip_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, attachLoop_stepTgt_some, attachLoop_stepSrc_some]
    exact c.isClosed q hq

private lemma exists_map_some_of_ne_none {α : Type*} :
    ∀ (l : List (Option α × Bool)), (∀ s ∈ l, s.1 ≠ none) →
      ∃ l₀ : List (α × Bool), l = l₀.map fun s ↦ (some s.1, s.2)
  | [], _ => ⟨[], rfl⟩
  | (none, b) :: _, h => absurd rfl (h (none, b) List.mem_cons_self)
  | (some e, b) :: tl, h => by
    obtain ⟨l₀, hl₀⟩ := exists_map_some_of_ne_none tl fun s hs ↦ h s (by simp [hs])
    exact ⟨(e, b) :: l₀, by simp [hl₀]⟩

private lemma le_sum_edgeLen_of_mem_none (G : MetricGraph V BEdge Empty) (v₀ : V) (η : ℝ)
    (hη : 0 < η) {l : List (Option BEdge × Bool)} {s : Option BEdge × Bool}
    (hs : s ∈ l) (hnone : s.1 = none) :
    η ≤ (l.map fun x ↦ (attachLoop G v₀ η hη).edgeLen x.1).sum := by
  induction l with
  | nil => cases hs
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsum_nonneg : 0 ≤ (tl.map fun x ↦ (attachLoop G v₀ η hη).edgeLen x.1).sum :=
      List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
        exact (attachLoop G v₀ η hη).edgeLen_nonneg y.1
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [hnone, attachLoop_edgeLen_none]
      exact le_add_of_nonneg_right hsum_nonneg
    · exact (ih htl).trans (le_add_of_nonneg_left ((attachLoop G v₀ η hη).edgeLen_nonneg a.1))

/-- When `G` has no bounded edges, attaching a self-loop of length `η` gives minimal
periodic-orbit length `η`. -/
theorem minOrbitLength_attachLoop_of_isEmpty [IsEmpty BEdge] (G : MetricGraph V BEdge Empty)
    (v₀ : V) (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).minOrbitLength = η := by
  let H := attachLoop G v₀ η hη
  refine le_antisymm (minOrbitLength_attachLoop_le G v₀ η hη) ?_
  rw [H.minOrbitLength_def]
  refine le_csInf (Set.range_nonempty H.orbitLength) ?_
  rintro _ ⟨p, rfl⟩
  induction p with | h c =>
  rcases List.exists_cons_of_ne_nil c.nonempty with ⟨s, _, hs⟩
  have hsnone : s.1 = none := by
    cases h1 : s.1 with
    | none => rfl
    | some e => exact IsEmpty.elim ‹IsEmpty BEdge› e
  rw [orbitLength_mk, ClosedStepList.length_def]
  exact le_sum_edgeLen_of_mem_none G v₀ η hη (hs ▸ List.mem_cons_self) hsnone

/-- When `G` has at least one bounded edge, attaching a self-loop of length `η` gives minimal
periodic-orbit length `min η G.minOrbitLength`. -/
theorem minOrbitLength_attachLoop_eq [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (v₀ : V)
    (η : ℝ) (hη : 0 < η) :
    (attachLoop G v₀ η hη).minOrbitLength = min η G.minOrbitLength := by
  let H := attachLoop G v₀ η hη
  refine le_antisymm (le_min (minOrbitLength_attachLoop_le G v₀ η hη) ?_) ?_
  · rw [G.minOrbitLength_def]
    refine le_csInf (Set.range_nonempty G.orbitLength) ?_
    rintro _ ⟨p, rfl⟩
    induction p with | h c =>
    have hle := H.minOrbitLength_le (PeriodicOrbit.mk (liftClosedStepList G v₀ η hη c))
    have hlen : (liftClosedStepList G v₀ η hη c).length = c.length := by
      rw [ClosedStepList.length_def, ClosedStepList.length_def, liftClosedStepList, List.map_map]
      simp only [Function.comp_def, attachLoop_edgeLen_some]
    simpa [hlen] using hle
  · rw [H.minOrbitLength_def]
    refine le_csInf (Set.range_nonempty H.orbitLength) ?_
    rintro _ ⟨p, rfl⟩
    induction p with | h c =>
    by_cases hnone : ∃ s ∈ c.steps, s.1 = none
    · obtain ⟨s, hs, hsnone⟩ := hnone
      rw [orbitLength_mk, ClosedStepList.length_def]
      exact (min_le_left _ _).trans (le_sum_edgeLen_of_mem_none G v₀ η hη hs hsnone)
    · push Not at hnone
      obtain ⟨l₀, hl₀⟩ := exists_map_some_of_ne_none c.steps hnone
      let f : BEdge × Bool → Option BEdge × Bool := fun s ↦ (some s.1, s.2)
      let c₀ : G.ClosedStepList :=
        { steps := l₀
          nonempty := fun hl ↦ c.nonempty (by simp [hl₀, hl])
          isClosed := fun q hq ↦ by
            have hmem : (f q.1, f q.2) ∈ c.steps.zip (c.steps.rotate 1) := by
              rw [hl₀, ← List.map_rotate, List.zip_map]
              exact List.mem_map.mpr ⟨q, hq, rfl⟩
            have hcl := c.isClosed (f q.1, f q.2) hmem
            exact (attachLoop_stepTgt_some G v₀ η hη q.1).symm.trans
              (hcl.trans (attachLoop_stepSrc_some G v₀ η hη q.2)) }
      have hlen : c.length = c₀.length := by
        rw [ClosedStepList.length_def, ClosedStepList.length_def, hl₀, List.map_map]
        congr 1
      rw [orbitLength_mk, hlen]
      exact (min_le_right _ _).trans (by simpa using G.minOrbitLength_le (PeriodicOrbit.mk c₀))

end AttachLoop

/-! ### 2. The Lasso Graph -/

section LassoGraph

/-- The Lasso metric graph: two vertices `false` and `true`, a self-loop `false` of length `ℓ₁` at
`false`, and a pendant edge `true` from `false` to `true` of length `ℓ₂`. -/
@[expose] def lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    MetricGraph Bool Bool Empty where
  src _ := false
  tgt e := e
  edgeLenPos
    | false => ⟨ℓ₁, h₁⟩
    | true => ⟨ℓ₂, h₂⟩
  rayOrigin := Empty.elim

/-- Definitional unfolding of `lassoGraph ℓ₁ ℓ₂ h₁ h₂`. -/
lemma lassoGraph_def (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    lassoGraph ℓ₁ ℓ₂ h₁ h₂ =
      ⟨fun _ ↦ false, id, fun | false => ⟨ℓ₁, h₁⟩ | true => ⟨ℓ₂, h₂⟩, Empty.elim⟩ := rfl

/-- Every edge of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` has source `false`. -/
@[simp, grind =] lemma lassoGraph_src (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (e : Bool) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).src e = false := rfl

/-- Every edge `e` of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` has target `e`. -/
@[simp, grind =] lemma lassoGraph_tgt (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (e : Bool) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).tgt e = e := rfl

/-- The loop edge `false` of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` has length `ℓ₁`. -/
@[simp, grind =] lemma lassoGraph_edgeLen_false (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).edgeLen false = ℓ₁ := rfl

/-- The pendant edge `true` of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` has length `ℓ₂`. -/
@[simp, grind =] lemma lassoGraph_edgeLen_true (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).edgeLen true = ℓ₂ := rfl

/-- `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is walk-preconnected. -/
theorem isPreconnected_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).IsPreconnected := fun u v ↦ by
  cases u <;> cases v
  exacts [⟨.nil false⟩, ⟨.consFwd true rfl rfl (.nil true)⟩,
    ⟨.consBwd true rfl rfl (.nil false)⟩, ⟨.nil true⟩]

/-- `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is connected. -/
theorem isConnected_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).IsConnected :=
  ⟨⟨false⟩, isPreconnected_lassoGraph ℓ₁ ℓ₂ h₁ h₂⟩

/-- `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is combinatorially compact. -/
theorem isCompactGraph_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).IsCompactGraph := by
  rw [isCompactGraph_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- `lassoGraph ℓ₁ ℓ₂ h₁ h₂` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_lassoGraph ℓ₁ ℓ₂ h₁ h₂, ⟨.inl false⟩, inferInstance, inferInstance⟩

/-- The first Betti number of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is `1` (corresponding to `χ = 0`). -/
theorem bettiNumber_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).bettiNumber = 1 := by
  have h := (lassoGraph ℓ₁ ℓ₂ h₁ h₂).bettiNumber_add_card_vertex_eq
    (isConnected_lassoGraph ℓ₁ ℓ₂ h₁ h₂)
  simp at h
  omega

/-- The total length of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is `ℓ₁ + ℓ₂`. -/
theorem totalLen_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).totalLen = ℓ₁ + ℓ₂ := by
  rw [totalLen_def, Fintype.sum_bool, add_comm]
  rfl

/-- The minimal periodic-orbit length of `lassoGraph ℓ₁ ℓ₂ h₁ h₂` is `min ℓ₁ (2 * ℓ₂)`. -/
theorem minOrbitLength_lassoGraph (ℓ₁ ℓ₂ : ℝ) (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) :
    (lassoGraph ℓ₁ ℓ₂ h₁ h₂).minOrbitLength = min ℓ₁ (2 * ℓ₂) := by
  let G := lassoGraph ℓ₁ ℓ₂ h₁ h₂
  rw [G.minOrbitLength_eq_iInf]
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun e ↦ ?_)
  · exact (ciInf_le (Set.finite_range _).bddBelow false).trans_eq (by simp [G])
  · exact (ciInf_le (Set.finite_range _).bddBelow true).trans_eq (by simp [G])
  · cases e
    · simp [G]
    · simp [G]

/-- The Figure 1 Lasso graph with loop length `1` and pendant edge length `5`. -/
@[expose] def lassoUnit : MetricGraph Bool Bool Empty :=
  lassoGraph 1 5 zero_lt_one (by norm_num)

/-- Definitional unfolding of `lassoUnit`. -/
lemma lassoUnit_def : lassoUnit = lassoGraph 1 5 zero_lt_one (by norm_num) := rfl

/-- `lassoUnit` is connected. -/
theorem isConnected_lassoUnit : lassoUnit.IsConnected :=
  isConnected_lassoGraph 1 5 zero_lt_one (by norm_num)

/-- The total length of `lassoUnit` is `6`. -/
theorem totalLen_lassoUnit : lassoUnit.totalLen = 6 := by
  rw [lassoUnit_def, totalLen_lassoGraph]
  norm_num

/-- The minimal periodic-orbit length of `lassoUnit` is `1`. -/
theorem minOrbitLength_lassoUnit : lassoUnit.minOrbitLength = 1 := by
  rw [lassoUnit_def, minOrbitLength_lassoGraph]
  norm_num

/-- The Figure 1 parameter `ρ = 2 (1 / ℓ_min) ℒ` for `lassoUnit` equals `12`. -/
theorem two_mul_inv_minOrbitLength_mul_totalLen_lassoUnit :
    2 * (1 / lassoUnit.minOrbitLength) * lassoUnit.totalLen = 12 := by
  rw [minOrbitLength_lassoUnit, totalLen_lassoUnit]
  norm_num

end LassoGraph

/-! ### 3. Equilateral Complete Graphs $K_n$, $K_5$, and $K_7$ -/

section CompleteGraph

/-- Equilateral complete metric graph $K_n$ on `n` vertices (`Fin n`), with one bounded edge
of length `L > 0` for each ordered pair `p : Fin n × Fin n` satisfying `p.1 < p.2`. -/
@[expose] def completeGraph (n : ℕ) (L : ℝ) (hL : 0 < L) :
    MetricGraph (Fin n) { p : Fin n × Fin n // p.1 < p.2 } Empty where
  src e := e.1.1
  tgt e := e.1.2
  edgeLenPos _ := ⟨L, hL⟩
  rayOrigin := Empty.elim

/-- Definitional unfolding of `completeGraph n L hL`. -/
lemma completeGraph_def (n : ℕ) (L : ℝ) (hL : 0 < L) :
    completeGraph n L hL =
      ⟨fun e ↦ e.1.1, fun e ↦ e.1.2, fun _ ↦ ⟨L, hL⟩, Empty.elim⟩ := rfl

/-- Source vertex of edge `e` in `completeGraph n L hL`. -/
@[simp, grind =] lemma completeGraph_src (n : ℕ) (L : ℝ) (hL : 0 < L)
    (e : { p : Fin n × Fin n // p.1 < p.2 }) : (completeGraph n L hL).src e = e.1.1 := rfl

/-- Target vertex of edge `e` in `completeGraph n L hL`. -/
@[simp, grind =] lemma completeGraph_tgt (n : ℕ) (L : ℝ) (hL : 0 < L)
    (e : { p : Fin n × Fin n // p.1 < p.2 }) : (completeGraph n L hL).tgt e = e.1.2 := rfl

/-- Every edge of `completeGraph n L hL` has length `L`. -/
@[simp, grind =] lemma completeGraph_edgeLen (n : ℕ) (L : ℝ) (hL : 0 < L)
    (e : { p : Fin n × Fin n // p.1 < p.2 }) : (completeGraph n L hL).edgeLen e = L := rfl

/-- `completeGraph n L hL` is loop-free. -/
theorem completeGraph_src_ne_tgt (n : ℕ) (L : ℝ) (hL : 0 < L)
    (e : { p : Fin n × Fin n // p.1 < p.2 }) :
    (completeGraph n L hL).src e ≠ (completeGraph n L hL).tgt e :=
  e.2.ne

/-- `completeGraph n L hL` is walk-preconnected for every `n : ℕ`. -/
theorem isPreconnected_completeGraph (n : ℕ) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).IsPreconnected := fun u v ↦ by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact ⟨.consFwd ⟨(u, v), huv⟩ rfl rfl (.nil v)⟩
  · exact ⟨.nil u⟩
  · exact ⟨.consBwd ⟨(v, u), hvu⟩ rfl rfl (.nil v)⟩

/-- `completeGraph n L hL` is connected whenever `1 ≤ n`. -/
theorem isConnected_completeGraph {n : ℕ} (hn : 1 ≤ n) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).IsConnected :=
  ⟨⟨⟨0, hn⟩⟩, isPreconnected_completeGraph n L hL⟩

/-- `completeGraph n L hL` is combinatorially compact. -/
theorem isCompactGraph_completeGraph (n : ℕ) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).IsCompactGraph := by
  rw [isCompactGraph_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- `completeGraph n L hL` belongs to `IsFiniteGraph` whenever `2 ≤ n`. -/
theorem isFiniteGraph_completeGraph {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  let e₀ : { p : Fin n × Fin n // p.1 < p.2 } :=
    ⟨(⟨0, by omega⟩, ⟨1, hn⟩), Nat.zero_lt_one⟩
  exact ⟨isConnected_completeGraph (by omega) L hL, ⟨.inl e₀⟩, inferInstance, inferInstance⟩

private def strictPairsEquivSigma (n : ℕ) :
    { p : Fin n × Fin n // p.1 < p.2 } ≃ Σ j : Fin n, Fin j.1 where
  toFun p := ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
  invFun q := ⟨(⟨q.2.1, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv q := by rcases q with ⟨j, i⟩; rfl

/-- The number of bounded edges in `completeGraph n L hL` is `n.choose 2`. -/
theorem card_completeGraph_bEdge (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  rw [Fintype.card_congr (strictPairsEquivSigma n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) n, Finset.sum_range_id, Nat.choose_two_right]

/-- The total length of `completeGraph n L hL` is `(n.choose 2 : ℝ) * L`. -/
theorem totalLen_completeGraph (n : ℕ) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).totalLen = (n.choose 2 : ℝ) * L := by
  rw [totalLen_def]
  simp only [completeGraph_edgeLen, Finset.sum_const, Finset.card_univ,
    card_completeGraph_bEdge, nsmul_eq_mul]

/-- When `2 ≤ n`, the minimal periodic-orbit length of `completeGraph n L hL` is `2 * L`. -/
theorem minOrbitLength_completeGraph {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (hL : 0 < L) :
    (completeGraph n L hL).minOrbitLength = 2 * L := by
  have : Nonempty { p : Fin n × Fin n // p.1 < p.2 } :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, hn⟩), Nat.zero_lt_one⟩⟩
  rw [(completeGraph n L hL).minOrbitLength_eq_two_mul_iInf_of_no_loop
    (completeGraph_src_ne_tgt n L hL)]
  rw [iInf_congr (fun e ↦ completeGraph_edgeLen n L hL e), ciInf_const]

/-- Equilateral complete graph $K_5$ with edge length `1` (`main.tex` Figure 1). -/
@[expose] def k5Graph : MetricGraph (Fin 5) { p : Fin 5 × Fin 5 // p.1 < p.2 } Empty :=
  completeGraph 5 1 zero_lt_one

/-- Definitional unfolding of `k5Graph`. -/
lemma k5Graph_def : k5Graph = completeGraph 5 1 zero_lt_one := rfl

/-- `k5Graph` is connected. -/
theorem isConnected_k5Graph : k5Graph.IsConnected :=
  isConnected_completeGraph (by omega) 1 zero_lt_one

/-- Vertex count (`5`), edge count (`10`), and vertex-minus-edge count (`-5`) of `k5Graph`. -/
theorem card_k5Graph :
    Fintype.card (Fin 5) = 5 ∧
      Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } = 10 ∧
      (Fintype.card (Fin 5) : ℤ) -
        (Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } : ℤ) = -5 := by
  have h5 : Nat.choose 5 2 = 10 := by decide
  rw [Fintype.card_fin, card_completeGraph_bEdge, h5]
  norm_num

/-- The total length of `k5Graph` is `10`. -/
theorem totalLen_k5Graph : k5Graph.totalLen = 10 := by
  have h5 : Nat.choose 5 2 = 10 := by decide
  rw [k5Graph_def, totalLen_completeGraph, h5]
  norm_num

/-- The minimal periodic-orbit length of `k5Graph` is `2`. -/
theorem minOrbitLength_k5Graph : k5Graph.minOrbitLength = 2 := by
  rw [k5Graph_def, minOrbitLength_completeGraph (by omega)]
  norm_num

/-- The Figure 1 parameter `ρ = 2 (1 / ℓ_min) ℒ` for `k5Graph` equals `10`. -/
theorem two_mul_inv_minOrbitLength_mul_totalLen_k5Graph :
    2 * (1 / k5Graph.minOrbitLength) * k5Graph.totalLen = 10 := by
  rw [minOrbitLength_k5Graph, totalLen_k5Graph]
  norm_num

/-- Equilateral complete graph $K_7$ with edge length `1` (`main.tex` Section 5.4). -/
@[expose] def k7Graph : MetricGraph (Fin 7) { p : Fin 7 × Fin 7 // p.1 < p.2 } Empty :=
  completeGraph 7 1 zero_lt_one

/-- Definitional unfolding of `k7Graph`. -/
lemma k7Graph_def : k7Graph = completeGraph 7 1 zero_lt_one := rfl

/-- `k7Graph` is connected. -/
theorem isConnected_k7Graph : k7Graph.IsConnected :=
  isConnected_completeGraph (by omega) 1 zero_lt_one

/-- Vertex count (`7`), edge count (`21`), and vertex-minus-edge count (`-14`) of `k7Graph`. -/
theorem card_k7Graph :
    Fintype.card (Fin 7) = 7 ∧
      Fintype.card { p : Fin 7 × Fin 7 // p.1 < p.2 } = 21 ∧
      (Fintype.card (Fin 7) : ℤ) -
        (Fintype.card { p : Fin 7 × Fin 7 // p.1 < p.2 } : ℤ) = -14 := by
  have h7 : Nat.choose 7 2 = 21 := by decide
  rw [Fintype.card_fin, card_completeGraph_bEdge, h7]
  norm_num

/-- The total length of `k7Graph` is `21`. -/
theorem totalLen_k7Graph : k7Graph.totalLen = 21 := by
  have h7 : Nat.choose 7 2 = 21 := by decide
  rw [k7Graph_def, totalLen_completeGraph, h7]
  norm_num

/-- The minimal periodic-orbit length of `k7Graph` is `2`. -/
theorem minOrbitLength_k7Graph : k7Graph.minOrbitLength = 2 := by
  rw [k7Graph_def, minOrbitLength_completeGraph (by omega)]
  norm_num

/-- The Section 5.4 parameter `ρ = 2 (1 / ℓ_min) ℒ` for `k7Graph` equals `21`. -/
theorem two_mul_inv_minOrbitLength_mul_totalLen_k7Graph :
    2 * (1 / k7Graph.minOrbitLength) * k7Graph.totalLen = 21 := by
  rw [minOrbitLength_k7Graph, totalLen_k7Graph]
  norm_num

end CompleteGraph

/-! ### 4. Section 5.3 Comparison Graphs: $K_5$ with One Pendant Edge and $K_{3,3}$ -/

section ComparisonGraphs

/-- Equilateral $K_5$ with one edge (`(0, 1)`) disconnected at its target endpoint and attached to
the pendant vertex `5 : Fin 6`, with all edge lengths equal to `1`. -/
@[expose] def k5PendantGraph : MetricGraph (Fin 6) { p : Fin 5 × Fin 5 // p.1 < p.2 } Empty where
  src e := e.1.1.castSucc
  tgt e := if e.1 = (0, 1) then 5 else e.1.2.castSucc
  edgeLenPos _ := ⟨1, zero_lt_one⟩
  rayOrigin := Empty.elim

/-- Definitional unfolding of `k5PendantGraph`. -/
lemma k5PendantGraph_def :
    k5PendantGraph =
      ⟨fun e ↦ e.1.1.castSucc, fun e ↦ if e.1 = (0, 1) then 5 else e.1.2.castSucc,
       fun _ ↦ ⟨1, zero_lt_one⟩, Empty.elim⟩ := rfl

/-- Source vertex of edge `e` in `k5PendantGraph`. -/
@[simp, grind =] lemma k5PendantGraph_src (e : { p : Fin 5 × Fin 5 // p.1 < p.2 }) :
    k5PendantGraph.src e = e.1.1.castSucc := rfl

/-- Target vertex of edge `e` in `k5PendantGraph`. -/
@[simp, grind =] lemma k5PendantGraph_tgt (e : { p : Fin 5 × Fin 5 // p.1 < p.2 }) :
    k5PendantGraph.tgt e = if e.1 = (0, 1) then 5 else e.1.2.castSucc := rfl

/-- Every edge of `k5PendantGraph` has length `1`. -/
@[simp, grind =] lemma k5PendantGraph_edgeLen (e : { p : Fin 5 × Fin 5 // p.1 < p.2 }) :
    k5PendantGraph.edgeLen e = 1 := rfl

/-- `k5PendantGraph` is loop-free. -/
theorem k5PendantGraph_src_ne_tgt (e : { p : Fin 5 × Fin 5 // p.1 < p.2 }) :
    k5PendantGraph.src e ≠ k5PendantGraph.tgt e := by
  rw [k5PendantGraph_src, k5PendantGraph_tgt]
  split_ifs with h
  · intro heq
    have hlt := congrArg Fin.val heq
    have h4 : e.1.1.1 ≤ 4 := Nat.le_of_lt_succ e.1.1.2
    simp at hlt
    omega
  · intro heq
    have hlt : e.1.1.1 < e.1.2.1 := e.2
    have hval := congrArg Fin.val heq
    simp at hval
    omega

/-- Vertex `5 : Fin 6` in `k5PendantGraph` is a pendant vertex of degree `1`. -/
theorem k5PendantGraph_vertexDegree_five : k5PendantGraph.vertexDegree 5 = 1 := by
  rw [k5PendantGraph.vertexDegree_eq_card_filter_add]
  have hsrc : Finset.card { e : { p : Fin 5 × Fin 5 // p.1 < p.2 } |
      k5PendantGraph.src e = 5 } = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ heq
    have hval := congrArg Fin.val heq
    rw [k5PendantGraph_src, Fin.val_castSucc, show (5 : Fin 6).val = 5 from rfl] at hval
    omega
  have htgt : Finset.card { e : { p : Fin 5 × Fin 5 // p.1 < p.2 } |
      k5PendantGraph.tgt e = 5 } = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨⟨(0, 1), by decide⟩, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨by simp [k5PendantGraph_tgt], fun e he ↦ ?_⟩
    rw [Finset.mem_filter] at he
    have he' : (if e.1 = (0, 1) then (5 : Fin 6) else e.1.2.castSucc) = 5 := by
      simpa [k5PendantGraph_tgt] using he.2
    split_ifs at he' with h
    · exact Subtype.ext h
    · have hval := congrArg Fin.val he'
      rw [Fin.val_castSucc, show (5 : Fin 6).val = 5 from rfl] at hval
      omega
  rw [hsrc, htgt]
  simp

private lemma k5PendantGraph_walk_to_four (u : Fin 6) :
    Nonempty (k5PendantGraph.Walk u 4) := by
  fin_cases u
  · exact ⟨.consFwd ⟨(0, 4), by decide⟩ rfl (by decide) (.nil 4)⟩
  · exact ⟨.consFwd ⟨(1, 4), by decide⟩ rfl (by decide) (.nil 4)⟩
  · exact ⟨.consFwd ⟨(2, 4), by decide⟩ rfl (by decide) (.nil 4)⟩
  · exact ⟨.consFwd ⟨(3, 4), by decide⟩ rfl (by decide) (.nil 4)⟩
  · exact ⟨.nil 4⟩
  · exact ⟨.consBwd ⟨(0, 1), by decide⟩ (by decide) rfl
      (.consFwd ⟨(0, 4), by decide⟩ rfl (by decide) (.nil 4))⟩

/-- `k5PendantGraph` is walk-preconnected. -/
theorem isPreconnected_k5PendantGraph : k5PendantGraph.IsPreconnected := fun u v ↦
  let ⟨pu⟩ := k5PendantGraph_walk_to_four u
  let ⟨pv⟩ := k5PendantGraph_walk_to_four v
  ⟨pu.append pv.reverse⟩

/-- `k5PendantGraph` is connected. -/
theorem isConnected_k5PendantGraph : k5PendantGraph.IsConnected :=
  ⟨⟨0⟩, isPreconnected_k5PendantGraph⟩

/-- `k5PendantGraph` is combinatorially compact. -/
theorem isCompactGraph_k5PendantGraph : k5PendantGraph.IsCompactGraph := by
  rw [isCompactGraph_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- `k5PendantGraph` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_k5PendantGraph : k5PendantGraph.IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_k5PendantGraph, ⟨.inl ⟨(0, 1), by decide⟩⟩, inferInstance, inferInstance⟩

/-- Vertex count (`6`), edge count (`10`), and vertex-minus-edge count (`-4`) of
`k5PendantGraph`. -/
theorem card_k5PendantGraph :
    Fintype.card (Fin 6) = 6 ∧
      Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } = 10 ∧
      (Fintype.card (Fin 6) : ℤ) -
        (Fintype.card { p : Fin 5 × Fin 5 // p.1 < p.2 } : ℤ) = -4 := by
  have h5 : Nat.choose 5 2 = 10 := by decide
  rw [Fintype.card_fin, card_completeGraph_bEdge, h5]
  norm_num

/-- The total length of `k5PendantGraph` is `10`. -/
theorem totalLen_k5PendantGraph : k5PendantGraph.totalLen = 10 := by
  have h5 : Nat.choose 5 2 = 10 := by decide
  rw [totalLen_def]
  simp [card_completeGraph_bEdge, h5]

/-- The minimal periodic-orbit length of `k5PendantGraph` is `2`. -/
theorem minOrbitLength_k5PendantGraph : k5PendantGraph.minOrbitLength = 2 := by
  have : Nonempty { p : Fin 5 × Fin 5 // p.1 < p.2 } := ⟨⟨(0, 1), by decide⟩⟩
  rw [k5PendantGraph.minOrbitLength_eq_two_mul_iInf_of_no_loop k5PendantGraph_src_ne_tgt]
  rw [iInf_congr k5PendantGraph_edgeLen, ciInf_const]
  norm_num

/-- Equilateral complete bipartite metric graph $K_{3,3}$ with all edge lengths equal to `1`. -/
@[expose] def k33Graph : MetricGraph (Fin 3 ⊕ Fin 3) (Fin 3 × Fin 3) Empty where
  src e := Sum.inl e.1
  tgt e := Sum.inr e.2
  edgeLenPos _ := ⟨1, zero_lt_one⟩
  rayOrigin := Empty.elim

/-- Definitional unfolding of `k33Graph`. -/
lemma k33Graph_def :
    k33Graph =
      ⟨fun e ↦ Sum.inl e.1, fun e ↦ Sum.inr e.2, fun _ ↦ ⟨1, zero_lt_one⟩, Empty.elim⟩ := rfl

/-- Source vertex of edge `e` in `k33Graph`. -/
@[simp, grind =] lemma k33Graph_src (e : Fin 3 × Fin 3) : k33Graph.src e = Sum.inl e.1 := rfl

/-- Target vertex of edge `e` in `k33Graph`. -/
@[simp, grind =] lemma k33Graph_tgt (e : Fin 3 × Fin 3) : k33Graph.tgt e = Sum.inr e.2 := rfl

/-- Every edge of `k33Graph` has length `1`. -/
@[simp, grind =] lemma k33Graph_edgeLen (e : Fin 3 × Fin 3) : k33Graph.edgeLen e = 1 := rfl

/-- `k33Graph` is loop-free. -/
theorem k33Graph_src_ne_tgt (e : Fin 3 × Fin 3) : k33Graph.src e ≠ k33Graph.tgt e :=
  Sum.inl_ne_inr

private lemma k33Graph_walk_to_inl_zero (u : Fin 3 ⊕ Fin 3) :
    Nonempty (k33Graph.Walk u (Sum.inl 0)) := by
  cases u with
  | inl i => exact ⟨.consFwd (i, 0) rfl rfl (.consBwd (0, 0) rfl rfl (.nil (Sum.inl 0)))⟩
  | inr j => exact ⟨.consBwd (0, j) rfl rfl (.nil (Sum.inl 0))⟩

/-- `k33Graph` is walk-preconnected. -/
theorem isPreconnected_k33Graph : k33Graph.IsPreconnected := fun u v ↦
  let ⟨pu⟩ := k33Graph_walk_to_inl_zero u
  let ⟨pv⟩ := k33Graph_walk_to_inl_zero v
  ⟨pu.append pv.reverse⟩

/-- `k33Graph` is connected. -/
theorem isConnected_k33Graph : k33Graph.IsConnected :=
  ⟨⟨Sum.inl 0⟩, isPreconnected_k33Graph⟩

/-- `k33Graph` is combinatorially compact. -/
theorem isCompactGraph_k33Graph : k33Graph.IsCompactGraph := by
  rw [isCompactGraph_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- `k33Graph` belongs to `IsFiniteGraph`. -/
theorem isFiniteGraph_k33Graph : k33Graph.IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite_edges]
  exact ⟨isConnected_k33Graph, ⟨.inl (0, 0)⟩, inferInstance, inferInstance⟩

/-- The first Betti number of `k33Graph` is `4` (`6` vertices, `9` edges, `χ = -3`). -/
theorem bettiNumber_k33Graph : k33Graph.bettiNumber = 4 := by
  have h := k33Graph.bettiNumber_add_card_vertex_eq isConnected_k33Graph
  simp at h
  omega

/-- The total length of `k33Graph` is `9`. -/
theorem totalLen_k33Graph : k33Graph.totalLen = 9 := by
  rw [totalLen_def]
  simp

/-- The minimal periodic-orbit length of `k33Graph` is `2`. -/
theorem minOrbitLength_k33Graph : k33Graph.minOrbitLength = 2 := by
  have : Nonempty (Fin 3 × Fin 3) := ⟨(0, 0)⟩
  rw [k33Graph.minOrbitLength_eq_two_mul_iInf_of_no_loop k33Graph_src_ne_tgt]
  rw [iInf_congr k33Graph_edgeLen, ciInf_const]
  norm_num

end ComparisonGraphs


end Papers.arxiv_2002_02911
