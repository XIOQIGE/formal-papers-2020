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

/-!
# Domain Monotonicity and Translation Invariance of Finite-Volume Random-Cluster Measures

Finite-volume subgraph embeddings, Holley/FKG domain monotonicity for $q \ge 1$, and lattice
translation invariance of finite-volume random-cluster measures on $\mathbb{Z}^d$:

- `embedSubgraphEdge` and `restrictSubgraphConfig` for nested finite sets $S_1 \subseteq S_2$.
- `rcSetMeasure_real_mono_of_isUpperSet`: for $1 \le q$, $p \in [0, 1]$, $S_1 \subseteq S_2$, and
  any increasing event $A$ on $S_1$,
  $\mu_{S_1, p, q}(A) \le \mu_{S_2, p, q}(\pi_{S_1, S_2}^{-1}(A))$.
- `rcSetMeasure_real_conn_translate`: translation invariance
  $\mu_{S, p, q}(a \overset{S}{\leftrightarrow} b) =
  \mu_{S + t, p, q}(a + t \overset{S + t}{\leftrightarrow} b + t)$ for all $t \in \mathbb{Z}^d$.

## Main declarations
- `Papers.«arxiv-2012.03276».embedSubgraphEdge`, `Papers.«arxiv-2012.03276».restrictSubgraphConfig`.
- `Papers.«arxiv-2012.03276».rcSetMeasure_real_mono_of_isUpperSet`.
- `Papers.«arxiv-2012.03276».rcSetMeasure_real_conn_translate`.

## Source correspondence
- `Short_proof_RCM.tex`, Section 1 (`Introduction`, line 25) and
  Section 2 (`Proof of Theorem 1`, lines 79–84): weak-limit monotonicity and translation
  invariance of $\mu_{\Lambda, p, q}$.
-/

@[expose] public section

namespace Papers.arxiv_2012_03276

open Combinatorics.Grid Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section DomainMonotonicity

/-- Embed a nearest-neighbor edge of $S_1 \subseteq S_2$ into `latticeSubgraphEdges d S₂`. -/
def embedSubgraphEdge {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (e : latticeSubgraphEdges d S₁) : latticeSubgraphEdges d S₂ :=
  ⟨Sym2.map (fun x : S₁ ↦ (⟨x.1, hS x.2⟩ : S₂)) e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk] at he
      simpa [Sym2.map_mk, mem_latticeSubgraphEdges_mk] using he⟩

/-- Restrict an edge configuration on $S_2$ to $S_1 \subseteq S_2$. -/
def restrictSubgraphConfig {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (ω : latticeSubgraphEdges d S₂ → Bool) : latticeSubgraphEdges d S₁ → Bool :=
  fun e ↦ ω (embedSubgraphEdge hS e)

theorem embedSubgraphEdge_injective {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂) :
    Function.Injective (embedSubgraphEdge hS) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  apply Subtype.ext
  have hval : Sym2.map (fun x : S₁ ↦ (⟨x.1, hS x.2⟩ : S₂)) e₁ =
      Sym2.map (fun x : S₁ ↦ (⟨x.1, hS x.2⟩ : S₂)) e₂ := congrArg Subtype.val h
  exact @Sym2.map.injective _ _ (fun x : S₁ ↦ (⟨x.1, hS x.2⟩ : S₂))
    (fun _ _ hxy ↦ Subtype.ext (congrArg (Subtype.val : S₂ → Fin d → ℤ) hxy)) e₁ e₂ hval

private noncomputable def extendSubgraphConfig {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (ω₁ : latticeSubgraphEdges d S₁ → Bool)
    (η : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool) :
    latticeSubgraphEdges d S₂ → Bool := by
  classical
  exact fun e ↦ if he : e ∈ Set.range (embedSubgraphEdge hS) then ω₁ he.choose else η ⟨e, he⟩

private lemma extendSubgraphConfig_embed {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (ω₁ : latticeSubgraphEdges d S₁ → Bool)
    (η : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool)
    (e₁ : latticeSubgraphEdges d S₁) :
    extendSubgraphConfig hS ω₁ η (embedSubgraphEdge hS e₁) = ω₁ e₁ := by
  classical
  have he : embedSubgraphEdge hS e₁ ∈ Set.range (embedSubgraphEdge hS) := ⟨e₁, rfl⟩
  simp only [extendSubgraphConfig, he, ↓reduceDIte]
  exact congrArg ω₁ (embedSubgraphEdge_injective hS he.choose_spec)

private lemma restrict_extendSubgraphConfig {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (ω₁ : latticeSubgraphEdges d S₁ → Bool)
    (η : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool) :
    restrictSubgraphConfig hS (extendSubgraphConfig hS ω₁ η) = ω₁ :=
  funext fun e ↦ extendSubgraphConfig_embed hS ω₁ η e

private noncomputable def subgraphSplitEquiv {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂) :
    (latticeSubgraphEdges d S₂ → Bool) ≃
      (latticeSubgraphEdges d S₁ → Bool) ×
        ({e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool) :=
  { toFun := fun ω ↦ (restrictSubgraphConfig hS ω, fun e ↦ ω e.1)
    invFun := fun p ↦ extendSubgraphConfig hS p.1 p.2
    left_inv := fun ω ↦ funext fun e ↦ by
      dsimp only [extendSubgraphConfig, restrictSubgraphConfig]
      split_ifs with he
      · exact congrArg ω he.choose_spec
      · rfl
    right_inv := fun ⟨ω₁, η⟩ ↦ Prod.ext (restrict_extendSubgraphConfig hS ω₁ η)
      (funext fun e ↦ by dsimp only [extendSubgraphConfig]; simp [e.2]) }

private lemma multiComponentCount_extend_zero {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (ω₁ : latticeSubgraphEdges d S₁ → Bool) :
    multiComponentCount (latticeSubgraphEnds d S₂)
        (extendSubgraphConfig hS ω₁ (fun _ ↦ false)) + S₁.card =
      multiComponentCount (latticeSubgraphEnds d S₁) ω₁ + S₂.card := by
  classical
  let H₁ := multiOpenGraph (latticeSubgraphEnds d S₁) ω₁
  let H₂ := multiOpenGraph (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω₁ (fun _ ↦ false))
  have hadj_iff : ∀ u v : S₂, H₂.Adj u v ↔
      ∃ (hu : u.1 ∈ S₁) (hv : v.1 ∈ S₁), H₁.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
    intro u v
    simp only [H₂, H₁, multiOpenGraph_adj]
    constructor
    · rintro ⟨hne, e, he, hω⟩
      dsimp only [extendSubgraphConfig] at hω
      split_ifs at hω with hrange
      · have hex := hrange
        obtain ⟨e₁, he₁_eq⟩ := hex
        rw [← he₁_eq] at he
        have hstep : ω₁ e₁ = true := by
          rwa [embedSubgraphEdge_injective hS (hrange.choose_spec.trans he₁_eq.symm)] at hω
        rcases e₁ with ⟨e₁, he₁⟩
        induction e₁ using Sym2.ind with
        | _ a b =>
          simp only [embedSubgraphEdge, Sym2.map_mk, latticeSubgraphEnds_apply] at he
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : a.1 = u.1 := congrArg Subtype.val h1
            have hb : b.1 = v.1 := congrArg Subtype.val h2
            refine ⟨ha ▸ a.2, hb ▸ b.2,
              fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S₁ → Fin d → ℤ) h)),
              ⟨s(a, b), he₁⟩, ?_, hstep⟩
            simp only [latticeSubgraphEnds_apply, Sym2.eq_iff]
            exact Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩
          · have ha : b.1 = u.1 := congrArg Subtype.val h2
            have hb : a.1 = v.1 := congrArg Subtype.val h1
            refine ⟨ha ▸ b.2, hb ▸ a.2,
              fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S₁ → Fin d → ℤ) h)),
              ⟨s(a, b), he₁⟩, ?_, hstep⟩
            simp only [latticeSubgraphEnds_apply, Sym2.eq_iff]
            exact Or.inr ⟨Subtype.ext hb, Subtype.ext ha⟩
    · rintro ⟨hu, hv, hne, e₁, he₁, hω₁⟩
      rw [latticeSubgraphEnds_apply] at he₁
      refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S₂ → Fin d → ℤ) h)),
        embedSubgraphEdge hS e₁, ?_, ?_⟩
      · simp [embedSubgraphEdge, latticeSubgraphEnds_apply, he₁, Sym2.map_mk]
      · rwa [extendSubgraphConfig_embed]
  let toCC : H₁.ConnectedComponent ⊕ (S₂ \ S₁ : Finset (Fin d → ℤ)) → H₂.ConnectedComponent :=
    fun
      | Sum.inl c => Quot.lift (fun x : S₁ ↦ H₂.connectedComponentMk ⟨x.1, hS x.2⟩)
          (fun x y hr ↦ ConnectedComponent.sound (by
            rw [reachable_iff_reflTransGen] at hr
            induction hr with
            | refl => exact Reachable.refl _
            | @tail a b _ hadj ih =>
              exact ih.trans ((hadj_iff ⟨a.1, hS a.2⟩ ⟨b.1, hS b.2⟩).mpr
                ⟨a.2, b.2, hadj⟩).reachable)) c
      | Sum.inr z => H₂.connectedComponentMk ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩
  let invCC : H₂.ConnectedComponent → H₁.ConnectedComponent ⊕ (S₂ \ S₁ : Finset (Fin d → ℤ)) :=
    Quot.lift (fun u : S₂ ↦
      if hu : u.1 ∈ S₁ then Sum.inl (H₁.connectedComponentMk ⟨u.1, hu⟩)
      else Sum.inr ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩) (fun u v hr ↦ by
        rw [reachable_iff_reflTransGen] at hr
        induction hr with
        | refl => rfl
        | @tail a b _ hadj ih =>
          obtain ⟨ha, hb, hadj₁⟩ := (hadj_iff a b).mp hadj
          simp only [ha, hb, ↓reduceDIte] at ih ⊢
          exact ih.trans (congrArg Sum.inl (ConnectedComponent.sound hadj₁.reachable)))
  let f : H₁.ConnectedComponent ⊕ (S₂ \ S₁ : Finset (Fin d → ℤ)) ≃ H₂.ConnectedComponent :=
    { toFun := toCC
      invFun := invCC
      left_inv := fun
        | Sum.inl c => c.ind fun x ↦ by
          have h : invCC (toCC (Sum.inl (H₁.connectedComponentMk x))) =
              if hu : x.1 ∈ S₁ then Sum.inl (H₁.connectedComponentMk ⟨x.1, hu⟩)
              else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨hS x.2, hu⟩⟩ := rfl
          rw [h]
          split_ifs with hu
          · rfl
          · exact absurd x.2 hu
        | Sum.inr z => by
          have hz : z.1 ∉ S₁ := (Finset.mem_sdiff.mp z.2).2
          have h : invCC (toCC (Sum.inr z)) =
              if hu : z.1 ∈ S₁ then Sum.inl (H₁.connectedComponentMk ⟨z.1, hu⟩)
              else Sum.inr ⟨z.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp z.2).1, hu⟩⟩ := rfl
          rw [h]
          split_ifs
          · rfl
      right_inv := fun d => d.ind fun u ↦ by
        change toCC (if hu : u.1 ∈ S₁ then Sum.inl (H₁.connectedComponentMk ⟨u.1, hu⟩)
          else Sum.inr ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩) = H₂.connectedComponentMk u
        split_ifs <;> rfl }
  have hcard := Nat.card_congr f
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := (S₂ \ S₁ : Finset (Fin d → ℤ))),
    Fintype.card_coe, Finset.card_sdiff_of_subset hS] at hcard
  have hS12 : S₁.card ≤ S₂.card := Finset.card_le_card hS
  rw [multiComponentCount_def, multiComponentCount_def]
  change Nat.card H₂.ConnectedComponent + _ = Nat.card H₁.ConnectedComponent + _
  omega

private lemma open_prod_extendSubgraphConfig {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)} (hS : S₁ ⊆ S₂)
    (p : ℝ) (ω₁ : latticeSubgraphEdges d S₁ → Bool)
    (η : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool) :
    (∏ e : latticeSubgraphEdges d S₂,
        if extendSubgraphConfig hS ω₁ η e then p else 1 - p) =
      (∏ e₁ : latticeSubgraphEdges d S₁, if ω₁ e₁ then p else 1 - p) *
        (∏ e : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)},
          if η e then p else 1 - p) := by
  classical
  let R := Set.range (embedSubgraphEdge hS)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ R)]
  congr 1
  · refine (Finset.prod_bij (fun e₁ _ ↦ embedSubgraphEdge hS e₁)
      (fun e₁ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₁, rfl⟩⟩)
      (fun _ _ _ _ h ↦ embedSubgraphEdge_injective hS h)
      (fun e he ↦ by
        obtain ⟨e₁, rfl⟩ := (Finset.mem_filter.mp he).2
        exact ⟨e₁, Finset.mem_univ _, rfl⟩)
      (fun e₁ _ ↦ by simp only [extendSubgraphConfig_embed])).symm
  · exact (Finset.prod_bij
      (fun (e : {e : latticeSubgraphEdges d S₂ // e ∉ R}) _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ by
        have hnot : e.1 ∉ Set.range (embedSubgraphEdge hS) := e.2
        simp only [extendSubgraphConfig, hnot, ↓reduceDIte, Subtype.coe_eta])).symm

private lemma holleyDominates_extendSubgraphConfig {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    (hS : S₁ ⊆ S₂) {p q : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1)
    (η : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)} → Bool) :
    HolleyDominates
      (weightedFKWeight (latticeSubgraphEnds d S₁) q (fun _ ↦ p))
      (fun ω₁ ↦ weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p)
        (extendSubgraphConfig hS ω₁ η)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine ⟨weightedFKWeight_nonneg _ hq_pos.le (fun _ ↦ hp),
    fun ω₁ ↦ weightedFKWeight_nonneg _ hq_pos.le (fun _ ↦ hp) _, fun ω ω' ↦ ?_⟩
  dsimp only
  rw [weightedFKWeight_def, weightedFKWeight_def, weightedFKWeight_def, weightedFKWeight_def,
    open_prod_extendSubgraphConfig hS p ω' η, open_prod_extendSubgraphConfig hS p (ω ⊔ ω') η]
  have hp_prod :
      (∏ e : latticeSubgraphEdges d S₁, if ω e then p else 1 - p) *
        (∏ e : latticeSubgraphEdges d S₁, if ω' e then p else 1 - p) =
      (∏ e : latticeSubgraphEdges d S₁, if (ω ⊔ ω') e then p else 1 - p) *
        (∏ e : latticeSubgraphEdges d S₁, if (ω ⊓ ω') e then p else 1 - p) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp only [Pi.sup_apply, Pi.inf_apply]
    by_cases h1 : ω e = true <;> by_cases h2 : ω' e = true <;> simp [h1, h2, mul_comm]
  have hsup_ext : extendSubgraphConfig hS (ω ⊔ ω') η =
      extendSubgraphConfig hS ω (fun _ ↦ false) ⊔ extendSubgraphConfig hS ω' η := by
    funext e; dsimp only [extendSubgraphConfig, Pi.sup_apply]
    by_cases he : e ∈ Set.range (embedSubgraphEdge hS) <;> simp [he]
  have hinf_ext : extendSubgraphConfig hS (ω ⊓ ω') (fun _ ↦ false) =
      extendSubgraphConfig hS ω (fun _ ↦ false) ⊓ extendSubgraphConfig hS ω' η := by
    funext e; dsimp only [extendSubgraphConfig, Pi.inf_apply]
    by_cases he : e ∈ Set.range (embedSubgraphEdge hS) <;> simp [he]
  have hk_super := multiComponentCount_add_le_sup_add_inf (latticeSubgraphEnds d S₂)
    (extendSubgraphConfig hS ω (fun _ ↦ false)) (extendSubgraphConfig hS ω' η)
  rw [← hsup_ext, ← hinf_ext] at hk_super
  have hk₀ := multiComponentCount_extend_zero hS ω
  have hk_inf := multiComponentCount_extend_zero hS (ω ⊓ ω')
  have hk_ineq : multiComponentCount (latticeSubgraphEnds d S₁) ω +
      multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω' η) ≤
      multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η) +
        multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω') := by linarith
  have hk_anti : multiComponentCount (latticeSubgraphEnds d S₁) ω ≤
      multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω') :=
    multiComponentCount_anti _ inf_le_left
  have hk_anti₂ :
      multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η) ≤
        multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω' η) :=
    multiComponentCount_anti _ fun e ↦ by
      dsimp only [extendSubgraphConfig, Pi.sup_apply]
      split_ifs with h
      · exact le_sup_right (a := ω h.choose) (b := ω' h.choose)
      · exact le_rfl
  set δ₁ := multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω') -
    multiComponentCount (latticeSubgraphEnds d S₁) ω
  set δ₂ := multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω' η) -
    multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η)
  have hq_pow : q ^ multiComponentCount (latticeSubgraphEnds d S₁) ω *
      q ^ multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω' η) ≤
      q ^ multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η) *
        q ^ multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω') := by
    rw [show multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω') =
        multiComponentCount (latticeSubgraphEnds d S₁) ω + δ₁ by omega,
      show multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS ω' η) =
        multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η) +
          δ₂ by omega, pow_add, pow_add]
    have hpow := pow_le_pow_right₀ hq (show δ₂ ≤ δ₁ by omega)
    nlinarith [mul_nonneg
      (pow_nonneg hq_pos.le (multiComponentCount (latticeSubgraphEnds d S₁) ω))
      (pow_nonneg hq_pos.le
        (multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η)))]
  have hp_nn : 0 ≤ (∏ e : latticeSubgraphEdges d S₁, if ω e then p else 1 - p) *
      (∏ e : latticeSubgraphEdges d S₁, if ω' e then p else 1 - p) :=
    mul_nonneg (Finset.prod_nonneg fun e _ ↦ by
        cases ω e <;> [exact sub_nonneg.mpr hp.2; exact hp.1])
      (Finset.prod_nonneg fun e _ ↦ by
        cases ω' e <;> [exact sub_nonneg.mpr hp.2; exact hp.1])
  calc _ = ((∏ e : latticeSubgraphEdges d S₁, if ω e then p else 1 - p) *
            (∏ e : latticeSubgraphEdges d S₁, if ω' e then p else 1 - p)) *
          (∏ e : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)},
            if η e then p else 1 - p) *
          (q ^ multiComponentCount (latticeSubgraphEnds d S₁) ω *
            q ^ multiComponentCount (latticeSubgraphEnds d S₂)
              (extendSubgraphConfig hS ω' η)) := by ring
    _ ≤ ((∏ e : latticeSubgraphEdges d S₁, if (ω ⊔ ω') e then p else 1 - p) *
          (∏ e : latticeSubgraphEdges d S₁, if (ω ⊓ ω') e then p else 1 - p)) *
        (∏ e : {e : latticeSubgraphEdges d S₂ // e ∉ Set.range (embedSubgraphEdge hS)},
          if η e then p else 1 - p) *
        (q ^ multiComponentCount (latticeSubgraphEnds d S₂) (extendSubgraphConfig hS (ω ⊔ ω') η) *
          q ^ multiComponentCount (latticeSubgraphEnds d S₁) (ω ⊓ ω')) := by
        rw [← hp_prod]
        exact mul_le_mul_of_nonneg_left hq_pow (mul_nonneg hp_nn
          (Finset.prod_nonneg fun e _ ↦ by
            cases η e <;> [exact sub_nonneg.mpr hp.2; exact hp.1]))
    _ = _ := by ring

/-- **Domain monotonicity of free-boundary random-cluster measures**: for $1 \le q$, $p \in [0, 1]$,
$S_1 \subseteq S_2$, and every increasing event $A$ on $S_1$,
$\mu_{S_1, p, q}(A) \le \mu_{S_2, p, q}(\pi_{S_1, S_2}^{-1}(A))$. -/
theorem rcSetMeasure_real_mono_of_isUpperSet {d : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    (hS : S₁ ⊆ S₂) {p q : ℝ} (hq : 1 ≤ q) (hp : p ∈ Set.Icc 0 1)
    {A : Set (latticeSubgraphEdges d S₁ → Bool)} (hA : IsUpperSet A) :
    (rcSetMeasure d S₁ p q).real A ≤
      (rcSetMeasure d S₂ p q).real (restrictSubgraphConfig hS ⁻¹' A) := by
  classical
  let E₁ := latticeSubgraphEdges d S₁
  let E₂ := latticeSubgraphEdges d S₂
  let E_out := {e : E₂ // e ∉ Set.range (embedSubgraphEdge hS)}
  let _ : Fintype E_out := Fintype.ofFinite E_out
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hZ1_pos := weightedFKPartition_pos (latticeSubgraphEnds d S₁) hq_pos (fun _ ↦ hp)
  have hZ2_pos := weightedFKPartition_pos (latticeSubgraphEnds d S₂) hq_pos (fun _ ↦ hp)
  have hslice (η : E_out → Bool) :
      (rcSetMeasure d S₁ p q).real A *
        (∑ ω₁ : E₁ → Bool, weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p)
          (extendSubgraphConfig hS ω₁ η)) ≤
      ∑ ω₁ : E₁ → Bool, A.indicator (fun ω₁' ↦
        weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p)
          (extendSubgraphConfig hS ω₁' η)) ω₁ := by
    let Wη : (E₁ → Bool) → ℝ := fun ω₁ ↦
      weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p) (extendSubgraphConfig hS ω₁ η)
    have hZη_nonneg : 0 ≤ ∑ ω₁ : E₁ → Bool, Wη ω₁ :=
      Finset.sum_nonneg fun ω₁ _ ↦ weightedFKWeight_nonneg _ hq_pos.le (fun _ ↦ hp) _
    rcases eq_or_lt_of_le hZη_nonneg with hZ0 | hZη_pos
    · rw [← hZ0, mul_zero]
      exact Finset.sum_nonneg fun ω₁ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ weightedFKWeight_nonneg _ hq_pos.le (fun _ ↦ hp) _) _
    · have hmono : Monotone (A.indicator (1 : (E₁ → Bool) → ℝ)) := fun ω₁ ω₂ hω ↦ by
        by_cases h1 : ω₁ ∈ A
        · simp [h1, hA hω h1]
        · rw [Set.indicator_of_notMem h1]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hint := holley_integral_latticeGibbsMeasure
        (holleyDominates_extendSubgraphConfig hS hq hp η) hZ1_pos hZη_pos hmono
      have hmA : MeasurableSet A := (measurableSpace_pi_bool_eq_top (ι := E₁)).symm ▸ trivial
      rw [integral_indicator_one hmA,
        integral_latticeGibbsMeasure (fun ω₁ ↦ weightedFKWeight_nonneg _ hq_pos.le (fun _ ↦ hp) _)]
        at hint
      have hnum : (∑ ω₁ : E₁ → Bool, Wη ω₁ * A.indicator (1 : (E₁ → Bool) → ℝ) ω₁) =
          ∑ ω₁ : E₁ → Bool, A.indicator Wη ω₁ :=
        Finset.sum_congr rfl fun ω₁ _ ↦ by by_cases h1 : ω₁ ∈ A <;> simp [h1]
      change _ ≤ (∑ ω₁ : E₁ → Bool, Wη ω₁ * A.indicator (1 : (E₁ → Bool) → ℝ) ω₁) /
        (∑ ω₁ : E₁ → Bool, Wη ω₁) at hint
      rw [hnum, le_div_iff₀ hZη_pos] at hint
      exact hint
  rw [rcSetMeasure_def, rcSetMeasure_def,
    weightedFKMeasure_real_apply _ hq_pos.le (fun _ ↦ hp),
    weightedFKMeasure_real_apply _ hq_pos.le (fun _ ↦ hp),
    div_le_div_iff₀ hZ1_pos hZ2_pos,
    weightedFKPartition_def,
    ← (subgraphSplitEquiv hS).symm.sum_comp,
    ← (subgraphSplitEquiv hS).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun η _ ↦ ?_
  have hslice' := hslice η
  rw [rcSetMeasure_def, weightedFKMeasure_real_apply _ hq_pos.le (fun _ ↦ hp), div_mul_eq_mul_div,
    div_le_iff₀ hZ1_pos] at hslice'
  calc (∑ ω, A.indicator (weightedFKWeight (latticeSubgraphEnds d S₁) q fun _ ↦ p) ω) *
        ∑ ω₁ : E₁ → Bool, weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p)
          ((subgraphSplitEquiv hS).symm (ω₁, η))
    _ ≤ (∑ ω₁ : E₁ → Bool, A.indicator (fun ω₁' ↦
          weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p)
            (extendSubgraphConfig hS ω₁' η)) ω₁) *
          weightedFKPartition (latticeSubgraphEnds d S₁) q fun _ ↦ p := hslice'
    _ = (∑ ω₁ : E₁ → Bool, (restrictSubgraphConfig hS ⁻¹' A).indicator
          (weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p))
          ((subgraphSplitEquiv hS).symm (ω₁, η))) *
          weightedFKPartition (latticeSubgraphEnds d S₁) q fun _ ↦ p := by
        congr 1
        refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
        by_cases h1 : ω₁ ∈ A
        · have h2 : extendSubgraphConfig hS ω₁ η ∈ restrictSubgraphConfig hS ⁻¹' A := by
            simpa [restrict_extendSubgraphConfig] using h1
          simp [subgraphSplitEquiv, h1, h2]
        · have h2 : extendSubgraphConfig hS ω₁ η ∉ restrictSubgraphConfig hS ⁻¹' A := by
            simpa [restrict_extendSubgraphConfig] using h1
          simp [subgraphSplitEquiv, h1, h2]

end DomainMonotonicity

/-! ### Translation invariance of finite-volume connectivity -/

section FiniteVolumeTranslation

private def translateVertEquiv {d : ℕ} (S : Finset (Fin d → ℤ)) (t : Fin d → ℤ) :
    S ≃ (S.image (· + t) : Finset (Fin d → ℤ)) where
  toFun u := ⟨u.1 + t, Finset.mem_image_of_mem _ u.2⟩
  invFun v := ⟨v.1 - t, by
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp v.2
    rw [← huv, add_sub_cancel_right]
    exact hu⟩
  left_inv u := Subtype.ext (add_sub_cancel_right u.1 t)
  right_inv v := Subtype.ext (sub_add_cancel v.1 t)

private def translateEdgeEquiv {d : ℕ} (S : Finset (Fin d → ℤ)) (t : Fin d → ℤ) :
    latticeSubgraphEdges d S ≃ latticeSubgraphEdges d (S.image (· + t)) where
  toFun e := ⟨Sym2.map (translateVertEquiv S t) e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk] at he
      simp only [Sym2.map_mk, mem_latticeSubgraphEdges_mk]
      simpa [translateVertEquiv, intLatticeGraph_adj] using he⟩
  invFun e := ⟨Sym2.map (translateVertEquiv S t).symm e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_latticeSubgraphEdges_mk] at he
      simp only [Sym2.map_mk, mem_latticeSubgraphEdges_mk]
      simpa [translateVertEquiv, intLatticeGraph_adj, sub_sub_sub_cancel_right] using he⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v => simp [Sym2.map_mk]
  right_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ u v => simp [Sym2.map_mk]

/-- Translation invariance of finite-volume two-point connectivity under shifting $S$ by $t$:
$\mu_{S, p, q}(a \overset{S}{\leftrightarrow} b) =
\mu_{S + t, p, q}(a + t \overset{S + t}{\leftrightarrow} b + t)$. -/
theorem rcSetMeasure_real_conn_translate {d : ℕ} (S : Finset (Fin d → ℤ)) (t a b : Fin d → ℤ)
    {p q : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc 0 1) :
    (rcSetMeasure d S p q).real (rcSetConnEvent d S a b) =
      (rcSetMeasure d (S.image (· + t)) p q).real
        (rcSetConnEvent d (S.image (· + t)) (a + t) (b + t)) := by
  let S₂ := S.image (· + t)
  let eV := translateVertEquiv S t
  let eE := translateEdgeEquiv S t
  let eCfg : (latticeSubgraphEdges d S → Bool) ≃ (latticeSubgraphEdges d S₂ → Bool) :=
    Equiv.arrowCongr eE (Equiv.refl Bool)
  have hadj_iff (ω : latticeSubgraphEdges d S → Bool) (u v : S) :
      (multiOpenGraph (latticeSubgraphEnds d S₂) (eCfg ω)).Adj (eV u) (eV v) ↔
        (multiOpenGraph (latticeSubgraphEnds d S) ω).Adj u v := by
    simp only [multiOpenGraph_adj]
    constructor
    · rintro ⟨hne, e₂, he₂, hω⟩
      rw [latticeSubgraphEnds_apply] at he₂
      have hmap : Sym2.map eV (eE.symm e₂).1 = e₂.1 := congrArg Subtype.val (eE.apply_symm_apply e₂)
      have he₁ : (eE.symm e₂).1 = s(u, v) :=
        Sym2.map.injective eV.injective (hmap.trans (he₂.trans (Sym2.map_mk eV u v).symm))
      exact ⟨fun h ↦ hne (congrArg eV h), eE.symm e₂,
        by rwa [latticeSubgraphEnds_apply], by simpa [eCfg] using hω⟩
    · rintro ⟨hne, e₁, he₁, hω⟩
      rw [latticeSubgraphEnds_apply] at he₁
      refine ⟨fun h ↦ hne (eV.injective h), eE e₁, ?_, by simpa [eCfg] using hω⟩
      change Sym2.map eV e₁.1 = s(eV u, eV v)
      rw [he₁, Sym2.map_mk]
  have hcomp (ω : latticeSubgraphEdges d S → Bool) :
      multiComponentCount (latticeSubgraphEnds d S₂) (eCfg ω) =
        multiComponentCount (latticeSubgraphEnds d S) ω := by
    rw [multiComponentCount_def, multiComponentCount_def]
    let H₁ := multiOpenGraph (latticeSubgraphEnds d S) ω
    let H₂ := multiOpenGraph (latticeSubgraphEnds d S₂) (eCfg ω)
    let toCC : H₁.ConnectedComponent → H₂.ConnectedComponent :=
      Quot.lift (fun u ↦ H₂.connectedComponentMk (eV u)) fun u v hr ↦
        ConnectedComponent.sound (by
          rw [reachable_iff_reflTransGen] at hr
          induction hr with
          | refl => exact Reachable.refl _
          | @tail x y _ hadj ih => exact ih.trans ((hadj_iff ω x y).mpr hadj).reachable)
    let invCC : H₂.ConnectedComponent → H₁.ConnectedComponent :=
      Quot.lift (fun u ↦ H₁.connectedComponentMk (eV.symm u)) fun u v hr ↦
        ConnectedComponent.sound (by
          rw [reachable_iff_reflTransGen] at hr
          induction hr with
          | refl => exact Reachable.refl _
          | @tail x y _ hadj ih =>
            have hadj' : H₂.Adj (eV (eV.symm x)) (eV (eV.symm y)) := by
              rwa [eV.apply_symm_apply, eV.apply_symm_apply]
            exact ih.trans ((hadj_iff ω (eV.symm x) (eV.symm y)).mp hadj').reachable)
    exact (Nat.card_congr
      { toFun := toCC
        invFun := invCC
        left_inv := fun c ↦ c.ind fun u ↦ congrArg H₁.connectedComponentMk (eV.left_inv u)
        right_inv := fun c ↦ c.ind fun u ↦ congrArg H₂.connectedComponentMk (eV.right_inv u) }).symm
  have hwt (ω : latticeSubgraphEdges d S → Bool) :
      weightedFKWeight (latticeSubgraphEnds d S₂) q (fun _ ↦ p) (eCfg ω) =
        weightedFKWeight (latticeSubgraphEnds d S) q (fun _ ↦ p) ω := by
    simp only [weightedFKWeight_def, hcomp]
    congr 1
    exact (eE.prod_comp (fun e₂ : latticeSubgraphEdges d S₂ ↦
      if eCfg ω e₂ then p else 1 - p)).symm.trans
      (Finset.prod_congr rfl fun e₁ _ ↦ by simp [eCfg])
  have hpart : weightedFKPartition (latticeSubgraphEnds d S₂) q (fun _ ↦ p) =
      weightedFKPartition (latticeSubgraphEnds d S) q (fun _ ↦ p) := by
    simp only [weightedFKPartition_def]
    rw [← eCfg.sum_comp]
    exact Finset.sum_congr rfl fun ω _ ↦ hwt ω
  rw [rcSetMeasure_def, rcSetMeasure_def,
    weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp),
    weightedFKMeasure_real_apply _ hq.le (fun _ ↦ hp),
    hpart, ← eCfg.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hmem_iff : eCfg ω ∈ rcSetConnEvent d S₂ (a + t) (b + t) ↔
      ω ∈ rcSetConnEvent d S a b := by
    simp only [mem_rcSetConnEvent]
    constructor
    · rintro ⟨ha2, hb2, hr⟩
      have ha1 : a ∈ S := by simpa [S₂] using ha2
      have hb1 : b ∈ S := by simpa [S₂] using hb2
      refine ⟨ha1, hb1, ?_⟩
      have hev_a : eV.symm ⟨a + t, ha2⟩ = ⟨a, ha1⟩ := Subtype.ext (add_sub_cancel_right a t)
      have hev_b : eV.symm ⟨b + t, hb2⟩ = ⟨b, hb1⟩ := Subtype.ext (add_sub_cancel_right b t)
      rw [← hev_a, ← hev_b, reachable_iff_reflTransGen]
      rw [reachable_iff_reflTransGen] at hr
      generalize hx0 : (⟨a + t, ha2⟩ : S₂) = x₀ at hr
      generalize hy0 : (⟨b + t, hb2⟩ : S₂) = y₀ at hr
      clear hx0 hy0
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hadj ih =>
        refine ih.tail ?_
        have hadj' : (multiOpenGraph (latticeSubgraphEnds d S₂) (eCfg ω)).Adj
            (eV (eV.symm u)) (eV (eV.symm v)) := by
          rwa [eV.apply_symm_apply, eV.apply_symm_apply]
        exact (hadj_iff ω (eV.symm u) (eV.symm v)).mp hadj'
    · rintro ⟨ha1, hb1, hr⟩
      refine ⟨Finset.mem_image_of_mem _ ha1, Finset.mem_image_of_mem _ hb1, ?_⟩
      change (multiOpenGraph (latticeSubgraphEnds d S₂) (eCfg ω)).Reachable
        (eV ⟨a, ha1⟩) (eV ⟨b, hb1⟩)
      rw [reachable_iff_reflTransGen] at hr ⊢
      generalize hx0 : (⟨a, ha1⟩ : S) = x₀ at hr
      generalize hy0 : (⟨b, hb1⟩ : S) = y₀ at hr
      clear hx0 hy0
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hadj ih =>
        exact ih.tail ((hadj_iff ω u v).mpr hadj)
  by_cases h1 : ω ∈ rcSetConnEvent d S a b
  · rw [Set.indicator_of_mem (hmem_iff.mpr h1), Set.indicator_of_mem h1, hwt ω]
  · rw [Set.indicator_of_notMem (mt hmem_iff.mp h1), Set.indicator_of_notMem h1]

end FiniteVolumeTranslation

end Papers.arxiv_2012_03276
