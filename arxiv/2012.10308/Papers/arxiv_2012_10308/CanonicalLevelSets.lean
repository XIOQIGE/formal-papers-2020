module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10308.Defs

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Topological Classification of Canonical Quadratic Level and Sublevel Sets

Connectedness and connected-component characterizations of `{f < 0}`, `{f ≤ 0}`, and `{f = 0}`
for `canonicalForm1`–`canonicalForm5` (`Sep-level_20210105.tex`, `(1.4)`–`(1.8)`), formalizing
, , and .
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2012_10308

private lemma eq_zero_or_one_nonneg {a : ℝ} (ha : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases ha with rfl | rfl <;> norm_num

private lemma isPreconnected_of_empty {α : Type*} [TopologicalSpace α] {S : Set α}
    (h : ∀ x, x ∉ S) : IsPreconnected S := by
  rw [Set.eq_empty_of_forall_notMem h]; exact isPreconnected_empty

private lemma isPathConnected_of_joinedIn_to {X : Type*} [TopologicalSpace X] {S : Set X}
    (p : X) (hp : p ∈ S) (h : ∀ x ∈ S, JoinedIn S x p) : IsPathConnected S :=
  ⟨p, hp, fun x hx ↦ (h x hx).symm⟩

private lemma joinedIn_of_continuous {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X}
    (γ : ℝ → X) (hγ : Continuous γ) (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) : JoinedIn S x y :=
  ⟨⟨⟨fun t ↦ γ t, hγ.comp continuous_subtype_val⟩, h0, h1⟩, fun t ↦ hmem t t.2⟩

private noncomputable def embedInterval {n : ℕ} (a b : ℕ)
    (u : EuclideanSpace ℝ (Fin (b - a))) : Fin n → ℝ :=
  fun i ↦ if h : a ≤ (i : ℕ) ∧ (i : ℕ) < b then u ⟨(i : ℕ) - a, by omega⟩ else 0

private lemma continuous_embedInterval {n : ℕ} (a b : ℕ) :
    Continuous (embedInterval (n := n) a b) := continuous_pi fun i ↦ by
  by_cases h : a ≤ (i : ℕ) ∧ (i : ℕ) < b <;> simp only [embedInterval, h, ↓reduceDIte]
  · exact PiLp.continuous_apply 2 (fun _ : Fin (b - a) ↦ ℝ) _
  · exact continuous_const

private noncomputable def projInterval {n : ℕ} (a b : ℕ) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (b - a)) :=
  WithLp.toLp 2 fun j : Fin (b - a) ↦ if h : a + (j : ℕ) < n then x ⟨a + j, h⟩ else 0

private lemma embedInterval_projInterval {n : ℕ} (a b : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    embedInterval a b (projInterval a b x) i = if a ≤ (i : ℕ) ∧ (i : ℕ) < b then x i else 0 := by
  by_cases h : a ≤ (i : ℕ) ∧ (i : ℕ) < b
  · have hlt : a + ((i : ℕ) - a) < n := by have := i.isLt; omega
    simp only [embedInterval, projInterval, h]
    change (if h' : a + ((i : ℕ) - a) < n then x ⟨a + ((i : ℕ) - a), h'⟩ else 0) = x i
    simp only [hlt, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp only; omega))
  · simp only [embedInterval, h, ↓reduceDIte, ↓reduceIte]

private lemma sum_ite_range {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then f i else 0) =
      ∑ j : Fin (b - a), f ⟨a + (j : ℕ), by omega⟩ := by
  classical
  rw [← Finset.sum_filter]; refine Finset.sum_bij
    (fun i hi ↦ ⟨(i : ℕ) - a, by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext <| by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
      have := congrArg Fin.val h; dsimp only at *; omega)
    (fun j _ ↦ ⟨⟨a + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by simp)⟩)
    fun i hi ↦ congrArg f <| Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)

private lemma norm_sq_projInterval {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) (x : Fin n → ℝ) :
    ‖projInterval a b x‖ ^ 2 = ∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then x i ^ 2 else 0 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_ite_range hab hbn fun i ↦ x i ^ 2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have hj : a + (j : ℕ) < n := by omega
  change (if h : a + (j : ℕ) < n then x ⟨a + j, h⟩ else 0) ^ 2 = x ⟨a + j, hj⟩ ^ 2
  simp only [hj, ↓reduceDIte]

private lemma sum_ite_sq_embedInterval {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (u : EuclideanSpace ℝ (Fin (b - a))) :
    (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then embedInterval a b u i ^ 2 else 0) =
      ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_ite_range hab hbn fun i ↦ embedInterval a b u i ^ 2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have h : a ≤ a + (j : ℕ) ∧ a + (j : ℕ) < b := by omega
  simp only [embedInterval, h]; exact congrArg (fun k ↦ u k ^ 2) (Fin.ext (by dsimp only; omega))

private lemma sum_ite_sq_embedInterval_disjoint {n : ℕ} (a b c d : ℕ) (hdisj : d ≤ a ∨ b ≤ c)
    (u : EuclideanSpace ℝ (Fin (b - a))) :
    (∑ i : Fin n, if c ≤ (i : ℕ) ∧ (i : ℕ) < d then embedInterval a b u i ^ 2 else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    split_ifs <;> first | (rw [embedInterval, dite_eq_right_iff.mpr fun _ ↦ by omega]; ring) | rfl

private lemma sum_ite_sq_of_eq {n : ℕ} (q : Fin n → Prop) [DecidablePred q] (c : ℝ)
    (x y : Fin n → ℝ) (h : ∀ i, q i → y i = c * x i) :
    (∑ i : Fin n, if q i then y i ^ 2 else 0) =
      c ^ 2 * ∑ i : Fin n, if q i then x i ^ 2 else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hq <;> [(rw [h i hq]; ring); ring]

private lemma sum_ite_sq_smul {n : ℕ} (q : Fin n → Prop) [DecidablePred q] (c : ℝ)
    (x : Fin n → ℝ) :
    (∑ i : Fin n, if q i then (c • x) i ^ 2 else 0) =
      c ^ 2 * ∑ i : Fin n, if q i then x i ^ 2 else 0 :=
  sum_ite_sq_of_eq q c x (c • x) fun _ _ ↦ rfl

private lemma sum_ite_sq_single_zero {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (j : Fin n)
    (hj : ¬ p j) (c : ℝ) :
    (∑ i : Fin n, if p i then (c • Pi.single j (1 : ℝ)) i ^ 2 else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    split_ifs with h
    · have hne : i ≠ j := fun e ↦ hj (e ▸ h); simp [Pi.smul_apply, Pi.single_eq_of_ne hne]
    · rfl

private lemma isPreconnected_via_embedInterval_sphere {n : ℕ} (a b : ℕ) (hba : 2 ≤ b - a)
    {r : ℝ} (hr : 0 < r) (S : Set (Fin n → ℝ)) (hTsub : embedInterval (n := n) a b ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (b - a))) (Real.sqrt r) ⊆ S)
    (hjoin : ∀ x ∈ S, ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ f 0 = 1 ∧ g 0 = 1 ∧
      0 < ‖projInterval a b x‖ ∧ f 1 = Real.sqrt r / ‖projInterval a b x‖ ∧ g 1 = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (fun i : Fin n ↦ if a ≤ (i : ℕ) ∧ (i : ℕ) < b then f t * x i else g t * x i) ∈ S) :
    IsPreconnected S := by
  let T := embedInterval (n := n) a b ''
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (b - a))) (Real.sqrt r)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (b - a))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < b - a)
  have hTconn : IsPathConnected T :=
    (isPathConnected_sphere hrank 0 (Real.sqrt_nonneg r)).image (continuous_embedInterval a b)
  obtain ⟨y₀, hy₀⟩ := hTconn.nonempty
  refine (isPathConnected_of_joinedIn_to y₀ (hTsub hy₀) fun x hx ↦ ?_).isConnected.isPreconnected
  rcases hjoin x hx with ⟨f, g, hf, hg, hf0, hg0, hR_pos, hf1, hg1, hmem⟩
  let u := projInterval a b x; let u₁ := (Real.sqrt r / ‖u‖) • u
  have hu₁T : embedInterval a b u₁ ∈ T := ⟨u₁, by rw [mem_sphere_zero_iff_norm, norm_smul,
    Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hR_pos.ne'], rfl⟩
  let γ : ℝ → Fin n → ℝ := fun t i ↦ if a ≤ (i : ℕ) ∧ (i : ℕ) < b then f t * x i else g t * x i
  have hγ1 : γ 1 = embedInterval a b u₁ := by
    ext i; have hproj := embedInterval_projInterval (n := n) a b x i
    dsimp only [γ, embedInterval]; split_ifs with hi
    · simp only [embedInterval, hi.1, hi.2, and_self, ↓reduceDIte, ↓reduceIte] at hproj
      simp only [u₁, u, PiLp.smul_apply, smul_eq_mul, hproj, hf1]
    · simp [hg1]
  have hγc : Continuous γ := continuous_pi fun _ ↦ by
    dsimp only [γ]; split_ifs <;> [exact hf.mul continuous_const; exact hg.mul continuous_const]
  exact (joinedIn_of_continuous γ hγc (by ext i; dsimp only [γ]; split_ifs <;> simp [hf0, hg0])
    hγ1 hmem).trans ((hTconn.joinedIn _ hu₁T _ hy₀).mono hTsub)

private lemma isPreconnected_hyperboloid_eq {n : ℕ} (a b c d : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (hdisj : d ≤ a ∨ b ≤ c) (hba : 2 ≤ b - a) {r α : ℝ} (hr : 0 < r) (hα : 0 ≤ α) :
    IsPreconnected {x : Fin n → ℝ |
      (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then x i ^ 2 else 0) =
        r + α * ∑ i : Fin n, if c ≤ (i : ℕ) ∧ (i : ℕ) < d then x i ^ 2 else 0} := by
  refine isPreconnected_via_embedInterval_sphere a b hba hr _ ?_ fun x hx ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩; simp only [mem_ofPred_eq]; rw [sum_ite_sq_embedInterval a b hab hbn u,
      sum_ite_sq_embedInterval_disjoint a b c d hdisj u, mem_sphere_zero_iff_norm.mp hu,
      Real.sq_sqrt hr.le]; ring
  let Sother := ∑ i : Fin n, if c ≤ (i : ℕ) ∧ (i : ℕ) < d then x i ^ 2 else 0
  let Rsq := ∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then x i ^ 2 else 0
  have hSother : 0 ≤ Sother := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hRsq_pos : 0 < Rsq := by change Rsq = r + α * Sother at hx; nlinarith
  have hR_eq : ‖projInterval a b x‖ = Real.sqrt Rsq := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_projInterval a b hab hbn x]
  refine ⟨fun t ↦ Real.sqrt (r + α * (1 - t) ^ 2 * Sother) / Real.sqrt Rsq, fun t ↦ 1 - t,
    by fun_prop, by fun_prop, ?_, by ring, hR_eq ▸ Real.sqrt_pos.mpr hRsq_pos, ?_, by ring,
    fun t _ ↦ ?_⟩
  · dsimp only; rw [show r + α * (1 - (0 : ℝ)) ^ 2 * Sother = Rsq by
      change Rsq = r + α * Sother at hx; rw [hx]; ring, div_self (Real.sqrt_pos.mpr hRsq_pos).ne']
  · dsimp only; rw [hR_eq, show r + α * (1 - (1 : ℝ)) ^ 2 * Sother = r by ring]
  let γt : Fin n → ℝ := fun i ↦ if a ≤ (i : ℕ) ∧ (i : ℕ) < b then
    (Real.sqrt (r + α * (1 - t) ^ 2 * Sother) / Real.sqrt Rsq) * x i else (1 - t) * x i
  have hs1 := sum_ite_sq_of_eq (fun i : Fin n ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b)
    (Real.sqrt (r + α * (1 - t) ^ 2 * Sother) / Real.sqrt Rsq) x γt fun i hi ↦ by simp [γt, hi]
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hRsq_pos.le,
    div_mul_cancel₀ _ hRsq_pos.ne'] at hs1
  have hs2 := sum_ite_sq_of_eq (fun i : Fin n ↦ c ≤ (i : ℕ) ∧ (i : ℕ) < d) (1 - t) x γt
    fun i hi ↦ by dsimp only [γt]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  change (∑ i : Fin n, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then γt i ^ 2 else 0) =
    r + α * ∑ i : Fin n, if c ≤ (i : ℕ) ∧ (i : ℕ) < d then γt i ^ 2 else 0; rw [hs1, hs2]; ring

private lemma twoComponents_union {n : ℕ} (S : Set (Fin n → ℝ)) (i₀ : Fin n)
    (hne : ∀ x ∈ S, x i₀ ≠ 0) : {x | x ∈ S ∧ x i₀ < 0} ∪ {x | x ∈ S ∧ 0 < x i₀} = S :=
  Set.ext fun x ↦ ⟨fun h ↦ h.elim And.left And.left,
    fun hx ↦ (lt_or_gt_of_ne (hne x hx)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩

private lemma twoComponents_natCard {n : ℕ} (S : Set (Fin n → ℝ)) (i₀ : Fin n)
    (hne : ∀ x ∈ S, x i₀ ≠ 0) (hneg : IsConnected {x | x ∈ S ∧ x i₀ < 0})
    (hpos : IsConnected {x | x ∈ S ∧ 0 < x i₀}) : Nat.card (ConnectedComponents S) = 2 := by
  let U : Bool → Set S := fun b ↦
    if b then {x : S | 0 ≤ (x : Fin n → ℝ) i₀} else {x : S | (x : Fin n → ℝ) i₀ ≤ 0}
  have hpre : ∀ b (T : Set (Fin n → ℝ)), U b = Subtype.val ⁻¹' T → T ⊆ S → IsConnected T →
      IsConnected (U b) := fun b T heq hTS ⟨⟨x, hx⟩, _⟩ ↦ heq ▸ ⟨⟨⟨x, hTS hx⟩, hx⟩,
    (Topology.IsInducing.subtypeVal (Y := Fin n → ℝ)).isPreconnected_image.mp <| by
      rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hTS]⟩
  have hclosed : ∀ b, IsClosed (U b)
    | false => isClosed_le ((continuous_apply i₀).comp continuous_subtype_val) continuous_const
    | true => isClosed_le continuous_const ((continuous_apply i₀).comp continuous_subtype_val)
  have hdisj : Pairwise (Disjoint on U) := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first
      | exact absurd rfl h
      | exact Set.disjoint_left.mpr fun ⟨x, hx⟩ h1 h2 ↦
          hne x hx (le_antisymm (by simp_all [U]) (by simp_all [U]))
  have hunion : ⋃ b, U b = univ := by ext ⟨x, _⟩; exact ⟨fun _ ↦ mem_univ _,
    fun _ ↦ mem_iUnion.mpr ((le_total (x i₀) 0).elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩))⟩
  have hconn : ∀ b, IsConnected (U b)
    | false => hpre false {x | x ∈ S ∧ x i₀ < 0} (by ext ⟨x, hx⟩; exact
        ⟨fun h ↦ ⟨hx, lt_of_le_of_ne h (hne x hx)⟩, fun h ↦ h.2.le⟩) (fun _ h ↦ h.1) hneg
    | true => hpre true {x | x ∈ S ∧ 0 < x i₀} (by ext ⟨x, hx⟩; exact
        ⟨fun h ↦ ⟨hx, lt_of_le_of_ne h (hne x hx).symm⟩, fun h ↦ h.2.le⟩) (fun _ h ↦ h.1) hpos
  exact (TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ
    hclosed hdisj hunion hconn).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

private lemma twoComponents_not_isPreconnected {n : ℕ} (S : Set (Fin n → ℝ)) (i₀ : Fin n)
    (hne : ∀ x ∈ S, x i₀ ≠ 0) (hneg : IsConnected {x | x ∈ S ∧ x i₀ < 0})
    (hpos : IsConnected {x | x ∈ S ∧ 0 < x i₀}) : ¬ IsPreconnected S := fun hS ↦ by
  rcases hS.subset_or_subset (isOpen_lt (continuous_apply i₀) continuous_const)
      (isOpen_lt continuous_const (continuous_apply i₀)) (Set.disjoint_left.mpr
        fun _ (h1 : _ < 0) (h2 : 0 < _) ↦ lt_asymm h1 h2) (fun x hx ↦ lt_or_gt_of_ne (hne x hx))
    with hL | hR
  · obtain ⟨y, hy⟩ := hpos.nonempty; exact lt_asymm (hL hy.1) hy.2
  · obtain ⟨y, hy⟩ := hneg.nonempty; exact lt_asymm hy.2 (hR hy.1)

private lemma twoComponents_connectedComponentIn {n : ℕ} (S U V : Set (Fin n → ℝ))
    (hoU : IsOpen U) (hoV : IsOpen V) (hdj : Disjoint U V) (hsub : S ⊆ U ∪ V)
    (hU : IsConnected {x | x ∈ S ∧ x ∈ U}) {x : Fin n → ℝ} (hx : x ∈ {y | y ∈ S ∧ y ∈ U}) :
    connectedComponentIn S x = {y | y ∈ S ∧ y ∈ U} := by
  refine Subset.antisymm ?_ (hU.isPreconnected.subset_connectedComponentIn hx fun _ h ↦ h.1)
  have hleft := isPreconnected_connectedComponentIn.subset_left_of_subset_union hoU hoV hdj
    ((connectedComponentIn_subset S x).trans hsub) ⟨x, ⟨mem_connectedComponentIn hx.1, hx.2⟩⟩
  exact fun y hy ↦ ⟨connectedComponentIn_subset S x hy, hleft hy⟩

private lemma twoComponents_component_neg {n : ℕ} (S : Set (Fin n → ℝ)) (i₀ : Fin n)
    (hne : ∀ x ∈ S, x i₀ ≠ 0) (hneg : IsConnected {x | x ∈ S ∧ x i₀ < 0}) {x : Fin n → ℝ}
    (hx : x ∈ {y | y ∈ S ∧ y i₀ < 0}) : connectedComponentIn S x = {y | y ∈ S ∧ y i₀ < 0} :=
  twoComponents_connectedComponentIn S _ _ (isOpen_lt (continuous_apply i₀) continuous_const)
    (isOpen_lt continuous_const (continuous_apply i₀)) (Set.disjoint_left.mpr
      fun _ (h1 : _ < 0) (h2 : 0 < _) ↦ lt_asymm h1 h2) (fun y hy ↦ lt_or_gt_of_ne (hne y hy))
    hneg hx

private lemma twoComponents_component_pos {n : ℕ} (S : Set (Fin n → ℝ)) (i₀ : Fin n)
    (hne : ∀ x ∈ S, x i₀ ≠ 0) (hpos : IsConnected {x | x ∈ S ∧ 0 < x i₀}) {x : Fin n → ℝ}
    (hx : x ∈ {y | y ∈ S ∧ 0 < y i₀}) : connectedComponentIn S x = {y | y ∈ S ∧ 0 < y i₀} :=
  twoComponents_connectedComponentIn S _ _ (isOpen_lt continuous_const (continuous_apply i₀))
    (isOpen_lt (continuous_apply i₀) continuous_const) (Set.disjoint_left.mpr
      fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h2 h1)
    (fun y hy ↦ (lt_or_gt_of_ne (hne y hy)).symm) hpos hx

private lemma isConnected_canonicalForm1_neg_of_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (P : ℝ → Prop)
    (hpos : IsConnected {x : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ x) ∧ 0 < x ⟨0, hn⟩}) :
    IsConnected {x : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ x) ∧ x ⟨0, hn⟩ < 0} := by
  have himg : Neg.neg '' {x : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ x) ∧ 0 < x ⟨0, hn⟩} =
      {x : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ x) ∧ x ⟨0, hn⟩ < 0} := by
    ext x; simp only [mem_image, mem_ofPred_eq, canonicalForm1_apply]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨by simpa using hy.1, by simp [hy.2]⟩,
      fun hx ↦ ⟨-x, ⟨by simpa using hx.1, by simp [hx.2]⟩, neg_neg x⟩⟩
  exact himg ▸ hpos.image _ continuous_neg.continuousOn

private lemma canonicalForm1_k1_eval {n m : ℕ} (δ θ : ℝ) (hn : 0 < n) (x : Fin n → ℝ) :
    canonicalForm1 n 1 m δ θ x = -(x ⟨0, hn⟩) ^ 2 +
      δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) + θ := by
  rw [canonicalForm1_apply, show (∑ i : Fin n, if (i : ℕ) < 1 then x i ^ 2 else 0) =
      x ⟨0, hn⟩ ^ 2 by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)] <;> simp only [Nat.zero_lt_one, ↓reduceIte,
      Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    exact fun i _ hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Nat.lt_one_iff.mp h) fun e ↦ hi (Fin.ext e)]

private lemma canonicalForm1_k1_eval_single {n m : ℕ} (δ θ c : ℝ) (hn : 0 < n) :
    canonicalForm1 n 1 m δ θ (c • Pi.single ⟨0, hn⟩ 1) = -c ^ 2 + θ := by
  rw [canonicalForm1_k1_eval _ _ hn, sum_ite_sq_single_zero
    (fun i : Fin n ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < m) ⟨0, hn⟩ (by simp) c]
  simp [Pi.smul_apply, Pi.single_eq_same]

private lemma canonicalForm1_k1_ne_zero (n m : ℕ) (δ θ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1)
    {P : ℝ → Prop} (hP : ∀ y, P y → y < θ ∨ (θ = 1 ∧ y ≤ 0)) :
    ∀ x ∈ {y : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ y)}, x ⟨0, hn⟩ ≠ 0 := fun x hx h0 ↦ by
  have hsq : 0 ≤ ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hδ0 := eq_zero_or_one_nonneg hδ; have hfx := hP _ hx
  rw [canonicalForm1_k1_eval _ _ hn, h0] at hfx; rcases hfx with hlt | ⟨rfl, hle⟩ <;> nlinarith

private lemma canonicalForm1_k0_isPreconnected {n m : ℕ} {δ θ : ℝ} (hδ : 0 ≤ δ) {P : ℝ → Prop}
    (hP : ∀ y, θ ≤ y → ¬ P y) :
    IsPreconnected {x : Fin n → ℝ | P (canonicalForm1 n 0 m δ θ x)} :=
  isPreconnected_of_empty fun x hx ↦ hP _ (by
    have hpos : 0 ≤ ∑ i : Fin n, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    rw [canonicalForm1_apply]; simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero,
      neg_zero, zero_add]; nlinarith) hx

private lemma isPreconnected_canonicalForm1_ge_two {n k m : ℕ} {δ θ : ℝ} (hk2 : 2 ≤ k)
    (hk : k ≤ m) (hm : m ≤ n) (hδ0 : 0 ≤ δ) (hθ4 : θ < 4) (P : ℝ → Prop)
    (hP_mono : ∀ {a b}, a ≤ b → P b → P a) (hP_neg : ∀ {a}, a < 0 → P a)
    (hP_nonpos : ∀ {a}, P a → a ≤ 0)
    (hP_pos : ∀ {R Sother : ℝ}, 0 ≤ R → 0 ≤ Sother → P (-R ^ 2 + δ * Sother + θ) → 0 < R) :
    IsPreconnected {x : Fin n → ℝ | P (canonicalForm1 n k m δ θ x)} := by
  refine isPreconnected_via_embedInterval_sphere 0 k (by omega) (r := 4) (by norm_num) _
    ?_ fun x hx ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩; refine hP_neg ?_
    have heq := sum_ite_sq_embedInterval (n := n) 0 k (Nat.zero_le k) (hk.trans hm) u
    simp only [Nat.zero_le, true_and, mem_sphere_zero_iff_norm.mp hu,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)] at heq
    rw [canonicalForm1_apply, heq, sum_ite_sq_embedInterval_disjoint 0 k k m (Or.inr le_rfl) u]
    linarith
  have hxP : P (canonicalForm1 n k m δ θ x) := hx; let R := ‖projInterval 0 k x‖
  let Sother := ∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0
  have hRsq : R ^ 2 = ∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0 := by
    simpa only [Nat.zero_le, true_and] using
      norm_sq_projInterval 0 k (Nat.zero_le k) (hk.trans hm) x
  have hSother : 0 ≤ Sother := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hfx : canonicalForm1 n k m δ θ x = -R ^ 2 + δ * Sother + θ := by
    rw [canonicalForm1_apply, hRsq]
  have hR_pos : 0 < R := hP_pos (norm_nonneg _) hSother (hfx ▸ hxP)
  refine ⟨fun t ↦ 1 - t + t * (2 / R), fun t ↦ 1 - t, by fun_prop, by fun_prop, by ring,
    by ring, hR_pos, ?_, by ring, fun t ht ↦ ?_⟩
  · dsimp only; rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring
  let γt : Fin n → ℝ := fun i ↦
    if 0 ≤ (i : ℕ) ∧ (i : ℕ) < k then (1 - t + t * (2 / R)) * x i else (1 - t) * x i
  have hs1 := sum_ite_sq_of_eq (fun i : Fin n ↦ (i : ℕ) < k) (1 - t + t * (2 / R)) x γt
    fun i hi ↦ by simp [γt, hi]
  rw [← hRsq, ← mul_pow, show (1 - t + t * (2 / R)) * R = (1 - t) * R + 2 * t by
    field_simp [hR_pos.ne']] at hs1
  have hs2 := sum_ite_sq_of_eq (fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m) (1 - t) x γt
    fun i hi ↦ by dsimp only [γt]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  change P (canonicalForm1 n k m δ θ γt); rw [canonicalForm1_apply, hs1, hs2]
  rcases le_or_gt R 2 with _ | _
  · have : R ≤ (1 - t) * R + 2 * t := by nlinarith [ht.1, ht.2]
    have : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hSother this) hδ0
    exact hP_mono (by nlinarith [hR_pos]) (hfx ▸ hxP)
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [show -((1 - (0 : ℝ)) * R + 2 * 0) ^ 2 + δ * ((1 - 0) ^ 2 * Sother) + θ =
        -R ^ 2 + δ * Sother + θ by ring]; exact hfx ▸ hxP
    · have hid : -((1 - t) * R + 2 * t) ^ 2 + δ * ((1 - t) ^ 2 * Sother) + θ = (1 - t) ^ 2 *
          (-R ^ 2 + δ * Sother + θ) + t * (2 - t) * (θ - 4) - 4 * t * (1 - t) * (R - 2) := by ring
      have h1 : (1 - t) ^ 2 * (-R ^ 2 + δ * Sother + θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hP_nonpos (hfx ▸ hxP))
      have h2 : t * (2 - t) * (θ - 4) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos ht0 (by linarith [ht.2])) (by linarith)
      have h3 : 0 ≤ 4 * t * (1 - t) * (R - 2) :=
        mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ht.2)) (by linarith)
      rw [hid]; exact hP_neg (by linarith)

private lemma isPreconnected_canonicalForm1_theta_zero (n k m : ℕ) (δ : ℝ) (P : ℝ → Prop)
    (h0 : P 0) (hscale : ∀ s a, P a → P (s ^ 2 * a)) :
    IsPreconnected {x : Fin n → ℝ | P (canonicalForm1 n k m δ 0 x)} := by
  refine (isPathConnected_of_joinedIn_to 0 (by simpa [canonicalForm1_apply] using h0)
      fun x hx ↦ joinedIn_of_continuous (fun t ↦ (1 - t) • x) (by fun_prop) (by simp) (by simp)
      fun t _ ↦ ?_).isConnected.isPreconnected
  change P (canonicalForm1 n k m δ 0 ((1 - t) • x))
  rw [show canonicalForm1 n k m δ 0 ((1 - t) • x) = (1 - t) ^ 2 * canonicalForm1 n k m δ 0 x by
    rw [canonicalForm1_apply, canonicalForm1_apply, sum_ite_sq_smul, sum_ite_sq_smul]; ring]
  exact hscale (1 - t) _ hx

private lemma canonicalForm1_k1_ray_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n) (hθ : θ = 0 ∨ θ = 1)
    (P : ℝ → Prop) (hP4 : P (-4 + θ))
    (hPcomb : ∀ {u v w a b c : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 < u + v → P a → b < 0 → c < 0 →
      P (u * a + v * b + w * c))
    (hx1 : ∀ x₀ Spos : ℝ, 0 < x₀ → 0 ≤ Spos → P (-x₀ ^ 2 + δ * Spos + θ) → -2 * x₀ + θ < 0) :
    IsConnected {x : Fin n → ℝ | P (canonicalForm1 n 1 m δ θ x) ∧ 0 < x ⟨0, hn⟩} := by
  let p : Fin n → ℝ := (2 : ℝ) • Pi.single ⟨0, hn⟩ 1
  have hpS : P (canonicalForm1 n 1 m δ θ p) ∧ 0 < p ⟨0, hn⟩ :=
    ⟨by rw [canonicalForm1_k1_eval_single, show -(2 : ℝ) ^ 2 + θ = -4 + θ by ring]; exact hP4,
      by simp [p]⟩
  refine (isPathConnected_of_joinedIn_to p hpS fun x hx ↦ joinedIn_of_continuous
    (fun t ↦ (1 - t) • x + t • p) (by fun_prop) (by simp) (by simp) fun t ht ↦ ?_).isConnected
  let γ : Fin n → ℝ := (1 - t) • x + t • p
  have h0 : γ ⟨0, hn⟩ = (1 - t) * x ⟨0, hn⟩ + 2 * t := by
    simp [γ, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · let Spos := ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0
    have hSpos : 0 ≤ Spos := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hsum := sum_ite_sq_of_eq (fun i : Fin n ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < m) (1 - t) x γ
      fun i hi ↦ by have hne : i ≠ ⟨0, hn⟩ := fun h ↦ (by simp [h] at hi); simp [γ, p, hne]
    have hfx := hx.1; rw [canonicalForm1_k1_eval _ _ hn] at hfx
    change P (canonicalForm1 n 1 m δ θ γ)
    rw [show canonicalForm1 n 1 m δ θ γ = (1 - t) ^ 2 * (-x ⟨0, hn⟩ ^ 2 + δ * Spos + θ) +
        t ^ 2 * (-4 + θ) + (2 * t * (1 - t)) * (-2 * x ⟨0, hn⟩ + θ) by
      rw [canonicalForm1_k1_eval _ _ hn, h0, hsum]; ring]
    exact hPcomb (sq_nonneg _) (sq_nonneg _) (mul_nonneg (by linarith [ht.1])
      (sub_nonneg.mpr ht.2)) (by nlinarith [sq_nonneg (1 - 2 * t)]) hfx
      (by rcases hθ with rfl | rfl <;> norm_num) (hx1 _ _ hx.2 hSpos hfx)
  · change 0 < γ ⟨0, hn⟩; rw [h0]; exact (eq_or_lt_of_le ht.1).elim
      (fun h ↦ by subst h; simpa using hx.2) fun _ ↦ by nlinarith [ht.1, ht.2, hx.2]

private lemma c1_lt_ne {n m : ℕ} {δ θ : ℝ} (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1)
    (hθ : θ = 0 ∨ θ = 1) :
    ∀ x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0}, x ⟨0, hn⟩ ≠ 0 :=
  canonicalForm1_k1_ne_zero n m δ θ hn hδ fun _ h ↦
    Or.inl (lt_of_lt_of_le h (eq_zero_or_one_nonneg hθ))

private lemma c1_le_ne {n m : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    ∀ x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0}, x ⟨0, hn⟩ ≠ 0 :=
  canonicalForm1_k1_ne_zero n m δ 1 hn hδ fun _ h ↦ Or.inr ⟨rfl, h⟩

private lemma c1_eq_ne {n m : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    ∀ x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0}, x ⟨0, hn⟩ ≠ 0 :=
  canonicalForm1_k1_ne_zero n m δ 1 hn hδ fun _ h ↦ Or.inr ⟨rfl, le_of_eq h⟩

/-- If `k ≠ 1`, then `{x | canonicalForm1 n k m δ θ x < 0}` is preconnected. -/
theorem isPreconnected_canonicalForm1_lt_of_ne_one (n k m : ℕ) (δ θ : ℝ)
    (hk : k ≤ m) (hm : m ≤ n) (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) (hk1 : k ≠ 1) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm1 n k m δ θ x < 0} := by
  have hδ0 := eq_zero_or_one_nonneg hδ; have hθ0 := eq_zero_or_one_nonneg hθ
  have hθ4 : θ < 4 := hθ.elim (fun h ↦ h ▸ by norm_num) (fun h ↦ h ▸ by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact canonicalForm1_k0_isPreconnected hδ0 fun _ h ↦ not_lt_of_ge (hθ0.trans h)
  · exact isPreconnected_canonicalForm1_ge_two (by omega) hk hm hδ0 hθ4 (· < 0)
      (fun h1 h2 ↦ lt_of_le_of_lt h1 h2) (fun h ↦ h) le_of_lt fun {R S} hR hS h ↦
      lt_of_le_of_ne hR fun h0 ↦ by rw [← h0] at h; have := mul_nonneg hδ0 hS; linarith

/-- The positive `x₀` branch of `{x | canonicalForm1 n 1 m δ θ x < 0}` is connected. -/
theorem isConnected_canonicalForm1_lt_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ 0 < x ⟨0, hn⟩} :=
  canonicalForm1_k1_ray_pos n m δ θ hn hθ (· < 0) (by rcases hθ with rfl | rfl <;> norm_num)
    (fun hu _ _ _ _ _ _ ↦ by rcases eq_or_lt_of_le hu with rfl | _ <;> nlinarith)
    fun _ _ _ hS hfx ↦ by have hδ0 := eq_zero_or_one_nonneg hδ; rcases hθ with rfl | rfl <;>
      [linarith; (by_contra! h; nlinarith [mul_nonneg hδ0 hS])]

/-- The negative `x₀` branch of `{x | canonicalForm1 n 1 m δ θ x < 0}` is connected. -/
theorem isConnected_canonicalForm1_lt_neg (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ x ⟨0, hn⟩ < 0} :=
  isConnected_canonicalForm1_neg_of_pos n m δ θ hn (· < 0)
    (isConnected_canonicalForm1_lt_pos n m δ θ hn hδ hθ)

/-- The two branches of `{x | canonicalForm1 n 1 m δ θ x < 0}` are disjoint. -/
theorem disjoint_canonicalForm1_lt_neg_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n) :
    Disjoint {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ x ⟨0, hn⟩ < 0}
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ 0 < x ⟨0, hn⟩} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- `{x | canonicalForm1 n 1 m δ θ x < 0}` is the union of its negative and positive branches. -/
theorem union_canonicalForm1_lt_neg_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) :
    {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ x ⟨0, hn⟩ < 0} ∪
        {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0 ∧ 0 < x ⟨0, hn⟩} =
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0} :=
  twoComponents_union _ ⟨0, hn⟩ (c1_lt_ne hn hδ hθ)

/-- `{x | canonicalForm1 n 1 m δ θ x < 0}` has exactly two connected components. -/
theorem natCard_connectedComponents_canonicalForm1_lt (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0}) = 2 :=
  twoComponents_natCard _ ⟨0, hn⟩ (c1_lt_ne hn hδ hθ) (isConnected_canonicalForm1_lt_neg n m δ θ
    hn hδ hθ) (isConnected_canonicalForm1_lt_pos n m δ θ hn hδ hθ)

/-- `{x | canonicalForm1 n 1 m δ θ x < 0}` is disconnected when `0 < n`. -/
theorem not_isPreconnected_canonicalForm1_lt (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) :
    ¬ IsPreconnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ θ x < 0} :=
  twoComponents_not_isPreconnected _ ⟨0, hn⟩ (c1_lt_ne hn hδ hθ)
    (isConnected_canonicalForm1_lt_neg n m δ θ hn hδ hθ)
    (isConnected_canonicalForm1_lt_pos n m δ θ hn hδ hθ)

/-- The connected component in `{canonicalForm1 n 1 m δ θ < 0}` of a point with `x₀ < 0`. -/
theorem connectedComponentIn_canonicalForm1_lt_of_neg (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0 ∧ y ⟨0, hn⟩ < 0}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0 ∧ y ⟨0, hn⟩ < 0} :=
  twoComponents_component_neg _ ⟨0, hn⟩ (c1_lt_ne hn hδ hθ)
    (isConnected_canonicalForm1_lt_neg n m δ θ hn hδ hθ) hx

/-- The connected component in `{canonicalForm1 n 1 m δ θ < 0}` of a point with `0 < x₀`. -/
theorem connectedComponentIn_canonicalForm1_lt_of_pos (n m : ℕ) (δ θ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0 ∧ 0 < y ⟨0, hn⟩}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ θ y < 0 ∧ 0 < y ⟨0, hn⟩} :=
  twoComponents_component_pos _ ⟨0, hn⟩ (c1_lt_ne hn hδ hθ)
    (isConnected_canonicalForm1_lt_pos n m δ θ hn hδ hθ) hx

/-- If `¬ (k = 1 ∧ θ = 1)`, then `{x | canonicalForm1 n k m δ θ x ≤ 0}` is preconnected. -/
theorem isPreconnected_canonicalForm1_le_of_not (n k m : ℕ) (δ θ : ℝ) (hk : k ≤ m) (hm : m ≤ n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) (hne : ¬ (k = 1 ∧ θ = 1)) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm1 n k m δ θ x ≤ 0} := by
  have hδ0 := eq_zero_or_one_nonneg hδ
  rcases hθ with rfl | rfl
  · exact isPreconnected_canonicalForm1_theta_zero n k m δ (· ≤ 0) le_rfl
      fun s _ h ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h
  · have hk1 : k ≠ 1 := fun h ↦ hne ⟨h, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact canonicalForm1_k0_isPreconnected hδ0
        fun _ h ↦ not_le_of_gt (lt_of_lt_of_le zero_lt_one h)
    · exact isPreconnected_canonicalForm1_ge_two (by omega) hk hm hδ0 (by norm_num) (· ≤ 0)
        (fun h1 h2 ↦ le_trans h1 h2) le_of_lt (fun h ↦ h) fun {R S} hR hS h ↦
        lt_of_le_of_ne hR fun h0 ↦ by rw [← h0] at h; have := mul_nonneg hδ0 hS; linarith

/-- The positive `x₀` branch of `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` is connected. -/
theorem isConnected_canonicalForm1_le_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ 0 < x ⟨0, hn⟩} :=
  canonicalForm1_k1_ray_pos n m δ 1 hn (Or.inr rfl) (· ≤ 0) (by norm_num)
    (fun _ _ _ _ _ _ _ ↦ by nlinarith) fun _ _ _ hS hfx ↦ by
      have hδ0 := eq_zero_or_one_nonneg hδ; by_contra! h; nlinarith [mul_nonneg hδ0 hS]

/-- The negative `x₀` branch of `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` is connected. -/
theorem isConnected_canonicalForm1_le_neg (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ x ⟨0, hn⟩ < 0} :=
  isConnected_canonicalForm1_neg_of_pos n m δ 1 hn (· ≤ 0)
    (isConnected_canonicalForm1_le_pos n m δ hn hδ)

/-- The two branches of `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` are disjoint. -/
theorem disjoint_canonicalForm1_le_neg_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) :
    Disjoint {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ x ⟨0, hn⟩ < 0}
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ 0 < x ⟨0, hn⟩} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` is the union of its negative and positive branches. -/
theorem union_canonicalForm1_le_neg_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ x ⟨0, hn⟩ < 0} ∪
        {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0 ∧ 0 < x ⟨0, hn⟩} =
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0} :=
  twoComponents_union _ ⟨0, hn⟩ (c1_le_ne hn hδ)

/-- `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` has exactly two connected components. -/
theorem natCard_connectedComponents_canonicalForm1_le (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0}) = 2 :=
  twoComponents_natCard _ ⟨0, hn⟩ (c1_le_ne hn hδ)
    (isConnected_canonicalForm1_le_neg n m δ hn hδ)
    (isConnected_canonicalForm1_le_pos n m δ hn hδ)

/-- `{x | canonicalForm1 n 1 m δ 1 x ≤ 0}` is disconnected when `0 < n`. -/
theorem not_isPreconnected_canonicalForm1_le (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) :
    ¬ IsPreconnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x ≤ 0} :=
  twoComponents_not_isPreconnected _ ⟨0, hn⟩ (c1_le_ne hn hδ)
    (isConnected_canonicalForm1_le_neg n m δ hn hδ)
    (isConnected_canonicalForm1_le_pos n m δ hn hδ)

/-- The connected component in `{canonicalForm1 n 1 m δ 1 ≤ 0}` of a point with `x₀ < 0`. -/
theorem connectedComponentIn_canonicalForm1_le_of_neg (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ y ⟨0, hn⟩ < 0}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ y ⟨0, hn⟩ < 0} :=
  twoComponents_component_neg _ ⟨0, hn⟩ (c1_le_ne hn hδ)
    (isConnected_canonicalForm1_le_neg n m δ hn hδ) hx

/-- The connected component in `{canonicalForm1 n 1 m δ 1 ≤ 0}` of a point with `0 < x₀`. -/
theorem connectedComponentIn_canonicalForm1_le_of_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ 0 < y ⟨0, hn⟩}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y ≤ 0 ∧ 0 < y ⟨0, hn⟩} :=
  twoComponents_component_pos _ ⟨0, hn⟩ (c1_le_ne hn hδ)
    (isConnected_canonicalForm1_le_pos n m δ hn hδ) hx

/-- If `¬ (k = 1 ∧ θ = 1)`, then `{x | canonicalForm1 n k m δ θ x = 0}` is preconnected. -/
theorem isPreconnected_canonicalForm1_eq_of_not (n k m : ℕ) (δ θ : ℝ) (hk : k ≤ m) (hm : m ≤ n)
    (hδ : δ = 0 ∨ δ = 1) (hθ : θ = 0 ∨ θ = 1) (hne : ¬ (k = 1 ∧ θ = 1)) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm1 n k m δ θ x = 0} := by
  have hδ0 := eq_zero_or_one_nonneg hδ
  rcases hθ with rfl | rfl
  · exact isPreconnected_canonicalForm1_theta_zero n k m δ (· = 0) rfl
      fun _ _ h ↦ by rw [h, mul_zero]
  · have hk1 : k ≠ 1 := fun h ↦ hne ⟨h, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact canonicalForm1_k0_isPreconnected hδ0 fun _ h ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one h)
    · have heq : {x : Fin n → ℝ | canonicalForm1 n k m δ 1 x = 0} = {x : Fin n → ℝ |
          (∑ i : Fin n, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < k then x i ^ 2 else 0) = 1 + δ * ∑ i : Fin n,
            if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0} := by
        ext x; simp only [mem_ofPred_eq, canonicalForm1_apply, Nat.zero_le, true_and]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]; exact isPreconnected_hyperboloid_eq 0 k k m (Nat.zero_le k) (hk.trans hm)
        (Or.inr le_rfl) (by omega) zero_lt_one hδ0

/-- The positive `x₀` branch of `{x | canonicalForm1 n 1 m δ 1 x = 0}` is connected. -/
theorem isConnected_canonicalForm1_eq_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ 0 < x ⟨0, hn⟩} := by
  have hδ0 := eq_zero_or_one_nonneg hδ; let p : Fin n → ℝ := (1 : ℝ) • Pi.single ⟨0, hn⟩ 1
  have hpS : canonicalForm1 n 1 m δ 1 p = 0 ∧ 0 < p ⟨0, hn⟩ :=
    ⟨by rw [canonicalForm1_k1_eval_single]; norm_num, by simp [p]⟩
  refine (isPathConnected_of_joinedIn_to p hpS fun x hx ↦ ?_).isConnected
  let Spos := ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0
  have hSpos : 0 ≤ Spos := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  let γ : ℝ → Fin n → ℝ := fun t i ↦
    if i = ⟨0, hn⟩ then Real.sqrt (1 + δ * (1 - t) ^ 2 * Spos) else (1 - t) * x i
  have hγ0 : γ 0 = x := by
    ext i; by_cases hi : i = ⟨0, hn⟩
    · subst hi; have hfx := hx.1; rw [canonicalForm1_k1_eval _ _ hn] at hfx
      have hsq : x ⟨0, hn⟩ ^ 2 = 1 + δ * Spos := by
        change -(x ⟨0, hn⟩) ^ 2 + δ * Spos + 1 = 0 at hfx; linarith
      simp only [γ, ↓reduceIte, sub_zero, one_pow, mul_one, ← hsq, Real.sqrt_sq hx.2.le]
    · simp [γ, hi]
  refine joinedIn_of_continuous γ (continuous_pi fun i ↦ by
      by_cases hi : i = ⟨0, hn⟩ <;> simp only [γ, hi, ↓reduceIte] <;> fun_prop)
    hγ0 (by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [γ, p, hi]) fun t _ ↦ ?_
  have harg : 0 < 1 + δ * (1 - t) ^ 2 * Spos := by
    nlinarith [mul_nonneg hδ0 (mul_nonneg (sq_nonneg (1 - t)) hSpos)]
  refine ⟨?_, by simp [γ, Real.sqrt_pos.mpr harg]⟩
  have hsum := sum_ite_sq_of_eq (fun i : Fin n ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < m) (1 - t) x (γ t)
    fun i hi ↦ by have hne : i ≠ ⟨0, hn⟩ := fun h ↦ (by simp [h] at hi); simp [γ, hne]
  rw [canonicalForm1_k1_eval _ _ hn]; simp only [γ, ↓reduceIte, Real.sq_sqrt harg.le, hsum]; ring

/-- The negative `x₀` branch of `{x | canonicalForm1 n 1 m δ 1 x = 0}` is connected. -/
theorem isConnected_canonicalForm1_eq_neg (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    IsConnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ x ⟨0, hn⟩ < 0} :=
  isConnected_canonicalForm1_neg_of_pos n m δ 1 hn (· = 0)
    (isConnected_canonicalForm1_eq_pos n m δ hn hδ)

/-- The two branches of `{x | canonicalForm1 n 1 m δ 1 x = 0}` are disjoint. -/
theorem disjoint_canonicalForm1_eq_neg_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) :
    Disjoint {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ x ⟨0, hn⟩ < 0}
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ 0 < x ⟨0, hn⟩} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2

/-- `{x | canonicalForm1 n 1 m δ 1 x = 0}` is the union of its negative and positive branches. -/
theorem union_canonicalForm1_eq_neg_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : δ = 0 ∨ δ = 1) :
    {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ x ⟨0, hn⟩ < 0} ∪
        {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0 ∧ 0 < x ⟨0, hn⟩} =
      {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0} :=
  twoComponents_union _ ⟨0, hn⟩ (c1_eq_ne hn hδ)

/-- `{x | canonicalForm1 n 1 m δ 1 x = 0}` has exactly two connected components. -/
theorem natCard_connectedComponents_canonicalForm1_eq (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) :
    Nat.card (ConnectedComponents {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0}) = 2 :=
  twoComponents_natCard _ ⟨0, hn⟩ (c1_eq_ne hn hδ)
    (isConnected_canonicalForm1_eq_neg n m δ hn hδ)
    (isConnected_canonicalForm1_eq_pos n m δ hn hδ)

/-- `{x | canonicalForm1 n 1 m δ 1 x = 0}` is disconnected when `0 < n`. -/
theorem not_isPreconnected_canonicalForm1_eq (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) :
    ¬ IsPreconnected {x : Fin n → ℝ | canonicalForm1 n 1 m δ 1 x = 0} :=
  twoComponents_not_isPreconnected _ ⟨0, hn⟩ (c1_eq_ne hn hδ)
    (isConnected_canonicalForm1_eq_neg n m δ hn hδ)
    (isConnected_canonicalForm1_eq_pos n m δ hn hδ)

/-- The connected component in `{canonicalForm1 n 1 m δ 1 = 0}` of a point with `x₀ < 0`. -/
theorem connectedComponentIn_canonicalForm1_eq_of_neg (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0 ∧ y ⟨0, hn⟩ < 0}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0 ∧ y ⟨0, hn⟩ < 0} :=
  twoComponents_component_neg _ ⟨0, hn⟩ (c1_eq_ne hn hδ)
    (isConnected_canonicalForm1_eq_neg n m δ hn hδ) hx

/-- The connected component in `{canonicalForm1 n 1 m δ 1 = 0}` of a point with `0 < x₀`. -/
theorem connectedComponentIn_canonicalForm1_eq_of_pos (n m : ℕ) (δ : ℝ) (hn : 0 < n)
    (hδ : δ = 0 ∨ δ = 1) {x : Fin n → ℝ}
    (hx : x ∈ {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0 ∧ 0 < y ⟨0, hn⟩}) :
    connectedComponentIn {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0} x =
      {y : Fin n → ℝ | canonicalForm1 n 1 m δ 1 y = 0 ∧ 0 < y ⟨0, hn⟩} :=
  twoComponents_component_pos _ ⟨0, hn⟩ (c1_eq_ne hn hδ)
    (isConnected_canonicalForm1_eq_pos n m δ hn hδ) hx

private lemma isPreconnected_canonicalForm2_sublevel (n k m : ℕ) (δ : ℝ) (P : ℝ → Prop)
    (h0 : P (-1)) (hmono : ∀ {a b}, a ≤ b → P b → P a) (hneg : ∀ {a}, a < 0 → P a) :
    IsPreconnected {x : Fin n → ℝ | P (canonicalForm2 n k m δ x)} := by
  refine (isPathConnected_of_joinedIn_to 0 (by simpa [canonicalForm2_apply] using h0)
      fun x hx ↦ joinedIn_of_continuous (fun t ↦ (1 - t) • x) (by fun_prop) (by simp) (by simp)
      fun t ht ↦ ?_).isConnected.isPreconnected
  change P (canonicalForm2 n k m δ ((1 - t) • x))
  rw [show canonicalForm2 n k m δ ((1 - t) • x) = (1 - t) ^ 2 * (canonicalForm2 n k m δ x + 1) - 1
    by rw [canonicalForm2_apply, canonicalForm2_apply, sum_ite_sq_smul, sum_ite_sq_smul]; ring]
  rcases le_or_gt (canonicalForm2 n k m δ x + 1) 0 with hle | _
  · exact hneg (by have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - t)) hle; linarith)
  · have := mul_le_of_le_one_left (by linarith : 0 ≤ canonicalForm2 n k m δ x + 1)
      (by nlinarith [ht.1, ht.2] : (1 - t) ^ 2 ≤ 1)
    exact hmono (by linarith) hx

/-- `{x | canonicalForm2 n k m δ x < 0}` is always preconnected (star-shaped at `0`). -/
theorem isPreconnected_canonicalForm2_lt (n k m : ℕ) (δ : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm2 n k m δ x < 0} :=
  isPreconnected_canonicalForm2_sublevel n k m δ (· < 0) (by norm_num)
    (fun h1 h2 ↦ lt_of_le_of_lt h1 h2) fun h ↦ h

/-- `{x | canonicalForm2 n k m δ x ≤ 0}` is always preconnected (star-shaped at `0`). -/
theorem isPreconnected_canonicalForm2_le (n k m : ℕ) (δ : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm2 n k m δ x ≤ 0} :=
  isPreconnected_canonicalForm2_sublevel n k m δ (· ≤ 0) (by norm_num)
    (fun h1 h2 ↦ le_trans h1 h2) le_of_lt

/-- If `δ = 0 ∨ m ≠ k + 1`, then `{x | canonicalForm2 n k m δ x = 0}` is preconnected. -/
theorem isPreconnected_canonicalForm2_eq_of_ne (n k m : ℕ) (δ : ℝ)
    (hk : k ≤ m) (hm : m ≤ n) (hδ : δ = 0 ∨ δ = 1) (hne : δ = 0 ∨ m ≠ k + 1) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm2 n k m δ x = 0} := by
  rcases hδ with rfl | rfl
  · refine isPreconnected_of_empty fun x hx ↦ ?_
    change canonicalForm2 n k m 0 x = 0 at hx; rw [canonicalForm2_apply, zero_mul, add_zero] at hx
    have : 0 ≤ ∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    linarith
  · have hne' : m ≠ k + 1 := hne.resolve_left (by norm_num)
    rcases eq_or_lt_of_le hk with rfl | hlt
    · refine isPreconnected_of_empty fun x hx ↦ ?_
      change canonicalForm2 n k k 1 x = 0 at hx; rw [canonicalForm2_apply, one_mul] at hx
      have h0 : (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < k then x i ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by split_ifs with h <;> [omega; rfl]
      have : 0 ≤ ∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith
    · have heq : {x : Fin n → ℝ | canonicalForm2 n k m 1 x = 0} = {x : Fin n → ℝ |
          (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) = 1 + 1 * ∑ i : Fin n,
            if 0 ≤ (i : ℕ) ∧ (i : ℕ) < k then x i ^ 2 else 0} := by
        ext x; simp only [mem_ofPred_eq, canonicalForm2_apply, Nat.zero_le, true_and, one_mul]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]; exact isPreconnected_hyperboloid_eq k m 0 k hk hm (Or.inl le_rfl) (by omega)
        zero_lt_one zero_le_one

private lemma canonicalForm3_quad_scale (n k m : ℕ) (δ c : ℝ) (hk : k ≤ m) (x y : Fin n → ℝ)
    (h : ∀ i : Fin n, (i : ℕ) < m → y i = c * x i) :
    -(∑ i : Fin n, if (i : ℕ) < k then y i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then y i ^ 2 else 0) =
      c ^ 2 * (-(∑ i : Fin n, if (i : ℕ) < k then x i ^ 2 else 0) +
        δ * (∑ i : Fin n, if k ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0)) := by
  rw [sum_ite_sq_of_eq (fun i : Fin n ↦ (i : ℕ) < k) c x y fun i hi ↦ h i (lt_of_lt_of_le hi hk),
    sum_ite_sq_of_eq (fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m) c x y fun i hi ↦ h i hi.2]; ring

private lemma isPreconnected_canonicalForm3_parabolic (n k m : ℕ) (δ : ℝ) (hk : k ≤ m)
    (P : ℝ → Prop) (h0 : P 0) (hscale : ∀ s a, P a → P (s ^ 2 * a)) :
    IsPreconnected {x : Fin n → ℝ | P (canonicalForm3 n k m δ x)} := by
  refine (isPathConnected_of_joinedIn_to 0 (by simpa [canonicalForm3_apply] using h0)
      fun x hx ↦ ?_).isConnected.isPreconnected
  let γ : ℝ → Fin n → ℝ := fun t i ↦ if (i : ℕ) < m then (1 - t) * x i else (1 - t) ^ 2 * x i
  refine joinedIn_of_continuous γ
    (continuous_pi fun _ ↦ by dsimp only [γ]; split_ifs <;> fun_prop)
    (by ext i; dsimp only [γ]; split_ifs <;> simp) (by ext i; dsimp only [γ]; split_ifs <;> simp)
    fun t _ ↦ ?_
  change P (canonicalForm3 n k m δ (γ t))
  rw [show canonicalForm3 n k m δ (γ t) = (1 - t) ^ 2 * canonicalForm3 n k m δ x by
    rw [canonicalForm3_apply, canonicalForm3_apply, canonicalForm3_quad_scale n k m δ (1 - t) hk x
      (γ t) fun i hi ↦ by simp [γ, hi]]
    by_cases hm : m < n <;> simp only [hm, ↓reduceDIte, γ, lt_irrefl m, ↓reduceIte] <;> ring]
  exact hscale (1 - t) _ hx

/-- `{x | canonicalForm3 n k m δ x < 0}` is preconnected when `k ≤ m < n`. -/
theorem isPreconnected_canonicalForm3_lt (n k m : ℕ) (δ : ℝ) (hk : k ≤ m) (hm : m < n) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm3 n k m δ x < 0} := by
  let p : Fin n → ℝ := (-1 : ℝ) • Pi.single ⟨m, hm⟩ 1
  have hp : canonicalForm3 n k m δ p < 0 := by
    rw [canonicalForm3_apply, sum_ite_sq_single_zero (fun i : Fin n ↦ (i : ℕ) < k) ⟨m, hm⟩
      (by dsimp; omega) (-1), sum_ite_sq_single_zero (fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < m)
      ⟨m, hm⟩ (by simp) (-1)]
    simp only [p, hm, ↓reduceDIte, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    norm_num
  refine (isPathConnected_of_joinedIn_to p hp fun x hx ↦ ?_).isConnected.isPreconnected
  let γ : ℝ → Fin n → ℝ := fun t i ↦ if (i : ℕ) < m then (1 - t) * x i
    else if i = ⟨m, hm⟩ then (1 - t) ^ 2 * x i - t else (1 - t) ^ 2 * x i
  have hγ1 : γ 1 = p := by
    ext i; by_cases h1 : (i : ℕ) < m
    · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ (by simp [h] at h1); simp [γ, p, h1, hne]
    · by_cases h2 : i = ⟨m, hm⟩ <;> simp [γ, p, h1, h2]
  refine joinedIn_of_continuous γ
    (continuous_pi fun _ ↦ by dsimp only [γ]; split_ifs <;> fun_prop)
    (by ext i; dsimp only [γ]; split_ifs <;> simp) hγ1 fun t ht ↦ ?_
  change canonicalForm3 n k m δ (γ t) < 0; change canonicalForm3 n k m δ x < 0 at hx
  rw [show canonicalForm3 n k m δ (γ t) = (1 - t) ^ 2 * canonicalForm3 n k m δ x - t by
    rw [canonicalForm3_apply, canonicalForm3_apply, canonicalForm3_quad_scale n k m δ (1 - t) hk x
      (γ t) fun i hi ↦ by simp [γ, hi]]
    simp only [hm, ↓reduceDIte, γ, lt_irrefl m, ↓reduceIte]; ring]
  exact (eq_or_lt_of_le ht.1).elim (fun h ↦ by subst h; simpa using hx)
    fun _ ↦ by nlinarith [sq_nonneg (1 - t)]

/-- `{x | canonicalForm3 n k m δ x ≤ 0}` is preconnected when `k ≤ m`. -/
theorem isPreconnected_canonicalForm3_le (n k m : ℕ) (δ : ℝ) (hk : k ≤ m) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm3 n k m δ x ≤ 0} :=
  isPreconnected_canonicalForm3_parabolic n k m δ hk (· ≤ 0) le_rfl
    fun s _ h ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) h

/-- `{x | canonicalForm3 n k m δ x = 0}` is preconnected when `k ≤ m`. -/
theorem isPreconnected_canonicalForm3_eq (n k m : ℕ) (δ : ℝ) (hk : k ≤ m) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm3 n k m δ x = 0} :=
  isPreconnected_canonicalForm3_parabolic n k m δ hk (· = 0) rfl fun _ _ h ↦ by rw [h, mul_zero]

private lemma canonicalForm4_convex_le (n m : ℕ) (δ c' a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : Fin n → ℝ) : canonicalForm4 n m δ c' (a • x + b • y) ≤
      a * canonicalForm4 n m δ c' x + b * canonicalForm4 n m δ c' y := by
  rw [canonicalForm4_apply, canonicalForm4_apply, canonicalForm4_apply]
  have hsum : (∑ i : Fin n, if (i : ℕ) < m then (a * x i + b * y i) ^ 2 else 0) ≤
      a * (∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0) +
        b * (∑ i : Fin n, if (i : ℕ) < m then y i ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs
    · have hid : (a + b) * (a * x i ^ 2 + b * y i ^ 2) - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by ring
      rw [hab, one_mul] at hid; nlinarith [mul_nonneg ha hb, sq_nonneg (x i - y i)]
    · linarith
  have hc : c' = a * c' + b * c' := by linear_combination -c' * hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hm : m < n <;> simp only [hm, ↓reduceDIte] <;> nlinarith [hsum, hc]

/-- `{x | canonicalForm4 n m δ c' x < 0}` is always preconnected (convex). -/
theorem isPreconnected_canonicalForm4_lt (n m : ℕ) (δ c' : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm4 n m δ c' x < 0} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ (eq_or_lt_of_le ha).elim
    (fun h ↦ by subst h; simpa [show b = 1 by linarith] using hy) fun _ ↦ by
      have hle := canonicalForm4_convex_le n m δ c' a b ha hb hab x y
      change canonicalForm4 n m δ c' x < 0 at hx; change canonicalForm4 n m δ c' y < 0 at hy
      change canonicalForm4 n m δ c' (a • x + b • y) < 0; nlinarith

/-- `{x | canonicalForm4 n m δ c' x ≤ 0}` is always preconnected (convex). -/
theorem isPreconnected_canonicalForm4_le (n m : ℕ) (δ c' : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm4 n m δ c' x ≤ 0} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    have hle := canonicalForm4_convex_le n m δ c' a b ha hb hab x y
    change canonicalForm4 n m δ c' x ≤ 0 at hx; change canonicalForm4 n m δ c' y ≤ 0 at hy
    change canonicalForm4 n m δ c' (a • x + b • y) ≤ 0; nlinarith

/-- If `δ = 1 ∨ 0 ≤ c' ∨ 2 ≤ m`, then `{x | canonicalForm4 n m δ c' x = 0}` is preconnected. -/
theorem isPreconnected_canonicalForm4_eq_of_ne (n m : ℕ) (δ c' : ℝ) (hm : m ≤ n)
    (hδ : δ = 0 ∨ δ = 1) (hδ1 : δ = 1 → m < n) (hne : δ = 1 ∨ 0 ≤ c' ∨ 2 ≤ m) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm4 n m δ c' x = 0} := by
  rcases hδ with rfl | rfl
  · rcases lt_trichotomy c' 0 with hcneg | rfl | hcpos
    · have hm2 : 2 ≤ m := (hne.resolve_left (by norm_num)).resolve_left hcneg.not_ge
      have heq : {x : Fin n → ℝ | canonicalForm4 n m 0 c' x = 0} = {x : Fin n → ℝ |
          (∑ i : Fin n, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < m then x i ^ 2 else 0) = -c' + 0 * ∑ i : Fin n,
            if 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 then x i ^ 2 else 0} := by
        ext x; simp only [mem_ofPred_eq, canonicalForm4_apply, Nat.zero_le, true_and, zero_mul,
          add_zero]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]; exact isPreconnected_hyperboloid_eq 0 m 0 0 (Nat.zero_le m) hm (Or.inl le_rfl)
        (by omega) (by linarith) le_rfl
    · refine (isPathConnected_of_joinedIn_to 0 (by simp [canonicalForm4_apply])
          fun x hx ↦ joinedIn_of_continuous (fun t ↦ (1 - t) • x) (by fun_prop) (by simp)
          (by simp) fun t _ ↦ ?_).isConnected.isPreconnected
      change canonicalForm4 n m 0 0 ((1 - t) • x) = 0; change canonicalForm4 n m 0 0 x = 0 at hx
      simp only [canonicalForm4_apply, zero_mul, add_zero] at hx ⊢
      rw [sum_ite_sq_smul, hx, mul_zero]
    · refine isPreconnected_of_empty fun x hx ↦ ?_; change canonicalForm4 n m 0 c' x = 0 at hx
      rw [canonicalForm4_apply, zero_mul, add_zero] at hx
      have : 0 ≤ ∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith
  · have hmn : m < n := hδ1 rfl; let p : Fin n → ℝ := (-c') • Pi.single ⟨m, hmn⟩ 1
    have hp : canonicalForm4 n m 1 c' p = 0 := by rw [canonicalForm4_apply, sum_ite_sq_single_zero
      (fun i : Fin n ↦ (i : ℕ) < m) ⟨m, hmn⟩ (by simp) (-c')]; simp [p, hmn]
    refine (isPathConnected_of_joinedIn_to p hp fun x hx ↦ ?_).isConnected.isPreconnected
    let Ssum := ∑ i : Fin n, if (i : ℕ) < m then x i ^ 2 else 0
    let γ : ℝ → Fin n → ℝ := fun t i ↦
      if i = ⟨m, hmn⟩ then -(1 - t) ^ 2 * Ssum - c' else (1 - t) * x i
    have hγ0 : γ 0 = x := by
      ext i; by_cases hi : i = ⟨m, hmn⟩
      · subst hi; change canonicalForm4 n m 1 c' x = 0 at hx; rw [canonicalForm4_apply] at hx
        simp only [hmn, ↓reduceDIte, one_mul] at hx; change Ssum + x ⟨m, hmn⟩ + c' = 0 at hx
        simp only [γ, ↓reduceIte, sub_zero, one_pow, neg_mul, one_mul]; linarith
      · simp [γ, hi]
    refine joinedIn_of_continuous γ (continuous_pi fun _ ↦ by dsimp only [γ]; split_ifs <;>
        fun_prop) hγ0 (by ext i; by_cases hi : i = ⟨m, hmn⟩ <;> simp [γ, p, hi]) fun t _ ↦ ?_
    change canonicalForm4 n m 1 c' (γ t) = 0; rw [canonicalForm4_apply]
    have hsum := sum_ite_sq_of_eq (fun i : Fin n ↦ (i : ℕ) < m) (1 - t) x (γ t)
      fun i hi ↦ by have hne : i ≠ ⟨m, hmn⟩ := fun h ↦ (by simp [h] at hi); simp [γ, hne]
    simp only [hmn, ↓reduceDIte, one_mul, γ, ↓reduceIte, hsum]; ring

private lemma canonicalForm5_affine (n : ℕ) (δ c' a b : ℝ) (hab : a + b = 1) (x y : Fin n → ℝ) :
    canonicalForm5 n δ c' (a • x + b • y) =
      a * canonicalForm5 n δ c' x + b * canonicalForm5 n δ c' y := by
  rw [canonicalForm5_apply, canonicalForm5_apply, canonicalForm5_apply]
  have hc : c' = a * c' + b * c' := by linear_combination -c' * hab
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hc
  · simp only [hn, ↓reduceDIte]; linear_combination hc

/-- `{x | canonicalForm5 n δ c' x < 0}` is always preconnected (convex halfspace). -/
theorem isPreconnected_canonicalForm5_lt (n : ℕ) (δ c' : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm5 n δ c' x < 0} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ (eq_or_lt_of_le ha).elim
    (fun h ↦ by subst h; simpa [show b = 1 by linarith] using hy) fun _ ↦ by
      change canonicalForm5 n δ c' x < 0 at hx; change canonicalForm5 n δ c' y < 0 at hy
      change canonicalForm5 n δ c' (a • x + b • y) < 0
      rw [canonicalForm5_affine n δ c' a b hab x y]; nlinarith

/-- `{x | canonicalForm5 n δ c' x ≤ 0}` is always preconnected (convex halfspace). -/
theorem isPreconnected_canonicalForm5_le (n : ℕ) (δ c' : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm5 n δ c' x ≤ 0} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change canonicalForm5 n δ c' x ≤ 0 at hx; change canonicalForm5 n δ c' y ≤ 0 at hy
    change canonicalForm5 n δ c' (a • x + b • y) ≤ 0
    rw [canonicalForm5_affine n δ c' a b hab x y]; nlinarith

/-- `{x | canonicalForm5 n δ c' x = 0}` is always preconnected (convex hyperplane). -/
theorem isPreconnected_canonicalForm5_eq (n : ℕ) (δ c' : ℝ) :
    IsPreconnected {x : Fin n → ℝ | canonicalForm5 n δ c' x = 0} :=
  Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change canonicalForm5 n δ c' x = 0 at hx; change canonicalForm5 n δ c' y = 0 at hy
    change canonicalForm5 n δ c' (a • x + b • y) = 0
    rw [canonicalForm5_affine n δ c' a b hab x y, hx, hy]; ring

end Papers.arxiv_2012_10308
