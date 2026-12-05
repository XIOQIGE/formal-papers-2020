module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour, "Differentially Private Optimal Power
   Flow for Distribution Grids", arXiv:2004.03921, https://arxiv.org/abs/2004.03921v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Optimization.BranchFlow.Basic

/-!
# Radial Distribution Grid LinDistFlow OPF and Affine DER Recourse

Radial distribution grid topology, deterministic `LinDistFlow` optimal power flow (D-OPF), canonical
`PaperLib` branch-flow equivalence, affine DER recourse policies, randomized response identities,
and constructive local and substation policies from `arXiv:2004.03921v2`.

## Main declarations
- **Topology**: `lineParent`, `IsTreeAncestor`, `downstreamNodes`, `downstreamLines`,
  `subtreeLines`, `lineDownstreamNodes`, `lineUpstreamNodes`, `rootPathLines`.
- **D-OPF & bridge**: `DistributionFeeder`, `OPFDispatch`, `dopfCost`, `IsDOPFBalanced`,
  `IsGenBounded`, `IsDOPFFeasible`, `IsDOPFOptimal`, `isDOPFFeasible_iff_isLinDistFlowFeasible`.
- **Recourse & responses**: `topologyMatrix`, `IsBalancedPolicy`, `rhoP`, `rhoQ`, `flowResponseVec`,
  `voltResponseVec`, `randDispatch`, `randGenP_eq_affine_policy`, `isDOPFBalanced_randDispatch`,
  `flowResponseVec_rhoP_self`, `sigma_le_norm_flowResponseVec`, `localPolicy`, `substationPolicy`.

## Source correspondence
Anchored to `root.tex` (`arXiv:2004.03921v2`):
- , : `DistributionFeeder`, `OPFDispatch`, `dopfCost`,
  `IsDOPFBalanced`, `IsDOPFFeasible`, `IsDOPFOptimal`, `isDOPFFeasible_iff_isLinDistFlowFeasible`.
- , , :
  `topologyMatrix`, `IsBalancedPolicy`, `rhoP`, `rhoQ`, `flowResponseVec`, `voltResponseVec`,
  `randDispatch`, `randGenP_eq_affine_policy`.
- , , :
  `randFlowP_eq_balance`, `randFlowQ_eq_balance`, `randVoltSq_eq_drop`, `flowResponseVec_rhoP_self`,
  `isDOPFBalanced_randDispatch`, `sigma_le_norm_flowResponseVec`, `sub_fP_of_isDOPFBalanced`.

## Formalization Notes
In `arXiv:2004.03921v2`, substation reactive balance in  under perturbed
outputs  (`\rho_i^q = \rho_i^p \tan\phi_i`) holds for all `ξ` when
`\tan\phi_i` is uniform across buses (Section VI uses `0.5`), whereas active substation balance,
branch flows , and voltage drops hold for arbitrary `\tan\phi_i`.
-/

public section
open Matrix
namespace Papers.arxiv_2004_03921

/-! ### 1. Rooted Radial Tree Topology on `Fin (n + 1)` -/
section RootedTreeTopology
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
section ExplicitTree
variable (hG : G.IsTree)
/-- Upstream parent bus of line `ℓ : Fin n` (in-flow bus `ℓ.succ`) in `G` rooted at `0`. -/
noncomputable def lineParent (ℓ : Fin n) : Fin (n + 1) := hG.rootParent 0 ℓ.succ
theorem lineParent_def : lineParent hG = fun ℓ ↦ hG.rootParent 0 ℓ.succ := by rfl
theorem lineParent_apply (ℓ : Fin n) : lineParent hG ℓ = hG.rootParent 0 ℓ.succ := by rfl
/-- The upstream parent of line `ℓ` is distinct from its downstream in-flow bus `ℓ.succ`. -/
theorem lineParent_ne_succ (ℓ : Fin n) : lineParent hG ℓ ≠ ℓ.succ :=
  (hG.adj_rootParent_of_ne (Fin.succ_ne_zero ℓ)).ne.symm
private lemma iterate_rootParent_zero : ∀ k, (hG.rootParent 0)^[k] (0 : Fin (n + 1)) = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hG.rootParent_self, iterate_rootParent_zero k]
private lemma dist_iterate_rootParent_le :
    ∀ k (v : Fin (n + 1)), G.dist ((hG.rootParent 0)^[k] v) 0 ≤ G.dist v 0
  | 0, _ => le_rfl
  | k + 1, v => by
    rw [Function.iterate_succ_apply]; rcases eq_or_ne v 0 with rfl | hv
    · rw [hG.rootParent_self, iterate_rootParent_zero]
    · have := hG.dist_rootParent_add_one hv
      have := dist_iterate_rootParent_le k (hG.rootParent 0 v); omega
/-- Ancestor relation on `G` rooted at `0`: `u` lies on the unique path from `v` to root `0`. -/
def IsTreeAncestor (u v : Fin (n + 1)) : Prop := ∃ k : ℕ, (hG.rootParent 0)^[k] v = u
theorem isTreeAncestor_def (u v) : IsTreeAncestor hG u v ↔ ∃ k, (hG.rootParent 0)^[k] v = u := by
  rfl
theorem isTreeAncestor_iff (u v) : IsTreeAncestor hG u v ↔ ∃ k, (hG.rootParent 0)^[k] v = u := by
  rfl
@[simp] theorem isTreeAncestor_refl (u : Fin (n + 1)) : IsTreeAncestor hG u u := ⟨0, rfl⟩
@[simp] theorem isTreeAncestor_zero_left (v : Fin (n + 1)) : IsTreeAncestor hG 0 v :=
  ⟨G.dist v 0, hG.iterate_rootParent_dist 0 v⟩
/-- Strict ancestors in a tree rooted at `0` have strictly smaller graph distance to `0`. -/
theorem dist_lt_of_isTreeAncestor_of_ne {u v : Fin (n + 1)} (huv : IsTreeAncestor hG u v)
    (hne : u ≠ v) : G.dist u 0 < G.dist v 0 := by
  obtain ⟨_ | k, hk⟩ := huv; · exact absurd hk.symm hne
  rw [Function.iterate_succ_apply] at hk; rcases eq_or_ne v 0 with rfl | hv
  · rw [hG.rootParent_self, iterate_rootParent_zero] at hk; exact absurd hk.symm hne
  · have := hG.dist_rootParent_add_one hv
    have hle := dist_iterate_rootParent_le hG k (hG.rootParent 0 v); rw [hk] at hle; omega
end ExplicitTree
/-- Transitivity of the rooted tree ancestor relation. -/
theorem IsTreeAncestor.trans {hG : G.IsTree} {u v w : Fin (n + 1)}
    (huv : IsTreeAncestor hG u v) (hvw : IsTreeAncestor hG v w) : IsTreeAncestor hG u w := by
  obtain ⟨k₁, hk₁⟩ := huv; obtain ⟨k₂, hk₂⟩ := hvw
  exact ⟨k₁ + k₂, by rw [Function.iterate_add_apply, hk₂, hk₁]⟩
/-- Antisymmetry of the rooted tree ancestor relation. -/
theorem IsTreeAncestor.antisymm {hG : G.IsTree} {u v : Fin (n + 1)}
    (huv : IsTreeAncestor hG u v) (hvu : IsTreeAncestor hG v u) : u = v := by
  by_contra hne; have := dist_lt_of_isTreeAncestor_of_ne hG huv hne
  have := dist_lt_of_isTreeAncestor_of_ne hG hvu (Ne.symm hne); omega
section TreeFinsets
variable (hG : G.IsTree)
@[simp] theorem isTreeAncestor_zero_right_iff (u : Fin (n + 1)) : IsTreeAncestor hG u 0 ↔ u = 0 :=
  ⟨fun h ↦ h.antisymm (isTreeAncestor_zero_left hG u), fun h ↦ h ▸ isTreeAncestor_refl hG 0⟩
/-- No non-root bus `ℓ.succ` is an ancestor of substation root `0`. -/
theorem not_isTreeAncestor_succ_zero (ℓ : Fin n) : ¬ IsTreeAncestor hG ℓ.succ 0 := by simp
/-- One-step decomposition of `IsTreeAncestor` along `hG.rootParent 0`. -/
theorem isTreeAncestor_iff_eq_or_rootParent (u v : Fin (n + 1)) :
    IsTreeAncestor hG u v ↔ v = u ∨ (v ≠ 0 ∧ IsTreeAncestor hG u (hG.rootParent 0 v)) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun hv ↦ hv ▸ isTreeAncestor_refl hG v)
      fun ⟨_, k, hk⟩ ↦ ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩⟩
  cases k with
  | zero => exact Or.inl hk
  | succ k =>
    rcases eq_or_ne v 0 with rfl | hv
    · rw [iterate_rootParent_zero] at hk; exact Or.inl hk
    · rw [Function.iterate_succ_apply] at hk; exact Or.inr ⟨hv, k, hk⟩
theorem isTreeAncestor_succ_iff (u : Fin (n + 1)) (m : Fin n) :
    IsTreeAncestor hG u m.succ ↔ m.succ = u ∨ IsTreeAncestor hG u (lineParent hG m) := by
  rw [isTreeAncestor_iff_eq_or_rootParent, lineParent_apply]; simp [Fin.succ_ne_zero m]
/-- `lineParent hG ℓ` is an ancestor of `ℓ.succ`. -/
theorem isTreeAncestor_lineParent (ℓ : Fin n) : IsTreeAncestor hG (lineParent hG ℓ) ℓ.succ :=
  ⟨1, by rfl⟩
/-- Strict descendant buses of bus `i` in `G` rooted at `0`. -/
noncomputable def downstreamNodes (i : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ IsTreeAncestor hG i j
@[simp] theorem mem_downstreamNodes_iff (i j) :
    j ∈ downstreamNodes hG i ↔ j ≠ i ∧ IsTreeAncestor hG i j := by classical simp [downstreamNodes]
@[simp] theorem downstreamNodes_zero : downstreamNodes hG 0 = Finset.univ.erase 0 := by ext j; simp
theorem sum_downstreamNodes_zero (g : Fin (n + 1) → ℝ) :
    (∑ j ∈ downstreamNodes hG 0, g j) = ∑ m : Fin n, g m.succ := by
  rw [downstreamNodes_zero, Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_succ]; ring
/-- Strict downstream lines below line `ℓ` in `G` rooted at `0`. -/
noncomputable def downstreamLines (ℓ : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun m ↦ m ≠ ℓ ∧ IsTreeAncestor hG ℓ.succ m.succ
@[simp] theorem mem_downstreamLines_iff (ℓ m) : m ∈ downstreamLines hG ℓ ↔
    m ≠ ℓ ∧ IsTreeAncestor hG ℓ.succ m.succ := by classical simp [downstreamLines]
/-- Mapping `downstreamLines hG ℓ` by `Fin.succEmb n` yields `downstreamNodes hG ℓ.succ`. -/
theorem map_succEmb_downstreamLines (ℓ : Fin n) :
    (downstreamLines hG ℓ).map (Fin.succEmb n) = downstreamNodes hG ℓ.succ := by
  ext j; simp only [Finset.mem_map, Fin.coe_succEmb, mem_downstreamLines_iff,
    mem_downstreamNodes_iff]
  refine ⟨fun ⟨m, ⟨hne, ha⟩, hmj⟩ ↦ ⟨hmj ▸ Fin.succ_inj.ne.mpr hne, hmj ▸ ha⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero fun h0 ↦ not_isTreeAncestor_succ_zero hG ℓ (h0 ▸ h)
  exact ⟨m, ⟨fun hm ↦ hne (congrArg Fin.succ hm), h⟩, rfl⟩
theorem sum_downstreamNodes_succ (ℓ : Fin n) (g : Fin (n + 1) → ℝ) :
    (∑ j ∈ downstreamNodes hG ℓ.succ, g j) = ∑ m ∈ downstreamLines hG ℓ, g m.succ := by
  rw [← map_succEmb_downstreamLines, Finset.sum_map]; rfl
/-- All lines in the subtree rooted at line `ℓ` (including `ℓ` itself). -/
noncomputable def subtreeLines (ℓ : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k ↦ IsTreeAncestor hG ℓ.succ k.succ
@[simp] theorem mem_subtreeLines_iff (ℓ k) :
    k ∈ subtreeLines hG ℓ ↔ IsTreeAncestor hG ℓ.succ k.succ := by classical simp [subtreeLines]
theorem subtreeLines_eq_insert (ℓ : Fin n) : subtreeLines hG ℓ = insert ℓ (downstreamLines hG ℓ) :=
  by ext k; by_cases hk : k = ℓ <;> simp [hk]
/-- All buses downstream of line `ℓ` (including its in-flow bus `ℓ.succ`). -/
noncomputable def lineDownstreamNodes (ℓ : Fin n) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ IsTreeAncestor hG ℓ.succ j
@[simp] theorem mem_lineDownstreamNodes_iff (ℓ j) : j ∈ lineDownstreamNodes hG ℓ ↔
    IsTreeAncestor hG ℓ.succ j := by classical simp [lineDownstreamNodes]
theorem lineDownstreamNodes_eq_insert (ℓ : Fin n) :
    lineDownstreamNodes hG ℓ = insert ℓ.succ (downstreamNodes hG ℓ.succ) := by
  ext j; by_cases hj : j = ℓ.succ <;> simp [hj]
theorem succ_mem_lineDownstreamNodes (ℓ : Fin n) : ℓ.succ ∈ lineDownstreamNodes hG ℓ := by simp
theorem sum_lineDownstreamNodes (ℓ : Fin n) (g : Fin (n + 1) → ℝ) :
    (∑ j ∈ lineDownstreamNodes hG ℓ, g j) = g ℓ.succ + ∑ j ∈ downstreamNodes hG ℓ.succ, g j := by
  rw [lineDownstreamNodes_eq_insert, Finset.sum_insert (by simp)]
/-- Buses strictly upstream of `ℓ.succ` on the path from `ℓ.succ` to root `0`. -/
noncomputable def lineUpstreamNodes (ℓ : Fin n) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun i ↦ i ≠ ℓ.succ ∧ IsTreeAncestor hG i ℓ.succ
@[simp] theorem mem_lineUpstreamNodes_iff (ℓ i) : i ∈ lineUpstreamNodes hG ℓ ↔
    i ≠ ℓ.succ ∧ IsTreeAncestor hG i ℓ.succ := by classical simp [lineUpstreamNodes]
theorem zero_mem_lineUpstreamNodes (ℓ : Fin n) : (0 : Fin (n + 1)) ∈ lineUpstreamNodes hG ℓ := by
  simp [(Fin.succ_ne_zero ℓ).symm]
theorem lineParent_mem_lineUpstreamNodes (ℓ : Fin n) : lineParent hG ℓ ∈ lineUpstreamNodes hG ℓ :=
  (mem_lineUpstreamNodes_iff hG ℓ _).mpr ⟨lineParent_ne_succ hG ℓ, isTreeAncestor_lineParent hG ℓ⟩
/-- Upstream and downstream node sets of any line `ℓ` are disjoint. -/
theorem disjoint_lineUpstreamNodes_lineDownstreamNodes (ℓ : Fin n) :
    Disjoint (lineUpstreamNodes hG ℓ) (lineDownstreamNodes hG ℓ) :=
  Finset.disjoint_left.mpr fun _ hu hd ↦ ((mem_lineUpstreamNodes_iff hG ℓ _).mp hu).1
    (((mem_lineUpstreamNodes_iff hG ℓ _).mp hu).2.antisymm
      ((mem_lineDownstreamNodes_iff hG ℓ _).mp hd))
/-- Lines on the unique path in `G` from bus `i` to substation root `0`. -/
noncomputable def rootPathLines (i : Fin (n + 1)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun ℓ ↦ IsTreeAncestor hG ℓ.succ i
@[simp] theorem mem_rootPathLines_iff (i ℓ) : ℓ ∈ rootPathLines hG i ↔ IsTreeAncestor hG ℓ.succ i :=
  by classical simp [rootPathLines]
@[simp] theorem rootPathLines_zero : rootPathLines hG 0 = ∅ := by ext ℓ; simp
theorem self_notMem_rootPathLines_lineParent (ℓ : Fin n) :
    ℓ ∉ rootPathLines hG (lineParent hG ℓ) := fun h ↦ lineParent_ne_succ hG ℓ
  ((isTreeAncestor_lineParent hG ℓ).antisymm ((mem_rootPathLines_iff hG _ ℓ).mp h))
theorem rootPathLines_succ (ℓ : Fin n) :
    rootPathLines hG ℓ.succ = insert ℓ (rootPathLines hG (lineParent hG ℓ)) := by
  ext m; simp [isTreeAncestor_succ_iff, eq_comm]
end TreeFinsets
end RootedTreeTopology

/-! ### 2. Deterministic `LinDistFlow` OPF and Canonical `PaperLib` Equivalence -/
/-- Radial distribution feeder on `n + 1` buses (`0` = substation, `1..n` = customer/DER buses). -/
@[ext] structure DistributionFeeder (n : ℕ) where
  /-- Underlying undirected graph on buses `Fin (n + 1)`. -/ graph : SimpleGraph (Fin (n + 1))
  /-- Proof that `graph` is a tree. -/ isTree : graph.IsTree
  /-- Line resistances `r_ℓ`. -/ r : Fin n → ℝ
  /-- Line reactances `x_ℓ`. -/ x : Fin n → ℝ
  /-- Apparent power thermal limits `\overline{f}_ℓ`. -/ fMax : Fin n → ℝ
  /-- Minimum active generation bounds `\underline{g}_i^p`. -/ gMinP : Fin (n + 1) → ℝ
  /-- Maximum active generation bounds `\overline{g}_i^p`. -/ gMaxP : Fin (n + 1) → ℝ
  /-- Minimum reactive generation bounds `\underline{g}_i^q`. -/ gMinQ : Fin (n + 1) → ℝ
  /-- Maximum reactive generation bounds `\overline{g}_i^q`. -/ gMaxQ : Fin (n + 1) → ℝ
  /-- Minimum voltage magnitude bounds `\underline{v}_i`. -/ vMin : Fin (n + 1) → ℝ
  /-- Maximum voltage magnitude bounds `\overline{v}_i`. -/ vMax : Fin (n + 1) → ℝ
  /-- Linear active generation cost coefficients `c_i`. -/ cost : Fin (n + 1) → ℝ
  /-- Nodal constant power-factor ratios `\tan\phi_i`. -/ tanPhi : Fin (n + 1) → ℝ
/-- Nodal generation, squared voltage magnitude, and branch power flow state of a radial feeder. -/
@[ext] structure OPFDispatch (n : ℕ) where
  /-- Active power generation `g_i^p` at each bus `i`. -/ gP : Fin (n + 1) → ℝ
  /-- Reactive power generation `g_i^q` at each bus `i`. -/ gQ : Fin (n + 1) → ℝ
  /-- Squared nodal voltage magnitude `u_i = v_i^2` at each bus `i`. -/ u : Fin (n + 1) → ℝ
  /-- Active branch power flow `f_ℓ^p` on each line `ℓ`. -/ fP : Fin n → ℝ
  /-- Reactive branch power flow `f_ℓ^q` on each line `ℓ`. -/ fQ : Fin n → ℝ
section DeterministicOPF
variable {n : ℕ}
section FeederDefs
variable (F : DistributionFeeder n)
/-- Linear operational generation cost `\sum_{i \in \mathcal{N}} c_i g_i^p`. -/
def dopfCost (gP : Fin (n + 1) → ℝ) : ℝ := ∑ i, F.cost i * gP i
theorem dopfCost_def : dopfCost F = fun gP ↦ ∑ i, F.cost i * gP i := by rfl
@[simp] theorem dopfCost_apply (gP) : dopfCost F gP = ∑ i, F.cost i * gP i := by rfl
/-- Deterministic `LinDistFlow` substation, branch-flow, and voltage-drop balance equations. -/
def IsDOPFBalanced (dP dQ : Fin n → ℝ) (s : OPFDispatch n) : Prop :=
  s.gP 0 = (∑ m, (dP m - s.gP m.succ)) ∧ s.gQ 0 = (∑ m, (dQ m - s.gQ m.succ)) ∧ s.u 0 = 1 ∧
  (∀ ℓ, s.fP ℓ = dP ℓ - s.gP ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dP m - s.gP m.succ)) ∧
  (∀ ℓ, s.fQ ℓ = dQ ℓ - s.gQ ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dQ m - s.gQ m.succ)) ∧
  ∀ i : Fin n, s.u i.succ = s.u 0 -
    2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ, (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ)
theorem isDOPFBalanced_def (dP dQ s) : IsDOPFBalanced F dP dQ s ↔
    s.gP 0 = (∑ m, (dP m - s.gP m.succ)) ∧ s.gQ 0 = (∑ m, (dQ m - s.gQ m.succ)) ∧ s.u 0 = 1 ∧
    (∀ ℓ, s.fP ℓ = dP ℓ - s.gP ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dP m - s.gP m.succ)) ∧
    (∀ ℓ, s.fQ ℓ = dQ ℓ - s.gQ ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dQ m - s.gQ m.succ)) ∧
    ∀ i : Fin n, s.u i.succ = s.u 0 -
      2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ, (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ) := by rfl
@[simp] theorem isDOPFBalanced_iff (dP dQ s) : IsDOPFBalanced F dP dQ s ↔
    s.gP 0 = (∑ m, (dP m - s.gP m.succ)) ∧ s.gQ 0 = (∑ m, (dQ m - s.gQ m.succ)) ∧ s.u 0 = 1 ∧
    (∀ ℓ, s.fP ℓ = dP ℓ - s.gP ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dP m - s.gP m.succ)) ∧
    (∀ ℓ, s.fQ ℓ = dQ ℓ - s.gQ ℓ.succ + ∑ m ∈ downstreamLines F.isTree ℓ, (dQ m - s.gQ m.succ)) ∧
    ∀ i : Fin n, s.u i.succ = s.u 0 -
      2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ, (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ) := by rfl
/-- Equivalence of `IsDOPFBalanced` with sums over `downstreamNodes` and zero-extended loads. -/
theorem isDOPFBalanced_iff_downstreamNodes (dP dQ : Fin n → ℝ) (s : OPFDispatch n) :
    IsDOPFBalanced F dP dQ s ↔
      let dPExt : Fin (n + 1) → ℝ := Fin.cases 0 dP; let dQExt : Fin (n + 1) → ℝ := Fin.cases 0 dQ
      s.gP 0 = (∑ j ∈ downstreamNodes F.isTree 0, (dPExt j - s.gP j)) ∧
      s.gQ 0 = (∑ j ∈ downstreamNodes F.isTree 0, (dQExt j - s.gQ j)) ∧ s.u 0 = 1 ∧
      (∀ ℓ : Fin n, s.fP ℓ = dPExt ℓ.succ - s.gP ℓ.succ +
        ∑ j ∈ downstreamNodes F.isTree ℓ.succ, (dPExt j - s.gP j)) ∧
      (∀ ℓ : Fin n, s.fQ ℓ = dQExt ℓ.succ - s.gQ ℓ.succ +
        ∑ j ∈ downstreamNodes F.isTree ℓ.succ, (dQExt j - s.gQ j)) ∧
      ∀ i : Fin n, s.u i.succ = s.u 0 -
        2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ, (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ) := by
  dsimp only; simp only [isDOPFBalanced_iff, sum_downstreamNodes_zero, sum_downstreamNodes_succ,
    Fin.cases_succ]
/-- Nodal active and reactive generation box bounds. -/
def IsGenBounded (gP gQ : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, F.gMinP i ≤ gP i ∧ gP i ≤ F.gMaxP i ∧ F.gMinQ i ≤ gQ i ∧ gQ i ≤ F.gMaxQ i
theorem isGenBounded_def (gP gQ) : IsGenBounded F gP gQ ↔
    ∀ i, F.gMinP i ≤ gP i ∧ gP i ≤ F.gMaxP i ∧ F.gMinQ i ≤ gQ i ∧ gQ i ≤ F.gMaxQ i := by rfl
@[simp] theorem isGenBounded_iff (gP gQ) : IsGenBounded F gP gQ ↔
    ∀ i, F.gMinP i ≤ gP i ∧ gP i ≤ F.gMaxP i ∧ F.gMinQ i ≤ gQ i ∧ gQ i ≤ F.gMaxQ i := by rfl
/-- Feasibility of dispatch `s` for the deterministic `LinDistFlow` OPF problem. -/
def IsDOPFFeasible (dP dQ : Fin n → ℝ) (s : OPFDispatch n) : Prop :=
  IsDOPFBalanced F dP dQ s ∧ (∀ ℓ, (s.fP ℓ) ^ 2 + (s.fQ ℓ) ^ 2 ≤ (F.fMax ℓ) ^ 2) ∧
    IsGenBounded F s.gP s.gQ ∧
    ∀ i : Fin n, (F.vMin i.succ) ^ 2 ≤ s.u i.succ ∧ s.u i.succ ≤ (F.vMax i.succ) ^ 2
theorem isDOPFFeasible_def (dP dQ s) : IsDOPFFeasible F dP dQ s ↔ IsDOPFBalanced F dP dQ s ∧
    (∀ ℓ, (s.fP ℓ) ^ 2 + (s.fQ ℓ) ^ 2 ≤ (F.fMax ℓ) ^ 2) ∧ IsGenBounded F s.gP s.gQ ∧
    ∀ i : Fin n, (F.vMin i.succ) ^ 2 ≤ s.u i.succ ∧ s.u i.succ ≤ (F.vMax i.succ) ^ 2 := by rfl
@[simp] theorem isDOPFFeasible_iff (dP dQ s) : IsDOPFFeasible F dP dQ s ↔ IsDOPFBalanced F dP dQ s ∧
    (∀ ℓ, (s.fP ℓ) ^ 2 + (s.fQ ℓ) ^ 2 ≤ (F.fMax ℓ) ^ 2) ∧ IsGenBounded F s.gP s.gQ ∧
    ∀ i : Fin n, (F.vMin i.succ) ^ 2 ≤ s.u i.succ ∧ s.u i.succ ≤ (F.vMax i.succ) ^ 2 := by rfl
/-- Global optimality of dispatch `s` for the deterministic `LinDistFlow` OPF problem. -/
def IsDOPFOptimal (dP dQ : Fin n → ℝ) (s : OPFDispatch n) : Prop :=
  IsDOPFFeasible F dP dQ s ∧ ∀ s', IsDOPFFeasible F dP dQ s' → dopfCost F s.gP ≤ dopfCost F s'.gP
theorem isDOPFOptimal_def (dP dQ s) : IsDOPFOptimal F dP dQ s ↔ IsDOPFFeasible F dP dQ s ∧
    ∀ s', IsDOPFFeasible F dP dQ s' → dopfCost F s.gP ≤ dopfCost F s'.gP := by rfl
@[simp] theorem isDOPFOptimal_iff (dP dQ s) : IsDOPFOptimal F dP dQ s ↔ IsDOPFFeasible F dP dQ s ∧
    ∀ s', IsDOPFFeasible F dP dQ s' → dopfCost F s.gP ≤ dopfCost F s'.gP := by rfl
end FeederDefs
/-- Active branch-flow difference between any two balanced dispatches on loads `dP` and `dP'`. -/
theorem sub_fP_of_isDOPFBalanced {F : DistributionFeeder n} {dP dP' dQ dQ' : Fin n → ℝ}
    {s s' : OPFDispatch n} (hs : IsDOPFBalanced F dP dQ s) (hs' : IsDOPFBalanced F dP' dQ' s')
    (ℓ : Fin n) : s.fP ℓ - s'.fP ℓ = (∑ m ∈ subtreeLines F.isTree ℓ, (dP m - dP' m)) -
      ∑ j ∈ lineDownstreamNodes F.isTree ℓ, (s.gP j - s'.gP j) := by
  rw [hs.2.2.2.1 ℓ, hs'.2.2.2.1 ℓ, subtreeLines_eq_insert, Finset.sum_insert (by simp),
    sum_lineDownstreamNodes, sum_downstreamNodes_succ]
  have hsplit : (∑ m ∈ downstreamLines F.isTree ℓ, (dP m - s.gP m.succ)) -
      (∑ m ∈ downstreamLines F.isTree ℓ, (dP' m - s'.gP m.succ)) =
      (∑ m ∈ downstreamLines F.isTree ℓ, (dP m - dP' m)) -
        ∑ m ∈ downstreamLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ) := by
    simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
private lemma lineParent_mem_lineDownstreamNodes_iff {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsTree) {ℓ m : Fin n} (hne : m ≠ ℓ) :
    lineParent hG m ∈ lineDownstreamNodes hG ℓ ↔ m.succ ∈ lineDownstreamNodes hG ℓ := by
  simp [isTreeAncestor_succ_iff, Fin.succ_inj.ne.mpr hne]
/-- Summing directed tree incidence net inflows over `lineDownstreamNodes hG ℓ` recovers `f ℓ`. -/
theorem sum_lineDownstreamNodes_directedIncidenceMatrix {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsTree) (f : Fin n → ℝ) (ℓ : Fin n) : (∑ j ∈ lineDownstreamNodes hG ℓ,
      (ElectricalNetwork.directedIncidenceMatrix (lineParent hG) Fin.succ *ᵥ f) j) = f ℓ := by
  simp only [mulVec, dotProduct, ElectricalNetwork.directedIncidenceMatrix_apply]
  rw [Finset.sum_comm]; have hterm (m : Fin n) : (∑ j ∈ lineDownstreamNodes hG ℓ,
      ((if j = m.succ then (1 : ℝ) else 0) - (if j = lineParent hG m then 1 else 0)) * f m) =
      if m = ℓ then f ℓ else 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    rcases eq_or_ne m ℓ with rfl | hne
    · simp [Finset.disjoint_left.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes hG m)
        (lineParent_mem_lineUpstreamNodes hG m)]
    · by_cases hm : m.succ ∈ lineDownstreamNodes hG ℓ <;>
        simp [hne, hm, lineParent_mem_lineDownstreamNodes_iff hG hne]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq' Finset.univ ℓ]; simp
/-- Non-slack nodal incidence conservation on a rooted tree equals downstream cut balance. -/
theorem tree_nonSlack_balance_iff {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree)
    (inj : Fin (n + 1) → ℝ) (f : Fin n → ℝ) : (∀ i : Fin (n + 1), i ≠ 0 →
      (ElectricalNetwork.directedIncidenceMatrix (lineParent hG) Fin.succ *ᵥ f) i = -inj i) ↔
      ∀ ℓ : Fin n, f ℓ = -inj ℓ.succ - ∑ m ∈ downstreamLines hG ℓ, inj m.succ := by
  refine ⟨fun hbal ℓ ↦ ?_, fun hcut i hi ↦ ?_⟩
  · rw [← sum_lineDownstreamNodes_directedIncidenceMatrix hG f ℓ, Finset.sum_congr rfl fun j hj ↦
      hbal j fun h0 ↦ not_isTreeAncestor_succ_zero hG ℓ
        (h0 ▸ (mem_lineDownstreamNodes_iff hG ℓ j).mp hj),
      sum_lineDownstreamNodes, sum_downstreamNodes_succ, Finset.sum_neg_distrib]; ring
  · obtain ⟨ℓ, rfl⟩ := Fin.eq_succ_of_ne_zero hi; let g : Fin n → ℝ := fun m ↦
      (ElectricalNetwork.directedIncidenceMatrix (lineParent hG) Fin.succ *ᵥ f) m.succ + inj m.succ
    have hsum (k : Fin n) : g k + (∑ m ∈ downstreamLines hG k, g m) = 0 := by
      have h1 := sum_lineDownstreamNodes_directedIncidenceMatrix hG f k
      rw [sum_lineDownstreamNodes, sum_downstreamNodes_succ] at h1
      dsimp only [g]; rw [Finset.sum_add_distrib]; linarith [hcut k]
    suffices ∀ c (k : Fin n), (downstreamLines hG k).card ≤ c → g k = 0 by
      dsimp only [g] at this; linarith [this _ ℓ le_rfl]
    intro c; induction c with
    | zero =>
      intro k hc; have hk := hsum k
      rwa [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc), Finset.sum_empty, add_zero] at hk
    | succ c ih =>
      intro k hc; suffices (∑ m ∈ downstreamLines hG k, g m) = 0 by linarith [hsum k]
      refine Finset.sum_eq_zero fun m hm ↦ ih m ?_
      obtain ⟨hm_ne, hm_anc⟩ := (mem_downstreamLines_iff hG k m).mp hm
      have hlt : (downstreamLines hG m).card < (downstreamLines hG k).card :=
        Finset.card_lt_card ⟨fun x hx ↦ (mem_downstreamLines_iff hG k x).mpr
          ⟨fun hxk ↦ hm_ne (Fin.succ_inj.mp (hm_anc.antisymm
            (hxk ▸ ((mem_downstreamLines_iff hG m x).mp hx).2))).symm,
            hm_anc.trans ((mem_downstreamLines_iff hG m x).mp hx).2⟩,
          fun hrev ↦ ((mem_downstreamLines_iff hG m m).mp (hrev hm)).1 rfl⟩
      omega
/-- Zero-loss branch-wise Ohm voltage drops on a rooted tree equal cumulative root-path drops. -/
theorem tree_ohm_zero_loss_iff {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (v₀ : ℝ)
    (r x fP fQ : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    (u 0 = v₀ ∧ Optimization.IsDistFlowOhm (lineParent hG) Fin.succ r x fP fQ u 0) ↔
      u 0 = v₀ ∧ ∀ i : Fin n, u i.succ = u 0 -
        2 * ∑ ℓ ∈ rootPathLines hG i.succ, (fP ℓ * r ℓ + fQ ℓ * x ℓ) := by
  simp only [Optimization.isDistFlowOhm_iff, Pi.zero_apply, mul_zero, add_zero]
  refine ⟨fun ⟨hu0, hohm⟩ ↦ ⟨hu0, fun i ↦ ?_⟩, fun ⟨hu0, hpath⟩ ↦ ⟨hu0, fun ℓ ↦ ?_⟩⟩
  · suffices ∀ d (v : Fin (n + 1)), G.dist v 0 = d →
        u v = u 0 - 2 * ∑ ℓ ∈ rootPathLines hG v, (fP ℓ * r ℓ + fQ ℓ * x ℓ) from
      this (G.dist i.succ 0) i.succ rfl
    intro d; induction d with
    | zero =>
      exact fun v hv ↦ (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hv).elim
        (fun h ↦ by subst h; simp) fun hnr ↦ absurd (hG.connected v 0) hnr
    | succ d ih =>
      intro v hv; obtain ⟨ℓ, rfl⟩ := Fin.eq_succ_of_ne_zero (show v ≠ 0 from fun h ↦ by
        subst h; simp at hv)
      have hpar := hG.dist_rootParent_add_one (Fin.succ_ne_zero ℓ); rw [← lineParent_apply] at hpar
      rw [hohm ℓ, ih (lineParent hG ℓ) (by omega), rootPathLines_succ,
        Finset.sum_insert (self_notMem_rootPathLines_lineParent hG ℓ)]; ring
  · have hup : u (lineParent hG ℓ) = u 0 -
        2 * ∑ m ∈ rootPathLines hG (lineParent hG ℓ), (fP m * r m + fQ m * x m) :=
      (eq_or_ne (lineParent hG ℓ) 0).elim (fun h0 ↦ by simp [h0]) fun hp ↦ by
        obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hp; rw [hk, hpath k]
    rw [hpath ℓ, hup, rootPathLines_succ,
      Finset.sum_insert (self_notMem_rootPathLines_lineParent hG ℓ)]; ring
/-- Canonical bridge between `IsDOPFFeasible` and `Optimization.IsLinDistFlowFeasible`. -/
theorem isDOPFFeasible_iff_isLinDistFlowFeasible (F : DistributionFeeder n)
    (hfMax : ∀ ℓ : Fin n, 0 ≤ F.fMax ℓ) (dP dQ : Fin n → ℝ) (s : OPFDispatch n) :
    IsDOPFFeasible F dP dQ s ↔ s.gP 0 = (∑ m : Fin n, (dP m - s.gP m.succ)) ∧
      s.gQ 0 = (∑ m : Fin n, (dQ m - s.gQ m.succ)) ∧ IsGenBounded F s.gP s.gQ ∧
      Optimization.IsLinDistFlowFeasible (lineParent F.isTree) Fin.succ 0 1 F.r F.x F.fMax
        (Fin.cases 1 fun i ↦ (F.vMin i.succ) ^ 2) (Fin.cases 1 fun i ↦ (F.vMax i.succ) ^ 2)
        (Fin.cases (s.gP 0) fun i ↦ s.gP i.succ - dP i)
        (Fin.cases (s.gQ 0) fun i ↦ s.gQ i.succ - dQ i) s.fP s.fQ s.u := by
  rw [isDOPFFeasible_iff, isDOPFBalanced_iff, Optimization.isLinDistFlowFeasible_iff,
    tree_nonSlack_balance_iff F.isTree _ s.fP, tree_nonSlack_balance_iff F.isTree _ s.fQ]
  simp only [Fin.cases_succ, neg_sub, Optimization.isVoltageBounded_iff,
    Optimization.isBranchThermalBounded_iff]
  have hneg (d : Fin n → ℝ) (g : Fin (n + 1) → ℝ) (ℓ : Fin n) :
      (∑ m ∈ downstreamLines F.isTree ℓ, (g m.succ - d m)) =
        -∑ m ∈ downstreamLines F.isTree ℓ, (d m - g m.succ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [hneg, sub_neg_eq_add]; refine ⟨fun ⟨⟨hgP0, hgQ0, hu0, hfP, hfQ, hu⟩, hth, hgen, hv⟩ ↦
      ⟨hgP0, hgQ0, hgen, hu0, hfP, hfQ,
        ((tree_ohm_zero_loss_iff F.isTree 1 F.r F.x s.fP s.fQ s.u).mpr ⟨hu0, hu⟩).2,
        Fin.cases (by linarith) fun i ↦ le_trans (sq_nonneg _) (hv i).1,
        Fin.cases (by simp [hu0]) fun i ↦ hv i, fun ℓ ↦ ⟨hfMax ℓ, hth ℓ⟩⟩,
    fun ⟨hgP0, hgQ0, hgen, hu0, hfP, hfQ, hohm, _, hvb, hth⟩ ↦
      ⟨⟨hgP0, hgQ0, hu0, hfP, hfQ, ((tree_ohm_zero_loss_iff F.isTree 1 F.r F.x s.fP s.fQ s.u).mp
        ⟨hu0, hohm⟩).2⟩, fun ℓ ↦ (hth ℓ).2, hgen, fun i ↦ hvb i.succ⟩⟩
end DeterministicOPF

/-! ### 3. Affine Recourse Policies, Topology Matrix, and Randomized Dispatch -/
section AffineRecourse
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (F : DistributionFeeder n)
  (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ)
/-- Signed node-line topology matrix `T` (`+1` upstream, `-1` downstream, `0` incomparable). -/
noncomputable def topologyMatrix : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun i ℓ ↦
  if i ∈ lineUpstreamNodes hG ℓ then 1 else if i ∈ lineDownstreamNodes hG ℓ then -1 else 0
theorem topologyMatrix_def : topologyMatrix hG = Matrix.of fun i ℓ ↦ if i ∈ lineUpstreamNodes hG ℓ
    then 1 else if i ∈ lineDownstreamNodes hG ℓ then -1 else 0 := by rfl
@[simp] theorem topologyMatrix_apply (i ℓ) : topologyMatrix hG i ℓ = if i ∈ lineUpstreamNodes hG ℓ
    then 1 else if i ∈ lineDownstreamNodes hG ℓ then -1 else 0 := by rfl
/-- DER recourse balancing condition requiring unit upstream and downstream sums per line. -/
def IsBalancedPolicy : Prop :=
  ∀ ℓ, (∑ i ∈ lineUpstreamNodes hG ℓ, α i ℓ) = 1 ∧ (∑ i ∈ lineDownstreamNodes hG ℓ, α i ℓ) = 1
theorem isBalancedPolicy_def : IsBalancedPolicy hG α ↔ ∀ ℓ, (∑ i ∈ lineUpstreamNodes hG ℓ, α i ℓ) =
    1 ∧ (∑ i ∈ lineDownstreamNodes hG ℓ, α i ℓ) = 1 := by rfl
@[simp] theorem isBalancedPolicy_iff : IsBalancedPolicy hG α ↔
    ∀ ℓ, (∑ i ∈ lineUpstreamNodes hG ℓ, α i ℓ) = 1 ∧ (∑ i ∈ lineDownstreamNodes hG ℓ, α i ℓ) = 1 :=
  by rfl
/-- Active Schur-product recourse matrix `\rho_{i\ell}^p = T_{i\ell} \alpha_{i\ell}`. -/
noncomputable def rhoP (i : Fin (n + 1)) (ℓ : Fin n) : ℝ := topologyMatrix hG i ℓ * α i ℓ
theorem rhoP_def : rhoP hG α = fun i ℓ ↦ topologyMatrix hG i ℓ * α i ℓ := by rfl
@[simp] theorem rhoP_apply (i ℓ) : rhoP hG α i ℓ = topologyMatrix hG i ℓ * α i ℓ := by rfl
/-- Constant-power-factor reactive recourse matrix `\rho_{i\ell}^q = \rho_{i\ell}^p \tan\phi_i`. -/
noncomputable def rhoQ (i : Fin (n + 1)) (ℓ : Fin n) : ℝ := rhoP F.isTree α i ℓ * F.tanPhi i
theorem rhoQ_def : rhoQ F α = fun i ℓ ↦ rhoP F.isTree α i ℓ * F.tanPhi i := by rfl
@[simp] theorem rhoQ_apply (i ℓ) : rhoQ F α i ℓ = rhoP F.isTree α i ℓ * F.tanPhi i := by rfl
/-- Downstream branch-flow sensitivity vector of `ρ` on line `ℓ` with respect to coordinate `k`. -/
noncomputable def flowResponseVec (ρ : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) : ℝ :=
  ρ ℓ.succ k + ∑ j ∈ downstreamNodes hG ℓ.succ, ρ j k
theorem flowResponseVec_def (ρ) :
    flowResponseVec hG ρ = fun ℓ k ↦ ρ ℓ.succ k + ∑ j ∈ downstreamNodes hG ℓ.succ, ρ j k := by rfl
@[simp] theorem flowResponseVec_apply (ρ ℓ k) :
    flowResponseVec hG ρ ℓ k = ρ ℓ.succ k + ∑ j ∈ downstreamNodes hG ℓ.succ, ρ j k := by rfl
theorem flowResponseVec_eq_sum_lineDownstreamNodes (ρ : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) :
    flowResponseVec hG ρ ℓ k = ∑ j ∈ lineDownstreamNodes hG ℓ, ρ j k :=
  (sum_lineDownstreamNodes hG ℓ fun j ↦ ρ j k).symm
/-- Root-path voltage-drop sensitivity vector at non-root bus `i.succ` for noise coordinate `k`. -/
noncomputable def voltResponseVec (i k : Fin n) : ℝ := ∑ ℓ ∈ rootPathLines F.isTree i.succ,
  (F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
    F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k)
theorem voltResponseVec_def : voltResponseVec F α = fun i k ↦ ∑ ℓ ∈ rootPathLines F.isTree i.succ,
    (F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
      F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k) := by rfl
@[simp] theorem voltResponseVec_apply (i k) : voltResponseVec F α i k =
    ∑ ℓ ∈ rootPathLines F.isTree i.succ, (F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
      F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k) := by rfl
/-- Randomized active DER generation `\tilde{g}_i^p(\xi) = g_i^p + \rho_i^p \xi`. -/
noncomputable def randGenP (i : Fin (n + 1)) : ℝ := s.gP i + ∑ k, rhoP hG α i k * ξ k
theorem randGenP_def : randGenP hG s α ξ = fun i ↦ s.gP i + ∑ k, rhoP hG α i k * ξ k := by rfl
@[simp] theorem randGenP_apply (i) :
    randGenP hG s α ξ i = s.gP i + ∑ k, rhoP hG α i k * ξ k := by rfl
/-- Equivalence between the upstream/downstream signed recourse policy and Schur-product `rhoP`. -/
theorem randGenP_eq_affine_policy (i : Fin (n + 1)) :
    s.gP i + (∑ ℓ : Fin n with i ∈ lineUpstreamNodes hG ℓ, α i ℓ * ξ ℓ) -
      (∑ ℓ : Fin n with i ∈ lineDownstreamNodes hG ℓ, α i ℓ * ξ ℓ) =
      s.gP i + ∑ ℓ : Fin n, rhoP hG α i ℓ * ξ ℓ := by
  simp only [Finset.sum_filter, add_sub_assoc]; congr 1; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [rhoP_apply, topologyMatrix_apply]
  by_cases hu : i ∈ lineUpstreamNodes hG ℓ
  · simp [hu, Finset.disjoint_left.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes hG ℓ) hu]
  · by_cases hd : i ∈ lineDownstreamNodes hG ℓ <;> simp [hu, hd]
/-- Randomized reactive DER generation `\tilde{g}_i^q(\xi) = g_i^q + \rho_i^q \xi`. -/
noncomputable def randGenQ (i : Fin (n + 1)) : ℝ := s.gQ i + ∑ k, rhoQ F α i k * ξ k
theorem randGenQ_def : randGenQ F s α ξ = fun i ↦ s.gQ i + ∑ k, rhoQ F α i k * ξ k := by rfl
@[simp] theorem randGenQ_apply (i) : randGenQ F s α ξ i = s.gQ i + ∑ k, rhoQ F α i k * ξ k := by rfl
/-- Randomized active branch power flow `\tilde{f}_\ell^p(\xi)`. -/
noncomputable def randFlowP (ℓ : Fin n) : ℝ :=
  s.fP ℓ - ∑ k, flowResponseVec hG (rhoP hG α) ℓ k * ξ k
theorem randFlowP_def :
    randFlowP hG s α ξ = fun ℓ ↦ s.fP ℓ - ∑ k, flowResponseVec hG (rhoP hG α) ℓ k * ξ k := by rfl
@[simp] theorem randFlowP_apply (ℓ) :
    randFlowP hG s α ξ ℓ = s.fP ℓ - ∑ k, flowResponseVec hG (rhoP hG α) ℓ k * ξ k := by rfl
/-- Randomized reactive branch power flow `\tilde{f}_\ell^q(\xi)`. -/
noncomputable def randFlowQ (ℓ : Fin n) : ℝ :=
  s.fQ ℓ - ∑ k, flowResponseVec F.isTree (rhoQ F α) ℓ k * ξ k
theorem randFlowQ_def : randFlowQ F s α ξ =
    fun ℓ ↦ s.fQ ℓ - ∑ k, flowResponseVec F.isTree (rhoQ F α) ℓ k * ξ k := by rfl
@[simp] theorem randFlowQ_apply (ℓ) :
    randFlowQ F s α ξ ℓ = s.fQ ℓ - ∑ k, flowResponseVec F.isTree (rhoQ F α) ℓ k * ξ k := by rfl
/-- Randomized squared nodal voltage `\tilde{u}_i(\xi)` keeping substation `u_0` fixed. -/
noncomputable def randVoltSq : Fin (n + 1) → ℝ :=
  Fin.cases (s.u 0) fun i ↦ s.u i.succ + 2 * ∑ k : Fin n, voltResponseVec F α i k * ξ k
theorem randVoltSq_def : randVoltSq F s α ξ = Fin.cases (s.u 0)
    fun i ↦ s.u i.succ + 2 * ∑ k : Fin n, voltResponseVec F α i k * ξ k := by rfl
@[simp] theorem randVoltSq_zero : randVoltSq F s α ξ 0 = s.u 0 := by rfl
@[simp] theorem randVoltSq_succ (i) :
    randVoltSq F s α ξ i.succ = s.u i.succ + 2 * ∑ k, voltResponseVec F α i k * ξ k := by rfl
/-- Bundled randomized OPF dispatch state under noise realization `ξ`. -/
noncomputable def randDispatch : OPFDispatch n := ⟨randGenP F.isTree s α ξ, randGenQ F s α ξ,
  randVoltSq F s α ξ, randFlowP F.isTree s α ξ, randFlowQ F s α ξ⟩
theorem randDispatch_def : randDispatch F s α ξ = ⟨randGenP F.isTree s α ξ, randGenQ F s α ξ,
    randVoltSq F s α ξ, randFlowP F.isTree s α ξ, randFlowQ F s α ξ⟩ := by rfl
@[simp] theorem randDispatch_gP : (randDispatch F s α ξ).gP = randGenP F.isTree s α ξ := by rfl
@[simp] theorem randDispatch_gQ : (randDispatch F s α ξ).gQ = randGenQ F s α ξ := by rfl
@[simp] theorem randDispatch_u : (randDispatch F s α ξ).u = randVoltSq F s α ξ := by rfl
@[simp] theorem randDispatch_fP : (randDispatch F s α ξ).fP = randFlowP F.isTree s α ξ := by rfl
@[simp] theorem randDispatch_fQ : (randDispatch F s α ξ).fQ = randFlowQ F s α ξ := by rfl
@[simp] theorem randDispatch_zero : randDispatch F s α 0 = s :=
  OPFDispatch.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    (funext (Fin.cases (by simp) fun _ ↦ by simp)) (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
/-- Affine decomposition of operational generation cost under perturbed DER output `randGenP`. -/
theorem dopfCost_randGenP : dopfCost F (randGenP F.isTree s α ξ) =
    dopfCost F s.gP + ∑ k : Fin n, (∑ i : Fin (n + 1), F.cost i * rhoP F.isTree α i k) * ξ k := by
  simp only [dopfCost_apply, randGenP_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end AffineRecourse

/-! ### 4. System Response Identities, Sensitivity Lower Bound, and Constructive Policies -/
section SystemResponse
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
/-- Every balanced policy `α` has zero column sums in `rhoP` for every line `k`. -/
theorem sum_rhoP_eq_zero {hG : G.IsTree} {α : Fin (n + 1) → Fin n → ℝ}
    (hbal : IsBalancedPolicy hG α) (k : Fin n) : (∑ i : Fin (n + 1), rhoP hG α i k) = 0 := by
  have hterm (i : Fin (n + 1)) : rhoP hG α i k = (if i ∈ lineUpstreamNodes hG k then α i k else 0) -
      (if i ∈ lineDownstreamNodes hG k then α i k else 0) := by
    rw [rhoP_apply, topologyMatrix_apply]; by_cases hu : i ∈ lineUpstreamNodes hG k
    · simp [hu, Finset.disjoint_left.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes hG k) hu]
    · by_cases hd : i ∈ lineDownstreamNodes hG k <;> simp [hu, hd]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, (hbal k).1, (hbal k).2, sub_self]
private lemma root_balance_of_col_sum_zero {d : Fin n → ℝ} {g : Fin (n + 1) → ℝ}
    {ρ : Fin (n + 1) → Fin n → ℝ} (hg0 : g 0 = ∑ m : Fin n, (d m - g m.succ))
    (hcol : ∀ k : Fin n, (∑ i : Fin (n + 1), ρ i k) = 0) (ξ : Fin n → ℝ) :
    g 0 + (∑ k, ρ 0 k * ξ k) = ∑ m : Fin n, (d m - (g m.succ + ∑ k, ρ m.succ k * ξ k)) := by
  have hsum : (∑ i : Fin (n + 1), ∑ k : Fin n, ρ i k * ξ k) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.sum_mul, hcol k]; ring
  rw [Fin.sum_univ_succ] at hsum; have hrhs : (∑ m : Fin n, (d m - (g m.succ + ∑ k, ρ m.succ k *
      ξ k))) = (∑ m, (d m - g m.succ)) - ∑ m : Fin n, ∑ k, ρ m.succ k * ξ k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, ← hg0]; linarith
private lemma flow_balance_perturbation (hG : G.IsTree) {d f : Fin n → ℝ} {g : Fin (n + 1) → ℝ}
    (hf : ∀ ℓ, f ℓ = d ℓ - g ℓ.succ + ∑ m ∈ downstreamLines hG ℓ, (d m - g m.succ))
    (ρ : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin n) :
    f ℓ - (∑ k, flowResponseVec hG ρ ℓ k * ξ k) = d ℓ - (g ℓ.succ + ∑ k, ρ ℓ.succ k * ξ k) +
      ∑ m ∈ downstreamLines hG ℓ, (d m - (g m.succ + ∑ k, ρ m.succ k * ξ k)) := by
  simp only [flowResponseVec_apply, sum_downstreamNodes_succ, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul]; rw [Finset.sum_comm (s := Finset.univ)]
  have hsplit : (∑ m ∈ downstreamLines hG ℓ, (d m - (g m.succ + ∑ k, ρ m.succ k * ξ k))) =
      (∑ m ∈ downstreamLines hG ℓ, (d m - g m.succ)) -
        ∑ m ∈ downstreamLines hG ℓ, ∑ k, ρ m.succ k * ξ k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hf ℓ]; ring
/-- Active substation balance is preserved under `randGenP` for every balanced policy `α`. -/
theorem randGenP_zero_eq_balance {F : DistributionFeeder n} {dP : Fin n → ℝ} {s : OPFDispatch n}
    {α : Fin (n + 1) → Fin n → ℝ} (hg0 : s.gP 0 = ∑ m : Fin n, (dP m - s.gP m.succ))
    (hbal : IsBalancedPolicy F.isTree α) (ξ : Fin n → ℝ) :
    randGenP F.isTree s α ξ 0 = ∑ m : Fin n, (dP m - randGenP F.isTree s α ξ m.succ) :=
  root_balance_of_col_sum_zero hg0 (sum_rhoP_eq_zero hbal) ξ
/-- Active branch-flow cut balance holds identically for `randFlowP` and `randGenP`. -/
theorem randFlowP_eq_balance {F : DistributionFeeder n} {dP : Fin n → ℝ} {s : OPFDispatch n}
    (hfP : ∀ ℓ, s.fP ℓ = dP ℓ - s.gP ℓ.succ +
      ∑ m ∈ downstreamLines F.isTree ℓ, (dP m - s.gP m.succ))
    (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin n) :
    randFlowP F.isTree s α ξ ℓ = dP ℓ - randGenP F.isTree s α ξ ℓ.succ +
      ∑ m ∈ downstreamLines F.isTree ℓ, (dP m - randGenP F.isTree s α ξ m.succ) :=
  flow_balance_perturbation F.isTree hfP (rhoP F.isTree α) ξ ℓ
/-- Reactive branch-flow cut balance holds identically for `randFlowQ` and `randGenQ`. -/
theorem randFlowQ_eq_balance {F : DistributionFeeder n} {dQ : Fin n → ℝ} {s : OPFDispatch n}
    (hfQ : ∀ ℓ, s.fQ ℓ = dQ ℓ - s.gQ ℓ.succ +
      ∑ m ∈ downstreamLines F.isTree ℓ, (dQ m - s.gQ m.succ))
    (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin n) :
    randFlowQ F s α ξ ℓ = dQ ℓ - randGenQ F s α ξ ℓ.succ +
      ∑ m ∈ downstreamLines F.isTree ℓ, (dQ m - randGenQ F s α ξ m.succ) :=
  flow_balance_perturbation F.isTree hfQ (rhoQ F α) ξ ℓ
/-- Nodal squared-voltage drop along `rootPathLines` holds identically under `randVoltSq`. -/
theorem randVoltSq_eq_drop {F : DistributionFeeder n} {s : OPFDispatch n}
    (hu : ∀ i : Fin n, s.u i.succ = s.u 0 -
      2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ, (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ))
    (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    randVoltSq F s α ξ i.succ = randVoltSq F s α ξ 0 - 2 * ∑ ℓ ∈ rootPathLines F.isTree i.succ,
      (randFlowP F.isTree s α ξ ℓ * F.r ℓ + randFlowQ F s α ξ ℓ * F.x ℓ) := by
  have hlin (ℓ : Fin n) : randFlowP F.isTree s α ξ ℓ * F.r ℓ + randFlowQ F s α ξ ℓ * F.x ℓ =
      (s.fP ℓ * F.r ℓ + s.fQ ℓ * F.x ℓ) - ∑ k,
        (F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
          F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k) * ξ k := by
    simp only [randFlowP_apply, randFlowQ_apply, sub_mul, Finset.sum_mul]
    have hsum : (∑ k, flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * ξ k * F.r ℓ) +
        (∑ k, flowResponseVec F.isTree (rhoQ F α) ℓ k * ξ k * F.x ℓ) =
        ∑ k, (F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
          F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k) * ξ k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  simp only [randVoltSq_succ, randVoltSq_zero, voltResponseVec_apply, hlin, Finset.sum_sub_distrib,
    Finset.sum_mul]; rw [Finset.sum_comm (s := Finset.univ), hu i]; ring
/-- Full `IsDOPFBalanced` preservation for balanced policies under uniform `tanPhi`. -/
theorem isDOPFBalanced_randDispatch {F : DistributionFeeder n} {dP dQ : Fin n → ℝ}
    {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ} (hs : IsDOPFBalanced F dP dQ s)
    (hbal : IsBalancedPolicy F.isTree α) (htan : ∀ i : Fin (n + 1), F.tanPhi i = F.tanPhi 0)
    (ξ : Fin n → ℝ) : IsDOPFBalanced F dP dQ (randDispatch F s α ξ) := by
  obtain ⟨hgP0, hgQ0, hu0, hfP, hfQ, hu⟩ := hs
  refine ⟨randGenP_zero_eq_balance hgP0 hbal ξ, root_balance_of_col_sum_zero hgQ0 (fun k ↦ ?_) ξ,
    hu0, randFlowP_eq_balance hfP α ξ, randFlowQ_eq_balance hfQ α ξ, randVoltSq_eq_drop hu α ξ⟩
  have hc : (∑ i, rhoQ F α i k) = (∑ i, rhoP F.isTree α i k) * F.tanPhi 0 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [rhoQ_apply, htan i]
  rw [hc, sum_rhoP_eq_zero hbal k, zero_mul]
/-- Diagonal active branch-flow sensitivity equals `-1` for every balanced policy `α`. -/
theorem flowResponseVec_rhoP_self {hG : G.IsTree} {α : Fin (n + 1) → Fin n → ℝ}
    (hbal : IsBalancedPolicy hG α) (ℓ : Fin n) : flowResponseVec hG (rhoP hG α) ℓ ℓ = -1 := by
  rw [flowResponseVec_eq_sum_lineDownstreamNodes]
  have hcongr : (∑ j ∈ lineDownstreamNodes hG ℓ, rhoP hG α j ℓ) =
      -∑ j ∈ lineDownstreamNodes hG ℓ, α j ℓ := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [rhoP_apply, topologyMatrix_apply, hj,
      Finset.disjoint_right.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes hG ℓ) hj]
  rw [hcongr, (hbal ℓ).2]
/-- Single-coordinate noise `Pi.single ℓ x` shifts active flow on line `ℓ` by `x`. -/
theorem randFlowP_single_self {hG : G.IsTree} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hbal : IsBalancedPolicy hG α) (ℓ : Fin n) (x : ℝ) :
    randFlowP hG s α (Pi.single ℓ x) ℓ = s.fP ℓ + x := by
  rw [randFlowP_apply, Fintype.sum_eq_single ℓ fun k hk ↦ by simp [Pi.single_eq_of_ne hk],
    Pi.single_eq_same, flowResponseVec_rhoP_self hbal ℓ]; ring
/-- Coordinate lower bound `σ ℓ` on the Euclidean norm of weighted active branch-flow responses. -/
theorem sigma_le_norm_flowResponseVec {hG : G.IsTree} {α : Fin (n + 1) → Fin n → ℝ}
    (hbal : IsBalancedPolicy hG α) {σ : Fin n → ℝ} {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    σ ℓ ≤ ‖WithLp.toLp 2 (fun k ↦ flowResponseVec hG (rhoP hG α) ℓ k * σ k)‖ := by
  have hcoord := PiLp.norm_apply_le (p := 2)
    (WithLp.toLp 2 (fun k ↦ flowResponseVec hG (rhoP hG α) ℓ k * σ k)) ℓ
  change |flowResponseVec hG (rhoP hG α) ℓ ℓ * σ ℓ| ≤ _ at hcoord
  rwa [flowResponseVec_rhoP_self hbal ℓ, neg_one_mul, abs_neg, abs_of_nonneg hσ] at hcoord
private lemma isBalancedPolicy_pair_of_mem_upstream (hG : G.IsTree) {u : Fin n → Fin (n + 1)}
    (hu : ∀ ℓ, u ℓ ∈ lineUpstreamNodes hG ℓ) :
    IsBalancedPolicy hG fun i ℓ ↦ if i = u ℓ ∨ i = ℓ.succ then 1 else 0 := fun ℓ ↦ ⟨by
  rw [Finset.sum_eq_single (u ℓ)]; · simp
  · exact fun i hi hne ↦ by simp [hne, ((mem_lineUpstreamNodes_iff hG ℓ i).mp hi).1]
  · exact fun h ↦ absurd (hu ℓ) h, by
  rw [Finset.sum_eq_single ℓ.succ]; · simp
  · intro i hi hne; have hiu : i ≠ u ℓ := fun heq ↦ Finset.disjoint_left.mp
      (disjoint_lineUpstreamNodes_lineDownstreamNodes hG ℓ) (heq ▸ hu ℓ) hi
    simp [hiu, hne]
  · exact fun h ↦ absurd (succ_mem_lineDownstreamNodes hG ℓ) h⟩
/-- Constructive local-edge recourse policy supported on `lineParent hG ℓ` and `ℓ.succ`. -/
noncomputable def localPolicy (hG : G.IsTree) : Fin (n + 1) → Fin n → ℝ :=
  fun i ℓ ↦ if i = lineParent hG ℓ ∨ i = ℓ.succ then 1 else 0
theorem localPolicy_def (hG : G.IsTree) :
    localPolicy hG = fun i ℓ ↦ if i = lineParent hG ℓ ∨ i = ℓ.succ then 1 else 0 := by rfl
@[simp] theorem localPolicy_apply (hG : G.IsTree) (i ℓ) :
    localPolicy hG i ℓ = if i = lineParent hG ℓ ∨ i = ℓ.succ then 1 else 0 := by rfl
/-- `localPolicy hG` satisfies `IsBalancedPolicy hG` on every rooted tree `G`. -/
theorem isBalancedPolicy_localPolicy (hG : G.IsTree) : IsBalancedPolicy hG (localPolicy hG) :=
  isBalancedPolicy_pair_of_mem_upstream hG (lineParent_mem_lineUpstreamNodes hG)
/-- Under `localPolicy hG`, active flow perturbations decouple across lines (`-I_n`). -/
theorem flowResponseVec_rhoP_localPolicy (hG : G.IsTree) (ℓ k : Fin n) :
    flowResponseVec hG (rhoP hG (localPolicy hG)) ℓ k = if k = ℓ then -1 else 0 := by
  rcases eq_or_ne k ℓ with rfl | hne
  · simp only [↓reduceIte]; exact flowResponseVec_rhoP_self (isBalancedPolicy_localPolicy hG) k
  · simp only [hne, ↓reduceIte]; rw [flowResponseVec_eq_sum_lineDownstreamNodes]
    have hterm (j : Fin (n + 1)) : rhoP hG (localPolicy hG) j k =
        (if j = lineParent hG k then (1 : ℝ) else 0) - (if j = k.succ then 1 else 0) := by
      rw [rhoP_apply, topologyMatrix_apply, localPolicy_apply]
      rcases eq_or_ne j (lineParent hG k) with rfl | hjp
      · simp [lineParent_mem_lineUpstreamNodes hG k, lineParent_ne_succ hG k]
      · exact (eq_or_ne j k.succ).elim (fun h ↦ by subst h; simp [hjp]) fun hjs ↦ by simp [hjp, hjs]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    by_cases hk : k.succ ∈ lineDownstreamNodes hG ℓ <;>
      simp [hk, lineParent_mem_lineDownstreamNodes_iff hG hne]
/-- Constructive substation-counterbalanced recourse policy supported on `0` and `ℓ.succ`. -/
def substationPolicy : Fin (n + 1) → Fin n → ℝ := fun i ℓ ↦ if i = 0 ∨ i = ℓ.succ then 1 else 0
theorem substationPolicy_def : (substationPolicy : Fin (n + 1) → Fin n → ℝ) =
    fun i ℓ ↦ if i = 0 ∨ i = ℓ.succ then 1 else 0 := by rfl
@[simp] theorem substationPolicy_apply (i : Fin (n + 1)) (ℓ : Fin n) :
    substationPolicy i ℓ = if i = 0 ∨ i = ℓ.succ then 1 else 0 := by rfl
/-- `substationPolicy` satisfies `IsBalancedPolicy hG` on every rooted tree `G`. -/
theorem isBalancedPolicy_substationPolicy (hG : G.IsTree) : IsBalancedPolicy hG substationPolicy :=
  isBalancedPolicy_pair_of_mem_upstream hG (zero_mem_lineUpstreamNodes hG)
/-- Under `substationPolicy`, line `ℓ` accumulates `-1` on its downstream `subtreeLines hG ℓ`. -/
theorem flowResponseVec_rhoP_substationPolicy (hG : G.IsTree) (ℓ k : Fin n) :
    flowResponseVec hG (rhoP hG substationPolicy) ℓ k = if k ∈ subtreeLines hG ℓ then -1 else 0 :=
  by
  rw [flowResponseVec_eq_sum_lineDownstreamNodes]
  have hterm : ∀ j ∈ lineDownstreamNodes hG ℓ,
      rhoP hG substationPolicy j k = if j = k.succ then (-1 : ℝ) else 0 := fun j hj ↦ by
    have hj0 : j ≠ 0 := fun h0 ↦
      not_isTreeAncestor_succ_zero hG ℓ (h0 ▸ (mem_lineDownstreamNodes_iff hG ℓ j).mp hj)
    rw [rhoP_apply, topologyMatrix_apply, substationPolicy_apply]
    exact (eq_or_ne j k.succ).elim (fun h ↦ by subst h; simp) fun hjk ↦ by simp [hj0, hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hk : k ∈ subtreeLines hG ℓ <;> simp_all
end SystemResponse

/-! ### 5. Concrete Radial Tree Constructors and Branching Feeder Non-Vacuity -/
section ConcreteFeeders
variable {n : ℕ}
/-- Simple graph on `Fin (n + 1)` induced by parent map `parent` on `1..n` and `0 ↦ 0`. -/
def parentTree (parent : Fin n → Fin (n + 1)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.graphOfParentMap (Fin.cases 0 parent)
theorem parentTree_def (parent : Fin n → Fin (n + 1)) :
    parentTree parent = SimpleGraph.graphOfParentMap (Fin.cases 0 parent) := by rfl
private lemma exists_iterate_parent_eq_zero {parent : Fin n → Fin (n + 1)}
    (hparent : ∀ ℓ : Fin n, parent ℓ < ℓ.succ) (v : Fin (n + 1)) :
    ∃ k, (Fin.cases (0 : Fin (n + 1)) parent)^[k] v = 0 := by
  suffices ∀ d (u : Fin (n + 1)), u.val ≤ d → ∃ k, (Fin.cases 0 parent)^[k] u = 0 from
    this v.val v le_rfl
  intro d; induction d with
  | zero => exact fun u hu ↦ ⟨0, Fin.ext (Nat.eq_zero_of_le_zero hu)⟩
  | succ d ih =>
    intro u hu; rcases eq_or_ne u 0 with rfl | hu0; · exact ⟨0, rfl⟩
    obtain ⟨ℓ, rfl⟩ := Fin.eq_succ_of_ne_zero hu0; rw [Fin.val_succ] at hu
    have hlt : (parent ℓ).val < ℓ.val + 1 := hparent ℓ; obtain ⟨k, hk⟩ := ih (parent ℓ) (by omega)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, Fin.cases_succ, hk]⟩
/-- Any parent assignment `parent : Fin n → Fin (n + 1)` with `parent ℓ < ℓ.succ` induces a tree. -/
theorem isTree_parentTree {parent : Fin n → Fin (n + 1)} (h : ∀ ℓ, parent ℓ < ℓ.succ) :
    (parentTree parent).IsTree :=
  SimpleGraph.isTree_graphOfParentMap (r := 0) rfl (exists_iterate_parent_eq_zero h)
@[simp] theorem lineParent_isTree_parentTree {parent : Fin n → Fin (n + 1)}
    (hparent : ∀ ℓ : Fin n, parent ℓ < ℓ.succ) (ℓ : Fin n) :
    lineParent (isTree_parentTree hparent) ℓ = parent ℓ := by
  let pSub : {p : Fin (n + 1) → Fin (n + 1) // p 0 = 0 ∧ ∀ v, ∃ k, p^[k] v = 0} :=
    ⟨Fin.cases 0 parent, rfl, exists_iterate_parent_eq_zero hparent⟩
  have hinv := congrArg Subtype.val
    ((SimpleGraph.rootedTreeEquivParentMap (0 : Fin (n + 1))).right_inv pSub)
  exact (lineParent_apply _ ℓ).trans (congrFun hinv ℓ.succ)
section FeederBuilders
variable (r x fMax : Fin n → ℝ) (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (n + 1) → ℝ)
/-- Construct a radial line feeder `0 → 1 → ⋯ → n`. -/
def pathFeeder : DistributionFeeder n := ⟨parentTree Fin.castSucc,
  isTree_parentTree fun _ ↦ Fin.castSucc_lt_succ,
  r, x, fMax, gMinP, gMaxP, gMinQ, gMaxQ, vMin, vMax, cost, tanPhi⟩
theorem pathFeeder_def : pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi =
    ⟨parentTree Fin.castSucc, isTree_parentTree fun _ ↦ Fin.castSucc_lt_succ,
      r, x, fMax, gMinP, gMaxP, gMinQ, gMaxQ, vMin, vMax, cost, tanPhi⟩ := by rfl
@[simp] theorem lineParent_pathFeeder (ℓ : Fin n) :
    lineParent (pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi).isTree ℓ =
      ℓ.castSucc := lineParent_isTree_parentTree (fun _ ↦ Fin.castSucc_lt_succ) ℓ
/-- Construct a star distribution feeder connecting every customer bus `ℓ.succ` directly to `0`. -/
def starFeeder : DistributionFeeder n := ⟨parentTree fun _ ↦ 0,
  isTree_parentTree fun ℓ ↦ Fin.succ_pos ℓ,
  r, x, fMax, gMinP, gMaxP, gMinQ, gMaxQ, vMin, vMax, cost, tanPhi⟩
theorem starFeeder_def : starFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi =
    ⟨parentTree fun _ ↦ 0, isTree_parentTree fun ℓ ↦ Fin.succ_pos ℓ,
      r, x, fMax, gMinP, gMaxP, gMinQ, gMaxQ, vMin, vMax, cost, tanPhi⟩ := by rfl
@[simp] theorem lineParent_starFeeder (ℓ : Fin n) :
    lineParent (starFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi).isTree ℓ = 0 :=
  lineParent_isTree_parentTree (fun m ↦ Fin.succ_pos m) ℓ
end FeederBuilders
/-- Non-vacuity witness on a branching 4-bus Y-feeder (`0 → 1`, `1 → 2`, `1 → 3`). -/
theorem branchingFourBus_dopfFeasible_witness :
    ∃ (F : DistributionFeeder 3) (dP dQ : Fin 3 → ℝ) (s : OPFDispatch 3),
      lineParent F.isTree 0 = 0 ∧ lineParent F.isTree 1 = 1 ∧ lineParent F.isTree 2 = 1 ∧
      topologyMatrix F.isTree 2 2 = 0 ∧ IsDOPFFeasible F dP dQ s ∧
      IsBalancedPolicy F.isTree (localPolicy F.isTree) ∧
      ∀ ξ : Fin 3 → ℝ, IsDOPFBalanced F dP dQ (randDispatch F s (localPolicy F.isTree) ξ) := by
  let par : Fin 3 → Fin 4 := ![0, 1, 1]; have hpar : ∀ ℓ : Fin 3, par ℓ < ℓ.succ := by decide
  let F : DistributionFeeder 3 := ⟨parentTree par, isTree_parentTree hpar, fun _ ↦ 1 / 100,
    fun _ ↦ 1 / 100, fun _ ↦ 10, fun _ ↦ -10, fun _ ↦ 10, fun _ ↦ -10, fun _ ↦ 10,
    fun _ ↦ 9 / 10, fun _ ↦ 11 / 10, ![1, 2, 2, 2], fun _ ↦ 1 / 2⟩
  let dP : Fin 3 → ℝ := ![1, 1, 1]; let dQ : Fin 3 → ℝ := ![0, 0, 0]
  let s : OPFDispatch 3 := ⟨![3, 0, 0, 0], ![0, 0, 0, 0], ![1, 47 / 50, 23 / 25, 23 / 25],
    ![3, 1, 1], ![0, 0, 0]⟩
  have hl0 : lineParent F.isTree 0 = 0 := lineParent_isTree_parentTree hpar 0
  have hl1 : lineParent F.isTree 1 = 1 := lineParent_isTree_parentTree hpar 1
  have hl2 : lineParent F.isTree 2 = 1 := lineParent_isTree_parentTree hpar 2
  have hT22 : topologyMatrix F.isTree 2 2 = 0 := by
    have hu : (2 : Fin 4) ∉ lineUpstreamNodes F.isTree 2 := by
      rw [mem_lineUpstreamNodes_iff, isTreeAncestor_succ_iff, hl2]
      change ¬ ((2 : Fin 4) ≠ 3 ∧ ((3 : Fin 4) = 2 ∨ IsTreeAncestor F.isTree 2 (0 : Fin 3).succ))
      rw [isTreeAncestor_succ_iff, hl0]; simp
    have hd : (2 : Fin 4) ∉ lineDownstreamNodes F.isTree 2 := by
      rw [mem_lineDownstreamNodes_iff]; change ¬ IsTreeAncestor F.isTree 3 (1 : Fin 3).succ
      rw [isTreeAncestor_succ_iff, hl1]
      change ¬ ((2 : Fin 4) = 3 ∨ IsTreeAncestor F.isTree 3 (0 : Fin 3).succ)
      rw [isTreeAncestor_succ_iff, hl0]; simp
    simp [hu, hd]
  have hfeas : IsDOPFFeasible F dP dQ s := by
    rw [isDOPFFeasible_iff_isLinDistFlowFeasible F (fun _ ↦ by norm_num [F]),
      Optimization.isLinDistFlowFeasible_iff]
    simp only [Optimization.isDistFlowOhm_iff, Optimization.isVoltageBounded_iff,
      Optimization.isBranchThermalBounded_iff]
    refine ⟨by norm_num [Fin.sum_univ_three, s, dP], by norm_num [Fin.sum_univ_three, s, dQ],
      fun i ↦ by fin_cases i <;> norm_num [F, s], rfl, ?_, ?_,
      fun ℓ ↦ by fin_cases ℓ <;> simp [hl0, hl1, hl2, F, s] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [s], Fin.cases (by simp [s]) fun j ↦ by
        simp only [Fin.cases_succ]; fin_cases j <;> norm_num [F, s],
      fun ℓ ↦ by fin_cases ℓ <;> norm_num [F, s]⟩
    · refine Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ ?_; simp only [Fin.cases_succ]
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three,
        ElectricalNetwork.directedIncidenceMatrix_apply, hl0, hl1, hl2, s, dP]; norm_num
    · refine Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ ?_; simp only [Fin.cases_succ]
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three,
        ElectricalNetwork.directedIncidenceMatrix_apply, hl0, hl1, hl2, s, dQ]
  exact ⟨F, dP, dQ, s, hl0, hl1, hl2, hT22, hfeas, isBalancedPolicy_localPolicy F.isTree,
    fun ξ ↦ isDOPFBalanced_randDispatch hfeas.1 (isBalancedPolicy_localPolicy F.isTree)
      (fun _ ↦ rfl) ξ⟩
end ConcreteFeeders
end Papers.arxiv_2004_03921
end
