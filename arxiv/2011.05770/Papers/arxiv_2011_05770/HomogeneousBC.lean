module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Rank
public import Papers.arxiv_2011_05770.Covers
public import Papers.arxiv_2011_05770.Operators
public import TauCeti.GroupTheory.FreeGroup.Linear
public import TauCeti.GroupTheory.GraphOfGroups.PathGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Serre.Line
import TauCeti.GroupTheory.GraphOfGroups.Rank
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Homogeneous Boundary Conditions and Towers Converging to Infinity

Formalizes Section 3 of `arXiv:2011.05770v1` on sequences and towers of finite homogeneous covers
(corresponding to finite-index normal subgroups of $\mathbb{F}_\ell$) whose normalized eigenvalue
counting measures converge to the tree density of states:

* `ConvergesToInfinity`, `convergesToInfinity_iff_eventually_disjoint`,
  `convergesToInfinity_iff_iInf_eq_bot_of_antitone`: Condition K for sequences of subgroups,
  equivalence with $\bigcap_n H_n = \{1\}$ for decreasing towers, and stability under pullback
  along injective homomorphisms.
* `tendsto_eigenvalueCountingMeasure_cosetPerm`, `tendsto_cosetEigenvalueCountingMeasure`:
  Theorem 3.1, showing that for every sequence of finite-index normal subgroups of
  $\mathbb{F}_\ell$ converging to infinity, the normalized eigenvalue counting measures converge
  weakly to the tree density of states `dosMeasure ℓ p P` (in fact all moments stabilize
  identically for large $n$).
* `knPerm`, `knGraph`, `knSpanningTree`, `knEmbedding`, `knEmbedding_injective`,
  `knEmbedding_range_index`: Proposition 3.3, embedding $\mathbb{F}_\ell$ for $\ell > 2$ into
  $\mathbb{F}_2$ as an index-$(\ell - 1)$ subgroup via the covering graph $\mathcal{K}_{\ell - 1}$
  on $\mathbb{Z}/(\ell - 1)\mathbb{Z}$.
* `h2Perm`, `h2Graph`, `h2SpanningTree`, `injective_freeGroup_lift_h2Generators`: the remark
  following Proposition 3.3 constructing the 2-vertex 4-edge cover $\mathcal{H}_2$ of the
  2-petal rose to prove that $a^2, ab, ab^{-1}$ freely generate a rank-3 subgroup of
  $\mathbb{F}_2$.
* `sanovHom`, `sanovSubgroup`, `sanovHom_range_eq`, `exists_injective_freeGroup_SL2Z_of_two_le`:
  Proposition 3.4, embedding $\mathbb{F}_\ell$ ($\ell \ge 2$) into $\mathrm{SL}(2, \mathbb{Z})$
  via Proposition 3.3 and Sanov's theorem, together with the explicit congruence-type
  characterization of the Sanov subgroup.
* `congSubgroup`, `congSubgroup_normal`, `congSubgroup_finiteIndex`, `congSubgroup_antitone`,
  `congSubgroup_convergesToInfinity`: Proposition 3.5, the decreasing tower of principal
  $2^n$-congruence subgroups of $\mathrm{SL}(2, \mathbb{Z})$.
* `exists_tower_normal_finiteIndex_tendsto_dosMeasure`: Theorem 3.2, existence for every
  $\ell \in \mathbb{N}$ of a decreasing tower of finite-index normal subgroups of
  $\mathbb{F}_\ell$ converging to infinity, yielding towers of finite homogeneous covers whose
  normalized eigenvalue counting measures converge to `dosMeasure ℓ p P`.

## Source correspondence

* Section 3: Condition K and subgroup restriction (`ConvergesToInfinity`), Theorem 3.1,
  Theorem 3.2, Proposition 3.3, the $\mathcal{H}_2$ remark, Proposition 3.4, and Proposition 3.5.

## Formalization notes

The prose in Section 3 writes $H_n \subset H_{n+1}$ when characterizing a tower of finite covers
$\mathcal{C}_{n+1} \to \mathcal{C}_n$; the intended condition is a decreasing sequence
$H_{n+1} \le H_n$ (`Antitone H`), matching the covering condition
$\pi_1(\mathcal{C}_{n+1}) \le \pi_1(\mathcal{C}_n)$ and Proposition 3.5.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace MatrixGroups

namespace Papers.arxiv_2011_05770

section ConditionKAndTowers

/-- A sequence of subgroups `H : ℕ → Subgroup G` converges to infinity when every non-identity
element `h ≠ 1` lies in `H n` for only finitely many `n`. -/
def ConvergesToInfinity {G : Type*} [Group G] (H : ℕ → Subgroup G) : Prop :=
  ∀ h : G, h ≠ 1 → ∃ N : ℕ, ∀ n ≥ N, h ∉ H n

/-- Definitional characterization of `ConvergesToInfinity`. -/
theorem convergesToInfinity_iff {G : Type*} [Group G] (H : ℕ → Subgroup G) :
    ConvergesToInfinity H ↔ ∀ h : G, h ≠ 1 → ∃ N : ℕ, ∀ n ≥ N, h ∉ H n :=
  Iff.rfl

/-- Filter characterization of `ConvergesToInfinity`. -/
theorem convergesToInfinity_iff_eventually_notMem {G : Type*} [Group G] (H : ℕ → Subgroup G) :
    ConvergesToInfinity H ↔ ∀ h : G, h ≠ 1 → ∀ᶠ n in atTop, h ∉ H n := by
  simp only [convergesToInfinity_iff, eventually_atTop, ge_iff_le]

/-- A sequence of subgroups converges to infinity iff it is eventually disjoint from every finite
set not containing `1`. -/
theorem convergesToInfinity_iff_eventually_disjoint {G : Type*} [Group G] (H : ℕ → Subgroup G) :
    ConvergesToInfinity H ↔
      ∀ F : Finset G, (1 : G) ∉ F → ∀ᶠ n in atTop, Disjoint (H n : Set G) (F : Set G) := by
  rw [convergesToInfinity_iff_eventually_notMem]
  constructor
  · intro hK F h1
    have hall : ∀ᶠ n in atTop, ∀ h ∈ F, h ∉ H n := by
      rw [Filter.eventually_all_finset]
      intro h hh
      exact hK h (fun heq ↦ h1 (heq ▸ hh))
    filter_upwards [hall] with n hn
    exact Set.disjoint_left.mpr fun h hh1 hh2 ↦ hn h hh2 hh1
  · intro hF h hne
    have h1 : (1 : G) ∉ ({h} : Finset G) := by simp [hne.symm]
    filter_upwards [hF {h} h1] with n hn hmem
    exact Set.disjoint_left.mp hn hmem (Finset.mem_coe.mpr (Finset.mem_singleton_self h))

/-- Any sequence of subgroups converging to infinity has trivial intersection. -/
theorem iInf_eq_bot_of_convergesToInfinity {G : Type*} [Group G] {H : ℕ → Subgroup G}
    (hK : ConvergesToInfinity H) :
    ⨅ n, H n = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  by_contra hne
  obtain ⟨N, hN⟩ := hK h hne
  exact hN N le_rfl (Subgroup.mem_iInf.mp hh N)

/-- For a decreasing sequence (`Antitone H`), converging to infinity is equivalent to having
trivial intersection `⨅ n, H n = ⊥`. -/
theorem convergesToInfinity_iff_iInf_eq_bot_of_antitone {G : Type*} [Group G]
    {H : ℕ → Subgroup G} (hanti : Antitone H) :
    ConvergesToInfinity H ↔ ⨅ n, H n = ⊥ := by
  refine ⟨iInf_eq_bot_of_convergesToInfinity, fun hbot h hne ↦ ?_⟩
  have hnot : h ∉ (⨅ n, H n : Subgroup G) := by
    rw [hbot]
    exact hne
  obtain ⟨N, hN⟩ := not_forall.mp (mt Subgroup.mem_iInf.mpr hnot)
  exact ⟨N, fun n hn hmem ↦ hN (hanti hn hmem)⟩

/-- Restriction (pullback) along an injective homomorphism preserves convergence to infinity. -/
theorem comap_convergesToInfinity {K G : Type*} [Group K] [Group G] (φ : K →* G)
    (hφ : Function.Injective φ) {H : ℕ → Subgroup G} (hK : ConvergesToInfinity H) :
    ConvergesToInfinity fun n ↦ (H n).comap φ := by
  intro k hk
  obtain ⟨N, hN⟩ := hK (φ k) (fun heq ↦ hk (hφ (heq.trans (map_one φ).symm)))
  exact ⟨N, fun n hn hmem ↦ hN n hn hmem⟩

/-- Pullback of an antitone sequence of subgroups along any homomorphism remains antitone. -/
theorem comap_antitone {K G : Type*} [Group K] [Group G] (φ : K →* G)
    {H : ℕ → Subgroup G} (hanti : Antitone H) :
    Antitone fun n ↦ (H n).comap φ :=
  fun _ _ hab ↦ Subgroup.comap_mono (hanti hab)

/-- Pullback of a sequence with trivial intersection along an injective homomorphism also has
trivial intersection. -/
theorem comap_iInf_eq_bot {K G : Type*} [Group K] [Group G] (φ : K →* G)
    (hφ : Function.Injective φ) {H : ℕ → Subgroup G} (hbot : ⨅ n, H n = ⊥) :
    ⨅ n, (H n).comap φ = ⊥ := by
  rw [← Subgroup.comap_iInf, hbot]
  exact (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
    hφ ((Subgroup.mem_comap.mp hx).trans (map_one φ).symm)

end ConditionKAndTowers

section HomogeneousTheorem31

/-- Canonical `Fintype` instance on right cosets of a finite-index subgroup. -/
@[instance_reducible]
noncomputable def fintypeRightRelOfFiniteIndex {G : Type*} [Group G] (K : Subgroup G)
    [K.FiniteIndex] : Fintype (Quotient (QuotientGroup.rightRel K)) :=
  @QuotientGroup.fintypeQuotientRightRel G _ K K.fintypeQuotientOfFiniteIndex

/-- Normalized eigenvalue counting measure on the finite cover `cosetCover ℓ H` for a finite-index
subgroup `H ≤ FreeGroup (Fin ℓ)`. -/
noncomputable def cosetEigenvalueCountingMeasure {ℓ p : ℕ} [NeZero p]
    (H : Subgroup (FreeGroup (Fin ℓ))) [H.FiniteIndex] (P : BlockJacobiParams ℓ p) :
    ProbabilityMeasure ℝ :=
  @eigenvalueCountingMeasure _ (fintypeRightRelOfFiniteIndex H) (Classical.decEq _)
    ⟨Quotient.mk _ 1⟩ ℓ p _ (cosetPerm H) P

/-- `eigenvalueCountingMeasure` is independent of the choice of `Fintype` and `DecidableEq`
instances on the finite vertex set. -/
theorem eigenvalueCountingMeasure_congr_inst {V : Type*} (instF₁ instF₂ : Fintype V)
    (instD₁ instD₂ : DecidableEq V) [Nonempty V] {ℓ p : ℕ} [NeZero p]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    @eigenvalueCountingMeasure V instF₁ instD₁ _ ℓ p _ σ P =
      @eigenvalueCountingMeasure V instF₂ instD₂ _ ℓ p _ σ P := by
  obtain rfl : instF₁ = instF₂ := Subsingleton.elim _ _
  obtain rfl : instD₁ = instD₂ := Subsingleton.elim _ _
  rfl

/-- `cosetEigenvalueCountingMeasure` agrees with `eigenvalueCountingMeasure (cosetPerm H) P`
for any `Fintype` and `DecidableEq` instances on the right coset quotient. -/
theorem cosetEigenvalueCountingMeasure_eq {ℓ p : ℕ} [NeZero p]
    (H : Subgroup (FreeGroup (Fin ℓ))) [H.FiniteIndex] (P : BlockJacobiParams ℓ p)
    [Fintype (Quotient (QuotientGroup.rightRel H))]
    [DecidableEq (Quotient (QuotientGroup.rightRel H))] :
    cosetEigenvalueCountingMeasure H P = eigenvalueCountingMeasure (cosetPerm H) P := by
  have h1 : @eigenvalueCountingMeasure _ (fintypeRightRelOfFiniteIndex H) (Classical.decEq _)
      ⟨Quotient.mk _ 1⟩ ℓ p _ (cosetPerm H) P =
      @eigenvalueCountingMeasure _ ‹_› ‹_› ⟨Quotient.mk _ 1⟩ ℓ p _ (cosetPerm H) P :=
    eigenvalueCountingMeasure_congr_inst _ _ _ _ (cosetPerm H) P
  exact h1

/-- For a normal subgroup `H ≤ FreeGroup (Fin ℓ)`, a walk on `cosetCover ℓ H` returns to its
starting coset `v` iff its free-group word belongs to `H`, uniformly over all vertices `v`. -/
theorem walkEnd_cosetPerm_eq_self_iff_mem {ℓ : ℕ} {H : Subgroup (FreeGroup (Fin ℓ))}
    [hN : H.Normal] (v : Quotient (QuotientGroup.rightRel H))
    (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd (cosetPerm H) v steps = v ↔ walkWord steps ∈ H := by
  induction v using Quotient.inductionOn with
  | h g =>
    rw [walkEnd_cosetPerm, Quotient.eq, QuotientGroup.rightRel_apply, mul_inv_rev,
      ← mul_assoc, hN.mem_comm_iff, ← mul_assoc, inv_mul_cancel, one_mul, Subgroup.inv_mem_iff]

/-- Moment stabilization on homogeneous covers: once `H` contains no nontrivial word of length at
most `k`, the `k`-th moment of `eigenvalueCountingMeasure (cosetPerm H) P` equals the `k`-th
moment of the tree density of states `dosMeasure ℓ p P` identically. -/
theorem integral_pow_eigenvalueCountingMeasure_cosetPerm_eq {ℓ p : ℕ} [NeZero p]
    (P : BlockJacobiParams ℓ p) {H : Subgroup (FreeGroup (Fin ℓ))} [H.Normal]
    [Fintype (Quotient (QuotientGroup.rightRel H))]
    [DecidableEq (Quotient (QuotientGroup.rightRel H))] (k : ℕ)
    (hdisj : Disjoint (H : Set (FreeGroup (Fin ℓ)))
      ((Finset.univ.image fun steps : Fin k → Option (Fin ℓ × Bool) ↦
        walkWord (List.ofFn steps)).erase 1 : Set (FreeGroup (Fin ℓ)))) :
    ∫ x : ℝ, x ^ k ∂(eigenvalueCountingMeasure (cosetPerm H) P : Measure ℝ) =
      ∫ x : ℝ, x ^ k ∂(dosMeasure ℓ p P : Measure ℝ) := by
  have hiff (v : Quotient (QuotientGroup.rightRel H))
      (steps : Fin k → Option (Fin ℓ × Bool)) :
      walkEnd (cosetPerm H) v (List.ofFn steps) = v ↔ walkWord (List.ofFn steps) = 1 := by
    rw [walkEnd_cosetPerm_eq_self_iff_mem]
    refine ⟨fun hmem ↦ ?_, fun h1 ↦ h1 ▸ H.one_mem⟩
    by_contra hne
    have hmemF : walkWord (List.ofFn steps) ∈
        (Finset.univ.image fun s : Fin k → Option (Fin ℓ × Bool) ↦
          walkWord (List.ofFn s)).erase 1 :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ steps)⟩
    exact Set.disjoint_left.mp hdisj hmem hmemF
  have hfib (v : Quotient (QuotientGroup.rightRel H)) :
      ∑ r : Fin p, ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
          ((blockJacobiOp (cosetPerm H) P) ^ k)
            (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ =
        ∑ r : Fin p, ⟪lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)),
          ((blockJacobiOp (cayleyPerm ℓ) P) ^ k)
            (lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ :=
    sum_inner_blockJacobiOp_pow_single_eq_tree_of_walkEnd_iff (cosetPerm H) P k v (hiff v)
  rw [integral_pow_eigenvalueCountingMeasure, integral_pow_dosMeasure_eq_inner]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul]
  have hcard_pos : 0 < Fintype.card (Quotient (QuotientGroup.rightRel H)) := Fintype.card_pos
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hV : (Fintype.card (Quotient (QuotientGroup.rightRel H)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [Nat.cast_mul]
  field_simp [hV, hp]

/-- Weak convergence of normalized eigenvalue counting measures to `dosMeasure ℓ p P` for any
sequence of finite-index normal subgroups of `FreeGroup (Fin ℓ)` converging to infinity. -/
theorem tendsto_eigenvalueCountingMeasure_cosetPerm {ℓ p : ℕ} [NeZero p]
    (P : BlockJacobiParams ℓ p) {H : ℕ → Subgroup (FreeGroup (Fin ℓ))}
    (hN : ∀ n, (H n).Normal) (hK : ConvergesToInfinity H)
    [∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n)))]
    [∀ n, DecidableEq (Quotient (QuotientGroup.rightRel (H n)))] :
    Tendsto (fun n ↦ eigenvalueCountingMeasure (cosetPerm (H n)) P) atTop
      (𝓝 (dosMeasure ℓ p P)) := by
  refine tendsto_of_tendsto_moments (fun k ↦ Eventually.of_forall fun n ↦
    integrable_pow_eigenvalueCountingMeasure (cosetPerm (H n)) P k) fun k ↦ ?_
  let F : Finset (FreeGroup (Fin ℓ)) :=
    (Finset.univ.image fun steps : Fin k → Option (Fin ℓ × Bool) ↦
      walkWord (List.ofFn steps)).erase 1
  have hev : ∀ᶠ n in atTop,
      ∫ x : ℝ, x ^ k ∂(eigenvalueCountingMeasure (cosetPerm (H n)) P : Measure ℝ) =
        ∫ x : ℝ, x ^ k ∂(dosMeasure ℓ p P : Measure ℝ) := by
    filter_upwards [(convergesToInfinity_iff_eventually_disjoint H).mp hK F
      (Finset.notMem_erase _ _)] with n hn
    have : (H n).Normal := hN n
    exact integral_pow_eigenvalueCountingMeasure_cosetPerm_eq P k hn
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Weak convergence version stated with `cosetEigenvalueCountingMeasure` from `(H n).FiniteIndex`
without requiring external `Fintype`/`DecidableEq` instances on cosets. -/
theorem tendsto_cosetEigenvalueCountingMeasure {ℓ p : ℕ} [NeZero p]
    (P : BlockJacobiParams ℓ p) {H : ℕ → Subgroup (FreeGroup (Fin ℓ))}
    (hN : ∀ n, (H n).Normal) (hfin : ∀ n, (H n).FiniteIndex)
    (hK : ConvergesToInfinity H) :
    Tendsto (fun n ↦ @cosetEigenvalueCountingMeasure ℓ p _ (H n) (hfin n) P) atTop
      (𝓝 (dosMeasure ℓ p P)) := by
  let _ : ∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n))) :=
    fun n ↦ @fintypeRightRelOfFiniteIndex _ _ (H n) (hfin n)
  classical
  have hfun : (fun n ↦ @cosetEigenvalueCountingMeasure ℓ p _ (H n) (hfin n) P) =
      (fun n ↦ eigenvalueCountingMeasure (cosetPerm (H n)) P) :=
    funext fun n ↦ cosetEigenvalueCountingMeasure_eq (H n) P
  rw [hfun]
  exact tendsto_eigenvalueCountingMeasure_cosetPerm P hN hK

end HomogeneousTheorem31

section RoseBridge

/-- Canonical equivalence between positive non-tree darts of `rose α` and `α`. -/
def roseOrientationEquiv (α : Type*) :
    ↥({e : (SerreGraph.rose α).E | e.2 = true} \ (SerreGraph.roseTree α).darts) ≃ α where
  toFun e := e.1.1
  invFun a := ⟨(a, true), rfl, by rw [SerreGraph.roseTree_darts]; exact Set.notMem_empty _⟩
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, hb, _⟩
    have hb' : b = true := hb
    subst hb'
    rfl
  right_inv _ := rfl

/-- Canonical group isomorphism `PathGroup (rose α) () ≃* FreeGroup α` identifying positive
petal darts `(a, true)` with `FreeGroup.of a`. -/
noncomputable def rosePathGroupEquivFreeGroup (α : Type*) {v : (SerreGraph.rose α).V} :
    SerreGraph.PathGroup (SerreGraph.rose α) v ≃* FreeGroup α :=
  ((SerreGraph.roseTree α).pathGroupEquivFreeGroup v
      (SerreGraph.rose_isOrientation α)).trans
    (FreeGroup.freeGroupCongr (roseOrientationEquiv α))

private noncomputable def roseDart {α : Type*} (e : (SerreGraph.rose α).E) : α × Bool := e

private lemma rosePathGroupEquivFreeGroup_ofPath_rose_aux {α : Type*} {v : (SerreGraph.rose α).V} :
    ∀ {u : (SerreGraph.rose α).V} (q : (SerreGraph.rose α).Path v u) (hu : u = v),
      rosePathGroupEquivFreeGroup α (SerreGraph.PathGroup.ofPath (q.cast rfl hu)) =
        FreeGroup.mk ((SerreGraph.Path.darts (SerreGraph.rose α) q).map roseDart) := by
  intro u q hu
  induction q with
  | nil =>
    rw [Quiver.Path.cast_rfl_rfl, SerreGraph.PathGroup.ofPath_nil, map_one,
      SerreGraph.Path.darts_nil, List.map_nil, ← FreeGroup.one_eq_mk]
  | @cons b c q e ih =>
    subst c
    have hb : b = v := Subsingleton.elim _ _
    subst b
    have ih' := ih rfl
    rw [Quiver.Path.cast_rfl_rfl] at ih'
    rw [Quiver.Path.cast_rfl_rfl, ← Quiver.Path.comp_toPath_eq_cons,
      SerreGraph.PathGroup.ofPath_comp, map_mul, ih',
      SerreGraph.Path.darts_comp, List.map_append, SerreGraph.Path.darts_toPath,
      List.map_singleton, ← FreeGroup.mul_mk]
    congr 1
    have hloop : SerreGraph.PathGroup.ofPath e.toPath =
        (SerreGraph.roseTree α).loop v e.1 := by
      rw [← (SerreGraph.roseTree α).basedPath_toPath v e, SerreGraph.SpanningTree.basedPath_self]
    rw [hloop]
    rcases e with ⟨⟨a, d⟩, _, _⟩
    let epos : (SerreGraph.rose α).E := (a, true)
    have hpos : epos ∈
        ({e : (SerreGraph.rose α).E | e.2 = true} \ (SerreGraph.roseTree α).darts) :=
      ⟨rfl, by rw [SerreGraph.roseTree_darts]; exact Set.notMem_empty _⟩
    have hval : rosePathGroupEquivFreeGroup α
        ((SerreGraph.roseTree α).loop v epos) = FreeGroup.of a := by
      dsimp only [rosePathGroupEquivFreeGroup]
      have hlp : (SerreGraph.roseTree α).pathGroupEquivFreeGroup v
          (SerreGraph.rose_isOrientation α) ((SerreGraph.roseTree α).loop v epos) =
          FreeGroup.of ⟨epos, hpos⟩ :=
        SerreGraph.SpanningTree.pathGroupEquivFreeGroup_loop _ _ _ ⟨epos, hpos⟩
      rw [MulEquiv.trans_apply, hlp]
      simp [roseOrientationEquiv, epos]
    cases d
    · have hrev : ((a, false) : (SerreGraph.rose α).E) = (SerreGraph.rose α).rev epos := rfl
      change rosePathGroupEquivFreeGroup α ((SerreGraph.roseTree α).loop v (a, false)) = _
      rw [hrev, SerreGraph.SpanningTree.loop_rev, map_inv, hval]
      change (FreeGroup.mk [(a, true)])⁻¹ = _
      rw [FreeGroup.inv_mk]
      rfl
    · exact hval

private lemma rosePathGroupEquivFreeGroup_ofPath_rose {α : Type*} {v : (SerreGraph.rose α).V}
    (q : (SerreGraph.rose α).Path v v) :
    rosePathGroupEquivFreeGroup α (SerreGraph.PathGroup.ofPath q) =
      FreeGroup.mk ((SerreGraph.Path.darts (SerreGraph.rose α) q).map roseDart) := by
  simpa using rosePathGroupEquivFreeGroup_ofPath_rose_aux q rfl

/-- Mapping a closed path `p` in `coverOfPerm ℓ σ` through `pathGroupMap (coverOfPermHom ℓ σ)` and
`rosePathGroupEquivFreeGroup (Fin ℓ)` yields `FreeGroup.mk (wordOfPath p)`. -/
theorem rosePathGroupEquivFreeGroup_pathGroupMap_coverOfPermHom
    {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) {u : V}
    (p : (coverOfPerm ℓ σ).Path u u) :
    rosePathGroupEquivFreeGroup (Fin ℓ)
        (pathGroupMap (coverOfPermHom ℓ σ) u (SerreGraph.PathGroup.ofPath p)) =
      FreeGroup.mk (wordOfPath p) := by
  rw [pathGroupMap_apply, SerreGraph.PathGroup.toPath_ofPath]
  have hcast : SerreGraph.PathGroup.ofPath
      ((coverOfPermHom ℓ σ).toPrefunctor.mapPath (SerreGraph.Path.reduce (coverOfPerm ℓ σ) p)) =
      SerreGraph.PathGroup.ofPath (((coverOfPermHom ℓ σ).toPrefunctor.mapPath
        (SerreGraph.Path.reduce (coverOfPerm ℓ σ) p)).cast
          (SerreGraph.Hom.toPrefunctor_obj (coverOfPermHom ℓ σ) u)
          (SerreGraph.Hom.toPrefunctor_obj (coverOfPermHom ℓ σ) u)) := rfl
  rw [hcast, rosePathGroupEquivFreeGroup_ofPath_rose, SerreGraph.Path.darts_cast,
    SerreGraph.Hom.darts_mapPath, List.map_map]
  have heq : (SerreGraph.Path.darts (coverOfPerm ℓ σ)
      (SerreGraph.Path.reduce (coverOfPerm ℓ σ) p)).map
        (roseDart ∘ (coverOfPermHom ℓ σ).mapE) =
      wordOfPath (SerreGraph.Path.reduce (coverOfPerm ℓ σ) p) := by
    rw [wordOfPath_def]
    refine List.map_congr_left fun e _ ↦ ?_
    exact coverOfPermHom_mapE ℓ σ e
  rw [heq]
  exact (walkWord_eq_of_homotopic
    (SerreGraph.Path.homotopic_reduce (coverOfPerm ℓ σ) p)).symm

end RoseBridge

section FreeSubgroupKn

/-- Permutations defining the degree-4 covering graph `K_n` on `ZMod n`: `m ↦ m + 1` and
`m ↦ m + 2`. -/
@[expose] def knPerm (n : ℕ) : Fin 2 → Equiv.Perm (ZMod n) :=
  ![Equiv.addRight (1 : ZMod n), Equiv.addRight (2 : ZMod n)]

@[simp] theorem knPerm_zero (n : ℕ) :
    knPerm n 0 = Equiv.addRight (1 : ZMod n) := rfl

@[simp] theorem knPerm_one (n : ℕ) :
    knPerm n 1 = Equiv.addRight (2 : ZMod n) := rfl

/-- The `n`-vertex degree-4 covering multigraph `K_n` of the 2-petal rose. -/
@[expose, instance_reducible] def knGraph (n : ℕ) : SerreGraph :=
  coverOfPerm 2 (knPerm n)

theorem knGraph_def (n : ℕ) : knGraph n = coverOfPerm 2 (knPerm n) := rfl

theorem knGraph_src (n : ℕ) (e : (knGraph n).E) : (knGraph n).src e = e.1 :=
  coverOfPerm_src 2 (knPerm n) e

theorem knGraph_rev (n : ℕ) (e : (knGraph n).E) :
    (knGraph n).rev e = ((cond e.2.2 (knPerm n e.2.1) (knPerm n e.2.1)⁻¹) e.1, (e.2.1, !e.2.2)) :=
  coverOfPerm_rev 2 (knPerm n) e

theorem knGraph_tgt (n : ℕ) (e : (knGraph n).E) :
    (knGraph n).tgt e = (cond e.2.2 (knPerm n e.2.1) (knPerm n e.2.1)⁻¹) e.1 :=
  coverOfPerm_tgt 2 (knPerm n) e

/-- Positive-dart orientation on `knGraph n`. -/
@[expose] def knOrientation (n : ℕ) : Set (knGraph n).E :=
  {e | e.2.2 = true}

theorem knOrientation_isOrientation (n : ℕ) :
    (knGraph n).IsOrientation (knOrientation n) := by
  rw [SerreGraph.isOrientation_iff]
  intro ⟨v, j, b⟩
  change (b = true) ↔ ¬((knGraph n).rev (v, j, b)).2.2 = true
  rw [knGraph_rev]
  cases b <;> simp

/-- Explicit spanning-tree darts in `knGraph n`: the linear path `0 — 1 — ... — (n - 1)` along
generator `0`. -/
@[expose] def knTreeDarts (n : ℕ) : Set (knGraph n).E :=
  {e | e.2.1 = 0 ∧ ((e.2.2 = true ∧ e.1.val + 1 < n) ∨ (e.2.2 = false ∧ 0 < e.1.val))}

private lemma zmod_val_add_one_of_lt {n : ℕ} [NeZero n] {m : ZMod n} (hm : m.val + 1 < n) :
    (m + 1 : ZMod n).val = m.val + 1 := by
  have hcast : (m + 1 : ZMod n) = ((m.val + 1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hm]

private lemma zmod_val_sub_one_of_pos {n : ℕ} [NeZero n] {m : ZMod n} (hm : 0 < m.val) :
    (m - 1 : ZMod n).val + 1 = m.val := by
  have hm_lt : m.val < n := ZMod.val_lt m
  have hcast : (m - 1 : ZMod n) = ((m.val - 1 : ℕ) : ZMod n) := by
    have h1 : (((m.val - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n)) = m := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hm, ZMod.natCast_zmod_val]
    simpa using (eq_sub_of_add_eq h1).symm
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma zmod_val_neg_one_of_neZero (n : ℕ) [NeZero n] :
    (-1 : ZMod n).val = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ZMod.val_neg_one]
  simp

private lemma knTreeDarts_rev_mem (n : ℕ) [NeZero n] :
    ∀ e ∈ knTreeDarts n, (knGraph n).rev e ∈ knTreeDarts n := by
  intro ⟨m, j, b⟩ ⟨hj, hdir⟩
  have hj0 : j = 0 := hj
  subst hj0
  rw [knGraph_rev]
  cases b
  · rcases hdir with ⟨hc, _⟩ | ⟨_, hpos⟩
    · cases hc
    · refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
      simp only [Bool.cond_false, knPerm_zero, Equiv.Perm.inv_def, Equiv.addRight_symm,
        Equiv.coe_addRight]
      rw [show m + (-1 : ZMod n) = m - 1 by ring, zmod_val_sub_one_of_pos hpos]
      exact ZMod.val_lt m
  · rcases hdir with ⟨_, hlt⟩ | ⟨hc, _⟩
    · refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      simp only [Bool.cond_true, knPerm_zero, Equiv.coe_addRight]
      rw [zmod_val_add_one_of_lt hlt]
      omega
    · cases hc

private lemma knTree_nonempty_path (n : ℕ) [NeZero n] :
    ∀ k : ℕ, k < n →
      Nonempty (((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).Path
        (0 : ZMod n) (k : ZMod n))
  | 0, _ => by rw [Nat.cast_zero]; exact ⟨Quiver.Path.nil⟩
  | k + 1, hk => by
    obtain ⟨p⟩ := knTree_nonempty_path n k (by omega)
    have hval : (k : ZMod n).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have he_mem : ((k : ZMod n), (0, true)) ∈ knTreeDarts n :=
      ⟨rfl, Or.inl ⟨rfl, by rw [hval]; exact hk⟩⟩
    have he_src : ((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).src
        ⟨((k : ZMod n), (0, true)), he_mem⟩ = (k : ZMod n) := by
      rw [SerreGraph.restrict_src, knGraph_src]
    have he_tgt : ((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).tgt
        ⟨((k : ZMod n), (0, true)), he_mem⟩ = ((k + 1 : ℕ) : ZMod n) := by
      rw [SerreGraph.restrict_tgt, knGraph_tgt]
      simp [knPerm_zero, Nat.cast_add]
    exact ⟨p.cons ⟨⟨((k : ZMod n), (0, true)), he_mem⟩, he_src, he_tgt⟩⟩

private noncomputable def lineDart (x : ℤ × Bool) : SerreGraph.line.E := x

private lemma line_src_lineDart (x : ℤ × Bool) :
    SerreGraph.line.src (lineDart x) = if x.2 then x.1 else x.1 + 1 :=
  SerreGraph.line_src x

private lemma line_rev_lineDart (x : ℤ × Bool) :
    SerreGraph.line.rev (lineDart x) = lineDart (x.1, !x.2) :=
  SerreGraph.line_rev x

private lemma lineDart_injective : Function.Injective lineDart := fun _ _ h ↦ h

private noncomputable def knTreeToLine (n : ℕ) [NeZero n] :
    ((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).Hom SerreGraph.line where
  mapV m := (m.val : ℤ)
  mapE e := lineDart
    (if e.1.2.2 then ((e.1.1.val : ℤ), true) else ((e.1.1.val : ℤ) - 1, false))
  map_src e := by
    rw [SerreGraph.restrict_src, knGraph_src, line_src_lineDart]
    cases e.1.2.2 <;> simp <;> rfl
  map_rev e := by
    have hj0 : e.1.2.1 = 0 := e.2.1
    have hdir := e.2.2
    rw [line_rev_lineDart]
    cases hb : e.1.2.2
    · rcases hdir with ⟨hc, _⟩ | ⟨_, hpos⟩
      · cases hb.symm.trans hc
      · have hrev : (knGraph n).rev e.1 = (e.1.1 - 1, 0, true) := by
          rw [knGraph_rev, hj0, hb]
          simp [knPerm_zero, sub_eq_add_neg]
        have heq : (((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).rev e).1 =
            (e.1.1 - 1, 0, true) :=
          (SerreGraph.restrict_rev_val _ _ _ e).trans hrev
        rw [heq]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        congr 1
        refine Prod.ext ?_ rfl
        have hsub : (e.1.1 - 1 : ZMod n).val + 1 = e.1.1.val := zmod_val_sub_one_of_pos hpos
        omega
    · rcases hdir with ⟨_, hlt⟩ | ⟨hc, _⟩
      · have hrev : (knGraph n).rev e.1 = (e.1.1 + 1, 0, false) := by
          rw [knGraph_rev, hj0, hb]
          simp [knPerm_zero]
        have heq : (((knGraph n).restrict (knTreeDarts n) (knTreeDarts_rev_mem n)).rev e).1 =
            (e.1.1 + 1, 0, false) :=
          (SerreGraph.restrict_rev_val _ _ _ e).trans hrev
        rw [heq]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        congr 1
        refine Prod.ext ?_ rfl
        rw [zmod_val_add_one_of_lt hlt]
        omega
      · cases hb.symm.trans hc

private lemma knTreeToLine_mapE_injective (n : ℕ) [NeZero n] :
    Function.Injective (knTreeToLine n).mapE := by
  intro e₁ e₂ heq
  dsimp only [knTreeToLine] at heq
  replace heq := lineDart_injective heq
  cases hb₁ : e₁.1.2.2 <;> cases hb₂ : e₂.1.2.2 <;>
    simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at heq
  · have hm : e₁.1.1 = e₂.1.1 := ZMod.val_injective n (by have h := (Prod.mk.inj heq).1; omega)
    exact Subtype.ext (Prod.ext hm (Prod.ext (e₁.2.1.trans e₂.2.1.symm) (hb₁.trans hb₂.symm)))
  · cases (Prod.mk.inj heq).2
  · cases (Prod.mk.inj heq).2
  · have hm : e₁.1.1 = e₂.1.1 := ZMod.val_injective n (by have h := (Prod.mk.inj heq).1; omega)
    exact Subtype.ext (Prod.ext hm (Prod.ext (e₁.2.1.trans e₂.2.1.symm) (hb₁.trans hb₂.symm)))

/-- Explicit spanning tree of `knGraph n` formed by the linear chain `0 — 1 — ... — (n - 1)`. -/
noncomputable def knSpanningTree (n : ℕ) [NeZero n] : (knGraph n).SpanningTree where
  darts := knTreeDarts n
  rev_mem := knTreeDarts_rev_mem n
  isTree := by
    rw [SerreGraph.isTree_iff]
    refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨(0 : ZMod n)⟩, ?_⟩, ?_⟩
    · refine SerreGraph.preconnected_of_forall_nonempty_path _ (0 : ZMod n) fun m ↦ ?_
      simpa [ZMod.natCast_zmod_val] using knTree_nonempty_path n m.val (ZMod.val_lt m)
    · rw [SerreGraph.isAcyclic_iff]
      intro u p hp
      have hline : SerreGraph.Path.IsReduced SerreGraph.line
          ((knTreeToLine n).toPrefunctor.mapPath p) :=
        ((SerreGraph.Hom.isReduced_mapPath_iff _ (knTreeToLine n)
          (fun _ _ _ h ↦ knTreeToLine_mapE_injective n h) p).mpr hp)
      have hnil := (SerreGraph.isAcyclic_iff SerreGraph.line).mp
        SerreGraph.line_isAcyclic _ _ hline
      exact Quiver.Path.eq_nil_of_length_zero p
        ((Prefunctor.length_mapPath _ p).symm.trans (congrArg Quiver.Path.length hnil))

/-- `knGraph n` is connected for every positive `n`. -/
theorem knGraph_connected (n : ℕ) [NeZero n] : (knGraph n).Connected :=
  (knGraph n).nonempty_spanningTree_iff.mp ⟨knSpanningTree n⟩

/-- Explicit bijection between `Fin (n + 1)` and the positive non-tree darts of `knGraph n`. -/
@[expose] def knNonTreeEquiv (n : ℕ) [NeZero n] :
    Fin (n + 1) ≃ ↥(knOrientation n \ (knSpanningTree n).darts) where
  toFun := fun i ↦ Fin.lastCases
    ⟨((-1 : ZMod n), (0, true)), rfl, by
      rintro ⟨_, ⟨_, hlt⟩ | ⟨hc, _⟩⟩
      · have hval : (-1 : ZMod n).val = n - 1 := zmod_val_neg_one_of_neZero n
        have hn : 0 < n := NeZero.pos n
        change ((-(1 : ZMod n)).val + 1 < n) at hlt
        omega
      · cases hc⟩
    (fun j ↦ ⟨((j.1 : ZMod n), (1, true)), rfl,
      by rintro ⟨h0, _⟩; exact Fin.zero_ne_one.symm h0⟩)
    i
  invFun e :=
    if e.1.2.1 = 1 then
      ⟨e.1.1.val, Nat.lt_succ_of_lt (ZMod.val_lt e.1.1)⟩
    else
      Fin.last n
  left_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.lastCases_castSucc, ↓reduceIte, ZMod.val_natCast]
      ext
      simp [Nat.mod_eq_of_lt j.2]
  right_inv e := by
    rcases e with ⟨⟨m, j, b⟩, hb, hnot⟩
    have hb' : b = true := hb
    subst hb'
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.lastCases_last]
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      have hnot_lt : ¬ m.val + 1 < n := fun hlt ↦ hnot ⟨rfl, Or.inl ⟨rfl, hlt⟩⟩
      have hm_lt : m.val < n := ZMod.val_lt m
      have hm_eq : m.val = n - 1 := by omega
      apply ZMod.val_injective n
      rw [hm_eq, zmod_val_neg_one_of_neZero]
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
      have hj_lt : m.val < n := ZMod.val_lt m
      have hcast : (⟨m.val, Nat.lt_succ_of_lt hj_lt⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨m.val, hj_lt⟩ := rfl
      rw [hcast, Fin.lastCases_castSucc]
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      exact ZMod.natCast_zmod_val m

/-- The fundamental group `PathGroup (knGraph n) v` is finitely generated. -/
instance instFGPathGroupKnGraph (n : ℕ) [NeZero n] (v : (knGraph n).V) :
    Group.FG (SerreGraph.PathGroup (knGraph n) v) :=
  ((knSpanningTree n).fg_pathGroup_iff v (knOrientation_isOrientation n)).mpr
    (Finite.of_equiv (Fin (n + 1)) (knNonTreeEquiv n))

/-- Rank of the fundamental group `PathGroup (knGraph n) 0` equals `n + 1`. -/
theorem rank_pathGroup_knGraph (n : ℕ) [NeZero n] :
    Group.rank (SerreGraph.PathGroup (knGraph n) (0 : ZMod n)) = n + 1 := by
  rw [(knSpanningTree n).rank_pathGroup (0 : ZMod n) (knOrientation_isOrientation n),
    Nat.card_congr (knNonTreeEquiv n).symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Covering-space embedding `FreeGroup (Fin (n + 1)) →* FreeGroup (Fin 2)` induced by
`coverOfPermHom 2 (knPerm n) : knGraph n → rose (Fin 2)`. -/
noncomputable def knEmbeddingAux (n : ℕ) [NeZero n] :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin 2) :=
  (rosePathGroupEquivFreeGroup (Fin 2)).toMonoidHom.comp
    ((pathGroupMap (coverOfPermHom 2 (knPerm n)) (0 : ZMod n)).comp
      ((((knSpanningTree n).pathGroupEquivFreeGroup (0 : ZMod n)
        (knOrientation_isOrientation n)).symm.toMonoidHom).comp
        (FreeGroup.freeGroupCongr (knNonTreeEquiv n)).toMonoidHom))

/-- `knEmbeddingAux n` is injective for every positive `n`. -/
theorem knEmbeddingAux_injective (n : ℕ) [NeZero n] :
    Function.Injective (knEmbeddingAux n) := by
  dsimp only [knEmbeddingAux]
  exact (rosePathGroupEquivFreeGroup (Fin 2)).injective.comp
    ((injective_pathGroupMap (isLocallyInjective_coverOfPermHom 2 (knPerm n)) (0 : ZMod n)).comp
      (((knSpanningTree n).pathGroupEquivFreeGroup (0 : ZMod n)
        (knOrientation_isOrientation n)).symm.injective.comp
        (FreeGroup.freeGroupCongr (knNonTreeEquiv n)).injective))

/-- Quotient homomorphism `FreeGroup (Fin 2) →* Multiplicative (ZMod n)` sending the two
generators to `1` and `2` mod `n`. -/
@[expose] def knModHom (n : ℕ) : FreeGroup (Fin 2) →* Multiplicative (ZMod n) :=
  FreeGroup.lift ![Multiplicative.ofAdd (1 : ZMod n), Multiplicative.ofAdd (2 : ZMod n)]

private lemma knModHom_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (knModHom n) := by
  intro y
  refine ⟨FreeGroup.of 0 ^ y.toAdd.val, ?_⟩
  rw [map_pow]
  have h0 : knModHom n (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ZMod n) := by simp [knModHom]
  rw [h0, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma walkPerm_knPerm_apply (n : ℕ) (w : FreeGroup (Fin 2)) (x : ZMod n) :
    (walkPerm (knPerm n) w).unop x = x + (knModHom n w).toAdd := by
  induction w using FreeGroup.induction_on generalizing x with
  | one =>
    rw [map_one, MulOpposite.unop_one, Equiv.Perm.one_apply, map_one, toAdd_one, add_zero]
  | of j =>
    rw [walkPerm_of, MulOpposite.unop_op]
    fin_cases j <;> simp [knModHom]
  | inv_of j hj =>
    rw [map_inv, MulOpposite.unop_inv, walkPerm_of, MulOpposite.unop_op, map_inv, toAdd_inv]
    fin_cases j <;> simp [knModHom]
  | mul u v ihu ihv =>
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, map_mul, toAdd_mul, ihu, ihv,
      add_assoc]

/-- The image of `knEmbeddingAux n` in `FreeGroup (Fin 2)` equals `(knModHom n).ker`. -/
theorem knEmbeddingAux_range_eq_ker (n : ℕ) [NeZero n] :
    (knEmbeddingAux n).range = (knModHom n).ker := by
  ext w
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    let pg : SerreGraph.PathGroup (knGraph n) (0 : ZMod n) :=
      ((knSpanningTree n).pathGroupEquivFreeGroup (0 : ZMod n)
        (knOrientation_isOrientation n)).symm (FreeGroup.freeGroupCongr (knNonTreeEquiv n) x)
    have hval : knEmbeddingAux n x =
        FreeGroup.mk (wordOfPath pg.toPath) := by
      dsimp only [knEmbeddingAux]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      simpa only [SerreGraph.PathGroup.ofPath_toPath] using
        rosePathGroupEquivFreeGroup_pathGroupMap_coverOfPermHom (knPerm n) pg.toPath
    rw [hval]
    have hend : walkEnd (knPerm n) (0 : ZMod n) ((wordOfPath pg.toPath).map some) = 0 :=
      walkEnd_wordOfPath pg.toPath
    rw [walkEnd_eq_walkPerm] at hend
    have hw : walkWord ((wordOfPath pg.toPath).map some) = FreeGroup.mk (wordOfPath pg.toPath) := by
      rw [walkWord_def, List.filterMap_map]
      simp
    rw [hw, walkPerm_knPerm_apply, zero_add] at hend
    exact Multiplicative.toAdd.injective (hend.trans toAdd_one.symm)
  · intro hker
    have hperm : (walkPerm (knPerm n) w).unop (0 : ZMod n) = 0 := by
      rw [walkPerm_knPerm_apply, hker, toAdd_one, zero_add]
    have hend : walkEnd (knPerm n) (0 : ZMod n) (w.toWord.map some) = 0 := by
      rw [walkEnd_eq_walkPerm]
      have hw : walkWord (w.toWord.map some) = w := by
        rw [walkWord_def, List.filterMap_map]
        simpa using FreeGroup.mk_toWord (x := w)
      rw [hw, hperm]
    let p : (knGraph n).Path (0 : ZMod n) (0 : ZMod n) :=
      (pathOfWord (knPerm n) (0 : ZMod n) w.toWord).cast rfl hend
    let pg : SerreGraph.PathGroup (knGraph n) (0 : ZMod n) := SerreGraph.PathGroup.ofPath p
    let z : FreeGroup (Fin (n + 1)) :=
      (FreeGroup.freeGroupCongr (knNonTreeEquiv n)).symm
        ((knSpanningTree n).pathGroupEquivFreeGroup (0 : ZMod n)
          (knOrientation_isOrientation n) pg)
    refine ⟨z, ?_⟩
    have hpg : (((knSpanningTree n).pathGroupEquivFreeGroup (0 : ZMod n)
        (knOrientation_isOrientation n)).symm
          (FreeGroup.freeGroupCongr (knNonTreeEquiv n) z)) = pg := by
      dsimp only [z]
      rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
    dsimp only [knEmbeddingAux]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hpg, rosePathGroupEquivFreeGroup_pathGroupMap_coverOfPermHom]
    have hword : wordOfPath p = w.toWord := by
      dsimp only [p]
      rw [wordOfPath_def, SerreGraph.Path.darts_cast, darts_map_snd_pathOfWord]
    rw [hword, FreeGroup.mk_toWord]

/-- Covering-space embedding `FreeGroup (Fin ℓ) →* FreeGroup (Fin 2)` for `ℓ > 2`, induced by
`coverOfPermHom 2 (knPerm (ℓ - 1)) : knGraph (ℓ - 1) → rose (Fin 2)`. -/
noncomputable def knEmbedding (ℓ : ℕ) (hℓ : 2 < ℓ) :
    FreeGroup (Fin ℓ) →* FreeGroup (Fin 2) :=
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  (knEmbeddingAux (ℓ - 1)).comp (FreeGroup.freeGroupCongr (finCongr (by omega))).toMonoidHom

/-- `knEmbedding ℓ hℓ` is injective for every `ℓ > 2`. -/
theorem knEmbedding_injective (ℓ : ℕ) (hℓ : 2 < ℓ) :
    Function.Injective (knEmbedding ℓ hℓ) := by
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  exact (knEmbeddingAux_injective (ℓ - 1)).comp
    (FreeGroup.freeGroupCongr (finCongr (by omega))).injective

/-- The image of `knEmbedding ℓ hℓ` in `FreeGroup (Fin 2)` is `(knModHom (ℓ - 1)).ker`. -/
theorem knEmbedding_range_eq_ker (ℓ : ℕ) (hℓ : 2 < ℓ) :
    (knEmbedding ℓ hℓ).range = (knModHom (ℓ - 1)).ker := by
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  have hrange : (knEmbedding ℓ hℓ).range = (knEmbeddingAux (ℓ - 1)).range := by
    dsimp only [knEmbedding]
    rw [MonoidHom.range_comp, (Subgroup.eq_top_iff' _).mpr fun _ ↦
        MonoidHom.mem_range.mpr ((FreeGroup.freeGroupCongr (finCongr (by omega))).surjective _),
      Subgroup.map_top]
  rw [hrange]
  exact knEmbeddingAux_range_eq_ker (ℓ - 1)

/-- The embedded subgroup `FreeGroup (Fin ℓ) ≤ FreeGroup (Fin 2)` has index `ℓ - 1`. -/
theorem knEmbedding_range_index (ℓ : ℕ) (hℓ : 2 < ℓ) :
    (knEmbedding ℓ hℓ).range.index = ℓ - 1 := by
  let _ : NeZero (ℓ - 1) := ⟨by omega⟩
  rw [knEmbedding_range_eq_ker ℓ hℓ, Subgroup.index_ker (knModHom (ℓ - 1)),
    MonoidHom.range_eq_top.mpr (knModHom_surjective (ℓ - 1)),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- For each `ℓ > 2`, `FreeGroup (Fin ℓ)` embeds into `FreeGroup (Fin 2)` as a subgroup of
index `ℓ - 1`. -/
theorem exists_injective_freeGroup_two {ℓ : ℕ} (hℓ : 2 < ℓ) :
    ∃ f : FreeGroup (Fin ℓ) →* FreeGroup (Fin 2),
      Function.Injective f ∧ f.range.index = ℓ - 1 :=
  ⟨knEmbedding ℓ hℓ, knEmbedding_injective ℓ hℓ, knEmbedding_range_index ℓ hℓ⟩

end FreeSubgroupKn

section H2Remark

/-- Permutations defining the 2-vertex 4-edge cover `H_2` of the 2-petal rose: both generators
swap the two vertices `false` and `true`. -/
@[expose] def h2Perm : Fin 2 → Equiv.Perm Bool := fun _ ↦ Equiv.swap false true

@[simp] theorem h2Perm_apply (j : Fin 2) (v : Bool) : h2Perm j v = !v := by
  dsimp [h2Perm]
  cases v <;> rfl

@[simp] theorem h2Perm_symm_apply (j : Fin 2) (v : Bool) : (h2Perm j)⁻¹ v = !v := by
  dsimp [h2Perm]
  cases v <;> rfl

/-- The 2-vertex 4-edge cover `H_2` of the 2-petal rose. -/
@[expose, instance_reducible] def h2Graph : SerreGraph := coverOfPerm 2 h2Perm

theorem h2Graph_def : h2Graph = coverOfPerm 2 h2Perm := rfl

theorem h2Graph_src (e : h2Graph.E) : h2Graph.src e = e.1 :=
  coverOfPerm_src 2 h2Perm e

theorem h2Graph_rev (e : h2Graph.E) :
    h2Graph.rev e = ((cond e.2.2 (h2Perm e.2.1) (h2Perm e.2.1)⁻¹) e.1, (e.2.1, !e.2.2)) :=
  coverOfPerm_rev 2 h2Perm e

theorem h2Graph_tgt (e : h2Graph.E) :
    h2Graph.tgt e = (cond e.2.2 (h2Perm e.2.1) (h2Perm e.2.1)⁻¹) e.1 :=
  coverOfPerm_tgt 2 h2Perm e

/-- Orientation of `h2Graph` picking all darts sourced at `true`. -/
@[expose] def h2Orientation : Set h2Graph.E := {e | e.1 = true}

theorem h2Orientation_isOrientation : h2Graph.IsOrientation h2Orientation := by
  rw [SerreGraph.isOrientation_iff]
  intro ⟨v, j, b⟩
  change (v = true) ↔ ¬(h2Graph.rev (v, j, b)).1 = true
  rw [h2Graph_rev]
  cases v <;> cases b <;> simp

/-- Spanning-tree darts of `h2Graph` consisting of the single undirected edge `0` between
`false` and `true`. -/
@[expose] def h2TreeDarts : Set h2Graph.E := {(false, (0, true)), (true, (0, false))}

private lemma h2TreeDarts_rev_mem :
    ∀ e ∈ h2TreeDarts, h2Graph.rev e ∈ h2TreeDarts := by
  rintro ⟨v, j, b⟩ (h | h) <;> cases h <;> rw [h2Graph_rev] <;> simp [h2TreeDarts]

private def h2TreeToSegment :
    (h2Graph.restrict h2TreeDarts h2TreeDarts_rev_mem).Hom SerreGraph.segment where
  mapV := id
  mapE e := e.1.1
  map_src e := by
    rw [SerreGraph.segment_src, SerreGraph.restrict_src, h2Graph_src]
    rfl
  map_rev e := by
    rcases e with ⟨⟨v, j, b⟩, h | h⟩ <;> cases h <;>
      rw [SerreGraph.restrict_rev_val, h2Graph_rev] <;>
      simp [SerreGraph.segment_rev] <;> rfl

private lemma h2TreeToSegment_mapE_injective :
    Function.Injective h2TreeToSegment.mapE := by
  rintro ⟨⟨v₁, j₁, b₁⟩, h₁ | h₁⟩ ⟨⟨v₂, j₂, b₂⟩, h₂ | h₂⟩ heq <;>
    cases h₁ <;> cases h₂ <;> simp_all [h2TreeToSegment]

/-- Explicit single-edge spanning tree of `h2Graph`. -/
noncomputable def h2SpanningTree : h2Graph.SpanningTree where
  darts := h2TreeDarts
  rev_mem := h2TreeDarts_rev_mem
  isTree := by
    rw [SerreGraph.isTree_iff]
    refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨false⟩, ?_⟩, ?_⟩
    · refine SerreGraph.preconnected_of_forall_nonempty_path _ false fun v ↦ ?_
      cases v
      · exact ⟨.nil⟩
      · have he : ((false, (0, true)) : h2Graph.E) ∈ h2TreeDarts := Or.inl rfl
        exact ⟨Quiver.Hom.toPath ⟨⟨(false, (0, true)), he⟩, rfl, by
          rw [SerreGraph.restrict_tgt, h2Graph_tgt]
          simp⟩⟩
    · rw [SerreGraph.isAcyclic_iff]
      intro u p hp
      have hseg : SerreGraph.Path.IsReduced SerreGraph.segment
          (h2TreeToSegment.toPrefunctor.mapPath p) :=
        ((SerreGraph.Hom.isReduced_mapPath_iff _ h2TreeToSegment
          (fun _ _ _ h ↦ h2TreeToSegment_mapE_injective h) p).mpr hp)
      have hnil := (SerreGraph.isAcyclic_iff SerreGraph.segment).mp
        SerreGraph.segment_isTree.isAcyclic _ _ hseg
      exact Quiver.Path.eq_nil_of_length_zero p
        ((Prefunctor.length_mapPath _ p).symm.trans (congrArg Quiver.Path.length hnil))

private def h2NonTreeEquiv : Fin 3 ≃ ↥(h2Orientation \ h2SpanningTree.darts) where
  toFun
    | 0 => ⟨(true, (0, true)), rfl, by rintro (h | h) <;> cases h⟩
    | 1 => ⟨(true, (1, true)), rfl, by rintro (h | h) <;> cases h⟩
    | 2 => ⟨(true, (1, false)), rfl, by rintro (h | h) <;> cases h⟩
  invFun e :=
    if e.1.2.1 = 0 then 0 else if e.1.2.2 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨⟨v, j, b⟩, hv, hnot⟩
    have hv' : v = true := hv
    subst hv'
    fin_cases j <;> cases b
    · exfalso; exact hnot (Or.inr rfl)
    · rfl
    · rfl
    · rfl

/-- Explicit covering-space proof that `a^2`, `a * b`, and `a * b⁻¹` freely generate a free
subgroup of `FreeGroup (Fin 2)`. -/
theorem injective_freeGroup_lift_h2Generators :
    Function.Injective (FreeGroup.lift
      ![FreeGroup.of (0 : Fin 2) ^ 2,
        FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2),
        FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹]) := by
  let φ : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
    (rosePathGroupEquivFreeGroup (Fin 2)).toMonoidHom.comp
      ((pathGroupMap (coverOfPermHom 2 h2Perm) false).comp
        ((h2SpanningTree.pathGroupEquivFreeGroup false
          h2Orientation_isOrientation).symm.toMonoidHom.comp
          (FreeGroup.freeGroupCongr h2NonTreeEquiv).toMonoidHom))
  have hφ_inj : Function.Injective φ :=
    (rosePathGroupEquivFreeGroup (Fin 2)).injective.comp
      ((injective_pathGroupMap (isLocallyInjective_coverOfPermHom 2 h2Perm) false).comp
        ((h2SpanningTree.pathGroupEquivFreeGroup false
            h2Orientation_isOrientation).symm.injective.comp
          (FreeGroup.freeGroupCongr h2NonTreeEquiv).injective))
  have hmem : ((false, (0, true)) : h2Graph.E) ∈ h2SpanningTree.darts := Or.inl rfl
  let e₀ : @Quiver.Hom h2Graph.V h2Graph.toQuiver false true :=
    ⟨(false, (0, true)), h2Graph_src _, by rw [h2Graph_tgt]; simp⟩
  have hpath : h2SpanningTree.path false true = e₀.toPath := by
    refine (h2SpanningTree.eq_path (SerreGraph.Path.isReduced_toPath _ _) ?_).symm
    simpa [e₀] using hmem
  have hloop_eq (e : ↥(h2Orientation \ h2SpanningTree.darts)) :
      φ (FreeGroup.of (h2NonTreeEquiv.symm e)) =
        FreeGroup.of (0 : Fin 2) * FreeGroup.mk [e.1.2] := by
    have hs : h2Graph.src e.1 = true := e.2.1
    have ht : h2Graph.tgt e.1 = false := by
      rcases e with ⟨⟨v, j, b⟩, hv, _⟩
      have hv' : v = true := hv
      subst hv'
      rw [h2Graph_tgt]
      cases b <;> simp
    let e₁ : @Quiver.Hom h2Graph.V h2Graph.toQuiver true false := ⟨e.1, hs, ht⟩
    have hloop_path : h2SpanningTree.loop false e.1 =
        SerreGraph.PathGroup.ofPath (e₀.toPath.comp e₁.toPath) := by
      have hbt : h2SpanningTree.loop false e.1 = h2SpanningTree.basedPath false e₁.toPath :=
        (h2SpanningTree.basedPath_toPath false e₁).symm
      rw [hbt, SerreGraph.SpanningTree.basedPath_def, hpath, SerreGraph.SpanningTree.path_self,
        Quiver.Path.comp_nil]
    have heval : φ (FreeGroup.of (h2NonTreeEquiv.symm e)) =
        rosePathGroupEquivFreeGroup (Fin 2)
          (pathGroupMap (coverOfPermHom 2 h2Perm) false (h2SpanningTree.loop false e.1)) := by
      dsimp only [φ]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hcongr : (FreeGroup.freeGroupCongr h2NonTreeEquiv)
          (FreeGroup.of (h2NonTreeEquiv.symm e)) = FreeGroup.of e := by
        dsimp only [FreeGroup.freeGroupCongr]
        simp
      rw [hcongr, SerreGraph.SpanningTree.pathGroupEquivFreeGroup_symm_of]
    rw [heval, hloop_path, rosePathGroupEquivFreeGroup_pathGroupMap_coverOfPermHom]
    have hword : wordOfPath (e₀.toPath.comp e₁.toPath) = [(0, true), e.1.2] := by
      rw [wordOfPath_def, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath,
        SerreGraph.Path.darts_toPath]
      rfl
    rw [hword, ← List.singleton_append, ← FreeGroup.mul_mk]
    rfl
  have hφ_eq : φ = FreeGroup.lift
      ![FreeGroup.of (0 : Fin 2) ^ 2,
        FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2),
        FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹] := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    have hof0 : FreeGroup.mk [((0 : Fin 2), true)] = FreeGroup.of (0 : Fin 2) := rfl
    have hof1 : FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of (1 : Fin 2) := rfl
    have hinv1 : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := by
      change _ = (FreeGroup.mk [((1 : Fin 2), true)])⁻¹
      rw [FreeGroup.inv_mk]
      rfl
    fin_cases i
    · simpa [h2NonTreeEquiv, hof0, sq] using
        hloop_eq ⟨(true, (0, true)), rfl, by rintro (h | h) <;> cases h⟩
    · simpa [h2NonTreeEquiv, hof1] using
        hloop_eq ⟨(true, (1, true)), rfl, by rintro (h | h) <;> cases h⟩
    · simpa [h2NonTreeEquiv, hinv1] using
        hloop_eq ⟨(true, (1, false)), rfl, by rintro (h | h) <;> cases h⟩
  rwa [← hφ_eq]

end H2Remark

section SanovAndProp34

/-- Sanov homomorphism `FreeGroup (Fin 2) →* SL(2, ℤ)` sending the two generators to
`[[1, 2], [0, 1]]` and `[[1, 0], [2, 1]]`. -/
def sanovHom : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift
    ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]

@[simp] theorem sanovHom_of_zero :
    sanovHom (FreeGroup.of 0) =
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ) := by
  simp [sanovHom]

@[simp] theorem sanovHom_of_one :
    sanovHom (FreeGroup.of 1) =
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ) := by
  simp [sanovHom]

/-- Sanov's theorem: `sanovHom` is injective. -/
theorem sanovHom_injective : Function.Injective sanovHom :=
  TauCeti.injective_freeGroup_lift_transvection_two

/-- The Sanov subgroup of `SL(2, ℤ)` consisting of matrices of the form
`[[4a + 1, 2b], [2c, 4d + 1]]`. -/
def sanovSubgroup : Subgroup SL(2, ℤ) where
  carrier := {M : SL(2, ℤ) | (4 : ℤ) ∣ M 0 0 - 1 ∧ (2 : ℤ) ∣ M 0 1 ∧
    (2 : ℤ) ∣ M 1 0 ∧ (4 : ℤ) ∣ M 1 1 - 1}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩, ⟨d₁, hd₁⟩⟩
    rcases hN with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩, ⟨d₂, hd₂⟩⟩
    have hM00 : M 0 0 = 4 * a₁ + 1 := by omega
    have hM01 : M 0 1 = 2 * b₁ := by omega
    have hM10 : M 1 0 = 2 * c₁ := by omega
    have hM11 : M 1 1 = 4 * d₁ + 1 := by omega
    have hN00 : N 0 0 = 4 * a₂ + 1 := by omega
    have hN01 : N 0 1 = 2 * b₂ := by omega
    have hN10 : N 1 0 = 2 * c₂ := by omega
    have hN11 : N 1 1 = 4 * d₂ + 1 := by omega
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, hM00, hM01, hM10, hM11, hN00, hN01, hN10, hN11]
    refine ⟨⟨4 * a₁ * a₂ + a₁ + a₂ + b₁ * c₂, by ring⟩,
      ⟨(4 * a₁ + 1) * b₂ + b₁ * (4 * d₂ + 1), by ring⟩,
      ⟨c₁ * (4 * a₂ + 1) + (4 * d₁ + 1) * c₂, by ring⟩,
      ⟨c₁ * b₂ + 4 * d₁ * d₂ + d₁ + d₂, by ring⟩⟩
  inv_mem' {M} hM := by
    rcases hM with ⟨h00, h01, h10, h11⟩
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_zero_one, Matrix.SpecialLinearGroup.inv_apply_one_zero,
      Matrix.SpecialLinearGroup.inv_apply_one_one, dvd_neg]
    exact ⟨h11, h01, h10, h00⟩

@[simp] theorem mem_sanovSubgroup_iff (M : SL(2, ℤ)) :
    M ∈ sanovSubgroup ↔
      (4 : ℤ) ∣ M 0 0 - 1 ∧ (2 : ℤ) ∣ M 0 1 ∧ (2 : ℤ) ∣ M 1 0 ∧ (4 : ℤ) ∣ M 1 1 - 1 :=
  Iff.rfl

private lemma sanovHom_range_le : sanovHom.range ≤ sanovSubgroup := by
  rintro _ ⟨w, rfl⟩
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    fin_cases j
    · change sanovHom (FreeGroup.of 0) ∈ sanovSubgroup
      rw [sanovHom_of_zero, mem_sanovSubgroup_iff]
      simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      norm_num
    · change sanovHom (FreeGroup.of 1) ∈ sanovSubgroup
      rw [sanovHom_of_one, mem_sanovSubgroup_iff]
      simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply]
      norm_num
  | inv_of j hj =>
    rw [map_inv]
    exact sanovSubgroup.inv_mem hj
  | mul u v ihu ihv =>
    rw [map_mul]
    exact sanovSubgroup.mul_mem ihu ihv

private lemma abs_sub_two_mul_lt_of_lt {x y : ℤ} (hy_pos : 0 < |y|) (hyx : |y| < |x|) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ |x + 2 * k * y| < |x| := by
  by_cases hxy : 0 ≤ x * y
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx] at hyx ⊢
      rw [abs_of_nonneg hy] at hy_pos hyx
      rw [abs_lt]; omega
    · exfalso
      have heq : x * y = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hy) hxy
      rcases mul_eq_zero.mp heq with rfl | rfl
      · simp only [abs_zero] at hyx; exact absurd hy_pos hyx.not_gt
      · simp at hy_pos
    · exfalso
      have heq : x * y = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx hy) hxy
      rcases mul_eq_zero.mp heq with rfl | rfl
      · simp only [abs_zero] at hyx; exact absurd hy_pos hyx.not_gt
      · simp at hy_pos
    · rw [abs_of_nonpos hx] at hyx ⊢
      rw [abs_of_nonpos hy] at hy_pos hyx
      rw [abs_lt]; omega
  · refine ⟨1, Or.inl rfl, ?_⟩
    push Not at hxy
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exfalso; linarith [mul_nonneg hx hy]
    · rw [abs_of_nonneg hx] at hyx ⊢
      rw [abs_of_nonpos hy] at hy_pos hyx
      rw [abs_lt]; omega
    · rw [abs_of_nonpos hx] at hyx ⊢
      rw [abs_of_nonneg hy] at hy_pos hyx
      rw [abs_lt]; omega
    · exfalso; linarith [mul_nonneg_of_nonpos_of_nonpos hx hy]

private lemma sanovSubgroup_mem_range_of_sum_natAbs (n : ℕ) :
    ∀ M : SL(2, ℤ), M ∈ sanovSubgroup → (M 0 1).natAbs + (M 1 0).natAbs = n →
      M ∈ sanovHom.range := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hn
    have hM' := (mem_sanovSubgroup_iff M).mp hM
    rcases hM' with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    have h00 : M 0 0 = 4 * a + 1 := by omega
    have h01 : M 0 1 = 2 * b := by omega
    have h10 : M 1 0 = 2 * c := by omega
    have h11 : M 1 1 = 4 * d + 1 := by omega
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
    by_cases hb0 : b = 0
    · have hM01 : M 0 1 = 0 := by omega
      have hmul : (4 * a + 1) * (4 * d + 1) = 1 := by
        rw [h00, h11, hM01, zero_mul, sub_zero] at hdet
        exact hdet
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h00_1 : M 0 0 = 1 := by omega
        have h11_1 : M 1 1 = 1 := by omega
        have hM_eq : M = sanovHom (FreeGroup.of 1 ^ c) := by
          ext i j
          rw [map_zpow, sanovHom_of_one, Matrix.SpecialLinearGroup.transvection_zpow,
            Matrix.SpecialLinearGroup.transvection_coe, smul_eq_mul, mul_comm c 2]
          fin_cases i <;> fin_cases j <;> simp [h00_1, hM01, h10, h11_1]
        exact ⟨FreeGroup.of 1 ^ c, hM_eq.symm⟩
      · omega
    · by_cases hc0 : c = 0
      · have hM10 : M 1 0 = 0 := by omega
        have hmul : (4 * a + 1) * (4 * d + 1) = 1 := by
          rw [h00, h11, hM10, mul_zero, sub_zero] at hdet
          exact hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have h00_1 : M 0 0 = 1 := by omega
          have h11_1 : M 1 1 = 1 := by omega
          have hM_eq : M = sanovHom (FreeGroup.of 0 ^ b) := by
            ext i j
            rw [map_zpow, sanovHom_of_zero, Matrix.SpecialLinearGroup.transvection_zpow,
              Matrix.SpecialLinearGroup.transvection_coe, smul_eq_mul, mul_comm b 2]
            fin_cases i <;> fin_cases j <;> simp [h00_1, h01, hM10, h11_1]
          exact ⟨FreeGroup.of 0 ^ b, hM_eq.symm⟩
        · omega
      · have hne00 : 0 < |M 0 0| := abs_pos.mpr (by omega)
        have hne11 : 0 < |M 1 1| := abs_pos.mpr (by omega)
        have h_or : |M 0 0| < |M 0 1| ∨ |M 1 1| < |M 1 0| := by
          by_contra hboth
          push Not at hboth
          have h1 : |M 0 1| < |M 0 0| := by
            rcases abs_choice (M 0 0) with ha0 | ha0 <;>
              rcases abs_choice (M 0 1) with ha1 | ha1 <;> omega
          have h2 : |M 1 0| < |M 1 1| := by
            rcases abs_choice (M 1 1) with ha0 | ha0 <;>
              rcases abs_choice (M 1 0) with ha1 | ha1 <;> omega
          have hu_sum : 3 ≤ |M 0 0| + |M 1 1| := by
            by_cases h11_eq : M 0 0 = 1 ∧ M 1 1 = 1
            · exfalso
              have hbc : b * c = 0 := by
                have hdet' : (1 : ℤ) * 1 - (2 * b) * (2 * c) = 1 := by
                  simpa [h11_eq.1, h11_eq.2, h01, h10] using hdet
                linarith
              rcases mul_eq_zero.mp hbc with hb_z | hc_z
              · exact hb0 hb_z
              · exact hc0 hc_z
            · rcases abs_choice (M 0 0) with ha0 | ha0 <;>
                rcases abs_choice (M 1 1) with ha1 | ha1 <;> omega
          have hprod : |M 0 1| * |M 1 0| ≤ (|M 0 0| - 1) * (|M 1 1| - 1) :=
            mul_le_mul (by omega) (by omega) (abs_nonneg _) (by omega)
          have htri : |M 0 0| * |M 1 1| - |M 0 1| * |M 1 0| ≤ 1 := by
            rw [← abs_mul, ← abs_mul]
            calc |M 0 0 * M 1 1| - |M 0 1 * M 1 0|
                ≤ |M 0 0 * M 1 1 - M 0 1 * M 1 0| := abs_sub_abs_le_abs_sub _ _
              _ = 1 := by rw [hdet, abs_one]
          have hexp : (|M 0 0| - 1) * (|M 1 1| - 1) =
              |M 0 0| * |M 1 1| - |M 0 0| - |M 1 1| + 1 := by ring
          linarith
        rcases h_or with hlt0 | hlt1
        · obtain ⟨k, _, hk_lt⟩ := abs_sub_two_mul_lt_of_lt hne00 hlt0
          let A : SL(2, ℤ) := sanovHom (FreeGroup.of 0 ^ k)
          have hA : A ∈ sanovSubgroup := sanovHom_range_le ⟨FreeGroup.of 0 ^ k, rfl⟩
          have hMA : M * A ∈ sanovSubgroup := sanovSubgroup.mul_mem hM hA
          have hA_coe : (A : Matrix (Fin 2) (Fin 2) ℤ) =
              Matrix.transvection 0 1 (2 * k) := by
            dsimp only [A]
            rw [map_zpow, sanovHom_of_zero, Matrix.SpecialLinearGroup.transvection_zpow,
              Matrix.SpecialLinearGroup.transvection_coe, smul_eq_mul, mul_comm k 2,
              Matrix.transvection]
          have hMA01 : (M * A) 0 1 = M 0 1 + 2 * k * M 0 0 := by
            simp [Matrix.SpecialLinearGroup.coe_mul, hA_coe, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.transvection]
            ring
          have hMA10 : (M * A) 1 0 = M 1 0 := by
            simp [Matrix.SpecialLinearGroup.coe_mul, hA_coe, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.transvection]
          have hnat_lt : (M 0 1 + 2 * k * M 0 0).natAbs < (M 0 1).natAbs := by
            exact_mod_cast (by simpa only [Int.natCast_natAbs] using hk_lt :
              ((M 0 1 + 2 * k * M 0 0).natAbs : ℤ) < ((M 0 1).natAbs : ℤ))
          have hlt_nat : ((M * A) 0 1).natAbs + ((M * A) 1 0).natAbs < n := by
            rw [hMA01, hMA10, ← hn]
            omega
          obtain ⟨w, hw⟩ := ih _ hlt_nat (M * A) hMA rfl
          refine ⟨w * (FreeGroup.of 0 ^ k)⁻¹, ?_⟩
          rw [map_mul, map_inv, hw]
          change M * A * A⁻¹ = M
          rw [mul_inv_cancel_right]
        · obtain ⟨k, _, hk_lt⟩ := abs_sub_two_mul_lt_of_lt hne11 hlt1
          let B : SL(2, ℤ) := sanovHom (FreeGroup.of 1 ^ k)
          have hB : B ∈ sanovSubgroup := sanovHom_range_le ⟨FreeGroup.of 1 ^ k, rfl⟩
          have hMB : M * B ∈ sanovSubgroup := sanovSubgroup.mul_mem hM hB
          have hB_coe : (B : Matrix (Fin 2) (Fin 2) ℤ) =
              Matrix.transvection 1 0 (2 * k) := by
            dsimp only [B]
            rw [map_zpow, sanovHom_of_one, Matrix.SpecialLinearGroup.transvection_zpow,
              Matrix.SpecialLinearGroup.transvection_coe, smul_eq_mul, mul_comm k 2,
              Matrix.transvection]
          have hMB01 : (M * B) 0 1 = M 0 1 := by
            simp [Matrix.SpecialLinearGroup.coe_mul, hB_coe, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.transvection]
          have hMB10 : (M * B) 1 0 = M 1 0 + 2 * k * M 1 1 := by
            simp [Matrix.SpecialLinearGroup.coe_mul, hB_coe, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.transvection]
            ring
          have hnat_lt : (M 1 0 + 2 * k * M 1 1).natAbs < (M 1 0).natAbs := by
            exact_mod_cast (by simpa only [Int.natCast_natAbs] using hk_lt :
              ((M 1 0 + 2 * k * M 1 1).natAbs : ℤ) < ((M 1 0).natAbs : ℤ))
          have hlt_nat : ((M * B) 0 1).natAbs + ((M * B) 1 0).natAbs < n := by
            rw [hMB01, hMB10, ← hn]
            omega
          obtain ⟨w, hw⟩ := ih _ hlt_nat (M * B) hMB rfl
          refine ⟨w * (FreeGroup.of 1 ^ k)⁻¹, ?_⟩
          rw [map_mul, map_inv, hw]
          change M * B * B⁻¹ = M
          rw [mul_inv_cancel_right]

/-- The image of `sanovHom` equals `sanovSubgroup`. -/
theorem sanovHom_range_eq : sanovHom.range = sanovSubgroup :=
  le_antisymm sanovHom_range_le fun M hM ↦ sanovSubgroup_mem_range_of_sum_natAbs _ M hM rfl

/-- For each `ℓ ≥ 2`, `FreeGroup (Fin ℓ)` embeds into `SL(2, ℤ)` by combining the covering
embedding into `FreeGroup (Fin 2)` with Sanov's theorem. -/
theorem exists_injective_freeGroup_SL2Z_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ f : FreeGroup (Fin ℓ) →* SL(2, ℤ), Function.Injective f := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · exact ⟨sanovHom, sanovHom_injective⟩
  · exact ⟨sanovHom.comp (knEmbedding ℓ hlt),
      sanovHom_injective.comp (knEmbedding_injective ℓ hlt)⟩

/-- Every `FreeGroup (Fin ℓ)` (`ℓ : ℕ`) embeds into `SL(2, ℤ)`, covering also the degenerate
ranks `ℓ = 0` and `ℓ = 1`. -/
theorem exists_injective_freeGroup_SL2Z (ℓ : ℕ) :
    ∃ f : FreeGroup (Fin ℓ) →* SL(2, ℤ), Function.Injective f := by
  rcases lt_trichotomy ℓ 1 with h0 | h1 | hgt
  · have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    refine ⟨1, fun x y _ ↦ ?_⟩
    have hsub : Subsingleton (FreeGroup (Fin 0)) := by
      refine ⟨fun a b ↦ ?_⟩
      have hone (z : FreeGroup (Fin 0)) : z = 1 := by
        induction z using FreeGroup.induction_on with
        | one => rfl
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul u v ihu ihv => rw [ihu, ihv, mul_one]
      exact (hone a).trans (hone b).symm
    exact Subsingleton.elim x y
  · subst h1
    let f : FreeGroup (Fin 1) →* SL(2, ℤ) :=
      FreeGroup.lift fun _ ↦
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1
    refine ⟨f, (injective_iff_map_eq_one f).2 fun x hx ↦ ?_⟩
    let k : ℤ := Multiplicative.toAdd (FreeGroup.mulEquivIntOfUnique x)
    have hxk : x = FreeGroup.of 0 ^ k := by
      have hs : FreeGroup.mulEquivIntOfUnique.symm (Multiplicative.ofAdd k) = x := by
        simp [k]
      rw [← hs]
      rfl
    rw [hxk] at hx ⊢
    rw [map_zpow] at hx
    have hf0 : f (FreeGroup.of 0) =
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : ℤ) := by
      simp [f]
    rw [hf0, Matrix.SpecialLinearGroup.transvection_zpow, smul_eq_mul, mul_one] at hx
    have h01 := congrArg (fun M : SL(2, ℤ) ↦ M 0 1) hx
    simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
      zero_ne_one, ↓reduceIte, Matrix.single_apply, and_self, zero_add,
      Matrix.SpecialLinearGroup.coe_one] at h01
    rw [h01, zpow_zero]
  · exact exists_injective_freeGroup_SL2Z_of_two_le hgt

end SanovAndProp34

section CongruenceTowerAndTheorem32

/-- Principal congruence subgroup of level `2^n` in `SL(2, ℤ)`: kernel of entrywise reduction
modulo `2^n`. -/
@[expose] def congSubgroup (n : ℕ) : Subgroup SL(2, ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ n)))).ker

theorem congSubgroup_def (n : ℕ) :
    congSubgroup n = (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ n)))).ker := rfl

@[simp] theorem mem_congSubgroup_iff (n : ℕ) (γ : SL(2, ℤ)) :
    γ ∈ congSubgroup n ↔
      ∀ i j, ((2 ^ n : ℕ) : ℤ) ∣
        (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - if i = j then 1 else 0 :=
  Matrix.SpecialLinearGroup.mem_ker_map_intCast_zmod_iff

/-- Each `congSubgroup n` is normal in `SL(2, ℤ)`. -/
theorem congSubgroup_normal (n : ℕ) : (congSubgroup n).Normal :=
  MonoidHom.normal_ker _

/-- Each `congSubgroup n` has finite index in `SL(2, ℤ)`. -/
theorem congSubgroup_finiteIndex (n : ℕ) : (congSubgroup n).FiniteIndex := by
  let _ : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  let _ : Finite SL(2, ZMod (2 ^ n)) :=
    Finite.of_injective (Subtype.val : SL(2, ZMod (2 ^ n)) → Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n)))
      Subtype.val_injective
  exact Subgroup.finiteIndex_ker _

/-- `congSubgroup` is antitone (decreasing in `n`). -/
theorem congSubgroup_antitone : Antitone congSubgroup := by
  refine antitone_nat_of_succ_le fun n γ hγ ↦ ?_
  rw [mem_congSubgroup_iff] at hγ ⊢
  intro i j
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ ((2 ^ (n + 1) : ℕ) : ℤ) := by
    exact_mod_cast pow_dvd_pow 2 (Nat.le_succ n)
  exact hdvd.trans (hγ i j)

/-- The intersection `⨅ n, congSubgroup n` is trivial. -/
theorem congSubgroup_iInf_eq_bot : ⨅ n, congSubgroup n = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro γ hγ
  ext i j
  have hdvd : ∀ n : ℕ, ((2 ^ n : ℕ) : ℤ) ∣
      (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - if i = j then 1 else 0 :=
    fun n ↦ (mem_congSubgroup_iff n γ).mp (Subgroup.mem_iInf.mp hγ n) i j
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) i j - if i = j then 1 else 0
  have hd0 : d = 0 := by
    by_contra hne
    have hlt : d.natAbs < 2 ^ d.natAbs := Nat.lt_two_pow_self
    have hnat : 2 ^ d.natAbs ∣ d.natAbs := Int.natCast_dvd.mp (hdvd d.natAbs)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat
    omega
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  omega

/-- `congSubgroup` is a decreasing sequence of finite-index normal subgroups of `SL(2, ℤ)`
converging to infinity. -/
theorem congSubgroup_convergesToInfinity : ConvergesToInfinity congSubgroup :=
  (convergesToInfinity_iff_iInf_eq_bot_of_antitone congSubgroup_antitone).mpr
    congSubgroup_iInf_eq_bot

/-- Explicit tower of finite-index normal subgroups of `FreeGroup (Fin ℓ)` converging to infinity,
obtained by pulling back `congSubgroup` along an embedding `FreeGroup (Fin ℓ) →* SL(2, ℤ)`. -/
theorem exists_tower_normal_finiteIndex (ℓ : ℕ) :
    ∃ H : ℕ → Subgroup (FreeGroup (Fin ℓ)),
      (∀ n, (H n).Normal) ∧ (∀ n, (H n).FiniteIndex) ∧
        Antitone H ∧ ⨅ n, H n = ⊥ ∧ ConvergesToInfinity H := by
  obtain ⟨φ, hφ⟩ := exists_injective_freeGroup_SL2Z ℓ
  refine ⟨fun n ↦ (congSubgroup n).comap φ,
    fun n ↦ let _ := congSubgroup_normal n; inferInstance,
    fun n ↦ let _ := congSubgroup_finiteIndex n; inferInstance,
    comap_antitone φ congSubgroup_antitone,
    comap_iInf_eq_bot φ hφ congSubgroup_iInf_eq_bot,
    comap_convergesToInfinity φ hφ congSubgroup_convergesToInfinity⟩

/-- For every `ℓ : ℕ`, there exists a decreasing tower of finite-index normal subgroups of
`FreeGroup (Fin ℓ)` converging to infinity, and for every `p ≥ 1` and `P : BlockJacobiParams ℓ p`,
the normalized eigenvalue counting measures on the resulting tower of homogeneous covers converge
weakly to `dosMeasure ℓ p P`. -/
theorem exists_tower_normal_finiteIndex_tendsto_dosMeasure (ℓ : ℕ) :
    ∃ H : ℕ → Subgroup (FreeGroup (Fin ℓ)),
      (∀ n, (H n).Normal) ∧ (∀ n, (H n).FiniteIndex) ∧
        Antitone H ∧ ConvergesToInfinity H ∧
        ∀ (p : ℕ) [NeZero p] (P : BlockJacobiParams ℓ p)
          [∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n)))]
          [∀ n, DecidableEq (Quotient (QuotientGroup.rightRel (H n)))],
          Tendsto (fun n ↦ eigenvalueCountingMeasure (cosetPerm (H n)) P) atTop
            (𝓝 (dosMeasure ℓ p P)) := by
  obtain ⟨H, hN, hfin, hanti, _, hK⟩ := exists_tower_normal_finiteIndex ℓ
  exact ⟨H, hN, hfin, hanti, hK, fun p _ P _ _ ↦
    tendsto_eigenvalueCountingMeasure_cosetPerm P hN hK⟩

end CongruenceTowerAndTheorem32

end Papers.arxiv_2011_05770
