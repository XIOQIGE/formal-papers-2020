module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2012_09280.HypergraphDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraphs of Increasing $k$-Term Arithmetic Progressions (`lem:var_ap`, `eq:thetak`)

Section 1 (3-AP discussion) and Section 9.1 (`\label{sec:kap}`, `\label{lem:var_ap}`,
`\label{eq:thetak}`) of Griffiths–Koch–Secco (`arXiv:2012.09280`):

1. **Hypergraph of increasing $k$-APs**: `apUniformHypergraph` on `Fin N`, `apHypergraph`,
   `mem_apUniformHypergraph_edges_three_iff`, and `threeAPFree_image_val_iff`.
2. **Codegree bound**: `apHypergraph_maxSetDegree_two_le`
   ($\Delta_2(\mathcal{H}^k) \le \binom{k}{2}$).
3. **Asymptotic variance constants**: `thetaAP` (`eq:thetak`), `gammaAP`, evaluations
   (`thetaAP_two`, `thetaAP_three`, `gammaAP_three`), `gammaAP_eq_of_thetaAP`, and `thetaAP_pos`.
4. **Degree and variance asymptotics (`lem:var_ap`)**: `apDegreeProfile`,
   `degree_apHypergraph_approx`, `avgDegree_apHypergraph_tendsto`,
   `edgeWeightSum_apHypergraph_tendsto`, `edgeWeightSum_apHypergraph_three_tendsto`,
   `degreeVariance_apHypergraph_two`, `degreeVariance_apHypergraph_tendsto`,
   `degreeVariance_apHypergraph_div_tendsto`, and
   `avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto`.

## Main declarations

- `Papers.«arxiv-2012.09280».apUniformHypergraph`
- `Papers.«arxiv-2012.09280».apHypergraph`
- `Papers.«arxiv-2012.09280».mem_apUniformHypergraph_edges_three_iff`
- `Papers.«arxiv-2012.09280».threeAPFree_image_val_iff`
- `Papers.«arxiv-2012.09280».apHypergraph_maxSetDegree_two_le`
- `Papers.«arxiv-2012.09280».thetaAP`
- `Papers.«arxiv-2012.09280».gammaAP`
- `Papers.«arxiv-2012.09280».thetaAP_two`
- `Papers.«arxiv-2012.09280».thetaAP_three`
- `Papers.«arxiv-2012.09280».gammaAP_three`
- `Papers.«arxiv-2012.09280».gammaAP_eq_of_thetaAP`
- `Papers.«arxiv-2012.09280».thetaAP_pos`
- `Papers.«arxiv-2012.09280».apDegreeProfile`
- `Papers.«arxiv-2012.09280».degree_apHypergraph_approx`
- `Papers.«arxiv-2012.09280».avgDegree_apHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».edgeWeightSum_apHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».edgeWeightSum_apHypergraph_three_tendsto`
- `Papers.«arxiv-2012.09280».degreeVariance_apHypergraph_two`
- `Papers.«arxiv-2012.09280».degreeVariance_apHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».degreeVariance_apHypergraph_div_tendsto`
- `Papers.«arxiv-2012.09280».avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto`

## Source correspondence

`irreg.tex`:
- Sec. 1 (lines 505–512): `edgeWeightSum_apHypergraph_three_tendsto`, `thetaAP_three`,
  `gammaAP_three`.
- Sec. 9.1 (`\label{sec:kap}`, `\label{lem:var_ap}`, `\label{eq:thetak}`):
  `apUniformHypergraph`, `apHypergraph`, `apHypergraph_maxSetDegree_two_le`, `thetaAP`, `gammaAP`,
  `avgDegree_apHypergraph_tendsto`, `degreeVariance_apHypergraph_tendsto`,
  `avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter TauCeti
open scoped Finset Topology

/-! ### 1. Hypergraph of Increasing `k`-Term Arithmetic Progressions and `ThreeAPFree` -/

section HypergraphDef

private def apEdge (k N a d : ℕ) (h : a + (k - 1) * d < N) : Finset (Fin N) :=
  (Finset.range k).attach.image fun j ↦
    ⟨a + j.1 * d, Nat.lt_of_le_of_lt
      (Nat.add_le_add_left
        (Nat.mul_le_mul_right d (Nat.le_pred_of_lt (Finset.mem_range.mp j.2))) a) h⟩

private lemma mem_apEdge_iff {k N a d : ℕ} (h : a + (k - 1) * d < N) (x : Fin N) :
    x ∈ apEdge k N a d h ↔ ∃ j < k, a + j * d = x.1 := by
  simp only [apEdge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Fin.ext_iff, exists_prop]

private lemma card_apEdge {k N a d : ℕ} (hd : 1 ≤ d) (h : a + (k - 1) * d < N) :
    #(apEdge k N a d h) = k := by
  have hinj : Set.InjOn (fun j : {j // j ∈ Finset.range k} ↦
      (⟨a + j.1 * d, Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d
        (Nat.le_pred_of_lt (Finset.mem_range.mp j.2))) a) h⟩ : Fin N))
      (Finset.range k).attach := fun j₁ _ j₂ _ hEq ↦ by
    have h1 : j₁.1 * d = j₂.1 * d := by have := Fin.ext_iff.mp hEq; dsimp at this; omega
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hd h1)
  rw [apEdge, Finset.card_image_of_injOn hinj, Finset.card_attach, Finset.card_range]

private lemma apEdge_inj {k N a₁ d₁ a₂ d₂ : ℕ} (hk : 2 ≤ k)
    (h₁ : a₁ + (k - 1) * d₁ < N) (h₂ : a₂ + (k - 1) * d₂ < N)
    (hEq : apEdge k N a₁ d₁ h₁ = apEdge k N a₂ d₂ h₂) : a₁ = a₂ ∧ d₁ = d₂ := by
  have hmem₁ : (⟨a₁, by omega⟩ : Fin N) ∈ apEdge k N a₂ d₂ h₂ := by
    rw [← hEq, mem_apEdge_iff]; exact ⟨0, by omega, by simp⟩
  have hmem₂ : (⟨a₂, by omega⟩ : Fin N) ∈ apEdge k N a₁ d₁ h₁ := by
    rw [hEq, mem_apEdge_iff]; exact ⟨0, by omega, by simp⟩
  obtain ⟨j₂, -, hj₂⟩ := (mem_apEdge_iff h₂ _).mp hmem₁
  obtain ⟨j₁, -, hj₁⟩ := (mem_apEdge_iff h₁ _).mp hmem₂
  have ha : a₁ = a₂ := by
    have : a₂ ≤ a₁ := by dsimp at hj₂; omega
    have : a₁ ≤ a₂ := by dsimp at hj₁; omega
    omega
  subst ha
  have hm₁ : (⟨a₁ + (k - 1) * d₁, h₁⟩ : Fin N) ∈ apEdge k N a₁ d₂ h₂ := by
    rw [← hEq, mem_apEdge_iff]; exact ⟨k - 1, by omega, rfl⟩
  have hm₂ : (⟨a₁ + (k - 1) * d₂, h₂⟩ : Fin N) ∈ apEdge k N a₁ d₁ h₁ := by
    rw [hEq, mem_apEdge_iff]; exact ⟨k - 1, by omega, rfl⟩
  obtain ⟨r₂, hr₂, hr₂eq⟩ := (mem_apEdge_iff h₂ _).mp hm₁
  obtain ⟨r₁, hr₁, hr₁eq⟩ := (mem_apEdge_iff h₁ _).mp hm₂
  have hle₁ : (k - 1) * d₁ ≤ (k - 1) * d₂ := by
    have : r₂ * d₂ ≤ (k - 1) * d₂ := Nat.mul_le_mul_right d₂ (by omega)
    dsimp at hr₂eq; omega
  have hle₂ : (k - 1) * d₂ ≤ (k - 1) * d₁ := by
    have : r₁ * d₁ ≤ (k - 1) * d₁ := Nat.mul_le_mul_right d₁ (by omega)
    dsimp at hr₁eq; omega
  have hd_eq : (k - 1) * d₁ = (k - 1) * d₂ := le_antisymm hle₁ hle₂
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) hd_eq⟩

/-- The `k`-uniform hypergraph $\mathcal{H}^k$ on `Fin N` whose edges are increasing `k`-term
arithmetic progressions `{a, a + d, ..., a + (k - 1) * d}` with `1 ≤ d` (empty if `k < 2`). -/
noncomputable def apUniformHypergraph (k N : ℕ) : UniformHypergraph k (Fin N) :=
  if _hk : 2 ≤ k then
    let _ := Classical.decPred fun e : Finset (Fin N) ↦
      ∃ a d : ℕ, 1 ≤ d ∧ a + (k - 1) * d < N ∧ ∀ x : Fin N, x ∈ e ↔ ∃ j < k, a + j * d = x.1
    ⟨((Finset.univ : Finset (Fin N)).powersetCard k).filter fun e ↦
        ∃ a d : ℕ, 1 ≤ d ∧ a + (k - 1) * d < N ∧ ∀ x : Fin N, x ∈ e ↔ ∃ j < k, a + j * d = x.1,
      fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩
  else UniformHypergraph.empty k (Fin N)

@[simp] theorem apUniformHypergraph_of_lt {k N : ℕ} (hk : k < 2) :
    apUniformHypergraph k N = UniformHypergraph.empty k (Fin N) := by
  dsimp only [apUniformHypergraph]; rw [dite_eq_right_iff.mpr fun h ↦ absurd hk (not_lt.mpr h)]

theorem apUniformHypergraph_edges_of_lt {k N : ℕ} (hk : k < 2) :
    (apUniformHypergraph k N).edges = ∅ := by simp [hk]

theorem mem_apUniformHypergraph_edges_iff {k N : ℕ} (hk : 2 ≤ k) {e : Finset (Fin N)} :
    e ∈ (apUniformHypergraph k N).edges ↔
      ∃ a d : ℕ, 1 ≤ d ∧ a + (k - 1) * d < N ∧
        ∀ x : Fin N, x ∈ e ↔ ∃ j < k, a + j * d = x.1 := by
  dsimp only [apUniformHypergraph]
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hk h]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨a, d, hd, hbd, he⟩ ↦ ⟨?_, a, d, hd, hbd, he⟩⟩
  have hEq : e = apEdge k N a d hbd := Finset.ext fun x ↦ (he x).trans (mem_apEdge_iff hbd x).symm
  rw [hEq, card_apEdge hd hbd]

/-- Characterization of edges of `apUniformHypergraph 3 N` as `{a, b, c}` with `a < b < c` and
`a.1 + c.1 = 2 * b.1`. -/
theorem mem_apUniformHypergraph_edges_three_iff {N : ℕ} {e : Finset (Fin N)} :
    e ∈ (apUniformHypergraph 3 N).edges ↔
      ∃ a b c : Fin N, a < b ∧ b < c ∧ a.1 + c.1 = 2 * b.1 ∧ e = {a, b, c} := by
  rw [mem_apUniformHypergraph_edges_iff (by norm_num)]
  constructor
  · rintro ⟨a₀, d, hd, hbd, he⟩
    refine ⟨⟨a₀, by omega⟩, ⟨a₀ + d, by omega⟩, ⟨a₀ + 2 * d, by omega⟩,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, Finset.ext ?_⟩
    intro x; rw [he x]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj, hx⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · rintro (h | h | h) <;> [exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩;
        exact ⟨2, by omega, by omega⟩]
  · rintro ⟨a, b, c, hab, hbc, hap, rfl⟩
    have hlt1 : a.1 < b.1 := hab
    have hlt2 : b.1 < c.1 := hbc
    refine ⟨a.1, b.1 - a.1, by omega, by omega, fun x ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro (h | h | h) <;> [exact ⟨0, by omega, by omega⟩; exact ⟨1, by omega, by omega⟩;
        exact ⟨2, by omega, by omega⟩]
    · rintro ⟨j, hj, hx⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega

/-- Bridge to Mathlib's `ThreeAPFree`: `Fin.val '' S` is 3-AP-free iff `S` contains no edge of
`apUniformHypergraph 3 N`. -/
theorem threeAPFree_image_val_iff {N : ℕ} {S : Set (Fin N)} :
    ThreeAPFree (Fin.val '' S) ↔
      ∀ e ∈ (apUniformHypergraph 3 N).edges, ¬ ((e : Set (Fin N)) ⊆ S) := by
  constructor
  · intro hfree e he hsub
    obtain ⟨a, b, c, hab, _, hap, rfl⟩ := mem_apUniformHypergraph_edges_three_iff.mp he
    exact (Fin.mk_lt_mk.mp hab).ne (hfree ⟨a, hsub (by simp), rfl⟩ ⟨b, hsub (by simp), rfl⟩
      ⟨c, hsub (by simp), rfl⟩ (by omega))
  · rintro hno _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hap
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine hno {a, b, c} (mem_apUniformHypergraph_edges_three_iff.mpr
        ⟨a, b, c, hab, Fin.mk_lt_mk.mpr (by omega), by omega, rfl⟩) fun z hz ↦ ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · refine hno {c, b, a} (mem_apUniformHypergraph_edges_three_iff.mpr
        ⟨c, b, a, Fin.mk_lt_mk.mpr (by omega), hba, by omega, rfl⟩) fun z hz ↦ ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption

/-- Weighted `k`-uniform hypergraph $\mathcal{H}^k$ on `Fin N` of increasing `k`-term APs. -/
noncomputable def apHypergraph (k N : ℕ) : WeightedUniformHypergraph k (Fin N) :=
  WeightedUniformHypergraph.ofUniform (apUniformHypergraph k N)

theorem apHypergraph_def (k N : ℕ) :
    apHypergraph k N = WeightedUniformHypergraph.ofUniform (apUniformHypergraph k N) := by
  dsimp only [apHypergraph]

end HypergraphDef

/-! ### 2. Codegree Bound `Δ_2(H^k) ≤ k.choose 2` -/

section CodegreeBound

/-- Every $2$-element subset of `Fin N` lies in at most $\binom{k}{2}$ increasing $k$-APs, so
$\Delta_2(\mathcal{H}^k) \le \binom{k}{2}$ when $2 \le k$. -/
theorem apHypergraph_maxSetDegree_two_le {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    (apHypergraph k N).maxSetDegree 2 ≤ (k.choose 2 : ℝ) := by
  classical
  refine ((apHypergraph k N).maxSetDegree_le_iff (Nat.cast_nonneg _)).mpr fun R hR ↦ ?_
  rw [apHypergraph_def, WeightedUniformHypergraph.ofUniform_setDegree]
  norm_cast
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hR
  obtain ⟨x, y, hxy, hR_eq⟩ : ∃ x y : Fin N, x < y ∧ ({u, v} : Finset (Fin N)) = {x, y} := by
    rcases lt_or_gt_of_ne huv with h | h <;> [exact ⟨u, v, h, rfl⟩;
      exact ⟨v, u, h, Finset.pair_comm u v⟩]
  rw [hR_eq]
  let E := (apUniformHypergraph k N).edges.filter ({x, y} ⊆ ·)
  let P := (Finset.range k).powersetCard 2
  have hP : #P = k.choose 2 := by rw [Finset.card_powersetCard, Finset.card_range]
  let g : Finset ℕ → Finset (Fin N) := fun S ↦
    if hS : S.Nonempty then
      let i := S.min' hS
      let j := S.max' hS
      let d := (y.1 - x.1) / (j - i)
      let a := x.1 - i * d
      if hbd : 1 ≤ d ∧ a + (k - 1) * d < N then apEdge k N a d hbd.2 else ∅
    else ∅
  have hsub : E ⊆ P.image g := fun e he ↦ by
    obtain ⟨he_edges, hxy_sub⟩ := Finset.mem_filter.mp he
    obtain ⟨a, d, hd, hbd, hmem⟩ := (mem_apUniformHypergraph_edges_iff hk).mp he_edges
    obtain ⟨i, hi, hix⟩ := (hmem x).mp (hxy_sub (by simp))
    obtain ⟨j, hj, hjy⟩ := (hmem y).mp (hxy_sub (by simp))
    have hij : i < j := by have : x.1 < y.1 := hxy; nlinarith
    have hS : ({i, j} : Finset ℕ) ∈ P := by
      refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hij.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
    refine Finset.mem_image.mpr ⟨{i, j}, hS, ?_⟩
    have hne : ({i, j} : Finset ℕ).Nonempty := ⟨i, by simp⟩
    have hmin : ({i, j} : Finset ℕ).min' hne = i := by
      rw [Finset.min'_eq_iff]; exact ⟨by simp, fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> omega⟩
    have hmax : ({i, j} : Finset ℕ).max' hne = j := by
      rw [Finset.max'_eq_iff]; exact ⟨by simp, fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> omega⟩
    have hd_eq : (y.1 - x.1) / (j - i) = d := by
      have hmul : y.1 - x.1 = (j - i) * d := by
        zify [hij.le, (Fin.mk_lt_mk.mp hxy).le]; linarith
      rw [hmul, Nat.mul_div_cancel_left d (by omega)]
    have ha_eq : x.1 - i * d = a := by omega
    dsimp only [g]
    split_ifs with h1
    · exact Finset.ext fun z ↦ by
        rw [mem_apEdge_iff, hmem z, hmin, hmax, hd_eq, ha_eq]
    · exfalso; apply h1; rw [hmin, hmax, hd_eq, ha_eq]; exact ⟨hd, hbd⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hP)

end CodegreeBound

/-! ### 3. Constants `thetaAP`, `gammaAP`, Integral Representation, and Positivity -/

section Constants

/-- Degree-variance constant $\theta_k$ from `eq:thetak`:
$\sigma^2(\mathcal{H}^k) = (1 + o(1)) \theta_k N^2$. -/
noncomputable def thetaAP (k : ℕ) : ℝ :=
  (1 / (3 * ((k : ℝ) - 1) ^ 2)) *
    (k - 3 * (k : ℝ) ^ 2 / 4 +
      ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
        (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - p.2) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) /
          (((p.2 : ℝ) - 1) * ((k : ℝ) - p.1)))

theorem thetaAP_def (k : ℕ) :
    thetaAP k = (1 / (3 * ((k : ℝ) - 1) ^ 2)) *
      (k - 3 * (k : ℝ) ^ 2 / 4 +
        ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
          (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - p.2) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) /
            (((p.2 : ℝ) - 1) * ((k : ℝ) - p.1))) := by
  dsimp only [thetaAP]

/-- Binomial-model rate constant $\gamma_k$ satisfying
$(\bar{d}(\mathcal{H}^k)^2 + \sigma^2(\mathcal{H}^k)) / e(\mathcal{H}^k)^2 =
(1 + o(1)) \gamma_k / N^2$. -/
noncomputable def gammaAP (k : ℕ) : ℝ :=
  (4 / 3) *
    (k + ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
      (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - p.2) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) /
        (((p.2 : ℝ) - 1) * ((k : ℝ) - p.1)))

theorem gammaAP_def (k : ℕ) :
    gammaAP k = (4 / 3) *
      (k + ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
        (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - p.2) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) /
          (((p.2 : ℝ) - 1) * ((k : ℝ) - p.1))) := by
  dsimp only [gammaAP]

theorem thetaAP_two : thetaAP 2 = 0 := by
  have hfilt : (Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter (fun p ↦ p.1 < p.2) = {(1, 2)} := by
    decide
  rw [thetaAP_def, hfilt, Finset.sum_singleton]; norm_num

theorem thetaAP_three : thetaAP 3 = 1 / 48 := by
  have hfilt : (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter (fun p ↦ p.1 < p.2) =
      {(1, 2), (1, 3), (2, 3)} := by decide
  rw [thetaAP_def, hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; norm_num

theorem gammaAP_three : gammaAP 3 = 28 / 3 := by
  have hfilt : (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter (fun p ↦ p.1 < p.2) =
      {(1, 2), (1, 3), (2, 3)} := by decide
  rw [gammaAP_def, hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; norm_num

/-- Identity linking `thetaAP k` and `gammaAP k` for $2 \le k$:
$(k / (2(k - 1)))^2 + \theta_k = \gamma_k / (2(k - 1))^2$. -/
theorem gammaAP_eq_of_thetaAP {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ 2 + thetaAP k =
      gammaAP k * (1 / (2 * ((k : ℝ) - 1))) ^ 2 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  rw [thetaAP_def, gammaAP_def]; field_simp [hk1]; ring

private noncomputable def apProfileTerm (k i : ℕ) (u : ℝ) : ℝ :=
  if i = 1 then (1 - u) / ((k : ℝ) - 1)
  else if i = k then u / ((k : ℝ) - 1)
  else min (u / ((i : ℝ) - 1)) ((1 - u) / ((k : ℝ) - i))

/-- Limiting scaled degree profile $F_k(u) = \sum_{i=1}^k f_{k, i}(u)$ for $u \in [0, 1]$, where
$d_{\mathcal{H}^k}(x) \approx N \, F_k(x / N)$. -/
noncomputable def apDegreeProfile (k : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 k, apProfileTerm k i u

theorem apDegreeProfile_def (k : ℕ) (u : ℝ) :
    apDegreeProfile k u = ∑ i ∈ Finset.Icc 1 k,
      if i = 1 then (1 - u) / ((k : ℝ) - 1)
      else if i = k then u / ((k : ℝ) - 1)
      else min (u / ((i : ℝ) - 1)) ((1 - u) / ((k : ℝ) - i)) := by
  dsimp only [apDegreeProfile, apProfileTerm]

private lemma continuous_apProfileTerm (k i : ℕ) : Continuous (apProfileTerm k i) := by
  unfold apProfileTerm; split_ifs
  · exact (continuous_const.sub continuous_id).div_const _
  · exact continuous_id.div_const _
  · exact (continuous_id.div_const _).min ((continuous_const.sub continuous_id).div_const _)

private lemma continuous_apDegreeProfile (k : ℕ) : Continuous (apDegreeProfile k) :=
  continuous_finsetSum _ fun i _ ↦ continuous_apProfileTerm k i

private lemma apDegreeProfile_zero {k : ℕ} (hk : 2 ≤ k) :
    apDegreeProfile k 0 = 1 / ((k : ℝ) - 1) := by
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      apProfileTerm k i 0 = if i = 1 then 1 / ((k : ℝ) - 1) else 0 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; unfold apProfileTerm
    split_ifs with hi1 hik
    · ring
    · ring
    · have hki : (0 : ℝ) < (k : ℝ) - i := by
        have : (i : ℝ) < k := Nat.cast_lt.mpr (by omega); linarith
      rw [zero_div, sub_zero, min_eq_left (div_nonneg zero_le_one hki.le)]
  rw [apDegreeProfile, Finset.sum_congr rfl hterm]
  simp [Finset.mem_Icc, show 1 ≤ k by omega]

private lemma apProfileTerm_eq_left {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 < i) (hik : i ≤ k) {u : ℝ}
    (hu : u ≤ ((i : ℝ) - 1) / ((k : ℝ) - 1)) :
    apProfileTerm k i u = u / ((i : ℝ) - 1) := by
  unfold apProfileTerm; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  by_cases heq : i = k
  · subst heq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
    have hi_pos : (0 : ℝ) < (i : ℝ) - 1 := by
      have : (1 : ℝ) < i := by exact_mod_cast hi1
      linarith
    have hki_pos : (0 : ℝ) < (k : ℝ) - i := by
      have : (i : ℝ) < k := Nat.cast_lt.mpr (by omega); linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    refine min_eq_left ((div_le_div_iff₀ hi_pos hki_pos).mpr ?_)
    have hu' : u * ((k : ℝ) - 1) ≤ (i : ℝ) - 1 := (le_div_iff₀ hk1_pos).mp hu
    nlinarith

private lemma apProfileTerm_eq_right {k i : ℕ} (_hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i < k) {u : ℝ}
    (hu : ((i : ℝ) - 1) / ((k : ℝ) - 1) ≤ u) :
    apProfileTerm k i u = (1 - u) / ((k : ℝ) - i) := by
  unfold apProfileTerm
  by_cases heq : i = 1
  · subst heq; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hik.ne]
    have hi_pos : (0 : ℝ) < (i : ℝ) - 1 := by
      have : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
      linarith
    have hki_pos : (0 : ℝ) < (k : ℝ) - i := by
      have : (i : ℝ) < k := Nat.cast_lt.mpr hik; linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    refine min_eq_right ((div_le_div_iff₀ hki_pos hi_pos).mpr ?_)
    have hu' : (i : ℝ) - 1 ≤ u * ((k : ℝ) - 1) := (div_le_iff₀ hk1_pos).mp hu
    nlinarith

private lemma integral_one_sub (a b : ℝ) :
    ∫ u in a..b, (1 - u) = ((1 - a) ^ 2 - (1 - b) ^ 2) / 2 := by
  have hid : IntervalIntegrable (fun u : ℝ ↦ u) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring

private lemma integral_one_sub_sq (a b : ℝ) :
    ∫ u in a..b, (1 - u) ^ 2 = ((1 - a) ^ 3 - (1 - b) ^ 3) / 3 := by
  have h : (fun u : ℝ ↦ (1 - u) ^ 2) = fun u ↦ (1 - 2 * u) + u ^ 2 := funext fun u ↦ by ring
  have hid : IntervalIntegrable (fun u : ℝ ↦ u) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable a b
  have hL : IntervalIntegrable (fun u : ℝ ↦ 1 - 2 * u) MeasureTheory.volume a b :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [h, intervalIntegral.integral_add hL ((continuous_pow 2).intervalIntegrable a b),
    intervalIntegral.integral_sub intervalIntegrable_const (hid.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, smul_eq_mul]
  norm_num; ring

private lemma integral_one_sub_mul (a b : ℝ) :
    ∫ u in a..b, (1 - u) * u = (b ^ 2 / 2 - b ^ 3 / 3) - (a ^ 2 / 2 - a ^ 3 / 3) := by
  have h : (fun u : ℝ ↦ (1 - u) * u) = fun u ↦ u - u ^ 2 := funext fun u ↦ by ring
  have hid : IntervalIntegrable (fun u : ℝ ↦ u) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable a b
  rw [h, intervalIntegral.integral_sub hid ((continuous_pow 2).intervalIntegrable a b),
    integral_id, integral_pow]
  norm_num; ring

private lemma integral_apProfileTerm {k i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.Icc 1 k) :
    ∫ u in (0 : ℝ)..1, apProfileTerm k i u = 1 / (2 * ((k : ℝ) - 1)) := by
  rw [Finset.mem_Icc] at hi
  let c : ℝ := ((i : ℝ) - 1) / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hc0 : 0 ≤ c := div_nonneg (by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    linarith) hk1_pos.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by have : (i : ℝ) ≤ k := Nat.cast_le.mpr hi.2; linarith)
    hk1_pos.le
  have hsplit : ∫ u in (0 : ℝ)..1, apProfileTerm k i u =
      (∫ u in (0 : ℝ)..c, apProfileTerm k i u) + (∫ u in c..1, apProfileTerm k i u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_apProfileTerm k i).intervalIntegrable 0 c)
      ((continuous_apProfileTerm k i).intervalIntegrable c 1)).symm
  have hL : ∫ u in (0 : ℝ)..c, apProfileTerm k i u = ((i : ℝ) - 1) / (2 * ((k : ℝ) - 1) ^ 2) := by
    by_cases hi1 : i = 1
    · subst hi1; simp [c]
    · have hi1' : 1 < i := by omega
      have hcongr : ∫ u in (0 : ℝ)..c, apProfileTerm k i u = ∫ u in (0 : ℝ)..c, u / ((i : ℝ) - 1) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hc0] at hu; exact apProfileTerm_eq_left hk hi1' hi.2 hu.2
      rw [hcongr, intervalIntegral.integral_div, integral_id]
      have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < i := by exact_mod_cast hi1'
        linarith
      dsimp only [c]; field_simp [hk1, hi1_ne]; ring
  have hR : ∫ u in c..1, apProfileTerm k i u = ((k : ℝ) - i) / (2 * ((k : ℝ) - 1) ^ 2) := by
    by_cases hik : i = k
    · subst hik; simp [show c = 1 by dsimp only [c]; exact div_self hk1]
    · have hik' : i < k := by omega
      have hcongr : ∫ u in c..1, apProfileTerm k i u =
          ∫ u in c..1, (1 - u) / ((k : ℝ) - i) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hc1] at hu; exact apProfileTerm_eq_right hk hi.1 hik' hu.1
      rw [hcongr, intervalIntegral.integral_div, integral_one_sub]
      have hki_ne : (k : ℝ) - i ≠ 0 := by have : (i : ℝ) < k := Nat.cast_lt.mpr hik'; linarith
      dsimp only [c]; field_simp [hk1, hki_ne]; ring
  rw [hsplit, hL, hR]; field_simp [hk1]; ring

private lemma integral_apProfileTerm_sq {k i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.Icc 1 k) :
    ∫ u in (0 : ℝ)..1, apProfileTerm k i u ^ 2 = 1 / (3 * ((k : ℝ) - 1) ^ 2) := by
  rw [Finset.mem_Icc] at hi
  let c : ℝ := ((i : ℝ) - 1) / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hc0 : 0 ≤ c := div_nonneg (by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    linarith) hk1_pos.le
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (by have : (i : ℝ) ≤ k := Nat.cast_le.mpr hi.2; linarith)
    hk1_pos.le
  have hsplit : ∫ u in (0 : ℝ)..1, apProfileTerm k i u ^ 2 =
      (∫ u in (0 : ℝ)..c, apProfileTerm k i u ^ 2) + (∫ u in c..1, apProfileTerm k i u ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuous_apProfileTerm k i).pow 2).intervalIntegrable 0 c)
      (((continuous_apProfileTerm k i).pow 2).intervalIntegrable c 1)).symm
  have hL : ∫ u in (0 : ℝ)..c, apProfileTerm k i u ^ 2 =
      ((i : ℝ) - 1) / (3 * ((k : ℝ) - 1) ^ 3) := by
    by_cases hi1 : i = 1
    · subst hi1; simp [c]
    · have hi1' : 1 < i := by omega
      have hcongr : ∫ u in (0 : ℝ)..c, apProfileTerm k i u ^ 2 =
          ∫ u in (0 : ℝ)..c, u ^ 2 / ((i : ℝ) - 1) ^ 2 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hc0] at hu
          rw [apProfileTerm_eq_left hk hi1' hi.2 hu.2, div_pow]
      rw [hcongr, intervalIntegral.integral_div, integral_pow]
      have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < i := by exact_mod_cast hi1'
        linarith
      norm_num; dsimp only [c]; field_simp [hk1, hi1_ne]
  have hR : ∫ u in c..1, apProfileTerm k i u ^ 2 =
      ((k : ℝ) - i) / (3 * ((k : ℝ) - 1) ^ 3) := by
    by_cases hik : i = k
    · subst hik; simp [show c = 1 by dsimp only [c]; exact div_self hk1]
    · have hik' : i < k := by omega
      have hcongr : ∫ u in c..1, apProfileTerm k i u ^ 2 =
          ∫ u in c..1, (1 - u) ^ 2 / ((k : ℝ) - i) ^ 2 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hc1] at hu
          rw [apProfileTerm_eq_right hk hi.1 hik' hu.1, div_pow]
      rw [hcongr, intervalIntegral.integral_div, integral_one_sub_sq]
      have hki_ne : (k : ℝ) - i ≠ 0 := by have : (i : ℝ) < k := Nat.cast_lt.mpr hik'; linarith
      dsimp only [c]; field_simp [hk1, hki_ne]; ring
  rw [hsplit, hL, hR]; field_simp [hk1]; ring

private lemma integral_apProfileTerm_mul {k i j : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.Icc 1 k)
    (hj : j ∈ Finset.Icc 1 k) (hij : i < j) :
    2 * ∫ u in (0 : ℝ)..1, apProfileTerm k i u * apProfileTerm k j u =
      (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - j) ^ 2 - ((i : ℝ) - 1) ^ 2) /
        (3 * ((k : ℝ) - 1) ^ 2 * ((j : ℝ) - 1) * ((k : ℝ) - i)) := by
  rw [Finset.mem_Icc] at hi hj
  let ci : ℝ := ((i : ℝ) - 1) / ((k : ℝ) - 1)
  let cj : ℝ := ((j : ℝ) - 1) / ((k : ℝ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    linarith
  have hki_ne : (k : ℝ) - i ≠ 0 := by
    have : (i : ℝ) < k := Nat.cast_lt.mpr (by omega); linarith
  have hci0 : 0 ≤ ci := div_nonneg (by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    linarith) hk1_pos.le
  have hcij : ci ≤ cj := div_le_div_of_nonneg_right
    (by have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij.le; linarith) hk1_pos.le
  have hcj1 : cj ≤ 1 := div_le_one_of_le₀
    (by have : (j : ℝ) ≤ k := Nat.cast_le.mpr hj.2; linarith) hk1_pos.le
  have hcont : Continuous (fun u ↦ apProfileTerm k i u * apProfileTerm k j u) :=
    (continuous_apProfileTerm k i).mul (continuous_apProfileTerm k j)
  have hsplit : ∫ u in (0 : ℝ)..1, apProfileTerm k i u * apProfileTerm k j u =
      (∫ u in (0 : ℝ)..ci, apProfileTerm k i u * apProfileTerm k j u) +
        (∫ u in ci..cj, apProfileTerm k i u * apProfileTerm k j u) +
        (∫ u in cj..1, apProfileTerm k i u * apProfileTerm k j u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 cj) (hcont.intervalIntegrable cj 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 ci) (hcont.intervalIntegrable ci cj)]
  have h1 : ∫ u in (0 : ℝ)..ci, apProfileTerm k i u * apProfileTerm k j u =
      ((i : ℝ) - 1) ^ 2 / (3 * ((k : ℝ) - 1) ^ 3 * ((j : ℝ) - 1)) := by
    by_cases hi1 : i = 1
    · subst hi1; simp [ci]
    · have hi1' : 1 < i := by omega
      have hcongr : ∫ u in (0 : ℝ)..ci, apProfileTerm k i u * apProfileTerm k j u =
          ∫ u in (0 : ℝ)..ci, u ^ 2 / (((i : ℝ) - 1) * ((j : ℝ) - 1)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hci0] at hu
          rw [apProfileTerm_eq_left hk hi1' hi.2 hu.2,
            apProfileTerm_eq_left hk (by omega) hj.2 (hu.2.trans hcij), div_mul_div_comm, ← sq]
      rw [hcongr, intervalIntegral.integral_div, integral_pow]
      have hi1_ne : (i : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < i := by exact_mod_cast hi1'
        linarith
      norm_num; dsimp only [ci]; field_simp [hk1, hi1_ne, hj1_ne]
  have h2 : ∫ u in ci..cj, apProfileTerm k i u * apProfileTerm k j u =
      ((cj ^ 2 / 2 - cj ^ 3 / 3) - (ci ^ 2 / 2 - ci ^ 3 / 3)) /
        (((k : ℝ) - i) * ((j : ℝ) - 1)) := by
    have hcongr : ∫ u in ci..cj, apProfileTerm k i u * apProfileTerm k j u =
        ∫ u in ci..cj, ((1 - u) * u) / (((k : ℝ) - i) * ((j : ℝ) - 1)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hcij] at hu
        rw [apProfileTerm_eq_right hk hi.1 (by omega) hu.1,
          apProfileTerm_eq_left hk (by omega) hj.2 hu.2, div_mul_div_comm]
    rw [hcongr, intervalIntegral.integral_div, integral_one_sub_mul]
  have h3 : ∫ u in cj..1, apProfileTerm k i u * apProfileTerm k j u =
      ((k : ℝ) - j) ^ 2 / (3 * ((k : ℝ) - 1) ^ 3 * ((k : ℝ) - i)) := by
    by_cases hjk : j = k
    · subst hjk; simp [show cj = 1 by dsimp only [cj]; exact div_self hk1]
    · have hjk' : j < k := by omega
      have hcongr : ∫ u in cj..1, apProfileTerm k i u * apProfileTerm k j u =
          ∫ u in cj..1, (1 - u) ^ 2 / (((k : ℝ) - i) * ((k : ℝ) - j)) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hcj1] at hu
          rw [apProfileTerm_eq_right hk hi.1 (by omega) (hcij.trans hu.1),
            apProfileTerm_eq_right hk hj.1 hjk' hu.1, div_mul_div_comm, ← sq]
      rw [hcongr, intervalIntegral.integral_div, integral_one_sub_sq]
      have hkj_ne : (k : ℝ) - j ≠ 0 := by have : (j : ℝ) < k := Nat.cast_lt.mpr hjk'; linarith
      dsimp only [cj]; field_simp [hk1, hki_ne, hkj_ne]; ring
  rw [hsplit, h1, h2, h3]; dsimp only [ci, cj]; field_simp [hk1, hj1_ne, hki_ne]; ring

private lemma sum_product_self_symm {s : Finset ℕ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ i j, g i j = g j i) :
    ∑ p ∈ s ×ˢ s, g p.1 p.2 =
      (∑ i ∈ s, g i i) + 2 * ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), g p.1 p.2 := by
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (s ×ˢ s) (fun p ↦ p.1 = p.2)
    (fun p ↦ g p.1 p.2)).symm
  have hdiag : ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 = p.2), g p.1 p.2 = ∑ i ∈ s, g i i := by
    refine Finset.sum_nbij (fun p ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2])
    have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
    dsimp at hEq
    exact Prod.ext hEq (by omega)
  have hsplit2 : ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2), g p.1 p.2 =
      (∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), g p.1 p.2) +
        ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.2 < p.1), g p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not ((s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2))
      (fun p ↦ p.1 < p.2)]
    congr 1
    · congr 1; ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hm, _⟩, hlt⟩; exact ⟨hm, hlt⟩
      · rintro ⟨hm, hlt⟩; exact ⟨⟨hm, hlt.ne⟩, hlt⟩
    · congr 1; ext p; simp only [Finset.mem_filter, not_lt]; constructor
      · rintro ⟨⟨hm, hne⟩, hle⟩; exact ⟨hm, lt_of_le_of_ne hle hne.symm⟩
      · rintro ⟨hm, hlt⟩; exact ⟨⟨hm, hlt.ne'⟩, hlt.le⟩
  have hswap : ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.2 < p.1), g p.1 p.2 =
      ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), g p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap
      (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨Prod.swap p, ?_, Prod.swap_swap p⟩)
      (fun p _ ↦ hg p.1 p.2)
    · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  rw [hsplit1, hdiag, hsplit2, hswap]; ring

private lemma integral_apDegreeProfile {k : ℕ} (hk : 2 ≤ k) :
    ∫ u in (0 : ℝ)..1, apDegreeProfile k u = (k : ℝ) / (2 * ((k : ℝ) - 1)) := by
  simp_rw [apDegreeProfile]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_apProfileTerm k i).intervalIntegrable 0 1,
    Finset.sum_congr rfl fun i hi ↦ integral_apProfileTerm hk hi,
    Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
  ring

private lemma integral_apDegreeProfile_sq {k : ℕ} (hk : 2 ≤ k) :
    ∫ u in (0 : ℝ)..1, apDegreeProfile k u ^ 2 = gammaAP k / (4 * ((k : ℝ) - 1) ^ 2) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  have hexp : (fun u ↦ apDegreeProfile k u ^ 2) = fun u ↦
      ∑ p ∈ Finset.Icc 1 k ×ˢ Finset.Icc 1 k, apProfileTerm k p.1 u * apProfileTerm k p.2 u :=
    funext fun u ↦ by rw [apDegreeProfile, sq, Finset.sum_mul_sum, Finset.sum_product]
  rw [hexp, intervalIntegral.integral_finsetSum fun p _ ↦
    ((continuous_apProfileTerm k p.1).mul (continuous_apProfileTerm k p.2)).intervalIntegrable 0 1]
  rw [sum_product_self_symm (g := fun i j ↦
    ∫ u in (0 : ℝ)..1, apProfileTerm k i u * apProfileTerm k j u)
    fun i j ↦ by simp_rw [mul_comm (apProfileTerm k i _)]]
  have hdiag : ∑ i ∈ Finset.Icc 1 k, ∫ u in (0 : ℝ)..1, apProfileTerm k i u * apProfileTerm k i u =
      (k : ℝ) / (3 * ((k : ℝ) - 1) ^ 2) := by
    have h1 : ∀ i ∈ Finset.Icc 1 k,
        ∫ u in (0 : ℝ)..1, apProfileTerm k i u * apProfileTerm k i u =
          1 / (3 * ((k : ℝ) - 1) ^ 2) := fun i hi ↦ by
      simp_rw [← sq]; exact integral_apProfileTerm_sq hk hi
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
      nsmul_eq_mul]; ring
  have hoff : 2 * ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
      ∫ u in (0 : ℝ)..1, apProfileTerm k p.1 u * apProfileTerm k p.2 u =
      (1 / (3 * ((k : ℝ) - 1) ^ 2)) *
        ∑ p ∈ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p ↦ p.1 < p.2),
          (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - p.2) ^ 2 - ((p.1 : ℝ) - 1) ^ 2) /
            (((p.2 : ℝ) - 1) * ((k : ℝ) - p.1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [integral_apProfileTerm_mul hk hp.1.1 hp.1.2 hp.2, div_mul_div_comm, one_mul]
    congr 1; ring
  rw [hdiag, hoff, gammaAP_def]; field_simp [hk1]

private lemma integral_apDegreeProfile_centered_sq {k : ℕ} (hk : 2 ≤ k) :
    ∫ u in (0 : ℝ)..1, (apDegreeProfile k u - (k : ℝ) / (2 * ((k : ℝ) - 1))) ^ 2 =
      thetaAP k := by
  set m : ℝ := (k : ℝ) / (2 * ((k : ℝ) - 1))
  have hexp : (fun u ↦ (apDegreeProfile k u - m) ^ 2) =
      fun u ↦ apDegreeProfile k u ^ 2 - 2 * m * apDegreeProfile k u + m ^ 2 :=
    funext fun u ↦ by ring
  have h1 : IntervalIntegrable (fun u ↦ apDegreeProfile k u ^ 2) MeasureTheory.volume 0 1 :=
    ((continuous_apDegreeProfile k).pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u ↦ 2 * m * apDegreeProfile k u) MeasureTheory.volume 0 1 :=
    ((continuous_apDegreeProfile k).const_mul (2 * m)).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_apDegreeProfile_sq hk, integral_apDegreeProfile hk,
    sub_zero, one_smul]
  have hrel := gammaAP_eq_of_thetaAP hk
  have hpow : gammaAP k * (1 / (2 * ((k : ℝ) - 1))) ^ 2 =
      gammaAP k / (4 * ((k : ℝ) - 1) ^ 2) := by
    rw [div_pow, one_pow, mul_one_div]; congr 1; ring
  dsimp only [m] at hrel ⊢; linarith

/-- Strict positivity $\theta_k > 0$ for all $k \ge 3$. -/
theorem thetaAP_pos {k : ℕ} (hk : 3 ≤ k) : 0 < thetaAP k := by
  have hk2 : 2 ≤ k := by omega
  rw [← integral_apDegreeProfile_centered_sq hk2]
  refine intervalIntegral.integral_pos zero_lt_one
    (((continuous_apDegreeProfile k).sub continuous_const).pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [apDegreeProfile_zero hk2]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  have hk2' : (2 : ℝ) - k ≠ 0 := by have : (3 : ℝ) ≤ k := by exact_mod_cast hk
                                    linarith
  rw [show 1 / ((k : ℝ) - 1) - (k : ℝ) / (2 * ((k : ℝ) - 1)) =
      (2 - k) / (2 * ((k : ℝ) - 1)) by field_simp [hk1]]
  exact sq_pos_of_ne_zero (div_ne_zero hk2' (by positivity))

end Constants

/-! ### 4. Degree Approximation and `lem:var_ap` Asymptotics -/

section DegreeAsymptotics

private lemma nat_div_abs_sub_le_one (a b : ℕ) (hb : 0 < b) :
    |((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hle : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b :=
    (le_div_iff₀ hb_pos).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
  have hlt : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by
    exact_mod_cast Nat.lt_div_mul_add hb
  have hlt' : (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hb_pos).mpr (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith

private lemma abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
  have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
  rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact le_max_left _ _
  · rw [min_eq_left h1, min_eq_right h2, abs_le]; constructor <;> linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_le]; constructor <;> linarith
  · rw [min_eq_right h1, min_eq_right h2]; exact le_max_right _ _

private lemma card_filter_Ico_ap {k N i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.Icc 1 k)
    (x : Fin N) :
    #((Finset.Ico 1 N).filter fun d ↦ (i - 1) * d ≤ x.1 ∧ (k - i) * d < N - x.1) =
      if i = 1 then (N - 1 - x.1) / (k - 1)
      else if i = k then x.1 / (k - 1)
      else min (x.1 / (i - 1)) ((N - 1 - x.1) / (k - i)) := by
  rw [Finset.mem_Icc] at hi
  have hxN : x.1 < N := x.isLt
  have hset : ∀ M < N, #((Finset.Ico 1 N).filter (· ≤ M)) = M := fun M hMN ↦ by
    have hfilt : (Finset.Ico 1 N).filter (· ≤ M) = Finset.Icc 1 M := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  by_cases hi1 : i = 1
  · subst hi1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← hset _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    congr 1; ext d
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.sub_self, zero_mul, Nat.zero_le, true_and]
    exact and_congr_right fun _ ↦ by rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ← hset _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_Ico, Nat.sub_self, zero_mul]
      exact and_congr_right fun _ ↦ by rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, ← hset _ (lt_of_le_of_lt (min_le_left _ _)
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_Ico, le_min_iff]
      refine and_congr_right fun _ ↦ ?_
      rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega),
        mul_comm d (i - 1), mul_comm d (k - i)]
      omega

private lemma degree_apHypergraph_eq_sum {k N : ℕ} (hk : 2 ≤ k) (x : Fin N) :
    (apHypergraph k N).degree x =
      ∑ i ∈ Finset.Icc 1 k,
        ((if i = 1 then (N - 1 - x.1) / (k - 1)
          else if i = k then x.1 / (k - 1)
          else min (x.1 / (i - 1)) ((N - 1 - x.1) / (k - i)) : ℕ) : ℝ) := by
  classical
  rw [apHypergraph_def, WeightedUniformHypergraph.degree_def,
    WeightedUniformHypergraph.ofUniform_setDegree]
  have hfilt : (apUniformHypergraph k N).edges.filter ({x} ⊆ ·) =
      (apUniformHypergraph k N).edges.filter (x ∈ ·) := by ext e; simp
  rw [hfilt]
  let S := (Finset.Icc 1 k).sigma fun i ↦
    (Finset.Ico 1 N).filter fun d ↦ (i - 1) * d ≤ x.1 ∧ (k - i) * d < N - x.1
  have hbij : #((apUniformHypergraph k N).edges.filter (x ∈ ·)) = #S := by
    symm
    refine Finset.card_bij (fun p hp ↦
        have hp' := Finset.mem_sigma.mp hp
        have hi := Finset.mem_Icc.mp hp'.1
        have hd := Finset.mem_filter.mp hp'.2
        apEdge k N (x.1 - (p.1 - 1) * p.2) p.2 (by
          have : (k - 1) * p.2 = (p.1 - 1) * p.2 + (k - p.1) * p.2 := by
            rw [← Nat.add_mul]; congr 1; omega
          omega)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun e he ↦ ?_)
    · have hp' := Finset.mem_sigma.mp hp
      have hi := Finset.mem_Icc.mp hp'.1
      have hd := Finset.mem_filter.mp hp'.2
      have hbd : x.1 - (p.1 - 1) * p.2 + (k - 1) * p.2 < N := by
        have : (k - 1) * p.2 = (p.1 - 1) * p.2 + (k - p.1) * p.2 := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      refine Finset.mem_filter.mpr ⟨(mem_apUniformHypergraph_edges_iff hk).mpr
        ⟨x.1 - (p.1 - 1) * p.2, p.2, (Finset.mem_Ico.mp hd.1).1, hbd,
          fun z ↦ mem_apEdge_iff _ z⟩, ?_⟩
      rw [mem_apEdge_iff]; exact ⟨p.1 - 1, by omega, by omega⟩
    · have hp₁' := Finset.mem_sigma.mp hp₁
      have hp₂' := Finset.mem_sigma.mp hp₂
      have hi₁ := Finset.mem_Icc.mp hp₁'.1
      have hi₂ := Finset.mem_Icc.mp hp₂'.1
      have hd₁ := Finset.mem_filter.mp hp₁'.2
      have hd₂ := Finset.mem_filter.mp hp₂'.2
      have hdn₁ := (Finset.mem_Ico.mp hd₁.1).1
      have hinj := apEdge_inj hk _ _ hEq
      have hd_eq : p₁.2 = p₂.2 := hinj.2
      have hsub : (p₁.1 - 1) * p₁.2 = (p₂.1 - 1) * p₁.2 := by
        have hsub1 : (p₁.1 - 1) * p₁.2 ≤ x.1 := hd₁.2.1
        have hsub2 : (p₂.1 - 1) * p₁.2 ≤ x.1 := hd_eq ▸ hd₂.2.1
        have heq1 : x.1 - (p₁.1 - 1) * p₁.2 = x.1 - (p₂.1 - 1) * p₁.2 := hd_eq ▸ hinj.1
        omega
      have hp1_eq : p₁.1 = p₂.1 := by
        have := Nat.eq_of_mul_eq_mul_right hdn₁ hsub; omega
      exact Sigma.ext hp1_eq (heq_of_eq hd_eq)
    · obtain ⟨he_edges, hx⟩ := Finset.mem_filter.mp he
      obtain ⟨a, d, hd, hbd, hmem⟩ := (mem_apUniformHypergraph_edges_iff hk).mp he_edges
      obtain ⟨j, hj, hjx⟩ := (hmem x).mp hx
      have hd_lt : d < N := by
        have : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
        omega
      have hmem_S : (⟨j + 1, d⟩ : Σ _ : ℕ, ℕ) ∈ S := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd, hd_lt⟩, ?_, ?_⟩⟩
        · dsimp; omega
        · dsimp
          have : (k - (j + 1)) * d + j * d = (k - 1) * d := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
      refine ⟨⟨j + 1, d⟩, hmem_S, Finset.ext fun z ↦ ?_⟩
      rw [mem_apEdge_iff, hmem z]
      have ha_eq : x.1 - j * d = a := by omega
      dsimp; simp_rw [ha_eq]
  rw [hbij, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [card_filter_Ico_ap hk hi x]

/-- Pointwise approximation $d_{\mathcal{H}^k}(x) = N \, F_k(x / N) + O_k(1)$ for $2 \le k$. -/
theorem degree_apHypergraph_approx {k : ℕ} (hk : 2 ≤ k) (N : ℕ) (x : Fin N) :
    |(apHypergraph k N).degree x - (N : ℝ) * apDegreeProfile k ((x.1 : ℝ) / N)| ≤ 2 * k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr x.pos
  rw [degree_apHypergraph_eq_sum hk x, apDegreeProfile, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.Icc 1 k, |(_ : ℝ)|
      ≤ ∑ _i ∈ Finset.Icc 1 k, (2 : ℝ) := Finset.sum_le_sum fun i hi ↦ ?_
    _ = 2 * k := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring
  rw [Finset.mem_Icc] at hi
  have hxN : x.1 < N := x.isLt
  have hN_sub_cast : ((N - 1 - x.1 : ℕ) : ℝ) = (N : ℝ) - 1 - x.1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  by_cases hi1 : i = 1
  · subst hi1
    have hmul : (N : ℝ) * apProfileTerm k 1 ((x.1 : ℝ) / N) =
        ((N : ℝ) - x.1) / ((k : ℝ) - 1) := by
      simp [apProfileTerm]; field_simp [hN_pos.ne']
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hmul]
    have h1 := nat_div_abs_sub_le_one (N - 1 - x.1) (k - 1) (by omega)
    rw [hN_sub_cast, Nat.cast_sub (by omega), Nat.cast_one] at h1
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : |((N : ℝ) - 1 - x.1) / ((k : ℝ) - 1) - ((N : ℝ) - x.1) / ((k : ℝ) - 1)| ≤ 1 := by
      rw [← sub_div, show (N : ℝ) - 1 - x.1 - ((N : ℝ) - x.1) = -1 by ring, abs_div,
        abs_neg, abs_one, abs_of_pos (by linarith)]
      exact div_le_one_of_le₀ hk1_ge (by linarith)
    exact (abs_sub_le _ _ _).trans (by linarith)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
    by_cases hik : i = k
    · rw [hik]
      have hk1' : k ≠ 1 := by omega
      have hmul : (N : ℝ) * apProfileTerm k k ((x.1 : ℝ) / N) = (x.1 : ℝ) / ((k : ℝ) - 1) := by
        simp [apProfileTerm, hk1']; field_simp [hN_pos.ne']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hmul]
      have h1 := nat_div_abs_sub_le_one x.1 (k - 1) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h1; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]
      have hmul : (N : ℝ) * apProfileTerm k i ((x.1 : ℝ) / N) =
          min ((x.1 : ℝ) / ((i : ℝ) - 1)) (((N : ℝ) - x.1) / ((k : ℝ) - i)) := by
        simp only [apProfileTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hi1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hik, mul_min_of_nonneg _ _ hN_pos.le]
        congr 1
        · field_simp [hN_pos.ne']
        · field_simp [hN_pos.ne']
      rw [hmul, Nat.cast_min]
      have hA : |((x.1 / (i - 1) : ℕ) : ℝ) - (x.1 : ℝ) / ((i : ℝ) - 1)| ≤ 1 := by
        have := nat_div_abs_sub_le_one x.1 (i - 1) (by omega)
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have hB1 := nat_div_abs_sub_le_one (N - 1 - x.1) (k - i) (by omega)
      rw [hN_sub_cast, Nat.cast_sub (by omega)] at hB1
      have hki_ge : (1 : ℝ) ≤ (k : ℝ) - i := by
        have : (i : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : i + 1 ≤ k)
        linarith
      have hB2 : |((N : ℝ) - 1 - x.1) / ((k : ℝ) - i) - ((N : ℝ) - x.1) / ((k : ℝ) - i)| ≤ 1 := by
        rw [← sub_div, show (N : ℝ) - 1 - x.1 - ((N : ℝ) - x.1) = -1 by ring, abs_div,
          abs_neg, abs_one, abs_of_pos (by linarith)]
        exact div_le_one_of_le₀ hki_ge (by linarith)
      have hB : |(((N - 1 - x.1) / (k - i) : ℕ) : ℝ) - ((N : ℝ) - x.1) / ((k : ℝ) - i)| ≤ 2 :=
        (abs_sub_le _ _ _).trans (by linarith)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by linarith) hB)

private lemma riemann_sum_tendsto {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ x : Fin N, g ((x.1 : ℝ) / N))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1N_lt : 1 / (N : ℝ) < δ :=
    (one_div_lt hN_pos hδ_pos).mpr (hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hN))
  have hsum_int : ∀ m ≤ N,
      ∑ i ∈ Finset.range m, ∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), g u =
        ∫ u in (0 : ℝ)..((m : ℝ) / N), g u := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm),
        intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hI : ∫ u in (0 : ℝ)..1, g u =
      ∑ i ∈ Finset.range N, ∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), g u := by
    rw [hsum_int N le_rfl, div_self hN_pos.ne']
  have hS : (1 / (N : ℝ)) * ∑ x : Fin N, g ((x.1 : ℝ) / N) =
      ∑ i ∈ Finset.range N, ∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), g ((i : ℝ) / N) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ g ((i : ℝ) / N)) N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hN_pos.ne']; ring
  rw [Real.dist_eq, hS, hI, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range N,
      |(∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), g ((i : ℝ) / N)) -
          ∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), g u| ≤ (ε / 2) / N := fun i hi ↦ by
    have hiN : i < N := Finset.mem_range.mp hi
    have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by gcongr; exact_mod_cast Nat.le_succ i
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have hmono : ∫ u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), |g ((i : ℝ) / N) - g u| ≤
        ∫ _u in ((i : ℝ) / N)..(((i + 1 : ℕ) : ℝ) / N), (ε / 2) := by
      refine intervalIntegral.integral_mono_on hle
        ((continuous_const.sub hg).abs.intervalIntegrable _ _) intervalIntegrable_const
        fun u hu ↦ ?_
      have hi_mem : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN.le) hN_pos.le⟩
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (by positivity) hu.1,
          le_trans hu.2 (div_le_one_of_le₀ (by exact_mod_cast hiN) hN_pos.le)⟩
      have hdist : dist ((i : ℝ) / N) u < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hstep : ((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N = 1 / N := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        linarith [hu.2]
      exact (hδ _ hi_mem _ hu_mem hdist).le
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hN_pos.ne']; ring
  calc |∑ i ∈ Finset.range N, _|
      ≤ ∑ i ∈ Finset.range N, _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, (ε / 2) / N := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_of_abs_sub_le_div {a b : ℕ → ℝ} {L : ℝ} (C : ℝ)
    (hb : Tendsto b atTop (𝓝 L)) (hbound : ∀ᶠ N in atTop, |a N - b N| ≤ C / N) :
    Tendsto a atTop (𝓝 L) := by
  have hC : Tendsto (fun N : ℕ ↦ C / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hb.sub hC) (by simpa using hb.add hC)
    (hbound.mono fun N hN ↦ by linarith [(abs_le.mp hN).1])
    (hbound.mono fun N hN ↦ by linarith [(abs_le.mp hN).2])

/-- First part of `lem:var_ap`: $\bar{d}(\mathcal{H}^k) / N \to k / (2(k - 1))$ for $2 \le k$. -/
theorem avgDegree_apHypergraph_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ (apHypergraph k N).avgDegree / N) atTop
      (𝓝 ((k : ℝ) / (2 * ((k : ℝ) - 1)))) := by
  have hlim : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ x : Fin N,
      apDegreeProfile k ((x.1 : ℝ) / N)) atTop (𝓝 ((k : ℝ) / (2 * ((k : ℝ) - 1)))) := by
    rw [← integral_apDegreeProfile hk]
    exact riemann_sum_tendsto (continuous_apDegreeProfile k)
  refine tendsto_of_abs_sub_le_div (2 * k) hlim (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : (apHypergraph k N).avgDegree / N =
      (1 / (N : ℝ)) * ∑ x : Fin N, (apHypergraph k N).degree x / N := by
    rw [WeightedUniformHypergraph.avgDegree_def, Fintype.card_fin, ← Finset.sum_div]
    field_simp [hN_pos.ne']
  rw [heq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have hterm : ∀ x : Fin N, |(apHypergraph k N).degree x / N -
      apDegreeProfile k ((x.1 : ℝ) / N)| ≤ 2 * k / N := fun x ↦ by
    rw [show (apHypergraph k N).degree x / N - apDegreeProfile k ((x.1 : ℝ) / N) =
        ((apHypergraph k N).degree x - N * apDegreeProfile k ((x.1 : ℝ) / N)) / N by
          field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (degree_apHypergraph_approx hk N x) hN_pos.le
  calc (1 / (N : ℝ)) * |∑ x : Fin N, _|
      ≤ (1 / (N : ℝ)) * ∑ x : Fin N, |(apHypergraph k N).degree x / N -
          apDegreeProfile k ((x.1 : ℝ) / N)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _x : Fin N, (2 * k : ℝ) / N :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x) (by positivity)
    _ = 2 * k / N := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']

/-- Asymptotic edge count $e(\mathcal{H}^k) / N^2 \to 1 / (2(k - 1))$ for $2 \le k$. -/
theorem edgeWeightSum_apHypergraph_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ (apHypergraph k N).edgeWeightSum / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / (2 * ((k : ℝ) - 1)))) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlim : Tendsto (fun N : ℕ ↦ ((apHypergraph k N).avgDegree / N) / k) atTop
      (𝓝 (((k : ℝ) / (2 * ((k : ℝ) - 1))) / k)) :=
    (avgDegree_apHypergraph_tendsto hk).div_const k
  rw [show ((k : ℝ) / (2 * ((k : ℝ) - 1))) / k = 1 / (2 * ((k : ℝ) - 1)) by
    field_simp [hk_ne]] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [WeightedUniformHypergraph.avgDegree_eq_mul_edgeWeightSum_div, Fintype.card_fin]
  field_simp [hk_ne, hN_ne]

/-- Specialization to $k = 3$: $e(\mathcal{H}^3) / (N^2 / 4) \to 1$. -/
theorem edgeWeightSum_apHypergraph_three_tendsto :
    Tendsto (fun N : ℕ ↦ (apHypergraph 3 N).edgeWeightSum / ((N : ℝ) ^ 2 / 4)) atTop (𝓝 1) := by
  have h := (edgeWeightSum_apHypergraph_tendsto (by norm_num : 2 ≤ 3)).const_mul 4
  rw [show (4 : ℝ) * (1 / (2 * (((3 : ℕ) : ℝ) - 1))) = 1 by norm_num] at h
  exact h.congr fun N ↦ by ring

/-- Exact degree regularity for $k = 2$: $\sigma^2(\mathcal{H}^2) = 0$ for every $N$. -/
theorem degreeVariance_apHypergraph_two (N : ℕ) :
    (apHypergraph 2 N).degreeVariance = 0 := by
  rw [WeightedUniformHypergraph.degreeVariance_def, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hdeg : ∀ x : Fin N, (apHypergraph 2 N).degree x = (N : ℝ) - 1 := fun x ↦ by
      rw [degree_apHypergraph_eq_sum (by norm_num) x]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceSub, Nat.div_one]
      have hxN : x.1 < N := x.isLt
      rw [← Nat.cast_add, show N - 1 - x.1 + x.1 = N - 1 by omega, Nat.cast_sub hN, Nat.cast_one]
    have havg : (apHypergraph 2 N).avgDegree = (N : ℝ) - 1 := by
      rw [WeightedUniformHypergraph.avgDegree_def, Fintype.card_fin,
        Finset.sum_congr rfl fun x _ ↦ hdeg x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    simp_rw [hdeg, havg, sub_self, sq, zero_mul, Finset.sum_const_zero, zero_div]

private lemma apDegreeProfile_bounds {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ apDegreeProfile k u ∧ apDegreeProfile k u ≤ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  refine ⟨Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
  · rw [Finset.mem_Icc] at hi; unfold apProfileTerm; split_ifs with hi1 hik
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg hu0 (by linarith)
    · have hi' : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
      have hk' : (i : ℝ) < k := Nat.cast_lt.mpr (by omega)
      exact le_min (div_nonneg hu0 (by linarith)) (div_nonneg (by linarith) (by linarith))
  · calc apDegreeProfile k u
        ≤ ∑ _i ∈ Finset.Icc 1 k, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ ?_
      _ = k := by rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega]; simp
    rw [Finset.mem_Icc] at hi; unfold apProfileTerm; split_ifs with hi1 hik
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
    · have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (by omega : 2 ≤ i)
      exact (min_le_left _ _).trans (div_le_one_of_le₀ (by linarith) (by linarith))

/-- Second part of `lem:var_ap`: $\sigma^2(\mathcal{H}^k) / N^2 \to \theta_k$ for $2 \le k$. -/
theorem degreeVariance_apHypergraph_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ ↦ (apHypergraph k N).degreeVariance / (N : ℝ) ^ 2) atTop
      (𝓝 (thetaAP k)) := by
  have hm2 : Tendsto (fun N : ℕ ↦ (apHypergraph k N).degreeSecondMoment / (N : ℝ) ^ 2) atTop
      (𝓝 (gammaAP k / (4 * ((k : ℝ) - 1) ^ 2))) := by
    have hlim : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ x : Fin N,
        apDegreeProfile k ((x.1 : ℝ) / N) ^ 2) atTop
        (𝓝 (gammaAP k / (4 * ((k : ℝ) - 1) ^ 2))) := by
      rw [← integral_apDegreeProfile_sq hk]
      exact riemann_sum_tendsto ((continuous_apDegreeProfile k).pow 2)
    refine tendsto_of_abs_sub_le_div (8 * (k : ℝ) ^ 2) hlim
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have heq : (apHypergraph k N).degreeSecondMoment / (N : ℝ) ^ 2 =
        (1 / (N : ℝ)) * ∑ x : Fin N, ((apHypergraph k N).degree x / N) ^ 2 := by
      rw [WeightedUniformHypergraph.degreeSecondMoment_def, Fintype.card_fin, div_div,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; field_simp [hN_pos.ne']
    rw [heq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hterm : ∀ x : Fin N, |((apHypergraph k N).degree x / N) ^ 2 -
        apDegreeProfile k ((x.1 : ℝ) / N) ^ 2| ≤ 8 * (k : ℝ) ^ 2 / N := fun x ↦ by
      have hprof := apDegreeProfile_bounds hk (u := (x.1 : ℝ) / N) (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast x.isLt.le) hN_pos.le)
      have hdiff : |(apHypergraph k N).degree x / N - apDegreeProfile k ((x.1 : ℝ) / N)| ≤
          2 * k / N := by
        rw [show (apHypergraph k N).degree x / N - apDegreeProfile k ((x.1 : ℝ) / N) =
            ((apHypergraph k N).degree x - N * apDegreeProfile k ((x.1 : ℝ) / N)) / N by
              field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
        exact div_le_div_of_nonneg_right (degree_apHypergraph_approx hk N x) hN_pos.le
      have hdeg_le : (apHypergraph k N).degree x / N ≤ 3 * k := by
        have h1 := (abs_le.mp hdiff).2
        have h2 : (2 * k : ℝ) / N ≤ 2 * k := div_le_self (by positivity) (by exact_mod_cast hN)
        linarith [hprof.2]
      have hsum_le : |(apHypergraph k N).degree x / N + apDegreeProfile k ((x.1 : ℝ) / N)| ≤
          4 * k := by
        rw [abs_of_nonneg (add_nonneg (div_nonneg ((apHypergraph k N).degree_nonneg x) hN_pos.le)
          hprof.1)]
        linarith [hprof.2]
      rw [show ((apHypergraph k N).degree x / N) ^ 2 - apDegreeProfile k ((x.1 : ℝ) / N) ^ 2 =
          ((apHypergraph k N).degree x / N - apDegreeProfile k ((x.1 : ℝ) / N)) *
            ((apHypergraph k N).degree x / N + apDegreeProfile k ((x.1 : ℝ) / N)) by ring,
        abs_mul]
      exact (mul_le_mul hdiff hsum_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc (1 / (N : ℝ)) * |∑ x : Fin N, _|
        ≤ (1 / (N : ℝ)) * ∑ x : Fin N, |_ - _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _x : Fin N, (8 * (k : ℝ) ^ 2 / N) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x) (by positivity)
      _ = 8 * (k : ℝ) ^ 2 / N := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hvar := hm2.sub ((avgDegree_apHypergraph_tendsto hk).pow 2)
  have hlim_eq : gammaAP k / (4 * ((k : ℝ) - 1) ^ 2) - ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ 2 =
      thetaAP k := by
    have hrel := gammaAP_eq_of_thetaAP hk
    have hpow : gammaAP k * (1 / (2 * ((k : ℝ) - 1))) ^ 2 =
        gammaAP k / (4 * ((k : ℝ) - 1) ^ 2) := by
      rw [div_pow, one_pow, mul_one_div]; congr 1; ring
    linarith
  rw [hlim_eq] at hvar
  exact hvar.congr fun N ↦ by
    rw [WeightedUniformHypergraph.degreeVariance_eq_sub_sq, sub_div, div_pow]

/-- Ratio version of variance asymptotics for $3 \le k$:
$\sigma^2(\mathcal{H}^k) / (\theta_k N^2) \to 1$. -/
theorem degreeVariance_apHypergraph_div_tendsto {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ ↦ (apHypergraph k N).degreeVariance / (thetaAP k * (N : ℝ) ^ 2))
      atTop (𝓝 1) := by
  have h := (degreeVariance_apHypergraph_tendsto (by omega : 2 ≤ k)).div_const (thetaAP k)
  rw [div_self (thetaAP_pos hk).ne'] at h
  exact h.congr fun N ↦ by ring

/-- Binomial-model variance-to-edge-squared asymptotic from Section 9.1 (`irreg.tex:1380`):
$\frac{\bar{d}(\mathcal{H}^k)^2 + \sigma^2(\mathcal{H}^k)}{e(\mathcal{H}^k)^2} N^2 \to
\gamma_k$ for $2 \le k$. -/
theorem avgDegree_sq_add_variance_div_edgeWeightSum_sq_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun N : ℕ ↦
        (((apHypergraph k N).avgDegree ^ 2 + (apHypergraph k N).degreeVariance) /
          (apHypergraph k N).edgeWeightSum ^ 2) * (N : ℝ) ^ 2)
      atTop (𝓝 (gammaAP k)) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                                   linarith
  have hden_ne : (1 / (2 * ((k : ℝ) - 1))) ^ 2 ≠ 0 := by positivity
  have hquot := (((avgDegree_apHypergraph_tendsto hk).pow 2).add
    (degreeVariance_apHypergraph_tendsto hk)).div
    ((edgeWeightSum_apHypergraph_tendsto hk).pow 2) hden_ne
  rw [show (((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ 2 + thetaAP k) / (1 / (2 * ((k : ℝ) - 1))) ^ 2 =
      gammaAP k by rw [gammaAP_eq_of_thetaAP hk, mul_div_cancel_right₀ _ hden_ne]] at hquot
  refine hquot.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]; field_simp [hN_ne]

end DegreeAsymptotics

end Papers.arxiv_2012_09280
