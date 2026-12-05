module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Data.Matrix.TotalSupport
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Symmetric Markov Chain Supported on Disjoint Tuples (Lemma 10)

This module formalizes Section 3.2 (Lemma 10) of *d-To-1 Hardness of Coloring 3-Colorable Graphs
with O(1) Colors* (LIPIcs ICALP 2020, doi:10.4230/LIPIcs.ICALP.2020.62): for all natural numbers
`d ≥ 2` and `q ≥ 2 * d`, there exists a symmetric Markov chain `T` on `[q]^d` whose spectral
radius `r(T)` is strictly less than `1` and whose positive transitions connect only tuples with
disjoint supports. We also provide the `(d, q) = (1, 3)` companion chain.

## Main definitions

* `Papers.lipics_icalp_2020_62.markovSpectralRadius`: second-largest eigenvalue in absolute
  value of a symmetric Markov chain (supremum of `|μ|` over eigenvalues `μ` on `1⊥`).
* `Papers.lipics_icalp_2020_62.tupleSupport`: support finset of a tuple `x : Fin d → Fin q`.
* `Papers.lipics_icalp_2020_62.SameOrderType`: order-type equivalence relation on `Fin d → Fin q`.
* `Papers.lipics_icalp_2020_62.disjointTupleGraph`: the connected, non-bipartite,
  total-support graph on `Fin d → Fin q` whose edges connect disjoint tuples.

## Main results

* `Papers.lipics_icalp_2020_62.markovSpectralRadius_lt_one_of_connected_not_bipartite`:
  a symmetric doubly stochastic matrix whose positive-entry graph is connected and non-bipartite
  has spectral radius strictly less than `1`.
* `Papers.lipics_icalp_2020_62.exists_disjoint_symmetric_markovChain`: **Lemma 10** — existence
  of a symmetric Markov chain on `Fin d → Fin q` for `2 ≤ d` and `2 * d ≤ q` with `r(T) < 1` and
  transitions supported strictly on disjoint tuples.
* `Papers.lipics_icalp_2020_62.exists_disjoint_symmetric_markovChain_one`: the `(d, q) = (1, 3)`
  companion chain.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.lipics_icalp_2020_62

/-! ### Spectral radius of symmetric Markov chains -/

/-- The spectral radius `r(T)` of a symmetric Markov chain `T` on a finite state space `Ω`,
defined as the supremum of `|μ|` over all real eigenvalues `μ` admitting a nonzero eigenvector
orthogonal to the all-ones vector. -/
noncomputable def markovSpectralRadius {Ω : Type*} [Fintype Ω] (T : Matrix Ω Ω ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (μ : ℝ) (v : Ω → ℝ), v ≠ 0 ∧ (∑ x, v x = 0) ∧
    T *ᵥ v = μ • v ∧ r = |μ|}

/-- Every eigenvalue of `T` on `1⊥` is bounded in absolute value by `markovSpectralRadius T`. -/
theorem abs_le_markovSpectralRadius {Ω : Type*} [Fintype Ω]
    {T : Matrix Ω Ω ℝ} {μ : ℝ} {v : Ω → ℝ}
    (hv : v ≠ 0) (hsum : ∑ x, v x = 0) (heig : T *ᵥ v = μ • v) :
    |μ| ≤ markovSpectralRadius T := by
  let S : Set ℝ := {r : ℝ | ∃ (μ : ℝ) (v : Ω → ℝ), v ≠ 0 ∧ (∑ x, v x = 0) ∧
    T *ᵥ v = μ • v ∧ r = |μ|}
  have hbdd : BddAbove S := by
    refine ⟨∑ i, ∑ j, |T i j|, ?_⟩
    rintro r ⟨lam, w, hw, -, hTw, rfl⟩
    have hex : ∃ x, w x ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hne : (Finset.univ : Finset Ω).Nonempty := ⟨x₀, mem_univ _⟩
    obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun y => |w y|) hne
    have hpos : 0 < |w x| := (abs_pos.mpr hx₀).trans_le (hx x₀ (mem_univ _))
    have hmul : |lam| * |w x| ≤ (∑ i, ∑ j, |T i j|) * |w x| := by
      calc |lam| * |w x| = |lam * w x| := (abs_mul _ _).symm
        _ = |(T *ᵥ w) x| := by rw [hTw, Pi.smul_apply, smul_eq_mul]
        _ = |∑ j, T x j * w j| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j, |T x j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |T x j| * |w j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j, |T x j| * |w x| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j (mem_univ _)) (abs_nonneg _)
        _ = (∑ j, |T x j|) * |w x| := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i, ∑ j, |T i j|) * |w x| :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ∑ j, |T i j|)
              (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (mem_univ x))
            (abs_nonneg _)
    exact le_of_mul_le_mul_right hmul hpos
  exact le_csSup hbdd ⟨μ, v, hv, hsum, heig, rfl⟩

/-- `markovSpectralRadius T` is always nonnegative. -/
theorem markovSpectralRadius_nonneg {Ω : Type*} [Fintype Ω]
    (T : Matrix Ω Ω ℝ) : 0 ≤ markovSpectralRadius T := by
  by_cases hne : ({r : ℝ | ∃ (μ : ℝ) (v : Ω → ℝ), v ≠ 0 ∧ (∑ x, v x = 0) ∧
      T *ᵥ v = μ • v ∧ r = |μ|}).Nonempty
  · exact Real.sSup_nonneg (by rintro r ⟨_, _, _, _, _, rfl⟩; exact abs_nonneg _)
  · rw [markovSpectralRadius, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For a real symmetric matrix `T`, the set of eigenvalue magnitudes on `1⊥` is finite. -/
private theorem finite_eigenvalue_mags {Ω : Type*} [Fintype Ω]
    {T : Matrix Ω Ω ℝ} (hT : Tᵀ = T) :
    ({r : ℝ | ∃ (μ : ℝ) (v : Ω → ℝ), v ≠ 0 ∧ (∑ x, v x = 0) ∧
      T *ᵥ v = μ • v ∧ r = |μ|}).Finite := by
  classical
  have hH : T.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hT]
  refine (Set.finite_range fun i : Ω => |hH.eigenvalues i|).subset ?_
  rintro r ⟨μ, v, hv, -, heig, rfl⟩
  have hspec : ∃ i : Ω, hH.eigenvalues i = μ := by
    by_contra hall
    push Not at hall
    have hcoeff : ∀ i : Ω,
        inner ℝ ((hH.eigenvectorBasis i : EuclideanSpace ℝ Ω)) (WithLp.toLp 2 v) = 0 := by
      intro i
      have h1 : inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 (T *ᵥ v)) =
          μ * inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 v) := by
        rw [heig, WithLp.toLp_smul, inner_smul_right]
      have h2 : inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 (T *ᵥ v)) =
          hH.eigenvalues i * inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 v) := by
        have hsym : inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 (T *ᵥ v)) =
            inner ℝ (WithLp.toLp 2 (T *ᵥ (hH.eigenvectorBasis i : Ω → ℝ))) (WithLp.toLp 2 v) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          change (T *ᵥ v) ⬝ᵥ (hH.eigenvectorBasis i : Ω → ℝ) =
            v ⬝ᵥ (T *ᵥ (hH.eigenvectorBasis i : Ω → ℝ))
          calc (T *ᵥ v) ⬝ᵥ (hH.eigenvectorBasis i : Ω → ℝ)
              = (hH.eigenvectorBasis i : Ω → ℝ) ⬝ᵥ (T *ᵥ v) := dotProduct_comm _ _
            _ = ((hH.eigenvectorBasis i : Ω → ℝ) ᵥ* T) ⬝ᵥ v := Matrix.dotProduct_mulVec _ T v
            _ = (Tᵀ *ᵥ (hH.eigenvectorBasis i : Ω → ℝ)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
            _ = (T *ᵥ (hH.eigenvectorBasis i : Ω → ℝ)) ⬝ᵥ v := by rw [hT]
            _ = v ⬝ᵥ (T *ᵥ (hH.eigenvectorBasis i : Ω → ℝ)) := dotProduct_comm _ _
        rw [hsym, hH.mulVec_eigenvectorBasis i, WithLp.toLp_smul, inner_smul_left]
        simp
      have hdiff : (hH.eigenvalues i - μ) *
          inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 v) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hall i))
    have hv0 : WithLp.toLp 2 v = 0 := by
      rw [← hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 v)]
      simp [hcoeff]
    exact hv (by simpa using congrArg WithLp.ofLp hv0)
  obtain ⟨i, hi⟩ := hspec
  exact ⟨i, congrArg abs hi⟩

/-- For a symmetric doubly stochastic matrix `T` whose positive-entry graph `G` is connected and
non-bipartite, the spectral radius satisfies `r(T) < 1`. -/
theorem markovSpectralRadius_lt_one_of_connected_not_bipartite
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : Matrix Ω Ω ℝ}
    (hT_symm : Tᵀ = T) (hT_ds : T ∈ doublyStochastic ℝ Ω)
    {G : SimpleGraph Ω} (hsupp : ∀ x y, G.Adj x y ↔ 0 < T x y)
    (hconn : G.Connected) (hnotbip : ∀ f : Ω → Bool, ∃ u v, G.Adj u v ∧ f u = f v) :
    markovSpectralRadius T < 1 := by
  have : Nonempty Ω := hconn.nonempty
  have hT_nonneg : ∀ x y, 0 ≤ T x y := (mem_doublyStochastic.mp hT_ds).1
  have hT_row : ∀ x, ∑ y, T x y = 1 := fun x =>
    by simpa [Matrix.mulVec, dotProduct] using congrFun (mem_doublyStochastic.mp hT_ds).2.1 x
  let S : Set ℝ := {r : ℝ | ∃ (μ : ℝ) (v : Ω → ℝ), v ≠ 0 ∧ (∑ x, v x = 0) ∧
    T *ᵥ v = μ • v ∧ r = |μ|}
  change sSup S < 1
  by_cases hne : S.Nonempty
  · have hfin : S.Finite := finite_eigenvalue_mags hT_symm
    have hfin_ne : hfin.toFinset.Nonempty := by
      obtain ⟨r₀, hr₀⟩ := hne
      exact ⟨r₀, hfin.mem_toFinset.mpr hr₀⟩
    obtain ⟨r, hr_mem, hrmax⟩ := Finset.exists_max_image hfin.toFinset id hfin_ne
    have hr : r ∈ S := hfin.mem_toFinset.mp hr_mem
    have hsup_eq : sSup S = r :=
      le_antisymm (csSup_le hne fun s hs => hrmax s (hfin.mem_toFinset.mpr hs))
        (le_csSup hfin.bddAbove hr)
    rw [hsup_eq]
    rcases hr with ⟨μ, v, hv, hsum, heig, rfl⟩
    -- Step 1: `|μ| ≤ 1`.
    have hex : ∃ x, v x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ (fun y => |v y|) ⟨x₀, mem_univ _⟩
    have hMpos : 0 < |v xm| := (abs_pos.mpr hx₀).trans_le (hxm x₀ (mem_univ _))
    have hle1 : |μ| ≤ 1 := by
      have hmul : |μ| * |v xm| ≤ 1 * |v xm| := by
        calc |μ| * |v xm| = |μ * v xm| := (abs_mul _ _).symm
          _ = |(T *ᵥ v) xm| := by rw [heig, Pi.smul_apply, smul_eq_mul]
          _ = |∑ y, T xm y * v y| := by simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ y, |T xm y * v y| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y, T xm y * |v y| := Finset.sum_congr rfl fun y _ => by
            rw [abs_mul, abs_of_nonneg (hT_nonneg xm y)]
          _ ≤ ∑ y, T xm y * |v xm| := Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hxm y (mem_univ _)) (hT_nonneg xm y)
          _ = (∑ y, T xm y) * |v xm| := (Finset.sum_mul _ _ _).symm
          _ = 1 * |v xm| := by rw [hT_row xm]
      exact le_of_mul_le_mul_right hmul hMpos
    -- Step 2: `|μ| ≠ 1`.
    refine lt_of_le_of_ne hle1 fun habs => ?_
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · -- Case `μ = 1`: `v` is constant on the connected graph `G`, contradicting `∑ v = 0`.
      obtain ⟨x₁, -, hx₁⟩ := Finset.exists_max_image Finset.univ v ⟨x₀, mem_univ _⟩
      have hstep : ∀ u w, G.Adj u w → v u = v x₁ → v w = v x₁ := by
        intro u w huw hu
        have hzero : ∑ y, T u y * (v x₁ - v y) = 0 := by
          have h1 : ∑ y, T u y * v y = v x₁ := by
            have := congrFun heig u
            simpa [Matrix.mulVec, dotProduct, hu] using this
          calc ∑ y, T u y * (v x₁ - v y)
              = (∑ y, T u y) * v x₁ - ∑ y, T u y * v y := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = 1 * v x₁ - v x₁ := by rw [hT_row u, h1]
            _ = 0 := by ring
        have hterm : T u w * (v x₁ - v w) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
            mul_nonneg (hT_nonneg u y) (sub_nonneg.mpr (hx₁ y (mem_univ _)))).mp hzero w
            (mem_univ w)
        have hTuw : 0 < T u w := (hsupp u w).mp huw
        linarith [(mul_eq_zero.mp hterm).resolve_left hTuw.ne']
      have hwalk_const : ∀ {a b : Ω} (p : G.Walk a b), v a = v x₁ → v b = v x₁ := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b c hab p ih =>
          intro ha
          exact ih (hstep a b hab ha)
      have hconst : ∀ y, v y = v x₁ := by
        intro y
        obtain ⟨p⟩ := hconn x₁ y
        exact hwalk_const p rfl
      have hvx₁ : v x₁ = 0 := by
        have h1 : (Fintype.card Ω : ℝ) * v x₁ = 0 := by
          simpa [hconst, Finset.sum_const, nsmul_eq_mul] using hsum
        exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact hv (funext fun y => (hconst y).trans hvx₁)
    · -- Case `μ = -1`: `v` induces a 2-coloring of `G`, contradicting non-bipartiteness.
      let M := |v xm|
      have hstep_pos : ∀ u w, G.Adj u w → v u = M → v w = -M := by
        intro u w huw hu
        have hzero : ∑ y, T u y * (v y + M) = 0 := by
          have h1 : ∑ y, T u y * v y = -M := by
            have := congrFun heig u
            simpa [Matrix.mulVec, dotProduct, hu] using this
          calc ∑ y, T u y * (v y + M)
              = (∑ y, T u y * v y) + (∑ y, T u y) * M := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            _ = -M + 1 * M := by rw [h1, hT_row u]
            _ = 0 := by ring
        have hterm : T u w * (v w + M) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
            have hy : -M ≤ v y := neg_le_of_abs_le (hxm y (mem_univ _))
            exact mul_nonneg (hT_nonneg u y) (by linarith)).mp hzero w (mem_univ w)
        have hTuw : 0 < T u w := (hsupp u w).mp huw
        linarith [(mul_eq_zero.mp hterm).resolve_left hTuw.ne']
      have hstep_neg : ∀ u w, G.Adj u w → v u = -M → v w = M := by
        intro u w huw hu
        have hzero : ∑ y, T u y * (M - v y) = 0 := by
          have h1 : ∑ y, T u y * v y = M := by
            have := congrFun heig u
            simpa [Matrix.mulVec, dotProduct, hu] using this
          calc ∑ y, T u y * (M - v y)
              = (∑ y, T u y) * M - ∑ y, T u y * v y := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = 1 * M - M := by rw [h1, hT_row u]
            _ = 0 := by ring
        have hterm : T u w * (M - v w) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
            have hy : v y ≤ M := le_of_abs_le (hxm y (mem_univ _))
            exact mul_nonneg (hT_nonneg u y) (by linarith)).mp hzero w (mem_univ w)
        have hTuw : 0 < T u w := (hsupp u w).mp huw
        linarith [(mul_eq_zero.mp hterm).resolve_left hTuw.ne']
      have hwalk : ∀ {a b : Ω} (p : G.Walk a b),
          (v a = M ∨ v a = -M) → v b = M ∨ v b = -M := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b c hab p ih =>
          rintro (ha | ha)
          · exact ih (Or.inr (hstep_pos a b hab ha))
          · exact ih (Or.inl (hstep_neg a b hab ha))
      have hall_pm : ∀ y, v y = M ∨ v y = -M := by
        intro y
        obtain ⟨p⟩ := hconn xm y
        exact hwalk p (eq_or_eq_neg_of_abs_eq rfl)
      obtain ⟨u, w, huw, hcol⟩ := hnotbip (fun y => decide (v y = M))
      rcases hall_pm u with hu | hu
      · have hw : v w = -M := hstep_pos u w huw hu
        have hne' : v w ≠ M := by linarith
        simp [hu, hne'] at hcol
      · have hw : v w = M := hstep_neg u w huw hu
        have hne' : v u ≠ M := by linarith
        simp [hw, hne'] at hcol
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-! ### Order-type graph on `[q]^d` -/

/-- Support of a `d`-tuple over `Fin q`. -/
def tupleSupport {d q : ℕ} (x : Fin d → Fin q) : Finset (Fin q) :=
  Finset.univ.image x

theorem mem_tupleSupport {d q : ℕ} {x : Fin d → Fin q} {a : Fin q} :
    a ∈ tupleSupport x ↔ ∃ i : Fin d, x i = a := by
  simp [tupleSupport]

/-- Two `d`-tuples over `Fin q` have the same order type if they induce the same strict ordering
on coordinates. -/
def SameOrderType {d q : ℕ} (x y : Fin d → Fin q) : Prop :=
  ∀ i j : Fin d, x i < x j ↔ y i < y j

instance instDecidableRelSameOrderType {d q : ℕ} :
    DecidableRel (SameOrderType (d := d) (q := q)) :=
  fun x y => inferInstanceAs (Decidable (∀ i j : Fin d, x i < x j ↔ y i < y j))

/-- `SameOrderType` is an equivalence relation. -/
theorem equivalence_sameOrderType (d q : ℕ) :
    Equivalence (SameOrderType (d := d) (q := q)) where
  refl _ _ _ := Iff.rfl
  symm h i j := (h i j).symm
  trans h1 h2 i j := (h1 i j).trans (h2 i j)

/-- Tuples of the same order type have identical equality patterns. -/
theorem SameOrderType.eq_iff {d q : ℕ} {x y : Fin d → Fin q}
    (h : SameOrderType x y) (i j : Fin d) : x i = x j ↔ y i = y j := by
  constructor <;> intro hij
  · exact le_antisymm (not_lt.mp fun hlt => lt_irrefl _ (hij ▸ (h j i).mpr hlt))
      (not_lt.mp fun hlt => lt_irrefl _ (hij ▸ (h i j).mpr hlt))
  · exact le_antisymm (not_lt.mp fun hlt => lt_irrefl _ (hij ▸ (h j i).mp hlt))
      (not_lt.mp fun hlt => lt_irrefl _ (hij ▸ (h i j).mp hlt))

/-- Tuples of the same order type have the same support cardinality. -/
theorem SameOrderType.card_tupleSupport_eq {d q : ℕ} {x y : Fin d → Fin q}
    (h : SameOrderType x y) : (tupleSupport x).card = (tupleSupport y).card := by
  classical
  have hbij : ∃ f : (tupleSupport x) ≃ (tupleSupport y),
      ∀ i : Fin d, (f ⟨x i, mem_image_of_mem x (mem_univ i)⟩ : Fin q) = y i := by
    let fwd : tupleSupport x → tupleSupport y := fun a =>
      let i := (Finset.mem_image.mp a.2).choose
      ⟨y i, mem_image_of_mem y (mem_univ i)⟩
    let bwd : tupleSupport y → tupleSupport x := fun b =>
      let i := (Finset.mem_image.mp b.2).choose
      ⟨x i, mem_image_of_mem x (mem_univ i)⟩
    have hfwd : ∀ i : Fin d, (fwd ⟨x i, mem_image_of_mem x (mem_univ i)⟩ : Fin q) = y i := by
      intro i
      dsimp only [fwd]
      have hspec := (Finset.mem_image.mp (mem_image_of_mem x (mem_univ i))).choose_spec.2
      exact (h.eq_iff _ i).mp hspec
    have hbwd : ∀ i : Fin d, (bwd ⟨y i, mem_image_of_mem y (mem_univ i)⟩ : Fin q) = x i := by
      intro i
      dsimp only [bwd]
      have hspec := (Finset.mem_image.mp (mem_image_of_mem y (mem_univ i))).choose_spec.2
      exact (h.eq_iff _ i).mpr hspec
    refine ⟨⟨fwd, bwd, ?_, ?_⟩, hfwd⟩
    · intro ⟨a, ha⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      ext
      have : fwd ⟨x i, ha⟩ = ⟨y i, mem_image_of_mem y (mem_univ i)⟩ := Subtype.ext (hfwd i)
      rw [this, hbwd i]
    · intro ⟨b, hb⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
      ext
      have : bwd ⟨y i, hb⟩ = ⟨x i, mem_image_of_mem x (mem_univ i)⟩ := Subtype.ext (hbwd i)
      rw [this, hfwd i]
  obtain ⟨f, -⟩ := hbij
  simpa using Fintype.card_congr f

/-- Two tuples of the same order type with the same support are equal. -/
theorem SameOrderType.eq_of_tupleSupport_eq {d q : ℕ} {x y : Fin d → Fin q}
    (h : SameOrderType x y) (hsupp : tupleSupport x = tupleSupport y) : x = y := by
  funext i
  have hlt_eq : ((tupleSupport x).filter (· < x i)).card =
      ((tupleSupport y).filter (· < y i)).card := by
    have h1 : (tupleSupport x).filter (· < x i) =
        (Finset.univ.filter fun j : Fin d => x j < x i).image x := by
      ext a
      simp only [Finset.mem_filter, tupleSupport, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, hlt, rfl⟩
      · rintro ⟨j, hlt, rfl⟩; exact ⟨⟨j, rfl⟩, hlt⟩
    have h2 : (tupleSupport y).filter (· < y i) =
        (Finset.univ.filter fun j : Fin d => y j < y i).image y := by
      ext a
      simp only [Finset.mem_filter, tupleSupport, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, hlt, rfl⟩
      · rintro ⟨j, hlt, rfl⟩; exact ⟨⟨j, rfl⟩, hlt⟩
    rw [h1, h2]
    let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => x j < x i
    have hS : (Finset.univ.filter fun j : Fin d => y j < y i) = S := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h j i]
    rw [hS]
    refine Finset.card_bij (fun a ha => y (Finset.mem_image.mp ha).choose) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_image_of_mem y (Finset.mem_image.mp ha).choose_spec.1
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1' := (Finset.mem_image.mp ha₁).choose_spec.2
      have h2' := (Finset.mem_image.mp ha₂).choose_spec.2
      rw [← h1', ← h2']
      exact (h.eq_iff _ _).mpr heq
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨x j, Finset.mem_image_of_mem x hj, ?_⟩
      exact (h.eq_iff _ j).mp (Finset.mem_image.mp (Finset.mem_image_of_mem x hj)).choose_spec.2
  rw [hsupp] at hlt_eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hss : (tupleSupport y).filter (· < x i) ⊂ (tupleSupport y).filter (· < y i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x i, Finset.mem_filter.mpr ⟨hsupp ▸ mem_image_of_mem x (mem_univ i), hlt⟩, ?_⟩
        simp
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.trans hlt⟩
    exact (Finset.card_lt_card hss).ne hlt_eq
  · have hss : (tupleSupport y).filter (· < y i) ⊂ (tupleSupport y).filter (· < x i) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨y i, Finset.mem_filter.mpr ⟨mem_image_of_mem y (mem_univ i), hgt⟩, ?_⟩
        simp
      · intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.trans hgt⟩
    exact (Finset.card_lt_card hss).ne hlt_eq.symm

/-- Given a tuple `x` and a finset `A ⊆ Fin q` of the same cardinality as `tupleSupport x`,
there exists a tuple `y` of the same order type as `x` with support `A`. -/
theorem exists_sameOrderType_tupleSupport_eq {d q : ℕ} (x : Fin d → Fin q)
    (A : Finset (Fin q)) (hA : A.card = (tupleSupport x).card) :
    ∃ y : Fin d → Fin q, SameOrderType x y ∧ tupleSupport y = A := by
  let k := (tupleSupport x).card
  let eX : Fin k ≃o tupleSupport x := (tupleSupport x).orderIsoOfFin rfl
  let eA : Fin k ≃o A := A.orderIsoOfFin hA
  have hmem (i : Fin d) : x i ∈ tupleSupport x := mem_image_of_mem x (mem_univ i)
  let y : Fin d → Fin q := fun i => (eA (eX.symm ⟨x i, hmem i⟩)).1
  refine ⟨y, ?_, ?_⟩
  · intro i j
    have hlt : eA (eX.symm ⟨x i, hmem i⟩) < eA (eX.symm ⟨x j, hmem j⟩) ↔ x i < x j := by
      rw [eA.lt_iff_lt, eX.symm.lt_iff_lt, Subtype.mk_lt_mk]
    exact hlt.symm
  · ext a
    simp only [tupleSupport, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eA _).2
    · intro ha
      let r : Fin k := eA.symm ⟨a, ha⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (eX r).2
      refine ⟨i, ?_⟩
      have h1 : (⟨x i, hmem i⟩ : tupleSupport x) = eX r := Subtype.ext hi
      simp only [y, h1, OrderIso.symm_apply_apply, r, OrderIso.apply_symm_apply]

/-- A tuple is constant if all coordinates take the same value. -/
def IsConstTuple {d q : ℕ} (x : Fin d → Fin q) : Prop :=
  ∃ c : Fin q, ∀ i : Fin d, x i = c

instance instDecidablePredIsConstTuple {d q : ℕ} :
    DecidablePred (IsConstTuple (d := d) (q := q)) :=
  fun x => inferInstanceAs (Decidable (∃ c : Fin q, ∀ i : Fin d, x i = c))

/-- The constant tuple with all entries equal to `c`. -/
def constTuple (d : ℕ) {q : ℕ} (c : Fin q) : Fin d → Fin q :=
  fun _ => c

/-- For `d > 0`, a tuple is constant iff its support has cardinality `1`. -/
theorem isConstTuple_iff_card_eq_one {d q : ℕ} (hd : 0 < d) (x : Fin d → Fin q) :
    IsConstTuple x ↔ (tupleSupport x).card = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    have hsup : tupleSupport x = {c} := by
      ext a
      simp only [tupleSupport, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hc i, fun ha => ⟨⟨0, hd⟩, (hc ⟨0, hd⟩).trans ha.symm⟩⟩
    rw [hsup, Finset.card_singleton]
  · intro hcard
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    refine ⟨c, fun i => ?_⟩
    have hi : x i ∈ ({c} : Finset (Fin q)) := hc ▸ mem_image_of_mem x (mem_univ i)
    exact Finset.mem_singleton.mp hi

/-- `SameOrderType` preserves `IsConstTuple`. -/
theorem SameOrderType.isConstTuple_iff {d q : ℕ} (hd : 0 < d) {x y : Fin d → Fin q}
    (h : SameOrderType x y) : IsConstTuple x ↔ IsConstTuple y := by
  rw [isConstTuple_iff_card_eq_one hd, isConstTuple_iff_card_eq_one hd, h.card_tupleSupport_eq]

/-- The graph on `Fin d → Fin q` from Lemma 10: two tuples are adjacent iff they have disjoint
supports and either have the same order type or at least one of them is constant. -/
def disjointTupleGraph (d q : ℕ) (hd : 0 < d) : SimpleGraph (Fin d → Fin q) where
  Adj x y := Disjoint (tupleSupport x) (tupleSupport y) ∧
    (SameOrderType x y ∨ IsConstTuple x ∨ IsConstTuple y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3
    · exact Or.inl ((equivalence_sameOrderType d q).symm h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩⟩
  loopless := ⟨fun x h => by
    have hx : x ⟨0, hd⟩ ∈ tupleSupport x := mem_image_of_mem x (mem_univ _)
    exact Finset.disjoint_left.mp h.1 hx hx⟩

instance instDecidableRelDisjointTupleGraph {d q : ℕ} (hd : 0 < d) :
    DecidableRel (disjointTupleGraph d q hd).Adj :=
  fun x y => inferInstanceAs (Decidable (Disjoint (tupleSupport x) (tupleSupport y) ∧
    (SameOrderType x y ∨ IsConstTuple x ∨ IsConstTuple y)))

/-- Every tuple has support of cardinality at most `d`. -/
theorem card_tupleSupport_le {d q : ℕ} (x : Fin d → Fin q) : (tupleSupport x).card ≤ d := by
  calc (tupleSupport x).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
    _ = d := by simp

/-- For `d ≥ 2` and `q ≥ 2 * d`, `disjointTupleGraph d q` is connected. -/
theorem disjointTupleGraph_connected {d q : ℕ} (hd : 2 ≤ d) (hq : 2 * d ≤ q) :
    (disjointTupleGraph d q (by omega)).Connected := by
  have hd0 : 0 < d := by omega
  have hq0 : 0 < q := by omega
  have : Nonempty (Fin d → Fin q) := ⟨constTuple d ⟨0, hq0⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hex_disj (z : Fin d → Fin q) : ∃ c : Fin q, c ∉ tupleSupport z := by
    by_contra hall
    push Not at hall
    have hcard : q ≤ (tupleSupport z).card := by
      have : Finset.univ ⊆ tupleSupport z := fun c _ => hall c
      simpa using Finset.card_le_card this
    have := card_tupleSupport_le z
    omega
  obtain ⟨cx, hcx⟩ := hex_disj x
  obtain ⟨cy, hcy⟩ := hex_disj y
  have hx_adj : (disjointTupleGraph d q hd0).Adj x (constTuple d cx) := by
    refine ⟨?_, Or.inr (Or.inr ⟨cx, fun _ => rfl⟩)⟩
    rw [Finset.disjoint_right]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact hcx
  have hy_adj : (disjointTupleGraph d q hd0).Adj (constTuple d cy) y := by
    refine ⟨?_, Or.inr (Or.inl ⟨cy, fun _ => rfl⟩)⟩
    rw [Finset.disjoint_left]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact hcy
  by_cases hc : cx = cy
  · subst hc
    exact hx_adj.reachable.trans hy_adj.reachable
  · have hcc : (disjointTupleGraph d q hd0).Adj (constTuple d cx) (constTuple d cy) := by
      refine ⟨?_, Or.inr (Or.inl ⟨cx, fun _ => rfl⟩)⟩
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨_, -, heq⟩ := Finset.mem_image.mp ha2
      exact hc heq.symm
    exact (hx_adj.reachable.trans hcc.reachable).trans hy_adj.reachable

/-- For `d ≥ 2` and `q ≥ 2 * d`, `disjointTupleGraph d q` is not bipartite. -/
theorem disjointTupleGraph_not_bipartite {d q : ℕ} (hd : 2 ≤ d) (hq : 2 * d ≤ q)
    (f : (Fin d → Fin q) → Bool) :
    ∃ u v, (disjointTupleGraph d q (by omega)).Adj u v ∧ f u = f v := by
  have hd0 : 0 < d := by omega
  let c0 : Fin q := ⟨0, by omega⟩
  let c1 : Fin q := ⟨1, by omega⟩
  let c2 : Fin q := ⟨2, by omega⟩
  have hadj (a b : Fin q) (hab : a ≠ b) :
      (disjointTupleGraph d q hd0).Adj (constTuple d a) (constTuple d b) := by
    refine ⟨?_, Or.inr (Or.inl ⟨a, fun _ => rfl⟩)⟩
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2
    exact hab heq.symm
  have h01 : c0 ≠ c1 := by simp [c0, c1]
  have h02 : c0 ≠ c2 := by simp [c0, c2]
  have h12 : c1 ≠ c2 := by simp [c1, c2]
  by_cases hf01 : f (constTuple d c0) = f (constTuple d c1)
  · exact ⟨_, _, hadj c0 c1 h01, hf01⟩
  · by_cases hf02 : f (constTuple d c0) = f (constTuple d c2)
    · exact ⟨_, _, hadj c0 c2 h02, hf02⟩
    · refine ⟨_, _, hadj c1 c2 h12, ?_⟩
      cases h0 : f (constTuple d c0) <;> cases h1 : f (constTuple d c1) <;>
        cases h2 : f (constTuple d c2) <;> simp_all

/-- Cycle cover on the Kneser graph of `k`-subsets of `Fin q` when `2 * k ≤ q` and `1 ≤ k`:
every disjoint pair `(A, B)` belongs to a permutation of `k`-subsets mapping every set to a
disjoint set. -/
private theorem exists_kneser_cycle_cover {q k : ℕ} (hk : 1 ≤ k) (hq : 2 * k ≤ q)
    (A B : {S : Finset (Fin q) // S.card = k}) (hAB : Disjoint A.1 B.1) :
    ∃ σ : Equiv.Perm {S : Finset (Fin q) // S.card = k},
      σ A = B ∧ ∀ C, Disjoint C.1 (σ C).1 := by
  classical
  let V := {S : Finset (Fin q) // S.card = k}
  let D : ℕ := Nat.choose (q - k) k
  have hDpos : 0 < D := Nat.choose_pos (by omega)
  let P : Matrix V V ℝ := Matrix.of fun U W => if Disjoint U.1 W.1 then (D : ℝ)⁻¹ else 0
  have hrow (U : V) : ∑ W : V, P U W = 1 := by
    have hcard : (Finset.univ.filter fun W : V => Disjoint U.1 W.1).card = D := by
      have hbij : (Finset.univ.filter fun W : V => Disjoint U.1 W.1).card =
          (U.1ᶜ.powersetCard k).card := by
        refine Finset.card_bij (fun W _ => W.1) ?_ ?_ ?_
        · intro W hW
          rw [Finset.mem_filter] at hW
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_compl_iff_disjoint_left.mpr hW.2, W.2⟩
        · intro W₁ _ W₂ _ h; exact Subtype.ext h
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          exact ⟨⟨T, hT.2⟩, Finset.mem_filter.mpr
            ⟨mem_univ _, Finset.subset_compl_iff_disjoint_left.mp hT.1⟩, rfl⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_compl, U.2, Fintype.card_fin]
    calc ∑ W : V, P U W
        = ∑ W ∈ Finset.univ.filter (fun W : V => Disjoint U.1 W.1), (D : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
          rfl
      _ = (D : ℝ) * (D : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hDpos.ne')
  have hsym_entry (U W : V) : P U W = P W U := by
    simp only [P, Matrix.of_apply, disjoint_comm]
  have hds : P ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic]
    refine ⟨fun U W => by dsimp only [P, Matrix.of_apply]; split_ifs <;> positivity, ?_, ?_⟩
    · ext U; simpa [Matrix.mulVec, dotProduct] using hrow U
    · ext W
      have hcol : (1 ᵥ* P) W = ∑ U : V, P W U := by
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
        exact Finset.sum_congr rfl fun U _ => hsym_entry U W
      simpa [hcol] using hrow W
  have hABne : P A B ≠ 0 := by
    simp [P, hAB, hDpos.ne']
  obtain ⟨σ, hσAB, hσ⟩ := Matrix.exists_perm_ne_zero_of_mem_doublyStochastic hds hABne
  refine ⟨σ, hσAB, fun C => ?_⟩
  by_contra hnot
  exact hσ C (by simp [P, hnot])

/-- Every order-type class in `Fin d → Fin q` has a cycle cover using any prescribed disjoint
pair `(x, y)` in that class. -/
private theorem exists_class_cycle_cover {d q : ℕ} (hd : 0 < d) (hq : 2 * d ≤ q)
    (x y : Fin d → Fin q) (hxy_type : SameOrderType x y)
    (hxy_disj : Disjoint (tupleSupport x) (tupleSupport y)) :
    ∃ σ : Equiv.Perm {z : Fin d → Fin q // SameOrderType x z},
      σ ⟨x, (equivalence_sameOrderType d q).refl x⟩ = ⟨y, hxy_type⟩ ∧
      ∀ z, Disjoint (tupleSupport z.1) (tupleSupport (σ z).1) := by
  classical
  let k := (tupleSupport x).card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨x ⟨0, hd⟩, mem_image_of_mem x (mem_univ _)⟩
  have hkd : k ≤ d := card_tupleSupport_le x
  let C := {z : Fin d → Fin q // SameOrderType x z}
  let K := {S : Finset (Fin q) // S.card = k}
  let toK : C → K := fun z => ⟨tupleSupport z.1, z.2.card_tupleSupport_eq.symm⟩
  let fromK : K → C := fun A =>
    let h := exists_sameOrderType_tupleSupport_eq x A.1 A.2
    ⟨h.choose, h.choose_spec.1⟩
  have hleft : Function.LeftInverse fromK toK := fun z => by
    apply Subtype.ext
    have hspec := (exists_sameOrderType_tupleSupport_eq x (toK z).1 (toK z).2).choose_spec
    exact ((equivalence_sameOrderType d q).trans
      ((equivalence_sameOrderType d q).symm hspec.1) z.2).eq_of_tupleSupport_eq hspec.2
  have hright : Function.RightInverse fromK toK := fun A => by
    apply Subtype.ext
    exact (exists_sameOrderType_tupleSupport_eq x A.1 A.2).choose_spec.2
  let e : C ≃ K := ⟨toK, fromK, hleft, hright⟩
  obtain ⟨τ, hτxy, hτ⟩ := exists_kneser_cycle_cover hk1 (by omega)
    (e ⟨x, (equivalence_sameOrderType d q).refl x⟩) (e ⟨y, hxy_type⟩) hxy_disj
  refine ⟨(e.trans τ).trans e.symm, ?_, ?_⟩
  · simp [hτxy]
  · intro z
    have hdisj : Disjoint (tupleSupport z.1) (τ (e z)).1 := hτ (e z)
    have hsup : tupleSupport (e.symm (τ (e z))).1 = (τ (e z)).1 :=
      (exists_sameOrderType_tupleSupport_eq x (τ (e z)).1 (τ (e z)).2).choose_spec.2
    simpa only [Equiv.trans_apply, hsup] using hdisj

/-- Every tuple `x : Fin d → Fin q` (with `2 * d ≤ q`) has a disjoint tuple of the same order
type. -/
private theorem exists_disjoint_sameOrderType {d q : ℕ} (hq : 2 * d ≤ q) (x : Fin d → Fin q) :
    ∃ y : Fin d → Fin q, SameOrderType x y ∧ Disjoint (tupleSupport x) (tupleSupport y) := by
  have hk : (tupleSupport x).card ≤ d := card_tupleSupport_le x
  have hcompl : (tupleSupport x).card ≤ (tupleSupport x)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcompl
  obtain ⟨y, hytype, hysupp⟩ := exists_sameOrderType_tupleSupport_eq x A hAcard
  refine ⟨y, hytype, ?_⟩
  rw [hysupp]
  exact Finset.subset_compl_iff_disjoint_left.mp hAsub

/-- The adjacency matrix of `disjointTupleGraph d q` has total support for `2 ≤ d` and
`2 * d ≤ q`. -/
theorem disjointTupleGraph_hasTotalSupport {d q : ℕ} (hd : 2 ≤ d) (hq : 2 * d ≤ q) :
    let hd0 : 0 < d := by omega
    let A : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ :=
      Matrix.of fun x y => if (disjointTupleGraph d q hd0).Adj x y then 1 else 0
    Matrix.HasTotalSupport A := by
  classical
  intro hd0 A
  let G := disjointTupleGraph d q hd0
  have hglobal_same : ∀ (u v : Fin d → Fin q), SameOrderType u v →
      Disjoint (tupleSupport u) (tupleSupport v) →
      ∃ σ : Equiv.Perm (Fin d → Fin q), σ u = v ∧ ∀ z, G.Adj z (σ z) := by
    intro u v huv_type huv_disj
    let s : Setoid (Fin d → Fin q) := ⟨SameOrderType, equivalence_sameOrderType d q⟩
    let cls (c : Quotient s) := {w : Fin d → Fin q // Quotient.mk s w = c}
    have hcls_perm (c : Quotient s) :
        ∃ τ : Equiv.Perm (cls c),
          (∀ h : Quotient.mk s u = c, (τ ⟨u, h⟩).1 = v) ∧
          ∀ w : cls c, G.Adj w.1 (τ w).1 := by
      by_cases hc : c = Quotient.mk s u
      · subst hc
        obtain ⟨τ, hτuv, hτ⟩ := exists_class_cycle_cover hd0 hq u v huv_type huv_disj
        let e : cls (Quotient.mk s u) ≃ {w // SameOrderType u w} :=
          Equiv.subtypeEquivRight fun w =>
            ⟨fun h => (equivalence_sameOrderType d q).symm (Quotient.exact h),
             fun h => Quotient.sound ((equivalence_sameOrderType d q).symm h)⟩
        refine ⟨(e.trans τ).trans e.symm, fun _ => ?_, fun w => ?_⟩
        · change (e.symm (τ (e ⟨u, rfl⟩))).1 = v
          have : e ⟨u, rfl⟩ = ⟨u, (equivalence_sameOrderType d q).refl u⟩ := rfl
          rw [this, hτuv]
          rfl
        · refine ⟨hτ (e w), Or.inl ?_⟩
          exact (equivalence_sameOrderType d q).trans
            ((equivalence_sameOrderType d q).symm (e w).2) (τ (e w)).2
      · obtain ⟨r, rfl⟩ := Quotient.exists_rep c
        obtain ⟨r', hr'_type, hr'_disj⟩ := exists_disjoint_sameOrderType hq r
        obtain ⟨τ, -, hτ⟩ := exists_class_cycle_cover hd0 hq r r' hr'_type hr'_disj
        let e : cls (Quotient.mk s r) ≃ {w // SameOrderType r w} :=
          Equiv.subtypeEquivRight fun w =>
            ⟨fun h => (equivalence_sameOrderType d q).symm (Quotient.exact h),
             fun h => Quotient.sound ((equivalence_sameOrderType d q).symm h)⟩
        refine ⟨(e.trans τ).trans e.symm, fun h => absurd h.symm hc, fun w => ?_⟩
        refine ⟨hτ (e w), Or.inl ?_⟩
        exact (equivalence_sameOrderType d q).trans
          ((equivalence_sameOrderType d q).symm (e w).2) (τ (e w)).2
    let τc (c) := (hcls_perm c).choose
    let σ : Equiv.Perm (Fin d → Fin q) :=
      (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans
        ((Equiv.sigmaCongrRight τc).trans
          (Equiv.sigmaFiberEquiv (Quotient.mk s)))
    refine ⟨σ, ?_, ?_⟩
    · change (τc (Quotient.mk s u) ⟨u, rfl⟩).1 = v
      exact (hcls_perm (Quotient.mk s u)).choose_spec.1 rfl
    · intro z
      change G.Adj z (τc (Quotient.mk s z) ⟨z, rfl⟩).1
      exact (hcls_perm (Quotient.mk s z)).choose_spec.2 ⟨z, rfl⟩
  have hglobal_two : ∀ (u₁ v₁ u₂ v₂ : Fin d → Fin q),
      SameOrderType u₁ v₁ → Disjoint (tupleSupport u₁) (tupleSupport v₁) →
      SameOrderType u₂ v₂ → Disjoint (tupleSupport u₂) (tupleSupport v₂) →
      ¬ SameOrderType u₁ u₂ →
      ∃ σ : Equiv.Perm (Fin d → Fin q), σ u₁ = v₁ ∧ σ u₂ = v₂ ∧ ∀ z, G.Adj z (σ z) := by
    intro u₁ v₁ u₂ v₂ h1t h1d h2t h2d hdiff
    let s : Setoid (Fin d → Fin q) := ⟨SameOrderType, equivalence_sameOrderType d q⟩
    let cls (c : Quotient s) := {w : Fin d → Fin q // Quotient.mk s w = c}
    have hqne : Quotient.mk s u₁ ≠ Quotient.mk s u₂ := fun h => hdiff (Quotient.exact h)
    have hcls_perm (c : Quotient s) :
        ∃ τ : Equiv.Perm (cls c),
          (∀ h : Quotient.mk s u₁ = c, (τ ⟨u₁, h⟩).1 = v₁) ∧
          (∀ h : Quotient.mk s u₂ = c, (τ ⟨u₂, h⟩).1 = v₂) ∧
          ∀ w : cls c, G.Adj w.1 (τ w).1 := by
      by_cases hc1 : c = Quotient.mk s u₁
      · subst hc1
        obtain ⟨τ, hτuv, hτ⟩ := exists_class_cycle_cover hd0 hq u₁ v₁ h1t h1d
        let e : cls (Quotient.mk s u₁) ≃ {w // SameOrderType u₁ w} :=
          Equiv.subtypeEquivRight fun w =>
            ⟨fun h => (equivalence_sameOrderType d q).symm (Quotient.exact h),
             fun h => Quotient.sound ((equivalence_sameOrderType d q).symm h)⟩
        refine ⟨(e.trans τ).trans e.symm, fun _ => ?_, fun h => absurd h.symm hqne, fun w => ?_⟩
        · change (e.symm (τ (e ⟨u₁, rfl⟩))).1 = v₁
          have : e ⟨u₁, rfl⟩ = ⟨u₁, (equivalence_sameOrderType d q).refl u₁⟩ := rfl
          rw [this, hτuv]; rfl
        · refine ⟨hτ (e w), Or.inl ?_⟩
          exact (equivalence_sameOrderType d q).trans
            ((equivalence_sameOrderType d q).symm (e w).2) (τ (e w)).2
      · by_cases hc2 : c = Quotient.mk s u₂
        · subst hc2
          obtain ⟨τ, hτuv, hτ⟩ := exists_class_cycle_cover hd0 hq u₂ v₂ h2t h2d
          let e : cls (Quotient.mk s u₂) ≃ {w // SameOrderType u₂ w} :=
            Equiv.subtypeEquivRight fun w =>
              ⟨fun h => (equivalence_sameOrderType d q).symm (Quotient.exact h),
               fun h => Quotient.sound ((equivalence_sameOrderType d q).symm h)⟩
          refine ⟨(e.trans τ).trans e.symm, fun h => absurd h.symm hc1, fun _ => ?_, fun w => ?_⟩
          · change (e.symm (τ (e ⟨u₂, rfl⟩))).1 = v₂
            have : e ⟨u₂, rfl⟩ = ⟨u₂, (equivalence_sameOrderType d q).refl u₂⟩ := rfl
            rw [this, hτuv]; rfl
          · refine ⟨hτ (e w), Or.inl ?_⟩
            exact (equivalence_sameOrderType d q).trans
              ((equivalence_sameOrderType d q).symm (e w).2) (τ (e w)).2
        · obtain ⟨r, rfl⟩ := Quotient.exists_rep c
          obtain ⟨r', hr'_type, hr'_disj⟩ := exists_disjoint_sameOrderType hq r
          obtain ⟨τ, -, hτ⟩ := exists_class_cycle_cover hd0 hq r r' hr'_type hr'_disj
          let e : cls (Quotient.mk s r) ≃ {w // SameOrderType r w} :=
            Equiv.subtypeEquivRight fun w =>
              ⟨fun h => (equivalence_sameOrderType d q).symm (Quotient.exact h),
               fun h => Quotient.sound ((equivalence_sameOrderType d q).symm h)⟩
          refine ⟨(e.trans τ).trans e.symm,
            fun h => absurd h.symm hc1, fun h => absurd h.symm hc2, fun w => ?_⟩
          refine ⟨hτ (e w), Or.inl ?_⟩
          exact (equivalence_sameOrderType d q).trans
            ((equivalence_sameOrderType d q).symm (e w).2) (τ (e w)).2
    let τc (c) := (hcls_perm c).choose
    let σ : Equiv.Perm (Fin d → Fin q) :=
      (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm.trans
        ((Equiv.sigmaCongrRight τc).trans
          (Equiv.sigmaFiberEquiv (Quotient.mk s)))
    refine ⟨σ, (hcls_perm _).choose_spec.1 rfl, (hcls_perm _).choose_spec.2.1 rfl, fun z => ?_⟩
    exact (hcls_perm _).choose_spec.2.2 ⟨z, rfl⟩
  have hcross : ∀ (s x : Fin d → Fin q), IsConstTuple s → ¬ IsConstTuple x →
      Disjoint (tupleSupport s) (tupleSupport x) →
      ∃ σ : Equiv.Perm (Fin d → Fin q), σ s = x ∧ ∀ z, G.Adj z (σ z) := by
    intro s x hs hx hdisj
    obtain ⟨y, hy_type, hy_disj⟩ := exists_disjoint_sameOrderType hq x
    obtain ⟨cs, hcs⟩ := hs
    have hcard_ins : (insert cs (tupleSupport y)).card < q := by
      have h1 : (insert cs (tupleSupport y)).card ≤ (tupleSupport y).card + 1 :=
        Finset.card_insert_le _ _
      have h2 := card_tupleSupport_le y
      omega
    have hex_c' : ∃ c' : Fin q, c' ∉ insert cs (tupleSupport y) := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ insert cs (tupleSupport y) := fun c _ => hall c
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨c', hc'⟩ := hex_c'
    rw [Finset.mem_insert, not_or] at hc'
    let s' : Fin d → Fin q := constTuple d c'
    have hss'_type : SameOrderType s s' := by
      intro i j
      simp [hcs, s', constTuple]
    have hss'_disj : Disjoint (tupleSupport s) (tupleSupport s') := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha2
      rw [hcs i] at hj
      exact hc'.1 hj
    have hys'_adj : G.Adj y s' := by
      refine ⟨?_, Or.inr (Or.inr ⟨c', fun _ => rfl⟩)⟩
      rw [Finset.disjoint_right]
      intro a ha
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ha
      exact hc'.2
    have hsx_adj : G.Adj s x := ⟨hdisj, Or.inr (Or.inl ⟨cs, hcs⟩)⟩
    have hdiff : ¬ SameOrderType s y := fun hsy =>
      hx ((hy_type.isConstTuple_iff hd0).mpr ((hsy.isConstTuple_iff hd0).mp ⟨cs, hcs⟩))
    obtain ⟨σ, hσs, hσy, hσadj⟩ := hglobal_two s s' y x hss'_type hss'_disj
      ((equivalence_sameOrderType d q).symm hy_type) hy_disj.symm hdiff
    refine ⟨(Equiv.swap s y).trans σ, ?_, ?_⟩
    · simp [hσy]
    · intro z
      by_cases hzs : z = s
      · subst hzs; simpa [hσy] using hsx_adj
      · by_cases hzy : z = y
        · subst hzy; simpa [hσs] using hys'_adj
        · simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hzs hzy]
          exact hσadj z
  rw [Matrix.hasTotalSupport_iff]
  refine ⟨?_, ?_⟩
  · intro hA0
    have h01 : G.Adj (constTuple d ⟨0, by omega⟩) (constTuple d ⟨1, by omega⟩) := by
      refine ⟨?_, Or.inr (Or.inl ⟨⟨0, by omega⟩, fun _ => rfl⟩)⟩
      rw [Finset.disjoint_left]
      intro a h1 h2
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2
      have h10 : (1 : ℕ) = 0 := by simpa [constTuple] using congrArg Fin.val heq
      omega
    have hval := congrFun (congrFun hA0 (constTuple d ⟨0, by omega⟩)) (constTuple d ⟨1, by omega⟩)
    simp [A, G, h01] at hval
  · intro x y hxy
    have hadj : G.Adj x y := by
      by_contra h
      exact hxy (by simp [A, G, h])
    have hperm : ∃ σ : Equiv.Perm (Fin d → Fin q), σ x = y ∧ ∀ z, G.Adj z (σ z) := by
      rcases hadj.2 with hsame | hx | hy
      · exact hglobal_same x y hsame hadj.1
      · by_cases hy' : IsConstTuple y
        · exact hglobal_same x y (fun i j => by
            obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy'; simp [hcx, hcy]) hadj.1
        · exact hcross x y hx hy' hadj.1
      · by_cases hx' : IsConstTuple x
        · exact hglobal_same x y (fun i j => by
            obtain ⟨cx, hcx⟩ := hx'; obtain ⟨cy, hcy⟩ := hy; simp [hcx, hcy]) hadj.1
        · obtain ⟨σ, hσyx, hσadj⟩ := hcross y x hy hx' hadj.1.symm
          refine ⟨σ.symm, (Equiv.symm_apply_eq σ).mpr hσyx.symm, fun z => ?_⟩
          have := hσadj (σ.symm z)
          rw [Equiv.apply_symm_apply] at this
          exact G.symm.symm _ _ this
    obtain ⟨σ, hσxy, hσadj⟩ := hperm
    exact ⟨σ, hσxy, fun z => by simp [A, G, hσadj z]⟩

/-- **Lemma 10** of Guruswami–Sandeep (ICALP 2020): for all `d ≥ 2` and `q ≥ 2 * d`, there exists
a symmetric Markov chain `T` on `[q]^d` with `r(T) < 1` such that `T x y > 0` only when `x` and
`y` have disjoint supports. -/
theorem exists_disjoint_symmetric_markovChain {d q : ℕ} (hd : 2 ≤ d) (hq : 2 * d ≤ q) :
    ∃ T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ,
      Tᵀ = T ∧
      T ∈ doublyStochastic ℝ (Fin d → Fin q) ∧
      markovSpectralRadius T < 1 ∧
      ∀ x y, 0 < T x y → Disjoint (tupleSupport x) (tupleSupport y) := by
  classical
  have hd0 : 0 < d := by omega
  let G := disjointTupleGraph d q hd0
  let A : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ :=
    Matrix.of fun x y => if G.Adj x y then 1 else 0
  have hts : Matrix.HasTotalSupport A := disjointTupleGraph_hasTotalSupport hd hq
  obtain ⟨P, hPds, hPsupp⟩ := hts.exists_mem_doublyStochastic
  let T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ := (2⁻¹ : ℝ) • (P + Pᵀ)
  have hP_nonneg : ∀ x y, 0 ≤ P x y := (mem_doublyStochastic.mp hPds).1
  have hP_row : ∀ x, ∑ y, P x y = 1 := fun x =>
    by simpa [Matrix.mulVec, dotProduct] using congrFun (mem_doublyStochastic.mp hPds).2.1 x
  have hP_col : ∀ y, ∑ x, P x y = 1 := fun y =>
    by simpa [Matrix.vecMul, dotProduct] using congrFun (mem_doublyStochastic.mp hPds).2.2 y
  have hTsym : Tᵀ = T := by
    ext x y
    simp only [T, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hTds : T ∈ doublyStochastic ℝ (Fin d → Fin q) := by
    rw [mem_doublyStochastic]
    refine ⟨fun x y => by
      simp only [T, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      linarith [hP_nonneg x y, hP_nonneg y x], ?_, ?_⟩
    · ext x
      simp only [T, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul, Pi.one_apply, mul_one, ← Finset.mul_sum,
        Finset.sum_add_distrib, hP_row x, hP_col x]
      norm_num
    · ext y
      simp only [T, Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul, Pi.one_apply, one_mul, ← Finset.mul_sum,
        Finset.sum_add_distrib, hP_row y, hP_col y]
      norm_num
  have hTsupp : ∀ x y, G.Adj x y ↔ 0 < T x y := by
    have hP_iff : ∀ u v, G.Adj u v ↔ P u v ≠ 0 := fun u v =>
      (show G.Adj u v ↔ A u v ≠ 0 by simp [A]).trans (not_congr (hPsupp u v)).symm
    intro x y
    have hPxy : G.Adj x y ↔ P x y ≠ 0 := hP_iff x y
    have hPyx : G.Adj x y ↔ P y x ≠ 0 :=
      ⟨fun h => (hP_iff y x).mp (G.symm.symm x y h),
       fun h => G.symm.symm y x ((hP_iff y x).mpr h)⟩
    simp only [T, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    constructor
    · intro h
      have h1 : 0 < P x y := lt_of_le_of_ne (hP_nonneg x y) (Ne.symm (hPxy.mp h))
      have h2 : 0 < P y x := lt_of_le_of_ne (hP_nonneg y x) (Ne.symm (hPyx.mp h))
      linarith
    · intro hpos
      by_contra hnot
      have h1 : P x y = 0 := not_not.mp (mt hPxy.mpr hnot)
      have h2 : P y x = 0 := not_not.mp (mt hPyx.mpr hnot)
      linarith
  refine ⟨T, hTsym, hTds, ?_, fun x y hpos => ((hTsupp x y).mpr hpos).1⟩
  exact markovSpectralRadius_lt_one_of_connected_not_bipartite hTsym hTds hTsupp
    (disjointTupleGraph_connected hd hq) (disjointTupleGraph_not_bipartite hd hq)

/-- Companion chain for `d = 1, q = 3` (uniform transition on `K_3`, spectral radius `1/2 < 1`). -/
theorem exists_disjoint_symmetric_markovChain_one :
    ∃ T : Matrix (Fin 1 → Fin 3) (Fin 1 → Fin 3) ℝ,
      Tᵀ = T ∧
      T ∈ doublyStochastic ℝ (Fin 1 → Fin 3) ∧
      markovSpectralRadius T < 1 ∧
      ∀ x y, 0 < T x y → Disjoint (tupleSupport x) (tupleSupport y) := by
  classical
  let G : SimpleGraph (Fin 1 → Fin 3) := ⊤
  let T : Matrix (Fin 1 → Fin 3) (Fin 1 → Fin 3) ℝ :=
    Matrix.of fun x y => if x = y then 0 else (2⁻¹ : ℝ)
  have hTsym : Tᵀ = T := by
    ext x y; simp [T, eq_comm]
  have hTsym_entry (x y : Fin 1 → Fin 3) : T x y = T y x := by
    simp only [T, Matrix.of_apply, eq_comm]
  have hrow (x : Fin 1 → Fin 3) : ∑ y : Fin 1 → Fin 3, T x y = 1 := by
    have hcard : (Finset.univ.filter fun y : Fin 1 → Fin 3 => x ≠ y).card = 2 := by
      rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ x), Finset.card_univ]
      decide
    calc ∑ y : Fin 1 → Fin 3, T x y
        = ∑ y ∈ Finset.univ.filter (fun y : Fin 1 → Fin 3 => x ≠ y), (2⁻¹ : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : x = y <;> simp [T, h]
      _ = 2 * (2⁻¹ : ℝ) := by simp [hcard]
      _ = 1 := by norm_num
  have hTds : T ∈ doublyStochastic ℝ (Fin 1 → Fin 3) := by
    rw [mem_doublyStochastic]
    refine ⟨fun x y => by dsimp only [T, Matrix.of_apply]; split_ifs <;> norm_num, ?_, ?_⟩
    · ext x; simpa [Matrix.mulVec, dotProduct] using hrow x
    · ext y
      have hcol : (1 ᵥ* T) y = ∑ x, T y x := by
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
        exact Finset.sum_congr rfl fun x _ => hTsym_entry x y
      simpa [hcol] using hrow y
  have hsupp : ∀ x y, G.Adj x y ↔ 0 < T x y := by
    intro x y
    by_cases h : x = y <;> simp [G, T, h]
  have hconn : G.Connected := SimpleGraph.Connected.mk fun x y => by
    by_cases h : x = y
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  have hnotbip : ∀ f : (Fin 1 → Fin 3) → Bool, ∃ u v, G.Adj u v ∧ f u = f v := by
    intro f
    let a : Fin 1 → Fin 3 := fun _ => 0
    let b : Fin 1 → Fin 3 := fun _ => 1
    let c : Fin 1 → Fin 3 := fun _ => 2
    have hab : a ≠ b := fun h => by simpa [a, b] using congrFun h 0
    have hac : a ≠ c := fun h => by simpa [a, c] using congrFun h 0
    have hbc : b ≠ c := fun h => by simpa [b, c] using congrFun h 0
    cases ha : f a <;> cases hb : f b <;> cases hc : f c
    · exact ⟨a, b, hab, by rw [ha, hb]⟩
    · exact ⟨a, b, hab, by rw [ha, hb]⟩
    · exact ⟨a, c, hac, by rw [ha, hc]⟩
    · exact ⟨b, c, hbc, by rw [hb, hc]⟩
    · exact ⟨b, c, hbc, by rw [hb, hc]⟩
    · exact ⟨a, c, hac, by rw [ha, hc]⟩
    · exact ⟨a, b, hab, by rw [ha, hb]⟩
    · exact ⟨a, b, hab, by rw [ha, hb]⟩
  refine ⟨T, hTsym, hTds,
    markovSpectralRadius_lt_one_of_connected_not_bipartite hTsym hTds hsupp hconn hnotbip, ?_⟩
  intro x y hpos
  have hne : x ≠ y := (hsupp x y).mpr hpos
  have h0 : x 0 ≠ y 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha1
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha2
  fin_cases i; fin_cases j
  exact h0 hj.symm

end Papers.lipics_icalp_2020_62
