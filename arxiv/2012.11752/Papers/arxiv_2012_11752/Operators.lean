module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey A. Hogan and Joseph D. Lakey, "Some adjacency-invariant spaces on products of short
cycles", arXiv:2012.11752, https://arxiv.org/abs/2012.11752v1. Original paper copyright (c) 2020
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2012_11752.Defs

/-!
# Coordinate Reflections, Adjacency, Laplacian, and Partial Adjacency Operators

This module formalizes the linear operators on complex vertex functions on $\mathcal{C}_m^N$
introduced in Section 2 of Hogan–Lakey (`arXiv:2012.11752`):

1. **Coordinate reflections**: `coordReflect k v` ($\tilde{v}_k$) and the reflection operators
   `reflectOp m N k` ($\rho_k$), preserving level vectors, path distances, and graph adjacency.
2. **Adjacency and Laplacian**: `adjOp m N` ($A$) via `SimpleGraph.adjMatrix`, `lapOp m N` ($L$)
   via `SimpleGraph.lapMatrix`, and the $2N$-regular identity $L = 2N \cdot I - A$.
3. **Partial adjacencies and commutator**: `outerAdjOp m N` ($A_+$), `innerAdjOp m N` ($A_-$),
   `neutralAdjOp m N` ($A_0$), and `commOp m N` ($C = [A_-, A_+]$), together with the decomposition
   $A = A_+ + A_- + A_0$, the $\ell^2$-adjoint relation $A_- = A_+^*$, coordinate step formulas,
   level-set mapping properties, and commutation with coordinate reflections (Lemma 11).

## Main declarations

- **Coordinate reflections**:
  - `Papers.arxiv_2012_11752.coordReflect`, `Papers.arxiv_2012_11752.coordReflect_def`,
    `Papers.arxiv_2012_11752.coordReflect_apply_same`,
    `Papers.arxiv_2012_11752.coordReflect_apply_ne`,
    `Papers.arxiv_2012_11752.coordReflect_involutive`,
    `Papers.arxiv_2012_11752.coordReflect_comm`,
    `Papers.arxiv_2012_11752.levelVec_coordReflect`,
    `Papers.arxiv_2012_11752.pathDist_coordReflect`,
    `Papers.arxiv_2012_11752.coordReflect_adj_iff`.
  - `Papers.arxiv_2012_11752.reflectOp`, `Papers.arxiv_2012_11752.reflectOp_apply`,
    `Papers.arxiv_2012_11752.reflectOp_comp_self`,
    `Papers.arxiv_2012_11752.reflectOp_comm`.
- **Adjacency, Laplacian, and partial adjacency operators**:
  - `Papers.arxiv_2012_11752.adjOp`, `Papers.arxiv_2012_11752.adjOp_apply`,
    `Papers.arxiv_2012_11752.adjOp_apply_coords`,
    `Papers.arxiv_2012_11752.lapOp`, `Papers.arxiv_2012_11752.lapOp_eq_two_mul_sub_adjOp`.
  - `Papers.arxiv_2012_11752.outerAdjOp`, `Papers.arxiv_2012_11752.innerAdjOp`,
    `Papers.arxiv_2012_11752.neutralAdjOp`, `Papers.arxiv_2012_11752.commOp`,
    `Papers.arxiv_2012_11752.outerAdjOp_apply`, `Papers.arxiv_2012_11752.innerAdjOp_apply`,
    `Papers.arxiv_2012_11752.neutralAdjOp_apply`, `Papers.arxiv_2012_11752.commOp_apply`,
    `Papers.arxiv_2012_11752.adjOp_eq_sum`,
    `Papers.arxiv_2012_11752.innerAdjOp_isAdjoint_outerAdjOp`,
    `Papers.arxiv_2012_11752.outerAdjOp_indicator_eq_zero_of_le`.
  - `Papers.arxiv_2012_11752.outerAdjOp_apply_coords`,
    `Papers.arxiv_2012_11752.innerAdjOp_apply_coords`,
    `Papers.arxiv_2012_11752.neutralAdjOp_apply_coords`.
- **Level-set transitions and reflection commutation (Lemma 11)**:
  - `Papers.arxiv_2012_11752.pathDist_adj_le_add_one`,
    `Papers.arxiv_2012_11752.outerAdjOp_maps_distLevelSet`,
    `Papers.arxiv_2012_11752.outerAdjOp_pow_maps_distLevelSet`,
    `Papers.arxiv_2012_11752.innerAdjOp_maps_distLevelSet`,
    `Papers.arxiv_2012_11752.innerAdjOp_eq_zero_of_supportedOn_zero`,
    `Papers.arxiv_2012_11752.neutralAdjOp_maps_distLevelSet`.
  - `Papers.arxiv_2012_11752.reflectOp_comm_outerAdjOp`,
    `Papers.arxiv_2012_11752.reflectOp_comm_innerAdjOp`,
    `Papers.arxiv_2012_11752.reflectOp_comm_neutralAdjOp`,
    `Papers.arxiv_2012_11752.reflectOp_comm_adjOp`.

## Source correspondence

All references are to `hl_jfaa_2020.tex` (`arXiv:2012.11752`):
- Section 2 (lines 164–166): `coordReflect`, `reflectOp`.
- Section 2 (lines 185–207): `lapOp`, `adjOp`, `lapOp_eq_two_mul_sub_adjOp`, `outerAdjOp`,
  `innerAdjOp`, `neutralAdjOp`, `commOp`, `adjOp_eq_sum`, `innerAdjOp_isAdjoint_outerAdjOp`,
  `outerAdjOp_indicator_eq_zero_of_le`.
- Section 5, Lemma 11 (, lines 479–513):
  `reflectOp_comm_outerAdjOp`, `reflectOp_comm_innerAdjOp`.

## Formalization Notes

In line 199, the source writes `(A_+ f)(v) = \sum_{w \sim v, d(v) < d(w)} f(w)`, reversing the
inequality relative to lines 201, 224, 266, 342, and 413–417 where $A_+$ maps $\Sigma_r$ to
$\Sigma_{r+1}$ and $A_- = A_+^*$ maps $\Sigma_{r+1}$ to $\Sigma_r$. `outerAdjOp` and `innerAdjOp`
use the consistent convention $d(w) < d(v)$ for $A_+$ and $d(v) < d(w)$ for $A_-$.
-/

public section

namespace Papers.arxiv_2012_11752

open Finset SimpleGraph

/-! ### 1. Coordinate Reflections -/

section Reflections

/-- The `k`-th coordinate reflection `v ↦ ṽ_k` negating the `k`-th entry of `v`. -/
@[expose] def coordReflect {m N : ℕ} (k : Fin N) (v : Fin N → ZMod m) : Fin N → ZMod m :=
  Function.update v k (-v k)

theorem coordReflect_def {m N : ℕ} (k : Fin N) (v : Fin N → ZMod m) :
    coordReflect k v = Function.update v k (-v k) := rfl

@[simp]
theorem coordReflect_apply_same {m N : ℕ} (k : Fin N) (v : Fin N → ZMod m) :
    coordReflect k v k = -v k := by simp [coordReflect]

@[simp]
theorem coordReflect_apply_ne {m N : ℕ} {j k : Fin N} (h : j ≠ k) (v : Fin N → ZMod m) :
    coordReflect k v j = v j := by simp [coordReflect, Function.update_of_ne h]

@[simp]
theorem coordReflect_involutive {m N : ℕ} (k : Fin N) (v : Fin N → ZMod m) :
    coordReflect k (coordReflect k v) = v := by
  ext j; by_cases h : j = k <;> simp [h]

theorem coordReflect_comm {m N : ℕ} (j k : Fin N) (v : Fin N → ZMod m) :
    coordReflect j (coordReflect k v) = coordReflect k (coordReflect j v) := by
  ext i
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; simp
  · subst hij; simp [hik]
  · subst hik; simp [hij]
  · simp [hij, hik]

@[simp]
theorem levelVec_coordReflect {m N : ℕ} [NeZero m] (k : Fin N) (v : Fin N → ZMod m) :
    levelVec m N (coordReflect k v) = levelVec m N v := by
  ext j; by_cases h : j = k <;> simp [h, coordLevel_neg]

@[simp]
theorem pathDist_coordReflect {m N : ℕ} [NeZero m] (k : Fin N) (v : Fin N → ZMod m) :
    pathDist m N (coordReflect k v) = pathDist m N v := by
  rw [pathDist_def, pathDist_def]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : j = k <;> simp [h, coordLevel_neg]

theorem coordReflect_adj_iff {m N : ℕ} (k : Fin N) (v w : Fin N → ZMod m) :
    (cycleProductGraph m N).Adj (coordReflect k v) (coordReflect k w) ↔
      (cycleProductGraph m N).Adj v w := by
  have hstep : ∀ u v : Fin N → ZMod m,
      (cycleProductGraph m N).Adj u v →
        (cycleProductGraph m N).Adj (coordReflect k u) (coordReflect k v) := by
    intro u v hadj
    rw [cycleProductGraph_def] at hadj ⊢
    rcases hadj with ⟨hne, j, h⟩
    refine ⟨fun heq ↦ hne ?_, j, ?_⟩
    · have := congrArg (coordReflect k) heq; simpa using this
    · rcases h with rfl | rfl
      · by_cases hjk : j = k
        · subst hjk; right; ext i
          by_cases hik : i = j <;> simp [hik, sub_eq_add_neg, add_comm]
        · left; ext i
          by_cases hik : i = k <;> simp [hik, Pi.single_eq_of_ne (Ne.symm hjk)]
      · by_cases hjk : j = k
        · subst hjk; left; ext i
          by_cases hik : i = j <;> simp [hik, sub_eq_add_neg, add_comm]
        · right; ext i
          by_cases hik : i = k <;> simp [hik, Pi.single_eq_of_ne (Ne.symm hjk)]
  exact ⟨fun h ↦ by simpa using hstep _ _ h, hstep v w⟩

/-- The `k`-reflection linear operator `(ρ_k f)(v) = f(ṽ_k)` on complex vertex functions. -/
def reflectOp (m N : ℕ) (k : Fin N) :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun f v := f (coordReflect k v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem reflectOp_apply (m N : ℕ) (k : Fin N) (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    reflectOp m N k f v = f (coordReflect k v) := by rfl

@[simp]
theorem reflectOp_comp_self (m N : ℕ) (k : Fin N) :
    reflectOp m N k ∘ₗ reflectOp m N k = LinearMap.id := by ext f v; simp

theorem reflectOp_comm (m N : ℕ) (j k : Fin N) :
    reflectOp m N j ∘ₗ reflectOp m N k = reflectOp m N k ∘ₗ reflectOp m N j := by
  ext f v; simp [coordReflect_comm]

end Reflections

/-! ### 2. Adjacency, Laplacian, and Partial Adjacency Operators -/

section Operators

/-- The adjacency operator `(A f)(v) = ∑_{w ~ v} f(w)` of `cycleProductGraph m N`, defined
directly via Mathlib's `SimpleGraph.adjMatrix`. -/
noncomputable def adjOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) :=
  ((cycleProductGraph m N).adjMatrix ℂ).mulVecLin

theorem adjOp_apply (m N : ℕ) [NeZero m] (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    adjOp m N f v = ∑ w ∈ (cycleProductGraph m N).neighborFinset v, f w := by
  simp only [adjOp, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    SimpleGraph.adjMatrix_apply, boole_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext w; simp [mem_neighborFinset]

theorem adjOp_apply_coords {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    adjOp m N f v = ∑ k : Fin N, (f (v + Pi.single k 1) + f (v - Pi.single k 1)) := by
  rw [adjOp_apply, neighborFinset_cycleProductGraph hm,
    Finset.sum_image (fun x _ y _ h ↦ stepNeighbor_injective hm v h),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- The combinatorial graph Laplacian `(L f)(v) = ∑_{w ~ v} (f(v) - f(w))`, defined via
Mathlib's `SimpleGraph.lapMatrix`. -/
noncomputable def lapOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) :=
  ((cycleProductGraph m N).lapMatrix ℂ).mulVecLin

/-- On the `2N`-regular Cayley graph `C_m^N` (`m ≥ 3`), the graph Laplacian satisfies
`L = 2N · I - A`. -/
theorem lapOp_eq_two_mul_sub_adjOp {m N : ℕ} [NeZero m] (hm : 3 ≤ m) :
    lapOp m N = ((2 * N : ℕ) : ℂ) • LinearMap.id - adjOp m N := by
  refine LinearMap.ext fun f ↦ ?_
  funext v
  change Matrix.mulVec ((cycleProductGraph m N).lapMatrix ℂ) f v =
    ((2 * N : ℕ) : ℂ) * f v - Matrix.mulVec ((cycleProductGraph m N).adjMatrix ℂ) f v
  rw [SimpleGraph.lapMatrix_mulVec_apply, cycleProductGraph_degree hm,
    SimpleGraph.adjMatrix_mulVec_apply]

/-- The outer adjacency operator `(A_+ f)(v) = ∑_{w ~ v, d(w) < d(v)} f(w)`, mapping
functions supported in `Σ_r` to functions supported in `Σ_{r+1}`. -/
def outerAdjOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun f v :=
    ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
      pathDist m N w < pathDist m N v), f w
  map_add' f g := by ext v; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext v; simp [Finset.mul_sum]

/-- The inner adjacency operator `(A_- f)(v) = ∑_{w ~ v, d(v) < d(w)} f(w)`, adjoint to
`A_+`, mapping functions supported in `Σ_{r+1}` to functions supported in `Σ_r`. -/
def innerAdjOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun f v :=
    ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
      pathDist m N v < pathDist m N w), f w
  map_add' f g := by ext v; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext v; simp [Finset.mul_sum]

/-- The neutral adjacency operator `(A_0 f)(v) = ∑_{w ~ v, d(w) = d(v)} f(w)`, preserving
each distance level set `Σ_r`. -/
def neutralAdjOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) where
  toFun f v :=
    ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
      pathDist m N w = pathDist m N v), f w
  map_add' f g := by ext v; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext v; simp [Finset.mul_sum]

/-- The commutator `C = [A_-, A_+] = A_- A_+ - A_+ A_-`. -/
def commOp (m N : ℕ) [NeZero m] :
    ((Fin N → ZMod m) → ℂ) →ₗ[ℂ] ((Fin N → ZMod m) → ℂ) :=
  innerAdjOp m N ∘ₗ outerAdjOp m N - outerAdjOp m N ∘ₗ innerAdjOp m N

theorem outerAdjOp_apply (m N : ℕ) [NeZero m] (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    outerAdjOp m N f v =
      ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
        pathDist m N w < pathDist m N v), f w := by rfl

theorem innerAdjOp_apply (m N : ℕ) [NeZero m] (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    innerAdjOp m N f v =
      ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
        pathDist m N v < pathDist m N w), f w := by rfl

theorem neutralAdjOp_apply (m N : ℕ) [NeZero m] (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    neutralAdjOp m N f v =
      ∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧
        pathDist m N w = pathDist m N v), f w := by rfl

theorem commOp_apply (m N : ℕ) [NeZero m] (f : (Fin N → ZMod m) → ℂ)
    (v : Fin N → ZMod m) :
    commOp m N f v =
      innerAdjOp m N (outerAdjOp m N f) v - outerAdjOp m N (innerAdjOp m N f) v := by rfl

/-- Decomposition `A = A_+ + A_- + A_0` of the adjacency operator. -/
theorem adjOp_eq_sum (m N : ℕ) [NeZero m] :
    adjOp m N = outerAdjOp m N + innerAdjOp m N + neutralAdjOp m N := by
  refine LinearMap.ext fun f ↦ ?_
  funext v
  change adjOp m N f v =
    outerAdjOp m N f v + innerAdjOp m N f v + neutralAdjOp m N f v
  rw [adjOp_apply, outerAdjOp_apply, innerAdjOp_apply, neutralAdjOp_apply]
  have h1 : ∀ w, (cycleProductGraph m N).Adj v w ↔
      ((cycleProductGraph m N).Adj v w ∧ pathDist m N w < pathDist m N v) ∨
      ((cycleProductGraph m N).Adj v w ∧ pathDist m N v < pathDist m N w) ∨
      ((cycleProductGraph m N).Adj v w ∧ pathDist m N w = pathDist m N v) := by
    intro w
    constructor
    · intro h
      rcases lt_trichotomy (pathDist m N w) (pathDist m N v) with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [← Finset.sum_union, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext w
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1 w]; tauto
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    omega

/-- `innerAdjOp m N` is the `ℓ²`-adjoint of `outerAdjOp m N`. -/
theorem innerAdjOp_isAdjoint_outerAdjOp (m N : ℕ) [NeZero m]
    (f g : (Fin N → ZMod m) → ℂ) :
    ∑ v : Fin N → ZMod m, star (innerAdjOp m N f v) * g v =
      ∑ v : Fin N → ZMod m, star (f v) * outerAdjOp m N g v := by
  simp only [innerAdjOp_apply, outerAdjOp_apply, Finset.sum_filter,
    star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : (cycleProductGraph m N).Adj v w ∧ pathDist m N w < pathDist m N v
  · have h' : (cycleProductGraph m N).Adj w v ∧ pathDist m N w < pathDist m N v :=
      ⟨h.1.symm, h.2⟩
    have hnot1 : ¬((cycleProductGraph m N).Adj w v ∧ pathDist m N w < pathDist m N v) → False :=
      fun h0 ↦ h0 h'
    have hnot2 : ¬((cycleProductGraph m N).Adj v w ∧ pathDist m N w < pathDist m N v) → False :=
      fun h0 ↦ h0 h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hnot1 hn).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hnot2 hn).elim)]
  · have h' : ¬((cycleProductGraph m N).Adj w v ∧ pathDist m N w < pathDist m N v) :=
      fun h' ↦ h ⟨h'.1.symm, h'.2⟩
    rw [ite_eq_right_iff.mpr (fun hn ↦ (h' hn).elim),
      ite_eq_right_iff.mpr (fun hn ↦ (h hn).elim)]
    simp

private theorem pathDist_add_signStep_lt_iff (m N : ℕ) (v : Fin N → ZMod m)
    (k : Fin N) (b : Bool) :
    pathDist m N (v + Pi.single k (signStep m b)) < pathDist m N v ↔
      coordLevel m (v k + signStep m b) < coordLevel m (v k) := by
  rw [pathDist_add_single_eq, pathDist_split m N v k]
  exact Nat.add_lt_add_iff_right

private theorem pathDist_lt_add_signStep_iff (m N : ℕ) (v : Fin N → ZMod m)
    (k : Fin N) (b : Bool) :
    pathDist m N v < pathDist m N (v + Pi.single k (signStep m b)) ↔
      coordLevel m (v k) < coordLevel m (v k + signStep m b) := by
  rw [pathDist_add_single_eq, pathDist_split m N v k]
  exact Nat.add_lt_add_iff_right

private theorem pathDist_add_signStep_eq_iff (m N : ℕ) (v : Fin N → ZMod m)
    (k : Fin N) (b : Bool) :
    pathDist m N (v + Pi.single k (signStep m b)) = pathDist m N v ↔
      coordLevel m (v k + signStep m b) = coordLevel m (v k) := by
  rw [pathDist_add_single_eq, pathDist_split m N v k]
  exact Nat.add_right_cancel_iff

/-- Lower-triangularity of `outerAdjOp m N` with respect to nondecreasing path distance `d`:
its `(v, w)` matrix entry `(outerAdjOp m N 1_w)(v)` vanishes whenever `d(v) ≤ d(w)`. -/
theorem outerAdjOp_indicator_eq_zero_of_le {m N : ℕ} [NeZero m]
    {v w : Fin N → ZMod m} (hle : pathDist m N v ≤ pathDist m N w) :
    outerAdjOp m N (fun x ↦ if x = w then (1 : ℂ) else 0) v = 0 := by
  rw [outerAdjOp_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hne : u ≠ w := by
    rintro rfl
    omega
  simp [hne]

private theorem sum_filter_adj_eq_coords {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (P : (Fin N → ZMod m) → Prop) [DecidablePred P]
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    (∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧ P w), f w) =
      ∑ k : Fin N, ∑ b : Bool,
        if P (v + Pi.single k (signStep m b)) then f (v + Pi.single k (signStep m b)) else 0 := by
  have hfilt :
      Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧ P w) =
      ((cycleProductGraph m N).neighborFinset v).filter P := by
    ext w; simp [mem_neighborFinset]
  rw [hfilt, Finset.sum_filter, neighborFinset_cycleProductGraph hm,
    Finset.sum_image (fun x _ y _ h ↦ stepNeighbor_injective hm v h),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [stepNeighbor_eq_add_signStep]

/-- Coordinatewise formula for `outerAdjOp m N` (`m ≥ 3`). -/
theorem outerAdjOp_apply_coords {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    outerAdjOp m N f v =
      ∑ k : Fin N, ∑ b : Bool,
        if coordLevel m (v k + signStep m b) < coordLevel m (v k) then
          f (v + Pi.single k (signStep m b))
        else 0 := by
  rw [outerAdjOp_apply, sum_filter_adj_eq_coords hm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [pathDist_add_signStep_lt_iff]

/-- Coordinatewise formula for `innerAdjOp m N` (`m ≥ 3`). -/
theorem innerAdjOp_apply_coords {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    innerAdjOp m N f v =
      ∑ k : Fin N, ∑ b : Bool,
        if coordLevel m (v k) < coordLevel m (v k + signStep m b) then
          f (v + Pi.single k (signStep m b))
        else 0 := by
  rw [innerAdjOp_apply, sum_filter_adj_eq_coords hm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [pathDist_lt_add_signStep_iff]

/-- Coordinatewise formula for `neutralAdjOp m N` (`m ≥ 3`). -/
theorem neutralAdjOp_apply_coords {m N : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    neutralAdjOp m N f v =
      ∑ k : Fin N, ∑ b : Bool,
        if coordLevel m (v k + signStep m b) = coordLevel m (v k) then
          f (v + Pi.single k (signStep m b))
        else 0 := by
  rw [neutralAdjOp_apply, sum_filter_adj_eq_coords hm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [pathDist_add_signStep_eq_iff]

/-! ### 3. Level-Set Transitions and Reflection Commutation (Lemma 11) -/

/-- Adjacent vertices differ in path distance by at most `1`. -/
theorem pathDist_adj_le_add_one {m N : ℕ} [NeZero m] {v w : Fin N → ZMod m}
    (hadj : (cycleProductGraph m N).Adj v w) :
    pathDist m N w ≤ pathDist m N v + 1 := by
  rw [cycleProductGraph_def] at hadj
  rcases hadj with ⟨_, k, rfl | rfl⟩
  · exact pathDist_add_single_le m N v k
  · exact pathDist_sub_single_le m N v k

/-- `outerAdjOp m N` maps functions supported in `Σ_r` into functions supported in `Σ_{r+1}`. -/
theorem outerAdjOp_maps_distLevelSet {m N r : ℕ} [NeZero m]
    {f : (Fin N → ZMod m) → ℂ} (hf : f ∈ supportedOn (distLevelSet m N r)) :
    outerAdjOp m N f ∈ supportedOn (distLevelSet m N (r + 1)) := by
  rw [mem_supportedOn_iff] at hf ⊢
  intro v hv
  rw [outerAdjOp_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  apply hf
  intro hwr
  have h1 : pathDist m N v ≤ pathDist m N w + 1 := pathDist_adj_le_add_one hw.1.symm
  simp only [mem_distLevelSet_iff] at hv hwr
  omega

/-- `outerAdjOp m N ^ k` maps functions supported in `Σ_r` into functions supported in
`Σ_{r+k}`. -/
theorem outerAdjOp_pow_maps_distLevelSet {m N r k : ℕ} [NeZero m]
    {f : (Fin N → ZMod m) → ℂ} (hf : f ∈ supportedOn (distLevelSet m N r)) :
    (outerAdjOp m N ^ k) f ∈ supportedOn (distLevelSet m N (r + k)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simpa [Nat.add_assoc] using outerAdjOp_maps_distLevelSet ih

/-- `innerAdjOp m N` maps functions supported in `Σ_{r+1}` into functions supported in `Σ_r`. -/
theorem innerAdjOp_maps_distLevelSet {m N r : ℕ} [NeZero m]
    {f : (Fin N → ZMod m) → ℂ} (hf : f ∈ supportedOn (distLevelSet m N (r + 1))) :
    innerAdjOp m N f ∈ supportedOn (distLevelSet m N r) := by
  rw [mem_supportedOn_iff] at hf ⊢
  intro v hv
  rw [innerAdjOp_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  apply hf
  intro hwr
  have h1 : pathDist m N w ≤ pathDist m N v + 1 := pathDist_adj_le_add_one hw.1
  simp only [mem_distLevelSet_iff] at hv hwr
  omega

/-- `innerAdjOp m N` annihilates functions supported in `Σ_0`. -/
theorem innerAdjOp_eq_zero_of_supportedOn_zero {m N : ℕ} [NeZero m]
    {f : (Fin N → ZMod m) → ℂ} (hf : f ∈ supportedOn (distLevelSet m N 0)) :
    innerAdjOp m N f = 0 := by
  rw [mem_supportedOn_iff] at hf
  ext v
  rw [innerAdjOp_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  apply hf
  intro hwr
  simp only [mem_distLevelSet_iff] at hwr
  omega

/-- `neutralAdjOp m N` preserves support in `Σ_r`. -/
theorem neutralAdjOp_maps_distLevelSet {m N r : ℕ} [NeZero m]
    {f : (Fin N → ZMod m) → ℂ} (hf : f ∈ supportedOn (distLevelSet m N r)) :
    neutralAdjOp m N f ∈ supportedOn (distLevelSet m N r) := by
  rw [mem_supportedOn_iff] at hf ⊢
  intro v hv
  rw [neutralAdjOp_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  apply hf
  intro hwr
  simp only [mem_distLevelSet_iff] at hv hwr
  omega

private theorem reflectOp_comm_filter_adj {m N : ℕ} [NeZero m]
    (P : (Fin N → ZMod m) → (Fin N → ZMod m) → Prop)
    [∀ v w, Decidable (P v w)]
    (hP : ∀ (k : Fin N) (v w : Fin N → ZMod m), P (coordReflect k v) (coordReflect k w) ↔ P v w)
    (k : Fin N) (f : (Fin N → ZMod m) → ℂ) (v : Fin N → ZMod m) :
    (∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj (coordReflect k v) w ∧
        P (coordReflect k v) w), f w) =
    (∑ w ∈ Finset.univ.filter (fun w ↦ (cycleProductGraph m N).Adj v w ∧ P v w),
        f (coordReflect k w)) := by
  refine Finset.sum_bij (fun w _ ↦ coordReflect k w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨by rw [← coordReflect_adj_iff k, coordReflect_involutive]; exact hw.1,
      by rw [← hP k, coordReflect_involutive]; exact hw.2⟩
  · intro w₁ _ w₂ _ h
    have := congrArg (coordReflect k) h; simpa using this
  · intro w hw
    refine ⟨coordReflect k w, ?_, coordReflect_involutive k w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨(coordReflect_adj_iff k v w).mpr hw.1, (hP k v w).mpr hw.2⟩
  · intro w _; simp

/-- Coordinate reflection `ρ_k` commutes with `outerAdjOp m N`. -/
theorem reflectOp_comm_outerAdjOp (m N : ℕ) [NeZero m] (k : Fin N) :
    reflectOp m N k ∘ₗ outerAdjOp m N = outerAdjOp m N ∘ₗ reflectOp m N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, outerAdjOp_apply]
  exact reflectOp_comm_filter_adj (fun x y ↦ pathDist m N y < pathDist m N x)
    (fun k x y ↦ by simp [pathDist_coordReflect]) k f v

/-- Coordinate reflection `ρ_k` commutes with `innerAdjOp m N`. -/
theorem reflectOp_comm_innerAdjOp (m N : ℕ) [NeZero m] (k : Fin N) :
    reflectOp m N k ∘ₗ innerAdjOp m N = innerAdjOp m N ∘ₗ reflectOp m N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, innerAdjOp_apply]
  exact reflectOp_comm_filter_adj (fun x y ↦ pathDist m N x < pathDist m N y)
    (fun k x y ↦ by simp [pathDist_coordReflect]) k f v

/-- Coordinate reflection `ρ_k` commutes with `neutralAdjOp m N`. -/
theorem reflectOp_comm_neutralAdjOp (m N : ℕ) [NeZero m] (k : Fin N) :
    reflectOp m N k ∘ₗ neutralAdjOp m N = neutralAdjOp m N ∘ₗ reflectOp m N k := by
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  simp only [LinearMap.comp_apply, reflectOp_apply, neutralAdjOp_apply]
  exact reflectOp_comm_filter_adj (fun x y ↦ pathDist m N y = pathDist m N x)
    (fun k x y ↦ by simp [pathDist_coordReflect]) k f v

/-- Coordinate reflection `ρ_k` commutes with the full adjacency operator `adjOp m N`. -/
theorem reflectOp_comm_adjOp (m N : ℕ) [NeZero m] (k : Fin N) :
    reflectOp m N k ∘ₗ adjOp m N = adjOp m N ∘ₗ reflectOp m N k := by
  rw [adjOp_eq_sum, LinearMap.comp_add, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.add_comp,
    reflectOp_comm_outerAdjOp, reflectOp_comm_innerAdjOp, reflectOp_comm_neutralAdjOp]

end Operators

end Papers.arxiv_2012_11752
