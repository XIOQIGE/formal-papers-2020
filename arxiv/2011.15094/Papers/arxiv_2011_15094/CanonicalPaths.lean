module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Paths, Sinclair's Poincaré Inequality, and Reflected Chains (Section 3)

This module provides the canonical-paths, spectral-gap, and reflected-chain infrastructure used in
Section 3 of Thiago Bergamaschi, *Simulated Quantum Annealing is Efficient on the Spike
Hamiltonian* (`arXiv:2011.15094`):

- `CanonicalPathsOn` and `HasPathCongestionOn`: simple canonical paths connecting all pairs in a
  subset `G` and Sinclair's length-weighted congestion bound `ρ`.
- `two_mul_dirichletForm_eq` and `one_div_congestion_le_spectralGap`: Sinclair's Poincaré
  inequality `ρ⁻¹ ≤ P.spectralGap π` on `Cslib.Probability.MarkovChain`.
- `sum_mul_stepOp_nonneg_of_lazy` and `spectralContraction_le_one_sub_spectralGap_of_lazy`:
  positive semidefiniteness and `λ_* ≤ 1 - γ` for every lazy reversible chain (`1/2 ≤ P x x`).
- `one_le_congestion_of_lazy`: congestion lower bound `1 ≤ ρ` for any lazy chain on `|S| ≥ 2`.
- `condPMF` and `reflectedChain`: the conditioned stationary distribution `π_G` and the reflected
  Markov chain `P_R` on `G`, preserving reversibility and laziness.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Canonical Paths and Sinclair's Congestion -/

/-- Directed edges along a vertex list `[v₀, v₁, …, v_k]`. -/
@[expose] def pathEdges {S : Type*} (l : List S) : List (S × S) :=
  l.zip l.tail

/-- Edge length of a vertex list `[v₀, v₁, …, v_k]`. -/
@[expose] def pathLen {S : Type*} (l : List S) : ℕ :=
  (pathEdges l).length

/-- The empty vertex list has no edges. -/
theorem pathEdges_nil {S : Type*} : pathEdges ([] : List S) = [] := rfl

/-- A singleton vertex list has no edges. -/
theorem pathEdges_singleton {S : Type*} (a : S) : pathEdges [a] = [] := rfl

/-- Directed edges of a vertex list of length at least `2`. -/
theorem pathEdges_cons_cons {S : Type*} (a b : S) (t : List S) :
    pathEdges (a :: b :: t) = (a, b) :: pathEdges (b :: t) := rfl

/-- Edge length equals `(pathEdges l).length`. -/
theorem pathLen_eq_length {S : Type*} (l : List S) : pathLen l = (pathEdges l).length := rfl

/-- Simple canonical paths connecting every pair of vertices inside a finite subset `G`. -/
@[ext]
structure CanonicalPathsOn {S : Type*} (P : Cslib.Probability.MarkovChain S) (G : Finset S) where
  /-- Assigned canonical path from `x` to `y`. -/
  path : S → S → List S
  /-- Every path between `x, y ∈ G` starts at `x`. -/
  head_eq : ∀ x ∈ G, ∀ y ∈ G, (path x y).head? = some x
  /-- Every path between `x, y ∈ G` ends at `y`. -/
  last_eq : ∀ x ∈ G, ∀ y ∈ G, (path x y).getLast? = some y
  /-- Every vertex on a path between `x, y ∈ G` lies in `G`. -/
  mem_sub : ∀ x ∈ G, ∀ y ∈ G, ∀ v ∈ path x y, v ∈ G
  /-- Every directed edge along a path has positive transition probability in `P`. -/
  adj : ∀ x ∈ G, ∀ y ∈ G, ∀ e ∈ pathEdges (path x y), P e.1 e.2 ≠ 0
  /-- Every canonical path is simple (no repeated vertices). -/
  nodup : ∀ x ∈ G, ∀ y ∈ G, (path x y).Nodup

/-- Sinclair's length-weighted congestion bound `ρ` for canonical paths `Γ` on `G` with respect
to `(P, π)`. -/
@[expose] def HasPathCongestionOn {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (π : PMF S) (G : Finset S)
    (Γ : CanonicalPathsOn P G) (ρ : ℝ) : Prop :=
  ∀ u ∈ G, ∀ v ∈ G, u ≠ v → P u v ≠ 0 →
    ∑ x ∈ G, ∑ y ∈ G,
      (if (u, v) ∈ pathEdges (Γ.path x y) then
        (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
      else 0) ≤
      ρ * (π u).toReal * (P u v).toReal

/-- Directed edges of a simple vertex list have no duplicates. -/
theorem pathEdges_nodup {S : Type*} {l : List S} (h : l.Nodup) : (pathEdges l).Nodup := by
  dsimp only [pathEdges]
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.nodup_cons] at h
      simp only [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      have hfst : a ∈ (List.zip (b :: t') t').map Prod.fst :=
        List.mem_map.mpr ⟨(a, b), hmem, rfl⟩
      have hsub : ∀ {xs ys : List S} {z : S}, z ∈ (xs.zip ys).map Prod.fst → z ∈ xs := by
        intro xs ys z hz
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hz
        exact (List.of_mem_zip huv).1
      exact h.1 (hsub hfst)

/-- Every directed edge in a simple vertex list has distinct endpoints. -/
theorem pathEdges_ne_of_nodup {S : Type*} {l : List S} (h : l.Nodup)
    {e : S × S} (he : e ∈ pathEdges l) : e.1 ≠ e.2 := by
  dsimp only [pathEdges] at he
  induction l with
  | nil => simp at he
  | cons a t ih =>
    cases t with
    | nil => simp at he
    | cons b t' =>
      rw [List.nodup_cons] at h
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · intro hab
        dsimp only at hab
        subst hab
        exact h.1 List.mem_cons_self
      · exact ih h.2 he'

/-- Both endpoints of an edge in `pathEdges l` lie in `l`. -/
theorem pathEdges_mem_left_right {S : Type*} {l : List S} {e : S × S}
    (he : e ∈ pathEdges l) : e.1 ∈ l ∧ e.2 ∈ l := by
  dsimp only [pathEdges] at he
  have h := List.of_mem_zip he
  exact ⟨h.1, List.mem_of_mem_tail h.2⟩

/-- Telescoping sum of `f u - f v` along the directed edges of a path from `x` to `y`. -/
theorem telescope_pathEdges {S : Type*} {l : List S} {x y : S}
    (hhead : l.head? = some x) (hlast : l.getLast? = some y) (f : S → ℝ) :
    f x - f y = ((pathEdges l).map fun e ↦ f e.1 - f e.2).sum := by
  dsimp only [pathEdges]
  induction l generalizing x with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons b t' =>
      simp only [List.getLast?_cons_cons] at hlast
      have htail := ih (x := b) rfl hlast
      simp only [List.tail_cons] at htail
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
      linarith

private theorem sq_list_sum_le_length_mul_sum_sq (l : List ℝ) :
    l.sum ^ 2 ≤ (l.length : ℝ) * (l.map fun x ↦ x ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have hcs : 2 * a * t.sum ≤ (t.length : ℝ) * a ^ 2 + (t.map fun x ↦ x ^ 2).sum := by
      clear ih
      induction t with
      | nil => simp
      | cons b t' ih' =>
        simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
        nlinarith [sq_nonneg (a - b)]
    nlinarith [sq_nonneg a]

/-- Cauchy–Schwarz telescoping bound `(f x - f y)^2 ≤ |l| ∑_{(u,v) ∈ l} (f u - f v)^2`. -/
theorem sq_sub_le_pathLen_mul_sum_edges {S : Type*} [DecidableEq S]
    {G : Finset S} {l : List S} {x y : S}
    (hhead : l.head? = some x) (hlast : l.getLast? = some y)
    (hsub : ∀ v ∈ l, v ∈ G) (hnodup : l.Nodup) (f : S → ℝ) :
    (f x - f y) ^ 2 ≤
      (pathLen l : ℝ) *
        ∑ u ∈ G, ∑ v ∈ G, if (u, v) ∈ pathEdges l then (f u - f v) ^ 2 else 0 := by
  rw [telescope_pathEdges hhead hlast f]
  have hcs := sq_list_sum_le_length_mul_sum_sq ((pathEdges l).map fun e ↦ f e.1 - f e.2)
  rw [List.length_map, List.map_map] at hcs
  change _ ≤ (pathLen l : ℝ) * ((pathEdges l).map fun e ↦ (f e.1 - f e.2) ^ 2).sum at hcs
  refine hcs.trans_eq ?_
  congr 1
  have hnodup_e : (pathEdges l).Nodup := pathEdges_nodup hnodup
  rw [← List.sum_toFinset _ hnodup_e]
  have hprod :
      ∑ u ∈ G, ∑ v ∈ G, (if (u, v) ∈ pathEdges l then (f u - f v) ^ 2 else 0) =
        ∑ e ∈ G ×ˢ G, (if e ∈ (pathEdges l).toFinset then (f e.1 - f e.2) ^ 2 else 0) := by
    rw [Finset.sum_product]
    simp only [List.mem_toFinset]
  rw [hprod, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
  exact ⟨fun he ↦ ⟨⟨hsub u (pathEdges_mem_left_right he).1,
    hsub v (pathEdges_mem_left_right he).2⟩, he⟩, fun h ↦ h.2⟩

/-- Explicit edge-sum formula for twice the Dirichlet form of a reversible chain. -/
theorem two_mul_dirichletForm_eq {S : Type*} [Fintype S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (f : S → ℝ) :
    2 * P.dirichletForm π f =
      ∑ u : S, ∑ v : S, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
  rw [hrev.dirichletForm_eq_sub]
  have hexp : ∀ u v : S,
      (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
        (π u).toReal * (P u v).toReal * f u ^ 2 -
          2 * ((π u).toReal * f u * ((P u v).toReal * f v)) +
          (π u).toReal * (P u v).toReal * f v ^ 2 := fun u v ↦ by ring
  have h1 : ∑ u : S, ∑ v : S, (π u).toReal * (P u v).toReal * f u ^ 2 =
      ∑ u : S, (π u).toReal * f u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul]
  have h2 : ∑ u : S, ∑ v : S, (π u).toReal * (P u v).toReal * f v ^ 2 =
      ∑ v : S, (π v).toReal * f v ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [hrev.toReal_mul_eq _ v, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
  have hcross : ∑ u : S, ∑ v : S, 2 * ((π u).toReal * f u * ((P u v).toReal * f v)) =
      2 * ∑ u : S, (π u).toReal * f u * P.stepOp f u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, Cslib.Probability.MarkovChain.stepOp_apply, ← Finset.mul_sum]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, hcross]
  ring

/-- **Sinclair's Poincaré inequality** via canonical paths on `Finset.univ`:
if a reversible chain `(P, π)` has canonical paths `Γ` achieving congestion `ρ > 0`, then
`ρ⁻¹ ≤ P.spectralGap π`. -/
theorem one_div_congestion_le_spectralGap {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0)
    {Γ : CanonicalPathsOn P Finset.univ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcong : HasPathCongestionOn P π Finset.univ Γ ρ) :
    ρ⁻¹ ≤ P.spectralGap π := by
  rw [Cslib.Probability.MarkovChain.le_spectralGap_iff hπ]
  intro f hmean
  rw [inv_mul_le_iff₀ hρ]
  have hvar :
      2 * ∑ x : S, (π x).toReal * f x ^ 2 =
        ∑ x : S, ∑ y : S, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 := by
    have hexp : ∀ x y : S,
        (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
          (π x).toReal * f x ^ 2 * (π y).toReal -
            2 * ((π x).toReal * f x) * ((π y).toReal * f y) +
            (π x).toReal * ((π y).toReal * f y ^ 2) := fun x y ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal π, hmean]
    ring
  have hdir := two_mul_dirichletForm_eq hrev f
  have hbound :
      ∑ x : S, ∑ y : S, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 ≤
        ρ * ∑ u : S, ∑ v : S, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
    calc ∑ x : S, ∑ y : S, (π x).toReal * (π y).toReal * (f x - f y) ^ 2
        ≤ ∑ x : S, ∑ y : S, (π x).toReal * (π y).toReal *
            ((pathLen (Γ.path x y) : ℝ) *
              ∑ u : S, ∑ v : S,
                if (u, v) ∈ pathEdges (Γ.path x y) then (f u - f v) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (sq_sub_le_pathLen_mul_sum_edges (Γ.head_eq x (Finset.mem_univ x) y (Finset.mem_univ y))
              (Γ.last_eq x (Finset.mem_univ x) y (Finset.mem_univ y))
              (Γ.mem_sub x (Finset.mem_univ x) y (Finset.mem_univ y))
              (Γ.nodup x (Finset.mem_univ x) y (Finset.mem_univ y)) f)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = ∑ u : S, ∑ v : S,
            (∑ x : S, ∑ y : S,
              if (u, v) ∈ pathEdges (Γ.path x y) then
                (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
              else 0) * (f u - f v) ^ 2 := by
          have hstep : ∀ x y : S,
              (π x).toReal * (π y).toReal *
                ((pathLen (Γ.path x y) : ℝ) *
                  ∑ u : S, ∑ v : S,
                    if (u, v) ∈ pathEdges (Γ.path x y) then (f u - f v) ^ 2 else 0) =
                ∑ u : S, ∑ v : S,
                  (if (u, v) ∈ pathEdges (Γ.path x y) then
                    (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
                  else 0) * (f u - f v) ^ 2 := by
            intro x y
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
          simp_rw [hstep]
          refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp_rw [← Finset.sum_mul]
      _ ≤ ∑ u : S, ∑ v : S, (ρ * (π u).toReal * (P u v).toReal) * (f u - f v) ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          by_cases huv : u = v
          · subst huv; rw [sub_self]; norm_num
          · by_cases hP : P u v = 0
            · have hzero : ∀ x y : S, (u, v) ∉ pathEdges (Γ.path x y) := fun x y hmem ↦
                Γ.adj x (Finset.mem_univ x) y (Finset.mem_univ y) (u, v) hmem hP
              have hsum0 :
                  ∑ x : S, ∑ y : S,
                    (if (u, v) ∈ pathEdges (Γ.path x y) then
                      (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
                    else 0) = 0 := by
                refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
                rw [ite_eq_right (hzero x y)]
              rw [hsum0, zero_mul]
              exact mul_nonneg (mul_nonneg (mul_nonneg hρ.le ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right
                (hcong u (Finset.mem_univ u) v (Finset.mem_univ v) huv hP) (sq_nonneg _)
      _ = ρ * ∑ u : S, ∑ v : S, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [← hvar, ← hdir] at hbound
  linarith

/-! ### Laziness, Spectral Contraction, and Congestion Lower Bound -/

/-- Any lazy reversible chain (`∀ x, 1 / 2 ≤ P x x`) is positive semidefinite on `L²(π)`:
`0 ≤ ⟨f, P f⟩_π`. -/
theorem sum_mul_stepOp_nonneg_of_lazy {S : Type*} [Fintype S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x) (f : S → ℝ) :
    0 ≤ ∑ x : S, (π x).toReal * f x * P.stepOp f x := by
  classical
  have hterm :
      2 * ∑ x : S, (π x).toReal * f x * P.stepOp f x =
        2 * (∑ x : S, (π x).toReal * (2 * (P x x).toReal - 1) * f x ^ 2) +
          ∑ x : S, ∑ y ∈ Finset.univ.erase x,
            (π x).toReal * (P x y).toReal * (f x + f y) ^ 2 := by
    have hsum_P : ∀ x : S,
        ∑ y ∈ Finset.univ.erase x, (P x y).toReal = 1 - (P x x).toReal := by
      intro x
      have h1 := Cslib.Probability.PMF.sum_toReal (P x)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1
      linarith
    have hstep : ∀ x : S,
        (π x).toReal * f x * P.stepOp f x =
          (π x).toReal * (P x x).toReal * f x ^ 2 +
            ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * f x * f y := by
      intro x
      rw [Cslib.Probability.MarkovChain.stepOp_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x), mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hexp :
        ∑ x : S, ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * (f x + f y) ^ 2 =
          2 * ∑ x : S, (π x).toReal * (1 - (P x x).toReal) * f x ^ 2 +
            2 * ∑ x : S, ∑ y ∈ Finset.univ.erase x,
              (π x).toReal * (P x y).toReal * f x * f y := by
      have hsplit : ∀ x y : S,
          (π x).toReal * (P x y).toReal * (f x + f y) ^ 2 =
            (π x).toReal * (P x y).toReal * f x ^ 2 +
              2 * ((π x).toReal * (P x y).toReal * f x * f y) +
              (π x).toReal * (P x y).toReal * f y ^ 2 := fun x y ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 :
          ∑ x : S, ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * f x ^ 2 =
            ∑ x : S, (π x).toReal * (1 - (P x x).toReal) * f x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hfac :
            ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * f x ^ 2 =
              (π x).toReal * (∑ y ∈ Finset.univ.erase x, (P x y).toReal) * f x ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, hsum_P x]
      have h2 :
          ∑ x : S, ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * f y ^ 2 =
            ∑ y : S, (π y).toReal * (1 - (P y y).toReal) * f y ^ 2 := by
        have hcomm :
            ∑ x : S, ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * f y ^ 2 =
              ∑ x : S, ∑ y : S,
                if y ≠ x then (π x).toReal * (P x y).toReal * f y ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext y; simp
        rw [hcomm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hrew :
            ∑ x : S, (if y ≠ x then (π x).toReal * (P x y).toReal * f y ^ 2 else 0) =
              ∑ x ∈ Finset.univ.erase y, (π y).toReal * (P y x).toReal * f y ^ 2 := by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun x : S ↦ y ≠ x) = Finset.univ.erase y := by
            ext x; simp [ne_comm]
          rw [hf]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hrev.toReal_mul_eq x y]
        rw [hrew]
        have hfac :
            ∑ x ∈ Finset.univ.erase y, (π y).toReal * (P y x).toReal * f y ^ 2 =
              (π y).toReal * (∑ x ∈ Finset.univ.erase y, (P y x).toReal) * f y ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac, hsum_P y]
      rw [h1, h2]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [hexp]
    have hdiag :
        2 * ∑ x : S, (π x).toReal * (2 * (P x x).toReal - 1) * f x ^ 2 +
          2 * ∑ x : S, (π x).toReal * (1 - (P x x).toReal) * f x ^ 2 =
        2 * ∑ x : S, (π x).toReal * (P x x).toReal * f x ^ 2 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hdiag_nn : 0 ≤ ∑ x : S, (π x).toReal * (2 * (P x x).toReal - 1) * f x ^ 2 := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    have hhalf : (1 / 2 : ℝ) ≤ (P x x).toReal := by
      have hle := ENNReal.toReal_mono (PMF.apply_ne_top (P x) x) (hlazy x)
      simpa using hle
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by linarith)) (sq_nonneg _)
  have hoff_nn :
      0 ≤ ∑ x : S, ∑ y ∈ Finset.univ.erase x, (π x).toReal * (P x y).toReal * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)
  linarith

/-- For any lazy reversible chain (`∀ x, 1 / 2 ≤ P x x`) on a nontrivial state space with
strictly positive `π`, the spectral contraction satisfies `P.spectralContraction π ≤ 1 - γ`. -/
theorem spectralContraction_le_one_sub_spectralGap_of_lazy {S : Type*} [Fintype S] [Nontrivial S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (hπ : ∀ x, π x ≠ 0) (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x) :
    P.spectralContraction π ≤ 1 - P.spectralGap π := by
  classical
  have hgap_le_one : P.spectralGap π ≤ 1 := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne S
    have ha : 0 < (π a).toReal := ENNReal.toReal_pos (hπ a) (π.apply_ne_top a)
    have hb : 0 < (π b).toReal := ENNReal.toReal_pos (hπ b) (π.apply_ne_top b)
    let f₀ : S → ℝ := fun x ↦
      (if x = a then (π a).toReal⁻¹ else 0) - if x = b then (π b).toReal⁻¹ else 0
    have hmean : ∑ x : S, (π x).toReal * f₀ x = 0 := by
      have hsa : ∑ x : S, (π x).toReal * (if x = a then (π a).toReal⁻¹ else 0) = 1 := by
        simp [mul_ite, ha.ne']
      have hsb : ∑ x : S, (π x).toReal * (if x = b then (π b).toReal⁻¹ else 0) = 1 := by
        simp [mul_ite, hb.ne']
      simp_rw [f₀, mul_sub, Finset.sum_sub_distrib, hsa, hsb, sub_self]
    have hvar_pos : 0 < ∑ x : S, (π x).toReal * f₀ x ^ 2 := by
      refine Finset.sum_pos' (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        ⟨a, Finset.mem_univ a, mul_pos ha (sq_pos_iff.mpr ?_)⟩
      simp [f₀, hab, ha.ne']
    have hpoinc := P.spectralGap_mul_le_dirichletForm π f₀
    rw [hmean] at hpoinc
    simp only [sub_zero] at hpoinc
    have hdir_le : P.dirichletForm π f₀ ≤ ∑ x : S, (π x).toReal * f₀ x ^ 2 := by
      rw [hrev.dirichletForm_eq_sub]
      linarith [sum_mul_stepOp_nonneg_of_lazy hrev hlazy f₀]
    nlinarith
  rw [hrev.spectralContraction_le_iff_abs_sum_mul_stepOp_le (by linarith)]
  intro f hmean
  rw [abs_of_nonneg (sum_mul_stepOp_nonneg_of_lazy hrev hlazy f)]
  have hpoinc := P.spectralGap_mul_le_dirichletForm π f
  rw [hmean] at hpoinc
  simp only [sub_zero] at hpoinc
  have hsub := hrev.dirichletForm_eq_sub f
  linarith

/-- Any lazy Markov chain on a nontrivial state space has canonical-path congestion `ρ ≥ 1`. -/
theorem one_le_congestion_of_lazy {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S} (hπ : ∀ x, π x ≠ 0)
    (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x)
    {Γ : CanonicalPathsOn P Finset.univ} {ρ : ℝ}
    (hcong : HasPathCongestionOn P π Finset.univ Γ ρ) :
    1 ≤ ρ := by
  have hcard : 2 ≤ Fintype.card S := Fintype.one_lt_card
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ (fun x : S ↦ (π x).toReal)
    Finset.univ_nonempty
  have hx₀_le_half : (π x₀).toReal ≤ 1 / 2 := by
    have hsum : ∑ x : S, (π x).toReal = 1 := Cslib.Probability.PMF.sum_toReal π
    have hlb : (Fintype.card S : ℝ) * (π x₀).toReal ≤ ∑ x : S, (π x).toReal := by
      calc (Fintype.card S : ℝ) * (π x₀).toReal
          = ∑ _x : S, (π x₀).toReal := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x : S, (π x).toReal := Finset.sum_le_sum fun x _ ↦ hx₀_min x (Finset.mem_univ x)
    have hcard_r : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard
    nlinarith [ENNReal.toReal_nonneg (a := π x₀)]
  have hx₀_pos : 0 < (π x₀).toReal := ENNReal.toReal_pos (hπ x₀) (π.apply_ne_top x₀)
  have hfirst_edge : ∀ y : S, y ≠ x₀ →
      ∃ v ∈ Finset.univ.erase x₀,
        (x₀, v) ∈ pathEdges (Γ.path x₀ y) ∧ 1 ≤ pathLen (Γ.path x₀ y) := by
    intro y hy
    have hhead := Γ.head_eq x₀ (Finset.mem_univ x₀) y (Finset.mem_univ y)
    have hlast := Γ.last_eq x₀ (Finset.mem_univ x₀) y (Finset.mem_univ y)
    have hnd := Γ.nodup x₀ (Finset.mem_univ x₀) y (Finset.mem_univ y)
    cases hl : Γ.path x₀ y with
    | nil => simp [hl] at hhead
    | cons a t =>
      rw [hl] at hhead hlast hnd
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd hlast.symm hy
      | cons v t' =>
        refine ⟨v, ?_, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rw [List.nodup_cons] at hnd
          intro hv
          subst hv
          exact hnd.1 List.mem_cons_self
        · simp [pathEdges]
        · simp [pathLen, pathEdges]
  have hsum_out :
      (π x₀).toReal * (1 - (π x₀).toReal) ≤
        ∑ v ∈ Finset.univ.erase x₀,
          ∑ x : S, ∑ y : S,
            (if (x₀, v) ∈ pathEdges (Γ.path x y) then
              (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0) := by
    have hlhs :
        (π x₀).toReal * (1 - (π x₀).toReal) =
          ∑ y ∈ Finset.univ.erase x₀, (π x₀).toReal * (π y).toReal := by
      rw [← Finset.mul_sum]
      congr 1
      have h1 := Cslib.Probability.PMF.sum_toReal π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h1
      linarith
    rw [hlhs]
    calc ∑ y ∈ Finset.univ.erase x₀, (π x₀).toReal * (π y).toReal
        ≤ ∑ y ∈ Finset.univ.erase x₀,
            ∑ v ∈ Finset.univ.erase x₀,
              (if (x₀, v) ∈ pathEdges (Γ.path x₀ y) then
                (π x₀).toReal * (π y).toReal * (pathLen (Γ.path x₀ y) : ℝ)
              else 0) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          obtain ⟨v, hv, hedge, hlen⟩ := hfirst_edge y (Finset.ne_of_mem_erase hy)
          have h1 : (π x₀).toReal * (π y).toReal ≤
              (if (x₀, v) ∈ pathEdges (Γ.path x₀ y) then
                (π x₀).toReal * (π y).toReal * (pathLen (Γ.path x₀ y) : ℝ)
              else 0) := by
            rw [ite_eq_left hedge]
            have hlen_r : (1 : ℝ) ≤ (pathLen (Γ.path x₀ y) : ℝ) := by exact_mod_cast hlen
            have hnn : 0 ≤ (π x₀).toReal * (π y).toReal :=
              mul_nonneg (ENNReal.toReal_nonneg (a := π x₀)) (ENNReal.toReal_nonneg (a := π y))
            nlinarith
          exact h1.trans (Finset.single_le_sum
            (f := fun w ↦ if (x₀, w) ∈ pathEdges (Γ.path x₀ y) then
              (π x₀).toReal * (π y).toReal * (pathLen (Γ.path x₀ y) : ℝ)
            else 0)
            (fun w _ ↦ by
              split_ifs
              · positivity
              · exact le_rfl) hv)
      _ = ∑ v ∈ Finset.univ.erase x₀, ∑ y ∈ Finset.univ.erase x₀,
            (if (x₀, v) ∈ pathEdges (Γ.path x₀ y) then
              (π x₀).toReal * (π y).toReal * (pathLen (Γ.path x₀ y) : ℝ)
            else 0) := Finset.sum_comm
      _ ≤ ∑ v ∈ Finset.univ.erase x₀, ∑ x : S, ∑ y : S,
            (if (x₀, v) ∈ pathEdges (Γ.path x y) then
              (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          refine le_trans ?_ (Finset.single_le_sum (f := fun x ↦ ∑ y : S,
            if (x₀, v) ∈ pathEdges (Γ.path x y) then
              (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0) (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity)
            (Finset.mem_univ x₀))
          exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ by split_ifs <;> positivity
  have hsum_cap :
      ∑ v ∈ Finset.univ.erase x₀,
        ∑ x : S, ∑ y : S,
          (if (x₀, v) ∈ pathEdges (Γ.path x y) then
            (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
          else 0) ≤
        ρ * (π x₀).toReal * (1 - (P x₀ x₀).toReal) := by
    have hstep : ∀ v ∈ Finset.univ.erase x₀,
        ∑ x : S, ∑ y : S,
          (if (x₀, v) ∈ pathEdges (Γ.path x y) then
            (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
          else 0) ≤
          ρ * (π x₀).toReal * (P x₀ v).toReal := by
      intro v hv
      by_cases hP : P x₀ v = 0
      · have hzero : ∀ x y : S, (x₀, v) ∉ pathEdges (Γ.path x y) := fun x y hmem ↦
          Γ.adj x (Finset.mem_univ x) y (Finset.mem_univ y) (x₀, v) hmem hP
        have hs0 : ∑ x : S, ∑ y : S,
            (if (x₀, v) ∈ pathEdges (Γ.path x y) then
              (π x).toReal * (π y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right (hzero x y)
        rw [hs0, hP, ENNReal.toReal_zero, mul_zero]
      · exact hcong x₀ (Finset.mem_univ x₀) v (Finset.mem_univ v)
          (Finset.ne_of_mem_erase hv).symm hP
    calc _ ≤ ∑ v ∈ Finset.univ.erase x₀, ρ * (π x₀).toReal * (P x₀ v).toReal :=
            Finset.sum_le_sum hstep
      _ = ρ * (π x₀).toReal * ∑ v ∈ Finset.univ.erase x₀, (P x₀ v).toReal := by
            rw [← Finset.mul_sum]
      _ = ρ * (π x₀).toReal * (1 - (P x₀ x₀).toReal) := by
            have h1 := Cslib.Probability.PMF.sum_toReal (P x₀)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h1
            congr 1; linarith
  have hP_half : (1 / 2 : ℝ) ≤ (P x₀ x₀).toReal := by
    simpa using ENNReal.toReal_mono (PMF.apply_ne_top (P x₀) x₀) (hlazy x₀)
  have hP_le_one : (P x₀ x₀).toReal ≤ 1 := by
    have h1 := Cslib.Probability.PMF.sum_toReal (P x₀)
    have hle := Finset.single_le_sum (f := fun y ↦ (P x₀ y).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x₀)
    linarith
  have hcomb : (π x₀).toReal * (1 - (π x₀).toReal) ≤ ρ * (π x₀).toReal * (1 - (P x₀ x₀).toReal) :=
    hsum_out.trans hsum_cap
  have hρ_nonneg : 0 ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hpos_l : 0 < (π x₀).toReal * (1 - (π x₀).toReal) := by nlinarith
    have hle_r : ρ * (π x₀).toReal * (1 - (P x₀ x₀).toReal) ≤ 0 := by
      have : 0 ≤ (π x₀).toReal * (1 - (P x₀ x₀).toReal) := by nlinarith
      nlinarith
    linarith
  have h1 : (π x₀).toReal * (1 / 2) ≤ (π x₀).toReal * (1 - (π x₀).toReal) :=
    mul_le_mul_of_nonneg_left (by linarith) hx₀_pos.le
  have h2 : ρ * (π x₀).toReal * (1 - (P x₀ x₀).toReal) ≤ ρ * (π x₀).toReal * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ_nonneg hx₀_pos.le)
  have h3 : (π x₀).toReal * (1 / 2) ≤ ρ * (π x₀).toReal * (1 / 2) := (h1.trans hcomb).trans h2
  nlinarith

/-! ### Conditioned Distribution and Reflected Chain -/

/-- Conditioned stationary distribution `π_G(x) = π(x) / π(G)` on the subtype `G`. -/
noncomputable def condPMF {S : Type*} (π : PMF S) (G : Finset S)
    (hG : 0 < ∑ x ∈ G, (π x).toReal) : PMF {x // x ∈ G} :=
  PMF.ofFintype (fun x : {x // x ∈ G} ↦ ENNReal.ofReal ((π x.1).toReal / ∑ y ∈ G, (π y).toReal)) <|
    by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hG.le),
        ← Finset.sum_div]
      have hsum : ∑ x : {x // x ∈ G}, (π x.1).toReal = ∑ y ∈ G, (π y).toReal :=
        Finset.sum_coe_sort G fun y ↦ (π y).toReal
      rw [hsum, div_self hG.ne', ENNReal.ofReal_one]

/-- Real probability value of the conditioned distribution `condPMF π G hG`. -/
theorem condPMF_apply_toReal {S : Type*} (π : PMF S) (G : Finset S)
    (hG : 0 < ∑ x ∈ G, (π x).toReal) (x : {x // x ∈ G}) :
    (condPMF π G hG x).toReal = (π x.1).toReal / ∑ y ∈ G, (π y).toReal := by
  rw [condPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hG.le)]

private theorem reflectedChain_sum_one {S : Type*} [Fintype S] [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (x : {x // x ∈ G}) :
    ∑ y : {x // x ∈ G},
      (if y = x then P x.1 x.1 + ∑ b ∈ Finset.univ \ G, P x.1 b else P x.1 y.1) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ite_eq_left rfl]
  have hrest :
      ∑ y ∈ Finset.univ.erase x,
        (if y = x then P x.1 x.1 + ∑ b ∈ Finset.univ \ G, P x.1 b else P x.1 y.1) =
      ∑ y ∈ Finset.univ.erase x, P x.1 y.1 :=
    Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.ne_of_mem_erase hy)
  rw [hrest, add_right_comm, Finset.add_sum_erase _ (fun y : {x // x ∈ G} ↦ P x.1 y.1)
    (Finset.mem_univ x)]
  have hGsum : ∑ y : {x // x ∈ G}, P x.1 y.1 = ∑ y ∈ G, P x.1 y :=
    Finset.sum_coe_sort G fun y ↦ P x.1 y
  have hcompl : Finset.univ \ G = Gᶜ := by ext y; simp
  rw [hGsum, hcompl, Finset.sum_add_sum_compl G (fun y ↦ P x.1 y)]
  have hts := (P x.1).tsum_coe
  rwa [tsum_fintype] at hts

/-- Reflected Markov chain `P_R` on `G`: keeps off-diagonal transitions inside `G` and adds the
escape probability `P(x, B)` to the diagonal `P_R(x, x)`. -/
noncomputable def reflectedChain {S : Type*} [Fintype S] [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) :
    Cslib.Probability.MarkovChain {x // x ∈ G} where
  step x :=
    PMF.ofFintype
      (fun y : {x // x ∈ G} ↦
        if y = x then P x.1 x.1 + ∑ b ∈ Finset.univ \ G, P x.1 b else P x.1 y.1)
      (reflectedChain_sum_one P G x)

/-- Off-diagonal transition probability of `reflectedChain P G`. -/
theorem reflectedChain_apply_ne {S : Type*} [Fintype S] [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S)
    {x y : {x // x ∈ G}} (hxy : x ≠ y) :
    reflectedChain P G x y = P x.1 y.1 := by
  change PMF.ofFintype _ (reflectedChain_sum_one P G x) y = _
  rw [PMF.ofFintype_apply, ite_eq_right hxy.symm]

/-- Diagonal transition probability of `reflectedChain P G`. -/
theorem reflectedChain_apply_self {S : Type*} [Fintype S] [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (x : {x // x ∈ G}) :
    reflectedChain P G x x = P x.1 x.1 + ∑ b ∈ Finset.univ \ G, P x.1 b := by
  change PMF.ofFintype _ (reflectedChain_sum_one P G x) x = _
  rw [PMF.ofFintype_apply, ite_eq_left rfl]

/-- Reversibility is preserved by restricting and reflecting a reversible chain onto `G`. -/
theorem reflectedChain_isReversible {S : Type*} [Fintype S] [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S} (hrev : P.IsReversible π)
    (G : Finset S) (hG : 0 < ∑ x ∈ G, (π x).toReal) :
    (reflectedChain P G).IsReversible (condPMF π G hG) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rw [reflectedChain_apply_ne P G hxy, reflectedChain_apply_ne P G hxy.symm]
  have hx : condPMF π G hG x = ENNReal.ofReal ((π x.1).toReal / ∑ z ∈ G, (π z).toReal) := by
    rw [condPMF, PMF.ofFintype_apply]
  have hy : condPMF π G hG y = ENNReal.ofReal ((π y.1).toReal / ∑ z ∈ G, (π z).toReal) := by
    rw [condPMF, PMF.ofFintype_apply]
  rw [hx, hy, ENNReal.ofReal_div_of_pos hG, ENNReal.ofReal_div_of_pos hG,
    ENNReal.ofReal_toReal (π.apply_ne_top x.1), ENNReal.ofReal_toReal (π.apply_ne_top y.1),
    div_eq_mul_inv, div_eq_mul_inv]
  calc π x.1 * (ENNReal.ofReal (∑ z ∈ G, (π z).toReal))⁻¹ * P x.1 y.1
      = (π x.1 * P x.1 y.1) * (ENNReal.ofReal (∑ z ∈ G, (π z).toReal))⁻¹ := by
        rw [mul_right_comm]
    _ = (π y.1 * P y.1 x.1) * (ENNReal.ofReal (∑ z ∈ G, (π z).toReal))⁻¹ := by
        rw [hrev x.1 y.1]
    _ = π y.1 * (ENNReal.ofReal (∑ z ∈ G, (π z).toReal))⁻¹ * P y.1 x.1 := by
        rw [mul_right_comm]

/-- Laziness is preserved by passing to `reflectedChain P G`. -/
theorem half_le_reflectedChain_self {S : Type*} [Fintype S] [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x)
    (G : Finset S) (x : {x // x ∈ G}) :
    (2 : ℝ≥0∞)⁻¹ ≤ reflectedChain P G x x := by
  rw [reflectedChain_apply_self]
  exact le_trans (hlazy x.1) le_self_add

end Papers.arxiv_2011_15094
