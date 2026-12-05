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

public import Papers.arxiv_2011_15094.CanonicalPaths
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Most-Paths Comparison Method (Section 3, Theorem 3.1)

This module formalizes the repaired Crosson–Harrow Most-Paths comparison method from Section 3
(Theorem 3.1, `main.tex:243-249`, attributed to Crosson–Harrow 2016) of
Thiago Bergamaschi, *Simulated Quantum Annealing is Efficient on the Spike Hamiltonian*
(`arXiv:2011.15094`). See `MostPathsCounterexample.lean` for the 7-state refutation of the
literal copying typo `π(Ω_G) ≥ 1 - 3 a² ρ̃ θ π(Ω_θ)` in `main.tex:243`.

- `omegaThetaSet`: the low-ratio bad set `Ω_θ = {x : π(x) ≤ θ π̃(x)}`.
- `most_paths_comparison_two_hop`: produces `G ⊆ Ω \ Ω_θ` with
  `π(G) ≥ 1 - π(Ω_θ) - 3 a² ρ̃ π̃(Ω_θ)` and the two-hop Poincaré inequality over edges in
  `Ω \ Ω_θ` with constant `12 R a² ρ̃ θ⁻¹ ≤ 16 R a² ρ̃ θ⁻¹`.
- `most_paths_comparison_pruned_conductance`: submodular conductance pruning of `Ω \ Ω_θ` yielding
  a single subset `G' ⊆ Ω \ Ω_θ` with `π(G') ≥ 1 - π(Ω_θ) - 6 a² ρ̃ π̃(Ω_θ)` whose internal cut
  conductance satisfies `Q(S, G' \ S) ≥ (1 / (16 ρ₀)) π(S)` for every `S ⊆ G'` with
  `π(S) ≤ π(G') / 2`.
- `most_paths_comparison_witness`: concrete non-degenerate 3-state witness inhabiting all
  hypotheses of the repaired theorems.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Low-Ratio Set and Path-Hitting Bounds -/

/-- The low-ratio bad set `Ω_θ = {x ∈ Ω : π(x) ≤ θ π̃(x)}` (`main.tex:243`). -/
noncomputable def omegaThetaSet {S : Type*} [Fintype S]
    (π πtilde : PMF S) (θ : ℝ) : Finset S := by
  classical
  exact Finset.univ.filter fun x ↦ (π x).toReal ≤ θ * (πtilde x).toReal

/-- Membership characterization for `omegaThetaSet`. -/
theorem mem_omegaThetaSet {S : Type*} [Fintype S] {π πtilde : PMF S} {θ : ℝ} {x : S} :
    x ∈ omegaThetaSet π πtilde θ ↔ (π x).toReal ≤ θ * (πtilde x).toReal := by
  classical
  simp [omegaThetaSet]

private theorem sum_inter_add_sum_sdiff {S : Type*} [DecidableEq S]
    (A B : Finset S) (f : S → ℝ) :
    (∑ x ∈ A ∩ B, f x) + ∑ x ∈ A \ B, f x = ∑ x ∈ A, f x := by
  have hunion : A ∩ B ∪ A \ B = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)), hunion]

private theorem exists_entering_edge_of_hits {S : Type*} {B : Finset S} {l : List S} {x : S}
    (hhead : l.head? = some x) (hx : x ∉ B) (hhit : ∃ v ∈ l, v ∈ B) :
    ∃ e ∈ pathEdges l, e.1 ∉ B ∧ e.2 ∈ B := by
  induction l generalizing x with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨v, hv_mem, hv_B⟩ := hhit
    rcases List.mem_cons.mp hv_mem with rfl | hv_t
    · exact absurd hv_B hx
    · cases t with
      | nil => simp at hv_t
      | cons b t' =>
        by_cases hb : b ∈ B
        · exact ⟨(a, b), by rw [pathEdges_cons_cons]; exact List.mem_cons_self, hx, hb⟩
        · obtain ⟨e, he_in, he1, he2⟩ := ih rfl hb ⟨v, hv_t, hv_B⟩
          exact ⟨e, List.mem_cons_of_mem (a, b) he_in, he1, he2⟩

private theorem sum_pi_hitting_le {S : Type*} [Fintype S] [DecidableEq S]
    {Ptilde : Cslib.Probability.MarkovChain S} {π πtilde : PMF S}
    (hrev_tilde : Ptilde.IsReversible πtilde)
    {a : ℝ} (ha_nn : 0 ≤ a) (ha : ∀ x : S, (π x).toReal ≤ a * (πtilde x).toReal)
    {Γ : CanonicalPathsOn Ptilde Finset.univ} {ρtilde : ℝ} (hρ_nn : 0 ≤ ρtilde)
    (hcong : HasPathCongestionOn Ptilde πtilde Finset.univ Γ ρtilde)
    (B : Finset S) :
    ∑ x ∈ Finset.univ \ B, ∑ y : S,
      (if ∃ v ∈ Γ.path x y, v ∈ B then (π x).toReal * (π y).toReal else 0) ≤
      a ^ 2 * ρtilde * ∑ v ∈ B, (πtilde v).toReal := by
  classical
  have hterm_le : ∀ x ∈ Finset.univ \ B, ∀ y : S,
      (if ∃ v ∈ Γ.path x y, v ∈ B then (π x).toReal * (π y).toReal else 0) ≤
        a ^ 2 * ∑ v ∈ B, ∑ u ∈ Finset.univ.erase v,
          if (u, v) ∈ pathEdges (Γ.path x y) then
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
          else 0 := by
    intro x hx y
    by_cases hhit : ∃ v ∈ Γ.path x y, v ∈ B
    · rw [ite_eq_left hhit]
      have hx_not : x ∉ B := (Finset.mem_sdiff.mp hx).2
      obtain ⟨e, he_in, _, he2⟩ :=
        exists_entering_edge_of_hits (Γ.head_eq x (Finset.mem_univ x) y (Finset.mem_univ y))
          hx_not hhit
      have hne : e.1 ≠ e.2 := pathEdges_ne_of_nodup
        (Γ.nodup x (Finset.mem_univ x) y (Finset.mem_univ y)) he_in
      have hlen1 : (1 : ℝ) ≤ (pathLen (Γ.path x y) : ℝ) := by
        have hpos : 1 ≤ (pathEdges (Γ.path x y)).length := List.length_pos_of_mem he_in
        exact_mod_cast hpos
      have hprod_le : (π x).toReal * (π y).toReal ≤
          a ^ 2 * ((πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)) := by
        have h1 : (π x).toReal * (π y).toReal ≤
            (a * (πtilde x).toReal) * (a * (πtilde y).toReal) :=
          mul_le_mul (ha x) (ha y) ENNReal.toReal_nonneg (mul_nonneg ha_nn ENNReal.toReal_nonneg)
        have h2 : (πtilde x).toReal * (πtilde y).toReal ≤
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ) := by
          have hnn : 0 ≤ (πtilde x).toReal * (πtilde y).toReal :=
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          nlinarith
        have h3 : (a * (πtilde x).toReal) * (a * (πtilde y).toReal) =
            a ^ 2 * ((πtilde x).toReal * (πtilde y).toReal) := by ring
        rw [h3] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg a))
      refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a))
      have hsingle_u :
          (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ) ≤
            ∑ u ∈ Finset.univ.erase e.2,
              if (u, e.2) ∈ pathEdges (Γ.path x y) then
                (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
              else 0 := by
        have he_mem : e.1 ∈ Finset.univ.erase e.2 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        have hval :
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ) =
              if (e.1, e.2) ∈ pathEdges (Γ.path x y) then
                (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
              else 0 := (ite_eq_left he_in).symm
        exact le_trans (le_of_eq hval) (Finset.single_le_sum
          (f := fun u ↦ if (u, e.2) ∈ pathEdges (Γ.path x y) then
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) he_mem)
      exact hsingle_u.trans (Finset.single_le_sum
        (f := fun v ↦ ∑ u ∈ Finset.univ.erase v,
          if (u, v) ∈ pathEdges (Γ.path x y) then
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ) else 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) he2)
    · rw [ite_eq_right hhit]
      exact mul_nonneg (sq_nonneg a)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  calc ∑ x ∈ Finset.univ \ B, ∑ y : S,
          (if ∃ v ∈ Γ.path x y, v ∈ B then (π x).toReal * (π y).toReal else 0)
      ≤ ∑ x ∈ Finset.univ \ B, ∑ y : S,
          a ^ 2 * ∑ v ∈ B, ∑ u ∈ Finset.univ.erase v,
            if (u, v) ∈ pathEdges (Γ.path x y) then
              (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0 :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y _ ↦ hterm_le x hx y
    _ ≤ ∑ x : S, ∑ y : S,
          a ^ 2 * ∑ v ∈ B, ∑ u ∈ Finset.univ.erase v,
            if (u, v) ∈ pathEdges (Γ.path x y) then
              (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (sq_nonneg a)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    _ = a ^ 2 * ∑ v ∈ B, ∑ u ∈ Finset.univ.erase v,
          ∑ x : S, ∑ y : S,
            if (u, v) ∈ pathEdges (Γ.path x y) then
              (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
            else 0 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
    _ ≤ a ^ 2 * ∑ v ∈ B, ∑ u ∈ Finset.univ.erase v,
          ρtilde * (πtilde u).toReal * (Ptilde u v).toReal := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u hu ↦
          ?_) (sq_nonneg a)
        by_cases hP : Ptilde u v = 0
        · have hzero : ∀ x y : S, (u, v) ∉ pathEdges (Γ.path x y) := fun x y hm ↦
            Γ.adj x (Finset.mem_univ x) y (Finset.mem_univ y) (u, v) hm hP
          have hs0 : ∑ x : S, ∑ y : S,
              (if (u, v) ∈ pathEdges (Γ.path x y) then
                (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
              else 0) = 0 :=
            Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right (hzero x y)
          rw [hs0, hP, ENNReal.toReal_zero, mul_zero]
        · exact hcong u (Finset.mem_univ u) v (Finset.mem_univ v) (Finset.ne_of_mem_erase hu) hP
    _ ≤ a ^ 2 * (ρtilde * ∑ v ∈ B, (πtilde v).toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hrew :
            ∑ u ∈ Finset.univ.erase v, ρtilde * (πtilde u).toReal * (Ptilde u v).toReal =
              ρtilde * (πtilde v).toReal * ∑ u ∈ Finset.univ.erase v, (Ptilde v u).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [mul_assoc, hrev_tilde.toReal_mul_eq u v, ← mul_assoc]
        rw [hrew]
        have hle1 : ∑ u ∈ Finset.univ.erase v, (Ptilde v u).toReal ≤ 1 := by
          calc ∑ u ∈ Finset.univ.erase v, (Ptilde v u).toReal
              ≤ ∑ u : S, (Ptilde v u).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
            _ = 1 := Cslib.Probability.PMF.sum_toReal (Ptilde v)
        have hnn : 0 ≤ ρtilde * (πtilde v).toReal := mul_nonneg hρ_nn ENNReal.toReal_nonneg
        nlinarith
    _ = a ^ 2 * ρtilde * ∑ v ∈ B, (πtilde v).toReal := by ring

/-! ### Repaired Theorem 3.1: Two-Hop Comparison and Pruned Internal Conductance -/

/-- **Repaired Theorem 3.1 (Most-Paths Comparison Method — Two-Hop Poincaré Bound,
`main.tex:243-249`, Crosson–Harrow 2016)**:
For reversible chains `(P, π)` and `(P̃, π̃)` on `S` with `π(x) ≤ a π̃(x)`, low-ratio set
`Ω_θ = {x : π(x) ≤ θ π̃(x)}`, edge-ratio bound `P̃(u, v) ≤ R P(u, v)` on `Ω₀ = Ω \ Ω_θ`, and
canonical paths `Γ` for `(P̃, π̃)` achieving congestion `ρ̃ > 0`:
there exists `G ⊆ Ω \ Ω_θ` such that
1. `π(G) ≥ 1 - π(Ω_θ) - 3 a² ρ̃ π̃(Ω_θ) ≥ 1 - (3 a² ρ̃ + θ) π̃(Ω_θ)`, and
2. for every observable `f : S → ℝ`,
   `∑_{x,y ∈ G} π(x) π(y) (f x - f y)²` is bounded above by
   `12 (R a² ρ̃ θ⁻¹) π(G) ∑_{u,v ∈ Ω₀} π(u) P(u, v) (f u - f v)²`
   (with constant `12 ≤ 16`, matching Eq. (245)). -/
theorem most_paths_comparison_two_hop {S : Type*} [Fintype S] [DecidableEq S]
    {P Ptilde : Cslib.Probability.MarkovChain S} {π πtilde : PMF S}
    (hrev_tilde : Ptilde.IsReversible πtilde)
    {a θ R ρtilde : ℝ} (ha_nn : 0 ≤ a) (hθ_pos : 0 < θ) (hρ_nn : 0 ≤ ρtilde)
    (ha : ∀ x : S, (π x).toReal ≤ a * (πtilde x).toReal)
    (hR : ∀ u ∈ Finset.univ \ omegaThetaSet π πtilde θ,
      ∀ v ∈ Finset.univ \ omegaThetaSet π πtilde θ,
      (Ptilde u v).toReal ≤ R * (P u v).toReal)
    {Γ : CanonicalPathsOn Ptilde Finset.univ}
    (hcong : HasPathCongestionOn Ptilde πtilde Finset.univ Γ ρtilde) :
    let Ωθ := omegaThetaSet π πtilde θ
    let Ω0 := Finset.univ \ Ωθ
    ∃ G : Finset S, G ⊆ Ω0 ∧
      1 - (∑ x ∈ Ωθ, (π x).toReal) - 3 * a ^ 2 * ρtilde * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
        ∑ x ∈ G, (π x).toReal ∧
      1 - (3 * a ^ 2 * ρtilde + θ) * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
        ∑ x ∈ G, (π x).toReal ∧
      ∀ f : S → ℝ,
        ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 ≤
          12 * (R * a ^ 2 * ρtilde * θ⁻¹) * (∑ x ∈ G, (π x).toReal) *
            ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
  classical
  set Ωθ : Finset S := omegaThetaSet π πtilde θ
  set Ω0 : Finset S := Finset.univ \ Ωθ
  let badMass : S → ℝ := fun x ↦
    ∑ z : S, if ∃ v ∈ Γ.path x z, v ∈ Ωθ then (π z).toReal else 0
  let G : Finset S := Ω0.filter fun x ↦ badMass x ≤ 1 / 3
  have hG_sub : G ⊆ Ω0 := Finset.filter_subset _ _
  have hhit_total :
      ∑ x ∈ Ω0, (π x).toReal * badMass x ≤ a ^ 2 * ρtilde * ∑ v ∈ Ωθ, (πtilde v).toReal := by
    have heq :
        ∑ x ∈ Ω0, (π x).toReal * badMass x =
          ∑ x ∈ Ω0, ∑ z : S,
            if ∃ v ∈ Γ.path x z, v ∈ Ωθ then (π x).toReal * (π z).toReal else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [badMass]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> ring
    rw [heq]
    exact sum_pi_hitting_le hrev_tilde ha_nn ha hρ_nn hcong Ωθ
  have hbad_compl :
      ∑ x ∈ Ω0 \ G, (π x).toReal ≤ 3 * a ^ 2 * ρtilde * ∑ v ∈ Ωθ, (πtilde v).toReal := by
    have hmarkov :
        (1 / 3 : ℝ) * ∑ x ∈ Ω0 \ G, (π x).toReal ≤ ∑ x ∈ Ω0, (π x).toReal * badMass x := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ Ω0 \ G, (1 / 3 : ℝ) * (π x).toReal
          ≤ ∑ x ∈ Ω0 \ G, (π x).toReal * badMass x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx0 : x ∈ Ω0 := (Finset.mem_sdiff.mp hx).1
            have hxnotG : x ∉ G := (Finset.mem_sdiff.mp hx).2
            have hgt : 1 / 3 < badMass x := by
              by_contra hle
              push Not at hle
              exact hxnotG (Finset.mem_filter.mpr ⟨hx0, hle⟩)
            nlinarith [ENNReal.toReal_nonneg (a := π x)]
        _ ≤ ∑ x ∈ Ω0, (π x).toReal * badMass x :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg
                (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    linarith
  have hsum_split :
      (∑ x ∈ G, (π x).toReal) + (∑ x ∈ Ω0 \ G, (π x).toReal) + (∑ x ∈ Ωθ, (π x).toReal) = 1 := by
    have h1 : ∑ x ∈ Ω0 \ G, (π x).toReal = (∑ x ∈ Ω0, (π x).toReal) - ∑ x ∈ G, (π x).toReal :=
      Finset.sum_sdiff_eq_sub hG_sub
    have h2 : (∑ x ∈ Ω0, (π x).toReal) + (∑ x ∈ Ωθ, (π x).toReal) = 1 := by
      have ht := Cslib.Probability.PMF.sum_toReal π
      rw [← Finset.sum_add_sum_compl Ωθ (fun x ↦ (π x).toReal)] at ht
      have hc : Ωθᶜ = Ω0 := by ext x; simp [Ω0]
      rw [hc] at ht
      linarith
    linarith
  have hpi_le1 :
      1 - (∑ x ∈ Ωθ, (π x).toReal) - 3 * a ^ 2 * ρtilde * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
        ∑ x ∈ G, (π x).toReal := by linarith
  have hpi_theta : ∑ x ∈ Ωθ, (π x).toReal ≤ θ * ∑ x ∈ Ωθ, (πtilde x).toReal := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ mem_omegaThetaSet.mp hx
  have hpi_le2 :
      1 - (3 * a ^ 2 * ρtilde + θ) * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
        ∑ x ∈ G, (π x).toReal := by linarith
  refine ⟨G, hG_sub, hpi_le1, hpi_le2, fun f ↦ ?_⟩
  have hpair : ∀ x ∈ G, ∀ y ∈ G,
      (f x - f y) ^ 2 ≤
        6 * (∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then (π z).toReal * (f x - f z) ^ 2 else 0) +
        6 * (∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then (π z).toReal * (f y - f z) ^ 2 else 0) := by
    intro x hx y hy
    let Z : Finset S := Finset.univ.filter fun z ↦
      (¬∃ v ∈ Γ.path x z, v ∈ Ωθ) ∧ (¬∃ v ∈ Γ.path y z, v ∈ Ωθ)
    have hZ_mass : (1 / 3 : ℝ) ≤ ∑ z ∈ Z, (π z).toReal := by
      have hbadx : badMass x ≤ 1 / 3 := (Finset.mem_filter.mp hx).2
      have hbady : badMass y ≤ 1 / 3 := (Finset.mem_filter.mp hy).2
      have hcov : ∀ z : S, (π z).toReal ≤
          (if z ∈ Z then (π z).toReal else 0) +
          (if ∃ v ∈ Γ.path x z, v ∈ Ωθ then (π z).toReal else 0) +
          (if ∃ v ∈ Γ.path y z, v ∈ Ωθ then (π z).toReal else 0) := by
        intro z
        by_cases h1 : ∃ v ∈ Γ.path x z, v ∈ Ωθ
        · rw [ite_eq_left h1]
          have hnn1 : 0 ≤ if z ∈ Z then (π z).toReal else 0 := by split_ifs <;> positivity
          have hnn2 : 0 ≤ if ∃ v ∈ Γ.path y z, v ∈ Ωθ then (π z).toReal else 0 := by
            split_ifs <;> positivity
          linarith
        · by_cases h2 : ∃ v ∈ Γ.path y z, v ∈ Ωθ
          · rw [ite_eq_left h2]
            have hnn1 : 0 ≤ if z ∈ Z then (π z).toReal else 0 := by split_ifs <;> positivity
            have hnn2 : 0 ≤ if ∃ v ∈ Γ.path x z, v ∈ Ωθ then (π z).toReal else 0 := by
              rw [ite_eq_right h1]
            linarith
          · have hzZ : z ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1, h2⟩
            rw [ite_eq_left hzZ, ite_eq_right h1, ite_eq_right h2]
            linarith
      have hsum_cov := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hcov z
      rw [Cslib.Probability.PMF.sum_toReal π, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum_cov
      linarith
    have hZ_ineq :
        (∑ z ∈ Z, (π z).toReal) * (f x - f y) ^ 2 ≤
          2 * (∑ z ∈ Z, (π z).toReal * (f x - f z) ^ 2) +
          2 * (∑ z ∈ Z, (π z).toReal * (f y - f z) ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have htri : (f x - f y) ^ 2 ≤ 2 * (f x - f z) ^ 2 + 2 * (f y - f z) ^ 2 := by
        nlinarith [sq_nonneg ((f x - f z) + (f y - f z))]
      nlinarith [ENNReal.toReal_nonneg (a := π z)]
    have hZ_sub_x :
        ∑ z ∈ Z, (π z).toReal * (f x - f z) ^ 2 ≤
          ∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then (π z).toReal * (f x - f z) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.1⟩
    have hZ_sub_y :
        ∑ z ∈ Z, (π z).toReal * (f y - f z) ^ 2 ≤
          ∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then (π z).toReal * (f y - f z) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.2⟩
    have h13 : (1 / 3 : ℝ) * (f x - f y) ^ 2 ≤ (∑ z ∈ Z, (π z).toReal) * (f x - f y) ^ 2 :=
      mul_le_mul_of_nonneg_right hZ_mass (sq_nonneg _)
    linarith
  have hsum_G :
      ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 ≤
        12 * (∑ x ∈ G, (π x).toReal) *
          ∑ x : S, ∑ z : S,
            if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
              (π x).toReal * (π z).toReal * (f x - f z) ^ 2
            else 0 := by
    have hstep1 :
        ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 ≤
          6 * (∑ y ∈ G, (π y).toReal) *
            (∑ x ∈ G, ∑ z : S,
              if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                (π x).toReal * (π z).toReal * (f x - f z) ^ 2
              else 0) +
          6 * (∑ x ∈ G, (π x).toReal) *
            (∑ y ∈ G, ∑ z : S,
              if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                (π y).toReal * (π z).toReal * (f y - f z) ^ 2
              else 0) := by
      calc ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2
          ≤ ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal *
              (6 * (∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                  (π z).toReal * (f x - f z) ^ 2 else 0) +
               6 * (∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                  (π z).toReal * (f y - f z) ^ 2 else 0)) :=
            Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_left (hpair x hx y hy)
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = 6 * (∑ y ∈ G, (π y).toReal) *
              (∑ x ∈ G, ∑ z : S,
                if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                  (π x).toReal * (π z).toReal * (f x - f z) ^ 2
                else 0) +
            6 * (∑ x ∈ G, (π x).toReal) *
              (∑ y ∈ G, ∑ z : S,
                if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                  (π y).toReal * (π z).toReal * (f y - f z) ^ 2
                else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]
              have hfac : ∀ y ∈ G,
                  ∑ x ∈ G, (π x).toReal * (π y).toReal *
                    (6 * ∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                      (π z).toReal * (f x - f z) ^ 2 else 0) =
                  6 * (π y).toReal *
                    ∑ x ∈ G, ∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                      (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0 := by
                intro y _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                calc (π x).toReal * (π y).toReal *
                      (6 * ∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                        (π z).toReal * (f x - f z) ^ 2 else 0)
                    = ∑ z : S, (π x).toReal * (π y).toReal *
                        (6 * if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                          (π z).toReal * (f x - f z) ^ 2 else 0) := by
                      rw [Finset.mul_sum, Finset.mul_sum]
                  _ = ∑ z : S, 6 * (π y).toReal *
                        (if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                          (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0) :=
                      Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
                  _ = 6 * (π y).toReal *
                        ∑ z : S, if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
                          (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0 :=
                      (Finset.mul_sum ..).symm
              rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.mul_sum]
            · have hfac : ∀ x ∈ G,
                  ∑ y ∈ G, (π x).toReal * (π y).toReal *
                    (6 * ∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                      (π z).toReal * (f y - f z) ^ 2 else 0) =
                  6 * (π x).toReal *
                    ∑ y ∈ G, ∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                      (π y).toReal * (π z).toReal * (f y - f z) ^ 2 else 0 := by
                intro x _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                calc (π x).toReal * (π y).toReal *
                      (6 * ∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                        (π z).toReal * (f y - f z) ^ 2 else 0)
                    = ∑ z : S, (π x).toReal * (π y).toReal *
                        (6 * if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                          (π z).toReal * (f y - f z) ^ 2 else 0) := by
                      rw [Finset.mul_sum, Finset.mul_sum]
                  _ = ∑ z : S, 6 * (π x).toReal *
                        (if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                          (π y).toReal * (π z).toReal * (f y - f z) ^ 2 else 0) :=
                      Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
                  _ = 6 * (π x).toReal *
                        ∑ z : S, if ¬∃ v ∈ Γ.path y z, v ∈ Ωθ then
                          (π y).toReal * (π z).toReal * (f y - f z) ^ 2 else 0 :=
                      (Finset.mul_sum ..).symm
              rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsub_univ :
        ∑ x ∈ G, ∑ z : S,
          (if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
            (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0) ≤
        ∑ x : S, ∑ z : S,
          if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
            (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity
    have hpG_nn : 0 ≤ ∑ x ∈ G, (π x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    nlinarith
  have hgood_energy :
      ∑ x : S, ∑ z : S,
        (if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
          (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0) ≤
        (R * a ^ 2 * ρtilde * θ⁻¹) *
          ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
    calc ∑ x : S, ∑ z : S,
            (if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
              (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0)
        ≤ ∑ x : S, ∑ z : S,
            a ^ 2 * (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ) *
              ∑ u ∈ Ω0, ∑ v ∈ Ω0,
                if (u, v) ∈ pathEdges (Γ.path x z) then (f u - f v) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hgood : ¬∃ v ∈ Γ.path x z, v ∈ Ωθ
          · rw [ite_eq_left hgood]
            have hsub0 : ∀ v ∈ Γ.path x z, v ∈ Ω0 := fun v hv ↦
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvθ ↦ hgood ⟨v, hv, hvθ⟩⟩
            have hcs := sq_sub_le_pathLen_mul_sum_edges
              (Γ.head_eq x (Finset.mem_univ x) z (Finset.mem_univ z))
              (Γ.last_eq x (Finset.mem_univ x) z (Finset.mem_univ z))
              hsub0 (Γ.nodup x (Finset.mem_univ x) z (Finset.mem_univ z)) f
            have hpi_le : (π x).toReal * (π z).toReal ≤
                a ^ 2 * (πtilde x).toReal * (πtilde z).toReal := by
              have h1 := mul_le_mul (ha x) (ha z) ENNReal.toReal_nonneg
                (mul_nonneg ha_nn ENNReal.toReal_nonneg)
              linarith
            calc (π x).toReal * (π z).toReal * (f x - f z) ^ 2
                ≤ (a ^ 2 * (πtilde x).toReal * (πtilde z).toReal) * (f x - f z) ^ 2 :=
                  mul_le_mul_of_nonneg_right hpi_le (sq_nonneg _)
              _ ≤ (a ^ 2 * (πtilde x).toReal * (πtilde z).toReal) *
                    ((pathLen (Γ.path x z) : ℝ) *
                      ∑ u ∈ Ω0, ∑ v ∈ Ω0,
                        if (u, v) ∈ pathEdges (Γ.path x z) then (f u - f v) ^ 2 else 0) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = a ^ 2 * (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ) *
                    ∑ u ∈ Ω0, ∑ v ∈ Ω0,
                      if (u, v) ∈ pathEdges (Γ.path x z) then (f u - f v) ^ 2 else 0 := by ring
          · rw [ite_eq_right hgood]
            exact mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> positivity)
      _ = a ^ 2 * ∑ u ∈ Ω0, ∑ v ∈ Ω0,
            (∑ x : S, ∑ z : S,
              if (u, v) ∈ pathEdges (Γ.path x z) then
                (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ)
              else 0) * (f u - f v) ^ 2 := by
          have hstep : ∀ x z : S,
              a ^ 2 * (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ) *
                (∑ u ∈ Ω0, ∑ v ∈ Ω0,
                  if (u, v) ∈ pathEdges (Γ.path x z) then (f u - f v) ^ 2 else 0) =
              a ^ 2 * ∑ u ∈ Ω0, ∑ v ∈ Ω0,
                (if (u, v) ∈ pathEdges (Γ.path x z) then
                  (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ)
                else 0) * (f u - f v) ^ 2 := by
            intro x z
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
          simp_rw [hstep, ← Finset.mul_sum]
          congr 1
          refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp_rw [← Finset.sum_mul]
      _ ≤ a ^ 2 * ∑ u ∈ Ω0, ∑ v ∈ Ω0,
            (ρtilde * (πtilde u).toReal * (Ptilde u v).toReal) * (f u - f v) ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_) (sq_nonneg a)
          by_cases huv : u = v
          · subst huv; rw [sub_self]; norm_num
          · by_cases hP : Ptilde u v = 0
            · have hzero : ∀ x z : S, (u, v) ∉ pathEdges (Γ.path x z) := fun x z hm ↦
                Γ.adj x (Finset.mem_univ x) z (Finset.mem_univ z) (u, v) hm hP
              have hs0 : ∑ x : S, ∑ z : S,
                  (if (u, v) ∈ pathEdges (Γ.path x z) then
                    (πtilde x).toReal * (πtilde z).toReal * (pathLen (Γ.path x z) : ℝ)
                  else 0) = 0 :=
                Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ ite_eq_right (hzero x z)
              rw [hs0, zero_mul]
              exact mul_nonneg (mul_nonneg (mul_nonneg hρ_nn ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right
                (hcong u (Finset.mem_univ u) v (Finset.mem_univ v) huv hP) (sq_nonneg _)
      _ ≤ (R * a ^ 2 * ρtilde * θ⁻¹) *
            ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hu_notθ : u ∉ Ωθ := (Finset.mem_sdiff.mp hu).2
          have hu_gt : θ * (πtilde u).toReal < (π u).toReal := by
            by_contra hle
            push Not at hle
            exact hu_notθ (mem_omegaThetaSet.mpr hle)
          have hπtilde_le : (πtilde u).toReal ≤ θ⁻¹ * (π u).toReal := by
            have := mul_le_mul_of_nonneg_left hu_gt.le (inv_nonneg.mpr hθ_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul] at this
          have hP_le : (Ptilde u v).toReal ≤ R * (P u v).toReal := hR u hu v hv
          have hprod : (πtilde u).toReal * (Ptilde u v).toReal ≤
              (θ⁻¹ * (π u).toReal) * (R * (P u v).toReal) :=
            mul_le_mul hπtilde_le hP_le ENNReal.toReal_nonneg (by positivity)
          have hcoef_nn : 0 ≤ a ^ 2 * ρtilde * (f u - f v) ^ 2 := by positivity
          calc a ^ 2 * (ρtilde * (πtilde u).toReal * (Ptilde u v).toReal * (f u - f v) ^ 2)
              = (a ^ 2 * ρtilde * (f u - f v) ^ 2) * ((πtilde u).toReal * (Ptilde u v).toReal) :=
                by ring
            _ ≤ (a ^ 2 * ρtilde * (f u - f v) ^ 2) *
                  ((θ⁻¹ * (π u).toReal) * (R * (P u v).toReal)) :=
                mul_le_mul_of_nonneg_left hprod hcoef_nn
            _ = R * a ^ 2 * ρtilde * θ⁻¹ * ((π u).toReal * (P u v).toReal * (f u - f v) ^ 2) :=
                by ring
  have hpG_nn : 0 ≤ ∑ x ∈ G, (π x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  calc ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2
      ≤ 12 * (∑ x ∈ G, (π x).toReal) *
          ∑ x : S, ∑ z : S,
            (if ¬∃ v ∈ Γ.path x z, v ∈ Ωθ then
              (π x).toReal * (π z).toReal * (f x - f z) ^ 2 else 0) := hsum_G
    _ ≤ 12 * (∑ x ∈ G, (π x).toReal) *
          ((R * a ^ 2 * ρtilde * θ⁻¹) *
            ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2) :=
        mul_le_mul_of_nonneg_left hgood_energy (by positivity)
    _ = 12 * (R * a ^ 2 * ρtilde * θ⁻¹) * (∑ x ∈ G, (π x).toReal) *
          ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 := by ring

private theorem cut_lower_bound_of_two_hop {S : Type*} [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S} (hrev : P.IsReversible π)
    {Ω0 G : Finset S} {ρ0 : ℝ}
    (hpoinc : ∀ f : S → ℝ,
      ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 ≤
        ρ0 * (∑ x ∈ G, (π x).toReal) *
          ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2)
    {U : Finset S} (hU_sub : U ⊆ Ω0) :
    (∑ x ∈ U ∩ G, (π x).toReal) * (∑ x ∈ G \ U, (π x).toReal) ≤
      ρ0 * (∑ x ∈ G, (π x).toReal) * ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal := by
  let f : S → ℝ := fun x ↦ if x ∈ U then 1 else 0
  have hp := hpoinc f
  have hsplitG : ∀ g : S → ℝ, ∑ x ∈ G, g x = (∑ x ∈ U ∩ G, g x) + ∑ x ∈ G \ U, g x := by
    intro g
    rw [Finset.inter_comm U G, sum_inter_add_sum_sdiff G U g]
  have hlhs :
      ∑ x ∈ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
        2 * (∑ x ∈ U ∩ G, (π x).toReal) * (∑ x ∈ G \ U, (π x).toReal) := by
    rw [hsplitG]
    have h1 :
        ∑ x ∈ U ∩ G, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
          (∑ x ∈ U ∩ G, (π x).toReal) * ∑ y ∈ G \ U, (π y).toReal := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hsplitG, Finset.mul_sum]
      have hxU : x ∈ U := (Finset.mem_inter.mp hx).1
      have hzero : ∑ y ∈ U ∩ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [f, hxU, (Finset.mem_inter.mp hy).1]
      have hrest :
          ∑ y ∈ G \ U, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
            ∑ y ∈ G \ U, (π x).toReal * (π y).toReal :=
        Finset.sum_congr rfl fun y hy ↦ by simp [f, hxU, (Finset.mem_sdiff.mp hy).2]
      rw [hzero, zero_add, hrest]
    have h2 :
        ∑ x ∈ G \ U, ∑ y ∈ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
          (∑ x ∈ G \ U, (π x).toReal) * ∑ y ∈ U ∩ G, (π y).toReal := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hsplitG, Finset.mul_sum]
      have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have hzero : ∑ y ∈ G \ U, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [f, hxU, (Finset.mem_sdiff.mp hy).2]
      have hrest :
          ∑ y ∈ U ∩ G, (π x).toReal * (π y).toReal * (f x - f y) ^ 2 =
            ∑ y ∈ U ∩ G, (π x).toReal * (π y).toReal :=
        Finset.sum_congr rfl fun y hy ↦ by simp [f, hxU, (Finset.mem_inter.mp hy).1]
      rw [hzero, add_zero, hrest]
    rw [h1, h2]; ring
  have hrhs :
      ∑ u ∈ Ω0, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
        2 * ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal := by
    have hsplit0 : ∀ g : S → ℝ, ∑ u ∈ Ω0, g u = (∑ u ∈ U, g u) + ∑ u ∈ Ω0 \ U, g u := fun g ↦ by
      have hsub := Finset.sum_sdiff_eq_sub hU_sub (f := g); linarith
    rw [hsplit0]
    have h1 :
        ∑ u ∈ U, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
          ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hsplit0]
      have h0 : ∑ v ∈ U, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [f, hu, hv]
      have hr : ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
          ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal :=
        Finset.sum_congr rfl fun v hv ↦ by simp [f, hu, (Finset.mem_sdiff.mp hv).2]
      rw [h0, zero_add, hr]
    have h2 :
        ∑ u ∈ Ω0 \ U, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
          ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal := by
      have hstep :
          ∑ u ∈ Ω0 \ U, ∑ v ∈ Ω0, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
            ∑ u ∈ Ω0 \ U, ∑ v ∈ U, (π u).toReal * (P u v).toReal := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hsplit0]
        have h0 : ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            simp [f, (Finset.mem_sdiff.mp hu).2, (Finset.mem_sdiff.mp hv).2]
        have hr : ∑ v ∈ U, (π u).toReal * (P u v).toReal * (f u - f v) ^ 2 =
            ∑ v ∈ U, (π u).toReal * (P u v).toReal :=
          Finset.sum_congr rfl fun v hv ↦ by simp [f, (Finset.mem_sdiff.mp hu).2, hv]
        rw [h0, add_zero, hr]
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hrev.toReal_mul_eq v u
    rw [h1, h2]; ring
  rw [hlhs, hrhs] at hp
  linarith

/-- **Repaired Theorem 3.1 (Pruned Internal Conductance on `G' ⊆ Ω \ Ω_θ`)**:
Under the small-bad-set condition `π(Ω_θ) + 6 a² ρ̃ π̃(Ω_θ) ≤ 1 / 6`, submodular conductance pruning
produces a single subset `G' ⊆ Ω \ Ω_θ` with `π(G') ≥ 1 - π(Ω_θ) - 6 a² ρ̃ π̃(Ω_θ)` whose
internal edge cuts satisfy `Q(S, G' \ S) ≥ (1 / (16 ρ₀)) π(S)` for every `S ⊆ G'` with
`π(S) ≤ π(G') / 2`, where `ρ₀ = 12 R a² ρ̃ θ⁻¹`. -/
theorem most_paths_comparison_pruned_conductance {S : Type*} [Fintype S] [DecidableEq S]
    {P Ptilde : Cslib.Probability.MarkovChain S} {π πtilde : PMF S}
    (hrev : P.IsReversible π) (hrev_tilde : Ptilde.IsReversible πtilde)
    {a θ R ρtilde : ℝ} (ha_pos : 0 < a) (hθ_pos : 0 < θ) (hR_pos : 0 < R) (hρ_pos : 0 < ρtilde)
    (ha : ∀ x : S, (π x).toReal ≤ a * (πtilde x).toReal)
    (hR : ∀ u ∈ Finset.univ \ omegaThetaSet π πtilde θ,
      ∀ v ∈ Finset.univ \ omegaThetaSet π πtilde θ,
      (Ptilde u v).toReal ≤ R * (P u v).toReal)
    {Γ : CanonicalPathsOn Ptilde Finset.univ}
    (hcong : HasPathCongestionOn Ptilde πtilde Finset.univ Γ ρtilde)
    (hsmall : (∑ x ∈ omegaThetaSet π πtilde θ, (π x).toReal) +
      6 * a ^ 2 * ρtilde * (∑ x ∈ omegaThetaSet π πtilde θ, (πtilde x).toReal) ≤ 1 / 6) :
    let Ωθ := omegaThetaSet π πtilde θ
    let Ω0 := Finset.univ \ Ωθ
    let ρ0 := 12 * (R * a ^ 2 * ρtilde * θ⁻¹)
    ∃ G' : Finset S, G' ⊆ Ω0 ∧
      1 - (∑ x ∈ Ωθ, (π x).toReal) - 6 * a ^ 2 * ρtilde * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤
        ∑ x ∈ G', (π x).toReal ∧
      ∀ A : Finset S, A ⊆ G' →
        ∑ x ∈ A, (π x).toReal ≤ (∑ x ∈ G', (π x).toReal) / 2 →
        (1 / (16 * ρ0)) * (∑ x ∈ A, (π x).toReal) ≤
          ∑ u ∈ A, ∑ v ∈ G' \ A, (π u).toReal * (P u v).toReal := by
  classical
  set Ωθ : Finset S := omegaThetaSet π πtilde θ
  set Ω0 : Finset S := Finset.univ \ Ωθ
  set ρ0 : ℝ := 12 * (R * a ^ 2 * ρtilde * θ⁻¹)
  have hρ0_pos : 0 < ρ0 := by positivity
  obtain ⟨G, hG_sub, hG_mass, _, hpoinc⟩ :=
    most_paths_comparison_two_hop hrev_tilde ha_pos.le hθ_pos hρ_pos.le ha hR hcong
  set pθ : ℝ := ∑ x ∈ Ωθ, (π x).toReal
  set p0 : ℝ := ∑ x ∈ Ω0, (π x).toReal
  set pG : ℝ := ∑ x ∈ G, (π x).toReal
  set δ : ℝ := ∑ x ∈ Ω0 \ G, (π x).toReal
  have hpθ_nn : 0 ≤ pθ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hθt_nn : 0 ≤ ∑ x ∈ Ωθ, (πtilde x).toReal :=
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hterm_nn : 0 ≤ 6 * a ^ 2 * ρtilde * ∑ x ∈ Ωθ, (πtilde x).toReal := by positivity
  have hp0_eq : p0 = 1 - pθ := by
    have ht := Cslib.Probability.PMF.sum_toReal π
    rw [← Finset.sum_add_sum_compl Ωθ (fun x ↦ (π x).toReal)] at ht
    have hc : Ωθᶜ = Ω0 := by ext x; simp [Ω0]
    rw [hc] at ht
    linarith
  have hδ_eq : δ = p0 - pG := Finset.sum_sdiff_eq_sub hG_sub
  have hδ_le : δ ≤ 3 * a ^ 2 * ρtilde * (∑ x ∈ Ωθ, (πtilde x).toReal) := by linarith
  have hδ_12 : δ ≤ 1 / 12 := by linarith
  have hp0_ge : 5 / 6 ≤ p0 := by linarith
  have hp0_le1 : p0 ≤ 1 := by linarith
  have hpG_ge : 3 / 4 ≤ pG := by linarith
  have hpG_le1 : pG ≤ 1 := by
    have hδ_nn : 0 ≤ δ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  have hcut : ∀ U : Finset S, U ⊆ Ω0 →
      (∑ x ∈ U ∩ G, (π x).toReal) * (∑ x ∈ G \ U, (π x).toReal) ≤
        ρ0 * pG * ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal :=
    fun _ hU ↦ cut_lower_bound_of_two_hop hrev hpoinc hU
  set c : ℝ := 1 / (16 * ρ0)
  let cands : Finset (Finset S) := Ω0.powerset.filter fun U ↦
    ∑ x ∈ U, (π x).toReal ≤ p0 / 2 ∧
      ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal ≤ c * ∑ x ∈ U, (π x).toReal
  have hne_cands : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Ω0, ?_, ?_⟩⟩
    · simp only [Finset.sum_empty]; linarith
    · simp
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image cands Finset.card hne_cands
  have hU_sub : U ⊆ Ω0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hU_mem).1
  have hU_half : ∑ x ∈ U, (π x).toReal ≤ p0 / 2 := (Finset.mem_filter.mp hU_mem).2.1
  have hU_cut :
      ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal ≤ c * ∑ x ∈ U, (π x).toReal :=
    (Finset.mem_filter.mp hU_mem).2.2
  have hU_split :
      (∑ x ∈ U, (π x).toReal) = (∑ x ∈ U ∩ G, (π x).toReal) + ∑ x ∈ U \ G, (π x).toReal :=
    (sum_inter_add_sum_sdiff U G (fun x ↦ (π x).toReal)).symm
  have hUG_le_U : ∑ x ∈ U ∩ G, (π x).toReal ≤ ∑ x ∈ U, (π x).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hUdiffG_le : ∑ x ∈ U \ G, (π x).toReal ≤ δ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hU_sub subset_rfl)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hGdiffU_eq : (∑ x ∈ G \ U, (π x).toReal) = pG - ∑ x ∈ U ∩ G, (π x).toReal := by
    have h1 := sum_inter_add_sum_sdiff G U (fun x ↦ (π x).toReal)
    rw [Finset.inter_comm] at h1
    linarith
  have hGdiffU_ge : (1 / 4 : ℝ) ≤ ∑ x ∈ G \ U, (π x).toReal := by linarith
  have hU_bound : ∑ x ∈ U, (π x).toReal ≤ 2 * δ := by
    have h1 := hcut U hU_sub
    have hUG_nn : 0 ≤ ∑ x ∈ U ∩ G, (π x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have h2 : (1 / 4 : ℝ) * ∑ x ∈ U ∩ G, (π x).toReal ≤
        (∑ x ∈ U ∩ G, (π x).toReal) * ∑ x ∈ G \ U, (π x).toReal :=
      mul_le_mul_of_nonneg_left hGdiffU_ge hUG_nn |> le_trans (le_of_eq (mul_comm _ _))
    have h3 : ρ0 * pG * ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal ≤
        (1 / 16 : ℝ) * ∑ x ∈ U, (π x).toReal := by
      have h4 : ρ0 * pG * ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal ≤
          ρ0 * pG * (c * ∑ x ∈ U, (π x).toReal) :=
        mul_le_mul_of_nonneg_left hU_cut (by positivity)
      have h5 : ρ0 * pG * c = pG / 16 := by dsimp only [c]; field_simp [hρ0_pos.ne']
      have hU_nn : 0 ≤ ∑ x ∈ U, (π x).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      rw [← mul_assoc, h5] at h4
      have h6 : (pG / 16) * ∑ x ∈ U, (π x).toReal ≤ (1 / 16 : ℝ) * ∑ x ∈ U, (π x).toReal :=
        mul_le_mul_of_nonneg_right (by linarith) hU_nn
      exact h4.trans h6
    linarith [h2.trans (h1.trans h3), hU_split, hUdiffG_le]
  let G' : Finset S := Ω0 \ U
  have hG'_sub : G' ⊆ Ω0 := Finset.sdiff_subset
  have hG'_mass_eq : ∑ x ∈ G', (π x).toReal = p0 - ∑ x ∈ U, (π x).toReal :=
    Finset.sum_sdiff_eq_sub hU_sub
  have hG'_mass :
      1 - pθ - 6 * a ^ 2 * ρtilde * (∑ x ∈ Ωθ, (πtilde x).toReal) ≤ ∑ x ∈ G', (π x).toReal := by
    linarith [hG'_mass_eq, hp0_eq, hU_bound, hδ_le]
  refine ⟨G', hG'_sub, hG'_mass, fun A hA_sub hA_half ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp; simp at hlt
  have hdisj : Disjoint U A := Finset.disjoint_of_subset_right hA_sub Finset.disjoint_sdiff
  let U' : Finset S := U ∪ A
  have hU'_sub : U' ⊆ Ω0 := Finset.union_subset hU_sub (hA_sub.trans hG'_sub)
  have hU'_mass : ∑ x ∈ U', (π x).toReal = (∑ x ∈ U, (π x).toReal) + ∑ x ∈ A, (π x).toReal :=
    Finset.sum_union hdisj
  have hU'_compl : Ω0 \ U' = G' \ A := by
    ext x; simp only [U', G', Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
  have hU'_cut :
      ∑ u ∈ U', ∑ v ∈ Ω0 \ U', (π u).toReal * (P u v).toReal < c * ∑ x ∈ U', (π x).toReal := by
    rw [Finset.sum_union hdisj, hU'_compl]
    have hsub1 :
        ∑ u ∈ U, ∑ v ∈ G' \ A, (π u).toReal * (P u v).toReal ≤
          ∑ u ∈ U, ∑ v ∈ Ω0 \ U, (π u).toReal * (P u v).toReal :=
      Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := G'))
          fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hU'_mass, mul_add]
    linarith [hsub1, hU_cut, hlt]
  by_cases hU'_half : ∑ x ∈ U', (π x).toReal ≤ p0 / 2
  · have hU'_mem : U' ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU'_sub, hU'_half, hU'_cut.le⟩
    have hcard_le : U'.card ≤ U.card := hU_max U' hU'_mem
    have hcard_gt : U.card < U'.card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := hA_ne.card_pos; omega
    omega
  · push Not at hU'_half
    have hU'_G_ge : (1 / 3 : ℝ) ≤ ∑ x ∈ U' ∩ G, (π x).toReal := by
      have hsp := sum_inter_add_sum_sdiff U' G (fun x ↦ (π x).toReal)
      have hdiff : ∑ x ∈ U' \ G, (π x).toReal ≤ δ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hU'_sub subset_rfl)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith [hsp, hdiff, hU'_half, hp0_ge, hδ_12]
    have hGdiffU'_ge : (1 / 4 : ℝ) ≤ ∑ x ∈ G \ U', (π x).toReal := by
      have hcompl_ge : (1 / 3 : ℝ) ≤ ∑ x ∈ Ω0 \ U', (π x).toReal := by
        rw [Finset.sum_sdiff_eq_sub hU'_sub]
        linarith [hU'_mass, hA_half, hG'_mass_eq, hp0_ge, hU_bound, hδ_12]
      have hsp := sum_inter_add_sum_sdiff (Ω0 \ U') G (fun x ↦ (π x).toReal)
      have heq : (Ω0 \ U') ∩ G = G \ U' := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hG_sub h1, h2⟩, h1⟩⟩
      have hdiff : ∑ x ∈ (Ω0 \ U') \ G, (π x).toReal ≤ δ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      rw [heq] at hsp
      linarith [hsp, hdiff, hcompl_ge, hδ_12]
    have hcut_U' := hcut U' hU'_sub
    have hprod_ge : (1 / 12 : ℝ) ≤
        (∑ x ∈ U' ∩ G, (π x).toReal) * (∑ x ∈ G \ U', (π x).toReal) := by
      calc (1 / 12 : ℝ) = (1 / 3) * (1 / 4) := by norm_num
        _ ≤ (∑ x ∈ U' ∩ G, (π x).toReal) * (∑ x ∈ G \ U', (π x).toReal) :=
          mul_le_mul hU'_G_ge hGdiffU'_ge (by norm_num) (by linarith)
    have hU'_le1 : ∑ x ∈ U', (π x).toReal ≤ 1 := by
      calc ∑ x ∈ U', (π x).toReal
          ≤ ∑ x : S, (π x).toReal := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := Cslib.Probability.PMF.sum_toReal π
    have hupper : ρ0 * pG * ∑ u ∈ U', ∑ v ∈ Ω0 \ U', (π u).toReal * (P u v).toReal < 1 / 16 := by
      have h1 : ρ0 * pG * ∑ u ∈ U', ∑ v ∈ Ω0 \ U', (π u).toReal * (P u v).toReal <
          ρ0 * pG * (c * ∑ x ∈ U', (π x).toReal) :=
        mul_lt_mul_of_pos_left hU'_cut (by positivity)
      have h2 : ρ0 * pG * c = pG / 16 := by dsimp only [c]; field_simp [hρ0_pos.ne']
      rw [← mul_assoc, h2] at h1
      have h3 : (pG / 16) * ∑ x ∈ U', (π x).toReal ≤ 1 / 16 := by
        have h4 : (pG / 16) * ∑ x ∈ U', (π x).toReal ≤ (1 / 16) * 1 :=
          mul_le_mul (by linarith) hU'_le1
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by norm_num)
        linarith
      exact h1.trans_le h3
    linarith [hprod_ge, hcut_U', hupper]

/-! ### Non-Vacuity Witness for the Repaired Most-Paths Comparison Theorems -/

/-- Concrete non-degenerate witness inhabiting all hypotheses of `most_paths_comparison_two_hop`
and `most_paths_comparison_pruned_conductance` on a 3-state reversible chain (`Fin 3`,
`Ω_θ = {2}` with mass `1/1000`, `a = 2`, `θ = 1/2`, `R = 2`, `ρ̃ = 2`). -/
theorem most_paths_comparison_witness :
    ∃ (P Ptilde : Cslib.Probability.MarkovChain (Fin 3)) (π πtilde : PMF (Fin 3))
      (Γ : CanonicalPathsOn Ptilde Finset.univ),
      P.IsReversible π ∧
      Ptilde.IsReversible πtilde ∧
      (∀ x : Fin 3, (π x).toReal ≤ 2 * (πtilde x).toReal) ∧
      (omegaThetaSet π πtilde (1 / 2)).Nonempty ∧
      (∀ u ∈ Finset.univ \ omegaThetaSet π πtilde (1 / 2),
        ∀ v ∈ Finset.univ \ omegaThetaSet π πtilde (1 / 2),
        (Ptilde u v).toReal ≤ 2 * (P u v).toReal) ∧
      HasPathCongestionOn Ptilde πtilde Finset.univ Γ 2 ∧
      (∑ x ∈ omegaThetaSet π πtilde (1 / 2), (π x).toReal) +
        6 * (2 : ℝ) ^ 2 * 2 * (∑ x ∈ omegaThetaSet π πtilde (1 / 2), (πtilde x).toReal) ≤
        1 / 6 := by
  let wt : Fin 3 → ℝ := ![499 / 1000, 499 / 1000, 2 / 1000]
  let w : Fin 3 → ℝ := ![4995 / 10000, 4995 / 10000, 1 / 1000]
  have hwt_pos : ∀ x : Fin 3, 0 < wt x := by intro x; fin_cases x <;> norm_num [wt]
  have hw_pos : ∀ x : Fin 3, 0 < w x := by intro x; fin_cases x <;> norm_num [w]
  have hwt_sum : ∑ x : Fin 3, wt x = 1 := by rw [Fin.sum_univ_three]; norm_num [wt]
  have hw_sum : ∑ x : Fin 3, w x = 1 := by rw [Fin.sum_univ_three]; norm_num [w]
  let πtilde : PMF (Fin 3) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (wt x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hwt_pos x).le), hwt_sum, ENNReal.ofReal_one]
  let π : PMF (Fin 3) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hw_pos x).le), hw_sum, ENNReal.ofReal_one]
  let Ptilde : Cslib.Probability.MarkovChain (Fin 3) := { step _ := πtilde }
  let P : Cslib.Probability.MarkovChain (Fin 3) := { step _ := π }
  have hπt : ∀ x : Fin 3, (πtilde x).toReal = wt x := fun x ↦ by
    dsimp only [πtilde]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hwt_pos x).le]
  have hπ : ∀ x : Fin 3, (π x).toReal = w x := fun x ↦ by
    dsimp only [π]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_pos x).le]
  have hrev : P.IsReversible π := fun x y ↦ mul_comm (π x) (π y)
  have hrev_t : Ptilde.IsReversible πtilde := fun x y ↦ mul_comm (πtilde x) (πtilde y)
  have hPt_ne : ∀ u v : Fin 3, Ptilde u v ≠ 0 := fun _ v h0 ↦ by
    have hpos : 0 < (πtilde v).toReal := by rw [hπt v]; exact hwt_pos v
    change πtilde v = 0 at h0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  let Γ : CanonicalPathsOn Ptilde Finset.univ :=
    { path := fun x y ↦ if x = y then [x] else [x, y]
      head_eq := fun x _ y _ ↦ by split_ifs <;> rfl
      last_eq := fun x _ y _ ↦ by
        split_ifs with h
        · subst h; rfl
        · rfl
      mem_sub := fun _ _ _ _ v _ ↦ Finset.mem_univ v
      adj := fun _ _ _ _ e _ ↦ hPt_ne e.1 e.2
      nodup := fun x _ y _ ↦ by
        split_ifs with h
        · exact List.nodup_singleton x
        · exact List.nodup_cons.mpr
            ⟨fun hx ↦ h (List.mem_singleton.mp hx), List.nodup_singleton y⟩ }
  have hcong : HasPathCongestionOn Ptilde πtilde Finset.univ Γ 2 := by
    intro u _ v _ huv _
    have hterm :
        ∑ x : Fin 3, ∑ y : Fin 3,
          (if (u, v) ∈ pathEdges (Γ.path x y) then
            (πtilde x).toReal * (πtilde y).toReal * (pathLen (Γ.path x y) : ℝ)
          else 0) = (πtilde u).toReal * (πtilde v).toReal := by
      trans (∑ x : Fin 3, ∑ y : Fin 3,
        if x = u ∧ y = v then (πtilde u).toReal * (πtilde v).toReal else 0)
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : x = y
        · have hnot : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans (hxy.trans h2))
          have hp : Γ.path x y = [x] := ite_eq_left hxy
          rw [hp, ite_eq_right hnot, ite_eq_right]
          rw [pathEdges_singleton]; exact List.not_mem_nil
        · have hp : Γ.path x y = [x, y] := ite_eq_right hxy
          rw [hp]
          have heq : ((u, v) ∈ pathEdges [x, y]) ↔ (u = x ∧ v = y) := by
            rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.mk.injEq]
          by_cases h : u = x ∧ v = y
          · have h' : x = u ∧ y = v := ⟨h.1.symm, h.2.symm⟩
            rw [ite_eq_left (heq.mpr h), ite_eq_left h', h'.1, h'.2, pathLen_eq_length,
              pathEdges_cons_cons, pathEdges_singleton, List.length_singleton, Nat.cast_one,
              mul_one]
          · have h' : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
            rw [ite_eq_right (fun hm ↦ h (heq.mp hm)), ite_eq_right h']
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · exact ite_eq_left ⟨rfl, rfl⟩
          · intro y _ hyv; exact ite_eq_right fun h ↦ hyv h.2
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro x _ hxu; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hxu h.1
        · intro hu; exact absurd (Finset.mem_univ u) hu
    have hle : (πtilde u).toReal * (πtilde v).toReal ≤
        2 * (πtilde u).toReal * (Ptilde u v).toReal := by
      change _ ≤ 2 * (πtilde u).toReal * (πtilde v).toReal
      have hnn : 0 ≤ (πtilde u).toReal * (πtilde v).toReal :=
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      linarith
    exact hterm.le.trans hle
  have hΩθ : omegaThetaSet π πtilde (1 / 2) = {2} := by
    ext x; rw [mem_omegaThetaSet, hπ x, hπt x]; fin_cases x <;> norm_num [w, wt]
  refine ⟨P, Ptilde, π, πtilde, Γ, hrev, hrev_t, ?_, ?_, ?_, hcong, ?_⟩
  · intro x; rw [hπ x, hπt x]; fin_cases x <;> norm_num [w, wt]
  · rw [hΩθ]; exact Finset.singleton_nonempty 2
  · intro u _ v hv
    change (πtilde v).toReal ≤ 2 * (π v).toReal
    rw [hπt v, hπ v]
    fin_cases v <;> simp_all [w, wt] <;> norm_num
  · rw [hΩθ, Finset.sum_singleton, Finset.sum_singleton, hπ 2, hπt 2]
    norm_num [w, wt]

end Papers.arxiv_2011_15094
