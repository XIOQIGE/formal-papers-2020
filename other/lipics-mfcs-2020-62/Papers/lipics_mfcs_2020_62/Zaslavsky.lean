module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Ring

/-!
# Zaslavsky's Switching Theorem for Signed Graphs

This module formalizes Zaslavsky's switching characterization of edge signatures on an arbitrary
simple graph (`Theorem 12` in Sophie Laplante, Reza Naserasr, and Anupa Sunny, *Sensitivity Lower
Bounds from Linear Dependencies*, MFCS 2020, `lipics-mfcs-2020-62`, citing Zaslavsky [18,
Theorem 3.2]).

## Main definitions

- `Papers.lipics_mfcs_2020_62.GraphSignature`: a `±1`-valued symmetric edge signature on a
  `SimpleGraph V` (vanishing on non-edges).
- `Papers.lipics_mfcs_2020_62.GraphSignature.IsSwitchingOf`: switching equivalence of two
  signatures via a vertex sign function `s : V → ℝ` with `s v ^ 2 = 1`.
- `Papers.lipics_mfcs_2020_62.GraphSignature.walkSign`: the product of edge signs along a walk.

## Main results

- `Papers.lipics_mfcs_2020_62.GraphSignature.theorem12_zaslavsky`: two signatures on a simple
  graph `G` are switchings of each other if and only if they assign the same sign to every cycle of
  `G`.
-/

public section

namespace Papers.lipics_mfcs_2020_62

open SimpleGraph

universe u

/-- A `±1`-valued symmetric edge signature on a simple graph `G`, extended by `0` on non-adjacent
pairs of vertices. -/
@[ext]
structure GraphSignature {V : Type u} (G : SimpleGraph V) where
  /-- The real sign assigned to an ordered pair of vertices. -/
  sign : V → V → ℝ
  /-- Symmetry of edge signs. -/
  symm : ∀ u v, sign u v = sign v u
  /-- Every edge receives sign `+1` or `-1`. -/
  sq_eq_one : ∀ {u v}, G.Adj u v → sign u v * sign u v = 1
  /-- Non-adjacent pairs receive value `0`. -/
  eq_zero_of_not_adj : ∀ {u v}, ¬ G.Adj u v → sign u v = 0

namespace GraphSignature

variable {V : Type u} {G : SimpleGraph V}

/-- Every edge sign is either `1` or `-1`. -/
theorem sign_eq_one_or_neg_one (σ : GraphSignature G) {u v : V} (h : G.Adj u v) :
    σ.sign u v = 1 ∨ σ.sign u v = -1 :=
  mul_self_eq_one_iff.mp (σ.sq_eq_one h)

/-- Every edge sign has absolute value `1`. -/
theorem abs_sign_eq_one (σ : GraphSignature G) {u v : V} (h : G.Adj u v) :
    |σ.sign u v| = 1 := by
  rcases σ.sign_eq_one_or_neg_one h with h1 | h1 <;> simp [h1]

/-- The product of edge signs along a walk `p` in `G`. -/
def walkSign (σ : GraphSignature G) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ p => σ.sign u v * walkSign σ p

/-- Evaluating `walkSign` on the empty walk yields `1`. -/
@[simp]
theorem walkSign_nil (σ : GraphSignature G) (u : V) :
    σ.walkSign (.nil : G.Walk u u) = 1 := by
  rw [walkSign]

/-- Evaluating `walkSign` on a step `cons h p` multiplies `σ.sign u v` by `σ.walkSign p`. -/
@[simp]
theorem walkSign_cons (σ : GraphSignature G) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    σ.walkSign (.cons h p) = σ.sign u v * σ.walkSign p := by
  rw [walkSign]

/-- The sign of a walk squares to `1`. -/
theorem walkSign_mul_self (σ : GraphSignature G) :
    ∀ {u v : V} (p : G.Walk u v), σ.walkSign p * σ.walkSign p = 1
  | _, _, .nil => by simp
  | u, _, .cons h p => by
    rw [walkSign_cons]
    have h1 := σ.sq_eq_one h
    have h2 := σ.walkSign_mul_self p
    calc (σ.sign u _ * σ.walkSign p) * (σ.sign u _ * σ.walkSign p)
        = (σ.sign u _ * σ.sign u _) * (σ.walkSign p * σ.walkSign p) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := mul_one 1

/-- The sign of a concatenated walk is the product of the signs. -/
theorem walkSign_append (σ : GraphSignature G) :
    ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
      σ.walkSign (p.append q) = σ.walkSign p * σ.walkSign q
  | _, _, _, .nil, q => by simp
  | _, _, _, .cons h p, q => by
    simp only [Walk.cons_append, walkSign_cons, walkSign_append σ p q, mul_assoc]

/-- The sign of a reversed walk equals the sign of the original walk. -/
theorem walkSign_reverse (σ : GraphSignature G) :
    ∀ {u v : V} (p : G.Walk u v), σ.walkSign p.reverse = σ.walkSign p
  | _, _, .nil => by simp
  | u, _, .cons (v := v) h p => by
    rw [Walk.reverse_cons, walkSign_append, walkSign_reverse σ p, walkSign_cons,
      walkSign_cons, walkSign_nil, mul_one, σ.symm v u, mul_comm]

/-- Pointwise product of two signatures on the same graph `G`. -/
def mul (σ₁ σ₂ : GraphSignature G) : GraphSignature G where
  sign u v := σ₁.sign u v * σ₂.sign u v
  symm u v := by rw [σ₁.symm, σ₂.symm]
  sq_eq_one {u v} h := by
    have h1 := σ₁.sq_eq_one h
    have h2 := σ₂.sq_eq_one h
    calc (σ₁.sign u v * σ₂.sign u v) * (σ₁.sign u v * σ₂.sign u v)
        = (σ₁.sign u v * σ₁.sign u v) * (σ₂.sign u v * σ₂.sign u v) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := mul_one 1
  eq_zero_of_not_adj {u v} h := by rw [σ₁.eq_zero_of_not_adj h, zero_mul]

/-- The sign of the product signature equals the product of the signs. -/
@[simp]
theorem mul_sign (σ₁ σ₂ : GraphSignature G) (u v : V) :
    (σ₁.mul σ₂).sign u v = σ₁.sign u v * σ₂.sign u v := by
  rw [mul]

/-- The walk sign of a product of signatures is the product of the walk signs. -/
theorem walkSign_mul (σ₁ σ₂ : GraphSignature G) :
    ∀ {u v : V} (p : G.Walk u v), (σ₁.mul σ₂).walkSign p = σ₁.walkSign p * σ₂.walkSign p
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    rw [walkSign_cons, walkSign_cons, walkSign_cons, mul_sign, walkSign_mul σ₁ σ₂ p]
    ring

/-- Signature `σ₁` is a switching of `σ₂` if there exists a vertex sign function `s : V → ℝ`
taking values in `{-1, +1}` such that `σ₁(u, v) = s(u) s(v) σ₂(u, v)` on every edge `u ~ v`. -/
def IsSwitchingOf (σ₁ σ₂ : GraphSignature G) : Prop :=
  ∃ s : V → ℝ, (∀ v, s v * s v = 1) ∧
    ∀ {u v}, G.Adj u v → σ₁.sign u v = s u * s v * σ₂.sign u v

private theorem walkSign_of_switching {σ₁ σ₂ : GraphSignature G} {s : V → ℝ}
    (hs : ∀ v, s v * s v = 1) (h : ∀ {u v}, G.Adj u v → σ₁.sign u v = s u * s v * σ₂.sign u v) :
    ∀ {u v : V} (p : G.Walk u v), σ₁.walkSign p = s u * s v * σ₂.walkSign p
  | u, _, .nil => by simp [hs u]
  | u, w, .cons (v := v) hadj p => by
    rw [walkSign_cons, walkSign_cons, h hadj, walkSign_of_switching hs h p]
    have hsv := hs v
    calc s u * s v * σ₂.sign u v * (s v * s w * σ₂.walkSign p)
        = s u * (s v * s v) * s w * (σ₂.sign u v * σ₂.walkSign p) := by ring
      _ = s u * 1 * s w * (σ₂.sign u v * σ₂.walkSign p) := by rw [hsv]
      _ = s u * s w * (σ₂.sign u v * σ₂.walkSign p) := by ring

private theorem walkSign_copy (σ : GraphSignature G) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : σ.walkSign (p.copy hu hv) = σ.walkSign p := by
  subst hu
  subst hv
  rfl

/-- Any walk with a repeated vertex splits as `q₁ ++ loop ++ q₂` with `loop.length ≥ 1`. -/
private theorem exists_split_of_not_nodup :
    ∀ {v u : V} (q : G.Walk v u), ¬ q.support.Nodup →
      ∃ (x : V) (q₁ : G.Walk v x) (loop : G.Walk x x) (q₂ : G.Walk x u),
        1 ≤ loop.length ∧ q = q₁.append (loop.append q₂)
  | _, _, .nil, h => (h (by simp)).elim
  | v, u, .cons (v := w) hvw r, h => by
    classical
    rw [Walk.support_cons, List.nodup_cons] at h
    by_cases hv : v ∈ r.support
    · refine ⟨v, .nil, .cons hvw (r.takeUntil v hv), r.dropUntil v hv, ?_, ?_⟩
      · simp
      · simp [Walk.take_spec]
    · have hr : ¬ r.support.Nodup := fun hr => h ⟨hv, hr⟩
      obtain ⟨x, q₁, loop, q₂, hlen, heq⟩ := exists_split_of_not_nodup r hr
      refine ⟨x, .cons hvw q₁, loop, q₂, hlen, ?_⟩
      rw [heq, Walk.cons_append]

/-- Every closed walk has sign `1` under `τ` whenever every cycle of `G` has sign `1` under `τ`. -/
private theorem walkSign_eq_one_of_forall_cycle (τ : GraphSignature G)
    (hcyc : ∀ {u : V} (c : G.Walk u u), c.IsCycle → τ.walkSign c = 1) :
    ∀ {n : ℕ} {u : V} (p : G.Walk u u), p.length ≤ n → τ.walkSign p = 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro u p hp
    cases p with
    | nil => simp
    | cons _ _ => simp at hp
  | succ n ih =>
    intro u p hp
    cases p with
    | nil => simp
    | cons huv q =>
      rename_i v
      by_cases hq : q.support.Nodup
      · cases q with
        | nil => exact (G.ne_of_adj huv rfl).elim
        | cons hvw r =>
          rename_i w
          by_cases hwu : w = u
          · subst hwu
            cases r with
            | nil =>
              simp only [walkSign_cons, walkSign_nil, mul_one, τ.symm v w]
              exact τ.sq_eq_one huv
            | cons h' r' =>
              exfalso
              rw [Walk.support_cons, List.nodup_cons, Walk.support_cons, List.nodup_cons] at hq
              exact hq.2.1 (Walk.end_mem_support r')
          · have hcycle : (Walk.cons huv (Walk.cons hvw r)).IsCycle := by
              rw [Walk.isCycle_def]
              refine ⟨?_, by simp, by simpa [Walk.support_cons] using hq⟩
              rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
              refine ⟨?_, (Walk.IsPath.mk' hq).isTrail.edges_nodup⟩
              intro hmem
              rw [Walk.edges_cons, List.mem_cons] at hmem
              rcases hmem with h1 | h2
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact G.ne_of_adj huv rfl
                · exact hwu rfl
              · have hv_mem : v ∈ r.support := Walk.snd_mem_support_of_mem_edges r h2
                rw [Walk.support_cons, List.nodup_cons] at hq
                exact hq.1 hv_mem
            exact hcyc _ hcycle
      · obtain ⟨x, q₁, loop, q₂, hloop_pos, hq_eq⟩ := exists_split_of_not_nodup q hq
        set rest : G.Walk u u := Walk.cons huv (q₁.append q₂)
        have hlen_sum : (Walk.cons huv q).length = loop.length + rest.length := by
          rw [hq_eq]
          simp only [rest, Walk.length_cons, Walk.length_append]
          omega
        have hrest_pos : 1 ≤ rest.length := by simp [rest]
        have hloop_sign : τ.walkSign loop = 1 := ih loop (by omega)
        have hrest_sign : τ.walkSign rest = 1 := ih rest (by omega)
        have hprod : τ.walkSign (Walk.cons huv q) = τ.walkSign loop * τ.walkSign rest := by
          rw [hq_eq]
          simp only [rest, walkSign_cons, walkSign_append]
          ring
        rw [hprod, hloop_sign, hrest_sign, one_mul]

/-- **Theorem 12 (Zaslavsky [18, Theorem 3.2])**: Given two signatures `σ₁` and `σ₂` on a simple
graph `G`, `σ₁` is a switching of `σ₂` if and only if `(G, σ₁)` and `(G, σ₂)` assign the same sign
to every cycle of `G`. -/
theorem theorem12_zaslavsky (σ₁ σ₂ : GraphSignature G) :
    σ₁.IsSwitchingOf σ₂ ↔
      ∀ {u : V} (c : G.Walk u u), c.IsCycle → σ₁.walkSign c = σ₂.walkSign c := by
  constructor
  · rintro ⟨s, hs, hsw⟩ u c _
    rw [walkSign_of_switching hs hsw c, hs u, one_mul]
  · intro hcyc
    set τ := σ₁.mul σ₂
    have hτ_cyc : ∀ {u : V} (c : G.Walk u u), c.IsCycle → τ.walkSign c = 1 := by
      intro u c hc
      rw [walkSign_mul, hcyc c hc]
      exact σ₂.walkSign_mul_self c
    have hτ_closed : ∀ {u : V} (p : G.Walk u u), τ.walkSign p = 1 :=
      fun p => walkSign_eq_one_of_forall_cycle τ hτ_cyc p le_rfl
    have hrep_reach : ∀ c : G.ConnectedComponent, ∀ v : V,
        G.connectedComponentMk v = c → G.Reachable (Classical.choose c.exists_rep) v := by
      intro c v hv
      have hrep : G.connectedComponentMk (Classical.choose c.exists_rep) = c :=
        Classical.choose_spec c.exists_rep
      exact ConnectedComponent.exact (hrep.trans hv.symm)
    let rep : V → V := fun v => Classical.choose (G.connectedComponentMk v).exists_rep
    have hreach : ∀ v : V, G.Reachable (rep v) v := fun v =>
      hrep_reach (G.connectedComponentMk v) v rfl
    let s : V → ℝ := fun v => τ.walkSign (hreach v).some
    refine ⟨s, fun v => τ.walkSign_mul_self _, fun {u v} huv => ?_⟩
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    have hr : rep u = rep v := congrArg (fun c => Classical.choose c.exists_rep) hcomp
    let pu : G.Walk (rep u) u := (hreach u).some
    let pv : G.Walk (rep v) v := (hreach v).some
    let pv' : G.Walk (rep u) v := pv.copy hr.symm rfl
    have hpv'_sign : τ.walkSign pv' = s v := walkSign_copy τ pv hr.symm rfl
    have hclosed : τ.walkSign ((pu.append (Walk.cons huv Walk.nil)).append pv'.reverse) = 1 :=
      hτ_closed _
    rw [walkSign_append, walkSign_append, walkSign_cons, walkSign_nil, mul_one,
      walkSign_reverse, hpv'_sign] at hclosed
    have hτuv : τ.sign u v = s u * s v := by
      have hsu : s u * s u = 1 := τ.walkSign_mul_self pu
      have hsv : s v * s v = 1 := τ.walkSign_mul_self pv
      change τ.sign u v = τ.walkSign pu * s v
      calc τ.sign u v = (τ.walkSign pu * τ.walkSign pu) * τ.sign u v * (s v * s v) := by
            rw [hsu, hsv]; ring
        _ = (τ.walkSign pu * τ.sign u v * s v) * (τ.walkSign pu * s v) := by ring
        _ = 1 * (τ.walkSign pu * s v) := by rw [hclosed]
        _ = τ.walkSign pu * s v := one_mul _
    have hσ₂sq : σ₂.sign u v * σ₂.sign u v = 1 := σ₂.sq_eq_one huv
    calc σ₁.sign u v = σ₁.sign u v * (σ₂.sign u v * σ₂.sign u v) := by rw [hσ₂sq, mul_one]
      _ = (σ₁.sign u v * σ₂.sign u v) * σ₂.sign u v := by ring
      _ = τ.sign u v * σ₂.sign u v := rfl
      _ = s u * s v * σ₂.sign u v := by rw [hτuv]

end GraphSignature

end Papers.lipics_mfcs_2020_62

end
