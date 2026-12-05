module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivakorn Sanguanmoo, "Domination broadcast:
   A case study on a combination of cycle graph and sunlet graph", arXiv:2011.14993,
   https://arxiv.org/abs/2011.14993v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Metric Geometry of Path, Cycle, Sunlet, and Extended Sunlet Graphs

This module formalizes under standard Lean axioms the graph families and exact metric formulas
underlying Sivakorn Sanguanmoo, *"Domination broadcast: A case study on a combination of cycle
graph and sunlet graph"*, `arXiv:2011.14993v1` (Sections 2, 3.1, 4, and 6).

All graphs and metric invariants are modeled directly on Mathlib's canonical `SimpleGraph`
infrastructure (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.edist`,
`SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.ediam`, `SimpleGraph.diam`,
`SimpleGraph.radius`, and `SimpleGraph.center`).

## Main declarations

* `Papers.arxiv_2011_14993.pathDist`, `Papers.arxiv_2011_14993.edist_pathGraph`,
  `Papers.arxiv_2011_14993.dist_pathGraph`, `Papers.arxiv_2011_14993.card_ball_pathGraph_le`:
  closed-form distance and closed-ball cardinality bound `2 * q + 1` on `SimpleGraph.pathGraph n`.
* `Papers.arxiv_2011_14993.cycleDist`, `Papers.arxiv_2011_14993.edist_cycleGraph`,
  `Papers.arxiv_2011_14993.dist_cycleGraph`, `Papers.arxiv_2011_14993.eccent_cycleGraph`,
  `Papers.arxiv_2011_14993.radius_cycleGraph`,
  `Papers.arxiv_2011_14993.card_ball_cycleGraph_le`,
  `Papers.arxiv_2011_14993.card_ball_cycleGraph_eq`: closed-form cyclic distance, neighbor step
  lemmas, eccentricity and radius `⌊m / 2⌋`, and exact closed-ball cardinality `2 * q + 1` on
  `SimpleGraph.cycleGraph m` (`3 ≤ m`).
* `Papers.arxiv_2011_14993.sunletGraph`, `Papers.arxiv_2011_14993.card_verts_sunletGraph`,
  `Papers.arxiv_2011_14993.connected_sunletGraph`,
  `Papers.arxiv_2011_14993.degree_sunletGraph_inr`: the sunlet graph $S_n$ on `Fin n ⊕ Fin n`.
* `Papers.arxiv_2011_14993.extSunletGraph`, `Papers.arxiv_2011_14993.card_verts_extSunletGraph`,
  `Papers.arxiv_2011_14993.IsBaseVertex`, `Papers.arxiv_2011_14993.IsPendantVertex`,
  `Papers.arxiv_2011_14993.IsLeafVertex`, `Papers.arxiv_2011_14993.branchSet`,
  `Papers.arxiv_2011_14993.connected_extSunletGraph`,
  `Papers.arxiv_2011_14993.sunletGraphIsoExtSunletOne`,
  `Papers.arxiv_2011_14993.cycleGraphIsoExtSunletZero`: the $m$-sunlet graph of degree $n$
  ($S_m^n$) on `Fin m ⊕ Fin m × Fin n`, structural vertex predicates, branches, and canonical
  graph isomorphisms $S_m \cong S_m^1$ and $C_m \cong S_m^0$.
* `Papers.arxiv_2011_14993.extSunletDist`, `Papers.arxiv_2011_14993.edist_extSunletGraph`,
  `Papers.arxiv_2011_14993.dist_extSunletGraph`, `Papers.arxiv_2011_14993.sunletDist`,
  `Papers.arxiv_2011_14993.edist_sunletGraph`, `Papers.arxiv_2011_14993.dist_sunletGraph`:
  exact pairwise distances on $S_m^n$ and $S_n$.
* `Papers.arxiv_2011_14993.eccent_extSunletGraph_inl`,
  `Papers.arxiv_2011_14993.eccent_extSunletGraph_inr`,
  `Papers.arxiv_2011_14993.radius_extSunletGraph`,
  `Papers.arxiv_2011_14993.center_extSunletGraph`,
  `Papers.arxiv_2011_14993.eccent_sunletGraph_inl`,
  `Papers.arxiv_2011_14993.eccent_sunletGraph_inr`,
  `Papers.arxiv_2011_14993.radius_sunletGraph`: exact eccentricities, radii
  $\mathrm{rad}(S_m^n) = \lfloor m / 2 \rfloor + n$ and
  $\mathrm{rad}(S_n) = \lfloor n / 2 \rfloor + 1$, and centers of extended sunlet and sunlet graphs.
* `Papers.arxiv_2011_14993.genSunletGraph`, `Papers.arxiv_2011_14993.connected_genSunletGraph`,
  `Papers.arxiv_2011_14993.extSunletGraphIsoGenSunlet`: the generalized sunlet graph with
  arbitrary branch lengths `len : Fin m → ℕ` and its isomorphism with `extSunletGraph m n` for
  uniform branch length `n`.

## Source correspondence

* Section 2, Terms 1–4 (`d(u, v)`, `e(v)`, `rad(G)`, `diam(G)`): Mathlib's `SimpleGraph.edist`,
  `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.radius`, `SimpleGraph.ediam`, and
  `SimpleGraph.diam`.
* Section 3.1, Definition 1 ($P_n$): `SimpleGraph.pathGraph`, `pathDist`, `edist_pathGraph`,
  `dist_pathGraph`, `card_ball_pathGraph_le`.
* Section 3.1, Definition 2 ($C_n$): `SimpleGraph.cycleGraph`, `cycleDist`, `edist_cycleGraph`,
  `dist_cycleGraph`, `card_ball_cycleGraph_le`, `card_ball_cycleGraph_eq` (used in Theorem 1).
* Section 3.1, Definition 3 ($S_n$): `sunletGraph`, `degree_sunletGraph_inr`, `sunletDist`,
  `edist_sunletGraph`, `dist_sunletGraph`, `radius_sunletGraph` (used in Theorem 2).
* Section 3.1, Definition 4 ($S_m^n$, base/pendant/leaf vertices, branches): `extSunletGraph`,
  `IsBaseVertex`, `IsPendantVertex`, `IsLeafVertex`, `branchSet`, `sunletGraphIsoExtSunletOne`,
  `cycleGraphIsoExtSunletZero`.
* Section 4, Corollary 2 ($\mathrm{rad}(S_m^n) = \lfloor m / 2 \rfloor + n$):
  `eccent_extSunletGraph_inl`, `eccent_extSunletGraph_inr`, `radius_extSunletGraph`,
  `center_extSunletGraph`, `center_extSunletGraph_ne_univ`.
* Section 6, Discussion (generalized sunlet graph): `genSunletGraph`, `connected_genSunletGraph`,
  `extSunletGraphIsoGenSunlet`.

## Formalization Notes

None in the definitions and metric results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2011_14993

/-! ### Graph isomorphism preservation helpers for eccentricity and radius -/

private lemma iso_eccent_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u : V) : H.eccent (f u) = G.eccent u := by
  rw [SimpleGraph.eccent, SimpleGraph.eccent, ← f.toEquiv.iSup_congr]
  simp [f.edist_eq]

private lemma iso_radius_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : H.radius = G.radius := by
  rw [SimpleGraph.radius, SimpleGraph.radius, ← f.toEquiv.iInf_congr]
  simp [iso_eccent_eq]

/-! ### Path graph metric and closed balls -/

/-- Absolute difference $|a - b| = \max(a, b) - \min(a, b)$ on natural numbers, giving the vertex
distance on path graphs. -/
def pathDist (a b : ℕ) : ℕ :=
  max a b - min a b

/-- Unfolding lemma for `pathDist`. -/
theorem pathDist_def (a b : ℕ) : pathDist a b = max a b - min a b :=
  rfl

/-- Distance from a natural number to itself under `pathDist` is zero. -/
@[simp, grind =]
theorem pathDist_self (a : ℕ) : pathDist a a = 0 := by
  simp [pathDist]

/-- Symmetry of `pathDist`. -/
theorem pathDist_comm (a b : ℕ) : pathDist a b = pathDist b a := by
  simp [pathDist, max_comm, min_comm]

/-- `pathDist a b` vanishes if and only if `a = b`. -/
@[simp]
theorem pathDist_eq_zero_iff {a b : ℕ} : pathDist a b = 0 ↔ a = b := by
  unfold pathDist
  omega

/-- Evaluation of `pathDist a b` when `a ≤ b`. -/
theorem pathDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : pathDist a b = b - a := by
  unfold pathDist
  omega

/-- Triangle inequality for `pathDist`. -/
theorem pathDist_triangle (a b c : ℕ) : pathDist a c ≤ pathDist a b + pathDist b c := by
  unfold pathDist
  omega

/-- Adjacent vertices in `SimpleGraph.pathGraph n` have `pathDist` equal to `1`. -/
theorem pathDist_eq_one_of_pathGraph_adj {n : ℕ} {u v : Fin n}
    (h : (SimpleGraph.pathGraph n).Adj u v) : pathDist u.val v.val = 1 := by
  have hadj := SimpleGraph.pathGraph_adj.mp h
  unfold pathDist
  omega

private lemma pathDist_le_walk_length {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) : pathDist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 : pathDist a.val b.val = 1 := pathDist_eq_one_of_pathGraph_adj hab
    have htri := pathDist_triangle a.val b.val c.val
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma edist_pathGraph_le_of_add {n : ℕ} :
    ∀ (k : ℕ) (u v : Fin n), u.val + k = v.val → (SimpleGraph.pathGraph n).edist u v ≤ k
  | 0, u, v, h => by
    obtain rfl : u = v := Fin.ext (by omega)
    simp
  | k + 1, u, v, h => by
    let w : Fin n := ⟨u.val + k, by omega⟩
    have hadj : (SimpleGraph.pathGraph n).Adj w v :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [w]; omega))
    calc
      (SimpleGraph.pathGraph n).edist u v
        ≤ (SimpleGraph.pathGraph n).edist u w + (SimpleGraph.pathGraph n).edist w v :=
        SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 :=
        add_le_add (edist_pathGraph_le_of_add k u w rfl)
          (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj))
      _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast

/-- Extended graph distance on `SimpleGraph.pathGraph n` equals `pathDist u.val v.val`. -/
@[simp, grind =]
theorem edist_pathGraph (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = pathDist u.val v.val := by
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · rw [pathDist_eq_sub_of_le huv]
      exact edist_pathGraph_le_of_add (v.val - u.val) u v (by omega)
    · rw [SimpleGraph.edist_comm, pathDist_comm, pathDist_eq_sub_of_le hvu]
      exact edist_pathGraph_le_of_add (u.val - v.val) v u (by omega)
  · refine le_iInf fun p ↦ ?_
    exact_mod_cast pathDist_le_walk_length p

/-- Metric distance on `SimpleGraph.pathGraph n` equals `pathDist u.val v.val`. -/
@[simp, grind =]
theorem dist_pathGraph (n : ℕ) (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = pathDist u.val v.val := by
  rw [SimpleGraph.dist, edist_pathGraph, ENat.toNat_natCast]

/-- Any closed ball of radius `q` in `SimpleGraph.pathGraph n` contains at most `2 * q + 1`
vertices. -/
theorem card_ball_pathGraph_le (n : ℕ) (v : Fin n) (q : ℕ) :
    (Finset.univ.filter (fun u : Fin n ↦ (SimpleGraph.pathGraph n).edist u v ≤ q)).card ≤
      2 * q + 1 := by
  let S := Finset.univ.filter (fun u : Fin n ↦ (SimpleGraph.pathGraph n).edist u v ≤ q)
  have hle : S.card ≤ (Finset.range (2 * q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun u : Fin n ↦ u.val + q - v.val) (fun u hu ↦ ?_) ?_
    · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, edist_pathGraph,
        Nat.cast_le, pathDist, Nat.max_def, Nat.min_def] at hu
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      split_ifs at hu <;> omega
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        edist_pathGraph, Nat.cast_le, pathDist, Nat.max_def, Nat.min_def] at hu₁ hu₂
      dsimp only at heq
      apply Fin.ext
      split_ifs at hu₁ hu₂ <;> omega
  simpa only [Finset.card_range] using hle

/-! ### Cycle graph metric, eccentricity, radius, and closed balls -/

/-- Cyclic distance $\min((u - v) \bmod m, (v - u) \bmod m)$ between vertices of `Fin m`. -/
def cycleDist {m : ℕ} (u v : Fin m) : ℕ :=
  min (u - v).val (v - u).val

/-- Unfolding lemma for `cycleDist`. -/
theorem cycleDist_def {m : ℕ} (u v : Fin m) :
    cycleDist u v = min (u - v).val (v - u).val :=
  rfl

private lemma fin_val_sub {m : ℕ} (u v : Fin m) :
    (u - v).val = if v.val ≤ u.val then u.val - v.val else m + u.val - v.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (Nat.lt_of_not_ge h)

/-- Cyclic distance expressed in terms of linear `pathDist` and wraparound `m - pathDist`. -/
theorem cycleDist_eq_min_pathDist {m : ℕ} (u v : Fin m) :
    cycleDist u v = min (pathDist u.val v.val) (m - pathDist u.val v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [cycleDist, fin_val_sub u v, fin_val_sub v u, pathDist]
  split_ifs <;> omega

/-- Cyclic distance from a vertex to itself is zero. -/
@[simp, grind =]
theorem cycleDist_self {m : ℕ} (u : Fin m) : cycleDist u u = 0 := by
  rw [cycleDist_eq_min_pathDist]
  simp

/-- Symmetry of `cycleDist`. -/
theorem cycleDist_comm {m : ℕ} (u v : Fin m) : cycleDist u v = cycleDist v u := by
  simp [cycleDist, min_comm]

/-- `cycleDist u v` vanishes if and only if `u = v`. -/
@[simp]
theorem cycleDist_eq_zero_iff {m : ℕ} {u v : Fin m} : cycleDist u v = 0 ↔ u = v := by
  have hu := u.isLt
  have hv := v.isLt
  rw [cycleDist_eq_min_pathDist, pathDist, Fin.ext_iff]
  omega

/-- Triangle inequality for `cycleDist`. -/
theorem cycleDist_triangle {m : ℕ} (u v w : Fin m) :
    cycleDist u w ≤ cycleDist u v + cycleDist v w := by
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  rw [cycleDist_eq_min_pathDist u w, cycleDist_eq_min_pathDist u v, cycleDist_eq_min_pathDist v w]
  unfold pathDist
  omega

/-- Cyclic distance between any two vertices of `Fin m` is at most `m / 2`. -/
theorem cycleDist_le_half {m : ℕ} (u v : Fin m) : cycleDist u v ≤ m / 2 := by
  rw [cycleDist_eq_min_pathDist]
  omega

/-- The antipodal vertex `⟨(u.val + m / 2) % m, _⟩` lies at cyclic distance `m / 2` from `u`. -/
theorem cycleDist_opposite {m : ℕ} (hm : 1 ≤ m) (u : Fin m) :
    cycleDist u ⟨(u.val + m / 2) % m, Nat.mod_lt _ hm⟩ = m / 2 := by
  have hu := u.isLt
  have hopp :
      (u.val + m / 2) % m =
        if u.val + m / 2 < m then u.val + m / 2 else u.val + m / 2 - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · calc
        (u.val + m / 2) % m = ((u.val + m / 2 - m) + m) % m := congrArg (· % m) (by omega)
        _ = (u.val + m / 2 - m) % m := Nat.add_mod_right _ _
        _ = u.val + m / 2 - m := Nat.mod_eq_of_lt (by omega)
  rw [cycleDist_eq_min_pathDist, pathDist]
  dsimp only
  rw [hopp]
  split_ifs <;> omega

/-- For `1 ≤ m`, every vertex `u : Fin m` admits an antipodal vertex at `cycleDist` equal to
`m / 2`. -/
theorem exists_cycleDist_eq_half {m : ℕ} (hm : 1 ≤ m) (u : Fin m) :
    ∃ v : Fin m, cycleDist u v = m / 2 :=
  ⟨⟨(u.val + m / 2) % m, Nat.mod_lt _ hm⟩, cycleDist_opposite hm u⟩

/-- Adjacent vertices in `SimpleGraph.cycleGraph m` have `cycleDist` equal to `1`. -/
theorem cycleDist_eq_one_of_adj {m : ℕ} {a b : Fin m}
    (hab : (SimpleGraph.cycleGraph m).Adj a b) : cycleDist a b = 1 := by
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hne : a.val ≠ b.val := fun h ↦ hab.ne (Fin.ext h)
  have hsub := SimpleGraph.cycleGraph_adj'.mp hab
  have ha : (a - b).val ≠ 0 := by rw [fin_val_sub]; split_ifs <;> omega
  have hb : (b - a).val ≠ 0 := by rw [fin_val_sub]; split_ifs <;> omega
  rw [cycleDist]
  omega

/-- If `a` and `b` are adjacent in `SimpleGraph.cycleGraph m`, then `cycleDist a w` exceeds
`cycleDist b w` by at most `1`. -/
theorem cycleDist_le_add_one_of_adj {m : ℕ} {a b : Fin m}
    (hab : (SimpleGraph.cycleGraph m).Adj a b) (w : Fin m) :
    cycleDist a w ≤ 1 + cycleDist b w := by
  rw [← cycleDist_eq_one_of_adj hab]
  exact cycleDist_triangle a b w

/-- Along an edge of `SimpleGraph.cycleGraph m`, cyclic distances to any target vertex `w` differ
by at most `1`. -/
theorem pathDist_cycleDist_le_one_of_adj {m : ℕ} {a b : Fin m}
    (hab : (SimpleGraph.cycleGraph m).Adj a b) (w : Fin m) :
    pathDist (cycleDist a w) (cycleDist b w) ≤ 1 := by
  have h1 := cycleDist_le_add_one_of_adj hab w
  have h2 := cycleDist_le_add_one_of_adj hab.symm w
  unfold pathDist
  omega

/-- For `3 ≤ m` and distinct vertices `u ≠ v` in `Fin m`, `u` has a neighbor `u'` in
`SimpleGraph.cycleGraph m` strictly closer to `v` by `1`. -/
theorem exists_adj_cycleDist_add_one_eq {m : ℕ} (hm : 3 ≤ m) {u v : Fin m} (huv : u ≠ v) :
    ∃ u' : Fin m, (SimpleGraph.cycleGraph m).Adj u u' ∧ cycleDist u' v + 1 = cycleDist u v := by
  have hu := u.isLt
  have hv := v.isLt
  have hne_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  let uSub : Fin m := ⟨if 1 ≤ u.val then u.val - 1 else m - 1, by split_ifs <;> omega⟩
  let uAdd : Fin m := ⟨if u.val + 1 < m then u.val + 1 else 0, by split_ifs <;> omega⟩
  have hadj_sub : (SimpleGraph.cycleGraph m).Adj u uSub := by
    rw [SimpleGraph.cycleGraph_adj', fin_val_sub u uSub]
    exact Or.inl (by dsimp [uSub]; split_ifs <;> omega)
  have hadj_add : (SimpleGraph.cycleGraph m).Adj u uAdd := by
    rw [SimpleGraph.cycleGraph_adj', fin_val_sub uAdd u]
    exact Or.inr (by dsimp [uAdd]; split_ifs <;> omega)
  have hstep :
      cycleDist uSub v + 1 = cycleDist u v ∨ cycleDist uAdd v + 1 = cycleDist u v := by
    rw [cycleDist_eq_min_pathDist uSub v, cycleDist_eq_min_pathDist uAdd v,
      cycleDist_eq_min_pathDist u v]
    dsimp [uSub, uAdd, pathDist]
    split_ifs <;> omega
  exact hstep.elim (fun h ↦ ⟨uSub, hadj_sub, h⟩) (fun h ↦ ⟨uAdd, hadj_add, h⟩)

private lemma cycleDist_le_walk_length {m : ℕ} {u v : Fin m}
    (p : (SimpleGraph.cycleGraph m).Walk u v) : cycleDist u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep := cycleDist_le_add_one_of_adj hab c
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma edist_cycleGraph_le_of_eq {m : ℕ} (hm : 3 ≤ m) :
    ∀ (d : ℕ) (u v : Fin m), cycleDist u v = d → (SimpleGraph.cycleGraph m).edist u v ≤ d
  | 0, u, v, hd => by
    obtain rfl : u = v := cycleDist_eq_zero_iff.mp hd
    simp
  | d + 1, u, v, hd => by
    have huv : u ≠ v := by
      rintro rfl
      simp at hd
    obtain ⟨u', hadj, hstep⟩ := exists_adj_cycleDist_add_one_eq hm huv
    calc
      (SimpleGraph.cycleGraph m).edist u v
        ≤ (SimpleGraph.cycleGraph m).edist u u' + (SimpleGraph.cycleGraph m).edist u' v :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) :=
        add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj))
          (edist_cycleGraph_le_of_eq hm d u' v (by omega))
      _ = ((d + 1 : ℕ) : ℕ∞) := by
        rw [add_comm]
        norm_cast

/-- For `3 ≤ m`, extended graph distance on `SimpleGraph.cycleGraph m` equals `cycleDist u v`. -/
theorem edist_cycleGraph {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).edist u v = cycleDist u v := by
  apply le_antisymm
  · exact edist_cycleGraph_le_of_eq hm (cycleDist u v) u v rfl
  · refine le_iInf fun p ↦ ?_
    exact_mod_cast cycleDist_le_walk_length p

/-- For `3 ≤ m`, metric distance on `SimpleGraph.cycleGraph m` equals `cycleDist u v`. -/
theorem dist_cycleGraph {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).dist u v = cycleDist u v := by
  rw [SimpleGraph.dist, edist_cycleGraph hm, ENat.toNat_natCast]

/-- Every vertex of `SimpleGraph.cycleGraph m` (`3 ≤ m`) has eccentricity `m / 2`. -/
theorem eccent_cycleGraph {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    (SimpleGraph.cycleGraph m).eccent u = (m / 2 : ℕ) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [edist_cycleGraph hm]
    exact_mod_cast cycleDist_le_half u v
  · obtain ⟨v, hv⟩ := exists_cycleDist_eq_half (by omega) u
    rw [← hv, ← edist_cycleGraph hm]
    exact SimpleGraph.edist_le_eccent

/-- The radius of `SimpleGraph.cycleGraph m` (`3 ≤ m`) is `m / 2`. -/
theorem radius_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).radius = (m / 2 : ℕ) := by
  apply le_antisymm
  · calc
      (SimpleGraph.cycleGraph m).radius
        ≤ (SimpleGraph.cycleGraph m).eccent ⟨0, by omega⟩ := SimpleGraph.radius_le_eccent
      _ = (m / 2 : ℕ) := eccent_cycleGraph hm _
  · exact le_iInf fun u ↦ (eccent_cycleGraph hm u).ge

/-- When `2 * q + 1 ≤ m` (`3 ≤ m`), every closed ball of radius `q` in `SimpleGraph.cycleGraph m`
has cardinality exactly `2 * q + 1`. -/
theorem card_ball_cycleGraph_eq {m : ℕ} (hm : 3 ≤ m) (v : Fin m) {q : ℕ} (hq : 2 * q + 1 ≤ m) :
    (Finset.univ.filter (fun u : Fin m ↦ (SimpleGraph.cycleGraph m).edist u v ≤ q)).card =
      2 * q + 1 := by
  have hv := v.isLt
  let φ : Fin (2 * q + 1) → Fin m := fun k ↦
    ⟨if v.val + k.val < q then v.val + m + k.val - q
      else if v.val + k.val < m + q then v.val + k.val - q
      else v.val + k.val - q - m, by
      have hk := k.isLt
      split_ifs <;> omega⟩
  have hball :
      Finset.univ.filter (fun u : Fin m ↦ (SimpleGraph.cycleGraph m).edist u v ≤ q) =
        Finset.univ.image φ := by
    ext u
    have hu := u.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edist_cycleGraph hm, Nat.cast_le,
      Finset.mem_image]
    constructor
    · intro hle
      rw [cycleDist] at hle
      have hsub1 := fin_val_sub u v
      have hsub2 := fin_val_sub v u
      let kval : ℕ := if (u - v).val ≤ q then q + (u - v).val else q - (v - u).val
      have hkval : kval = if (u - v).val ≤ q then q + (u - v).val else q - (v - u).val := rfl
      have hk_lt : kval < 2 * q + 1 := by split_ifs at hkval <;> omega
      refine ⟨⟨kval, hk_lt⟩, Fin.ext ?_⟩
      change (if v.val + kval < q then v.val + m + kval - q
        else if v.val + kval < m + q then v.val + kval - q
        else v.val + kval - q - m) = u.val
      split_ifs at hsub1 hsub2 hkval ⊢ <;> omega
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      rw [cycleDist_eq_min_pathDist]
      dsimp [φ, pathDist]
      split_ifs <;> omega
  have hinj : Function.Injective φ := by
    intro k₁ k₂ heq
    have hk₁ := k₁.isLt
    have hk₂ := k₂.isLt
    have hval : (φ k₁).val = (φ k₂).val := congrArg Fin.val heq
    dsimp [φ] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  rw [hball, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Any closed ball of radius `q` in `SimpleGraph.cycleGraph m` (`3 ≤ m`) has cardinality at most
`2 * q + 1`. -/
theorem card_ball_cycleGraph_le {m : ℕ} (hm : 3 ≤ m) (v : Fin m) (q : ℕ) :
    (Finset.univ.filter (fun u : Fin m ↦ (SimpleGraph.cycleGraph m).edist u v ≤ q)).card ≤
      2 * q + 1 := by
  rcases le_or_gt (2 * q + 1) m with hq | hq
  · exact (card_ball_cycleGraph_eq hm v hq).le
  · exact (Finset.card_filter_le _ _).trans (by simp; omega)

/-! ### Sunlet graph $S_n$ and extended sunlet graph $S_m^n$ -/

/-- The sunlet graph $S_n$ on `2 * n` vertices (`Fin n ⊕ Fin n`), obtained by attaching one pendant
vertex `.inr i` to each vertex `.inl i` of the cycle graph `SimpleGraph.cycleGraph n`. -/
def sunletGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inl j => (SimpleGraph.cycleGraph n).Adj i j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | .inr _, .inr _ => False
  symm.symm u v h := by
    rcases u with i | i <;> rcases v with j | j
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h
  loopless.irrefl u h := by
    rcases u with i | i
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl i h
    · exact h

/-- Decidable adjacency on `sunletGraph n`. -/
instance instDecidableRelSunletGraphAdj (n : ℕ) : DecidableRel (sunletGraph n).Adj :=
  fun u v ↦
    match u, v with
    | .inl i, .inl j => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph n).Adj i j))
    | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
    | .inr i, .inl j => inferInstanceAs (Decidable (i = j))
    | .inr _, .inr _ => isFalse not_false

@[simp, grind =]
theorem sunletGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (sunletGraph n).Adj (.inl i) (.inl j) ↔ (SimpleGraph.cycleGraph n).Adj i j :=
  Iff.rfl

@[simp, grind =]
theorem sunletGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (sunletGraph n).Adj (.inl i) (.inr j) ↔ i = j :=
  Iff.rfl

@[simp, grind =]
theorem sunletGraph_adj_inr_inl (n : ℕ) (i j : Fin n) :
    (sunletGraph n).Adj (.inr i) (.inl j) ↔ i = j :=
  Iff.rfl

@[simp]
theorem not_sunletGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    ¬(sunletGraph n).Adj (.inr i) (.inr j) :=
  id

/-- The vertex type `Fin n ⊕ Fin n` of `sunletGraph n` has cardinality `2 * n`. -/
theorem card_verts_sunletGraph (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
  simp [two_mul]

/-- The neighbor finset of pendant vertex `.inr i` in `sunletGraph n` is `{.inl i}`. -/
@[simp]
theorem neighborFinset_sunletGraph_inr (n : ℕ) (i : Fin n) :
    (sunletGraph n).neighborFinset (.inr i) = {.inl i} := by
  ext v
  rcases v with j | j <;> simp [eq_comm]

/-- Every pendant vertex `.inr i` of `sunletGraph n` has degree `1`. -/
@[simp, grind =]
theorem degree_sunletGraph_inr (n : ℕ) (i : Fin n) :
    (sunletGraph n).degree (.inr i) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_sunletGraph_inr,
    Finset.card_singleton]

/-- The extended sunlet graph ($m$-sunlet graph of degree $n$, denoted $S_m^n$) on
`Fin m ⊕ Fin m × Fin n`, obtained by attaching a path `SimpleGraph.pathGraph n` of $n$ pendant
vertices to each cycle vertex `.inl i` of `SimpleGraph.cycleGraph m`. -/
def extSunletGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin m × Fin n) where
  Adj
    | .inl i, .inl i' => (SimpleGraph.cycleGraph m).Adj i i'
    | .inl i, .inr p => i = p.1 ∧ p.2.val = 0
    | .inr p, .inl i' => p.1 = i' ∧ p.2.val = 0
    | .inr p, .inr p' => p.1 = p'.1 ∧ (SimpleGraph.pathGraph n).Adj p.2 p'.2
  symm.symm u v h := by
    rcases u with i | p <;> rcases v with i' | p'
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u h := by
    rcases u with i | p
    · exact (SimpleGraph.cycleGraph m).loopless.irrefl i h
    · exact (SimpleGraph.pathGraph n).loopless.irrefl p.2 h.2

/-- Decidable adjacency on `extSunletGraph m n`. -/
instance instDecidableRelExtSunletGraphAdj (m n : ℕ) :
    DecidableRel (extSunletGraph m n).Adj :=
  fun u v ↦
    match u, v with
    | .inl i, .inl i' => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph m).Adj i i'))
    | .inl i, .inr p => inferInstanceAs (Decidable (i = p.1 ∧ p.2.val = 0))
    | .inr p, .inl i' => inferInstanceAs (Decidable (p.1 = i' ∧ p.2.val = 0))
    | .inr p, .inr p' =>
      inferInstanceAs (Decidable (p.1 = p'.1 ∧ (SimpleGraph.pathGraph n).Adj p.2 p'.2))

@[simp, grind =]
theorem extSunletGraph_adj_inl_inl (m n : ℕ) (i i' : Fin m) :
    (extSunletGraph m n).Adj (.inl i) (.inl i') ↔ (SimpleGraph.cycleGraph m).Adj i i' :=
  Iff.rfl

@[simp, grind =]
theorem extSunletGraph_adj_inl_inr (m n : ℕ) (i : Fin m) (p : Fin m × Fin n) :
    (extSunletGraph m n).Adj (.inl i) (.inr p) ↔ i = p.1 ∧ p.2.val = 0 :=
  Iff.rfl

@[simp, grind =]
theorem extSunletGraph_adj_inr_inl (m n : ℕ) (p : Fin m × Fin n) (i' : Fin m) :
    (extSunletGraph m n).Adj (.inr p) (.inl i') ↔ p.1 = i' ∧ p.2.val = 0 :=
  Iff.rfl

@[simp, grind =]
theorem extSunletGraph_adj_inr_inr (m n : ℕ) (p p' : Fin m × Fin n) :
    (extSunletGraph m n).Adj (.inr p) (.inr p') ↔
      p.1 = p'.1 ∧ (SimpleGraph.pathGraph n).Adj p.2 p'.2 :=
  Iff.rfl

/-- The vertex type `Fin m ⊕ Fin m × Fin n` of `extSunletGraph m n` has cardinality `m + m * n`. -/
theorem card_verts_extSunletGraph (m n : ℕ) :
    Fintype.card (Fin m ⊕ Fin m × Fin n) = m + m * n := by
  simp

/-- Predicate identifying base vertices (vertices lying on the central cycle $C_m$) of
`extSunletGraph m n`. -/
def IsBaseVertex {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) : Prop :=
  ∃ i : Fin m, v = .inl i

/-- Unfolding lemma for `IsBaseVertex`. -/
theorem isBaseVertex_def {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) :
    IsBaseVertex v ↔ ∃ i : Fin m, v = .inl i :=
  Iff.rfl

@[simp]
theorem isBaseVertex_inl {m n : ℕ} (i : Fin m) :
    IsBaseVertex (n := n) (.inl i) :=
  ⟨i, rfl⟩

@[simp]
theorem not_isBaseVertex_inr {m n : ℕ} (p : Fin m × Fin n) :
    ¬IsBaseVertex (.inr p) := by
  rintro ⟨i, h⟩
  cases h

/-- Predicate identifying pendant vertices (vertices lying on the attached paths $P_n$) of
`extSunletGraph m n`. -/
def IsPendantVertex {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) : Prop :=
  ∃ (i : Fin m) (j : Fin n), v = .inr (i, j)

/-- Unfolding lemma for `IsPendantVertex`. -/
theorem isPendantVertex_def {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) :
    IsPendantVertex v ↔ ∃ (i : Fin m) (j : Fin n), v = .inr (i, j) :=
  Iff.rfl

@[simp]
theorem not_isPendantVertex_inl {m n : ℕ} (i : Fin m) :
    ¬IsPendantVertex (n := n) (.inl i) := by
  rintro ⟨_, _, h⟩
  cases h

@[simp]
theorem isPendantVertex_inr {m n : ℕ} (p : Fin m × Fin n) :
    IsPendantVertex (.inr p) :=
  ⟨p.1, p.2, by cases p; rfl⟩

/-- Every vertex of `extSunletGraph m n` is either a base vertex or a pendant vertex. -/
theorem isBaseVertex_iff_not_isPendantVertex {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) :
    IsBaseVertex v ↔ ¬IsPendantVertex v := by
  rcases v with i | p <;> simp

/-- Predicate identifying leaf vertices (outermost pendant vertices `j.val + 1 = n`) of
`extSunletGraph m n`. -/
def IsLeafVertex {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) : Prop :=
  ∃ (i : Fin m) (j : Fin n), v = .inr (i, j) ∧ j.val + 1 = n

/-- Unfolding lemma for `IsLeafVertex`. -/
theorem isLeafVertex_def {m n : ℕ} (v : Fin m ⊕ Fin m × Fin n) :
    IsLeafVertex v ↔ ∃ (i : Fin m) (j : Fin n), v = .inr (i, j) ∧ j.val + 1 = n :=
  Iff.rfl

@[simp]
theorem not_isLeafVertex_inl {m n : ℕ} (i : Fin m) :
    ¬IsLeafVertex (n := n) (.inl i) := by
  rintro ⟨_, _, h, _⟩
  cases h

@[simp, grind =]
theorem isLeafVertex_inr {m n : ℕ} (p : Fin m × Fin n) :
    IsLeafVertex (.inr p) ↔ p.2.val + 1 = n := by
  rcases p with ⟨i, j⟩
  simp [IsLeafVertex]

/-- Every leaf vertex of `extSunletGraph m n` is a pendant vertex. -/
theorem IsLeafVertex.isPendantVertex {m n : ℕ} {v : Fin m ⊕ Fin m × Fin n}
    (hv : IsLeafVertex v) : IsPendantVertex v := by
  rcases hv with ⟨i, j, rfl, _⟩
  exact ⟨i, j, rfl⟩

/-- Every leaf vertex of `extSunletGraph m n` has degree `1`. -/
theorem degree_extSunletGraph_of_isLeafVertex {m n : ℕ} {v : Fin m ⊕ Fin m × Fin n}
    (hv : IsLeafVertex v) : (extSunletGraph m n).degree v = 1 := by
  rcases hv with ⟨i, j, rfl, hj⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · have hsingle : (extSunletGraph m n).neighborFinset (.inr (i, j)) = {.inl i} := by
      ext w
      rcases w with i' | ⟨i', j'⟩
      · simp [hj0, eq_comm]
      · simp only [SimpleGraph.mem_neighborFinset, extSunletGraph_adj_inr_inr,
          SimpleGraph.pathGraph_adj, Finset.mem_singleton, reduceCtorEq, iff_false]
        have hj' := j'.isLt
        omega
    rw [hsingle, Finset.card_singleton]
  · let prev : Fin n := ⟨j.val - 1, by omega⟩
    have hsingle : (extSunletGraph m n).neighborFinset (.inr (i, j)) = {.inr (i, prev)} := by
      ext w
      rcases w with i' | ⟨i', j'⟩
      · simp [hj0]
      · simp only [SimpleGraph.mem_neighborFinset, extSunletGraph_adj_inr_inr,
          SimpleGraph.pathGraph_adj, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq,
          Fin.ext_iff]
        have hj' := j'.isLt
        dsimp [prev]
        omega
    rw [hsingle, Finset.card_singleton]

/-- The `i`-th branch of `extSunletGraph m n`, consisting of the base vertex `.inl i` together
with all pendant vertices `.inr (i, j)` attached to `.inl i`. -/
def branchSet (m n : ℕ) (i : Fin m) : Set (Fin m ⊕ Fin m × Fin n) :=
  {.inl i} ∪ {v | ∃ j : Fin n, v = .inr (i, j)}

/-- Unfolding lemma for `branchSet`. -/
theorem branchSet_def (m n : ℕ) (i : Fin m) :
    branchSet m n i = {.inl i} ∪ {v | ∃ j : Fin n, v = .inr (i, j)} :=
  rfl

@[simp, grind =]
theorem mem_branchSet_inl (m n : ℕ) (i i' : Fin m) :
    .inl i' ∈ branchSet m n i ↔ i' = i := by
  simp [branchSet]

@[simp, grind =]
theorem mem_branchSet_inr (m n : ℕ) (i : Fin m) (p : Fin m × Fin n) :
    .inr p ∈ branchSet m n i ↔ p.1 = i := by
  rcases p with ⟨i', j⟩
  simp [branchSet, eq_comm]

/-- Distinct cycle indices determine disjoint branches in `extSunletGraph m n`. -/
theorem disjoint_branchSet {m n : ℕ} {i i' : Fin m} (hne : i ≠ i') :
    Disjoint (branchSet m n i) (branchSet m n i') := by
  rw [Set.disjoint_left]
  rintro (k | p) hk hk' <;> simp_all

private def extSunletBaseHom (m n : ℕ) : SimpleGraph.cycleGraph m →g extSunletGraph m n where
  toFun := Sum.inl
  map_rel' h := h

private def extSunletBranchPathHom (m n : ℕ) (i : Fin m) :
    SimpleGraph.pathGraph n →g extSunletGraph m n where
  toFun j := .inr (i, j)
  map_rel' h := ⟨rfl, h⟩

private lemma reachable_inl_extSunletGraph (m n : ℕ) :
    ∀ v : Fin m ⊕ Fin m × Fin n, ∃ i : Fin m, (extSunletGraph m n).Reachable (.inl i) v
  | .inl i => ⟨i, SimpleGraph.Reachable.refl _⟩
  | .inr (i, j) => by
    let z : Fin n := ⟨0, j.pos⟩
    have hadj : (extSunletGraph m n).Adj (.inl i) (.inr (i, z)) := ⟨rfl, rfl⟩
    have hp : (SimpleGraph.pathGraph n).Reachable z j := SimpleGraph.preconnected_pathGraph n z j
    exact ⟨i, hadj.reachable.trans (hp.map (extSunletBranchPathHom m n i))⟩

/-- For `1 ≤ m`, the extended sunlet graph `extSunletGraph m n` is connected. -/
theorem connected_extSunletGraph {m n : ℕ} (hm : 1 ≤ m) :
    (extSunletGraph m n).Connected where
  nonempty := ⟨.inl ⟨0, hm⟩⟩
  preconnected u v := by
    obtain ⟨i, hi⟩ := reachable_inl_extSunletGraph m n u
    obtain ⟨i', hi'⟩ := reachable_inl_extSunletGraph m n v
    have hc : (extSunletGraph m n).Reachable (.inl i) (.inl i') :=
      (SimpleGraph.preconnected_cycleGraph i i').map (extSunletBaseHom m n)
    exact hi.symm.trans (hc.trans hi')

/-- Canonical graph isomorphism $S_m \cong S_m^1$ between `sunletGraph m` and
`extSunletGraph m 1`. -/
def sunletGraphIsoExtSunletOne (m : ℕ) : sunletGraph m ≃g extSunletGraph m 1 where
  toFun
    | .inl i => .inl i
    | .inr i => .inr (i, 0)
  invFun
    | .inl i => .inl i
    | .inr (i, _) => .inr i
  left_inv u := by rcases u with i | i <;> rfl
  right_inv v := by
    rcases v with i | ⟨i, j⟩
    · rfl
    · simp [Fin.eq_zero j]
  map_rel_iff' {u v} := by rcases u with i | i <;> rcases v with j | j <;> simp

@[simp, grind =]
theorem sunletGraphIsoExtSunletOne_apply_inl (m : ℕ) (i : Fin m) :
    sunletGraphIsoExtSunletOne m (.inl i) = .inl i :=
  rfl

@[simp, grind =]
theorem sunletGraphIsoExtSunletOne_apply_inr (m : ℕ) (i : Fin m) :
    sunletGraphIsoExtSunletOne m (.inr i) = .inr (i, 0) :=
  rfl

@[simp, grind =]
theorem sunletGraphIsoExtSunletOne_symm_apply_inl (m : ℕ) (i : Fin m) :
    (sunletGraphIsoExtSunletOne m).symm (.inl i) = .inl i :=
  rfl

@[simp, grind =]
theorem sunletGraphIsoExtSunletOne_symm_apply_inr (m : ℕ) (p : Fin m × Fin 1) :
    (sunletGraphIsoExtSunletOne m).symm (.inr p) = .inr p.1 :=
  rfl

/-- Canonical graph isomorphism $C_m \cong S_m^0$ between `SimpleGraph.cycleGraph m` and
`extSunletGraph m 0`. -/
def cycleGraphIsoExtSunletZero (m : ℕ) : SimpleGraph.cycleGraph m ≃g extSunletGraph m 0 where
  toFun := Sum.inl
  invFun
    | .inl i => i
    | .inr (_, j) => j.elim0
  left_inv _ := rfl
  right_inv v := by
    rcases v with i | ⟨_, j⟩
    · rfl
    · exact j.elim0
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem cycleGraphIsoExtSunletZero_apply (m : ℕ) (i : Fin m) :
    cycleGraphIsoExtSunletZero m i = .inl i :=
  rfl

@[simp, grind =]
theorem cycleGraphIsoExtSunletZero_symm_apply_inl (m : ℕ) (i : Fin m) :
    (cycleGraphIsoExtSunletZero m).symm (.inl i) = i :=
  rfl

/-- For `1 ≤ n`, the sunlet graph `sunletGraph n` is connected. -/
theorem connected_sunletGraph {n : ℕ} (hn : 1 ≤ n) : (sunletGraph n).Connected where
  nonempty := ⟨.inl ⟨0, hn⟩⟩
  preconnected u v := by
    have hr := (connected_extSunletGraph (n := 1) hn).preconnected
      (sunletGraphIsoExtSunletOne n u) (sunletGraphIsoExtSunletOne n v)
    simpa using hr.map (sunletGraphIsoExtSunletOne n).symm.toHom

/-! ### Exact metric, eccentricity, radius, and center of $S_m^n$ and $S_n$ -/

/-- Closed-form vertex distance formula on `extSunletGraph m n`. -/
def extSunletDist {m n : ℕ} :
    Fin m ⊕ Fin m × Fin n → Fin m ⊕ Fin m × Fin n → ℕ
  | .inl i, .inl i' => cycleDist i i'
  | .inl i, .inr (i', j) => cycleDist i i' + (j.val + 1)
  | .inr (i, j), .inl i' => (j.val + 1) + cycleDist i i'
  | .inr (i, j), .inr (i', j') =>
    if i = i' then pathDist j.val j'.val
    else (j.val + 1) + cycleDist i i' + (j'.val + 1)

@[simp, grind =]
theorem extSunletDist_inl_inl {m n : ℕ} (i i' : Fin m) :
    extSunletDist (n := n) (.inl i) (.inl i') = cycleDist i i' :=
  rfl

@[simp, grind =]
theorem extSunletDist_inl_inr {m n : ℕ} (i : Fin m) (p : Fin m × Fin n) :
    extSunletDist (.inl i) (.inr p) = cycleDist i p.1 + (p.2.val + 1) :=
  rfl

@[simp, grind =]
theorem extSunletDist_inr_inl {m n : ℕ} (p : Fin m × Fin n) (i' : Fin m) :
    extSunletDist (.inr p) (.inl i') = (p.2.val + 1) + cycleDist p.1 i' :=
  rfl

@[simp, grind =]
theorem extSunletDist_inr_inr {m n : ℕ} (p p' : Fin m × Fin n) :
    extSunletDist (.inr p) (.inr p') =
      if p.1 = p'.1 then pathDist p.2.val p'.2.val
      else (p.2.val + 1) + cycleDist p.1 p'.1 + (p'.2.val + 1) :=
  rfl

/-- Distance from a vertex to itself under `extSunletDist` is zero. -/
@[simp, grind =]
theorem extSunletDist_self {m n : ℕ} (u : Fin m ⊕ Fin m × Fin n) :
    extSunletDist u u = 0 := by
  rcases u with i | ⟨i, j⟩ <;> simp

/-- Symmetry of `extSunletDist`. -/
theorem extSunletDist_comm {m n : ℕ} (u v : Fin m ⊕ Fin m × Fin n) :
    extSunletDist u v = extSunletDist v u := by
  rcases u with i | ⟨i, j⟩ <;> rcases v with i' | ⟨i', j'⟩
  · exact cycleDist_comm i i'
  · simp [cycleDist_comm, add_comm]
  · simp [cycleDist_comm, add_comm]
  · rcases eq_or_ne i i' with rfl | hne
    · simp [pathDist_comm]
    · simp only [extSunletDist_inr_inr, hne, hne.symm, ↓reduceIte, cycleDist_comm i i']
      omega

/-- Triangle inequality for `extSunletDist`. -/
theorem extSunletDist_triangle {m n : ℕ} (u v w : Fin m ⊕ Fin m × Fin n) :
    extSunletDist u w ≤ extSunletDist u v + extSunletDist v w := by
  rcases u with i | ⟨i, j⟩ <;> rcases v with k | ⟨k, l⟩ <;> rcases w with i' | ⟨i', j'⟩
  · exact cycleDist_triangle i k i'
  · have h := cycleDist_triangle i k i'
    simp only [extSunletDist_inl_inr, extSunletDist_inl_inl]; omega
  · have h := cycleDist_triangle i k i'
    simp only [extSunletDist_inl_inl, extSunletDist_inl_inr, extSunletDist_inr_inl]; omega
  · rcases eq_or_ne k i' with rfl | hne <;>
      simp only [extSunletDist_inl_inr, extSunletDist_inr_inr, ↓reduceIte, pathDist]
    · omega
    · simp only [hne, ↓reduceIte]; have h := cycleDist_triangle i k i'; omega
  · have h := cycleDist_triangle i k i'
    simp only [extSunletDist_inr_inl, extSunletDist_inl_inl]; omega
  · rcases eq_or_ne i i' with rfl | hne <;>
      simp only [extSunletDist_inr_inr, extSunletDist_inr_inl, extSunletDist_inl_inr, pathDist]
    · simp only [↓reduceIte]; omega
    · simp only [hne, ↓reduceIte]; have h := cycleDist_triangle i k i'; omega
  · rcases eq_or_ne i k with rfl | hne <;>
      simp only [extSunletDist_inr_inl, extSunletDist_inr_inr, pathDist]
    · simp only [↓reduceIte]; omega
    · simp only [hne, ↓reduceIte]; have h := cycleDist_triangle i k i'; omega
  · rcases eq_or_ne i i' with rfl | hii'
    · rcases eq_or_ne i k with rfl | hik
      · simpa using pathDist_triangle j.val l.val j'.val
      · simp only [extSunletDist_inr_inr, ↓reduceIte, hik, hik.symm, pathDist]; omega
    · rcases eq_or_ne i k with rfl | hik
      · simp only [extSunletDist_inr_inr, hii', ↓reduceIte, pathDist]; omega
      · rcases eq_or_ne k i' with rfl | hki'
        · simp only [extSunletDist_inr_inr, hii', ↓reduceIte, pathDist]; omega
        · have h := cycleDist_triangle i k i'
          simp only [extSunletDist_inr_inr, hii', hik, hki', ↓reduceIte]; omega

private lemma extSunletDist_eq_one_of_adj {m n : ℕ} {u v : Fin m ⊕ Fin m × Fin n}
    (h : (extSunletGraph m n).Adj u v) : extSunletDist u v = 1 := by
  rcases u with i | ⟨i, j⟩ <;> rcases v with i' | ⟨i', j'⟩
  · exact cycleDist_eq_one_of_adj h
  · rcases h with ⟨rfl, hj⟩; dsimp at hj; simp [hj]
  · rcases h with ⟨rfl, hj⟩; dsimp at hj; simp [hj]
  · rcases h with ⟨rfl, hadj⟩; simp [pathDist_eq_one_of_pathGraph_adj hadj]

private lemma extSunletDist_le_walk_length {m n : ℕ} {u v : Fin m ⊕ Fin m × Fin n}
    (p : (extSunletGraph m n).Walk u v) : extSunletDist u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 := extSunletDist_eq_one_of_adj hab
    have htri := extSunletDist_triangle a b c
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma edist_extSunletGraph_inl_inr_same_le (m n : ℕ) (i : Fin m) (j : Fin n) :
    (extSunletGraph m n).edist (.inl i) (.inr (i, j)) ≤ (j.val + 1 : ℕ) := by
  let z : Fin n := ⟨0, j.pos⟩
  have hadj : (extSunletGraph m n).Adj (.inl i) (.inr (i, z)) := ⟨rfl, rfl⟩
  have hpath : (extSunletGraph m n).edist (.inr (i, z)) (.inr (i, j)) ≤ (j.val : ℕ) := by
    calc
      (extSunletGraph m n).edist (.inr (i, z)) (.inr (i, j))
        ≤ (SimpleGraph.pathGraph n).edist z j := (extSunletBranchPathHom m n i).edist_le z j
      _ = (j.val : ℕ) := by rw [edist_pathGraph]; dsimp [z, pathDist]; simp
  calc
    (extSunletGraph m n).edist (.inl i) (.inr (i, j))
      ≤ (extSunletGraph m n).edist (.inl i) (.inr (i, z)) +
          (extSunletGraph m n).edist (.inr (i, z)) (.inr (i, j)) := SimpleGraph.edist_triangle
    _ ≤ 1 + (j.val : ℕ) :=
      add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)) hpath
    _ = ((j.val + 1 : ℕ) : ℕ∞) := by rw [add_comm]; norm_cast

/-- For `3 ≤ m`, extended graph distance on `extSunletGraph m n` equals `extSunletDist u v`. -/
theorem edist_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) (u v : Fin m ⊕ Fin m × Fin n) :
    (extSunletGraph m n).edist u v = extSunletDist u v := by
  apply le_antisymm
  · have hbase : ∀ i i' : Fin m,
        (extSunletGraph m n).edist (.inl i) (.inl i') ≤ (cycleDist i i' : ℕ) := fun i i' ↦
      ((extSunletBaseHom m n).edist_le i i').trans_eq (edist_cycleGraph hm i i')
    rcases u with i | ⟨i, j⟩ <;> rcases v with i' | ⟨i', j'⟩
    · exact hbase i i'
    · calc
        (extSunletGraph m n).edist (.inl i) (.inr (i', j'))
          ≤ (extSunletGraph m n).edist (.inl i) (.inl i') +
              (extSunletGraph m n).edist (.inl i') (.inr (i', j')) := SimpleGraph.edist_triangle
        _ ≤ (cycleDist i i' : ℕ) + (j'.val + 1 : ℕ) :=
          add_le_add (hbase i i') (edist_extSunletGraph_inl_inr_same_le m n i' j')
        _ = ((cycleDist i i' + (j'.val + 1) : ℕ) : ℕ∞) := by norm_cast
    · calc
        (extSunletGraph m n).edist (.inr (i, j)) (.inl i')
          ≤ (extSunletGraph m n).edist (.inr (i, j)) (.inl i) +
              (extSunletGraph m n).edist (.inl i) (.inl i') := SimpleGraph.edist_triangle
        _ ≤ (j.val + 1 : ℕ) + (cycleDist i i' : ℕ) := by
          rw [@SimpleGraph.edist_comm _ (extSunletGraph m n) (.inr (i, j)) (.inl i)]
          exact add_le_add (edist_extSunletGraph_inl_inr_same_le m n i j) (hbase i i')
        _ = (((j.val + 1) + cycleDist i i' : ℕ) : ℕ∞) := by norm_cast
    · rcases eq_or_ne i i' with rfl | hii'
      · simp only [extSunletDist_inr_inr, ↓reduceIte]
        exact ((extSunletBranchPathHom m n i).edist_le j j').trans_eq (edist_pathGraph n j j')
      · simp only [extSunletDist_inr_inr, hii', ↓reduceIte]
        calc
          (extSunletGraph m n).edist (.inr (i, j)) (.inr (i', j'))
            ≤ (extSunletGraph m n).edist (.inr (i, j)) (.inl i) +
                ((extSunletGraph m n).edist (.inl i) (.inl i') +
                  (extSunletGraph m n).edist (.inl i') (.inr (i', j'))) :=
            SimpleGraph.edist_triangle.trans (add_le_add le_rfl SimpleGraph.edist_triangle)
          _ ≤ (j.val + 1 : ℕ) + ((cycleDist i i' : ℕ) + (j'.val + 1 : ℕ)) := by
            rw [@SimpleGraph.edist_comm _ (extSunletGraph m n) (.inr (i, j)) (.inl i)]
            exact add_le_add (edist_extSunletGraph_inl_inr_same_le m n i j)
              (add_le_add (hbase i i') (edist_extSunletGraph_inl_inr_same_le m n i' j'))
          _ = (((j.val + 1) + cycleDist i i' + (j'.val + 1) : ℕ) : ℕ∞) := by
            rw [← add_assoc]; norm_cast
  · refine le_iInf fun p ↦ ?_
    exact_mod_cast extSunletDist_le_walk_length p

/-- For `3 ≤ m`, metric distance on `extSunletGraph m n` equals `extSunletDist u v`. -/
theorem dist_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) (u v : Fin m ⊕ Fin m × Fin n) :
    (extSunletGraph m n).dist u v = extSunletDist u v := by
  rw [SimpleGraph.dist, edist_extSunletGraph hm, ENat.toNat_natCast]

/-- Closed-form vertex distance formula on `sunletGraph n`. -/
def sunletDist {n : ℕ} : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℕ
  | .inl i, .inl j => cycleDist i j
  | .inl i, .inr j => cycleDist i j + 1
  | .inr i, .inl j => 1 + cycleDist i j
  | .inr i, .inr j => if i = j then 0 else 1 + cycleDist i j + 1

@[simp, grind =]
theorem sunletDist_inl_inl {n : ℕ} (i j : Fin n) :
    sunletDist (.inl i) (.inl j) = cycleDist i j :=
  rfl

@[simp, grind =]
theorem sunletDist_inl_inr {n : ℕ} (i j : Fin n) :
    sunletDist (.inl i) (.inr j) = cycleDist i j + 1 :=
  rfl

@[simp, grind =]
theorem sunletDist_inr_inl {n : ℕ} (i j : Fin n) :
    sunletDist (.inr i) (.inl j) = 1 + cycleDist i j :=
  rfl

@[simp, grind =]
theorem sunletDist_inr_inr {n : ℕ} (i j : Fin n) :
    sunletDist (.inr i) (.inr j) = if i = j then 0 else 1 + cycleDist i j + 1 :=
  rfl

/-- Compatibility of `sunletDist` and `extSunletDist` under `sunletGraphIsoExtSunletOne`. -/
@[simp]
theorem extSunletDist_sunletGraphIsoExtSunletOne (n : ℕ) (u v : Fin n ⊕ Fin n) :
    extSunletDist (sunletGraphIsoExtSunletOne n u) (sunletGraphIsoExtSunletOne n v) =
      sunletDist u v := by
  rcases u with i | i <;> rcases v with j | j <;> simp

/-- For `3 ≤ n`, extended graph distance on `sunletGraph n` equals `sunletDist u v`, transported
via `sunletGraphIsoExtSunletOne`. -/
theorem edist_sunletGraph {n : ℕ} (hn : 3 ≤ n) (u v : Fin n ⊕ Fin n) :
    (sunletGraph n).edist u v = sunletDist u v := by
  rw [← (sunletGraphIsoExtSunletOne n).edist_eq u v, edist_extSunletGraph hn,
    extSunletDist_sunletGraphIsoExtSunletOne]

/-- For `3 ≤ n`, metric distance on `sunletGraph n` equals `sunletDist u v`, transported via
`sunletGraphIsoExtSunletOne`. -/
theorem dist_sunletGraph {n : ℕ} (hn : 3 ≤ n) (u v : Fin n ⊕ Fin n) :
    (sunletGraph n).dist u v = sunletDist u v := by
  rw [SimpleGraph.dist, edist_sunletGraph hn, ENat.toNat_natCast]

/-- Every base vertex `.inl i` of `extSunletGraph m n` (`3 ≤ m`) has eccentricity `m / 2 + n`. -/
theorem eccent_extSunletGraph_inl {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (extSunletGraph m n).eccent (.inl i) = (m / 2 + n : ℕ) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    rintro (i' | ⟨i', j'⟩)
    · rw [edist_extSunletGraph hm, extSunletDist_inl_inl]
      have h := cycleDist_le_half i i'
      exact_mod_cast (by omega : cycleDist i i' ≤ m / 2 + n)
    · rw [edist_extSunletGraph hm, extSunletDist_inl_inr]
      have h := cycleDist_le_half i i'
      have hj' := j'.isLt
      exact_mod_cast (by omega : cycleDist i i' + (j'.val + 1) ≤ m / 2 + n)
  · let opp : Fin m := ⟨(i.val + m / 2) % m, Nat.mod_lt _ (by omega)⟩
    have hopp : cycleDist i opp = m / 2 := cycleDist_opposite (by omega) i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hed : (extSunletGraph m 0).edist (.inl i) (.inl opp) = (m / 2 + 0 : ℕ) := by
        rw [edist_extSunletGraph hm, extSunletDist_inl_inl, hopp, Nat.add_zero]
      rw [← hed]
      exact SimpleGraph.edist_le_eccent
    · let leaf : Fin n := ⟨n - 1, by omega⟩
      have hed : (extSunletGraph m n).edist (.inl i) (.inr (opp, leaf)) = (m / 2 + n : ℕ) := by
        rw [edist_extSunletGraph hm, extSunletDist_inl_inr]
        dsimp [leaf]
        rw [hopp, Nat.sub_add_cancel hn]
      rw [← hed]
      exact SimpleGraph.edist_le_eccent

/-- Every pendant vertex `.inr (i, j)` of `extSunletGraph m n` (`3 ≤ m`) has eccentricity
`j.val + 1 + m / 2 + n`. -/
theorem eccent_extSunletGraph_inr {m n : ℕ} (hm : 3 ≤ m) (i : Fin m) (j : Fin n) :
    (extSunletGraph m n).eccent (.inr (i, j)) = (j.val + 1 + m / 2 + n : ℕ) := by
  have hn : 1 ≤ n := j.pos
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    rintro (i' | ⟨i', j'⟩)
    · rw [edist_extSunletGraph hm, extSunletDist_inr_inl]
      have h := cycleDist_le_half i i'
      exact_mod_cast (by omega : (j.val + 1) + cycleDist i i' ≤ j.val + 1 + m / 2 + n)
    · rw [edist_extSunletGraph hm, extSunletDist_inr_inr]
      have hj := j.isLt
      have hj' := j'.isLt
      have h := cycleDist_le_half i i'
      split_ifs
      · unfold pathDist
        exact_mod_cast (by omega : max j.val j'.val - min j.val j'.val ≤ j.val + 1 + m / 2 + n)
      · exact_mod_cast
          (by omega : (j.val + 1) + cycleDist i i' + (j'.val + 1) ≤ j.val + 1 + m / 2 + n)
  · let opp : Fin m := ⟨(i.val + m / 2) % m, Nat.mod_lt _ (by omega)⟩
    have hopp : cycleDist i opp = m / 2 := cycleDist_opposite (by omega) i
    have hne : i ≠ opp := by
      intro heq
      rw [← heq, cycleDist_self] at hopp
      omega
    let leaf : Fin n := ⟨n - 1, by omega⟩
    have hed :
        (extSunletGraph m n).edist (.inr (i, j)) (.inr (opp, leaf)) =
          (j.val + 1 + m / 2 + n : ℕ) := by
      rw [edist_extSunletGraph hm, extSunletDist_inr_inr]
      simp only [hne, ↓reduceIte]
      dsimp [leaf]
      rw [hopp]
      exact_mod_cast (by omega : (j.val + 1) + m / 2 + (n - 1 + 1) = j.val + 1 + m / 2 + n)
    rw [← hed]
    exact SimpleGraph.edist_le_eccent

/-- The radius of the extended sunlet graph `extSunletGraph m n` (`3 ≤ m`) is `m / 2 + n`. -/
theorem radius_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) :
    (extSunletGraph m n).radius = (m / 2 + n : ℕ) := by
  apply le_antisymm
  · calc
      (extSunletGraph m n).radius
        ≤ (extSunletGraph m n).eccent (.inl ⟨0, by omega⟩) := SimpleGraph.radius_le_eccent
      _ = (m / 2 + n : ℕ) := eccent_extSunletGraph_inl hm _
  · refine le_iInf ?_
    rintro (i | ⟨i, j⟩)
    · exact (eccent_extSunletGraph_inl hm i).ge
    · rw [eccent_extSunletGraph_inr hm i j]
      exact_mod_cast (by omega : m / 2 + n ≤ j.val + 1 + m / 2 + n)

/-- The center of `extSunletGraph m n` (`3 ≤ m`) is precisely the set of base vertices
`Set.range Sum.inl`. -/
theorem center_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) :
    (extSunletGraph m n).center = Set.range Sum.inl := by
  ext u
  rw [SimpleGraph.mem_center_iff, radius_extSunletGraph hm]
  rcases u with i | ⟨i, j⟩
  · simp [eccent_extSunletGraph_inl hm i]
  · rw [eccent_extSunletGraph_inr hm i j]
    simp only [Nat.cast_inj, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    omega

/-- When `3 ≤ m` and `1 ≤ n`, pendant vertices have strictly larger eccentricity than base
vertices, so `(extSunletGraph m n).center` is a proper subset of the vertex set. -/
theorem center_extSunletGraph_ne_univ {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (extSunletGraph m n).center ≠ Set.univ := by
  rw [center_extSunletGraph hm]
  intro huniv
  have hmem : (.inr (⟨0, by omega⟩, ⟨0, hn⟩) : Fin m ⊕ Fin m × Fin n) ∈ Set.range Sum.inl := by
    rw [huniv]
    trivial
  rcases hmem with ⟨i, hi⟩
  cases hi

/-- For `3 ≤ m` and `1 ≤ n`, the extended diameter of `extSunletGraph m n` is `m / 2 + 2 * n`. -/
theorem ediam_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (extSunletGraph m n).ediam = (m / 2 + 2 * n : ℕ) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro (i | ⟨i, j⟩)
    · rw [eccent_extSunletGraph_inl hm i]
      exact_mod_cast (by omega : m / 2 + n ≤ m / 2 + 2 * n)
    · rw [eccent_extSunletGraph_inr hm i j]
      have hj := j.isLt
      exact_mod_cast (by omega : j.val + 1 + m / 2 + n ≤ m / 2 + 2 * n)
  · let i0 : Fin m := ⟨0, by omega⟩
    let leaf : Fin n := ⟨n - 1, by omega⟩
    have hecc : (extSunletGraph m n).eccent (.inr (i0, leaf)) = (m / 2 + 2 * n : ℕ) := by
      rw [eccent_extSunletGraph_inr hm i0 leaf]
      dsimp [leaf]
      exact_mod_cast (by omega : n - 1 + 1 + m / 2 + n = m / 2 + 2 * n)
    rw [← hecc]
    exact SimpleGraph.eccent_le_ediam

/-- For `3 ≤ m` and `1 ≤ n`, the diameter of `extSunletGraph m n` is `m / 2 + 2 * n`. -/
theorem diam_extSunletGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (extSunletGraph m n).diam = m / 2 + 2 * n := by
  rw [SimpleGraph.diam, ediam_extSunletGraph hm hn, ENat.toNat_natCast]

/-- Every base vertex `.inl i` of `sunletGraph n` (`3 ≤ n`) has eccentricity `n / 2 + 1`. -/
theorem eccent_sunletGraph_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (sunletGraph n).eccent (.inl i) = (n / 2 + 1 : ℕ) := by
  rw [← iso_eccent_eq (sunletGraphIsoExtSunletOne n) (.inl i),
    sunletGraphIsoExtSunletOne_apply_inl, eccent_extSunletGraph_inl hn i]

/-- Every pendant vertex `.inr i` of `sunletGraph n` (`3 ≤ n`) has eccentricity `n / 2 + 2`. -/
theorem eccent_sunletGraph_inr {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (sunletGraph n).eccent (.inr i) = (n / 2 + 2 : ℕ) := by
  rw [← iso_eccent_eq (sunletGraphIsoExtSunletOne n) (.inr i),
    sunletGraphIsoExtSunletOne_apply_inr, eccent_extSunletGraph_inr hn i 0]
  exact_mod_cast (by omega : (0 : Fin 1).val + 1 + n / 2 + 1 = n / 2 + 2)

/-- The radius of the sunlet graph `sunletGraph n` (`3 ≤ n`) is `n / 2 + 1`. -/
theorem radius_sunletGraph {n : ℕ} (hn : 3 ≤ n) :
    (sunletGraph n).radius = (n / 2 + 1 : ℕ) := by
  rw [← iso_radius_eq (sunletGraphIsoExtSunletOne n), radius_extSunletGraph hn]

/-- The center of `sunletGraph n` (`3 ≤ n`) is the set of base vertices `Set.range Sum.inl`. -/
theorem center_sunletGraph {n : ℕ} (hn : 3 ≤ n) :
    (sunletGraph n).center = Set.range Sum.inl := by
  ext u
  rw [SimpleGraph.mem_center_iff, radius_sunletGraph hn]
  rcases u with i | i
  · simp [eccent_sunletGraph_inl hn i]
  · rw [eccent_sunletGraph_inr hn i]
    simp only [Nat.cast_inj, Set.mem_range, reduceCtorEq, exists_false, iff_false]
    omega

/-! ### Generalized sunlet graph with varying branch lengths -/

/-- The generalized sunlet graph on `Fin m ⊕ Σ i : Fin m, Fin (len i)`, obtained by attaching a
pendant path of length `len i` (possibly zero) to each vertex `i` of `SimpleGraph.cycleGraph m`. -/
def genSunletGraph (m : ℕ) (len : Fin m → ℕ) :
    SimpleGraph (Fin m ⊕ Σ i : Fin m, Fin (len i)) where
  Adj
    | .inl i, .inl i' => (SimpleGraph.cycleGraph m).Adj i i'
    | .inl i, .inr p => i = p.1 ∧ p.2.val = 0
    | .inr p, .inl i' => p.1 = i' ∧ p.2.val = 0
    | .inr p, .inr p' => p.1 = p'.1 ∧ (p.2.val + 1 = p'.2.val ∨ p'.2.val + 1 = p.2.val)
  symm.symm u v h := by
    rcases u with i | p <;> rcases v with i' | p'
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl u h := by
    rcases u with i | p
    · exact (SimpleGraph.cycleGraph m).loopless.irrefl i h
    · omega

/-- Decidable adjacency on `genSunletGraph m len`. -/
instance instDecidableRelGenSunletGraphAdj (m : ℕ) (len : Fin m → ℕ) :
    DecidableRel (genSunletGraph m len).Adj :=
  fun u v ↦
    match u, v with
    | .inl i, .inl i' => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph m).Adj i i'))
    | .inl i, .inr p => inferInstanceAs (Decidable (i = p.1 ∧ p.2.val = 0))
    | .inr p, .inl i' => inferInstanceAs (Decidable (p.1 = i' ∧ p.2.val = 0))
    | .inr p, .inr p' =>
      inferInstanceAs
        (Decidable (p.1 = p'.1 ∧ (p.2.val + 1 = p'.2.val ∨ p'.2.val + 1 = p.2.val)))

@[simp, grind =]
theorem genSunletGraph_adj_inl_inl (m : ℕ) (len : Fin m → ℕ) (i i' : Fin m) :
    (genSunletGraph m len).Adj (.inl i) (.inl i') ↔ (SimpleGraph.cycleGraph m).Adj i i' :=
  Iff.rfl

@[simp, grind =]
theorem genSunletGraph_adj_inl_inr (m : ℕ) (len : Fin m → ℕ) (i : Fin m)
    (p : Σ i : Fin m, Fin (len i)) :
    (genSunletGraph m len).Adj (.inl i) (.inr p) ↔ i = p.1 ∧ p.2.val = 0 :=
  Iff.rfl

@[simp, grind =]
theorem genSunletGraph_adj_inr_inl (m : ℕ) (len : Fin m → ℕ)
    (p : Σ i : Fin m, Fin (len i)) (i' : Fin m) :
    (genSunletGraph m len).Adj (.inr p) (.inl i') ↔ p.1 = i' ∧ p.2.val = 0 :=
  Iff.rfl

@[simp, grind =]
theorem genSunletGraph_adj_inr_inr (m : ℕ) (len : Fin m → ℕ)
    (p p' : Σ i : Fin m, Fin (len i)) :
    (genSunletGraph m len).Adj (.inr p) (.inr p') ↔
      p.1 = p'.1 ∧ (p.2.val + 1 = p'.2.val ∨ p'.2.val + 1 = p.2.val) :=
  Iff.rfl

/-- Two pendant vertices on the same branch `i` of `genSunletGraph m len` are adjacent if and only
if their positions are adjacent in `SimpleGraph.pathGraph (len i)`. -/
theorem genSunletGraph_adj_inr_same (m : ℕ) (len : Fin m → ℕ) (i : Fin m)
    (j j' : Fin (len i)) :
    (genSunletGraph m len).Adj (.inr ⟨i, j⟩) (.inr ⟨i, j'⟩) ↔
      (SimpleGraph.pathGraph (len i)).Adj j j' := by
  simp [SimpleGraph.pathGraph_adj]

private def genSunletBaseHom (m : ℕ) (len : Fin m → ℕ) :
    SimpleGraph.cycleGraph m →g genSunletGraph m len where
  toFun := Sum.inl
  map_rel' h := h

private def genSunletBranchPathHom (m : ℕ) (len : Fin m → ℕ) (i : Fin m) :
    SimpleGraph.pathGraph (len i) →g genSunletGraph m len where
  toFun j := .inr ⟨i, j⟩
  map_rel' h := ⟨rfl, SimpleGraph.pathGraph_adj.mp h⟩

private lemma reachable_inl_genSunletGraph (m : ℕ) (len : Fin m → ℕ) :
    ∀ v : Fin m ⊕ Σ i : Fin m, Fin (len i),
      ∃ i : Fin m, (genSunletGraph m len).Reachable (.inl i) v
  | .inl i => ⟨i, SimpleGraph.Reachable.refl _⟩
  | .inr ⟨i, j⟩ => by
    let z : Fin (len i) := ⟨0, j.pos⟩
    have hadj : (genSunletGraph m len).Adj (.inl i) (.inr ⟨i, z⟩) := ⟨rfl, rfl⟩
    have hp : (SimpleGraph.pathGraph (len i)).Reachable z j :=
      SimpleGraph.preconnected_pathGraph (len i) z j
    exact ⟨i, hadj.reachable.trans (hp.map (genSunletBranchPathHom m len i))⟩

/-- For `1 ≤ m`, the generalized sunlet graph `genSunletGraph m len` is connected for any branch
length profile `len : Fin m → ℕ`. -/
theorem connected_genSunletGraph {m : ℕ} (hm : 1 ≤ m) (len : Fin m → ℕ) :
    (genSunletGraph m len).Connected where
  nonempty := ⟨.inl ⟨0, hm⟩⟩
  preconnected u v := by
    obtain ⟨i, hi⟩ := reachable_inl_genSunletGraph m len u
    obtain ⟨i', hi'⟩ := reachable_inl_genSunletGraph m len v
    have hc : (genSunletGraph m len).Reachable (.inl i) (.inl i') :=
      (SimpleGraph.preconnected_cycleGraph i i').map (genSunletBaseHom m len)
    exact hi.symm.trans (hc.trans hi')

/-- Canonical graph isomorphism between `extSunletGraph m n` and the generalized sunlet graph
`genSunletGraph m (fun _ ↦ n)` with uniform branch length `n`. -/
def extSunletGraphIsoGenSunlet (m n : ℕ) :
    extSunletGraph m n ≃g genSunletGraph m (fun _ ↦ n) where
  toFun
    | .inl i => .inl i
    | .inr (i, j) => .inr ⟨i, j⟩
  invFun
    | .inl i => .inl i
    | .inr ⟨i, j⟩ => .inr (i, j)
  left_inv u := by rcases u with i | ⟨i, j⟩ <;> rfl
  right_inv v := by rcases v with i | ⟨i, j⟩ <;> rfl
  map_rel_iff' {u v} := by
    rcases u with i | ⟨i, j⟩ <;> rcases v with i' | ⟨i', j'⟩ <;> simp [SimpleGraph.pathGraph_adj]

@[simp, grind =]
theorem extSunletGraphIsoGenSunlet_apply_inl (m n : ℕ) (i : Fin m) :
    extSunletGraphIsoGenSunlet m n (.inl i) = .inl i :=
  rfl

@[simp, grind =]
theorem extSunletGraphIsoGenSunlet_apply_inr (m n : ℕ) (p : Fin m × Fin n) :
    extSunletGraphIsoGenSunlet m n (.inr p) = .inr ⟨p.1, p.2⟩ :=
  rfl

@[simp, grind =]
theorem extSunletGraphIsoGenSunlet_symm_apply_inl (m n : ℕ) (i : Fin m) :
    (extSunletGraphIsoGenSunlet m n).symm (.inl i) = .inl i :=
  rfl

@[simp, grind =]
theorem extSunletGraphIsoGenSunlet_symm_apply_inr (m n : ℕ)
    (p : Σ _ : Fin m, Fin n) :
    (extSunletGraphIsoGenSunlet m n).symm (.inr p) = .inr (p.1, p.2) :=
  rfl

end Papers.arxiv_2011_14993
