module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

/-!
# Fellows, Opponents, and Hamiltonian Intermediate-Degree Graphs

Complete formalization of the fellows-and-opponents characterization of Hamiltonian
$2$-metamour-regular graphs whose metamour graph is a single cycle and which possess a vertex of
intermediate degree (`2 < deg(v) < n - 3`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2005_14121`:

1. **Fellows and opponents along a spanning cycle (`IsFellow`, `IsOpponent`)**: for a graph `G`
   on `Fin n` containing `cycleGraph n`, every vertex `v` partitions `Fin n` into `{v}`, its
   fellows (vertices on either arc from `v` strictly preceding both metamours of `v`), its
   metamours, and its opponents (vertices strictly between the two metamours of `v`).
2. **Universal fellow adjacency and all-or-none opponent adjacency (`adj_of_isFellow`,
   `forall_adj_or_forall_not_adj_of_isOpponent`)**: every vertex is adjacent to all of its
   fellows, and is either adjacent to all of its opponents or adjacent to none of them.
3. **Elimination of proper $4$-cycles in connected $2$-regular metamour graphs**: no $4$-element
   subset can induce a $4$-cycle inside `metamourGraph G` when `metamourGraph G ≃g cycleGraph n`
   with `6 ≤ n`.
4. **Sequential pinning to $H_7^b$ (`cycleGraph_le_intermediate_degree_iso_graphH7b`,
   `hamiltonian_intermediate_degree_iso_graphH7b`)**: starting from a vertex of degree strictly
   between `2` and `n - 3`, the sequential fellow/opponent/metamour claims force `p = 2`,
   `q = 4`, `n = 7` (in $0$-based indexing on `Fin n`) and uniquely determine all $21$ vertex
   pairs up to graph isomorphism with `graphH7b`.

## Main declarations

- `Papers.arxiv_2005_14121.IsFellow`, `Papers.arxiv_2005_14121.isFellow_def`,
  `Papers.arxiv_2005_14121.isFellow_iff`
- `Papers.arxiv_2005_14121.IsOpponent`, `Papers.arxiv_2005_14121.isOpponent_def`,
  `Papers.arxiv_2005_14121.isOpponent_iff`
- `Papers.arxiv_2005_14121.eq_or_isFellow_or_isMetamour_or_isOpponent`
- `Papers.arxiv_2005_14121.adj_of_isFellow`
- `Papers.arxiv_2005_14121.forall_adj_or_forall_not_adj_of_isOpponent`
- `Papers.arxiv_2005_14121.cycleGraph_le_intermediate_degree_iso_graphH7b`
- `Papers.arxiv_2005_14121.hamiltonian_intermediate_degree_iso_graphH7b`

## Source correspondence

Section 9 (`metamour-graphs.tex` L3867–4835) of Gaar–Krenn (`arXiv:2005.14121v6`):
Lemma 9.2 (`lem:2mmr:deg-two-options`), fellow/opponent partition (`fig:2mmr:fellows-opponents`,
L3882–3894), Claim A (`beh:2mmr:adj-to-fellows`), Claim B
(`beh:2mmr:adj-to-all-or-non-opponents`), Claim C (`beh:2mmr:situation-v1`), Claim D
(`beh:2mmr:no-edges-fellows-opponents`), Claim E (`beh:2mmr:neighbors-of-metamours-are-metamours`),
Claim F (`beh:2mmr:second-metamour-vl`), Claim G (`beh:2mmr:neighbors-vl`), Claim H
(`beh:2mmr:only-one-fellow-one-side`), Claim I (`beh:2mmr:exactly-one-opponent`), Claim J
(`beh:2mmr:second-metamour-vp`), Claim K (`beh:2mmr:only-two-fellows-other-side`), and Claim L
(`beh:2mmr:g-is-h7b`).

## Formalization notes

Note that `G.IsHamiltonian` already implies `G.Connected` via `IsHamiltonian.connected`,
so connectedness does not need to be assumed as a separate hypothesis in
`hamiltonian_intermediate_degree_iso_graphH7b`.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

variable {V : Type*}

/-! ### 1. Fellows and Opponents Along a Spanning Cycle -/

/-- Along the standard cycle `cycleGraph n` on `Fin n`, vertex `w` is a fellow of `v` in `G` if
`w ≠ v` and `w` lies strictly before every metamour of `v` along one of the two cycle arcs
emanating from `v` (measured by clockwise step count `(x - v).val`). -/
def IsFellow {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  v ≠ w ∧
    ((∀ u : Fin n, IsMetamour G v u → (w - v).val < (u - v).val) ∨
      (∀ u : Fin n, IsMetamour G v u → (u - v).val < (w - v).val))

/-- Definitional expansion of `IsFellow`. -/
theorem isFellow_def {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    IsFellow G v w =
      (v ≠ w ∧
        ((∀ u : Fin n, IsMetamour G v u → (w - v).val < (u - v).val) ∨
          (∀ u : Fin n, IsMetamour G v u → (u - v).val < (w - v).val))) := by rfl

@[simp, grind =] theorem isFellow_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    IsFellow G v w ↔
      v ≠ w ∧
        ((∀ u : Fin n, IsMetamour G v u → (w - v).val < (u - v).val) ∨
          (∀ u : Fin n, IsMetamour G v u → (u - v).val < (w - v).val)) := by rfl

/-- Along the standard cycle `cycleGraph n` on `Fin n`, vertex `w` is an opponent of `v` in `G`
if `w` lies strictly between two metamours of `v` in clockwise step order `(x - v).val`. -/
def IsOpponent {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) : Prop :=
  (∃ u₁ : Fin n, IsMetamour G v u₁ ∧ (u₁ - v).val < (w - v).val) ∧
    (∃ u₂ : Fin n, IsMetamour G v u₂ ∧ (w - v).val < (u₂ - v).val)

/-- Definitional expansion of `IsOpponent`. -/
theorem isOpponent_def {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    IsOpponent G v w =
      ((∃ u₁ : Fin n, IsMetamour G v u₁ ∧ (u₁ - v).val < (w - v).val) ∧
        (∃ u₂ : Fin n, IsMetamour G v u₂ ∧ (w - v).val < (u₂ - v).val)) := by rfl

@[simp, grind =] theorem isOpponent_iff {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} :
    IsOpponent G v w ↔
      (∃ u₁ : Fin n, IsMetamour G v u₁ ∧ (u₁ - v).val < (w - v).val) ∧
        (∃ u₂ : Fin n, IsMetamour G v u₂ ∧ (w - v).val < (u₂ - v).val) := by rfl

/-- A fellow of `v` is distinct from `v`. -/
theorem IsFellow.ne {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : IsFellow G v w) :
    v ≠ w := (isFellow_iff.mp h).1

/-- A fellow of `v` is never a metamour of `v`. -/
theorem IsFellow.not_isMetamour {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (h : IsFellow G v w) : ¬IsMetamour G v w := by
  intro hm
  rcases (isFellow_iff.mp h).2 with hlt | hgt
  · exact Nat.lt_irrefl _ (hlt w hm)
  · exact Nat.lt_irrefl _ (hgt w hm)

/-- A fellow of `v` is never an opponent of `v`. -/
theorem IsFellow.not_isOpponent {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n}
    (h : IsFellow G v w) : ¬IsOpponent G v w := by
  rintro ⟨⟨u₁, hm₁, h₁⟩, ⟨u₂, hm₂, h₂⟩⟩
  rcases (isFellow_iff.mp h).2 with hlt | hgt
  · exact Nat.lt_asymm h₁ (hlt u₁ hm₁)
  · exact Nat.lt_asymm h₂ (hgt u₂ hm₂)

/-- An opponent of `v` is distinct from `v`. -/
theorem IsOpponent.ne {n : ℕ} {G : SimpleGraph (Fin n)} {v w : Fin n} (h : IsOpponent G v w) :
    v ≠ w := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp v.pos⟩
  rintro rfl
  obtain ⟨⟨u₁, _, h₁⟩, _⟩ := isOpponent_iff.mp h
  rw [sub_self] at h₁
  exact Nat.not_lt_zero _ h₁

/-- In a $2$-metamour-regular graph, an opponent of `v` is never a metamour of `v`. -/
theorem IsOpponent.not_isMetamour {n : ℕ} {G : SimpleGraph (Fin n)}
    (hreg : IsMetamourRegular G 2) {v w : Fin n} (h : IsOpponent G v w) :
    ¬IsMetamour G v w := by
  classical
  intro hmw
  have hdeg : (metamourGraph G).degree v = 2 := by
    rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  obtain ⟨⟨u₁, hm₁, h₁⟩, ⟨u₂, hm₂, h₂⟩⟩ := isOpponent_iff.mp h
  have hsub : ({u₁, u₂, w} : Finset (Fin n)) ⊆ (metamourGraph G).neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset, metamourGraph_adj]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hne₁₂ : u₁ ≠ u₂ := fun heq ↦ by subst heq; omega
  have hne₁w : u₁ ≠ w := fun heq ↦ by subst heq; omega
  have hne₂w : u₂ ≠ w := fun heq ↦ by subst heq; omega
  have hcard : ({u₁, u₂, w} : Finset (Fin n)).card = 3 := by
    simp [hne₁₂, hne₁w, hne₂w]
  have hle := Finset.card_le_card hsub
  rw [hcard, ← degree, hdeg] at hle
  omega

/-! ### 2. Cyclic Arithmetic, Metamour Pairs, and Rotation Helpers -/

private lemma val_sub_of_le {n : ℕ} [NeZero n] {a b : Fin n} (h : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  have hb : b = ⟨b.val - a.val, by omega⟩ + a := Fin.ext <| by
    rw [Fin.val_add]
    dsimp
    rw [show b.val - a.val + a.val = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  exact congrArg Fin.val (sub_eq_iff_eq_add.mpr hb)

private lemma val_sub_of_lt {n : ℕ} [NeZero n] {a b : Fin n} (h : b.val < a.val) :
    (b - a).val = n + b.val - a.val := by
  have hb : b = ⟨n + b.val - a.val, by omega⟩ + a := Fin.ext <| by
    rw [Fin.val_add]
    dsimp
    rw [show n + b.val - a.val + a.val = b.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]
  exact congrArg Fin.val (sub_eq_iff_eq_add.mpr hb)

private lemma exists_two_metamours [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) (v : V) :
    ∃ u w : V, u ≠ w ∧ ∀ x : V, IsMetamour G v x ↔ x = u ∨ x = w := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : (metamourGraph G).degree v = 2 := by
    rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  obtain ⟨u, w, huw, hfin⟩ := Finset.card_eq_two.mp hdeg
  refine ⟨u, w, huw, fun x ↦ ?_⟩
  rw [← metamourGraph_adj, ← mem_neighborFinset, hfin, Finset.mem_insert, Finset.mem_singleton]

private lemma eq_or_eq_of_isMetamour [Finite V] {G : SimpleGraph V}
    (hreg : IsMetamourRegular G 2) {v u w x : V}
    (hu : IsMetamour G v u) (hw : IsMetamour G v w) (huw : u ≠ w) (hx : IsMetamour G v x) :
    x = u ∨ x = w := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : (metamourGraph G).degree v = 2 := by
    rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  have hsub : ({u, w} : Finset V) ⊆ (metamourGraph G).neighborFinset v := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset, metamourGraph_adj]
    rcases hy with rfl | rfl <;> assumption
  have heq : ({u, w} : Finset V) = (metamourGraph G).neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← degree, hdeg, Finset.card_pair huw])
  have hmem : x ∈ ({u, w} : Finset V) := by
    rw [heq, mem_neighborFinset, metamourGraph_adj]
    exact hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- In a $2$-metamour-regular graph on `Fin n`, every vertex `w` is equal to `v`, a fellow of
`v`, a metamour of `v`, or an opponent of `v`. -/
theorem eq_or_isFellow_or_isMetamour_or_isOpponent {n : ℕ} {G : SimpleGraph (Fin n)}
    (hreg : IsMetamourRegular G 2) (v w : Fin n) :
    w = v ∨ IsFellow G v w ∨ IsMetamour G v w ∨ IsOpponent G v w := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp v.pos⟩
  by_cases hwv : w = v
  · exact Or.inl hwv
  right
  by_cases hmw : IsMetamour G v w
  · exact Or.inr (Or.inl hmw)
  obtain ⟨u₁, u₂, hu₁₂, hiff⟩ := exists_two_metamours hreg v
  have hm₁ : IsMetamour G v u₁ := (hiff u₁).mpr (Or.inl rfl)
  have hm₂ : IsMetamour G v u₂ := (hiff u₂).mpr (Or.inr rfl)
  have hne_val : (u₁ - v).val ≠ (u₂ - v).val := fun hval ↦
    hu₁₂ (sub_left_inj.mp (Fin.ext hval))
  have hw₁ : (w - v).val ≠ (u₁ - v).val := fun hval ↦
    hmw (sub_left_inj.mp (Fin.ext hval) ▸ hm₁)
  have hw₂ : (w - v).val ≠ (u₂ - v).val := fun hval ↦
    hmw (sub_left_inj.mp (Fin.ext hval) ▸ hm₂)
  rcases lt_or_gt_of_ne hne_val with h12 | h21
  · by_cases hlt : (w - v).val < (u₁ - v).val
    · refine Or.inl (isFellow_iff.mpr ⟨Ne.symm hwv, Or.inl fun u hu ↦ ?_⟩)
      rcases (hiff u).mp hu with rfl | rfl <;> omega
    · by_cases hgt : (u₂ - v).val < (w - v).val
      · refine Or.inl (isFellow_iff.mpr ⟨Ne.symm hwv, Or.inr fun u hu ↦ ?_⟩)
        rcases (hiff u).mp hu with rfl | rfl <;> omega
      · exact Or.inr (Or.inr (isOpponent_iff.mpr ⟨⟨u₁, hm₁, by omega⟩, ⟨u₂, hm₂, by omega⟩⟩))
  · by_cases hlt : (w - v).val < (u₂ - v).val
    · refine Or.inl (isFellow_iff.mpr ⟨Ne.symm hwv, Or.inl fun u hu ↦ ?_⟩)
      rcases (hiff u).mp hu with rfl | rfl <;> omega
    · by_cases hgt : (u₁ - v).val < (w - v).val
      · refine Or.inl (isFellow_iff.mpr ⟨Ne.symm hwv, Or.inr fun u hu ↦ ?_⟩)
        rcases (hiff u).mp hu with rfl | rfl <;> omega
      · exact Or.inr (Or.inr (isOpponent_iff.mpr ⟨⟨u₂, hm₂, by omega⟩, ⟨u₁, hm₁, by omega⟩⟩))

private lemma five_le_of_cycleGraph_le_isMetamourRegular {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2) (v : Fin n) : 5 ≤ n := by
  classical
  have hdegM : (metamourGraph G).degree v = 2 := by
    rw [← metamourDegree_eq_degree, hreg.metamourDegree_eq]
  have hle_compl : (metamourGraph G).degree v ≤ Gᶜ.degree v :=
    degree_le_of_le (metamourGraph_le_compl G)
  rw [hdegM, degree_compl, Fintype.card_fin] at hle_compl
  have hn_pos : 0 < n := v.pos
  by_contra hlt5
  push Not at hlt5
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · omega
  · omega
  · have htop : G = ⊤ := top_le_iff.mp (cycleGraph_three_eq_top ▸ hcyc)
    subst htop
    have hv := hreg.metamourDegree_eq v
    rw [metamourDegree_def, metamourGraph_top] at hv
    simp at hv
  · have hcyc_deg : (cycleGraph 4).degree v = 2 := cycleGraph_degree_three_le
    have hdeg_ge : 2 ≤ G.degree v := hcyc_deg ▸ degree_le_of_le hcyc
    omega

private lemma cycleGraph_adj_consec {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    (cycleGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  have hval := val_sub_of_le (n := n) (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi⟩) (by dsimp; omega)
  dsimp at hval
  omega

private lemma cycleGraph_adj_zero_last {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [cycleGraph_adj']
  left
  have hval :=
    val_sub_of_lt (n := n) (a := ⟨n - 1, by omega⟩) (b := ⟨0, by omega⟩) (by dsimp; omega)
  dsimp at hval ⊢
  omega

private def rotGraphIso {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.comap (Equiv.addLeft v) ≃g G where
  toEquiv := Equiv.addLeft v
  map_rel_iff' := Iff.rfl

private lemma cycleGraph_le_comap_addLeft {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (v : Fin n) :
    cycleGraph n ≤ G.comap (Equiv.addLeft v) := by
  intro x y hxy
  apply hcyc
  rw [cycleGraph_adj'] at hxy ⊢
  change ((v + x) - (v + y)).val = 1 ∨ ((v + y) - (v + x)).val = 1
  simpa only [add_sub_add_left_eq_sub] using hxy

private lemma cycleGraph_le_comap_neg {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) :
    cycleGraph n ≤ G.comap (Equiv.neg (Fin n)) := by
  intro x y hxy
  apply hcyc
  rw [cycleGraph_adj'] at hxy ⊢
  change ((-x) - (-y)).val = 1 ∨ ((-y) - (-x)).val = 1
  simpa only [neg_sub_neg, or_comm] using hxy

private lemma exists_ordered_metamours_zero {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p < q ∧ q ≤ n - 2 ∧
      ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q := by
  obtain ⟨u, w, huw, hiff⟩ := exists_two_metamours hreg (0 : Fin n)
  have hm_bounds : ∀ y : Fin n, IsMetamour G 0 y → 2 ≤ y.val ∧ y.val ≤ n - 2 := by
    intro y hy
    have hne0 : y.val ≠ 0 := fun h0 ↦ hy.ne (Fin.ext h0.symm)
    have hne1 : y.val ≠ 1 := fun h1 ↦ by
      have hadj : G.Adj 0 ⟨1, by omega⟩ := by
        simpa using hcyc (cycleGraph_adj_consec (i := 0) (by omega) (by omega))
      exact hy.not_adj ((show y = ⟨1, by omega⟩ from Fin.ext h1) ▸ hadj)
    have hnen : y.val ≠ n - 1 := fun hn1 ↦ by
      have hadj : G.Adj 0 ⟨n - 1, by omega⟩ := by
        simpa using hcyc (cycleGraph_adj_zero_last (by omega))
      exact hy.not_adj ((show y = ⟨n - 1, by omega⟩ from Fin.ext hn1) ▸ hadj)
    have hlt := y.isLt
    omega
  have hu_b := hm_bounds u ((hiff u).mpr (Or.inl rfl))
  have hw_b := hm_bounds w ((hiff w).mpr (Or.inr rfl))
  have hval_ne : u.val ≠ w.val := fun hv ↦ huw (Fin.ext hv)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨u.val, w.val, hu_b.1, hlt, hw_b.2, fun x ↦ ?_⟩
    rw [hiff]
    exact ⟨fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val),
      fun h ↦ h.imp (fun hx ↦ Fin.ext hx) (fun hx ↦ Fin.ext hx)⟩
  · refine ⟨w.val, u.val, hw_b.1, hgt, hu_b.2, fun x ↦ ?_⟩
    rw [hiff, or_comm]
    exact ⟨fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val),
      fun h ↦ h.imp (fun hx ↦ Fin.ext hx) (fun hx ↦ Fin.ext hx)⟩

/-! ### 3. Universal Fellow Adjacency and Opponent All-or-None Adjacency -/

private lemma adj_zero_left_fellows {n : ℕ} [NeZero n] (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) {p q : ℕ} (hpq : p < q)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q) :
    ∀ x : Fin n, 1 ≤ x.val → x.val < p → G.Adj 0 x := by
  suffices ∀ (k : ℕ) (hk : k < n), 1 ≤ k → k < p → G.Adj 0 ⟨k, hk⟩ by
    intro x hx1 hxp
    exact this x.val x.isLt hx1 hxp
  intro k
  induction k with
  | zero => intro _ h1 _; omega
  | succ m ih =>
    intro hm1 _ hmp
    by_cases hm0 : m = 0
    · subst hm0
      exact hcyc (cycleGraph_adj_consec (by omega) hm1)
    · have hadj_m : G.Adj 0 ⟨m, by omega⟩ := ih (by omega) (by omega) (by omega)
      by_contra hnot
      have hm_step : G.Adj ⟨m, by omega⟩ ⟨m + 1, hm1⟩ :=
        hcyc (cycleGraph_adj_consec (by omega) hm1)
      have hne : (0 : Fin n) ≠ ⟨m + 1, hm1⟩ := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv
      have hmet : IsMetamour G 0 ⟨m + 1, hm1⟩ :=
        isMetamour_iff.mpr ⟨hne, hnot, ⟨m, by omega⟩, hadj_m, hm_step⟩
      have hpq_eq := (h0m ⟨m + 1, hm1⟩).mp hmet
      dsimp at hpq_eq
      omega

private lemma adj_zero_right_fellows {n : ℕ} [NeZero n] (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) {p q : ℕ} (hpq : p < q)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q) :
    ∀ x : Fin n, q < x.val → G.Adj 0 x := by
  suffices ∀ d : ℕ, q < n - 1 - d → G.Adj 0 ⟨n - 1 - d, by omega⟩ by
    intro x hqx
    have hx : x = ⟨n - 1 - (n - 1 - x.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx]
    exact this (n - 1 - x.val) (by omega)
  intro d
  induction d with
  | zero =>
    intro _
    simpa using hcyc (cycleGraph_adj_zero_last (by omega))
  | succ d ih =>
    intro hqd
    have hadj_next : G.Adj 0 ⟨n - 1 - d, by omega⟩ := ih (by omega)
    by_contra hnot
    have hstep : G.Adj ⟨n - 1 - d, by omega⟩ ⟨n - 1 - (d + 1), by omega⟩ := by
      have hc := hcyc (cycleGraph_adj_consec (n := n) (i := n - 1 - (d + 1)) (by omega) (by omega))
      have heq : (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hc
      exact hc.symm
    have hne : (0 : Fin n) ≠ ⟨n - 1 - (d + 1), by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    have hmet : IsMetamour G 0 ⟨n - 1 - (d + 1), by omega⟩ :=
      isMetamour_iff.mpr ⟨hne, hnot, ⟨n - 1 - d, by omega⟩, hadj_next, hstep⟩
    have hpq_eq := (h0m ⟨n - 1 - (d + 1), by omega⟩).mp hmet
    dsimp at hpq_eq
    omega

/-- Every vertex of a $2$-metamour-regular graph containing `cycleGraph n` is adjacent to each of
its fellows along the cycle. -/
theorem adj_of_isFellow {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2) {v w : Fin n}
    (hw : IsFellow G v w) : G.Adj v w := by
  have hn : 5 ≤ n := five_le_of_cycleGraph_le_isMetamourRegular hcyc hreg v
  have : NeZero n := ⟨by omega⟩
  let G' : SimpleGraph (Fin n) := G.comap (Equiv.addLeft v)
  let φ : G' ≃g G := rotGraphIso G v
  have hcyc' : cycleGraph n ≤ G' := cycleGraph_le_comap_addLeft hcyc v
  have hreg' : IsMetamourRegular G' 2 := (iso_isMetamourRegular_iff φ).mpr hreg
  obtain ⟨p, q, _hp, hpq, hq, h0m⟩ := exists_ordered_metamours_zero hn hcyc' hreg'
  let y : Fin n := w - v
  have hvy : v + y = w := add_sub_cancel v w
  have hy_ne0 : y.val ≠ 0 := fun h0 ↦ hw.ne (by rw [← hvy, (show y = 0 from Fin.ext h0), add_zero])
  have hm_p : IsMetamour G v (v + ⟨p, by omega⟩) := by
    have hm0 : IsMetamour G' 0 ⟨p, by omega⟩ := (h0m ⟨p, by omega⟩).mpr (Or.inl rfl)
    have hmG : IsMetamour G (v + 0) (v + ⟨p, by omega⟩) := (iso_isMetamour_iff φ).mpr hm0
    rwa [add_zero] at hmG
  have hm_q : IsMetamour G v (v + ⟨q, by omega⟩) := by
    have hm0 : IsMetamour G' 0 ⟨q, by omega⟩ := (h0m ⟨q, by omega⟩).mpr (Or.inr rfl)
    have hmG : IsMetamour G (v + 0) (v + ⟨q, by omega⟩) := (iso_isMetamour_iff φ).mpr hm0
    rwa [add_zero] at hmG
  have hadj' : G'.Adj 0 y := by
    rcases (isFellow_iff.mp hw).2 with hlt | hgt
    · have hyp : y.val < p := by
        simpa [y, add_sub_cancel_left] using hlt (v + ⟨p, by omega⟩) hm_p
      exact adj_zero_left_fellows hn hcyc' hpq h0m y (by omega) hyp
    · have hqy : q < y.val := by
        simpa [y, add_sub_cancel_left] using hgt (v + ⟨q, by omega⟩) hm_q
      exact adj_zero_right_fellows hn hcyc' hpq h0m y hqy
  change G.Adj (v + 0) (v + y) at hadj'
  rwa [add_zero, hvy] at hadj'

private lemma adj_zero_all_opponents_of_exists {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ n - 2)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q)
    {z₀ : Fin n} (hpz : p < z₀.val) (hzq : z₀.val < q) (hadjz : G.Adj 0 z₀) :
    ∀ x : Fin n, p < x.val → x.val < q → G.Adj 0 x := by
  let k := z₀.val
  have hadjk : G.Adj 0 ⟨k, z₀.isLt⟩ := hadjz
  have hup : ∀ (d : ℕ) (hd : k + d < q), G.Adj 0 ⟨k + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hadjk
    | succ d ih =>
      intro hkdq
      have hprev : G.Adj 0 ⟨k + d, by omega⟩ := ih (by omega)
      by_contra hnot
      have hstep : G.Adj ⟨k + d, by omega⟩ ⟨k + (d + 1), by omega⟩ := by
        simpa [Nat.add_assoc] using hcyc (cycleGraph_adj_consec (i := k + d) (by omega) (by omega))
      have hne : (0 : Fin n) ≠ ⟨k + (d + 1), by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv
      have hmet : IsMetamour G 0 ⟨k + (d + 1), by omega⟩ :=
        isMetamour_iff.mpr ⟨hne, hnot, ⟨k + d, by omega⟩, hprev, hstep⟩
      have hpq_eq := (h0m ⟨k + (d + 1), by omega⟩).mp hmet
      dsimp at hpq_eq
      omega
  have hdown : ∀ (d : ℕ) (hd : p < k - d), G.Adj 0 ⟨k - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hadjk
    | succ d ih =>
      intro hpkd
      have hprev : G.Adj 0 ⟨k - d, by omega⟩ := ih (by omega)
      by_contra hnot
      have hstep : G.Adj ⟨k - d, by omega⟩ ⟨k - (d + 1), by omega⟩ := by
        have hc := hcyc (cycleGraph_adj_consec (n := n) (i := k - (d + 1)) (by omega) (by omega))
        have heq : (⟨k - (d + 1) + 1, by omega⟩ : Fin n) = ⟨k - d, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at hc
        exact hc.symm
      have hne : (0 : Fin n) ≠ ⟨k - (d + 1), by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
      have hmet : IsMetamour G 0 ⟨k - (d + 1), by omega⟩ :=
        isMetamour_iff.mpr ⟨hne, hnot, ⟨k - d, by omega⟩, hprev, hstep⟩
      have hpq_eq := (h0m ⟨k - (d + 1), by omega⟩).mp hmet
      dsimp at hpq_eq
      omega
  intro x hpx hxq
  by_cases hkx : k ≤ x.val
  · have hx : x = ⟨k + (x.val - k), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx]
    exact hup (x.val - k) (by omega)
  · have hx : x = ⟨k - (k - x.val), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hx]
    exact hdown (k - x.val) (by omega)

/-- Every vertex of a $2$-metamour-regular graph containing `cycleGraph n` is either adjacent to
all of its opponents or adjacent to none of its opponents. -/
theorem forall_adj_or_forall_not_adj_of_isOpponent {n : ℕ} {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2) (v : Fin n) :
    (∀ w : Fin n, IsOpponent G v w → G.Adj v w) ∨
      (∀ w : Fin n, IsOpponent G v w → ¬G.Adj v w) := by
  by_cases hex : ∃ w₀ : Fin n, IsOpponent G v w₀ ∧ G.Adj v w₀
  · left
    obtain ⟨w₀, hw₀, hadj₀⟩ := hex
    intro w hw
    have hn : 5 ≤ n := five_le_of_cycleGraph_le_isMetamourRegular hcyc hreg v
    have : NeZero n := ⟨by omega⟩
    let G' : SimpleGraph (Fin n) := G.comap (Equiv.addLeft v)
    let φ : G' ≃g G := rotGraphIso G v
    have hcyc' : cycleGraph n ≤ G' := cycleGraph_le_comap_addLeft hcyc v
    have hreg' : IsMetamourRegular G' 2 := (iso_isMetamourRegular_iff φ).mpr hreg
    obtain ⟨p, q, hp, hpq, hq, h0m⟩ := exists_ordered_metamours_zero hn hcyc' hreg'
    have hopp_bounds : ∀ x : Fin n, IsOpponent G v x → p < (x - v).val ∧ (x - v).val < q := by
      intro x hx
      obtain ⟨⟨u₁, hm₁, h₁⟩, ⟨u₂, hm₂, h₂⟩⟩ := isOpponent_iff.mp hx
      have hm₁' : IsMetamour G' 0 (u₁ - v) := by
        have hφ : φ (u₁ - v) = u₁ := add_sub_cancel v u₁
        have hz : φ 0 = v := add_zero v
        rw [← iso_isMetamour_iff φ, hz, hφ]
        exact hm₁
      have hm₂' : IsMetamour G' 0 (u₂ - v) := by
        have hφ : φ (u₂ - v) = u₂ := add_sub_cancel v u₂
        have hz : φ 0 = v := add_zero v
        rw [← iso_isMetamour_iff φ, hz, hφ]
        exact hm₂
      have hu₁_pq := (h0m (u₁ - v)).mp hm₁'
      have hu₂_pq := (h0m (u₂ - v)).mp hm₂'
      omega
    have hw₀_b := hopp_bounds w₀ hw₀
    have hw_b := hopp_bounds w hw
    have hadj₀' : G'.Adj 0 (w₀ - v) := by
      change G.Adj (v + 0) (v + (w₀ - v))
      rwa [add_zero, add_sub_cancel]
    have hadj' : G'.Adj 0 (w - v) :=
      adj_zero_all_opponents_of_exists hn hcyc' hp hpq hq h0m hw₀_b.1 hw₀_b.2 hadj₀'
        (w - v) hw_b.1 hw_b.2
    change G.Adj (v + 0) (v + (w - v)) at hadj'
    rwa [add_zero, add_sub_cancel] at hadj'
  · right
    push Not at hex
    exact hex

/-! ### 4. Elimination of Proper $4$-Cycles in Connected $2$-Regular Metamour Graphs -/

private lemma not_four_cycle_in_metamourGraph [Fintype V] {G : SimpleGraph V}
    (hn : 6 ≤ Fintype.card V) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    {a b c d : V} (hab : IsMetamour G a b) (hbc : IsMetamour G b c)
    (hcd : IsMetamour G c d) (hda : IsMetamour G d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  classical
  obtain ⟨ψ⟩ := hM
  have hconn_cyc : (cycleGraph (Fintype.card V)).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm]
    exact connected_cycleGraph_add_one
  have hconnM : (metamourGraph G).Connected := ψ.connected_iff.mpr hconn_cyc
  let S : Finset V := {a, b, c, d}
  have hclosed : ∀ x ∈ S, ∀ y : V, (metamourGraph G).Adj x y → y ∈ S := by
    intro x hx y hxy
    rw [metamourGraph_adj] at hxy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rcases eq_or_eq_of_isMetamour hreg hab hda.symm hbd hxy with rfl | rfl <;> simp
    · rcases eq_or_eq_of_isMetamour hreg hab.symm hbc hac hxy with rfl | rfl <;> simp
    · rcases eq_or_eq_of_isMetamour hreg hbc.symm hcd hbd hxy with rfl | rfl <;> simp
    · rcases eq_or_eq_of_isMetamour hreg hda hcd.symm hac hxy with rfl | rfl <;> simp
  have hwalk_mem : ∀ {u v : V} (w : (metamourGraph G).Walk u v), u ∈ S → v ∈ S := by
    intro u v w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hclosed _ hu _ hadj)
  have huniv : ∀ v : V, v ∈ S := fun v ↦ by
    obtain ⟨w⟩ := hconnM.preconnected a v
    exact hwalk_mem w (by simp [S])
  have hcard_eq : S.card = Fintype.card V := by
    have heq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr huniv
    rw [heq, Finset.card_univ]
  have hcard_le : S.card ≤ 4 := by
    dsimp [S]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
  omega

/-! ### 5. Explicit Isomorphism Between the Cycle Presentation and `graphH7b` -/

private abbrev cycleFormH7b : SimpleGraph (Fin 7) :=
  edgeListGraph 7
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0), (0, 5), (1, 4), (1, 5), (2, 4)]

private def cycleFormH7bIsoGraphH7b : cycleFormH7b ≃g graphH7b where
  toFun := ![5, 3, 1, 0, 2, 4, 6]
  invFun := ![3, 2, 4, 1, 5, 0, 6]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private lemma eq_cycleFormH7b {G : SimpleGraph (Fin 7)}
    (hcyc : cycleGraph 7 ≤ G)
    (hadj05 : G.Adj 0 5) (hadj14 : G.Adj 1 4) (hadj15 : G.Adj 1 5) (hadj24 : G.Adj 2 4)
    (hnot02 : ¬G.Adj 0 2) (hnot03 : ¬G.Adj 0 3) (hnot04 : ¬G.Adj 0 4)
    (hnot13 : ¬G.Adj 1 3) (hnot16 : ¬G.Adj 1 6) (hnot25 : ¬G.Adj 2 5)
    (hnot26 : ¬G.Adj 2 6) (hnot35 : ¬G.Adj 3 5) (hnot36 : ¬G.Adj 3 6)
    (hnot46 : ¬G.Adj 4 6) : G = cycleFormH7b := by
  have hadj01 : G.Adj 0 1 := hcyc (by decide)
  have hadj06 : G.Adj 0 6 := hcyc (by decide)
  have hadj12 : G.Adj 1 2 := hcyc (by decide)
  have hadj23 : G.Adj 2 3 := hcyc (by decide)
  have hadj34 : G.Adj 3 4 := hcyc (by decide)
  have hadj45 : G.Adj 4 5 := hcyc (by decide)
  have hadj56 : G.Adj 5 6 := hcyc (by decide)
  suffices ∀ x y : Fin 7, x < y → (G.Adj x y ↔ cycleFormH7b.Adj x y) by
    ext x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact this x y hxy
    · simp
    · rw [adj_comm, adj_comm (G := cycleFormH7b)]
      exact this y x hyx
  intro x y hxy
  match x, y with
  | ⟨0, _⟩, ⟨1, _⟩ => exact iff_of_true hadj01 (by decide +revert)
  | ⟨0, _⟩, ⟨2, _⟩ => exact iff_of_false hnot02 (by decide +revert)
  | ⟨0, _⟩, ⟨3, _⟩ => exact iff_of_false hnot03 (by decide +revert)
  | ⟨0, _⟩, ⟨4, _⟩ => exact iff_of_false hnot04 (by decide +revert)
  | ⟨0, _⟩, ⟨5, _⟩ => exact iff_of_true hadj05 (by decide +revert)
  | ⟨0, _⟩, ⟨6, _⟩ => exact iff_of_true hadj06 (by decide +revert)
  | ⟨1, _⟩, ⟨2, _⟩ => exact iff_of_true hadj12 (by decide +revert)
  | ⟨1, _⟩, ⟨3, _⟩ => exact iff_of_false hnot13 (by decide +revert)
  | ⟨1, _⟩, ⟨4, _⟩ => exact iff_of_true hadj14 (by decide +revert)
  | ⟨1, _⟩, ⟨5, _⟩ => exact iff_of_true hadj15 (by decide +revert)
  | ⟨1, _⟩, ⟨6, _⟩ => exact iff_of_false hnot16 (by decide +revert)
  | ⟨2, _⟩, ⟨3, _⟩ => exact iff_of_true hadj23 (by decide +revert)
  | ⟨2, _⟩, ⟨4, _⟩ => exact iff_of_true hadj24 (by decide +revert)
  | ⟨2, _⟩, ⟨5, _⟩ => exact iff_of_false hnot25 (by decide +revert)
  | ⟨2, _⟩, ⟨6, _⟩ => exact iff_of_false hnot26 (by decide +revert)
  | ⟨3, _⟩, ⟨4, _⟩ => exact iff_of_true hadj34 (by decide +revert)
  | ⟨3, _⟩, ⟨5, _⟩ => exact iff_of_false hnot35 (by decide +revert)
  | ⟨3, _⟩, ⟨6, _⟩ => exact iff_of_false hnot36 (by decide +revert)
  | ⟨4, _⟩, ⟨5, _⟩ => exact iff_of_true hadj45 (by decide +revert)
  | ⟨4, _⟩, ⟨6, _⟩ => exact iff_of_false hnot46 (by decide +revert)
  | ⟨5, _⟩, ⟨6, _⟩ => exact iff_of_true hadj56 (by decide +revert)
  | ⟨_ + 6, _⟩, ⟨_, _⟩ => simp only [Fin.mk_lt_mk] at hxy; omega
  | _, ⟨_ + 7, _⟩ => omega
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩
  | ⟨5, _⟩, ⟨5, _⟩ => simp only [Fin.mk_lt_mk] at hxy; omega

/-! ### 6. Sequential Pinning of `p = 2`, `q = 4`, `n = 7`, and `G ≃g graphH7b` -/

/- Claim C (`beh:2mmr:situation-v1`): at vertex `0` with `2 < G.degree 0 < n - 3`, `0` is
adjacent to all its fellows, non-adjacent to `[p, q]`, has at least one opponent (`p + 1 < q`),
and has at least three fellows (`2 < p ∨ q + 2 < n`). -/
private lemma claim_C_situation_zero {n : ℕ} [NeZero n] (hn : 7 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hcyc : cycleGraph n ≤ G)
    (hdeg0 : 2 < G.degree 0 ∧ G.degree 0 < n - 3)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ n - 2)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q) :
    (∀ x : Fin n, 1 ≤ x.val → x.val < p → G.Adj 0 x) ∧
      (∀ x : Fin n, q < x.val → G.Adj 0 x) ∧
      (∀ x : Fin n, p ≤ x.val → x.val ≤ q → ¬G.Adj 0 x) ∧
      p + 1 < q ∧ (2 < p ∨ q + 2 < n) := by
  have hfel_l := adj_zero_left_fellows (by omega) hcyc hpq h0m
  have hfel_r := adj_zero_right_fellows (by omega) hcyc hpq h0m
  have hnot_all_opp : ¬∀ x : Fin n, p < x.val → x.val < q → G.Adj 0 x := by
    intro hall
    let S : Finset (Fin n) := {0, ⟨p, by omega⟩, ⟨q, by omega⟩}
    have huniv : (Finset.univ : Finset (Fin n)) ⊆ S ∪ G.neighborFinset 0 := by
      intro x _
      rw [Finset.mem_union, mem_neighborFinset]
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      right
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
      have hne0 : x.val ≠ 0 := fun h0 ↦ hxS.1 (Fin.ext h0)
      have hnep : x.val ≠ p := fun hp' ↦ hxS.2.1 (Fin.ext hp')
      have hneq : x.val ≠ q := fun hq' ↦ hxS.2.2 (Fin.ext hq')
      rcases (by omega : (1 ≤ x.val ∧ x.val < p) ∨ (p < x.val ∧ x.val < q) ∨ q < x.val) with
        hl | hm | hr
      · exact hfel_l x hl.1 hl.2
      · exact hall x hm.1 hm.2
      · exact hfel_r x hr
    have hS_le : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have hcard_le : n ≤ S.card + G.degree 0 := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
        _ ≤ (S ∪ G.neighborFinset 0).card := Finset.card_le_card huniv
        _ ≤ S.card + (G.neighborFinset 0).card := Finset.card_union_le _ _
        _ = S.card + G.degree 0 := rfl
    omega
  have hp1q : p + 1 < q := by
    by_contra hle
    exact hnot_all_opp (fun x hpx hxq ↦ by omega)
  have hnot_pq : ∀ x : Fin n, p ≤ x.val → x.val ≤ q → ¬G.Adj 0 x := by
    intro x hpx hxq hadj
    by_cases hxp : x.val = p
    · exact ((h0m x).mpr (Or.inl hxp)).not_adj hadj
    by_cases hxq' : x.val = q
    · exact ((h0m x).mpr (Or.inr hxq')).not_adj hadj
    exact hnot_all_opp
      (adj_zero_all_opponents_of_exists (by omega) hcyc hp hpq hq h0m
        (by omega) (by omega) hadj)
  have h3fel : 2 < p ∨ q + 2 < n := by
    by_contra hboth
    push Not at hboth
    let T : Finset (Fin n) := {⟨1, by omega⟩, ⟨n - 1, by omega⟩}
    have hsub : G.neighborFinset 0 ⊆ T := by
      intro x hx
      rw [mem_neighborFinset] at hx
      have hne0 : x.val ≠ 0 := fun h0 ↦ G.ne_of_adj hx (Fin.ext h0).symm
      have hnot_mid : ¬(p ≤ x.val ∧ x.val ≤ q) := fun hm ↦
        hnot_pq x hm.1 hm.2 hx
      have hlt := x.isLt
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : x.val = 1 ∨ x.val = n - 1) with h1 | hn1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext hn1)
    have hdeg_le : G.degree 0 ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  exact ⟨hfel_l, hfel_r, hnot_pq, hp1q, h3fel⟩

/- Claim D (`beh:2mmr:no-edges-fellows-opponents`): no opponent `y` (`p < y.val < q`) of `0` is
adjacent to any fellow `x` (`1 ≤ x.val < p ∨ q < x.val`) of `0`. -/
private lemma claim_D_not_adj_opponent_fellow {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {p q : ℕ} (hp : 2 ≤ p)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q)
    (hfel_l : ∀ x : Fin n, 1 ≤ x.val → x.val < p → G.Adj 0 x)
    (hfel_r : ∀ x : Fin n, q < x.val → G.Adj 0 x)
    (hnot_pq : ∀ x : Fin n, p ≤ x.val → x.val ≤ q → ¬G.Adj 0 x)
    {y x : Fin n} (hpy : p < y.val) (hyq : y.val < q)
    (hx : (1 ≤ x.val ∧ x.val < p) ∨ q < x.val) :
    ¬G.Adj y x := by
  intro hadj
  have hadj0x : G.Adj 0 x := by
    rcases hx with ⟨h1, hxp⟩ | hqx
    · exact hfel_l x h1 hxp
    · exact hfel_r x hqx
  have hnot0y : ¬G.Adj 0 y := hnot_pq y (by omega) (by omega)
  have hne0y : (0 : Fin n) ≠ y := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv; omega
  have hmet : IsMetamour G 0 y :=
    isMetamour_iff.mpr ⟨hne0y, hnot0y, x, hadj0x, hadj.symm⟩
  have hpq_eq := (h0m y).mp hmet
  omega

/- Claim E (`beh:2mmr:neighbors-of-metamours-are-metamours`): under `p + 1 < q` and
`q + 2 < n`, `(q - 1, q + 1)` and `(p - 1, p + 1)` are metamour pairs. -/
private lemma claim_E_metamours_neighbors_of_metamours {n : ℕ} (hn : 7 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G)
    {p q : ℕ} (hp : 2 ≤ p) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (hD : ∀ {y x : Fin n}, p < y.val → y.val < q → ((1 ≤ x.val ∧ x.val < p) ∨ q < x.val) →
      ¬G.Adj y x) :
    IsMetamour G ⟨q - 1, by omega⟩ ⟨q + 1, by omega⟩ ∧
      IsMetamour G ⟨p - 1, by omega⟩ ⟨p + 1, by omega⟩ := by
  refine ⟨isMetamour_iff.mpr ?_, isMetamour_iff.mpr ?_⟩
  · refine ⟨?_, hD (by dsimp; omega) (by dsimp; omega) (Or.inr (by dsimp; omega)),
      ⟨q, by omega⟩, ?_, hcyc (cycleGraph_adj_consec (by omega) (by omega))⟩
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · have hc := hcyc (cycleGraph_adj_consec (n := n) (i := q - 1) (by omega) (by omega))
      have heq : (⟨q - 1 + 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at hc
  · refine ⟨?_, fun hadj ↦
      hD (by dsimp; omega) (by dsimp; omega) (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
        hadj.symm,
      ⟨p, by omega⟩, ?_, hcyc (cycleGraph_adj_consec (by omega) (by omega))⟩
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · have hc := hcyc (cycleGraph_adj_consec (n := n) (i := p - 1) (by omega) (by omega))
      have heq : (⟨p - 1 + 1, by omega⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at hc

/- Claim F (`beh:2mmr:second-metamour-vl`): `q` and `q + 2` are metamours of each other. -/
private lemma claim_F_isMetamour_q_add_two {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    {p q : ℕ} (hp : 2 ≤ p) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (hnot_pq : ∀ x : Fin n, p ≤ x.val → x.val ≤ q → ¬G.Adj 0 x)
    (hD : ∀ {y x : Fin n}, p < y.val → y.val < q → ((1 ≤ x.val ∧ x.val < p) ∨ q < x.val) →
      ¬G.Adj y x)
    (hm_qm1_qp1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨q + 1, by omega⟩) :
    IsMetamour G ⟨q, by omega⟩ ⟨q + 2, by omega⟩ := by
  have hnot_adj : ¬G.Adj ⟨q, by omega⟩ ⟨q + 2, by omega⟩ := by
    intro hadj_qq2
    have hadj_qm1_q : G.Adj ⟨q - 1, by omega⟩ ⟨q, by omega⟩ := by
      have hc := hcyc (cycleGraph_adj_consec (n := n) (i := q - 1) (by omega) (by omega))
      have heq : (⟨q - 1 + 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at hc
    have hne_qm1_qp2 : (⟨q - 1, by omega⟩ : Fin n) ≠ ⟨q + 2, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hm_qm1_qp2 : IsMetamour G ⟨q - 1, by omega⟩ ⟨q + 2, by omega⟩ :=
      isMetamour_iff.mpr ⟨hne_qm1_qp2,
        hD (by dsimp; omega) (by dsimp; omega) (Or.inr (by dsimp; omega)),
        ⟨q, by omega⟩, hadj_qm1_q, hadj_qq2⟩
    have hne_qp1_qp2 : (⟨q + 1, by omega⟩ : Fin n) ≠ ⟨q + 2, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hfel : IsFellow G ⟨q - 1, by omega⟩ 0 := by
      refine isFellow_iff.mpr ⟨?_, Or.inr fun u hu ↦ ?_⟩
      · intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
      · have h0_sub := val_sub_of_lt (n := n) (a := ⟨q - 1, by omega⟩) (b := (0 : Fin n))
          (by simp; omega)
        rcases eq_or_eq_of_isMetamour hreg hm_qm1_qp1 hm_qm1_qp2 hne_qp1_qp2 hu with rfl | rfl
        · have hu_sub :=
            val_sub_of_le (n := n) (a := ⟨q - 1, by omega⟩) (b := ⟨q + 1, by omega⟩)
              (by dsimp; omega)
          simp only [Fin.val_zero] at h0_sub
          dsimp at h0_sub hu_sub
          omega
        · have hu_sub :=
            val_sub_of_le (n := n) (a := ⟨q - 1, by omega⟩) (b := ⟨q + 2, by omega⟩)
              (by dsimp; omega)
          simp only [Fin.val_zero] at h0_sub
          dsimp at h0_sub hu_sub
          omega
    exact hnot_pq ⟨q - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (adj_of_isFellow hcyc hreg hfel).symm
  have hne_qq2 : (⟨q, by omega⟩ : Fin n) ≠ ⟨q + 2, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  exact isMetamour_iff.mpr ⟨hne_qq2, hnot_adj, ⟨q + 1, by omega⟩,
    hcyc (cycleGraph_adj_consec (by omega) (by omega)),
    hcyc (cycleGraph_adj_consec (i := q + 1) (by omega) (by omega))⟩

/- Claim G (`beh:2mmr:neighbors-vl`): `q` is adjacent to every vertex `x` with
`1 ≤ x.val ≤ q - 1`. -/
private lemma claim_G_adj_q_below {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    {p q : ℕ} (hp : 2 ≤ p) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (hm_0_q : IsMetamour G 0 ⟨q, by omega⟩)
    (hm_q_qp2 : IsMetamour G ⟨q, by omega⟩ ⟨q + 2, by omega⟩) :
    ∀ x : Fin n, 1 ≤ x.val → x.val ≤ q - 1 → G.Adj ⟨q, by omega⟩ x := by
  intro x hx1 hxq
  have hne_0_qp2 : (0 : Fin n) ≠ ⟨q + 2, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; simp at hv
  have hfel : IsFellow G ⟨q, by omega⟩ x := by
    refine isFellow_iff.mpr ⟨?_, Or.inr fun u hu ↦ ?_⟩
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · have hx_sub := val_sub_of_lt (n := n) (a := ⟨q, by omega⟩) (b := x) (by dsimp; omega)
      rcases eq_or_eq_of_isMetamour hreg hm_0_q.symm hm_q_qp2 hne_0_qp2 hu with rfl | rfl
      · have hu_sub :=
          val_sub_of_lt (n := n) (a := ⟨q, by omega⟩) (b := (0 : Fin n)) (by simp; omega)
        simp only [Fin.val_zero] at hu_sub
        dsimp at hx_sub hu_sub
        omega
      · have hu_sub :=
          val_sub_of_le (n := n) (a := ⟨q, by omega⟩) (b := ⟨q + 2, by omega⟩)
            (by dsimp; omega)
        dsimp at hx_sub hu_sub
        omega
  exact adj_of_isFellow hcyc hreg hfel

/- Claim H (`beh:2mmr:only-one-fellow-one-side`): `q - 1` and `p - 1` are metamours, and
`p = 2`. -/
private lemma claim_H_p_eq_two {n : ℕ} (hn : 7 ≤ n) {G : SimpleGraph (Fin n)}
    (hreg : IsMetamourRegular G 2)
    {p q : ℕ} (hp : 2 ≤ p) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (hD : ∀ {y x : Fin n}, p < y.val → y.val < q → ((1 ≤ x.val ∧ x.val < p) ∨ q < x.val) →
      ¬G.Adj y x)
    (hm_qm1_qp1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨q + 1, by omega⟩)
    (hG : ∀ x : Fin n, 1 ≤ x.val → x.val ≤ q - 1 → G.Adj ⟨q, by omega⟩ x) :
    IsMetamour G ⟨q - 1, by omega⟩ ⟨p - 1, by omega⟩ ∧ p = 2 := by
  have hm_all : ∀ x : Fin n, 1 ≤ x.val → x.val < p → IsMetamour G ⟨q - 1, by omega⟩ x := by
    intro x hx1 hxp
    have hne : (⟨q - 1, by omega⟩ : Fin n) ≠ x := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    exact isMetamour_iff.mpr ⟨hne, hD (by dsimp; omega) (by dsimp; omega) (Or.inl ⟨hx1, hxp⟩),
      ⟨q, by omega⟩, (hG ⟨q - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm,
      hG x hx1 (by omega)⟩
  have hm_pm1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨p - 1, by omega⟩ :=
    hm_all ⟨p - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hm_1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨1, by omega⟩ :=
    hm_all ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hne_qp1_1 : (⟨q + 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  have heq_or := eq_or_eq_of_isMetamour hreg hm_qm1_qp1 hm_1 hne_qp1_1 hm_pm1
  refine ⟨hm_pm1, ?_⟩
  rcases heq_or with heq | heq
  · have hv := congrArg Fin.val heq; dsimp at hv; omega
  · have hv := congrArg Fin.val heq; dsimp at hv; omega

/- Claim I (`beh:2mmr:exactly-one-opponent`): `p + 1 = q - 1` (hence `q = 4` when `p = 2`). -/
private lemma claim_I_q_eq_four {n : ℕ} (hn : 7 ≤ n) {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph n))
    {p q : ℕ} (hp : p = 2) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (hD : ∀ {y x : Fin n}, p < y.val → y.val < q → ((1 ≤ x.val ∧ x.val < p) ∨ q < x.val) →
      ¬G.Adj y x)
    (hm_qm1_qp1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨q + 1, by omega⟩)
    (hm_pm1_pp1 : IsMetamour G ⟨p - 1, by omega⟩ ⟨p + 1, by omega⟩)
    (hm_qm1_pm1 : IsMetamour G ⟨q - 1, by omega⟩ ⟨p - 1, by omega⟩)
    (hG : ∀ x : Fin n, 1 ≤ x.val → x.val ≤ q - 1 → G.Adj ⟨q, by omega⟩ x) :
    q = 4 := by
  by_contra hq_ne4
  have hlt : p + 1 < q - 1 := by omega
  have hne_pp1_qp1 : (⟨p + 1, by omega⟩ : Fin n) ≠ ⟨q + 1, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hm_pp1_qp1 : IsMetamour G ⟨p + 1, by omega⟩ ⟨q + 1, by omega⟩ :=
    isMetamour_iff.mpr ⟨hne_pp1_qp1,
      hD (by dsimp; omega) (by dsimp; omega) (Or.inr (by dsimp; omega)),
      ⟨q, by omega⟩, (hG ⟨p + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm,
      hcyc (cycleGraph_adj_consec (by omega) (by omega))⟩
  have hM' : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card (Fin n))) := by
    rwa [Fintype.card_fin]
  have hac : (⟨q - 1, by omega⟩ : Fin n) ≠ ⟨p + 1, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hbd : (⟨q + 1, by omega⟩ : Fin n) ≠ ⟨p - 1, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  exact not_four_cycle_in_metamourGraph (by rw [Fintype.card_fin]; omega) hreg hM'
    hm_qm1_qp1 hm_pp1_qp1.symm hm_pm1_pp1.symm hm_qm1_pm1.symm hac hbd

/- Claim J (`beh:2mmr:second-metamour-vp`): for `p = 2` and `q = 4`, `2` is non-adjacent to
`[6, n)` and has second metamour `5`. -/
private lemma claim_J_second_metamour_two {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph n))
    (hD : ∀ {y x : Fin n}, 2 < y.val → y.val < 4 → ((1 ≤ x.val ∧ x.val < 2) ∨ 4 < x.val) →
      ¬G.Adj y x)
    (hm_0_2 : IsMetamour G 0 ⟨2, by omega⟩)
    (hm_0_4 : IsMetamour G 0 ⟨4, by omega⟩)
    (hm_1_3 : IsMetamour G ⟨1, by omega⟩ ⟨3, by omega⟩)
    (hm_3_5 : IsMetamour G ⟨3, by omega⟩ ⟨5, by omega⟩)
    (hm_4_6 : IsMetamour G ⟨4, by omega⟩ ⟨6, by omega⟩)
    (hadj_4_2 : G.Adj ⟨4, by omega⟩ ⟨2, by omega⟩) :
    (∀ x : Fin n, 6 ≤ x.val → ¬G.Adj ⟨2, by omega⟩ x) ∧
      IsMetamour G ⟨2, by omega⟩ ⟨5, by omega⟩ := by
  have hnot_ge6 : ∀ x : Fin n, 6 ≤ x.val → ¬G.Adj ⟨2, by omega⟩ x := by
    intro x hx6 hadj2x
    have hne3x : (⟨3, by omega⟩ : Fin n) ≠ x := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hm3x : IsMetamour G ⟨3, by omega⟩ x :=
      isMetamour_iff.mpr ⟨hne3x, hD (by dsimp; omega) (by dsimp; omega) (Or.inr (by omega)),
        ⟨2, by omega⟩, (hcyc (cycleGraph_adj_consec (i := 2) (by omega) (by omega))).symm,
        hadj2x⟩
    have hne15 : (⟨1, by omega⟩ : Fin n) ≠ ⟨5, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    rcases eq_or_eq_of_isMetamour hreg hm_1_3.symm hm_3_5 hne15 hm3x with heq | heq
    · subst heq; simp at hx6
    · subst heq; dsimp at hx6; omega
  have hnot_25 : ¬G.Adj ⟨2, by omega⟩ ⟨5, by omega⟩ := by
    intro hadj25
    have hne26 : (⟨2, by omega⟩ : Fin n) ≠ ⟨6, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hm26 : IsMetamour G ⟨2, by omega⟩ ⟨6, by omega⟩ :=
      isMetamour_iff.mpr ⟨hne26, hnot_ge6 ⟨6, by omega⟩ (by dsimp; omega), ⟨5, by omega⟩,
        hadj25, hcyc (cycleGraph_adj_consec (i := 5) (by omega) (by omega))⟩
    have hM' : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card (Fin n))) := by
      rwa [Fintype.card_fin]
    have hac : (⟨2, by omega⟩ : Fin n) ≠ ⟨4, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hbd : (0 : Fin n) ≠ ⟨6, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv
    exact not_four_cycle_in_metamourGraph (by rw [Fintype.card_fin]; omega) hreg hM'
      hm_0_2.symm hm_0_4 hm_4_6 hm26.symm hac hbd
  have hne25 : (⟨2, by omega⟩ : Fin n) ≠ ⟨5, by omega⟩ := by
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  refine ⟨hnot_ge6, isMetamour_iff.mpr ⟨hne25, hnot_25, ⟨4, by omega⟩, hadj_4_2.symm,
    hcyc (cycleGraph_adj_consec (i := 4) (by omega) (by omega))⟩⟩

/- Claim K (`beh:2mmr:only-two-fellows-other-side`): vertex `1` is adjacent to all vertices
except `1` and its metamours, is non-adjacent to `[6, n)`, forces `n = 7`, has metamour `6`,
and is adjacent to `5`. -/
private lemma claim_K_card_eq_seven {n : ℕ} [NeZero n] (hn : 7 ≤ n) {G : SimpleGraph (Fin n)}
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hm_0_2 : IsMetamour G 0 ⟨2, by omega⟩)
    (hm_1_3 : IsMetamour G ⟨1, by omega⟩ ⟨3, by omega⟩)
    (hm_2_5 : IsMetamour G ⟨2, by omega⟩ ⟨5, by omega⟩)
    (hadj_4_1 : G.Adj ⟨4, by omega⟩ ⟨1, by omega⟩)
    (hnot2_ge6 : ∀ x : Fin n, 6 ≤ x.val → ¬G.Adj ⟨2, by omega⟩ x) :
    n = 7 ∧ ¬G.Adj ⟨1, by omega⟩ ⟨6, by omega⟩ ∧ G.Adj ⟨1, by omega⟩ ⟨5, by omega⟩ := by
  have hall_1 : ∀ x : Fin n, x ≠ ⟨1, by omega⟩ → ¬IsMetamour G ⟨1, by omega⟩ x →
      G.Adj ⟨1, by omega⟩ x := by
    obtain ⟨u, w, huw, hiff⟩ := exists_two_metamours hreg ⟨1, by omega⟩
    obtain ⟨u₂, hu₂_ne3, hm_1_u₂⟩ :
        ∃ u₂ : Fin n, u₂ ≠ ⟨3, by omega⟩ ∧ IsMetamour G ⟨1, by omega⟩ u₂ := by
      by_cases hu3 : u = ⟨3, by omega⟩
      · exact ⟨w, fun hw3 ↦ huw (hu3.trans hw3.symm), (hiff w).mpr (Or.inr rfl)⟩
      · exact ⟨u, hu3, (hiff u).mpr (Or.inl rfl)⟩
    have hadj_1_0 : G.Adj ⟨1, by omega⟩ 0 :=
      (hcyc (cycleGraph_adj_consec (i := 0) (by omega) (by omega))).symm
    have hadj_1_2 : G.Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
      hcyc (cycleGraph_adj_consec (i := 1) (by omega) (by omega))
    have hadj_1_4 : G.Adj ⟨1, by omega⟩ ⟨4, by omega⟩ := hadj_4_1.symm
    have hu₂_ge5 : 5 ≤ u₂.val := by
      have hne0 : u₂.val ≠ 0 := fun h ↦
        hm_1_u₂.not_adj ((show u₂ = 0 from Fin.ext h) ▸ hadj_1_0)
      have hne1 : u₂.val ≠ 1 := fun h ↦
        hm_1_u₂.ne (show ⟨1, by omega⟩ = u₂ from Fin.ext h.symm)
      have hne2 : u₂.val ≠ 2 := fun h ↦
        hm_1_u₂.not_adj ((show u₂ = ⟨2, by omega⟩ from Fin.ext h) ▸ hadj_1_2)
      have hne3 : u₂.val ≠ 3 := fun h ↦
        hu₂_ne3 (show u₂ = ⟨3, by omega⟩ from Fin.ext h)
      have hne4 : u₂.val ≠ 4 := fun h ↦
        hm_1_u₂.not_adj ((show u₂ = ⟨4, by omega⟩ from Fin.ext h) ▸ hadj_1_4)
      omega
    have hopp_4 : IsOpponent G ⟨1, by omega⟩ ⟨4, by omega⟩ := by
      refine isOpponent_iff.mpr ⟨⟨⟨3, by omega⟩, hm_1_3, ?_⟩, ⟨u₂, hm_1_u₂, ?_⟩⟩
      · have hs1 :=
          val_sub_of_le (n := n) (a := ⟨1, by omega⟩) (b := ⟨3, by omega⟩) (by dsimp; omega)
        have hs2 :=
          val_sub_of_le (n := n) (a := ⟨1, by omega⟩) (b := ⟨4, by omega⟩) (by dsimp; omega)
        dsimp at hs1 hs2
        omega
      · have hs1 :=
          val_sub_of_le (n := n) (a := ⟨1, by omega⟩) (b := ⟨4, by omega⟩) (by dsimp; omega)
        have hs2 :=
          val_sub_of_le (n := n) (a := ⟨1, by omega⟩) (b := u₂) (by dsimp; omega)
        dsimp at hs1 hs2
        omega
    have hall_opp : ∀ y : Fin n, IsOpponent G ⟨1, by omega⟩ y → G.Adj ⟨1, by omega⟩ y := by
      rcases forall_adj_or_forall_not_adj_of_isOpponent hcyc hreg ⟨1, by omega⟩ with h | h
      · exact h
      · exact False.elim (h ⟨4, by omega⟩ hopp_4 hadj_1_4)
    intro x hx1 hxm
    rcases eq_or_isFellow_or_isMetamour_or_isOpponent hreg ⟨1, by omega⟩ x with
      rfl | hfel | hm | hopp
    · exact False.elim (hx1 rfl)
    · exact adj_of_isFellow hcyc hreg hfel
    · exact False.elim (hxm hm)
    · exact hall_opp x hopp
  have hnot1_ge6 : ∀ x : Fin n, 6 ≤ x.val → ¬G.Adj ⟨1, by omega⟩ x := by
    intro x hx6 hadj1x
    have hne2x : (⟨2, by omega⟩ : Fin n) ≠ x := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hm2x : IsMetamour G ⟨2, by omega⟩ x :=
      isMetamour_iff.mpr ⟨hne2x, hnot2_ge6 x hx6, ⟨1, by omega⟩,
        (hcyc (cycleGraph_adj_consec (i := 1) (by omega) (by omega))).symm, hadj1x⟩
    have hne05 : (0 : Fin n) ≠ ⟨5, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; simp at hv
    rcases eq_or_eq_of_isMetamour hreg hm_0_2.symm hm_2_5 hne05 hm2x with heq | heq
    · subst heq; simp at hx6
    · subst heq; dsimp at hx6; omega
  have hnot_1_6 : ¬G.Adj ⟨1, by omega⟩ ⟨6, by omega⟩ := hnot1_ge6 ⟨6, by omega⟩ (by dsimp; omega)
  have hm_1_6 : IsMetamour G ⟨1, by omega⟩ ⟨6, by omega⟩ := by
    by_contra hnm
    have hne : (⟨6, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    exact hnot_1_6 (hall_1 ⟨6, by omega⟩ hne hnm)
  have hn7 : n = 7 := by
    by_contra hne7
    have h7lt : 7 < n := by omega
    have hnot_1_7 : ¬G.Adj ⟨1, by omega⟩ ⟨7, h7lt⟩ := hnot1_ge6 ⟨7, h7lt⟩ (by dsimp; omega)
    have hm_1_7 : IsMetamour G ⟨1, by omega⟩ ⟨7, h7lt⟩ := by
      by_contra hnm
      have hne : (⟨7, h7lt⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      exact hnot_1_7 (hall_1 ⟨7, h7lt⟩ hne hnm)
    have hne36 : (⟨3, by omega⟩ : Fin n) ≠ ⟨6, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    rcases eq_or_eq_of_isMetamour hreg hm_1_3 hm_1_6 hne36 hm_1_7 with heq | heq
    · have hv := congrArg Fin.val heq; dsimp at hv; omega
    · have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hadj_1_5 : G.Adj ⟨1, by omega⟩ ⟨5, by omega⟩ := by
    have hne51 : (⟨5, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    have hnm_1_5 : ¬IsMetamour G ⟨1, by omega⟩ ⟨5, by omega⟩ := by
      intro hm15
      have hne36 : (⟨3, by omega⟩ : Fin n) ≠ ⟨6, by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      rcases eq_or_eq_of_isMetamour hreg hm_1_3 hm_1_6 hne36 hm15 with heq | heq
      · have hv := congrArg Fin.val heq; dsimp at hv; omega
      · have hv := congrArg Fin.val heq; dsimp at hv; omega
    exact hall_1 ⟨5, by omega⟩ hne51 hnm_1_5
  exact ⟨hn7, hnot_1_6, hadj_1_5⟩

private lemma iso_graphH7b_of_q_add_two_lt {n : ℕ} [NeZero n] (hn : 7 ≤ n)
    {G : SimpleGraph (Fin n)} (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph n))
    {p q : ℕ} (hp : 2 ≤ p) (hp1q : p + 1 < q) (hq2 : q + 2 < n)
    (h0m : ∀ x : Fin n, IsMetamour G 0 x ↔ x.val = p ∨ x.val = q)
    (hfel_l : ∀ x : Fin n, 1 ≤ x.val → x.val < p → G.Adj 0 x)
    (hfel_r : ∀ x : Fin n, q < x.val → G.Adj 0 x)
    (hnot_pq : ∀ x : Fin n, p ≤ x.val → x.val ≤ q → ¬G.Adj 0 x) :
    Nonempty (G ≃g graphH7b) := by
  have hD : ∀ {y x : Fin n}, p < y.val → y.val < q → ((1 ≤ x.val ∧ x.val < p) ∨ q < x.val) →
      ¬G.Adj y x :=
    fun hpy hyq hx ↦ claim_D_not_adj_opponent_fellow hp h0m hfel_l hfel_r hnot_pq hpy hyq hx
  obtain ⟨hm_qm1_qp1, hm_pm1_pp1⟩ :=
    claim_E_metamours_neighbors_of_metamours hn hcyc hp hp1q hq2 hD
  have hm_q_qp2 := claim_F_isMetamour_q_add_two hn hcyc hreg hp hp1q hq2 hnot_pq hD hm_qm1_qp1
  have hm_0_q : IsMetamour G 0 ⟨q, by omega⟩ := (h0m ⟨q, by omega⟩).mpr (Or.inr rfl)
  have hG := claim_G_adj_q_below hcyc hreg hp hp1q hq2 hm_0_q hm_q_qp2
  obtain ⟨hm_qm1_pm1, hp_eq⟩ := claim_H_p_eq_two hn hreg hp hp1q hq2 hD hm_qm1_qp1 hG
  have hq_eq := claim_I_q_eq_four hn hcyc hreg hM hp_eq hp1q hq2 hD
    hm_qm1_qp1 hm_pm1_pp1 hm_qm1_pm1 hG
  subst hp_eq hq_eq
  have hm_0_2 : IsMetamour G 0 ⟨2, by omega⟩ := (h0m ⟨2, by omega⟩).mpr (Or.inl rfl)
  obtain ⟨hnot2_ge6, hm_2_5⟩ :=
    claim_J_second_metamour_two hn hcyc hreg hM hD hm_0_2 hm_0_q hm_pm1_pp1 hm_qm1_qp1 hm_q_qp2
      (hG ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega))
  obtain ⟨hn7, hnot_1_6, hadj_1_5⟩ :=
    claim_K_card_eq_seven hn hcyc hreg hm_0_2 hm_pm1_pp1 hm_2_5
      (hG ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)) hnot2_ge6
  subst hn7
  have heq : G = cycleFormH7b :=
    eq_cycleFormH7b hcyc
      (hfel_r 5 (by simp))
      (hG 1 (by simp) (by simp)).symm
      hadj_1_5
      (hG 2 (by simp) (by simp)).symm
      (hnot_pq 2 (by simp) (by simp))
      (hnot_pq 3 (by simp) (by simp))
      (hnot_pq 4 (by simp) (by simp))
      hm_pm1_pp1.not_adj
      hnot_1_6
      hm_2_5.not_adj
      (hnot2_ge6 6 (by simp))
      (hD (y := 3) (x := 5) (by simp) (by simp) (Or.inr (by simp)))
      (hD (y := 3) (x := 6) (by simp) (by simp) (Or.inr (by simp)))
      hm_q_qp2.not_adj
  exact ⟨heq ▸ cycleFormH7bIsoGraphH7b⟩

/-! ### 7. Main Hamiltonian Intermediate-Degree Characterization -/

/-- If a $2$-metamour-regular graph `G` on `Fin n` (`7 ≤ n`) contains `cycleGraph n`, has
metamour graph isomorphic to `cycleGraph n`, and vertex `0` satisfies `2 < G.degree 0 < n - 3`,
then `G` is isomorphic to `graphH7b`. -/
theorem cycleGraph_le_intermediate_degree_iso_graphH7b {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hcyc : cycleGraph n ≤ G) (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph n)) (hn : 7 ≤ n)
    (hdeg0 : 2 < G.degree 0 ∧ G.degree 0 < n - 3) :
    Nonempty (G ≃g graphH7b) := by
  obtain ⟨p, q, hp, hpq, hq, h0m⟩ := exists_ordered_metamours_zero (by omega) hcyc hreg
  obtain ⟨hfel_l, hfel_r, hnot_pq, hp1q, h3fel⟩ :=
    claim_C_situation_zero hn hcyc hdeg0 hp hpq hq h0m
  rcases h3fel with hp_gt2 | hq2_lt
  · let G' : SimpleGraph (Fin n) := G.comap (Equiv.neg (Fin n))
    let φ : G' ≃g G := { toEquiv := Equiv.neg (Fin n), map_rel_iff' := Iff.rfl }
    have hφ0 : φ 0 = 0 := neg_zero
    have hcyc' : cycleGraph n ≤ G' := cycleGraph_le_comap_neg hcyc
    have hreg' : IsMetamourRegular G' 2 := (iso_isMetamourRegular_iff φ).mpr hreg
    have hM' : Nonempty (metamourGraph G' ≃g cycleGraph n) :=
      let ⟨ψ⟩ := hM; ⟨(isoMetamourGraph φ).trans ψ⟩
    have hdeg0' : 2 < G'.degree 0 ∧ G'.degree 0 < n - 3 := by
      have hd : G'.degree 0 = G.degree 0 := by
        rw [← φ.degree_eq 0, hφ0]
      rwa [hd]
    let p' : ℕ := n - q
    let q' : ℕ := n - p
    have h0m' : ∀ x : Fin n, IsMetamour G' 0 x ↔ x.val = p' ∨ x.val = q' := by
      have hm_p' : IsMetamour G' 0 ⟨p', by omega⟩ := by
        have hneg : φ ⟨p', by omega⟩ = ⟨q, by omega⟩ :=
          neg_eq_iff_add_eq_zero.mpr <| Fin.ext <| by
            rw [Fin.val_add]; dsimp [p']
            rw [show n - q + q = n by omega, Nat.mod_self]
        have hmG : IsMetamour G (φ 0) (φ ⟨p', by omega⟩) := by
          rw [hφ0, hneg]
          exact (h0m ⟨q, by omega⟩).mpr (Or.inr rfl)
        exact (iso_isMetamour_iff φ).mp hmG
      have hm_q' : IsMetamour G' 0 ⟨q', by omega⟩ := by
        have hneg : φ ⟨q', by omega⟩ = ⟨p, by omega⟩ :=
          neg_eq_iff_add_eq_zero.mpr <| Fin.ext <| by
            rw [Fin.val_add]; dsimp [q']
            rw [show n - p + p = n by omega, Nat.mod_self]
        have hmG : IsMetamour G (φ 0) (φ ⟨q', by omega⟩) := by
          rw [hφ0, hneg]
          exact (h0m ⟨p, by omega⟩).mpr (Or.inl rfl)
        exact (iso_isMetamour_iff φ).mp hmG
      have hne_pq' : (⟨p', by omega⟩ : Fin n) ≠ ⟨q', by omega⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [p', q'] at hv; omega
      intro x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases eq_or_eq_of_isMetamour hreg' hm_p' hm_q' hne_pq' hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hx with hxp | hxq
        · exact (show x = ⟨p', by omega⟩ from Fin.ext hxp) ▸ hm_p'
        · exact (show x = ⟨q', by omega⟩ from Fin.ext hxq) ▸ hm_q'
    obtain ⟨hfel_l', hfel_r', hnot_pq', hp1q', _⟩ :=
      claim_C_situation_zero hn hcyc' hdeg0' (by dsimp [p']; omega)
        (by dsimp [p', q']; omega) (by dsimp [q']; omega) h0m'
    obtain ⟨χ⟩ := iso_graphH7b_of_q_add_two_lt hn hcyc' hreg' hM' (by dsimp [p']; omega)
      hp1q' (by dsimp [q']; omega) h0m' hfel_l' hfel_r' hnot_pq'
    exact ⟨φ.symm.trans χ⟩
  · exact iso_graphH7b_of_q_add_two_lt hn hcyc hreg hM hp hp1q hq2_lt h0m
      hfel_l hfel_r hnot_pq

/-- If a finite $2$-metamour-regular graph `G` has metamour graph isomorphic to
`cycleGraph (Fintype.card V)`, is Hamiltonian, and contains a vertex `v` with
`2 < G.degree v` and `G.degree v < Fintype.card V - 3`, then `G` is isomorphic to `graphH7b`. -/
theorem hamiltonian_intermediate_degree_iso_graphH7b [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : IsMetamourRegular G 2)
    (hM : Nonempty (metamourGraph G ≃g cycleGraph (Fintype.card V)))
    (hham : G.IsHamiltonian)
    (hdeg : ∃ v : V, 2 < G.degree v ∧ G.degree v < Fintype.card V - 3) :
    Nonempty (G ≃g graphH7b) := by
  set n := Fintype.card V
  obtain ⟨v₀, hv₀_gt, hv₀_lt⟩ := hdeg
  have hn : 7 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hcont : cycleGraph n ⊑ G :=
    (isHamiltonian_iff_cycleGraph_isContained (by omega)).mp hham
  obtain ⟨f, hf_le⟩ := isContained_iff_exists_le_comap.mp hcont
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [n]⟩
  let e₁ : Fin n ≃ V := Equiv.ofBijective f hf_bij
  let a : Fin n := e₁.symm v₀
  let e : Fin n ≃ V := (Equiv.addLeft a).trans e₁
  let G' : SimpleGraph (Fin n) := G.comap e
  let φ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hcyc' : cycleGraph n ≤ G' :=
    cycleGraph_le_comap_addLeft (G := G.comap e₁) hf_le a
  have hreg' : IsMetamourRegular G' 2 := (iso_isMetamourRegular_iff φ).mpr hreg
  have hM' : Nonempty (metamourGraph G' ≃g cycleGraph n) :=
    let ⟨ψ⟩ := hM; ⟨(isoMetamourGraph φ).trans ψ⟩
  have hφ0 : φ 0 = v₀ := by
    change e₁ (a + 0) = v₀
    rw [add_zero]
    exact e₁.apply_symm_apply v₀
  have hdeg0' : 2 < G'.degree 0 ∧ G'.degree 0 < n - 3 := by
    have hd : G'.degree 0 = G.degree v₀ := by
      rw [← φ.degree_eq 0, hφ0]
    rw [hd]
    exact ⟨hv₀_gt, hv₀_lt⟩
  obtain ⟨χ⟩ := cycleGraph_le_intermediate_degree_iso_graphH7b hcyc' hreg' hM' hn hdeg0'
  exact ⟨φ.symm.trans χ⟩

end Papers.arxiv_2005_14121
