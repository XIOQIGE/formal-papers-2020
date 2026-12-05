module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Geometric Pillars for Deterministic `O(n)` Interleaved Lower-Hull Merge

This module proves the pure geometric and planar-triangulation invariants underlying the
deterministic `O(n)` interleaved merge of two lower-hull triangulations `T₁` (on `P₁`) and
`T₂` (on `P₂`) into the unique perturbed lower-hull triangulation `T_true` on `P₁ ∪ P₂ = H`.

## Main definitions
* `ccwRank`, `cwRank`: cyclic CCW/CW rank of vertex `x` around `u` on a convex polygon of size `n`.
* `bridgeBeat`: strict lifted-slope ordering on candidate vertices in the CCW arc `(v, u)_CCW`.
* `ArcTri.HasEdge`, `ArcTri.HasUndirEdge`, `ArcTri.HasUnordTri`: undirected edge and unordered
  triangle membership predicates in an `ArcTri`.

## Main results
* `bridgeBeat_trans`, `bridgeBeat_total`: strict total order of candidates on `(v, u)_CCW`.
* `mono_tri_of_true_mem_sub`, `mono_edge_of_true_mem_sub`: every monochromatic triangle/edge of
  `T_true` already lies in `T₁` (resp. `T₂`).
* `p1_edge_dead_of_ccw_beat`, `p2_edge_dead_of_cw_beat`, `edge_dead_of_crossing_true`:
  every deleted monochromatic edge is permanently dead in `T_true`.
* `p1_unimodal`, `p2_unimodal`: unimodality of `bridgeBeat` along any subsequence of `u`'s
  `T₁`-neighbors (resp. `v`'s `T₂`-neighbors) in `(v, u)_CCW`.
* `true_left_tri_of_bridge`: unique triangle `(u, v, w*)` of `T_true` on the left of a bridge
  `(u, v)`, minimizing `bridgeBeat` over all vertices in `(v, u)_CCW`.
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: Cyclic rank order (`ccwRank`, `cwRank`) and `cross2D` positivity -/

/-- Strictly increasing CCW rank of vertex `x` starting from `u` (`1 .. n - 1` for `x ≠ u`). -/
@[expose] def ccwRank (n u x : ℕ) : ℕ := (x + n - u) % n

/-- Strictly increasing CW rank of vertex `x` starting from `v` (`1 .. n - 1` for `x ≠ v`). -/
@[expose] def cwRank (n v x : ℕ) : ℕ := (v + n - x) % n

/-- Modular formula for `ccwRank n u x`. -/
theorem ccwRank_mod_eq (n u x : ℕ) : ccwRank n u x = (x + n - u) % n := rfl

/-- Modular formula for `cwRank n v x`. -/
theorem cwRank_mod_eq (n v x : ℕ) : cwRank n v x = (v + n - x) % n := rfl

theorem ccwRank_eq {n u x : ℕ} (hu : u < n) (hx : x < n) :
    ccwRank n u x = if u ≤ x then x - u else x + n - u := by
  simp only [ccwRank]
  split_ifs with h
  · have h1 : x + n - u = (x - u) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cwRank_eq {n v x : ℕ} (hv : v < n) (hx : x < n) :
    cwRank n v x = if x ≤ v then v - x else v + n - x := by
  simp only [cwRank]
  split_ifs with h
  · have h1 : v + n - x = (v - x) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem ccwRank_pos {n u x : ℕ} (hu : u < n) (hx : x < n) (hne : x ≠ u) :
    0 < ccwRank n u x ∧ ccwRank n u x < n := by
  rw [ccwRank_eq hu hx]; split_ifs <;> omega

theorem cwRank_pos {n v x : ℕ} (hv : v < n) (hx : x < n) (hne : x ≠ v) :
    0 < cwRank n v x ∧ cwRank n v x < n := by
  rw [cwRank_eq hv hx]; split_ifs <;> omega

theorem ccwRank_lt_iff_cyc3 {n u v x : ℕ} (hu : u < n) (hv : v < n) (hx : x < n)
    (huv : u ≠ v) (hux : u ≠ x) :
    ccwRank n u v < ccwRank n u x ↔
      (u < v ∧ v < x) ∨ (v < x ∧ x < u) ∨ (x < u ∧ u < v) := by
  rw [ccwRank_eq hu hv, ccwRank_eq hu hx]
  split_ifs <;> omega

theorem cwRank_lt_iff_cyc3 {n u v x : ℕ} (hu : u < n) (hv : v < n) (hx : x < n)
    (huv : u ≠ v) (hvx : v ≠ x) :
    cwRank n v u < cwRank n v x ↔
      (u < v ∧ v < x) ∨ (v < x ∧ x < u) ∨ (x < u ∧ u < v) := by
  rw [cwRank_eq hv hu, cwRank_eq hv hx]
  split_ifs <;> omega

theorem ccwRank_lt_iff_cwRank_lt {n u v x : ℕ} (hu : u < n) (hv : v < n) (hx : x < n)
    (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
    ccwRank n u v < ccwRank n u x ↔ cwRank n v u < cwRank n v x := by
  rw [ccwRank_lt_iff_cyc3 hu hv hx huv hux, cwRank_lt_iff_cyc3 hu hv hx huv hvx]

theorem ccwRank_lt_quad {n u v a b : ℕ} (hu : u < n) (hv : v < n) (ha : a < n) (hb : b < n)
    (huv : u ≠ v) (h1 : ccwRank n u v < ccwRank n u a) (h2 : ccwRank n u a < ccwRank n u b) :
    (u < v ∧ v < a ∧ a < b) ∨ (v < a ∧ a < b ∧ b < u) ∨
    (a < b ∧ b < u ∧ u < v) ∨ (b < u ∧ u < v ∧ v < a) := by
  rw [ccwRank_eq hu hv, ccwRank_eq hu ha] at h1
  rw [ccwRank_eq hu ha, ccwRank_eq hu hb] at h2
  split_ifs at h1 h2 <;> omega

theorem cwRank_lt_quad {n u v a b : ℕ} (hu : u < n) (hv : v < n) (ha : a < n) (hb : b < n)
    (huv : u ≠ v) (h1 : cwRank n v u < cwRank n v a) (h2 : cwRank n v a < cwRank n v b) :
    (u < v ∧ v < b ∧ b < a) ∨ (v < b ∧ b < a ∧ a < u) ∨
    (b < a ∧ a < u ∧ u < v) ∨ (a < u ∧ u < v ∧ v < b) := by
  rw [cwRank_eq hv hu, cwRank_eq hv ha] at h1
  rw [cwRank_eq hv ha, cwRank_eq hv hb] at h2
  split_ifs at h1 h2 <;> omega

theorem ccwRank_step_p1 {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hlt : ccwRank n u v < ccwRank n u w) :
    ccwRank n w u < ccwRank n w v := by
  rw [ccwRank_lt_iff_cyc3 hu hv hw huv huw] at hlt
  rw [ccwRank_lt_iff_cyc3 hw hu hv huw.symm hvw.symm]
  omega

theorem cwRank_step_p2 {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hlt : ccwRank n u v < ccwRank n u w) :
    cwRank n w v < cwRank n w u := by
  rw [ccwRank_lt_iff_cyc3 hu hv hw huv huw] at hlt
  rw [cwRank_lt_iff_cyc3 hv hw hu hvw huw.symm]
  omega

theorem cross2D_pos_of_ccwRank {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {u v x : ℕ} (hu : u < H.size) (hv : v < H.size) (hx : x < H.size)
    (huv : u ≠ v) (hux : u ≠ x) (hlt : ccwRank H.size u v < ccwRank H.size u x) :
    0 < cross2D H[u]! H[v]! H[x]! := by
  have hcyc := (ccwRank_lt_iff_cyc3 hu hv hx huv hux).mp hlt
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  rw [g u hu, g v hv, g x hx]
  exact cross2D_pos_of_cycOrder hH (by simpa using hu) (by simpa using hv) (by simpa using hx) hcyc

/-! ### Section 2: Strict total order `bridgeBeat` on `(v, u)_CCW` -/

/-- Candidate `x` beats candidate `y` on the left of bridge `(u, v)` iff the plane through
`(u, v, x)` lies strictly below `z(y)` in the perturbed lexicographic height. -/
@[expose] def bridgeBeat (H : Array Point2D) (u v x y : ℕ) : Prop :=
  lexPos (orient3D H[u]! H[v]! H[x]! H[y]!)

private theorem planeVal_diff_proportional (A B X Y Q : Point2D) (z : Point2D → ℝ)
    (hX : cross2D A B X ≠ 0) (hY : cross2D A B Y ≠ 0) :
    planeVal A B Y Q z - planeVal A B X Q z =
      cross2D A B Q / (cross2D A B X * cross2D A B Y) * det3D A B X Y z := by
  simp only [planeVal_eq, det3D_eq, cross2D_eq] at hX hY ⊢
  field_simp
  ring

theorem bridgeBeat_iff_slope_lt {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {u v x y : ℕ} (hu : u < H.size) (hv : v < H.size) (hx : x < H.size) (hy : y < H.size)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : ccwRank H.size u v < ccwRank H.size u x)
    (hvy : ccwRank H.size u v < ccwRank H.size u y) :
    let q : Point2D := (H[u]!.1 - (H[v]!.2 - H[u]!.2), H[u]!.2 + (H[v]!.1 - H[u]!.1))
    bridgeBeat H u v x y ↔
      lexLt (planeValLex H[u]! H[v]! H[x]! q) (planeValLex H[u]! H[v]! H[y]! q) := by
  dsimp only
  set q : Point2D := (H[u]!.1 - (H[v]!.2 - H[u]!.2), H[u]!.2 + (H[v]!.1 - H[u]!.1))
  have hcrX : 0 < cross2D H[u]! H[v]! H[x]! := cross2D_pos_of_ccwRank hH hu hv hx huv hux hvx
  have hcrY : 0 < cross2D H[u]! H[v]! H[y]! := cross2D_pos_of_ccwRank hH hu hv hy huv huy hvy
  have hne_pt : H[u]! ≠ H[v]! := by
    intro heq
    have h1 : H[u]!.1 = H[v]!.1 := congrArg Prod.fst heq
    have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
      fun k hk ↦ by simp [hk]
    rw [g u hu, g v hv] at h1
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hH.1 u v (by simpa using hu) (by simpa using hv) hlt
      linarith
    · have := List.pairwise_iff_getElem.mp hH.1 v u (by simpa using hv) (by simpa using hu) hgt
      linarith
  have hcrQ : 0 < cross2D H[u]! H[v]! q := by
    have hsq : cross2D H[u]! H[v]! q = (H[v]!.1 - H[u]!.1) ^ 2 + (H[v]!.2 - H[u]!.2) ^ 2 := by
      simp only [cross2D_eq, q]; ring
    rw [hsq]
    have h1 : 0 ≤ (H[v]!.1 - H[u]!.1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (H[v]!.2 - H[u]!.2) ^ 2 := sq_nonneg _
    by_contra hle; push Not at hle
    have h10 : H[v]!.1 - H[u]!.1 = 0 := by nlinarith
    have h20 : H[v]!.2 - H[u]!.2 = 0 := by nlinarith
    exact hne_pt (Prod.ext (by linarith) (by linarith))
  have hpos_c :
      0 < cross2D H[u]! H[v]! q / (cross2D H[u]! H[v]! H[x]! * cross2D H[u]! H[v]! H[y]!) :=
    div_pos hcrQ (mul_pos hcrX hcrY)
  have hd1 := planeVal_diff_proportional H[u]! H[v]! H[x]! H[y]! q zProd hcrX.ne' hcrY.ne'
  have hd2 := planeVal_diff_proportional H[u]! H[v]! H[x]! H[y]! q zTie hcrX.ne' hcrY.ne'
  simp only [bridgeBeat, orient3D_eq, lexPos_iff, lexLt_iff, planeValLex_eq]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · left; nlinarith
    · right; refine ⟨by nlinarith, by nlinarith⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · left; nlinarith
    · right; refine ⟨by nlinarith, by nlinarith⟩

theorem bridgeBeat_trans {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {u v x y z : ℕ} (hu : u < H.size) (hv : v < H.size) (hx : x < H.size)
    (hy : y < H.size) (hz : z < H.size)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : ccwRank H.size u v < ccwRank H.size u x)
    (hvy : ccwRank H.size u v < ccwRank H.size u y)
    (hvz : ccwRank H.size u v < ccwRank H.size u z)
    (hxy : bridgeBeat H u v x y) (hyz : bridgeBeat H u v y z) :
    bridgeBeat H u v x z := by
  have h1 := (bridgeBeat_iff_slope_lt hH hu hv hx hy huv hux huy hvx hvy).mp hxy
  have h2 := (bridgeBeat_iff_slope_lt hH hu hv hy hz huv huy huz hvy hvz).mp hyz
  exact (bridgeBeat_iff_slope_lt hH hu hv hx hz huv hux huz hvx hvz).mpr (lexLt_trans h1 h2)

theorem bridgeBeat_total {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {u v x y : ℕ} (hu : u < H.size) (hv : v < H.size) (hx : x < H.size) (hy : y < H.size)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    bridgeBeat H u v x y ∨ bridgeBeat H u v y x := by
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hne : orient3D H[u]! H[v]! H[x]! H[y]! ≠ (0, 0) := by
    rw [g u hu, g v hv, g x hx, g y hy]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hu) (by simpa using hv)
      (by simpa using hx) (by simpa using hy) huv hux huy hvx hvy hxy
  by_cases h : lexPos (orient3D H[u]! H[v]! H[x]! H[y]!)
  · exact Or.inl h
  · right
    have hneg := (lexPos_neg_iff hne).mpr h
    rw [bridgeBeat, orient3D_swap34]
    exact hneg

theorem bridgeBeat_asym {H : Array Point2D} {u v x y : ℕ}
    (h : bridgeBeat H u v x y) : ¬ bridgeBeat H u v y x := by
  intro h2
  rw [bridgeBeat, orient3D_swap34] at h2
  rcases h with a | ⟨a, b⟩ <;> rcases h2 with c | ⟨c, d⟩ <;> linarith

/-! ### Section 3: Undirected edges, planarity, and monochromatic triangle/edge survival -/

/-- Directed ascending edge `(a, b)` (`a < b`) appearing as a boundary or diagonal of `ArcTri`. -/
@[expose] def ArcTri.HasEdge (a b : ℕ) : ArcTri → Prop
  | .edge l r => a = l ∧ b = r
  | .tri l _ r L R => (a = l ∧ b = r) ∨ L.HasEdge a b ∨ R.HasEdge a b

/-- Undirected edge `{a, b}` in `ArcTri`. -/
@[expose] def ArcTri.HasUndirEdge (t : ArcTri) (a b : ℕ) : Prop :=
  t.HasEdge a b ∨ t.HasEdge b a

/-- Unordered triangle `{a, b, c}` in `ArcTri`. -/
@[expose] def ArcTri.HasUnordTri (t : ArcTri) (a b c : ℕ) : Prop :=
  t.HasTri a b c ∨ t.HasTri a c b ∨ t.HasTri b a c ∨
  t.HasTri b c a ∨ t.HasTri c a b ∨ t.HasTri c b a

theorem ArcTri.hasEdge_bounds {k : ℕ} :
    ∀ {t : ArcTri} {l r a b : ℕ}, t.Valid k l r → t.HasEdge a b →
      l ≤ a ∧ a < b ∧ b ≤ r ∧ r < k := by
  intro t
  induction t with
  | edge l' r' =>
    rintro l r a b ⟨rfl, rfl, h1, hrk⟩ ⟨rfl, rfl⟩; omega
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩ (⟨rfl, rfl⟩ | hL | hR)
    · omega
    · have := ihL hvL hL; omega
    · have := ihR hvR hR; omega

theorem ArcTri.hasEdge_of_hasTri {k : ℕ} :
    ∀ {t : ArcTri} {l r a b c : ℕ}, t.Valid k l r → t.HasTri a b c →
      t.HasEdge a b ∧ t.HasEdge b c ∧ t.HasEdge a c := by
  have hroot_edge : ∀ {u : ArcTri} {ul ur : ℕ}, u.Valid k ul ur → u.HasEdge ul ur := by
    intro u
    cases u with
    | edge _ _ => intro _ _ hv; rcases hv with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
    | tri _ _ _ _ _ => intro _ _ hv; rcases hv with ⟨rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ ht; exact ht.elim
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b c ⟨rfl, rfl, _, _, _, hvL, hvR⟩ (⟨rfl, rfl, rfl⟩ | htL | htR)
    · exact ⟨Or.inr (Or.inl (hroot_edge hvL)), Or.inr (Or.inr (hroot_edge hvR)), Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2, h3⟩ := ihL hvL htL
      exact ⟨Or.inr (Or.inl h1), Or.inr (Or.inl h2), Or.inr (Or.inl h3)⟩
    · obtain ⟨h1, h2, h3⟩ := ihR hvR htR
      exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inr h2), Or.inr (Or.inr h3)⟩

theorem ArcTri.hasTri_containing_edge {k : ℕ} :
    ∀ {t : ArcTri} {l r a b : ℕ}, t.Valid k l r → t.numTris > 0 → t.HasEdge a b →
      ∃ c, t.HasUnordTri a b c := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ hpos; simp [ArcTri.numTris_edge] at hpos
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b ⟨rfl, rfl, _, _, _, hvL, hvR⟩ _ (⟨rfl, rfl⟩ | hL | hR)
    · exact ⟨m', Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · cases L with
      | edge lL rL =>
        rcases hvL with ⟨rfl, rfl, _, _⟩
        rcases hL with ⟨rfl, rfl⟩
        exact ⟨r', Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      | tri _ _ _ _ _ =>
        obtain ⟨c, hc⟩ := ihL hvL (by simp [ArcTri.numTris_tri]) hL
        refine ⟨c, ?_⟩
        rcases hc with h | h | h | h | h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · cases R with
      | edge lR rR =>
        rcases hvR with ⟨rfl, rfl, _, _⟩
        rcases hR with ⟨rfl, rfl⟩
        exact ⟨l', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
      | tri _ _ _ _ _ =>
        obtain ⟨c, hc⟩ := ihR hvR (by simp [ArcTri.numTris_tri]) hR
        refine ⟨c, ?_⟩
        rcases hc with h | h | h | h | h | h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Planarity of `ArcTri`: no two edges of a valid `ArcTri` can properly cross. -/
theorem ArcTri.no_crossing_edges {k : ℕ} :
    ∀ {t : ArcTri} {l r a b c d : ℕ}, t.Valid k l r → t.HasEdge a b → t.HasEdge c d →
      ¬((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) := by
  intro t
  induction t with
  | edge l' r' =>
    rintro l r a b c d ⟨rfl, rfl, _, _⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; omega
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b c d ⟨rfl, rfl, _, _, _, hvL, hvR⟩ h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1L | h1R <;> rcases h2 with ⟨rfl, rfl⟩ | h2L | h2R
    · omega
    · have := hasEdge_bounds hvL h2L; omega
    · have := hasEdge_bounds hvR h2R; omega
    · have := hasEdge_bounds hvL h1L; omega
    · exact ihL hvL h1L h2L
    · have := hasEdge_bounds hvL h1L; have := hasEdge_bounds hvR h2R; omega
    · have := hasEdge_bounds hvR h1R; omega
    · have := hasEdge_bounds hvR h1R; have := hasEdge_bounds hvL h2L; omega
    · exact ihR hvR h1R h2R

/-- If an edge `(a, b)` (`a < b < k`) is not crossed by any edge of a valid `ArcTri` `t`
spanning `[l, r]` (`l ≤ a < b ≤ r`), then `t.HasEdge a b`. -/
theorem ArcTri.hasEdge_of_no_crossing {k : ℕ} :
    ∀ {t : ArcTri} {l r a b : ℕ}, t.Valid k l r → l ≤ a → a < b → b ≤ r →
      (∀ u v, t.HasEdge u v → ¬((u < a ∧ a < v ∧ v < b) ∨ (a < u ∧ u < b ∧ b < v))) →
      t.HasEdge a b := by
  intro t
  induction t with
  | edge l' r' =>
    rintro l r a b ⟨rfl, rfl, h1, _⟩ h2 h3 h4 _; exact ⟨by omega, by omega⟩
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩ hla hab hbr hnc
    by_cases hfull : a = l' ∧ b = r'
    · exact Or.inl hfull
    · have hLroot : L.HasEdge l' m' := by
        cases L with
        | edge _ _ => rcases hvL with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri _ _ _ _ _ => rcases hvL with ⟨rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
      have hRroot : R.HasEdge m' r' := by
        cases R with
        | edge _ _ => rcases hvR with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri _ _ _ _ _ => rcases hvR with ⟨rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
      have hncL := hnc l' m' (Or.inr (Or.inl hLroot))
      have hncR := hnc m' r' (Or.inr (Or.inr hRroot))
      by_cases hbm : b ≤ m'
      · exact Or.inr (Or.inl (ihL hvL hla hab hbm fun u v h ↦ hnc u v (Or.inr (Or.inl h))))
      · have ham : m' ≤ a := by omega
        exact Or.inr (Or.inr (ihR hvR ham hab hbr fun u v h ↦ hnc u v (Or.inr (Or.inr h))))

/-- If `a < b < c` and no edge of a valid `ArcTri` `t` crosses `(a, b)`, `(b, c)`, or `(a, c)`,
then `t.HasTri a b c`. -/
theorem ArcTri.hasTri_of_no_crossing {k : ℕ} :
    ∀ {t : ArcTri} {l r a b c : ℕ}, t.Valid k l r → l ≤ a → a < b → b < c → c ≤ r →
      (∀ u v, t.HasEdge u v →
        ¬((u < a ∧ a < v ∧ v < b) ∨ (a < u ∧ u < b ∧ b < v)) ∧
        ¬((u < b ∧ b < v ∧ v < c) ∨ (b < u ∧ u < c ∧ c < v)) ∧
        ¬((u < a ∧ a < v ∧ v < c) ∨ (a < u ∧ u < c ∧ c < v))) →
      t.HasTri a b c := by
  intro t
  induction t with
  | edge l' r' => rintro l r a b c ⟨rfl, rfl, h1, _⟩ h2 h3 h4 h5 _; omega
  | tri l' m' r' L R ihL ihR =>
    rintro l r a b c ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩ hla hab hbc hcr hnc
    have hLroot : L.HasEdge l' m' := by
      cases L with
      | edge _ _ => rcases hvL with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      | tri _ _ _ _ _ => rcases hvL with ⟨rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
    have hRroot : R.HasEdge m' r' := by
      cases R with
      | edge _ _ => rcases hvR with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      | tri _ _ _ _ _ => rcases hvR with ⟨rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
    have hncL := hnc l' m' (Or.inr (Or.inl hLroot))
    have hncR := hnc m' r' (Or.inr (Or.inr hRroot))
    by_cases hcm : c ≤ m'
    · exact Or.inr (Or.inl (ihL hvL hla hab hbc hcm fun u v h ↦ hnc u v (Or.inr (Or.inl h))))
    · by_cases ham : m' ≤ a
      · exact Or.inr (Or.inr (ihR hvR ham hab hbc hcr fun u v h ↦ hnc u v (Or.inr (Or.inr h))))
      · exact Or.inl ⟨by omega, by omega, by omega⟩

/-- Helper: plane of any unordered triangle of a globally convex `ArcTri` lies `≤_lex z` at every
vertex and equals `z` at its three vertices. -/
private theorem globalConvex_unordTri {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T : ArcTri} (hvt : T.Valid H.size 0 (H.size - 1)) (hlc : T.LocallyConvex H)
    {a b c : ℕ} (ht : T.HasUnordTri a b c) :
    ∃ p q r : ℕ, T.HasTri p q r ∧
      (a = p ∨ a = q ∨ a = r) ∧ (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r) ∧
      0 < cross2D H[p]! H[q]! H[r]! ∧
      (∀ k < H.size, lexLe (planeValLex H[p]! H[q]! H[r]! H[k]!) (zLex H[k]!)) ∧
      planeValLex H[p]! H[q]! H[r]! H[p]! = zLex H[p]! ∧
      planeValLex H[p]! H[q]! H[r]! H[q]! = zLex H[q]! ∧
      planeValLex H[p]! H[q]! H[r]! H[r]! = zLex H[r]! := by
  have make : ∀ p q r, T.HasTri p q r →
      0 < cross2D H[p]! H[q]! H[r]! ∧
      (∀ k < H.size, lexLe (planeValLex H[p]! H[q]! H[r]! H[k]!) (zLex H[k]!)) ∧
      planeValLex H[p]! H[q]! H[r]! H[p]! = zLex H[p]! ∧
      planeValLex H[p]! H[q]! H[r]! H[q]! = zLex H[q]! ∧
      planeValLex H[p]! H[q]! H[r]! H[r]! = zLex H[r]! := by
    intro p q r htr
    have hbd := ArcTri.hasTri_bounds hvt htr
    have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
      fun k hk ↦ by simp [hk]
    have hcr : 0 < cross2D H[p]! H[q]! H[r]! := by
      rw [g p (by omega), g q (by omega), g r (by omega)]
      exact cross2D_pos_of_chain hH hbd.2.1 hbd.2.2.1 (by simpa using (by omega : r < H.size))
    refine ⟨hcr, fun k hk ↦ ?_,
      by simp [planeValLex_eq, zLex_eq, planeVal_self1],
      by simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr.ne'],
      by simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr.ne']⟩
    by_cases h1 : k = p
    · subst h1; simp [planeValLex_eq, zLex_eq, planeVal_self1, lexLe_iff]
    · by_cases h2 : k = q
      · subst h2; simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr.ne', lexLe_iff]
      · by_cases h3 : k = r
        · subst h3; simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr.ne', lexLe_iff]
        · exact Or.inr ((planeValLex_lt_zLex_iff hcr).mpr
            (ArcTri.globalConvex hH hvt hlc htr hk h1 h2 h3))
  rcases ht with h | h | h | h | h | h
  · exact ⟨a, b, c, h, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), make a b c h⟩
  · exact ⟨a, c, b, h, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), make a c b h⟩
  · exact ⟨b, a, c, h, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), make b a c h⟩
  · exact ⟨b, c, a, h, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), make b c a h⟩
  · exact ⟨c, a, b, h, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, make c a b h⟩
  · exact ⟨c, b, a, h, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, make c b a h⟩

/-- Two valid locally-convex triangulations on chains sharing four vertices `(a, b, c, d)` in
cyclic order cannot contain crossing diagonals `(a, c)` and `(b, d)`. -/
theorem no_crossing_diags_between_hulls {H H_sub : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hSub : IsLowerLeftConvexChain H_sub.toList)
    {orig : Array ℕ} (hsz : H_sub.size = orig.size)
    (heq : ∀ k (hk : k < orig.size), H_sub[k]! = H[orig[k]]!)
    (hbnd : ∀ k (hk : k < orig.size), orig[k] < H.size)
    (hmono : ∀ a b (ha : a < orig.size) (hb : b < orig.size), a < b → orig[a] < orig[b])
    {T_true T_sub : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hvS : T_sub.Valid H_sub.size 0 (H_sub.size - 1)) (hlcS : T_sub.LocallyConvex H_sub)
    {a b c d : ℕ} (ha : a < orig.size) (hb : b < orig.size) (hc : c < orig.size)
    (hd : d < orig.size)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hE_true : T_true.HasEdge orig[a] orig[c]) (hE_sub : T_sub.HasEdge b d) : False := by
  have hTpos : T_true.numTris > 0 := by
    have h1 := hmono a b ha hb hab; have h2 := hmono b c hb hc hbc; have h3 := hbnd c hc
    have := ArcTri.numTris_eq hvT; omega
  have hSpos : T_sub.numTris > 0 := by
    have := ArcTri.numTris_eq hvS; omega
  obtain ⟨wT, hwT⟩ := ArcTri.hasTri_containing_edge hvT hTpos hE_true
  obtain ⟨wS, hwS⟩ := ArcTri.hasTri_containing_edge hvS hSpos hE_sub
  obtain ⟨p1, q1, r1, _, ha1, hc1, _, hcr1, hle1, hp1, hq1, hr1⟩ :=
    globalConvex_unordTri hH hvT hlcT hwT
  obtain ⟨p2, q2, r2, _, hb2, hd2, _, hcr2, hle2, hp2, hq2, hr2⟩ :=
    globalConvex_unordTri hSub hvS hlcS hwS
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hq := quad_cross2D_pos_of_chain hH (hmono a b ha hb hab) (hmono b c hb hc hbc)
    (hmono c d hc hd hcd) (by simpa using hbnd d hd)
  rw [← g _ (hbnd a ha), ← g _ (hbnd b hb), ← g _ (hbnd c hc), ← g _ (hbnd d hd)] at hq
  have hne : orient3D H[orig[a]]! H[orig[b]]! H[orig[c]]! H[orig[d]]! ≠ (0, 0) := by
    rw [g _ (hbnd a ha), g _ (hbnd b hb), g _ (hbnd c hc), g _ (hbnd d hd)]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hbnd a ha) (by simpa using hbnd b hb)
      (by simpa using hbnd c hc) (by simpa using hbnd d hd)
      (hmono a b ha hb hab).ne (hmono a c ha hc (by omega)).ne (hmono a d ha hd (by omega)).ne
      (hmono b c hb hc hbc).ne (hmono b d hb hd (by omega)).ne (hmono c d hc hd hcd).ne
  have ha_eq : planeValLex H[p1]! H[q1]! H[r1]! H[orig[a]]! = zLex H[orig[a]]! := by
    rcases ha1 with rfl | rfl | rfl <;> assumption
  have hc_eq : planeValLex H[p1]! H[q1]! H[r1]! H[orig[c]]! = zLex H[orig[c]]! := by
    rcases hc1 with rfl | rfl | rfl <;> assumption
  have hb_eq : planeValLex H_sub[p2]! H_sub[q2]! H_sub[r2]! H[orig[b]]! = zLex H[orig[b]]! := by
    rw [← heq b hb]; rcases hb2 with rfl | rfl | rfl <;> assumption
  have hd_eq : planeValLex H_sub[p2]! H_sub[q2]! H_sub[r2]! H[orig[d]]! = zLex H[orig[d]]! := by
    rw [← heq d hd]; rcases hd2 with rfl | rfl | rfl <;> assumption
  by_cases hor : lexPos (orient3D H[orig[a]]! H[orig[b]]! H[orig[c]]! H[orig[d]]!)
  · -- Then `¬ lexPos (orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]!)`:
    -- contradicts `(b, d)` being an edge of `T_sub`!
    have hneg : ¬ lexPos (orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]!) := by
      have hsw : orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]! =
          (-(orient3D H[orig[a]]! H[orig[b]]! H[orig[c]]! H[orig[d]]!).1,
           -(orient3D H[orig[a]]! H[orig[b]]! H[orig[c]]! H[orig[d]]!).2) := by
        simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
      rw [hsw]; rcases hor with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩) <;> linarith
    have hne' : orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]! ≠ (0, 0) := by
      intro h0
      have hsw : orient3D H[orig[a]]! H[orig[b]]! H[orig[c]]! H[orig[d]]! =
          (-(orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]!).1,
           -(orient3D H[orig[b]]! H[orig[c]]! H[orig[d]]! H[orig[a]]!).2) := by
        simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
      rw [h0] at hsw; exact hne (by simpa only [Prod.fst_zero, Prod.snd_zero, neg_zero] using hsw)
    have hcr_bcda := quad_cross2D_pos_of_cyc hH (by simpa using hbnd b hb)
      (by simpa using hbnd c hc) (by simpa using hbnd d hd) (by simpa using hbnd a ha)
      (Or.inr (Or.inr (Or.inr ⟨hmono a b ha hb hab, hmono b c hb hc hbc, hmono c d hc hd hcd⟩)))
    rw [← g _ (hbnd b hb), ← g _ (hbnd c hc), ← g _ (hbnd d hd), ← g _ (hbnd a ha)] at hcr_bcda
    exact crossing_edge_dead hcr2 hcr_bcda.1 hcr_bcda.2.1 hcr_bcda.2.2.1 hcr_bcda.2.2.2
      hne' hneg hb_eq hd_eq
      (by rw [← heq c hc]; exact hle2 c (by omega))
      (by rw [← heq a ha]; exact hle2 a (by omega))
  · exact crossing_edge_dead hcr1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hne hor
      ha_eq hc_eq (hle1 orig[b] (hbnd b hb)) (hle1 orig[d] (hbnd d hd))

/-- Every monochromatic edge of `T_true` on `P_sub` is already an edge of `T_sub`. -/
theorem mono_edge_of_true_mem_sub {H H_sub : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hSub : IsLowerLeftConvexChain H_sub.toList)
    {orig : Array ℕ} (hsz : H_sub.size = orig.size)
    (heq : ∀ k (hk : k < orig.size), H_sub[k]! = H[orig[k]]!)
    (hbnd : ∀ k (hk : k < orig.size), orig[k] < H.size)
    (hmono : ∀ a b (ha : a < orig.size) (hb : b < orig.size), a < b → orig[a] < orig[b])
    {T_true T_sub : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hvS : T_sub.Valid H_sub.size 0 (H_sub.size - 1)) (hlcS : T_sub.LocallyConvex H_sub)
    {a b : ℕ} (ha : a < orig.size) (hb : b < orig.size) (hab : a < b)
    (hE : T_true.HasEdge orig[a] orig[b]) : T_sub.HasEdge a b := by
  apply ArcTri.hasEdge_of_no_crossing hvS (Nat.zero_le _) hab (by omega)
  intro u v huv hcr
  have hbd := ArcTri.hasEdge_bounds hvS huv
  rcases hcr with ⟨hua, hav, hvb⟩ | ⟨hau, hub, hbv⟩
  · -- `u < a < v < b`: `(orig[u], orig[v])` in `T_sub` crosses `(orig[a], orig[b])` in `T_true`:
    -- Apply `no_crossing_diags_between_hulls`? Wait: `u < a < v < b` has `T_sub` on `(u, v)` and
    -- `T_true` on `(a, b)` — same symmetric crossing!
    have hTpos : T_true.numTris > 0 := by
      have := hmono u a (by omega) ha hua; have := hmono a v ha (by omega) hav
      have := hbnd v (by omega); have := ArcTri.numTris_eq hvT; omega
    have hSpos : T_sub.numTris > 0 := by have := ArcTri.numTris_eq hvS; omega
    obtain ⟨wT, hwT⟩ := ArcTri.hasTri_containing_edge hvT hTpos hE
    obtain ⟨wS, hwS⟩ := ArcTri.hasTri_containing_edge hvS hSpos huv
    obtain ⟨p1, q1, r1, _, ha1, hb1, _, hcr1, hle1, hp1, hq1, hr1⟩ :=
      globalConvex_unordTri hH hvT hlcT hwT
    obtain ⟨p2, q2, r2, _, hu2, hv2, _, hcr2, hle2, hp2, hq2, hr2⟩ :=
      globalConvex_unordTri hSub hvS hlcS hwS
    have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
      fun k hk ↦ by simp [hk]
    have hq := quad_cross2D_pos_of_chain hH (hmono u a (by omega) ha hua)
      (hmono a v ha (by omega) hav) (hmono v b (by omega) hb hvb) (by simpa using hbnd b hb)
    rw [← g _ (hbnd u (by omega)), ← g _ (hbnd a ha), ← g _ (hbnd v (by omega)),
      ← g _ (hbnd b hb)] at hq
    have hne : orient3D H[orig[u]]! H[orig[a]]! H[orig[v]]! H[orig[b]]! ≠ (0, 0) := by
      rw [g _ (hbnd u (by omega)), g _ (hbnd a ha), g _ (hbnd v (by omega)), g _ (hbnd b hb)]
      exact orient3D_ne_zero_of_distinct hH (by simpa using hbnd u (by omega))
        (by simpa using hbnd a ha) (by simpa using hbnd v (by omega)) (by simpa using hbnd b hb)
        (hmono u a (by omega) ha hua).ne (hmono u v (by omega) (by omega) (by omega)).ne
        (hmono u b (by omega) hb (by omega)).ne (hmono a v ha (by omega) hav).ne
        (hmono a b ha hb hab).ne (hmono v b (by omega) hb hvb).ne
    have hu_eq : planeValLex H_sub[p2]! H_sub[q2]! H_sub[r2]! H[orig[u]]! = zLex H[orig[u]]! := by
      rw [← heq u (by omega)]; rcases hu2 with rfl | rfl | rfl <;> assumption
    have hv_eq : planeValLex H_sub[p2]! H_sub[q2]! H_sub[r2]! H[orig[v]]! = zLex H[orig[v]]! := by
      rw [← heq v (by omega)]; rcases hv2 with rfl | rfl | rfl <;> assumption
    have ha_eq : planeValLex H[p1]! H[q1]! H[r1]! H[orig[a]]! = zLex H[orig[a]]! := by
      rcases ha1 with rfl | rfl | rfl <;> assumption
    have hb_eq : planeValLex H[p1]! H[q1]! H[r1]! H[orig[b]]! = zLex H[orig[b]]! := by
      rcases hb1 with rfl | rfl | rfl <;> assumption
    by_cases hor : lexPos (orient3D H[orig[u]]! H[orig[a]]! H[orig[v]]! H[orig[b]]!)
    · have hneg : ¬ lexPos (orient3D H[orig[a]]! H[orig[v]]! H[orig[b]]! H[orig[u]]!) := by
        have hsw : orient3D H[orig[a]]! H[orig[v]]! H[orig[b]]! H[orig[u]]! =
            (-(orient3D H[orig[u]]! H[orig[a]]! H[orig[v]]! H[orig[b]]!).1,
             -(orient3D H[orig[u]]! H[orig[a]]! H[orig[v]]! H[orig[b]]!).2) := by
          simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
        rw [hsw]; rcases hor with h1 | ⟨h1, h2⟩ <;> rintro (h3 | ⟨h3, h4⟩) <;> linarith
      have hne' : orient3D H[orig[a]]! H[orig[v]]! H[orig[b]]! H[orig[u]]! ≠ (0, 0) := by
        intro h0
        have hsw : orient3D H[orig[u]]! H[orig[a]]! H[orig[v]]! H[orig[b]]! =
            (-(orient3D H[orig[a]]! H[orig[v]]! H[orig[b]]! H[orig[u]]!).1,
             -(orient3D H[orig[a]]! H[orig[v]]! H[orig[b]]! H[orig[u]]!).2) := by
          simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
        rw [h0] at hsw; exact hne (by simpa only [Prod.fst_zero, Prod.snd_zero, neg_zero] using hsw)
      have huo : u < orig.size := by omega
      have hvo : v < orig.size := by omega
      have hcr_avbu := quad_cross2D_pos_of_cyc hH (by simpa using hbnd a ha)
        (by simpa using hbnd v hvo) (by simpa using hbnd b hb)
        (by simpa using hbnd u huo)
        (Or.inr (Or.inr (Or.inr ⟨hmono u a huo ha hua, hmono a v ha hvo hav,
          hmono v b hvo hb hvb⟩)))
      rw [← g _ (hbnd a ha), ← g _ (hbnd v (by omega)), ← g _ (hbnd b hb),
        ← g _ (hbnd u (by omega))] at hcr_avbu
      exact crossing_edge_dead hcr1 hcr_avbu.1 hcr_avbu.2.1 hcr_avbu.2.2.1 hcr_avbu.2.2.2
        hne' hneg ha_eq hb_eq (hle1 orig[v] (hbnd v (by omega))) (hle1 orig[u] (hbnd u (by omega)))
    · exact crossing_edge_dead hcr2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hne hor
        hu_eq hv_eq (by rw [← heq a ha]; exact hle2 a (by omega))
        (by rw [← heq b hb]; exact hle2 b (by omega))
  · exact no_crossing_diags_between_hulls hH hSub hsz heq hbnd hmono hvT hlcT hvS hlcS
      ha (by omega) hb (by omega) hau hub hbv hE huv

/-- Every monochromatic triangle of `T_true` on `P_sub` is already a triangle of `T_sub`. -/
theorem mono_tri_of_true_mem_sub {H H_sub : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hSub : IsLowerLeftConvexChain H_sub.toList)
    {orig : Array ℕ} (hsz : H_sub.size = orig.size)
    (heq : ∀ k (hk : k < orig.size), H_sub[k]! = H[orig[k]]!)
    (hbnd : ∀ k (hk : k < orig.size), orig[k] < H.size)
    (hmono : ∀ a b (ha : a < orig.size) (hb : b < orig.size), a < b → orig[a] < orig[b])
    {T_true T_sub : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hvS : T_sub.Valid H_sub.size 0 (H_sub.size - 1)) (hlcS : T_sub.LocallyConvex H_sub)
    {a b c : ℕ} (ha : a < orig.size) (hb : b < orig.size) (hc : c < orig.size)
    (hab : a < b) (hbc : b < c)
    (ht : T_true.HasTri orig[a] orig[b] orig[c]) : T_sub.HasTri a b c := by
  obtain ⟨h1, h2, h3⟩ := ArcTri.hasEdge_of_hasTri hvT ht
  have he1 := mono_edge_of_true_mem_sub hH hSub hsz heq hbnd hmono hvT hlcT hvS hlcS ha hb hab h1
  have he2 := mono_edge_of_true_mem_sub hH hSub hsz heq hbnd hmono hvT hlcT hvS hlcS hb hc hbc h2
  have he3 := mono_edge_of_true_mem_sub hH hSub hsz heq hbnd hmono hvT hlcT hvS hlcS ha hc
    (by omega) h3
  exact ArcTri.hasTri_of_no_crossing hvS (Nat.zero_le _) hab hbc (by omega) fun u v huv ↦
    ⟨ArcTri.no_crossing_edges hvS huv he1,
     ArcTri.no_crossing_edges hvS huv he2,
     ArcTri.no_crossing_edges hvS huv he3⟩

/-! ### Section 4: Death lemmas & Unimodality along `T₁` and `T₂` -/

/-- Any edge properly crossing an edge of `T_true` cannot be an edge of `T_true`. -/
theorem edge_dead_of_crossing_true {H : Array Point2D}
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1))
    {p q a b : ℕ} (hE : T_true.HasUndirEdge p q)
    (hcyc : (p < a ∧ a < q ∧ q < b) ∨ (a < q ∧ q < b ∧ b < p) ∨
            (q < b ∧ b < p ∧ p < a) ∨ (b < p ∧ p < a ∧ a < q)) :
    ¬ T_true.HasUndirEdge a b := by
  rintro (h1 | h1) <;> rcases hE with h2 | h2
  · have := ArcTri.hasEdge_bounds hvT h1; have := ArcTri.hasEdge_bounds hvT h2
    exact ArcTri.no_crossing_edges hvT h2 h1 (by omega)
  · have := ArcTri.hasEdge_bounds hvT h1; have := ArcTri.hasEdge_bounds hvT h2
    exact ArcTri.no_crossing_edges hvT h2 h1 (by omega)
  · have := ArcTri.hasEdge_bounds hvT h1; have := ArcTri.hasEdge_bounds hvT h2
    exact ArcTri.no_crossing_edges hvT h2 h1 (by omega)
  · have := ArcTri.hasEdge_bounds hvT h1; have := ArcTri.hasEdge_bounds hvT h2
    exact ArcTri.no_crossing_edges hvT h2 h1 (by omega)

/-- If `(u, v, b, a)` is in strict CCW order and `a` beats `b` on bridge `(u, v)`, then
`(u, b)` is permanently dead in `T_true`. -/
theorem p1_edge_dead_of_ccw_beat {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    {u v b a : ℕ} (hu : u < H.size) (hv : v < H.size) (hb : b < H.size) (ha : a < H.size)
    (huv : u ≠ v) (h1 : ccwRank H.size u v < ccwRank H.size u b)
    (h2 : ccwRank H.size u b < ccwRank H.size u a)
    (hbeat : bridgeBeat H u v a b) : ¬ T_true.HasUndirEdge u b := by
  intro hE
  have hcyc := ccwRank_lt_quad hu hv hb ha huv h1 h2
  have hTpos : T_true.numTris > 0 := by
    have := ArcTri.numTris_eq hvT
    rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  obtain ⟨w, hw⟩ : ∃ w, T_true.HasUnordTri u b w := by
    rcases hE with h | h
    · exact ArcTri.hasTri_containing_edge hvT hTpos h
    · obtain ⟨w, hw⟩ := ArcTri.hasTri_containing_edge hvT hTpos h
      exact ⟨w, by rcases hw with x | x | x | x | x | x <;> tauto⟩
  obtain ⟨p, q, r, _, hu1, hb1, _, hcr, hle, hp, hq, hr⟩ := globalConvex_unordTri hH hvT hlcT hw
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hquad := quad_cross2D_pos_of_cyc hH (by simpa using hu) (by simpa using hv)
    (by simpa using hb) (by simpa using ha) hcyc
  rw [← g u hu, ← g v hv, ← g b hb, ← g a ha] at hquad
  have hne : orient3D H[u]! H[v]! H[b]! H[a]! ≠ (0, 0) := by
    rw [g u hu, g v hv, g b hb, g a ha]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hu) (by simpa using hv)
      (by simpa using hb) (by simpa using ha)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  have hdead : ¬ lexPos (orient3D H[u]! H[v]! H[b]! H[a]!) := bridgeBeat_asym hbeat
  have hu_eq : planeValLex H[p]! H[q]! H[r]! H[u]! = zLex H[u]! := by
    rcases hu1 with rfl | rfl | rfl <;> assumption
  have hb_eq : planeValLex H[p]! H[q]! H[r]! H[b]! = zLex H[b]! := by
    rcases hb1 with rfl | rfl | rfl <;> assumption
  exact crossing_edge_dead hcr hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hne hdead
    hu_eq hb_eq (hle v hv) (hle a ha)

/-- If `(u, v, a, b)` is in strict CCW order (i.e. `a` is CW of `b` around `v`) and `a` beats `b`
on bridge `(u, v)`, then `(v, b)` is permanently dead in `T_true`. -/
theorem p2_edge_dead_of_cw_beat {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    {u v b a : ℕ} (hu : u < H.size) (hv : v < H.size) (hb : b < H.size) (ha : a < H.size)
    (huv : u ≠ v) (h1 : cwRank H.size v u < cwRank H.size v b)
    (h2 : cwRank H.size v b < cwRank H.size v a)
    (hbeat : bridgeBeat H u v a b) : ¬ T_true.HasUndirEdge v b := by
  intro hE
  have hcyc := cwRank_lt_quad hu hv hb ha huv h1 h2
  -- `hcyc` is cyclic order `(u, v, a, b)`, so `(v, a, b, u)` is also in cyclic order!
  have hcyc' : (v < a ∧ a < b ∧ b < u) ∨ (a < b ∧ b < u ∧ u < v) ∨
      (b < u ∧ u < v ∧ v < a) ∨ (u < v ∧ v < a ∧ a < b) := by
    rcases hcyc with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hTpos : T_true.numTris > 0 := by
    have := ArcTri.numTris_eq hvT
    rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  obtain ⟨w, hw⟩ : ∃ w, T_true.HasUnordTri v b w := by
    rcases hE with h | h
    · exact ArcTri.hasTri_containing_edge hvT hTpos h
    · obtain ⟨w, hw⟩ := ArcTri.hasTri_containing_edge hvT hTpos h
      exact ⟨w, by rcases hw with x | x | x | x | x | x <;> tauto⟩
  obtain ⟨p, q, r, _, hv1, hb1, _, hcr, hle, hp, hq, hr⟩ := globalConvex_unordTri hH hvT hlcT hw
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hquad := quad_cross2D_pos_of_cyc hH (by simpa using hv) (by simpa using ha)
    (by simpa using hb) (by simpa using hu) hcyc'
  rw [← g v hv, ← g a ha, ← g b hb, ← g u hu] at hquad
  have hne : orient3D H[v]! H[a]! H[b]! H[u]! ≠ (0, 0) := by
    rw [g v hv, g a ha, g b hb, g u hu]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hv) (by simpa using ha)
      (by simpa using hb) (by simpa using hu)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  have hdead : ¬ lexPos (orient3D H[v]! H[a]! H[b]! H[u]!) := by
    have hsw : orient3D H[v]! H[a]! H[b]! H[u]! =
        (-(orient3D H[u]! H[v]! H[a]! H[b]!).1, -(orient3D H[u]! H[v]! H[a]! H[b]!).2) := by
      simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
    rw [hsw]; rcases hbeat with x | ⟨x, y⟩ <;> rintro (z | ⟨z, w⟩) <;> linarith
  have hv_eq : planeValLex H[p]! H[q]! H[r]! H[v]! = zLex H[v]! := by
    rcases hv1 with rfl | rfl | rfl <;> assumption
  have hb_eq : planeValLex H[p]! H[q]! H[r]! H[b]! = zLex H[b]! := by
    rcases hb1 with rfl | rfl | rfl <;> assumption
  exact crossing_edge_dead hcr hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hne hdead
    hv_eq hb_eq (hle a ha) (hle u hu)

/-- **Unimodality Lemma (`p1_unimodal`)**: if `(u, v, a, b, c)` is in CCW order with
`u, a, b, c ∈ P₁` and `(u, b)` is an edge of `T₁`, then we cannot have BOTH `a` beating `b`
AND `c` beating `b` on bridge `(u, v)`. -/
theorem p1_unimodal {H H_sub : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hSub : IsLowerLeftConvexChain H_sub.toList)
    {orig : Array ℕ} (hsz : H_sub.size = orig.size)
    (heq : ∀ k (hk : k < orig.size), H_sub[k]! = H[orig[k]]!)
    (hbnd : ∀ k (hk : k < orig.size), orig[k] < H.size)
    {T_sub : ArcTri} (hvS : T_sub.Valid H_sub.size 0 (H_sub.size - 1))
    (hlcS : T_sub.LocallyConvex H_sub)
    {u' a' b' c' v : ℕ} (hu' : u' < orig.size) (ha' : a' < orig.size)
    (hb' : b' < orig.size) (hc' : c' < orig.size) (hv : v < H.size)
    (huv : orig[u'] ≠ v)
    (h1 : ccwRank H.size orig[u'] v < ccwRank H.size orig[u'] orig[a'])
    (h2 : ccwRank H.size orig[u'] orig[a'] < ccwRank H.size orig[u'] orig[b'])
    (h3 : ccwRank H.size orig[u'] orig[b'] < ccwRank H.size orig[u'] orig[c'])
    (hE : T_sub.HasUndirEdge u' b')
    (hab : bridgeBeat H orig[u'] v orig[a'] orig[b'])
    (hcb : bridgeBeat H orig[u'] v orig[c'] orig[b']) : False := by
  set u := orig[u']; set a := orig[a']; set b := orig[b']; set c := orig[c']
  have hu : u < H.size := hbnd u' hu'
  have ha : a < H.size := hbnd a' ha'
  have hb : b < H.size := hbnd b' hb'
  have hc : c < H.size := hbnd c' hc'
  have hcyc_uabc : (u < a ∧ a < b ∧ b < c) ∨ (a < b ∧ b < c ∧ c < u) ∨
      (b < c ∧ c < u ∧ u < a) ∨ (c < u ∧ u < a ∧ a < b) := by
    have hq1 := ccwRank_lt_quad hu hv ha hb huv h1 h2
    have hq2 := ccwRank_lt_quad hu hv hb hc huv (lt_trans h1 h2) h3
    omega
  have hSpos : T_sub.numTris > 0 := by
    have := ArcTri.numTris_eq hvS
    have hne1 : u' ≠ a' := fun h ↦ by subst h; omega
    have hne2 : u' ≠ b' := fun h ↦ by subst h; omega
    have hne3 : a' ≠ b' := fun h ↦ by subst h; omega
    omega
  obtain ⟨w, hw⟩ : ∃ w, T_sub.HasUnordTri u' b' w := by
    rcases hE with h | h
    · exact ArcTri.hasTri_containing_edge hvS hSpos h
    · obtain ⟨w, hw⟩ := ArcTri.hasTri_containing_edge hvS hSpos h
      exact ⟨w, by rcases hw with x | x | x | x | x | x <;> tauto⟩
  obtain ⟨p, q, r, _, hu1, hb1, _, hcrS, hleS, hp, hq, hr⟩ :=
    globalConvex_unordTri hSub hvS hlcS hw
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hquad := quad_cross2D_pos_of_cyc hH (by simpa using hu) (by simpa using ha)
    (by simpa using hb) (by simpa using hc) hcyc_uabc
  rw [← g u hu, ← g a ha, ← g b hb, ← g c hc] at hquad
  -- Since `(u', b')` is an edge of `T_sub`, `lexPos (orient3D H[u]! H[a]! H[b]! H[c]!)`!
  have hne_uabc : orient3D H[u]! H[a]! H[b]! H[c]! ≠ (0, 0) := by
    rw [g u hu, g a ha, g b hb, g c hc]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hu) (by simpa using ha)
      (by simpa using hb) (by simpa using hc)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  have hpos_uabc : lexPos (orient3D H[u]! H[a]! H[b]! H[c]!) := by
    by_contra hnot
    have hu_eq : planeValLex H_sub[p]! H_sub[q]! H_sub[r]! H[u]! = zLex H[u]! := by
      rw [← heq u' hu']; rcases hu1 with rfl | rfl | rfl <;> assumption
    have hb_eq : planeValLex H_sub[p]! H_sub[q]! H_sub[r]! H[b]! = zLex H[b]! := by
      rw [← heq b' hb']; rcases hb1 with rfl | rfl | rfl <;> assumption
    exact crossing_edge_dead hcrS hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hne_uabc hnot
      hu_eq hb_eq
      (by rw [← heq a' ha']; exact hleS a' (by omega))
      (by rw [← heq c' hc']; exact hleS c' (by omega))
  -- Now contradict `hpos_uabc` using plane `π_b = planeVal H[u]! H[v]! H[b]!`:
  have hub_ne : u ≠ b := by
    rcases hcyc_uabc with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hcr_uvb : 0 < cross2D H[u]! H[v]! H[b]! :=
    cross2D_pos_of_ccwRank hH hu hv hb huv hub_ne (lt_trans h1 h2)
  have hne_ba : orient3D H[u]! H[v]! H[b]! H[a]! ≠ (0, 0) := by
    intro h0; rw [bridgeBeat, orient3D_swap34, h0] at hab; simp [lexPos_iff] at hab
  have hne_bc : orient3D H[u]! H[v]! H[b]! H[c]! ≠ (0, 0) := by
    intro h0; rw [bridgeBeat, orient3D_swap34, h0] at hcb; simp [lexPos_iff] at hcb
  have hza : lexLt (zLex H[a]!) (planeValLex H[u]! H[v]! H[b]! H[a]!) :=
    (inCavity_iff_zLex_lt hcr_uvb hne_ba).mp (bridgeBeat_asym hab)
  have hzc : lexLt (zLex H[c]!) (planeValLex H[u]! H[v]! H[b]! H[c]!) :=
    (inCavity_iff_zLex_lt hcr_uvb hne_bc).mp (bridgeBeat_asym hcb)
  exact crossing_cavity_disjoint hcr_uvb hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hpos_uabc
    (by simp [planeValLex_eq, zLex_eq, planeVal_self1, lexLe_iff])
    (by simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr_uvb.ne', lexLe_iff])
    hza hzc

/-- **Symmetric Unimodality Lemma (`p2_unimodal`)**: if `a, b, c ∈ P₂` appear in increasing
`cwRank` order after `u` around `v` and `(v, b)` is an edge of `T₂`, then we cannot have BOTH
`a` beating `b` AND `c` beating `b` on bridge `(u, v)`. -/
theorem p2_unimodal {H H_sub : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hSub : IsLowerLeftConvexChain H_sub.toList)
    {orig : Array ℕ} (hsz : H_sub.size = orig.size)
    (heq : ∀ k (hk : k < orig.size), H_sub[k]! = H[orig[k]]!)
    (hbnd : ∀ k (hk : k < orig.size), orig[k] < H.size)
    {T_sub : ArcTri} (hvS : T_sub.Valid H_sub.size 0 (H_sub.size - 1))
    (hlcS : T_sub.LocallyConvex H_sub)
    {v' a' b' c' u : ℕ} (hv' : v' < orig.size) (ha' : a' < orig.size)
    (hb' : b' < orig.size) (hc' : c' < orig.size) (hu : u < H.size)
    (huv : u ≠ orig[v'])
    (h1 : cwRank H.size orig[v'] u < cwRank H.size orig[v'] orig[a'])
    (h2 : cwRank H.size orig[v'] orig[a'] < cwRank H.size orig[v'] orig[b'])
    (h3 : cwRank H.size orig[v'] orig[b'] < cwRank H.size orig[v'] orig[c'])
    (hE : T_sub.HasUndirEdge v' b')
    (hab : bridgeBeat H u orig[v'] orig[a'] orig[b'])
    (hcb : bridgeBeat H u orig[v'] orig[c'] orig[b']) : False := by
  set v := orig[v']; set a := orig[a']; set b := orig[b']; set c := orig[c']
  have hv : v < H.size := hbnd v' hv'
  have ha : a < H.size := hbnd a' ha'
  have hb : b < H.size := hbnd b' hb'
  have hc : c < H.size := hbnd c' hc'
  -- In CCW order around `H`, `(v, c, b, a)` is in strict CCW cyclic order!
  have hcyc_vcba : (v < c ∧ c < b ∧ b < a) ∨ (c < b ∧ b < a ∧ a < v) ∨
      (b < a ∧ a < v ∧ v < c) ∨ (a < v ∧ v < c ∧ c < b) := by
    have hq1 := cwRank_lt_quad hu hv ha hb huv h1 h2
    have hq2 := cwRank_lt_quad hu hv hb hc huv (lt_trans h1 h2) h3
    omega
  have hSpos : T_sub.numTris > 0 := by
    have := ArcTri.numTris_eq hvS
    have hne1 : v' ≠ a' := fun h ↦ by subst h; omega
    have hne2 : v' ≠ b' := fun h ↦ by subst h; omega
    have hne3 : a' ≠ b' := fun h ↦ by subst h; omega
    omega
  obtain ⟨w, hw⟩ : ∃ w, T_sub.HasUnordTri v' b' w := by
    rcases hE with h | h
    · exact ArcTri.hasTri_containing_edge hvS hSpos h
    · obtain ⟨w, hw⟩ := ArcTri.hasTri_containing_edge hvS hSpos h
      exact ⟨w, by rcases hw with x | x | x | x | x | x <;> tauto⟩
  obtain ⟨p, q, r, _, hv1, hb1, _, hcrS, hleS, hp, hq, hr⟩ :=
    globalConvex_unordTri hSub hvS hlcS hw
  have g : ∀ k (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) := fun k hk ↦ by simp [hk]
  have hquad := quad_cross2D_pos_of_cyc hH (by simpa using hv) (by simpa using hc)
    (by simpa using hb) (by simpa using ha) hcyc_vcba
  rw [← g v hv, ← g c hc, ← g b hb, ← g a ha] at hquad
  have hne_vcba : orient3D H[v]! H[c]! H[b]! H[a]! ≠ (0, 0) := by
    rw [g v hv, g c hc, g b hb, g a ha]
    exact orient3D_ne_zero_of_distinct hH (by simpa using hv) (by simpa using hc)
      (by simpa using hb) (by simpa using ha)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
      (by rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)
  have hpos_vcba : lexPos (orient3D H[v]! H[c]! H[b]! H[a]!) := by
    by_contra hnot
    have hv_eq : planeValLex H_sub[p]! H_sub[q]! H_sub[r]! H[v]! = zLex H[v]! := by
      rw [← heq v' hv']; rcases hv1 with rfl | rfl | rfl <;> assumption
    have hb_eq : planeValLex H_sub[p]! H_sub[q]! H_sub[r]! H[b]! = zLex H[b]! := by
      rw [← heq b' hb']; rcases hb1 with rfl | rfl | rfl <;> assumption
    exact crossing_edge_dead hcrS hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hne_vcba hnot
      hv_eq hb_eq
      (by rw [← heq c' hc']; exact hleS c' (by omega))
      (by rw [← heq a' ha']; exact hleS a' (by omega))
  have hvb_ne : v ≠ b := by
    rcases hcyc_vcba with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hub_ne : u ≠ b := by
    have := cwRank_lt_quad hu hv ha hb huv h1 h2
    rcases this with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hcr_uvb : 0 < cross2D H[u]! H[v]! H[b]! :=
    cross2D_pos_of_ccwRank hH hu hv hb huv hub_ne
      ((ccwRank_lt_iff_cwRank_lt hu hv hb huv hub_ne hvb_ne).mpr (lt_trans h1 h2))
  have hne_ba : orient3D H[u]! H[v]! H[b]! H[a]! ≠ (0, 0) := by
    intro h0; rw [bridgeBeat, orient3D_swap34, h0] at hab; simp [lexPos_iff] at hab
  have hne_bc : orient3D H[u]! H[v]! H[b]! H[c]! ≠ (0, 0) := by
    intro h0; rw [bridgeBeat, orient3D_swap34, h0] at hcb; simp [lexPos_iff] at hcb
  have hza : lexLt (zLex H[a]!) (planeValLex H[u]! H[v]! H[b]! H[a]!) :=
    (inCavity_iff_zLex_lt hcr_uvb hne_ba).mp (bridgeBeat_asym hab)
  have hzc : lexLt (zLex H[c]!) (planeValLex H[u]! H[v]! H[b]! H[c]!) :=
    (inCavity_iff_zLex_lt hcr_uvb hne_bc).mp (bridgeBeat_asym hcb)
  exact crossing_cavity_disjoint hcr_uvb hquad.1 hquad.2.1 hquad.2.2.1 hquad.2.2.2 hpos_vcba
    (by simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr_uvb.ne', lexLe_iff])
    (by simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr_uvb.ne', lexLe_iff])
    hzc hza

/-! ### Section 5: Unique left triangle of a bridge `(u, v)` in `T_true` -/

/-- Every edge `(u, v)` of `T_true` with `ccwRank H.size u v < H.size - 1` (not an exit boundary
edge `u = v + 1`) has a unique triangle `{u, v, w*}` of `T_true` on its left (`w* ∈ (v, u)_CCW`),
and `w*` beats every other `x ∈ (v, u)_CCW` under `bridgeBeat H u v`. -/
theorem true_left_tri_of_bridge {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    {u v : ℕ} (hu : u < H.size) (hv : v < H.size) (huv : u ≠ v)
    (hE : T_true.HasUndirEdge u v) (hnot_exit : ccwRank H.size u v < H.size - 1) :
    ∃ w, w < H.size ∧ w ≠ u ∧ w ≠ v ∧
      ccwRank H.size u v < ccwRank H.size u w ∧
      T_true.HasUnordTri u v w ∧
      T_true.HasUndirEdge u w ∧ T_true.HasUndirEdge v w ∧
      (∀ x < H.size, x ≠ u → x ≠ v → x ≠ w →
        ccwRank H.size u v < ccwRank H.size u x → bridgeBeat H u v w x) := by
  -- Helper: find the triangle of `t` on the left of `(u, v)` by induction on `t`:
  -- Case 1: `u < v` (`(v, u)_CCW = (v, n-1] ∪ [0, u)` — i.e., OUTSIDE `(u, v)`!):
  --   Since `u < v` and `ccwRank n u v = v - u < n - 1`, NOT `(u = 0 ∧ v = n - 1)`, so `(u, v)`
  --   is strictly below the root of `T_true`, so it has a parent triangle `(a,u,v)` or `(u,v,c)`.
  -- Case 2: `v < u` (`(v, u)_CCW = (v, u)` — i.e., STRICTLY INSIDE `(v, u)`!):
  --   Since `v < u` and `ccwRank n u v = v + n - u < n - 1`, `v + 1 < u`, so the subtree of
  --   `T_true` with base `(v, u)` is `.tri v w u _ _`, giving `w ∈ (v, u)`!
  have hex : ∃ w, w < H.size ∧ w ≠ u ∧ w ≠ v ∧
      ccwRank H.size u v < ccwRank H.size u w ∧ T_true.HasUnordTri u v w := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · -- `u < v`, not `(u = 0 ∧ v = n - 1)`:
      have hne_root : ¬(u = 0 ∧ v = H.size - 1) := by
        simp only [ccwRank_eq hu hv, hlt.le, ↓reduceIte] at hnot_exit; omega
      have hE' : T_true.HasEdge u v := by
        rcases hE with h | h
        · exact h
        · have := ArcTri.hasEdge_bounds hvT h; omega
      have hup : ∀ (t : ArcTri) {l r : ℕ}, t.Valid H.size l r →
          t.HasEdge u v → ¬(u = l ∧ v = r) →
          ∃ w, w < H.size ∧ (w < u ∨ v < w) ∧ t.HasUnordTri u v w := by
        intro t
        induction t with
        | edge l' r' => rintro l r ⟨rfl, rfl, _, _⟩ ⟨rfl, rfl⟩ hne; exact (hne ⟨rfl, rfl⟩).elim
        | tri l' m' r' L R ihL ihR =>
          rintro l r ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩ (⟨rfl, rfl⟩ | hL | hR) hne
          · exact (hne ⟨rfl, rfl⟩).elim
          · by_cases h1 : u = l' ∧ v = m'
            · exact ⟨r', hrk, Or.inr (by omega), Or.inl (Or.inl ⟨h1.1, h1.2, rfl⟩)⟩
            · obtain ⟨w, hwk, hwo, hwt⟩ := ihL hvL hL h1
              exact ⟨w, hwk, hwo, by rcases hwt with x | x | x | x | x | x <;>
                simp [ArcTri.HasUnordTri, ArcTri.hasTri_tri, x]⟩
          · by_cases h1 : u = m' ∧ v = r'
            · exact ⟨l', by omega, Or.inl (by omega),
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, h1.1, h1.2⟩)))))⟩
            · obtain ⟨w, hwk, hwo, hwt⟩ := ihR hvR hR h1
              exact ⟨w, hwk, hwo, by rcases hwt with x | x | x | x | x | x <;>
                simp [ArcTri.HasUnordTri, ArcTri.hasTri_tri, x]⟩
      obtain ⟨w, hwk, hwo, hwt⟩ := hup T_true hvT hE' hne_root
      refine ⟨w, hwk, by omega, by omega, ?_, hwt⟩
      rw [ccwRank_lt_iff_cyc3 hu hv hwk huv (by omega)]; omega
    · -- `v < u` and `v + 1 < u`:
      have hv1 : v + 1 < u := by
        simp only [ccwRank_eq hu hv, show ¬ u ≤ v by omega, ↓reduceIte] at hnot_exit; omega
      have hE' : T_true.HasEdge v u := by
        rcases hE with h | h
        · have := ArcTri.hasEdge_bounds hvT h; omega
        · exact h
      have hdn : ∀ (t : ArcTri) {l r : ℕ}, t.Valid H.size l r → t.HasEdge v u →
          ∃ w, v < w ∧ w < u ∧ t.HasTri v w u := by
        intro t
        induction t with
        | edge l' r' => rintro l r ⟨rfl, rfl, h1, _⟩ ⟨rfl, rfl⟩; omega
        | tri l' m' r' L R ihL ihR =>
          rintro l r ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩ (⟨rfl, rfl⟩ | hL | hR)
          · exact ⟨m', hlm, hmr, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · obtain ⟨w, h1, h2, ht⟩ := ihL hvL hL; exact ⟨w, h1, h2, Or.inr (Or.inl ht)⟩
          · obtain ⟨w, h1, h2, ht⟩ := ihR hvR hR; exact ⟨w, h1, h2, Or.inr (Or.inr ht)⟩
      obtain ⟨w, h1, h2, hwt⟩ := hdn T_true hvT hE'
      refine ⟨w, by omega, by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inl hwt)))⟩
      rw [ccwRank_lt_iff_cyc3 hu hv (by omega) huv (by omega)]; omega
  obtain ⟨w, hwk, hwu, hwv, hrank, htri⟩ := hex
  have hcyc : (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v) :=
    (ccwRank_lt_iff_cyc3 hu hv hwk huv hwu.symm).mp hrank
  have hsorted : T_true.HasTri u v w ∨ T_true.HasTri v w u ∨ T_true.HasTri w u v := by
    rcases htri with h | h | h | h | h | h
    · exact Or.inl h
    · have := ArcTri.hasTri_bounds hvT h; omega
    · have := ArcTri.hasTri_bounds hvT h; omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have := ArcTri.hasTri_bounds hvT h; omega
  have hedges : T_true.HasUndirEdge u w ∧ T_true.HasUndirEdge v w := by
    rcases hsorted with h | h | h
    · obtain ⟨_, h2, h3⟩ := ArcTri.hasEdge_of_hasTri hvT h; exact ⟨Or.inl h3, Or.inl h2⟩
    · obtain ⟨h1, h2, _⟩ := ArcTri.hasEdge_of_hasTri hvT h; exact ⟨Or.inr h2, Or.inl h1⟩
    · obtain ⟨h1, _, h3⟩ := ArcTri.hasEdge_of_hasTri hvT h; exact ⟨Or.inr h1, Or.inr h3⟩
  refine ⟨w, hwk, hwu, hwv, hrank, htri, hedges.1, hedges.2, ?_⟩
  intro x hxk hxu hxv hxw _
  rcases hsorted with h | h | h
  · exact ArcTri.globalConvex hH hvT hlcT h hxk hxu hxv hxw
  · have := ArcTri.globalConvex hH hvT hlcT h hxk hxv hxw hxu
    rwa [orient3D_cyc] at this
  · have := ArcTri.globalConvex hH hvT hlcT h hxk hxw hxu hxv
    rwa [orient3D_cyc, orient3D_cyc] at this

end

end Papers.arxiv_2007_08123
