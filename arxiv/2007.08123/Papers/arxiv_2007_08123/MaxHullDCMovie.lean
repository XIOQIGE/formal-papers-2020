module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCGeom
public import Papers.arxiv_2007_08123.ChewHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Kinetic Movie Algebra, Surjectivity Transfer, and Face-Count Bounds for Chan (2003)

Provides two core pillars for Chan's (2003) deterministic `O(k log k)` 3D lower-hull algorithm
(`MaxHullDC.lean`, used in **Lemma 1**, `RigidHull.lean`):

1. **Surjectivity & `IsPerturbedLowerHull` transfer (`isPerturbedLowerHull_of_valid_complete`)**:
   Every valid finite lower-hull face of `R` appears (up to cyclic rotation) in any valid spherical
   triangulation `SphereTriValid R (Finset.range R.size) st` (via the centroid ray and
   `sphereTriValid_exists_star_cone_containing_ray` + `openTri_disjoint_of_globalMax`). Hence any
   duplicate-free array `tris` whose entries are exactly the valid lower-hull faces of `R`
   inherits `IsPerturbedLowerHull R tris` directly from the reference triangulation
   `chewMaxDualTriM R (Equiv.refl (Fin R.size))`, and every subset `S` has at most `3 * S.card`
   valid lower-hull faces (`validLowerHullFaces_card_le`).
2. **Kinetic lower-hull movie algebra (`HullMovieEvent`, `applyEventToList`, `IsLinkedList`,
   `IsExactMovie`)**: proves exact correspondence between array doubly-linked lists `(prev, next)`
   and sorted lists `H`, bridge-splitting list identities for all 8 merge transitions, and
   completeness of any exact kinetic movie (`isExactMovie_complete`).

## Main definitions
* `HullMovieEvent`, `insertAfter`, `applyEventToList`, `applyEventLinks`
* `IsLinkedList`, `applyPrefix`, `IsExactMovie`

## Main results
* `sphereTriValid_surj_finFaces`, `isPerturbedLowerHull_of_valid_complete`,
  `validLowerHullFaces_card_le`
* `applyEventLinks_preserves_linked`, `isExactMovie_complete`, `isExactMovie_length_le`
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: Surjectivity of `SphereTriValid` and `IsPerturbedLowerHull` transfer -/

/-- Every valid finite lower-hull face `(a, b, c)` of `R` appears (up to cyclic rotation) as an
alive face in any `SphereTriValid R (Finset.range R.size) st`. -/
theorem sphereTriValid_surj_finFaces {R : Array Point2D} {st : SphereTri}
    (hV : SphereTriValid R (Finset.range R.size) st)
    {a b c : ℕ} (ha : a < R.size) (hb : b < R.size) (hc : c < R.size)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h2 : lexPos2 (cross2DMax R[a]! R[b]! R[c]!))
    (h3 : ∀ m < R.size, m ≠ a → m ≠ b → m ≠ c → lexPos4 (orientMax R[a]! R[b]! R[c]! R[m]!)) :
    ∃ f < st.faces.size, st.alive[f]! = true ∧ triCycEq (a, b, c) st.faces[f]! := by
  classical
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ := exists_eps_realizing_lex R
    (fun i j hi hj hne ↦ maximalChain_x_inj hV.1 hi hj hne) one_pos
  let P : ℕ → Point2D := fun i ↦ dual2DEps ε₁ R[i]!
  let L3 : ℕ → Point2D × ℝ := fun i ↦ lift3DEps ε₁ ε₂ R[i]!
  have hccw_abc : 0 < cross2D (P a) (P b) (P c) := (h2D a b c ha hb hc hab hbc hca).2.mpr h2
  -- Centroid `Q` of `△(P a, P b, P c)`:
  let Q : Point2D := (((P a).1 + (P b).1 + (P c).1) / 3, ((P a).2 + (P b).2 + (P c).2) / 3)
  have hQne : Q ≠ P a := by
    intro heq
    have h1 : (P b).1 + (P c).1 = 2 * (P a).1 := by
      have := congrArg Prod.fst heq; dsimp only [Q] at this; linarith
    have h2' : (P b).2 + (P c).2 = 2 * (P a).2 := by
      have := congrArg Prod.snd heq; dsimp only [Q] at this; linarith
    have hzero : cross2D (P a) (P b) (P c) = 0 := by
      simp only [cross2D_eq]
      have hx : (P c).1 - (P a).1 = -((P b).1 - (P a).1) := by linarith
      have hy : (P c).2 - (P a).2 = -((P b).2 - (P a).2) := by linarith
      rw [hx, hy]; ring
    linarith
  have hcross_Q : ∀ u : Point2D,
      cross2D (P a) u Q = (cross2D (P a) u (P b) + cross2D (P a) u (P c)) / 3 := fun u ↦ by
    simp only [cross2D_eq, Q]; ring
  have hinf_out : ∀ f ∈ vertStarSet st a, st.faces[f]!.2.2 = R.size → st.faces[f]!.1 = a →
      cross2D (P a) (P st.faces[f]!.2.1) Q < 0 := by
    intro f hf hinf hfa
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
    have hal := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hsp := hV.2.2.2.2.2.2.1 f hlt hal
    have hinf_f := hsp.2.2.2.resolve_left (fun h ↦ by have := Finset.mem_range.mp h.2.2.1; omega)
    set u := st.faces[f]!.2.1
    have hu : u < R.size := Finset.mem_range.mp hinf_f.2.1
    have hau : a ≠ u := hfa ▸ hsp.1
    have hle_m : ∀ m < R.size, m ≠ a → cross2D (P a) (P u) (P m) ≤ 0 := fun m hm hma ↦ by
      by_cases hmu : m = u
      · rw [hmu]; simp only [cross2D_eq]; linarith
      · have hpos := (h2D u a m hu ha hm hau.symm hma.symm hmu).2.mpr
          (by have := hinf_f.2.2.2 m (Finset.mem_range.mpr hm) (by rw [hfa]; exact hma) hmu
              rwa [hfa] at this)
        have hanti : cross2D (P a) (P u) (P m) = -cross2D (P u) (P a) (P m) := by
          simp only [cross2D_eq]; ring
        linarith
    have hlt_m : ∀ m < R.size, m ≠ a → m ≠ u → cross2D (P a) (P u) (P m) < 0 :=
      fun m hm hma hmu ↦ by
      have hpos := (h2D u a m hu ha hm hau.symm hma.symm hmu).2.mpr
        (by have := hinf_f.2.2.2 m (Finset.mem_range.mpr hm) (by rw [hfa]; exact hma) hmu
            rwa [hfa] at this)
      have hanti : cross2D (P a) (P u) (P m) = -cross2D (P u) (P a) (P m) := by
        simp only [cross2D_eq]; ring
      linarith
    rw [hcross_Q]
    by_cases hbu : b = u
    · have hcu : c ≠ u := fun h ↦ hbc (hbu.trans h.symm)
      linarith [hle_m b hb hab.symm, hlt_m c hc hca hcu]
    · linarith [hlt_m b hb hab.symm hbu, hle_m c hc hca]
  have hinf_in : ∀ f ∈ vertStarSet st a, st.faces[f]!.2.2 = R.size → st.faces[f]!.2.1 = a →
      0 ≤ cross2D (P a) (P st.faces[f]!.1) Q := by
    intro f hf hinf hfa
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
    have hal := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have hsp := hV.2.2.2.2.2.2.1 f hlt hal
    have hinf_f := hsp.2.2.2.resolve_left (fun h ↦ by have := Finset.mem_range.mp h.2.2.1; omega)
    set u := st.faces[f]!.1
    have hu : u < R.size := Finset.mem_range.mp hinf_f.1
    have hua : u ≠ a := hfa ▸ hsp.1
    have hge_m : ∀ m < R.size, m ≠ a → 0 ≤ cross2D (P a) (P u) (P m) := fun m hm hma ↦ by
      by_cases hmu : m = u
      · rw [hmu]; simp only [cross2D_eq]; linarith
      · have hinf_m := hinf_f.2.2.2 m (Finset.mem_range.mpr hm) hmu (by rw [hfa]; exact hma)
        rw [hfa] at hinf_m
        exact ((h2D a u m ha hu hm hua.symm (Ne.symm hmu) hma).2.mpr hinf_m).le
    rw [hcross_Q]
    linarith [hge_m b hb hab.symm, hge_m c hc hca]
  obtain ⟨f, hf, hfin_f, s, hs, hvs, hcone1, hcone2⟩ :=
    sphereTriValid_exists_star_cone_containing_ray hV h2D h3D (Finset.mem_range.mpr ha) hQne
      hinf_out hinf_in
  have hf_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
  have hf_al := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
  have hsp := hV.2.2.2.2.2.2.1 f hf_lt hf_al
  have hfin := hsp.2.2.2.resolve_right (fun h ↦ by omega)
  set u := triVert st.faces[f]! ((s + 1) % 3)
  set w := triVert st.faces[f]! ((s + 2) % 3)
  have hcyc_f : triCycEq (a, u, w) st.faces[f]! := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl
    · simp only [u, w, triVert_eq, ← hvs] at *; exact Or.inl rfl
    · simp only [u, w, triVert_eq, ← hvs] at *; exact Or.inr (Or.inl rfl)
    · simp only [u, w, triVert_eq, ← hvs] at *; exact Or.inr (Or.inr rfl)
  -- `△(P a, P u, P w)` has positive area and global lower-hull optimality:
  have hu_lt : u < R.size := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl <;>
      simp only [u, triVert_eq] <;> [exact Finset.mem_range.mp hfin.2.1;
        exact Finset.mem_range.mp hfin.2.2.1; exact Finset.mem_range.mp hfin.1]
  have hw_lt : w < R.size := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl <;>
      simp only [w, triVert_eq] <;> [exact Finset.mem_range.mp hfin.2.2.1;
        exact Finset.mem_range.mp hfin.1; exact Finset.mem_range.mp hfin.2.1]
  have hau_ne : a ≠ u := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl <;>
      simp only [u, ← hvs, triVert_eq] <;> [exact hsp.1; exact hsp.2.1; exact hsp.2.2.1]
  have huw_ne : u ≠ w := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl <;>
      simp only [u, w, triVert_eq] <;> [exact hsp.2.1; exact hsp.2.2.1; exact hsp.1]
  have hwa_ne : w ≠ a := by
    have h3s : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h3s with rfl | rfl | rfl <;>
      simp only [w, ← hvs, triVert_eq] <;> [exact hsp.2.2.1; exact hsp.1; exact hsp.2.1]
  have hccw_auw : 0 < cross2D (P a) (P u) (P w) := by
    have h0 := (h2D _ _ _ (Finset.mem_range.mp hfin.1) (Finset.mem_range.mp hfin.2.1)
      (Finset.mem_range.mp hfin.2.2.1) hsp.1 hsp.2.1 hsp.2.2.1).2.mpr hfin.2.2.2.1
    rcases hcyc_f with h | h | h
    · rwa [show st.faces[f]!.1 = a from (congrArg Prod.fst h).symm,
        show st.faces[f]!.2.1 = u from (congrArg (fun x ↦ x.2.1) h).symm,
        show st.faces[f]!.2.2 = w from (congrArg (fun x ↦ x.2.2) h).symm] at h0
    · rw [show a = st.faces[f]!.2.1 from congrArg Prod.fst h,
        show u = st.faces[f]!.2.2 from congrArg (fun x ↦ x.2.1) h,
        show w = st.faces[f]!.1 from congrArg (fun x ↦ x.2.2) h, ← cross2D_cyc]; exact h0
    · rw [show a = st.faces[f]!.2.2 from congrArg Prod.fst h,
        show u = st.faces[f]!.1 from congrArg (fun x ↦ x.2.1) h,
        show w = st.faces[f]!.2.1 from congrArg (fun x ↦ x.2.2) h, cross2D_cyc]; exact h0
  -- Show `OpenTri (P a) (P b) (P c)` and `OpenTri (P a) (P u) (P w)` MUST intersect!
  have hinter : (OpenTri (P a) (P b) (P c) ∩ OpenTri (P a) (P u) (P w)).Nonempty := by
    set D := cross2D (P a) (P u) (P w)
    set α := cross2D (P a) Q (P w) / D
    set β := cross2D (P a) (P u) Q / D
    have hα0 : 0 ≤ α := div_nonneg hcone2 hccw_auw.le
    have hβ0 : 0 ≤ β := div_nonneg hcone1 hccw_auw.le
    have hDne : D ≠ 0 := ne_of_gt hccw_auw
    have hQ_eq1 : Q.1 - (P a).1 = α * ((P u).1 - (P a).1) + β * ((P w).1 - (P a).1) := by
      simp only [α, β]; field_simp [hDne]; simp only [D, cross2D_eq]; ring
    have hQ_eq2 : Q.2 - (P a).2 = α * ((P u).2 - (P a).2) + β * ((P w).2 - (P a).2) := by
      simp only [α, β]; field_simp [hDne]; simp only [D, cross2D_eq]; ring
    set t₀ := min (1 / 2 : ℝ) (1 / (2 * (α + β + 1)))
    have ht0_pos : 0 < t₀ := lt_min (by norm_num) (div_pos one_pos (by linarith))
    have ht0_half : t₀ ≤ 1 / 2 := min_le_left ..
    have ht0_ab : t₀ * (α + β) < 1 / 2 := by
      have hle : t₀ ≤ 1 / (2 * (α + β + 1)) := min_le_right ..
      have hden : 0 < 2 * (α + β + 1) := by linarith
      have hmul : t₀ * (2 * (α + β + 1)) ≤ 1 := (le_div_iff₀ hden).mp hle
      nlinarith
    let X : Point2D := ((P a).1 + t₀ * (Q.1 - (P a).1), (P a).2 + t₀ * (Q.2 - (P a).2))
    let C2 : Point2D := (((P a).1 + (P u).1 + (P w).1) / 3, ((P a).2 + (P u).2 + (P w).2) / 3)
    -- `X` lies strictly inside `OpenTri (P a) (P b) (P c)`:
    have hX1 : 0 < cross2D (P a) (P b) X := by
      have h : cross2D (P a) (P b) X = (t₀ / 3) * cross2D (P a) (P b) (P c) := by
        simp only [X, Q, cross2D_eq]; ring
      rw [h]; exact mul_pos (by linarith) hccw_abc
    have hX2 : 0 < cross2D (P b) (P c) X := by
      have h : cross2D (P b) (P c) X = (1 - 2 * t₀ / 3) * cross2D (P a) (P b) (P c) := by
        simp only [X, Q, cross2D_eq]; ring
      rw [h]; exact mul_pos (by linarith) hccw_abc
    have hX3 : 0 < cross2D (P c) (P a) X := by
      have h : cross2D (P c) (P a) X = (t₀ / 3) * cross2D (P a) (P b) (P c) := by
        simp only [X, Q, cross2D_eq]; ring
      rw [h]; exact mul_pos (by linarith) hccw_abc
    -- Pick tiny `η ∈ (0, 1/2)` so `X' = (1 - η) X + η C2` lies in BOTH open triangles!
    set M := 1 + |cross2D (P a) (P b) C2| + |cross2D (P b) (P c) C2| + |cross2D (P c) (P a) C2|
    set hX1_val := cross2D (P a) (P b) X / (2 * M)
    set hX2_val := cross2D (P b) (P c) X / (2 * M)
    set hX3_val := cross2D (P c) (P a) X / (2 * M)
    set η := min (1 / 2 : ℝ) (min (min hX1_val (min hX2_val hX3_val)) 1)
    have hM_pos : 0 < M := by positivity
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (lt_min (div_pos hX1 (by linarith))
      (lt_min (div_pos hX2 (by linarith)) (div_pos hX3 (by linarith)))) one_pos)
    have hη_half : η ≤ 1 / 2 := min_le_left ..
    let X' : Point2D := ((1 - η) * X.1 + η * C2.1, (1 - η) * X.2 + η * C2.2)
    have hlin : ∀ p q : Point2D, cross2D p q X' =
        (1 - η) * cross2D p q X + η * cross2D p q C2 := fun p q ↦ by
      simp only [X', cross2D_eq]; ring
    have hη1 : η * |cross2D (P a) (P b) C2| < (1 - η) * cross2D (P a) (P b) X := by
      have hle : η ≤ cross2D (P a) (P b) X / (2 * M) :=
        le_trans (min_le_right ..) (le_trans (min_le_left ..) (min_le_left ..))
      have hmul : η * (2 * M) ≤ cross2D (P a) (P b) X := (le_div_iff₀ (by linarith)).mp hle
      have hltM : |cross2D (P a) (P b) C2| < M := by
        dsimp only [M]; linarith [abs_nonneg (cross2D (P b) (P c) C2),
          abs_nonneg (cross2D (P c) (P a) C2)]
      have h1 : η * |cross2D (P a) (P b) C2| < η * M := mul_lt_mul_of_pos_left hltM hη_pos
      have h2 : (1 / 2 : ℝ) * cross2D (P a) (P b) X ≤ (1 - η) * cross2D (P a) (P b) X :=
        mul_le_mul_of_nonneg_right (by linarith [hη_half]) hX1.le
      linarith
    have hη2 : η * |cross2D (P b) (P c) C2| < (1 - η) * cross2D (P b) (P c) X := by
      have hle : η ≤ cross2D (P b) (P c) X / (2 * M) :=
        le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_left ..)))
      have hmul : η * (2 * M) ≤ cross2D (P b) (P c) X := (le_div_iff₀ (by linarith)).mp hle
      have hltM : |cross2D (P b) (P c) C2| < M := by
        dsimp only [M]; linarith [abs_nonneg (cross2D (P a) (P b) C2),
          abs_nonneg (cross2D (P c) (P a) C2)]
      have h1 : η * |cross2D (P b) (P c) C2| < η * M := mul_lt_mul_of_pos_left hltM hη_pos
      have h2 : (1 / 2 : ℝ) * cross2D (P b) (P c) X ≤ (1 - η) * cross2D (P b) (P c) X :=
        mul_le_mul_of_nonneg_right (by linarith [hη_half]) hX2.le
      linarith
    have hη3 : η * |cross2D (P c) (P a) C2| < (1 - η) * cross2D (P c) (P a) X := by
      have hle : η ≤ cross2D (P c) (P a) X / (2 * M) :=
        le_trans (min_le_right ..) (le_trans (min_le_left ..)
          (le_trans (min_le_right ..) (min_le_right ..)))
      have hmul : η * (2 * M) ≤ cross2D (P c) (P a) X := (le_div_iff₀ (by linarith)).mp hle
      have hltM : |cross2D (P c) (P a) C2| < M := by
        dsimp only [M]; linarith [abs_nonneg (cross2D (P a) (P b) C2),
          abs_nonneg (cross2D (P b) (P c) C2)]
      have h1 : η * |cross2D (P c) (P a) C2| < η * M := mul_lt_mul_of_pos_left hltM hη_pos
      have h2 : (1 / 2 : ℝ) * cross2D (P c) (P a) X ≤ (1 - η) * cross2D (P c) (P a) X :=
        mul_le_mul_of_nonneg_right (by linarith [hη_half]) hX3.le
      linarith
    -- `X` lies in the CLOSED triangle `△(P a, P u, P w)` and `C2` strictly inside it:
    have hXu1 : 0 ≤ cross2D (P a) (P u) X := by
      have h : cross2D (P a) (P u) X = t₀ * β * D := by
        simp only [X, cross2D_eq, hQ_eq1, hQ_eq2, D]; ring
      rw [h]; exact mul_nonneg (mul_nonneg ht0_pos.le hβ0) hccw_auw.le
    have hXu2 : 0 < cross2D (P u) (P w) X := by
      have h : cross2D (P u) (P w) X = (1 - t₀ * (α + β)) * D := by
        simp only [X, cross2D_eq, hQ_eq1, hQ_eq2, D]; ring
      rw [h]; exact mul_pos (by linarith) hccw_auw
    have hXu3 : 0 ≤ cross2D (P w) (P a) X := by
      have h : cross2D (P w) (P a) X = t₀ * α * D := by
        simp only [X, cross2D_eq, hQ_eq1, hQ_eq2, D]; ring
      rw [h]; exact mul_nonneg (mul_nonneg ht0_pos.le hα0) hccw_auw.le
    have hC1 : cross2D (P a) (P u) C2 = D / 3 := by simp only [C2, D, cross2D_eq]; ring
    have hC2' : cross2D (P u) (P w) C2 = D / 3 := by simp only [C2, D, cross2D_eq]; ring
    have hC3 : cross2D (P w) (P a) C2 = D / 3 := by simp only [C2, D, cross2D_eq]; ring
    refine ⟨X', ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hlin]
      have hbd := mul_le_mul_of_nonneg_left (neg_abs_le (cross2D (P a) (P b) C2)) hη_pos.le
      linarith [hη1, hbd]
    · rw [hlin]
      have hbd := mul_le_mul_of_nonneg_left (neg_abs_le (cross2D (P b) (P c) C2)) hη_pos.le
      linarith [hη2, hbd]
    · rw [hlin]
      have hbd := mul_le_mul_of_nonneg_left (neg_abs_le (cross2D (P c) (P a) C2)) hη_pos.le
      linarith [hη3, hbd]
    · rw [hlin, hC1]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hη_half]) hXu1)
        (mul_pos hη_pos (div_pos hccw_auw (by norm_num)))
    · rw [hlin, hC2']
      exact add_pos (mul_pos (by linarith [hη_half]) hXu2)
        (mul_pos hη_pos (div_pos hccw_auw (by norm_num)))
    · rw [hlin, hC3]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hη_half]) hXu3)
        (mul_pos hη_pos (div_pos hccw_auw (by norm_num)))
  -- By `openTri_disjoint_of_globalMax`, `triCycEq (a, b, c) (a, u, w)`!
  have hge1 : ∀ x < R.size, 0 ≤ det4Pt (L3 a) (L3 b) (L3 c) (L3 x) := fun x hx ↦ by
    by_cases hm : x = a ∨ x = b ∨ x = c
    · rcases hm with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
    · push Not at hm
      exact ((h3D a b c x ha hb hc hx hab hca.symm hm.1.symm hbc hm.2.1.symm hm.2.2.symm).2.mpr
        (h3 x hx hm.1 hm.2.1 hm.2.2)).le
  have hge2 : ∀ x < R.size, 0 ≤ det4Pt (L3 a) (L3 u) (L3 w) (L3 x) := fun x hx ↦ by
    by_cases hm : x = a ∨ x = u ∨ x = w
    · rcases hm with rfl | rfl | rfl <;> (simp only [det4Pt_eq]; linarith)
    · push Not at hm
      have h0 : 0 < det4Pt (L3 st.faces[f]!.1) (L3 st.faces[f]!.2.1) (L3 st.faces[f]!.2.2) (L3 x)
        := by
        have hcyc_t : triCycEq (a, u, w) (st.faces[f]!.1, st.faces[f]!.2.1, st.faces[f]!.2.2) :=
          hcyc_f
        have hx1 : x ≠ st.faces[f]!.1 := by
          rcases hcyc_t with h | h | h <;> simp only [Prod.mk.injEq] at h
          · rw [← h.1]; exact hm.1
          · rw [← h.2.2]; exact hm.2.2
          · rw [← h.2.1]; exact hm.2.1
        have hx2 : x ≠ st.faces[f]!.2.1 := by
          rcases hcyc_t with h | h | h <;> simp only [Prod.mk.injEq] at h
          · rw [← h.2.1]; exact hm.2.1
          · rw [← h.1]; exact hm.1
          · rw [← h.2.2]; exact hm.2.2
        have hx3 : x ≠ st.faces[f]!.2.2 := by
          rcases hcyc_t with h | h | h <;> simp only [Prod.mk.injEq] at h
          · rw [← h.2.2]; exact hm.2.2
          · rw [← h.2.1]; exact hm.2.1
          · rw [← h.1]; exact hm.1
        exact (h3D _ _ _ x (Finset.mem_range.mp hfin.1) (Finset.mem_range.mp hfin.2.1)
          (Finset.mem_range.mp hfin.2.2.1) hx hsp.1 hsp.2.2.1.symm hx1.symm hsp.2.1 hx2.symm
          hx3.symm).2.mpr (hfin.2.2.2.2 x (Finset.mem_range.mpr hx) hx1 hx2 hx3)
      rcases hcyc_f with h | h | h
      · rw [show a = st.faces[f]!.1 from congrArg Prod.fst h,
          show u = st.faces[f]!.2.1 from congrArg (fun z ↦ z.2.1) h,
          show w = st.faces[f]!.2.2 from congrArg (fun z ↦ z.2.2) h]; exact h0.le
      · rw [show a = st.faces[f]!.2.1 from congrArg Prod.fst h,
          show u = st.faces[f]!.2.2 from congrArg (fun z ↦ z.2.1) h,
          show w = st.faces[f]!.1 from congrArg (fun z ↦ z.2.2) h, det4Pt_cyc1]; exact h0.le
      · rw [show a = st.faces[f]!.2.2 from congrArg Prod.fst h,
          show u = st.faces[f]!.1 from congrArg (fun z ↦ z.2.1) h,
          show w = st.faces[f]!.2.1 from congrArg (fun z ↦ z.2.2) h, det4Pt_cyc2]; exact h0.le
  have hnot_strict : ¬(0 < det4Pt (L3 a) (L3 b) (L3 c) (L3 a) ∨
      0 < det4Pt (L3 a) (L3 b) (L3 c) (L3 u) ∨ 0 < det4Pt (L3 a) (L3 b) (L3 c) (L3 w)) := by
    intro hs
    have hemp := openTri_disjoint_of_globalMax hccw_abc hccw_auw
      ⟨hge1 a ha, hge1 u hu_lt, hge1 w hw_lt⟩ ⟨hge2 a ha, hge2 b hb, hge2 c hc⟩ hs
    have hne_i : (OpenTri (L3 a).1 (L3 b).1 (L3 c).1 ∩
        OpenTri (L3 a).1 (L3 u).1 (L3 w).1).Nonempty := hinter
    rw [hemp] at hne_i
    exact Set.not_nonempty_empty hne_i
  push Not at hnot_strict
  have hu_in : u = a ∨ u = b ∨ u = c := by
    by_contra hno; push Not at hno
    linarith [(h3D a b c u ha hb hc hu_lt hab hca.symm hno.1.symm hbc hno.2.1.symm
      hno.2.2.symm).2.mpr (h3 u hu_lt hno.1 hno.2.1 hno.2.2)]
  have hw_in : w = a ∨ w = b ∨ w = c := by
    by_contra hno; push Not at hno
    linarith [(h3D a b c w ha hb hc hw_lt hab hca.symm hno.1.symm hbc hno.2.1.symm
      hno.2.2.symm).2.mpr (h3 w hw_lt hno.1 hno.2.1 hno.2.2)]
  have hu_bc : u = b ∨ u = c := hu_in.resolve_left hau_ne.symm
  have hw_bc : w = b ∨ w = c := hw_in.resolve_left hwa_ne
  have huw_eq : u = b ∧ w = c := by
    rcases hu_bc with hu_eq | hu_eq <;> rcases hw_bc with hw_eq | hw_eq
    · exact (huw_ne (hu_eq.trans hw_eq.symm)).elim
    · exact ⟨hu_eq, hw_eq⟩
    · rw [hu_eq, hw_eq] at hccw_auw
      have hanti : cross2D (P a) (P c) (P b) = -cross2D (P a) (P b) (P c) := by
        simp only [cross2D_eq]; ring
      linarith
    · exact (huw_ne (hu_eq.trans hw_eq.symm)).elim
  rw [huw_eq.1, huw_eq.2] at hcyc_f
  exact ⟨f, hf_lt, hf_al, hcyc_f⟩

/-- Reflexivity/symmetry/transitivity helper for `triCycEq`. -/
theorem triCycEq_trans {t₁ t₂ t₃ : ℕ × ℕ × ℕ} (h1 : triCycEq t₁ t₂) (h2 : triCycEq t₂ t₃) :
    triCycEq t₁ t₃ := by
  simp only [triCycEq_iff] at h1 h2 ⊢
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> tauto

theorem triCycEq_symm {t₁ t₂ : ℕ × ℕ × ℕ} (h : triCycEq t₁ t₂) : triCycEq t₂ t₁ := by
  simp only [triCycEq_iff] at h ⊢
  rcases h with rfl | rfl | rfl <;> tauto

/-- **Transfer Theorem (`isPerturbedLowerHull_of_valid_complete`)**:
Any duplicate-free array `tris` whose entries are valid oriented lower-hull faces and which covers
every `ValidLowerHullFaceOn R (Finset.range R.size) a b c` satisfies `IsPerturbedLowerHull R tris`.
(The proof transfers size, vertex coverage, and edge-twin/hull invariants from the canonical
reference triangulation `chewMaxDualTriM R (Equiv.refl (Fin R.size))`.) -/
theorem isPerturbedLowerHull_of_valid_complete {R : Array Point2D}
    (hchain : IsMaximalChain R.toList) (h3 : 3 ≤ R.size) {tris : Array (ℕ × ℕ × ℕ)}
    (hnodup : ∀ i < tris.size, ∀ j < tris.size, i ≠ j → ¬triCycEq tris[i]! tris[j]!)
    (hvalid : ∀ t ∈ tris.toList,
      t.1 < R.size ∧ t.2.1 < R.size ∧ t.2.2 < R.size ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
      lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
      ∀ m < R.size, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
        lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!))
    (hcomp : ∀ a b c, ValidLowerHullFaceOn R (Finset.range R.size) a b c →
      ∃ t ∈ tris.toList,
        triCycEq (if lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!) then (a, b, c) else (a, c, b)) t) :
    IsPerturbedLowerHull R tris := by
  classical
  -- Reference triangulation from `chewMaxDualTriM R (Equiv.refl (Fin R.size))`:
  have href_hull := (chewMaxDualTriM_spec hchain h3).1 (Equiv.refl (Fin R.size))
  set ref := (chewMaxDualTriM R (Equiv.refl (Fin R.size))).ret
  obtain ⟨ε₁, ε₂, _, _, _, _, h2D, h3D⟩ := exists_eps_realizing_lex R
    (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne) one_pos
  -- Step 1: Every valid finite face `t` is `triCycEq` to some `t' ∈ tris`:
  have hvalid_to_tris : ∀ t : ℕ × ℕ × ℕ,
      (t.1 < R.size ∧ t.2.1 < R.size ∧ t.2.2 < R.size ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
        lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
        ∀ m < R.size, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
          lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) →
      ∃ t' ∈ tris.toList, triCycEq t t' := by
    intro t hp
    -- Rotate `t` so its minimum vertex is first (`x < y, x < z`):
    have hrot : ∃ u v w, triCycEq t (u, v, w) ∧ u < R.size ∧ v < R.size ∧ w < R.size ∧
        u < v ∧ u < w ∧ v ≠ w ∧ lexPos2 (cross2DMax R[u]! R[v]! R[w]!) ∧
        ∀ m < R.size, m ≠ u → m ≠ v → m ≠ w → lexPos4 (orientMax R[u]! R[v]! R[w]! R[m]!) := by
      have hccw := (h2D t.1 t.2.1 t.2.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        hp.2.2.2.2.2.1).2.mpr hp.2.2.2.2.2.2.1
      by_cases h1 : t.1 ≤ t.2.1 ∧ t.1 ≤ t.2.2
      · exact ⟨t.1, t.2.1, t.2.2, Or.inl rfl, hp.1, hp.2.1, hp.2.2.1, by omega, by omega,
          hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
      · by_cases h2 : t.2.1 ≤ t.1 ∧ t.2.1 ≤ t.2.2
        · refine ⟨t.2.1, t.2.2, t.1, Or.inr (Or.inr rfl), hp.2.1, hp.2.2.1, hp.1,
            by omega, by omega, hp.2.2.2.2.2.1, ?_, fun m hm hm1 hm2 hm3 ↦ ?_⟩
          · exact (h2D _ _ _ hp.2.1 hp.2.2.1 hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.1).2.mp
              (by rw [← cross2D_cyc]; exact hccw)
          · have h0 := (h3D _ _ _ m hp.1 hp.2.1 hp.2.2.1 hm hp.2.2.2.1 hp.2.2.2.2.2.1.symm
              hm3.symm hp.2.2.2.2.1 hm1.symm hm2.symm).2.mpr (hp.2.2.2.2.2.2.2 m hm hm3 hm1 hm2)
            exact (h3D _ _ _ m hp.2.1 hp.2.2.1 hp.1 hm hp.2.2.2.2.1 hp.2.2.2.1.symm hm1.symm
              hp.2.2.2.2.2.1 hm2.symm hm3.symm).2.mp (by rw [det4Pt_cyc1]; exact h0)
        · refine ⟨t.2.2, t.1, t.2.1, Or.inr (Or.inl rfl), hp.2.2.1, hp.1, hp.2.1,
            by omega, by omega, hp.2.2.2.1, ?_, fun m hm hm1 hm2 hm3 ↦ ?_⟩
          · exact (h2D _ _ _ hp.2.2.1 hp.1 hp.2.1 hp.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1).2.mp
              (by rw [cross2D_cyc]; exact hccw)
          · have h0 := (h3D _ _ _ m hp.1 hp.2.1 hp.2.2.1 hm hp.2.2.2.1 hp.2.2.2.2.2.1.symm
              hm2.symm hp.2.2.2.2.1 hm3.symm hm1.symm).2.mpr (hp.2.2.2.2.2.2.2 m hm hm2 hm3 hm1)
            exact (h3D _ _ _ m hp.2.2.1 hp.1 hp.2.1 hm hp.2.2.2.2.2.1 hp.2.2.2.2.1.symm hm1.symm
              hp.2.2.2.1 hm2.symm hm3.symm).2.mp (by rw [det4Pt_cyc2]; exact h0)
    obtain ⟨u, v, w, hcyc_t, hu, hv, hw, huv, huw, hvw, h2u, h3u⟩ := hrot
    by_cases hvw_lt : v < w
    · have hvf : ValidLowerHullFaceOn R (Finset.range R.size) u v w := by
        refine ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv, Finset.mem_range.mpr hw,
          huv, hvw_lt, fun _ m hm h1 h2 h3 ↦ h3u m (Finset.mem_range.mp hm) h1 h2 h3,
          fun hn ↦ (hn h2u).elim⟩
      obtain ⟨t', ht', hct'⟩ := hcomp u v w hvf
      rw [show lexPos2Bool (cross2DMax R[u]! R[v]! R[w]!) = true from
        (lexPos2Bool_eq_true _).mpr h2u] at hct'
      simp only [↓reduceIte] at hct'
      exact ⟨t', ht', triCycEq_trans hcyc_t hct'⟩
    · have hwv_lt : w < v := by omega
      have hneg : ¬lexPos2 (cross2DMax R[u]! R[w]! R[v]!) := fun hpos ↦ by
        have h1 := (h2D u v w hu hv hw (by omega) hvw (by omega)).2.mpr h2u
        have h2 := (h2D u w v hu hw hv (by omega) hvw.symm (by omega)).2.mpr hpos
        have hanti : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[w]!) (dual2DEps ε₁ R[v]!) =
            -cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[w]!) := by
          simp only [cross2D_eq]; ring
        linarith
      have hvf : ValidLowerHullFaceOn R (Finset.range R.size) u w v := by
        refine ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hw, Finset.mem_range.mpr hv,
          huw, hwv_lt, fun hp' ↦ (hneg hp').elim,
          fun _ m hm h1 h2 h3 ↦ h3u m (Finset.mem_range.mp hm) h1 h3 h2⟩
      obtain ⟨t', ht', hct'⟩ := hcomp u w v hvf
      have hbf : lexPos2Bool (cross2DMax R[u]! R[w]! R[v]!) = false := by
        cases hb : lexPos2Bool (cross2DMax R[u]! R[w]! R[v]!)
        · rfl
        · exact (hneg ((lexPos2Bool_eq_true _).mp hb)).elim
      rw [hbf] at hct'
      simp only [Bool.false_eq_true, ↓reduceIte] at hct'
      exact ⟨t', ht', triCycEq_trans hcyc_t hct'⟩
  -- Step 2: Obtain valid full-site `stF` and map every `t ∈ tris` into `aliveFinFaceSet R.size
  -- stF`:
  obtain ⟨stF, hVF, _⟩ := chewMaxDualTriM_exists_valid hchain h3 (Equiv.refl (Fin R.size))
  have htris_to_stF : ∀ t ∈ tris.toList,
      ∃ f ∈ aliveFinFaceSet R.size stF, triCycEq t stF.faces[f]! := by
    intro t ht
    have hp := hvalid t ht
    obtain ⟨f, hf, hal, hcf⟩ := sphereTriValid_surj_finFaces hVF hp.1 hp.2.1 hp.2.2.1
      hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
    have hfin_f : stF.faces[f]!.2.2 < R.size := by
      rcases hcf with h | h | h
      · have heq : stF.faces[f]!.2.2 = t.2.2 := (congrArg (fun z ↦ z.2.2) h).symm
        rw [heq]; exact hp.2.2.1
      · have heq : stF.faces[f]!.2.2 = t.2.1 := (congrArg (fun z ↦ z.2.1) h).symm
        rw [heq]; exact hp.2.1
      · have heq : stF.faces[f]!.2.2 = t.1 := (congrArg Prod.fst h).symm
        rw [heq]; exact hp.1
    exact ⟨f, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hal⟩, hfin_f⟩, hcf⟩
  -- Step 3: Transfer ALL 7 conjuncts of `IsPerturbedLowerHull R tris`:
  refine ⟨h3, hchain, ?_, hnodup, ?_, hvalid, ?_⟩
  · -- `tris.size ≤ 2 * R.size` via injection `Fin tris.size → aliveFinFaceSet R.size stF`:
    have hinj : ∀ i : Fin tris.size,
        ∃ f ∈ aliveFinFaceSet R.size stF, triCycEq tris[i.val]! stF.faces[f]! := fun i ↦ by
      have hi_mem : tris[i.val]! ∈ tris.toList := by
        rw [getElem!_pos tris i.val i.isLt]; exact Array.getElem_mem_toList i.isLt
      exact htris_to_stF _ hi_mem
    choose g hg_mem hg_cyc using hinj
    have hginj : Function.Injective g := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 := hg_cyc i₁; have h2 := hg_cyc i₂; rw [heq] at h1
      exact hnodup i₁.val i₁.isLt i₂.val i₂.isLt (fun h ↦ hne (Fin.ext h))
        (triCycEq_trans h1 (triCycEq_symm h2))
    have hcard : (Finset.univ.image g).card ≤ (aliveFinFaceSet R.size stF).card :=
      Finset.card_le_card (fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hg_mem i)
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at hcard
    have hle := sphereTriValid_fin_card_le hVF
    simp only [Finset.card_range] at hle
    exact le_trans hcard hle
  · -- Vertex coverage: every `m < R.size` appears in some `t ∈ tris`:
    intro m hm
    obtain ⟨t, ht, hhas⟩ := href_hull.2.2.2.2.1 m hm
    obtain ⟨t', ht', hc⟩ := hvalid_to_tris t (href_hull.2.2.2.2.2.1 t ht)
    refine ⟨t', ht', ?_⟩
    rcases hc with rfl | rfl | rfl <;> (simp only [triHasVert_iff] at hhas ⊢; tauto)
  · -- Edge-twin or hull-edge property directly from `stF.twins`:
    intro t ht u v w hrot
    obtain ⟨f, hf_mem, hc0⟩ := htris_to_stF t ht
    have hfa := (Finset.mem_filter.mp hf_mem).1
    have hf_lt := Finset.mem_range.mp (Finset.mem_filter.mp hfa).1
    have hf_al := (Finset.mem_filter.mp hfa).2
    have hex_e : ∃ e < 3, triEdge stF.faces[f]! e = (u, v) := by
      rcases hc0 with h | h | h <;> rw [h] at hrot <;>
        rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals first
        | exact ⟨0, by omega, rfl⟩
        | exact ⟨1, by omega, rfl⟩
        | exact ⟨2, by omega, rfl⟩
    obtain ⟨e, he, hte⟩ := hex_e
    have htw := hVF.2.2.2.2.2.2.2.2.1 f hf_lt hf_al e he
    set f' := (stF.twins[3 * f + e]!).1
    set e' := (stF.twins[3 * f + e]!).2
    have hsp' := hVF.2.2.2.2.2.2.1 f' htw.1 htw.2.1
    have hmatch : triEdge stF.faces[f']! e' = (v, u) := by
      have hm := htw.2.2.2.2; rw [hte] at hm; exact hm
    rcases hsp'.2.2.2 with hfin' | hinf'
    · have hp' : stF.faces[f']!.1 < R.size ∧ stF.faces[f']!.2.1 < R.size ∧
          stF.faces[f']!.2.2 < R.size ∧ stF.faces[f']!.1 ≠ stF.faces[f']!.2.1 ∧
          stF.faces[f']!.2.1 ≠ stF.faces[f']!.2.2 ∧ stF.faces[f']!.2.2 ≠ stF.faces[f']!.1 ∧
          lexPos2 (cross2DMax R[stF.faces[f']!.1]! R[stF.faces[f']!.2.1]! R[stF.faces[f']!.2.2]!) ∧
          ∀ m < R.size, m ≠ stF.faces[f']!.1 → m ≠ stF.faces[f']!.2.1 → m ≠ stF.faces[f']!.2.2 →
            lexPos4 (orientMax R[stF.faces[f']!.1]! R[stF.faces[f']!.2.1]!
              R[stF.faces[f']!.2.2]! R[m]!) :=
        ⟨Finset.mem_range.mp hfin'.1, Finset.mem_range.mp hfin'.2.1,
          Finset.mem_range.mp hfin'.2.2.1, hsp'.1, hsp'.2.1, hsp'.2.2.1, hfin'.2.2.2.1,
          fun m hm ↦ hfin'.2.2.2.2 m (Finset.mem_range.mpr hm)⟩
      obtain ⟨t2, ht2, hc2⟩ := hvalid_to_tris stF.faces[f']! hp'
      have hrot' : ∃ w', stF.faces[f']! = (v, u, w') ∨ stF.faces[f']! = (u, w', v) ∨
          stF.faces[f']! = (w', v, u) := by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with h0 | h1 | h2
        · simp only [h0, triEdge_eq, Prod.mk.injEq] at hmatch
          exact ⟨stF.faces[f']!.2.2, Or.inl (Prod.ext hmatch.1 (Prod.ext hmatch.2 rfl))⟩
        · simp only [h1, triEdge_eq, Prod.mk.injEq] at hmatch
          exact ⟨stF.faces[f']!.1, Or.inr (Or.inr (Prod.ext rfl (Prod.ext hmatch.1 hmatch.2)))⟩
        · simp only [h2, triEdge_eq, Prod.mk.injEq] at hmatch
          exact ⟨stF.faces[f']!.2.1, Or.inr (Or.inl (Prod.ext hmatch.2 (Prod.ext rfl hmatch.1)))⟩
      obtain ⟨w', htw1⟩ := hrot'
      left
      refine ⟨t2, ht2, w', ?_⟩
      rcases hf1 : stF.faces[f']! with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      rw [hf1] at hc2 htw1
      rcases hc2 with h | h | h <;> rcases htw1 with htw' | htw' | htw' <;>
        simp only [Prod.mk.injEq] at h htw' <;>
        rcases h with ⟨h1, h2, h3⟩ <;> rcases htw' with ⟨rfl, rfl, rfl⟩
      all_goals first
        | exact Or.inl (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
        | exact Or.inr (Or.inl (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)))
        | exact Or.inr (Or.inr (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)))
        | exact Or.inl (Prod.ext h2.symm (Prod.ext h3.symm h1.symm))
        | exact Or.inr (Or.inl (Prod.ext h2.symm (Prod.ext h3.symm h1.symm)))
        | exact Or.inr (Or.inr (Prod.ext h2.symm (Prod.ext h3.symm h1.symm)))
        | exact Or.inl (Prod.ext h3.symm (Prod.ext h1.symm h2.symm))
        | exact Or.inr (Or.inl (Prod.ext h3.symm (Prod.ext h1.symm h2.symm)))
        | exact Or.inr (Or.inr (Prod.ext h3.symm (Prod.ext h1.symm h2.symm)))
    · right
      have hp_t := hvalid t ht
      have huv_lt : u < R.size ∧ v < R.size := by
        rcases hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨hp_t.1, hp_t.2.1⟩
        · exact ⟨hp_t.2.1, hp_t.2.2.1⟩
        · exact ⟨hp_t.2.2.1, hp_t.1⟩
      have he0 : e' = 0 := by
        rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by have := htw.2.2.1; omega) with h0 | h1 | h2
        · exact h0
        · simp only [h1, triEdge_eq, Prod.mk.injEq] at hmatch
          omega
        · simp only [h2, triEdge_eq, Prod.mk.injEq] at hmatch
          omega
      simp only [he0, triEdge_eq, Prod.mk.injEq] at hmatch
      have h1eq : stF.faces[f']!.1 = v := hmatch.1
      have h2eq : stF.faces[f']!.2.1 = u := hmatch.2
      intro m hm hmu hmv
      have hres := hinf'.2.2.2 m (Finset.mem_range.mpr hm) (by omega) (by omega)
      rwa [h1eq, h2eq] at hres

/-- **Upper bound on the number of valid 3D lower-hull faces on any subset `S` (`≤ 3 * S.card`)**:
Follows directly from `sum_canonVertDeg_le` (`ChewHull.lean`): every valid face `(a, b, c)`
contributes `1` to `canonVertDeg R S a`, `canonVertDeg R S b`, and `canonVertDeg R S c`, so
`3 * |F| ≤ ∑_{v ∈ S} canonVertDeg R S v ≤ 9 * S.card`. -/
theorem validLowerHullFaces_card_le {R : Array Point2D} (hchain : IsMaximalChain R.toList)
    {S : Finset ℕ} (hS_lt : ∀ m ∈ S, m < R.size)
    {L : List (ℕ × ℕ × ℕ)} (hnd : L.Nodup)
    (hL : ∀ t ∈ L, ValidLowerHullFaceOn R S t.1 t.2.1 t.2.2) :
    L.length ≤ 3 * S.card := by
  classical
  -- Map each sorted triple `(a, b, c) ∈ L` injectively into `canonFaceSet R S`:
  let orientT : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t ↦
    if lexPos2Bool (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) then (t.1, t.2.1, t.2.2)
    else (t.1, t.2.2, t.2.1)
  have hmem_cf : ∀ t ∈ L, orientT t ∈ canonFaceSet R S := by
    intro ⟨a, b, c⟩ ht
    have hv := hL (a, b, c) ht
    have ha := hS_lt a hv.1; have hb := hS_lt b hv.2.1; have hc := hS_lt c hv.2.2.1
    have hab : a < b := hv.2.2.2.1; have hbc : b < c := hv.2.2.2.2.1
    obtain ⟨ε₁, _, _, _, _, _, h2D, _⟩ := exists_eps_realizing_lex R
      (fun i j hi hj hne ↦ maximalChain_x_inj hchain hi hj hne) one_pos
    rw [mem_canonFaceSet_iff]
    simp only [orientT]
    cases hpos : lexPos2Bool (cross2DMax R[a]! R[b]! R[c]!)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnp : ¬lexPos2 (cross2DMax R[a]! R[b]! R[c]!) := fun h ↦ by
        have := (lexPos2Bool_eq_true _).mpr h; rw [hpos] at this; exact Bool.false_ne_true this
      have hccw : lexPos2 (cross2DMax R[a]! R[c]! R[b]!) := by
        have h1 := h2D a b c ha hb hc (by omega) (by omega) (by omega)
        have hneg : cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) < 0 :=
          lt_of_le_of_ne (not_lt.mp (mt h1.2.mp hnp)) h1.1
        have hanti : cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!) (dual2DEps ε₁ R[b]!) =
            -cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) := by
          simp only [cross2D_eq]; ring
        exact (h2D a c b ha hc hb (by omega) (by omega) (by omega)).2.mp (by linarith)
      refine ⟨⟨by omega, by omega, by omega⟩, ?_,
        canonTriRep_of_min_first (by omega) (by omega) (by omega)⟩
      simp only [validSphereFace_iff]
      exact ⟨by omega, by omega, by omega, Or.inl ⟨hv.1, hv.2.2.1, hv.2.1, hccw,
        fun m hm h1 h2 h3 ↦ hv.2.2.2.2.2.2 hnp m hm h1 h3 h2⟩⟩
    · simp only [↓reduceIte]
      have hp := (lexPos2Bool_eq_true _).mp hpos
      refine ⟨⟨by omega, by omega, by omega⟩, ?_,
        canonTriRep_of_min_first (by omega) (by omega) (by omega)⟩
      simp only [validSphereFace_iff]
      exact ⟨by omega, by omega, by omega, Or.inl ⟨hv.1, hv.2.1, hv.2.2.1, hp,
        hv.2.2.2.2.2.1 hp⟩⟩
  have hinj : Set.InjOn orientT {t | t ∈ L} := by
    intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
    have hv1 := hL _ h1; have hv2 := hL _ h2
    have hlt1 : a₁ < b₁ ∧ b₁ < c₁ := ⟨hv1.2.2.2.1, hv1.2.2.2.2.1⟩
    have hlt2 : a₂ < b₂ ∧ b₂ < c₂ := ⟨hv2.2.2.2.1, hv2.2.2.2.2.1⟩
    simp only [orientT] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
      rcases heq with ⟨rfl, h2', h3'⟩ <;> try omega
    all_goals first
      | exact Prod.ext rfl (Prod.ext h2' h3')
      | exact Prod.ext rfl (Prod.ext h3' h2')
  set F := L.toFinset.image orientT
  have hF_sub : F ⊆ canonFaceSet R S := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact hmem_cf t (List.mem_toFinset.mp ht)
  have hF_card : F.card = L.length := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h ↦ hinj (List.mem_toFinset.mp hx)
      (List.mem_toFinset.mp hy) h), List.toFinset_card_of_nodup hnd]
  have hsum_deg : 3 * F.card ≤ ∑ v ∈ S, canonVertDeg R S v := by
    have hswap : ∑ t ∈ F, (S.filter (fun v ↦ triHasVert v t)).card ≤
        ∑ v ∈ S, canonVertDeg R S v := by
      have h1 : ∑ t ∈ F, (S.filter (fun v ↦ triHasVert v t)).card =
          ∑ v ∈ S, (F.filter (fun t ↦ triHasVert v t)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      exact Finset.sum_le_sum fun v _ ↦ card_filter_le_canonVertDeg hF_sub v
    have h3each : ∀ t ∈ F, (S.filter (fun v ↦ triHasVert v t)).card = 3 := by
      intro t ht
      obtain ⟨⟨a, b, c⟩, hmem, rfl⟩ := Finset.mem_image.mp ht
      have hv := hL _ (List.mem_toFinset.mp hmem)
      have hab : a < b := hv.2.2.2.1; have hbc : b < c := hv.2.2.2.2.1
      have hset : S.filter (fun v ↦ triHasVert v (orientT (a, b, c))) = {a, b, c} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          orientT, triHasVert_iff]
        split_ifs
        · constructor
          · rintro ⟨_, h | h | h⟩ <;> tauto
          · rintro (rfl | rfl | rfl) <;> [exact ⟨hv.1, Or.inl rfl⟩;
              exact ⟨hv.2.1, Or.inr (Or.inl rfl)⟩; exact ⟨hv.2.2.1, Or.inr (Or.inr rfl)⟩]
        · constructor
          · rintro ⟨_, h | h | h⟩ <;> tauto
          · rintro (rfl | rfl | rfl) <;> [exact ⟨hv.1, Or.inl rfl⟩;
              exact ⟨hv.2.1, Or.inr (Or.inr rfl)⟩; exact ⟨hv.2.2.1, Or.inr (Or.inl rfl)⟩]
      rw [hset, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hsum3 : ∑ t ∈ F, (S.filter (fun v ↦ triHasVert v t)).card = 3 * F.card := by
      rw [Finset.sum_congr rfl h3each, Finset.sum_const, smul_eq_mul, mul_comm]
    linarith
  have hbd := sum_canonVertDeg_le hchain hS_lt
  omega

/-! ### Section 2: Kinetic movie events, linked-list representation, and bridge-split algebra -/

/-- A single topological event in Chan's kinetic 2D lower-hull movie (`a < b < c`):
- `isDel = true` (`D > 0`): vertex `b` is deleted from between `a` and `c` on the lower hull;
- `isDel = false` (`D < 0`): vertex `b` is inserted between `a` and `c` on the lower hull. -/
@[ext] structure HullMovieEvent where
  /-- Left neighbor vertex index. -/
  a : ℕ
  /-- Middle vertex index being deleted (`isDel = true`) or inserted (`isDel = false`). -/
  b : ℕ
  /-- Right neighbor vertex index. -/
  c : ℕ
  /-- `true` for deletion (`cross2DMax a b c > 0`), `false` for insertion (`< 0`). -/
  isDel : Bool
deriving Inhabited, DecidableEq

/-- Insert `b` immediately after the first occurrence of `a` in list `H`. -/
@[expose] def insertAfter (H : List ℕ) (a b : ℕ) : List ℕ :=
  match H with
  | [] => []
  | x :: xs => if x = a then x :: b :: xs else x :: insertAfter xs a b

/-- Pure list transition applying `ev : HullMovieEvent` to the current 2D lower-hull list `H`. -/
@[expose] def applyEventToList (H : List ℕ) (ev : HullMovieEvent) : List ℕ :=
  if ev.isDel then H.erase ev.b else insertAfter H ev.a ev.b

/-- `insertAfter` on `[]` is `[]`. -/
theorem insertAfter_nil (a b : ℕ) : insertAfter [] a b = [] := rfl
/-- `insertAfter` on `x :: xs`. -/
theorem insertAfter_cons (x : ℕ) (xs : List ℕ) (a b : ℕ) :
    insertAfter (x :: xs) a b = if x = a then x :: b :: xs else x :: insertAfter xs a b := rfl
/-- Explicit formula for `applyEventToList H ev`. -/
theorem applyEventToList_eq (H : List ℕ) (ev : HullMovieEvent) :
    applyEventToList H ev = if ev.isDel then H.erase ev.b else insertAfter H ev.a ev.b := rfl

/-- Constant-time array doubly-linked-list update for `ev : HullMovieEvent`. -/
@[expose] def applyEventLinks (prev next : Array (Option ℕ)) (ev : HullMovieEvent) :
    Array (Option ℕ) × Array (Option ℕ) :=
  if ev.isDel then
    (prev.set! ev.c (some ev.a), next.set! ev.a (some ev.c))
  else
    ((prev.set! ev.b (some ev.a)).set! ev.c (some ev.b),
     (next.set! ev.a (some ev.b)).set! ev.b (some ev.c))

/-- Agreement between the doubly-linked arrays `(prev, next)` on `[lo, hi)` and sorted list `H`. -/
@[expose] def IsLinkedList (prev next : Array (Option ℕ)) (lo hi : ℕ) (H : List ℕ) : Prop :=
  H.Pairwise (· < ·) ∧
  H ≠ [] ∧
  (∀ v ∈ H, lo ≤ v ∧ v < hi) ∧
  (∀ i (hi' : i < H.length), prev[H[i]]! = if h : 0 < i then some H[i - 1] else none) ∧
  (∀ i (hi' : i < H.length), next[H[i]]! = if h : i + 1 < H.length then some H[i + 1] else none)

/-- Updating `(prev, next)` only at indices outside `[lo, hi)` preserves `IsLinkedList`. -/
theorem isLinkedList_frame {prev next prev' next' : Array (Option ℕ)} {lo hi : ℕ} {H : List ℕ}
    (hL : IsLinkedList prev next lo hi H)
    (hp : ∀ x, lo ≤ x → x < hi → prev'[x]! = prev[x]!)
    (hn : ∀ x, lo ≤ x → x < hi → next'[x]! = next[x]!) :
    IsLinkedList prev' next' lo hi H := by
  refine ⟨hL.1, hL.2.1, hL.2.2.1, fun i hi' ↦ ?_, fun i hi' ↦ ?_⟩
  · have hbd := hL.2.2.1 H[i] (List.getElem_mem hi')
    rw [hp _ hbd.1 hbd.2]; exact hL.2.2.2.1 i hi'
  · have hbd := hL.2.2.1 H[i] (List.getElem_mem hi')
    rw [hn _ hbd.1 hbd.2]; exact hL.2.2.2.2 i hi'

/-- Reading back an updated index of `Array.set!` returns the written value. -/
theorem arrSet_get_eq {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α) (hi : i < a.size) :
    (a.set! i v)[i]! = v := by
  rw [getElem!_pos _ i (by simp [hi])]
  exact Array.getElem_setIfInBounds_self (by simp [hi])

/-- Reading an untouched index of `Array.set!` returns the previous value. -/
theorem arrSet_get_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (_hi : i < a.size) (hne : j ≠ i) :
    (a.set! i v)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simp [hj]), getElem!_pos a j hj]
    exact Array.getElem_setIfInBounds_ne hj (Ne.symm hne)
  · have hj' : ¬j < (a.set! i v).size := by simp [hj]
    rw [getElem!_neg _ j hj', getElem!_neg a j hj]

/-- `H.erase b` on a strictly increasing list containing consecutive `[a, b, c]` removes `b` and
splices `a` directly to `c`. -/
theorem erase_at_consec {H : List ℕ} (hpw : H.Pairwise (· < ·)) {k : ℕ} (hk : k + 2 < H.length) :
    H.erase H[k + 1] = H.take (k + 1) ++ H.drop (k + 2) := by
  have hsplit : H = H.take (k + 1) ++ H[k + 1] :: H.drop (k + 2) := by
    have h1 := (List.take_append_drop (k + 1) H).symm
    have h2 : H.drop (k + 1) = H[k + 1] :: H.drop (k + 2) := List.drop_eq_getElem_cons (by omega)
    rw [h2] at h1; exact h1
  have hnotmem : H[k + 1] ∉ H.take (k + 1) := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
    have hj_lt : j < k + 1 := by rw [List.length_take_of_le (by omega)] at hj; exact hj
    rw [List.getElem_take] at hjeq
    have hlt := List.pairwise_iff_getElem.mp hpw j (k + 1) (by omega) (by omega) hj_lt
    omega
  conv_lhs => arg 1; rw [hsplit]
  rw [List.erase_append_right _ hnotmem, List.erase_cons_head]

/-- `insertAfter H a b` on a strictly increasing list containing `H[k] = a` inserts `b` right at
position `k + 1`. -/
theorem insertAfter_at_idx {H : List ℕ} (hpw : H.Pairwise (· < ·)) {k : ℕ} (hk : k < H.length)
    (b : ℕ) :
    insertAfter H H[k] b = H.take (k + 1) ++ b :: H.drop (k + 1) := by
  induction H generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have hpc := List.pairwise_cons.mp hpw
    cases k with
    | zero => simp [insertAfter]
    | succ k' =>
      have hne : x ≠ xs[k']'(by simpa using hk) :=
        ne_of_lt (hpc.1 _ (List.getElem_mem (by simpa using hk)))
      simp only [List.getElem_cons_succ, insertAfter, hne, ↓reduceIte, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih hpc.2 (by simpa using hk)

/-- Applying a valid deletion event `(a, b, c)` to `(prev, next)` updates `IsLinkedList` to
`H.erase b`, touching only indices `a, c ∈ [lo, hi)`. -/
theorem applyEventLinks_del {prev next : Array (Option ℕ)} {lo hi n : ℕ} {H : List ℕ}
    (hp_sz : prev.size = n) (hn_sz : next.size = n) (hhi : hi ≤ n)
    (hL : IsLinkedList prev next lo hi H)
    {ev : HullMovieEvent} (hdel : ev.isDel = true)
    {k : ℕ} (hk : k + 2 < H.length)
    (ha : H[k] = ev.a) (hb : H[k + 1] = ev.b) (hc : H[k + 2] = ev.c) :
    let res := applyEventLinks prev next ev
    res.1.size = n ∧ res.2.size = n ∧
    IsLinkedList res.1 res.2 lo hi (applyEventToList H ev) ∧
    (∀ x < lo, res.1[x]! = prev[x]! ∧ res.2[x]! = next[x]!) ∧
    (∀ x ≥ hi, res.1[x]! = prev[x]! ∧ res.2[x]! = next[x]!) := by
  have hH_inc := List.pairwise_iff_getElem.mp hL.1
  have hab_lt : ev.a < ev.b := ha ▸ hb ▸ hH_inc k (k + 1) (by omega) (by omega) (by omega)
  have hbc_lt : ev.b < ev.c := hb ▸ hc ▸ hH_inc (k + 1) (k + 2) (by omega) hk (by omega)
  have ha_bd := hL.2.2.1 ev.a (ha ▸ List.getElem_mem (by omega))
  have hc_bd := hL.2.2.1 ev.c (hc ▸ List.getElem_mem hk)
  set H' := H.take (k + 1) ++ H.drop (k + 2)
  have htake_len : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hH'_eq : applyEventToList H ev = H' := by
    simp only [applyEventToList, hdel, ↓reduceIte, ← hb]
    exact erase_at_consec hL.1 hk
  have hlen' : H'.length = H.length - 1 := by
    simp only [H', List.length_append, htake_len, List.length_drop]; omega
  have hgetL : ∀ i (hi' : i ≤ k), H'[i]'(by omega) = H[i]'(by omega) := fun i hi' ↦ by
    simp only [H', List.getElem_append_left (show i < (H.take (k + 1)).length by omega),
      List.getElem_take]
  have hgetR : ∀ i (hi1 : k + 1 ≤ i) (hi2 : i < H'.length),
      H'[i]'hi2 = H[i + 1]'(by omega) := fun i hi1 hi2 ↦ by
    simp only [H', List.getElem_append_right (show (H.take (k + 1)).length ≤ i by omega),
      List.getElem_drop, htake_len]
    congr 1; omega
  simp only [applyEventLinks, hdel, ↓reduceIte, hH'_eq]
  refine ⟨by simp [hp_sz], by simp [hn_sz],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hL.1.take, hL.1.drop, fun x hx y hy ↦ ?_⟩
    obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
    have hix' : ix < k + 1 := by rw [htake_len] at hix; exact hix
    rw [List.getElem_take, List.getElem_drop]
    exact hH_inc ix (k + 2 + iy) (by omega) (by rw [List.length_drop] at hiy; omega) (by omega)
  · intro hnil; have h0 : H'.length = 0 := by simp [hnil]
    omega
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact hL.2.2.1 v (List.mem_of_mem_take hv1)
    · exact hL.2.2.1 v (List.mem_of_mem_drop hv2)
  · intro i hi'
    by_cases h1 : i = k + 1
    · subst h1
      rw [hgetR (k + 1) le_rfl hi']
      have hidx : H[k + 1 + 1]'(by omega) = ev.c := by
        rw [show H[k + 1 + 1]'(by omega) = H[k + 2] by congr 1]; exact hc
      rw [hidx, arrSet_get_eq prev ev.c (some ev.a) (by omega)]
      simp only [show 0 < k + 1 by omega, ↓reduceDIte]
      rw [show H'[k + 1 - 1]'(by omega) = H'[k]'(by omega) by congr 1, hgetL k le_rfl, ha]
    · by_cases h2 : i ≤ k
      · rw [hgetL i h2]
        have hne : H[i] ≠ ev.c := by
          have := hH_inc i (k + 2) (by omega) hk (by omega); omega
        rw [arrSet_get_ne prev ev.c H[i] (some ev.a) (by omega) hne, hL.2.2.2.1 i (by omega)]
        split_ifs with h0
        · rw [hgetL (i - 1) (by omega)]
        · rfl
      · rw [hgetR i (by omega) hi']
        have hne : H[i + 1] ≠ ev.c := by
          have := hH_inc (k + 2) (i + 1) hk (by omega) (by omega); omega
        rw [arrSet_get_ne prev ev.c H[i + 1] (some ev.a) (by omega) hne,
          hL.2.2.2.1 (i + 1) (by omega)]
        simp only [show 0 < i + 1 by omega, show 0 < i by omega, ↓reduceDIte]
        rw [hgetR (i - 1) (by omega) (by omega)]
        congr 2; omega
  · intro i hi'
    by_cases h1 : i = k
    · rw [hgetL i (by omega)]
      have hhi : H[i]'(by omega) = ev.a := by rw [show H[i]'(by omega) = H[k] by congr 1]; exact ha
      rw [hhi, arrSet_get_eq next ev.a (some ev.c) (by omega)]
      simp only [show i + 1 < H'.length by omega, ↓reduceDIte]
      rw [hgetR (i + 1) (by omega) (by omega)]
      have hidx : H[i + 1 + 1]'(by omega) = ev.c := by
        rw [show H[i + 1 + 1]'(by omega) = H[k + 2] by congr 1; omega]; exact hc
      rw [hidx]
    · by_cases h2 : i < k
      · rw [hgetL i (by omega)]
        have hne : H[i] ≠ ev.a := by
          have := hH_inc i k (by omega) (by omega) h2; omega
        rw [arrSet_get_ne next ev.a H[i] (some ev.c) (by omega) hne, hL.2.2.2.2 i (by omega)]
        simp only [show i + 1 < H.length by omega, show i + 1 < H'.length by omega, ↓reduceDIte]
        rw [hgetL (i + 1) (by omega)]
      · rw [hgetR i (by omega) hi']
        have hne : H[i + 1] ≠ ev.a := by
          have := hH_inc k (i + 1) (by omega) (by omega) (by omega); omega
        rw [arrSet_get_ne next ev.a H[i + 1] (some ev.c) (by omega) hne,
          hL.2.2.2.2 (i + 1) (by omega)]
        by_cases hlt : i + 1 < H'.length
        · simp only [hlt, show i + 1 + 1 < H.length by omega, ↓reduceDIte]
          rw [hgetR (i + 1) (by omega) hlt]
        · simp only [hlt, show ¬(i + 1 + 1 < H.length) by omega, ↓reduceDIte]
  · intro x hx
    exact ⟨arrSet_get_ne prev ev.c x _ (by omega) (by omega),
      arrSet_get_ne next ev.a x _ (by omega) (by omega)⟩
  · intro x hx
    exact ⟨arrSet_get_ne prev ev.c x _ (by omega) (by omega),
      arrSet_get_ne next ev.a x _ (by omega) (by omega)⟩

/-- Applying a valid insertion event `(a, b, c)` to `(prev, next)` updates `IsLinkedList` to
`insertAfter H a b`, touching only indices `a, b, c ∈ [lo, hi)`. -/
theorem applyEventLinks_ins {prev next : Array (Option ℕ)} {lo hi n : ℕ} {H : List ℕ}
    (hp_sz : prev.size = n) (hn_sz : next.size = n) (hhi : hi ≤ n)
    (hL : IsLinkedList prev next lo hi H)
    {ev : HullMovieEvent} (hins : ev.isDel = false)
    (hab : ev.a < ev.b) (hbc : ev.b < ev.c)
    {k : ℕ} (hk : k + 1 < H.length) (ha : H[k] = ev.a) (hc : H[k + 1] = ev.c) :
    let res := applyEventLinks prev next ev
    res.1.size = n ∧ res.2.size = n ∧
    IsLinkedList res.1 res.2 lo hi (applyEventToList H ev) ∧
    (∀ x < lo, res.1[x]! = prev[x]! ∧ res.2[x]! = next[x]!) ∧
    (∀ x ≥ hi, res.1[x]! = prev[x]! ∧ res.2[x]! = next[x]!) := by
  have hH_inc := List.pairwise_iff_getElem.mp hL.1
  have ha_bd := hL.2.2.1 ev.a (ha ▸ List.getElem_mem (by omega))
  have hc_bd := hL.2.2.1 ev.c (hc ▸ List.getElem_mem hk)
  have hb_bd : lo ≤ ev.b ∧ ev.b < hi := ⟨by omega, by omega⟩
  set H' := H.take (k + 1) ++ ev.b :: H.drop (k + 1)
  have htake_len : (H.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
  have hH'_eq : applyEventToList H ev = H' := by
    simp only [applyEventToList, hins, Bool.false_eq_true, ↓reduceIte, ← ha]
    exact insertAfter_at_idx hL.1 (by omega) ev.b
  have hlen' : H'.length = H.length + 1 := by
    simp only [H', List.length_append, List.length_cons, htake_len, List.length_drop]; omega
  have hgetL : ∀ i (hi' : i ≤ k), H'[i]'(by omega) = H[i]'(by omega) := fun i hi' ↦ by
    simp only [H', List.getElem_append_left (show i < (H.take (k + 1)).length by omega),
      List.getElem_take]
  have hgetM : H'[k + 1]'(by omega) = ev.b := by
    simp only [H', List.getElem_append_right (show (H.take (k + 1)).length ≤ k + 1 by omega),
      htake_len, Nat.sub_self, List.getElem_cons_zero]
  have hgetR : ∀ i (hi1 : k + 2 ≤ i) (hi2 : i < H'.length),
      H'[i]'hi2 = H[i - 1]'(by omega) := fun i hi1 hi2 ↦ by
    simp only [H', List.getElem_append_right (show (H.take (k + 1)).length ≤ i by omega),
      htake_len]
    have hstep : (ev.b :: H.drop (k + 1))[i - (k + 1)]'(by simp; omega) =
        (ev.b :: H.drop (k + 1))[(i - (k + 2)) + 1]'(by simp; omega) := by congr 1; omega
    rw [hstep, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega
  have hp1_sz : (prev.set! ev.b (some ev.a)).size = n := by simp [hp_sz]
  have hn1_sz : (next.set! ev.a (some ev.b)).size = n := by simp [hn_sz]
  simp only [applyEventLinks, hins, Bool.false_eq_true, ↓reduceIte, hH'_eq]
  refine ⟨by simp [hp_sz], by simp [hn_sz],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hL.1.take, ⟨fun y hy ↦ ?_, hL.1.drop⟩, fun x hx y hy ↦ ?_⟩
    · obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [List.getElem_drop]
      have hge : ev.c ≤ H[k + 1 + iy]'(by rw [List.length_drop] at hiy; omega) := by
        by_cases h0 : iy = 0
        · subst h0; exact hc.ge
        · exact (hc ▸ hH_inc (k + 1) (k + 1 + iy) hk (by rw [List.length_drop] at hiy; omega)
            (by omega)).le
      omega
    · obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
      have hix' : ix < k + 1 := by rw [htake_len] at hix; exact hix
      rw [List.getElem_take]
      have hle : H[ix]'(by omega) ≤ ev.a := by
        by_cases h0 : ix = k
        · subst h0; exact ha.le
        · exact (ha ▸ hH_inc ix k (by omega) (by omega) (by omega)).le
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy'
        rw [List.getElem_drop]
        exact hH_inc ix (k + 1 + iy) (by omega) (by rw [List.length_drop] at hiy; omega) (by omega)
  · intro hnil; have h0 : H'.length = 0 := by simp [hnil]
    omega
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact hL.2.2.1 v (List.mem_of_mem_take hv1)
    · rcases List.mem_cons.mp hv2 with rfl | hv3
      · exact hb_bd
      · exact hL.2.2.1 v (List.mem_of_mem_drop hv3)
  · intro i hi'
    by_cases h1 : i = k + 1
    · subst h1
      rw [hgetM, arrSet_get_ne _ ev.c ev.b _ (by omega) (by omega),
        arrSet_get_eq prev ev.b (some ev.a) (by omega)]
      simp only [show 0 < k + 1 by omega, ↓reduceDIte]
      rw [show H'[k + 1 - 1]'(by omega) = H'[k]'(by omega) by congr 1, hgetL k le_rfl, ha]
    · by_cases h2 : i = k + 2
      · subst h2
        rw [hgetR (k + 2) le_rfl hi']
        have hidx : H[k + 2 - 1]'(by omega) = ev.c := by
          rw [show H[k + 2 - 1]'(by omega) = H[k + 1] by congr 1]; exact hc
        rw [hidx, arrSet_get_eq _ ev.c (some ev.b) (by omega)]
        simp only [show 0 < k + 2 by omega, ↓reduceDIte]
        rw [show H'[k + 2 - 1]'(by omega) = H'[k + 1]'(by omega) by congr 1, hgetM]
      · by_cases h3 : i ≤ k
        · rw [hgetL i h3]
          have hle : H[i] ≤ ev.a := by
            by_cases h0 : i = k; · subst h0; exact ha.le
            · exact (ha ▸ hH_inc i k (by omega) (by omega) (by omega)).le
          rw [arrSet_get_ne _ ev.c H[i] _ (by omega) (by omega),
            arrSet_get_ne prev ev.b H[i] _ (by omega) (by omega), hL.2.2.2.1 i (by omega)]
          split_ifs with h0
          · rw [hgetL (i - 1) (by omega)]
          · rfl
        · rw [hgetR i (by omega) hi']
          have hgt : ev.c < H[i - 1]'(by omega) :=
            hc ▸ hH_inc (k + 1) (i - 1) hk (by omega) (by omega)
          rw [arrSet_get_ne _ ev.c _ _ (by omega) (by omega),
            arrSet_get_ne prev ev.b _ _ (by omega) (by omega), hL.2.2.2.1 (i - 1) (by omega)]
          simp only [show 0 < i - 1 by omega, show 0 < i by omega, ↓reduceDIte]
          rw [hgetR (i - 1) (by omega) (by omega)]
  · intro i hi'
    by_cases h1 : i = k
    · rw [hgetL i (by omega)]
      have hhi : H[i]'(by omega) = ev.a := by rw [show H[i]'(by omega) = H[k] by congr 1]; exact ha
      rw [hhi, arrSet_get_ne _ ev.b ev.a _ (by omega) (by omega),
        arrSet_get_eq next ev.a (some ev.b) (by omega)]
      simp only [show i + 1 < H'.length by omega, ↓reduceDIte]
      rw [show H'[i + 1]'(by omega) = H'[k + 1]'(by omega) by congr 1; omega, hgetM]
    · by_cases h2 : i = k + 1
      · subst h2
        rw [hgetM, arrSet_get_eq _ ev.b (some ev.c) (by omega)]
        simp only [show k + 1 + 1 < H'.length by omega, ↓reduceDIte]
        rw [hgetR (k + 2) le_rfl (by omega)]
        have hidx : H[k + 2 - 1]'(by omega) = ev.c := by
          rw [show H[k + 2 - 1]'(by omega) = H[k + 1] by congr 1]; exact hc
        rw [hidx]
      · by_cases h3 : i < k
        · rw [hgetL i (by omega)]
          have hlt : H[i] < ev.a := ha ▸ hH_inc i k (by omega) (by omega) h3
          rw [arrSet_get_ne _ ev.b H[i] _ (by omega) (by omega),
            arrSet_get_ne next ev.a H[i] _ (by omega) (by omega), hL.2.2.2.2 i (by omega)]
          simp only [show i + 1 < H.length by omega, show i + 1 < H'.length by omega, ↓reduceDIte]
          rw [hgetL (i + 1) (by omega)]
        · rw [hgetR i (by omega) hi']
          have hge : ev.c ≤ H[i - 1]'(by omega) := by
            by_cases h0 : i = k + 2
            · subst h0
              have : H[k + 2 - 1]'(by omega) = H[k + 1] := by congr 1
              rw [this, hc]
            · exact (hc ▸ hH_inc (k + 1) (i - 1) hk (by omega) (by omega)).le
          rw [arrSet_get_ne _ ev.b _ _ (by omega) (by omega),
            arrSet_get_ne next ev.a _ _ (by omega) (by omega), hL.2.2.2.2 (i - 1) (by omega)]
          by_cases hlt : i + 1 < H'.length
          · simp only [hlt, show i - 1 + 1 < H.length by omega, ↓reduceDIte]
            rw [hgetR (i + 1) (by omega) hlt]
            congr 2; omega
          · simp only [hlt, show ¬(i - 1 + 1 < H.length) by omega, ↓reduceDIte]
  · intro x hx
    exact ⟨by rw [arrSet_get_ne _ ev.c x _ (by omega) (by omega),
        arrSet_get_ne prev ev.b x _ (by omega) (by omega)],
      by rw [arrSet_get_ne _ ev.b x _ (by omega) (by omega),
        arrSet_get_ne next ev.a x _ (by omega) (by omega)]⟩
  · intro x hx
    exact ⟨by rw [arrSet_get_ne _ ev.c x _ (by omega) (by omega),
        arrSet_get_ne prev ev.b x _ (by omega) (by omega)],
      by rw [arrSet_get_ne _ ev.b x _ (by omega) (by omega),
        arrSet_get_ne next ev.a x _ (by omega) (by omega)]⟩

/-- Exact kinetic movie specification for a subset `S ⊆ Finset.range R.size`:
1. `initH` is the exact 2D lower hull of `S` at `t → -∞` (i.e., of `(u_i, v_i)`).
2. `movie` is sorted non-decreasingly by `time3`.
3. Every event `ev ∈ movie` is a distinct valid 3D lower-hull face of `S` with exact `isDel`.
4. For every non-event time `t : ℝ` (not equal to `time3 a b c` for any triple in `S`), applying
   the prefix of `movie` with `time3 ≤
     t` to `initH` yields the exact 2D lower hull of `S` at `t`. -/
@[expose] def IsExactMovie (ε₁ ε₂ : ℝ) (R : Array Point2D) (S : Finset ℕ)
    (initH : List ℕ) (movie : List HullMovieEvent) : Prop :=
  IsLowerHullList (fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2)) S initH ∧
  movie.Pairwise (fun e₁ e₂ ↦
    time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) ∧
  (movie.map (fun e ↦ (e.a, e.b, e.c))).Nodup ∧
  (∀ ev ∈ movie,
    ValidLowerHullFaceOn R S ev.a ev.b ev.c ∧
    ev.isDel = lexPos2Bool (cross2DMax R[ev.a]! R[ev.b]! R[ev.c]!)) ∧
  (∀ t : ℝ,
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → time3 ε₁ ε₂ R[a]! R[b]! R[c]! ≠ t) →
    IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! t) S
      ((movie.filter (fun e ↦
        @decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t) (Classical.propDecidable _))).foldl
          applyEventToList initH))

/-- Every exact movie on `S` has length `≤ 3 * S.card`. -/
theorem isExactMovie_length_le {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    {initH : List ℕ} {movie : List HullMovieEvent} (hM : IsExactMovie ε₁ ε₂ R S initH movie) :
    movie.length ≤ 3 * S.card := by
  have h1 := validLowerHullFaces_card_le hchain hS_lt hM.2.2.1 (fun t ht ↦ by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp ht
    exact (hM.2.2.2.1 ev hev).1)
  simpa using h1

/-- **Completeness of `IsExactMovie` (`isExactMovie_complete`)**:
Every `ValidLowerHullFaceOn R S a b c` appears as an event in any exact kinetic movie on `S`. -/
theorem isExactMovie_complete {ε₁ ε₂ : ℝ} {R : Array Point2D} {S : Finset ℕ}
    (hchain : IsMaximalChain R.toList) (hS_lt : ∀ m ∈ S, m < R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    {initH : List ℕ} {movie : List HullMovieEvent} (hM : IsExactMovie ε₁ ε₂ R S initH movie)
    {a b c : ℕ} (hv : ValidLowerHullFaceOn R S a b c) :
    ∃ ev ∈ movie, ev.a = a ∧ ev.b = b ∧ ev.c = c := by
  classical
  have hab : a < b := hv.2.2.2.1; have hbc : b < c := hv.2.2.2.2.1
  set t0 := time3 ε₁ ε₂ R[a]! R[b]! R[c]!
  have hD := h2D a b c (hS_lt _ hv.1) (hS_lt _ hv.2.1) (hS_lt _ hv.2.2.1)
    (by omega) (by omega) (by omega)
  have habove0 := (validLowerHullFaceOn_iff_collinear_above hchain hS_lt h2D h3D
    hv.1 hv.2.1 hv.2.2.1 hab hbc).mp hv
  -- Pick `δ > 0` smaller than all nonzero gaps `|time3 i j k - t0|` and keeping every `m ≠ a,b,c`
  -- strictly above line `a — c`, `a — b`, `b — c` at BOTH `t0 - δ` and `t0 + δ`!
  let slist := S.toList
  let trips := slist.flatMap fun i ↦ slist.flatMap fun j ↦ slist.map fun k ↦ (i, j, k)
  let gaps_t : List ℝ := trips.map fun t ↦
    if |time3 ε₁ ε₂ R[t.1]! R[t.2.1]! R[t.2.2]! - t0| ≠ (0 : ℝ) then
      |time3 ε₁ ε₂ R[t.1]! R[t.2.1]! R[t.2.2]! - t0|
    else (1 : ℝ)
  let gaps_m : List ℝ := slist.map fun m ↦
    if (0 : ℝ) < cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0) (projT ε₁ ε₂ R[m]! t0) then
      cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0) (projT ε₁ ε₂ R[m]! t0) /
        ((1 : ℝ) + |cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!) (dual2DEps ε₁ R[m]!)|)
    else (1 : ℝ)
  have hpos_all : ∀ x ∈ (gaps_t ++ gaps_m), 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      split_ifs with h
      · exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
      · exact one_pos
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      split_ifs with h
      · exact div_pos h (by positivity)
      · exact one_pos
  have hex_δ_gen : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ l, δ < x := by
    intro l; induction l with
    | nil => intro _; exact ⟨1, one_pos, fun _ h ↦ by simp at h⟩
    | cons d ds ih =>
      intro hpos
      have hd := hpos d List.mem_cons_self
      obtain ⟨δ, hδ, hall⟩ := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
      refine ⟨min (d / 2) δ, lt_min (by linarith) hδ, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact lt_of_le_of_lt (min_le_left ..) (by linarith)
      · exact lt_of_le_of_lt (min_le_right ..) (hall x hx')
  obtain ⟨δ, hδ, hδ_lt⟩ := hex_δ_gen (gaps_t ++ gaps_m) hpos_all
  have hnon_ev : ∀ s : ℝ, (s = t0 - δ ∨ s = t0 + δ) →
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → time3 ε₁ ε₂ R[i]! R[j]! R[k]! ≠ s := by
    intro s hs i hi j hj k hk _ _ heq
    have hm_t : (i, j, k) ∈ trips :=
      List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi,
        List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr hj,
          List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hk, rfl⟩⟩⟩
    have hgap : |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| = δ := by
      rcases hs with rfl | rfl
      · rw [heq, show t0 - δ - t0 = -δ by ring, abs_neg, abs_of_pos hδ]
      · rw [heq, show t0 + δ - t0 = δ by ring, abs_of_pos hδ]
    have hmem_g : (if |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| ≠ 0 then
        |time3 ε₁ ε₂ R[i]! R[j]! R[k]! - t0| else 1) ∈ gaps_t ++ gaps_m :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(i, j, k), hm_t, rfl⟩)
    have hlt := hδ_lt _ hmem_g
    rw [hgap] at hlt
    split_ifs at hlt with h0
    · linarith
    · exact h0 (ne_of_gt hδ)
  have hH_neg := hM.2.2.2.2 (t0 - δ) (hnon_ev _ (Or.inl rfl))
  have hH_pos := hM.2.2.2.2 (t0 + δ) (hnon_ev _ (Or.inr rfl))
  set Hm := (movie.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 - δ))).foldl
    applyEventToList initH
  set Hp := (movie.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ))).foldl
    applyEventToList initH
  -- Every `m ∈ S \ {a, b, c}` lies strictly above line `a — c` at BOTH `t0 - δ` and `t0 + δ`:
  have habove_s : ∀ s, (s = t0 - δ ∨ s = t0 + δ) →
      ∀ m ∈ S, m ≠ a → m ≠ b → m ≠ c →
        0 < cross2D (projT ε₁ ε₂ R[a]! s) (projT ε₁ ε₂ R[c]! s) (projT ε₁ ε₂ R[m]! s) := by
    intro s hs m hm hma hmb hmc
    have hnum_pos := habove0 m hm hma hmb hmc
    have hm_g : (if 0 < cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0)
        (projT ε₁ ε₂ R[m]! t0) then
        cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0) (projT ε₁ ε₂ R[m]! t0) /
          (1 + |cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!) (dual2DEps ε₁ R[m]!)|)
        else 1) ∈ gaps_t ++ gaps_m :=
      List.mem_append_right _ (List.mem_map.mpr ⟨m, Finset.mem_toList.mpr hm, rfl⟩)
    have hlt := hδ_lt _ hm_g
    split_ifs at hlt with h0
    swap
    · exact (h0 hnum_pos).elim
    have hden : 0 < 1 + |cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!)
        (dual2DEps ε₁ R[m]!)| := by positivity
    have hmul : δ * (1 + |cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!)
        (dual2DEps ε₁ R[m]!)|) <
        cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0) (projT ε₁ ε₂ R[m]! t0) :=
      (lt_div_iff₀ hden).mp hlt
    have hdiff : cross2D (projT ε₁ ε₂ R[a]! s) (projT ε₁ ε₂ R[c]! s) (projT ε₁ ε₂ R[m]! s) =
        cross2D (projT ε₁ ε₂ R[a]! t0) (projT ε₁ ε₂ R[c]! t0) (projT ε₁ ε₂ R[m]! t0) -
        (s - t0) * cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!) (dual2DEps ε₁ R[m]!) := by
      rw [cross2D_projT, cross2D_projT]; ring
    rw [hdiff]
    set D_m := cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[c]!) (dual2DEps ε₁ R[m]!)
    rcases hs with rfl | rfl
    · have hst : (t0 - δ) - t0 = -δ := by ring
      rw [hst]
      nlinarith [neg_abs_le D_m, abs_nonneg D_m]
    · have hst : (t0 + δ) - t0 = δ := by ring
      rw [hst]
      nlinarith [le_abs_self D_m, abs_nonneg D_m]
  -- Prove that at any time `s ∈ {t0 - δ, t0 + δ}`, `b ∈ H(s) ↔ 0 < cross2D (projT a s) (projT b s)
  -- (projT c s)`:
  have hx_S : ∀ s : ℝ, ∀ i ∈ S, ∀ j ∈ S, i < j →
    (projT ε₁ ε₂ R[i]! s).1 < (projT ε₁ ε₂ R[j]! s).1 :=
    fun _ i hi j hj hij ↦ by
      change R[i]!.1 < R[j]!.1
      rw [getElem!_pos R i (hS_lt i hi), getElem!_pos R j (hS_lt j hj)]
      exact (hchain i j (by simpa using hS_lt i hi) (by simpa using hS_lt j hj) hij).1
  have hb_mem_iff : ∀ s (hs : s = t0 - δ ∨ s = t0 + δ) (H : List ℕ),
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S H →
      (b ∈ H ↔ 0 < cross2D (projT ε₁ ε₂ R[a]! s) (projT ε₁ ε₂ R[b]! s) (projT ε₁ ε₂ R[c]! s)) := by
    intro s hs H hH
    let Ps : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! s
    have hab_s := habove_s s hs
    have hxab : (Ps a).1 < (Ps b).1 := hx_S s a hv.1 b hv.2.1 hab
    have hxbc : (Ps b).1 < (Ps c).1 := hx_S s b hv.2.1 c hv.2.2.1 hbc
    have hxac : (Ps a).1 < (Ps c).1 := lt_trans hxab hxbc
    constructor
    · intro hbH
      -- `b ∈ H`, so `b` cannot lie strictly above segment `a — c` (else `a, c` cannot both lie `≥`
      -- the supporting edge of `H` at `b`, same contradiction as in `isLowerHullList_unique`!):
      by_contra hle; push Not at hle
      have hne0 : cross2D (Ps a) (Ps b) (Ps c) ≠ 0 := by
        intro h0
        have hlin := cross2D_projT ε₁ ε₂ R[a]! R[b]! R[c]! s
        rw [h0] at hlin
        have hs_eq : s = t0 := by
          simp only [t0, time3_eq]; rw [eq_div_iff hD.1]; linarith
        exact hnon_ev s hs a hv.1 b hv.2.1 c hv.2.2.1 hab hbc hs_eq.symm
      have hneg : cross2D (Ps a) (Ps b) (Ps c) < 0 := lt_of_le_of_ne hle hne0
      have hpos_ac : 0 < cross2D (Ps a) (Ps c) (Ps b) := by
        have : cross2D (Ps a) (Ps c) (Ps b) = -cross2D (Ps a) (Ps b) (Ps c) := by
          simp only [cross2D_eq]; ring
        linarith
      obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hbH
      have hHpos : 0 < H.length := List.length_pos_iff.mpr hH.2.1
      have h0le : H[0] ≤ a := by
        have := (hH.2.2.2.1 a hv.1).1; rwa [getElem!_pos H 0 hHpos] at this
      have hj0 : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        subst this; omega
      have hidx : H[j - 1 + 1]'(by omega) = b := by
        rw [show H[j - 1 + 1]'(by omega) = H[j] by congr 1; omega]; exact hjb
      have ha_ge : 0 ≤ cross2D (Ps H[j - 1]) (Ps b) (Ps a) := by
        by_cases heq : a = H[j - 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · have h1 := isLowerHullList_edge_above (hx_S s) hH (show j - 1 + 1 < H.length by omega)
            hv.1 heq (by rw [hidx]; omega)
          rw [hidx] at h1; exact h1.le
      have hc_ge : 0 ≤ cross2D (Ps H[j - 1]) (Ps b) (Ps c) := by
        by_cases heq : c = H[j - 1]
        · rw [heq]; simp only [cross2D_eq]; linarith
        · have h1 := isLowerHullList_edge_above (hx_S s) hH (show j - 1 + 1 < H.length by omega)
            hv.2.2.1 heq (by rw [hidx]; omega)
          rw [hidx] at h1; exact h1.le
      have hxH : (Ps H[j - 1]).1 < (Ps b).1 :=
        hx_S s _ (hH.2.2.1 _ (List.getElem_mem _)) b hv.2.1
          (hjb ▸ List.pairwise_iff_getElem.mp hH.1 (j - 1) j (by omega) hj (by omega))
      have hident : ((Ps c).1 - (Ps a).1) * cross2D (Ps H[j - 1]) (Ps b) (Ps b) =
          ((Ps c).1 - (Ps b).1) * cross2D (Ps H[j - 1]) (Ps b) (Ps a) +
          ((Ps b).1 - (Ps a).1) * cross2D (Ps H[j - 1]) (Ps b) (Ps c) +
          ((Ps b).1 - (Ps H[j - 1]).1) * cross2D (Ps a) (Ps c) (Ps b) := by
        simp only [cross2D_eq]; ring
      have h0 : cross2D (Ps H[j - 1]) (Ps b) (Ps b) = 0 := by simp only [cross2D_eq]; ring
      rw [h0, mul_zero] at hident
      nlinarith [mul_nonneg (show 0 ≤ (Ps c).1 - (Ps b).1 by linarith) ha_ge,
        mul_nonneg (show 0 ≤ (Ps b).1 - (Ps a).1 by linarith) hc_ge,
        mul_pos (show 0 < (Ps b).1 - (Ps H[j - 1]).1 by linarith) hpos_ac]
    · intro hpos
      -- `0 < cross2D a b c` means `b` lies strictly BELOW segment `a — c`, while all other `m` lie
      -- strictly ABOVE line `a — c`: so `b` cannot lie above ANY segment `H[k] — H[k+1]` with
      -- `H[k] < b < H[k+1]`!
      by_contra hbH
      have hHpos : 0 < H.length := List.length_pos_iff.mpr hH.2.1
      have hHlast : H.length - 1 < H.length := Nat.sub_lt hHpos one_pos
      have h0lt : H[0] < b := by
        have h0le : H[0] ≤ b := by
          have := (hH.2.2.2.1 b hv.2.1).1; rwa [getElem!_pos H 0 hHpos] at this
        exact lt_of_le_of_ne h0le (fun heq ↦ hbH (heq ▸ List.getElem_mem hHpos))
      have hlast_lt : b < H[H.length - 1] := by
        have hle : b ≤ H[H.length - 1] := by
          have := (hH.2.2.2.1 b hv.2.1).2; rwa [getElem!_pos H (H.length - 1) hHlast] at this
        exact lt_of_le_of_ne hle (fun heq ↦ hbH (heq ▸ List.getElem_mem hHlast))
      have hex_k : ∃ k, ∃ hk : k + 1 < H.length, H[k] < b ∧ b < H[k + 1] := by
        have hfind : ∀ n (hn : n < H.length), H[n] < b →
            ∃ k, ∃ hk : k + 1 < H.length, H[k] < b ∧ b < H[k + 1] := by
          intro n hn hlt
          induction hrem : H.length - 1 - n generalizing n with
          | zero =>
            have hbn : H[n]'hn = H[H.length - 1]'hHlast := by congr 1; omega
            rw [hbn] at hlt; omega
          | succ r ih =>
            have hn1 : n + 1 < H.length := by omega
            rcases lt_trichotomy b H[n + 1] with hlt' | heq | hgt'
            · exact ⟨n, hn1, hlt, hlt'⟩
            · exact (hbH (heq ▸ List.getElem_mem hn1)).elim
            · exact ih (n + 1) hn1 hgt' (by omega)
        exact hfind 0 hHpos h0lt
      obtain ⟨k, hk, h1, h2⟩ := hex_k
      have hab_b := hH.2.2.2.2.2 k hk b hv.2.1 h1 h2
      -- Both `H[k]` and `H[k + 1]` lie `≥` line `a — c`, while `b` lies strictly BELOW `a — c`!
      have hge_ac : ∀ m ∈ S, m ≠ b → 0 ≤ cross2D (Ps a) (Ps c) (Ps m) := fun m hm hmb ↦ by
        by_cases hm' : m = a ∨ m = c
        · rcases hm' with rfl | rfl <;> (simp only [cross2D_eq]; ring_nf; linarith)
        · push Not at hm'; exact (hab_s m hm hm'.1 hmb hm'.2).le
      have hHk_ge := hge_ac H[k] (hH.2.2.1 _ (List.getElem_mem _)) (by omega)
      have hHk1_ge := hge_ac H[k + 1] (hH.2.2.1 _ (List.getElem_mem _)) (by omega)
      have hx1 : (Ps H[k]).1 < (Ps b).1 := hx_S s _ (hH.2.2.1 _ (List.getElem_mem _)) b hv.2.1 h1
      have hx2 : (Ps b).1 < (Ps H[k + 1]).1 :=
        hx_S s b hv.2.1 _ (hH.2.2.1 _ (List.getElem_mem _)) h2
      have hident : ((Ps H[k + 1]).1 - (Ps H[k]).1) * cross2D (Ps a) (Ps c) (Ps b) =
          ((Ps H[k + 1]).1 - (Ps b).1) * cross2D (Ps a) (Ps c) (Ps H[k]) +
          ((Ps b).1 - (Ps H[k]).1) * cross2D (Ps a) (Ps c) (Ps H[k + 1]) +
          ((Ps c).1 - (Ps a).1) * cross2D (Ps H[k]) (Ps H[k + 1]) (Ps b) := by
        simp only [cross2D_eq]; ring
      have hneg_ac : cross2D (Ps a) (Ps c) (Ps b) < 0 := by
        have : cross2D (Ps a) (Ps c) (Ps b) = -cross2D (Ps a) (Ps b) (Ps c) := by
          simp only [cross2D_eq]; ring
        linarith
      nlinarith [mul_nonneg (show 0 ≤ (Ps H[k + 1]).1 - (Ps b).1 by linarith) hHk_ge,
        mul_nonneg (show 0 ≤ (Ps b).1 - (Ps H[k]).1 by linarith) hHk1_ge,
        mul_pos (show 0 < (Ps c).1 - (Ps a).1 by linarith) hab_b]
  -- At `t0 - δ` and `t0 + δ`, `cross2D a b c` has OPPOSITE signs (`± δ * D`), so `b ∈ Hm ↔ b ∉ Hp`!
  have hflip : ¬(b ∈ Hm ↔ b ∈ Hp) := by
    rw [hb_mem_iff (t0 - δ) (Or.inl rfl) Hm hH_neg, hb_mem_iff (t0 + δ) (Or.inr rfl) Hp hH_pos]
    have hm_val : cross2D (projT ε₁ ε₂ R[a]! (t0 - δ)) (projT ε₁ ε₂ R[b]! (t0 - δ))
        (projT ε₁ ε₂ R[c]! (t0 - δ)) =
        δ * cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) := by
      rw [cross2D_projT]; simp only [t0, time3_eq]; field_simp [hD.1]; ring
    have hp_val : cross2D (projT ε₁ ε₂ R[a]! (t0 + δ)) (projT ε₁ ε₂ R[b]! (t0 + δ))
        (projT ε₁ ε₂ R[c]! (t0 + δ)) =
        -(δ * cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!)) := by
      rw [cross2D_projT]; simp only [t0, time3_eq]; field_simp [hD.1]; ring
    rw [hm_val, hp_val]
    rcases lt_or_gt_of_ne hD.1 with hneg | hpos
    · have h1 : δ * cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) < 0 :=
        mul_neg_of_pos_of_neg hδ hneg
      intro hiff; linarith [hiff.mpr (by linarith)]
    · have h1 : 0 < δ * cross2D (dual2DEps ε₁ R[a]!) (dual2DEps ε₁ R[b]!) (dual2DEps ε₁ R[c]!) :=
        mul_pos hδ hpos
      intro hiff; linarith [hiff.mp h1]
  -- Since `movie` is sorted by `time3`, the filtered lists differ by a middle chunk of events with
  -- `time3 ∈ (t0 - δ, t0 + δ]`, i.e., `time3 = t0`!
  have hsplit_filt : ∀ (l : List HullMovieEvent),
      l.Pairwise (fun e₁ e₂ ↦
        time3 ε₁ ε₂ R[e₁.a]! R[e₁.b]! R[e₁.c]! ≤ time3 ε₁ ε₂ R[e₂.a]! R[e₂.b]! R[e₂.c]!) →
      l.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ)) =
      l.filter (fun e ↦ decide (time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 - δ)) ++
      l.filter (fun e ↦ decide (t0 - δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ∧
        time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ)) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons e es ih =>
      intro hpw
      have hpc := List.pairwise_cons.mp hpw
      simp only [List.filter_cons]
      by_cases h1 : time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 - δ
      · have h2 : time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ := by linarith
        have h3 : ¬(t0 - δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ∧
            time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ) := fun hh ↦ by linarith [hh.1]
        rw [decide_eq_true h2, decide_eq_true h1, decide_eq_false h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.cons_append]
        congr 1; exact ih hpc.2
      · have hnil : es.filter (fun x ↦ decide (time3 ε₁ ε₂ R[x.a]! R[x.b]! R[x.c]! ≤ t0 - δ)) =
            [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp only [decide_eq_true_eq]; have := hpc.1 x hx; linarith
        by_cases h2 : time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ
        · have h3 : t0 - δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ∧
              time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ := ⟨by linarith, h2⟩
          rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h3]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [ih hpc.2, hnil, List.nil_append, List.nil_append]
        · have h3 : ¬(t0 - δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ∧
              time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ) := fun hh ↦ h2 hh.2
          rw [decide_eq_false h2, decide_eq_false h1, decide_eq_false h3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih hpc.2
  set mid := movie.filter (fun e ↦ decide (t0 - δ < time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ∧
    time3 ε₁ ε₂ R[e.a]! R[e.b]! R[e.c]! ≤ t0 + δ))
  have hHp_eq : Hp = mid.foldl applyEventToList Hm := by
    dsimp only [Hp, Hm, mid]
    rw [hsplit_filt movie hM.2.1, List.foldl_append]
  -- If NO event `ev ∈ mid` had `ev.b = b`, then `b ∈ mid.foldl applyEventToList Hm ↔ b ∈ Hm`!
  have hstep_pres : ∀ (H : List ℕ) (ev : HullMovieEvent), ev.b ≠ b →
      (b ∈ applyEventToList H ev ↔ b ∈ H) := by
    intro H ev hne
    simp only [applyEventToList]
    split_ifs
    · exact List.mem_erase_of_ne hne.symm
    · induction H with
      | nil => simp [insertAfter]
      | cons x xs ih =>
        simp only [insertAfter]
        split_ifs
        · simp only [List.mem_cons]; constructor
          · rintro (rfl | rfl | h)
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr h
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
        · simp only [List.mem_cons, ih]
  have hex_b : ∃ ev ∈ mid, ev.b = b := by
    by_contra hall; push Not at hall
    have hsame : ∀ (l : List HullMovieEvent) (H : List ℕ), (∀ ev ∈ l, ev.b ≠ b) →
        (b ∈ l.foldl applyEventToList H ↔ b ∈ H) := by
      intro l; induction l with
      | nil => intro H _; exact Iff.rfl
      | cons e es ih =>
        intro H hne
        simp only [List.foldl_cons]
        exact (ih _ (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))).trans
          (hstep_pres H e (hne e List.mem_cons_self))
    have hiff := hsame mid Hm hall
    rw [← hHp_eq] at hiff
    exact hflip hiff.symm
  obtain ⟨ev, hev_mid, hevb⟩ := hex_b
  obtain ⟨hev_mem, hev_rng⟩ := List.mem_filter.mp hev_mid
  have hev_rng' : t0 - δ < time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! ∧
      time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! ≤ t0 + δ := by simpa using hev_rng
  have hev_v := (hM.2.2.2.1 ev hev_mem).1
  -- Show `time3 ev = t0` (since `|time3 ev - t0| ≤ δ` and `δ <` every nonzero gap!):
  have hteq : time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! = t0 := by
    by_contra hne
    have hm_t : (ev.a, ev.b, ev.c) ∈ trips :=
      List.mem_flatMap.mpr ⟨ev.a, Finset.mem_toList.mpr hev_v.1,
        List.mem_flatMap.mpr ⟨ev.b, Finset.mem_toList.mpr hev_v.2.1,
          List.mem_map.mpr ⟨ev.c, Finset.mem_toList.mpr hev_v.2.2.1, rfl⟩⟩⟩
    have hne0 : |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| ≠ 0 :=
      abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hmem_g : (if |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| ≠ 0 then
        |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| else 1) ∈ gaps_t ++ gaps_m :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(ev.a, ev.b, ev.c), hm_t, rfl⟩)
    have hlt := hδ_lt _ hmem_g
    have hif : (if |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| ≠ 0 then
        |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| else 1) =
        |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| := by simp [hne0]
    rw [hif] at hlt
    have hle : |time3 ε₁ ε₂ R[ev.a]! R[ev.b]! R[ev.c]! - t0| ≤ δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- By `simultaneous_events_disjoint_interval`, since `ev.b = b ∈ (a, c)` overlaps `(ev.a, ev.c)`,
  -- `(ev.a, ev.b, ev.c) = (a, b, c)`!
  have heq_abc : (ev.a, ev.b, ev.c) = (a, b, c) := by
    by_contra hne
    rcases simultaneous_events_disjoint_interval hchain hS_lt h2D h3D hev_v hv hne hteq with
      h1 | h2
    · have := hev_v.2.2.2.2.1; omega
    · have := hev_v.2.2.2.1; omega
  exact ⟨ev, hev_mem, congrArg Prod.fst heq_abc, congrArg (fun x ↦ x.2.1) heq_abc,
    congrArg (fun x ↦ x.2.2) heq_abc⟩

end

end Papers.arxiv_2007_08123
