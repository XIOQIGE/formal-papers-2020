module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramGeom
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Perturbed Dual Triangulation Interface, Collinear Search, and Type F+ Extraction

Provides the shared dual-triangulation interface `IsPerturbedLowerHull R tris` produced by both
Chew's randomized `O(k)` construction (`LinearMax.lean`, Lemma 7) and Preparata–Hong's
deterministic `O(k log k)` construction (`RigidHull.lean`, Lemma 1), together with:

1. **Collinear-chain strict convexity & `O(log k)` binary search**: when all points of a maximal
   chain `R` are collinear, `diagramFn R[i] (a, b)` is strictly concave along `i`, so a direct
   binary search (`collinearMaxSearchM`) finds the global maximizer in `O(log k)` ticks.
2. **Unperturbed Type F+ filtering & dual vertices**: for any non-collinear maximal chain `R`,
   every Type F0 triangle (`cross2D (dual2D ...) = 0`) lies on the unperturbed 2D upper hull, so
   filtering to Type F+ faces (`0 < cross2D (dual2D ...)`) yields a conforming triangulation of
   `dual2D(R)` covering every site `m < R.size`, with pairwise disjoint open triangles and globally
   optimal Cramer-rule dual vertices `dualVert`.

## Main definitions
* `IsPerturbedLowerHull`: exact specification of a perturbed 3D lower-hull triangulation on `R`.
* `isCollinearChainM`, `collinearMaxSearchM`: `O(k)` collinearity check and `O(log k)` search.
* `dualVert`: exact unperturbed dual vertex `(a_t, b_t)` of a Type F+ triple.
* `filterTypeFPlusM`: `O(k)` filter retaining strictly positive unperturbed Type F+ triangles.

## Main results
* `collinear_diagramFn_strict_gt`, `collinear_det_pos_of_strict_between`: strict convexity along
  collinear triples.
* `collinearMaxSearchM_spec`: `O(log k)` exact global maximization on collinear maximal chains.
* `dualVert_global_max`, `dualVert_eq_iff_orientMax_zero`, `typeF0_is_upper_hull`.
* `filterTypeFPlusM_spec`, `typeFPlus_edge_twin_or_unpertHull`, `fplus_all_verts_present`,
  `fplus_openTri_disjoint`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Strict convexity along collinear triples & `O(log k)` collinear search -/

/-- Along any collinear triple `a, b, c` with `a.1 < b.1 < c.1` and `c.2 < b.2 < a.2`,
`diagramFn b q` strictly exceeds the corresponding convex combination of `diagramFn a q` and
`diagramFn c q` at every point `q ∈ ℝ²`. -/
theorem collinear_diagramFn_strict_gt {a b c : Point2D}
    (hxab : a.1 < b.1) (hxbc : b.1 < c.1) (hycb : c.2 < b.2) (hyba : b.2 < a.2)
    (hcol : cross2D (dual2D a) (dual2D b) (dual2D c) = 0) (q : Point2D) :
    let lam := (b.1 - a.1) / (c.1 - a.1)
    (1 - lam) * diagramFn a q + lam * diagramFn c q < diagramFn b q := by
  dsimp only
  have hca : 0 < c.1 - a.1 := by linarith
  have hcol' : (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2) := by
    simp only [cross2D_eq, dual2D_eq] at hcol; linarith
  have hyb : b.2 = (1 - (b.1 - a.1) / (c.1 - a.1)) * a.2 +
      ((b.1 - a.1) / (c.1 - a.1)) * c.2 := by
    field_simp [ne_of_gt hca]; linarith
  have hdiff : diagramFn b q -
      ((1 - (b.1 - a.1) / (c.1 - a.1)) * diagramFn a q +
        ((b.1 - a.1) / (c.1 - a.1)) * diagramFn c q) =
      ((b.1 - a.1) * (c.1 - b.1) * (a.2 - c.2)) / (c.1 - a.1) := by
    simp only [diagramFn_eq]
    rw [hyb]
    field_simp [ne_of_gt hca]
    ring
  have hpos : 0 < ((b.1 - a.1) * (c.1 - b.1) * (a.2 - c.2)) / (c.1 - a.1) :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hca
  linarith

/-- Corollary: no 3 collinear sites on a maximal chain can have `(orientMax ...).1 ≥ 0` with `b`
strictly between `a` and `c` unless `(a, b, c)` is non-coplanar with `lift_0(b)` strictly below. -/
theorem collinear_det_pos_of_strict_between {a b c m : Point2D}
    (hxab : a.1 < b.1) (hxbc : b.1 < c.1) (hycb : c.2 < b.2) (hyba : b.2 < a.2)
    (hcol : cross2D (dual2D a) (dual2D b) (dual2D c) = 0) :
    (c.1 - a.1) * (diagramFn b (0, 0) -
      ((1 - (b.1 - a.1) / (c.1 - a.1)) * diagramFn a (0, 0) +
        ((b.1 - a.1) / (c.1 - a.1)) * diagramFn c (0, 0))) =
      (b.1 - a.1) * (c.1 - b.1) * (a.2 - c.2) ∧
    0 < (b.1 - a.1) * (c.1 - b.1) * (a.2 - c.2) ∧
    (orientMax a b c m).1 =
      (cross2D (dual2D c) (dual2D a) (dual2D m)) *
        ((b.1 - a.1) * (c.1 - b.1) * (a.2 - c.2)) / (c.1 - a.1) := by
  have hca : 0 < c.1 - a.1 := by linarith
  have hcol' : (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2) := by
    simp only [cross2D_eq, dual2D_eq] at hcol; linarith
  have hyb : b.2 = (1 - (b.1 - a.1) / (c.1 - a.1)) * a.2 +
      ((b.1 - a.1) / (c.1 - a.1)) * c.2 := by
    field_simp [ne_of_gt hca]; linarith
  refine ⟨?_, mul_pos (mul_pos (by linarith) (by linarith)) (by linarith), ?_⟩
  · simp only [diagramFn_eq]; rw [hyb]; field_simp [ne_of_gt hca]; ring
  · simp only [orientMax_eq, det4Pt_eq, dual2D_eq, cross2D_eq]
    rw [hyb]
    field_simp [ne_of_gt hca]
    ring

/-- Check in `R.size` ticks whether all points of `R` are collinear with `R[0]` and
`R[R.size - 1]`. -/
noncomputable def isCollinearChainM (R : Array Point2D) : TimeM ℕ Bool :=
  let rec loop : ℕ → Bool → TimeM ℕ Bool
    | 0, acc => pure acc
    | k + 1, acc => do
      TimeM.tick 1
      let i := R.size - 1 - k
      let ok := decide (cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) = 0)
      loop k (acc && ok)
  loop R.size true

/-- Exact specification of `isCollinearChainM`: `R.size` ticks and exact collinearity test. -/
theorem isCollinearChainM_spec (R : Array Point2D) :
    (isCollinearChainM R).time = R.size ∧
    ((isCollinearChainM R).ret = true ↔
      ∀ i < R.size, cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) = 0) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ R.size) (acc : Bool),
      (isCollinearChainM.loop R k acc).time = k ∧
      ((isCollinearChainM.loop R k acc).ret = true ↔
        acc = true ∧
        ∀ i, R.size - k ≤ i → i < R.size →
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) = 0) := by
    intro k; induction k with
    | zero =>
      intro _ acc
      simp only [isCollinearChainM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero]
      exact ⟨trivial, ⟨fun h ↦ ⟨h, fun _ h1 h2 ↦ by omega⟩, fun h ↦ h.1⟩⟩
    | succ k ih =>
      intro hk acc
      set i0 := R.size - 1 - k
      have hrec := ih (by omega)
        (acc && decide (cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i0]!) = 0))
      simp only [isCollinearChainM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      have ht := hrec.1
      dsimp only [i0] at ht
      refine ⟨by omega, ?_⟩
      change (isCollinearChainM.loop R k
        (acc && decide (cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i0]!) = 0))).ret =
          true ↔ _
      rw [hrec.2, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ha, h0⟩, hrest⟩
        refine ⟨ha, fun i h1 h2 ↦ ?_⟩
        by_cases heq : i = i0
        · rw [heq]; exact h0
        · exact hrest i (by omega) h2
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall i0 (by omega) (by omega)⟩, fun i h1 h2 ↦ hall i (by omega) h2⟩
  have h0 := hloop R.size le_rfl true
  simp only [isCollinearChainM, Nat.sub_self, Nat.zero_le, true_imp_iff, true_and] at h0 ⊢
  exact h0

/-- Binary search for the maximum of `diagramFn R[i] (a, b)` on a collinear maximal chain `R`. -/
noncomputable def collinearMaxSearchAuxM (R : Array Point2D) (a b : ℝ) :
    ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | 0, lo, _ => pure lo
  | fuel + 1, lo, hi => do
    TimeM.tick 1
    if hi ≤ lo then
      pure lo
    else
      let mid := (lo + hi) / 2
      if diagramFn R[mid]! (a, b) ≤ diagramFn R[mid + 1]! (a, b) then
        collinearMaxSearchAuxM R a b fuel (mid + 1) hi
      else
        collinearMaxSearchAuxM R a b fuel lo mid

/-- Deterministic `O(log k)` maximizer query on a collinear maximal chain `R`. -/
noncomputable def collinearMaxSearchM (R : Array Point2D) (a b : ℝ) : TimeM ℕ ℕ :=
  collinearMaxSearchAuxM R a b (Nat.log 2 R.size + 2) 0 (R.size - 1)

/-- **Collinear Maximization Search Specification**: on any collinear maximal chain `R` (`R.size ≥
1`), `collinearMaxSearchM R a b` runs in `≤ Nat.log 2 R.size + 2` ticks (`O(log k)`) and returns
an index `i* < R.size` globally maximizing `diagramFn R[i] (a, b)` over all `i < R.size`. -/
theorem collinearMaxSearchM_spec {R : Array Point2D} (hpos : 0 < R.size)
    (hchain : IsMaximalChain R.toList)
    (hcol : ∀ i < R.size, cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) = 0)
    (a b : ℝ) :
    (collinearMaxSearchM R a b).time ≤ Nat.log 2 R.size + 2 ∧
    (collinearMaxSearchM R a b).ret < R.size ∧
    ∀ m < R.size,
      diagramFn R[m]! (a, b) ≤ diagramFn R[(collinearMaxSearchM R a b).ret]! (a, b) := by
  have haux : ∀ (fuel lo hi : ℕ), lo ≤ hi → hi < R.size → hi - lo < 2 ^ fuel →
      (∀ u < lo, diagramFn R[u]! (a, b) ≤ diagramFn R[lo]! (a, b)) →
      (∀ v, hi < v → v < R.size → diagramFn R[v]! (a, b) ≤ diagramFn R[hi]! (a, b)) →
      (collinearMaxSearchAuxM R a b fuel lo hi).time ≤ fuel ∧
      lo ≤ (collinearMaxSearchAuxM R a b fuel lo hi).ret ∧
      (collinearMaxSearchAuxM R a b fuel lo hi).ret ≤ hi ∧
      ∀ m < R.size, diagramFn R[m]! (a, b) ≤
        diagramFn R[(collinearMaxSearchAuxM R a b fuel lo hi).ret]! (a, b) := by
    intro fuel; induction fuel with
    | zero =>
      intro lo hi hle hhi hpow hlo hhi_dom
      have heq : lo = hi := by simp at hpow; omega
      subst heq
      simp only [collinearMaxSearchAuxM, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨le_rfl, le_rfl, le_rfl, fun m hm ↦ ?_⟩
      rcases lt_trichotomy m lo with hlt | rfl | hgt
      · exact hlo m hlt
      · exact le_rfl
      · exact hhi_dom m hgt hm
    | succ fuel ih =>
      intro lo hi hle hhi hpow hlo hhi_dom
      simp only [collinearMaxSearchAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      by_cases hdone : hi ≤ lo
      · have heq : lo = hi := by omega
        subst heq
        simp only [le_refl, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
        refine ⟨by omega, trivial, trivial, fun m hm ↦ ?_⟩
        rcases lt_trichotomy m lo with hlt | rfl | hgt
        · exact hlo m hlt
        · exact le_rfl
        · exact hhi_dom m hgt hm
      · simp only [hdone, ↓reduceIte]
        set mid := (lo + hi) / 2
        have hmid_lo : lo ≤ mid := by omega
        have hmid_lt : mid < hi := by omega
        by_cases hup : diagramFn R[mid]! (a, b) ≤ diagramFn R[mid + 1]! (a, b)
        · simp only [hup, ↓reduceIte]
          have hlo'' : ∀ u < mid + 1, diagramFn R[u]! (a, b) ≤ diagramFn R[mid + 1]! (a, b) := by
            intro u hu
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hult
            · exact hup
            · have hcol3 : cross2D (dual2D R[u]!) (dual2D R[mid]!) (dual2D R[mid + 1]!) = 0 := by
                have h0last : R[0]!.1 < R[R.size - 1]!.1 := by
                  have h := hchain 0 (R.size - 1) (by simpa using hpos)
                    (by simpa using (show R.size - 1 < R.size by omega)) (by omega)
                  simpa [getElem!_pos R 0 hpos, getElem!_pos R (R.size - 1) (by omega)] using h.1
                have hid : (R[R.size - 1]!.1 - R[0]!.1) *
                    cross2D (dual2D R[u]!) (dual2D R[mid]!) (dual2D R[mid + 1]!) =
                    (R[mid + 1]!.1 - R[mid]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[u]!) +
                    (R[u]!.1 - R[mid + 1]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[mid]!) +
                    (R[mid]!.1 - R[u]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[mid + 1]!) := by
                  simp only [cross2D_eq, dual2D_eq]; ring
                rw [hcol u (by omega), hcol mid (by omega), hcol (mid + 1) (by omega)] at hid
                have h0 : (R[R.size - 1]!.1 - R[0]!.1) *
                    cross2D (dual2D R[u]!) (dual2D R[mid]!) (dual2D R[mid + 1]!) = 0 := by linarith
                exact (mul_eq_zero.mp h0).resolve_left (by linarith)
              have h1 := hchain u mid (by simpa using (show u < R.size by omega))
                (by simpa using (show mid < R.size by omega)) hult
              have h2 := hchain mid (mid + 1) (by simpa using (show mid < R.size by omega))
                (by simpa using (show mid + 1 < R.size by omega)) (by omega)
              simp only [Array.getElem_toList] at h1 h2
              simp only [getElem!_pos R u (by omega), getElem!_pos R mid (by omega),
                getElem!_pos R (mid + 1) (by omega)] at hcol3 ⊢
              have hlt := collinear_diagramFn_strict_gt h1.1 h2.1 h2.2 h1.2 hcol3 (a, b)
              have hden : 0 < R[mid + 1].1 - R[u].1 := by linarith [h1.1, h2.1]
              have hl0 : 0 < (R[mid].1 - R[u].1) / (R[mid + 1].1 - R[u].1) :=
                div_pos (by linarith [h1.1]) hden
              have hl1 : (R[mid].1 - R[u].1) / (R[mid + 1].1 - R[u].1) < 1 :=
                (div_lt_one hden).mpr (by linarith [h2.1])
              rw [getElem!_pos R mid (by omega), getElem!_pos R (mid + 1) (by omega)] at hup
              nlinarith
          have hpow' : hi - (mid + 1) < 2 ^ fuel := by rw [pow_succ] at hpow; omega
          have hrec := ih (mid + 1) hi (by omega) hhi hpow' hlo'' hhi_dom
          exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2⟩
        · simp only [hup, ↓reduceIte]
          have hdn : diagramFn R[mid + 1]! (a, b) < diagramFn R[mid]! (a, b) := lt_of_not_ge hup
          have hhi' : ∀ v, mid < v → v < R.size →
              diagramFn R[v]! (a, b) ≤ diagramFn R[mid]! (a, b) := by
            intro v hv hvR
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv) with rfl | hvgt
            · exact hdn.le
            · have hcol3 : cross2D (dual2D R[mid]!) (dual2D R[mid + 1]!) (dual2D R[v]!) = 0 := by
                have h0last : R[0]!.1 < R[R.size - 1]!.1 := by
                  have h := hchain 0 (R.size - 1) (by simpa using hpos)
                    (by simpa using (show R.size - 1 < R.size by omega)) (by omega)
                  simpa [getElem!_pos R 0 hpos, getElem!_pos R (R.size - 1) (by omega)] using h.1
                have hid : (R[R.size - 1]!.1 - R[0]!.1) *
                    cross2D (dual2D R[mid]!) (dual2D R[mid + 1]!) (dual2D R[v]!) =
                    (R[v]!.1 - R[mid + 1]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[mid]!) +
                    (R[mid]!.1 - R[v]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[mid + 1]!) +
                    (R[mid + 1]!.1 - R[mid]!.1) *
                      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[v]!) := by
                  simp only [cross2D_eq, dual2D_eq]; ring
                rw [hcol mid (by omega), hcol (mid + 1) (by omega), hcol v hvR] at hid
                have h0 : (R[R.size - 1]!.1 - R[0]!.1) *
                    cross2D (dual2D R[mid]!) (dual2D R[mid + 1]!) (dual2D R[v]!) = 0 := by linarith
                exact (mul_eq_zero.mp h0).resolve_left (by linarith)
              have h1 := hchain mid (mid + 1) (by simpa using (show mid < R.size by omega))
                (by simpa using (show mid + 1 < R.size by omega)) (by omega)
              have h2 := hchain (mid + 1) v (by simpa using (show mid + 1 < R.size by omega))
                (by simpa using hvR) hvgt
              simp only [Array.getElem_toList] at h1 h2
              simp only [getElem!_pos R mid (by omega), getElem!_pos R (mid + 1) (by omega),
                getElem!_pos R v hvR] at hcol3 ⊢
              have hlt := collinear_diagramFn_strict_gt h1.1 h2.1 h2.2 h1.2 hcol3 (a, b)
              have hden : 0 < R[v].1 - R[mid].1 := by linarith [h1.1, h2.1]
              have hl0 : 0 < (R[mid + 1].1 - R[mid].1) / (R[v].1 - R[mid].1) :=
                div_pos (by linarith [h1.1]) hden
              have hl1 : (R[mid + 1].1 - R[mid].1) / (R[v].1 - R[mid].1) < 1 :=
                (div_lt_one hden).mpr (by linarith [h2.1])
              rw [getElem!_pos R mid (by omega), getElem!_pos R (mid + 1) (by omega)] at hdn
              nlinarith
          have hpow' : mid - lo < 2 ^ fuel := by rw [pow_succ] at hpow; omega
          have hrec := ih lo mid hmid_lo (by omega) hpow' hlo hhi'
          exact ⟨by omega, hrec.2.1, by omega, hrec.2.2.2⟩
  have hpow0 : R.size - 1 - 0 < 2 ^ (Nat.log 2 R.size + 2) := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) R.size
    have hle : 2 ^ (Nat.log 2 R.size + 1) ≤ 2 ^ (Nat.log 2 R.size + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hres := haux (Nat.log 2 R.size + 2) 0 (R.size - 1) (Nat.zero_le _) (by omega) hpow0
    (fun _ h ↦ by omega) (fun _ h1 h2 ↦ by omega)
  simp only [collinearMaxSearchM]
  exact ⟨hres.1, by omega, hres.2.2.2⟩

/-! ### Section 2: `IsPerturbedLowerHull` & exact unperturbed Type F+ geometry -/

/-- Directed edge `e ∈ {0, 1, 2}` of a triangle `t = (a, b, c)`. -/
@[expose] def triEdge (t : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (t.1, t.2.1)
  | 1 => (t.2.1, t.2.2)
  | _ => (t.2.2, t.1)

/-- Vertex opposite to edge `e ∈ {0, 1, 2}` of a triangle `t = (a, b, c)`. -/
@[expose] def triOpp (t : ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => t.2.2
  | 1 => t.1
  | _ => t.2.1

/-- Cyclic equivalence of two oriented triangle triples. -/
@[expose] def triCycEq (t₁ t₂ : ℕ × ℕ × ℕ) : Prop :=
  t₁ = t₂ ∨ t₁ = (t₂.2.1, t₂.2.2, t₂.1) ∨ t₁ = (t₂.2.2, t₂.1, t₂.2.1)

/-- Explicit case formula for `triEdge t e`. -/
theorem triEdge_eq (t : ℕ × ℕ × ℕ) (e : ℕ) :
    triEdge t e = match e with | 0 => (t.1, t.2.1) | 1 => (t.2.1, t.2.2) | _ => (t.2.2, t.1) := by
  cases e with | zero => rfl | succ n => cases n <;> rfl

/-- Explicit case formula for `triOpp t e`. -/
theorem triOpp_eq (t : ℕ × ℕ × ℕ) (e : ℕ) :
    triOpp t e = match e with | 0 => t.2.2 | 1 => t.1 | _ => t.2.1 := by
  cases e with | zero => rfl | succ n => cases n <;> rfl

/-- Characterization of cyclic triangle equivalence `triCycEq`. -/
theorem triCycEq_iff (t₁ t₂ : ℕ × ℕ × ℕ) :
    triCycEq t₁ t₂ ↔
      t₁ = t₂ ∨ t₁ = (t₂.2.1, t₂.2.2, t₂.1) ∨ t₁ = (t₂.2.2, t₂.1, t₂.2.1) := Iff.rfl

/-- Exact specification of the finite lower-hull triangulation `tris` of the symbolically perturbed
lifted points `lift3DEps ε₁ ε₂ R` for a maximal chain `R` (`R.size ≥ 3`). Produced by both Chew's
randomized `O(k)` algorithm (`LinearMax.lean`) and Preparata–Hong's deterministic `O(k log k)`
algorithm (`RigidHull.lean`). -/
@[expose] def IsPerturbedLowerHull (R : Array Point2D) (tris : Array (ℕ × ℕ × ℕ)) : Prop :=
  3 ≤ R.size ∧
  IsMaximalChain R.toList ∧
  tris.size ≤ 2 * R.size ∧
  (∀ i < tris.size, ∀ j < tris.size, i ≠ j → ¬triCycEq tris[i]! tris[j]!) ∧
  (∀ m < R.size, ∃ t ∈ tris.toList, triHasVert m t) ∧
  (∀ t ∈ tris.toList,
    t.1 < R.size ∧ t.2.1 < R.size ∧ t.2.2 < R.size ∧
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    lexPos2 (cross2DMax R[t.1]! R[t.2.1]! R[t.2.2]!) ∧
    ∀ m < R.size, m ≠ t.1 → m ≠ t.2.1 → m ≠ t.2.2 →
      lexPos4 (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!)) ∧
  (∀ t ∈ tris.toList, ∀ (u v w : ℕ),
    (u = t.1 ∧ v = t.2.1 ∧ w = t.2.2 ∨
     u = t.2.1 ∧ v = t.2.2 ∧ w = t.1 ∨
     u = t.2.2 ∧ v = t.1 ∧ w = t.2.1) →
    (∃ t' ∈ tris.toList, ∃ w',
      t' = (v, u, w') ∨ t' = (u, w', v) ∨ t' = (w', v, u)) ∨
    (∀ m < R.size, m ≠ u → m ≠ v → lexPos2 (cross2DMax R[u]! R[v]! R[m]!)))

/-- Exact Cramer-rule unperturbed dual vertex `(a_t, b_t)` where `diagramFn a = diagramFn b =
diagramFn c` (valid whenever `cross2D (dual2D a) (dual2D b) (dual2D c) ≠ 0`). -/
@[expose] noncomputable def dualVert (a b c : Point2D) : Point2D :=
  let A := dual2D a; let B := dual2D b; let C := dual2D c
  let za := -a.1 * a.2; let zb := -b.1 * b.2; let zc := -c.1 * c.2
  let D := cross2D A B C
  (((B.2 - C.2) * za + (C.2 - A.2) * zb + (A.2 - B.2) * zc) / D,
   ((C.1 - B.1) * za + (A.1 - C.1) * zb + (B.1 - A.1) * zc) / D)

/-- Cyclic invariance of `dualVert` under `(a, b, c) ↦ (b, c, a)`. -/
theorem dualVert_cyc1 (a b c : Point2D) : dualVert b c a = dualVert a b c := by
  simp only [dualVert]
  have hD : cross2D (dual2D b) (dual2D c) (dual2D a) = cross2D (dual2D a) (dual2D b) (dual2D c) :=
    by simp only [cross2D_eq]; ring
  rw [hD]; apply Prod.ext <;> (dsimp only; congr 1; ring)

/-- Cyclic invariance of `dualVert` under `(a, b, c) ↦ (c, a, b)`. -/
theorem dualVert_cyc2 (a b c : Point2D) : dualVert c a b = dualVert a b c := by
  rw [← dualVert_cyc1, ← dualVert_cyc1]

/-- Exact algebraic link between `diagramFn` differences at `dualVert a b c` and
`(orientMax a b c m).1`. -/
theorem diagramFn_sub_at_dualVert {a b c : Point2D}
    (hD : cross2D (dual2D a) (dual2D b) (dual2D c) ≠ 0) (m : Point2D) :
    cross2D (dual2D a) (dual2D b) (dual2D c) *
      (diagramFn a (dualVert a b c) - diagramFn m (dualVert a b c)) =
    (orientMax a b c m).1 := by
  simp only [dualVert, diagramFn_eq, orientMax_eq, det4Pt_eq, dual2D_eq, cross2D_eq] at hD ⊢
  field_simp [hD]
  ring

/-- At `dualVert a b c`, all three sites `a, b, c` achieve the exact same `diagramFn` value. -/
theorem diagramFn_eq_at_dualVert {a b c : Point2D}
    (hD : cross2D (dual2D a) (dual2D b) (dual2D c) ≠ 0) :
    diagramFn b (dualVert a b c) = diagramFn a (dualVert a b c) ∧
    diagramFn c (dualVert a b c) = diagramFn a (dualVert a b c) := by
  have hb := diagramFn_sub_at_dualVert hD b
  have hc := diagramFn_sub_at_dualVert hD c
  have h0b : (orientMax a b c b).1 = 0 := by simp only [orientMax_eq, det4Pt_eq, dual2D_eq]; ring
  have h0c : (orientMax a b c c).1 = 0 := by simp only [orientMax_eq, det4Pt_eq, dual2D_eq]; ring
  rw [h0b] at hb; rw [h0c] at hc
  have h1 := (mul_eq_zero.mp hb).resolve_left hD
  have h2 := (mul_eq_zero.mp hc).resolve_left hD
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of `dualVert a b c`: any point `q` equating `diagramFn` on `a, b, c` equals
`dualVert a b c`. -/
theorem eq_dualVert_of_diagramFn_eq {a b c q : Point2D}
    (hD : cross2D (dual2D a) (dual2D b) (dual2D c) ≠ 0)
    (hab : diagramFn a q = diagramFn b q) (hac : diagramFn a q = diagramFn c q) :
    q = dualVert a b c := by
  have h1 : (a.2 - b.2) * (q.1 - (dualVert a b c).1) +
      (a.1 - b.1) * (q.2 - (dualVert a b c).2) = 0 := by
    have hdv := (diagramFn_eq_at_dualVert hD).1
    simp only [diagramFn_eq] at hab hdv; linarith
  have h2 : (a.2 - c.2) * (q.1 - (dualVert a b c).1) +
      (a.1 - c.1) * (q.2 - (dualVert a b c).2) = 0 := by
    have hdv := (diagramFn_eq_at_dualVert hD).2
    simp only [diagramFn_eq] at hac hdv; linarith
  have hdet : (a.2 - b.2) * (a.1 - c.1) - (a.1 - b.1) * (a.2 - c.2) =
      cross2D (dual2D a) (dual2D b) (dual2D c) := by
    simp only [cross2D_eq, dual2D_eq]; ring
  have hx0 : cross2D (dual2D a) (dual2D b) (dual2D c) * (q.1 - (dualVert a b c).1) = 0 := by
    rw [← hdet]; linear_combination (a.1 - c.1) * h1 - (a.1 - b.1) * h2
  have hy0 : cross2D (dual2D a) (dual2D b) (dual2D c) * (q.2 - (dualVert a b c).2) = 0 := by
    rw [← hdet]; linear_combination (a.2 - b.2) * h2 - (a.2 - c.2) * h1
  apply Prod.ext
  · have := (mul_eq_zero.mp hx0).resolve_left hD; linarith
  · have := (mul_eq_zero.mp hy0).resolve_left hD; linarith

/-- Global unperturbed optimality of `dualVert` for every Type F+ triangle of a perturbed lower
hull. -/
theorem dualVert_global_max {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris) {t : ℕ × ℕ × ℕ} (ht : t ∈ tris.toList)
    (hpos : 0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!)) :
    ∀ m < R.size,
      diagramFn R[m]! (dualVert R[t.1]! R[t.2.1]! R[t.2.2]!) ≤
      diagramFn R[t.1]! (dualVert R[t.1]! R[t.2.1]! R[t.2.2]!) := by
  have ht_sp := hH.2.2.2.2.2.1 t ht
  intro m hm
  by_cases hmv : m = t.1 ∨ m = t.2.1 ∨ m = t.2.2
  · have heq := diagramFn_eq_at_dualVert (ne_of_gt hpos)
    rcases hmv with rfl | rfl | rfl <;> linarith [heq.1, heq.2]
  · push Not at hmv
    have hlex := ht_sp.2.2.2.2.2.2.2 m hm hmv.1 hmv.2.1 hmv.2.2
    have hnn : 0 ≤ (orientMax R[t.1]! R[t.2.1]! R[t.2.2]! R[m]!).1 := by
      rcases hlex with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hid := diagramFn_sub_at_dualVert (ne_of_gt hpos) R[m]!
    nlinarith

/-- Two adjacent Type F+ triangles `(u, v, w₁)` and `(v, u, w₂)` have the exact same `dualVert`
iff `(orientMax R[u] R[v] R[w₁] R[w₂]).1 = 0`. -/
theorem dualVert_eq_iff_orientMax_zero {u v w₁ w₂ : Point2D}
    (h1 : cross2D (dual2D u) (dual2D v) (dual2D w₁) ≠ 0)
    (h2 : cross2D (dual2D v) (dual2D u) (dual2D w₂) ≠ 0) :
    dualVert u v w₁ = dualVert v u w₂ ↔ (orientMax u v w₁ w₂).1 = 0 := by
  constructor
  · intro heq
    have hdv2 := diagramFn_eq_at_dualVert h2
    have hsub := diagramFn_sub_at_dualVert h1 w₂
    rw [← hsub, heq]
    have : diagramFn u (dualVert v u w₂) - diagramFn w₂ (dualVert v u w₂) = 0 := by
      linarith [hdv2.1, hdv2.2]
    rw [this, mul_zero]
  · intro h0
    have hdv1 := diagramFn_eq_at_dualVert h1
    have hsub := diagramFn_sub_at_dualVert h1 w₂
    rw [h0] at hsub
    have heq_w2 : diagramFn u (dualVert u v w₁) = diagramFn w₂ (dualVert u v w₁) := by
      have := (mul_eq_zero.mp hsub).resolve_left h1; linarith
    exact eq_dualVert_of_diagramFn_eq h2 hdv1.1 (by linarith [hdv1.1, heq_w2])

/-- A maximal chain `R` has strictly distinct `x`-coordinates. -/
theorem isMaximalChain_hx_inj {R : Array Point2D} (hchain : IsMaximalChain R.toList) :
    ∀ i j, i < R.size → j < R.size → i ≠ j → R[i]!.1 ≠ R[j]!.1 := by
  intro i j hi hj hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := (hchain i j (by simpa using hi) (by simpa using hj) hlt).1
    rw [getElem!_pos R i hi, getElem!_pos R j hj]; exact ne_of_lt h
  · have h := (hchain j i (by simpa using hj) (by simpa using hi) hgt).1
    rw [getElem!_pos R i hi, getElem!_pos R j hj]; exact ne_of_gt h

/-- Cyclic invariance of `det4Pt` under `(a, b, c) ↦ (b, c, a)`. -/
theorem det4Pt_cyc1 (a b c d : Point2D × ℝ) : det4Pt b c a d = det4Pt a b c d := by
  simp only [det4Pt_eq]; ring

/-- Antisymmetry of `det4Pt` under swapping the first two arguments. -/
theorem det4Pt_swap12 (a b c d : Point2D × ℝ) : det4Pt b a c d = -det4Pt a b c d := by
  simp only [det4Pt_eq]; ring

/-- Antisymmetry of `det4Pt` under swapping the last two arguments. -/
theorem det4Pt_swap34 (a b c d : Point2D × ℝ) : det4Pt a b d c = -det4Pt a b c d := by
  simp only [det4Pt_eq]; ring

/-- No two distinct `(idx, edge)` half-edges in a perturbed lower hull share the same directed
edge `(u, v)`. -/
theorem perturbed_dirEdge_unique_idx {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris) {i j e₁ e₂ : ℕ}
    (hi : i < tris.size) (hj : j < tris.size) (he₁ : e₁ < 3) (he₂ : e₂ < 3)
    (heq : triEdge tris[i]! e₁ = triEdge tris[j]! e₂) :
    i = j ∧ e₁ = e₂ := by
  have ht₁ : tris[i]! ∈ tris.toList := by
    rw [getElem!_pos tris i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  have ht₂ : tris[j]! ∈ tris.toList := by
    rw [getElem!_pos tris j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
  have hcore : ∀ (t₁ t₂ : ℕ × ℕ × ℕ), t₁ ∈ tris.toList → t₂ ∈ tris.toList →
      ∀ (u v w₁ w₂ : ℕ),
      ((u = t₁.1 ∧ v = t₁.2.1 ∧ w₁ = t₁.2.2) ∨
       (u = t₁.2.1 ∧ v = t₁.2.2 ∧ w₁ = t₁.1) ∨
       (u = t₁.2.2 ∧ v = t₁.1 ∧ w₁ = t₁.2.1)) →
      ((u = t₂.1 ∧ v = t₂.2.1 ∧ w₂ = t₂.2.2) ∨
       (u = t₂.2.1 ∧ v = t₂.2.2 ∧ w₂ = t₂.1) ∨
       (u = t₂.2.2 ∧ v = t₂.1 ∧ w₂ = t₂.2.1)) →
      triCycEq t₁ t₂ := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h1m h2m u v w₁ w₂ h1 h2
    have hsp1 := hH.2.2.2.2.2.1 (a1, b1, c1) h1m
    have hsp2 := hH.2.2.2.2.2.1 (a2, b2, c2) h2m
    dsimp only at hsp1 hsp2 h1 h2
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      obtain ⟨ε₁, ε₂, _, _, _, _, _, hdet⟩ :=
        exists_eps_realizing_lex R (isMaximalChain_hx_inj hH.2.1) one_pos
      have hw1 : w₁ < R.size := by
        rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
      have hw2 : w₂ < R.size := by
        rcases h2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
      have hpos1 : 0 < det4Pt (lift3DEps ε₁ ε₂ R[u]!) (lift3DEps ε₁ ε₂ R[v]!)
          (lift3DEps ε₁ ε₂ R[w₁]!) (lift3DEps ε₁ ε₂ R[w₂]!) := by
        have hne_a : w₂ ≠ a1 := by
          rcases h1 with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ <;>
            rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
        have hne_b : w₂ ≠ b1 := by
          rcases h1 with ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ <;>
            rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
        have hne_c : w₂ ≠ c1 := by
          rcases h1 with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ <;>
            rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;> omega
        have hlex := hsp1.2.2.2.2.2.2.2 w₂ hw2 hne_a hne_b hne_c
        have hd := (hdet a1 b1 c1 w₂ hsp1.1 hsp1.2.1 hsp1.2.2.1 hw2 hsp1.2.2.2.1
          hsp1.2.2.2.2.2.1.symm hne_a.symm hsp1.2.2.2.2.1 hne_b.symm hne_c.symm).2.mpr hlex
        rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hd
        · rwa [det4Pt_cyc1]
        · rwa [det4Pt_cyc1, det4Pt_cyc1]
      have hpos2 : 0 < det4Pt (lift3DEps ε₁ ε₂ R[u]!) (lift3DEps ε₁ ε₂ R[v]!)
          (lift3DEps ε₁ ε₂ R[w₂]!) (lift3DEps ε₁ ε₂ R[w₁]!) := by
        have hne_a : w₁ ≠ a2 := by
          rcases h2 with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ <;>
            rcases h1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;> omega
        have hne_b : w₁ ≠ b2 := by
          rcases h2 with ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩ <;>
            rcases h1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;> omega
        have hne_c : w₁ ≠ c2 := by
          rcases h2 with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ <;>
            rcases h1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;> omega
        have hlex := hsp2.2.2.2.2.2.2.2 w₁ hw1 hne_a hne_b hne_c
        have hd := (hdet a2 b2 c2 w₁ hsp2.1 hsp2.2.1 hsp2.2.2.1 hw1 hsp2.2.2.2.1
          hsp2.2.2.2.2.2.1.symm hne_a.symm hsp2.2.2.2.2.1 hne_b.symm hne_c.symm).2.mpr hlex
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hd
        · rwa [det4Pt_cyc1]
        · rwa [det4Pt_cyc1, det4Pt_cyc1]
      rw [det4Pt_swap34] at hpos2
      linarith
    subst hw_eq
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;>
      simp only [triCycEq, Prod.mk.injEq] <;>
      first | (left; omega) | (right; left; omega) | (right; right; omega)
  have hcyc : triCycEq tris[i]! tris[j]! :=
    hcore tris[i]! tris[j]! ht₁ ht₂ (triEdge tris[i]! e₁).1 (triEdge tris[i]! e₁).2
      (triOpp tris[i]! e₁) (triOpp tris[j]! e₂)
      (by rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
            simp [triEdge, triOpp])
      (by have heq1 : (triEdge tris[i]! e₁).1 = (triEdge tris[j]! e₂).1 := congrArg Prod.fst heq
          have heq2 : (triEdge tris[i]! e₁).2 = (triEdge tris[j]! e₂).2 := congrArg Prod.snd heq
          rw [heq1, heq2]
          rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
            simp [triEdge, triOpp])
  have hij : i = j := by
    by_contra hne
    exact hH.2.2.2.1 i hi j hj hne hcyc
  subst hij
  refine ⟨rfl, ?_⟩
  have hsp1 := hH.2.2.2.2.2.1 tris[i]! ht₁
  rcases hti : tris[i]! with ⟨a1, b1, c1⟩
  rw [hti] at hsp1 heq
  dsimp only at hsp1
  rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
    simp only [triEdge, Prod.mk.injEq] at heq <;> omega

/-- Every Type F0 triangle `t ∈ tris` (`cross2D (dual2D ...) = 0`) lies on the unperturbed 2D upper
hull: ordering its three vertices `a < b < c` by index, every site `m < R.size` lies on the
non-negative side `0 ≤ cross2D (dual2D R[c]) (dual2D R[a]) (dual2D R[m])`. -/
theorem typeF0_is_upper_hull {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris) {t : ℕ × ℕ × ℕ} (ht : t ∈ tris.toList)
    (hzero : cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) = 0) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧
      (t = (c, a, b) ∨ t = (a, b, c) ∨ t = (b, c, a)) ∧
      ∀ m < R.size, 0 ≤ cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[m]!) := by
  rcases t with ⟨t0, t1, t2⟩
  have hsp := hH.2.2.2.2.2.1 (t0, t1, t2) ht
  dsimp only at hsp hzero
  have hpos2 : 0 < (R[t1]!.1 - R[t0]!.1) * (R[t2]!.1 - R[t0]!.1) *
      (R[t2]!.1 - R[t1]!.1) := by
    rcases hsp.2.2.2.2.2.2.1 with h1 | ⟨_, h2⟩
    · simp only [cross2DMax_eq] at h1; linarith
    · exact h2
  have hx_lt : ∀ i j, i < R.size → j < R.size → i < j → R[i]!.1 < R[j]!.1 := by
    intro i j hi hj hij
    have h := (hH.2.1 i j (by simpa using hi) (by simpa using hj) hij).1
    rwa [getElem!_pos R i hi, getElem!_pos R j hj]
  have hy_gt : ∀ i j, i < R.size → j < R.size → i < j → R[j]!.2 < R[i]!.2 := by
    intro i j hi hj hij
    have h := (hH.2.1 i j (by simpa using hi) (by simpa using hj) hij).2
    rwa [getElem!_pos R i hi, getElem!_pos R j hj]
  have heven : ∃ a b c : ℕ, a < b ∧ b < c ∧
      ((t0, t1, t2) = (a, b, c) ∨ (t0, t1, t2) = (b, c, a) ∨ (t0, t1, t2) = (c, a, b)) := by
    rcases lt_or_gt_of_ne hsp.2.2.2.1 with h01 | h10 <;>
      rcases lt_or_gt_of_ne hsp.2.2.2.2.1 with h12 | h21 <;>
      rcases lt_or_gt_of_ne hsp.2.2.2.2.2.1 with h20 | h02
    · omega
    · exact ⟨t0, t1, t2, h01, h12, Or.inl rfl⟩
    · exact ⟨t2, t0, t1, h20, h01, Or.inr (Or.inl rfl)⟩
    · have := hx_lt _ _ hsp.1 hsp.2.1 h01
      have := hx_lt _ _ hsp.2.2.1 hsp.2.1 h21
      have := hx_lt _ _ hsp.1 hsp.2.2.1 h02
      exfalso; nlinarith [mul_pos (by linarith : 0 < R[t1]!.1 - R[t0]!.1)
        (by linarith : 0 < R[t2]!.1 - R[t0]!.1)]
    · exact ⟨t1, t2, t0, h12, h20, Or.inr (Or.inr rfl)⟩
    · have := hx_lt _ _ hsp.2.1 hsp.1 h10
      have := hx_lt _ _ hsp.2.1 hsp.2.2.1 h12
      have := hx_lt _ _ hsp.1 hsp.2.2.1 h02
      exfalso; nlinarith [mul_pos (by linarith : 0 < R[t2]!.1 - R[t0]!.1)
        (by linarith : 0 < R[t2]!.1 - R[t1]!.1)]
    · have := hx_lt _ _ hsp.2.1 hsp.1 h10
      have := hx_lt _ _ hsp.2.2.1 hsp.2.1 h21
      have := hx_lt _ _ hsp.2.2.1 hsp.1 h20
      exfalso; nlinarith [mul_pos (by linarith : 0 < R[t0]!.1 - R[t1]!.1)
        (by linarith : 0 < R[t0]!.1 - R[t2]!.1)]
    · omega
  obtain ⟨a, b, c, hab, hbc, hrot⟩ := heven
  have hrot' : (t0 = a ∧ t1 = b ∧ t2 = c) ∨ (t0 = b ∧ t1 = c ∧ t2 = a) ∨
      (t0 = c ∧ t1 = a ∧ t2 = b) := by
    rcases hrot with h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
  have ha : a < R.size := by
    rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
  have hb : b < R.size := by
    rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
  have hc : c < R.size := by
    rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
  have hcol_abc : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) = 0 := by
    rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [← h0, ← h1, ← h2]; exact hzero
    · rw [← h0, ← h1, ← h2]
      have : cross2D (dual2D R[t2]!) (dual2D R[t0]!) (dual2D R[t1]!) =
          cross2D (dual2D R[t0]!) (dual2D R[t1]!) (dual2D R[t2]!) := by simp only [cross2D_eq]; ring
      linarith
    · rw [← h0, ← h1, ← h2]
      have : cross2D (dual2D R[t1]!) (dual2D R[t2]!) (dual2D R[t0]!) =
          cross2D (dual2D R[t0]!) (dual2D R[t1]!) (dual2D R[t2]!) := by simp only [cross2D_eq]; ring
      linarith
  refine ⟨a, b, c, hab, hbc, ?_, fun m hm ↦ ?_⟩
  · rcases hrot with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · by_cases hmv : m = a ∨ m = b ∨ m = c
    · rcases hmv with hm_eq | hm_eq | hm_eq
      · rw [hm_eq]; simp only [cross2D_eq]; ring_nf; exact le_rfl
      · rw [hm_eq]
        have : cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[b]!) =
            cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) := by simp only [cross2D_eq]; ring
        linarith
      · rw [hm_eq]; simp only [cross2D_eq]; ring_nf; exact le_rfl
    · push Not at hmv
      have hlex := hsp.2.2.2.2.2.2.2 m hm
        (by rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega)
        (by rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega)
        (by rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega)
      have hnn : 0 ≤ (orientMax R[t0]! R[t1]! R[t2]! R[m]!).1 := by
        rcases hlex with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hor_eq : (orientMax R[t0]! R[t1]! R[t2]! R[m]!).1 =
          (orientMax R[a]! R[b]! R[c]! R[m]!).1 := by
        rcases hrot' with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · rw [h0, h1, h2]
        · rw [h0, h1, h2]; simp only [orientMax_eq, det4Pt_eq]; ring
        · rw [h0, h1, h2]; simp only [orientMax_eq, det4Pt_eq]; ring
      rw [hor_eq] at hnn
      have hcd := collinear_det_pos_of_strict_between (m := R[m]!)
        (hx_lt a b ha hb hab) (hx_lt b c hb hc hbc)
        (hy_gt b c hb hc hbc) (hy_gt a b ha hb hab) hcol_abc
      rw [hcd.2.2] at hnn
      have hca_pos : 0 < R[c]!.1 - R[a]!.1 := by linarith [hx_lt a b ha hb hab, hx_lt b c hb hc hbc]
      have hmul_nn : 0 ≤ cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[m]!) *
          ((R[b]!.1 - R[a]!.1) * (R[c]!.1 - R[b]!.1) * (R[a]!.2 - R[c]!.2)) := by
        rcases div_nonneg_iff.mp hnn with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      nlinarith [hcd.2.1]

/-! ### Section 3: Type F+ filtering, `OpenTri` disjointness, & `O(k)` bucket-sort twin builder -/

/-- Filter a perturbed lower-hull triangulation `tris` to its strictly positive Type F+ triangles
(`0 < cross2D (dual2D R[t.1]) (dual2D R[t.2.1]) (dual2D R[t.2.2])`) in `O(k)` ticks. -/
noncomputable def filterTypeFPlusM (R : Array Point2D) (tris : Array (ℕ × ℕ × ℕ)) :
    TimeM ℕ (Array (ℕ × ℕ × ℕ)) :=
  let rec loop : ℕ → Array (ℕ × ℕ × ℕ) → TimeM ℕ (Array (ℕ × ℕ × ℕ))
    | 0, acc => pure acc
    | k + 1, acc => do
      TimeM.tick 1
      let i := tris.size - 1 - k
      let t := tris[i]!
      if 0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) then
        loop k (acc.push t)
      else
        loop k acc
  loop tris.size #[]

/-- Exact specification of `filterTypeFPlusM`. -/
theorem filterTypeFPlusM_spec (R : Array Point2D) (tris : Array (ℕ × ℕ × ℕ))
    (hH : IsPerturbedLowerHull R tris) :
    let fplus := (filterTypeFPlusM R tris).ret
    (filterTypeFPlusM R tris).time = tris.size ∧
    fplus.size ≤ tris.size ∧
    (∀ t, t ∈ fplus.toList ↔
      t ∈ tris.toList ∧ 0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!)) ∧
    (∀ i < fplus.size, ∀ j < fplus.size, i ≠ j → ¬triCycEq fplus[i]! fplus[j]!) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ tris.size) (acc : Array (ℕ × ℕ × ℕ)),
      (∀ t ∈ acc.toList, ∃ idx < tris.size - k, tris[idx]! = t ∧
        0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!)) →
      (∀ idx < tris.size - k,
        0 < cross2D (dual2D R[tris[idx]!.1]!) (dual2D R[tris[idx]!.2.1]!)
          (dual2D R[tris[idx]!.2.2]!) → tris[idx]! ∈ acc.toList) →
      (∀ i < acc.size, ∀ j < acc.size, i ≠ j → ¬triCycEq acc[i]! acc[j]!) →
      acc.size ≤ tris.size - k →
      let res := (filterTypeFPlusM.loop R tris k acc).ret
      (filterTypeFPlusM.loop R tris k acc).time = k ∧
      res.size ≤ tris.size ∧
      (∀ t, t ∈ res.toList ↔
        t ∈ tris.toList ∧ 0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!)) ∧
      (∀ i < res.size, ∀ j < res.size, i ≠ j → ¬triCycEq res[i]! res[j]!) := by
    intro k; induction k with
    | zero =>
      intro _ acc hacc_sub hacc_cov hacc_nocyc hacc_sz
      simp only [filterTypeFPlusM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at *
      refine ⟨trivial, hacc_sz, fun t ↦ ⟨fun ht ↦ ?_, fun ⟨ht, hpos⟩ ↦ ?_⟩, hacc_nocyc⟩
      · obtain ⟨idx, hidx, rfl, hpos⟩ := hacc_sub t ht
        refine ⟨?_, hpos⟩
        rw [getElem!_pos tris idx hidx]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
        have hi : idx < tris.size := by simpa using hidx
        have heq : tris.toList[idx]'hidx = tris[idx]! := by rw [getElem!_pos tris idx hi]; rfl
        rw [heq] at hpos ⊢
        exact hacc_cov idx hi hpos
    | succ k ih =>
      intro hk acc hacc_sub hacc_cov hacc_nocyc hacc_sz
      set i0 := tris.size - 1 - k
      have hi0 : i0 < tris.size := by omega
      simp only [filterTypeFPlusM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      split_ifs with hpos
      · change _ ∧ _ ∧ _ ∧ _
        dsimp only [i0] at hi0 ⊢
        have hpos' : 0 < cross2D (dual2D R[tris[i0]!.1]!) (dual2D R[tris[i0]!.2.1]!)
            (dual2D R[tris[i0]!.2.2]!) := hpos
        have hsub' : ∀ t ∈ (acc.push tris[i0]!).toList, ∃ idx < tris.size - k, tris[idx]! = t ∧
            0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) := by
          intro t ht
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · obtain ⟨idx, hidx, rfl, hp⟩ := hacc_sub t ht; exact ⟨idx, by omega, rfl, hp⟩
          · exact ⟨i0, by omega, rfl, hpos'⟩
        have hcov' : ∀ idx < tris.size - k,
            0 < cross2D (dual2D R[tris[idx]!.1]!) (dual2D R[tris[idx]!.2.1]!)
              (dual2D R[tris[idx]!.2.2]!) → tris[idx]! ∈ (acc.push tris[i0]!).toList := by
          intro idx hidx hp
          rw [Array.toList_push, List.mem_append, List.mem_singleton]
          by_cases heq : idx = i0
          · exact Or.inr (by rw [heq])
          · exact Or.inl (hacc_cov idx (by omega) hp)
        have hnocyc' : ∀ i < (acc.push tris[i0]!).size, ∀ j < (acc.push tris[i0]!).size,
            i ≠ j → ¬triCycEq (acc.push tris[i0]!)[i]! (acc.push tris[i0]!)[j]! := by
          have hcyc_symm : ∀ a b, triCycEq a b → triCycEq b a := by
            rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
            rcases h with h | h | h <;> simp only [triCycEq, Prod.mk.injEq] at h ⊢ <;> omega
          intro i hi j hj hne
          rw [Array.size_push] at hi hj
          have hget : ∀ m (hm : m < acc.size + 1),
              (acc.push tris[i0]!)[m]! = if m < acc.size then acc[m]! else tris[i0]! := by
            intro m hm
            rw [getElem!_pos (acc.push tris[i0]!) m (by rw [Array.size_push]; exact hm)]
            by_cases hlt : m < acc.size
            · simp only [hlt, ↓reduceIte, Array.getElem_push_lt hlt, getElem!_pos acc m hlt]
            · have hm_eq : m = acc.size := by omega
              subst hm_eq
              simp only [lt_irrefl, ↓reduceIte, Array.getElem_push_eq]
          rw [hget i hi, hget j hj]
          by_cases hi' : i < acc.size <;> by_cases hj' : j < acc.size
          · simp only [hi', hj', ↓reduceIte]; exact hacc_nocyc i hi' j hj' hne
          · simp only [hi', hj', ↓reduceIte]
            have hmem : acc[i]! ∈ acc.toList := by
              rw [getElem!_pos acc i hi']; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi')
            obtain ⟨idx, hidx, hidx_eq, _⟩ := hacc_sub acc[i]! hmem
            rw [← hidx_eq]
            exact hH.2.2.2.1 idx (by omega) i0 hi0 (by omega)
          · simp only [hi', hj', ↓reduceIte]
            have hmem : acc[j]! ∈ acc.toList := by
              rw [getElem!_pos acc j hj']; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj')
            obtain ⟨idx, hidx, hidx_eq, _⟩ := hacc_sub acc[j]! hmem
            intro hc
            have hc' := hcyc_symm _ _ hc
            rw [← hidx_eq] at hc'
            exact hH.2.2.2.1 idx (by omega) i0 hi0 (by omega) hc'
          · omega
        have hrec := ih (by omega) (acc.push tris[i0]!) hsub' hcov' hnocyc'
          (by rw [Array.size_push]; omega)
        exact ⟨by have := hrec.1; dsimp only [i0] at this ⊢; omega, hrec.2⟩
      · have hpos' : ¬(0 < cross2D (dual2D R[tris[i0]!.1]!) (dual2D R[tris[i0]!.2.1]!)
            (dual2D R[tris[i0]!.2.2]!)) := hpos
        have hsub' : ∀ t ∈ acc.toList, ∃ idx < tris.size - k, tris[idx]! = t ∧
            0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) := by
          intro t ht; obtain ⟨idx, hidx, rfl, hp⟩ := hacc_sub t ht; exact ⟨idx, by omega, rfl, hp⟩
        have hcov' : ∀ idx < tris.size - k,
            0 < cross2D (dual2D R[tris[idx]!.1]!) (dual2D R[tris[idx]!.2.1]!)
              (dual2D R[tris[idx]!.2.2]!) → tris[idx]! ∈ acc.toList := by
          intro idx hidx hp
          by_cases heq : idx = i0
          · subst heq; exact (hpos' hp).elim
          · exact hacc_cov idx (by omega) hp
        have hrec := ih (by omega) acc hsub' hcov' hacc_nocyc (by omega)
        exact ⟨by have := hrec.1; omega, hrec.2⟩
  exact hloop tris.size le_rfl #[] (fun _ h ↦ by simp at h) (fun _ h ↦ by omega)
    (fun _ h ↦ by simp at h) (by simp)

/-- Helper: if `a < b < c` are collinear in `dual2D`, then `cross2D (dual2D b) (dual2D a)` and
`cross2D (dual2D c) (dual2D b)` are positive scalar multiples of `cross2D (dual2D c) (dual2D a)`. -/
private theorem collinear_subedge_cross2D {a b c m : Point2D}
    (hxab : a.1 < b.1) (hxbc : b.1 < c.1)
    (hcol : cross2D (dual2D a) (dual2D b) (dual2D c) = 0) :
    (c.1 - a.1) * cross2D (dual2D b) (dual2D a) (dual2D m) =
      (b.1 - a.1) * cross2D (dual2D c) (dual2D a) (dual2D m) ∧
    (c.1 - a.1) * cross2D (dual2D c) (dual2D b) (dual2D m) =
      (c.1 - b.1) * cross2D (dual2D c) (dual2D a) (dual2D m) := by
  have hcol' : (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2) := by
    simp only [cross2D_eq, dual2D_eq] at hcol; linarith
  have hca : c.1 - a.1 ≠ 0 := by linarith
  have hyb : b.2 = a.2 + (b.1 - a.1) * (c.2 - a.2) / (c.1 - a.1) := by
    field_simp [hca]; linarith
  constructor
  · simp only [cross2D_eq, dual2D_eq]; rw [hyb]; field_simp [hca]; ring
  · simp only [cross2D_eq, dual2D_eq]; rw [hyb]; field_simp [hca]; ring

/-- **Type F+ Conforming Boundary Theorem**: every directed edge `(u, v)` of a Type F+ triangle
`t ∈ tris` either has a Type F+ twin `t' ∈ tris` with directed edge `(v, u)`, or is an unperturbed
2D convex-hull edge (`∀ m < R.size, 0 ≤ cross2D (dual2D R[u]) (dual2D R[v]) (dual2D R[m])`). -/
theorem typeFPlus_edge_twin_or_unpertHull {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris) {t : ℕ × ℕ × ℕ} (ht : t ∈ tris.toList)
    (hpos : 0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!))
    {e : ℕ} (he : e < 3) :
    let u := (triEdge t e).1; let v := (triEdge t e).2
    (∃ t' ∈ tris.toList,
      0 < cross2D (dual2D R[t'.1]!) (dual2D R[t'.2.1]!) (dual2D R[t'.2.2]!) ∧
      ∃ e' < 3, triEdge t' e' = (v, u)) ∨
    (∀ m < R.size, 0 ≤ cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[m]!)) := by
  dsimp only
  rcases t with ⟨t0, t1, t2⟩
  set u := (triEdge (t0, t1, t2) e).1
  set v := (triEdge (t0, t1, t2) e).2
  set w := triOpp (t0, t1, t2) e
  have hrot : (u = t0 ∧ v = t1 ∧ w = t2) ∨
      (u = t1 ∧ v = t2 ∧ w = t0) ∨
      (u = t2 ∧ v = t0 ∧ w = t1) := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp [u, v, w, triEdge, triOpp]
  have hpos_uvw : 0 < cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) := by
    rcases hrot with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
    · rw [hu, hv, hw]; exact hpos
    · rw [hu, hv, hw]
      have : cross2D (dual2D R[t1]!) (dual2D R[t2]!) (dual2D R[t0]!) =
          cross2D (dual2D R[t0]!) (dual2D R[t1]!) (dual2D R[t2]!) := by simp only [cross2D_eq]; ring
      linarith
    · rw [hu, hv, hw]
      have : cross2D (dual2D R[t2]!) (dual2D R[t0]!) (dual2D R[t1]!) =
          cross2D (dual2D R[t0]!) (dual2D R[t1]!) (dual2D R[t2]!) := by simp only [cross2D_eq]; ring
      linarith
  have hw_lt : w < R.size := by
    have hsp := hH.2.2.2.2.2.1 (t0, t1, t2) ht
    dsimp only at hsp
    rcases hrot with ⟨_, _, hw⟩ | ⟨_, _, hw⟩ | ⟨_, _, hw⟩ <;> omega
  rcases hH.2.2.2.2.2.2 (t0, t1, t2) ht u v w hrot with ⟨t', ht', w', ht'_eq⟩ | hhull
  · have hsp' := hH.2.2.2.2.2.1 t' ht'
    have hnn' : 0 ≤ cross2D (dual2D R[t'.1]!) (dual2D R[t'.2.1]!) (dual2D R[t'.2.2]!) := by
      rcases hsp'.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩ <;> (simp only [cross2DMax_eq] at h1; linarith)
    rcases lt_or_eq_of_le hnn' with hpos' | hzero'
    · left
      refine ⟨t', ht', hpos', ?_⟩
      rcases ht'_eq with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · right
      obtain ⟨a, b, c, hab, hbc, ht'_abc, hall⟩ := typeF0_is_upper_hull hH ht' hzero'.symm
      rcases t' with ⟨p0, p1, p2⟩
      dsimp only at hsp'
      have ha : a < R.size := by
        rcases ht'_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hb : b < R.size := by
        rcases ht'_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hc : c < R.size := by
        rcases ht'_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hcol : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) = 0 := by
        dsimp only at hzero'
        rcases ht'_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] at hzero'
        · have : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) =
              cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[b]!) := by
                simp only [cross2D_eq]; ring
          linarith
        · linarith
        · have : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) =
              cross2D (dual2D R[b]!) (dual2D R[c]!) (dual2D R[a]!) := by
                simp only [cross2D_eq]; ring
          linarith
      have hxab : R[a]!.1 < R[b]!.1 := by
        have h := (hH.2.1 a b (by simpa using ha) (by simpa using hb) hab).1
        rwa [getElem!_pos R a ha, getElem!_pos R b hb]
      have hxbc : R[b]!.1 < R[c]!.1 := by
        have h := (hH.2.1 b c (by simpa using hb) (by simpa using hc) hbc).1
        rwa [getElem!_pos R b hb, getElem!_pos R c hc]
      have hvu_cases : (v = a ∧ u = b) ∨ (v = b ∧ u = c) ∨ (v = c ∧ u = a) := by
        rcases ht'_eq with h1 | h1 | h1 <;> rcases ht'_abc with h2 | h2 | h2 <;>
          rw [h1] at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
      rcases hvu_cases with ⟨hv, hu⟩ | ⟨hv, hu⟩ | ⟨hv, hu⟩
      · intro m hm
        rw [hu, hv]
        have hsub := (collinear_subedge_cross2D (m := R[m]!) hxab hxbc hcol).1
        have hnn_ca := hall m hm
        nlinarith
      · intro m hm
        rw [hu, hv]
        have hsub := (collinear_subedge_cross2D (m := R[m]!) hxab hxbc hcol).2
        have hnn_ca := hall m hm
        nlinarith
      · exfalso
        rw [hu, hv] at hpos_uvw
        have hnn_w := hall w hw_lt
        have hneg : cross2D (dual2D R[a]!) (dual2D R[c]!) (dual2D R[w]!) =
            -cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[w]!) := by simp only [cross2D_eq]; ring
        linarith
  · right
    intro m hm
    by_cases hmv : m = u ∨ m = v
    · rcases hmv with rfl | rfl <;> (simp only [cross2D_eq]; ring_nf; exact le_rfl)
    · push Not at hmv
      rcases hhull m hm hmv.1 hmv.2 with h1 | ⟨h1,
        _⟩ <;> (simp only [cross2DMax_eq] at h1; linarith)

/-- **Complete Site Coverage of Type F+**: for any non-collinear maximal chain `R`, every site
`m < R.size` belongs to at least one Type F+ triangle `t ∈ tris`. -/
theorem fplus_all_verts_present {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) ≠ 0) :
    ∀ m < R.size, ∃ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) ∧ triHasVert m t := by
  have hx_lt : ∀ i j, i < R.size → j < R.size → i < j → R[i]!.1 < R[j]!.1 := by
    intro i j hi hj hij
    have h := (hH.2.1 i j (by simpa using hi) (by simpa using hj) hij).1
    rwa [getElem!_pos R i hi, getElem!_pos R j hj]
  have hwalk : ∀ (d : ℕ) (u v : ℕ), v - u = d → u < v →
      ∀ t ∈ tris.toList, cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) = 0 →
      (∃ e < 3, triEdge t e = (u, v)) →
      ∀ m, (m = u ∨ m = v) →
      ∃ t' ∈ tris.toList,
        0 < cross2D (dual2D R[t'.1]!) (dual2D R[t'.2.1]!) (dual2D R[t'.2.2]!) ∧
        triHasVert m t' := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u v hd huv t ht hzero ⟨e, he, hedge⟩ m hm_uv
      obtain ⟨a, b, c, hab, hbc, ht_abc, hall⟩ := typeF0_is_upper_hull hH ht hzero
      have hsp_t := hH.2.2.2.2.2.1 t ht
      rcases t with ⟨t0, t1, t2⟩
      dsimp only at hsp_t
      have ha : a < R.size := by
        rcases ht_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hb : b < R.size := by
        rcases ht_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hc : c < R.size := by
        rcases ht_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      have hcol : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) = 0 := by
        dsimp only at hzero
        rcases ht_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] at hzero
        · have : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) =
              cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[b]!) := by
                simp only [cross2D_eq]; ring
          linarith
        · linarith
        · have : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[c]!) =
              cross2D (dual2D R[b]!) (dual2D R[c]!) (dual2D R[a]!) := by
                simp only [cross2D_eq]; ring
          linarith
      have hmStar :
          ∃ mStar < R.size, 0 < cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[mStar]!) := by
        obtain ⟨i0, hi0, hnc⟩ := hnoncol
        by_contra hnone; push Not at hnone
        have hall0 : ∀ q < R.size, cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[q]!) = 0 :=
          fun q hq ↦ le_antisymm (hnone q hq) (hall q hq)
        have h0c := hall0 0 (by omega); have hkc := hall0 (R.size - 1) (by omega)
        have hic := hall0 i0 hi0
        have hne_ca : R[a]!.1 - R[c]!.1 ≠ 0 := by
          have := hx_lt a c ha hc (by omega); linarith
        have hid : (R[a]!.1 - R[c]!.1) *
            cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i0]!) =
            (R[i0]!.1 - R[R.size - 1]!.1) * cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[0]!) +
            (R[0]!.1 - R[i0]!.1) * cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[R.size - 1]!) +
            (R[R.size - 1]!.1 - R[0]!.1) *
              cross2D (dual2D R[c]!) (dual2D R[a]!) (dual2D R[i0]!) := by
          simp only [cross2D_eq, dual2D_eq]; ring
        rw [h0c, hkc, hic] at hid
        exact hnc ((mul_eq_zero.mp (by linarith)).resolve_left hne_ca)
      obtain ⟨mStar, hmStar_lt, hmStar_pos⟩ := hmStar
      have huv_ab_bc : (u = a ∧ v = b) ∨ (u = b ∧ v = c) := by
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
          rcases ht_abc with h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          simp only [triEdge, Prod.mk.injEq] at hedge <;> omega
      have hneg_uv : cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[mStar]!) < 0 := by
        have hsub := collinear_subedge_cross2D (m := R[mStar]!)
          (hx_lt a b ha hb hab) (hx_lt b c hb hc hbc) hcol
        have hca : 0 < R[c]!.1 - R[a]!.1 := by linarith [hx_lt a b ha hb hab, hx_lt b c hb hc hbc]
        rcases huv_ab_bc with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
        · rw [hu_eq, hv_eq]
          have hsw : cross2D (dual2D R[a]!) (dual2D R[b]!) (dual2D R[mStar]!) =
              -cross2D (dual2D R[b]!) (dual2D R[a]!) (dual2D R[mStar]!) := by
            simp only [cross2D_eq]; ring
          nlinarith [hx_lt a b ha hb hab]
        · rw [hu_eq, hv_eq]
          have hsw : cross2D (dual2D R[b]!) (dual2D R[c]!) (dual2D R[mStar]!) =
              -cross2D (dual2D R[c]!) (dual2D R[b]!) (dual2D R[mStar]!) := by
            simp only [cross2D_eq]; ring
          nlinarith [hx_lt b c hb hc hbc]
      set w := triOpp (t0, t1, t2) e
      have hrot : (u = t0 ∧ v = t1 ∧ w = t2) ∨
          (u = t1 ∧ v = t2 ∧ w = t0) ∨
          (u = t2 ∧ v = t0 ∧ w = t1) := by
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
          simp only [triEdge, Prod.mk.injEq] at hedge
        · exact Or.inl ⟨hedge.1.symm, hedge.2.symm, rfl⟩
        · exact Or.inr (Or.inl ⟨hedge.1.symm, hedge.2.symm, rfl⟩)
        · exact Or.inr (Or.inr ⟨hedge.1.symm, hedge.2.symm, rfl⟩)
      rcases hH.2.2.2.2.2.2 (t0, t1, t2) ht u v w hrot with ⟨t', ht', w', ht'_eq⟩ | hhull
      · have hsp' := hH.2.2.2.2.2.1 t' ht'
        have hnn' : 0 ≤ cross2D (dual2D R[t'.1]!) (dual2D R[t'.2.1]!) (dual2D R[t'.2.2]!) := by
          rcases hsp'.2.2.2.2.2.2.1 with h1 | ⟨h1,
            _⟩ <;> (simp only [cross2DMax_eq] at h1; linarith)
        rcases lt_or_eq_of_le hnn' with hpos' | hzero'
        · refine ⟨t', ht', hpos', ?_⟩
          rcases ht'_eq with rfl | rfl | rfl <;> rcases hm_uv with rfl | rfl <;>
            simp [triHasVert_iff]
        · obtain ⟨a', b', c', ha'b', hb'c', ht'_abc', _⟩ :=
            typeF0_is_upper_hull hH ht' hzero'.symm
          have hvu_pos : a' = u ∧ b' = w' ∧ c' = v := by
            rcases ht'_eq with h1 | h1 | h1 <;> rcases ht'_abc' with h2 | h2 | h2 <;>
              rw [h1] at h2 <;> simp only [Prod.mk.injEq] at h2 <;> omega
          rcases hvu_pos with ⟨ha'_eq, hb'_eq, hc'_eq⟩
          rcases hm_uv with rfl | rfl
          · have hedge' : ∃ e' < 3, triEdge t' e' = (a', b') := by
              rcases ht'_abc' with rfl | rfl | rfl
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨2, by omega, rfl⟩
            exact ih (b' - a') (by omega) a' b' rfl ha'b' t' ht' hzero'.symm hedge' a'
              (Or.inl rfl) |> fun h ↦ by rwa [ha'_eq] at h
          · have hedge' : ∃ e' < 3, triEdge t' e' = (b', c') := by
              rcases ht'_abc' with rfl | rfl | rfl
              · exact ⟨2, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
              · exact ⟨0, by omega, rfl⟩
            exact ih (c' - b') (by omega) b' c' rfl hb'c' t' ht' hzero'.symm hedge' c'
              (Or.inr rfl) |> fun h ↦ by rwa [hc'_eq] at h
      · exfalso
        have hne1 : mStar ≠ u := by
          intro heq; subst heq; simp only [cross2D_eq] at hneg_uv; linarith
        have hne2 : mStar ≠ v := by
          intro heq; subst heq; simp only [cross2D_eq] at hneg_uv; linarith
        rcases hhull mStar hmStar_lt hne1 hne2 with h1 | ⟨h1, _⟩ <;>
          (simp only [cross2DMax_eq] at h1; linarith)
  intro m hm
  obtain ⟨t, ht, hmv⟩ := hH.2.2.2.2.1 m hm
  have hsp := hH.2.2.2.2.2.1 t ht
  have hnn : 0 ≤ cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) := by
    rcases hsp.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩ <;> (simp only [cross2DMax_eq] at h1; linarith)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact ⟨t, ht, hpos, hmv⟩
  · obtain ⟨a, b, c, hab, hbc, ht_abc, _⟩ := typeF0_is_upper_hull hH ht hzero.symm
    have hm_abc : m = a ∨ m = b ∨ m = c := by
      rcases ht_abc with rfl | rfl | rfl <;> (simp only [triHasVert_iff] at hmv; omega)
    rcases hm_abc with hm_eq | hm_eq | hm_eq
    · rw [hm_eq]
      have hedge : ∃ e < 3, triEdge t e = (a, b) := by
        rcases ht_abc with rfl | rfl | rfl
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      exact hwalk (b - a) a b rfl hab t ht hzero.symm hedge a (Or.inl rfl)
    · rw [hm_eq]
      have hedge : ∃ e < 3, triEdge t e = (a, b) := by
        rcases ht_abc with rfl | rfl | rfl
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
      exact hwalk (b - a) a b rfl hab t ht hzero.symm hedge b (Or.inr rfl)
    · rw [hm_eq]
      have hedge : ∃ e < 3, triEdge t e = (b, c) := by
        rcases ht_abc with rfl | rfl | rfl
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨0, by omega, rfl⟩
      exact hwalk (c - b) b c rfl hbc t ht hzero.symm hedge c (Or.inr rfl)

private theorem triPlaneVal_bary_eq (A B C P0 P1 P2 : Point2D × ℝ) (p : Point2D)
    (hcra : cross2D A.1 B.1 C.1 ≠ 0) (hcrb : cross2D P0.1 P1.1 P2.1 ≠ 0) :
    triPlaneVal A B C p =
      (cross2D P1.1 P2.1 p * triPlaneVal A B C P0.1 +
       cross2D P2.1 P0.1 p * triPlaneVal A B C P1.1 +
       cross2D P0.1 P1.1 p * triPlaneVal A B C P2.1) / cross2D P0.1 P1.1 P2.1 := by
  simp only [triPlaneVal_eq, cross2D_eq] at hcra hcrb ⊢
  field_simp [hcra, hcrb]
  ring

private theorem tri_exists_diff_vert {R : Array Point2D} {ta tb : ℕ × ℕ × ℕ}
    (ha_ne : ta.1 ≠ ta.2.1 ∧ ta.2.1 ≠ ta.2.2 ∧ ta.2.2 ≠ ta.1)
    (hb_ne : tb.1 ≠ tb.2.1 ∧ tb.2.1 ≠ tb.2.2 ∧ tb.2.2 ≠ tb.1)
    (hnc : ¬triCycEq ta tb)
    (hpa : 0 < cross2D (dual2D R[ta.1]!) (dual2D R[ta.2.1]!) (dual2D R[ta.2.2]!))
    (hpb : 0 < cross2D (dual2D R[tb.1]!) (dual2D R[tb.2.1]!) (dual2D R[tb.2.2]!)) :
    ∃ v, (v = tb.1 ∨ v = tb.2.1 ∨ v = tb.2.2) ∧ v ≠ ta.1 ∧ v ≠ ta.2.1 ∧ v ≠ ta.2.2 := by
  rcases ta with ⟨a1, a2, a3⟩; rcases tb with ⟨b1, b2, b3⟩
  dsimp only at ha_ne hb_ne hpa hpb
  by_contra hall; push Not at hall
  have h1 : b1 = a1 ∨ b1 = a2 ∨ b1 = a3 := by have := hall b1 (Or.inl rfl); tauto
  have h2 : b2 = a1 ∨ b2 = a2 ∨ b2 = a3 := by have := hall b2 (Or.inr (Or.inl rfl)); tauto
  have h3 : b3 = a1 ∨ b3 = a2 ∨ b3 = a3 := by have := hall b3 (Or.inr (Or.inr rfl)); tauto
  simp only [triCycEq, Prod.mk.injEq] at hnc
  have hneg_swap : ∀ p q r : Point2D, cross2D p r q = -cross2D p q r := fun p q r ↦ by
    simp only [cross2D_eq]; ring
  have hcyc1 : ∀ p q r : Point2D, cross2D q r p = cross2D p q r := fun p q r ↦ by
    simp only [cross2D_eq]; ring
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl
  all_goals first
    | omega
    | (exfalso; apply hnc; first | (left; omega) | (right; left; omega) | (right; right; omega))
    | (rw [hneg_swap] at hpb; linarith)
    | (rw [hcyc1, hneg_swap] at hpb; linarith)
    | (rw [hcyc1, hcyc1, hneg_swap] at hpb; linarith)

/-- **Disjointness of Type F+ Open Triangles in `dual2D`**: no two distinct Type F+ triangles in
a perturbed lower hull overlap in `OpenTri` of their unperturbed `dual2D` projections. -/
theorem fplus_openTri_disjoint {R : Array Point2D} {tris : Array (ℕ × ℕ × ℕ)}
    (hH : IsPerturbedLowerHull R tris) {i j : ℕ} (hi : i < tris.size) (hj : j < tris.size)
    (hne : i ≠ j)
    (hpos1 : 0 < cross2D (dual2D R[tris[i]!.1]!) (dual2D R[tris[i]!.2.1]!)
      (dual2D R[tris[i]!.2.2]!))
    (hpos2 : 0 < cross2D (dual2D R[tris[j]!.1]!) (dual2D R[tris[j]!.2.1]!)
      (dual2D R[tris[j]!.2.2]!))
    {p : Point2D}
    (hp1 : p ∈ OpenTri (dual2D R[tris[i]!.1]!) (dual2D R[tris[i]!.2.1]!)
      (dual2D R[tris[i]!.2.2]!))
    (hp2 : p ∈ OpenTri (dual2D R[tris[j]!.1]!) (dual2D R[tris[j]!.2.1]!)
      (dual2D R[tris[j]!.2.2]!)) : False := by
  have ht₁ : tris[i]! ∈ tris.toList := by
    rw [getElem!_pos tris i hi]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  have ht₂ : tris[j]! ∈ tris.toList := by
    rw [getElem!_pos tris j hj]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hj)
  set t₁ := tris[i]!; set t₂ := tris[j]!
  have hsp1 := hH.2.2.2.2.2.1 t₁ ht₁
  have hsp2 := hH.2.2.2.2.2.1 t₂ ht₂
  have hlin_pt : ∀ a b : Point2D, ∀ ε : ℝ,
      cross2D (dual2DEps ε a) (dual2DEps ε b) p =
        cross2D (dual2D a) (dual2D b) p +
        ε * ((b.1 ^ 2 - a.1 ^ 2) * (p.2 + a.1) - (-b.1 + a.1) * (-a.1 ^ 2)) := by
    intro a b ε; simp only [cross2D_eq, dual2DEps_eq, dual2D_eq]; ring
  have hex_δ : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      p ∈ OpenTri (dual2DEps ε R[t₁.1]!) (dual2DEps ε R[t₁.2.1]!) (dual2DEps ε R[t₁.2.2]!) ∧
      p ∈ OpenTri (dual2DEps ε R[t₂.1]!) (dual2DEps ε R[t₂.2.1]!) (dual2DEps ε R[t₂.2.2]!) := by
    have h1 : ∀ a b : Point2D, 0 < cross2D (dual2D a) (dual2D b) p →
        ∃ d > 0, ∀ ε : ℝ, 0 < ε → ε < d → 0 < cross2D (dual2DEps ε a) (dual2DEps ε b) p := by
      intro a b hpos
      set C := |(b.1 ^ 2 - a.1 ^ 2) * (p.2 + a.1) - (-b.1 + a.1) * (-a.1 ^ 2)| + 1
      have hC : 0 < C := by positivity
      refine ⟨cross2D (dual2D a) (dual2D b) p / C, div_pos hpos hC, fun ε hε0 hεd ↦ ?_⟩
      rw [hlin_pt]
      have hle : |ε * ((b.1 ^ 2 - a.1 ^ 2) * (p.2 + a.1) - (-b.1 + a.1) * (-a.1 ^ 2))| <
          cross2D (dual2D a) (dual2D b) p := by
        rw [abs_mul, abs_of_pos hε0]
        have h1' : ε * |(b.1 ^ 2 - a.1 ^ 2) * (p.2 + a.1) - (-b.1 + a.1) * (-a.1 ^ 2)| <
            ε * C := mul_lt_mul_of_pos_left (by linarith [abs_nonneg ((b.1 ^ 2 - a.1 ^ 2) *
              (p.2 + a.1) - (-b.1 + a.1) * (-a.1 ^ 2))]) hε0
        have h2' : ε * C < cross2D (dual2D a) (dual2D b) p := by
          have := (lt_div_iff₀ hC).mp hεd; linarith
        linarith
      linarith [(abs_lt.mp hle).1]
    obtain ⟨d1, hd1, hf1⟩ := h1 _ _ hp1.1
    obtain ⟨d2, hd2, hf2⟩ := h1 _ _ hp1.2.1
    obtain ⟨d3, hd3, hf3⟩ := h1 _ _ hp1.2.2
    obtain ⟨d4, hd4, hf4⟩ := h1 _ _ hp2.1
    obtain ⟨d5, hd5, hf5⟩ := h1 _ _ hp2.2.1
    obtain ⟨d6, hd6, hf6⟩ := h1 _ _ hp2.2.2
    refine ⟨min (min (min d1 d2) d3) (min (min d4 d5) d6), by positivity, fun ε hε0 hεd ↦ ?_⟩
    exact ⟨⟨hf1 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_left ..) (le_trans (min_le_left ..)
              (min_le_left ..)))),
            hf2 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_left ..) (le_trans (min_le_left ..)
              (min_le_right ..)))),
            hf3 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_left ..) (min_le_right ..)))⟩,
           ⟨hf4 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_right ..) (le_trans (min_le_left ..)
              (min_le_left ..)))),
            hf5 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_right ..) (le_trans (min_le_left ..)
              (min_le_right ..)))),
            hf6 ε hε0 (lt_of_lt_of_le hεd (le_trans (min_le_right ..) (min_le_right ..)))⟩⟩
  obtain ⟨δ, hδ, hδ_open⟩ := hex_δ
  obtain ⟨ε₁, ε₂, hε₁0, hε₁δ, _, _, hcr, hdet⟩ :=
    exists_eps_realizing_lex R (isMaximalChain_hx_inj hH.2.1) hδ
  obtain ⟨hop1, hop2⟩ := hδ_open ε₁ hε₁0 hε₁δ
  have hcr1 : 0 < cross2D (dual2DEps ε₁ R[t₁.1]!) (dual2DEps ε₁ R[t₁.2.1]!)
      (dual2DEps ε₁ R[t₁.2.2]!) :=
    (hcr t₁.1 t₁.2.1 t₁.2.2 hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp1.2.2.2.1 hsp1.2.2.2.2.1
      hsp1.2.2.2.2.2.1).2.mpr hsp1.2.2.2.2.2.2.1
  have hcr2 : 0 < cross2D (dual2DEps ε₁ R[t₂.1]!) (dual2DEps ε₁ R[t₂.2.1]!)
      (dual2DEps ε₁ R[t₂.2.2]!) :=
    (hcr t₂.1 t₂.2.1 t₂.2.2 hsp2.1 hsp2.2.1 hsp2.2.2.1 hsp2.2.2.2.1 hsp2.2.2.2.2.1
      hsp2.2.2.2.2.2.1).2.mpr hsp2.2.2.2.2.2.2.1
  have hle_plane : ∀ (ta tb : ℕ × ℕ × ℕ) (hta : ta ∈ tris.toList) (htb : tb ∈ tris.toList),
      (∀ m < R.size, m ≠ ta.1 → m ≠ ta.2.1 → m ≠ ta.2.2 →
        0 < det4Pt (lift3DEps ε₁ ε₂ R[ta.1]!) (lift3DEps ε₁ ε₂ R[ta.2.1]!)
          (lift3DEps ε₁ ε₂ R[ta.2.2]!) (lift3DEps ε₁ ε₂ R[m]!)) →
      0 < cross2D (dual2DEps ε₁ R[ta.1]!) (dual2DEps ε₁ R[ta.2.1]!) (dual2DEps ε₁ R[ta.2.2]!) →
      0 < cross2D (dual2DEps ε₁ R[tb.1]!) (dual2DEps ε₁ R[tb.2.1]!) (dual2DEps ε₁ R[tb.2.2]!) →
      p ∈ OpenTri (dual2DEps ε₁ R[tb.1]!) (dual2DEps ε₁ R[tb.2.1]!) (dual2DEps ε₁ R[tb.2.2]!) →
      (∃ v, (v = tb.1 ∨ v = tb.2.1 ∨ v = tb.2.2) ∧ v ≠ ta.1 ∧ v ≠ ta.2.1 ∧ v ≠ ta.2.2) →
      triPlaneVal (lift3DEps ε₁ ε₂ R[ta.1]!) (lift3DEps ε₁ ε₂ R[ta.2.1]!)
          (lift3DEps ε₁ ε₂ R[ta.2.2]!) p <
        triPlaneVal (lift3DEps ε₁ ε₂ R[tb.1]!) (lift3DEps ε₁ ε₂ R[tb.2.1]!)
          (lift3DEps ε₁ ε₂ R[tb.2.2]!) p := by
    intro ta tb _ htb hdeta hcra hcrb hopb hexv
    have hspb := hH.2.2.2.2.2.1 tb htb
    set A := lift3DEps ε₁ ε₂ R[ta.1]!
    set B := lift3DEps ε₁ ε₂ R[ta.2.1]!
    set C := lift3DEps ε₁ ε₂ R[ta.2.2]!
    set P0 := lift3DEps ε₁ ε₂ R[tb.1]!
    set P1 := lift3DEps ε₁ ε₂ R[tb.2.1]!
    set P2 := lift3DEps ε₁ ε₂ R[tb.2.2]!
    have hcra' : 0 < cross2D A.1 B.1 C.1 := hcra
    have hcrb' : 0 < cross2D P0.1 P1.1 P2.1 := hcrb
    have hba : ∀ v, v < R.size →
        triPlaneVal A B C (lift3DEps ε₁ ε₂ R[v]!).1 ≤ (lift3DEps ε₁ ε₂ R[v]!).2 ∧
        (v ≠ ta.1 → v ≠ ta.2.1 → v ≠ ta.2.2 →
          triPlaneVal A B C (lift3DEps ε₁ ε₂ R[v]!).1 < (lift3DEps ε₁ ε₂ R[v]!).2) := by
      intro v hv
      have hid : cross2D A.1 B.1 C.1 * ((lift3DEps ε₁ ε₂ R[v]!).2 -
          triPlaneVal A B C (lift3DEps ε₁ ε₂ R[v]!).1) =
          det4Pt A B C (lift3DEps ε₁ ε₂ R[v]!) := by
        have hne_a : cross2D A.1 B.1 C.1 ≠ 0 := ne_of_gt hcra'
        simp only [triPlaneVal_eq, det4Pt_eq, cross2D_eq] at hne_a ⊢
        field_simp [hne_a]; ring
      constructor
      · by_cases hmem : v = ta.1 ∨ v = ta.2.1 ∨ v = ta.2.2
        · rcases hmem with rfl | rfl | rfl
          · have h0 : det4Pt A B C A = 0 := by simp only [det4Pt_eq]; ring
            nlinarith [hcra', hid, h0]
          · have h0 : det4Pt A B C B = 0 := by simp only [det4Pt_eq]; ring
            nlinarith [hcra', hid, h0]
          · have h0 : det4Pt A B C C = 0 := by simp only [det4Pt_eq]; ring
            nlinarith [hcra', hid, h0]
        · push Not at hmem
          have hpos := hdeta v hv hmem.1 hmem.2.1 hmem.2.2
          nlinarith [hcra', hid, hpos]
      · intro h1 h2 h3
        have hpos := hdeta v hv h1 h2 h3
        nlinarith [hcra', hid, hpos]
    rw [triPlaneVal_bary_eq A B C P0 P1 P2 p (ne_of_gt hcra') (ne_of_gt hcrb')]
    conv_rhs => simp only [triPlaneVal_eq]
    apply div_lt_div_of_pos_right _ hcrb'
    have h0 := hba tb.1 hspb.1; have h1 := hba tb.2.1 hspb.2.1; have h2 := hba tb.2.2 hspb.2.2.1
    obtain ⟨v, hv_mem, hv1, hv2, hv3⟩ := hexv
    have hp_b1 : 0 < cross2D P0.1 P1.1 p := hopb.1
    have hp_b2 : 0 < cross2D P1.1 P2.1 p := hopb.2.1
    have hp_b3 : 0 < cross2D P2.1 P0.1 p := hopb.2.2
    rcases hv_mem with rfl | rfl | rfl
    · nlinarith [hp_b1, hp_b2, hp_b3, h0.2 hv1 hv2 hv3, h1.1, h2.1]
    · nlinarith [hp_b1, hp_b2, hp_b3, h0.1, h1.2 hv1 hv2 hv3, h2.1]
    · nlinarith [hp_b1, hp_b2, hp_b3, h0.1, h1.1, h2.2 hv1 hv2 hv3]
  have hnc12 : ¬triCycEq t₁ t₂ := hH.2.2.2.1 i hi j hj hne
  have hnc21 : ¬triCycEq t₂ t₁ := hH.2.2.2.1 j hj i hi hne.symm
  have hd1 : ∀ m < R.size, m ≠ t₁.1 → m ≠ t₁.2.1 → m ≠ t₁.2.2 →
      0 < det4Pt (lift3DEps ε₁ ε₂ R[t₁.1]!) (lift3DEps ε₁ ε₂ R[t₁.2.1]!)
        (lift3DEps ε₁ ε₂ R[t₁.2.2]!) (lift3DEps ε₁ ε₂ R[m]!) := fun m hm h1 h2 h3 ↦
    (hdet t₁.1 t₁.2.1 t₁.2.2 m hsp1.1 hsp1.2.1 hsp1.2.2.1 hm hsp1.2.2.2.1 hsp1.2.2.2.2.2.1.symm
      h1.symm hsp1.2.2.2.2.1 h2.symm h3.symm).2.mpr (hsp1.2.2.2.2.2.2.2 m hm h1 h2 h3)
  have hd2 : ∀ m < R.size, m ≠ t₂.1 → m ≠ t₂.2.1 → m ≠ t₂.2.2 →
      0 < det4Pt (lift3DEps ε₁ ε₂ R[t₂.1]!) (lift3DEps ε₁ ε₂ R[t₂.2.1]!)
        (lift3DEps ε₁ ε₂ R[t₂.2.2]!) (lift3DEps ε₁ ε₂ R[m]!) := fun m hm h1 h2 h3 ↦
    (hdet t₂.1 t₂.2.1 t₂.2.2 m hsp2.1 hsp2.2.1 hsp2.2.2.1 hm hsp2.2.2.2.1 hsp2.2.2.2.2.2.1.symm
      h1.symm hsp2.2.2.2.2.1 h2.symm h3.symm).2.mpr (hsp2.2.2.2.2.2.2.2 m hm h1 h2 h3)
  have hlt1 := hle_plane t₁ t₂ ht₁ ht₂ hd1 hcr1 hcr2 hop2
    (tri_exists_diff_vert ⟨hsp1.2.2.2.1, hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.1⟩
      ⟨hsp2.2.2.2.1, hsp2.2.2.2.2.1, hsp2.2.2.2.2.2.1⟩ hnc12 hpos1 hpos2)
  have hlt2 := hle_plane t₂ t₁ ht₂ ht₁ hd2 hcr2 hcr1 hop1
    (tri_exists_diff_vert ⟨hsp2.2.2.2.1, hsp2.2.2.2.2.1, hsp2.2.2.2.2.2.1⟩
      ⟨hsp1.2.2.2.1, hsp1.2.2.2.2.1, hsp1.2.2.2.2.2.1⟩ hnc21 hpos2 hpos1)
  linarith

end

end Papers.arxiv_2007_08123
