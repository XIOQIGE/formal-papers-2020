module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxProjGeom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Annulus Triangulation for Projective Max Power Diagrams

Constructs and verifies the deterministic `(p + q' + 6)`-triangle outer annulus triangulation
`outerAnnulusTris` covering `ClosedTri Ω \ OpenTri Δ₁`, where `Ω = ((-1, -1), (3, -1), (-1, 3))`
and `Δ₁ = ((0, 0), (1, 0), (0, 1))`, subdivided along the projective bottom boundary chain `E_bot`
and hypotenuse chain `E_hyp`.

## Main definitions
* `stripTris`: fan triangulation from an outer corner apex to a boundary vertex chain.
* `outerAnnulusTris`: complete outer annulus triangulation of `Ω \ Δ₁`.

## Main results
* `stripTris_edge_count_eq`, `outerAnnulusTris_edge_count_eq`: exact directed half-edge balance
  matching `∂Ω` forward and `∂Δ₁` in reverse.
* `outerAnnulusTris_spec`: strict CCW positivity, disjointness from `OpenTri Δ₁`, pairwise
  `OpenTri` disjointness, and exact coverage of `ClosedTri Ω \ OpenTri Δ₁`.
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 3: Outer annulus triangulation `outerAnnulusTris` on `Ω \ Δ₁` -/

/-- Build consecutive strip triangles `[(apex, chain[j+1], chain[j])]` along a boundary chain. -/
@[expose] def stripTris (apex : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | u :: v :: rest => (apex, v, u) :: stripTris apex (v :: rest)
  | _ => []

/-- Length of `stripTris apex L` is `L.length - 1`. -/
theorem stripTris_length (apex : ℕ) (L : List ℕ) : (stripTris apex L).length = L.length - 1 := by
  match L with
  | [] => simp [stripTris]
  | [_] => simp [stripTris]
  | u :: v :: rest =>
    simp only [stripTris, List.length_cons]
    rw [stripTris_length apex (v :: rest)]; simp

/-- Membership characterization of `stripTris apex L`. -/
theorem stripTris_mem_iff (apex : ℕ) (L : List ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ stripTris apex L ↔
      ∃ (j : ℕ) (hj : j + 1 < L.length), t = (apex, L[j + 1]'hj, L[j]'(by omega)) := by
  match L with
  | [] => simp [stripTris]
  | [_] => simp [stripTris]
  | u :: v :: rest =>
    simp only [stripTris, List.mem_cons]
    rw [stripTris_mem_iff apex (v :: rest) t]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨j + 1, by simpa using hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ m => exact Or.inr ⟨m, by simpa using hj, rfl⟩

/-- Exact `ℕ` directed-edge balance for `stripTris apex L` (`2 ≤ L.length`): all interior spokes
cancel, leaving `(apex, L[last])`, `(L[0], apex)`, and reversed chain edges `L.zip L.tail`. -/
theorem stripTris_edge_count_eq (apex : ℕ) : ∀ (L : List ℕ) (hlen : 2 ≤ L.length) (u v : ℕ),
    (trisDirectedEdges (stripTris apex L)).count (u, v) +
      (if (v, u) = (apex, L[L.length - 1]'(by omega)) then 1 else 0) +
      (if (v, u) = (L[0]'(by omega), apex) then 1 else 0) +
      (L.zip L.tail).count (u, v) =
    (trisDirectedEdges (stripTris apex L)).count (v, u) +
      (if (u, v) = (apex, L[L.length - 1]'(by omega)) then 1 else 0) +
      (if (u, v) = (L[0]'(by omega), apex) then 1 else 0) +
      (L.zip L.tail).count (v, u)
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [a, b], _, u, v => by
    simp only [stripTris, trisDirectedEdges, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem_cons_zero, List.getElem_cons_succ, List.count_cons, List.count_nil, beq_iff_eq]
    have hflip : ∀ x y : ℕ,
        (if (x, y) = (u, v) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((x, y) = (u, v)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    have hflip' : ∀ x y : ℕ,
        (if (x, y) = (v, u) then (1 : ℕ) else 0) = (if (u, v) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((x, y) = (v, u)) ↔ ((u, v) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    have huv : ∀ x y : ℕ,
        (if (u, v) = (x, y) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((u, v) = (x, y)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    rw [hflip apex b, hflip b a, hflip a apex, hflip a b,
      hflip' apex b, hflip' b a, hflip' a apex, hflip' a b,
      huv b apex, huv a b, huv apex a, huv b a, huv apex b, huv a apex]
    omega
  | a :: b :: c :: rest, _, u, v => by
    have ih := stripTris_edge_count_eq apex (b :: c :: rest) (by simp) u v
    have hlast : (a :: b :: c :: rest)[(a :: b :: c :: rest).length - 1]'(by simp) =
        (b :: c :: rest)[(b :: c :: rest).length - 1]'(by simp) := by
      simp
    simp only [stripTris, trisDirectedEdges_eq, List.flatMap_cons, List.count_append,
      List.tail_cons, List.zip_cons_cons, List.getElem_cons_zero, List.count_cons,
      List.count_nil, beq_iff_eq] at ih ⊢
    rw [hlast]
    have hflip : ∀ x y : ℕ,
        (if (x, y) = (u, v) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((x, y) = (u, v)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    have hflip' : ∀ x y : ℕ,
        (if (x, y) = (v, u) then (1 : ℕ) else 0) = (if (u, v) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((x, y) = (v, u)) ↔ ((u, v) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    have huv : ∀ x y : ℕ,
        (if (u, v) = (x, y) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
      fun x y ↦ by
        have h : ((u, v) = (x, y)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
        simp only [h]
    rw [hflip apex b, hflip b a, hflip a apex, hflip a b,
      hflip' apex b, hflip' b a, hflip' a apex, hflip' a b]
    simp only [huv] at ih ⊢
    omega

/-- Outer annulus triangulation of `ClosedTri (-1,-1) (3,-1) (-1,3) \ OpenTri (0,0) (1,0) (0,1)`
matching bottom boundary chain `botChain = [3, ..., 4]` and hypotenuse chain
`hypChain = [4, ..., 5]`
(with `0 = Ω₀`, `1 = Ω₁`, `2 = Ω₂`, `3 = V₀`, `4 = V₁`, `5 = V₂`). -/
@[expose] def outerAnnulusTris (botChain hypChain : List ℕ) : List (ℕ × ℕ × ℕ) :=
  stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain ++ [(1, 2, 5), (2, 0, 3), (2, 3, 5)]

/-- Explicit list decomposition for `outerAnnulusTris`. -/
theorem outerAnnulusTris_eq (botChain hypChain : List ℕ) :
    outerAnnulusTris botChain hypChain =
      stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain ++
        [(1, 2, 5), (2, 0, 3), (2, 3, 5)] := rfl

/-- Exact `ℕ` directed-edge balance of `outerAnnulusTris botChain hypChain`: cancels all internal
annulus edges, leaving forward outer boundary `[(0, 1), (1, 2), (2, 0)]` and reversed `∂Δ₁` edges
`botChain.zip botChain.tail ++ hypChain.zip hypChain.tail ++ [(5, 3)]`. -/
theorem outerAnnulusTris_edge_count_eq {botChain hypChain : List ℕ}
    (hbl : 2 ≤ botChain.length) (hhl : 2 ≤ hypChain.length)
    (hb0 : botChain[0]'(by omega) = 3) (hbl_e : botChain[botChain.length - 1]'(by omega) = 4)
    (hh0 : hypChain[0]'(by omega) = 4) (hhl_e : hypChain[hypChain.length - 1]'(by omega) = 5)
    (u v : ℕ) :
    (trisDirectedEdges (outerAnnulusTris botChain hypChain)).count (u, v) +
      (if (v, u) = (0, 1) then 1 else 0) +
      (if (v, u) = (1, 2) then 1 else 0) +
      (if (v, u) = (2, 0) then 1 else 0) +
      (botChain.zip botChain.tail).count (u, v) +
      (hypChain.zip hypChain.tail).count (u, v) +
      (if (u, v) = (5, 3) then 1 else 0) =
    (trisDirectedEdges (outerAnnulusTris botChain hypChain)).count (v, u) +
      (if (u, v) = (0, 1) then 1 else 0) +
      (if (u, v) = (1, 2) then 1 else 0) +
      (if (u, v) = (2, 0) then 1 else 0) +
      (botChain.zip botChain.tail).count (v, u) +
      (hypChain.zip hypChain.tail).count (v, u) +
      (if (v, u) = (5, 3) then 1 else 0) := by
  have hb := stripTris_edge_count_eq 0 botChain hbl u v
  have hh := stripTris_edge_count_eq 1 hypChain hhl u v
  rw [hb0, hbl_e] at hb
  rw [hh0, hhl_e] at hh
  simp only [outerAnnulusTris, trisDirectedEdges_eq, List.flatMap_append, List.count_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons, List.count_nil,
    beq_iff_eq] at hb hh ⊢
  have hflip : ∀ x y : ℕ,
      (if (x, y) = (u, v) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
    fun x y ↦ by
      have h : ((x, y) = (u, v)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
      simp only [h]
  have hflip' : ∀ x y : ℕ,
      (if (x, y) = (v, u) then (1 : ℕ) else 0) = (if (u, v) = (y, x) then 1 else 0) :=
    fun x y ↦ by
      have h : ((x, y) = (v, u)) ↔ ((u, v) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
      simp only [h]
  have huv : ∀ x y : ℕ,
      (if (u, v) = (x, y) then (1 : ℕ) else 0) = (if (v, u) = (y, x) then 1 else 0) :=
    fun x y ↦ by
      have h : ((u, v) = (x, y)) ↔ ((v, u) = (y, x)) := by simp only [Prod.mk.injEq]; tauto
      simp only [h]
  rw [hflip 0 1, hflip 1 4, hflip 4 0, hflip 1 2, hflip 2 5, hflip 5 1,
    hflip 2 0, hflip 0 3, hflip 3 2, hflip 2 3, hflip 3 5, hflip 5 2,
    hflip' 0 1, hflip' 1 4, hflip' 4 0, hflip' 1 2, hflip' 2 5, hflip' 5 1,
    hflip' 2 0, hflip' 0 3, hflip' 3 2, hflip' 2 3, hflip' 3 5, hflip' 5 2]
  simp only [huv] at hb hh ⊢
  omega

/-- Helper: partition of a segment fan `ClosedTri apex endPt startPt` by `stripTris apex L`. -/
private theorem stripTris_bot_cover {verts : Array Point2D} {botChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1))
    (hbl : 2 ≤ botChain.length)
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    {X : Point2D}
    (hX : X ∈ ClosedTri (-1, -1) verts[botChain[botChain.length - 1]!]! verts[botChain[0]!]!) :
    ∃ t ∈ stripTris 0 botChain, X ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! := by
  induction botChain with
  | nil => simp at hbl
  | cons a tl ih =>
    cases tl with
    | nil => simp at hbl
    | cons b rest =>
      cases rest with
      | nil =>
        refine ⟨(0, b, a), by simp [stripTris], ?_⟩
        rw [hv0]; simpa using hX
      | cons c rest' =>
        by_cases hleft : 0 ≤ cross2D (-1, -1) verts[b]! X
        · -- `X` lies on the left (smaller `x`) side `[a, b]`!
          refine ⟨(0, b, a), by simp [stripTris], ?_⟩
          rw [hv0]
          have h1 := hX.2.2
          have h2 := hX.2.1
          have ha_y : (verts[a]!).2 = 0 := by simpa using hb_y 0 (by simp)
          have hb_y' : (verts[b]!).2 = 0 := by simpa using hb_y 1 (by simp)
          have hlast_y := hb_y (rest'.length + 2) (by simp)
          have hlast_eq : (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! =
              (a :: b :: c :: rest')[rest'.length + 2]! := by
            rfl
          have hlast_y' : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).2 =
              0 := by rw [hlast_eq]; exact hlast_y
          have hab : (verts[a]!).1 < (verts[b]!).1 := by
            have := hb_inc 0 (by simp); simpa using this
          have hbl_lt : (verts[b]!).1 <
              (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 := by
            -- Strictly increasing along `b :: c :: rest'`!
            have hmono : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
                (∀ j (hj : j + 1 < L.length), (verts[L[j]!]!).1 < (verts[L[j + 1]!]!).1) →
                0 < k → (verts[L[0]!]!).1 < (verts[L[k]!]!).1 := by
              intro L k; induction k with
              | zero => intro _ _ h; omega
              | succ m ihm =>
                intro hk hinc _
                by_cases hm0 : m = 0
                · subst hm0; exact hinc 0 hk
                · exact lt_trans (ihm (by omega) hinc (by omega)) (hinc m hk)
            have hlt1 := hmono (b :: c :: rest') (rest'.length + 1) (by simp)
              (fun j hj ↦ by have := hb_inc (j + 1) (by simp at hj ⊢; omega); simpa using this)
              (by omega)
            have hbe : (b :: c :: rest')[0]! = b := rfl
            have hle : (b :: c :: rest')[rest'.length + 1]! =
                (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! := by
              rw [getElem!_pos (b :: c :: rest') _ (by simp),
                getElem!_pos (a :: b :: c :: rest') _ (by simp)]
              simp
            rw [hbe, hle] at hlt1; exact hlt1
          have hx_y0 : X.2 ≤ 0 := by
            change 0 ≤ cross2D verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!
              verts[a]! X at h2
            simp only [cross2D_eq, hlast_y', ha_y] at h2
            have ha_lt : (verts[a]!).1 <
                (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 :=
              lt_trans hab hbl_lt
            nlinarith
          refine ⟨hleft, ?_, ?_⟩
          · simp only [cross2D_eq, ha_y, hb_y']; nlinarith
          · simpa using h1
        · -- `X` lies on the right side `[b, ..., last]`!
          push Not at hleft
          have hrec := ih (by simp)
            (fun j hj ↦ by have := hb_y (j + 1) (by simp at hj ⊢; omega); simpa using this)
            (fun j hj ↦ by have := hb_inc (j + 1) (by simp at hj ⊢; omega); simpa using this)
            ⟨by simpa using hX.1, ?_, by
              change 0 ≤ cross2D verts[b]! (-1, -1) X
              simp only [cross2D_eq] at hleft ⊢; linarith⟩
          · obtain ⟨t, ht, hXt⟩ := hrec
            exact ⟨t, List.mem_cons_of_mem _ ht, hXt⟩
          · have ha_y : (verts[a]!).2 = 0 := by simpa using hb_y 0 (by simp)
            have hb_y' : (verts[b]!).2 = 0 := by simpa using hb_y 1 (by simp)
            have hlast_eq : (b :: c :: rest')[(b :: c :: rest').length - 1]! =
                (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! := by
              rw [getElem!_pos (b :: c :: rest') _ (by simp),
                getElem!_pos (a :: b :: c :: rest') _ (by simp)]
              simp
            have hlast_y : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).2 =
                0 := by
              have h := hb_y (rest'.length + 2) (by simp)
              have he : (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! =
                  (a :: b :: c :: rest')[rest'.length + 2]! := rfl
              rw [he]; exact h
            have hbl_lt : (verts[b]!).1 <
                (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 := by
              have hmono : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
                  (∀ j (hj : j + 1 < L.length), (verts[L[j]!]!).1 < (verts[L[j + 1]!]!).1) →
                  0 < k → (verts[L[0]!]!).1 < (verts[L[k]!]!).1 := by
                intro L k; induction k with
                | zero => intro _ _ h; omega
                | succ m ihm =>
                  intro hk hinc _
                  by_cases hm0 : m = 0
                  · subst hm0; exact hinc 0 hk
                  · exact lt_trans (ihm (by omega) hinc (by omega)) (hinc m hk)
              have hlt1 := hmono (b :: c :: rest') (rest'.length + 1) (by simp)
                (fun j hj ↦ by have := hb_inc (j + 1) (by simp at hj ⊢; omega); simpa using this)
                (by omega)
              rw [show (b :: c :: rest')[0]! = b from rfl,
                show (b :: c :: rest')[rest'.length + 1]! =
                  (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! by
                  rw [getElem!_pos (b :: c :: rest') _ (by simp),
                    getElem!_pos (a :: b :: c :: rest') _ (by simp)]; simp] at hlt1
              exact hlt1
            have hab : (verts[a]!).1 < (verts[b]!).1 := by
              have := hb_inc 0 (by simp); simpa using this
            have hx_y0 : X.2 ≤ 0 := by
              have h2 := hX.2.1
              change 0 ≤ cross2D verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!
                verts[a]! X at h2
              simp only [cross2D_eq, hlast_y, ha_y] at h2; nlinarith
            change 0 ≤ cross2D verts[(b :: c :: rest')[(b :: c :: rest').length - 1]!]!
              verts[b]! X
            rw [hlast_eq]; simp only [cross2D_eq, hlast_y, hb_y']; nlinarith

/-- Helper: partition of hypotenuse fan `ClosedTri (3,-1) V₂ V₁` by `stripTris 1 hypChain`. -/
private theorem stripTris_hyp_cover {verts : Array Point2D} {hypChain : List ℕ}
    (hv1 : verts[1]! = (3, -1))
    (hhl : 2 ≤ hypChain.length)
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1)
    {X : Point2D}
    (hX : X ∈ ClosedTri (3, -1) verts[hypChain[hypChain.length - 1]!]! verts[hypChain[0]!]!) :
    ∃ t ∈ stripTris 1 hypChain, X ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! := by
  induction hypChain with
  | nil => simp at hhl
  | cons a tl ih =>
    cases tl with
    | nil => simp at hhl
    | cons b rest =>
      cases rest with
      | nil =>
        refine ⟨(1, b, a), by simp [stripTris], ?_⟩
        rw [hv1]; simpa using hX
      | cons c rest' =>
        have hlast_eq : (b :: c :: rest')[(b :: c :: rest').length - 1]! =
            (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! := by
          rw [getElem!_pos _ _ (by simp), getElem!_pos _ _ (by simp)]; simp
        have ha_s : (verts[a]!).1 + (verts[a]!).2 = 1 := by simpa using hh_sum 0 (by simp)
        have hb_s : (verts[b]!).1 + (verts[b]!).2 = 1 := by simpa using hh_sum 1 (by simp)
        have hlast_s : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 +
            (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).2 = 1 := by
          have h := hh_sum (rest'.length + 2) (by simp)
          have he : (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! =
              (a :: b :: c :: rest')[rest'.length + 2]! := rfl
          rw [he]; exact h
        have hab : (verts[b]!).1 < (verts[a]!).1 := by
          have := hh_dec 0 (by simp); simpa using this
        have hbl_gt : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 <
            (verts[b]!).1 := by
          have hmono : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
              (∀ j (hj : j + 1 < L.length), (verts[L[j + 1]!]!).1 < (verts[L[j]!]!).1) →
              0 < k → (verts[L[k]!]!).1 < (verts[L[0]!]!).1 := by
            intro L k; induction k with
            | zero => intro _ _ h; omega
            | succ m ihm =>
              intro hk hdec _
              by_cases hm0 : m = 0
              · subst hm0; exact hdec 0 hk
              · exact lt_trans (hdec m hk) (ihm (by omega) hdec (by omega))
          have hlt1 := hmono (b :: c :: rest') (rest'.length + 1) (by simp)
            (fun j hj ↦ by have := hh_dec (j + 1) (by simp at hj ⊢; omega); simpa using this)
            (by omega)
          rw [show (b :: c :: rest')[0]! = b from rfl,
            show (b :: c :: rest')[rest'.length + 1]! =
              (a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]! by
              rw [getElem!_pos (b :: c :: rest') _ (by simp),
                getElem!_pos (a :: b :: c :: rest') _ (by simp)]; simp] at hlt1
          exact hlt1
        have hx_ge1 : 1 ≤ X.1 + X.2 := by
          have h2 := hX.2.1
          change 0 ≤ cross2D verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!
            verts[a]! X at h2
          simp only [cross2D_eq] at h2
          have h1 : (verts[a]!).2 = 1 - (verts[a]!).1 := by linarith
          have h3 : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).2 =
              1 - (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 := by
            linarith
          rw [h1, h3] at h2; nlinarith
        by_cases hleft : 0 ≤ cross2D (3, -1) verts[b]! X
        · refine ⟨(1, b, a), by simp [stripTris], ?_⟩
          rw [hv1]
          refine ⟨hleft, ?_, by simpa using hX.2.2⟩
          simp only [cross2D_eq]
          have h1 : (verts[a]!).2 = 1 - (verts[a]!).1 := by linarith
          have h2 : (verts[b]!).2 = 1 - (verts[b]!).1 := by linarith
          rw [h1, h2]; nlinarith
        · push Not at hleft
          have hrec := ih (by simp)
            (fun j hj ↦ by have := hh_sum (j + 1) (by simp at hj ⊢; omega); simpa using this)
            (fun j hj ↦ by have := hh_dec (j + 1) (by simp at hj ⊢; omega); simpa using this)
            ⟨by simpa using hX.1, ?_, by
              change 0 ≤ cross2D verts[b]! (3, -1) X
              simp only [cross2D_eq] at hleft ⊢; linarith⟩
          · obtain ⟨t, ht, hXt⟩ := hrec
            exact ⟨t, List.mem_cons_of_mem _ ht, hXt⟩
          · change 0 ≤ cross2D verts[(b :: c :: rest')[(b :: c :: rest').length - 1]!]!
              verts[b]! X
            rw [hlast_eq]; simp only [cross2D_eq]
            have h1 : (verts[b]!).2 = 1 - (verts[b]!).1 := by linarith
            have h3 : (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).2 =
                1 - (verts[(a :: b :: c :: rest')[(a :: b :: c :: rest').length - 1]!]!).1 := by
              linarith
            rw [h1, h3]; nlinarith

private theorem stripTris_getElem (apex : ℕ) :
    ∀ (L : List ℕ) (j : ℕ) (hj : j < (stripTris apex L).length),
      (stripTris apex L)[j] =
        (apex, L[j + 1]'(by rw [stripTris_length] at hj; omega),
          L[j]'(by rw [stripTris_length] at hj; omega))
  | [], _, hj => by simp [stripTris] at hj
  | [_], _, hj => by simp [stripTris] at hj
  | _ :: _ :: _, 0, _ => rfl
  | _ :: b :: rest, m + 1, hj =>
      stripTris_getElem apex (b :: rest) m (by simpa [stripTris] using hj)

private theorem outerAnnulusTris_bot_in_R0 {verts : Array Point2D} {botChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1))
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    (hb_bd : ∀ j < botChain.length,
      0 ≤ (verts[botChain[j]!]!).1 ∧ (verts[botChain[j]!]!).1 ≤ 1)
    {j : ℕ} (hj : j < (stripTris 0 botChain).length) {X : Point2D}
    (hX : X ∈ OpenTri verts[(stripTris 0 botChain)[j].1]!
      verts[(stripTris 0 botChain)[j].2.1]! verts[(stripTris 0 botChain)[j].2.2]!) :
    X.2 < 0 ∧ X.1 - 2 * X.2 < 1 ∧ X.2 < X.1 := by
  rw [stripTris_getElem 0 botChain j hj] at hX
  have hj1 : j + 1 < botChain.length := by have := stripTris_length 0 botChain; omega
  have hy1 := hb_y j (by omega); have hy2 := hb_y (j + 1) hj1; have hinc := hb_inc j hj1
  have hbd1 := hb_bd j (by omega); have hbd2 := hb_bd (j + 1) hj1
  rw [getElem!_pos botChain j (by omega)] at hy1 hinc hbd1
  rw [getElem!_pos botChain (j + 1) hj1] at hy2 hinc hbd2
  rw [hv0] at hX
  simp only [openTri_eq, Set.mem_ofPred_eq, cross2D_eq, hy1, hy2] at hX
  have hX2 : X.2 < 0 := by nlinarith
  exact ⟨hX2, by nlinarith, by nlinarith⟩

private theorem outerAnnulusTris_hyp_in_R2 {verts : Array Point2D} {hypChain : List ℕ}
    (hv1 : verts[1]! = (3, -1))
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1)
    (hh_bd : ∀ j < hypChain.length,
      0 ≤ (verts[hypChain[j]!]!).1 ∧ (verts[hypChain[j]!]!).1 ≤ 1)
    {j : ℕ} (hj : j < (stripTris 1 hypChain).length) {X : Point2D}
    (hX : X ∈ OpenTri verts[(stripTris 1 hypChain)[j].1]!
      verts[(stripTris 1 hypChain)[j].2.1]! verts[(stripTris 1 hypChain)[j].2.2]!) :
    0 < X.1 ∧ 1 < X.1 + X.2 ∧ 1 < X.1 + 2 * X.2 ∧ 2 * X.1 + 3 * X.2 < 3 := by
  rw [stripTris_getElem 1 hypChain j hj] at hX
  have hj1 : j + 1 < hypChain.length := by have := stripTris_length 1 hypChain; omega
  have hs1 := hh_sum j (by omega); have hs2 := hh_sum (j + 1) hj1; have hdec := hh_dec j hj1
  have hbd1 := hh_bd j (by omega); have hbd2 := hh_bd (j + 1) hj1
  rw [getElem!_pos hypChain j (by omega)] at hs1 hdec hbd1
  rw [getElem!_pos hypChain (j + 1) hj1] at hs2 hdec hbd2
  have hy1 : (verts[hypChain[j]]!).2 = 1 - (verts[hypChain[j]]!).1 := by linarith
  have hy2 : (verts[hypChain[j + 1]]!).2 = 1 - (verts[hypChain[j + 1]]!).1 := by linarith
  rw [hv1] at hX
  simp only [openTri_eq, Set.mem_ofPred_eq, cross2D_eq, hy1, hy2] at hX
  have hsum1 : 1 < X.1 + X.2 := by nlinarith
  have hsum2 : X.1 + X.2 < 2 := by nlinarith
  have h23 : 2 * X.1 + 3 * X.2 < 3 := by nlinarith
  have h12 : 1 < X.1 + 2 * X.2 := by nlinarith
  exact ⟨by linarith, hsum1, h12, h23⟩

private theorem outerAnnulusTris_bot_disj {verts : Array Point2D} {botChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1))
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    (hb_mono : ∀ i j, i < j → j < botChain.length →
      (verts[botChain[i]!]!).1 < (verts[botChain[j]!]!).1)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (stripTris 0 botChain).length)
    (hj₂ : j₂ < (stripTris 0 botChain).length) (hlt : j₁ < j₂) {X : Point2D}
    (hX1 : X ∈ OpenTri verts[(stripTris 0 botChain)[j₁].1]!
      verts[(stripTris 0 botChain)[j₁].2.1]! verts[(stripTris 0 botChain)[j₁].2.2]!)
    (hX2 : X ∈ OpenTri verts[(stripTris 0 botChain)[j₂].1]!
      verts[(stripTris 0 botChain)[j₂].2.1]! verts[(stripTris 0 botChain)[j₂].2.2]!) : False := by
  rw [stripTris_getElem 0 botChain j₁ hj₁] at hX1
  rw [stripTris_getElem 0 botChain j₂ hj₂] at hX2
  have hlen0 := stripTris_length 0 botChain
  have hy1 := hb_y (j₁ + 1) (by omega); have hy2 := hb_y j₂ (by omega)
  have hy0 := hb_y j₁ (by omega); have hy3 := hb_y (j₂ + 1) (by omega)
  have hinc1 := hb_inc j₁ (by omega)
  rw [getElem!_pos botChain (j₁ + 1) (by omega)] at hy1 hinc1
  rw [getElem!_pos botChain j₂ (by omega)] at hy2
  rw [getElem!_pos botChain j₁ (by omega)] at hy0 hinc1
  rw [getElem!_pos botChain (j₂ + 1) (by omega)] at hy3
  have hle_x : (verts[botChain[j₁ + 1]]!).1 ≤ (verts[botChain[j₂]]!).1 := by
    by_cases heq : j₁ + 1 = j₂
    · subst heq; exact le_rfl
    · have hm := hb_mono (j₁ + 1) j₂ (by omega) (by omega)
      rw [getElem!_pos botChain (j₁ + 1) (by omega), getElem!_pos botChain j₂ (by omega)] at hm
      exact hm.le
  rw [hv0] at hX1 hX2
  simp only [openTri_eq, Set.mem_ofPred_eq, cross2D_eq, hy0, hy1, hy2, hy3] at hX1 hX2
  have hX2_gt : -1 < X.2 := by nlinarith
  nlinarith

private theorem outerAnnulusTris_hyp_disj {verts : Array Point2D} {hypChain : List ℕ}
    (hv1 : verts[1]! = (3, -1))
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1)
    (hh_mono : ∀ i j, i < j → j < hypChain.length →
      (verts[hypChain[j]!]!).1 < (verts[hypChain[i]!]!).1)
    (hh_bd : ∀ j < hypChain.length,
      0 ≤ (verts[hypChain[j]!]!).1 ∧ (verts[hypChain[j]!]!).1 ≤ 1)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (stripTris 1 hypChain).length)
    (hj₂ : j₂ < (stripTris 1 hypChain).length) (hlt : j₁ < j₂) {X : Point2D}
    (hX1 : X ∈ OpenTri verts[(stripTris 1 hypChain)[j₁].1]!
      verts[(stripTris 1 hypChain)[j₁].2.1]! verts[(stripTris 1 hypChain)[j₁].2.2]!)
    (hX2 : X ∈ OpenTri verts[(stripTris 1 hypChain)[j₂].1]!
      verts[(stripTris 1 hypChain)[j₂].2.1]! verts[(stripTris 1 hypChain)[j₂].2.2]!) : False := by
  have hR2 := outerAnnulusTris_hyp_in_R2 hv1 hh_sum hh_dec hh_bd hj₁ hX1
  rw [stripTris_getElem 1 hypChain j₁ hj₁] at hX1
  rw [stripTris_getElem 1 hypChain j₂ hj₂] at hX2
  have hlen2 := stripTris_length 1 hypChain
  have hs1 := hh_sum (j₁ + 1) (by omega); have hs2 := hh_sum j₂ (by omega)
  rw [getElem!_pos hypChain (j₁ + 1) (by omega)] at hs1
  rw [getElem!_pos hypChain j₂ (by omega)] at hs2
  have hge_x : (verts[hypChain[j₂]]!).1 ≤ (verts[hypChain[j₁ + 1]]!).1 := by
    by_cases heq : j₁ + 1 = j₂
    · subst heq; exact le_rfl
    · have hm := hh_mono (j₁ + 1) j₂ (by omega) (by omega)
      rw [getElem!_pos hypChain (j₁ + 1) (by omega), getElem!_pos hypChain j₂ (by omega)] at hm
      exact hm.le
  have hX_lt2 : X.1 + X.2 < 2 := by linarith [hR2.1, hR2.2.2.2]
  rw [hv1] at hX1 hX2
  have h1 := hX1.1
  have h2 := hX2.2.2
  simp only [cross2D_eq] at h1 h2
  have hy1 : (verts[hypChain[j₁ + 1]]!).2 = 1 - (verts[hypChain[j₁ + 1]]!).1 := by linarith
  have hy2 : (verts[hypChain[j₂]]!).2 = 1 - (verts[hypChain[j₂]]!).1 := by linarith
  rw [hy1] at h1; rw [hy2] at h2
  nlinarith

private theorem outerAnnulusTris_getElem {botChain hypChain : List ℕ} {k : ℕ}
    (hk : k < (outerAnnulusTris botChain hypChain).length) :
    let L0 := (stripTris 0 botChain).length
    let L2 := (stripTris 1 hypChain).length
    (outerAnnulusTris botChain hypChain)[k] =
      if h0 : k < L0 then (stripTris 0 botChain)[k]'h0
      else if k = L0 then (0, 1, 4)
      else if h2 : L0 < k ∧ k < L0 + 1 + L2 then
        (stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)
      else if k = L0 + 1 + L2 then (1, 2, 5)
      else if k = L0 + 1 + L2 + 1 then (2, 0, 3)
      else (2, 3, 5) := by
  dsimp only
  set L0 := (stripTris 0 botChain).length
  set L2 := (stripTris 1 hypChain).length
  have hO_len : (outerAnnulusTris botChain hypChain).length = L0 + 1 + L2 + 3 := by
    simp [outerAnnulusTris, L0, L2]; omega
  dsimp only [outerAnnulusTris] at hk hO_len ⊢
  have hlen_t : (stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain).length =
      L0 + 1 + L2 := by simp [L0, L2]; omega
  split_ifs with h0 h1 h2 h3 h4
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left h0]
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    simp [h1]
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    congr 1; simp
  · rw [List.getElem_append_right (by simp; omega)]
    have hidx : k - (stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain).length = 0 := by
      omega
    simp only [hidx]; rfl
  · rw [List.getElem_append_right (by simp; omega)]
    have hidx : k - (stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain).length = 1 := by
      omega
    simp only [hidx]; rfl
  · rw [List.getElem_append_right (by simp; omega)]
    have hidx : k - (stripTris 0 botChain ++ [(0, 1, 4)] ++ stripTris 1 hypChain).length = 2 := by
      omega
    simp only [hidx]; rfl

private theorem outerAnnulusTris_disjoint {verts : Array Point2D} {botChain hypChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1)) (hv1 : verts[1]! = (3, -1)) (hv2 : verts[2]! = (-1, 3))
    (hv3 : verts[3]! = (0, 0)) (hv4 : verts[4]! = (1, 0)) (hv5 : verts[5]! = (0, 1))
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    (hb_mono : ∀ i j, i < j → j < botChain.length →
      (verts[botChain[i]!]!).1 < (verts[botChain[j]!]!).1)
    (hb_bd : ∀ j < botChain.length,
      0 ≤ (verts[botChain[j]!]!).1 ∧ (verts[botChain[j]!]!).1 ≤ 1)
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1)
    (hh_mono : ∀ i j, i < j → j < hypChain.length →
      (verts[hypChain[j]!]!).1 < (verts[hypChain[i]!]!).1)
    (hh_bd : ∀ j < hypChain.length,
      0 ≤ (verts[hypChain[j]!]!).1 ∧ (verts[hypChain[j]!]!).1 ≤ 1) :
    let O := outerAnnulusTris botChain hypChain
    ∀ i₁ i₂ (hi₁ : i₁ < O.length) (hi₂ : i₂ < O.length), i₁ ≠ i₂ →
      OpenTri verts[O[i₁].1]! verts[O[i₁].2.1]! verts[O[i₁].2.2]! ∩
      OpenTri verts[O[i₂].1]! verts[O[i₂].2.1]! verts[O[i₂].2.2]! = ∅ := by
  set L0 := (stripTris 0 botChain).length
  set L2 := (stripTris 1 hypChain).length
  have hO_len : (outerAnnulusTris botChain hypChain).length = L0 + 1 + L2 + 3 := by
    simp [outerAnnulusTris, L0, L2]; omega
  have hlt_disj : ∀ i₁ i₂ (hi₁ : i₁ < (outerAnnulusTris botChain hypChain).length)
      (hi₂ : i₂ < (outerAnnulusTris botChain hypChain).length), i₁ < i₂ →
      ∀ X, X ∈ OpenTri verts[(outerAnnulusTris botChain hypChain)[i₁].1]!
          verts[(outerAnnulusTris botChain hypChain)[i₁].2.1]!
          verts[(outerAnnulusTris botChain hypChain)[i₁].2.2]! →
        X ∈ OpenTri verts[(outerAnnulusTris botChain hypChain)[i₂].1]!
          verts[(outerAnnulusTris botChain hypChain)[i₂].2.1]!
          verts[(outerAnnulusTris botChain hypChain)[i₂].2.2]! → False := by
    intro i₁ i₂ hi₁ hi₂ hlt X hX1 hX2
    have hcls : ∀ k (hk : k < (outerAnnulusTris botChain hypChain).length),
        X ∈ OpenTri verts[(outerAnnulusTris botChain hypChain)[k].1]!
          verts[(outerAnnulusTris botChain hypChain)[k].2.1]!
          verts[(outerAnnulusTris botChain hypChain)[k].2.2]! →
        (∃ h0 : k < L0,
          X ∈ OpenTri verts[(stripTris 0 botChain)[k].1]!
            verts[(stripTris 0 botChain)[k].2.1]! verts[(stripTris 0 botChain)[k].2.2]! ∧
          X.2 < 0 ∧ X.1 - 2 * X.2 < 1 ∧ X.2 < X.1) ∨
        (k = L0 ∧ -1 < X.2 ∧ X.1 + 2 * X.2 < 1 ∧ 1 < X.1 - 2 * X.2) ∨
        (∃ h2 : L0 < k ∧ k < L0 + 1 + L2,
          X ∈ OpenTri verts[((stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)).1]!
            verts[((stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)).2.1]!
            verts[((stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)).2.2]! ∧
          0 < X.1 ∧ 1 < X.1 + X.2 ∧ 1 < X.1 + 2 * X.2 ∧ 2 * X.1 + 3 * X.2 < 3) ∨
        (k = L0 + 1 + L2 ∧ X.1 + X.2 < 2 ∧ 1 < 2 * X.1 + X.2 ∧ 3 < 2 * X.1 + 3 * X.2) ∨
        (k = L0 + 1 + L2 + 1 ∧ -1 < X.1 ∧ X.1 < 0 ∧ X.1 < X.2 ∧ 3 * X.1 + X.2 < 0) ∨
        (k = L0 + 1 + L2 + 2 ∧ X.1 < 0 ∧ 0 < 3 * X.1 + X.2 ∧ 2 * X.1 + X.2 < 1) := by
      intro k hk hX
      rw [outerAnnulusTris_getElem hk] at hX
      change X ∈ OpenTri verts[(if h0 : k < L0 then (stripTris 0 botChain)[k]'h0
        else if k = L0 then (0, 1, 4)
        else if h2 : L0 < k ∧ k < L0 + 1 + L2 then
          (stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)
        else if k = L0 + 1 + L2 then (1, 2, 5)
        else if k = L0 + 1 + L2 + 1 then (2, 0, 3)
        else (2, 3, 5)).1]!
        verts[(if h0 : k < L0 then (stripTris 0 botChain)[k]'h0
        else if k = L0 then (0, 1, 4)
        else if h2 : L0 < k ∧ k < L0 + 1 + L2 then
          (stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)
        else if k = L0 + 1 + L2 then (1, 2, 5)
        else if k = L0 + 1 + L2 + 1 then (2, 0, 3)
        else (2, 3, 5)).2.1]!
        verts[(if h0 : k < L0 then (stripTris 0 botChain)[k]'h0
        else if k = L0 then (0, 1, 4)
        else if h2 : L0 < k ∧ k < L0 + 1 + L2 then
          (stripTris 1 hypChain)[k - (L0 + 1)]'(by omega)
        else if k = L0 + 1 + L2 then (1, 2, 5)
        else if k = L0 + 1 + L2 + 1 then (2, 0, 3)
        else (2, 3, 5)).2.2]! at hX
      by_cases h0 : k < L0
      · simp only [h0, ↓reduceDIte] at hX
        exact Or.inl ⟨h0, hX, outerAnnulusTris_bot_in_R0 hv0 hb_y hb_inc hb_bd h0 hX⟩
      · simp only [h0, ↓reduceDIte] at hX
        by_cases h1 : k = L0
        · simp only [h1, ↓reduceIte, hv0, hv1, hv4, openTri_eq, Set.mem_ofPred_eq, cross2D_eq] at hX
          exact Or.inr (Or.inl ⟨h1, by linarith, by linarith, by linarith⟩)
        · simp only [h1, ↓reduceIte] at hX
          by_cases h2 : L0 < k ∧ k < L0 + 1 + L2
          · rw [dite_eq_left_of_eq_true (eq_true h2)] at hX
            exact Or.inr (Or.inr (Or.inl ⟨h2, hX,
              outerAnnulusTris_hyp_in_R2 hv1 hh_sum hh_dec hh_bd (by omega) hX⟩))
          · rw [dite_eq_right_of_eq_false (eq_false h2)] at hX
            by_cases h3 : k = L0 + 1 + L2
            · simp only [h3, ↓reduceIte, hv1, hv2, hv5, openTri_eq, Set.mem_ofPred_eq,
              cross2D_eq] at hX
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by linarith, by linarith, by linarith⟩)))
            · simp only [h3, ↓reduceIte] at hX
              by_cases h4 : k = L0 + 1 + L2 + 1
              · simp only [h4, ↓reduceIte, hv2, hv0, hv3, openTri_eq, Set.mem_ofPred_eq,
                cross2D_eq] at hX
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨h4, by linarith, by linarith, by linarith, by linarith⟩))))
              · simp only [h4, ↓reduceIte, hv2, hv3, hv5, openTri_eq, Set.mem_ofPred_eq,
                cross2D_eq] at hX
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨by omega, by linarith, by linarith, by linarith⟩))))
    rcases hcls i₁ hi₁ hX1 with
      ⟨h0₁, hB1, a1⟩ | ⟨h1₁, a1⟩ | ⟨h2₁, hH1, a1⟩ | ⟨h3₁, a1⟩ | ⟨h4₁, a1⟩ | ⟨h5₁, a1⟩ <;>
    rcases hcls i₂ hi₂ hX2 with
      ⟨h0₂, hB2, a2⟩ | ⟨h1₂, a2⟩ | ⟨h2₂, hH2, a2⟩ | ⟨h3₂, a2⟩ | ⟨h4₂, a2⟩ | ⟨h5₂, a2⟩
    · exact outerAnnulusTris_bot_disj hv0 hb_y hb_inc hb_mono h0₁ h0₂ hlt hB1 hB2
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · omega
    · omega
    · linarith
    · linarith
    · linarith
    · linarith
    · omega
    · omega
    · exact outerAnnulusTris_hyp_disj hv1 hh_sum hh_dec hh_mono hh_bd
        (show i₁ - (L0 + 1) < L2 by omega) (show i₂ - (L0 + 1) < L2 by omega) (by omega) hH1 hH2
    · linarith
    · linarith
    · linarith
    · omega
    · omega
    · omega
    · omega
    · linarith
    · linarith
    · omega
    · omega
    · omega
    · omega
    · omega
    · linarith
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  dsimp only
  intro i₁ i₂ hi₁ hi₂ hne
  ext X; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hX1 hX2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj i₁ i₂ hi₁ hi₂ hlt X hX1 hX2
  · exact hlt_disj i₂ i₁ hi₂ hi₁ hgt X hX2 hX1

private theorem outerAnnulusTris_cover {verts : Array Point2D} {botChain hypChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1)) (hv1 : verts[1]! = (3, -1)) (hv2 : verts[2]! = (-1, 3))
    (hv3 : verts[3]! = (0, 0)) (hv4 : verts[4]! = (1, 0)) (hv5 : verts[5]! = (0, 1))
    (hbl : 2 ≤ botChain.length) (hhl : 2 ≤ hypChain.length)
    (hb0 : botChain[0]'(by omega) = 3) (hbl_e : botChain[botChain.length - 1]'(by omega) = 4)
    (hh0 : hypChain[0]'(by omega) = 4) (hhl_e : hypChain[hypChain.length - 1]'(by omega) = 5)
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1)
    {X : Point2D} (hΩ : X ∈ ClosedTri (-1, -1) (3, -1) (-1, 3))
    (hnot : X ∉ OpenTri (0, 0) (1, 0) (0, 1)) :
    ∃ t ∈ outerAnnulusTris botChain hypChain,
      X ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]! := by
  have hΩ1 : -1 ≤ X.2 := by have := hΩ.1; simp only [cross2D_eq] at this; linarith
  have hΩ2 : X.1 + X.2 ≤ 2 := by have := hΩ.2.1; simp only [cross2D_eq] at this; linarith
  have hΩ3 : -1 ≤ X.1 := by have := hΩ.2.2; simp only [cross2D_eq] at this; linarith
  have hout : X.2 ≤ 0 ∨ 1 ≤ X.1 + X.2 ∨ X.1 ≤ 0 := by
    by_contra h; push Not at h
    exact hnot ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
      by simp only [cross2D_eq]; linarith⟩
  by_cases hR0 : X.2 ≤ 0 ∧ X.1 - 2 * X.2 ≤ 1 ∧ X.2 ≤ X.1
  · have hX0 : X ∈ ClosedTri (-1, -1) verts[botChain[botChain.length - 1]!]!
        verts[botChain[0]!]! := by
      rw [getElem!_pos botChain (botChain.length - 1) (by omega), hbl_e, hv4,
        getElem!_pos botChain 0 (by omega), hb0, hv3]
      exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
        by simp only [cross2D_eq]; linarith⟩
    obtain ⟨t, ht, hXt⟩ := stripTris_bot_cover hv0 hbl hb_y hb_inc hX0
    exact ⟨t, by simp only [outerAnnulusTris, List.mem_append]; exact Or.inl (Or.inl (Or.inl ht)),
      hXt⟩
  · by_cases hR1 : X.1 + 2 * X.2 ≤ 1 ∧ 1 ≤ X.1 - 2 * X.2
    · refine ⟨(0, 1, 4), by simp [outerAnnulusTris], ?_⟩
      rw [hv0, hv1, hv4]
      exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
        by simp only [cross2D_eq]; linarith⟩
    · by_cases hR2 : 1 ≤ X.1 + X.2 ∧ 1 ≤ X.1 + 2 * X.2 ∧ 2 * X.1 + 3 * X.2 ≤ 3
      · have hX2 : X ∈ ClosedTri (3, -1) verts[hypChain[hypChain.length - 1]!]!
            verts[hypChain[0]!]! := by
          rw [getElem!_pos hypChain (hypChain.length - 1) (by omega), hhl_e, hv5,
            getElem!_pos hypChain 0 (by omega), hh0, hv4]
          exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
            by simp only [cross2D_eq]; linarith⟩
        obtain ⟨t, ht, hXt⟩ := stripTris_hyp_cover hv1 hhl hh_sum hh_dec hX2
        exact ⟨t, by simp only [outerAnnulusTris, List.mem_append]; exact Or.inl (Or.inr ht), hXt⟩
      · by_cases hR3 : 1 ≤ 2 * X.1 + X.2 ∧ 3 ≤ 2 * X.1 + 3 * X.2
        · refine ⟨(1, 2, 5), by simp [outerAnnulusTris], ?_⟩
          rw [hv1, hv2, hv5]
          exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
            by simp only [cross2D_eq]; linarith⟩
        · by_cases hR4 : X.1 ≤ X.2 ∧ 3 * X.1 + X.2 ≤ 0
          · refine ⟨(2, 0, 3), by simp [outerAnnulusTris], ?_⟩
            rw [hv2, hv0, hv3]
            exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
              by simp only [cross2D_eq]; linarith⟩
          · refine ⟨(2, 3, 5), by simp [outerAnnulusTris], ?_⟩
            rw [hv2, hv3, hv5]
            have h5a : 0 ≤ 3 * X.1 + X.2 := by
              by_contra hlt; push Not at hlt
              rcases hout with h1 | h2 | h3
              · by_cases h12 : X.1 - 2 * X.2 ≤ 1
                · exact hR0 ⟨h1, h12, by by_contra h'; exact hR4 ⟨by linarith, hlt.le⟩⟩
                · exact hR1 ⟨by linarith, by linarith⟩
              · exact hR4 ⟨by linarith, hlt.le⟩
              · by_cases hxy : X.1 ≤ X.2
                · exact hR4 ⟨hxy, hlt.le⟩
                · by_cases h12 : X.1 - 2 * X.2 ≤ 1
                  · exact hR0 ⟨by linarith, h12, by linarith⟩
                  · exact hR1 ⟨by linarith, by linarith⟩
            have h5b : X.1 ≤ 0 := by
              by_contra hgt; push Not at hgt
              rcases hout with h1 | h2 | h3
              · by_cases h12 : X.1 - 2 * X.2 ≤ 1
                · exact hR0 ⟨h1, h12, by linarith⟩
                · by_cases h12' : X.1 + 2 * X.2 ≤ 1
                  · exact hR1 ⟨h12', by linarith⟩
                  · by_cases h23 : 2 * X.1 + 3 * X.2 ≤ 3
                    · exact hR2 ⟨by linarith, by linarith, h23⟩
                    · exact hR3 ⟨by linarith, by linarith⟩
              · by_cases h12' : X.1 + 2 * X.2 ≤ 1
                · exact hR1 ⟨h12', by linarith⟩
                · by_cases h23 : 2 * X.1 + 3 * X.2 ≤ 3
                  · exact hR2 ⟨h2, by linarith, h23⟩
                  · exact hR3 ⟨by linarith, by linarith⟩
              · linarith
            have h5c : 2 * X.1 + X.2 ≤ 1 := by
              by_contra hgt; push Not at hgt
              rcases hout with h1 | h2 | h3
              · linarith
              · by_cases h23 : 2 * X.1 + 3 * X.2 ≤ 3
                · exact hR2 ⟨h2, by linarith, h23⟩
                · exact hR3 ⟨hgt.le, by linarith⟩
              · by_cases h23 : 2 * X.1 + 3 * X.2 ≤ 3
                · linarith
                · exact hR3 ⟨hgt.le, by linarith⟩
            exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
              by simp only [cross2D_eq]; linarith⟩

/-- **Complete Verification of `outerAnnulusTris`**: positivity, disjointness from `OpenTri Δ₁`,
pairwise `OpenTri` disjointness, and exact coverage of `ClosedTri Ω \ OpenTri Δ₁`. -/
theorem outerAnnulusTris_spec {verts : Array Point2D} {botChain hypChain : List ℕ}
    (hv0 : verts[0]! = (-1, -1)) (hv1 : verts[1]! = (3, -1)) (hv2 : verts[2]! = (-1, 3))
    (hv3 : verts[3]! = (0, 0)) (hv4 : verts[4]! = (1, 0)) (hv5 : verts[5]! = (0, 1))
    (hbl : 2 ≤ botChain.length) (hhl : 2 ≤ hypChain.length)
    (hb0 : botChain[0]'(by omega) = 3) (hbl_e : botChain[botChain.length - 1]'(by omega) = 4)
    (hh0 : hypChain[0]'(by omega) = 4) (hhl_e : hypChain[hypChain.length - 1]'(by omega) = 5)
    (hb_y : ∀ j < botChain.length, (verts[botChain[j]!]!).2 = 0)
    (hb_inc : ∀ j, j + 1 < botChain.length →
      (verts[botChain[j]!]!).1 < (verts[botChain[j + 1]!]!).1)
    (hh_sum : ∀ j < hypChain.length,
      (verts[hypChain[j]!]!).1 + (verts[hypChain[j]!]!).2 = 1)
    (hh_dec : ∀ j, j + 1 < hypChain.length →
      (verts[hypChain[j + 1]!]!).1 < (verts[hypChain[j]!]!).1) :
    let O := outerAnnulusTris botChain hypChain
    (∀ t ∈ O, 0 < cross2D verts[t.1]! verts[t.2.1]! verts[t.2.2]!) ∧
    (∀ t ∈ O, ∀ X ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]!,
      X ∉ OpenTri (0, 0) (1, 0) (0, 1)) ∧
    (∀ i₁ i₂ (hi₁ : i₁ < O.length) (hi₂ : i₂ < O.length), i₁ ≠ i₂ →
      OpenTri verts[O[i₁].1]! verts[O[i₁].2.1]! verts[O[i₁].2.2]! ∩
      OpenTri verts[O[i₂].1]! verts[O[i₂].2.1]! verts[O[i₂].2.2]! = ∅) ∧
    (∀ X ∈ ClosedTri (-1, -1) (3, -1) (-1, 3), X ∉ OpenTri (0, 0) (1, 0) (0, 1) →
      ∃ t ∈ O, X ∈ ClosedTri verts[t.1]! verts[t.2.1]! verts[t.2.2]!) := by
  have hb_mono : ∀ i j, i < j → j < botChain.length →
      (verts[botChain[i]!]!).1 < (verts[botChain[j]!]!).1 := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
    have hstep : ∀ d, i + 1 + d < botChain.length →
        (verts[botChain[i]!]!).1 < (verts[botChain[i + 1 + d]!]!).1 := by
      intro d; induction d with
      | zero => intro hd; exact hb_inc i hd
      | succ d ihd =>
        intro hd
        exact lt_trans (ihd (by omega)) (hb_inc (i + 1 + d) (by omega))
    exact hstep d hj
  have hh_mono : ∀ i j, i < j → j < hypChain.length →
      (verts[hypChain[j]!]!).1 < (verts[hypChain[i]!]!).1 := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j by omega)
    have hstep : ∀ d, i + 1 + d < hypChain.length →
        (verts[hypChain[i + 1 + d]!]!).1 < (verts[hypChain[i]!]!).1 := by
      intro d; induction d with
      | zero => intro hd; exact hh_dec i hd
      | succ d ihd =>
        intro hd
        exact lt_trans (hh_dec (i + 1 + d) (by omega)) (ihd (by omega))
    exact hstep d hj
  have hb_bd : ∀ j (hj : j < botChain.length),
      0 ≤ (verts[botChain[j]!]!).1 ∧ (verts[botChain[j]!]!).1 ≤ 1 := by
    intro j hj
    have h0 : (verts[botChain[0]!]!).1 = 0 := by
      rw [getElem!_pos botChain 0 (by omega), hb0, hv3]
    have hl : (verts[botChain[botChain.length - 1]!]!).1 = 1 := by
      rw [getElem!_pos botChain (botChain.length - 1) (by omega), hbl_e, hv4]
    constructor
    · by_cases hj0 : j = 0
      · subst hj0; linarith
      · exact le_of_lt (by rw [← h0]; exact hb_mono 0 j (by omega) hj)
    · by_cases hjl : j = botChain.length - 1
      · subst hjl; linarith
      · exact le_of_lt (by rw [← hl]; exact hb_mono j (botChain.length - 1) (by omega) (by omega))
  have hh_bd : ∀ j (hj : j < hypChain.length),
      0 ≤ (verts[hypChain[j]!]!).1 ∧ (verts[hypChain[j]!]!).1 ≤ 1 := by
    intro j hj
    have h0 : (verts[hypChain[0]!]!).1 = 1 := by
      rw [getElem!_pos hypChain 0 (by omega), hh0, hv4]
    have hl : (verts[hypChain[hypChain.length - 1]!]!).1 = 0 := by
      rw [getElem!_pos hypChain (hypChain.length - 1) (by omega), hhl_e, hv5]
    constructor
    · by_cases hjl : j = hypChain.length - 1
      · subst hjl; linarith
      · exact le_of_lt (by rw [← hl]; exact hh_mono j (hypChain.length - 1) (by omega) (by omega))
    · by_cases hj0 : j = 0
      · subst hj0; linarith
      · exact le_of_lt (by rw [← h0]; exact hh_mono 0 j (by omega) hj)
  refine ⟨?_, ?_,
    outerAnnulusTris_disjoint hv0 hv1 hv2 hv3 hv4 hv5 hb_y hb_inc hb_mono hb_bd
      hh_sum hh_dec hh_mono hh_bd,
    fun _ hΩ hnot ↦ outerAnnulusTris_cover hv0 hv1 hv2 hv3 hv4 hv5 hbl hhl hb0 hbl_e hh0 hhl_e
      hb_y hb_inc hh_sum hh_dec hΩ hnot⟩
  · intro t ht
    simp only [outerAnnulusTris, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((ht | rfl) | ht) | rfl | rfl | rfl)
    · rw [stripTris_mem_iff] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      have hy1 := hb_y j (by omega); have hy2 := hb_y (j + 1) hj
      have hinc := hb_inc j hj
      rw [getElem!_pos botChain j (by omega)] at hy1 hinc
      rw [getElem!_pos botChain (j + 1) hj] at hy2 hinc
      rw [hv0]; simp only [cross2D_eq, hy1, hy2]; linarith
    · rw [hv0, hv1, hv4]; simp only [cross2D_eq]; norm_num
    · rw [stripTris_mem_iff] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      have hs1 := hh_sum j (by omega); have hs2 := hh_sum (j + 1) hj
      have hdec := hh_dec j hj
      rw [getElem!_pos hypChain j (by omega)] at hs1 hdec
      rw [getElem!_pos hypChain (j + 1) hj] at hs2 hdec
      rw [hv1]; simp only [cross2D_eq]
      have hy1 : (verts[hypChain[j]]!).2 = 1 - (verts[hypChain[j]]!).1 := by linarith
      have hy2 : (verts[hypChain[j + 1]]!).2 = 1 - (verts[hypChain[j + 1]]!).1 := by linarith
      rw [hy1, hy2]; linarith
    · rw [hv1, hv2, hv5]; simp only [cross2D_eq]; norm_num
    · rw [hv2, hv0, hv3]; simp only [cross2D_eq]; norm_num
    · rw [hv2, hv3, hv5]; simp only [cross2D_eq]; norm_num
  · intro t ht X hX hopen
    have hx0 : 0 < X.1 := by have := hopen.2.2; simp only [cross2D_eq] at this; linarith
    have hy0 : 0 < X.2 := by have := hopen.1; simp only [cross2D_eq] at this; linarith
    have hxy : X.1 + X.2 < 1 := by have := hopen.2.1; simp only [cross2D_eq] at this; linarith
    simp only [outerAnnulusTris, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((ht | rfl) | ht) | rfl | rfl | rfl)
    · rw [stripTris_mem_iff] at ht; obtain ⟨j, hj, rfl⟩ := ht
      have hy1 := hb_y j (by omega); have hy2 := hb_y (j + 1) hj; have hinc := hb_inc j hj
      rw [getElem!_pos botChain j (by omega)] at hy1 hinc
      rw [getElem!_pos botChain (j + 1) hj] at hy2 hinc
      have h2 := hX.2.1; simp only [cross2D_eq, hy1, hy2] at h2; nlinarith
    · rw [hv0, hv1, hv4] at hX
      have h1 := hX.2.2; have h2 := hX.2.1; simp only [cross2D_eq] at h1 h2; linarith
    · rw [stripTris_mem_iff] at ht; obtain ⟨j, hj, rfl⟩ := ht
      have hs1 := hh_sum j (by omega); have hs2 := hh_sum (j + 1) hj; have hdec := hh_dec j hj
      rw [getElem!_pos hypChain j (by omega)] at hs1 hdec
      rw [getElem!_pos hypChain (j + 1) hj] at hs2 hdec
      have h2 := hX.2.1; simp only [cross2D_eq] at h2
      have hy1 : (verts[hypChain[j]]!).2 = 1 - (verts[hypChain[j]]!).1 := by linarith
      have hy2 : (verts[hypChain[j + 1]]!).2 = 1 - (verts[hypChain[j + 1]]!).1 := by linarith
      rw [hy1, hy2] at h2; nlinarith
    · rw [hv1, hv2, hv5] at hX
      have h1 := hX.2.1; have h2 := hX.2.2; simp only [cross2D_eq] at h1 h2; linarith
    · rw [hv2, hv0, hv3] at hX
      have h1 := hX.2.1; have h2 := hX.2.2; simp only [cross2D_eq] at h1 h2; linarith
    · rw [hv2, hv3, hv5] at hX
      have h1 := hX.2.1; simp only [cross2D_eq] at h1; linarith

end

end Papers.arxiv_2007_08123
