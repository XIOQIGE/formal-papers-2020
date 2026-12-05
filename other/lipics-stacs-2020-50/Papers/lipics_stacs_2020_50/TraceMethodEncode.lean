module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodSetup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linkage Step Classification, Canonicalization, and Gelfand Base-Walk Bounds

Section F.4 foundations from Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes, *The SDP Value
for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020, 50:1–50:17,
DOI: `10.4230/LIPIcs.STACS.2020.50`):

## Main definitions

- `Linkage.walkVert`, `Linkage.walkEdge`, `Linkage.visitedVertsBefore`,
  `Linkage.visitedEdgesBefore`: flattened `4k(ℓ + 1)`-step bipartite walk of a linkage.
- `StepKind` (`fresh`, `boundary`, `stale`) and `Linkage.stepKind` (Definition 80), together with
  `Linkage.freshCount` and `Linkage.boundaryCount`.
- `Linkage.canonicalize` and `Linkage.IsCanonical` (Definitions 84–85).
- `deltaCount` (`δ_s = ∑ d₁ d₂, (|B₁|^s) d₁ d₂`) and `IsBaseNBWalk` (valid alternating
  nonbacktracking base walks).

## Main results

- `Linkage.card_fresh_eq`, `Linkage.card_fresh_add_boundary_eq`, `Linkage.card_boundary_eq`
  (**Fact 81**): `f = |V(C)| - 1`, `f + b = |E(C)|`, and `b = |E(C)| - |V(C)| + 1`.
- `Linkage.fresh_not_followed_by_stale`: within a segment, a `fresh` step cannot be immediately
  followed by a `stale` step.
- `Linkage.canonicalize_preserves_props` and `card_fiber_canonicalize_le` (**Proposition 86**):
  canonicalization preserves all linkage invariants and has fiber size `≤ n ^ (f + 1)`.
- `exists_const_deltaCount_le`, `one_le_matrixSpectralRadius_of_absBase_pow_ne_zero`, and
  `card_baseNBWalk_le`: Gelfand spectral-radius growth bound for fresh base-walk continuations.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open Matrix SimpleGraph

/-! ### Base and copy coordinates on bipartite constraint vertices -/

/-- Base coordinate `Fin r ⊕ Fin c` of a lifted vertex `ConstraintVertex r c n`. -/
def baseCoord {r c n : ℕ} : ConstraintVertex r c n → Fin r ⊕ Fin c
  | Sum.inl (i, _) => Sum.inl i
  | Sum.inr (j, _) => Sum.inr j

/-- Copy coordinate `Fin n` of a lifted vertex `ConstraintVertex r c n`. -/
def copyCoord {r c n : ℕ} : ConstraintVertex r c n → Fin n
  | Sum.inl (_, a) => a
  | Sum.inr (_, b) => b

/-- Reconstruct a lifted vertex from its base and copy coordinates. -/
def mkConstraintVertex {r c n : ℕ} : Fin r ⊕ Fin c → Fin n → ConstraintVertex r c n
  | Sum.inl i, a => Sum.inl (i, a)
  | Sum.inr j, b => Sum.inr (j, b)

theorem baseCoord_mk {r c n : ℕ} (b : Fin r ⊕ Fin c) (a : Fin n) :
    baseCoord (mkConstraintVertex b a) = b := by
  cases b <;> rfl

theorem copyCoord_mk {r c n : ℕ} (b : Fin r ⊕ Fin c) (a : Fin n) :
    copyCoord (mkConstraintVertex b a) = a := by
  cases b <;> rfl

theorem mkConstraintVertex_base_copy {r c n : ℕ} (v : ConstraintVertex r c n) :
    mkConstraintVertex (baseCoord v) (copyCoord v) = v := by
  rcases v with ⟨i, a⟩ | ⟨j, b⟩ <;> rfl

theorem baseCoord_inl {r c n : ℕ} (v : Fin r × Fin n) :
    baseCoord (r := r) (c := c) (n := n) (Sum.inl v) = Sum.inl v.1 := by rfl

theorem baseCoord_inr {r c n : ℕ} (v : Fin c × Fin n) :
    baseCoord (r := r) (c := c) (n := n) (Sum.inr v) = Sum.inr v.1 := by rfl

theorem copyCoord_inl {r c n : ℕ} (v : Fin r × Fin n) :
    copyCoord (r := r) (c := c) (n := n) (Sum.inl v) = v.2 := by rfl

theorem copyCoord_inr {r c n : ℕ} (v : Fin c × Fin n) :
    copyCoord (r := r) (c := c) (n := n) (Sum.inr v) = v.2 := by rfl

theorem constraintVertex_ext {r c n : ℕ} {u v : ConstraintVertex r c n}
    (hb : baseCoord u = baseCoord v) (hc : copyCoord u = copyCoord v) : u = v := by
  rw [← mkConstraintVertex_base_copy u, ← mkConstraintVertex_base_copy v, hb, hc]

/-! ### Flattened bipartite walk of a linkage, Definition 80, and Fact 81 -/

/-- Flattened vertex sequence `v_0, v_1, ..., v_{4k(ℓ+1)}` of a linkage `C` (`k ≥ 1`), traversing
segment `s` in `2(ℓ +
  1)` alternating variable–constraint steps and closing back to `varVert 0 0`. -/
def Linkage.walkVert {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1) + 1)) : ConstraintVertex r c n :=
  if hm : m.1 < 4 * k * (ℓ + 1) then
    let segLen := 2 * (ℓ + 1)
    let s : Fin (2 * k) := ⟨m.1 / segLen, by
      have hmul : m.1 < segLen * (2 * k) := by dsimp [segLen]; linarith
      exact Nat.div_lt_of_lt_mul hmul⟩
    let u := m.1 % segLen
    have hu : u < 2 * (ℓ + 1) := Nat.mod_lt m.1 (by omega)
    if u % 2 = 0 then
      Sum.inl (C.varVert s ⟨u / 2, by omega⟩)
    else
      Sum.inr (C.conVert s ⟨u / 2, by omega⟩)
  else
    Sum.inl (C.varVert ⟨0, by omega⟩ 0)

/-- Undirected bipartite edge traversed by step `m : Fin (4 * k * (ℓ + 1))` of `C`. -/
def Linkage.walkEdge {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (m : Fin (4 * k * (ℓ + 1))) : BipartiteEdge r c n :=
  let segLen := 2 * (ℓ + 1)
  let s : Fin (2 * k) := ⟨m.1 / segLen, by
    have hmul : m.1 < segLen * (2 * k) := by have := m.isLt; dsimp [segLen]; linarith
    exact Nat.div_lt_of_lt_mul hmul⟩
  let u := m.1 % segLen
  have hu : u < 2 * (ℓ + 1) := Nat.mod_lt m.1 (by omega)
  let t : Fin (ℓ + 1) := ⟨u / 2, by omega⟩
  if u % 2 = 0 then
    (C.varVert s t.castSucc, C.conVert s t)
  else
    (C.varVert s t.succ, C.conVert s t)

/-- Evaluation of `C.walkVert` at an explicit `(segment s, offset u ≤ 2(ℓ + 1))` position. -/
theorem Linkage.walkVert_seg {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (s : Fin (2 * k)) (u : ℕ) (hu : u ≤ 2 * (ℓ + 1)) :
    C.walkVert hk ⟨s.1 * (2 * (ℓ + 1)) + u, by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt
        nlinarith⟩ =
      if h : u % 2 = 0 then Sum.inl (C.varVert s ⟨u / 2, by omega⟩)
      else Sum.inr (C.conVert s ⟨u / 2, by omega⟩) := by
  have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
  by_cases hult : u < 2 * (ℓ + 1)
  · have hlt : s.1 * (2 * (ℓ + 1)) + u < 4 * k * (ℓ + 1) := by
      have hs : s.1 + 1 ≤ 2 * k := s.isLt
      nlinarith
    unfold Linkage.walkVert
    simp only [hlt, ↓reduceDIte]
    have hdiv : (s.1 * (2 * (ℓ + 1)) + u) / (2 * (ℓ + 1)) = s.1 := by
      rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_div hseg_pos, Nat.div_eq_of_lt hult, add_zero]
    have hmod : (s.1 * (2 * (ℓ + 1)) + u) % (2 * (ℓ + 1)) = u := by
      rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hult]
    have hs_eq : (⟨(s.1 * (2 * (ℓ + 1)) + u) / (2 * (ℓ + 1)), by
        have hmul : s.1 * (2 * (ℓ + 1)) + u < 2 * (ℓ + 1) * (2 * k) := by linarith
        exact Nat.div_lt_of_lt_mul hmul⟩ : Fin (2 * k)) = s := Fin.ext hdiv
    simp only [hmod]
    split_ifs <;> simp [hs_eq]
  · have hueq : u = 2 * (ℓ + 1) := by omega
    subst hueq
    have hev : (2 * (ℓ + 1)) % 2 = 0 := by omega
    have hhalf : (2 * (ℓ + 1)) / 2 = ℓ + 1 := by omega
    simp only [hev, ↓reduceDIte]
    have hk2 : 0 < 2 * k := by omega
    have hsp := C.spur_var0 s hk2
    have hv_end : C.varVert s ⟨(2 * (ℓ + 1)) / 2, by omega⟩ =
        C.varVert s ⟨ℓ + 1, by omega⟩ := by congr 1; exact Fin.ext hhalf
    rw [hv_end, ← hsp]
    by_cases hs_last : s.1 + 1 < 2 * k
    · have hlt : s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1) < 4 * k * (ℓ + 1) := by nlinarith
      unfold Linkage.walkVert
      simp only [hlt, ↓reduceDIte]
      have heq_mul : s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1) = (2 * (ℓ + 1)) * (s.1 + 1) := by ring
      have hdiv : (s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1)) / (2 * (ℓ + 1)) = s.1 + 1 := by
        rw [heq_mul, Nat.mul_div_right _ hseg_pos]
      have hmod : (s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1)) % (2 * (ℓ + 1)) = 0 := by
        rw [heq_mul, Nat.mul_mod_right]
      have hs_mod : (s.1 + 1) % (2 * k) = s.1 + 1 := Nat.mod_eq_of_lt hs_last
      simp only [hmod, Nat.zero_mod, ↓reduceIte]
      congr 2
      exact Fin.ext (by dsimp; omega)
    · have hse : s.1 + 1 = 2 * k := by have := s.isLt; omega
      have hnot : ¬ (s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1) < 4 * k * (ℓ + 1)) := by
        have : s.1 * (2 * (ℓ + 1)) + 2 * (ℓ + 1) = 4 * k * (ℓ + 1) := by nlinarith
        omega
      unfold Linkage.walkVert
      simp only [hnot, ↓reduceDIte]
      have hs_mod : (s.1 + 1) % (2 * k) = 0 := by rw [hse, Nat.mod_self]
      congr 2
      exact Fin.ext (by dsimp; omega)

/-- The two endpoints of `C.walkEdge m` are `{C.walkVert m.castSucc, C.walkVert m.succ}`. -/
theorem Linkage.walkVert_step_endpoints {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    let e := C.walkEdge m
    (C.walkVert hk m.castSucc = Sum.inl e.1 ∧ C.walkVert hk m.succ = Sum.inr e.2) ∨
    (C.walkVert hk m.castSucc = Sum.inr e.2 ∧ C.walkVert hk m.succ = Sum.inl e.1) := by
  have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
  let s : Fin (2 * k) := ⟨m.1 / (2 * (ℓ + 1)), by
    have hmul : m.1 < 2 * (ℓ + 1) * (2 * k) := by have := m.isLt; linarith
    exact Nat.div_lt_of_lt_mul hmul⟩
  let u := m.1 % (2 * (ℓ + 1))
  have hu : u < 2 * (ℓ + 1) := Nat.mod_lt m.1 hseg_pos
  have hm_eq : s.1 * (2 * (ℓ + 1)) + u = m.1 := by
    have := Nat.div_add_mod m.1 (2 * (ℓ + 1))
    dsimp [s, u]; linarith
  have hm0 : m.castSucc = ⟨s.1 * (2 * (ℓ + 1)) + u, by
      have hs : s.1 + 1 ≤ 2 * k := s.isLt; nlinarith⟩ := Fin.ext (by dsimp; exact hm_eq.symm)
  have hm1 : m.succ = ⟨s.1 * (2 * (ℓ + 1)) + (u + 1), by
      have hs : s.1 + 1 ≤ 2 * k := s.isLt; nlinarith⟩ := Fin.ext (by dsimp; omega)
  rw [hm0, hm1, C.walkVert_seg hk s u hu.le, C.walkVert_seg hk s (u + 1) hu]
  dsimp only [Linkage.walkEdge]
  by_cases hev : u % 2 = 0
  · have hodd : (u + 1) % 2 ≠ 0 := by omega
    have hdiv : (u + 1) / 2 = u / 2 := by omega
    left
    simp only [show m.1 % (2 * (ℓ + 1)) = u from rfl, hev, hodd, ↓reduceIte, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · congr 2
    · congr 2; exact Fin.ext (by dsimp; exact hdiv)
  · have hev1 : (u + 1) % 2 = 0 := by omega
    have hdiv : (u + 1) / 2 = u / 2 + 1 := by omega
    right
    simp only [show m.1 % (2 * (ℓ + 1)) = u from rfl, hev, hev1, ↓reduceIte, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · congr 2
    · congr 2; exact Fin.ext (by dsimp; exact hdiv)

theorem Linkage.walkEdge_mem_edgeSet {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (m : Fin (4 * k * (ℓ + 1))) :
    C.walkEdge m ∈ C.edgeSet := by
  unfold Linkage.walkEdge
  dsimp only
  rw [C.mem_edgeSet_iff]
  split_ifs
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩

theorem Linkage.mem_edgeSet_iff_exists_walkEdge {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (C : Linkage A n k ℓ) (e : BipartiteEdge r c n) :
    e ∈ C.edgeSet ↔ ∃ m : Fin (4 * k * (ℓ + 1)), C.walkEdge m = e := by
  constructor
  · intro he
    obtain ⟨s, t, rfl | rfl⟩ := (C.mem_edgeSet_iff e).mp he
    · let m : Fin (4 * k * (ℓ + 1)) := ⟨s.1 * (2 * (ℓ + 1)) + 2 * t.1, by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩
      refine ⟨m, ?_⟩
      unfold Linkage.walkEdge
      have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
      have h2t : 2 * t.1 < 2 * (ℓ + 1) := by have := t.isLt; omega
      have hdiv : m.1 / (2 * (ℓ + 1)) = s.1 := by
        dsimp [m]; rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_div hseg_pos,
          Nat.div_eq_of_lt h2t, add_zero]
      have hmod : m.1 % (2 * (ℓ + 1)) = 2 * t.1 := by
        dsimp [m]; rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt h2t]
      simp only [hmod, Nat.mul_mod_right, ↓reduceIte]
      have hs_eq : (⟨m.1 / (2 * (ℓ + 1)), by
          have hmul : m.1 < 2 * (ℓ + 1) * (2 * k) := by have := m.isLt; linarith
          exact Nat.div_lt_of_lt_mul hmul⟩ : Fin (2 * k)) = s := Fin.ext hdiv
      have ht_eq : (⟨2 * t.1 / 2, by omega⟩ : Fin (ℓ + 1)) = t := Fin.ext (by dsimp; omega)
      simp [hs_eq]
    · let m : Fin (4 * k * (ℓ + 1)) := ⟨s.1 * (2 * (ℓ + 1)) + (2 * t.1 + 1), by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩
      refine ⟨m, ?_⟩
      unfold Linkage.walkEdge
      have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
      have h2t : 2 * t.1 + 1 < 2 * (ℓ + 1) := by have := t.isLt; omega
      have hdiv : m.1 / (2 * (ℓ + 1)) = s.1 := by
        dsimp [m]; rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_div hseg_pos,
          Nat.div_eq_of_lt h2t, add_zero]
      have hmod : m.1 % (2 * (ℓ + 1)) = 2 * t.1 + 1 := by
        dsimp [m]; rw [mul_comm s.1 (2 * (ℓ + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt h2t]
      have hodd : (2 * t.1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, hodd, ↓reduceIte]
      have hs_eq : (⟨m.1 / (2 * (ℓ + 1)), by
          have hmul : m.1 < 2 * (ℓ + 1) * (2 * k) := by have := m.isLt; linarith
          exact Nat.div_lt_of_lt_mul hmul⟩ : Fin (2 * k)) = s := Fin.ext hdiv
      have ht_eq : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin (ℓ + 1)) = t := Fin.ext (by dsimp; omega)
      simp [hs_eq, ht_eq]
  · rintro ⟨m, rfl⟩
    exact C.walkEdge_mem_edgeSet m

theorem Linkage.walkVert_mem_vertSet {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1) + 1)) :
    C.walkVert hk m ∈ C.vertSet := by
  have hu : m.1 % (2 * (ℓ + 1)) < 2 * (ℓ + 1) := Nat.mod_lt m.1 (by omega : 0 < 2 * (ℓ + 1))
  unfold Linkage.walkVert
  dsimp only
  rw [C.mem_vertSet_iff]
  split_ifs with hm hev
  · exact ⟨_, ⟨(m.1 % (2 * (ℓ + 1))) / 2, by omega⟩, Or.inl rfl⟩
  · exact ⟨_, ⟨(m.1 % (2 * (ℓ + 1))) / 2, by omega⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨0, by omega⟩, 0, Or.inl rfl⟩

theorem Linkage.mem_vertSet_iff_exists_walkVert {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (C : Linkage A n k ℓ) (hk : 1 ≤ k)
    (v : ConstraintVertex r c n) :
    v ∈ C.vertSet ↔ ∃ m : Fin (4 * k * (ℓ + 1) + 1), C.walkVert hk m = v := by
  constructor
  · intro hv
    obtain ⟨s, t, rfl | rfl | rfl⟩ := (C.mem_vertSet_iff v).mp hv
    · refine ⟨⟨s.1 * (2 * (ℓ + 1)) + 2 * t.1, by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩, ?_⟩
      rw [C.walkVert_seg hk s (2 * t.1) (by have := t.isLt; omega)]
      simp only [Nat.mul_mod_right, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · refine ⟨⟨s.1 * (2 * (ℓ + 1)) + (2 * t.1 + 1), by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩, ?_⟩
      rw [C.walkVert_seg hk s (2 * t.1 + 1) (by have := t.isLt; omega)]
      have hodd : (2 * t.1 + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    · refine ⟨⟨s.1 * (2 * (ℓ + 1)) + 2 * (t.1 + 1), by
        have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩, ?_⟩
      rw [C.walkVert_seg hk s (2 * (t.1 + 1)) (by have := t.isLt; omega)]
      simp only [Nat.mul_mod_right, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
  · rintro ⟨m, rfl⟩
    exact C.walkVert_mem_vertSet hk m

/-- `C.walkVert` determines `C` uniquely. -/
theorem Linkage.ext_of_walkVert_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hk : 1 ≤ k) {C₁ C₂ : Linkage A n k ℓ}
    (h : C₁.walkVert hk = C₂.walkVert hk) : C₁ = C₂ := by
  apply Linkage.ext
  · funext s t
    have hw := congr_fun h ⟨s.1 * (2 * (ℓ + 1)) + 2 * t.1, by
      have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 2 := t.isLt; nlinarith⟩
    rw [C₁.walkVert_seg hk s (2 * t.1) (by have := t.isLt; omega),
      C₂.walkVert_seg hk s (2 * t.1) (by have := t.isLt; omega)] at hw
    simp only [Nat.mul_mod_right, ↓reduceDIte] at hw
    have ht_eq : (⟨2 * t.1 / 2, by have := t.isLt; omega⟩ : Fin (ℓ + 2)) = t :=
      Fin.ext (by dsimp; omega)
    rw [ht_eq] at hw
    exact Sum.inl.inj hw
  · funext s t
    have hw := congr_fun h ⟨s.1 * (2 * (ℓ + 1)) + (2 * t.1 + 1), by
      have hs : s.1 + 1 ≤ 2 * k := s.isLt; have ht : t.1 < ℓ + 1 := t.isLt; nlinarith⟩
    rw [C₁.walkVert_seg hk s (2 * t.1 + 1) (by have := t.isLt; omega),
      C₂.walkVert_seg hk s (2 * t.1 + 1) (by have := t.isLt; omega)] at hw
    have hodd : (2 * t.1 + 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceDIte] at hw
    have ht_eq : (⟨(2 * t.1 + 1) / 2, by have := t.isLt; omega⟩ : Fin (ℓ + 1)) = t :=
      Fin.ext (by dsimp; omega)
    rw [ht_eq] at hw
    exact Sum.inr.inj hw

/-- Within a single segment `s`, `C.walkVert` is nonbacktracking
(`walkVert(u) ≠ walkVert(u + 2)`). -/
theorem Linkage.walkVert_seg_nb {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hdiag : ∀ j i, A j i i = 0) (hk : 1 ≤ k) (C : Linkage A n k ℓ)
    (s : Fin (2 * k)) (u : ℕ) (hu : u + 2 ≤ 2 * (ℓ + 1)) :
    C.walkVert hk ⟨s.1 * (2 * (ℓ + 1)) + u, by have hs := s.isLt; nlinarith⟩ ≠
    C.walkVert hk ⟨s.1 * (2 * (ℓ + 1)) + (u + 2), by have hs := s.isLt; nlinarith⟩ := by
  rw [C.walkVert_seg hk s u (by omega), C.walkVert_seg hk s (u + 2) hu]
  by_cases hev : u % 2 = 0
  · have hev2 : (u + 2) % 2 = 0 := by omega
    simp only [hev, hev2, ↓reduceDIte]
    intro heq
    have h1 := congr_arg Prod.fst (Sum.inl.inj heq)
    have hnz := C.atom_adj s ⟨u / 2, by omega⟩
    have hcast : (⟨u / 2, by omega⟩ : Fin (ℓ + 1)).castSucc = ⟨u / 2, by omega⟩ := rfl
    have hsucc : (⟨u / 2, by omega⟩ : Fin (ℓ + 1)).succ = ⟨(u + 2) / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hcast, hsucc, h1, hdiag] at hnz
    exact hnz rfl
  · have hodd2 : (u + 2) % 2 ≠ 0 := by omega
    simp only [hev, hodd2, ↓reduceDIte]
    intro heq
    have h1 := congr_arg Prod.fst (Sum.inr.inj heq)
    have hnb := C.nb_var s ⟨u / 2, by omega⟩
    have hcast : (⟨u / 2, by omega⟩ : Fin ℓ).castSucc = ⟨u / 2, by omega⟩ := rfl
    have hsucc : (⟨u / 2, by omega⟩ : Fin ℓ).succ = ⟨(u + 2) / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hcast, hsucc] at hnb
    exact hnb h1

/-- Vertices visited by `C.walkVert` at steps `0, 1, ..., m`. -/
def Linkage.visitedVertsBefore {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : ℕ) : Finset (ConstraintVertex r c n) :=
  (Finset.univ.filter fun j : Fin (4 * k * (ℓ + 1) + 1) ↦ j.1 ≤ m).image (C.walkVert hk)

/-- Edges traversed by `C.walkEdge` at steps `0, 1, ..., m - 1`. -/
def Linkage.visitedEdgesBefore {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (m : ℕ) : Finset (BipartiteEdge r c n) :=
  (Finset.univ.filter fun j : Fin (4 * k * (ℓ + 1)) ↦ j.1 < m).image C.walkEdge

theorem Linkage.mem_visitedVertsBefore_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : ℕ) (v : ConstraintVertex r c n) :
    v ∈ C.visitedVertsBefore hk m ↔
      ∃ j : Fin (4 * k * (ℓ + 1) + 1), j.1 ≤ m ∧ C.walkVert hk j = v := by
  unfold Linkage.visitedVertsBefore
  simp [Finset.mem_image]

theorem Linkage.mem_visitedEdgesBefore_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (m : ℕ) (e : BipartiteEdge r c n) :
    e ∈ C.visitedEdgesBefore m ↔
      ∃ j : Fin (4 * k * (ℓ + 1)), j.1 < m ∧ C.walkEdge j = e := by
  unfold Linkage.visitedEdgesBefore
  simp [Finset.mem_image]

theorem Linkage.visitedVertsBefore_step {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    C.visitedVertsBefore hk (m.1 + 1) =
      insert (C.walkVert hk m.succ) (C.visitedVertsBefore hk m.1) := by
  ext v
  simp only [C.mem_visitedVertsBefore_iff, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hmj : j.1 = m.1 + 1
    · left; congr 1; exact Fin.ext hmj
    · right; exact ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨m.succ, le_rfl, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem Linkage.visitedEdgesBefore_step {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (m : Fin (4 * k * (ℓ + 1))) :
    C.visitedEdgesBefore (m.1 + 1) =
      insert (C.walkEdge m) (C.visitedEdgesBefore m.1) := by
  ext e
  simp only [C.mem_visitedEdgesBefore_iff, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hmj : j.1 = m.1
    · left; congr 1; exact Fin.ext hmj
    · right; exact ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨m, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩

/-- Any edge in `visitedEdgesBefore m` has both endpoints in `visitedVertsBefore m`. -/
theorem Linkage.endpoints_mem_visitedVertsBefore {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (C : Linkage A n k ℓ) (hk : 1 ≤ k)
    {m : ℕ} {e : BipartiteEdge r c n} (he : e ∈ C.visitedEdgesBefore m) :
    Sum.inl e.1 ∈ C.visitedVertsBefore hk m ∧ Sum.inr e.2 ∈ C.visitedVertsBefore hk m := by
  obtain ⟨j, hj, rfl⟩ := (C.mem_visitedEdgesBefore_iff m e).mp he
  rcases C.walkVert_step_endpoints hk j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(C.mem_visitedVertsBefore_iff hk m _).mpr ⟨j.castSucc, by dsimp; omega, h1⟩,
      (C.mem_visitedVertsBefore_iff hk m _).mpr ⟨j.succ, by dsimp; omega, h2⟩⟩
  · exact ⟨(C.mem_visitedVertsBefore_iff hk m _).mpr ⟨j.succ, by dsimp; omega, h2⟩,
      (C.mem_visitedVertsBefore_iff hk m _).mpr ⟨j.castSucc, by dsimp; omega, h1⟩⟩

/-- Step classification along a linkage walk (Definition 80): `fresh` (visits a brand-new vertex),
`boundary` (traverses a brand-new edge to an already-visited vertex), or `stale` (re-traverses an
already-visited edge). -/
inductive StepKind : Type
  | fresh
  | boundary
  | stale
  deriving DecidableEq

instance : Fintype StepKind :=
  ⟨{.fresh, .boundary, .stale}, fun x ↦ by cases x <;> simp⟩

/-- Step classification `StepKind` of step `m : Fin (4 * k * (ℓ + 1))` of linkage `C`. -/
def Linkage.stepKind {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) : StepKind :=
  if C.walkVert hk m.succ ∉ C.visitedVertsBefore hk m.1 then .fresh
  else if C.walkEdge m ∉ C.visitedEdgesBefore m.1 then .boundary
  else .stale

theorem Linkage.stepKind_eq_fresh_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    C.stepKind hk m = .fresh ↔ C.walkVert hk m.succ ∉ C.visitedVertsBefore hk m.1 := by
  unfold Linkage.stepKind
  split_ifs <;> simp_all

theorem Linkage.stepKind_eq_boundary_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    C.stepKind hk m = .boundary ↔
      C.walkVert hk m.succ ∈ C.visitedVertsBefore hk m.1 ∧
      C.walkEdge m ∉ C.visitedEdgesBefore m.1 := by
  unfold Linkage.stepKind
  split_ifs <;> simp_all

theorem Linkage.stepKind_eq_stale_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (m : Fin (4 * k * (ℓ + 1))) :
    C.stepKind hk m = .stale ↔ C.walkEdge m ∈ C.visitedEdgesBefore m.1 := by
  unfold Linkage.stepKind
  by_cases h1 : C.walkVert hk m.succ ∈ C.visitedVertsBefore hk m.1
  · by_cases h2 : C.walkEdge m ∈ C.visitedEdgesBefore m.1
    · simp [h1, h2]
    · simp [h1, h2]
  · simp only [h1, not_false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    intro he
    apply h1
    have hend := C.endpoints_mem_visitedVertsBefore hk he
    rcases C.walkVert_step_endpoints hk m with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
    · exact hend.2
    · exact hend.1

/-- Total number of `fresh` steps in `C`. -/
def Linkage.freshCount {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) : ℕ :=
  (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .fresh).card

theorem Linkage.freshCount_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.freshCount hk =
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .fresh).card := by rfl

/-- Total number of `boundary` steps in `C`. -/
def Linkage.boundaryCount {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) : ℕ :=
  (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .boundary).card

theorem Linkage.boundaryCount_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.boundaryCount hk =
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .boundary).card := by
  rfl

/-- **Fact 81(a)**: The number of `fresh` steps equals `|V(C)| - 1`. -/
theorem Linkage.card_fresh_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.freshCount hk = C.vertSet.card - 1 := by
  have hind : ∀ j : ℕ, j ≤ 4 * k * (ℓ + 1) →
      (C.visitedVertsBefore hk j).card =
        1 + (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦
          m.1 < j ∧ C.stepKind hk m = .fresh).card := by
    intro j hj
    induction j with
    | zero =>
        have h0 : C.visitedVertsBefore hk 0 = {C.walkVert hk 0} := by
          ext v; simp only [C.mem_visitedVertsBefore_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi, rfl⟩; congr 1; exact Fin.ext (by rw [Fin.val_zero]; omega)
          · rintro rfl; exact ⟨0, le_rfl, rfl⟩
        simp [h0]
    | succ j ih =>
        let m : Fin (4 * k * (ℓ + 1)) := ⟨j, by omega⟩
        have hstep := C.visitedVertsBefore_step hk m
        have ih' := ih (by omega)
        have hfilt : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
              i.1 < j + 1 ∧ C.stepKind hk i = .fresh).card =
            (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
              i.1 < j ∧ C.stepKind hk i = .fresh).card +
            if C.stepKind hk m = .fresh then 1 else 0 := by
          by_cases hf : C.stepKind hk m = .fresh
          · have heq : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j + 1 ∧ C.stepKind hk i = .fresh) =
              insert m (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j ∧ C.stepKind hk i = .fresh) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hfi⟩
                by_cases hij : i.1 = j
                · exact Or.inl (Fin.ext hij)
                · exact Or.inr ⟨by omega, hfi⟩
              · rintro (rfl | ⟨hlt, hfi⟩)
                · exact ⟨by dsimp [m]; omega, hf⟩
                · exact ⟨by omega, hfi⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [m]),
              ite_eq_left_iff.mpr fun h ↦ absurd hf h]
          · have heq : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j + 1 ∧ C.stepKind hk i = .fresh) =
              Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j ∧ C.stepKind hk i = .fresh := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hfi⟩
                have hne : i.1 ≠ j := fun h ↦ hf (by rwa [show m = i from Fin.ext h.symm])
                exact ⟨by omega, hfi⟩
              · rintro ⟨hlt, hfi⟩; exact ⟨by omega, hfi⟩
            rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hf, add_zero]
        dsimp only [m] at hstep hfilt ⊢
        rw [hstep, hfilt]
        by_cases hmem : C.walkVert hk m.succ ∈ C.visitedVertsBefore hk j
        · have hnf : C.stepKind hk m ≠ .fresh := by
            rw [ne_eq, C.stepKind_eq_fresh_iff]; exact not_not.mpr hmem
          rw [Finset.insert_eq_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hnf, add_zero]
          exact ih'
        · have hf : C.stepKind hk m = .fresh := (C.stepKind_eq_fresh_iff hk m).mpr hmem
          rw [Finset.card_insert_of_notMem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hf h]
          omega
  have hfull : C.visitedVertsBefore hk (4 * k * (ℓ + 1)) = C.vertSet := by
    ext v
    rw [C.mem_visitedVertsBefore_iff, C.mem_vertSet_iff_exists_walkVert hk]
    exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j, by omega, h⟩⟩
  have hN := hind (4 * k * (ℓ + 1)) le_rfl
  rw [hfull] at hN
  have hfiltN : (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦
      m.1 < 4 * k * (ℓ + 1) ∧ C.stepKind hk m = .fresh) =
    Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .fresh := by
    ext m; simp
  rw [hfiltN] at hN
  unfold Linkage.freshCount
  omega

/-- **Fact 81(b)**: `freshCount + boundaryCount = |E(C)|`. -/
theorem Linkage.card_fresh_add_boundary_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.freshCount hk + C.boundaryCount hk = C.edgeSet.card := by
  have hind : ∀ j : ℕ, j ≤ 4 * k * (ℓ + 1) →
      (C.visitedEdgesBefore j).card =
        (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦
          m.1 < j ∧ C.stepKind hk m ≠ .stale).card := by
    intro j hj
    induction j with
    | zero =>
        have h0 : C.visitedEdgesBefore 0 = ∅ := by ext e; simp [C.mem_visitedEdgesBefore_iff]
        simp [h0]
    | succ j ih =>
        let m : Fin (4 * k * (ℓ + 1)) := ⟨j, by omega⟩
        have hstep := C.visitedEdgesBefore_step m
        have ih' := ih (by omega)
        have hfilt : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
              i.1 < j + 1 ∧ C.stepKind hk i ≠ .stale).card =
            (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
              i.1 < j ∧ C.stepKind hk i ≠ .stale).card +
            if C.stepKind hk m ≠ .stale then 1 else 0 := by
          by_cases hf : C.stepKind hk m ≠ .stale
          · have heq : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j + 1 ∧ C.stepKind hk i ≠ .stale) =
              insert m (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j ∧ C.stepKind hk i ≠ .stale) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨hlt, hfi⟩
                by_cases hij : i.1 = j
                · exact Or.inl (Fin.ext hij)
                · exact Or.inr ⟨by omega, hfi⟩
              · rintro (rfl | ⟨hlt, hfi⟩)
                · exact ⟨by dsimp [m]; omega, hf⟩
                · exact ⟨by omega, hfi⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [m]),
              ite_eq_left_iff.mpr fun h ↦ absurd hf h]
          · have heq : (Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j + 1 ∧ C.stepKind hk i ≠ .stale) =
              Finset.univ.filter fun i : Fin (4 * k * (ℓ + 1)) ↦
                i.1 < j ∧ C.stepKind hk i ≠ .stale := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hfi⟩
                have hne : i.1 ≠ j := fun h ↦ hf (by rwa [show m = i from Fin.ext h.symm])
                exact ⟨by omega, hfi⟩
              · rintro ⟨hlt, hfi⟩; exact ⟨by omega, hfi⟩
            rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hf, add_zero]
        dsimp only [m] at hstep hfilt ⊢
        rw [hstep, hfilt]
        by_cases hmem : C.walkEdge m ∈ C.visitedEdgesBefore j
        · have hst : C.stepKind hk m = .stale := (C.stepKind_eq_stale_iff hk m).mpr hmem
          rw [Finset.insert_eq_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd hst h, add_zero]
          exact ih'
        · have hnst : C.stepKind hk m ≠ .stale := by
            rw [ne_eq, C.stepKind_eq_stale_iff]; exact hmem
          rw [Finset.card_insert_of_notMem hmem, ite_eq_left_iff.mpr fun h ↦ absurd hnst h]
          omega
  have hfull : C.visitedEdgesBefore (4 * k * (ℓ + 1)) = C.edgeSet := by
    ext e
    rw [C.mem_visitedEdgesBefore_iff, C.mem_edgeSet_iff_exists_walkEdge]
    exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j, j.isLt, h⟩⟩
  have hN := hind (4 * k * (ℓ + 1)) le_rfl
  rw [hfull] at hN
  have hdisj : Disjoint
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .fresh)
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .boundary) := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; rw [h1] at h2; cases h2
  have hunion :
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .fresh) ∪
      (Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦ C.stepKind hk m = .boundary) =
      Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1)) ↦
        m.1 < 4 * k * (ℓ + 1) ∧ C.stepKind hk m ≠ .stale := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, m.isLt]
    cases C.stepKind hk m <;> simp
  unfold Linkage.freshCount Linkage.boundaryCount
  rw [← Finset.card_union_of_disjoint hdisj, hunion, ← hN]

/-- **Fact 81(c)**: `boundaryCount = |E(C)| - (|V(C)| - 1)`. -/
theorem Linkage.card_boundary_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.boundaryCount hk = C.edgeSet.card - (C.vertSet.card - 1) := by
  have h1 := C.card_fresh_eq hk
  have h2 := C.card_fresh_add_boundary_eq hk
  omega

/-- Within a single segment, a `fresh` step cannot be immediately followed by a `stale` step. -/
theorem Linkage.fresh_not_followed_by_stale {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hdiag : ∀ j i, A j i i = 0)
    (hk : 1 ≤ k) (C : Linkage A n k ℓ) (m : Fin (4 * k * (ℓ + 1)))
    (hm1 : m.1 + 1 < 4 * k * (ℓ + 1))
    (hsame : (m.1 + 1) % (2 * (ℓ + 1)) ≠ 0)
    (hfresh : C.stepKind hk m = .fresh) :
    C.stepKind hk ⟨m.1 + 1, hm1⟩ ≠ .stale := by
  intro hstale
  have hnot_v := (C.stepKind_eq_fresh_iff hk m).mp hfresh
  have he_prev := (C.stepKind_eq_stale_iff hk ⟨m.1 + 1, hm1⟩).mp hstale
  rw [C.visitedEdgesBefore_step m] at he_prev
  rcases Finset.mem_insert.mp he_prev with heq | hmem_old
  · -- Same edge as step `m`, contradicting nonbacktracking within the segment!
    have hseg_pos : 0 < 2 * (ℓ + 1) := by omega
    let s : Fin (2 * k) := ⟨m.1 / (2 * (ℓ + 1)), by
      have hmul : m.1 < 2 * (ℓ + 1) * (2 * k) := by have := m.isLt; linarith
      exact Nat.div_lt_of_lt_mul hmul⟩
    let u := m.1 % (2 * (ℓ + 1))
    have hu_lt : u + 2 ≤ 2 * (ℓ + 1) := by
      have hu := Nat.mod_lt m.1 hseg_pos
      have hnot_last : u + 1 ≠ 2 * (ℓ + 1) := by
        intro heq1
        have hm_eq : m.1 + 1 = (2 * (ℓ + 1)) * (s.1 + 1) := by
          have := Nat.div_add_mod m.1 (2 * (ℓ + 1))
          dsimp [s, u] at heq1 ⊢; linarith
        exact hsame (by rw [hm_eq, Nat.mul_mod_right])
      omega
    have hm_eq : s.1 * (2 * (ℓ + 1)) + u = m.1 := by
      have := Nat.div_add_mod m.1 (2 * (ℓ + 1)); dsimp [s, u]; linarith
    have hnb := C.walkVert_seg_nb hdiag hk s u hu_lt
    have h0 : (⟨s.1 * (2 * (ℓ + 1)) + u, by have := s.isLt; nlinarith⟩ :
        Fin (4 * k * (ℓ + 1) + 1)) = m.castSucc := Fin.ext (by dsimp; exact hm_eq)
    have h2 : (⟨s.1 * (2 * (ℓ + 1)) + (u + 2), by have := s.isLt; nlinarith⟩ :
        Fin (4 * k * (ℓ + 1) + 1)) = (⟨m.1 + 1, hm1⟩ : Fin (4 * k * (ℓ + 1))).succ :=
      Fin.ext (by dsimp; omega)
    rw [h0, h2] at hnb
    have hep1 := C.walkVert_step_endpoints hk m
    have hep2 := C.walkVert_step_endpoints hk ⟨m.1 + 1, hm1⟩
    rw [heq] at hep2
    have hmid : (⟨m.1 + 1, hm1⟩ : Fin (4 * k * (ℓ + 1))).castSucc = m.succ := Fin.ext rfl
    rw [hmid] at hep2
    rcases hep1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hep2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [ha2] at hb1; cases hb1
    · exact hnb (ha1.trans hb2.symm)
    · exact hnb (ha1.trans hb2.symm)
    · rw [ha2] at hb1; cases hb1
  · -- Edge was in `visitedEdgesBefore m`, so BOTH endpoints (including `walkVert m.succ`)
    -- were already in `visitedVertsBefore m`, contradicting `hnot_v`!
    have hend := C.endpoints_mem_visitedVertsBefore hk hmem_old
    have hep2 := C.walkVert_step_endpoints hk ⟨m.1 + 1, hm1⟩
    have hmid : (⟨m.1 + 1, hm1⟩ : Fin (4 * k * (ℓ + 1))).castSucc = m.succ := Fin.ext rfl
    rw [hmid] at hep2
    rcases hep2 with ⟨hb1, _⟩ | ⟨hb1, _⟩
    · exact hnot_v (hb1 ▸ hend.1)
    · exact hnot_v (hb1 ▸ hend.2)

/-! ### Canonical linkages and Proposition 86 -/

/-- First visit step `t ≤ 4k(ℓ + 1)` of a vertex `v ∈ C.vertSet` along `C.walkVert`. -/
def Linkage.firstVisitTime {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (v : ConstraintVertex r c n) : ℕ :=
  if h : v ∈ C.vertSet then
    let S := Finset.univ.filter fun m : Fin (4 * k * (ℓ + 1) + 1) ↦ C.walkVert hk m = v
    have hne : S.Nonempty := by
      obtain ⟨m, hm⟩ := (C.mem_vertSet_iff_exists_walkVert hk v).mp h
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    (S.min' hne).1
  else 4 * k * (ℓ + 1) + 1

theorem Linkage.firstVisitTime_lt_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) {v : ConstraintVertex r c n} (hv : v ∈ C.vertSet)
    (m : ℕ) :
    C.firstVisitTime hk v ≤ m ↔ v ∈ C.visitedVertsBefore hk m := by
  unfold Linkage.firstVisitTime
  simp only [hv, ↓reduceDIte]
  rw [C.mem_visitedVertsBefore_iff]
  set S := Finset.univ.filter fun j : Fin (4 * k * (ℓ + 1) + 1) ↦ C.walkVert hk j = v
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := (C.mem_vertSet_iff_exists_walkVert hk v).mp hv
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  constructor
  · intro hle
    exact ⟨S.min' hne, hle, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  · rintro ⟨j, hj, rfl⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact Nat.le_trans (Finset.min'_le S j hjS) hj

theorem Linkage.firstVisitTime_injOn {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    Set.InjOn (C.firstVisitTime hk) (C.vertSet : Set (ConstraintVertex r c n)) := by
  intro u hu v hv heq
  have hu' : u ∈ C.vertSet := Finset.mem_coe.mp hu
  have hv' : v ∈ C.vertSet := Finset.mem_coe.mp hv
  unfold Linkage.firstVisitTime at heq
  simp only [hu', hv', ↓reduceDIte] at heq
  set Su := Finset.univ.filter fun j : Fin (4 * k * (ℓ + 1) + 1) ↦ C.walkVert hk j = u
  set Sv := Finset.univ.filter fun j : Fin (4 * k * (ℓ + 1) + 1) ↦ C.walkVert hk j = v
  have hneu : Su.Nonempty := by
    obtain ⟨j, hj⟩ := (C.mem_vertSet_iff_exists_walkVert hk u).mp hu'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hnev : Sv.Nonempty := by
    obtain ⟨j, hj⟩ := (C.mem_vertSet_iff_exists_walkVert hk v).mp hv'
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hmin_eq : Su.min' hneu = Sv.min' hnev := Fin.ext heq
  have h1 : C.walkVert hk (Su.min' hneu) = u := (Finset.mem_filter.mp (Finset.min'_mem Su hneu)).2
  have h2 : C.walkVert hk (Sv.min' hnev) = v := (Finset.mem_filter.mp (Finset.min'_mem Sv hnev)).2
  rw [← h1, hmin_eq, h2]

/-- Canonical copy label assigned to vertex `(b, a)` of `C` (`4k(ℓ + 1) < n`): count of vertices
in `V(C)` with the same base coordinate `b` that were first visited strictly earlier. -/
def Linkage.canonCopy {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n)
    (b : Fin r ⊕ Fin c) (a : Fin n) : Fin n :=
  ⟨(C.vertSet.filter fun v ↦
      baseCoord v = b ∧ C.firstVisitTime hk v < C.firstVisitTime hk (mkConstraintVertex b a)).card,
   lt_of_le_of_lt ((Finset.card_filter_le _ _).trans C.card_vertSet_le) hsmall⟩

/-- Relabeling map `V(C) → ConstraintVertex r c n` induced by `canonCopy`. -/
def Linkage.canonRelabel {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n)
    (v : ConstraintVertex r c n) : ConstraintVertex r c n :=
  mkConstraintVertex (baseCoord v) (C.canonCopy hk hsmall (baseCoord v) (copyCoord v))

theorem Linkage.canonRelabel_injOn {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n) :
    Set.InjOn (C.canonRelabel hk hsmall) (C.vertSet : Set (ConstraintVertex r c n)) := by
  intro u hu v hv heq
  have hu' : u ∈ C.vertSet := Finset.mem_coe.mp hu
  have hv' : v ∈ C.vertSet := Finset.mem_coe.mp hv
  have hb : baseCoord u = baseCoord v := by
    have := congr_arg baseCoord heq
    simpa [Linkage.canonRelabel, baseCoord_mk] using this
  have hc : (C.canonCopy hk hsmall (baseCoord u) (copyCoord u)).1 =
      (C.canonCopy hk hsmall (baseCoord v) (copyCoord v)).1 := by
    have := congr_arg (fun z ↦ (copyCoord z).1) heq
    simpa [Linkage.canonRelabel, copyCoord_mk] using this
  by_contra hne
  have ht_ne : C.firstVisitTime hk u ≠ C.firstVisitTime hk v :=
    fun h ↦ hne (C.firstVisitTime_injOn hk hu hv h)
  have hmk_u : mkConstraintVertex (baseCoord u) (copyCoord u) = u := mkConstraintVertex_base_copy u
  have hmk_v : mkConstraintVertex (baseCoord v) (copyCoord v) = v := mkConstraintVertex_base_copy v
  unfold Linkage.canonCopy at hc
  dsimp only at hc
  rw [hmk_u, hmk_v, hb] at hc
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · have hss : (C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
        C.firstVisitTime hk x < C.firstVisitTime hk u) ⊂
      (C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
        C.firstVisitTime hk x < C.firstVisitTime hk v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heqs ↦ ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1, hx.2.2.trans hlt⟩
      · have hu_in : u ∈ C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
            C.firstVisitTime hk x < C.firstVisitTime hk v :=
          Finset.mem_filter.mpr ⟨hu', hb, hlt⟩
        rw [← heqs] at hu_in
        exact lt_irrefl _ (Finset.mem_filter.mp hu_in).2.2
    exact (Finset.card_lt_card hss).ne hc
  · have hss : (C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
        C.firstVisitTime hk x < C.firstVisitTime hk v) ⊂
      (C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
        C.firstVisitTime hk x < C.firstVisitTime hk u) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heqs ↦ ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1, hx.2.2.trans hgt⟩
      · have hv_in : v ∈ C.vertSet.filter fun x ↦ baseCoord x = baseCoord v ∧
            C.firstVisitTime hk x < C.firstVisitTime hk u :=
          Finset.mem_filter.mpr ⟨hv', rfl, hgt⟩
        rw [← heqs] at hv_in
        exact lt_irrefl _ (Finset.mem_filter.mp hv_in).2.2
    exact (Finset.card_lt_card hss).ne hc.symm

/-- Canonicalization of a linkage `C` (`1 ≤ k`, `4k(ℓ + 1) < n`) (Definitions 84–85). -/
def Linkage.canonicalize {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n) : Linkage A n k ℓ where
  varVert s t := ((C.varVert s t).1, C.canonCopy hk hsmall (Sum.inl (C.varVert s t).1)
    (C.varVert s t).2)
  conVert s t := ((C.conVert s t).1, C.canonCopy hk hsmall (Sum.inr (C.conVert s t).1)
    (C.conVert s t).2)
  atom_adj s t := C.atom_adj s t
  nb_var s t := C.nb_var s t
  spur_var0 s hk2 := by rw [C.spur_var0 s hk2]
  spur_con s hk2 := by rw [C.spur_con s hk2]
  spur_var1 s hk2 := by rw [C.spur_var1 s hk2]

theorem Linkage.canonicalize_walkVert {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n)
    (m : Fin (4 * k * (ℓ + 1) + 1)) :
    (C.canonicalize hk hsmall).walkVert hk m = C.canonRelabel hk hsmall (C.walkVert hk m) := by
  unfold Linkage.walkVert Linkage.canonicalize Linkage.canonRelabel
  dsimp only
  split_ifs <;> rfl

/-- Observable canonicality predicate used during decoding: the initial vertex has copy `0`, and
every `fresh` step assigns the next unused copy within its base group. -/
def Linkage.IsCanonical {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) : Prop :=
  (copyCoord (C.walkVert hk 0)).1 = 0 ∧
  ∀ m : Fin (4 * k * (ℓ + 1)), C.stepKind hk m = .fresh →
    (copyCoord (C.walkVert hk m.succ)).1 =
      ((C.visitedVertsBefore hk m.1).filter
        fun v ↦ baseCoord v = baseCoord (C.walkVert hk m.succ)).card

theorem Linkage.isCanonical_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) :
    C.IsCanonical hk ↔
      (copyCoord (C.walkVert hk 0)).1 = 0 ∧
      ∀ m : Fin (4 * k * (ℓ + 1)), C.stepKind hk m = .fresh →
        (copyCoord (C.walkVert hk m.succ)).1 =
          ((C.visitedVertsBefore hk m.1).filter
            fun v ↦ baseCoord v = baseCoord (C.walkVert hk m.succ)).card := by rfl

/-- `C.canonicalize` preserves `vertSet.card`, `edgeSet.card`, `isValid`,
`isInternallyTangleFree`, `isSingletonFree`, `freshCount`, `boundaryCount`, and satisfies
`IsCanonical`. -/
theorem Linkage.canonicalize_preserves {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n) :
    let C₀ := C.canonicalize hk hsmall
    C₀.IsCanonical hk ∧
    C₀.vertSet.card = C.vertSet.card ∧
    C₀.edgeSet.card = C.edgeSet.card ∧
    (C.isValid → C₀.isValid) ∧
    (C.isInternallyTangleFree → C₀.isInternallyTangleFree) ∧
    (C.isSingletonFree → C₀.isSingletonFree) ∧
    C₀.freshCount hk = C.freshCount hk ∧
    C₀.boundaryCount hk = C.boundaryCount hk := by
  intro C₀
  have hinj := C.canonRelabel_injOn hk hsmall
  let rel := C.canonRelabel hk hsmall
  have hrel_var : ∀ s t, Sum.inl (C₀.varVert s t) = rel (Sum.inl (C.varVert s t)) := fun _ _ ↦ rfl
  have hrel_con : ∀ s t, Sum.inr (C₀.conVert s t) = rel (Sum.inr (C.conVert s t)) := fun _ _ ↦ rfl
  have hV_eq : C₀.vertSet = C.vertSet.image rel := by
    ext v
    rw [C₀.mem_vertSet_iff_exists_walkVert hk, Finset.mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨C.walkVert hk m, C.walkVert_mem_vertSet hk m,
        (C.canonicalize_walkVert hk hsmall m).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, rfl⟩ := (C.mem_vertSet_iff_exists_walkVert hk u).mp hu
      exact ⟨m, C.canonicalize_walkVert hk hsmall m⟩
  have hV_card : C₀.vertSet.card = C.vertSet.card := by
    rw [hV_eq, Finset.card_image_of_injOn hinj]
  -- Edge relabeling is injective on `C.edgeSet`.
  let relEdge : BipartiteEdge r c n → BipartiteEdge r c n := fun e ↦
    ((e.1.1, C.canonCopy hk hsmall (Sum.inl e.1.1) e.1.2),
     (e.2.1, C.canonCopy hk hsmall (Sum.inr e.2.1) e.2.2))
  have hE_eq : C₀.edgeSet = C.edgeSet.image relEdge := by
    ext e
    rw [C₀.mem_edgeSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨s, t, rfl | rfl⟩
      · exact ⟨(C.varVert s t.castSucc, C.conVert s t),
          (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inl rfl⟩, rfl⟩
      · exact ⟨(C.varVert s t.succ, C.conVert s t),
          (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inr rfl⟩, rfl⟩
    · rintro ⟨e', he', rfl⟩
      obtain ⟨s, t, rfl | rfl⟩ := (C.mem_edgeSet_iff e').mp he'
      · exact ⟨s, t, Or.inl rfl⟩
      · exact ⟨s, t, Or.inr rfl⟩
  have hrelEdge_inj : Set.InjOn relEdge (C.edgeSet : Set (BipartiteEdge r c n)) := by
    intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ C.edgeSet := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ C.edgeSet := Finset.mem_coe.mp he₂
    obtain ⟨s₁, t₁, rfl | rfl⟩ := (C.mem_edgeSet_iff e₁).mp he₁' <;>
    obtain ⟨s₂, t₂, rfl | rfl⟩ := (C.mem_edgeSet_iff e₂).mp he₂'
    · have hv1 : rel (Sum.inl (C.varVert s₁ t₁.castSucc)) =
          rel (Sum.inl (C.varVert s₂ t₂.castSucc)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) heq
      have hv2 : rel (Sum.inr (C.conVert s₁ t₁)) =
          rel (Sum.inr (C.conVert s₂ t₂)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) heq
      exact Prod.ext (Sum.inl.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inl rfl⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inl rfl⟩) hv1))
        (Sum.inr.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inl rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inl rfl)⟩) hv2))
    · have hv1 : rel (Sum.inl (C.varVert s₁ t₁.castSucc)) =
          rel (Sum.inl (C.varVert s₂ t₂.succ)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) heq
      have hv2 : rel (Sum.inr (C.conVert s₁ t₁)) =
          rel (Sum.inr (C.conVert s₂ t₂)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) heq
      exact Prod.ext (Sum.inl.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inl rfl⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inr rfl)⟩) hv1))
        (Sum.inr.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inl rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inl rfl)⟩) hv2))
    · have hv1 : rel (Sum.inl (C.varVert s₁ t₁.succ)) =
          rel (Sum.inl (C.varVert s₂ t₂.castSucc)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) heq
      have hv2 : rel (Sum.inr (C.conVert s₁ t₁)) =
          rel (Sum.inr (C.conVert s₂ t₂)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) heq
      exact Prod.ext (Sum.inl.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inr rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inl rfl⟩) hv1))
        (Sum.inr.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inl rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inl rfl)⟩) hv2))
    · have hv1 : rel (Sum.inl (C.varVert s₁ t₁.succ)) =
          rel (Sum.inl (C.varVert s₂ t₂.succ)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) heq
      have hv2 : rel (Sum.inr (C.conVert s₁ t₁)) =
          rel (Sum.inr (C.conVert s₂ t₂)) :=
        congr_arg (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) heq
      exact Prod.ext (Sum.inl.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inr rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inr rfl)⟩) hv1))
        (Sum.inr.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨s₁, t₁, Or.inr (Or.inl rfl)⟩)
          ((C.mem_vertSet_iff _).mpr ⟨s₂, t₂, Or.inr (Or.inl rfl)⟩) hv2))
  have hE_card : C₀.edgeSet.card = C.edgeSet.card := by
    rw [hE_eq, Finset.card_image_of_injOn hrelEdge_inj]
  have hvisV : ∀ m, C₀.visitedVertsBefore hk m = (C.visitedVertsBefore hk m).image rel := by
    intro m; ext v
    simp only [C₀.mem_visitedVertsBefore_iff, C.mem_visitedVertsBefore_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨C.walkVert hk j, ⟨j, hj, rfl⟩, (C.canonicalize_walkVert hk hsmall j).symm⟩
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, C.canonicalize_walkVert hk hsmall j⟩
  have hstep_fresh : ∀ m : Fin (4 * k * (ℓ + 1)),
      C₀.stepKind hk m = .fresh ↔ C.stepKind hk m = .fresh := by
    intro m
    rw [C₀.stepKind_eq_fresh_iff, C.stepKind_eq_fresh_iff, hvisV, C.canonicalize_walkVert hk hsmall]
    constructor
    · intro h hmem; exact h (Finset.mem_image_of_mem rel hmem)
    · intro h hmem
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨j, hj, rfl⟩ := (C.mem_visitedVertsBefore_iff hk m.1 u).mp hu
      have hsame := hinj (C.walkVert_mem_vertSet hk j) (C.walkVert_mem_vertSet hk m.succ) heq
      exact h ((C.mem_visitedVertsBefore_iff hk m.1 _).mpr ⟨j, hj, hsame⟩)
  have hcan : C₀.IsCanonical hk := by
    constructor
    · rw [C.canonicalize_walkVert hk hsmall 0]
      simp only [Linkage.canonRelabel, copyCoord_mk, Linkage.canonCopy,
        mkConstraintVertex_base_copy]
      have hfvt0 : C.firstVisitTime hk (C.walkVert hk 0) = 0 := by
        have hle := (C.firstVisitTime_lt_iff hk (C.walkVert_mem_vertSet hk 0) 0).mpr
          ((C.mem_visitedVertsBefore_iff hk 0 _).mpr ⟨0, le_rfl, rfl⟩)
        omega
      simp [hfvt0]
    · intro m hfm
      have hfmC := (hstep_fresh m).mp hfm
      have hnot_v := (C.stepKind_eq_fresh_iff hk m).mp hfmC
      have hfvt : C.firstVisitTime hk (C.walkVert hk m.succ) = m.1 + 1 := by
        have hle : C.firstVisitTime hk (C.walkVert hk m.succ) ≤ m.1 + 1 :=
          (C.firstVisitTime_lt_iff hk (C.walkVert_mem_vertSet hk m.succ) (m.1 + 1)).mpr
            ((C.mem_visitedVertsBefore_iff hk (m.1 + 1) _).mpr ⟨m.succ, le_rfl, rfl⟩)
        have hgt : ¬ C.firstVisitTime hk (C.walkVert hk m.succ) ≤ m.1 := fun h ↦
          hnot_v ((C.firstVisitTime_lt_iff hk (C.walkVert_mem_vertSet hk m.succ) m.1).mp h)
        omega
      rw [C.canonicalize_walkVert hk hsmall m.succ, hvisV]
      simp only [Linkage.canonRelabel, copyCoord_mk, baseCoord_mk, Linkage.canonCopy,
        mkConstraintVertex_base_copy, hfvt]
      have hfilt_eq :
          ((C.visitedVertsBefore hk m.1).image rel).filter
            (fun v ↦ baseCoord v = baseCoord (C.walkVert hk m.succ)) =
          (C.vertSet.filter fun v ↦
            baseCoord v = baseCoord (C.walkVert hk m.succ) ∧
              C.firstVisitTime hk v < m.1 + 1).image rel := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hb⟩
          have huV : u ∈ C.vertSet := by
            obtain ⟨j, _, rfl⟩ := (C.mem_visitedVertsBefore_iff hk m.1 u).mp hu
            exact C.walkVert_mem_vertSet hk j
          have hbu : baseCoord u = baseCoord (C.walkVert hk m.succ) := by
            simpa [rel, Linkage.canonRelabel, baseCoord_mk] using hb
          have hlt : C.firstVisitTime hk u < m.1 + 1 := by
            have := (C.firstVisitTime_lt_iff hk huV m.1).mpr hu; omega
          exact ⟨u, ⟨huV, hbu, hlt⟩, rfl⟩
        · rintro ⟨u, ⟨huV, hbu, hlt⟩, rfl⟩
          have hu_vis : u ∈ C.visitedVertsBefore hk m.1 :=
            (C.firstVisitTime_lt_iff hk huV m.1).mp (by omega)
          exact ⟨⟨u, hu_vis, rfl⟩, by simpa [rel, Linkage.canonRelabel, baseCoord_mk] using hbu⟩
      rw [hfilt_eq, Finset.card_image_of_injOn (hinj.mono fun x hx ↦ (Finset.mem_filter.mp hx).1)]
  have hval : C.isValid → C₀.isValid := by
    intro hv
    rw [C₀.isValid_iff, isValidBipartiteEdgeSet_iff]
    rw [C.isValid_iff, isValidBipartiteEdgeSet_iff] at hv
    intro e₁ he₁ e₂ he₂
    rw [hE_eq] at he₁ he₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp he₂
    have hv_f := hv f₁ hf₁ f₂ hf₂
    have hf1_v1 : Sum.inl f₁.1 ∈ C.vertSet := by
      obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f₁).mp hf₁ <;> rw [h]
      · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩
      · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩
    have hf2_v1 : Sum.inl f₂.1 ∈ C.vertSet := by
      obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f₂).mp hf₂ <;> rw [h]
      · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩
      · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩
    have hf1_v2 : Sum.inr f₁.2 ∈ C.vertSet := by
      obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f₁).mp hf₁ <;> rw [h] <;>
        exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩
    have hf2_v2 : Sum.inr f₂.2 ∈ C.vertSet := by
      obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f₂).mp hf₂ <;> rw [h] <;>
        exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hrel_eq : rel (Sum.inl f₁.1) = rel (Sum.inl f₂.1) := congr_arg Sum.inl h1
      have hf1_eq : f₁.1 = f₂.1 := Sum.inl.inj (hinj hf1_v1 hf2_v1 hrel_eq)
      have hb_eq : f₁.2.2 = f₂.2.2 := hv_f.1 ⟨hf1_eq, h2⟩
      dsimp [relEdge]; rw [h2, hb_eq]
    · rintro ⟨h2, h1⟩
      have hrel_eq : rel (Sum.inr f₁.2) = rel (Sum.inr f₂.2) := congr_arg Sum.inr h2
      have hf2_eq : f₁.2 = f₂.2 := Sum.inr.inj (hinj hf1_v2 hf2_v2 hrel_eq)
      have ha_eq : f₁.1.2 = f₂.1.2 := hv_f.2 ⟨hf2_eq, h1⟩
      dsimp [relEdge]; rw [h1, ha_eq]
  have htf : C.isInternallyTangleFree → C₀.isInternallyTangleFree := by
    intro hCtf
    -- `C₀.graph` is isomorphic to `C.graph` via `rel`!
    have hbij : Set.BijOn rel (C.vertSet : Set _) (C₀.vertSet : Set _) :=
      ⟨fun x hx ↦ hV_eq ▸ Finset.mem_image_of_mem rel (Finset.mem_coe.mp hx), hinj,
       fun y hy ↦ by
         obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hV_eq ▸ Finset.mem_coe.mp hy)
         exact ⟨x, Finset.mem_coe.mpr hx, rfl⟩⟩
    let eV : C.vertSet ≃ C₀.vertSet := hbij.equiv rel
    have heV_val : ∀ u : C.vertSet, (eV u).1 = rel u.1 := fun _ ↦ rfl
    have hadj_iff : ∀ u v : C.vertSet, C₀.graph.Adj (eV u) (eV v) ↔ C.graph.Adj u v := by
      intro u v
      rw [C₀.graph_adj_iff, C.graph_adj_iff]
      simp only [heV_val]
      constructor
      · rintro (⟨ia, jb, hu, hv, he⟩ | ⟨jb, ia, hu, hv, he⟩)
        · rw [hE_eq] at he; obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp he
          have hu_eq : rel u.1 = rel (Sum.inl f.1) := by
            rw [hu]
            exact congr_arg
              (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) hfeq.symm
          have hv_eq : rel v.1 = rel (Sum.inr f.2) := by
            rw [hv]
            exact congr_arg
              (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) hfeq.symm
          have hf1V : Sum.inl f.1 ∈ C.vertSet := by
            obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f).mp hf <;> rw [h]
            · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩
            · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩
          have hf2V : Sum.inr f.2 ∈ C.vertSet := by
            obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f).mp hf <;> rw [h] <;>
              exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩
          exact Or.inl ⟨f.1, f.2, hinj u.2 hf1V hu_eq, hinj v.2 hf2V hv_eq, hf⟩
        · rw [hE_eq] at he; obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp he
          have hu_eq : rel u.1 = rel (Sum.inr f.2) := by
            rw [hu]
            exact congr_arg
              (fun z : BipartiteEdge r c n ↦ (Sum.inr z.2 : ConstraintVertex r c n)) hfeq.symm
          have hv_eq : rel v.1 = rel (Sum.inl f.1) := by
            rw [hv]
            exact congr_arg
              (fun z : BipartiteEdge r c n ↦ (Sum.inl z.1 : ConstraintVertex r c n)) hfeq.symm
          have hf1V : Sum.inl f.1 ∈ C.vertSet := by
            obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f).mp hf <;> rw [h]
            · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inl rfl⟩
            · exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inr rfl)⟩
          have hf2V : Sum.inr f.2 ∈ C.vertSet := by
            obtain ⟨s, t, h | h⟩ := (C.mem_edgeSet_iff f).mp hf <;> rw [h] <;>
              exact (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩
          exact Or.inr ⟨f.2, f.1, hinj u.2 hf2V hu_eq, hinj v.2 hf1V hv_eq, hf⟩
      · rintro (⟨ia, jb, hu, hv, he⟩ | ⟨jb, ia, hu, hv, he⟩)
        · exact Or.inl ⟨_, _, by rw [hu]; rfl, by rw [hv]; rfl,
            hE_eq ▸ Finset.mem_image_of_mem relEdge he⟩
        · exact Or.inr ⟨_, _, by rw [hu]; rfl, by rw [hv]; rfl,
            hE_eq ▸ Finset.mem_image_of_mem relEdge he⟩
    let iso : C.graph ≃g C₀.graph := ⟨eV, fun {u v} ↦ hadj_iff u v⟩
    rw [C₀.isInternallyTangleFree_iff, isTangleFree_iff]
    intro v0
    rw [isVertexTangleFree_iff]
    dsimp only
    intro u₁ u₂ p₁ p₂ hp₁ hp₂ e
    have hvC := (isVertexTangleFree_iff C.graph ℓ (iso.symm v0)).mp
      ((isTangleFree_iff C.graph ℓ).mp ((C.isInternallyTangleFree_iff).mp hCtf) (iso.symm v0))
    dsimp only at hvC
    let ball0 : Set C₀.vertSet := {u | C₀.graph.Reachable v0 u ∧ C₀.graph.dist v0 u ≤ 4 * ℓ}
    let ballC : Set C.vertSet :=
      {u | C.graph.Reachable (iso.symm v0) u ∧ C.graph.dist (iso.symm v0) u ≤ 4 * ℓ}
    have hmemC : ∀ x : ball0, iso.symm x.1 ∈ ballC := fun x ↦ by
      obtain ⟨w, hw⟩ := x.2.1.exists_walk_length_eq_dist
      refine ⟨⟨w.map iso.symm.toHom⟩, ?_⟩
      calc C.graph.dist (iso.symm v0) (iso.symm x.1) ≤ (w.map iso.symm.toHom).length :=
            C.graph.dist_le _
        _ = w.length := SimpleGraph.Walk.length_map _ _
        _ = C₀.graph.dist v0 x.1 := hw
        _ ≤ 4 * ℓ := x.2.2
    let emb : C₀.graph.induce ball0 →g C.graph.induce ballC :=
      ⟨fun x ↦ ⟨iso.symm x.1, hmemC x⟩, fun h ↦ iso.symm.toHom.map_rel h⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦
      Subtype.ext (iso.symm.injective (congr_arg Subtype.val h))
    have hiff := hvC (emb u₁) (emb u₂) (p₁.map emb) (p₂.map emb) (hp₁.map hemb_inj)
      (hp₂.map hemb_inj) (Sym2.map iso.symm e)
    have hmap_e : ∀ {u : ball0} (p : (C₀.graph.induce ball0).Walk u u),
        (p.map emb).edges.map (Sym2.map Subtype.val) =
          (p.edges.map (Sym2.map Subtype.val)).map (Sym2.map iso.symm) := by
      intro u p
      rw [SimpleGraph.Walk.edges_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      induction x using Sym2.ind with | _ a b => rfl
    rw [hmap_e p₁, hmap_e p₂] at hiff
    have hinj_s : Function.Injective (Sym2.map (iso.symm : C₀.vertSet → C.vertSet)) :=
      Sym2.map.injective iso.symm.injective
    rw [List.mem_map_of_injective hinj_s, List.mem_map_of_injective hinj_s] at hiff
    exact hiff
  have hsf : C.isSingletonFree → C₀.isSingletonFree := by
    intro hCsf
    rw [C₀.isSingletonFree_iff]
    intro f0
    by_cases hex : ∃ p : Fin (2 * k) × Fin (ℓ + 1), C₀.conVert p.1 p.2 = f0
    · obtain ⟨p₀, hp₀⟩ := hex
      have hfilt_eq : (Finset.univ.filter fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
            C₀.conVert p.1 p.2 = f0) =
          Finset.univ.filter fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
            C.conVert p.1 p.2 = C.conVert p₀.1 p₀.2 := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hp₀]
        constructor
        · intro h
          have hrel_eq : rel (Sum.inr (C.conVert p.1 p.2)) = rel (Sum.inr (C.conVert p₀.1 p₀.2)) :=
            congr_arg Sum.inr h
          exact Sum.inr.inj (hinj ((C.mem_vertSet_iff _).mpr ⟨p.1, p.2, Or.inr (Or.inl rfl)⟩)
            ((C.mem_vertSet_iff _).mpr ⟨p₀.1, p₀.2, Or.inr (Or.inl rfl)⟩) hrel_eq)
        · intro h; dsimp [C₀, Linkage.canonicalize]; rw [h]
      rw [hfilt_eq]
      exact (C.isSingletonFree_iff).mp hCsf (C.conVert p₀.1 p₀.2)
    · have hemp : (Finset.univ.filter fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
          C₀.conVert p.1 p.2 = f0) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun h ↦ hex ⟨p, h⟩
      simp [hemp]
  have hf_eq : C₀.freshCount hk = C.freshCount hk := by
    rw [C₀.card_fresh_eq hk, C.card_fresh_eq hk, hV_card]
  have hb_eq : C₀.boundaryCount hk = C.boundaryCount hk := by
    rw [C₀.card_boundary_eq hk, C.card_boundary_eq hk, hV_card, hE_card]
  exact ⟨hcan, hV_card, hE_card, hval, htf, hsf, hf_eq, hb_eq⟩

/-- **Proposition 86**: For any fixed linkage `C₀`, the fiber of all linkages `C` satisfying
`C.canonicalize hk hsmall = C₀` has cardinality at most `n ^ C₀.vertSet.card`. -/
theorem card_fiber_canonicalize_le {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hk : 1 ≤ k) (hsmall : 4 * k * (ℓ + 1) < n) (C₀ : Linkage A n k ℓ) :
    (@Finset.filter _ (fun C : Linkage A n k ℓ ↦ C.canonicalize hk hsmall = C₀)
      (Classical.decPred _) Finset.univ).card ≤
      n ^ C₀.vertSet.card := by
  classical
  let F := Finset.univ.filter fun C : Linkage A n k ℓ ↦ C.canonicalize hk hsmall = C₀
  -- Map each `C ∈ F` to the tuple of original copies `(v : C₀.vertSet) ↦ copyCoord (C.walkVert
  -- t_v)`
  -- where `t_v` is any fixed step with `C₀.walkVert t_v = v`!
  let stepOf (v : C₀.vertSet) : Fin (4 * k * (ℓ + 1) + 1) :=
    Classical.choose ((C₀.mem_vertSet_iff_exists_walkVert hk v.1).mp v.2)
  have hstepOf : ∀ v : C₀.vertSet, C₀.walkVert hk (stepOf v) = v.1 := fun v ↦
    Classical.choose_spec ((C₀.mem_vertSet_iff_exists_walkVert hk v.1).mp v.2)
  let enc (C : Linkage A n k ℓ) : C₀.vertSet → Fin n :=
    fun v ↦ copyCoord (C.walkVert hk (stepOf v))
  have hinj : Set.InjOn enc (F : Set (Linkage A n k ℓ)) := by
    intro C₁ hC₁ C₂ hC₂ heq
    have h1 : C₁.canonicalize hk hsmall = C₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hC₁)).2
    have h2 : C₂.canonicalize hk hsmall = C₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hC₂)).2
    apply Linkage.ext_of_walkVert_eq hk
    funext m
    let v0 : C₀.vertSet := ⟨C₀.walkVert hk m, C₀.walkVert_mem_vertSet hk m⟩
    have hm1 : C₁.canonRelabel hk hsmall (C₁.walkVert hk m) =
        C₁.canonRelabel hk hsmall (C₁.walkVert hk (stepOf v0)) := by
      rw [← C₁.canonicalize_walkVert hk hsmall, ← C₁.canonicalize_walkVert hk hsmall, h1,
        hstepOf v0]
    have hm2 : C₂.canonRelabel hk hsmall (C₂.walkVert hk m) =
        C₂.canonRelabel hk hsmall (C₂.walkVert hk (stepOf v0)) := by
      rw [← C₂.canonicalize_walkVert hk hsmall, ← C₂.canonicalize_walkVert hk hsmall, h2,
        hstepOf v0]
    have hC1_eq : C₁.walkVert hk m = C₁.walkVert hk (stepOf v0) :=
      C₁.canonRelabel_injOn hk hsmall (C₁.walkVert_mem_vertSet hk m)
        (C₁.walkVert_mem_vertSet hk (stepOf v0)) hm1
    have hC2_eq : C₂.walkVert hk m = C₂.walkVert hk (stepOf v0) :=
      C₂.canonRelabel_injOn hk hsmall (C₂.walkVert_mem_vertSet hk m)
        (C₂.walkVert_mem_vertSet hk (stepOf v0)) hm2
    rw [hC1_eq, hC2_eq]
    refine constraintVertex_ext ?_ (congr_fun heq v0)
    have hb1 : baseCoord (C₁.walkVert hk (stepOf v0)) = baseCoord (C₀.walkVert hk (stepOf v0)) := by
      rw [← h1, C₁.canonicalize_walkVert hk hsmall]
      simp [Linkage.canonRelabel, baseCoord_mk]
    have hb2 : baseCoord (C₂.walkVert hk (stepOf v0)) = baseCoord (C₀.walkVert hk (stepOf v0)) := by
      rw [← h2, C₂.canonicalize_walkVert hk hsmall]
      simp [Linkage.canonRelabel, baseCoord_mk]
    exact hb1.trans hb2.symm
  calc F.card = (F.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (C₀.vertSet → Fin n)).card := Finset.card_le_univ _
    _ = n ^ C₀.vertSet.card := by simp

end Papers.lipics_stacs_2020_50
