module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Grigor'yan, Yong Lin, Shing-Tung
   Yau, "Torsion of digraphs and path complexes", arXiv:2012.07302,
   https://arxiv.org/abs/2012.07302. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07302.TriangleSquareExamples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cyclic Digraph Torsion Examples

Computes `∂`-invariant chain spaces, path homology dimensions, Euler characteristics, and standard
and normalized Reidemeister and analytic torsions for arbitrary non-triangle, non-square cyclic
digraphs (`Example 3.12`) as well as the three concrete cyclic digraphs of Figure `pic16` (`m = 3`,
`4`, `6`), under standard Lean axioms.

## Main declarations

* General non-triangle, non-square cyclic digraphs (`Example 3.12`): `cyclicDigraph`,
  `isLoopless_cyclicDigraph`, `invariantSubmodule_cyclicDigraph_eq_bot_of_two_le`,
  `hasBoundedInvariant_cyclicDigraph`, `finrank_invariantSubmodule_cyclicDigraph_zero`,
  `finrank_invariantSubmodule_cyclicDigraph_one`,
  `finrank_invariantSubmodule_cyclicDigraph_of_two_le`, `finrank_homology_cyclicDigraph_zero`,
  `finrank_homology_cyclicDigraph_one`, `finrank_homology_cyclicDigraph_of_two_le`,
  `eulerChar_cyclicDigraph`, `pathStdReidemeisterTorsion_cyclicDigraph`,
  `pathStdAnalyticTorsion_cyclicDigraph`, `pathNormReidemeisterTorsion_cyclicDigraph`,
  `pathNormAnalyticTorsion_cyclicDigraph`.
* Concrete instances of Figure `pic16`: `cyclic3_not_iso_triangle`, `cyclic3_not_iso_square`,
  `cyclic4_alt_not_iso_triangle`, `cyclic4_alt_not_iso_square`, `cyclic6_alt_not_iso_triangle`,
  `cyclic6_alt_not_iso_square`, `pathStdReidemeisterTorsion_cyclic3`,
  `pathStdReidemeisterTorsion_cyclic4_alt`, `pathStdReidemeisterTorsion_cyclic6_alt`.

## Source correspondence

* `arXiv:2012.07302v1` (`Torsione.tex`), Section 3.3: Example 3.12 (`\label{Excycle}`,
  Fig. `pic16`).
-/

public section

namespace Papers.arxiv_2012_07302

open CategoryTheory Module PathHomology
open scoped InnerProductSpace

private theorem finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

section CyclicDigraph

/-- Cyclic digraph on `m` vertices `0, ..., m - 1` modulo `m`, with edge orientations given by
`dir : Fin m → Bool` (`true` for `i → (i + 1) % m`, `false` for `(i + 1) % m → i`;
`Torsione.tex`, Example 3.12). -/
def cyclicDigraph (m : ℕ) (dir : Fin m → Bool) : Digraph (Fin m) where
  Adj u v :=
    ∃ i : Fin m,
      (dir i = true ∧ u.1 = i.1 ∧ v.1 = (i.1 + 1) % m) ∨
      (dir i = false ∧ u.1 = (i.1 + 1) % m ∧ v.1 = i.1)

theorem cyclicDigraph_def (m : ℕ) (dir : Fin m → Bool) :
    cyclicDigraph m dir =
      ⟨fun u v ↦ ∃ i : Fin m,
        (dir i = true ∧ u.1 = i.1 ∧ v.1 = (i.1 + 1) % m) ∨
        (dir i = false ∧ u.1 = (i.1 + 1) % m ∧ v.1 = i.1)⟩ := by rfl

@[simp] theorem cyclicDigraph_adj (m : ℕ) (dir : Fin m → Bool) (u v : Fin m) :
    (cyclicDigraph m dir).Adj u v ↔
      ∃ i : Fin m,
        (dir i = true ∧ u.1 = i.1 ∧ v.1 = (i.1 + 1) % m) ∨
        (dir i = false ∧ u.1 = (i.1 + 1) % m ∧ v.1 = i.1) := Iff.rfl

/-- Every cyclic digraph on `m ≥ 2` vertices is loopless. -/
theorem isLoopless_cyclicDigraph {m : ℕ} (hm : 2 ≤ m) (dir : Fin m → Bool) :
    (cyclicDigraph m dir).IsLoopless := by
  rw [Digraph.isLoopless_iff]; rintro v ⟨i, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
  · by_cases hi : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at h2; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self] at h2; omega
  · by_cases hi : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi] at h1; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self] at h1; omega

private theorem cyclic_mod_succ_succ_ne_self {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    ((a.1 + 1) % m + 1) % m ≠ a.1 := by
  rw [Nat.mod_add_mod]
  by_cases ha : a.1 + 2 < m
  · rw [Nat.mod_eq_of_lt ha]; omega
  · have hlt : a.1 + 2 - m < m := by omega
    rw [show a.1 + 1 + 1 = (a.1 + 2 - m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]
    omega

private theorem cyclic_mod_succ_inj {m : ℕ} {a b : Fin m}
    (h : (a.1 + 1) % m = (b.1 + 1) % m) : a = b := by
  apply Fin.ext
  by_cases ha : a.1 + 1 < m <;> by_cases hb : b.1 + 1 < m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
  · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = m by omega, Nat.mod_self] at h; omega
  · rw [show a.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at h; omega
  · omega

private theorem cyclic_asymm {m : ℕ} (hm : 3 ≤ m) (dir : Fin m → Bool) {a b : Fin m}
    (hab : (cyclicDigraph m dir).Adj a b) (hba : (cyclicDigraph m dir).Adj b a) : False := by
  rcases hab with ⟨i, ⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩⟩ <;>
  rcases hba with ⟨j, ⟨hj, h3, h4⟩ | ⟨hj, h3, h4⟩⟩
  · have hstep : ((i.1 + 1) % m + 1) % m = i.1 := by rw [← h2, h3, ← h4, h1]
    exact cyclic_mod_succ_succ_ne_self hm i hstep
  · have hij : i = j := Fin.ext (h1.symm.trans h4); subst hij; simp [hi] at hj
  · have hij : i = j := Fin.ext (h2.symm.trans h3); subst hij; simp [hi] at hj
  · have hstep : ((j.1 + 1) % m + 1) % m = j.1 := by rw [← h3, h2, ← h1, h4]
    exact cyclic_mod_succ_succ_ne_self hm j hstep

private noncomputable def cyclic3IsoTriangle (dir : Fin 3 → Bool) (u w z : Fin 3)
    (huw : u ≠ w) (hwz : w ≠ z) (huz : u ≠ z)
    (h01 : (cyclicDigraph 3 dir).Adj u w) (h12 : (cyclicDigraph 3 dir).Adj w z)
    (h02 : (cyclicDigraph 3 dir).Adj u z) :
    (cyclicDigraph 3 dir).Iso triangleDigraph := by
  let f : Fin 3 → Fin 3 := ![u, w, z]
  have hinj : Function.Injective f := fun a b h ↦ by
    dsimp only [f, Matrix.vecCons, Matrix.vecEmpty] at h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h huw
    · exact absurd h huz
    · exact absurd h.symm huw
    · rfl
    · exact absurd h hwz
    · exact absurd h.symm huz
    · exact absurd h.symm hwz
    · rfl
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hloo := isLoopless_cyclicDigraph (by decide : 2 ≤ 3) dir
  have hasym : ∀ a b, (cyclicDigraph 3 dir).Adj a b → ¬ (cyclicDigraph 3 dir).Adj b a :=
    fun _ _ h1 h2 ↦ cyclic_asymm (by decide) dir h1 h2
  exact RelIso.symm
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [e]
        rw [triangleDigraph_adj]
        fin_cases a <;> fin_cases b <;> dsimp [f]
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo u), by simp⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ h02⟩
        · exact ⟨fun h ↦ absurd h (hasym u w h01), by simp⟩
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo w), by simp⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩
        · exact ⟨fun h ↦ absurd h (hasym u z h02), by simp⟩
        · exact ⟨fun h ↦ absurd h (hasym w z h12), by simp⟩
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo z), by simp⟩ }

private noncomputable def cyclic4IsoSquare (dir : Fin 4 → Bool) (u w x z : Fin 4)
    (hdist : Function.Injective ![u, w, x, z])
    (h01 : (cyclicDigraph 4 dir).Adj u w) (h02 : (cyclicDigraph 4 dir).Adj u x)
    (h13 : (cyclicDigraph 4 dir).Adj w z) (h23 : (cyclicDigraph 4 dir).Adj x z)
    (h03 : ¬ (cyclicDigraph 4 dir).Adj u z) (h30 : ¬ (cyclicDigraph 4 dir).Adj z u)
    (h12 : ¬ (cyclicDigraph 4 dir).Adj w x) (h21 : ¬ (cyclicDigraph 4 dir).Adj x w) :
    (cyclicDigraph 4 dir).Iso squareDigraph := by
  let f : Fin 4 → Fin 4 := ![u, w, x, z]
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hdist)
  have hloo := isLoopless_cyclicDigraph (by decide : 2 ≤ 4) dir
  have hasym : ∀ a b, (cyclicDigraph 4 dir).Adj a b → ¬ (cyclicDigraph 4 dir).Adj b a :=
    fun _ _ h1 h2 ↦ cyclic_asymm (by decide) dir h1 h2
  exact RelIso.symm
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change (cyclicDigraph 4 dir).Adj (f a) (f b) ↔ squareDigraph.Adj a b
        fin_cases a <;> fin_cases b <;> dsimp [f] <;> simp only [squareDigraph_adj]
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo u), by simp⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ h01⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ h02⟩
        · exact ⟨fun h ↦ absurd h h03, by simp⟩
        · exact ⟨fun h ↦ absurd h (hasym u w h01), by simp⟩
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo w), by simp⟩
        · exact ⟨fun h ↦ absurd h h12, by simp⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ h13⟩
        · exact ⟨fun h ↦ absurd h (hasym u x h02), by simp⟩
        · exact ⟨fun h ↦ absurd h h21, by simp⟩
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo x), by simp⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ h23⟩
        · exact ⟨fun h ↦ absurd h h30, by simp⟩
        · exact ⟨fun h ↦ absurd h (hasym w z h13), by simp⟩
        · exact ⟨fun h ↦ absurd h (hasym x z h23), by simp⟩
        · exact ⟨fun h ↦ absurd h (Digraph.isLoopless_iff.mp hloo z), by simp⟩ }

private theorem cyclic4_not_adj_opp (dir : Fin 4 → Bool) {a b : Fin 4}
    (h : ((a.1 + 1) % 4 + 1) % 4 = b.1) : ¬ (cyclicDigraph 4 dir).Adj a b := by
  rintro ⟨i, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;>
    (fin_cases a <;> fin_cases b <;> fin_cases i <;> simp at h h1 h2)

private theorem cyclicDigraph_unique_midpoint {m : ℕ} (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph))
    (u w z : Fin m) (huw : (cyclicDigraph m dir).Adj u w) (hwz : (cyclicDigraph m dir).Adj w z) :
    u ≠ z ∧ ¬ (cyclicDigraph m dir).Adj u z ∧
      ∀ x : Fin m, (cyclicDigraph m dir).Adj u x → (cyclicDigraph m dir).Adj x z → x = w := by
  have huz_ne : u ≠ z := fun heq ↦ by subst heq; exact cyclic_asymm hm dir huw hwz
  have huw_ne : u ≠ w := (isLoopless_cyclicDigraph (by omega) dir).ne_of_adj huw
  have hwz_ne : w ≠ z := (isLoopless_cyclicDigraph (by omega) dir).ne_of_adj hwz
  have hstep : ((u.1 + 1) % m = w.1 ∧ (w.1 + 1) % m = z.1) ∨
      ((z.1 + 1) % m = w.1 ∧ (w.1 + 1) % m = u.1) := by
    rcases huw with ⟨i, ⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩⟩ <;>
    rcases hwz with ⟨j, ⟨hj, h3, h4⟩ | ⟨hj, h3, h4⟩⟩
    · left; exact ⟨by rw [h1, h2], by rw [h3, h4]⟩
    · exfalso; exact huz_ne (Fin.ext (by rw [h1, (Fin.ext_iff.mp (cyclic_mod_succ_inj
        (h2.symm.trans h3)) : i.1 = j.1), h4]))
    · exfalso; exact huz_ne (Fin.ext (by rw [h1, show i.1 = j.1 from h2.symm.trans h3, h4]))
    · right; exact ⟨by rw [h4, h3], by rw [h2, h1]⟩
  have h3_of_cyc : ∀ a b c : Fin m, (a.1 + 1) % m = b.1 → (b.1 + 1) % m = c.1 →
      (c.1 + 1) % m = a.1 → m = 3 := fun a b c hab hbc hca ↦ by
    have h3 : (a.1 + 3) % m = a.1 := by
      have h1 : (((a.1 + 1) % m + 1) % m + 1) % m = a.1 := by rw [hab, hbc, hca]
      rw [Nat.mod_add_mod, add_assoc ((a.1 + 1) % m) 1 1, Nat.mod_add_mod] at h1
      simpa [add_assoc] using h1
    by_contra hne
    by_cases hlt1 : a.1 + 3 < m
    · rw [Nat.mod_eq_of_lt hlt1] at h3; omega
    · have hsub : a.1 + 3 - m < m := by omega
      rw [show a.1 + 3 = (a.1 + 3 - m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hsub] at h3
      omega
  have h4_of_cyc : ∀ a b c d : Fin m, (a.1 + 1) % m = b.1 → (b.1 + 1) % m = c.1 →
      (c.1 + 1) % m = d.1 → (d.1 + 1) % m = a.1 → m = 4 := fun a b c d hab hbc hcd hda ↦ by
    have h4 : (a.1 + 4) % m = a.1 := by
      have h1 : ((((a.1 + 1) % m + 1) % m + 1) % m + 1) % m = a.1 := by rw [hab, hbc, hcd, hda]
      rw [Nat.mod_add_mod, add_assoc (((a.1 + 1) % m + 1) % m) 1 1, Nat.mod_add_mod,
        add_assoc ((a.1 + 1) % m) 1 (1 + 1), Nat.mod_add_mod] at h1
      simpa [add_assoc] using h1
    by_contra hne
    by_cases hm3 : m = 3
    · subst hm3; fin_cases a <;> simp at h4
    · by_cases hlt1 : a.1 + 4 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h4; omega
      · have hsub : a.1 + 4 - m < m := by omega
        rw [show a.1 + 4 = (a.1 + 4 - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsub] at h4
        omega
  refine ⟨huz_ne, ?_, ?_⟩
  · intro huz
    have hm3 : m = 3 := by
      rcases hstep with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ <;>
      rcases huz with ⟨k, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
      · exact absurd (Fin.ext (hab.symm.trans (by rw [h1, h2]))) hwz_ne
      · exact h3_of_cyc u w z hab hbc (by rw [h2, h1])
      · exact h3_of_cyc z w u hab hbc (by rw [h1, h2])
      · exact absurd (Fin.ext (by rw [h1, ← h2, hab] : u.1 = w.1)) huw_ne
    subst hm3
    exact hnt ⟨cyclic3IsoTriangle dir u w z huw_ne hwz_ne huz_ne huw hwz huz⟩
  · intro x hux hxz
    by_contra hxw
    have hxstep : ((u.1 + 1) % m = x.1 ∧ (x.1 + 1) % m = z.1) ∨
        ((z.1 + 1) % m = x.1 ∧ (x.1 + 1) % m = u.1) := by
      rcases hux with ⟨i, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;>
      rcases hxz with ⟨j, ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩⟩
      · left; exact ⟨by rw [h1, h2], by rw [h3, h4]⟩
      · exfalso; exact huz_ne (Fin.ext (by rw [h1, (Fin.ext_iff.mp (cyclic_mod_succ_inj
          (h2.symm.trans h3)) : i.1 = j.1), h4]))
      · exfalso; exact huz_ne (Fin.ext (by rw [h1, show i.1 = j.1 from h2.symm.trans h3, h4]))
      · right; exact ⟨by rw [h4, h3], by rw [h2, h1]⟩
    have hm4 : m = 4 := by
      rcases hstep with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ <;> rcases hxstep with ⟨hcd, hda⟩ | ⟨hcd, hda⟩
      · exact absurd (Fin.ext (hcd.symm.trans hab)) hxw
      · exact h4_of_cyc u w z x hab hbc hcd hda
      · exact h4_of_cyc z w u x hab hbc hcd hda
      · exact absurd (Fin.ext (hcd.symm.trans hab)) hxw
    subst hm4
    have hux_ne : u ≠ x := (isLoopless_cyclicDigraph (by decide) dir).ne_of_adj hux
    have hxz_ne : x ≠ z := (isLoopless_cyclicDigraph (by decide) dir).ne_of_adj hxz
    have hopp_uz : ((u.1 + 1) % 4 + 1) % 4 = z.1 := by
      rcases hstep with ⟨hab, hbc⟩ | ⟨hab, hbc⟩
      · rw [hab, hbc]
      · fin_cases u <;> fin_cases w <;> fin_cases z <;> simp at hab hbc ⊢
    have hopp_zu : ((z.1 + 1) % 4 + 1) % 4 = u.1 := by
      fin_cases u <;> fin_cases z <;> simp at hopp_uz ⊢
    have hopp_wx : ((w.1 + 1) % 4 + 1) % 4 = x.1 := by
      rcases hstep with ⟨hab, hbc⟩ | ⟨hab, hbc⟩ <;> rcases hxstep with ⟨hcd, hda⟩ | ⟨hcd, hda⟩
      · exact absurd (Fin.ext (hcd.symm.trans hab)) hxw
      · rw [hbc, hcd]
      · rw [hbc, hcd]
      · exact absurd (Fin.ext (hcd.symm.trans hab)) hxw
    have hopp_xw : ((x.1 + 1) % 4 + 1) % 4 = w.1 := by
      fin_cases w <;> fin_cases x <;> simp at hopp_wx ⊢
    have hdist : Function.Injective ![u, w, x, z] := fun a b h ↦ by
      dsimp only [Matrix.vecCons, Matrix.vecEmpty] at h
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd h huw_ne
      · exact absurd h hux_ne
      · exact absurd h huz_ne
      · exact absurd h.symm huw_ne
      · rfl
      · exact absurd h.symm hxw
      · exact absurd h hwz_ne
      · exact absurd h.symm hux_ne
      · exact absurd h hxw
      · rfl
      · exact absurd h hxz_ne
      · exact absurd h.symm huz_ne
      · exact absurd h.symm hwz_ne
      · exact absurd h.symm hxz_ne
      · rfl
    exact hns ⟨cyclic4IsoSquare dir u w x z hdist huw hux hwz hxz
      (cyclic4_not_adj_opp dir hopp_uz) (cyclic4_not_adj_opp dir hopp_zu)
      (cyclic4_not_adj_opp dir hopp_wx) (cyclic4_not_adj_opp dir hopp_xw)⟩

/-- For any cyclic digraph on `m ≥ 3` vertices that is isomorphic to neither `triangleDigraph` nor
`squareDigraph`, `Ω_p = ⊥` for all `p ≥ 2` (`Torsione.tex`, Example 3.12). -/
theorem invariantSubmodule_cyclicDigraph_eq_bot_of_two_le {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {p : ℕ} (hp : 2 ≤ p) :
    ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).invariantSubmodule
        ℝ p = ⊥ :=
  invariantSubmodule_eq_bot_of_unique_midpoint (isLoopless_cyclicDigraph (by omega) dir)
    (cyclicDigraph_unique_midpoint hm dir hnt hns) hp

/-- Every non-triangle, non-square cyclic digraph on `m ≥ 3` vertices has bounded `∂`-invariant
chains over `ℝ`. -/
theorem hasBoundedInvariant_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    ((cyclicDigraph m dir).pathComplex
      (isLoopless_cyclicDigraph (by omega) dir)).HasBoundedInvariant ℝ :=
  (PathComplex.hasBoundedInvariant_iff _ ℝ).mpr ⟨1, fun _ hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns hp)⟩

private def cycSrc {m : ℕ} [NeZero m] (dir : Fin m → Bool) (i : Fin m) : Fin m :=
  if dir i then i else ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

private def cycDst {m : ℕ} [NeZero m] (dir : Fin m → Bool) (i : Fin m) : Fin m :=
  if dir i then ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ else i

private theorem cycArrows_adj {m : ℕ} [NeZero m] (dir : Fin m → Bool) (i : Fin m) :
    (cyclicDigraph m dir).Adj (cycSrc dir i) (cycDst dir i) := by
  cases hd : dir i
  · exact ⟨i, Or.inr ⟨hd, by simp [cycSrc, hd], by simp [cycDst, hd]⟩⟩
  · exact ⟨i, Or.inl ⟨hd, by simp [cycSrc, hd], by simp [cycDst, hd]⟩⟩

private theorem cycArrows_inj {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    Function.Injective fun i : Fin m ↦ (cycSrc dir i, cycDst dir i) := fun a b h ↦ by
  have h1 := congrArg (fun p : Fin m × Fin m ↦ p.1.1) h
  have h2 := congrArg (fun p : Fin m × Fin m ↦ p.2.1) h
  dsimp only [cycSrc, cycDst] at h1 h2
  cases ha : dir a <;> cases hb : dir b <;> rw [ha, hb] at h1 h2
  · change a.1 = b.1 at h2; exact Fin.ext h2
  · change (a.1 + 1) % m = b.1 at h1; change a.1 = (b.1 + 1) % m at h2
    exact absurd (by rw [← h2, ← h1] : ((b.1 + 1) % m + 1) % m = b.1)
      (cyclic_mod_succ_succ_ne_self hm b)
  · change a.1 = (b.1 + 1) % m at h1; change (a.1 + 1) % m = b.1 at h2
    exact absurd (by rw [h2, ← h1] : ((a.1 + 1) % m + 1) % m = a.1)
      (cyclic_mod_succ_succ_ne_self hm a)
  · change a.1 = b.1 at h1; exact Fin.ext h1

private theorem cycArrows_surj {m : ℕ} [NeZero m] (dir : Fin m → Bool) (a b : Fin m)
    (h : (cyclicDigraph m dir).Adj a b) :
    ∃ i : Fin m, cycSrc dir i = a ∧ cycDst dir i = b := by
  rcases h with ⟨i, ⟨ht, h1, h2⟩ | ⟨hf, h1, h2⟩⟩
  · exact ⟨i, Fin.ext (by simp [cycSrc, ht, h1]), Fin.ext (by simp [cycDst, ht, h2])⟩
  · exact ⟨i, Fin.ext (by simp [cycSrc, hf, h1]), Fin.ext (by simp [cycDst, hf, h2])⟩

private noncomputable def cycEdgeBasis {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    Module.Basis (Fin m) ℝ
      ((((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).chainComplex ℝ).X 1) :=
  invOneBasisOfArrows (isLoopless_cyclicDigraph (by omega) dir)
    (cycSrc dir) (cycDst dir) (cycArrows_adj dir) (cycArrows_inj hm dir) (cycArrows_surj dir)

private def cycSign {m : ℕ} (dir : Fin m → Bool) (i : Fin m) : ℝ :=
  if dir i then 1 else -1

private theorem cycSign_abs {m : ℕ} (dir : Fin m → Bool) (i : Fin m) :
    |cycSign dir i| = 1 := by
  dsimp [cycSign]; split_ifs <;> norm_num

private theorem cycSign_mul_self {m : ℕ} (dir : Fin m → Bool) (i : Fin m) :
    cycSign dir i * cycSign dir i = 1 := by
  dsimp [cycSign]; split_ifs <;> norm_num

private theorem cycEdgeBasis_boundary {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (i : Fin m) :
    (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
        ℝ |>.d 1 0).hom (cycEdgeBasis hm dir i) =
      cycSign dir i •
        (invZeroBasis (isLoopless_cyclicDigraph (by omega) dir)
            ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ -
          invZeroBasis (isLoopless_cyclicDigraph (by omega) dir) i) := by
  change (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
    ℝ |>.d 1 0).hom (invOneBasisOfArrows _ (cycSrc dir) (cycDst dir) (cycArrows_adj dir)
      (cycArrows_inj hm dir) (cycArrows_surj dir) i) = _
  rw [boundary_invOneBasisOfArrows]
  cases hd : dir i <;> simp [cycSrc, cycDst, cycSign, hd]

private noncomputable def cycOneCycle {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
      ℝ).X 1 :=
  (Real.sqrt m)⁻¹ • ∑ i : Fin m, cycSign dir i • cycEdgeBasis hm dir i

private theorem cycOneCycle_coe {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    cycOneCycle hm dir = (Real.sqrt m)⁻¹ • ∑ i : Fin m, cycSign dir i • cycEdgeBasis hm dir i :=
  rfl

private theorem cycOneCycle_boundary {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
      ℝ |>.d 1 0).hom (cycOneCycle hm dir) = 0 := by
  let hG := isLoopless_cyclicDigraph (by omega : 2 ≤ m) dir
  rw [cycOneCycle_coe, map_smul, map_sum]
  suffices hsum : (∑ i : Fin m, (((cyclicDigraph m dir).pathComplex hG).chainComplex ℝ |>.d 1 0).hom
      (cycSign dir i • cycEdgeBasis hm dir i)) = 0 by rw [hsum, smul_zero]
  have hterm : ∀ i : Fin m,
      (((cyclicDigraph m dir).pathComplex hG).chainComplex ℝ |>.d 1 0).hom
          (cycSign dir i • cycEdgeBasis hm dir i) =
        invZeroBasis hG ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ - invZeroBasis hG i :=
    fun i ↦ by
      rw [map_smul, cycEdgeBasis_boundary hm dir i, smul_smul, cycSign_mul_self, one_smul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  let rot : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      invFun := fun i ↦ ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩
      left_inv := fun i ↦ Fin.ext <| by
        change ((i.1 + 1) % m + (m - 1)) % m = i.1
        rw [Nat.mod_add_mod, show i.1 + 1 + (m - 1) = i.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      right_inv := fun i ↦ Fin.ext <| by
        change ((i.1 + (m - 1)) % m + 1) % m = i.1
        rw [Nat.mod_add_mod, show i.1 + (m - 1) + 1 = i.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2] }
  rw [show (∑ i : Fin m, invZeroBasis hG ⟨(i.1 + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩) =
      ∑ i : Fin m, invZeroBasis hG (rot i) from rfl,
    Equiv.sum_comp rot (fun i ↦ invZeroBasis hG i), sub_self]

private theorem cycOneCycle_inner_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).stdInnerStructure
      1).inner (cycOneCycle hm dir) (cycOneCycle hm dir) = 1 := by
  let hG := isLoopless_cyclicDigraph (by omega : 2 ≤ m) dir
  let P := (cyclicDigraph m dir).pathComplex hG
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have horth : Orthonormal ℝ (fun i : Fin m ↦
      (EquippedTerm.ofChain (cycEdgeBasis hm dir i) : EquippedTerm P.stdInnerStructure 1)) :=
    orthonormal_invOneBasisOfArrows hG _ _ _
  rw [← inner_ofChain]
  have h1 : (EquippedTerm.ofChain (cycOneCycle hm dir) : EquippedTerm P.stdInnerStructure 1) =
      (Real.sqrt m)⁻¹ •
        ∑ i : Fin m, cycSign dir i • EquippedTerm.ofChain (cycEdgeBasis hm dir i) := by
    rw [cycOneCycle_coe, ofChain_smul]; congr 1
    rw [show (EquippedTerm.ofChain (∑ i : Fin m, cycSign dir i • cycEdgeBasis hm dir i) :
        EquippedTerm P.stdInnerStructure 1) =
      toEquippedLinearEquiv P.stdInnerStructure 1
        (∑ i : Fin m, cycSign dir i • cycEdgeBasis hm dir i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul]; rfl
  rw [h1, real_inner_smul_left, real_inner_smul_right, sum_inner]
  have hsum : (∑ x : Fin m,
      ⟪cycSign dir x • (EquippedTerm.ofChain (cycEdgeBasis hm dir x) :
          EquippedTerm P.stdInnerStructure 1),
        ∑ y : Fin m, cycSign dir y • EquippedTerm.ofChain (cycEdgeBasis hm dir y)⟫_ℝ) =
      (m : ℝ) := by
    trans ∑ _x : Fin m, (1 : ℝ)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single x]
      · rw [real_inner_smul_left, real_inner_smul_right,
          (orthonormal_iff_ite.mp horth) x x, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          mul_one, cycSign_mul_self]
      · intro y _ hyx
        rw [real_inner_smul_left, real_inner_smul_right,
          (orthonormal_iff_ite.mp horth) x y, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hyx,
          mul_zero, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ x) h
    · simp
  rw [hsum]
  have hsq := Real.mul_self_sqrt hm_rpos.le
  field_simp [(Real.sqrt_pos.mpr hm_rpos).ne']; linarith

private noncomputable def cycB0Vec {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (k : Fin (m - 1)) :
    (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
      ℝ).X 0 :=
  (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
    ℝ |>.d 1 0).hom (cycEdgeBasis hm dir ⟨k.1, by omega⟩)

private theorem cycB0Vec_apply {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (k : Fin (m - 1)) :
    cycB0Vec hm dir k =
      cycSign dir ⟨k.1, by omega⟩ •
        (invZeroBasis (isLoopless_cyclicDigraph (by omega) dir) ⟨k.1 + 1, by omega⟩ -
          invZeroBasis (isLoopless_cyclicDigraph (by omega) dir) ⟨k.1, by omega⟩) := by
  change (((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
    ℝ |>.d 1 0).hom (cycEdgeBasis hm dir ⟨k.1, by omega⟩) = _
  rw [cycEdgeBasis_boundary hm dir ⟨k.1, by omega⟩]
  have hk : k.1 + 1 < m := by omega
  congr 2; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)

private theorem cycB0_span {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    Submodule.span ℝ (Set.range (cycB0Vec hm dir)) =
      LinearMap.range
        ((((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)).chainComplex
          ℝ).d 1 0).hom := by
  let hG := isLoopless_cyclicDigraph (by omega : 2 ≤ m) dir
  let C := ((cyclicDigraph m dir).pathComplex hG).chainComplex ℝ
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; exact ⟨cycEdgeBasis hm dir ⟨k.1, by omega⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [← (cycEdgeBasis hm dir).sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    by_cases hi : i.1 < m - 1
    · exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
    · have hilast : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hilast]
      have h0 := cycOneCycle_boundary hm dir
      rw [cycOneCycle_coe, map_smul, smul_eq_zero] at h0
      have hsum : (C.d 1 0).hom (∑ j : Fin m, cycSign dir j • cycEdgeBasis hm dir j) = 0 :=
        h0.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')
      rw [map_sum] at hsum
      let last : Fin m := ⟨m - 1, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)] at hsum
      have hlast : (C.d 1 0).hom (cycEdgeBasis hm dir last) =
          -(cycSign dir last • ∑ j ∈ Finset.univ.erase last,
            cycSign dir j • (C.d 1 0).hom (cycEdgeBasis hm dir j)) := by
        rw [map_smul] at hsum
        have heq : cycSign dir last • (C.d 1 0).hom (cycEdgeBasis hm dir last) =
            -(∑ j ∈ Finset.univ.erase last,
              cycSign dir j • (C.d 1 0).hom (cycEdgeBasis hm dir j)) := by
          simp_rw [map_smul] at hsum
          exact eq_neg_of_add_eq_zero_left hsum
        have hmul := congrArg (cycSign dir last • ·) heq
        rw [smul_smul, cycSign_mul_self, one_smul, smul_neg] at hmul
        exact hmul
      change (C.d 1 0).hom (cycEdgeBasis hm dir last) ∈ _
      rw [hlast]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_))
      have hj_lt : j.1 < m - 1 := by
        have hne : j.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h); omega
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj_lt⟩, rfl⟩)

/-- `dim Ω_0(cyclicDigraph m dir) = m`. -/
theorem finrank_invariantSubmodule_cyclicDigraph_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (dir : Fin m → Bool) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph hm dir)).invariantSubmodule ℝ 0) = m := by
  rw [← finrank_chainComplex_X_ofNat _ 0]
  simpa using finrank_eq_card_basis (invZeroBasis (isLoopless_cyclicDigraph hm dir))

/-- `dim Ω_1(cyclicDigraph m dir) = m`. -/
theorem finrank_invariantSubmodule_cyclicDigraph_one {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).invariantSubmodule ℝ 1) = m := by
  rw [← finrank_chainComplex_X_ofNat _ 1]
  simpa using finrank_eq_card_basis (cycEdgeBasis hm dir)

/-- `dim Ω_p(cyclicDigraph m dir) = 0` for all `p ≥ 2` when neither triangle nor square. -/
theorem finrank_invariantSubmodule_cyclicDigraph_of_two_le {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {p : ℕ} (hp : 2 ≤ p) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).invariantSubmodule ℝ p) = 0 :=
  have := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns hp)
  Module.finrank_zero_of_subsingleton

private theorem finrank_boundaries_cyclicDigraph_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool) :
    Module.finrank ℝ
      (boundariesSubspace
        (((cyclicDigraph m dir).pathComplex
          (isLoopless_cyclicDigraph (by omega) dir)).chainComplex ℝ) 0) = m - 1 := by
  have hli := (degreeZero_line_det_and_li (isLoopless_cyclicDigraph (by omega) dir)
    (fun k : Fin (m - 1) ↦ cycSign dir ⟨k.1, by omega⟩) (fun k ↦ cycSign_abs dir _)
    (cycB0Vec hm dir) (cycB0Vec_apply hm dir)).2
  rw [boundariesSubspace_def, show (0 : ℤ) + 1 = 1 from rfl, ← cycB0_span hm dir,
    finrank_span_eq_card hli, Fintype.card_fin]

/-- `dim H_0(cyclicDigraph m dir) = 1`. -/
theorem finrank_homology_cyclicDigraph_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).pathHomology ℝ 0) = 1 := by
  have hd := finrank_pathHomology_zero_add_b0
    ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir))
  rw [finrank_invariantSubmodule_cyclicDigraph_zero (by omega) dir,
    finrank_boundaries_cyclicDigraph_zero hm dir] at hd
  omega

/-- `dim H_1(cyclicDigraph m dir) = 1` when neither triangle nor square. -/
theorem finrank_homology_cyclicDigraph_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).pathHomology ℝ 1) = 1 := by
  let P := (cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)
  have hsub2 := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns le_rfl)
  have hB1 : Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) = 0 := by
    have : Subsingleton (boundariesSubspace (P.chainComplex ℝ) 1) := ⟨fun a b ↦ by
      obtain ⟨u, hu⟩ := mem_boundariesSubspace_iff.mp a.2
      obtain ⟨v, hv⟩ := mem_boundariesSubspace_iff.mp b.2
      exact Subtype.ext (by rw [← hu, ← hv, @Subsingleton.elim _ hsub2 u v])⟩
    exact Module.finrank_zero_of_subsingleton
  have hd := finrank_pathHomology_succ_add P 0
  change Module.finrank ℝ (P.invariantSubmodule ℝ 1) =
    Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 1) +
      Module.finrank ℝ (P.pathHomology ℝ 1) +
      Module.finrank ℝ (boundariesSubspace (P.chainComplex ℝ) 0) at hd
  rw [finrank_invariantSubmodule_cyclicDigraph_one hm dir, hB1,
    finrank_boundaries_cyclicDigraph_zero hm dir] at hd
  change Module.finrank ℝ (P.pathHomology ℝ 1) = 1; omega

/-- `dim H_p(cyclicDigraph m dir) = 0` for all `p ≥ 2` when neither triangle nor square. -/
theorem finrank_homology_cyclicDigraph_of_two_le {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) {p : ℕ} (hp : 2 ≤ p) :
    Module.finrank ℝ
      (((cyclicDigraph m dir).pathComplex
        (isLoopless_cyclicDigraph (by omega) dir)).pathHomology ℝ p) = 0 :=
  finrank_pathHomology_eq_zero_of_subsingleton
    (subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns hp))

/-- Euler characteristic `χ(cyclicDigraph m dir) = 0` when neither triangle nor square. -/
theorem eulerChar_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    (((cyclicDigraph m dir).pathComplex
      (isLoopless_cyclicDigraph (by omega) dir)).chainComplex ℝ).eulerChar = 0 := by
  rw [eulerChar_pathComplex_eq_sum _ 1 fun p hp ↦
    subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns hp),
    Finset.sum_range_succ, Finset.sum_range_one,
    finrank_invariantSubmodule_cyclicDigraph_zero (by omega) dir,
    finrank_invariantSubmodule_cyclicDigraph_one hm dir]
  norm_num

/-- Standard Reidemeister torsion of a non-triangle, non-square `m`-vertex cyclic digraph:
`τ(G) = m` (`Torsione.tex`, Example 3.12). -/
theorem pathStdReidemeisterTorsion_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathStdReidemeisterTorsion
      ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)) = m := by
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let hG := isLoopless_cyclicDigraph (by omega : 2 ≤ m) dir
  let P := (cyclicDigraph m dir).pathComplex hG; let C := P.chainComplex ℝ
  let ι := P.stdInnerStructure
  have hsub2 : Subsingleton (C.X 2) := subsingleton_invariantSubmodule_of_eq_bot
    (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns le_rfl)
  have hsubB1 : Subsingleton (LinearMap.range (C.d 2 1).hom) := ⟨fun x y ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := x.2; obtain ⟨v, hv⟩ := y.2; rw [← hu, ← hv, Subsingleton.elim u v]⟩
  have hdeg0 := degreeZero_line_det_and_li hG
    (fun k : Fin (m - 1) ↦ cycSign dir ⟨k.1, by omega⟩) (fun k ↦ cycSign_abs dir _)
    (cycB0Vec hm dir) (cycB0Vec_apply hm dir)
  let b₀ : Module.Basis (Fin (m - 1)) ℝ (LinearMap.range (C.d 1 0).hom) :=
    (Module.Basis.span hdeg0.2).map (LinearEquiv.ofEq _ _ (cycB0_span hm dir))
  have hb₀ : ∀ k : Fin (m - 1), (b₀ k : C.X 0) = cycB0Vec hm dir k := fun k ↦ by
    simp [b₀, Module.Basis.map_apply, Module.Basis.span_apply]
  let s₀ : Fin (m - 1) → C.X 1 := fun k ↦ cycEdgeBasis hm dir ⟨k.1, by omega⟩
  have hs₀ : ∀ k : Fin (m - 1), (C.d 1 0).hom (s₀ k) = b₀ k := fun k ↦
    (hb₀ k).symm
  let harm₀ := constZeroHarmonicBasis hG (finrank_homology_cyclicDigraph_zero hm dir)
  have hmem_harm1 : cycOneCycle hm dir ∈ harmonicSubspace C ι 1 := by
    rw [mem_harmonicSubspace_iff_mem_cycles_and_ortho]
    refine ⟨by rw [mem_cyclesSubspace_iff, boundaryMap_apply]; exact cycOneCycle_boundary hm dir,
      fun b hb ↦ ?_⟩
    obtain ⟨w, rfl⟩ := mem_boundariesSubspace_iff.mp hb
    rw [show w = 0 from @Subsingleton.elim _ hsub2 w 0, map_zero, inner_zero_right_core]
  have hdimH1 : Module.finrank ℝ (harmonicSubspace C ι 1) = 1 := by
    rw [finrank_harmonicSubspace]
    change Module.finrank ℝ (C.homology ((1 : ℕ) : ℤ)) = 1
    rw [finrank_chainComplex_homology_ofNat]
    exact finrank_homology_cyclicDigraph_one hm dir hnt hns
  let harm₁ : Module.Basis (Fin 1) ℝ (harmonicSubspace C ι 1) :=
    unitBasisOfFinrankOne hdimH1 ⟨cycOneCycle hm dir, hmem_harm1⟩ fun h0 ↦ by
      have h1 := cycOneCycle_inner_self hm dir
      have h0' : (cycOneCycle hm dir : C.X 1) = 0 := congrArg Subtype.val h0
      rw [h0', inner_zero_left_core] at h1
      norm_num at h1
  have hharm₁_apply : ∀ k : Fin 1, (harm₁ k).1 = cycOneCycle hm dir := fun k ↦ by
    simp [harm₁, unitBasisOfFinrankOne_apply]
  have hharm₁_orth : Orthonormal ℝ (fun k : Fin 1 ↦
      (EquippedTerm.ofChain (harm₁ k).1 : EquippedTerm ι 1)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      inner_ofChain, hharm₁_apply 0]
    exact cycOneCycle_inner_self hm dir
  have horth_edge : Orthonormal ℝ (fun k : Fin m ↦
      (EquippedTerm.ofChain (cycEdgeBasis hm dir k) : EquippedTerm P.stdInnerStructure 1)) :=
    orthonormal_invOneBasisOfArrows hG _ _ _
  change pathStdReidemeisterTorsion P = m
  rw [pathStdReidemeisterTorsion_of_le_two P
    (fun p hp ↦ subsingleton_invariantSubmodule_of_eq_bot
      (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns (by omega)))
    (finrank_homology_cyclicDigraph_of_two_le hm dir hnt hns le_rfl)
    (by omega : m = (m - 1) + 1) (by omega : m = 0 + 1 + (m - 1)) (rfl : 0 = 0)
    (invZeroBasis hG) (cycEdgeBasis hm dir) (basisEmptyOfSubsingleton hsub2)
    (orthonormal_invZeroBasis hG) horth_edge
    (by rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a)
    harm₀ harm₁
    (orthonormal_constZeroHarmonicBasis hG (finrank_homology_cyclicDigraph_zero hm dir))
    hharm₁_orth
    b₀ (basisEmptyOfSubsingleton hsubB1)
    s₀ hs₀ Fin.elim0 (fun k ↦ Fin.elim0 k)]
  have hdet0 : |(invZeroBasis hG).det
      (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘
        Fin.cast (by omega : m = (m - 1) + 1))| = Real.sqrt m := by
    have hfun : (Fin.append (fun k ↦ (b₀ k : C.X 0)) (fun k ↦ (harm₀ k).1) ∘
        Fin.cast (by omega : m = (m - 1) + 1)) =
        (Fin.append (cycB0Vec hm dir) (fun _ : Fin 1 ↦ constZeroChain hG) ∘
          Fin.cast (by omega : m = (m - 1) + 1)) := funext fun k ↦ by
      simp only [Function.comp_apply]
      by_cases hk : (k : ℕ) < m - 1
      · rw [show Fin.cast (by omega : m = (m - 1) + 1) k = Fin.castAdd 1 ⟨k.1, hk⟩ from
          Fin.ext rfl, Fin.append_left, Fin.append_left, hb₀]
      · rw [show Fin.cast (by omega : m = (m - 1) + 1) k = Fin.natAdd (m - 1) 0 from by
          ext; simp; omega, Fin.append_right, Fin.append_right]
        dsimp only [harm₀]
        rw [constZeroHarmonicBasis_apply]
    rw [hfun]; exact hdeg0.1
  have hdet1 : |(cycEdgeBasis hm dir).det
      (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
        (fun k ↦ (harm₁ k).1)) s₀ ∘ Fin.cast (by omega : m = 0 + 1 + (m - 1)))| =
      (Real.sqrt m)⁻¹ := by
    rw [Module.Basis.det_apply]
    have hmat : (cycEdgeBasis hm dir).toMatrix
        (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
          (fun k ↦ (harm₁ k).1)) s₀ ∘ Fin.cast (by omega : m = 0 + 1 + (m - 1))) =
        Matrix.of fun i j : Fin m ↦
          if j.1 = 0 then (Real.sqrt m)⁻¹ * cycSign dir i else if i.1 + 1 = j.1 then 1 else 0 := by
      ext i j; rw [Module.Basis.toMatrix_apply, Matrix.of_apply]
      by_cases hj : j.1 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        have hvj : (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
            (fun k ↦ (harm₁ k).1)) s₀ ∘ Fin.cast (by omega : m = 0 + 1 + (m - 1))) j =
            cycOneCycle hm dir := by
          simp only [Function.comp_apply]
          rw [show Fin.cast (by omega : m = 0 + 1 + (m - 1)) j =
              Fin.castAdd (m - 1) (0 : Fin (0 + 1)) from by ext; simp [hj],
            Fin.append_left,
            show (0 : Fin (0 + 1)) = Fin.natAdd 0 (0 : Fin 1) from rfl, Fin.append_right,
            hharm₁_apply 0]
        rw [hvj, cycOneCycle_coe, map_smul, map_sum, Finsupp.smul_apply,
          finsupp_finset_sum_apply, smul_eq_mul, Finset.sum_eq_single i]
        · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro k _ hki
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hki.symm, smul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        let k : Fin (m - 1) := ⟨j.1 - 1, by omega⟩
        have hvj : (Fin.append (Fin.append (fun k ↦ (basisEmptyOfSubsingleton hsubB1 k : C.X 1))
            (fun k ↦ (harm₁ k).1)) s₀ ∘ Fin.cast (by omega : m = 0 + 1 + (m - 1))) j = s₀ k := by
          simp only [Function.comp_apply]
          rw [show Fin.cast (by omega : m = 0 + 1 + (m - 1)) j = Fin.natAdd (0 + 1) k from by
            ext; simp [k]; omega, Fin.append_right]
        rw [hvj]
        simp only [s₀, Module.Basis.repr_self, Finsupp.single_apply, k]
        by_cases hij : i.1 + 1 = j.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
            ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            ite_eq_right_iff.mpr fun h ↦
              absurd (by have := congrArg Fin.val h; dsimp at this; omega) hij]
    rw [hmat]; exact abs_det_cycleOneMatrix (cycSign dir) (cycSign_abs dir)
  rw [hdet0, hdet1, inv_inv, Real.mul_self_sqrt hm_rpos.le]
  simp

/-- Standard analytic torsion of a non-triangle, non-square `m`-vertex cyclic digraph:
`T(G) = m`. -/
theorem pathStdAnalyticTorsion_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m) (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathStdAnalyticTorsion
      ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)) = m := by
  rw [← pathStdReidemeisterTorsion_eq_analytic
      (hasBoundedInvariant_cyclicDigraph hm dir hnt hns),
    pathStdReidemeisterTorsion_cyclicDigraph hm dir hnt hns]

/-- Normalized Reidemeister torsion of a non-triangle, non-square `m`-vertex cyclic digraph:
`τ'(G) = m` (`Torsione.tex`, Example 3.12). -/
theorem pathNormReidemeisterTorsion_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathNormReidemeisterTorsion
      ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)) = m := by
  rw [pathNormReidemeisterTorsion_eq_std_mul_prod _ 1 fun _ hp ↦
      subsingleton_invariantSubmodule_of_eq_bot
        (invariantSubmodule_cyclicDigraph_eq_bot_of_two_le hm dir hnt hns hp),
    pathStdReidemeisterTorsion_cyclicDigraph hm dir hnt hns,
    Finset.prod_range_succ, Finset.prod_range_one]
  simp

/-- Normalized analytic torsion of a non-triangle, non-square `m`-vertex cyclic digraph:
`T'(G) = m`. -/
theorem pathNormAnalyticTorsion_cyclicDigraph {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (dir : Fin m → Bool)
    (hnt : ¬ Nonempty ((cyclicDigraph m dir).Iso triangleDigraph))
    (hns : ¬ Nonempty ((cyclicDigraph m dir).Iso squareDigraph)) :
    pathNormAnalyticTorsion
      ((cyclicDigraph m dir).pathComplex (isLoopless_cyclicDigraph (by omega) dir)) = m := by
  rw [← pathNormReidemeisterTorsion_eq_analytic
      (hasBoundedInvariant_cyclicDigraph hm dir hnt hns),
    pathNormReidemeisterTorsion_cyclicDigraph hm dir hnt hns]

end CyclicDigraph

section Pic16Instances

/-- The directed 3-cycle `0 → 1 → 2 → 0` (Fig. `pic16`, left) is not isomorphic to
`triangleDigraph`. -/
theorem cyclic3_not_iso_triangle :
    ¬ Nonempty ((cyclicDigraph 3 (fun _ ↦ true)).Iso triangleDigraph) := by
  rintro ⟨φ⟩
  have h01 : (cyclicDigraph 3 (fun _ ↦ true)).Adj (φ.symm 0) (φ.symm 1) :=
    φ.symm.map_rel_iff.mpr (by simp [triangleDigraph_adj])
  have h12 : (cyclicDigraph 3 (fun _ ↦ true)).Adj (φ.symm 1) (φ.symm 2) :=
    φ.symm.map_rel_iff.mpr (by simp [triangleDigraph_adj])
  have h02 : (cyclicDigraph 3 (fun _ ↦ true)).Adj (φ.symm 0) (φ.symm 2) :=
    φ.symm.map_rel_iff.mpr (by simp [triangleDigraph_adj])
  rcases h01 with ⟨i, ⟨_, h0, h1⟩ | ⟨hf, _, _⟩⟩
  · rcases h12 with ⟨j, ⟨_, h1', h2⟩ | ⟨hf, _, _⟩⟩
    · rcases h02 with ⟨k, ⟨_, h0', h2'⟩ | ⟨hf, _, _⟩⟩
      · have he1 : i.1 = k.1 := h0.symm.trans h0'
        have he2 : (i.1 + 1) % 3 = j.1 := h1.symm.trans h1'
        have he3 : (j.1 + 1) % 3 = (k.1 + 1) % 3 := h2.symm.trans h2'
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at he1 he2 he3
      · simp at hf
    · simp at hf
  · simp at hf

/-- The directed 3-cycle is not isomorphic to `squareDigraph`. -/
theorem cyclic3_not_iso_square :
    ¬ Nonempty ((cyclicDigraph 3 (fun _ ↦ true)).Iso squareDigraph) := by
  rintro ⟨φ⟩
  have h := Fintype.card_congr φ.toEquiv; simp at h

/-- The alternating 4-cycle `0 → 1 ← 2 → 3 ← 0` (Fig. `pic16`, middle) is not isomorphic to
`triangleDigraph`. -/
theorem cyclic4_alt_not_iso_triangle :
    ¬ Nonempty ((cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).Iso triangleDigraph) := by
  rintro ⟨φ⟩
  have h := Fintype.card_congr φ.toEquiv; simp at h

/-- The alternating 4-cycle `0 → 1 ← 2 → 3 ← 0` (Fig. `pic16`, middle) is not isomorphic to
`squareDigraph`. -/
theorem cyclic4_alt_not_iso_square :
    ¬ Nonempty ((cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).Iso squareDigraph) := by
  rintro ⟨φ⟩
  have h01 : (cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).Adj (φ.symm 0) (φ.symm 1) :=
    φ.symm.map_rel_iff.mpr (by simp [squareDigraph_adj])
  have h13 : (cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).Adj (φ.symm 1) (φ.symm 3) :=
    φ.symm.map_rel_iff.mpr (by simp [squareDigraph_adj])
  rcases h01 with ⟨i, ⟨hi, _, h1⟩ | ⟨hi, _, h1⟩⟩ <;>
  rcases h13 with ⟨j, ⟨hj, h1', _⟩ | ⟨hj, h1', _⟩⟩ <;>
  · have hm := h1.symm.trans h1'
    fin_cases i <;> fin_cases j <;> simp at hi hj hm

/-- The alternating 6-cycle `1 → 0 ← 5 → 4 ← 3 → 2 ← 1` (Fig. `pic16`, right) is not isomorphic
to `triangleDigraph`. -/
theorem cyclic6_alt_not_iso_triangle :
    ¬ Nonempty ((cyclicDigraph 6 (fun i ↦ decide (i.1 % 2 = 1))).Iso triangleDigraph) := by
  rintro ⟨φ⟩
  have h := Fintype.card_congr φ.toEquiv; simp at h

/-- The alternating 6-cycle (Fig. `pic16`, right) is not isomorphic to `squareDigraph`. -/
theorem cyclic6_alt_not_iso_square :
    ¬ Nonempty ((cyclicDigraph 6 (fun i ↦ decide (i.1 % 2 = 1))).Iso squareDigraph) := by
  rintro ⟨φ⟩
  have h := Fintype.card_congr φ.toEquiv; simp at h

/-- Standard Reidemeister torsion of the directed 3-cycle equals `3` (Fig. `pic16`, left). -/
theorem pathStdReidemeisterTorsion_cyclic3 :
    pathStdReidemeisterTorsion
      ((cyclicDigraph 3 (fun _ ↦ true)).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun _ ↦ true))) = 3 := by
  simpa using pathStdReidemeisterTorsion_cyclicDigraph (by decide) (fun _ ↦ true)
    cyclic3_not_iso_triangle cyclic3_not_iso_square

/-- Standard analytic torsion of the directed 3-cycle equals `3` (Fig. `pic16`, left). -/
theorem pathStdAnalyticTorsion_cyclic3 :
    pathStdAnalyticTorsion
      ((cyclicDigraph 3 (fun _ ↦ true)).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun _ ↦ true))) = 3 := by
  simpa using pathStdAnalyticTorsion_cyclicDigraph (by decide) (fun _ ↦ true)
    cyclic3_not_iso_triangle cyclic3_not_iso_square

/-- Standard Reidemeister torsion of the alternating 4-cycle equals `4` (Fig. `pic16`, middle). -/
theorem pathStdReidemeisterTorsion_cyclic4_alt :
    pathStdReidemeisterTorsion
      ((cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun i ↦ decide (i.1 % 2 = 0)))) = 4 := by
  simpa using pathStdReidemeisterTorsion_cyclicDigraph (by decide)
    (fun i ↦ decide (i.1 % 2 = 0)) cyclic4_alt_not_iso_triangle cyclic4_alt_not_iso_square

/-- Standard analytic torsion of the alternating 4-cycle equals `4` (Fig. `pic16`, middle). -/
theorem pathStdAnalyticTorsion_cyclic4_alt :
    pathStdAnalyticTorsion
      ((cyclicDigraph 4 (fun i ↦ decide (i.1 % 2 = 0))).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun i ↦ decide (i.1 % 2 = 0)))) = 4 := by
  simpa using pathStdAnalyticTorsion_cyclicDigraph (by decide)
    (fun i ↦ decide (i.1 % 2 = 0)) cyclic4_alt_not_iso_triangle cyclic4_alt_not_iso_square

/-- Standard Reidemeister torsion of the alternating 6-cycle equals `6` (Fig. `pic16`, right). -/
theorem pathStdReidemeisterTorsion_cyclic6_alt :
    pathStdReidemeisterTorsion
      ((cyclicDigraph 6 (fun i ↦ decide (i.1 % 2 = 1))).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun i ↦ decide (i.1 % 2 = 1)))) = 6 := by
  simpa using pathStdReidemeisterTorsion_cyclicDigraph (by decide)
    (fun i ↦ decide (i.1 % 2 = 1)) cyclic6_alt_not_iso_triangle cyclic6_alt_not_iso_square

/-- Standard analytic torsion of the alternating 6-cycle equals `6` (Fig. `pic16`, right). -/
theorem pathStdAnalyticTorsion_cyclic6_alt :
    pathStdAnalyticTorsion
      ((cyclicDigraph 6 (fun i ↦ decide (i.1 % 2 = 1))).pathComplex
        (isLoopless_cyclicDigraph (by decide) (fun i ↦ decide (i.1 % 2 = 1)))) = 6 := by
  simpa using pathStdAnalyticTorsion_cyclicDigraph (by decide)
    (fun i ↦ decide (i.1 % 2 = 1)) cyclic6_alt_not_iso_triangle cyclic6_alt_not_iso_square

end Pic16Instances

end Papers.arxiv_2012_07302

end
