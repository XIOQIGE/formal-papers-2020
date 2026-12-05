module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Alex Alochukwu, "Wiener
   index in graphs with given minimum degree and maximum degree", arXiv:2011.13970,
   https://arxiv.org/abs/2011.13970, DOI: https://doi.org/10.46298/dmtcs.6956. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.PolarityGraph
public import PaperLib.Combinatorics.SimpleGraph.WeightedDistance
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Power Sharpness Construction for $C_4$-Free Graphs

This module formalizes the prime-power sharpness construction and strict mean-distance lower bound
for $C_4$-free graphs with given order, minimum degree $\delta$, and maximum degree $\Delta$ from
`arXiv:2011.13970`, under standard Lean axioms. It joins
$k$ copies of the Erdős–Rényi polarity graph $H_q$ at a non-self-orthogonal vertex to
$\ell - 1$ deleted polarity graphs $H_q'$ ($q = \delta + 1$), verifying connectedness,
$C_4$-freeness, $\Delta$, $\delta$, and the lower bound on $\mu(G)$ for all $k \ge 1, \ell \ge 2$.

## Main declarations

* `Papers.arxiv_2011_13970.SharpnessVert4`, `sharpnessGraph4`, `sharpnessGraph4_def`,
  `sharpnessGraph4_adj_hub_left`, `sharpnessGraph4_adj_left_left`,
  `sharpnessGraph4_adj_hub_right`, `sharpnessGraph4_adj_right_right`,
  `not_sharpnessGraph4_adj_left_some_right`, `instDecidableRelSharpnessGraph4Adj`.
* `Papers.arxiv_2011_13970.card_sharpnessVert4`, `connected_sharpnessGraph4`,
  `free_cycleGraph_four_sharpnessGraph4`, `degree_sharpnessGraph4_hub`,
  `maxDegree_sharpnessGraph4`, `le_minDegree_sharpnessGraph4`,
  `meanDist_sharpnessGraph4_gt`, `theo4_c4Free_sharpness`.

## Source correspondence

Corresponds to `7375_Final_updated.tex`, Section
.

## Formalization Notes

In the proof of , the inequality
$(n - \theta_\Delta + \theta_\delta)(n + \theta_\delta) \le (n - 1)n$ fails when $k = 1$
(where $\theta_\Delta = \theta_\delta + 1$, giving $(n - 1)(n + \theta_\delta) > (n - 1)n$).
The lower bound in `theo4_c4Free_sharpness` holds for all $k \ge 1$ and $\ell \ge 2$ and is proved
directly via a $1$-Lipschitz potential and an exact shifted polynomial identity.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

open SimpleGraph Finset
open scoped LinearAlgebra.Projectivization

/-! ### 3. Prime-Power Sharpness Construction -/

section SharpnessConstruction

/-- Vertex type of `sharpnessGraph4`: hub `none`, `k` punctured copies of $H_q$ (`some (r, x)`),
and `m = ℓ - 1` copies of $H_q'$ (`inr (j, x)`). -/
abbrev SharpnessVert4 (F : Type*) [Field F] (z v₀ : ℙ F (Fin 3 → F)) (k m : ℕ) :=
  Option (Fin k × {x : ℙ F (Fin 3 → F) // x ≠ v₀}) ⊕
    (Fin m × {x : ℙ F (Fin 3 → F) // x ≠ z})

/-- Prime-power $C_4$-free sharpness graph joining `k` copies of `projectivePolarityGraph F` at
`v₀` to a path of `m` copies of `deletedPolarityGraph F z u'.1 v'.1`. -/
def sharpnessGraph4 {F : Type*} [Field F] (z : ℙ F (Fin 3 → F))
    (u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}) (v₀ : ℙ F (Fin 3 → F)) (k m : ℕ) :
    SimpleGraph (SharpnessVert4 F z v₀ k m) where
  Adj a b := match a, b with
    | .inl none, .inl (some (_, x)) => (projectivePolarityGraph F).Adj v₀ x.1
    | .inl (some (_, x)), .inl none => (projectivePolarityGraph F).Adj v₀ x.1
    | .inl (some (r₁, x)), .inl (some (r₂, y)) =>
        r₁ = r₂ ∧ (projectivePolarityGraph F).Adj x.1 y.1
    | .inl none, .inr (j, y) => j.val = 0 ∧ y = u'
    | .inr (j, y), .inl none => j.val = 0 ∧ y = u'
    | .inr (j₁, x), .inr (j₂, y) =>
        (j₁ = j₂ ∧ (deletedPolarityGraph F z u'.1 v'.1).Adj x y) ∨
          (j₁.val + 1 = j₂.val ∧ x = v' ∧ y = u') ∨
          (j₂.val + 1 = j₁.val ∧ x = u' ∧ y = v')
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    rcases a with (_ | ⟨r₁, x⟩) | ⟨j₁, x⟩ <;> rcases b with (_ | ⟨r₂, y⟩) | ⟨j₂, y⟩
    all_goals first | exact h | exact ⟨h.1.symm, h.2.symm⟩ |
      (rcases h with ⟨hj, hadj⟩ | ⟨hj, hx, hy⟩ | ⟨hj, hx, hy⟩ <;>
        [exact .inl ⟨hj.symm, hadj.symm⟩; exact .inr (.inr ⟨hj, hy, hx⟩);
          exact .inr (.inl ⟨hj, hy, hx⟩)])⟩
  loopless := ⟨fun a h ↦ by
    rcases a with (_ | ⟨r, x⟩) | ⟨j, x⟩
    · exact h
    · exact (projectivePolarityGraph F).ne_of_adj h.2 rfl
    · rcases h with ⟨_, hadj⟩ | ⟨hj, _⟩ | ⟨hj, _⟩
      · exact (deletedPolarityGraph F z u'.1 v'.1).ne_of_adj hadj rfl
      · omega
      · omega⟩

/-- Definitional adjacency characterization for `sharpnessGraph4`. -/
theorem sharpnessGraph4_def {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (a b : SharpnessVert4 F z v₀ k m) :
    (sharpnessGraph4 z u' v' v₀ k m).Adj a b ↔
      match a, b with
      | .inl none, .inl (some (_, x)) => (projectivePolarityGraph F).Adj v₀ x.1
      | .inl (some (_, x)), .inl none => (projectivePolarityGraph F).Adj v₀ x.1
      | .inl (some (r₁, x)), .inl (some (r₂, y)) =>
          r₁ = r₂ ∧ (projectivePolarityGraph F).Adj x.1 y.1
      | .inl none, .inr (j, y) => j.val = 0 ∧ y = u'
      | .inr (j, y), .inl none => j.val = 0 ∧ y = u'
      | .inr (j₁, x), .inr (j₂, y) =>
          (j₁ = j₂ ∧ (deletedPolarityGraph F z u'.1 v'.1).Adj x y) ∨
            (j₁.val + 1 = j₂.val ∧ x = v' ∧ y = u') ∨
            (j₂.val + 1 = j₁.val ∧ x = u' ∧ y = v')
      | _, _ => False := Iff.rfl

@[simp, grind =]
theorem sharpnessGraph4_adj_hub_left {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (r : Fin k) (x : {x : ℙ F (Fin 3 → F) // x ≠ v₀}) :
    (sharpnessGraph4 z u' v' v₀ k m).Adj (.inl none) (.inl (some (r, x))) ↔
      (projectivePolarityGraph F).Adj v₀ x.1 := Iff.rfl

@[simp, grind =]
theorem sharpnessGraph4_adj_left_left {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (r₁ r₂ : Fin k) (x y : {x : ℙ F (Fin 3 → F) // x ≠ v₀}) :
    (sharpnessGraph4 z u' v' v₀ k m).Adj (.inl (some (r₁, x))) (.inl (some (r₂, y))) ↔
      r₁ = r₂ ∧ (projectivePolarityGraph F).Adj x.1 y.1 := Iff.rfl

@[simp, grind =]
theorem sharpnessGraph4_adj_hub_right {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (j : Fin m) (y : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    (sharpnessGraph4 z u' v' v₀ k m).Adj (.inl none) (.inr (j, y)) ↔
      j.val = 0 ∧ y = u' := Iff.rfl

@[simp, grind =]
theorem sharpnessGraph4_adj_right_right {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (j₁ j₂ : Fin m) (x y : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    (sharpnessGraph4 z u' v' v₀ k m).Adj (.inr (j₁, x)) (.inr (j₂, y)) ↔
      (j₁ = j₂ ∧ (deletedPolarityGraph F z u'.1 v'.1).Adj x y) ∨
        (j₁.val + 1 = j₂.val ∧ x = v' ∧ y = u') ∨
        (j₂.val + 1 = j₁.val ∧ x = u' ∧ y = v') := Iff.rfl

@[simp]
theorem not_sharpnessGraph4_adj_left_some_right {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    (r : Fin k) (x : {x : ℙ F (Fin 3 → F) // x ≠ v₀}) (j : Fin m)
    (y : {x : ℙ F (Fin 3 → F) // x ≠ z}) :
    ¬ (sharpnessGraph4 z u' v' v₀ k m).Adj (.inl (some (r, x))) (.inr (j, y)) :=
  fun h ↦ h

instance instDecidableRelSharpnessGraph4Adj {F : Type*} [Field F] [DecidableEq F]
    (z : ℙ F (Fin 3 → F)) (u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}) (v₀ : ℙ F (Fin 3 → F))
    (k m : ℕ) : DecidableRel (sharpnessGraph4 z u' v' v₀ k m).Adj := fun a b ↦ by
  rcases a with (_ | ⟨r₁, x⟩) | ⟨j₁, x⟩ <;> rcases b with (_ | ⟨r₂, y⟩) | ⟨j₂, y⟩
  all_goals dsimp only [sharpnessGraph4]; infer_instance

/-- Exact vertex count of `SharpnessVert4 F z v₀ k m`. -/
theorem card_sharpnessVert4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (z v₀ : ℙ F (Fin 3 → F)) (k m : ℕ) :
    Fintype.card (SharpnessVert4 F z v₀ k m) =
      1 + k * ((Fintype.card F) ^ 2 + Fintype.card F) +
        m * ((Fintype.card F) ^ 2 + Fintype.card F) := by
  simp only [SharpnessVert4, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, card_deletedPolarityGraph]
  ring

/-- Connectedness of `sharpnessGraph4` for `3 ≤ Fintype.card F`. -/
theorem connected_sharpnessGraph4 {F : Type*} [Field F] [Fintype F]
    (hF : 3 ≤ Fintype.card F) {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} (v₀ : ℙ F (Fin 3 → F))
    (hz : z.orthogonal z) (hzu : (projectivePolarityGraph F).Adj z u'.1)
    (hzv : (projectivePolarityGraph F).Adj z v'.1) (huv : u'.1 ≠ v'.1)
    {k m : ℕ} :
    (sharpnessGraph4 z u' v' v₀ k m).Connected := by
  let G := sharpnessGraph4 z u' v' v₀ k m; let H := projectivePolarityGraph F
  let H' := deletedPolarityGraph F z u'.1 v'.1
  have hH_conn := connected_projectivePolarityGraph F
  have hH'_conn := connected_deletedPolarityGraph hF hz hzu hzv huv
  have hleft_reach : ∀ (r : Fin k) {u x : ℙ F (Fin 3 → F)} (q : H.Walk u x),
      v₀ ∉ q.support → ∀ (hu : u ≠ v₀) (hx : x ≠ v₀),
      G.Reachable (.inl (some (r, ⟨u, hu⟩))) (.inl (some (r, ⟨x, hx⟩))) := fun r u x q ↦ by
    induction q with
    | nil => intro _ hu hx; rfl
    | @cons a b c hab q' ih =>
      intro hnot hu hx
      have hne_b : b ≠ v₀ := fun hb ↦ hnot (by
        rw [Walk.support_cons, List.mem_cons]; exact Or.inr (hb ▸ q'.start_mem_support))
      have hnot' : v₀ ∉ q'.support := fun hb ↦ hnot (by simp [hb])
      exact (show G.Adj (.inl (some (r, ⟨a, hu⟩))) (.inl (some (r, ⟨b, hne_b⟩)))
        from ⟨rfl, hab⟩).reachable.trans (ih hnot' hne_b hx)
  have hblock_reach : ∀ (j : Fin m) (x y : {x : ℙ F (Fin 3 → F) // x ≠ z}),
      G.Reachable (.inr (j, x)) (.inr (j, y)) := fun j x y ↦ by
    obtain ⟨w⟩ := hH'_conn x y
    let emb : H' →g G := { toFun := fun a ↦ .inr (j, a), map_rel' := fun h ↦ Or.inl ⟨rfl, h⟩ }
    exact (w.map emb).reachable
  have hright_u : ∀ (n : ℕ) (hn : n < m), G.Reachable (.inl none) (.inr (⟨n, hn⟩, u')) := by
    intro n; induction n with
    | zero =>
      intro hn
      exact (show G.Adj (.inl none) ((.inr (⟨0, hn⟩, u') : SharpnessVert4 F z v₀ k m))
        from ⟨rfl, rfl⟩).reachable
    | succ n ih =>
      intro hn; have hn' : n < m := Nat.lt_of_succ_lt hn
      exact (ih hn').trans ((hblock_reach ⟨n, hn'⟩ u' v').trans
        (show G.Adj ((.inr (⟨n, hn'⟩, v') : SharpnessVert4 F z v₀ k m)) (.inr (⟨n + 1, hn⟩, u'))
          from Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)).reachable)
  rw [connected_iff_exists_forall_reachable]; refine ⟨.inl none, fun w ↦ ?_⟩
  rcases w with (_ | ⟨r, ⟨y, hy⟩⟩) | ⟨j, x⟩
  · exact .rfl
  · obtain ⟨p, hp⟩ := (hH_conn v₀ y).exists_isPath
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ b _ hvb q =>
      have hnot : v₀ ∉ q.support := (List.nodup_cons.mp (by simpa using hp.support_nodup)).1
      have hbv : b ≠ v₀ := hvb.ne.symm
      exact (show G.Adj (.inl none) (.inl (some (r, ⟨b, hbv⟩))) from hvb).reachable.trans
        (hleft_reach r q hnot hbv hy)
  · exact (hright_u j.val j.isLt).trans (hblock_reach j u' x)

private def blockIdx4 {F : Type*} [Field F] {z v₀ : ℙ F (Fin 3 → F)} {k m : ℕ} :
    SharpnessVert4 F z v₀ k m → ℕ
  | .inl _ => 0
  | .inr (j, _) => j.val + 1

private lemma blockIdx4_adj_le {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ}
    {a b : SharpnessVert4 F z v₀ k m} (h : (sharpnessGraph4 z u' v' v₀ k m).Adj a b) :
    blockIdx4 a ≤ blockIdx4 b + 1 ∧ blockIdx4 b ≤ blockIdx4 a + 1 := by
  rcases a with u | ⟨j₁, _⟩ <;> rcases b with v | ⟨j₂, _⟩
  · simp [blockIdx4]
  · cases u with
    | none => simp only [sharpnessGraph4_def] at h; rcases h with ⟨hj, _⟩; simp [blockIdx4]; omega
    | some _ => exact absurd h id
  · cases v with
    | none => simp only [sharpnessGraph4_def] at h; rcases h with ⟨hj, _⟩; simp [blockIdx4]; omega
    | some _ => exact absurd h id
  · simp only [sharpnessGraph4_def, blockIdx4] at h ⊢
    rcases h with ⟨rfl, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> omega

private lemma unique_bridge_sharpnessGraph4 {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} {k m : ℕ} {t : ℕ}
    {a₁ b₁ a₂ b₂ : SharpnessVert4 F z v₀ k m}
    (h₁ : (sharpnessGraph4 z u' v' v₀ k m).Adj a₁ b₁)
    (h₂ : (sharpnessGraph4 z u' v' v₀ k m).Adj a₂ b₂)
    (ha₁ : blockIdx4 a₁ = t) (hb₁ : blockIdx4 b₁ = t + 1)
    (ha₂ : blockIdx4 a₂ = t) (hb₂ : blockIdx4 b₂ = t + 1) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have huniq : ∀ {a b : SharpnessVert4 F z v₀ k m},
      (sharpnessGraph4 z u' v' v₀ k m).Adj a b → blockIdx4 a = t → blockIdx4 b = t + 1 →
      (t = 0 ∧ a = .inl none ∧ ∃ hm : 0 < m, b = .inr (⟨0, hm⟩, u')) ∨
      (∃ j : Fin m, t = j.val + 1 ∧ a = .inr (j, v') ∧
        ∃ hj : j.val + 1 < m, b = .inr (⟨j.val + 1, hj⟩, u')) := by
    intro a b h ha hb
    rcases a with u | ⟨j₁, x⟩ <;> rcases b with v | ⟨j₂, y⟩
    · simp [blockIdx4] at ha hb
    · cases u with
      | none =>
        simp only [sharpnessGraph4_def, blockIdx4] at h ha hb
        rcases h with ⟨hj, rfl⟩
        exact Or.inl ⟨ha.symm, rfl, by omega, by congr 2; exact Fin.ext hj⟩
      | some _ => exact absurd h id
    · simp [blockIdx4] at ha hb
    · simp only [sharpnessGraph4_def, blockIdx4] at h ha hb
      rcases h with ⟨rfl, _⟩ | ⟨hj, rfl, rfl⟩ | ⟨hj, _⟩
      · omega
      · exact Or.inr ⟨j₁, ha.symm, rfl, by omega, by congr 2; exact Fin.ext hj.symm⟩
      · omega
  rcases huniq h₁ ha₁ hb₁ with ⟨rfl, rfl, hm, rfl⟩ | ⟨j₁, rfl, rfl, hj₁, rfl⟩ <;>
    rcases huniq h₂ ha₂ hb₂ with ⟨ht, rfl, hm', rfl⟩ | ⟨j₂, ht, rfl, hj₂, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega
  · omega
  · have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj; exact ⟨rfl, rfl⟩

/-- `sharpnessGraph4` is $C_4$-free for all parameters. -/
theorem free_cycleGraph_four_sharpnessGraph4 {F : Type*} [Field F] {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)} (k m : ℕ) :
    (cycleGraph 4).Free (sharpnessGraph4 z u' v' v₀ k m) := by
  rintro ⟨c⟩; let G := sharpnessGraph4 z u' v' v₀ k m; let b : Fin 4 → ℕ := fun i ↦ blockIdx4 (c i)
  have hc_adj : ∀ {i j}, (cycleGraph 4).Adj i j → G.Adj (c i) (c j) :=
    fun {i j} h ↦ c.toHom.map_rel' h
  by_cases hconst : b 0 = b 1 ∧ b 1 = b 2 ∧ b 2 = b 3
  · rcases hconst with ⟨h01, h12, h23⟩
    have hball : ∀ i : Fin 4, b i = b 0 := fun i ↦ by
      fin_cases i <;> [rfl; exact h01.symm; exact (h01.trans h12).symm;
        exact (h01.trans (h12.trans h23)).symm]
    rcases Nat.eq_zero_or_pos (b 0) with hb0 | hbpos
    · have hc_left : ∀ i : Fin 4, ∃ a, c i = .inl a := fun i ↦ by
        have hbi := hball i; rw [hb0] at hbi
        generalize hw : c i = w at hbi ⊢
        rcases w with a | p
        · exact ⟨a, rfl⟩
        · simp [b, blockIdx4, hw] at hbi
      have hsame_r : ∀ i j : Fin 4, ∀ r₁ r₂ x₁ x₂,
          c i = .inl (some (r₁, x₁)) → c j = .inl (some (r₂, x₂)) → r₁ = r₂ := by
        intro i j r₁ r₂ x₁ x₂ hci hcj
        by_cases hij : i = j
        · subst hij; exact congrArg Prod.fst (Option.some.inj (Sum.inl.inj (hci.symm.trans hcj)))
        · by_cases hadj : (cycleGraph 4).Adj i j
          · have hg := hc_adj hadj; rw [hci, hcj] at hg; exact hg.1
          · have htwo : ∃ w₁ w₂ : Fin 4, w₁ ≠ w₂ ∧
                (cycleGraph 4).Adj i w₁ ∧ (cycleGraph 4).Adj w₁ j ∧
                (cycleGraph 4).Adj i w₂ ∧ (cycleGraph 4).Adj w₂ j := by
              fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
                exact absurd (by decide : (cycleGraph 4).Adj _ _) hadj | exact by decide
            obtain ⟨w₁, w₂, hwne, h1a, h1b, h2a, h2b⟩ := htwo
            obtain ⟨a₁, ha₁⟩ := hc_left w₁; obtain ⟨a₂, ha₂⟩ := hc_left w₂
            rcases a₁ with _ | ⟨r₃, x₃⟩
            · cases a₂ with
              | none => exact absurd (ha₁.trans ha₂.symm) (fun h ↦ hwne (c.injective' h))
              | some p =>
                have g1 := hc_adj h2a; have g2 := hc_adj h2b
                rw [hci, ha₂] at g1; rw [ha₂, hcj] at g2; exact g1.1.trans g2.1
            · have g1 := hc_adj h1a; have g2 := hc_adj h1b
              rw [hci, ha₁] at g1; rw [ha₁, hcj] at g2; exact g1.1.trans g2.1
      let π : SharpnessVert4 F z v₀ k m → ℙ F (Fin 3 → F)
        | .inl none => v₀ | .inl (some (_, x)) => x.1 | .inr _ => z
      have hπ_inj : Function.Injective (π ∘ c) := fun i j hij ↦ by
        obtain ⟨a₁, ha₁⟩ := hc_left i; obtain ⟨a₂, ha₂⟩ := hc_left j
        dsimp only [Function.comp_apply] at hij; rw [ha₁, ha₂] at hij
        rcases a₁ with _ | ⟨r₁, x₁⟩ <;> rcases a₂ with _ | ⟨r₂, x₂⟩
        · exact c.injective' (ha₁.trans ha₂.symm)
        · exact absurd hij.symm x₂.2
        · exact absurd hij x₁.2
        · have hr := hsame_r i j r₁ r₂ x₁ x₂ ha₁ ha₂
          have hx : x₁ = x₂ := Subtype.ext hij; subst hr; subst hx
          exact c.injective' (ha₁.trans ha₂.symm)
      refine free_cycleGraph_four_projectivePolarityGraph F ⟨⟨⟨π ∘ c, fun {i j} hadj ↦ ?_⟩, hπ_inj⟩⟩
      have hg := hc_adj hadj; obtain ⟨a₁, ha₁⟩ := hc_left i; obtain ⟨a₂, ha₂⟩ := hc_left j
      dsimp only [Function.comp_apply]; rw [ha₁, ha₂] at hg ⊢
      rcases a₁ with _ | ⟨r₁, x₁⟩ <;> rcases a₂ with _ | ⟨r₂, x₂⟩
      · exact absurd hg id
      · exact hg
      · have hg' : (projectivePolarityGraph F).Adj v₀ x₁.1 := hg
        change (projectivePolarityGraph F).Adj x₁.1 v₀
        exact hg'.symm
      · exact hg.2
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      have hc_right : ∀ i : Fin 4, ∃ (j : Fin m) (x : {x : ℙ F (Fin 3 → F) // x ≠ z}),
          j.val = t ∧ c i = .inr (j, x) := fun i ↦ by
        have hbi := hball i; rw [ht] at hbi
        generalize hw : c i = w at hbi ⊢
        rcases w with _ | ⟨j, x⟩
        · simp [b, blockIdx4, hw] at hbi
        · exact ⟨j, x, by simp only [b, blockIdx4, hw] at hbi; omega, rfl⟩
      let π : Fin 4 → {x : ℙ F (Fin 3 → F) // x ≠ z} := fun i ↦ (hc_right i).choose_spec.choose
      have hπ_inj : Function.Injective π := fun i j hij ↦ by
        obtain ⟨hji, hci⟩ := (hc_right i).choose_spec.choose_spec
        obtain ⟨hjj, hcj⟩ := (hc_right j).choose_spec.choose_spec
        have hjeq : (hc_right i).choose = (hc_right j).choose := Fin.ext (hji.trans hjj.symm)
        have hpair : ((hc_right i).choose, π i) = ((hc_right j).choose, π j) := Prod.ext hjeq hij
        exact c.injective' (hci.trans ((congrArg Sum.inr hpair).trans hcj.symm))
      refine free_cycleGraph_four_deletedPolarityGraph F z u'.1 v'.1
        ⟨⟨⟨π, fun {i j} hadj ↦ ?_⟩, hπ_inj⟩⟩
      obtain ⟨_, hci⟩ := (hc_right i).choose_spec.choose_spec
      obtain ⟨_, hcj⟩ := (hc_right j).choose_spec.choose_spec
      have hg := hc_adj hadj; rw [hci, hcj] at hg
      rcases hg with ⟨_, hadj'⟩ | ⟨hstep, _⟩ | ⟨hstep, _⟩ <;> [exact hadj'; omega; omega]
  · set t := min (min (b 0) (b 1)) (min (b 2) (b 3))
    let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ b i = t
    have ht0 : t ≤ b 0 := by simp only [t]; omega
    have ht1 : t ≤ b 1 := by simp only [t]; omega
    have ht2 : t ≤ b 2 := by simp only [t]; omega
    have ht3 : t ≤ b 3 := by simp only [t]; omega
    have ht_le : ∀ i : Fin 4, t ≤ b i := fun i ↦ by
      fin_cases i <;> [exact ht0; exact ht1; exact ht2; exact ht3]
    have hSne : S.Nonempty := by
      have hex : b 0 = t ∨ b 1 = t ∨ b 2 = t ∨ b 3 = t := by simp only [t]; omega
      rcases hex with h | h | h | h <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hSne_univ : S ≠ Finset.univ := fun hSu ↦ by
      have hmem : ∀ i : Fin 4, i ∈ S := fun i ↦ hSu ▸ Finset.mem_univ i
      have hb_eq : ∀ i : Fin 4, b i = t := fun i ↦ (Finset.mem_filter.mp (hmem i)).2
      exact hconst ⟨(hb_eq 0).trans (hb_eq 1).symm, (hb_eq 1).trans (hb_eq 2).symm,
        (hb_eq 2).trans (hb_eq 3).symm⟩
    have hcut : ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
        ∃ i₁ j₁ i₂ j₂ : Fin 4, (cycleGraph 4).Adj i₁ j₁ ∧ (cycleGraph 4).Adj i₂ j₂ ∧
          i₁ ∈ T ∧ j₁ ∉ T ∧ i₂ ∈ T ∧ j₂ ∉ T ∧ (i₁ ≠ i₂ ∨ j₁ ≠ j₂) := by decide
    obtain ⟨i₁, j₁, i₂, j₂, hadj₁, hadj₂, hi₁, hj₁, hi₂, hj₂, hdiff⟩ := hcut S hSne hSne_univ
    have hb_eq : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → i ∈ S → j ∉ S →
        b i = t ∧ b j = t + 1 := fun {i j} hadj hi hj ↦ by
      have hbi : b i = t := (Finset.mem_filter.mp hi).2
      have hbj_ge : t + 1 ≤ b j := by
        have := ht_le j
        have hne : b j ≠ t := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hadjG := hc_adj hadj
      have hstep := (blockIdx4_adj_le hadjG).2
      change b j ≤ b i + 1 at hstep
      exact ⟨hbi, by omega⟩
    obtain ⟨hbi₁, hbj₁⟩ := hb_eq hadj₁ hi₁ hj₁; obtain ⟨hbi₂, hbj₂⟩ := hb_eq hadj₂ hi₂ hj₂
    obtain ⟨hc_i, hc_j⟩ := unique_bridge_sharpnessGraph4 (hc_adj hadj₁) (hc_adj hadj₂)
      hbi₁ hbj₁ hbi₂ hbj₂
    rcases hdiff with h | h <;> [exact h (c.injective' hc_i); exact h (c.injective' hc_j)]

/-- Exact degree of the hub `inl none` in `sharpnessGraph4`. -/
theorem degree_sharpnessGraph4_hub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {z : ℙ F (Fin 3 → F)} {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)}
    (hv₀ : ¬ v₀.orthogonal v₀) {k m : ℕ} (hm : 1 ≤ m) :
    (sharpnessGraph4 z u' v' v₀ k m).degree (.inl none) = k * (Fintype.card F + 1) + 1 := by
  classical
  let G := sharpnessGraph4 z u' v' v₀ k m; let H := projectivePolarityGraph F
  let embL : {p : Fin k × ℙ F (Fin 3 → F) // p ∈ Finset.univ ×ˢ H.neighborFinset v₀} ↪
      SharpnessVert4 F z v₀ k m :=
    ⟨fun p ↦ .inl (some (p.1.1, ⟨p.1.2,
      fun h ↦ H.ne_of_adj ((mem_neighborFinset H v₀ p.1.2).mp
        (Finset.mem_product.mp p.2).2) h.symm⟩)),
      fun _ _ h ↦ by
        simp only [Sum.inl.injEq, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 h.2)⟩
  let L : Finset (SharpnessVert4 F z v₀ k m) :=
    ((Finset.univ : Finset (Fin k)) ×ˢ H.neighborFinset v₀).attach.map embL
  let z₀ : Fin m := ⟨0, hm⟩
  have hdisj : Disjoint L {.inr (z₀, u')} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_map]; rintro ⟨_, _, h⟩; cases h
  have hnbr : G.neighborFinset (.inl none) = insert (.inr (z₀, u')) L := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
    simp only [Finset.mem_attach, true_and, Subtype.exists, embL]
    rcases w with (_ | ⟨r, x⟩) | ⟨j, y⟩
    · constructor
      · intro h; exact absurd h id
      · rintro (h | ⟨_, _, h⟩) <;> cases h
    · constructor
      · intro h; refine Or.inr ⟨(r, x.1), Finset.mem_product.mpr ⟨Finset.mem_univ r,
          (mem_neighborFinset H v₀ x.1).mpr h⟩, rfl⟩
      · rintro (h | ⟨p, hp, heq⟩)
        · cases h
        · have hx_eq : p.2 = x.1 :=
            congrArg (fun v ↦ match v with | .inl (some (_, y)) => y.1 | _ => v₀) heq
          exact (mem_neighborFinset H v₀ x.1).mp (hx_eq ▸ (Finset.mem_product.mp hp).2)
    · constructor
      · rintro ⟨hj, rfl⟩; exact Or.inl (by simp [z₀, Fin.ext_iff, hj])
      · rintro (h | ⟨_, _, h⟩)
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
  rw [← G.card_neighborFinset_eq_degree, hnbr,
    Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj),
    Finset.card_map, Finset.card_attach, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    H.card_neighborFinset_eq_degree, degree_projectivePolarityGraph_eq_ite]
  simp [hv₀]

private lemma degree_sharpnessGraph4_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {z : ℙ F (Fin 3 → F)} {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)}
    (hv₀ : ¬ v₀.orthogonal v₀) (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u'.1)
    (hzv : (projectivePolarityGraph F).Adj z v'.1) (huv : u'.1 ≠ v'.1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (w : SharpnessVert4 F z v₀ k m) :
    Fintype.card F - 1 ≤ (sharpnessGraph4 z u' v' v₀ k m).degree w ∧
      (sharpnessGraph4 z u' v' v₀ k m).degree w ≤ k * (Fintype.card F + 1) + 1 := by
  classical
  let G := sharpnessGraph4 z u' v' v₀ k m; let H := projectivePolarityGraph F
  let H' := deletedPolarityGraph F z u'.1 v'.1
  have hk1 : Fintype.card F + 1 ≤ k * (Fintype.card F + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hne_uv : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  rcases w with (_ | ⟨r, x⟩) | ⟨j, x⟩
  · have hhub := degree_sharpnessGraph4_hub (z := z) (u' := u') (v' := v') hv₀ (k := k) hm
    change Fintype.card F - 1 ≤ G.degree (.inl none) ∧ G.degree (.inl none) ≤ _
    rw [hhub]; exact ⟨by omega, le_rfl⟩
  · have hdeg : G.degree (.inl (some (r, x))) = (projectivePolarityGraph F).degree x.1 := by
      rw [← G.card_neighborFinset_eq_degree,
        ← (projectivePolarityGraph F).card_neighborFinset_eq_degree]
      refine Finset.card_bij
        (fun a _ ↦ match a with | .inl none => v₀ | .inl (some (_, y)) => y.1 | .inr _ => z)
        (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun y hy ↦ ?_)
      · rw [mem_neighborFinset] at ha ⊢
        change G.Adj (.inl (some (r, x))) a at ha
        rcases a with (_ | ⟨r', y⟩) | ⟨j, y⟩
        · have ha' : (projectivePolarityGraph F).Adj v₀ x.1 := ha
          change (projectivePolarityGraph F).Adj x.1 v₀
          exact ha'.symm
        · exact ha.2
        · exact absurd ha id
      · rw [mem_neighborFinset] at ha₁ ha₂
        change G.Adj (.inl (some (r, x))) a₁ at ha₁; change G.Adj (.inl (some (r, x))) a₂ at ha₂
        rcases a₁ with (_ | ⟨r₁, y₁⟩) | ⟨j₁, y₁⟩ <;> rcases a₂ with (_ | ⟨r₂, y₂⟩) | ⟨j₂, y₂⟩
        · rfl
        · exact absurd heq y₂.2.symm
        · exact absurd ha₂ id
        · exact absurd heq y₁.2
        · simp only [G, sharpnessGraph4_adj_left_left] at ha₁ ha₂
          exact congrArg Sum.inl
            (congrArg some (Prod.ext (ha₁.1.symm.trans ha₂.1) (Subtype.ext heq)))
        · exact absurd ha₂ id
        · exact absurd ha₁ id
        · exact absurd ha₁ id
        · exact absurd ha₁ id
      · rw [mem_neighborFinset] at hy
        by_cases hyv : y = v₀
        · exact ⟨.inl none, (mem_neighborFinset G _ _).mpr (by rw [hyv] at hy; exact hy.symm),
            hyv.symm⟩
        · exact ⟨.inl (some (r, ⟨y, hyv⟩)), (mem_neighborFinset G _ _).mpr ⟨rfl, hy⟩, rfl⟩
    change _ ≤ G.degree (.inl (some (r, x))) ∧ G.degree (.inl (some (r, x))) ≤ _
    rw [hdeg]
    have hlb := card_le_degree_projectivePolarityGraph F x.1
    have hub := degree_projectivePolarityGraph_le_card_add_one F x.1
    omega
  · let f_int : {x : ℙ F (Fin 3 → F) // x ≠ z} ↪ SharpnessVert4 F z v₀ k m :=
      ⟨fun y ↦ .inr (j, y), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
    let S_int : Finset (SharpnessVert4 F z v₀ k m) := (H'.neighborFinset x).map f_int
    have hS_sub : S_int ⊆ G.neighborFinset (.inr (j, x)) := fun a ha ↦ by
      rw [Finset.mem_map] at ha; obtain ⟨y, hy, rfl⟩ := ha
      exact (mem_neighborFinset G _ _).mpr (Or.inl ⟨rfl, (mem_neighborFinset H' x y).mp hy⟩)
    have hlb_deg : H'.degree x ≤ G.degree (.inr (j, x)) := by
      rw [← H'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
        ← Finset.card_map f_int]
      exact Finset.card_le_card hS_sub
    have hlb := (card_sub_one_le_degree_deletedPolarityGraph hz hzu hzv huv x).trans hlb_deg
    let S_br : Finset (SharpnessVert4 F z v₀ k m) :=
      (G.neighborFinset (.inr (j, x))).filter (fun a ↦ ∀ y, a ≠ .inr (j, y))
    have hsplit : G.neighborFinset (.inr (j, x)) ⊆ S_int ∪ S_br := fun a ha ↦ by
      by_cases hsame : ∃ y, a = .inr (j, y)
      · obtain ⟨y, rfl⟩ := hsame
        refine Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨y, (mem_neighborFinset H' x y).mpr ?_, rfl⟩)
        rcases (mem_neighborFinset G _ _).mp ha with ⟨_, h⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;>
          first | exact h | omega
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, fun y h ↦ hsame ⟨y, h⟩⟩)
    have hbr_le1 : S_br.card ≤ 1 ∧ (S_br.card = 1 → x = u' ∨ x = v') := by
      have hcard1 : S_br.card ≤ 1 := Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
        simp only [Finset.mem_filter, mem_neighborFinset, S_br] at ha₁ ha₂
        rcases a₁ with (_ | ⟨r₁, y₁⟩) | ⟨j₁, y₁⟩ <;> rcases a₂ with (_ | ⟨r₂, y₂⟩) | ⟨j₂, y₂⟩
        · rfl
        · exact absurd ha₂.1 id
        · rcases ha₂.1 with ⟨rfl, _⟩ | ⟨hj, hx2, hy2⟩ | ⟨hj, hx2, hy2⟩
          · exact absurd rfl (ha₂.2 y₂)
          · exact absurd (ha₁.1.2.symm.trans hx2) hne_uv
          · have hj0 : j.val = 0 := ha₁.1.1; omega
        · exact absurd ha₁.1 id
        · exact absurd ha₁.1 id
        · exact absurd ha₁.1 id
        · rcases ha₁.1 with ⟨rfl, _⟩ | ⟨hj, hx1, hy1⟩ | ⟨hj, hx1, hy1⟩
          · exact absurd rfl (ha₁.2 y₁)
          · exact absurd (ha₂.1.2.symm.trans hx1) hne_uv
          · have hj0 : j.val = 0 := ha₂.1.1; omega
        · exact absurd ha₂.1 id
        · have ha₁' : (j = j₁ ∧ H'.Adj x y₁) ∨ (j.val + 1 = j₁.val ∧ x = v' ∧ y₁ = u') ∨
              (j₁.val + 1 = j.val ∧ x = u' ∧ y₁ = v') := ha₁.1
          have ha₂' : (j = j₂ ∧ H'.Adj x y₂) ∨ (j.val + 1 = j₂.val ∧ x = v' ∧ y₂ = u') ∨
              (j₂.val + 1 = j.val ∧ x = u' ∧ y₂ = v') := ha₂.1
          rcases ha₁' with ⟨hj₁e, _⟩ | ⟨hj₁, hx₁, hy₁⟩ | ⟨hj₁, hx₁, hy₁⟩ <;>
            rcases ha₂' with ⟨hj₂e, _⟩ | ⟨hj₂, hx₂, hy₂⟩ | ⟨hj₂, hx₂, hy₂⟩
          · exact absurd hj₁e (fun h ↦ ha₁.2 y₁ (by rw [h]))
          · exact absurd hj₁e (fun h ↦ ha₁.2 y₁ (by rw [h]))
          · exact absurd hj₁e (fun h ↦ ha₁.2 y₁ (by rw [h]))
          · exact absurd hj₂e (fun h ↦ ha₂.2 y₂ (by rw [h]))
          · exact congrArg Sum.inr (Prod.ext (Fin.ext (hj₁.symm.trans hj₂)) (hy₁.trans hy₂.symm))
          · exact absurd (hx₁.symm.trans hx₂) hne_uv.symm
          · exact absurd hj₂e (fun h ↦ ha₂.2 y₂ (by rw [h]))
          · exact absurd (hx₁.symm.trans hx₂) hne_uv
          · exact congrArg Sum.inr
              (Prod.ext (Fin.ext (Nat.add_right_cancel (hj₁.trans hj₂.symm))) (hy₁.trans hy₂.symm))
      refine ⟨hcard1, fun h1 ↦ ?_⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S_br.card)
      simp only [Finset.mem_filter, mem_neighborFinset, S_br] at ha
      rcases a with (_ | ⟨r, y⟩) | ⟨j', y⟩
      · exact Or.inl ha.1.2
      · exact absurd ha.1 id
      · rcases ha.1 with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact absurd rfl (ha.2 y)
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hcard_le : G.degree (.inr (j, x)) ≤ H'.degree x + S_br.card := by
      rw [← G.card_neighborFinset_eq_degree, ← H'.card_neighborFinset_eq_degree]
      calc (G.neighborFinset (.inr (j, x))).card ≤ (S_int ∪ S_br).card := Finset.card_le_card hsplit
        _ ≤ S_int.card + S_br.card := Finset.card_union_le _ _
        _ = H'.degree x + S_br.card := by rw [Finset.card_map, H'.card_neighborFinset_eq_degree]
    have hub_deg : G.degree (.inr (j, x)) ≤ Fintype.card F + 1 := by
      rcases Nat.eq_zero_or_pos S_br.card with h0 | hpos
      · have hH'le : H'.degree x ≤ (projectivePolarityGraph F).degree x.1 := by
          rw [← H'.card_neighborFinset_eq_degree,
            ← (projectivePolarityGraph F).card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val (fun y hy ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h)
          rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢; exact (deletedPolarityGraph_adj.mp hy).1
        have hub := degree_projectivePolarityGraph_le_card_add_one F x.1; omega
      · have h1 : S_br.card = 1 := by omega
        rcases hbr_le1.2 h1 with rfl | rfl
        · rw [degree_deletedPolarityGraph_eq_card_of_adj hz hzu hzv hzu] at hcard_le; omega
        · rw [degree_deletedPolarityGraph_eq_card_of_adj hz hzu hzv hzv] at hcard_le; omega
    exact ⟨hlb, by dsimp only [G] at *; omega⟩

/-- Exact maximum degree of `sharpnessGraph4`. -/
theorem maxDegree_sharpnessGraph4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {z : ℙ F (Fin 3 → F)} {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)}
    (hv₀ : ¬ v₀.orthogonal v₀) (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u'.1)
    (hzv : (projectivePolarityGraph F).Adj z v'.1) (huv : u'.1 ≠ v'.1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (sharpnessGraph4 z u' v' v₀ k m).maxDegree = k * (Fintype.card F + 1) + 1 := by
  refine le_antisymm ((sharpnessGraph4 z u' v' v₀ k m).maxDegree_le_of_forall_degree_le _
    fun w ↦ (degree_sharpnessGraph4_bounds hv₀ hz hzu hzv huv hk hm w).2) ?_
  rw [← degree_sharpnessGraph4_hub (z := z) (u' := u') (v' := v') hv₀ (k := k) hm]
  exact (sharpnessGraph4 z u' v' v₀ k m).degree_le_maxDegree (.inl none)

/-- Minimum degree lower bound `Fintype.card F - 1 ≤ minDegree` for `sharpnessGraph4`. -/
theorem le_minDegree_sharpnessGraph4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {z : ℙ F (Fin 3 → F)} {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} {v₀ : ℙ F (Fin 3 → F)}
    (hv₀ : ¬ v₀.orthogonal v₀) (hz : z.orthogonal z)
    (hzu : (projectivePolarityGraph F).Adj z u'.1)
    (hzv : (projectivePolarityGraph F).Adj z v'.1) (huv : u'.1 ≠ v'.1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Fintype.card F - 1 ≤ (sharpnessGraph4 z u' v' v₀ k m).minDegree :=
  (sharpnessGraph4 z u' v' v₀ k m).le_minDegree_of_forall_le_degree _
    fun w ↦ (degree_sharpnessGraph4_bounds hv₀ hz hzu hzv huv hk hm w).1

private lemma sum_strict_lt_one (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if i < j then 1 else 0) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    have hlt : ∀ i ∈ Finset.range m, (if i < m then 1 else 0) = 1 := fun i hi ↦
      by simp [Finset.mem_range.mp hi]
    have htail : ∑ j ∈ Finset.range m, (if m < j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [Nat.not_lt.mpr (Finset.mem_range.mp hj).le]
    simp only [Nat.lt_irrefl, ↓reduceIte, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hlt, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, htail, add_zero, mul_add, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma sum_strict_lt_diff (m : ℕ) :
    6 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (if i < j then j - i else 0) =
      (m - 1) * m * (m + 1) := by
  have hrow : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      have hcongr : ∀ i ∈ Finset.range n, n + 1 - i = (n - i) + 1 := fun i hi ↦ by
        have := Finset.mem_range.mp hi; omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]; linarith
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    have hlt : ∀ i ∈ Finset.range m, (if i < m then m - i else 0) = m - i := fun i hi ↦
      by simp [Finset.mem_range.mp hi]
    have htail : ∑ j ∈ Finset.range m, (if m < j then j - m else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [Nat.not_lt.mpr (Finset.mem_range.mp hj).le]
    simp only [Nat.lt_irrefl, ↓reduceIte, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hlt, htail, add_zero, mul_add, ih]
    have hr := hrow m
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢; nlinarith

/-- Strict mean-distance lower bound for `sharpnessGraph4` for all `k ≥ 1`, `m ≥ 1`, `q ≥ 4`. -/
theorem meanDist_sharpnessGraph4_gt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : 4 ≤ Fintype.card F) {z : ℙ F (Fin 3 → F)}
    {u' v' : {x : ℙ F (Fin 3 → F) // x ≠ z}} (v₀ : ℙ F (Fin 3 → F))
    (hz : z.orthogonal z) (hzu : (projectivePolarityGraph F).Adj z u'.1)
    (hzv : (projectivePolarityGraph F).Adj z v'.1) (huv : u'.1 ≠ v'.1)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    let q : ℝ := Fintype.card F
    let θδ : ℝ := q ^ 2 + q
    let θΔ : ℝ := (k : ℝ) * θδ + 1
    let n : ℝ := θΔ + (m : ℝ) * θδ
    let M : ℝ := n - θΔ + θδ
    (5 / 3 : ℝ) * (M * (M - 1) / (n * (n - 1))) * ((n + 2 * θΔ) / θδ) - 13 <
      (sharpnessGraph4 z u' v' v₀ k m).meanDist := by
  classical
  let G := sharpnessGraph4 z u' v' v₀ k m; let H' := deletedPolarityGraph F z u'.1 v'.1
  have hF3 : 3 ≤ Fintype.card F := by omega
  have hG_conn := connected_sharpnessGraph4 hF3 v₀ hz hzu hzv huv (k := k) (m := m)
  have hH'_conn := connected_deletedPolarityGraph hF3 hz hzu hzv huv
  have huv4 : 4 ≤ H'.dist u' v' := le_dist_deletedPolarityGraph_u_v hF3 hz hzu hzv huv
  let φ : SharpnessVert4 F z v₀ k m → ℝ := fun
    | .inl _ => 0
    | .inr (j, x) => 5 * (j.val : ℝ) + min 4 (H'.dist u' x : ℝ)
  have hLip_step : ∀ {a b}, G.Adj a b → φ b ≤ φ a + 1 := fun {a b} hab ↦ by
    rcases a with (_ | ⟨r₁, x₁⟩) | ⟨j₁, x₁⟩ <;> rcases b with (_ | ⟨r₂, x₂⟩) | ⟨j₂, x₂⟩
    · exact absurd hab id
    · change 0 ≤ (0 : ℝ) + 1; linarith
    · rcases hab with ⟨hj, hy⟩
      change 5 * (j₂.val : ℝ) + min 4 (H'.dist u' x₂ : ℝ) ≤ (0 : ℝ) + 1
      rw [hj, hy]; simp [SimpleGraph.dist_self]
    · change 0 ≤ (0 : ℝ) + 1; linarith
    · change 0 ≤ (0 : ℝ) + 1; linarith
    · exact absurd hab id
    · change 0 ≤ 5 * (j₁.val : ℝ) + min 4 (H'.dist u' x₁ : ℝ) + 1
      have h0 : 0 ≤ (j₁.val : ℝ) := Nat.cast_nonneg _
      have hm0 : 0 ≤ min (4 : ℝ) (H'.dist u' x₁ : ℝ) := le_min (by norm_num) (Nat.cast_nonneg _)
      linarith
    · exact absurd hab id
    · change 5 * (j₂.val : ℝ) + min 4 (H'.dist u' x₂ : ℝ) ≤
        5 * (j₁.val : ℝ) + min 4 (H'.dist u' x₁ : ℝ) + 1
      rcases hab with ⟨hj, hadj⟩ | ⟨hj, hx1, hy2⟩ | ⟨hj, hx1, hy2⟩
      · subst hj
        have htri : H'.dist u' x₂ ≤ H'.dist u' x₁ + H'.dist x₁ x₂ := hH'_conn.dist_triangle
        rw [dist_eq_one_iff_adj.mpr hadj] at htri
        have hmin : min (4 : ℝ) (H'.dist u' x₂ : ℝ) ≤ min (4 : ℝ) (H'.dist u' x₁ : ℝ) + 1 := by
          rcases le_total (4 : ℝ) (H'.dist u' x₁ : ℝ) with h | h
          · simp [min_eq_left h]
          · have htr : (H'.dist u' x₂ : ℝ) ≤ (H'.dist u' x₁ : ℝ) + 1 := by exact_mod_cast htri
            exact min_le_of_right_le (by linarith [min_eq_right h])
        linarith
      · rw [hx1, hy2]
        have h4 : (4 : ℝ) ≤ (H'.dist u' v' : ℝ) := by exact_mod_cast huv4
        have hstep : (j₂.val : ℝ) = (j₁.val : ℝ) + 1 := by exact_mod_cast hj.symm
        simp [SimpleGraph.dist_self, min_eq_left h4, hstep]; linarith
      · rw [hx1, hy2]
        have h4 : (4 : ℝ) ≤ (H'.dist u' v' : ℝ) := by exact_mod_cast huv4
        have hstep : (j₁.val : ℝ) = (j₂.val : ℝ) + 1 := by exact_mod_cast hj.symm
        simp [SimpleGraph.dist_self, min_eq_left h4, hstep]; linarith
  have hLip : ∀ a b, φ b - φ a ≤ (G.dist a b : ℝ) := fun a b ↦ by
    obtain ⟨w, hw⟩ := hG_conn.exists_walk_length_eq_dist a b
    have hwalk : ∀ {x y} (p : G.Walk x y), φ y - φ x ≤ (p.length : ℝ) := by
      intro x y p; induction p with
      | nil => simp
      | @cons u v z huv _ ih =>
        have hstep := hLip_step huv; rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    simpa [hw] using hwalk w
  let V₁ := Option (Fin k × {x : ℙ F (Fin 3 → F) // x ≠ v₀})
  let V₂ := {x : ℙ F (Fin 3 → F) // x ≠ z}
  have hV₁_card : (Fintype.card V₁ : ℝ) =
      (k : ℝ) * ((Fintype.card F : ℝ) ^ 2 + Fintype.card F) + 1 := by
    simp only [V₁, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      card_deletedPolarityGraph]; push_cast; ring
  have hV₂_card : (Fintype.card V₂ : ℝ) = (Fintype.card F : ℝ) ^ 2 + Fintype.card F := by
    simp only [V₂, card_deletedPolarityGraph]; push_cast; ring
  set θδ : ℝ := (Fintype.card F : ℝ) ^ 2 + Fintype.card F
  set θΔ : ℝ := (k : ℝ) * θδ + 1; set n : ℝ := θΔ + (m : ℝ) * θδ
  have hcard_tot : (Fintype.card (SharpnessVert4 F z v₀ k m) : ℝ) = n := by
    rw [card_sharpnessVert4]; push_cast; dsimp only [n, θΔ, θδ]; ring
  have hcross : 5 * θΔ * θδ * (m : ℝ) * ((m : ℝ) - 1) ≤
      (∑ a : V₁, ∑ p : Fin m × V₂, (G.dist (.inl a) (.inr p) : ℝ)) +
      (∑ p : Fin m × V₂, ∑ a : V₁, (G.dist (.inr p) (.inl a) : ℝ)) := by
    have hpt : ∀ (a : V₁) (j : Fin m) (y : V₂),
        5 * (j.val : ℝ) ≤ (G.dist (.inl a) (.inr (j, y)) : ℝ) := fun a j y ↦ by
      have := hLip (.inl a) (.inr (j, y))
      have hm0 : 0 ≤ min (4 : ℝ) (H'.dist u' y : ℝ) := le_min (by norm_num) (Nat.cast_nonneg _)
      dsimp only [φ] at this; linarith
    have hs1 : (m : ℝ) * ((m : ℝ) - 1) / 2 * (5 * θΔ * θδ) ≤
        ∑ a : V₁, ∑ p : Fin m × V₂, (G.dist (.inl a) (.inr p) : ℝ) := by
      have hsumj : 2 * ∑ j : Fin m, (j.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℝ)) m]
        have hcast : ((2 * ∑ i ∈ Finset.range m, i : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two m)
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at hcast
        simp only [Nat.cast_ofNat] at hcast; linarith
      calc (m : ℝ) * ((m : ℝ) - 1) / 2 * (5 * θΔ * θδ)
          = ∑ _a : V₁, ∑ j : Fin m, ∑ _y : V₂, (5 * (j.val : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV₁_card, hV₂_card,
                ← Finset.mul_sum]
              rw [show ∑ i : Fin m, (i.val : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 by
                linarith only [hsumj]]
              ring
        _ ≤ ∑ a : V₁, ∑ p : Fin m × V₂, (G.dist (.inl a) (.inr p) : ℝ) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [Fintype.sum_prod_type]
              exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun y _ ↦ hpt a j y
    have hs2 : ∑ p : Fin m × V₂, ∑ a : V₁, (G.dist (.inr p) (.inl a) : ℝ) =
        ∑ a : V₁, ∑ p : Fin m × V₂, (G.dist (.inl a) (.inr p) : ℝ) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [SimpleGraph.dist_comm]
    linarith only [hs1, hs2]
  have hrr : (5 / 3 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) * θδ ^ 2 -
        4 * (m : ℝ) * ((m : ℝ) - 1) * θδ ^ 2 ≤
      ∑ p : Fin m × V₂, ∑ q : Fin m × V₂, (G.dist (.inr p) (.inr q) : ℝ) := by
    let g : ℕ → ℕ → ℝ := fun a b ↦ 5 * ((b : ℝ) - (a : ℝ)) - 4
    let f : Fin m → Fin m → ℝ := fun i j ↦
      (if i.val < j.val then g i.val j.val else 0) + (if j.val < i.val then g j.val i.val else 0)
    have hpair : ∀ i j : Fin m, θδ ^ 2 * f i j ≤
        ∑ x : V₂, ∑ y : V₂, (G.dist (.inr (i, x)) (.inr (j, y)) : ℝ) := fun i j ↦ by
      have h1 : ∀ {a b : Fin m}, a.val < b.val → ∀ x y : V₂,
          g a.val b.val ≤ (G.dist (.inr (a, x)) (.inr (b, y)) : ℝ) := fun {a b} hab' x y ↦ by
        have := hLip (.inr (a, x)) (.inr (b, y))
        have hx4 : min (4 : ℝ) (H'.dist u' x : ℝ) ≤ 4 := min_le_left _ _
        have hy0 : 0 ≤ min (4 : ℝ) (H'.dist u' y : ℝ) := le_min (by norm_num) (Nat.cast_nonneg _)
        dsimp only [φ, g] at this ⊢; linarith
      dsimp only [f]
      by_cases hij : i.val < j.val
      · have hji : ¬ (j.val < i.val) := by omega
        simp only [hij, ↓reduceIte, hji, add_zero]
        calc θδ ^ 2 * g i.val j.val = ∑ _x : V₂, ∑ _y : V₂, g i.val j.val := by
              simp [hV₂_card, sq]; ring
          _ ≤ ∑ x : V₂, ∑ y : V₂, (G.dist (.inr (i, x)) (.inr (j, y)) : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ h1 hij x y
      · by_cases hji : j.val < i.val
        · simp only [hij, ↓reduceIte, hji, zero_add]
          calc θδ ^ 2 * g j.val i.val = ∑ _x : V₂, ∑ _y : V₂, g j.val i.val := by
                simp [hV₂_card, sq]; ring
            _ ≤ ∑ x : V₂, ∑ y : V₂, (G.dist (.inr (i, x)) (.inr (j, y)) : ℝ) :=
                Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
                  rw [SimpleGraph.dist_comm]; exact h1 hji y x
        · simp only [hij, ↓reduceIte, hji, add_zero, mul_zero]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_f : ∑ i : Fin m, ∑ j : Fin m, f i j =
        (5 / 3 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) - 4 * (m : ℝ) * ((m : ℝ) - 1) := by
      have hsym : ∑ i : Fin m, ∑ j : Fin m, (if j.val < i.val then g j.val i.val else 0) =
          ∑ i : Fin m, ∑ j : Fin m, (if i.val < j.val then g i.val j.val else 0) :=
        Finset.sum_comm
      have hdoub : ∑ i : Fin m, ∑ j : Fin m, f i j =
          2 * ∑ i : Fin m, ∑ j : Fin m, (if i.val < j.val then g i.val j.val else 0) := by
        simp only [f, Finset.sum_add_distrib, hsym]; ring
      have hsplit : ∑ i : Fin m, ∑ j : Fin m, (if i.val < j.val then g i.val j.val else 0) =
          5 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((if i < j then j - i else 0 : ℕ) : ℝ) -
          4 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((if i < j then 1 else 0 : ℕ) : ℝ) := by
        have hpt : ∀ i j : Fin m, (if i.val < j.val then g i.val j.val else 0) =
            5 * ((if i.val < j.val then j.val - i.val else 0 : ℕ) : ℝ) -
            4 * ((if i.val < j.val then 1 else 0 : ℕ) : ℝ) := fun i j ↦ by
          by_cases h : i.val < j.val
          · simp only [h, ↓reduceIte, g, Nat.cast_sub h.le]; ring
          · simp [h]
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1
          rw [Fin.sum_univ_eq_sum_range
            (fun a ↦ ∑ b : Fin m, ((if a < b.val then b.val - a else 0 : ℕ) : ℝ)) m]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Fin.sum_univ_eq_sum_range (fun b ↦ ((if i < b then b - i else 0 : ℕ) : ℝ)) m
        · congr 1
          rw [Fin.sum_univ_eq_sum_range
            (fun a ↦ ∑ b : Fin m, ((if a < b.val then 1 else 0 : ℕ) : ℝ)) m]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Fin.sum_univ_eq_sum_range (fun b ↦ ((if i < b then 1 else 0 : ℕ) : ℝ)) m
      have h1_r : 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((if i < j then 1 else 0 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hcast : ((2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (if i < j then 1 else 0) : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast sum_strict_lt_one m
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
          Nat.cast_sub hm, Nat.cast_one] at hcast
        exact hcast
      have h2_r : 6 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((if i < j then j - i else 0 : ℕ) : ℝ) =
          ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) := by
        have hcast : ((6 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (if i < j then j - i else 0) : ℕ) : ℝ) = (((m - 1) * m * (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast sum_strict_lt_diff m
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one,
          Nat.cast_add] at hcast
        exact hcast
      linarith only [hdoub, hsplit, h1_r, h2_r]
    calc (5 / 3 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) * θδ ^ 2 -
          4 * (m : ℝ) * ((m : ℝ) - 1) * θδ ^ 2
        = ∑ i : Fin m, ∑ j : Fin m, θδ ^ 2 * f i j := by
            simp_rw [← Finset.mul_sum]; rw [hsum_f]; ring
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ x : V₂, ∑ y : V₂, (G.dist (.inr (i, x)) (.inr (j, y)) : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = ∑ i : Fin m, ∑ x : V₂, ∑ j : Fin m, ∑ y : V₂, (G.dist (.inr (i, x)) (.inr (j, y)) : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin m × V₂, ∑ q : Fin m × V₂, (G.dist (.inr p) (.inr q) : ℝ) := by
            simp_rw [Fintype.sum_prod_type]
  have hdist_lb : 5 * (m : ℝ) * ((m : ℝ) - 1) * θΔ * θδ +
      (5 / 3 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) * θδ ^ 2 -
      4 * (m : ℝ) * ((m : ℝ) - 1) * θδ ^ 2 ≤ ∑ a : SharpnessVert4 F z v₀ k m,
        ∑ b : SharpnessVert4 F z v₀ k m, (G.dist a b : ℝ) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have h0 : 0 ≤ ∑ a : V₁, ∑ b : V₁, (G.dist (.inl a) (.inl b) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith only [hcross, hrr, h0]
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq4 : (4 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hF
  have hθδ_20 : (20 : ℝ) ≤ θδ := by
    nlinarith only [hq4, show θδ = (Fintype.card F : ℝ) ^ 2 + Fintype.card F from rfl]
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hθΔ_ge : θδ + 1 ≤ θΔ := by
    nlinarith only [hk1_r, hθδ_20, show θΔ = (k : ℝ) * θδ + 1 from rfl]
  set m₀ : ℝ := (m : ℝ) - 1; set t₀ : ℝ := θδ - 20; set d : ℝ := θΔ - θδ - 1
  have hm₀ : 0 ≤ m₀ := by linarith only [hm1_r]
  have ht₀ : 0 ≤ t₀ := by linarith only [hθδ_20]
  have hd : 0 ≤ d := by linarith only [hθΔ_ge]
  set lb : ℝ := 5 * (m : ℝ) * ((m : ℝ) - 1) * θΔ * θδ +
    (5 / 3 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1) * θδ ^ 2 -
    4 * (m : ℝ) * ((m : ℝ) - 1) * θδ ^ 2
  set M : ℝ := n - θΔ + θδ; set ub : ℝ := (5 / 3 : ℝ) * (M * (M - 1) / θδ) * (n + 2 * θΔ)
  have hpoly : 3 * (13 * n * (n - 1) + lb - ub) =
      31590 + 1989 * d + 39 * d ^ 2 + 3098 * t₀ + 96 * t₀ * d + 76 * t₀ ^ 2 +
      28095 * m₀ + 675 * m₀ * d + 2784 * m₀ * t₀ + 33 * m₀ * t₀ * d + 69 * m₀ * t₀ ^ 2 +
      6900 * m₀ ^ 2 + 685 * m₀ ^ 2 * t₀ + 17 * m₀ ^ 2 * t₀ ^ 2 := by
    have hm_eq : (m : ℝ) = m₀ + 1 := by ring
    have hθδ_eq : θδ = t₀ + 20 := by ring
    have hθΔ_eq : θΔ = t₀ + d + 21 := by ring
    have ht20_ne : t₀ + 20 ≠ 0 := by linarith only [ht₀]
    dsimp only [lb, ub, M, n]; rw [hm_eq, hθδ_eq, hθΔ_eq]; field_simp [ht20_ne]; ring
  have hpos_diff : ub - 13 * n * (n - 1) < lb := by
    have hpos3 : 0 < 3 * (13 * n * (n - 1) + lb - ub) := by rw [hpoly]; positivity
    linarith only [hpos3]
  have hn_gt1 : (1 : ℝ) < n := by
    nlinarith only [hm1_r, hθδ_20, hθΔ_ge, show n = θΔ + (m : ℝ) * θδ from rfl]
  have hden_pos : 0 < n * (n - 1) := mul_pos (by linarith only [hn_gt1]) (by linarith only [hn_gt1])
  dsimp only; rw [meanDist_eq_sum_univ_div, hcard_tot]
  rw [show (5 / 3 : ℝ) * ((n - θΔ + θδ) * (n - θΔ + θδ - 1) / (n * (n - 1))) *
      ((n + 2 * θΔ) / θδ) - 13 = (ub - 13 * n * (n - 1)) / (n * (n - 1)) by
    dsimp only [ub, M]; have hn_ne : n * (n - 1) ≠ 0 := hden_pos.ne'
    have hθ_ne : θδ ≠ 0 := by linarith only [hθδ_20]
    field_simp [hn_ne, hθ_ne]]
  exact div_lt_div_of_pos_right (lt_of_lt_of_le hpos_diff hdist_lb) hden_pos

/-- **Sharpness of the $C_4$-free upper bound**: for every prime power `q = δ + 1`
with `δ ≥ 3`, every `Δ` with `0 < Δ - 1` and `(δ + 2) ∣ (Δ - 1)`, and every `n` with
`0 < n - (Δ - 1) * (δ + 1) - 1` and `(δ + 1) * (δ + 2) ∣ (n - (Δ - 1) * (δ + 1) - 1)`,
there exists a connected $C_4$-free graph on `Fin n` with `G.maxDegree = Δ`, `δ ≤ G.minDegree`,
and `G.meanDist > (5 / 3) * (M * (M - 1) / (n * (n - 1))) * ((n + 2 * θ_Δ) / θ_δ) - 13`. -/
theorem theo4_c4Free_sharpness {δ Δ n : ℕ} (hδ : 3 ≤ δ) (hq : IsPrimePow (δ + 1))
    (hΔpos : 0 < Δ - 1) (hΔdvd : (δ + 2) ∣ (Δ - 1))
    (hnpos : 0 < n - (Δ - 1) * (δ + 1) - 1)
    (hndvd : (δ + 1) * (δ + 2) ∣ (n - (Δ - 1) * (δ + 1) - 1)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (cycleGraph 4).Free G ∧ G.maxDegree = Δ ∧ δ ≤ G.minDegree ∧
      let θΔ : ℝ := ((Δ : ℝ) - 1) * ((δ : ℝ) + 1) + 1
      let θδ : ℝ := ((δ : ℝ) + 2) * ((δ : ℝ) + 1)
      let M : ℝ := (n : ℝ) - θΔ + θδ
      (5 / 3 : ℝ) * (M * (M - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (((n : ℝ) + 2 * θΔ) / θδ) - 13 < G.meanDist := by
  classical
  rcases (isPrimePow_nat_iff (δ + 1)).mp hq with ⟨p, r, hp, hr, hqr⟩
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r; let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = δ + 1 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr.ne', hqr]
  have hF4 : 4 ≤ Fintype.card F := by omega
  obtain ⟨z, hz⟩ := exists_self_orthogonal_fin_three F
  obtain ⟨v₀, hv₀⟩ := exists_not_self_orthogonal_fin_three F
  have hdegz : ((projectivePolarityGraph F).neighborFinset z).card = δ + 1 := by
    rw [(projectivePolarityGraph F).card_neighborFinset_eq_degree]
    simp [degree_projectivePolarityGraph_eq_ite, hz, hcardF]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega :
    1 < ((projectivePolarityGraph F).neighborFinset z).card)
  rw [mem_neighborFinset] at hu hv
  let u' : {x : ℙ F (Fin 3 → F) // x ≠ z} := ⟨u, hu.ne.symm⟩
  let v' : {x : ℙ F (Fin 3 → F) // x ≠ z} := ⟨v, hv.ne.symm⟩
  let k := (Δ - 1) / (δ + 2); let m := (n - (Δ - 1) * (δ + 1) - 1) / ((δ + 1) * (δ + 2))
  have hk_mul : k * (δ + 2) = Δ - 1 := Nat.div_mul_cancel hΔdvd
  have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hΔpos hΔdvd) (by omega)
  have hm_mul : m * ((δ + 1) * (δ + 2)) = n - (Δ - 1) * (δ + 1) - 1 := Nat.div_mul_cancel hndvd
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hnpos hndvd) (Nat.mul_pos (by omega) (by omega))
  have hcard_eq : Fintype.card (SharpnessVert4 F z v₀ k m) = n := by
    rw [card_sharpnessVert4, hcardF]
    have hq2 : (δ + 1) ^ 2 + (δ + 1) = (δ + 1) * (δ + 2) := by ring
    have hle : (Δ - 1) * (δ + 1) + 1 ≤ n := by omega
    calc 1 + k * ((δ + 1) ^ 2 + (δ + 1)) + m * ((δ + 1) ^ 2 + (δ + 1))
        = 1 + (k * (δ + 2)) * (δ + 1) + m * ((δ + 1) * (δ + 2)) := by rw [hq2]; ring
      _ = 1 + (Δ - 1) * (δ + 1) + (n - (Δ - 1) * (δ + 1) - 1) := by rw [hk_mul, hm_mul]
      _ = n := by omega
  let G₀ := sharpnessGraph4 z u' v' v₀ k m
  let e : SharpnessVert4 F z v₀ k m ≃ Fin n := Fintype.equivFinOfCardEq hcard_eq
  let G : SimpleGraph (Fin n) := G₀.map e.toEmbedding
  let iso : G₀ ≃g G := Iso.map e G₀
  refine ⟨G, inferInstance,
    iso.connected_iff.mp (connected_sharpnessGraph4 (by omega) v₀ hz hu hv huv),
    (free_congr Iso.refl iso).mp (free_cycleGraph_four_sharpnessGraph4 k m), ?_, ?_, ?_⟩
  · rw [← iso.maxDegree_eq, maxDegree_sharpnessGraph4 hv₀ hz hu hv huv hk1 hm1, hcardF]
    have : k * (δ + 1 + 1) = k * (δ + 2) := rfl
    omega
  · rw [← iso.minDegree_eq]
    exact (by omega : δ ≤ Fintype.card F - 1).trans
      (le_minDegree_sharpnessGraph4 hv₀ hz hu hv huv hk1 hm1)
  · rw [← iso.meanDist_eq]
    have hlb := meanDist_sharpnessGraph4_gt hF4 v₀ hz hu hv (show u'.1 ≠ v'.1 from huv)
      hk1 hm1 (k := k) (m := m)
    have hq_r : (Fintype.card F : ℝ) = (δ : ℝ) + 1 := by exact_mod_cast hcardF
    have hk_r : (k : ℝ) * ((δ : ℝ) + 2) = (Δ : ℝ) - 1 := by
      have hnat : k * (δ + 2) + 1 = Δ := by omega
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast; linarith
    have hn_r : (k : ℝ) * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) + 1 +
        (m : ℝ) * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) = (n : ℝ) := by
      have hcard_nat : 1 + k * ((Fintype.card F) ^ 2 + Fintype.card F) +
          m * ((Fintype.card F) ^ 2 + Fintype.card F) = n := by
        rw [← card_sharpnessVert4 z v₀ k m]; exact hcard_eq
      have hcast := congrArg (Nat.cast (R := ℝ)) hcard_nat
      push_cast at hcast; linarith
    have hθδ_r : (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) =
        ((δ : ℝ) + 2) * ((δ : ℝ) + 1) := by rw [hq_r]; ring
    have hθΔ_r : (k : ℝ) * ((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ)) + 1 =
        ((Δ : ℝ) - 1) * ((δ : ℝ) + 1) + 1 := by rw [hθδ_r]; nlinarith only [hk_r]
    dsimp only at hlb ⊢; rwa [← hθδ_r, ← hθΔ_r, ← hn_r]

end SharpnessConstruction

end Papers.arxiv_2011_13970
