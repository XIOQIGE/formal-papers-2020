module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aires, "Saturation Numbers for Minors",
   arXiv:2012.03155v1, https://arxiv.org/abs/2012.03155v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minor Saturation Foundations and Clique-Gluing Infrastructure

This module defines the minor-closed family `minorFamily H` ($\mathcal{M}(H)$), the predicate
`IsMinorSaturated H G`, and the saturation number `minorSat n H` ($\mathrm{sat}(n, \mathcal{M}(H))$)
on top of the canonical `SimpleGraph.familySat` and `SimpleGraph.IsMinor` carriers.

It also develops reusable graph-minor and clique-gluing infrastructure:
- equivalence of `IsFamilySaturated (minorFamily H) G` with `IsMinorSaturated H G`;
- clique-sum minor preservation (`isMinor_induce_or_of_cliqueSum`);
- gluing `t` copies of a graph along a common clique `K` (`gluedCopies`), with exact vertex and
  edge counts;
- the remainder-padding lemma (`exists_isMinorSaturated_pad_gluedCopies`) turning a periodic family
  of glued $\mathcal{M}(H)$-saturated graphs into an `O(1)` upper bound for all `n : ℕ`;
- the introductory lower bound `sat(n, M(H)) ≥ (n - 1) / 2` for connected `H` on `≥ 3` vertices.
-/

namespace Papers.arxiv_2012_03155

open SimpleGraph

public section

variable {W W' V V' : Type*}

/-! ### 1. Minor-Closed Family and Minor-Saturation Number -/

/-- The family $\mathcal{M}(H)$ of finite graphs on `Fin m` containing `H` as a minor. -/
def minorFamily (H : SimpleGraph W) : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  {p | IsMinor H p.2}

/-- Definitional expansion of `minorFamily`. -/
theorem minorFamily_def (H : SimpleGraph W) :
    minorFamily H = {p : Σ m : ℕ, SimpleGraph (Fin m) | IsMinor H p.2} := by rfl

/-- Membership characterization for `minorFamily`. -/
@[simp] theorem mem_minorFamily_iff {H : SimpleGraph W} {p : Σ m : ℕ, SimpleGraph (Fin m)} :
    p ∈ minorFamily H ↔ IsMinor H p.2 := by rfl

/-- A graph `G` is $\mathcal{M}(H)$-saturated if `G` does not contain `H` as a minor, and adding
any non-edge `{u, v}` produces a graph containing `H` as a minor. -/
def IsMinorSaturated (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ IsMinor H G ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → IsMinor H (G ⊔ SimpleGraph.edge u v)

/-- Definitional expansion of `IsMinorSaturated`. -/
theorem isMinorSaturated_def (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinorSaturated H G =
      (¬ IsMinor H G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → IsMinor H (G ⊔ SimpleGraph.edge u v)) := by rfl

/-- Characterization of `IsMinorSaturated`. -/
@[simp] theorem isMinorSaturated_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    IsMinorSaturated H G ↔
      ¬ IsMinor H G ∧
        ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → IsMinor H (G ⊔ SimpleGraph.edge u v) := by rfl

/-- The minor saturation number $\mathrm{sat}(n, \mathcal{M}(H))$ defined via the canonical
`SimpleGraph.familySat` on `minorFamily H`. -/
noncomputable def minorSat (n : ℕ) (H : SimpleGraph W) : ℕ :=
  SimpleGraph.familySat n (minorFamily H)

/-- Definitional expansion of `minorSat`. -/
theorem minorSat_def (n : ℕ) (H : SimpleGraph W) :
    minorSat n H = SimpleGraph.familySat n (minorFamily H) := by rfl

private lemma ncard_edgeSet_eq_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- On finite graphs `G`, `FamilyFree (minorFamily H) G` is equivalent to `¬ IsMinor H G`. -/
theorem familyFree_minorFamily_iff [Finite V] {H : SimpleGraph W} {G : SimpleGraph V} :
    SimpleGraph.FamilyFree (minorFamily H) G ↔ ¬ IsMinor H G := by
  classical
  constructor
  · intro hfree hminor
    have eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let F : SimpleGraph (Fin (Nat.card V)) := G.map eV.toEmbedding
    have hGF : G ≃g F := SimpleGraph.Iso.map eV G
    have hHF : IsMinor H F := (hGF.isMinor_congr_right).mp hminor
    have hFG : F ⊑ G := ⟨hGF.symm.toCopy⟩
    exact hfree ⟨Nat.card V, F⟩ hHF hFG
  · intro hnot p hp hcont
    exact hnot (hp.trans hcont.isMinor)

/-- On finite graphs `G`, `IsFamilySaturated (minorFamily H) G` coincides with
`IsMinorSaturated H G`. -/
theorem isFamilySaturated_minorFamily_iff [Finite V] {H : SimpleGraph W} {G : SimpleGraph V} :
    SimpleGraph.IsFamilySaturated (minorFamily H) G ↔ IsMinorSaturated H G := by
  rw [SimpleGraph.isFamilySaturated_iff, isMinorSaturated_iff]
  simp only [familyFree_minorFamily_iff, not_not]

/-- Isomorphism invariance of `IsMinorSaturated` in the forbidden minor `H`. -/
theorem isMinorSaturated_congr_left {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} (e : H ≃g H') :
    IsMinorSaturated H G ↔ IsMinorSaturated H' G := by
  simp only [isMinorSaturated_iff, e.isMinor_congr_left]

private def isoSupEdge {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (u v : V) :
    (G ⊔ SimpleGraph.edge u v) ≃g (G' ⊔ SimpleGraph.edge (e u) (e v)) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, SimpleGraph.edge_adj, e.map_rel_iff, RelIso.coe_fn_toEquiv]
    constructor
    · rintro (h | ⟨h1, hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨?_, fun hab ↦ hne (congrArg e hab)⟩
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨e.injective ha, e.injective hb⟩
        · exact Or.inr ⟨e.injective ha, e.injective hb⟩
    · rintro (h | ⟨h1, hne⟩)
      · exact Or.inl h
      · refine Or.inr ⟨?_, fun hab ↦ hne (e.injective hab)⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩

/-- Isomorphism invariance of `IsMinorSaturated` in the host graph `G`. -/
theorem isMinorSaturated_congr_right {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') :
    IsMinorSaturated H G ↔ IsMinorSaturated H G' := by
  constructor
  · rintro ⟨hfree, hadd⟩
    refine ⟨(e.isMinor_congr_right).not.mp hfree, fun u' v' hne hnadj ↦ ?_⟩
    have hne0 : e.symm u' ≠ e.symm v' := fun h ↦ hne (e.symm.injective h)
    have hnadj0 : ¬ G.Adj (e.symm u') (e.symm v') := fun h ↦
      hnadj (by simpa using (e.map_rel_iff).mpr h)
    have hmin := hadd hne0 hnadj0
    have hiso := isoSupEdge e (e.symm u') (e.symm v')
    simpa using (hiso.isMinor_congr_right).mp hmin
  · rintro ⟨hfree, hadd⟩
    refine ⟨(e.symm.isMinor_congr_right).not.mp hfree, fun u v hne hnadj ↦ ?_⟩
    have hne' : e u ≠ e v := fun h ↦ hne (e.injective h)
    have hnadj' : ¬ G'.Adj (e u) (e v) := fun h ↦ hnadj ((e.map_rel_iff).mp h)
    have hmin := hadd hne' hnadj'
    exact ((isoSupEdge e u v).isMinor_congr_right).mpr hmin

/-- Every finite $H$-minor-free graph extends to an $\mathcal{M}(H)$-saturated graph on the same
vertex set. -/
theorem exists_isMinorSaturated_ge [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : ¬ IsMinor H G) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ IsMinorSaturated H G' := by
  obtain ⟨G', hle, hsat⟩ :=
    SimpleGraph.exists_isFamilySaturated_ge (ℱ := minorFamily H)
      (familyFree_minorFamily_iff.mpr hfree)
  exact ⟨G', hle, isFamilySaturated_minorFamily_iff.mp hsat⟩

/-- If `H ≠ ⊥`, then `familySatSet n (minorFamily H)` is nonempty for every `n : ℕ`. -/
theorem familySatSet_minorFamily_nonempty (n : ℕ) {H : SimpleGraph W} (hH : H ≠ ⊥) :
    (SimpleGraph.familySatSet n (minorFamily H)).Nonempty := by
  apply SimpleGraph.familySatSet_nonempty_of_forall_ne_bot
  intro p hp hbot
  exact hH (hp.eq_bot_of_eq_bot hbot)

/-- Upper bound on `minorSat n H` from any $\mathcal{M}(H)$-saturated graph on `n` vertices. -/
theorem minorSat_le_of_isMinorSaturated [Fintype V] {n : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} (hcard : Fintype.card V = n) (hsat : IsMinorSaturated H G) :
    minorSat n H ≤ G.edgeSet.ncard :=
  SimpleGraph.familySat_le_of_isFamilySaturated hcard
    (isFamilySaturated_minorFamily_iff.mpr hsat)

/-- Lower bound on `minorSat n H` from a uniform lower bound over all $\mathcal{M}(H)$-saturated
graphs on `Fin n`. -/
theorem le_minorSat_of_forall_isMinorSaturated {n m : ℕ} {H : SimpleGraph W} (hH : H ≠ ⊥)
    (hm : ∀ G : SimpleGraph (Fin n), IsMinorSaturated H G → m ≤ G.edgeSet.ncard) :
    m ≤ minorSat n H :=
  SimpleGraph.le_familySat_of_forall_isFamilySaturated (familySatSet_minorFamily_nonempty n hH)
    fun G hsat ↦ hm G (isFamilySaturated_minorFamily_iff.mp hsat)

/-- Existence of a minimum-edge $\mathcal{M}(H)$-saturated graph on `Fin n`. -/
theorem exists_isMinorSaturated_ncard_edgeSet_eq {n : ℕ} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ G : SimpleGraph (Fin n), IsMinorSaturated H G ∧ G.edgeSet.ncard = minorSat n H := by
  obtain ⟨G, hsat, hcard⟩ :=
    SimpleGraph.exists_isFamilySaturated_ncard_edgeSet_eq
      (familySatSet_minorFamily_nonempty n hH)
  exact ⟨G, isFamilySaturated_minorFamily_iff.mp hsat, hcard⟩

/-- Congruence of `minorSat n H` under graph isomorphism `H ≃g H'`. -/
theorem minorSat_congr {n : ℕ} {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    minorSat n H = minorSat n H' := by
  have hfam : minorFamily H = minorFamily H' := by
    ext p
    exact e.isMinor_congr_left
  simp only [minorSat_def, hfam]

/-- If `|V| < |W|`, then `⊤ : SimpleGraph V` is $\mathcal{M}(H)$-saturated. -/
theorem isMinorSaturated_top_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W}
    (hlt : Fintype.card V < Fintype.card W) :
    IsMinorSaturated H (⊤ : SimpleGraph V) := by
  refine ⟨fun hmin ↦ ?_, fun u v hne hnadj ↦ (hnadj hne).elim⟩
  exact not_le_of_gt hlt hmin.card_le

/-- If `|V| < |W|`, then `⊤` is the unique $\mathcal{M}(H)$-saturated graph on `V`. -/
theorem eq_top_of_isMinorSaturated_of_card_lt [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hlt : Fintype.card V < Fintype.card W)
    (hsat : IsMinorSaturated H G) :
    G = ⊤ := by
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hnadj
  exact not_le_of_gt hlt (hsat.2 hne hnadj).card_le

/-! ### 2. Clique-Sum Minor Preservation -/

/-- A walk in `G` whose endpoints lie in `A` can be shortcut through a clique separator `K`
so that it stays inside `A`, provided no edges cross between `A \ K` and `Aᶜ`. -/
private lemma reachable_induce_inter_of_clique_sep {G : SimpleGraph V} {A K B : Set V}
    (hKA : K ⊆ A)
    (hclique : ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∉ A \ K ∧ y ∉ A \ K))
    (hBconn : (G.induce B).Connected)
    {u v : V} (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    (G.induce (B ∩ A)).Reachable ⟨u, huB, huA⟩ ⟨v, hvB, hvA⟩ := by
  obtain ⟨p⟩ := hBconn ⟨u, huB⟩ ⟨v, hvB⟩
  suffices ∀ (n : ℕ) (x y : B) (q : (G.induce B).Walk x y),
      q.length ≤ n → (hxA : x.1 ∈ A) → (hyA : y.1 ∈ A) →
      (G.induce (B ∩ A)).Reachable ⟨x.1, x.2, hxA⟩ ⟨y.1, y.2, hyA⟩ by
    exact this p.length ⟨u, huB⟩ ⟨v, hvB⟩ p le_rfl huA hvA
  intro n
  induction n with
  | zero =>
    intro x y q hlen hxA hyA
    cases q with
    | nil => exact .refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro x y q hlen hxA hyA
    cases q with
    | nil => exact .refl _
    | @cons x z y hxz q' =>
      simp only [Walk.length_cons, Nat.add_le_add_iff_right] at hlen
      by_cases hzA : z.1 ∈ A
      · have hstep : (G.induce (B ∩ A)).Adj ⟨x.1, x.2, hxA⟩ ⟨z.1, z.2, hzA⟩ := hxz
        exact hstep.reachable.trans (ih z y q' hlen hzA hyA)
      · have hxK : x.1 ∈ K := by
          rcases hsep hxz with ⟨_, hza⟩ | ⟨hxnot, _⟩
          · exact (hzA hza).elim
          · by_contra hnk; exact hxnot ⟨hxA, hnk⟩
        have hex : ∃ (w : B) (q₂ : (G.induce B).Walk w y),
            w.1 ∈ K ∧ q₂.length < q'.length := by
          clear hxz hlen hxA hxK
          have haux : ∀ {a c : B} (q : (G.induce B).Walk a c), a.1 ∉ A → c.1 ∈ A →
              ∃ (w : B) (q₂ : (G.induce B).Walk w c), w.1 ∈ K ∧ q₂.length < q.length := by
            intro a c q
            induction q with
            | nil => intro ha hc; exact (ha hc).elim
            | @cons a b c hab q'' ihq =>
              intro ha hc
              by_cases hbA : b.1 ∈ A
              · have hbK : b.1 ∈ K := by
                  rcases hsep hab with ⟨haA, _⟩ | ⟨_, hbnot⟩
                  · exact (ha haA).elim
                  · by_contra hnk; exact hbnot ⟨hbA, hnk⟩
                exact ⟨b, q'', hbK, by simp⟩
              · obtain ⟨w, q₂, hwK, hlt⟩ := ihq hbA hc
                exact ⟨w, q₂, hwK, by simp; omega⟩
          exact haux q' hzA hyA
        obtain ⟨w, q₂, hwK, hlt⟩ := hex
        have hwA : w.1 ∈ A := hKA hwK
        have hxw : (G.induce (B ∩ A)).Reachable ⟨x.1, x.2, hxA⟩ ⟨w.1, w.2, hwA⟩ := by
          by_cases hEq : x.1 = w.1
          · have : (⟨x.1, x.2, hxA⟩ : ↥(B ∩ A)) = ⟨w.1, w.2, hwA⟩ := Subtype.ext hEq
            rw [this]
          · have hadj : (G.induce (B ∩ A)).Adj ⟨x.1, x.2, hxA⟩ ⟨w.1, w.2, hwA⟩ :=
              hclique hxK hwK hEq
            exact hadj.reachable
        exact hxw.trans (ih w y q₂ (by omega) hwA hyA)

/-- **Clique-sum minor preservation**: If `V` is covered by `A₁ ∪ A₂` with clique intersection
`K = A₁ ∩ A₂` of size `< k` where `H.IsVertexConnected k`, and no edges cross between `A₁ \ K`
and `A₂ \ K`, then any `H`-minor of `G` already lives in `G.induce A₁` or `G.induce A₂`. -/
theorem isMinor_induce_or_of_cliqueSum {H : SimpleGraph W} {G : SimpleGraph V}
    {A₁ A₂ : Set V} {k : ℕ}
    (hHconn : H.IsVertexConnected k)
    (hcov : A₁ ∪ A₂ = Set.univ)
    (hKcard : (A₁ ∩ A₂).encard < k)
    (hclique : ∀ ⦃x y : V⦄, x ∈ A₁ ∩ A₂ → y ∈ A₁ ∩ A₂ → x ≠ y → G.Adj x y)
    (hsep : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂))
    (hmin : IsMinor H G) :
    IsMinor H (G.induce A₁) ∨ IsMinor H (G.induce A₂) := by
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hmin
  set K : Set V := A₁ ∩ A₂
  set S : Set W := {w : W | (B w ∩ K).Nonempty}
  have hScard : S.encard < k := by
    let f : S → K := fun w ↦ ⟨w.2.choose, w.2.choose_spec.2⟩
    have hf : Function.Injective f := by
      intro w₁ w₂ heq
      apply Subtype.ext
      by_contra hne
      have h1 : (f w₁).1 ∈ B w₁.1 := w₁.2.choose_spec.1
      have h2 : (f w₂).1 ∈ B w₂.1 := w₂.2.choose_spec.1
      rw [← heq] at h2
      exact Set.disjoint_left.mp (hB.disjoint hne) h1 h2
    calc S.encard = ENat.card S := (ENat.card_coe_set_eq S).symm
      _ ≤ ENat.card K := ENat.card_le_card_of_injective hf
      _ = K.encard := ENat.card_coe_set_eq K
      _ < k := hKcard
  have hside : ∀ w : W, w ∉ S → B w ⊆ A₁ \ K ∨ B w ⊆ A₂ \ K := by
    intro w hw
    have hdisj : Disjoint (B w) K :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hw)
    obtain ⟨v₀, hv₀⟩ := hB.nonempty w
    have hv₀_cov : v₀ ∈ A₁ ∨ v₀ ∈ A₂ := by
      have : v₀ ∈ A₁ ∪ A₂ := by rw [hcov]; trivial
      exact this
    have hstay : ∀ {a b : B w}, (G.induce (B w)).Walk a b →
        (a.1 ∈ A₁ → b.1 ∈ A₁) ∧ (a.1 ∈ A₂ → b.1 ∈ A₂) := by
      intro a b p
      induction p with
      | nil => exact ⟨id, id⟩
      | @cons x y z hxy q ih =>
        have hstep : (x.1 ∈ A₁ → y.1 ∈ A₁) ∧ (x.1 ∈ A₂ → y.1 ∈ A₂) := by
          rcases hsep hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
          · exact ⟨fun _ ↦ hy1, fun hx2 ↦ (Set.disjoint_left.mp hdisj x.2 ⟨hx1, hx2⟩).elim⟩
          · exact ⟨fun hx1 ↦ (Set.disjoint_left.mp hdisj x.2 ⟨hx1, hx2⟩).elim, fun _ ↦ hy2⟩
        exact ⟨fun hx1 ↦ ih.1 (hstep.1 hx1), fun hx2 ↦ ih.2 (hstep.2 hx2)⟩
    rcases hv₀_cov with h1 | h2
    · left
      intro v hv
      obtain ⟨p⟩ := hB.connected w ⟨v₀, hv₀⟩ ⟨v, hv⟩
      exact ⟨(hstay p).1 h1, fun hvK ↦ Set.disjoint_left.mp hdisj hv hvK⟩
    · right
      intro v hv
      obtain ⟨p⟩ := hB.connected w ⟨v₀, hv₀⟩ ⟨v, hv⟩
      exact ⟨(hstay p).2 h2, fun hvK ↦ Set.disjoint_left.mp hdisj hv hvK⟩
  have hpre : (H.induce Sᶜ).Preconnected := (isVertexConnected_iff.mp hHconn).2 hScard
  have hall : (∀ w : W, w ∉ S → B w ⊆ A₁ \ K) ∨ (∀ w : W, w ∉ S → B w ⊆ A₂ \ K) := by
    by_cases hex : ∃ w₀ : W, w₀ ∉ S
    · obtain ⟨w₀, hw₀⟩ := hex
      have hno_cross : ∀ {u v : W}, u ∉ S → v ∉ S → H.Adj u v →
          (B u ⊆ A₁ \ K → B v ⊆ A₁ \ K) ∧ (B u ⊆ A₂ \ K → B v ⊆ A₂ \ K) := by
        intro u v hu hv huv
        obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
        refine ⟨fun hu1 ↦ ?_, fun hu2 ↦ ?_⟩
        · rcases hside v hv with hv1 | hv2
          · exact hv1
          · rcases hsep hxy with ⟨_, hy1⟩ | ⟨hx2, _⟩
            · exact ((hv2 hy).2 ⟨hy1, (hv2 hy).1⟩).elim
            · exact ((hu1 hx).2 ⟨(hu1 hx).1, hx2⟩).elim
        · rcases hside v hv with hv1 | hv2
          · rcases hsep hxy with ⟨hx1, _⟩ | ⟨_, hy2⟩
            · exact ((hu2 hx).2 ⟨hx1, (hu2 hx).1⟩).elim
            · exact ((hv1 hy).2 ⟨(hv1 hy).1, hy2⟩).elim
          · exact hv2
      have hwalk_side : ∀ {u v : (Sᶜ : Set W)}, (H.induce Sᶜ).Reachable u v →
          (B u.1 ⊆ A₁ \ K → B v.1 ⊆ A₁ \ K) ∧ (B u.1 ⊆ A₂ \ K → B v.1 ⊆ A₂ \ K) := by
        intro u v hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact ⟨id, id⟩
        | @cons a b c hab q ih =>
          have hs := hno_cross a.2 b.2 hab
          exact ⟨fun h ↦ ih.1 (hs.1 h), fun h ↦ ih.2 (hs.2 h)⟩
      rcases hside w₀ hw₀ with h1 | h2
      · left; intro w hw; exact (hwalk_side (hpre ⟨w₀, hw₀⟩ ⟨w, hw⟩)).1 h1
      · right; intro w hw; exact (hwalk_side (hpre ⟨w₀, hw₀⟩ ⟨w, hw⟩)).2 h2
    · push Not at hex
      left; intro w hw; exact (hw (hex w)).elim
  have build_side : ∀ (A : Set V), K ⊆ A →
      (∀ ⦃x y : V⦄, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∉ A \ K ∧ y ∉ A \ K)) →
      (∀ w : W, w ∉ S → B w ⊆ A \ K) →
      IsMinor H (G.induce A) := by
    intro A hKA hsepA hsubA
    let B' : W → Set A := fun w ↦ {a : A | a.1 ∈ B w}
    refine (isMinor_iff H (G.induce A)).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro w
      by_cases hw : w ∈ S
      · obtain ⟨x, hxB, hxK⟩ := hw; exact ⟨⟨x, hKA hxK⟩, hxB⟩
      · obtain ⟨x, hxB⟩ := hB.nonempty w; exact ⟨⟨x, (hsubA w hw hxB).1⟩, hxB⟩
    · intro w
      have hne : Nonempty (B' w) := by
        by_cases hw : w ∈ S
        · obtain ⟨x, hxB, hxK⟩ := hw; exact ⟨⟨⟨x, hKA hxK⟩, hxB⟩⟩
        · obtain ⟨x, hxB⟩ := hB.nonempty w; exact ⟨⟨⟨x, (hsubA w hw hxB).1⟩, hxB⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := reachable_induce_inter_of_clique_sep hKA hclique hsepA (hB.connected w)
        a.1.2 a.2 b.1.2 b.2
      have hmap : ∀ {x y : ↥(B w ∩ A)}, (G.induce (B w ∩ A)).Walk x y →
          ((G.induce A).induce (B' w)).Reachable
            ⟨⟨x.1, x.2.2⟩, x.2.1⟩ ⟨⟨y.1, y.2.2⟩, y.2.1⟩ := by
        intro x y q
        induction q with
        | nil => exact .refl _
        | @cons p₁ p₂ _ hp _ ih =>
          have hadj : ((G.induce A).induce (B' w)).Adj
              ⟨⟨p₁.1, p₁.2.2⟩, p₁.2.1⟩ ⟨⟨p₂.1, p₂.2.2⟩, p₂.2.1⟩ := hp
          exact hadj.reachable.trans ih
      exact hmap p
    · intro u v huv
      rw [Set.disjoint_left]
      intro a hau hav
      exact Set.disjoint_left.mp (hB.disjoint huv) hau hav
    · intro u v huv
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · obtain ⟨x, hxB, hxK⟩ := hu
          obtain ⟨y, hyB, hyK⟩ := hv
          have hxy_ne : x ≠ y := fun h ↦
            Set.disjoint_left.mp (hB.disjoint huv.ne) hxB (h ▸ hyB)
          exact ⟨⟨x, hKA hxK⟩, hxB, ⟨y, hKA hyK⟩, hyB, hclique hxK hyK hxy_ne⟩
        · obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj huv
          have hyAK : y ∈ A \ K := hsubA v hv hyB
          have hxA : x ∈ A := by
            rcases hsepA hxy with ⟨hxA, _⟩ | ⟨_, hynot⟩
            · exact hxA
            · exact (hynot hyAK).elim
          exact ⟨⟨x, hxA⟩, hxB, ⟨y, hyAK.1⟩, hyB, hxy⟩
      · obtain ⟨x, hxB, y, hyB, hxy⟩ := hB.exists_adj huv
        have hxAK : x ∈ A \ K := hsubA u hu hxB
        have hyA : y ∈ A := by
          rcases hsepA hxy with ⟨_, hyA⟩ | ⟨hxnot, _⟩
          · exact hyA
          · exact (hxnot hxAK).elim
        exact ⟨⟨x, hxAK.1⟩, hxB, ⟨y, hyA⟩, hyB, hxy⟩
  rcases hall with hall1 | hall2
  · left
    refine build_side A₁ Set.inter_subset_left (fun x y hxy ↦ ?_) hall1
    rcases hsep hxy with h1 | ⟨hx2, hy2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨fun hx ↦ hx.2 ⟨hx.1, hx2⟩, fun hy ↦ hy.2 ⟨hy.1, hy2⟩⟩
  · right
    refine build_side A₂ Set.inter_subset_right (fun x y hxy ↦ ?_) hall2
    rcases hsep hxy with ⟨hx1, hy1⟩ | h2
    · exact Or.inr ⟨fun hx ↦ hx.2 ⟨hx1, hx.1⟩, fun hy ↦ hy.2 ⟨hy1, hy.1⟩⟩
    · exact Or.inl h2

/-! ### 3. Gluing Multiple Copies Along a Common Clique -/

/-- Vertex type for gluing `t` copies of a graph on `V` along a common subset `K : Finset V`. -/
abbrev GluedVertex (V : Type*) (K : Finset V) (t : ℕ) :=
  {v : V // v ∈ K} ⊕ (Fin t × {v : V // v ∉ K})

/-- Forgetful projection from `GluedVertex V K t` to `V`. -/
def gluedProj {K : Finset V} {t : ℕ} : GluedVertex V K t → V
  | Sum.inl x => x.1
  | Sum.inr (_, x) => x.1

/-- Definitional expansion of `gluedProj`. -/
theorem gluedProj_def {K : Finset V} {t : ℕ} (x : GluedVertex V K t) :
    gluedProj x = match x with | Sum.inl a => a.1 | Sum.inr (_, a) => a.1 := by
  cases x <;> rfl

/-- Graph obtained by gluing `t` copies of `G` along a common subset `K : Finset V`. -/
def gluedCopies (G : SimpleGraph V) (K : Finset V) (t : ℕ) :
    SimpleGraph (GluedVertex V K t) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
    | Sum.inl a, Sum.inr (_, b) => G.Adj a.1 b.1
    | Sum.inr (_, a), Sum.inl b => G.Adj a.1 b.1
    | Sum.inr (i, a), Sum.inr (j, b) => i = j ∧ G.Adj a.1 b.1
  symm := ⟨by
    rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, a⟩) h
    · exact G.loopless.irrefl a.1 h
    · exact G.loopless.irrefl a.1 h.2⟩

/-- Adjacency between two shared vertices in `gluedCopies G K t`. -/
@[simp] theorem gluedCopies_adj_inl_inl {G : SimpleGraph V} {K : Finset V} {t : ℕ}
    (a b : {v : V // v ∈ K}) :
    (gluedCopies G K t).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a.1 b.1 := by rfl

/-- Adjacency between a shared vertex and a copy vertex in `gluedCopies G K t`. -/
@[simp] theorem gluedCopies_adj_inl_inr {G : SimpleGraph V} {K : Finset V} {t : ℕ}
    (a : {v : V // v ∈ K}) (i : Fin t) (b : {v : V // v ∉ K}) :
    (gluedCopies G K t).Adj (Sum.inl a) (Sum.inr (i, b)) ↔ G.Adj a.1 b.1 := by rfl

/-- Adjacency between a copy vertex and a shared vertex in `gluedCopies G K t`. -/
@[simp] theorem gluedCopies_adj_inr_inl {G : SimpleGraph V} {K : Finset V} {t : ℕ}
    (i : Fin t) (a : {v : V // v ∉ K}) (b : {v : V // v ∈ K}) :
    (gluedCopies G K t).Adj (Sum.inr (i, a)) (Sum.inl b) ↔ G.Adj a.1 b.1 := by rfl

/-- Adjacency between two copy vertices in `gluedCopies G K t`. -/
@[simp] theorem gluedCopies_adj_inr_inr {G : SimpleGraph V} {K : Finset V} {t : ℕ}
    (i j : Fin t) (a b : {v : V // v ∉ K}) :
    (gluedCopies G K t).Adj (Sum.inr (i, a)) (Sum.inr (j, b)) ↔ i = j ∧ G.Adj a.1 b.1 := by rfl

/-- Vertex count of `GluedVertex V K t`. -/
theorem card_gluedVertex [Fintype V] [DecidableEq V] (K : Finset V) (t : ℕ) :
    Fintype.card (GluedVertex V K t) = K.card + t * (Fintype.card V - K.card) := by
  simp only [GluedVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  congr 2
  have h1 : Fintype.card {v : V // v ∉ K} = (Finset.univ \ K).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Canonical embedding of `G` as the `i`-th copy inside `gluedCopies G K t`. -/
def gluedCopyEmb [DecidableEq V] (G : SimpleGraph V) (K : Finset V) {t : ℕ} (i : Fin t) :
    G ↪g gluedCopies G K t where
  toFun v := if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)
  inj' := by
    intro u v h
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp only [hu, hv, ↓reduceDIte] at h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg (fun p : Fin t × {v : V // v ∉ K} ↦ p.2.1) (Sum.inr.inj h)
  map_rel_iff' := by
    intro u v
    change (gluedCopies G K t).Adj
      (if h : u ∈ K then Sum.inl ⟨u, h⟩ else Sum.inr (i, ⟨u, h⟩))
      (if h : v ∈ K then Sum.inl ⟨v, h⟩ else Sum.inr (i, ⟨v, h⟩)) ↔ G.Adj u v
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [hu, hv]

private lemma card_adjPairs_eq_twice_edgeSet [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * G.edgeSet.ncard := by
  rw [ncard_edgeSet_eq_card_edgeFinset, ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  have hcard : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
      ∑ v : V, (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(q.1, q.2), by simp [hq], rfl⟩
  rw [hcard]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

/-- Exact edge count of `gluedCopies G K t` when `K` is a clique in `G`. -/
theorem ncard_edgeSet_gluedCopies [Finite V] (G : SimpleGraph V) (K : Finset V)
    (hK : ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y) (t : ℕ) :
    (gluedCopies G K t).edgeSet.ncard =
      K.card.choose 2 + t * (G.edgeSet.ncard - K.card.choose 2) := by
  classical
  let _ := Fintype.ofFinite V
  have hKdarts : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ K ∧ p.2 ∈ K).card =
      2 * K.card.choose 2 := by
    have hset : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ K ∧ p.2 ∈ K) =
        K.offDiag := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ⟨fun ⟨h, hu, hv⟩ ↦ ⟨hu, hv, h.ne⟩, fun ⟨hu, hv, hne⟩ ↦ ⟨hK hu hv hne, hu, hv⟩⟩
    rw [hset, Finset.offDiag_card, Nat.choose_two_right]
    have hmul : K.card * K.card - K.card = K.card * (K.card - 1) := by
      cases hc : K.card with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        simp only [Nat.add_sub_cancel, h1]
    rw [hmul, Nat.mul_div_cancel' (Nat.even_mul_pred_self K.card).two_dvd]
  have hGdarts := card_adjPairs_eq_twice_edgeSet G
  have hGluedDarts := card_adjPairs_eq_twice_edgeSet (gluedCopies G K t)
  let S_K := Finset.univ.filter fun p : GluedVertex V K t × GluedVertex V K t ↦
    (gluedCopies G K t).Adj p.1 p.2 ∧ p.1.isLeft ∧ p.2.isLeft
  let S_ext := Finset.univ.filter fun p : GluedVertex V K t × GluedVertex V K t ↦
    (gluedCopies G K t).Adj p.1 p.2 ∧ ¬ (p.1.isLeft ∧ p.2.isLeft)
  have hsplit : (Finset.univ.filter fun p : GluedVertex V K t × GluedVertex V K t ↦
      (gluedCopies G K t).Adj p.1 p.2).card = S_K.card + S_ext.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_K, S_ext]
      by_cases h : p.1.isLeft = true ∧ p.2.isLeft = true
      · simp [h]
      · simp [h]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2.2 h1.2
  have hSK_card : S_K.card = 2 * K.card.choose 2 := by
    rw [← hKdarts]
    refine Finset.card_bij (fun p _ ↦ (gluedProj p.1, gluedProj p.2)) ?_ ?_ ?_
    · rintro ⟨a | ⟨i, a⟩, b | ⟨j, b⟩⟩ hp <;> simp only [S_K, Finset.mem_filter, Finset.mem_univ,
        true_and, Sum.isLeft_inl, Sum.isLeft_inr, and_false, false_and, Bool.false_eq_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gluedProj]
      exact ⟨hp.1, a.2, b.2⟩
    · rintro ⟨a₁ | ⟨_, _⟩, b₁ | ⟨_, _⟩⟩ h₁ ⟨a₂ | ⟨_, _⟩, b₂ | ⟨_, _⟩⟩ h₂ heq <;>
        simp only [S_K, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl,
          Sum.isLeft_inr, and_false, false_and, Bool.false_eq_true] at h₁ h₂
      simp only [gluedProj, Prod.mk.injEq] at heq
      exact Prod.ext (congrArg Sum.inl (Subtype.ext heq.1))
        (congrArg Sum.inl (Subtype.ext heq.2))
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(Sum.inl ⟨u, hp.2.1⟩, Sum.inl ⟨v, hp.2.2⟩), by simp [S_K, hp.1], rfl⟩
  let G_ext := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ ¬ (p.1 ∈ K ∧ p.2 ∈ K)
  have hGext_card : G_ext.card = 2 * (G.edgeSet.ncard - K.card.choose 2) := by
    have hsplitG : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
        (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ K ∧ p.2 ∈ K).card +
          G_ext.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, G_ext]
        by_cases h : p.1 ∈ K ∧ p.2 ∈ K <;> simp [h]
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2.2 h1.2
    rw [hGdarts, hKdarts] at hsplitG
    omega
  have hSext_card : S_ext.card = t * G_ext.card := by
    have hbij : S_ext.card = (Finset.univ ×ˢ G_ext : Finset (Fin t × (V × V))).card := by
      refine Finset.card_bij (fun p hp ↦ ?_) ?_ ?_ ?_
      · exact match p with
          | (Sum.inl a, Sum.inr (i, b)) => (i, (a.1, b.1))
          | (Sum.inr (i, a), Sum.inl b) => (i, (a.1, b.1))
          | (Sum.inr (i, a), Sum.inr (_, b)) => (i, (a.1, b.1))
          | (Sum.inl a, Sum.inl b) => (⟨0, by
              exfalso; simp [S_ext] at hp⟩, (a.1, b.1))
      · rintro ⟨a | ⟨i, a⟩, b | ⟨j, b⟩⟩ hp
        · exfalso; simp [S_ext] at hp
        · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and, G_ext, Finset.mem_filter]
          exact ⟨hp.1, fun ⟨_, hb⟩ ↦ b.2 hb⟩
        · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and, G_ext, Finset.mem_filter]
          exact ⟨hp.1, fun ⟨ha, _⟩ ↦ a.2 ha⟩
        · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_product, Finset.mem_univ, true_and, G_ext, Finset.mem_filter]
          exact ⟨hp.1.2, fun ⟨ha, _⟩ ↦ a.2 ha⟩
      · rintro ⟨a₁ | ⟨i₁, a₁⟩, b₁ | ⟨j₁, b₁⟩⟩ h₁ ⟨a₂ | ⟨i₂, a₂⟩, b₂ | ⟨j₂, b₂⟩⟩ h₂ heq
        all_goals try (exfalso; simp [S_ext] at h₁; done)
        all_goals try (exfalso; simp [S_ext] at h₂; done)
        all_goals simp only [Prod.mk.injEq] at heq
        · rcases heq with ⟨rfl, h1, h2⟩
          exact Prod.ext (congrArg Sum.inl (Subtype.ext h1))
            (congrArg Sum.inr (Prod.ext rfl (Subtype.ext h2)))
        · exact (a₂.2 (heq.2.1 ▸ a₁.2)).elim
        · exact (a₂.2 (heq.2.1 ▸ a₁.2)).elim
        · exact (a₁.2 (heq.2.1.symm ▸ a₂.2)).elim
        · rcases heq with ⟨rfl, h1, h2⟩
          exact Prod.ext (congrArg Sum.inr (Prod.ext rfl (Subtype.ext h1)))
            (congrArg Sum.inl (Subtype.ext h2))
        · exact (b₂.2 (heq.2.2 ▸ b₁.2)).elim
        · exact (a₁.2 (heq.2.1.symm ▸ a₂.2)).elim
        · exact (b₁.2 (heq.2.2.symm ▸ b₂.2)).elim
        · simp only [S_ext, Finset.mem_filter, Finset.mem_univ, true_and,
            gluedCopies_adj_inr_inr] at h₁ h₂
          rcases heq with ⟨rfl, h1, h2⟩
          exact Prod.ext (congrArg Sum.inr (Prod.ext rfl (Subtype.ext h1)))
            (congrArg Sum.inr (Prod.ext (h₁.1.1.symm.trans h₂.1.1) (Subtype.ext h2)))
      · rintro ⟨i, u, v⟩ h
        simp only [Finset.mem_product, Finset.mem_univ, true_and, G_ext, Finset.mem_filter] at h
        by_cases hu : u ∈ K
        · have hv : v ∉ K := fun hv ↦ h.2 ⟨hu, hv⟩
          refine ⟨(Sum.inl ⟨u, hu⟩, Sum.inr (i, ⟨v, hv⟩)), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, by simp⟩
        · by_cases hv : v ∈ K
          · refine ⟨(Sum.inr (i, ⟨u, hu⟩), Sum.inl ⟨v, hv⟩), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, by simp⟩
          · refine ⟨(Sum.inr (i, ⟨u, hu⟩), Sum.inr (i, ⟨v, hv⟩)), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, h.1⟩, by simp⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hGluedDarts, hSK_card, hSext_card, hGext_card] at hsplit
  have hmul_eq : t * (2 * (G.edgeSet.ncard - K.card.choose 2)) =
      2 * (t * (G.edgeSet.ncard - K.card.choose 2)) := by ring
  omega

/-- If `G` is $H$-minor-free, `K` is a clique of size `< k` where `H.IsVertexConnected k`, then
`gluedCopies G K t` is $H$-minor-free for every `t : ℕ`. -/
theorem not_isMinor_gluedCopies {H : SimpleGraph W} {G : SimpleGraph V}
    {K : Finset V} {k : ℕ}
    (hHconn : H.IsVertexConnected k)
    (hKcard : K.card < k)
    (hKclique : ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y)
    (hfree : ¬ IsMinor H G) :
    ∀ t : ℕ, ¬ IsMinor H (gluedCopies G K t) := by
  classical
  intro t
  induction t with
  | zero =>
    intro hmin
    have hiso : gluedCopies G K 0 ≃g G.induce (K : Set V) :=
      { toFun := fun x ↦ match x with
          | Sum.inl a => a
          | Sum.inr (i, _) => Fin.elim0 i
        invFun := Sum.inl
        left_inv := fun x ↦ match x with | Sum.inl _ => rfl | Sum.inr (i, _) => Fin.elim0 i
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | ⟨i, _⟩) (b | ⟨j, _⟩) <;>
            first | exact Fin.elim0 i | exact Fin.elim0 j | rfl }
    exact hfree (((hiso.isMinor_congr_right).mp hmin).trans (isMinor_induce G (K : Set V)))
  | succ t ih =>
    intro hmin
    let A₁ : Set (GluedVertex V K (t + 1)) :=
      {x | match x with | Sum.inl _ => True | Sum.inr (i, _) => i.val < t}
    let A₂ : Set (GluedVertex V K (t + 1)) :=
      {x | match x with | Sum.inl _ => True | Sum.inr (i, _) => i.val = t}
    have hcov : A₁ ∪ A₂ = Set.univ := by
      ext (a | ⟨i, a⟩)
      · simp [A₁]
      · simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A₁, A₂]
        have hi := i.isLt
        omega
    have hinter : A₁ ∩ A₂ = Set.range Sum.inl := by
      ext (a | ⟨i, a⟩)
      · simp [A₁, A₂]
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, reduceCtorEq, exists_false,
          iff_false, not_and, A₁, A₂]
        omega
    have hKenc : (A₁ ∩ A₂).encard < k := by
      rw [hinter]
      have h1 : (Set.range (Sum.inl : {v : V // v ∈ K} → GluedVertex V K (t + 1))).encard =
          (K : Set V).encard := by
        rw [← Set.image_univ, Function.Injective.encard_image Sum.inl_injective,
          Set.encard_univ]
        exact ENat.card_coe_set_eq (K : Set V)
      rw [h1, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hKcard
    have hcl : ∀ ⦃x y : GluedVertex V K (t + 1)⦄, x ∈ A₁ ∩ A₂ → y ∈ A₁ ∩ A₂ → x ≠ y →
        (gluedCopies G K (t + 1)).Adj x y := by
      intro x y hx hy hne
      rw [hinter] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact hKclique a.2 b.2 fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
    have hsep : ∀ ⦃x y : GluedVertex V K (t + 1)⦄, (gluedCopies G K (t + 1)).Adj x y →
        (x ∈ A₁ ∧ y ∈ A₁) ∨ (x ∈ A₂ ∧ y ∈ A₂) := by
      rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
      · exact Or.inl ⟨trivial, trivial⟩
      · have hjlt : j.val < t + 1 := j.isLt
        by_cases hj : j.val < t
        · exact Or.inl ⟨trivial, hj⟩
        · exact Or.inr ⟨trivial, show j.val = t by omega⟩
      · have hilt : i.val < t + 1 := i.isLt
        by_cases hi : i.val < t
        · exact Or.inl ⟨hi, trivial⟩
        · exact Or.inr ⟨show i.val = t by omega, trivial⟩
      · obtain ⟨rfl, _⟩ := h
        have hilt : i.val < t + 1 := i.isLt
        by_cases hi : i.val < t
        · exact Or.inl ⟨hi, hi⟩
        · exact Or.inr ⟨show i.val = t by omega, show i.val = t by omega⟩
    rcases isMinor_induce_or_of_cliqueSum hHconn hcov hKenc hcl hsep hmin with h1 | h2
    · have hiso₁ : (gluedCopies G K (t + 1)).induce A₁ ≃g gluedCopies G K t :=
        { toFun := fun x ↦ match x with
            | ⟨Sum.inl a, _⟩ => Sum.inl a
            | ⟨Sum.inr (i, a), hi⟩ => Sum.inr (⟨i.val, hi⟩, a)
          invFun := fun x ↦ match x with
            | Sum.inl a => ⟨Sum.inl a, trivial⟩
            | Sum.inr (i, a) => ⟨Sum.inr (⟨i.val, Nat.lt_succ_of_lt i.2⟩, a), i.2⟩
          left_inv := by rintro ⟨a | ⟨i, a⟩, hi⟩ <;> rfl
          right_inv := by rintro (a | ⟨i, a⟩) <;> rfl
          map_rel_iff' := by
            rintro ⟨a | ⟨i, a⟩, hi⟩ ⟨b | ⟨j, b⟩, hj⟩ <;> simp [Fin.ext_iff] }
      exact ih ((hiso₁.isMinor_congr_right).mp h1)
    · have hiso₂ : (gluedCopies G K (t + 1)).induce A₂ ≃g G :=
        { toFun := fun x ↦ gluedProj x.1
          invFun := fun v ↦ if hv : v ∈ K then ⟨Sum.inl ⟨v, hv⟩, trivial⟩
            else ⟨Sum.inr (⟨t, Nat.lt_succ_self t⟩, ⟨v, hv⟩), rfl⟩
          left_inv := by
            rintro ⟨a | ⟨i, a⟩, hi⟩
            · simp [gluedProj, a.2]
            · simp only [gluedProj, a.2, ↓reduceDIte]
              apply Subtype.ext
              exact congrArg Sum.inr (Prod.ext (Fin.ext hi.symm) rfl)
          right_inv := fun v ↦ by by_cases hv : v ∈ K <;> simp [gluedProj, hv]
          map_rel_iff' := by
            rintro ⟨a | ⟨i, a⟩, hi⟩ ⟨b | ⟨j, b⟩, hj⟩
            · rfl
            · rfl
            · rfl
            · exact ⟨fun h ↦ ⟨Fin.ext (hi.trans hj.symm), h⟩, fun h ↦ h.2⟩ }
      exact hfree ((hiso₂.isMinor_congr_right).mp h2)

/-! ### 4. Remainder Padding Lemma for Arbitrary `n` -/

/-- If `H` has no isolated vertices and `G` is $H$-minor-free, then adding `r` isolated vertices
yields an $H$-minor-free graph. -/
theorem not_isMinor_addIsolated {H : SimpleGraph W} {G : SimpleGraph V}
    (hnoiso : ∀ w : W, ∃ w' : W, H.Adj w w') (hfree : ¬ IsMinor H G) (r : ℕ) :
    ¬ IsMinor H (G ⊕g (⊥ : SimpleGraph (Fin r))) := by
  intro hmin
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  have hsub : ∀ w : W, ∀ x ∈ B w, x.isLeft := by
    intro w x hx
    cases x with
    | inl v => rfl
    | inr a =>
      obtain ⟨w', hww'⟩ := hnoiso w
      obtain ⟨u, hu, y, _, huy⟩ := hB.exists_adj hww'
      obtain ⟨p⟩ := hB.connected w ⟨Sum.inr a, hx⟩ ⟨u, hu⟩
      cases p with
      | nil => cases y <;> simp at huy
      | @cons _ b _ hab _ =>
        rcases b with ⟨b₁ | b₂, _⟩ <;> simp at hab
  let B' : W → Set V := fun w ↦ {v : V | Sum.inl v ∈ B w}
  apply hfree
  refine (isMinor_iff H G).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    obtain ⟨x, hx⟩ := hB.nonempty w
    cases x with
    | inl v => exact ⟨v, hx⟩
    | inr a => exact absurd (hsub w (Sum.inr a) hx) (by simp)
  · intro w
    have hne : Nonempty (B' w) := by
      obtain ⟨x, hx⟩ := hB.nonempty w
      cases x with
      | inl v => exact ⟨⟨v, hx⟩⟩
      | inr a => exact absurd (hsub w (Sum.inr a) hx) (by simp)
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hB.connected w ⟨Sum.inl a.1, a.2⟩ ⟨Sum.inl b.1, b.2⟩
    have hmap : ∀ {x y : B w}, ((G ⊕g (⊥ : SimpleGraph (Fin r))).induce (B w)).Walk x y →
        ∀ {u v : V} (hx : x.1 = Sum.inl u) (hy : y.1 = Sum.inl v),
        (G.induce (B' w)).Reachable
          ⟨u, show Sum.inl u ∈ B w from hx ▸ x.2⟩
          ⟨v, show Sum.inl v ∈ B w from hy ▸ y.2⟩ := by
      intro x y q
      induction q with
      | nil =>
        intro u v hx hy
        obtain rfl : u = v := Sum.inl.inj (hx.symm.trans hy)
        exact .refl _
      | @cons p₁ p₂ p₃ h12 _ ih =>
        intro u v hx hy
        have h2 := hsub w p₂.1 p₂.2
        cases hp2 : p₂.1 with
        | inr _ => simp [hp2] at h2
        | inl v₂ =>
          have hadj : G.Adj u v₂ := by
            change (G ⊕g (⊥ : SimpleGraph (Fin r))).Adj p₁.1 p₂.1 at h12
            rw [hx, hp2] at h12
            exact h12
          have hstep : (G.induce (B' w)).Adj
              ⟨u, show Sum.inl u ∈ B w from hx ▸ p₁.2⟩
              ⟨v₂, show Sum.inl v₂ ∈ B w from hp2 ▸ p₂.2⟩ := hadj
          exact hstep.reachable.trans (ih hp2 hy)
    exact hmap p rfl rfl
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.mp (hB.disjoint huv) hxu hxv
  · intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    cases x with
    | inr a => exact absurd (hsub u (Sum.inr a) hx) (by simp)
    | inl vx =>
      cases y with
      | inr b => exact absurd (hsub v (Sum.inr b) hy) (by simp)
      | inl vy => exact ⟨vx, hx, vy, hy, hxy⟩

private lemma isMinor_of_common_neighbor_extra {H : SimpleGraph W} {G : SimpleGraph V}
    {r : ℕ} {G' : SimpleGraph (V ⊕ Fin r)}
    (hle : ∀ ⦃x y : V⦄, G.Adj x y → G'.Adj (Sum.inl x) (Sum.inl y))
    {u v : V} (hmin : IsMinor H (G ⊔ SimpleGraph.edge u v))
    (a : Fin r) (hau : G'.Adj (Sum.inr a) (Sum.inl u)) (hav : G'.Adj (Sum.inr a) (Sum.inl v)) :
    IsMinor H G' := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  let B' : W → Set (V ⊕ Fin r) := fun w ↦
    (Sum.inl '' B w) ∪ (if u ∈ B w then {Sum.inr a} else ∅)
  refine (isMinor_iff H G').mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩⟩
  · intro w
    have hne : Nonempty (B' w) := by
      obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩⟩⟩
    have hreach_inl : ∀ {x y : B w}, ((G ⊔ SimpleGraph.edge u v).induce (B w)).Walk x y →
        (G'.induce (B' w)).Reachable
          ⟨Sum.inl x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩ ⟨Sum.inl y.1, Or.inl ⟨y.1, y.2, rfl⟩⟩ := by
      intro x y p
      induction p with
      | nil => exact .refl _
      | @cons p₁ p₂ _ h12 _ ih =>
        have hstep : (G'.induce (B' w)).Reachable
            ⟨Sum.inl p₁.1, Or.inl ⟨p₁.1, p₁.2, rfl⟩⟩
            ⟨Sum.inl p₂.1, Or.inl ⟨p₂.1, p₂.2, rfl⟩⟩ := by
          have h12' : G.Adj p₁.1 p₂.1 ∨
              ((p₁.1 = u ∧ p₂.1 = v ∨ p₁.1 = v ∧ p₂.1 = u) ∧ p₁.1 ≠ p₂.1) := by
            simpa [sup_adj, SimpleGraph.edge_adj] using h12
          rcases h12' with hG | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
          · have hadj : (G'.induce (B' w)).Adj
                ⟨Sum.inl p₁.1, Or.inl ⟨p₁.1, p₁.2, rfl⟩⟩
                ⟨Sum.inl p₂.1, Or.inl ⟨p₂.1, p₂.2, rfl⟩⟩ := hle hG
            exact hadj.reachable
          · have ha_mem : Sum.inr a ∈ B' w := Or.inr (by simp [← h1, p₁.2])
            have hstep1 : (G'.induce (B' w)).Adj
                ⟨Sum.inl p₁.1, Or.inl ⟨p₁.1, p₁.2, rfl⟩⟩ ⟨Sum.inr a, ha_mem⟩ := h1 ▸ hau.symm
            have hstep2 : (G'.induce (B' w)).Adj
                ⟨Sum.inr a, ha_mem⟩ ⟨Sum.inl p₂.1, Or.inl ⟨p₂.1, p₂.2, rfl⟩⟩ := h2 ▸ hav
            exact hstep1.reachable.trans hstep2.reachable
          · have ha_mem : Sum.inr a ∈ B' w := Or.inr (by simp [← h2, p₂.2])
            have hstep1 : (G'.induce (B' w)).Adj
                ⟨Sum.inl p₁.1, Or.inl ⟨p₁.1, p₁.2, rfl⟩⟩ ⟨Sum.inr a, ha_mem⟩ := h1 ▸ hav.symm
            have hstep2 : (G'.induce (B' w)).Adj
                ⟨Sum.inr a, ha_mem⟩ ⟨Sum.inl p₂.1, Or.inl ⟨p₂.1, p₂.2, rfl⟩⟩ := h2 ▸ hau
            exact hstep1.reachable.trans hstep2.reachable
        exact hstep.trans ih
    refine ⟨fun x y ↦ ?_⟩
    have hto_inl : ∀ z : B' w, ∃ (x₀ : V) (hx₀ : x₀ ∈ B w),
        (G'.induce (B' w)).Reachable z ⟨Sum.inl x₀, Or.inl ⟨x₀, hx₀, rfl⟩⟩ := by
      rintro ⟨z, hz⟩
      rcases hz with ⟨x₀, hx₀, rfl⟩ | hz
      · exact ⟨x₀, hx₀, .refl _⟩
      · by_cases huw : u ∈ B w
        · simp only [huw, ↓reduceIte, Set.mem_singleton_iff] at hz
          subst hz
          have hadj : (G'.induce (B' w)).Adj
              ⟨Sum.inr a, Or.inr (by simp [huw])⟩ ⟨Sum.inl u, Or.inl ⟨u, huw, rfl⟩⟩ := hau
          exact ⟨u, huw, hadj.reachable⟩
        · simp only [huw, ↓reduceIte, Set.mem_empty_iff_false] at hz
    obtain ⟨x₀, hx₀, hrx⟩ := hto_inl x
    obtain ⟨y₀, hy₀, hry⟩ := hto_inl y
    obtain ⟨p⟩ := hB.connected w ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
    exact hrx.trans ((hreach_inl p).trans hry.symm)
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨x₁, hx₁, rfl⟩ | hz₁
    · rcases hz₂ with ⟨x₂, hx₂, heq⟩ | hz₂
      · exact Set.disjoint_left.mp (hB.disjoint hne) hx₁ (Sum.inl.inj heq ▸ hx₂)
      · by_cases hu2 : u ∈ B w₂
        · simp only [hu2, ↓reduceIte, Set.mem_singleton_iff, reduceCtorEq] at hz₂
        · simp only [hu2, ↓reduceIte, Set.mem_empty_iff_false] at hz₂
    · by_cases hu1 : u ∈ B w₁
      · simp only [hu1, ↓reduceIte, Set.mem_singleton_iff] at hz₁
        subst hz₁
        rcases hz₂ with ⟨_, _, heq⟩ | hz₂
        · cases heq
        · by_cases hu2 : u ∈ B w₂
          · exact Set.disjoint_left.mp (hB.disjoint hne) hu1 hu2
          · simp only [hu2, ↓reduceIte, Set.mem_empty_iff_false] at hz₂
      · simp only [hu1, ↓reduceIte, Set.mem_empty_iff_false] at hz₁
  · intro w₁ w₂ hadj
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    have hxy' : G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
      simpa [sup_adj, SimpleGraph.edge_adj] using hxy
    rcases hxy' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩, Sum.inl y, Or.inl ⟨y, hy, rfl⟩, hle hG⟩
    · exact ⟨Sum.inr a, Or.inr (by simp [hx]), Sum.inl y, Or.inl ⟨y, hy, rfl⟩, hav⟩
    · exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩, Sum.inr a, Or.inr (by simp [hy]), hav.symm⟩

/-- **Remainder-padding lemma**: If `H` has no isolated vertices and `gluedCopies G K t` is
$\mathcal{M}(H)$-saturated, then adding `r` extra vertices and extending greedily to an
$\mathcal{M}(H)$-saturated graph adds at most `r * (|V| + r)` edges. -/
theorem exists_isMinorSaturated_pad_gluedCopies [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {K : Finset V} {t : ℕ}
    (hnoiso : ∀ w : W, ∃ w' : W, H.Adj w w')
    (hsat : IsMinorSaturated H (gluedCopies G K t)) (r : ℕ) :
    ∃ G' : SimpleGraph (GluedVertex V K t ⊕ Fin r),
      IsMinorSaturated H G' ∧
      G'.edgeSet.ncard ≤ (gluedCopies G K t).edgeSet.ncard + r * (Fintype.card V + r) := by
  classical
  let G₀ : SimpleGraph (GluedVertex V K t ⊕ Fin r) := gluedCopies G K t ⊕g (⊥ : SimpleGraph (Fin r))
  have hfree₀ : ¬ IsMinor H G₀ := not_isMinor_addIsolated hnoiso hsat.1 r
  obtain ⟨G', hle, hsat'⟩ := exists_isMinorSaturated_ge hfree₀
  refine ⟨G', hsat', ?_⟩
  have hno_new_inl : ∀ u v : GluedVertex V K t,
      G'.Adj (Sum.inl u) (Sum.inl v) ↔ (gluedCopies G K t).Adj u v := by
    intro u v
    refine ⟨fun h ↦ ?_, fun h ↦ hle h⟩
    by_contra hnadj
    have hne : u ≠ v := fun heq ↦ G'.loopless.irrefl (Sum.inl u) (heq ▸ h)
    have hmin := hsat.2 hne hnadj
    have hemb : IsMinor (gluedCopies G K t ⊔ SimpleGraph.edge u v) G' :=
      IsMinor.of_injective_of_adj Sum.inl_injective fun a b hab ↦ by
        have hab' : (gluedCopies G K t).Adj a b ∨
            ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b) := by
          simpa [sup_adj, SimpleGraph.edge_adj] using hab
        rcases hab' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hle hG
        · exact h
        · exact h.symm
    exact hsat'.1 (hmin.trans hemb)
  have hone_copy : ∀ a : Fin r, ∀ (i j : Fin t) (x y : {v : V // v ∉ K}),
      G'.Adj (Sum.inr a) (Sum.inl (Sum.inr (i, x))) →
      G'.Adj (Sum.inr a) (Sum.inl (Sum.inr (j, y))) → i = j := by
    intro a i j x y hx hy
    by_contra hij
    let u : GluedVertex V K t := Sum.inr (i, x)
    let v : GluedVertex V K t := Sum.inr (j, y)
    have huv_ne : u ≠ v := fun h ↦ hij (congrArg Prod.fst (Sum.inr.inj h))
    have huv_nadj : ¬ (gluedCopies G K t).Adj u v := fun h ↦ hij h.1
    have hmin := hsat.2 huv_ne huv_nadj
    exact hsat'.1 (isMinor_of_common_neighbor_extra (G := gluedCopies G K t) (G' := G')
      (fun _ _ hpq ↦ hle hpq) hmin a hx hy)
  have hdeg_extra : ∀ a : Fin r, G'.degree (Sum.inr a) ≤ Fintype.card V + r := by
    intro a
    let f : {z : GluedVertex V K t ⊕ Fin r // G'.Adj (Sum.inr a) z} → V ⊕ Fin r := fun z ↦
      match z.1 with
      | Sum.inl (Sum.inl b) => Sum.inl b.1
      | Sum.inl (Sum.inr (_, b)) => Sum.inl b.1
      | Sum.inr c => Sum.inr c
    have hf : Function.Injective f := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      apply Subtype.ext
      rcases z₁ with (b₁ | ⟨i₁, b₁⟩) | c₁ <;> rcases z₂ with (b₂ | ⟨i₂, b₂⟩) | c₂ <;>
        simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
      · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext heq))
      · exact (b₂.2 (heq ▸ b₁.2)).elim
      · exact (b₁.2 (heq.symm ▸ b₂.2)).elim
      · have hij := hone_copy a i₁ i₂ b₁ b₂ hz₁ hz₂
        exact congrArg Sum.inl (congrArg Sum.inr (Prod.ext hij (Subtype.ext heq)))
      · exact congrArg Sum.inr heq
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_sum, Fintype.card_fin] at hcard
    have hdeg_eq : G'.degree (Sum.inr a) =
        Fintype.card {z : GluedVertex V K t ⊕ Fin r // G'.Adj (Sum.inr a) z} := by
      rw [SimpleGraph.degree, ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun z ↦ ⟨z.1, (mem_neighborFinset G' (Sum.inr a) z.1).mp z.2⟩,
         fun z ↦ ⟨z.1, (mem_neighborFinset G' (Sum.inr a) z.1).mpr z.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    omega
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  let E_inl := G'.edgeFinset.filter fun e ↦ ∀ z ∈ e, z.isLeft
  let E_ext := G'.edgeFinset.filter fun e ↦ ∃ a : Fin r, Sum.inr a ∈ e
  have hEsplit : G'.edgeFinset.card ≤ E_inl.card + E_ext.card := by
    calc G'.edgeFinset.card ≤ (E_inl ∪ E_ext).card := Finset.card_le_card fun e he ↦ by
          rw [Finset.mem_union]
          by_cases h : ∀ z ∈ e, z.isLeft
          · exact Or.inl (Finset.mem_filter.mpr ⟨he, h⟩)
          · push Not at h
            obtain ⟨z, hze, hz⟩ := h
            cases z with
            | inl _ => simp at hz
            | inr a => exact Or.inr (Finset.mem_filter.mpr ⟨he, a, hze⟩)
      _ ≤ E_inl.card + E_ext.card := Finset.card_union_le _ _
  have hEinl_le : E_inl.card ≤ (gluedCopies G K t).edgeFinset.card := by
    have hmap : E_inl ⊆ (gluedCopies G K t).edgeFinset.map
        ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩ := by
      intro e he
      obtain ⟨heG', hleft⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hx := hleft x (Sym2.mem_mk_left x y)
        have hy := hleft y (Sym2.mem_mk_right x y)
        cases x with
        | inr _ => simp at hx
        | inl u =>
          cases y with
          | inr _ => simp at hy
          | inl v =>
            rw [Finset.mem_map]
            refine ⟨s(u, v), ?_, rfl⟩
            rw [mem_edgeFinset] at heG' ⊢
            exact (hno_new_inl u v).mp heG'
    calc E_inl.card ≤ ((gluedCopies G K t).edgeFinset.map _).card := Finset.card_le_card hmap
      _ = (gluedCopies G K t).edgeFinset.card := Finset.card_map _
  have hEext_le : E_ext.card ≤ r * (Fintype.card V + r) := by
    calc E_ext.card ≤
          (Finset.univ.biUnion fun a : Fin r ↦ G'.incidenceFinset (Sum.inr a)).card := by
          refine Finset.card_le_card fun e he ↦ ?_
          obtain ⟨heG', a, hae⟩ := Finset.mem_filter.mp he
          rw [Finset.mem_biUnion]
          exact ⟨a, Finset.mem_univ a,
            (SimpleGraph.mem_incidenceFinset (G := G') (v := Sum.inr a) (e := e)).mpr
              ⟨mem_edgeFinset.mp heG', hae⟩⟩
      _ ≤ ∑ a : Fin r, (G'.incidenceFinset (Sum.inr a)).card := Finset.card_biUnion_le
      _ = ∑ a : Fin r, G'.degree (Sum.inr a) :=
          Finset.sum_congr rfl fun a _ ↦ G'.card_incidenceFinset_eq_degree (Sum.inr a)
      _ ≤ ∑ _ : Fin r, (Fintype.card V + r) := Finset.sum_le_sum fun a _ ↦ hdeg_extra a
      _ = r * (Fintype.card V + r) := by simp
  omega

/-- Converts a family of $\mathcal{M}(H)$-saturated `gluedCopies G K t` (for all `t ≥ 1`) into a
linear `O(1)` upper bound on `minorSat n H` for all `n : ℕ`. -/
theorem exists_minorSat_le_linear_of_glued [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {K : Finset V}
    (hnoiso : ∀ w : W, ∃ w' : W, H.Adj w w')
    (hKlt : K.card < Fintype.card V)
    (hKclique : ∀ ⦃x y : V⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y)
    (hsat : ∀ t : ℕ, 1 ≤ t → IsMinorSaturated H (gluedCopies G K t)) :
    ∃ C : ℝ, ∀ n : ℕ,
      (minorSat n H : ℝ) ≤
        (((G.edgeSet.ncard - K.card.choose 2 : ℕ) : ℝ) /
          ((Fintype.card V - K.card : ℕ) : ℝ)) * (n : ℝ) + C := by
  classical
  set dV : ℕ := Fintype.card V - K.card
  set dE : ℕ := G.edgeSet.ncard - K.card.choose 2
  have hdV_pos : 0 < dV := Nat.sub_pos_of_lt hKlt
  have hdV_real : (0 : ℝ) < (dV : ℝ) := Nat.cast_pos.mpr hdV_pos
  let C : ℝ := ((K.card + dV).choose 2 : ℝ) + (K.card.choose 2 : ℝ) +
    ((dV * (Fintype.card V + dV) : ℕ) : ℝ)
  refine ⟨C, fun n ↦ ?_⟩
  by_cases hsmall : n < K.card + dV
  · have hHne : H ≠ ⊥ := by
      intro hbot
      apply (hsat 1 le_rfl).1
      refine (isMinor_iff H _).mpr ⟨fun w ↦ ?_, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · exact False.elim (by obtain ⟨w', h⟩ := hnoiso w; rw [hbot] at h; exact h)
      · intro w; obtain ⟨w', h⟩ := hnoiso w; rw [hbot] at h; exact h.elim
      · intro w; obtain ⟨w', h⟩ := hnoiso w; rw [hbot] at h; exact h.elim
      · intro u _ _; obtain ⟨w', h⟩ := hnoiso u; rw [hbot] at h; exact h.elim
      · intro _ _ huv; rw [hbot] at huv; exact huv.elim
    obtain ⟨G₁, _, hcard₁⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) hHne
    have hle_choose : minorSat n H ≤ (K.card + dV).choose 2 := by
      rw [← hcard₁, ncard_edgeSet_eq_card_edgeFinset]
      calc G₁.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card :=
            Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
        _ = n.choose 2 := by
            rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        _ ≤ (K.card + dV).choose 2 := Nat.choose_le_choose 2 (le_of_lt hsmall)
    have h1 : (minorSat n H : ℝ) ≤ ((K.card + dV).choose 2 : ℝ) := Nat.cast_le.mpr hle_choose
    have hnonneg : (0 : ℝ) ≤ ((dE : ℝ) / (dV : ℝ)) * (n : ℝ) := by positivity
    have hC1 : ((K.card + dV).choose 2 : ℝ) ≤ C := by
      dsimp [C]
      have h2 : (0 : ℝ) ≤ (K.card.choose 2 : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ ((dV * (Fintype.card V + dV) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  · push Not at hsmall
    set t : ℕ := (n - K.card) / dV
    set r : ℕ := (n - K.card) % dV
    have ht_pos : 1 ≤ t := Nat.div_pos (by omega) hdV_pos
    have hr_lt : r < dV := Nat.mod_lt _ hdV_pos
    have hn_eq : K.card + t * dV + r = n := by
      have hdm := Nat.div_add_mod (n - K.card) dV
      change dV * t + r = n - K.card at hdm
      rw [mul_comm] at hdm
      omega
    obtain ⟨G', hsat', hle_edges⟩ :=
      exists_isMinorSaturated_pad_gluedCopies hnoiso (hsat t ht_pos) r
    have hcard_G' : Fintype.card (GluedVertex V K t ⊕ Fin r) = n := by
      rw [Fintype.card_sum, card_gluedVertex K t, Fintype.card_fin]
      exact hn_eq
    have hsat_le : minorSat n H ≤ G'.edgeSet.ncard :=
      minorSat_le_of_isMinorSaturated hcard_G' hsat'
    have hglued_edges : (gluedCopies G K t).edgeSet.ncard = K.card.choose 2 + t * dE :=
      ncard_edgeSet_gluedCopies G K hKclique t
    have hbound_nat : minorSat n H ≤
        K.card.choose 2 + t * dE + dV * (Fintype.card V + dV) := by
      have hr_le : r * (Fintype.card V + r) ≤ dV * (Fintype.card V + dV) :=
        Nat.mul_le_mul (le_of_lt hr_lt) (Nat.add_le_add_left (le_of_lt hr_lt) _)
      omega
    have htdV_le : (t : ℝ) * (dV : ℝ) ≤ (n : ℝ) := by
      have : t * dV ≤ n := by omega
      exact_mod_cast this
    have ht_le : (t : ℝ) ≤ (n : ℝ) / (dV : ℝ) := (le_div_iff₀ hdV_real).mpr htdV_le
    have hte_le : (t : ℝ) * (dE : ℝ) ≤ ((dE : ℝ) / (dV : ℝ)) * (n : ℝ) := by
      calc (t : ℝ) * (dE : ℝ) ≤ ((n : ℝ) / (dV : ℝ)) * (dE : ℝ) :=
            mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg _)
        _ = ((dE : ℝ) / (dV : ℝ)) * (n : ℝ) := by ring
    have hbound_real : (minorSat n H : ℝ) ≤
        (K.card.choose 2 : ℝ) + (t : ℝ) * (dE : ℝ) +
          ((dV * (Fintype.card V + dV) : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    have hnonneg : (0 : ℝ) ≤ ((K.card + dV).choose 2 : ℝ) := Nat.cast_nonneg _
    dsimp [C]
    linarith

/-! ### 5. Introductory Lower Bound (`main.tex:28`) -/

/-- If `H` is connected with at least `3` vertices, then no $\mathcal{M}(H)$-saturated graph can
have two distinct isolated vertices, and therefore `sat(n, M(H)) ≥ (n - 1) / 2`. -/
theorem intro_lower_bound [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 3 ≤ Fintype.card W) (n : ℕ) :
    n - 1 ≤ 2 * minorSat n H := by
  classical
  have hHne : H ≠ ⊥ := by
    intro hbot
    obtain ⟨w₁⟩ := hconn.nonempty
    have hex : ∃ w₂ : W, w₂ ≠ w₁ := by
      by_contra h
      push Not at h
      have hsub : Subsingleton W := ⟨fun a b ↦ (h a).trans (h b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w₂, hne⟩ := hex
    obtain ⟨p⟩ := hconn w₁ w₂
    cases p with
    | nil => exact hne rfl
    | cons hadj _ => rw [hbot] at hadj; exact hadj
  obtain ⟨G, hsat, hGcard⟩ := exists_isMinorSaturated_ncard_edgeSet_eq (n := n) hHne
  rw [← hGcard]
  have hat_most_one : ∀ u v : Fin n, G.degree u = 0 → G.degree v = 0 → u = v := by
    intro u v hu hv
    by_contra hne
    have hnadj : ¬ G.Adj u v := fun h ↦ by
      have : 0 < G.degree u := by
        rw [SimpleGraph.degree, Finset.card_pos]
        exact ⟨v, (mem_neighborFinset G u v).mpr h⟩
      omega
    have hmin := hsat.2 hne hnadj
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
    have hcomp : ∀ x ∈ ({u, v} : Set (Fin n)), ∀ y : Fin n,
        (G ⊔ SimpleGraph.edge u v).Adj x y → y ∈ ({u, v} : Set (Fin n)) := by
      intro x hx y hxy
      have hxy' : G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
        simpa [sup_adj, SimpleGraph.edge_adj] using hxy
      rcases hxy' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rcases hx with rfl | rfl
        · have : 0 < G.degree x := by
            rw [SimpleGraph.degree, Finset.card_pos]
            exact ⟨y, (mem_neighborFinset G x y).mpr hG⟩
          omega
        · have : 0 < G.degree x := by
            rw [SimpleGraph.degree, Finset.card_pos]
            exact ⟨y, (mem_neighborFinset G x y).mpr hG⟩
          omega
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hdisj_or_sub : ∀ w : W, B w ⊆ {u, v} ∨ Disjoint (B w) {u, v} := by
      intro w
      by_cases hex : ∃ x ∈ B w, x ∈ ({u, v} : Set (Fin n))
      · left
        obtain ⟨x, hxw, hxuv⟩ := hex
        intro y hyw
        obtain ⟨p⟩ := hB.connected w ⟨x, hxw⟩ ⟨y, hyw⟩
        have hstay : ∀ {a b : B w}, ((G ⊔ SimpleGraph.edge u v).induce (B w)).Walk a b →
            a.1 ∈ ({u, v} : Set (Fin n)) → b.1 ∈ ({u, v} : Set (Fin n)) := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | @cons a₁ a₂ _ h12 _ ih => exact ih (hcomp a₁.1 ha a₂.1 h12)
        exact hstay p hxuv
      · right
        rw [Set.disjoint_left]
        intro x hxw hxuv; exact hex ⟨x, hxw, hxuv⟩
    have hnot_all_sub : ¬ ∀ w : W, B w ⊆ {u, v} := by
      intro hall
      let f : W → ({u, v} : Finset (Fin n)) := fun w ↦
        ⟨(hB.nonempty w).choose, by
          have := hall w (hB.nonempty w).choose_spec
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          simp [this]⟩
      have hf : Function.Injective f := by
        intro w₁ w₂ heq
        by_contra hne'
        have h1 : (f w₁).1 ∈ B w₁ := (hB.nonempty w₁).choose_spec
        have h2 : (f w₂).1 ∈ B w₂ := (hB.nonempty w₂).choose_spec
        have hv : (f w₁).1 = (f w₂).1 := congrArg Subtype.val heq
        exact Set.disjoint_left.mp (hB.disjoint hne') h1 (hv ▸ h2)
      have hc := Fintype.card_le_of_injective f hf
      have hc2 : Fintype.card ({u, v} : Finset (Fin n)) ≤ 2 := by
        rw [Fintype.card_coe]; exact Finset.card_le_two
      omega
    have hall_disj : ∀ w : W, Disjoint (B w) {u, v} := by
      push Not at hnot_all_sub
      obtain ⟨w₀, hw₀⟩ := hnot_all_sub
      have hw₀d : Disjoint (B w₀) {u, v} := (hdisj_or_sub w₀).resolve_left hw₀
      intro w
      obtain ⟨p⟩ := hconn w₀ w
      have hwalk : ∀ {a b : W}, H.Walk a b → Disjoint (B a) {u, v} → Disjoint (B b) {u, v} := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro had
          apply ih
          rcases hdisj_or_sub b with hb | hb
          · exfalso
            obtain ⟨x, hxa, y, hyb, hxy⟩ := hB.exists_adj hab
            have hxuv := hcomp y (hb hyb) x hxy.symm
            exact Set.disjoint_left.mp had hxa hxuv
          · exact hb
      exact hwalk p hw₀d
    apply hsat.1
    refine (isMinor_iff H G).mpr
      ⟨B, (isMinorModel_iff _ _ _).mpr ⟨hB.nonempty, ?_, fun _ _ h ↦ hB.disjoint h, ?_⟩⟩
    · intro w
      have hne_w : Nonempty (B w) := (hB.nonempty w).to_subtype
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := hB.connected w a b
      induction p with
      | nil => exact .refl _
      | @cons p₁ p₂ _ h12 _ ih =>
        have hadjG : (G.induce (B w)).Adj p₁ p₂ := by
          have h12' : G.Adj p₁.1 p₂.1 ∨
              ((p₁.1 = u ∧ p₂.1 = v ∨ p₁.1 = v ∧ p₂.1 = u) ∧ p₁.1 ≠ p₂.1) := by
            simpa [sup_adj, SimpleGraph.edge_adj] using h12
          rcases h12' with hG | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
          · exact hG
          · exact (Set.disjoint_left.mp (hall_disj w) p₁.2 (Or.inl h1)).elim
          · exact (Set.disjoint_left.mp (hall_disj w) p₁.2 (Or.inr h1)).elim
        exact hadjG.reachable.trans ih
    · intro w₁ w₂ h12
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj h12
      have hxy' : G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
        simpa [sup_adj, SimpleGraph.edge_adj] using hxy
      rcases hxy' with hG | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨x, hx, y, hy, hG⟩
      · exact (Set.disjoint_left.mp (hall_disj w₁) hx (Or.inl rfl)).elim
      · exact (Set.disjoint_left.mp (hall_disj w₁) hx (Or.inr rfl)).elim
  rw [ncard_edgeSet_eq_card_edgeFinset, ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
  let Z := Finset.univ.filter fun v : Fin n ↦ G.degree v = 0
  have hZcard : Z.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
    hat_most_one u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hpos : ∀ v ∈ Finset.univ \ Z, 1 ≤ G.degree v := by
    intro v hv
    have hnot : v ∉ Z := (Finset.mem_sdiff.mp hv).2
    have hne0 : G.degree v ≠ 0 := fun h0 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩)
    omega
  calc n - 1 ≤ (Finset.univ \ Z).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
    _ = ∑ _ ∈ Finset.univ \ Z, 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ \ Z, G.degree v := Finset.sum_le_sum hpos
    _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum_of_subset Finset.sdiff_subset

end

end Papers.arxiv_2012_03155
