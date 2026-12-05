module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Papers.arxiv_2011_10403.MinimalPrimeGraphs

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian Paths and Cycles in Minimal Prime Graphs

This module formalizes Section 5 of Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime
Graphs of Solvable Groups* (`arXiv:2011.10403`), on Mathlib's `SimpleGraph.IsHamiltonian` and
`SimpleGraph.HasHamiltonianPath`.

## Main declarations and source correspondence

- Proposition 5.1 (`Graph_Theory.tex`, L677–683): `hasHamiltonianPath_completeBridgeGraph`,
  `not_isHamiltonian_completeBridgeGraph`.
- Proposition 5.2 (L689–696): `DirectedHamPath`, `revDirectedHamPath`, `HamPathRevRel`,
  `hamPathRevSetoid`, `UndirectedHamPath`, `card_directedHamPath_completeBridgeGraph`,
  `card_undirectedHamPath_completeBridgeGraph`.
- Theorem 5.3 (L724–753): `isHamiltonian_of_isMPG`.
- Theorem 5.4 (L785–787): `HasSharedBridgeSpanning`,
  `not_isHamiltonian_iff_of_isSolvablePrimeGraph`,
  `not_isHamiltonian_iff_of_isSolvablePrimeGraph_four_le`.

## Formalization notes

In Section 5, Theorem 5.4 (L785–787) states that a solvable prime graph $\Gamma$ is
non-Hamiltonian iff it is disconnected with two complete components or contains a complete bridge
graph with all extra edges sharing one bridge vertex. The reverse implication fails for
$K_3 = B_{2,1} + \{u_1 v_0\}$, whose sole extra edge meets the bridge vertex $v_0$ of $K_1$ yet
is Hamiltonian. `not_isHamiltonian_iff_of_isSolvablePrimeGraph` isolates $B_{1,1}$ and $B_{2,1}$
and restricts `HasSharedBridgeSpanning` to $m \ge n \ge 2$, while
`not_isHamiltonian_iff_of_isSolvablePrimeGraph_four_le` recovers the exact statement for
`4 ≤ Fintype.card V`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Walk Constructions and Cut-Vertex Obstruction -/

section WalkHelpers

private def walkOfFun {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    (L : ℕ) → (∀ k < L, G.Adj (f k) (f (k + 1))) → G.Walk (f 0) (f L)
  | 0, _ => Walk.nil
  | L + 1, hf => (walkOfFun f L fun k hk ↦ hf k (by omega)).concat (hf L (by omega))

private lemma walkOfFun_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (L : ℕ)
    (hf : ∀ k < L, G.Adj (f k) (f (k + 1))) :
    (walkOfFun f L hf).support = (List.range (L + 1)).map f := by
  induction L with
  | zero => simp [walkOfFun]
  | succ L ih => simp [walkOfFun, Walk.support_concat, ih, List.range_succ, List.map_append]

private lemma walkOfFun_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (L : ℕ)
    (hf : ∀ k < L, G.Adj (f k) (f (k + 1))) : (walkOfFun f L hf).length = L := by
  have h := congrArg List.length (walkOfFun_support f L hf)
  rw [Walk.length_support, List.length_map, List.length_range] at h; omega

private lemma walkOfFun_getVert {V : Type*} {G : SimpleGraph V} (f : ℕ → V) (L : ℕ)
    (hf : ∀ k < L, G.Adj (f k) (f (k + 1))) {i : ℕ} (hi : i ≤ L) :
    (walkOfFun f L hf).getVert i = f i := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [walkOfFun_length]; exact hi)]
  simp [walkOfFun_support]

private lemma cliquePath_aux {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    ∀ (l : List V) (u t : V), u ∈ S → t ∈ S → u ≠ t →
      (∀ x ∈ l, x ∈ S) → l.Nodup → u ∉ l → t ∉ l →
      ∃ p : G.Walk u t, p.IsPath ∧ ∀ v : V, v ∈ p.support ↔ v = u ∨ v ∈ l ∨ v = t
  | [], u, t, huS, htS, hut, _, _, _, _ =>
    ⟨Walk.cons (hS u huS t htS hut) Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hut]), fun _ ↦ by simp⟩
  | x :: xs, u, t, huS, htS, hut, hlS, hlNodup, huNot, htNot => by
    have hxS := hlS x List.mem_cons_self
    have hux : u ≠ x := fun h ↦ huNot (h ▸ List.mem_cons_self)
    obtain ⟨q, hq, hq_mem⟩ := cliquePath_aux hS xs x t hxS htS
      (fun h ↦ htNot (h ▸ List.mem_cons_self)) (fun y hy ↦ hlS y (List.mem_cons_of_mem x hy))
      hlNodup.of_cons (List.nodup_cons.mp hlNodup).1 (fun h ↦ htNot (List.mem_cons_of_mem x h))
    refine ⟨Walk.cons (hS u huS x hxS hux) q, Walk.IsPath.cons hq fun h ↦ by
      rcases (hq_mem u).mp h with rfl | hm | rfl
      exacts [hux rfl, huNot (List.mem_cons_of_mem x hm), hut rfl],
      fun v ↦ by rw [Walk.support_cons, List.mem_cons, hq_mem v, List.mem_cons]; tauto⟩

private lemma cliqueWalk {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) {s t : V}
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) :
    ∃ p : G.Walk s t, p.IsPath ∧ ∀ v : V, v ∈ p.support ↔ v ∈ S := by
  classical
  let M : Finset V := (S.erase s).erase t
  obtain ⟨p, hp, hmem⟩ := cliquePath_aux hS M.toList s t hs ht hst
    (fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hx)))
    (Finset.nodup_toList M)
    (fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_toList.mp h))).1 rfl)
    (fun h ↦ (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl)
  refine ⟨p, hp, fun v ↦ ?_⟩; rw [hmem v, Finset.mem_toList]
  by_cases hvs : v = s; · simp [hvs, hs]
  · by_cases hvt : v = t <;> simp [M, hvs, hvt, ht]

private lemma isPath_append_cons {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {p : G.Walk a b} {q : G.Walk c d} (hp : p.IsPath) (hq : q.IsPath) (hbc : G.Adj b c)
    (hdisj : ∀ v : V, ¬ (v ∈ p.support ∧ v ∈ q.support)) :
    (p.append (Walk.cons hbc q)).IsPath ∧
      ∀ v : V, v ∈ (p.append (Walk.cons hbc q)).support ↔ v ∈ p.support ∨ v ∈ q.support := by
  have hsupp : (p.append (Walk.cons hbc q)).support = p.support ++ q.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  refine ⟨(Walk.isPath_def _).mpr ?_, fun v ↦ by rw [hsupp, List.mem_append]⟩
  rw [hsupp, List.nodup_append]
  exact ⟨hp.support_nodup, hq.support_nodup, fun x hx y hy hxy ↦ hdisj x ⟨hx, hxy ▸ hy⟩⟩

private lemma isHamiltonian_of_isPath_cov_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) {u v : V} {p : G.Walk u v}
    (hp_path : p.IsPath) (hcov : ∀ w, w ∈ p.support) (hvu : G.Adj v u) : G.IsHamiltonian := by
  have hp : p.IsHamiltonian := hp_path.isHamiltonian_of_mem hcov
  have hlen : 2 ≤ p.length := by rw [hp.length_eq]; omega
  have hedges : s(v, u) ∉ p.edges := by
    cases p with
    | nil => simp at hlen
    | @cons _ x _ hux p' =>
      rw [Walk.edges_cons, List.mem_cons]
      have hnd := hp_path.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      rintro (heq | hmem)
      · rcases Sym2.eq_iff.mp heq with ⟨hvu_eq, _⟩ | ⟨hvx, _⟩
        · exact G.ne_of_adj hvu hvu_eq
        · cases p' with
          | nil => simp at hlen
          | @cons _ y _ hxy q =>
            have hnd' := hnd.2; rw [Walk.support_cons, List.nodup_cons] at hnd'
            exact hnd'.1 (hvx ▸ Walk.end_mem_support q)
      · exact hnd.1 (Walk.snd_mem_support_of_mem_edges p' hmem)
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨(Walk.cons_isCycle_iff p hvu).mpr ⟨hp_path, hedges⟩,
      by rw [Walk.length_cons, hp.length_eq]; omega⟩).isHamiltonian

private lemma isHamiltonian_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsHamiltonian) : H.IsHamiltonian := fun hcard ↦ by
  obtain ⟨a, p, hp⟩ := hG (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

private lemma walk_stay_in_set {V : Type*} {G : SimpleGraph V} (v₀ : V) (S : Set V)
    (hstep : ∀ x y : V, x ≠ v₀ → x ∈ S → y ≠ v₀ → G.Adj x y → y ∈ S) :
    ∀ {a b : V} (w : G.Walk a b), v₀ ∉ w.support → a ∈ S → ∀ z ∈ w.support, z ∈ S := by
  intro a b w; induction w with
  | nil => intro _ ha z hz; rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | @cons a x b hax w' ih =>
    intro hnot ha z hz; rw [Walk.support_cons, List.mem_cons] at hnot hz; push Not at hnot
    rcases hz with rfl | hz'; · exact ha
    · exact ih hnot.2 (hstep a x (Ne.symm hnot.1) ha
        (fun h ↦ hnot.2 (h ▸ Walk.start_mem_support w')) hax) z hz'

private lemma not_isHamiltonian_of_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v₀ : V) (S : Set V) (hv₀ : v₀ ∉ S) (a₀ : V) (ha₀ : a₀ ∈ S)
    (b₀ : V) (hb₀S : b₀ ∉ S) (hb₀_ne : b₀ ≠ v₀)
    (hstep : ∀ x y : V, x ∈ S → y ≠ v₀ → G.Adj x y → y ∈ S) : ¬ G.IsHamiltonian := by
  have ha₀_ne : a₀ ≠ v₀ := fun h ↦ hv₀ (h ▸ ha₀)
  have ha₀_ne_b₀ : a₀ ≠ b₀ := fun h ↦ hb₀S (h ▸ ha₀)
  have hcard : 3 ≤ Fintype.card V := by
    have hsub : ({v₀, a₀, b₀} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rwa [Finset.card_insert_of_notMem (by simp [ha₀_ne.symm, hb₀_ne.symm]),
      Finset.card_pair ha₀_ne_b₀] at hsub
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  intro hH; obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle v₀
  let q := c.tail; have hq_ham : q.IsHamiltonian := hc.isHamiltonian_tail
  have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by rw [hq_ham.length_eq]; omega)
  have hv₀_not : v₀ ∉ q.dropLast.support := by
    have hnd := hq_ham.isPath.support_nodup
    rw [← Walk.support_dropLast_concat hq_nn, List.nodup_append'] at hnd
    exact fun hm ↦ hnd.2.2 hm List.mem_cons_self
  have hmem_drop : ∀ z : V, z ≠ v₀ → z ∈ q.dropLast.support := fun z hzne ↦ by
    have hm := hq_ham.mem_support z
    rw [← Walk.support_dropLast_concat hq_nn, List.mem_append, List.mem_singleton] at hm
    exact hm.resolve_right hzne
  by_cases hstart : c.snd ∈ S
  · exact hb₀S (walk_stay_in_set v₀ S (fun x y _ hx hy hxy ↦ hstep x y hx hy hxy)
      q.dropLast hv₀_not hstart b₀ (hmem_drop b₀ hb₀_ne))
  · exact walk_stay_in_set v₀ Sᶜ (fun x y hx_ne hx _ hxy hyS ↦ hx (hstep y x hyS hx_ne hxy.symm))
      q.dropLast hv₀_not hstart a₀ (hmem_drop a₀ ha₀_ne) ha₀

private lemma not_isHamiltonian_of_sharedBridge_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m n : ℕ} (hm2 : 2 ≤ m) (hn : 1 ≤ n) (e : Fin m ⊕ Fin n ≃ V)
    (hL : ∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → i.val = 0) :
    ¬ G.IsHamiltonian := by
  refine not_isHamiltonian_of_cutVertex (e (.inl ⟨0, by omega⟩))
    (Set.range fun j : Fin n ↦ e (.inr j)) (by rintro ⟨j, h⟩; cases e.injective h)
    (e (.inr ⟨0, hn⟩)) ⟨⟨0, hn⟩, rfl⟩ (e (.inl ⟨1, hm2⟩))
    (by rintro ⟨j, h⟩; cases e.injective h) (e.injective.ne (by simp [Fin.ext_iff])) ?_
  rintro x y ⟨j, rfl⟩ hy hadj; obtain ⟨z, rfl⟩ := e.surjective y
  rcases z with i | k
  · exact (hy (congrArg (fun t ↦ e (.inl t)) (Fin.ext (hL i j hadj.symm)))).elim
  · exact ⟨k, rfl⟩

end WalkHelpers

/-! ### 2. Complete Bridge Graphs: Hamiltonian Paths and Counting (Propositions 5.1 & 5.2) -/

section BridgeHamiltonianAndCounting

/-- Directed Hamiltonian paths of a simple graph `G`. -/
abbrev DirectedHamPath {V : Type*} (G : SimpleGraph V) [DecidableEq V] : Type _ :=
  Σ u v : V, {p : G.Walk u v // p.IsHamiltonian}

/-- Reversal involution on `DirectedHamPath G`. -/
def revDirectedHamPath {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (x : DirectedHamPath G) : DirectedHamPath G :=
  ⟨x.2.1, x.1, x.2.2.1.reverse, x.2.2.2.reverse⟩

/-- Applying `revDirectedHamPath` twice recovers the original directed Hamiltonian path. -/
@[simp]
theorem revDirectedHamPath_revDirectedHamPath {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (x : DirectedHamPath G) : revDirectedHamPath (revDirectedHamPath x) = x := by
  rcases x with ⟨u, v, p, hp⟩; dsimp [revDirectedHamPath]; simp only [Walk.reverse_reverse]

/-- Equivalence relation identifying a directed Hamiltonian path with its reversal. -/
def HamPathRevRel {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (x y : DirectedHamPath G) : Prop := x = y ∨ x = revDirectedHamPath y

/-- Definitional expansion of `HamPathRevRel`. -/
theorem hamPathRevRel_def {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (x y : DirectedHamPath G) : HamPathRevRel x y = (x = y ∨ x = revDirectedHamPath y) := by rfl

/-- Characterization of `HamPathRevRel`. -/
@[simp]
theorem hamPathRevRel_iff {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (x y : DirectedHamPath G) : HamPathRevRel x y ↔ x = y ∨ x = revDirectedHamPath y := by rfl

/-- Setoid on `DirectedHamPath G` induced by path reversal. -/
def hamPathRevSetoid {V : Type*} (G : SimpleGraph V) [DecidableEq V] :
    Setoid (DirectedHamPath G) where
  r := HamPathRevRel
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    by rintro x y (rfl | rfl)
       exacts [Or.inl rfl, Or.inr (revDirectedHamPath_revDirectedHamPath y).symm],
    by rintro x y z (rfl | rfl) (rfl | rfl)
       exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl,
         Or.inl (revDirectedHamPath_revDirectedHamPath z)]⟩

/-- Undirected Hamiltonian paths of `G` as directed Hamiltonian paths modulo reversal. -/
def UndirectedHamPath {V : Type*} (G : SimpleGraph V) [DecidableEq V] : Type _ :=
  Quotient (hamPathRevSetoid G)

private lemma directedHamPath_ext {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {x y : DirectedHamPath G} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (hsupp : x.2.2.1.support = y.2.2.1.support) : x = y := by
  rcases x with ⟨u₁, v₁, p₁, hp₁⟩; rcases y with ⟨u₂, v₂, p₂, hp₂⟩
  dsimp at h1 h2 hsupp; subst h1 h2; have hp : p₁ = p₂ := Walk.ext_support hsupp; subst hp; rfl

private def hamSeqFun {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) (k : ℕ) : Fin m ⊕ Fin n :=
  if h1 : k < m - 1 then .inl ⟨(p.1 ⟨k, h1⟩).val + 1, by omega⟩
  else if h2 : k < m then .inl ⟨0, hm⟩
  else if h3 : k = m then .inr ⟨0, hn⟩
  else if h4 : k < m + n then .inr ⟨(p.2 ⟨k - m - 1, by omega⟩).val + 1, by omega⟩
  else .inr ⟨0, hn⟩

private lemma hamSeqFun_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1)))
    {i j : ℕ} (hi : i < m + n) (hj : j < m + n)
    (heq : hamSeqFun hm hn p i = hamSeqFun hm hn p j) : i = j := by
  unfold hamSeqFun at heq; split_ifs at heq
  all_goals first
    | omega | (cases heq)
    | (simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq; omega)
    | (simp only [Sum.inl.injEq, Fin.ext_iff] at heq
       exact congrArg Fin.val (p.1.injective (Fin.ext (Nat.succ.inj heq))))
    | (simp only [Sum.inr.injEq, Fin.ext_iff] at heq
       have := congrArg Fin.val (p.2.injective (Fin.ext (Nat.succ.inj heq)))
       change i - m - 1 = j - m - 1 at this; omega)

private lemma hamSeqFun_adj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) :
    ∀ k < m + n - 1, (completeBridgeGraph m n).Adj (hamSeqFun hm hn p k)
      (hamSeqFun hm hn p (k + 1)) := fun k hk ↦ by
  have hne : hamSeqFun hm hn p k ≠ hamSeqFun hm hn p (k + 1) := fun h ↦ by
    have := hamSeqFun_inj hm hn p (by omega) (by omega) h; omega
  rcases h1 : hamSeqFun hm hn p k with i | i <;> rcases h2 : hamSeqFun hm hn p (k + 1) with j | j
  · exact (completeBridgeGraph_adj_inl_inl m n i j).mpr fun hij ↦ hne (by rw [h1, h2, hij])
  · rw [completeBridgeGraph_adj_inl_inr]; unfold hamSeqFun at h1 h2; split_ifs at h1 h2
    all_goals first | omega | (cases h1; cases h2; exact ⟨rfl, rfl⟩)
  · unfold hamSeqFun at h1 h2; split_ifs at h1 h2; all_goals omega
  · exact (completeBridgeGraph_adj_inr_inr m n i j).mpr fun hij ↦ hne (by rw [h1, h2, hij])

private noncomputable def toLeftHamPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) :
    DirectedHamPath (completeBridgeGraph m n) :=
  let w := walkOfFun (hamSeqFun hm hn p) (m + n - 1) (hamSeqFun_adj hm hn p)
  ⟨hamSeqFun hm hn p 0, hamSeqFun hm hn p (m + n - 1), w,
    Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
      ⟨by rw [Walk.isPath_def, walkOfFun_support]
          refine List.Nodup.map_on (fun i hi j hj hij ↦ ?_) List.nodup_range
          rw [List.mem_range] at hi hj; exact hamSeqFun_inj hm hn p (by omega) (by omega) hij,
       by rw [walkOfFun_length, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]⟩⟩

/-- Every complete bridge graph $B_{m,n}$ with $m, n \ge 1$ contains a Hamiltonian path. -/
theorem hasHamiltonianPath_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBridgeGraph m n).HasHamiltonianPath := by
  let x := toLeftHamPath hm hn (Equiv.refl _, Equiv.refl _); exact ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

/-- No complete bridge graph $B_{m,n}$ with $m, n \ge 1$ is Hamiltonian. -/
theorem not_isHamiltonian_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (completeBridgeGraph m n).IsHamiltonian := by
  by_cases hm2 : 2 ≤ m
  · exact not_isHamiltonian_of_sharedBridge_left hm2 hn (Equiv.refl _)
      fun i j h ↦ ((completeBridgeGraph_adj_inl_inr m n i j).mp h).1
  · by_cases hn2 : 2 ≤ n
    · exact not_isHamiltonian_of_sharedBridge_left hn2 hm (Equiv.sumComm (Fin n) (Fin m))
        fun j i h ↦ ((completeBridgeGraph_adj_inr_inl m n j i).mp h).2
    · obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 := by omega
      exact not_isHamiltonian_of_card_eq_two (by simp)

private lemma bridge_crossing {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {x y : Fin m ⊕ Fin n} (hadj : (completeBridgeGraph m n).Adj x y)
    (hx : x.isLeft = true) (hy : y.isLeft = false) :
    x = .inl ⟨0, hm⟩ ∧ y = .inr ⟨0, hn⟩ := by
  rcases x with i | i <;> rcases y with j | j <;> simp at hx hy
  obtain ⟨hi, hj⟩ := (completeBridgeGraph_adj_inl_inr m n i j).mp hadj
  exact ⟨congrArg Sum.inl (Fin.ext hi), congrArg Sum.inr (Fin.ext hj)⟩

private lemma hamWalk_structure {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {u v : Fin m ⊕ Fin n} {w : (completeBridgeGraph m n).Walk u v} (hw : w.IsHamiltonian)
    (hu : u.isLeft = true) :
    v.isLeft = false ∧ (∀ k < m, (w.getVert k).isLeft = true) ∧
    (∀ k, m ≤ k → k < m + n → (w.getVert k).isLeft = false) ∧
    w.getVert (m - 1) = .inl ⟨0, hm⟩ ∧ w.getVert m = .inr ⟨0, hn⟩ := by
  classical
  have hlen : w.length = m + n - 1 := by
    rw [hw.length_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hinj : ∀ i j, i < m + n → j < m + n → w.getVert i = w.getVert j → i = j :=
    fun i j hi hj h ↦ hw.isPath.getVert_injOn (show i ∈ {k | k ≤ w.length} by dsimp; omega)
      (show j ∈ {k | k ≤ w.length} by dsimp; omega) h
  have hmono : ∀ {k₁ k₂}, k₁ < k₂ → k₂ < m + n →
      (w.getVert k₁).isLeft = false → (w.getVert k₂).isLeft = false := by
    intro k₁ k₂ hk12 hk2 hk1R; by_contra hk2L
    have hex_a : ∃ a, a < m + n ∧ (w.getVert a).isLeft = false := ⟨k₁, by omega, hk1R⟩
    set a := Nat.find hex_a
    have ha : a < m + n ∧ (w.getVert a).isLeft = false := Nat.find_spec hex_a
    have ha_pos : 0 < a := by
      by_contra h0; have := ha.2
      rw [show a = 0 by omega, Walk.getVert_zero, hu] at this; cases this
    have ha_prev : (w.getVert (a - 1)).isLeft = true := by
      by_contra h; exact Nat.find_min hex_a (by omega) ⟨by omega, Bool.eq_false_of_not_eq_true h⟩
    have hadj_a := w.adj_getVert_succ (i := a - 1) (by omega)
    rw [Nat.sub_add_cancel ha_pos] at hadj_a
    have hca := bridge_crossing hm hn hadj_a ha_prev ha.2
    have ha_le : a ≤ k₁ := Nat.find_min' hex_a ⟨by omega, hk1R⟩
    have hex_b : ∃ b, a < b ∧ b < m + n ∧ (w.getVert b).isLeft = true :=
      ⟨k₂, by omega, hk2, Bool.eq_true_of_not_eq_false hk2L⟩
    set b := Nat.find hex_b
    have hb : a < b ∧ b < m + n ∧ (w.getVert b).isLeft = true := Nat.find_spec hex_b
    have hb_prev : (w.getVert (b - 1)).isLeft = false := by
      by_cases hba : b - 1 = a; · exact hba ▸ ha.2
      · by_contra h
        exact Nat.find_min hex_b (by omega) ⟨by omega, by omega, Bool.eq_true_of_not_eq_false h⟩
    have hadj_b := w.adj_getVert_succ (i := b - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 0 < b)] at hadj_b
    have hcb := bridge_crossing hm hn hadj_b.symm hb.2.2 hb_prev
    have := hinj (a - 1) b (by omega) hb.2.1 (hca.1.trans hcb.1.symm); omega
  obtain ⟨kR, hkR_eq, hkR_le⟩ :=
    Walk.mem_support_iff_exists_getVert.mp (hw.mem_support (.inr ⟨0, hn⟩))
  have hex_r : ∃ r, r < m + n ∧ (w.getVert r).isLeft = false := ⟨kR, by omega, by rw [hkR_eq]; rfl⟩
  set r := Nat.find hex_r; have hr : r < m + n ∧ (w.getVert r).isLeft = false := Nat.find_spec hex_r
  have hr_lt : ∀ k < r, (w.getVert k).isLeft = true := fun k hk ↦ by
    by_contra h; exact Nat.find_min hex_r hk ⟨by omega, Bool.eq_false_of_not_eq_true h⟩
  have hr_ge : ∀ k, r ≤ k → k < m + n → (w.getVert k).isLeft = false := fun k hkr hk ↦
    (lt_or_eq_of_le hkr).elim (fun hlt ↦ hmono hlt hk hr.2) (fun h ↦ h ▸ hr.2)
  let g : Fin (m + n) → Fin m ⊕ Fin n := fun k ↦ w.getVert k.val
  have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext (hinj i.val j.val i.isLt j.isLt hij)
  have hg_bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by simp [Fintype.card_fin, Fintype.card_sum]⟩
  let L : Finset (Fin (m + n)) := Finset.univ.filter fun k ↦ (g k).isLeft = true
  have hL_card : L.card = m := by
    have himg : L.image g = Finset.univ.image Sum.inl := by
      ext z; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨k, hk, hkz⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ by
        obtain ⟨k, hk⟩ := hg_bij.2 (.inl i); exact ⟨k, by simp [hk], hk.trans hi⟩⟩
      rcases h : g k with i | j; · exact ⟨i, h.symm.trans hkz⟩
      · simp [h] at hk
    rw [← Finset.card_image_of_injective L hg_inj, himg,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hrm : r = m := by
    have hL_range : L.image Fin.val = Finset.range r := by
      ext k; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨fun ⟨j, hj, hjk⟩ ↦ ?_, fun hk ↦ ⟨⟨k, by omega⟩, hr_lt k hk, rfl⟩⟩
      by_contra hge; subst hjk
      exact Bool.false_ne_true ((hr_ge j.val (Nat.le_of_not_lt hge) j.isLt).symm.trans hj)
    have := congrArg Finset.card hL_range
    rw [Finset.card_image_of_injective _ Fin.val_injective, hL_card, Finset.card_range] at this
    exact this.symm
  rw [hrm] at hr_lt hr_ge
  have hadj_m : (completeBridgeGraph m n).Adj (w.getVert (m - 1)) (w.getVert m) := by
    have h := w.adj_getVert_succ (i := m - 1) (by omega); rwa [Nat.sub_add_cancel hm] at h
  have hcross := bridge_crossing hm hn hadj_m (hr_lt (m - 1) (by omega)) (hr_ge m le_rfl (by omega))
  exact ⟨by simpa [← hlen, Walk.getVert_length] using hr_ge (m + n - 1) (by omega) (by omega),
    hr_lt, hr_ge, hcross.1, hcross.2⟩

private lemma toLeftHamPath_isLeft {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) :
    (toLeftHamPath hm hn p).1.isLeft = true := by
  change (hamSeqFun hm hn p 0).isLeft = true; unfold hamSeqFun; split_ifs <;> simp <;> omega

private lemma rev_toLeftHamPath_isLeft {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) :
    (revDirectedHamPath (toLeftHamPath hm hn p)).1.isLeft = false :=
  (hamWalk_structure hm hn (toLeftHamPath hm hn p).2.2.2 (toLeftHamPath_isLeft hm hn p)).1

private lemma toLeftHamPath_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Injective (toLeftHamPath hm hn) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ heq
  have hsupp : (List.range (m + n)).map (hamSeqFun hm hn (σ₁, τ₁)) =
      (List.range (m + n)).map (hamSeqFun hm hn (σ₂, τ₂)) := by
    have h := congrArg (fun x : DirectedHamPath _ ↦ x.2.2.1.support) heq
    simpa only [toLeftHamPath, walkOfFun_support, show m + n - 1 + 1 = m + n by omega] using h
  have hget : ∀ k < m + n, hamSeqFun hm hn (σ₁, τ₁) k = hamSeqFun hm hn (σ₂, τ₂) k := fun k hk ↦ by
    have h := congrArg (fun l ↦ l[k]?) hsupp; simpa [hk] using h
  ext k
  · have h := hget k.val (by omega)
    simp only [hamSeqFun, k.isLt, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at h
    exact Nat.succ.inj h
  · have h := hget (m + 1 + k.val) (by omega)
    have h5 : (⟨m + 1 + k.val - m - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext (by dsimp; omega)
    simp only [hamSeqFun, show ¬ m + 1 + k.val < m - 1 by omega, show ¬ m + 1 + k.val < m by omega,
      show m + 1 + k.val ≠ m by omega, show m + 1 + k.val < m + n by omega, ↓reduceDIte,
      Sum.inr.injEq, Fin.ext_iff] at h
    rw [h5] at h; exact Nat.succ.inj h

private lemma exists_toLeftHamPath {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x : DirectedHamPath (completeBridgeGraph m n)) (hx : x.1.isLeft = true) :
    ∃ p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1)), toLeftHamPath hm hn p = x := by
  classical
  let w := x.2.2.1; have hw : w.IsHamiltonian := x.2.2.2
  have hlen : w.length = m + n - 1 := by
    rw [hw.length_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hst := hamWalk_structure hm hn hw hx
  have hinj_v : ∀ i j, i < m + n → j < m + n → w.getVert i = w.getVert j → i = j :=
    fun i j hi hj h ↦ hw.isPath.getVert_injOn (show i ∈ {r | r ≤ w.length} by dsimp; omega)
      (show j ∈ {r | r ≤ w.length} by dsimp; omega) h
  let σf : Fin (m - 1) → Fin (m - 1) := fun k ↦ match w.getVert k.val with
    | .inl i => ⟨i.val - 1, by have := k.isLt; omega⟩ | .inr _ => ⟨0, by have := k.isLt; omega⟩
  have hσ_val : ∀ k : Fin (m - 1), ∃ i : Fin m, w.getVert k.val = .inl i ∧ 1 ≤ i.val ∧
      (σf k).val = i.val - 1 := fun k ↦ by
    have hkL := hst.2.1 k.val (by omega); rcases h : w.getVert k.val with i | j
    · have hi0 : i.val ≠ 0 := fun hi ↦ by
        have := hinj_v k.val (m - 1) (by omega) (by omega)
          (by rw [h, hst.2.2.2.1]; exact congrArg Sum.inl (Fin.ext hi)); omega
      exact ⟨i, rfl, by omega, by simp [σf, h]⟩
    · simp [h] at hkL
  let τf : Fin (n - 1) → Fin (n - 1) := fun r ↦ match w.getVert (m + 1 + r.val) with
    | .inr j => ⟨j.val - 1, by have := r.isLt; omega⟩ | .inl _ => ⟨0, by have := r.isLt; omega⟩
  have hτ_val : ∀ r : Fin (n - 1), ∃ j : Fin n, w.getVert (m + 1 + r.val) = .inr j ∧
      1 ≤ j.val ∧ (τf r).val = j.val - 1 := fun r ↦ by
    have hrR := hst.2.2.1 (m + 1 + r.val) (by omega) (by omega)
    rcases h : w.getVert (m + 1 + r.val) with i | j; · simp [h] at hrR
    have hj0 : j.val ≠ 0 := fun hj ↦ by
      have := hinj_v (m + 1 + r.val) m (by omega) (by omega)
        (by rw [h, hst.2.2.2.2]; exact congrArg Sum.inr (Fin.ext hj)); omega
    exact ⟨j, rfl, by omega, by simp [τf, h]⟩
  let p : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1)) :=
    (Equiv.ofBijective σf (Finite.injective_iff_bijective.mp fun k₁ k₂ heq ↦ by
        obtain ⟨i₁, hi1, _, _⟩ := hσ_val k₁; obtain ⟨i₂, hi2, _, _⟩ := hσ_val k₂
        have := congrArg Fin.val heq
        exact Fin.ext (hinj_v k₁.val k₂.val (by omega) (by omega)
          (hi1.trans ((congrArg Sum.inl (Fin.ext (by omega))).trans hi2.symm)))),
      Equiv.ofBijective τf (Finite.injective_iff_bijective.mp fun r₁ r₂ heq ↦ by
        obtain ⟨j₁, hj1, _, _⟩ := hτ_val r₁; obtain ⟨j₂, hj2, _, _⟩ := hτ_val r₂
        have := congrArg Fin.val heq
        have := hinj_v (m + 1 + r₁.val) (m + 1 + r₂.val) (by omega) (by omega)
          (hj1.trans ((congrArg Sum.inr (Fin.ext (by omega))).trans hj2.symm))
        exact Fin.ext (by omega)))
  refine ⟨p, ?_⟩
  have hy_len : (toLeftHamPath hm hn p).2.2.1.length = m + n - 1 := walkOfFun_length _ _ _
  have hget : ∀ k < m + n, (toLeftHamPath hm hn p).2.2.1.getVert k = w.getVert k := fun k hk ↦ by
    rw [show (toLeftHamPath hm hn p).2.2.1.getVert k = hamSeqFun hm hn p k from
      walkOfFun_getVert (hamSeqFun hm hn p) (m + n - 1) (hamSeqFun_adj hm hn p) (by omega)]
    unfold hamSeqFun
    by_cases hk1 : k < m - 1
    · simp only [hk1, ↓reduceDIte]; obtain ⟨i, hi, hi1, hv⟩ := hσ_val ⟨k, hk1⟩
      rw [hi]; exact congrArg Sum.inl (Fin.ext (by dsimp [p]; omega))
    · by_cases hkm : k < m
      · simp only [hk1, hkm, ↓reduceDIte]; rw [show k = m - 1 by omega, hst.2.2.2.1]
      · by_cases hk0 : k = m
        · subst hk0; simp only [hk1, hkm, ↓reduceDIte]; exact hst.2.2.2.2.symm
        · simp only [hk1, hkm, hk0, hk, ↓reduceDIte]
          obtain ⟨j, hj, hj1, hv⟩ := hτ_val ⟨k - m - 1, by omega⟩
          rw [show w.getVert k = .inr j by simpa [show m + 1 + (k - m - 1) = k by omega] using hj]
          exact congrArg Sum.inr (Fin.ext (by dsimp [p]; omega))
  refine directedHamPath_ext (by simpa [Walk.getVert_zero] using hget 0 (by omega))
    ((by rw [← hy_len, Walk.getVert_length] : _ = (toLeftHamPath hm hn p).2.1).symm.trans
      ((hget (m + n - 1) (by omega)).trans (by rw [← hlen, Walk.getVert_length])))
    (List.ext_getElem (by rw [Walk.length_support, Walk.length_support, hy_len, hlen])
      fun k hk1 _ ↦ by
        rw [Walk.length_support, hy_len] at hk1
        rw [← Walk.getVert_eq_support_getElem _ (by omega),
          ← Walk.getVert_eq_support_getElem _ (by change k ≤ w.length; omega)]
        exact hget k (by omega))

private lemma rev_isLeft_of_not_isLeft {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (x : DirectedHamPath (completeBridgeGraph m n)) (hx : x.1.isLeft ≠ true) :
    (revDirectedHamPath x).1.isLeft = true := by
  let φ : completeBridgeGraph m n ≃g completeBridgeGraph n m :=
    ⟨Equiv.sumComm (Fin m) (Fin n), fun {a b} ↦ by cases a <;> cases b <;> simp [and_comm]⟩
  have hswapL : ∀ z : Fin m ⊕ Fin n, (φ z).isLeft = !z.isLeft := by rintro (i | j) <;> rfl
  have hφ1 : (φ.toHom x.1).isLeft = true := by
    change (φ x.1).isLeft = true; rw [hswapL, Bool.eq_false_of_not_eq_true hx]; rfl
  have hφ2 := (hamWalk_structure hn hm (x.2.2.2.map (f := φ.toHom) φ.bijective) hφ1).1
  change (φ x.2.1).isLeft = false at hφ2; rw [hswapL] at hφ2
  change x.2.1.isLeft = true; cases h : x.2.1.isLeft <;> simp_all

/-- The number of directed Hamiltonian paths of $B_{m,n}$ is $2(m-1)!(n-1)!$. -/
theorem card_directedHamPath_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card (DirectedHamPath (completeBridgeGraph m n)) =
      2 * (m - 1).factorial * (n - 1).factorial := by
  let F : Bool × (Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1))) →
      DirectedHamPath (completeBridgeGraph m n) := fun q ↦
    if q.1 then toLeftHamPath hm hn q.2 else revDirectedHamPath (toLeftHamPath hm hn q.2)
  have hF_inj : Function.Injective F := by
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ heq; cases b₁ <;> cases b₂ <;> dsimp [F] at heq
    · have h1 := congrArg revDirectedHamPath heq
      simp only [revDirectedHamPath_revDirectedHamPath] at h1
      exact Prod.ext rfl (toLeftHamPath_inj hm hn h1)
    · have hL := congrArg (fun x : DirectedHamPath _ ↦ x.1.isLeft) heq
      rw [rev_toLeftHamPath_isLeft, toLeftHamPath_isLeft] at hL; cases hL
    · have hL := congrArg (fun x : DirectedHamPath _ ↦ x.1.isLeft) heq
      rw [toLeftHamPath_isLeft, rev_toLeftHamPath_isLeft] at hL; cases hL
    · exact Prod.ext rfl (toLeftHamPath_inj hm hn heq)
  have hF_surj : Function.Surjective F := fun x ↦ by
    by_cases hx : x.1.isLeft = true
    · obtain ⟨p, hp⟩ := exists_toLeftHamPath hm hn x hx; exact ⟨(true, p), hp⟩
    · obtain ⟨p, hp⟩ := exists_toLeftHamPath hm hn _ (rev_isLeft_of_not_isLeft hm hn x hx)
      exact ⟨(false, p), by dsimp [F]; rw [hp, revDirectedHamPath_revDirectedHamPath]⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hF_inj, hF_surj⟩)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, mul_assoc]

/-- The number of undirected Hamiltonian paths of $B_{m,n}$ is $(m-1)!(n-1)!$. -/
theorem card_undirectedHamPath_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card (UndirectedHamPath (completeBridgeGraph m n)) =
      (m - 1).factorial * (n - 1).factorial := by
  let G : Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (n - 1)) →
      UndirectedHamPath (completeBridgeGraph m n) := fun p ↦
    Quotient.mk (hamPathRevSetoid _) (toLeftHamPath hm hn p)
  have hG_inj : Function.Injective G := fun p₁ p₂ heq ↦ by
    rcases Quotient.exact heq with h1 | h2
    · exact toLeftHamPath_inj hm hn h1
    · have hL := congrArg (fun x : DirectedHamPath _ ↦ x.1.isLeft) h2
      rw [toLeftHamPath_isLeft, rev_toLeftHamPath_isLeft] at hL; cases hL
  have hG_surj : Function.Surjective G := Quotient.ind fun x ↦ by
    by_cases hx : x.1.isLeft = true
    · obtain ⟨p, hp⟩ := exists_toLeftHamPath hm hn x hx; exact ⟨p, by dsimp [G]; rw [hp]⟩
    · obtain ⟨p, hp⟩ := exists_toLeftHamPath hm hn _ (rev_isLeft_of_not_isLeft hm hn x hx)
      exact ⟨p, Quotient.sound (Or.inr hp)⟩
  rw [← Nat.card_congr (Equiv.ofBijective G ⟨hG_inj, hG_surj⟩)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

end BridgeHamiltonianAndCounting

/-! ### 3. Hamiltonicity of Minimal Prime Graphs (Theorem 5.3) -/

section MPGHamiltonian

private lemma cycleGraph_five_three_coloring (h : (cycleGraph 5)ᶜ.Coloring (Fin 3)) :
    ∃ i₀ : Fin 5, h (i₀ + 1) = h (i₀ + 2) ∧ h (i₀ + 3) = h (i₀ + 4) ∧
      h (i₀ + 1) ≠ h (i₀ + 3) ∧ h (i₀ + 1) ≠ h i₀ ∧ h (i₀ + 3) ≠ h i₀ := by
  have hC5_noTri : ∀ a b d : Fin 5, a ≠ b → b ≠ d → a ≠ d →
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b d ∧ (cycleGraph 5).Adj a d) := by decide
  let cnt : Fin 3 → ℕ := fun k ↦ (Finset.univ.filter fun i : Fin 5 ↦ h i = k).card
  have hcnt_le : ∀ k : Fin 3, cnt k ≤ 2 := fun k ↦ by
    by_contra hgt; set S := Finset.univ.filter fun i : Fin 5 ↦ h i = k
    have hS3 : 3 ≤ S.card := by change ¬ S.card ≤ 2 at hgt; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]; omega)
    have hdb := (Finset.mem_erase.mp hd).1
    have hda := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1
    have hdS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hsame : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (cycleGraph 5).Adj x y := fun x hx y hy hxy ↦ by
      by_contra hnadj; exact h.valid ⟨hxy, hnadj⟩
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    exact hC5_noTri a b d hab hdb.symm hda.symm
      ⟨hsame a ha b hb hab, hsame b hb d hdS hdb.symm, hsame a ha d hdS hda.symm⟩
  have hcnt_sum : cnt 0 + cnt 1 + cnt 2 = 5 := by
    have hs := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
      (t := (Finset.univ : Finset (Fin 3))) (f := h) (fun _ _ ↦ Finset.mem_univ _)
    have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simp only [Finset.card_univ, Fintype.card_fin, h3, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton] at hs
    have : cnt 0 + (cnt 1 + cnt 2) = 5 := hs.symm; omega
  obtain ⟨col_y, hcol_y⟩ : ∃ col_y : Fin 3, cnt col_y = 1 := by
    have := hcnt_le 0; have := hcnt_le 1; have := hcnt_le 2
    by_cases e0 : cnt 0 = 1; · exact ⟨0, e0⟩
    · by_cases e1 : cnt 1 = 1; · exact ⟨1, e1⟩
      · exact ⟨2, by omega⟩
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcol_y
  have hi₀_iff : ∀ i : Fin 5, h i = col_y ↔ i = i₀ := fun i ↦ by
    simpa using (show i ∈ Finset.univ.filter (fun j : Fin 5 ↦ h j = col_y) ↔ i ∈ ({i₀} : Finset _)
      by rw [hi₀_eq])
  have hcy : h i₀ = col_y := (hi₀_iff i₀).mpr rfl
  have hny : ∀ t : Fin 5, t ≠ 0 → h (i₀ + t) ≠ col_y := fun t ht e ↦ by
    have := (hi₀_iff _).mp e; revert this ht; fin_cases i₀ <;> fin_cases t <;> decide
  have h1y := hny 1 (by decide); have h2y := hny 2 (by decide)
  have h3y := hny 3 (by decide); have h4y := hny 4 (by decide)
  have h13 : h (i₀ + 1) ≠ h (i₀ + 3) := h.valid (by fin_cases i₀ <;> decide)
  have h14 : h (i₀ + 1) ≠ h (i₀ + 4) := h.valid (by fin_cases i₀ <;> decide)
  have h24 : h (i₀ + 2) ≠ h (i₀ + 4) := h.valid (by fin_cases i₀ <;> decide)
  have := (h (i₀ + 1)).isLt; have := (h (i₀ + 2)).isLt
  have := (h (i₀ + 3)).isLt; have := (h (i₀ + 4)).isLt; have := col_y.isLt
  exact ⟨i₀, Fin.ext (by omega), Fin.ext (by omega), h13, hcy ▸ h1y, hcy ▸ h3y⟩

/-- Every minimal prime graph (MPG) is Hamiltonian. -/
theorem isHamiltonian_of_isMPG {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsMPG G) : G.IsHamiltonian := by
  classical
  obtain ⟨f⟩ := exists_induced_cycleGraph_five_of_isMPG hG
  have hcard5 : 5 ≤ Fintype.card V := five_le_card_of_isMPG hG
  obtain ⟨hcf, ⟨c⟩⟩ := (isSolvablePrimeGraph_iff G).mp hG.isSolvablePrimeGraph
  have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
  obtain ⟨i₀, hcol_g, hcol_b, hgb, hgy, hby⟩ := cycleGraph_five_three_coloring
    (Coloring.mk (fun i ↦ c (f i)) fun {x y} hxy ↦
      c.valid ⟨f.injective.ne hxy.1, fun hadj ↦ hxy.2 (f.map_rel_iff.mp hadj)⟩)
  let g₁ := f (i₀ + 1); let g₂ := f (i₀ + 2)
  let b₁ := f (i₀ + 3); let b₂ := f (i₀ + 4); let y₁ := f i₀
  have hcg : c g₁ = c g₂ := hcol_g; have hcb : c b₁ = c b₂ := hcol_b
  have hgb' : c g₁ ≠ c b₁ := hgb; have hgy' : c g₁ ≠ c y₁ := hgy; have hby' : c b₁ ≠ c y₁ := hby
  let cl : Fin 3 → Finset V := fun k ↦ Finset.univ.filter fun v ↦ c v = k
  have hclq : ∀ (k : Fin 3) (x : V), x ∈ cl k → ∀ y : V, y ∈ cl k → x ≠ y → G.Adj x y :=
    fun k x hx y hy hxy ↦ by
      by_contra hnadj; exact c.valid ⟨hxy, hnadj⟩
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hcov : ∀ v : V, v ∈ cl (c g₁) ∨ v ∈ cl (c b₁) ∨ v ∈ cl (c y₁) := fun v ↦ by
    have := (c v).isLt; have := (c g₁).isLt; have := (c b₁).isLt; have := (c y₁).isLt
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at *; omega
  obtain ⟨pG, hpG, hpG_mem⟩ := cliqueWalk (hclq (c g₁))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcg.symm⟩)
    (f.injective.ne (by fin_cases i₀ <;> decide))
  obtain ⟨pB, hpB, hpB_mem⟩ := cliqueWalk (hclq (c b₁))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb.symm⟩)
    (f.injective.ne (by fin_cases i₀ <;> decide))
  have hg2b1 : G.Adj g₂ b₁ := f.map_rel_iff.mpr (by fin_cases i₀ <;> decide)
  have hb2y1 : G.Adj b₂ y₁ := f.map_rel_iff.mpr (by fin_cases i₀ <;> decide)
  have hy1g1 : G.Adj y₁ g₁ := f.map_rel_iff.mpr (by fin_cases i₀ <;> decide)
  obtain ⟨hpGB, hpGB_mem⟩ := isPath_append_cons hpG hpB hg2b1 fun v ⟨h1, h2⟩ ↦
    hgb' ((Finset.mem_filter.mp ((hpG_mem v).mp h1)).2.symm.trans
      (Finset.mem_filter.mp ((hpB_mem v).mp h2)).2)
  have hfinish : ∀ {s e : V} {pY : G.Walk s e}, pY.IsPath → (∀ v, v ∈ pY.support ↔ v ∈ cl (c y₁)) →
      G.Adj b₂ s → G.Adj e g₁ → G.IsHamiltonian := fun {s e pY} hpY hpY_mem hb2s heg1 ↦ by
    obtain ⟨hpW, hpW_mem⟩ := isPath_append_cons hpGB hpY hb2s fun v ⟨h1, h2⟩ ↦ by
      rw [hpGB_mem, hpG_mem, hpB_mem] at h1
      have hcY := (Finset.mem_filter.mp ((hpY_mem v).mp h2)).2
      rcases h1 with hG' | hB'
      · exact hgy' ((Finset.mem_filter.mp hG').2.symm.trans hcY)
      · exact hby' ((Finset.mem_filter.mp hB').2.symm.trans hcY)
    refine isHamiltonian_of_isPath_cov_adj (by omega) hpW (fun v ↦ ?_) heg1
    rw [hpW_mem, hpGB_mem, hpG_mem, hpB_mem, hpY_mem]
    rcases hcov v with h | h | h; exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  have hy1_Ye : y₁ ∈ cl (c y₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  by_cases hY1 : (cl (c y₁)).erase y₁ = ∅
  · exact hfinish Walk.IsPath.nil (fun v ↦ by
      rw [Walk.support_nil, List.mem_singleton]
      exact ⟨fun h ↦ h ▸ hy1_Ye, fun hv ↦ by
        by_contra hne; exact Finset.notMem_empty v (hY1 ▸ Finset.mem_erase.mpr ⟨hne, hv⟩)⟩)
      hb2y1 hy1g1
  · by_cases hex : ∃ y ∈ (cl (c y₁)).erase y₁, G.Adj y g₁
    · obtain ⟨y, hy_er, hy_g1⟩ := hex; obtain ⟨hy_ne, hy_Ye⟩ := Finset.mem_erase.mp hy_er
      obtain ⟨pY, hpY, hpY_mem⟩ := cliqueWalk (hclq (c y₁)) hy1_Ye hy_Ye hy_ne.symm
      exact hfinish hpY hpY_mem hb2y1 hy_g1
    · push Not at hex
      obtain ⟨y, hy_er⟩ := Finset.nonempty_iff_ne_empty.mpr hY1
      obtain ⟨hy_ne, hy_Ye⟩ := Finset.mem_erase.mp hy_er
      have hy_c : c y = c y₁ := (Finset.mem_filter.mp hy_Ye).2
      have hb2y : G.Adj b₂ y := by
        by_contra hnadj
        have hn14 : ¬ (cycleGraph 5).Adj (i₀ + 1) (i₀ + 4) ∧ (i₀ + 1) ≠ (i₀ + 4) := by
          fin_cases i₀ <;> decide
        exact hnoTri y g₁ b₂
          ⟨fun h ↦ hgy' ((congrArg c h).symm.trans hy_c), hex y hy_er⟩
          ⟨f.injective.ne hn14.2, fun h ↦ hn14.1 (f.map_rel_iff.mp h)⟩
          ⟨fun h ↦ hby' (hcb.trans ((congrArg c h).symm.trans hy_c)), fun h ↦ hnadj h.symm⟩
      obtain ⟨pY, hpY, hpY_mem⟩ := cliqueWalk (hclq (c y₁)) hy_Ye hy1_Ye hy_ne
      exact hfinish hpY hpY_mem hb2y hy1g1

end MPGHamiltonian

/-! ### 4. Characterization of Non-Hamiltonian Solvable Prime Graphs (Theorem 5.4) -/

section NonHamiltonianCharacterization

/-- A graph `G` has a *shared-bridge spanning* $B_{m,n}$ if it admits a spanning subgraph
isomorphic to $B_{m,n}$ such that every cross-edge in `G` is incident to the same bridge
vertex of either the left or right clique. -/
def HasSharedBridgeSpanning {V : Type*} (G : SimpleGraph V) (m n : ℕ) : Prop :=
  ∃ (e : (Fin m ⊕ Fin n) ≃ V),
    (∀ x y, (completeBridgeGraph m n).Adj x y → G.Adj (e x) (e y)) ∧
    ((∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → i.val = 0) ∨
     (∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → j.val = 0))

/-- Definitional expansion of `HasSharedBridgeSpanning`. -/
theorem hasSharedBridgeSpanning_def {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    HasSharedBridgeSpanning G m n =
      (∃ (e : (Fin m ⊕ Fin n) ≃ V),
        (∀ x y, (completeBridgeGraph m n).Adj x y → G.Adj (e x) (e y)) ∧
        ((∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → i.val = 0) ∨
         (∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → j.val = 0))) := by rfl

/-- Characterization of `HasSharedBridgeSpanning`. -/
@[simp]
theorem hasSharedBridgeSpanning_iff {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    HasSharedBridgeSpanning G m n ↔
      ∃ (e : (Fin m ⊕ Fin n) ≃ V),
        (∀ x y, (completeBridgeGraph m n).Adj x y → G.Adj (e x) (e y)) ∧
        ((∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → i.val = 0) ∨
         (∀ (i : Fin m) (j : Fin n), G.Adj (e (.inl i)) (e (.inr j)) → j.val = 0)) := by rfl

private lemma isHamiltonian_of_bridge_not_shared {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m) (e : Fin m ⊕ Fin n ≃ V)
    (he : ∀ x y, (completeBridgeGraph m n).Adj x y → G.Adj (e x) (e y))
    (hno : ¬ HasSharedBridgeSpanning G m n) : G.IsHamiltonian := by
  classical
  rw [hasSharedBridgeSpanning_iff] at hno; push Not at hno
  obtain ⟨⟨i₁, j₁, hij1, hi1_ne⟩, ⟨i₂, j₂, hij2, hj2_ne⟩⟩ := hno e he
  let zL : Fin m := ⟨0, by omega⟩; let zR : Fin n := ⟨0, by omega⟩
  have h00 : G.Adj (e (.inl zL)) (e (.inr zR)) :=
    he _ _ ((completeBridgeGraph_adj_inl_inr m n _ _).mpr ⟨rfl, rfl⟩)
  obtain ⟨a₁, a₂, b₁, b₂, ha12, hb12, ha1b1, ha2b2⟩ :
      ∃ (a₁ a₂ : Fin m) (b₁ b₂ : Fin n), a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
        G.Adj (e (.inl a₁)) (e (.inr b₁)) ∧ G.Adj (e (.inl a₂)) (e (.inr b₂)) := by
    by_cases hj1 : j₁.val = 0
    · by_cases hi2 : i₂.val = 0
      · exact ⟨i₁, zL, zR, j₂, Fin.ne_of_val_ne hi1_ne, Fin.ne_of_val_ne (Ne.symm hj2_ne),
          (Fin.ext hj1 : j₁ = zR) ▸ hij1, (Fin.ext hi2 : i₂ = zL) ▸ hij2⟩
      · exact ⟨zL, i₂, zR, j₂, Fin.ne_of_val_ne (Ne.symm hi2),
          Fin.ne_of_val_ne (Ne.symm hj2_ne), h00, hij2⟩
    · exact ⟨zL, i₁, zR, j₁, Fin.ne_of_val_ne (Ne.symm hi1_ne),
        Fin.ne_of_val_ne (Ne.symm hj1), h00, hij1⟩
  let L : Finset V := Finset.univ.image fun i : Fin m ↦ e (.inl i)
  let R : Finset V := Finset.univ.image fun j : Fin n ↦ e (.inr j)
  have hL : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact he _ _ ((completeBridgeGraph_adj_inl_inl m n i j).mpr fun h ↦ hxy (by rw [h]))
  have hR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y := fun x hx y hy hxy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact he _ _ ((completeBridgeGraph_adj_inr_inr m n i j).mpr fun h ↦ hxy (by rw [h]))
  obtain ⟨pL, hpL, hpL_mem⟩ := cliqueWalk hL (Finset.mem_image_of_mem _ (Finset.mem_univ a₁))
    (Finset.mem_image_of_mem _ (Finset.mem_univ a₂)) (e.injective.ne fun h ↦ ha12 (Sum.inl.inj h))
  obtain ⟨pR, hpR, hpR_mem⟩ := cliqueWalk hR (Finset.mem_image_of_mem _ (Finset.mem_univ b₂))
    (Finset.mem_image_of_mem _ (Finset.mem_univ b₁))
    (e.injective.ne fun h ↦ hb12.symm (Sum.inr.inj h))
  obtain ⟨hpW, hpW_mem⟩ := isPath_append_cons hpL hpR ha2b2 fun v ⟨h1, h2⟩ ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((hpL_mem v).mp h1)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((hpR_mem v).mp h2)
    cases e.injective (hi.trans hj.symm)
  have hc : Fintype.card V = m + n := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine isHamiltonian_of_isPath_cov_adj (by omega) hpW (fun v ↦ ?_) ha1b1.symm
  rw [hpW_mem, hpL_mem, hpR_mem]; rcases hzv : e.symm v with i | j
  · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [← hzv, e.apply_symm_apply]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← hzv, e.apply_symm_apply]⟩)

/-- Complete characterization of non-Hamiltonian finite solvable prime graphs on at least two
vertices. -/
theorem not_isHamiltonian_iff_of_isSolvablePrimeGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hp : IsSolvablePrimeGraph G) :
    ¬ G.IsHamiltonian ↔
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        Nonempty (Gᶜ ≃g completeBipartiteGraph (Fin a) (Fin b))) ∨
      Nonempty (G ≃g completeBridgeGraph 1 1) ∨
      Nonempty (G ≃g completeBridgeGraph 2 1) ∨
      ∃ m n : ℕ, 2 ≤ n ∧ n ≤ m ∧ HasSharedBridgeSpanning G m n := by
  classical
  have hcf : Gᶜ.CliqueFree 3 := ((isSolvablePrimeGraph_iff G).mp hp).1
  constructor
  · intro hnot
    by_cases hconn : G.Connected
    · obtain ⟨H, hHG, hH⟩ := exists_le_isMCPG_of_connected_prime hcard hconn hp
      have hnotMPG : ¬ IsMPG H := fun hM ↦ hnot ((isHamiltonian_of_isMPG hM).mono hHG)
      obtain ⟨m, n, hmn, ⟨φ⟩⟩ :=
        (isMCPGBridge_iff H).mp (isMCPGBridge_of_isMCPG_not_isMPG hH hnotMPG)
      let e : Fin m ⊕ Fin n ≃ V := φ.symm.toEquiv
      have he : ∀ x y : Fin m ⊕ Fin n, (completeBridgeGraph m n).Adj x y → G.Adj (e x) (e y) :=
        fun x y hxy ↦ hHG (φ.symm.map_rel_iff.mpr hxy)
      rcases hmn with ⟨hn1, hnm⟩ | ⟨rfl, rfl | rfl⟩
      · refine Or.inr (Or.inr (Or.inr ⟨m, n, by omega, hnm, ?_⟩))
        by_contra hno; exact hnot (isHamiltonian_of_bridge_not_shared (by omega) hnm e he hno)
      · refine Or.inr (Or.inl ⟨⟨e.symm, fun {u v} ↦ ?_⟩⟩)
        obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
        simp only [Equiv.symm_apply_apply]; refine ⟨he x y, fun huv ↦ ?_⟩
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          first | exact (G.ne_of_adj huv rfl).elim | simp
      · by_cases hadj : G.Adj (e (.inl 1)) (e (.inr 0))
        · exfalso; refine hnot ((isHamiltonian_top (by rw [← Fintype.card_congr e]; decide)).mono
            fun u v huv ↦ ?_)
          obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
          rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
            first
              | exact (huv rfl).elim | exact hadj | exact hadj.symm | exact he _ _ (by simp)
        · refine Or.inr (Or.inr (Or.inl ⟨⟨e.symm, fun {u v} ↦ ?_⟩⟩))
          obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
          simp only [Equiv.symm_apply_apply]; refine ⟨he x y, fun huv ↦ ?_⟩
          rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
            first
              | exact (G.ne_of_adj huv rfl).elim | exact (hadj huv).elim
              | exact (hadj huv.symm).elim | simp
    · exact Or.inl ((not_connected_and_compl_cliqueFree_three_iff hcard hcf).mp hconn)
  · rintro (hdisc | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨m, n, hn2, hnm, e, _, hL | hR⟩) hHam
    · exact (not_connected_and_compl_cliqueFree_three_iff hcard hcf).mpr hdisc hHam.connected
    · exact not_isHamiltonian_completeBridgeGraph le_rfl le_rfl (isHamiltonian_of_iso φ hHam)
    · exact not_isHamiltonian_completeBridgeGraph (by omega) le_rfl (isHamiltonian_of_iso φ hHam)
    · exact not_isHamiltonian_of_sharedBridge_left (by omega) (by omega) e hL hHam
    · exact not_isHamiltonian_of_sharedBridge_left hn2 (by omega)
        ((Equiv.sumComm (Fin n) (Fin m)).trans e) (fun j i h ↦ hR i j h.symm) hHam

/-- Sharp characterization of non-Hamiltonian finite solvable prime graphs on at least `4`
vertices (excluding the `2`-vertex `B_{1,1}` and `3`-vertex `B_{2,1}` small-order cases). -/
theorem not_isHamiltonian_iff_of_isSolvablePrimeGraph_four_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hcard : 4 ≤ Fintype.card V)
    (hp : IsSolvablePrimeGraph G) :
    ¬ G.IsHamiltonian ↔
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        Nonempty (Gᶜ ≃g completeBipartiteGraph (Fin a) (Fin b))) ∨
      ∃ m n : ℕ, 2 ≤ n ∧ n ≤ m ∧ HasSharedBridgeSpanning G m n := by
  rw [not_isHamiltonian_iff_of_isSolvablePrimeGraph (by omega) hp]
  refine ⟨?_, fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)⟩
  rintro (h | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | h); · exact Or.inl h
  · have hc := Fintype.card_congr φ.toEquiv; simp at hc; omega
  · have hc := Fintype.card_congr φ.toEquiv; simp at hc; omega
  · exact Or.inr h

end NonHamiltonianCharacterization

end Papers.arxiv_2011_10403
