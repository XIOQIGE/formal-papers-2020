module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2011_05770.AntipodalBC
public import Papers.arxiv_2011_05770.Covers
public import Papers.arxiv_2011_05770.Operators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Centered Boundary Conditions on Finite Tree Balls

Formalizes Theorem 2.2 and Steps 1–4 of Section 2 of `arXiv:2011.05770v1`, building on the
antipodal counterexample (`prop_2_1`) and pairing-graph helpers in `AntipodalBC.lean`:

* **Step 1 (`IsBad`, `(2.4)`, `(2.5)`)**: The $(m,\alpha)$-bad event `IsBad` (existence of a
  simple closed loop of length $\le 2m$ wholly within graph distance $m$ of $\alpha$) and its
  uniform probability bound `probPairing_isBad_le` proved via an explicit edge-switching injection.
* **Step 2 (`(2.6)`)**: `walkEnd_pairingPerm_eq_self_iff_of_not_isBad` and
  `sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad`, showing that non-bad sites have the
  exact tree moments.
* **Step 3 (`(2.7)`)**: `integral_abs_sub_moment_le` bounding the expected moment deviation
  $\mathbb{E}_r\lvert \int x^m dN^{(r)}_{q_r} - \int x^m dk\rvert \le U_m / M_r$.
* **Step 4 (`(2.8)`, Theorem 2.2)**: `tendsto_moment_ae_pairingSeqMeasure` and
  `tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure` (plus scalar specialization) via Markov's
  inequality, Borel–Cantelli, and the method of moments.

## Source correspondence

* Section 2: `(2.4)` (`IsBad`), `(2.5)` (`probPairing_isBad_le`), `(2.6)`
  (`sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad`), `(2.7)`
  (`integral_abs_sub_moment_le`), `(2.8)` (`tendsto_moment_ae_pairingSeqMeasure`), Theorem 2.2
  (`tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure`). Proposition 2.1 (`prop_2_1`) lives in
  `AntipodalBC.lean` and is re-exported via `public import`.

## Formalization notes

None in the definitions and results below.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory TauCeti
open scoped ENNReal InnerProduct InnerProductSpace lp Matrix

namespace Papers.arxiv_2011_05770

section Step1Switching

private lemma length_path_cast' {V : Type*} [Quiver V] {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (p.cast ha hb).length = p.length := by
  subst ha hb
  rfl

/-- A boundary pairing `q` is `(m, α)`-bad when `pairingGraph ℓ r q` contains a simple closed
loop of length at most `2 * m` all of whose vertices lie within distance `m` of `α`. -/
def IsBad (ℓ r m : ℕ) (α : ballTree ℓ r) (q : Pairing ℓ r) : Prop :=
  ∃ (v : ballTree ℓ r) (c : (pairingGraph ℓ r q).Path v v),
    IsSimpleLoop (pairingGraph ℓ r q) c ∧ c.length ≤ 2 * m ∧
      ∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c, (pairingGraph ℓ r q).dist α w ≤ m

/-- Equivalence unfolding `IsBad ℓ r m α q`. -/
theorem isBad_iff (ℓ r m : ℕ) (α : ballTree ℓ r) (q : Pairing ℓ r) :
    IsBad ℓ r m α q ↔
      ∃ (v : ballTree ℓ r) (c : (pairingGraph ℓ r q).Path v v),
        IsSimpleLoop (pairingGraph ℓ r q) c ∧ c.length ≤ 2 * m ∧
          ∀ w ∈ pathVerticesInit (pairingGraph ℓ r q) c, (pairingGraph ℓ r q).dist α w ≤ m :=
  Iff.rfl

/-- No pairing is `(0, α)`-bad. -/
theorem not_isBad_zero (ℓ r : ℕ) (α : ballTree ℓ r) (q : Pairing ℓ r) :
    ¬ IsBad ℓ r 0 α q := by
  rintro ⟨v, c, hc_simp, hc_len, -⟩
  have hpos : 1 ≤ c.length := (isSimpleLoop_iff _ _).1 hc_simp |>.1
  omega

private lemma start_mem_pathVerticesInit (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    (hp : 1 ≤ p.length) : a ∈ pathVerticesInit Γ p := by
  induction p with
  | nil => simp at hp
  | @cons c d p e ih =>
    cases p with
    | nil => simp
    | cons p f =>
      rw [pathVerticesInit_cons, List.mem_append]
      exact Or.inl (ih (by simp))

private lemma mem_pathVerticesInit_of_mem_darts (Γ : SerreGraph) {v : Γ.V} (c : Γ.Path v v)
    {e : Γ.E} (he : e ∈ SerreGraph.Path.darts Γ c) :
    Γ.src e ∈ pathVerticesInit Γ c ∧ Γ.tgt e ∈ pathVerticesInit Γ c := by
  obtain ⟨p₁, p₂, rfl⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts Γ c he
  simp only [pathVerticesInit_comp, pathVerticesInit_cons, List.mem_append, List.mem_singleton]
  refine ⟨Or.inl (Or.inr trivial), ?_⟩
  cases p₂ with
  | nil =>
    have hc1 : 1 ≤ (p₁.cons (Γ.dart e)).length := by simp
    have hmem := start_mem_pathVerticesInit Γ (p₁.cons (Γ.dart e)) hc1
    simp only [pathVerticesInit_cons, List.mem_append, List.mem_singleton] at hmem
    exact Or.inl hmem
  | cons p₂ f =>
    exact Or.inr (start_mem_pathVerticesInit Γ (p₂.cons f) (by simp))

private lemma freeGroup_wordOfPath_of_not_dangling {ℓ r : ℕ} {q : Pairing ℓ r} :
    ∀ {a b : ballTree ℓ r} (p : (coverOfPerm ℓ (pairingPerm q)).Path a b),
      (∀ e ∈ SerreGraph.Path.darts (coverOfPerm ℓ (pairingPerm q)) p,
        ¬ isDangling ℓ r e.1 e.2.1 e.2.2) →
      b.1 = a.1 * FreeGroup.mk (wordOfPath p)
  | a, _, .nil, _ => by simp [wordOfPath_nil, ← FreeGroup.one_eq_mk]
  | a, b, .cons (b := c) p e, hnd => by
    have ih := freeGroup_wordOfPath_of_not_dangling p fun d hd ↦
      hnd d (by rw [SerreGraph.Path.darts_cons]; exact List.mem_append_left _ hd)
    have he_nd : ¬ isDangling ℓ r e.1.1 e.1.2.1 e.1.2.2 :=
      hnd e.1 (by rw [SerreGraph.Path.darts_cons]; simp)
    have hsrc : e.1.1 = c := by simpa [coverOfPerm_src] using e.2.1
    have htgt : (cond e.1.2.2 (pairingPerm q e.1.2.1) (pairingPerm q e.1.2.1)⁻¹) e.1.1 = b := by
      simpa [coverOfPerm_tgt] using e.2.2
    rw [hsrc] at he_nd htgt
    have hstep : b.1 = c.1 * FreeGroup.mk [e.1.2] := by
      rcases e with ⟨⟨u, j, d⟩, _, _⟩
      dsimp only at htgt he_nd
      cases d
      · rw [Bool.cond_false] at htgt
        exact (congrArg Subtype.val htgt).symm.trans
          (pairingPerm_symm_apply_of_not_dangling q j c he_nd)
      · rw [Bool.cond_true] at htgt
        exact (congrArg Subtype.val htgt).symm.trans
          (pairingPerm_apply_of_not_dangling q j c he_nd)
    rw [wordOfPath_cons, ← FreeGroup.mul_mk, ← mul_assoc, ← ih, hstep]

private lemma exists_dangling_dart_of_isSimpleLoop {ℓ r : ℕ} {q : Pairing ℓ r}
    {v : ballTree ℓ r} {c : (pairingGraph ℓ r q).Path v v}
    (hc : IsSimpleLoop (pairingGraph ℓ r q) c) :
    ∃ e ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) c, isDangling ℓ r e.1 e.2.1 e.2.2 := by
  change IsSimpleLoop (coverOfPerm ℓ (pairingPerm q)) c at hc
  change ∃ e ∈ SerreGraph.Path.darts (coverOfPerm ℓ (pairingPerm q)) c,
    isDangling ℓ r e.1 e.2.1 e.2.2
  by_contra hnone
  push Not at hnone
  have h1 : v.1 = v.1 * FreeGroup.mk (wordOfPath c) :=
    freeGroup_wordOfPath_of_not_dangling c hnone
  have hmk : FreeGroup.mk (wordOfPath c) = FreeGroup.mk [] :=
    (mul_eq_left.mp h1.symm).trans FreeGroup.one_eq_mk
  have hred : FreeGroup.IsReduced (wordOfPath c) :=
    isReduced_wordOfPath ((isSimpleLoop_iff _ _).1 hc).2.1
  have hnil := hred.eq_of_mk_eq FreeGroup.IsReduced.nil hmk
  have hlen : 1 ≤ c.length := ((isSimpleLoop_iff _ _).1 hc).1
  rw [← length_wordOfPath c, hnil, List.length_nil] at hlen
  omega

private lemma exists_true_dangling_bridge {ℓ r m : ℕ} {α : ballTree ℓ r} {q : Pairing ℓ r}
    (hq : IsBad ℓ r m α q) :
    ∃ (j : Fin ℓ) (p : Dangling ℓ r j true)
      (γ : (pairingGraph ℓ r q).Path (q j p).1 p.1),
      (pairingGraph ℓ r q).dist α p.1 ≤ m ∧
      (pairingGraph ℓ r q).dist α (q j p).1 ≤ m ∧
      γ.length ≤ 2 * m ∧
      ∀ e ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) γ,
        (pairingGraph ℓ r q).edge e ≠ (pairingGraph ℓ r q).edge (p.1, (j, true)) ∧
        (pairingGraph ℓ r q).dist α ((pairingGraph ℓ r q).src e) ≤ m := by
  obtain ⟨v, c, hc_simp, hc_len, hc_dist⟩ := hq
  obtain ⟨e₀, he₀_mem, hd⟩ := exists_dangling_dart_of_isSimpleLoop hc_simp
  obtain ⟨p₁, p₂, hc_eq⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts _ c he₀_mem
  have hnodup : ((SerreGraph.Path.darts (pairingGraph ℓ r q) c).map
      (pairingGraph ℓ r q).edge).Nodup :=
    ((isSimpleLoop_iff _ _).1 hc_simp).2.2.1
  have hc_darts : SerreGraph.Path.darts (pairingGraph ℓ r q) c =
      SerreGraph.Path.darts (pairingGraph ℓ r q) p₁ ++ [e₀] ++
        SerreGraph.Path.darts (pairingGraph ℓ r q) p₂ := by
    rw [hc_eq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons, SerreGraph.dart_val]
  have hnot_p1 : (pairingGraph ℓ r q).edge e₀ ∉
      (SerreGraph.Path.darts (pairingGraph ℓ r q) p₁).map (pairingGraph ℓ r q).edge := by
    rw [hc_darts, List.map_append, List.map_append, List.map_singleton, List.append_assoc,
      List.nodup_append] at hnodup
    intro hm
    exact hnodup.2.2 _ hm _ (by simp) rfl
  have hnot_p2 : (pairingGraph ℓ r q).edge e₀ ∉
      (SerreGraph.Path.darts (pairingGraph ℓ r q) p₂).map (pairingGraph ℓ r q).edge := by
    rw [hc_darts, List.map_append, List.map_append, List.map_singleton, List.append_assoc,
      List.nodup_append] at hnodup
    have hnd2 := hnodup.2.1
    rw [List.singleton_append, List.nodup_cons] at hnd2
    exact hnd2.1
  have hlen_sum : p₂.length + p₁.length ≤ 2 * m := by
    have hc_len' : p₁.length + 1 + p₂.length = c.length := by
      rw [hc_eq, Quiver.Path.length_comp, Quiver.Path.length_cons]
    omega
  have hsrc_tgt_dist : ∀ e ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) c,
      (pairingGraph ℓ r q).dist α ((pairingGraph ℓ r q).src e) ≤ m ∧
      (pairingGraph ℓ r q).dist α ((pairingGraph ℓ r q).tgt e) ≤ m := by
    intro e he
    obtain ⟨hs, ht⟩ := mem_pathVerticesInit_of_mem_darts (pairingGraph ℓ r q) c he
    exact ⟨hc_dist _ hs, hc_dist _ ht⟩
  rcases e₀ with ⟨u, j, b⟩
  cases b
  · have hsrc_u : (pairingGraph ℓ r q).src (u, (j, false)) = u :=
      pairingGraph_src ℓ r q (u, (j, false))
    have htgt_u : (pairingGraph ℓ r q).tgt (u, (j, false)) = ((q j).symm ⟨u, hd⟩).1 := by
      rw [pairingGraph_tgt, Bool.cond_false]
      exact pairingPerm_symm_apply_of_dangling q j u hd
    let p : Dangling ℓ r j true := (q j).symm ⟨u, hd⟩
    have hqp : (q j p).1 = u := congrArg Subtype.val ((q j).apply_symm_apply ⟨u, hd⟩)
    let γ₀ : (pairingGraph ℓ r q).Path ((pairingGraph ℓ r q).tgt (u, (j, false)))
        ((pairingGraph ℓ r q).src (u, (j, false))) := p₂.comp p₁
    let γ : (pairingGraph ℓ r q).Path (q j p).1 p.1 :=
      γ₀.reverse.cast (hsrc_u.trans hqp.symm) htgt_u
    have hedge_rev : (pairingGraph ℓ r q).edge (p.1, (j, true)) =
        (pairingGraph ℓ r q).edge (u, (j, false)) := by
      have hrev : (pairingGraph ℓ r q).rev (p.1, (j, true)) = (u, (j, false)) := by
        rw [pairingGraph_rev, Bool.cond_true,
          pairingPerm_apply_of_dangling q j p.1 p.2, Bool.not_true]
        exact Prod.ext hqp rfl
      rw [← hrev, SerreGraph.edge_rev]
    obtain ⟨hdu, hdp⟩ := hsrc_tgt_dist (u, (j, false)) he₀_mem
    rw [hsrc_u, ← hqp] at hdu
    rw [htgt_u] at hdp
    refine ⟨j, p, γ, hdp, hdu, ?_, ?_⟩
    · dsimp only [γ, γ₀]
      rw [length_path_cast', Quiver.Path.length_reverse, Quiver.Path.length_comp]
      exact hlen_sum
    · intro d hd_mem
      have hd_rev : d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) γ₀.reverse := by
        simpa [γ] using hd_mem
      rw [SerreGraph.Path.darts_reverse, List.mem_map] at hd_rev
      obtain ⟨d', hd'_rev, rfl⟩ := hd_rev
      rw [List.mem_reverse] at hd'_rev
      have hd'_p12 : d' ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) p₁ ∨
          d' ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) p₂ := by
        simpa [γ₀, SerreGraph.Path.darts_comp, or_comm] using hd'_rev
      have hd'_c : d' ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) c := by
        rw [hc_darts]
        rcases hd'_p12 with h | h <;> simp [h]
      refine ⟨?_, ?_⟩
      · rw [SerreGraph.edge_rev, hedge_rev]
        intro heq
        rcases hd'_p12 with h | h
        · exact hnot_p1 (heq ▸ List.mem_map_of_mem h)
        · exact hnot_p2 (heq ▸ List.mem_map_of_mem h)
      · rw [SerreGraph.src_rev]
        exact (hsrc_tgt_dist d' hd'_c).2
  · have hsrc_u : (pairingGraph ℓ r q).src (u, (j, true)) = u :=
      pairingGraph_src ℓ r q (u, (j, true))
    have htgt_u : (pairingGraph ℓ r q).tgt (u, (j, true)) = (q j ⟨u, hd⟩).1 := by
      rw [pairingGraph_tgt, Bool.cond_true]
      exact pairingPerm_apply_of_dangling q j u hd
    let p : Dangling ℓ r j true := ⟨u, hd⟩
    let γ₀ : (pairingGraph ℓ r q).Path ((pairingGraph ℓ r q).tgt (u, (j, true)))
        ((pairingGraph ℓ r q).src (u, (j, true))) := p₂.comp p₁
    let γ : (pairingGraph ℓ r q).Path (q j p).1 p.1 := γ₀.cast htgt_u hsrc_u
    obtain ⟨hdu, hdq⟩ := hsrc_tgt_dist (u, (j, true)) he₀_mem
    rw [hsrc_u] at hdu
    rw [htgt_u] at hdq
    refine ⟨j, p, γ, hdu, hdq, ?_, ?_⟩
    · dsimp only [γ, γ₀]
      rw [length_path_cast', Quiver.Path.length_comp]
      exact hlen_sum
    · intro d hd_mem
      have hd_p12 : d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) p₁ ∨
          d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) p₂ := by
        have : d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) γ₀ := by
          simpa [γ] using hd_mem
        simpa [γ₀, SerreGraph.Path.darts_comp, or_comm] using this
      have hd_c : d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) c := by
        rw [hc_darts]
        rcases hd_p12 with h | h <;> simp [h]
      refine ⟨?_, (hsrc_tgt_dist d hd_c).1⟩
      intro heq
      rcases hd_p12 with h | h
      · exact hnot_p1 (heq ▸ List.mem_map_of_mem h)
      · exact hnot_p2 (heq ▸ List.mem_map_of_mem h)

/-- Edge-switching operation on `Pairing ℓ r` swapping the images of `p` and `x` on petal `j`. -/
def switchPairing {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (p x : Dangling ℓ r j true) : Pairing ℓ r :=
  Function.update q j ((Equiv.swap p x).trans (q j))

/-- Definitional unfolding of `switchPairing`. -/
theorem switchPairing_def {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (p x : Dangling ℓ r j true) :
    switchPairing q j p x = Function.update q j ((Equiv.swap p x).trans (q j)) := rfl

private lemma switchPairing_self {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (p x : Dangling ℓ r j true) :
    switchPairing (switchPairing q j p x) j p x = q := by
  ext j' u
  by_cases hj : j' = j
  · subst hj
    simp [switchPairing, Function.update_self]
  · simp [switchPairing, Function.update_of_ne hj]

private lemma switchPairing_symm_apply_right {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (p x : Dangling ℓ r j true) :
    ((switchPairing q j p x) j).symm (q j p) = x := by
  simp [switchPairing, Function.update_self]

private lemma switchPairing_tgt_eq_of_ne {ℓ r : ℕ} (q : Pairing ℓ r) (j : Fin ℓ)
    (p x : Dangling ℓ r j true) (d : ballTree ℓ r × (Fin ℓ × Bool))
    (h1 : d ≠ (p.1, (j, true))) (h2 : d ≠ ((q j p).1, (j, false)))
    (h3 : d ≠ (x.1, (j, true))) (h4 : d ≠ ((q j x).1, (j, false))) :
    (pairingGraph ℓ r (switchPairing q j p x)).tgt d = (pairingGraph ℓ r q).tgt d := by
  rcases d with ⟨u, j', b'⟩
  rw [pairingGraph_tgt, pairingGraph_tgt]
  dsimp only
  by_cases hj : j' = j
  · subst hj
    cases b'
    · rw [Bool.cond_false, Bool.cond_false]
      by_cases hu : isDangling ℓ r u j' false
      · change (pairingPerm (switchPairing q j' p x) j').symm u = (pairingPerm q j').symm u
        rw [pairingPerm_symm_apply_of_dangling _ _ _ hu,
          pairingPerm_symm_apply_of_dangling _ _ _ hu]
        have hne1 : (⟨u, hu⟩ : Dangling ℓ r j' false) ≠ q j' p := fun heq ↦
          h2 (Prod.ext (congrArg Subtype.val heq) rfl)
        have hne2 : (⟨u, hu⟩ : Dangling ℓ r j' false) ≠ q j' x := fun heq ↦
          h4 (Prod.ext (congrArg Subtype.val heq) rfl)
        have hne1' : (q j').symm ⟨u, hu⟩ ≠ p := fun heq ↦
          hne1 ((Equiv.symm_apply_eq _).mp heq)
        have hne2' : (q j').symm ⟨u, hu⟩ ≠ x := fun heq ↦
          hne2 ((Equiv.symm_apply_eq _).mp heq)
        have hup : switchPairing q j' p x j' = (Equiv.swap p x).trans (q j') := by
          simp [switchPairing]
        have hswap_symm : (Equiv.swap p x).symm ((q j').symm ⟨u, hu⟩) = (q j').symm ⟨u, hu⟩ := by
          rw [Equiv.symm_apply_eq]
          exact (Equiv.swap_apply_of_ne_of_ne hne1' hne2').symm
        rw [hup]
        exact congrArg Subtype.val ((Equiv.symm_trans_apply (Equiv.swap p x) (q j')
          (⟨u, hu⟩ : Dangling ℓ r j' false)).trans hswap_symm)
      · apply Subtype.ext
        change ((pairingPerm (switchPairing q j' p x) j').symm u).1 =
          ((pairingPerm q j').symm u).1
        exact (pairingPerm_symm_apply_of_not_dangling _ _ _ hu).trans
          (pairingPerm_symm_apply_of_not_dangling _ _ _ hu).symm
    · rw [Bool.cond_true, Bool.cond_true]
      by_cases hu : isDangling ℓ r u j' true
      · rw [pairingPerm_apply_of_dangling _ _ _ hu,
          pairingPerm_apply_of_dangling _ _ _ hu]
        have hne1 : (⟨u, hu⟩ : Dangling ℓ r j' true) ≠ p := fun heq ↦
          h1 (Prod.ext (congrArg Subtype.val heq) rfl)
        have hne2 : (⟨u, hu⟩ : Dangling ℓ r j' true) ≠ x := fun heq ↦
          h3 (Prod.ext (congrArg Subtype.val heq) rfl)
        have hup : switchPairing q j' p x j' = (Equiv.swap p x).trans (q j') := by
          simp [switchPairing]
        rw [hup]
        congr 1
        exact (Equiv.trans_apply (Equiv.swap p x) (q j')
          (⟨u, hu⟩ : Dangling ℓ r j' true)).trans
          (congrArg (q j') (Equiv.swap_apply_of_ne_of_ne hne1 hne2))
      · apply Subtype.ext
        exact (pairingPerm_apply_of_not_dangling _ _ _ hu).trans
          (pairingPerm_apply_of_not_dangling _ _ _ hu).symm
  · have hup : switchPairing q j p x j' = q j' := Function.update_of_ne hj _ q
    cases b'
    · rw [Bool.cond_false, Bool.cond_false]
      by_cases hu : isDangling ℓ r u j' false
      · change (pairingPerm (switchPairing q j p x) j').symm u = (pairingPerm q j').symm u
        rw [pairingPerm_symm_apply_of_dangling _ _ _ hu,
          pairingPerm_symm_apply_of_dangling _ _ _ hu, hup]
      · apply Subtype.ext
        change ((pairingPerm (switchPairing q j p x) j').symm u).1 =
          ((pairingPerm q j').symm u).1
        exact (pairingPerm_symm_apply_of_not_dangling _ _ _ hu).trans
          (pairingPerm_symm_apply_of_not_dangling _ _ _ hu).symm
    · rw [Bool.cond_true, Bool.cond_true]
      by_cases hu : isDangling ℓ r u j' true
      · rw [pairingPerm_apply_of_dangling _ _ _ hu,
          pairingPerm_apply_of_dangling _ _ _ hu, hup]
      · apply Subtype.ext
        exact (pairingPerm_apply_of_not_dangling _ _ _ hu).trans
          (pairingPerm_apply_of_not_dangling _ _ _ hu).symm

private lemma dist_le_of_lift_path_pairingGraph {ℓ r : ℕ} (q K : Pairing ℓ r)
    {a b : ballTree ℓ r} (δ : (pairingGraph ℓ r q).Path a b)
    (htgt : ∀ d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) δ,
      (pairingGraph ℓ r K).tgt d = (pairingGraph ℓ r q).tgt d) :
    (pairingGraph ℓ r K).dist a b ≤ δ.length := by
  have hex : ∀ {x y : ballTree ℓ r} (p : (pairingGraph ℓ r q).Path x y),
      (∀ d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) p,
        (pairingGraph ℓ r K).tgt d = (pairingGraph ℓ r q).tgt d) →
      ∃ p' : (pairingGraph ℓ r K).Path x y, p'.length = p.length := by
    intro x y p
    induction p with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons c d p e ih =>
      intro hp
      obtain ⟨p', hp'⟩ := ih fun z hz ↦ hp z (by rw [SerreGraph.Path.darts_cons]; simp [hz])
      have hsrc : (pairingGraph ℓ r K).src e.1 = c := by
        have hs : (pairingGraph ℓ r q).src e.1 = c := e.2.1
        rw [pairingGraph_src] at hs ⊢
        exact hs
      have htgt_e : (pairingGraph ℓ r K).tgt e.1 = d :=
        (hp e.1 (by rw [SerreGraph.Path.darts_cons]; simp)).trans e.2.2
      exact ⟨p'.cons ⟨e.1, hsrc, htgt_e⟩, by simp [hp']⟩
  obtain ⟨δ', hδ'⟩ := hex δ htgt
  exact (SerreGraph.dist_le_length δ').trans hδ'.le

private lemma exists_avoiding_path_of_path (Γ : SerreGraph) (α : Γ.V) (S : Set Γ.V)
    (e₁ e₂ : Γ.E) (hs1 : Γ.src e₁ ∈ S) (hs2 : Γ.src e₂ ∈ S) :
    ∀ {b : Γ.V} (δ : Γ.Path α b),
      (b ∈ S ∨ ∃ d ∈ SerreGraph.Path.darts Γ δ, d = e₁ ∨ d = e₂) →
      ∃ w ∈ S, ∃ δ' : Γ.Path α w,
        δ'.length ≤ δ.length ∧
        (∀ d ∈ SerreGraph.Path.darts Γ δ', d ∈ SerreGraph.Path.darts Γ δ) ∧
        (∀ d ∈ SerreGraph.Path.darts Γ δ', d ≠ e₁ ∧ d ≠ e₂)
  | _, .nil, h => by
    rcases h with hb | ⟨d, hd, _⟩
    · exact ⟨α, hb, .nil, le_rfl, fun _ h ↦ h, fun _ h ↦ by simp at h⟩
    · simp at hd
  | b, .cons (b := c) δ₀ e, h => by
    by_cases hprev : ∃ d ∈ SerreGraph.Path.darts Γ δ₀, d = e₁ ∨ d = e₂
    · obtain ⟨w, hw, δ', hlen, hsub, havoid⟩ :=
        exists_avoiding_path_of_path Γ α S e₁ e₂ hs1 hs2 δ₀ (Or.inr hprev)
      refine ⟨w, hw, δ', hlen.trans (Nat.le_succ _), fun d hd ↦ ?_, havoid⟩
      rw [SerreGraph.Path.darts_cons]
      exact List.mem_append_left _ (hsub d hd)
    · by_cases he : e.1 = e₁ ∨ e.1 = e₂
      · have hc : c ∈ S := by
          rcases he with rfl | rfl
          · exact e.2.1 ▸ hs1
          · exact e.2.1 ▸ hs2
        obtain ⟨w, hw, δ', hlen, hsub, havoid⟩ :=
          exists_avoiding_path_of_path Γ α S e₁ e₂ hs1 hs2 δ₀ (Or.inl hc)
        refine ⟨w, hw, δ', hlen.trans (Nat.le_succ _), fun d hd ↦ ?_, havoid⟩
        rw [SerreGraph.Path.darts_cons]
        exact List.mem_append_left _ (hsub d hd)
      · have hb : b ∈ S := by
          rcases h with hb | ⟨d, hd, hd12⟩
          · exact hb
          · rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact absurd ⟨d, hd, hd12⟩ hprev
            · exact absurd hd12 he
        refine ⟨b, hb, δ₀.cons e, le_rfl, fun _ h ↦ h, fun d hd ↦ ?_⟩
        rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact ⟨fun heq ↦ hprev ⟨d, hd, Or.inl heq⟩, fun heq ↦ hprev ⟨d, hd, Or.inr heq⟩⟩
        · exact not_or.mp he

private lemma dist_switchPairing_bounds {ℓ r m : ℕ} {α : ballTree ℓ r} {q : Pairing ℓ r}
    (j : Fin ℓ) (p x : Dangling ℓ r j true)
    (γ : (pairingGraph ℓ r q).Path (q j p).1 p.1)
    (hdp : (pairingGraph ℓ r q).dist α p.1 ≤ m)
    (hγ_len : γ.length ≤ 2 * m)
    (hγ_darts : ∀ e ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) γ,
      (pairingGraph ℓ r q).edge e ≠ (pairingGraph ℓ r q).edge (p.1, (j, true)) ∧
      (pairingGraph ℓ r q).dist α ((pairingGraph ℓ r q).src e) ≤ m)
    (hx : 3 * m + 1 < (pairingGraph ℓ r q).dist α x.1) :
    (pairingGraph ℓ r (switchPairing q j p x)).dist α p.1 ≤ 3 * m ∧
      (pairingGraph ℓ r (switchPairing q j p x)).dist p.1 (q j p).1 ≤ 2 * m := by
  let K := switchPairing q j p x
  have hz_dist : 3 * m + 1 ≤ (pairingGraph ℓ r q).dist α (q j x).1 := by
    have hlink : (pairingGraph ℓ r q).dist (q j x).1 x.1 ≤ 1 := by
      rw [SerreGraph.dist_comm]
      have htgt : (pairingGraph ℓ r q).tgt (x.1, (j, true)) = (q j x).1 := by
        rw [pairingGraph_tgt, Bool.cond_true]
        exact pairingPerm_apply_of_dangling q j x.1 x.2
      have hsrc : (pairingGraph ℓ r q).src (x.1, (j, true)) = x.1 :=
        pairingGraph_src ℓ r q (x.1, (j, true))
      rw [← hsrc, ← htgt]
      exact (pairingGraph ℓ r q).dist_src_tgt_le_one (x.1, (j, true))
    have htri := SerreGraph.dist_triangle
      (pairingGraph_path_nonempty ℓ r q α (q j x).1)
      (pairingGraph_path_nonempty ℓ r q (q j x).1 x.1)
    omega
  have hγ_K : (pairingGraph ℓ r K).dist (q j p).1 p.1 ≤ 2 * m := by
    refine (dist_le_of_lift_path_pairingGraph q K γ fun d hd ↦ ?_).trans hγ_len
    obtain ⟨hne_edge, hd_dist⟩ := hγ_darts d hd
    have hrev_pq : (pairingGraph ℓ r q).rev (p.1, (j, true)) = ((q j p).1, (j, false)) := by
      rw [pairingGraph_rev, Bool.cond_true,
        pairingPerm_apply_of_dangling q j p.1 p.2, Bool.not_true]
      rfl
    have hd1 : d ≠ (p.1, (j, true)) := fun h ↦ hne_edge (by rw [h])
    have hd2 : d ≠ ((q j p).1, (j, false)) := fun h ↦ by
      apply hne_edge
      rw [h, ← hrev_pq, SerreGraph.edge_rev]
    rw [pairingGraph_src] at hd_dist
    have hd3 : d ≠ (x.1, (j, true)) := fun h ↦ by
      rw [h] at hd_dist
      dsimp only at hd_dist
      omega
    have hd4 : d ≠ ((q j x).1, (j, false)) := fun h ↦ by
      rw [h] at hd_dist
      dsimp only at hd_dist
      omega
    exact switchPairing_tgt_eq_of_ne q j p x d hd1 hd2 hd3 hd4
  have hγ_K_symm : (pairingGraph ℓ r K).dist p.1 (q j p).1 ≤ 2 * m := by
    rw [SerreGraph.dist_comm]
    exact hγ_K
  have hconn_q := pairingGraph_path_nonempty ℓ r q α p.1
  obtain ⟨δ, hδ_len⟩ := SerreGraph.exists_length_eq_dist hconn_q
  let S : Set (ballTree ℓ r) := {p.1, (q j p).1}
  let e₁ : (pairingGraph ℓ r q).E := (p.1, (j, true))
  let e₂ : (pairingGraph ℓ r q).E := ((q j p).1, (j, false))
  have hs1 : (pairingGraph ℓ r q).src e₁ ∈ S := by
    rw [pairingGraph_src]
    exact Or.inl rfl
  have hs2 : (pairingGraph ℓ r q).src e₂ ∈ S := by
    rw [pairingGraph_src]
    exact Or.inr rfl
  obtain ⟨w, hwS, δ', hδ'_len, hδ'_sub, hδ'_avoid⟩ :=
    exists_avoiding_path_of_path (pairingGraph ℓ r q) α S e₁ e₂ hs1 hs2 δ (Or.inl (Or.inl rfl))
  have hδ'_K : (pairingGraph ℓ r K).dist α w ≤ m := by
    refine (dist_le_of_lift_path_pairingGraph q K δ' fun d hd ↦ ?_).trans
      (hδ'_len.trans (hδ_len.symm ▸ hdp))
    have hd_δ : d ∈ SerreGraph.Path.darts (pairingGraph ℓ r q) δ := hδ'_sub d hd
    obtain ⟨q₁, q₂, hsplit⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts _ δ hd_δ
    have hd_dist : (pairingGraph ℓ r q).dist α d.1 ≤ m := by
      have hsrc : (pairingGraph ℓ r q).src d = d.1 := pairingGraph_src ℓ r q d
      have hle : (pairingGraph ℓ r q).dist α d.1 ≤ q₁.length :=
        hsrc ▸ SerreGraph.dist_le_length q₁
      have hlen_split : q₁.length + 1 + q₂.length = δ.length := by
        rw [hsplit, Quiver.Path.length_comp, Quiver.Path.length_cons]
      omega
    obtain ⟨hd1, hd2⟩ := hδ'_avoid d hd
    have hd3 : d ≠ (x.1, (j, true)) := fun h ↦ by rw [h] at hd_dist; dsimp only at hd_dist; omega
    have hd4 : d ≠ ((q j x).1, (j, false)) := fun h ↦ by
      rw [h] at hd_dist; dsimp only at hd_dist; omega
    exact switchPairing_tgt_eq_of_ne q j p x d hd1 hd2 hd3 hd4
  refine ⟨?_, hγ_K_symm⟩
  change (pairingGraph ℓ r K).dist α p.1 ≤ 3 * m
  rcases hwS with rfl | rfl
  · exact hδ'_K.trans (by omega)
  · have htri := SerreGraph.dist_triangle
      (pairingGraph_path_nonempty ℓ r K α (q j p).1)
      (pairingGraph_path_nonempty ℓ r K (q j p).1 p.1)
    omega

private lemma dist_switchPairing_of_bridge {ℓ r m : ℕ} {α : ballTree ℓ r} {q : Pairing ℓ r}
    (hq : IsBad ℓ r m α q) {j : Fin ℓ} (hj : j = (exists_true_dangling_bridge hq).choose)
    (p : Dangling ℓ r j true)
    (hp : p = cast (congrArg (fun k ↦ Dangling ℓ r k true) hj.symm)
      (exists_true_dangling_bridge hq).choose_spec.choose)
    {u : ballTree ℓ r} (hu : isDangling ℓ r u j true)
    (hu_dist : 3 * m + 1 < (pairingGraph ℓ r q).dist α u) :
    (pairingGraph ℓ r (switchPairing q j p ⟨u, hu⟩)).dist α p.1 ≤ 3 * m ∧
      (pairingGraph ℓ r (switchPairing q j p ⟨u, hu⟩)).dist p.1 (q j p).1 ≤ 2 * m := by
  subst hj
  subst hp
  rcases (exists_true_dangling_bridge hq).choose_spec.choose_spec with
    ⟨γ, hdp, _, hγ_len, hγ_darts⟩
  exact dist_switchPairing_bounds _ _ ⟨u, hu⟩ γ hdp hγ_len hγ_darts hu_dist

/-- Uniform counting probability measure on `Pairing ℓ r`. -/
noncomputable def probPairing (ℓ r : ℕ) : Measure (Pairing ℓ r) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Pairing ℓ r))

/-- Definitional unfolding of `probPairing`. -/
theorem probPairing_def (ℓ r : ℕ) :
    probPairing ℓ r = ProbabilityTheory.uniformOn (Set.univ : Set (Pairing ℓ r)) := rfl

/-- `probPairing ℓ r` is a probability measure. -/
instance instIsProbabilityMeasure_probPairing (ℓ r : ℕ) :
    IsProbabilityMeasure (probPairing ℓ r) :=
  inferInstanceAs
    (IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Pairing ℓ r))))

/-- Every real-valued function on `Pairing ℓ r` is integrable under `probPairing ℓ r`. -/
theorem integrable_probPairing {ℓ r : ℕ} (f : Pairing ℓ r → ℝ) :
    Integrable f (probPairing ℓ r) :=
  Integrable.of_finite

/-- Uniform over all `r` and `α : ballTree ℓ r`, the probability that a random pairing is
`(m, α)`-bad is at most `T_m / M_val ℓ r` for a constant `T_m` independent of `r` and `α`. -/
theorem probPairing_isBad_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (r : ℕ) (α : ballTree ℓ r),
      (probPairing ℓ r).real {q : Pairing ℓ r | IsBad ℓ r m α q} ≤ T / (M_val ℓ r : ℝ) := by
  classical
  let T : ℝ := 2 * max
    ((ℓ : ℝ) * (Fintype.card (ballTree ℓ (3 * m)) : ℝ) *
      (Fintype.card (ballTree ℓ (2 * m)) : ℝ))
    (Fintype.card (ballTree ℓ (3 * m + 1)) : ℝ)
  refine ⟨T, by positivity, fun r α ↦ ?_⟩
  let B : Finset (Pairing ℓ r) := Finset.univ.filter fun q ↦ IsBad ℓ r m α q
  have hreal_eq : (probPairing ℓ r).real {q : Pairing ℓ r | IsBad ℓ r m α q} =
      (B.card : ℝ) / (Fintype.card (Pairing ℓ r) : ℝ) := by
    have hset : ({q : Pairing ℓ r | IsBad ℓ r m α q} : Set (Pairing ℓ r)) =
        (B : Set (Pairing ℓ r)) := by
      ext q
      simp [B]
    rw [hset, probPairing_def, Finset.uniformOn_univ_real_finset]
  rw [hreal_eq]
  by_cases hsmall : M_val ℓ r < 2 * Fintype.card (ballTree ℓ (3 * m + 1))
  · have hm_pos : (0 : ℝ) < (M_val ℓ r : ℝ) := by exact_mod_cast mVal_pos (by omega) r
    have hle1 : (B.card : ℝ) / (Fintype.card (Pairing ℓ r) : ℝ) ≤ 1 := by
      have hcard : B.card ≤ Fintype.card (Pairing ℓ r) := Finset.card_filter_le _ _
      have hq_pos : (0 : ℝ) < (Fintype.card (Pairing ℓ r) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Pairing ℓ r)
      exact (div_le_one hq_pos).2 (by exact_mod_cast hcard)
    have hT_ge : (M_val ℓ r : ℝ) ≤ T := by
      have hm_le : (M_val ℓ r : ℝ) ≤ 2 * (Fintype.card (ballTree ℓ (3 * m + 1)) : ℝ) := by
        exact_mod_cast hsmall.le
      exact hm_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    exact hle1.trans ((one_le_div hm_pos).2 hT_ge)
  · have hbig : 2 * Fintype.card (ballTree ℓ (3 * m + 1)) ≤ M_val ℓ r := Nat.le_of_not_lt hsmall
    let jOf : Pairing ℓ r → Fin ℓ := fun q ↦
      if h : IsBad ℓ r m α q then (exists_true_dangling_bridge h).choose
      else ⟨0, by omega⟩
    let pOf : ∀ q : Pairing ℓ r, IsBad ℓ r m α q → Dangling ℓ r (jOf q) true := fun q h ↦
      cast (congrArg (fun k ↦ Dangling ℓ r k true) (dite_eq_left h : jOf q = _).symm)
        (exists_true_dangling_bridge h).choose_spec.choose
    let Dom : Finset (Pairing ℓ r × ballTree ℓ r) :=
      Finset.univ.filter fun qx ↦
        IsBad ℓ r m α qx.1 ∧ isDangling ℓ r qx.2 (jOf qx.1) true ∧
          3 * m + 1 < (pairingGraph ℓ r qx.1).dist α qx.2
    let Φ : Pairing ℓ r × ballTree ℓ r →
        Pairing ℓ r × ballTree ℓ r × Fin ℓ × ballTree ℓ r := fun qx ↦
      if h : IsBad ℓ r m α qx.1 ∧ isDangling ℓ r qx.2 (jOf qx.1) true then
        let p := pOf qx.1 h.1
        (switchPairing qx.1 (jOf qx.1) p ⟨qx.2, h.2⟩, p.1, jOf qx.1, (qx.1 (jOf qx.1) p).1)
      else (qx.1, qx.2, ⟨0, by omega⟩, qx.2)
    let Cod : Finset (Pairing ℓ r × ballTree ℓ r × Fin ℓ × ballTree ℓ r) :=
      Finset.univ.filter fun t ↦
        (pairingGraph ℓ r t.1).dist α t.2.1 ≤ 3 * m ∧
          (pairingGraph ℓ r t.1).dist t.2.1 t.2.2.2 ≤ 2 * m
    have hMaps : Set.MapsTo Φ (Dom : Set (Pairing ℓ r × ballTree ℓ r))
        (Cod : Set (Pairing ℓ r × ballTree ℓ r × Fin ℓ × ballTree ℓ r)) := by
      intro ⟨q, u⟩ hmem
      simp only [Finset.mem_coe, Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hq, hu_dang, hu_dist⟩
      have hcond : IsBad ℓ r m α q ∧ isDangling ℓ r u (jOf q) true := ⟨hq, hu_dang⟩
      have hΦ : Φ (q, u) = (switchPairing q (jOf q) (pOf q hq) ⟨u, hu_dang⟩,
          (pOf q hq).1, jOf q, (q (jOf q) (pOf q hq)).1) := dite_eq_left hcond
      simp only [Finset.mem_coe, Cod, Finset.mem_filter, Finset.mem_univ, true_and, hΦ]
      have hj_eq : jOf q = (exists_true_dangling_bridge hq).choose := dite_eq_left hq
      exact dist_switchPairing_of_bridge hq hj_eq (pOf q hq) rfl hu_dang hu_dist
    have hInj : Set.InjOn Φ (Dom : Set (Pairing ℓ r × ballTree ℓ r)) := by
      intro ⟨q₁, u₁⟩ h1 ⟨q₂, u₂⟩ h2 heq
      simp only [Finset.mem_coe, Dom, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨hq₁, hu₁, _⟩
      rcases h2 with ⟨hq₂, hu₂, _⟩
      have hΦ1 : Φ (q₁, u₁) = (switchPairing q₁ (jOf q₁) (pOf q₁ hq₁) ⟨u₁, hu₁⟩,
          (pOf q₁ hq₁).1, jOf q₁, (q₁ (jOf q₁) (pOf q₁ hq₁)).1) := dite_eq_left ⟨hq₁, hu₁⟩
      have hΦ2 : Φ (q₂, u₂) = (switchPairing q₂ (jOf q₂) (pOf q₂ hq₂) ⟨u₂, hu₂⟩,
          (pOf q₂ hq₂).1, jOf q₂, (q₂ (jOf q₂) (pOf q₂ hq₂)).1) := dite_eq_left ⟨hq₂, hu₂⟩
      rw [hΦ1, hΦ2, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨hK, hp_val, hj, hy_val⟩
      have hEq_j : ∀ {j₁ j₂ : Fin ℓ} (hjj : j₁ = j₂) (p₁ : Dangling ℓ r j₁ true)
          (p₂ : Dangling ℓ r j₂ true) (hpv : p₁.1 = p₂.1)
          (x₁ : Dangling ℓ r j₁ true) (x₂ : Dangling ℓ r j₂ true)
          (q₁' q₂' : Pairing ℓ r)
          (hyv : (q₁' j₁ p₁).1 = (q₂' j₂ p₂).1)
          (hKq : switchPairing q₁' j₁ p₁ x₁ = switchPairing q₂' j₂ p₂ x₂),
          q₁' = q₂' ∧ x₁.1 = x₂.1 := by
        intro j₁ j₂ hjj p₁ p₂ hpv x₁ x₂ q₁' q₂' hyv hKq
        subst hjj
        have hp_eq : p₁ = p₂ := Subtype.ext hpv
        subst hp_eq
        have hy_eq : q₁' j₁ p₁ = q₂' j₁ p₁ := Subtype.ext hyv
        have hx_eq : x₁ = x₂ := by
          have hs1 := switchPairing_symm_apply_right q₁' j₁ p₁ x₁
          have hs2 := switchPairing_symm_apply_right q₂' j₁ p₁ x₂
          rw [← hs1, ← hs2, hKq, hy_eq]
        subst hx_eq
        have hq_eq : q₁' = q₂' := by
          have := congrArg (fun K ↦ switchPairing K j₁ p₁ x₁) hKq
          simpa [switchPairing_self] using this
        exact ⟨hq_eq, rfl⟩
      obtain ⟨hq_eq, hu_eq⟩ := hEq_j hj (pOf q₁ hq₁) (pOf q₂ hq₂) hp_val
        ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ q₁ q₂ hy_val hK
      exact Prod.ext hq_eq hu_eq
    have hcard_le : Dom.card ≤ Cod.card :=
      Finset.card_le_card_of_injOn Φ hMaps hInj
    have hDom_lb : (M_val ℓ r - Fintype.card (ballTree ℓ (3 * m + 1))) * B.card ≤ Dom.card := by
      have hDom_eq : Dom.card = ∑ q ∈ B,
          (Finset.univ.filter fun u : ballTree ℓ r ↦
            isDangling ℓ r u (jOf q) true ∧ 3 * m + 1 < (pairingGraph ℓ r q).dist α u).card := by
        have hpart : Dom = B.biUnion fun q ↦
            (Finset.univ.filter fun u : ballTree ℓ r ↦
              isDangling ℓ r u (jOf q) true ∧
                3 * m + 1 < (pairingGraph ℓ r q).dist α u).map
              ⟨fun u ↦ (q, u), fun u₁ u₂ h ↦ congrArg Prod.snd h⟩ := by
          ext ⟨q, u⟩
          simp only [Dom, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          constructor
          · rintro ⟨hq, hu⟩
            exact ⟨q, hq, u, hu, rfl⟩
          · rintro ⟨q', hq', u', hu', h⟩
            change (q', u') = (q, u) at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨hq', hu'⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.card_map]
        · intro q₁ _ q₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ⟨q, u⟩ h1 h2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h1 with ⟨u₁, _, h1⟩
          rcases h2 with ⟨u₂, _, h2⟩
          change (q₁, u₁) = (q, u) at h1
          change (q₂, u₂) = (q, u) at h2
          exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      rw [hDom_eq]
      refine le_trans (b := ∑ _q ∈ B, (M_val ℓ r - Fintype.card (ballTree ℓ (3 * m + 1))))
        ?_ (Finset.sum_le_sum fun q _ ↦ ?_)
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · let S_d : Finset (Dangling ℓ r (jOf q) true) :=
          Finset.univ.filter fun x ↦ 3 * m + 1 < (pairingGraph ℓ r q).dist α x.1
        have hS_inj : S_d.card ≤
            (Finset.univ.filter fun u : ballTree ℓ r ↦
              isDangling ℓ r u (jOf q) true ∧
                3 * m + 1 < (pairingGraph ℓ r q).dist α u).card := by
          refine Finset.card_le_card_of_injOn (fun x ↦ x.1) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, S_d, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [x.2, hx]
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
        have hcompl : (Finset.univ.filter fun x : Dangling ℓ r (jOf q) true ↦
            (pairingGraph ℓ r q).dist α x.1 ≤ 3 * m + 1).card ≤
            Fintype.card (ballTree ℓ (3 * m + 1)) := by
          have hball := card_ball_pairingGraph_le ℓ r q α (3 * m + 1)
          let g : {x : Dangling ℓ r (jOf q) true // (pairingGraph ℓ r q).dist α x.1 ≤ 3 * m + 1} →
              {w : ballTree ℓ r // Nonempty ((pairingGraph ℓ r q).Path α w) ∧
                (pairingGraph ℓ r q).dist α w ≤ 3 * m + 1} := fun x ↦
            ⟨x.1.1, pairingGraph_path_nonempty ℓ r q α x.1.1, x.2⟩
          have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
            Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h))
          have h1 : Fintype.card {x : Dangling ℓ r (jOf q) true //
              (pairingGraph ℓ r q).dist α x.1 ≤ 3 * m + 1} ≤
              Nat.card {w : ballTree ℓ r // Nonempty ((pairingGraph ℓ r q).Path α w) ∧
                (pairingGraph ℓ r q).dist α w ≤ 3 * m + 1} := by
            rw [← Nat.card_eq_fintype_card]
            exact Nat.card_le_card_of_injective g hg_inj
          rw [Fintype.card_subtype] at h1
          exact h1.trans hball
        have hpart_d : S_d.card + (Finset.univ.filter fun x : Dangling ℓ r (jOf q) true ↦
            (pairingGraph ℓ r q).dist α x.1 ≤ 3 * m + 1).card = M_val ℓ r := by
          have hdisj : S_d = (Finset.univ.filter fun x : Dangling ℓ r (jOf q) true ↦
              ¬ (pairingGraph ℓ r q).dist α x.1 ≤ 3 * m + 1) := by
            ext x
            simp [S_d, not_le]
          rw [hdisj, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
            card_dangling]
        omega
    have hCod_ub : Cod.card ≤ Fintype.card (Pairing ℓ r) *
        (Fintype.card (ballTree ℓ (3 * m)) * ℓ * Fintype.card (ballTree ℓ (2 * m))) := by
      have hCod_eq : Cod.card = ∑ K : Pairing ℓ r, ∑ p_val ∈ Finset.univ.filter
          (fun w : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist α w ≤ 3 * m),
          ∑ _j : Fin ℓ, (Finset.univ.filter
            (fun y : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist p_val y ≤ 2 * m)).card := by
        rw [Finset.card_filter]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p_val _ ↦ ?_
        by_cases hp : (pairingGraph ℓ r K).dist α p_val ≤ 3 * m
        · simp only [hp, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun _j _ ↦ ?_
          rw [Finset.card_filter]
        · simp [hp]
      rw [hCod_eq]
      have hball_le : ∀ (K : Pairing ℓ r) (u : ballTree ℓ r) (R : ℕ),
          (Finset.univ.filter fun w : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist u w ≤ R).card ≤
            Fintype.card (ballTree ℓ R) := by
        intro K u R
        have hball := card_ball_pairingGraph_le ℓ r K u R
        let g : {w : ballTree ℓ r // (pairingGraph ℓ r K).dist u w ≤ R} →
            {w : ballTree ℓ r // Nonempty ((pairingGraph ℓ r K).Path u w) ∧
              (pairingGraph ℓ r K).dist u w ≤ R} := fun w ↦
          ⟨w.1, pairingGraph_path_nonempty ℓ r K u w.1, w.2⟩
        have hg_inj : Function.Injective g := fun w₁ w₂ h ↦
          Subtype.ext (congrArg (fun x ↦ x.1) h)
        have h1 : Fintype.card {w : ballTree ℓ r // (pairingGraph ℓ r K).dist u w ≤ R} ≤
            Nat.card {w : ballTree ℓ r // Nonempty ((pairingGraph ℓ r K).Path u w) ∧
              (pairingGraph ℓ r K).dist u w ≤ R} := by
          rw [← Nat.card_eq_fintype_card]
          exact Nat.card_le_card_of_injective g hg_inj
        rw [Fintype.card_subtype] at h1
        exact h1.trans hball
      calc ∑ K : Pairing ℓ r, ∑ p_val ∈ Finset.univ.filter
              (fun w : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist α w ≤ 3 * m),
              ∑ _j : Fin ℓ, (Finset.univ.filter
                (fun y : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist p_val y ≤ 2 * m)).card
          ≤ ∑ K : Pairing ℓ r, ∑ _p_val ∈ Finset.univ.filter
              (fun w : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist α w ≤ 3 * m),
              ∑ _j : Fin ℓ, Fintype.card (ballTree ℓ (2 * m)) := by
            refine Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun p_val _ ↦
              Finset.sum_le_sum fun _j _ ↦ hball_le K p_val (2 * m)
        _ = ∑ K : Pairing ℓ r, (Finset.univ.filter
              (fun w : ballTree ℓ r ↦ (pairingGraph ℓ r K).dist α w ≤ 3 * m)).card *
              (ℓ * Fintype.card (ballTree ℓ (2 * m))) := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            simp [Finset.sum_const, smul_eq_mul, mul_comm, mul_assoc]
        _ ≤ ∑ _K : Pairing ℓ r, Fintype.card (ballTree ℓ (3 * m)) *
              (ℓ * Fintype.card (ballTree ℓ (2 * m))) := by
            refine Finset.sum_le_sum fun K _ ↦ Nat.mul_le_mul_right _ (hball_le K α (3 * m))
        _ = Fintype.card (Pairing ℓ r) *
              (Fintype.card (ballTree ℓ (3 * m)) * ℓ * Fintype.card (ballTree ℓ (2 * m))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    have hcomb : (M_val ℓ r - Fintype.card (ballTree ℓ (3 * m + 1))) * B.card ≤
        Fintype.card (Pairing ℓ r) *
          (Fintype.card (ballTree ℓ (3 * m)) * ℓ * Fintype.card (ballTree ℓ (2 * m))) :=
      hDom_lb.trans (hcard_le.trans hCod_ub)
    have hcomb_r : ((M_val ℓ r : ℝ) - (Fintype.card (ballTree ℓ (3 * m + 1)) : ℝ)) *
        (B.card : ℝ) ≤
        (Fintype.card (Pairing ℓ r) : ℝ) *
          ((ℓ : ℝ) * (Fintype.card (ballTree ℓ (3 * m)) : ℝ) *
            (Fintype.card (ballTree ℓ (2 * m)) : ℝ)) := by
      have hsub_le : Fintype.card (ballTree ℓ (3 * m + 1)) ≤ M_val ℓ r := by omega
      have hcast : (((M_val ℓ r - Fintype.card (ballTree ℓ (3 * m + 1))) * B.card : ℕ) : ℝ) ≤
          ((Fintype.card (Pairing ℓ r) * (Fintype.card (ballTree ℓ (3 * m)) * ℓ *
            Fintype.card (ballTree ℓ (2 * m))) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      rw [Nat.cast_mul, Nat.cast_sub hsub_le] at hcast
      push_cast at hcast
      linarith
    have hm_half : (M_val ℓ r : ℝ) / 2 ≤
        (M_val ℓ r : ℝ) - (Fintype.card (ballTree ℓ (3 * m + 1)) : ℝ) := by
      have hbig_r : 2 * (Fintype.card (ballTree ℓ (3 * m + 1)) : ℝ) ≤ (M_val ℓ r : ℝ) := by
        exact_mod_cast hbig
      linarith
    have hhalf_prod : ((M_val ℓ r : ℝ) / 2) * (B.card : ℝ) ≤
        (Fintype.card (Pairing ℓ r) : ℝ) *
          ((ℓ : ℝ) * (Fintype.card (ballTree ℓ (3 * m)) : ℝ) *
            (Fintype.card (ballTree ℓ (2 * m)) : ℝ)) :=
      (mul_le_mul_of_nonneg_right hm_half (Nat.cast_nonneg _)).trans hcomb_r
    have hm_pos : (0 : ℝ) < (M_val ℓ r : ℝ) := by exact_mod_cast mVal_pos (by omega) r
    have hq_pos : (0 : ℝ) < (Fintype.card (Pairing ℓ r) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Pairing ℓ r)
    have hdiv : (B.card : ℝ) / (Fintype.card (Pairing ℓ r) : ℝ) ≤
        2 * ((ℓ : ℝ) * (Fintype.card (ballTree ℓ (3 * m)) : ℝ) *
          (Fintype.card (ballTree ℓ (2 * m)) : ℝ)) / (M_val ℓ r : ℝ) := by
      rw [div_le_div_iff₀ hq_pos hm_pos]
      nlinarith
    refine hdiv.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hm_pos.le

end Step1Switching

section Step2LocalTree

/-- If `q` is not `(m, α)`-bad, then every `m`-step walk starting at `α` returns to `α` if and
only if its free-group word is `1`. -/
theorem walkEnd_pairingPerm_eq_self_iff_of_not_isBad {ℓ r m : ℕ} {α : ballTree ℓ r}
    {q : Pairing ℓ r} (hgood : ¬ IsBad ℓ r m α q)
    (steps : Fin m → Option (Fin ℓ × Bool)) :
    walkEnd (pairingPerm q) α (List.ofFn steps) = α ↔ walkWord (List.ofFn steps) = 1 := by
  refine ⟨fun hret ↦ ?_, walkEnd_eq_self_of_walkWord_eq_one (pairingPerm q) α⟩
  by_contra hne
  let L := List.ofFn steps
  let pRaw : (coverOfPerm ℓ (pairingPerm q)).Path α (walkEnd (pairingPerm q) α L) :=
    pathOfSteps (pairingPerm q) α L
  let p : (coverOfPerm ℓ (pairingPerm q)).Path α α := pRaw.cast rfl hret
  let pRed := SerreGraph.Path.reduce (coverOfPerm ℓ (pairingPerm q)) p
  have hp_len : p.length ≤ m := by
    have hp_eq : p.length = pRaw.length := by
      dsimp only [p]
      exact @length_path_cast' (coverOfPerm ℓ (pairingPerm q)).V
        (coverOfPerm ℓ (pairingPerm q)).toQuiver _ _ _ _ rfl hret pRaw
    rw [hp_eq]
    change (pathOfSteps (pairingPerm q) α L).length ≤ m
    rw [length_pathOfSteps]
    exact (List.length_filterMap_le _ _).trans (by simp [L])
  have hred_len : pRed.length ≤ m :=
    (SerreGraph.Path.length_reduce_le (coverOfPerm ℓ (pairingPerm q)) p).trans hp_len
  have hred_ne_nil : pRed ≠ Quiver.Path.nil := by
    intro hnil
    apply hne
    have h1 := walkWord_eq_one_of_reduce_eq_nil hnil
    have hword_p : wordOfPath p = L.filterMap id := by
      dsimp only [p]
      rw [wordOfPath_def, SerreGraph.Path.darts_cast, ← wordOfPath_def]
      exact wordOfPath_pathOfSteps (pairingPerm q) α L
    rw [hword_p] at h1
    exact h1
  have hred_pos : 1 ≤ pRed.length := by
    cases h : pRed with
    | nil => exact absurd h hred_ne_nil
    | cons _ _ => simp
  obtain ⟨v, c, hc_simp, hc_len, _, hc_verts⟩ := exists_simpleLoop_of_isReduced
    (coverOfPerm ℓ (pairingPerm q)) pRed.length pRed rfl hred_pos
    (SerreGraph.Path.isReduced_reduce _ _)
  apply hgood
  rw [isBad_iff]
  refine ⟨v, c, hc_simp, hc_len.trans (hred_len.trans (by omega)), fun w hw ↦ ?_⟩
  have hw_red : w ∈ pathVerticesInit (coverOfPerm ℓ (pairingPerm q)) pRed := hc_verts w hw
  exact (dist_le_length_of_mem_pathVerticesInit _ pRed hw_red).1.trans hred_len

/-- Block matrix local-tree identity: at any non-bad vertex `α`, the local `m`-th moment
trace equals the infinite tree value. -/
theorem sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad {ℓ r m p : ℕ}
    {α : ballTree ℓ r} {q : Pairing ℓ r} (hgood : ¬ IsBad ℓ r m α q)
    (P : BlockJacobiParams ℓ p) :
    ∑ i : Fin p, ⟪lp.single 2 α (EuclideanSpace.single i (1 : ℂ)),
        ((blockJacobiOp (pairingPerm q) P) ^ m)
          (lp.single 2 α (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ =
      ∑ i : Fin p, ⟪lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single i (1 : ℂ)),
        ((blockJacobiOp (cayleyPerm ℓ) P) ^ m)
          (lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ :=
  sum_inner_blockJacobiOp_pow_single_eq_tree_of_walkEnd_iff (pairingPerm q) P m α
    (walkEnd_pairingPerm_eq_self_iff_of_not_isBad hgood)

/-- Scalar local-tree identity: at any non-bad vertex `α`, the scalar diagonal `m`-th
moment equals the tree DOS `m`-th moment. -/
theorem inner_blockJacobiOp_pow_single_scalar_eq_dosMoment_of_not_isBad {ℓ r m : ℕ}
    {α : ballTree ℓ r} {q : Pairing ℓ r} (hgood : ¬ IsBad ℓ r m α q)
    (b : ℝ) (a : Fin ℓ → ℝ) :
    Complex.re ⟪lp.single 2 α (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)),
        ((blockJacobiOp (pairingPerm q) (scalarJacobiParams b a)) ^ m)
          (lp.single 2 α (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)))⟫_ℂ =
      ∫ x : ℝ, x ^ m ∂(dosMeasure ℓ 1 (scalarJacobiParams b a) : Measure ℝ) := by
  rw [integral_pow_dosMeasure_eq_inner]
  simp only [Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, Fin.default_eq_zero]
  have h := sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad hgood (scalarJacobiParams b a)
  simp only [Fintype.sum_unique, Fin.default_eq_zero] at h
  exact congrArg Complex.re h

end Step2LocalTree

section Step3MomentExpectation

private lemma abs_re_sum_inner_blockJacobiOp_pow_le {V : Type*} [DecidableEq V] {ℓ p : ℕ}
    [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (m : ℕ) (v : V) :
    |(p : ℝ)⁻¹ * Complex.re (∑ i : Fin p,
        ⟪lp.single 2 v (EuclideanSpace.single i (1 : ℂ)),
          ((blockJacobiOp σ P) ^ m)
            (lp.single 2 v (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ)| ≤
      (blockJacobiNormBound P) ^ m := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hterm : ∀ i : Fin p,
      ‖⟪lp.single 2 v (EuclideanSpace.single i (1 : ℂ)),
        ((blockJacobiOp σ P) ^ m)
          (lp.single 2 v (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ‖ ≤
        (blockJacobiNormBound P) ^ m := by
    intro i
    let ξ : VecL2 V p := lp.single 2 v (EuclideanSpace.single i (1 : ℂ))
    have hnorm1 : ‖ξ‖ = 1 := by simp [ξ, lp.norm_single, EuclideanSpace.single, PiLp.norm_single]
    calc ‖⟪ξ, ((blockJacobiOp σ P) ^ m) ξ⟫_ℂ‖
        ≤ ‖ξ‖ * ‖((blockJacobiOp σ P) ^ m) ξ‖ := norm_inner_le_norm _ _
      _ = ‖((blockJacobiOp σ P) ^ m) ξ‖ := by rw [hnorm1, one_mul]
      _ ≤ ‖(blockJacobiOp σ P) ^ m‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(blockJacobiOp σ P) ^ m‖ := by rw [hnorm1, mul_one]
      _ ≤ ‖blockJacobiOp σ P‖ ^ m := by
          cases m with
          | zero =>
            rw [pow_zero, pow_zero]
            change ‖ContinuousLinearMap.id ℂ (VecL2 V p)‖ ≤ 1
            exact ContinuousLinearMap.norm_id_le
          | succ k => exact norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ (blockJacobiNormBound P) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_blockJacobiOp_le σ P) m
  have hsum : ‖∑ i : Fin p, ⟪lp.single 2 v (EuclideanSpace.single i (1 : ℂ)),
      ((blockJacobiOp σ P) ^ m)
        (lp.single 2 v (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ‖ ≤
      (p : ℝ) * (blockJacobiNormBound P) ^ m := by
    calc ‖∑ i : Fin p, _‖
        ≤ ∑ i : Fin p, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin p, (blockJacobiNormBound P) ^ m :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (p : ℝ) * (blockJacobiNormBound P) ^ m := by
          simp [Finset.sum_const]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
  calc (p : ℝ)⁻¹ * |Complex.re (∑ i : Fin p, _)|
      ≤ (p : ℝ)⁻¹ * ‖∑ i : Fin p, _‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_pos.mpr hp_pos).le
    _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (blockJacobiNormBound P) ^ m) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hp_pos).le
    _ = (blockJacobiNormBound P) ^ m := by
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]

/-- For every `m : ℕ` and `P : BlockJacobiParams ℓ p` (`[NeZero p]`, `2 ≤ ℓ`), there is a
constant `U_m ≥ 0` independent of `r` such that the expected absolute `m`-th moment difference
under `probPairing ℓ r` is at most `U_m / M_val ℓ r`. -/
theorem integral_abs_sub_moment_le {ℓ p : ℕ} (hℓ : 2 ≤ ℓ) [NeZero p]
    (P : BlockJacobiParams ℓ p) (m : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ r : ℕ,
      ∫ q : Pairing ℓ r,
        |∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) -
          ∫ x : ℝ, x ^ m ∂(dosMeasure ℓ p P : Measure ℝ)| ∂(probPairing ℓ r) ≤
        U / (M_val ℓ r : ℝ) := by
  classical
  obtain ⟨T, hT_nonneg, hT⟩ := probPairing_isBad_le hℓ m
  let Γ := blockJacobiNormBound P
  refine ⟨2 * Γ ^ m * T, mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (blockJacobiNormBound_nonneg P) m)) hT_nonneg, fun r ↦ ?_⟩
  let momAt : Pairing ℓ r → ballTree ℓ r → ℝ := fun q α ↦
    (p : ℝ)⁻¹ * Complex.re (∑ i : Fin p,
      ⟪lp.single 2 α (EuclideanSpace.single i (1 : ℂ)),
        ((blockJacobiOp (pairingPerm q) P) ^ m)
          (lp.single 2 α (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ)
  let treeMom : ℝ := ∫ x : ℝ, x ^ m ∂(dosMeasure ℓ p P : Measure ℝ)
  have htree_eq : treeMom =
      (p : ℝ)⁻¹ * Complex.re (∑ i : Fin p,
        ⟪lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single i (1 : ℂ)),
          ((blockJacobiOp (cayleyPerm ℓ) P) ^ m)
            (lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) :=
    integral_pow_dosMeasure_eq_inner P m
  have htree_bound : |treeMom| ≤ Γ ^ m := by
    rw [htree_eq]
    exact abs_re_sum_inner_blockJacobiOp_pow_le (cayleyPerm ℓ) P m 1
  have hN_pos : (0 : ℝ) < (Fintype.card (ballTree ℓ r) : ℝ) := by
    exact_mod_cast card_ballTree_pos hℓ r
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hdiff_eq : ∀ q : Pairing ℓ r,
      ∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) - treeMom =
        (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r, (momAt q α - treeMom) := by
    intro q
    rw [integral_pow_eigenvalueCountingMeasure]
    have hre_sum : Complex.re (∑ α : ballTree ℓ r, ∑ i : Fin p,
        ⟪lp.single 2 α (EuclideanSpace.single i (1 : ℂ)),
          ((blockJacobiOp (pairingPerm q) P) ^ m)
            (lp.single 2 α (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) =
        ∑ α : ballTree ℓ r, Complex.re (∑ i : Fin p,
          ⟪lp.single 2 α (EuclideanSpace.single i (1 : ℂ)),
            ((blockJacobiOp (pairingPerm q) P) ^ m)
              (lp.single 2 α (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) := by
      clear hT hT_nonneg htree_bound htree_eq
      generalize (Finset.univ : Finset (ballTree ℓ r)) = s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]
    rw [hre_sum, Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]
    have hconst : treeMom =
        (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ _α : ballTree ℓ r, treeMom := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN_pos.ne', one_mul]
    conv_lhs => rhs; rw [hconst]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hpointwise : ∀ q : Pairing ℓ r,
      |∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) - treeMom| ≤
        (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r,
          if IsBad ℓ r m α q then 2 * Γ ^ m else 0 := by
    intro q
    rw [hdiff_eq q, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hN_pos).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    by_cases hbad : IsBad ℓ r m α q
    · simp only [hbad, ↓reduceIte]
      have h1 : |momAt q α| ≤ Γ ^ m :=
        abs_re_sum_inner_blockJacobiOp_pow_le (pairingPerm q) P m α
      exact (abs_sub _ _).trans (by linarith)
    · simp only [hbad, ↓reduceIte]
      have heq := sum_inner_blockJacobiOp_pow_single_eq_tree_of_not_isBad hbad P
      have hmom : momAt q α = treeMom := by
        simp only [momAt, htree_eq, heq]
      simp [hmom]
  have hint_l : Integrable (fun q : Pairing ℓ r ↦
      |∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) - treeMom|)
      (probPairing ℓ r) :=
    integrable_probPairing _
  have hint_r : Integrable (fun q : Pairing ℓ r ↦
      (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r,
        if IsBad ℓ r m α q then 2 * Γ ^ m else 0) (probPairing ℓ r) :=
    integrable_probPairing _
  calc ∫ q : Pairing ℓ r,
        |∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) - treeMom|
        ∂(probPairing ℓ r)
      ≤ ∫ q : Pairing ℓ r,
          (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r,
            (if IsBad ℓ r m α q then 2 * Γ ^ m else 0) ∂(probPairing ℓ r) :=
        integral_mono hint_l hint_r hpointwise
    _ = (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r,
          (2 * Γ ^ m * (probPairing ℓ r).real {q : Pairing ℓ r | IsBad ℓ r m α q}) := by
        rw [probPairing_def, TauCeti.Probability.integral_uniformOn_univ]
        simp only [smul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ α : ballTree ℓ r,
            ((Fintype.card (Pairing ℓ r) : ℝ)⁻¹ * ∑ q : Pairing ℓ r,
              if IsBad ℓ r m α q then 2 * Γ ^ m else 0) =
              2 * Γ ^ m * (probPairing ℓ r).real {q : Pairing ℓ r | IsBad ℓ r m α q} := by
          intro α
          have hset : ({q : Pairing ℓ r | IsBad ℓ r m α q} : Set (Pairing ℓ r)) =
              ((Finset.univ.filter fun q ↦ IsBad ℓ r m α q : Finset (Pairing ℓ r)) :
                Set (Pairing ℓ r)) := by
            ext q
            simp
          rw [hset, probPairing_def, Finset.uniformOn_univ_real_finset, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul]
          ring
        have hreord : (Fintype.card (Pairing ℓ r) : ℝ)⁻¹ *
            ((Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r, ∑ q : Pairing ℓ r,
              if IsBad ℓ r m α q then 2 * Γ ^ m else 0) =
            (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ α : ballTree ℓ r,
              ((Fintype.card (Pairing ℓ r) : ℝ)⁻¹ * ∑ q : Pairing ℓ r,
                if IsBad ℓ r m α q then 2 * Γ ^ m else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring
        rw [hreord]
        simp_rw [hinner]
        rw [← Finset.mul_sum]
        rfl
    _ ≤ (Fintype.card (ballTree ℓ r) : ℝ)⁻¹ * ∑ _α : ballTree ℓ r,
          (2 * Γ ^ m * (T / (M_val ℓ r : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_)
          (inv_pos.mpr hN_pos).le
        exact mul_le_mul_of_nonneg_left (hT r α)
          (mul_nonneg (by norm_num) (pow_nonneg (blockJacobiNormBound_nonneg P) m))
    _ = 2 * Γ ^ m * T / (M_val ℓ r : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN_pos.ne', one_mul]
        ring

end Step3MomentExpectation

section Step4MainTheorem

/-- The product probability measure on sequences of independent uniform boundary pairings
`(q_1, q_2, ...) ∈ ∏_{r ≥ 1} Q_r`. -/
noncomputable def pairingSeqMeasure (ℓ : ℕ) : Measure (∀ r : ℕ, Pairing ℓ (r + 1)) :=
  Measure.infinitePi fun r ↦ probPairing ℓ (r + 1)

/-- Definitional unfolding of `pairingSeqMeasure`. -/
theorem pairingSeqMeasure_def (ℓ : ℕ) :
    pairingSeqMeasure ℓ = Measure.infinitePi fun r ↦ probPairing ℓ (r + 1) := rfl

/-- `pairingSeqMeasure ℓ` is a probability measure. -/
instance instIsProbabilityMeasure_pairingSeqMeasure (ℓ : ℕ) :
    IsProbabilityMeasure (pairingSeqMeasure ℓ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun r ↦ probPairing ℓ (r + 1)))

/-- Almost surely under `pairingSeqMeasure ℓ`, all moments of the finite-cover eigenvalue
counting measures converge to those of `dosMeasure ℓ p P`. -/
theorem tendsto_moment_ae_pairingSeqMeasure {ℓ p : ℕ} (hℓ : 2 ≤ ℓ) [NeZero p]
    (P : BlockJacobiParams ℓ p) :
    ∀ᵐ ω ∂pairingSeqMeasure ℓ, ∀ m : ℕ,
      Tendsto (fun r ↦ ∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm (ω r)) P :
          Measure ℝ))
        atTop (𝓝 (∫ x : ℝ, x ^ m ∂(dosMeasure ℓ p P : Measure ℝ))) := by
  rw [ae_all_iff]
  intro m
  obtain ⟨U, hU_nonneg, hU⟩ := integral_abs_sub_moment_le hℓ P m
  let diff : ∀ r : ℕ, Pairing ℓ (r + 1) → ℝ := fun r q ↦
    |∫ x : ℝ, x ^ m ∂(eigenvalueCountingMeasure (pairingPerm q) P : Measure ℝ) -
      ∫ x : ℝ, x ^ m ∂(dosMeasure ℓ p P : Measure ℝ)|
  let ε : ℕ → ℝ := fun r ↦ (Real.sqrt (M_val ℓ (r + 1) : ℝ))⁻¹
  have hε_pos : ∀ r : ℕ, 0 < ε r := fun r ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast mVal_pos (by omega) (r + 1)))
  have hmarkov : ∀ r : ℕ,
      (probPairing ℓ (r + 1)).real {q | ε r ≤ diff r q} ≤
        U / Real.sqrt (M_val ℓ (r + 1) : ℝ) := by
    intro r
    have hint : Integrable (diff r) (probPairing ℓ (r + 1)) :=
      integrable_probPairing (diff r)
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint (ε r)
    have hbound := hm.trans (hU (r + 1))
    have hm_pos : (0 : ℝ) < (M_val ℓ (r + 1) : ℝ) := by
      exact_mod_cast mVal_pos (by omega) (r + 1)
    have hsq : Real.sqrt (M_val ℓ (r + 1) : ℝ) * Real.sqrt (M_val ℓ (r + 1) : ℝ) =
        (M_val ℓ (r + 1) : ℝ) :=
      Real.mul_self_sqrt hm_pos.le
    calc (probPairing ℓ (r + 1)).real {q | ε r ≤ diff r q}
        = (ε r)⁻¹ * (ε r * (probPairing ℓ (r + 1)).real {q | ε r ≤ diff r q}) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hε_pos r).ne', one_mul]
      _ ≤ (ε r)⁻¹ * (U / (M_val ℓ (r + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound (inv_pos.mpr (hε_pos r)).le
      _ = U / Real.sqrt (M_val ℓ (r + 1) : ℝ) := by
          simp only [ε, inv_inv]
          have hs_ne : Real.sqrt (M_val ℓ (r + 1) : ℝ) ≠ 0 :=
            (Real.sqrt_pos.mpr hm_pos).ne'
          calc Real.sqrt (M_val ℓ (r + 1) : ℝ) * (U / (M_val ℓ (r + 1) : ℝ))
              = Real.sqrt (M_val ℓ (r + 1) : ℝ) *
                  (U / (Real.sqrt (M_val ℓ (r + 1) : ℝ) * Real.sqrt (M_val ℓ (r + 1) : ℝ))) := by
                rw [hsq]
            _ = U / Real.sqrt (M_val ℓ (r + 1) : ℝ) := by
                field_simp [hs_ne]
  let E : ℕ → Set (∀ r : ℕ, Pairing ℓ (r + 1)) := fun r ↦
    {ω | ε r ≤ diff r (ω r)}
  have hE_meas : ∀ r : ℕ,
      pairingSeqMeasure ℓ (E r) ≤ ENNReal.ofReal (U / Real.sqrt (M_val ℓ (r + 1) : ℝ)) := by
    intro r
    have hmap : pairingSeqMeasure ℓ (E r) =
        (probPairing ℓ (r + 1)) {q | ε r ≤ diff r q} := by
      have hpre : E r = (fun ω : ∀ k : ℕ, Pairing ℓ (k + 1) ↦ ω r) ⁻¹'
          {q : Pairing ℓ (r + 1) | ε r ≤ diff r q} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply r)
          (DiscreteMeasurableSpace.forall_measurableSet _),
        pairingSeqMeasure_def, Measure.infinitePi_map_eval]
    rw [hmap, ← ENNReal.ofReal_toReal (measure_ne_top (probPairing ℓ (r + 1)) _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hmarkov r)
  let ρ : ℝ := (Real.sqrt ((2 * ℓ - 1 : ℕ) : ℝ))⁻¹
  have hρ_nonneg : 0 ≤ ρ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hρ_lt_one : ρ < 1 := by
    have hgt1 : (1 : ℝ) < (2 * ℓ - 1 : ℕ) := by
      have : (3 : ℕ) ≤ 2 * ℓ - 1 := by omega
      exact_mod_cast (by omega : 1 < 2 * ℓ - 1)
    have hsq1 : (1 : ℝ) < Real.sqrt ((2 * ℓ - 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hgt1
    exact inv_lt_one_of_one_lt₀ hsq1
  have hsqrt_pow : ∀ n : ℕ,
      Real.sqrt (((2 * ℓ - 1 : ℕ) : ℝ) ^ n) = (Real.sqrt ((2 * ℓ - 1 : ℕ) : ℝ)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih]
  have hε_eq_pow : ∀ r : ℕ, ε r = ρ ^ (r + 1) := by
    intro r
    simp only [ε, ρ, M_val_def, Nat.cast_pow, hsqrt_pow, inv_pow]
  have htsum_ne_top : ∑' r : ℕ, pairingSeqMeasure ℓ (E r) ≠ ∞ := by
    have hsum_real : Summable (fun r : ℕ ↦ U / Real.sqrt (M_val ℓ (r + 1) : ℝ)) := by
      have hgeom : Summable (fun r : ℕ ↦ U * ρ * ρ ^ r) := by
        simpa [mul_assoc] using (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left (U * ρ)
      refine hgeom.congr fun r ↦ ?_
      have h1 : (Real.sqrt (M_val ℓ (r + 1) : ℝ))⁻¹ = ρ ^ (r + 1) := hε_eq_pow r
      rw [div_eq_mul_inv, h1, pow_succ']
      ring
    have hsum_enn : (∑' r : ℕ, ENNReal.ofReal (U / Real.sqrt (M_val ℓ (r + 1) : ℝ))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ div_nonneg hU_nonneg (Real.sqrt_nonneg _))
        hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_enn (tsum_le_tsum hE_meas)
  have hae : ∀ᵐ ω ∂pairingSeqMeasure ℓ, ∀ᶠ r in atTop, ω ∉ E r :=
    ae_eventually_notMem htsum_ne_top
  filter_upwards [hae] with ω hω
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℕ ↦ ρ * ρ ^ r) atTop (𝓝 (ρ * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one)
    rw [mul_zero] at h0
    refine h0.congr fun r ↦ ?_
    rw [hε_eq_pow, pow_succ']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hω] with r hr
  simp only [E, Set.mem_ofPred_eq, not_le] at hr
  exact hr.le

/-- Block Jacobi convergence theorem: for almost every random boundary pairing sequence
`ω : ∀ r : ℕ, Pairing ℓ (r + 1)` under the product uniform measure `pairingSeqMeasure ℓ`
(`2 ≤ ℓ`), the normalized eigenvalue counting measures
`eigenvalueCountingMeasure (pairingPerm (ω r)) P` converge weakly to `dosMeasure ℓ p P`. -/
theorem tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure {ℓ p : ℕ} (hℓ : 2 ≤ ℓ)
    [NeZero p] (P : BlockJacobiParams ℓ p) :
    ∀ᵐ ω ∂pairingSeqMeasure ℓ,
      Tendsto (fun r ↦ eigenvalueCountingMeasure (pairingPerm (ω r)) P)
        atTop (𝓝 (dosMeasure ℓ p P)) := by
  filter_upwards [tendsto_moment_ae_pairingSeqMeasure hℓ P] with ω hmom
  exact tendsto_of_tendsto_moments
    (fun k ↦ Eventually.of_forall fun r ↦ integrable_pow_eigenvalueCountingMeasure _ P k) hmom

/-- Scalar Jacobi convergence theorem: specialization of
`tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure` to scalar Jacobi parameters `(b, a)`. -/
theorem tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure_scalar {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (b : ℝ) (a : Fin ℓ → ℝ) :
    ∀ᵐ ω ∂pairingSeqMeasure ℓ,
      Tendsto (fun r ↦ eigenvalueCountingMeasure (pairingPerm (ω r)) (scalarJacobiParams b a))
        atTop (𝓝 (dosMeasure ℓ 1 (scalarJacobiParams b a))) :=
  tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure hℓ (scalarJacobiParams b a)

end Step4MainTheorem

end Papers.arxiv_2011_05770
