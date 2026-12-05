module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_09107.Defs
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib.Combinatorics.Matroid.Loop

/-!
# Flame-Gammoid Equivalence and the Coloop Augmentation Lemma

Formalization of Section 2 (flame-gammoid characterization) and Section 3 (the coloop augmentation
lemma and Figure 1 path-splicing construction) of Attila Joó's paper *Greedoids from flames*
(`arXiv:2008.09107v1`).

## Main declarations

* `isFlame_iff_localGammoid_eq_freeOn`: equivalence between `IsFlame r F` and every non-root local
  edge-gammoid `localGammoid F r v` being the free matroid on `inArcs F v`.
* `key_lemma`: coloop augmentation in `localGammoid (insert e H) r e.2.1` when
  `localEdgeConn H r u < localEdgeConn D r u` for some `u ≠ r`, proved via `maxTightSet`,
  sink contraction `ContractHom`, Menger's theorem, path splitting at the last arrow entering `U`,
  and path splicing.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`):
* Section 2 (`Notation`, lines 184–187): `isFlame_iff_localGammoid_eq_freeOn`.
* Section 3 (, lines 191–291, and , lines 221–290): `key_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Flame-Gammoid Equivalence -/

section FlameGammoidEquiv

/-- A digraph `F` rooted at `r` is an `r`-flame if and only if for every vertex `v ≠ r`, the local
edge-gammoid `localGammoid F r v` is the free matroid on `inArcs F v`. -/
theorem isFlame_iff_localGammoid_eq_freeOn
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (F : Finset (Σ u v, Q u v)) (r : V) :
    IsFlame r F ↔
      ∀ v : V, v ≠ r → localGammoid F r v = Matroid.freeOn (inArcs F v : Set (Σ u w, Q u w)) := by
  rw [isFlame_iff]
  refine forall₂_congr fun v hv ↦ ?_
  rw [Matroid.eq_freeOn_iff, and_iff_right (localGammoid_ground F r v),
    localGammoid_indep_coe_iff F hv (inArcs F v), and_iff_right Subset.rfl,
    sdiff_union_self_eq_union, union_eq_left.mpr (inArcs_subset F v), ← inDegree_def, eq_comm]

end FlameGammoidEquiv

/-! ### 2. Contraction Walk-Lifting and Path-Splicing Helpers -/

section ContractionHelpers

private def liftContractArrow {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)}
    (a : Σ x y : Option {v : V // v ∉ U}, ContractHom (Q := restrictHom H') U x y) :
    Σ x y : V, Q x y :=
  match a with
  | ⟨_, _, .inner (x := x) (y := y) e⟩ => ⟨x.1, y.1, e.1⟩
  | ⟨_, _, .enter (x := x) (w := w) _ e⟩ => ⟨x.1, w, e.1⟩

private lemma liftContractArrow_mem {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)}
    (a : Σ x y : Option {v : V // v ∉ U}, ContractHom (Q := restrictHom H') U x y) :
    liftContractArrow a ∈ H' := by
  rcases a with ⟨x, y, e⟩
  cases e with
  | inner e => exact e.2
  | enter _ e => exact e.2

private lemma liftContractArrow_fst_notMem {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)}
    (a : Σ x y : Option {v : V // v ∉ U}, ContractHom (Q := restrictHom H') U x y) :
    (liftContractArrow a).1 ∉ U := by
  rcases a with ⟨x, y, e⟩
  cases e with
  | @inner x _ _ => exact x.2
  | @enter x _ _ _ => exact x.2

private lemma liftContractArrow_injective {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)} :
    Function.Injective (liftContractArrow (U := U) (H' := H')) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  cases e₁ with
  | @inner x₁ y₁ e₁ =>
    cases e₂ with
    | @inner x₂ y₂ e₂ =>
      rcases x₁ with ⟨u₁, hu₁⟩
      rcases x₂ with ⟨u₂, hu₂⟩
      rcases y₁ with ⟨v₁, hv₁⟩
      rcases y₂ with ⟨v₂, hv₂⟩
      rcases e₁ with ⟨a₁, ha₁⟩
      rcases e₂ with ⟨a₂, ha₂⟩
      change (⟨u₁, v₁, a₁⟩ : Σ x y, Q x y) = ⟨u₂, v₂, a₂⟩ at h
      obtain rfl : u₁ = u₂ := congrArg (fun p ↦ p.1) h
      obtain rfl : v₁ = v₂ := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := by
        simp only [Sigma.mk.inj_iff] at h
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h.2)).2
      subst ha
      rfl
    | @enter x₂ w₂ hw₂ e₂ =>
      have htar : y₁.1 = w₂ := congrArg (fun p : Σ x y, Q x y ↦ p.2.1) h
      exact absurd htar (fun hyw ↦ y₁.2 (hyw ▸ hw₂))
  | @enter x₁ w₁ hw₁ e₁ =>
    cases e₂ with
    | @inner x₂ y₂ e₂ =>
      have htar : w₁ = y₂.1 := congrArg (fun p : Σ x y, Q x y ↦ p.2.1) h
      exact absurd htar (fun hwy ↦ y₂.2 (hwy ▸ hw₁))
    | @enter x₂ w₂ hw₂ e₂ =>
      rcases x₁ with ⟨u₁, hu₁⟩
      rcases x₂ with ⟨u₂, hu₂⟩
      rcases e₁ with ⟨a₁, ha₁⟩
      rcases e₂ with ⟨a₂, ha₂⟩
      change (⟨u₁, w₁, a₁⟩ : Σ x y, Q x y) = ⟨u₂, w₂, a₂⟩ at h
      obtain rfl : u₁ = u₂ := congrArg (fun p ↦ p.1) h
      obtain rfl : w₁ = w₂ := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := by
        simp only [Sigma.mk.inj_iff] at h
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h.2)).2
      subst ha
      rfl

private lemma contractHom_some_some_eq {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)} {x₀ y₀ : {v : V // v ∉ U}}
    (e : ContractHom (Q := restrictHom H') U (some x₀) (some y₀)) :
    ∃ a : restrictHom H' x₀.1 y₀.1,
      liftContractArrow ⟨some x₀, some y₀, e⟩ = ⟨x₀.1, y₀.1, a.1⟩ := by
  have h : ∀ {a b : Option {v : V // v ∉ U}} (f : ContractHom (Q := restrictHom H') U a b),
      a = some x₀ → b = some y₀ →
      ∃ g : restrictHom H' x₀.1 y₀.1,
        liftContractArrow ⟨a, b, f⟩ = ⟨x₀.1, y₀.1, g.1⟩ := by
    intro a b f ha hb
    cases f with
    | @inner x y g =>
      cases ha; cases hb
      exact ⟨g, rfl⟩
    | @enter x w hw g => cases hb
  exact h e rfl rfl

private lemma contractHom_some_none_eq {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)} {x₀ : {v : V // v ∉ U}}
    (e : ContractHom (Q := restrictHom H') U (some x₀) none) :
    ∃ (w : V) (_ : w ∈ U) (a : restrictHom H' x₀.1 w),
      liftContractArrow ⟨some x₀, none, e⟩ = ⟨x₀.1, w, a.1⟩ := by
  have h : ∀ {a b : Option {v : V // v ∉ U}} (f : ContractHom (Q := restrictHom H') U a b),
      a = some x₀ → b = none →
      ∃ (w : V) (_ : w ∈ U) (g : restrictHom H' x₀.1 w),
        liftContractArrow ⟨a, b, f⟩ = ⟨x₀.1, w, g.1⟩ := by
    intro a b f ha hb
    cases f with
    | @inner x y g => cases hb
    | @enter x w hw g =>
      cases ha
      exact ⟨w, hw, g, rfl⟩
  exact h e rfl rfl

private lemma exists_liftWalk {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)}
    {E' : Finset (Σ x y : Option {v : V // v ∉ U}, ContractHom (Q := restrictHom H') U x y)}
    {s₀ : {v : V // v ∉ U}} {t : Option {v : V // v ∉ U}}
    (p : ArrowWalk (restrictHom E') (some s₀) t) :
    match t with
    | some y₀ =>
      ∃ q : ArrowWalk (restrictHom H') s₀.1 y₀.1,
        (∀ v ∈ q.vertices, ∃ hv : v ∉ U, some ⟨v, hv⟩ ∈ p.vertices) ∧
        (p.IsPath → q.IsPath) ∧
        q.arrows.map (arrowIncl H') =
          p.arrows.map (fun a ↦ liftContractArrow ⟨a.1, a.2.1, a.2.2.1⟩)
    | none =>
      ∃ (w : V) (_ : w ∈ U) (q : ArrowWalk (restrictHom H') s₀.1 w),
        (p.IsPath → q.IsPath) ∧
        (∀ a ∈ q.arrows, a.1 ∉ U) ∧
        (∀ v ∈ q.vertices.dropLast, v ∉ U) ∧
        q.arrows.map (arrowIncl H') =
          p.arrows.map (fun a ↦ liftContractArrow ⟨a.1, a.2.1, a.2.2.1⟩) := by
  induction p with
  | nil =>
    refine ⟨ArrowWalk.nil s₀.1, fun v hv ↦ ?_, fun _ ↦ ArrowWalk.isPath_nil _, ?_⟩
    · simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv
      subst hv
      exact ⟨s₀.2, by simp⟩
    · change (ArrowWalk.nil s₀.1).arrows.map (arrowIncl H') =
        (ArrowWalk.nil (some s₀ : Option {v : V // v ∉ U})).arrows.map _
      simp
  | @cons t₁ t₂ p₁ e ih =>
    cases t₁ with
    | none => exact False.elim ((isEmpty_contractHom_none U t₂).false e.1)
    | some x₀ =>
      obtain ⟨q₁, ihv, ihp, iha⟩ := ih
      cases t₂ with
      | some y₀ =>
        obtain ⟨a, ha⟩ := contractHom_some_some_eq e.1
        refine ⟨q₁.cons a, fun v hv ↦ ?_, fun hp ↦ ?_, ?_⟩
        · simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hv ⊢
          rcases hv with hv | rfl
          · obtain ⟨hvU, hmem⟩ := ihv v hv
            exact ⟨hvU, Or.inl hmem⟩
          · exact ⟨y₀.2, Or.inr rfl⟩
        · have hp₁ : q₁.vertices.Nodup := (ArrowWalk.isPath_def q₁).mp (ihp hp.of_cons)
          have hnot : y₀.1 ∉ q₁.vertices := fun hmem ↦ by
            obtain ⟨hyU, hmemp⟩ := ihv y₀.1 hmem
            have hsub : (⟨y₀.1, hyU⟩ : {v : V // v ∉ U}) = y₀ := Subtype.ext rfl
            rw [hsub] at hmemp
            exact hp.target_notMem_vertices_of_cons hmemp
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons]
          exact hp₁.concat hnot
        · change (q₁.cons a).arrows.map (arrowIncl H') =
            (ArrowWalk.cons p₁ e).arrows.map (fun b ↦ liftContractArrow ⟨b.1, b.2.1, b.2.2.1⟩)
          rw [ArrowWalk.arrows_cons, List.map_append, iha, ArrowWalk.arrows_cons, List.map_append]
          simp [ha]
      | none =>
        obtain ⟨w, hw, a, ha⟩ := contractHom_some_none_eq e.1
        have hdrop : (q₁.cons a).vertices.dropLast = q₁.vertices := by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
        have hdropU : ∀ v ∈ q₁.vertices, v ∉ U := fun v hv ↦ (ihv v hv).1
        refine ⟨w, hw, q₁.cons a, fun hp ↦ ?_, fun b hb ↦ ?_, fun v hv ↦ ?_, ?_⟩
        · have hp₁ : q₁.vertices.Nodup := (ArrowWalk.isPath_def q₁).mp (ihp hp.of_cons)
          have hnot : w ∉ q₁.vertices := fun hmem ↦ hdropU _ hmem hw
          rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons]
          exact hp₁.concat hnot
        · rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · rcases b with ⟨u, y, b⟩
            exact hdropU u (ArrowWalk.source_mem_vertices_of_mem_arrows q₁ hb)
          · exact x₀.2
        · rw [hdrop] at hv
          exact hdropU v hv
        · change (q₁.cons a).arrows.map (arrowIncl H') =
            (ArrowWalk.cons p₁ e).arrows.map (fun b ↦ liftContractArrow ⟨b.1, b.2.1, b.2.2.1⟩)
          rw [ArrowWalk.arrows_cons, List.map_append, iha, ArrowWalk.arrows_cons, List.map_append]
          simp [ha]

private lemma splitWalk_at_last_enter
    {V : Type*} {Q : V → V → Type*} {H : Finset (Σ u v, Q u v)} {U : Finset V} {r : V}
    (hrU : r ∉ U) {y : V} (hyU : y ∈ U) (q : ArrowWalk (restrictHom H) r y) :
    ∃ (x₀ y₀ : V) (_hx₀ : x₀ ∉ U) (_hy₀ : y₀ ∈ U) (a₀ : restrictHom H x₀ y₀)
      (q_pre : ArrowWalk (restrictHom H) r x₀) (q_suf : ArrowWalk (restrictHom H) y₀ y),
      q = (q_pre.cons a₀).comp q_suf ∧
      (∀ w ∈ q_suf.vertices, w ∈ U) := by
  induction q with
  | nil => exact absurd hyU hrU
  | @cons x y q₀ a ih =>
    by_cases hxU : x ∈ U
    · obtain ⟨x₀, y₀, hx₀, hy₀, a₀, q_pre, q_suf, rfl, hsuf⟩ := ih hxU
      refine ⟨x₀, y₀, hx₀, hy₀, a₀, q_pre, q_suf.cons a, rfl, fun w hw ↦ ?_⟩
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      exact hw.elim (hsuf w) fun h ↦ h ▸ hyU
    · exact ⟨x, y, hxU, hyU, a, q₀, ArrowWalk.nil y, rfl, fun w hw ↦ by
        simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hw; exact hw ▸ hyU⟩

private lemma liftWalk_lastArrow_eq {V : Type*} {Q : V → V → Type*} {U : Finset V}
    {H' : Finset (Σ u v, Q u v)}
    {E' : Finset (Σ x y : Option {v : V // v ∉ U}, ContractHom (Q := restrictHom H') U x y)}
    {r w : V} (hrw : r ≠ w) (hwU : w ∈ U)
    {r' u' : Option {v : V // v ∉ U}} (hu' : u' = none) (hru' : r' ≠ u')
    {p : ArrowWalk (restrictHom E') r' u'} (hp : p.IsPath)
    {q : ArrowWalk (restrictHom H') r w}
    (hmap : q.arrows.map (arrowIncl H') =
      p.arrows.map (fun a ↦ liftContractArrow ⟨a.1, a.2.1, a.2.2.1⟩)) :
    arrowIncl H' (lastArrow hrw q) =
      liftContractArrow ⟨(lastArrow hru' p).1, (lastArrow hru' p).2.1,
        (lastArrow hru' p).2.2.1⟩ := by
  have hmem : arrowIncl H' (lastArrow hrw q) ∈
      p.arrows.map (fun a ↦ liftContractArrow ⟨a.1, a.2.1, a.2.2.1⟩) := by
    rw [← hmap]
    exact List.mem_map_of_mem (lastArrow_mem_arrows hrw q)
  rw [List.mem_map] at hmem
  obtain ⟨⟨x, y, b⟩, hb, hbeq⟩ := hmem
  have htar_w : (arrowIncl H' (lastArrow hrw q)).2.1 = w := by simp
  have hyU : y = u' := by
    subst hu'
    have haux : ∀ {a c : Option {v : V // v ∉ U}}
        (g : ContractHom (Q := restrictHom H') U a c),
        (liftContractArrow ⟨a, c, g⟩).2.1 = w → c = none := by
      intro a c g hg
      cases g with
      | @inner _ y₀ _ =>
        dsimp [liftContractArrow] at hg
        exact absurd hg (fun hyw ↦ y₀.2 (hyw ▸ hwU))
      | enter => rfl
    dsimp only at hbeq
    exact haux b.1 (by rw [hbeq, htar_w])
  have hblast := (mem_arrows_target_eq_iff_eq_lastArrow hru' hp hb).mp hyU
  rw [← hbeq, hblast]

end ContractionHelpers

/-! ### 3. Coloop Augmentation Lemma -/

section KeyLemma

/-- If `λ_H(r, u) < λ_D(r, u)` for some `u ≠ r`, then there exists an arrow `e ∈ D \ H` with head
`v := e.2.1 ≠ r` such that `e` is a coloop of `localGammoid (insert e H) r v` and inserting `e`
preserves independence for every independent set `I` of `localGammoid H r v`. -/
theorem key_lemma
    {V : Type*} {Q : V → V → Type*} [Finite V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {H D : Finset (Σ u v, Q u v)} {r u : V} (hu : u ≠ r)
    (hlt : localEdgeConn H r u < localEdgeConn D r u) :
    ∃ e ∈ D \ H,
      e.2.1 ≠ r ∧
      (localGammoid (insert e H) r e.2.1).IsColoop e ∧
      ∀ I : Finset (Σ x y, Q x y),
        (localGammoid H r e.2.1).Indep (I : Set (Σ x y, Q x y)) →
        (localGammoid (insert e H) r e.2.1).Indep
          ((insert e I : Finset (Σ x y, Q x y)) : Set (Σ x y, Q x y)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let U : Finset V := maxTightSet H r u
  have hU : IsTightSet H r u U := isTightSet_maxTightSet H hu
  have huU : u ∈ U := hU.mem
  have hrU : r ∉ U := hU.root_notMem
  have hcutU : cutInDegree H U = localEdgeConn H r u := hU.cutInDegree_eq
  have hcut_lt : cutInDegree H U < cutInDegree D U :=
    hcutU.trans_lt (hlt.trans_le (localEdgeConn_le_cutInDegree D huU hrU))
  obtain ⟨e, he_sdiff, he_cut⟩ := exists_mem_sdiff_and_mem_inter_of_cutInDegree_lt hcut_lt
  obtain ⟨-, heH⟩ := mem_sdiff.mp he_sdiff
  obtain ⟨-, he1U, he2U⟩ := mem_cutInArcs.mp he_cut
  let v : V := e.2.1
  have hv : v ≠ r := fun h ↦ hrU (h ▸ he2U)
  let H' : Finset (Σ x y, Q x y) := insert e H
  have hcutH'U : cutInDegree H' U = localEdgeConn H r u + 1 := by
    rw [cutInDegree_insert heH U, ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨he1U, he2U⟩).elim),
      hcutU]
  have hcut_ge : ∀ X : Finset V, U ⊆ X → r ∉ X → localEdgeConn H r u + 1 ≤ cutInDegree H' X := by
    intro X hUX hrX
    by_cases hXU : X = U
    · subst hXU; exact hcutH'U.ge
    · have hnot : ¬ IsTightSet H r u X := fun hX ↦
        hXU (Subset.antisymm (subset_maxTightSet_of_isTightSet hX) hUX)
      have hle : localEdgeConn H r u ≤ cutInDegree H X :=
        localEdgeConn_le_cutInDegree H (hUX huU) hrX
      have hltX : localEdgeConn H r u < cutInDegree H X :=
        lt_of_le_of_ne hle fun h ↦ hnot ⟨hUX huU, hrX, h.symm⟩
      exact hltX.trans_le (cutInDegree_mono (subset_insert e H) X)
  let V' := Option {x : V // x ∉ U}
  let _ : ∀ x y, Fintype (restrictHom H' x y) := fun x y ↦
    @Fintype.ofFinite _ (finite_restrictHom H' x y)
  let Q' : V' → V' → Type _ := ContractHom (Q := restrictHom H') U
  let E' : Finset (Σ x y : V', Q' x y) := Finset.univ
  let r' : V' := some ⟨r, hrU⟩
  let u' : V' := none
  have hu'r' : u' ≠ r' := by simp [u', r']
  let liftArc : (Σ x y : V', restrictHom E' x y) → Σ x y : V, Q x y :=
    fun a ↦ liftContractArrow ⟨a.1, a.2.1, a.2.2.1⟩
  have hliftArc_inj : Function.Injective liftArc := fun a₁ a₂ h ↦ by
    rcases a₁ with ⟨x₁, y₁, b₁, hb₁⟩
    rcases a₂ with ⟨x₂, y₂, b₂, hb₂⟩
    have h' := liftContractArrow_injective h
    cases h'
    rfl
  have hcut_eq : ∀ W' : Finset V',
      u' ∈ W' → cutInDegree E' W' = cutInDegree H' (expandContractCut W') := by
    intro W' hu'W'
    rw [cutInDegree_def, cutInDegree_def]
    refine Finset.card_bij (fun a _ ↦ liftContractArrow a) (fun a ha ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ liftContractArrow_injective h) (fun b hb ↦ ?_)
    · obtain ⟨-, ha1, ha2⟩ := mem_cutInArcs.mp ha
      refine mem_cutInArcs.mpr ⟨liftContractArrow_mem a, ?_, ?_⟩
      · rcases a with ⟨x, y, f⟩
        cases f with
        | @inner x y f =>
          simp only [liftContractArrow]
          intro hmem
          rcases mem_expandContractCut.mp hmem with hU' | ⟨_, hW'⟩
          · exact x.2 hU'
          · exact ha1 (by convert hW')
        | @enter x w hw f =>
          simp only [liftContractArrow]
          intro hmem
          rcases mem_expandContractCut.mp hmem with hU' | ⟨_, hW'⟩
          · exact x.2 hU'
          · exact ha1 (by convert hW')
      · rcases a with ⟨x, y, f⟩
        cases f with
        | @inner x y f =>
          simp only [liftContractArrow]
          exact mem_expandContractCut.mpr (Or.inr ⟨y.2, ha2⟩)
        | @enter x w hw f =>
          simp only [liftContractArrow]
          exact subset_expandContractCut W' hw
    · obtain ⟨hbH', hb1, hb2⟩ := mem_cutInArcs.mp hb
      have hb1U : b.1 ∉ U := fun h ↦ hb1 (subset_expandContractCut W' h)
      have hb1W : some ⟨b.1, hb1U⟩ ∉ W' := fun h ↦
        hb1 (mem_expandContractCut.mpr (Or.inr ⟨hb1U, h⟩))
      rcases mem_expandContractCut.mp hb2 with hb2U | ⟨hb2U, hb2W⟩
      · refine ⟨⟨some ⟨b.1, hb1U⟩, none, ContractHom.enter hb2U ⟨b.2.2, hbH'⟩⟩,
          mem_cutInArcs.mpr ⟨mem_univ _, hb1W, hu'W'⟩, rfl⟩
      · refine ⟨⟨some ⟨b.1, hb1U⟩, some ⟨b.2.1, hb2U⟩, ContractHom.inner ⟨b.2.2, hbH'⟩⟩,
          mem_cutInArcs.mpr ⟨mem_univ _, hb1W, hb2W⟩, rfl⟩
  have hconnE' : localEdgeConn E' r' u' = localEdgeConn H r u + 1 := by
    refine le_antisymm ?_ ?_
    · have hcut0 : cutInDegree E' ({u'} : Finset V') = localEdgeConn H r u + 1 := by
        rw [hcut_eq {u'} (mem_singleton_self u')]
        have hexp : expandContractCut ({u'} : Finset V') = U := by
          ext x
          simp only [mem_expandContractCut, mem_singleton, u', reduceCtorEq, exists_false,
            or_false]
        rw [hexp, hcutH'U]
      exact (localEdgeConn_le_cutInDegree E' (mem_singleton_self u')
        (by simp [mem_singleton, hu'r'.symm])).trans_eq hcut0
    · obtain ⟨W', hW'⟩ := exists_isTightSet E' hu'r'
      rw [← hW'.cutInDegree_eq, hcut_eq W' hW'.mem]
      exact hcut_ge _ (subset_expandContractCut W')
        (notMem_expandContractCut_of_notMem hrU hW'.root_notMem)
  obtain ⟨P₀, hP₀path, hP₀disj⟩ := exists_paths_eq_localEdgeConn E' hu'r'
  let P : Fin (localEdgeConn H r u + 1) → ArrowWalk (restrictHom E') r' u' :=
    fun i ↦ P₀ (Fin.cast hconnE'.symm i)
  have hPpath : ∀ i, (P i).IsPath := fun i ↦ hP₀path _
  have hPdisj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := fun i j hij ↦
    hP₀disj fun h ↦ hij (Fin.cast_injective hconnE'.symm h)
  let arc : Fin (localEdgeConn H r u + 1) → Σ x y : V, Q x y :=
    fun i ↦ liftArc (lastArrow hu'r'.symm (P i))
  have harc_mem : ∀ i, arc i ∈ cutInArcs H' U := fun i ↦ by
    have htar : (lastArrow hu'r'.symm (P i)).2.1 = u' := lastArrow_target hu'r'.symm (P i)
    rcases hla_eq : lastArrow hu'r'.symm (P i) with ⟨x, y, f⟩
    rw [hla_eq] at htar
    dsimp only at htar
    dsimp only [arc, liftArc]
    rw [hla_eq]
    have hcut_of : ∀ {a b : Option {v : V // v ∉ U}}
        (g : ContractHom (Q := restrictHom H') U a b),
        b = none → liftContractArrow ⟨a, b, g⟩ ∈ cutInArcs H' U := by
      intro a b g hb
      cases g with
      | inner => exact absurd hb (by simp)
      | @enter x₀ w hw g => exact mem_cutInArcs.mpr ⟨g.2, x₀.2, hw⟩
    exact hcut_of f.1 htar
  have harc_inj : Function.Injective arc := fun i j heq ↦ by_contra fun hij ↦
    hPdisj hij (lastArrow_mem_arrows hu'r'.symm (P i))
      (hliftArc_inj heq ▸ lastArrow_mem_arrows hu'r'.symm (P j))
  have harc_surj : ∀ f ∈ cutInArcs H' U, ∃ i, arc i = f := fun f hf ↦ by
    have himg : univ.image arc = cutInArcs H' U := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ ↦ harc_mem i) ?_
      rw [card_image_of_injective _ harc_inj, card_fin, ← cutInDegree_def, hcutH'U]
    obtain ⟨i, -, hi⟩ := mem_image.mp (himg.symm ▸ hf)
    exact ⟨i, hi⟩
  have hIndep_insert : ∀ I : Finset (Σ x y, Q x y),
      (localGammoid H r v).Indep (I : Set (Σ x y, Q x y)) →
      (localGammoid H' r v).Indep
        ((insert e I : Finset (Σ x y, Q x y)) : Set (Σ x y, Q x y)) := by
    intro I hI
    obtain ⟨Q_walk, hQpath, hQdisj, hQimg⟩ :=
      (localGammoid_indep_coe_iff_exists_paths H hv I).mp hI
    have hIsub : I ⊆ inArcs H v := ((localGammoid_indep_coe_iff H hv I).mp hI).1
    have heI : e ∉ I := fun h ↦ heH (inArcs_subset H v (hIsub h))
    have hlift_some : ∀ j : Fin I.card, ∃ (i_j : Fin (localEdgeConn H r u + 1))
        (Rj : ArrowWalk (restrictHom H') r v),
        Rj.IsPath ∧
        arrowIncl H' (lastArrow hv.symm Rj) = arrowIncl H (lastArrow hv.symm (Q_walk j)) ∧
        arc i_j ∈ (Q_walk j).arrows.map (arrowIncl H) ∧
        ∀ a ∈ Rj.arrows,
          (a.1 ∉ U → arrowIncl H' a ∈ (P i_j).arrows.map liftArc) ∧
          (a.1 ∈ U → arrowIncl H' a ∈ (Q_walk j).arrows.map (arrowIncl H)) := by
      intro j
      obtain ⟨x₀, y₀, hx₀, hy₀, a₀, q_pre, q_suf, hq_eq, hsuf⟩ :=
        splitWalk_at_last_enter hrU he2U (Q_walk j)
      let fj : Σ x y, Q x y := arrowIncl H ⟨x₀, y₀, a₀⟩
      have hfj_cut : fj ∈ cutInArcs H' U :=
        mem_cutInArcs.mpr ⟨subset_insert e H a₀.2, hx₀, hy₀⟩
      obtain ⟨i_j, hi_j⟩ := harc_surj fj hfj_cut
      obtain ⟨w, hwU, p_lift, hp_lift, ha_lift, hdrop_lift, hmap_lift⟩ := exists_liftWalk (P i_j)
      have hrw : r ≠ w := fun h ↦ hrU (h ▸ hwU)
      have hlast_lift : arrowIncl H' (lastArrow hrw p_lift) = arc i_j :=
        liftWalk_lastArrow_eq hrw hwU rfl hu'r'.symm (hPpath i_j) hmap_lift
      have hw_eq : w = y₀ := by
        have ht := congrArg (fun x : Σ a b, Q a b ↦ x.2.1) (hlast_lift.trans hi_j)
        simpa [fj, lastArrow_target hrw p_lift] using ht
      subst hw_eq
      let q_suf' : ArrowWalk (restrictHom H') w v :=
        mapWalkOfSubset (subset_insert e H) q_suf
      let Rj : ArrowWalk (restrictHom H') r v := p_lift.comp q_suf'
      have hqs_path : q_suf.IsPath := by
        have hpq := hQpath j
        rw [hq_eq] at hpq
        exact hpq.of_comp_right
      have hqs'_path : q_suf'.IsPath := isPath_mapWalkOfSubset _ hqs_path
      have hRj_path : Rj.IsPath := by
        rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp]
        refine List.nodup_append.mpr ⟨?_, (ArrowWalk.isPath_def q_suf').mp hqs'_path,
          fun z hz1 z' hz2 hzz' ↦ ?_⟩
        · exact ((ArrowWalk.isPath_def p_lift).mp (hp_lift (hPpath i_j))).sublist
            (List.dropLast_sublist _)
        · subst hzz'
          rw [vertices_mapWalkOfSubset] at hz2
          exact hdrop_lift z hz1 (hsuf z hz2)
      have harc_memQ : arc i_j ∈ (Q_walk j).arrows.map (arrowIncl H) := by
        rw [hi_j, hq_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.map_append,
          List.map_append, List.map_singleton]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hlast_Rj : arrowIncl H' (lastArrow hv.symm Rj) =
          arrowIncl H (lastArrow hv.symm (Q_walk j)) := by
        dsimp [Rj, q_suf']
        cases hqs : q_suf with
        | nil =>
          rw [mapWalkOfSubset_nil]
          change arrowIncl H' (lastArrow hv.symm p_lift) =
            arrowIncl H (lastArrow hv.symm (Q_walk j))
          rw [hlast_lift, hi_j, hq_eq, hqs]
          change fj = arrowIncl H (lastArrow hv.symm (q_pre.cons a₀))
          rw [lastArrow_cons]
        | cons q_suf₀ b =>
          rw [mapWalkOfSubset_cons]
          change arrowIncl H'
              (lastArrow hv.symm ((p_lift.comp (mapWalkOfSubset _ q_suf₀)).cons _)) =
            arrowIncl H (lastArrow hv.symm (Q_walk j))
          rw [lastArrow_cons]
          have hQlast : lastArrow hv.symm (Q_walk j) = ⟨_, v, b⟩ := by
            have hq' : Q_walk j = ((q_pre.cons a₀).comp q_suf₀).cons b := by
              rw [hq_eq, hqs]; rfl
            rw [hq', lastArrow_cons]
          rw [hQlast]
          rfl
      refine ⟨i_j, Rj, hRj_path, hlast_Rj, harc_memQ, fun a ha ↦ ?_⟩
      rw [ArrowWalk.arrows_comp] at ha
      rcases List.mem_append.mp ha with ha1 | ha2
      · refine ⟨fun _ ↦ hmap_lift ▸ List.mem_map_of_mem ha1, fun haU ↦ (ha_lift a ha1 haU).elim⟩
      · rw [arrows_mapWalkOfSubset, List.mem_map] at ha2
        obtain ⟨⟨u', v', c⟩, hb, rfl⟩ := ha2
        have hb_src : u' ∈ U :=
          hsuf u' (ArrowWalk.source_mem_vertices_of_mem_arrows q_suf hb)
        have hb_memQ : (⟨u', v', c⟩ : Σ x y, restrictHom H x y) ∈ (Q_walk j).arrows := by
          rw [hq_eq, ArrowWalk.arrows_comp]
          exact List.mem_append_right _ hb
        refine ⟨fun hnot ↦ (hnot hb_src).elim, fun _ ↦ List.mem_map_of_mem hb_memQ⟩
    choose i_of R_some hR_some using hlift_some
    have he_cutH' : e ∈ cutInArcs H' U := mem_cutInArcs.mpr ⟨mem_insert_self e H, he1U, he2U⟩
    obtain ⟨i_e, hi_e⟩ := harc_surj e he_cutH'
    obtain ⟨w_e, hw_eU, Re₀, hRe_path₀, hRe_src₀, _, hRe_map₀⟩ := exists_liftWalk (P i_e)
    have hrwe : r ≠ w_e := fun h ↦ hrU (h ▸ hw_eU)
    have hlast_e : arrowIncl H' (lastArrow hrwe Re₀) = arc i_e :=
      liftWalk_lastArrow_eq hrwe hw_eU rfl hu'r'.symm (hPpath i_e) hRe_map₀
    have hw_e_eq : w_e = v := by
      have ht := congrArg (fun x : Σ a b, Q a b ↦ x.2.1) (hlast_e.trans hi_e)
      simpa [lastArrow_target hrwe Re₀] using ht
    have hRe_ex : ∃ Re : ArrowWalk (restrictHom H') r v,
        Re.IsPath ∧
        arrowIncl H' (lastArrow hv.symm Re) = e ∧
        (∀ a ∈ Re.arrows, a.1 ∉ U) ∧
        Re.arrows.map (arrowIncl H') = (P i_e).arrows.map liftArc := by
      subst hw_e_eq
      exact ⟨Re₀, hRe_path₀ (hPpath i_e), hlast_e.trans hi_e, hRe_src₀, hRe_map₀⟩
    obtain ⟨Re, hRe_path, hRe_last, hRe_src, hRe_map⟩ := hRe_ex
    let R_opt : Option (Fin I.card) → ArrowWalk (restrictHom H') r v
      | none => Re
      | some j => R_some j
    have hi_ne : ∀ j₁ j₂ : Fin I.card, j₁ ≠ j₂ → i_of j₁ ≠ i_of j₂ := fun j₁ j₂ hj heq ↦ by
      have hm₁ := (hR_some j₁).2.2.1
      have hm₂ := (hR_some j₂).2.2.1
      rw [heq] at hm₁
      rw [List.mem_map] at hm₁ hm₂
      obtain ⟨b₁, hb₁, hb₁eq⟩ := hm₁
      obtain ⟨b₂, hb₂, hb₂eq⟩ := hm₂
      exact hQdisj hj hb₁ ((arrowIncl H).injective (hb₁eq.trans hb₂eq.symm) ▸ hb₂)
    have hi_ne_e : ∀ j : Fin I.card, i_of j ≠ i_e := fun j heq ↦ by
      have hm := (hR_some j).2.2.1
      rw [heq, hi_e, List.mem_map] at hm
      obtain ⟨b, -, hbeq⟩ := hm
      exact heH (hbeq ▸ arrowIncl_mem H b)
    have hR_opt_disj : Pairwise fun o₁ o₂ ↦ (R_opt o₁).arrows.Disjoint (R_opt o₂).arrows := by
      intro o₁ o₂ ho a ha₁ ha₂
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact ho rfl
        | some j =>
          have haU : a.1 ∉ U := hRe_src a ha₁
          have hm₁ : arrowIncl H' a ∈ (P i_e).arrows.map liftArc :=
            hRe_map ▸ List.mem_map_of_mem ha₁
          have hm₂ : arrowIncl H' a ∈ (P (i_of j)).arrows.map liftArc :=
            ((hR_some j).2.2.2 a ha₂).1 haU
          rw [List.mem_map] at hm₁ hm₂
          obtain ⟨c₁, hc₁, hc₁eq⟩ := hm₁
          obtain ⟨c₂, hc₂, hc₂eq⟩ := hm₂
          exact hPdisj (hi_ne_e j).symm hc₁ (hliftArc_inj (hc₁eq.trans hc₂eq.symm) ▸ hc₂)
      | some j₁ =>
        cases o₂ with
        | none =>
          have haU : a.1 ∉ U := hRe_src a ha₂
          have hm₁ : arrowIncl H' a ∈ (P (i_of j₁)).arrows.map liftArc :=
            ((hR_some j₁).2.2.2 a ha₁).1 haU
          have hm₂ : arrowIncl H' a ∈ (P i_e).arrows.map liftArc :=
            hRe_map ▸ List.mem_map_of_mem ha₂
          rw [List.mem_map] at hm₁ hm₂
          obtain ⟨c₁, hc₁, hc₁eq⟩ := hm₁
          obtain ⟨c₂, hc₂, hc₂eq⟩ := hm₂
          exact hPdisj (hi_ne_e j₁) hc₁ (hliftArc_inj (hc₁eq.trans hc₂eq.symm) ▸ hc₂)
        | some j₂ =>
          have hj : j₁ ≠ j₂ := fun h ↦ ho (congrArg some h)
          by_cases haU : a.1 ∈ U
          · have hm₁ : arrowIncl H' a ∈ (Q_walk j₁).arrows.map (arrowIncl H) :=
              ((hR_some j₁).2.2.2 a ha₁).2 haU
            have hm₂ : arrowIncl H' a ∈ (Q_walk j₂).arrows.map (arrowIncl H) :=
              ((hR_some j₂).2.2.2 a ha₂).2 haU
            rw [List.mem_map] at hm₁ hm₂
            obtain ⟨c₁, hc₁, hc₁eq⟩ := hm₁
            obtain ⟨c₂, hc₂, hc₂eq⟩ := hm₂
            exact hQdisj hj hc₁ ((arrowIncl H).injective (hc₁eq.trans hc₂eq.symm) ▸ hc₂)
          · have hm₁ : arrowIncl H' a ∈ (P (i_of j₁)).arrows.map liftArc :=
              ((hR_some j₁).2.2.2 a ha₁).1 haU
            have hm₂ : arrowIncl H' a ∈ (P (i_of j₂)).arrows.map liftArc :=
              ((hR_some j₂).2.2.2 a ha₂).1 haU
            rw [List.mem_map] at hm₁ hm₂
            obtain ⟨c₁, hc₁, hc₁eq⟩ := hm₁
            obtain ⟨c₂, hc₂, hc₂eq⟩ := hm₂
            exact hPdisj (hi_ne j₁ j₂ hj) hc₁ (hliftArc_inj (hc₁eq.trans hc₂eq.symm) ▸ hc₂)
    let σ : Fin (insert e I).card ≃ Option (Fin I.card) :=
      (Fin.castOrderIso (card_insert_of_notMem heI)).toEquiv.trans (finSuccEquiv I.card)
    refine (localGammoid_indep_coe_iff_exists_paths H' hv (insert e I)).mpr
      ⟨fun m ↦ R_opt (σ m), fun m ↦ ?_, fun m₁ m₂ hm ↦ hR_opt_disj (σ.injective.ne hm), ?_⟩
    · dsimp only
      cases hσ : σ m with
      | none => exact hRe_path
      | some j => exact (hR_some j).1
    · ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨m, rfl⟩
        cases hσ : σ m with
        | none => left; simpa [R_opt, hσ] using hRe_last
        | some j =>
          right
          have hmem : arrowIncl H (lastArrow hv.symm (Q_walk j)) ∈ I :=
            hQimg ▸ mem_image.mpr ⟨j, mem_univ j, rfl⟩
          simpa [R_opt, hσ, (hR_some j).2.1] using hmem
      · rintro (rfl | hx)
        · refine ⟨σ.symm none, ?_⟩
          simp [R_opt, hRe_last]
        · obtain ⟨j, -, hj⟩ := mem_image.mp (hQimg.symm ▸ hx)
          refine ⟨σ.symm (some j), ?_⟩
          simp [R_opt, (hR_some j).2.1, hj]
  refine ⟨e, he_sdiff, hv, ?_, hIndep_insert⟩
  rw [Matroid.isColoop_iff_forall_mem_isBase]
  intro B hB
  by_contra heB
  have hBfin : B.Finite := (localGammoid H' r v).set_finite B hB.subset_ground
  let Bf : Finset (Σ x y, Q x y) := hBfin.toFinset
  have hBf_coe : (Bf : Set (Σ x y, Q x y)) = B := hBfin.coe_toFinset
  have heBf : e ∉ Bf := fun h ↦ heB (hBf_coe ▸ mem_coe.mpr h)
  have hBf_indH' : (localGammoid H' r v).Indep (Bf : Set (Σ x y, Q x y)) := hBf_coe ▸ hB.indep
  obtain ⟨hBf_sub', hBf_conn'⟩ := (localGammoid_indep_coe_iff H' hv Bf).mp hBf_indH'
  have hBf_sub : Bf ⊆ inArcs H v := fun a ha ↦ by
    have ha' := hBf_sub' ha
    rw [inArcs_insert, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at ha'
    exact (mem_insert.mp ha').elim (fun h ↦ (heBf (h ▸ ha)).elim) id
  have hsdiff_eq : H' \ inArcs H' v = H \ inArcs H v := by
    ext a
    simp only [H', mem_sdiff, mem_insert, mem_inArcs, not_and]
    constructor
    · rintro ⟨rfl | haH, hnot⟩
      · exact (hnot (Or.inl rfl) rfl).elim
      · exact ⟨haH, fun _ ↦ hnot (Or.inr haH)⟩
    · rintro ⟨haH, hnot⟩
      exact ⟨Or.inr haH, fun ha' hhead ↦ ha'.elim (fun h ↦ heH (h ▸ haH)) (fun h ↦ hnot h hhead)⟩
  have hBf_indH : (localGammoid H r v).Indep (Bf : Set (Σ x y, Q x y)) :=
    (localGammoid_indep_coe_iff H hv Bf).mpr ⟨hBf_sub, hsdiff_eq ▸ hBf_conn'⟩
  have hins_ind : (localGammoid H' r v).Indep (insert e B) := by
    simpa [← hBf_coe, coe_insert] using hIndep_insert Bf hBf_indH
  exact heB (hB.mem_of_insert_indep hins_ind)

end KeyLemma

end Papers.arxiv_2008_09107
