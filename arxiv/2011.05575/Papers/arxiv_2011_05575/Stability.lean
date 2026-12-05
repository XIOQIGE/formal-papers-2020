module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
public import Papers.arxiv_2011_05575.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Stability Relation Congruence, Recoloring Lift, and Unique-Maximal-Tree Stability

This module proves **Theorem 2** (, `main.tex:249-257`) of Avraham N. Trahtman,
*Some new Features and Algorithms for the Study of DFA* (`arXiv:2011.05575`), citing
Culik–Karhumäki–Kari (2002) and Trahtman (2008), together with the cyclic-partition lower bound
and the unique-maximal-tree stability theorem needed for the road coloring theorem.

## Main results

- `Papers.arxiv_2011_05575.isCongruence_stabilityClosure`: the reflexive-transitive closure `ρ`
  of the stability relation is a congruence on the automaton.
- `Papers.arxiv_2011_05575.exists_cyclicPartition` and
  `Papers.arxiv_2011_05575.cycleGcd_le_graphImage_ncard`: cyclic `Fin g` partition of a strongly
  connected graph with cycle gcd `g > 0`, giving `g ≤ |Γ s|` for every word `s`.
- `Papers.arxiv_2011_05575.quotientMultidigraph_cycleGcd_eq_of_stability`: quotienting by the
  stability congruence preserves the exact cycle-length gcd.
- `Papers.arxiv_2011_05575.liftRecoloring_isKSynchronizing`: lifting a
  $k$-synchronizing coloring of `Γ / ρ` to a $k$-synchronizing recoloring of `Γ`.
- `Papers.arxiv_2011_05575.theorem_2_stability_congruence`: **Theorem 2** (`main.tex:249-257`).
- `Papers.arxiv_2011_05575.exists_stablePair_of_unique_max_root`: a strongly connected finite
  automaton whose single-letter functional graph has a unique maximal-height cyclic root possesses
  a nontrivial stable pair.
-/

public section

namespace Papers.arxiv_2011_05575

universe u v w

/-! ### Stability relation is a congruence -/

section StabilityCongruence

variable {V : Type u} {E : Type v} {α : Type w}

theorem stablePair_refl (A : Cslib.FLTS V α) (p : V) : StablePair A p p :=
  (stablePair_iff A p p).mpr fun _ => ⟨[], rfl⟩

theorem stablePair_symm {A : Cslib.FLTS V α} {p q : V} (h : StablePair A p q) :
    StablePair A q p :=
  (stablePair_iff A q p).mpr fun u => by
    obtain ⟨v, hv⟩ := (stablePair_iff A p q).mp h u
    exact ⟨v, hv.symm⟩

theorem stablePair_trans {A : Cslib.FLTS V α} {p q r : V}
    (hpq : StablePair A p q) (hqr : StablePair A q r) : StablePair A p r :=
  (stablePair_iff A p r).mpr fun u => by
    obtain ⟨v₁, hv₁⟩ := (stablePair_iff A p q).mp hpq u
    obtain ⟨v₂, hv₂⟩ := (stablePair_iff A q r).mp hqr (u ++ v₁)
    refine ⟨v₁ ++ v₂, ?_⟩
    rw [← List.append_assoc, Cslib.FLTS.mtr_append_eq, hv₁, ← Cslib.FLTS.mtr_append_eq, hv₂]

theorem stablePair_tr {A : Cslib.FLTS V α} {p q : V} (a : α) (h : StablePair A p q) :
    StablePair A (A.tr p a) (A.tr q a) :=
  (stablePair_iff A (A.tr p a) (A.tr q a)).mpr fun u => by
    obtain ⟨v, hv⟩ := (stablePair_iff A p q).mp h (a :: u)
    exact ⟨v, hv⟩

/-- The reflexive-transitive closure `ρ` of the stability relation coincides with `StablePair`. -/
theorem stabilityClosure_iff_stablePair (A : Cslib.FLTS V α) (p q : V) :
    stabilityClosure A p q ↔ StablePair A p q := by
  rw [stabilityClosure_iff]
  constructor
  · intro h
    induction h with
    | refl => exact stablePair_refl A p
    | tail _ hstep ih => exact stablePair_trans ih hstep
  · intro h
    exact Relation.ReflTransGen.single h

/-- The reflexive-transitive closure `ρ` of the stability relation is a congruence relation on `A`
(`main.tex:254`). -/
theorem isCongruence_stabilityClosure (A : Cslib.FLTS V α) :
    IsCongruence A (stabilityClosure A) := by
  rw [isCongruence_iff]
  refine ⟨⟨fun p => (stabilityClosure_iff A p p).mpr Relation.ReflTransGen.refl, fun h => ?_,
    fun h₁ h₂ => (stabilityClosure_iff A _ _).mpr
      (((stabilityClosure_iff A _ _).mp h₁).trans ((stabilityClosure_iff A _ _).mp h₂))⟩, ?_⟩
  · exact (stabilityClosure_iff_stablePair A _ _).mpr
      (stablePair_symm ((stabilityClosure_iff_stablePair A _ _).mp h))
  · intro p q a hpq
    exact (stabilityClosure_iff_stablePair A _ _).mpr
      (stablePair_tr a ((stabilityClosure_iff_stablePair A _ _).mp hpq))

end StabilityCongruence

/-! ### Quotient multigraph properties and cyclic partition -/

section QuotientGraph

variable {V : Type u} {E : Type v} {α : Type w}

/-- Every walk in `G` projects to a walk of identical length in `quotientMultidigraph c.toFLTS hr`.
-/
noncomputable def projectWalk {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r) :
    {x y : V} → G.Walk x y →
      (quotientMultidigraph c.toFLTS hr).Walk (Quotient.mk hr.toSetoid x)
        (Quotient.mk hr.toSetoid y)
  | _, _, .nil x => .nil (Quotient.mk hr.toSetoid x)
  | x, _, .cons e hsrc htgt p =>
    .cons (Quotient.mk hr.toSetoid x, c.color e)
      (quotientMultidigraph_src c.toFLTS hr _)
      (by
        rw [quotientMultidigraph_tgt, quotientFLTS_tr_mk, c.toFLTS_tr_eq_tgt hsrc rfl, htgt])
      (projectWalk c hr p)

theorem length_projectWalk {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r) {x y : V} (p : G.Walk x y) :
    (projectWalk c hr p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih =>
    change (projectWalk c hr _).length + 1 = _ + 1
    rw [ih]

/-- Strong connectivity descends to any congruence quotient `Γ / r`. -/
theorem quotientMultidigraph_isStronglyConnected {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r) (hSC : G.IsStronglyConnected) :
    (quotientMultidigraph c.toFLTS hr).IsStronglyConnected := by
  rw [Multidigraph.isStronglyConnected_iff] at hSC ⊢
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun x y => ?_
  obtain ⟨p⟩ := hSC x y
  exact ⟨projectWalk c hr p⟩

/-- Any congruence quotient `Γ / r` has constant outdegree `Nat.card α`. -/
theorem quotientMultidigraph_hasConstantOutdegree (A : Cslib.FLTS V α)
    {r : V → V → Prop} (hr : IsCongruence A r) :
    (quotientMultidigraph A hr).HasConstantOutdegree (Nat.card α) :=
  (quotientColoring A hr).hasConstantOutdegree

/-- Every cycle length of `G` is also a cycle length of `quotientMultidigraph c.toFLTS hr`. -/
theorem quotientMultidigraph_cycleLengths_superset {G : Multidigraph V E}
    (c : G.CompleteColoring α) {r : V → V → Prop} (hr : IsCongruence c.toFLTS r) :
    G.cycleLengths ⊆ (quotientMultidigraph c.toFLTS hr).cycleLengths := by
  intro n hn
  rw [Multidigraph.mem_cycleLengths_iff] at hn ⊢
  obtain ⟨hpos, x, p, hlen⟩ := hn
  exact ⟨hpos, Quotient.mk hr.toSetoid x, projectWalk c hr p,
    (length_projectWalk c hr p).trans hlen⟩

theorem quotientMultidigraph_cycleGcd_dvd {G : Multidigraph V E}
    (c : G.CompleteColoring α) {r : V → V → Prop} (hr : IsCongruence c.toFLTS r) :
    (quotientMultidigraph c.toFLTS hr).cycleGcd ∣ G.cycleGcd := by
  rw [G.dvd_cycleGcd_iff]
  intro n hn
  exact (quotientMultidigraph c.toFLTS hr).cycleGcd_dvd_of_mem_cycleLengths
    (quotientMultidigraph_cycleLengths_superset c hr hn)

theorem quotientMultidigraph_cycleGcd_eq_one {G : Multidigraph V E}
    (c : G.CompleteColoring α) {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (hgcd : G.cycleGcd = 1) :
    (quotientMultidigraph c.toFLTS hr).cycleGcd = 1 := by
  have hdvd := quotientMultidigraph_cycleGcd_dvd c hr
  rw [hgcd] at hdvd
  exact Nat.dvd_one.mp hdvd

private theorem eq_of_add_mod_eq {g a b c : ℕ} (ha : a < g) (hb : b < g)
    (h : (a + c) % g = (b + c) % g) : a = b := by
  have hmod : a ≡ b [MOD g] := Nat.ModEq.add_right_cancel' c h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

/-- Cyclic `Fin g` partition of a strongly connected multidigraph `G` with `g = G.cycleGcd > 0`:
every edge increments the class modulo `g`, and every residue class is inhabited. -/
theorem exists_cyclicPartition {G : Multidigraph V E}
    (hSC : G.IsStronglyConnected) (hg : 0 < G.cycleGcd) :
    ∃ φ : V → Fin G.cycleGcd,
      (∀ e : E, (φ (G.tgt e)).val = ((φ (G.src e)).val + 1) % G.cycleGcd) ∧
      Function.Surjective φ := by
  classical
  rw [Multidigraph.isStronglyConnected_iff] at hSC
  have hne_cyc : G.cycleLengths.Nonempty := by
    by_contra hemp
    have h0 : G.cycleGcd = 0 := by
      have hd : 0 ∣ G.cycleGcd := (G.dvd_cycleGcd_iff 0).mpr fun n hn =>
        absurd ⟨n, hn⟩ hemp
      exact zero_dvd_iff.mp hd
    omega
  obtain ⟨n₀, hn₀⟩ := hne_cyc
  rw [Multidigraph.mem_cycleLengths_iff] at hn₀
  obtain ⟨hn₀_pos, v₀, p₀, hp₀_len⟩ := hn₀
  have hmod_eq : ∀ {x : V} (p₁ p₂ : G.Walk v₀ x),
      p₁.length % G.cycleGcd = p₂.length % G.cycleGcd := by
    intro x p₁ p₂
    obtain ⟨q⟩ := hSC x v₀
    have hdvd_closed : ∀ (w : G.Walk v₀ v₀), G.cycleGcd ∣ w.length := fun w => by
      by_cases h0 : w.length = 0
      · simp [h0]
      · exact G.cycleGcd_dvd_of_mem_cycleLengths
          ((G.mem_cycleLengths_iff _).mpr ⟨Nat.pos_of_ne_zero h0, v₀, w, rfl⟩)
    have h1 : G.cycleGcd ∣ p₁.length + q.length := by
      simpa using hdvd_closed (p₁.append q)
    have h2 : G.cycleGcd ∣ p₂.length + q.length := by
      simpa using hdvd_closed (p₂.append q)
    have hm1 : (p₁.length + q.length) % G.cycleGcd = 0 := Nat.mod_eq_zero_of_dvd h1
    have hm2 : (p₂.length + q.length) % G.cycleGcd = 0 := Nat.mod_eq_zero_of_dvd h2
    have hadd : (p₁.length % G.cycleGcd + q.length) % G.cycleGcd =
        (p₂.length % G.cycleGcd + q.length) % G.cycleGcd := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod, hm1, hm2]
    exact eq_of_add_mod_eq (Nat.mod_lt _ hg) (Nat.mod_lt _ hg) hadd
  let φ : V → Fin G.cycleGcd := fun x =>
    ⟨(Classical.choice (hSC v₀ x)).length % G.cycleGcd, Nat.mod_lt _ hg⟩
  have hwalk_step : ∀ {x y : V} (p : G.Walk x y),
      (φ y).val = ((φ x).val + p.length) % G.cycleGcd := by
    intro x y p
    let px := Classical.choice (hSC v₀ x)
    let py := Classical.choice (hSC v₀ y)
    have h := hmod_eq py (px.append p)
    simp only [Multidigraph.Walk.length_append] at h
    change py.length % G.cycleGcd = (px.length % G.cycleGcd + p.length) % G.cycleGcd
    rw [h, Nat.mod_add_mod]
  refine ⟨φ, fun e => hwalk_step (Multidigraph.Walk.single e), ?_⟩
  have hdeg : ∀ x : V, ∃ e : E, G.src e = x := fun x => by
    obtain ⟨q⟩ := hSC x v₀
    cases q with
    | nil _ =>
      cases p₀ with
      | nil _ => simp at hp₀_len; omega
      | cons e hsrc _ _ => exact ⟨e, hsrc⟩
    | cons e hsrc _ _ => exact ⟨e, hsrc⟩
  choose outE houtE using hdeg
  let stepV : V → V := fun x => G.tgt (outE x)
  have hφ_iter : ∀ k : ℕ, (φ (stepV^[k] v₀)).val = ((φ v₀).val + k) % G.cycleGcd := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (φ v₀).isLt).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hs := hwalk_step (Multidigraph.Walk.single (outE (stepV^[k] v₀)))
      rw [Multidigraph.Walk.length_single, houtE (stepV^[k] v₀)] at hs
      change (φ (G.tgt (outE (stepV^[k] v₀)))).val = _
      rw [hs, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hφ_v₀ : (φ v₀).val = 0 := by
    have h := hmod_eq (Classical.choice (hSC v₀ v₀)) (.nil v₀)
    simpa [φ] using h
  intro r
  refine ⟨stepV^[r.val] v₀, Fin.ext ?_⟩
  rw [hφ_iter r.val, hφ_v₀, Nat.zero_add, Nat.mod_eq_of_lt r.isLt]

/-- Along any word `s`, a cyclic partition `φ` shifts every vertex by `s.length` modulo `g`. -/
theorem cyclicPartition_mtr {G : Multidigraph V E} (c : G.CompleteColoring α)
    {g : ℕ} (φ : V → Fin g)
    (hstep : ∀ e : E, (φ (G.tgt e)).val = ((φ (G.src e)).val + 1) % g)
    (x : V) (s : List α) :
    (φ (c.toFLTS.mtr x s)).val = ((φ x).val + s.length) % g := by
  induction s generalizing x with
  | nil =>
    simp only [Cslib.FLTS.mtr_nil_eq, List.length_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (φ x).isLt).symm
  | cons a s ih =>
    change (φ (c.toFLTS.mtr (c.toFLTS.tr x a) s)).val = ((φ x).val + (s.length + 1)) % g
    rw [ih (c.toFLTS.tr x a), Multidigraph.CompleteColoring.toFLTS_tr]
    have he := hstep (c.edgeOf x a)
    rw [c.src_edgeOf x a] at he
    rw [he, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc]

/-- **Lower bound on image size (`main.tex:241-247`, `main.tex:284-286`):**
In any complete coloring of a finite strongly connected multidigraph `G` with cycle gcd `g > 0`,
every word maps the state set onto at least `g` distinct states. -/
theorem cycleGcd_le_graphImage_ncard [Finite V] {G : Multidigraph V E}
    (hSC : G.IsStronglyConnected) (hg : 0 < G.cycleGcd)
    (c : G.CompleteColoring α) (s : List α) :
    G.cycleGcd ≤ (graphImage c.toFLTS s).ncard := by
  classical
  obtain ⟨φ, hstep, hsurj⟩ := exists_cyclicPartition hSC hg
  have himg_univ : φ '' graphImage c.toFLTS s = Set.univ := by
    refine Set.eq_univ_of_forall fun r => ?_
    let targetVal : ℕ := (r.val + G.cycleGcd - s.length % G.cycleGcd) % G.cycleGcd
    have htlt : targetVal < G.cycleGcd := Nat.mod_lt _ hg
    obtain ⟨x, hx⟩ := hsurj ⟨targetVal, htlt⟩
    refine ⟨c.toFLTS.mtr x s, (mem_graphImage_iff c.toFLTS s _).mpr ⟨x, rfl⟩, Fin.ext ?_⟩
    rw [cyclicPartition_mtr c φ hstep x s, hx]
    have hlt_r := r.isLt
    have hlt_s := Nat.mod_lt s.length hg
    have h1 : (targetVal + s.length) % G.cycleGcd =
        ((r.val + G.cycleGcd - s.length % G.cycleGcd) + s.length % G.cycleGcd) % G.cycleGcd := by
      dsimp only [targetVal]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hlt_r]
  have hfin : (graphImage c.toFLTS s).Finite := Set.toFinite _
  have hcard_le : (Set.univ : Set (Fin G.cycleGcd)).ncard ≤ (graphImage c.toFLTS s).ncard := by
    rw [← himg_univ]
    exact Set.ncard_image_le hfin
  simpa [Set.ncard_univ, Nat.card_fin] using hcard_le

/-- Stability-equivalent states always belong to the same cyclic residue class modulo `G.cycleGcd`.
-/
theorem cyclicPartition_eq_of_stablePair {G : Multidigraph V E} (c : G.CompleteColoring α)
    {g : ℕ} (φ : V → Fin g)
    (hstep : ∀ e : E, (φ (G.tgt e)).val = ((φ (G.src e)).val + 1) % g)
    {p q : V} (hpq : StablePair c.toFLTS p q) : φ p = φ q := by
  obtain ⟨v, hv⟩ := (stablePair_iff c.toFLTS p q).mp hpq []
  simp only [List.nil_append] at hv
  have h1 := cyclicPartition_mtr c φ hstep p v
  have h2 := cyclicPartition_mtr c φ hstep q v
  rw [hv] at h1
  exact Fin.ext (eq_of_add_mod_eq (φ p).isLt (φ q).isLt (h1.symm.trans h2))

/-- Quotienting a strongly connected colored multidigraph by its stability congruence preserves the
exact cycle-length gcd (`G.cycleGcd`). -/
theorem quotientMultidigraph_cycleGcd_eq_of_stability {G : Multidigraph V E}
    (hSC : G.IsStronglyConnected) (c : G.CompleteColoring α) :
    (quotientMultidigraph c.toFLTS (isCongruence_stabilityClosure c.toFLTS)).cycleGcd =
      G.cycleGcd := by
  set hr := isCongruence_stabilityClosure c.toFLTS
  by_cases hg0 : G.cycleGcd = 0
  · have hSC' := (Multidigraph.isStronglyConnected_iff G).mp hSC
    have hemp_E : IsEmpty E := ⟨fun e => by
      obtain ⟨q⟩ := hSC' (G.tgt e) (G.src e)
      have hmem : (Multidigraph.Walk.cons e rfl rfl q).length ∈ G.cycleLengths :=
        (G.mem_cycleLengths_iff _).mpr ⟨by simp, G.src e, .cons e rfl rfl q, rfl⟩
      have hd := G.cycleGcd_dvd_of_mem_cycleLengths hmem
      rw [hg0, zero_dvd_iff] at hd
      simp at hd⟩
    have hemp_α : ∀ (x : QuotientState hr) (a : α), False := fun x a => by
      refine Quotient.inductionOn x fun v => ?_
      obtain ⟨e, -, -⟩ := c.complete v a
      exact hemp_E.false e
    have hemp_cyc : (quotientMultidigraph c.toFLTS hr).cycleLengths = ∅ := by
      ext n
      rw [Multidigraph.mem_cycleLengths_iff]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hpos, x, p, hlen⟩
      cases p with
      | nil _ => simp at hlen; omega
      | cons e _ _ _ => exact hemp_α e.1 e.2
    have hq0 : (quotientMultidigraph c.toFLTS hr).cycleGcd = 0 := by
      have hd : 0 ∣ (quotientMultidigraph c.toFLTS hr).cycleGcd :=
        ((quotientMultidigraph c.toFLTS hr).dvd_cycleGcd_iff 0).mpr fun n hn => by
          rw [hemp_cyc] at hn; exact hn.elim
      exact zero_dvd_iff.mp hd
    exact hq0.trans hg0.symm
  · have hg : 0 < G.cycleGcd := Nat.pos_of_ne_zero hg0
    obtain ⟨φ, hstep, -⟩ := exists_cyclicPartition hSC hg
    let φQ : QuotientState hr → Fin G.cycleGcd :=
      Quotient.lift φ fun p q h => by
        have h' : stabilityClosure c.toFLTS p q := (hr.mk_eq_mk_iff).mp (Quotient.sound h)
        exact cyclicPartition_eq_of_stablePair c φ hstep
          ((stabilityClosure_iff_stablePair c.toFLTS p q).mp h')
    have hstepQ : ∀ e : QuotientState hr × α,
        (φQ ((quotientMultidigraph c.toFLTS hr).tgt e)).val =
          ((φQ ((quotientMultidigraph c.toFLTS hr).src e)).val + 1) % G.cycleGcd := by
      rintro ⟨q, a⟩
      refine Quotient.inductionOn q fun x => ?_
      rw [quotientMultidigraph_tgt, quotientMultidigraph_src, quotientFLTS_tr_mk]
      change (φ (c.toFLTS.tr x a)).val = ((φ x).val + 1) % G.cycleGcd
      rw [Multidigraph.CompleteColoring.toFLTS_tr]
      have he := hstep (c.edgeOf x a)
      rw [c.src_edgeOf x a] at he
      exact he
    have hwalkQ : ∀ {q₁ q₂ : QuotientState hr}
        (p : (quotientMultidigraph c.toFLTS hr).Walk q₁ q₂),
        (φQ q₂).val = ((φQ q₁).val + p.length) % G.cycleGcd := by
      intro q₁ q₂ p
      induction p with
      | nil q =>
        simp only [Multidigraph.Walk.length_nil, Nat.add_zero]
        exact (Nat.mod_eq_of_lt (φQ q).isLt).symm
      | cons e hsrc htgt p ih =>
        have he := hstepQ e
        rw [hsrc, htgt] at he
        rw [Multidigraph.Walk.length_cons, ih, he, Nat.mod_add_mod, Nat.add_right_comm,
          Nat.add_assoc]
    have hdvd1 : G.cycleGcd ∣ (quotientMultidigraph c.toFLTS hr).cycleGcd := by
      rw [(quotientMultidigraph c.toFLTS hr).dvd_cycleGcd_iff]
      intro n hn
      rw [Multidigraph.mem_cycleLengths_iff] at hn
      obtain ⟨-, q, p, rfl⟩ := hn
      have h := hwalkQ p
      have hmod : p.length % G.cycleGcd = 0 := by
        have h' : (p.length % G.cycleGcd + (φQ q).val) % G.cycleGcd =
            (0 + (φQ q).val) % G.cycleGcd := by
          rw [Nat.mod_add_mod, Nat.add_comm, ← h, Nat.zero_add, Nat.mod_eq_of_lt (φQ q).isLt]
        exact eq_of_add_mod_eq (Nat.mod_lt _ hg) hg h'
      exact Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 := quotientMultidigraph_cycleGcd_dvd c hr
    exact Nat.dvd_antisymm hdvd2 hdvd1

/-- If `Γ` is an AGW graph and `c` is a complete coloring of `Γ`, then `Γ / ρ` is also an AGW
graph (`main.tex:254-255`). -/
theorem quotientMultidigraph_isAGWGraph {G : Multidigraph V E}
    (hAGW : G.IsAGWGraph) (c : G.CompleteColoring α) [Finite α] :
    (quotientMultidigraph c.toFLTS (isCongruence_stabilityClosure c.toFLTS)).IsAGWGraph := by
  rw [Multidigraph.isAGWGraph_iff] at hAGW ⊢
  rcases hAGW with ⟨hFinV, _, hSC, -, hgcd⟩
  have _ : Finite V := hFinV
  refine ⟨inferInstance, inferInstance,
    quotientMultidigraph_isStronglyConnected c _ hSC,
    ⟨Nat.card α, quotientMultidigraph_hasConstantOutdegree c.toFLTS _⟩,
    quotientMultidigraph_cycleGcd_eq_one c _ hgcd⟩

end QuotientGraph

/-! ### Lifting a ($k$-)synchronizing coloring from `Γ / ρ` to `Γ` -/

section RecoloringLift

variable {V : Type u} {E : Type v} {α : Type w} {β : Type*}

/-- Lift a complete coloring `cQ` of `Γ / r` (over alphabet `β`) to a complete recoloring of `Γ`
(over `β`), permuting the outgoing edge colors of each state `x` according to its class `⟦x⟧`. -/
noncomputable def liftRecoloring {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (cQ : (quotientMultidigraph c.toFLTS hr).CompleteColoring β) : G.CompleteColoring β where
  color e := cQ.color (Quotient.mk hr.toSetoid (G.src e), c.color e)
  deterministic := by
    intro e₁ e₂ hsrc hcol
    have heq : (Quotient.mk hr.toSetoid (G.src e₁), c.color e₁) =
        (Quotient.mk hr.toSetoid (G.src e₂), c.color e₂) :=
      cQ.deterministic
        (by rw [quotientMultidigraph_src, quotientMultidigraph_src, hsrc]) hcol
    exact c.deterministic hsrc (congrArg Prod.snd heq)
  complete x b := by
    obtain ⟨⟨q, a⟩, hq, hcol⟩ := cQ.complete (Quotient.mk hr.toSetoid x) b
    rw [quotientMultidigraph_src] at hq
    subst hq
    obtain ⟨e, hsrc, hca⟩ := c.complete x a
    refine ⟨e, hsrc, ?_⟩
    simpa [hsrc, hca] using hcol

theorem liftRecoloring_tr_eq {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (cQ : (quotientMultidigraph c.toFLTS hr).CompleteColoring β) (x : V) (b : β) :
    (liftRecoloring c hr cQ).toFLTS.tr x b =
      c.toFLTS.tr x (cQ.edgeOf (Quotient.mk hr.toSetoid x) b).2 := by
  let a := (cQ.edgeOf (Quotient.mk hr.toSetoid x) b).2
  have hq : (cQ.edgeOf (Quotient.mk hr.toSetoid x) b).1 = Quotient.mk hr.toSetoid x := by
    simpa [quotientMultidigraph_src] using cQ.src_edgeOf (Quotient.mk hr.toSetoid x) b
  have hcol : cQ.color (Quotient.mk hr.toSetoid x, a) = b := by
    have := cQ.color_edgeOf (Quotient.mk hr.toSetoid x) b
    rwa [← Prod.mk.eta (p := cQ.edgeOf (Quotient.mk hr.toSetoid x) b), hq] at this
  have hsrc := c.src_edgeOf x a
  have hca := c.color_edgeOf x a
  rw [Multidigraph.CompleteColoring.toFLTS_tr c x a]
  exact (liftRecoloring c hr cQ).toFLTS_tr_eq_tgt (e := c.edgeOf x a) hsrc
    (by change cQ.color (Quotient.mk hr.toSetoid (G.src (c.edgeOf x a)), c.color (c.edgeOf x a)) = b
        rw [hsrc, hca, hcol])

theorem liftRecoloring_project_tr {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (cQ : (quotientMultidigraph c.toFLTS hr).CompleteColoring β) (x : V) (b : β) :
    Quotient.mk hr.toSetoid ((liftRecoloring c hr cQ).toFLTS.tr x b) =
      cQ.toFLTS.tr (Quotient.mk hr.toSetoid x) b := by
  rw [liftRecoloring_tr_eq c hr cQ x b, Multidigraph.CompleteColoring.toFLTS_tr cQ,
    quotientMultidigraph_tgt]
  have hq : (cQ.edgeOf (Quotient.mk hr.toSetoid x) b).1 = Quotient.mk hr.toSetoid x := by
    simpa [quotientMultidigraph_src] using cQ.src_edgeOf (Quotient.mk hr.toSetoid x) b
  rw [hq, quotientFLTS_tr_mk]

theorem liftRecoloring_project_mtr {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (cQ : (quotientMultidigraph c.toFLTS hr).CompleteColoring β) (x : V) (s : List β) :
    Quotient.mk hr.toSetoid ((liftRecoloring c hr cQ).toFLTS.mtr x s) =
      cQ.toFLTS.mtr (Quotient.mk hr.toSetoid x) s := by
  induction s generalizing x with
  | nil => rfl
  | cons b s ih =>
    change Quotient.mk hr.toSetoid
        ((liftRecoloring c hr cQ).toFLTS.mtr ((liftRecoloring c hr cQ).toFLTS.tr x b) s) =
      cQ.toFLTS.mtr (cQ.toFLTS.tr (Quotient.mk hr.toSetoid x) b) s
    rw [ih, liftRecoloring_project_tr]

/-- Key lifting lemma (Culik–Karhumäki–Kari 2002): for any two `r`-equivalent states `p, q` and
any word `v` of the original automaton, there is a word `v'` of the lifted recoloring inducing the
exact same transition on both `p` and `q`. -/
theorem liftRecoloring_simulate_pair {G : Multidigraph V E} (c : G.CompleteColoring α)
    {r : V → V → Prop} (hr : IsCongruence c.toFLTS r)
    (cQ : (quotientMultidigraph c.toFLTS hr).CompleteColoring β) :
    ∀ (v : List α) {p q : V}, r p q →
      ∃ v' : List β,
        (liftRecoloring c hr cQ).toFLTS.mtr p v' = c.toFLTS.mtr p v ∧
        (liftRecoloring c hr cQ).toFLTS.mtr q v' = c.toFLTS.mtr q v
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | a :: v, p, q, hpq => by
    let b : β := cQ.color (Quotient.mk hr.toSetoid p, a)
    have hq_eq : Quotient.mk hr.toSetoid p = Quotient.mk hr.toSetoid q :=
      (hr.mk_eq_mk_iff).mpr hpq
    have hp_step : (liftRecoloring c hr cQ).toFLTS.tr p b = c.toFLTS.tr p a := by
      have hsrc := c.src_edgeOf p a
      have hca := c.color_edgeOf p a
      rw [Multidigraph.CompleteColoring.toFLTS_tr c p a]
      exact (liftRecoloring c hr cQ).toFLTS_tr_eq_tgt (e := c.edgeOf p a) hsrc
        (by change cQ.color (Quotient.mk hr.toSetoid (G.src (c.edgeOf p a)),
              c.color (c.edgeOf p a)) = b
            rw [hsrc, hca])
    have hq_step : (liftRecoloring c hr cQ).toFLTS.tr q b = c.toFLTS.tr q a := by
      have hsrc := c.src_edgeOf q a
      have hca := c.color_edgeOf q a
      rw [Multidigraph.CompleteColoring.toFLTS_tr c q a]
      exact (liftRecoloring c hr cQ).toFLTS_tr_eq_tgt (e := c.edgeOf q a) hsrc
        (by change cQ.color (Quotient.mk hr.toSetoid (G.src (c.edgeOf q a)),
              c.color (c.edgeOf q a)) = b
            rw [hsrc, hca, ← hq_eq])
    obtain ⟨v', hp', hq'⟩ := liftRecoloring_simulate_pair c hr cQ v (hr.tr_compat a hpq)
    refine ⟨b :: v', ?_, ?_⟩
    · change (liftRecoloring c hr cQ).toFLTS.mtr ((liftRecoloring c hr cQ).toFLTS.tr p b) v' =
        c.toFLTS.mtr (c.toFLTS.tr p a) v
      rw [hp_step, hp']
    · change (liftRecoloring c hr cQ).toFLTS.mtr ((liftRecoloring c hr cQ).toFLTS.tr q b) v' =
        c.toFLTS.mtr (c.toFLTS.tr q a) v
      rw [hq_step, hq']

/-- Lifting a $k$-synchronizing coloring of `Γ / ρ` to a $k$-synchronizing recoloring of `Γ`. -/
theorem liftRecoloring_isKSynchronizing [Finite V] {G : Multidigraph V E}
    (c : G.CompleteColoring α)
    (cQ : (quotientMultidigraph c.toFLTS
      (isCongruence_stabilityClosure c.toFLTS)).CompleteColoring β)
    {k : ℕ} (hk : cQ.IsKSynchronizing k) :
    (liftRecoloring c (isCongruence_stabilityClosure c.toFLTS) cQ).IsKSynchronizing k := by
  classical
  let hr := isCongruence_stabilityClosure c.toFLTS
  let c' := liftRecoloring c hr cQ
  rw [Multidigraph.CompleteColoring.isKSynchronizing_iff] at hk ⊢
  obtain ⟨w₀, hw₀⟩ := hk
  rw [isKSynchronizingWord_iff] at hw₀
  obtain ⟨hw₀_ne, SQ, hSQ_card, hSQ_mem⟩ := hw₀
  have _ : Fintype V := Fintype.ofFinite V
  suffices hstep : ∀ (n : ℕ) (w : List β), w ≠ [] →
      (Finset.univ.image fun x : V => c'.toFLTS.mtr x w).card ≤ n →
      (Finset.univ.image fun x : V => Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w)).card ≤ k →
      ∃ w' : List β, IsKSynchronizingWord c'.toFLTS k w' by
    refine hstep (Fintype.card V) w₀ hw₀_ne ?_ ?_
    · exact Finset.card_le_univ _
    · have hsub : (Finset.univ.image fun x : V =>
          Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w₀)) ⊆ SQ := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨x, -, rfl⟩ := hq
        rw [liftRecoloring_project_mtr]
        exact hSQ_mem (Quotient.mk hr.toSetoid x)
      exact (Finset.card_le_card hsub).trans hSQ_card
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw_ne hcard hqcard
    set Img := Finset.univ.image fun x : V => c'.toFLTS.mtr x w
    by_cases hle : Img.card ≤ k
    · exact ⟨w, (isKSynchronizingWord_iff c'.toFLTS k w).mpr
        ⟨hw_ne, Img, hle, fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩⟩
    · have hproj_lt : (Img.image (Quotient.mk hr.toSetoid)).card < Img.card := by
        have hproj_eq : Img.image (Quotient.mk hr.toSetoid) =
            Finset.univ.image fun x : V => Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w) := by
          ext q
          simp [Img]
        rw [hproj_eq]
        omega
      have hnot_inj : ¬ Set.InjOn (Quotient.mk hr.toSetoid) (Img : Set V) := fun hinj =>
        Nat.ne_of_lt hproj_lt (Finset.card_image_of_injOn hinj)
      simp only [Set.InjOn, not_forall] at hnot_inj
      obtain ⟨p, hp_mem, q, hq_mem, hmk_eq, hpq_ne⟩ := hnot_inj
      have hr_pq : stabilityClosure c.toFLTS p q := (hr.mk_eq_mk_iff).mp hmk_eq
      have hstab : StablePair c.toFLTS p q :=
        (stabilityClosure_iff_stablePair c.toFLTS p q).mp hr_pq
      obtain ⟨v, hv⟩ := (stablePair_iff c.toFLTS p q).mp hstab []
      simp only [List.nil_append] at hv
      obtain ⟨v', hp', hq'⟩ := liftRecoloring_simulate_pair c hr cQ v hr_pq
      have hmerge : c'.toFLTS.mtr p v' = c'.toFLTS.mtr q v' := by rw [hp', hq', hv]
      let w₁ := w ++ v'
      have hw₁_ne : w₁ ≠ [] := by simp [w₁, hw_ne]
      have hImg₁ : (Finset.univ.image fun x : V => c'.toFLTS.mtr x w₁) =
          Img.image fun y => c'.toFLTS.mtr y v' := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Img, w₁]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨c'.toFLTS.mtr x w, ⟨x, rfl⟩, (Cslib.FLTS.mtr_append_eq (flts := c'.toFLTS)).symm⟩
        · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, Cslib.FLTS.mtr_append_eq⟩
      have hcard_lt : (Finset.univ.image fun x : V => c'.toFLTS.mtr x w₁).card < Img.card := by
        rw [hImg₁]
        have hsub : Img.image (fun y => c'.toFLTS.mtr y v') ⊆
            (Img.erase q).image (fun y => c'.toFLTS.mtr y v') := by
          intro z hz
          rw [Finset.mem_image] at hz ⊢
          obtain ⟨y, hy, rfl⟩ := hz
          by_cases hyq : y = q
          · subst hyq
            exact ⟨p, Finset.mem_erase.mpr ⟨hpq_ne, hp_mem⟩, hmerge⟩
          · exact ⟨y, Finset.mem_erase.mpr ⟨hyq, hy⟩, rfl⟩
        calc (Img.image fun y => c'.toFLTS.mtr y v').card
            ≤ ((Img.erase q).image fun y => c'.toFLTS.mtr y v').card := Finset.card_le_card hsub
          _ ≤ (Img.erase q).card := Finset.card_image_le
          _ < Img.card := Finset.card_erase_lt_of_mem hq_mem
      have hqcard₁ : (Finset.univ.image fun x : V =>
          Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w₁)).card ≤ k := by
        have hqimg : (Finset.univ.image fun x : V =>
            Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w₁)) =
            (Finset.univ.image fun x : V =>
              Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w)).image
              (fun r' => cQ.toFLTS.mtr r' v') := by
          ext r'
          simp only [Finset.mem_image, Finset.mem_univ, true_and, w₁]
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨Quotient.mk hr.toSetoid (c'.toFLTS.mtr x w), ⟨x, rfl⟩, ?_⟩
            rw [liftRecoloring_project_mtr, liftRecoloring_project_mtr, Cslib.FLTS.mtr_append_eq]
          · rintro ⟨r₀, ⟨x, rfl⟩, rfl⟩
            refine ⟨x, ?_⟩
            rw [liftRecoloring_project_mtr, liftRecoloring_project_mtr, Cslib.FLTS.mtr_append_eq]
        rw [hqimg]
        exact Finset.card_image_le.trans hqcard
      exact ih (Finset.univ.image fun x : V => c'.toFLTS.mtr x w₁).card (by omega)
        w₁ hw₁_ne le_rfl hqcard₁

/-- Lifting a synchronizing coloring of `Γ / ρ` to a synchronizing recoloring of `Γ`
(`main.tex:255-256`). -/
theorem liftRecoloring_isSynchronizing [Finite V] {G : Multidigraph V E}
    (c : G.CompleteColoring α)
    (cQ : (quotientMultidigraph c.toFLTS
      (isCongruence_stabilityClosure c.toFLTS)).CompleteColoring β)
    (hsync : cQ.IsSynchronizing) :
    (liftRecoloring c (isCongruence_stabilityClosure c.toFLTS) cQ).IsSynchronizing := by
  rw [Multidigraph.CompleteColoring.isSynchronizing_iff] at hsync ⊢
  obtain ⟨s, hs⟩ := hsync
  rw [isSynchronizingWord_iff] at hs
  obtain ⟨hs_ne, q₀, hq₀⟩ := hs
  have hneV : Nonempty V := Quotient.inductionOn q₀ fun x => ⟨x⟩
  have _ : Nonempty (QuotientState (isCongruence_stabilityClosure c.toFLTS)) := ⟨q₀⟩
  have hk : cQ.IsKSynchronizing 1 :=
    (Multidigraph.CompleteColoring.isKSynchronizing_iff cQ 1).mpr
      ⟨s, (isKSynchronizingWord_one_iff cQ.toFLTS s).mpr
        ((isSynchronizingWord_iff cQ.toFLTS s).mpr ⟨hs_ne, q₀, hq₀⟩)⟩
  obtain ⟨w, hw⟩ :=
    (Multidigraph.CompleteColoring.isKSynchronizing_iff _ 1).mp
      (liftRecoloring_isKSynchronizing c cQ hk)
  exact ⟨w, (isKSynchronizingWord_one_iff _ w).mp hw⟩

/-- **Theorem 2 (`main.tex:249-257`, , Culik–Karhumäki–Kari 2002 / Trahtman 2008):**
For any complete coloring `c` of an AGW graph `Γ`, let `ρ` be the reflexive and transitive closure
of the stability relation on the obtained automaton. Then:
1. `ρ` is a congruence relation,
2. `Γ / ρ` is also an AGW graph, and
3. a synchronizing coloring of `Γ / ρ` implies a synchronizing recoloring of `Γ`. -/
theorem theorem_2_stability_congruence {G : Multidigraph V E}
    (hAGW : G.IsAGWGraph) (c : G.CompleteColoring α) :
    let hr := isCongruence_stabilityClosure c.toFLTS
    IsCongruence c.toFLTS (stabilityClosure c.toFLTS) ∧
      (quotientMultidigraph c.toFLTS hr).IsAGWGraph ∧
      ((quotientMultidigraph c.toFLTS hr).HasSynchronizingColoring →
        G.HasSynchronizingColoring) := by
  have hAGW' := (Multidigraph.isAGWGraph_iff G).mp hAGW
  have _ : Finite V := hAGW'.1
  have _ : Finite E := hAGW'.2.1
  have hne_V : Nonempty V := by
    by_contra hemp
    have hno : G.cycleLengths = ∅ := by
      ext n
      rw [Multidigraph.mem_cycleLengths_iff]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, x, -, -⟩
      exact hemp ⟨x⟩
    have h0 : G.cycleGcd = 0 :=
      zero_dvd_iff.mp ((G.dvd_cycleGcd_iff 0).mpr fun n hn => by rw [hno] at hn; exact hn.elim)
    have h1 := hAGW'.2.2.2.2
    omega
  have _ : Finite α := by
    obtain ⟨v₀⟩ := hne_V
    exact Finite.of_surjective c.color fun a => by
      obtain ⟨e, -, hcol⟩ := c.complete v₀ a
      exact ⟨e, hcol⟩
  refine ⟨isCongruence_stabilityClosure c.toFLTS, quotientMultidigraph_isAGWGraph hAGW c, ?_⟩
  intro hsyncQ
  rw [Multidigraph.hasSynchronizingColoring_iff] at hsyncQ ⊢
  obtain ⟨d, cQ, hsync⟩ := hsyncQ
  exact ⟨d, liftRecoloring c (isCongruence_stabilityClosure c.toFLTS) cQ,
    liftRecoloring_isSynchronizing c cQ hsync⟩

end RecoloringLift

/-! ### Unique maximal tree implies a nontrivial stable pair -/

section UniqueMaximalTree

variable {V : Type u} {α : Type w}

private theorem mtr_replicate (A : Cslib.FLTS V α) (a : α) (x : V) (n : ℕ) :
    A.mtr x (List.replicate n a) = (fun y => A.tr y a)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    exact ih (A.tr x a)

/-- **Unique-Maximal-Tree Stability Theorem (Trahtman 2009 / Béal–Perrin 2008):**
Let `A` be a finite strongly connected automaton (`∀ x y, ∃ w, A.mtr x w = y`), and let `a : α`
be a letter with transition map `f x := A.tr x a`. Suppose the maximum transient depth
`h = max_x transientDepth f x` is positive, and all states of transient depth `h` reach the same
cyclic state `r` in `h` steps (`∀ x, transientDepth f x = h → f^[h] x = r`). Then `A` possesses a
nontrivial stable pair `(z₀, p)` with `z₀ ≠ p`. -/
theorem exists_stablePair_of_unique_max_root [Finite V]
    (A : Cslib.FLTS V α) (hSC : ∀ x y : V, ∃ w : List α, A.mtr x w = y)
    (a : α) (h : ℕ) (hh_pos : 0 < h)
    (hh_le : ∀ x : V, Cslib.FunctionalGraph.transientDepth (fun y => A.tr y a) x ≤ h)
    (r : V) (x₀ : V) (hx₀ : Cslib.FunctionalGraph.transientDepth (fun y => A.tr y a) x₀ = h)
    (huniq : ∀ x : V, Cslib.FunctionalGraph.transientDepth (fun y => A.tr y a) x = h →
      (fun y => A.tr y a)^[h] x = r) :
    ∃ p q : V, p ≠ q ∧ StablePair A p q := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let f : V → V := fun y => A.tr y a
  let imgCard : List α → ℕ := fun w => (Finset.univ.image fun y : V => A.mtr y w).card
  -- Step 1: Pick a word `w_min` minimizing `|V · w|`.
  have hex_min : ∃ r_min : ℕ, (∃ w : List α, imgCard w = r_min) ∧
      ∀ w : List α, r_min ≤ imgCard w := by
    let S : Set ℕ := Set.range imgCard
    have hSne : S.Nonempty := ⟨imgCard [], [], rfl⟩
    refine ⟨Nat.find hSne, Nat.find_spec hSne, fun w => Nat.find_min' hSne ⟨w, rfl⟩⟩
  obtain ⟨r_min, ⟨w_min, hw_min⟩, hr_min_le⟩ := hex_min
  have hinj_min : ∀ (w u : List α), imgCard w = r_min →
      Set.InjOn (fun y => A.mtr y u)
        ((Finset.univ.image fun y : V => A.mtr y w : Finset V) : Set V) := by
    intro w u hw
    have hcard_eq : ((Finset.univ.image fun y : V => A.mtr y w).image
        (fun y => A.mtr y u)).card = (Finset.univ.image fun y : V => A.mtr y w).card := by
      have himg_eq : (Finset.univ.image fun y : V => A.mtr y w).image (fun y => A.mtr y u) =
          Finset.univ.image fun y : V => A.mtr y (w ++ u) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, Cslib.FLTS.mtr_append_eq⟩
        · rintro ⟨x, rfl⟩
          exact ⟨A.mtr x w, ⟨x, rfl⟩, (Cslib.FLTS.mtr_append_eq (flts := A)).symm⟩
      apply le_antisymm Finset.card_image_le
      rw [himg_eq]
      change imgCard w ≤ imgCard (w ++ u)
      rw [hw]
      exact hr_min_le (w ++ u)
    exact Finset.injOn_of_card_image_eq hcard_eq
  have hmin_append : ∀ (w u : List α), imgCard w = r_min → imgCard (w ++ u) = r_min := by
    intro w u hw
    have hle : imgCard (w ++ u) ≤ imgCard w := by
      have himg_eq : Finset.univ.image (fun y : V => A.mtr y (w ++ u)) =
          (Finset.univ.image fun y : V => A.mtr y w).image (fun y => A.mtr y u) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨A.mtr x w, ⟨x, rfl⟩, (Cslib.FLTS.mtr_append_eq (flts := A)).symm⟩
        · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, Cslib.FLTS.mtr_append_eq⟩
      dsimp only [imgCard]
      rw [himg_eq]
      exact Finset.card_image_le
    exact le_antisymm (hw ▸ hle) (hr_min_le (w ++ u))
  -- Step 2: Obtain a minimal image `I = V · w₁` containing `x₀`.
  obtain ⟨w_to, hw_to⟩ := hSC (A.mtr x₀ w_min) x₀
  let w₁ := w_min ++ w_to
  have hw₁_min : imgCard w₁ = r_min := hmin_append w_min w_to hw_min
  have hx₀_mem : x₀ ∈ Finset.univ.image fun y : V => A.mtr y w₁ := by
    refine Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, ?_⟩
    rw [Cslib.FLTS.mtr_append_eq, hw_to]
  -- Step 3: Apply `a^(h - 1)` to get `K = V · w₂ = S ∪ {z₀}` where `S ⊆ periodicPts f`.
  let w₂ := w₁ ++ List.replicate (h - 1) a
  have hw₂_min : imgCard w₂ = r_min := hmin_append w₁ _ hw₁_min
  let K : Finset V := Finset.univ.image fun y : V => A.mtr y w₂
  let z₀ : V := f^[h - 1] x₀
  have hz₀_mem : z₀ ∈ K := by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx₀_mem
    refine Finset.mem_image.mpr ⟨y, Finset.mem_univ y, ?_⟩
    rw [Cslib.FLTS.mtr_append_eq, hy, mtr_replicate]
  have hz₀_depth : Cslib.FunctionalGraph.transientDepth f z₀ = 1 := by
    dsimp only [z₀]
    rw [Cslib.FunctionalGraph.transientDepth_iterate, hx₀]
    omega
  have hf_z₀ : f z₀ = r := by
    dsimp only [z₀]
    rw [← Function.iterate_succ_apply' f (h - 1) x₀, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hh_pos]
    exact huniq x₀ hx₀
  have hr_per : r ∈ Function.periodicPts f := by
    rw [← huniq x₀ hx₀, ← hx₀]
    exact Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x₀
  let m : ℕ := ∏ v : V, Cslib.FunctionalGraph.cycleLength f v
  have hm_pos : 0 < m := by
    have hprod_pos : ∀ (T : Finset V), 0 < ∏ v ∈ T, Cslib.FunctionalGraph.cycleLength f v := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert v T hv ih =>
        rw [Finset.prod_insert hv]
        exact Nat.mul_pos (Cslib.FunctionalGraph.cycleLength_pos f v) ih
    exact hprod_pos Finset.univ
  have hiter_m_per : ∀ v : V, v ∈ Function.periodicPts f → f^[m] v = v := by
    intro v hv
    have hdvd : Cslib.FunctionalGraph.cycleLength f v ∣ m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hper : Function.IsPeriodicPt f (Cslib.FunctionalGraph.cycleLength f v) v := by
      have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hv
      have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength f v
      rwa [h0, Function.iterate_zero_apply] at hp
    exact hper.trans_dvd hdvd
  let p : V := f^[m - 1] r
  have hp_per : p ∈ Function.periodicPts f := by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr_per
    rw [Cslib.FunctionalGraph.iterate_mem_periodicPts_iff, h0]
    exact Nat.zero_le _
  have hf_p : f p = r := by
    dsimp only [p]
    rw [← Function.iterate_succ_apply' f (m - 1) r, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm_pos]
    exact hiter_m_per r hr_per
  have hfm_z₀ : f^[m] z₀ = p := by
    have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    conv_lhs => rw [h1, Function.iterate_succ_apply]
    rw [hf_z₀]
  have hz₀_ne_p : z₀ ≠ p := fun heq => by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hp_per
    rw [← heq, hz₀_depth] at h0
    exact Nat.one_ne_zero h0
  -- Step 4: Every `s ∈ S := K.erase z₀` is cyclic and distinct from `p`.
  let S : Finset V := K.erase z₀
  have hS_per : ∀ s ∈ S, s ∈ Function.periodicPts f := by
    intro s hs
    have hs_ne : s ≠ z₀ := (Finset.mem_erase.mp hs).1
    have hs_K : s ∈ K := (Finset.mem_erase.mp hs).2
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hs_K
    have hy1 : A.mtr y w₁ ∈ Finset.univ.image fun z : V => A.mtr z w₁ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ y)
    have hs_eq : s = f^[h - 1] (A.mtr y w₁) := by
      rw [← hy, Cslib.FLTS.mtr_append_eq, mtr_replicate]
    have hlt_h : Cslib.FunctionalGraph.transientDepth f (A.mtr y w₁) < h := by
      have hle := hh_le (A.mtr y w₁)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hsame : A.mtr (A.mtr y w₁) (List.replicate h a) = A.mtr x₀ (List.replicate h a) := by
        rw [mtr_replicate, mtr_replicate, huniq _ heq, huniq _ hx₀]
      have hy_eq_x₀ := hinj_min w₁ (List.replicate h a) hw₁_min hy1 hx₀_mem hsame
      exact hs_ne (by rw [hs_eq, hy_eq_x₀])
    rw [hs_eq, Cslib.FunctionalGraph.iterate_mem_periodicPts_iff]
    omega
  have hp_not_mem_S : p ∉ S := by
    intro hpS
    have hpK : p ∈ K := (Finset.mem_erase.mp hpS).2
    have hsame : A.mtr p [a] = A.mtr z₀ [a] := by
      change f p = f z₀
      rw [hf_p, hf_z₀]
    exact hz₀_ne_p (hinj_min w₂ [a] hw₂_min hpK hz₀_mem hsame).symm
  -- Step 5: `K' = V · (w₂ ++ a^m) = S ∪ {p}` is also a minimal image.
  let w₃ := w₂ ++ List.replicate m a
  have hw₃_min : imgCard w₃ = r_min := hmin_append w₂ _ hw₂_min
  let K' : Finset V := Finset.univ.image fun y : V => A.mtr y w₃
  have hK'_eq : K' = insert p S := by
    have hstep_w₃ : ∀ x : V, A.mtr x w₃ = f^[m] (A.mtr x w₂) := fun x =>
      (Cslib.FLTS.mtr_append_eq (flts := A)).trans (mtr_replicate A a (A.mtr x w₂) m)
    ext y
    have hK'_img : K' = K.image fun z => f^[m] z := by
      ext t
      simp only [K', K, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨A.mtr x w₂, ⟨x, rfl⟩, (hstep_w₃ x).symm⟩
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, hstep_w₃ x⟩
    rw [hK'_img, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨z, hzK, rfl⟩
      by_cases hzz : z = z₀
      · left; rw [hzz, hfm_z₀]
      · right
        have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzz, hzK⟩
        rwa [hiter_m_per z (hS_per z hzS)]
    · rintro (rfl | hyS)
      · exact ⟨z₀, hz₀_mem, hfm_z₀⟩
      · exact ⟨y, (Finset.mem_erase.mp hyS).2, hiter_m_per y (hS_per y hyS)⟩
  -- Step 6: Prove `(z₀, p)` is stable via the `(r_min + 1)`-element union `Y = (S · u) ∪ {q₁, q₂}`!
  refine ⟨z₀, p, hz₀_ne_p, (stablePair_iff A z₀ p).mpr fun u => ?_⟩
  by_contra hnot
  push Not at hnot
  set q₁ := A.mtr z₀ u
  set q₂ := A.mtr p u
  have hq₁_ne_q₂ : q₁ ≠ q₂ := by
    have := hnot []
    simpa [q₁, q₂] using this
  let K₁ : Finset V := Finset.univ.image fun y : V => A.mtr y (w₂ ++ u)
  let K₂ : Finset V := Finset.univ.image fun y : V => A.mtr y (w₃ ++ u)
  have hK₁_min : imgCard (w₂ ++ u) = r_min := hmin_append w₂ u hw₂_min
  have hK₂_min : imgCard (w₃ ++ u) = r_min := hmin_append w₃ u hw₃_min
  have hK₁_eq : K₁ = insert q₁ (S.image fun y => A.mtr y u) := by
    ext y
    simp only [K₁, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, S,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Cslib.FLTS.mtr_append_eq]
      by_cases hx : A.mtr x w₂ = z₀
      · left; rw [hx]
      · right; exact ⟨A.mtr x w₂, ⟨hx, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, rfl⟩
    · rintro (rfl | ⟨s, ⟨-, hsK⟩, rfl⟩)
      · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hz₀_mem
        exact ⟨x, by rw [Cslib.FLTS.mtr_append_eq, hx]⟩
      · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hsK
        exact ⟨x, by rw [Cslib.FLTS.mtr_append_eq, hx]⟩
  have hK₂_eq : K₂ = insert q₂ (S.image fun y => A.mtr y u) := by
    ext y
    simp only [K₂, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Cslib.FLTS.mtr_append_eq]
      have hxK' : A.mtr x w₃ ∈ insert p S := hK'_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
      rcases Finset.mem_insert.mp hxK' with hx | hxS
      · left; rw [hx]
      · right; exact ⟨A.mtr x w₃, hxS, rfl⟩
    · rintro (rfl | ⟨s, hsS, rfl⟩)
      · have hpK' : p ∈ K' := hK'_eq ▸ Finset.mem_insert_self p S
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hpK'
        exact ⟨x, by rw [Cslib.FLTS.mtr_append_eq, hx]⟩
      · have hsK' : s ∈ K' := hK'_eq ▸ Finset.mem_insert_of_mem hsS
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hsK'
        exact ⟨x, by rw [Cslib.FLTS.mtr_append_eq, hx]⟩
  have hq₂_not_K₁ : q₂ ∉ K₁ := by
    intro hq₂_in
    rw [hK₁_eq, Finset.mem_insert] at hq₂_in
    rcases hq₂_in with hEq | hInSu
    · exact hq₁_ne_q₂ hEq.symm
    · have hcard_K₂ : K₂.card = (S.image fun y => A.mtr y u).card := by
        rw [hK₂_eq, Finset.insert_eq_of_mem hInSu]
      have hcard_S : S.card + 1 = r_min := by
        have hK_card : K.card = r_min := hw₂_min
        rw [← hK_card]
        exact Finset.card_erase_add_one hz₀_mem
      have hSu_le : (S.image fun y => A.mtr y u).card ≤ S.card := Finset.card_image_le
      have hK₂_card : K₂.card = r_min := hK₂_min
      omega
  let Y : Finset V := insert q₂ K₁
  have hY_card : Y.card = r_min + 1 := by
    rw [Finset.card_insert_of_notMem hq₂_not_K₁]
    exact congrArg (· + 1) hK₁_min
  have hY_inj : Set.InjOn (fun y => A.mtr y w_min) (Y : Set V) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' := Finset.mem_insert.mp hy₁
    have hy₂' := Finset.mem_insert.mp hy₂
    rcases hy₁' with rfl | hy₁K₁ <;> rcases hy₂' with rfl | hy₂K₁
    · rfl
    · rw [hK₁_eq, Finset.mem_insert] at hy₂K₁
      rcases hy₂K₁ with rfl | hy₂Su
      · exact absurd (by simpa [q₁, q₂, Cslib.FLTS.mtr_append_eq] using heq.symm) (hnot w_min)
      · have hy₂K₂ : y₂ ∈ K₂ := hK₂_eq ▸ Finset.mem_insert_of_mem hy₂Su
        have hq₂K₂ : q₂ ∈ K₂ := hK₂_eq ▸ Finset.mem_insert_self q₂ _
        exact hinj_min (w₃ ++ u) w_min hK₂_min hq₂K₂ hy₂K₂ heq
    · rw [hK₁_eq, Finset.mem_insert] at hy₁K₁
      rcases hy₁K₁ with rfl | hy₁Su
      · exact absurd (by simpa [q₁, q₂, Cslib.FLTS.mtr_append_eq] using heq) (hnot w_min)
      · have hy₁K₂ : y₁ ∈ K₂ := hK₂_eq ▸ Finset.mem_insert_of_mem hy₁Su
        have hq₂K₂ : q₂ ∈ K₂ := hK₂_eq ▸ Finset.mem_insert_self q₂ _
        exact hinj_min (w₃ ++ u) w_min hK₂_min hy₁K₂ hq₂K₂ heq
    · exact hinj_min (w₂ ++ u) w_min hK₁_min hy₁K₁ hy₂K₁ heq
  have hle_min : Y.card ≤ r_min := by
    calc Y.card = (Y.image fun y => A.mtr y w_min).card :=
          (Finset.card_image_of_injOn hY_inj).symm
      _ ≤ (Finset.univ.image fun y => A.mtr y w_min).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ Y))
      _ = r_min := hw_min
  omega

end UniqueMaximalTree

end Papers.arxiv_2011_05575
