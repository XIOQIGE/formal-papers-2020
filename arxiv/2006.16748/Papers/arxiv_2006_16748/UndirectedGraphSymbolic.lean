module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2006_16748.AssociatedSymbolicPower

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Abel

/-!
# Undirected Symbolic Power Decompositions for Bipartite and Unicyclic Edge Ideals

This module proves under standard Lean axioms the symbolic power decompositions of undirected edge
ideals invoked in Section 3 of `main.tex` (`arXiv:2006.16748v1`) for
bipartite graphs, odd cycles, and unicyclic graphs containing an odd cycle.

## Main declarations

- `symbolicPower_edgeIdeal_eq_pow_of_isBipartite` and
  `symbolicPower_edgeIdeal_eq_pow_of_colorable_two`: $I(G)^{(k)} = I(G)^k$ for bipartite graphs.
- `IsUnicyclicWithOddCycle`, `IsUnicyclicWithOddCycle.isUnicyclic`,
  `isUnicyclicWithOddCycle_cycleGraph`, `symbolicPower_edgeIdeal_eq_pow_of_unicyclic_le`,
  `symbolicPower_edgeIdeal_succ_of_unicyclic`, `symbolicPower_edgeIdeal_eq_iSup_of_unicyclic`:
  $I(G)^{(s)} = \sum_{t=0}^{\lfloor s/(n+1) \rfloor} I(G)^{s - t(n+1)} (\gamma)^t$ on unicyclic `G`.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2006.16748v1`): lines 381–390 and
`\label{uni-sym}` (lines 412–415).
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

open SimpleGraph MvPolynomial

section Preliminaries

/-- The edge ideal `G.edgeIdeal R` of any simple graph `G` is a monomial ideal. -/
lemma isMonomialIdeal_edgeIdeal {V R : Type*} [CommSemiring R] (G : SimpleGraph V) :
    IsMonomialIdeal (G.edgeIdeal R) :=
  edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R G ▸
    isMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

private lemma prod_X_eq_monomial_sum_single {V R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → V) : (∏ i ∈ s, (X (f i) : MvPolynomial V R)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : R) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]
private lemma sum_univ_single_apply {ι V : Type*} [Fintype ι] (c : ι ↪ V) (i : ι) :
    (∑ j : ι, Finsupp.single (c j) (1 : ℕ)) (c i) = 1 := by
  classical
  rw [Finset.sum_apply', Finset.sum_eq_single i
    (fun _ _ hji ↦ Finsupp.single_eq_of_ne (c.injective.ne hji.symm))
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))]; simp
private lemma pair_single_le {V : Type*} {a : V →₀ ℕ} {u v : V} (hne : u ≠ v) (hu : 1 ≤ a u)
    (hv : 1 ≤ a v) : Finsupp.single u 1 + Finsupp.single v 1 ≤ a := by
  classical
  intro z; rw [Finsupp.add_apply]; by_cases hzu : z = u; · subst hzu; simp [hne, hu]
  by_cases hzv : z = v; · subst hzv; simp [hne.symm, hv]
  simp [hzu, hzv]
private lemma sum_pair_single {V : Type*} [DecidableEq V] (u v : V) (C : Finset V) :
    ∑ x ∈ C, (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ) x =
      (if u ∈ C then 1 else 0) + (if v ∈ C then 1 else 0) := by
  have hval (x : V) : (Finsupp.single u 1 + Finsupp.single v 1 : V →₀ ℕ) x =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by simp [Finsupp.single_apply, eq_comm]
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_ite_eq']
private lemma sum_sub_pair_single {V : Type*} [DecidableEq V] {a : V →₀ ℕ} {u v : V}
    (hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ a) (C : Finset V) :
    (∑ x ∈ C, (a - (Finsupp.single u 1 + Finsupp.single v 1) : V →₀ ℕ) x) +
      ((if u ∈ C then 1 else 0) + (if v ∈ C then 1 else 0)) = ∑ x ∈ C, a x := by
  rw [← sum_pair_single u v C, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hle x)

/-- Over a field `K` and a finite vertex type `V`, a monomial `monomial d 1` belongs to the `m`-th
symbolic power of `G.edgeIdeal K` if and only if `m ≤ ∑ v ∈ C, d v` for every finite vertex cover
`C` of `G`. -/
lemma monomial_mem_symbolicPower_edgeIdeal_iff_finset {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {m : ℕ} {d : V →₀ ℕ} :
    monomial d (1 : K) ∈ symbolicPower (G.edgeIdeal K) m ↔
      ∀ C : Finset V, G.IsVertexCover (C : Set V) → m ≤ ∑ v ∈ C, d v := by
  classical
  cases nonempty_fintype V; rw [monomial_mem_symbolicPower_edgeIdeal_iff]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨D, hDC, hDmin⟩ := LowerSet.exists_subset_isMinimalNonFace
      (notMem_alexanderDual_indepLowerSet_iff.mpr hC)
    have hle := h (D : Set V) (isMinimalNonFace_alexanderDual_indepLowerSet_iff.mp hDmin)
    have hfilt : (@Finset.filter V (· ∈ (D : Set V)) (Classical.decPred _) Finset.univ) = D :=
      Finset.ext fun _ ↦ by simp
    change m ≤ (@Finset.filter V (· ∈ (D : Set V)) (Classical.decPred _) Finset.univ).sum d at hle
    exact (hfilt ▸ hle).trans (Finset.sum_le_sum_of_subset hDC)
  · let CF : Finset V := @Finset.filter V (· ∈ C) (Classical.decPred _) Finset.univ
    have hCF : (CF : Set V) = C := (by ext v; simp [CF]); exact h CF (hCF ▸ hC.isVertexCover)

private lemma induce_compl_monomial_mem_symbolicPower {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {v z₀ : V} {s : ℕ} {a : V →₀ ℕ} (hz₀ : a z₀ = 0)
    (hv_cov : ∀ y, G.Adj v y → v = z₀ ∨ y = z₀)
    (ha : monomial a (1 : K) ∈ symbolicPower (G.edgeIdeal K) s) :
    monomial (Finsupp.equivFunOnFinite.symm fun x : ({v}ᶜ : Set V) ↦ a x.1) (1 : K) ∈
      symbolicPower ((G.induce ({v}ᶜ : Set V)).edgeIdeal K) s := by
  classical
  rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro C' hC'
  let emb : ({v}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C : Finset V := insert z₀ (C'.map emb)
  have hC_cov : G.IsVertexCover (C : Set V) := fun x y hxy ↦ by
    by_cases hxv : x = v
    · subst hxv; exact (hv_cov y hxy).elim
        (fun h ↦ h ▸ Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        (fun h ↦ h ▸ Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
    · by_cases hyv : y = v
      · subst hyv; exact (hv_cov x hxy.symm).elim
          (fun h ↦ h ▸ Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
          (fun h ↦ h ▸ Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
      · exact (hC' (induce_adj.mpr hxy : (G.induce _).Adj ⟨x, hxv⟩ ⟨y, hyv⟩)).imp
          (fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
          (fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
  have hge := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp ha C hC_cov
  dsimp only [C] at hge; by_cases hz_in : z₀ ∈ C'.map emb
  · rwa [Finset.insert_eq_of_mem hz_in, Finset.sum_map] at hge
  · rwa [Finset.sum_insert hz_in, hz₀, zero_add, Finset.sum_map] at hge
private lemma prod_edge_monomial_mem_pow {V R ι : Type*} [CommSemiring R] {G : SimpleGraph V}
    (s : Finset ι) (u v : ι → V) (hadj : ∀ i ∈ s, G.Adj (u i) (v i)) :
    monomial (∑ i ∈ s, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) (1 : R) ∈
      (G.edgeIdeal R) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ']
    have hfac : monomial ((Finsupp.single (u i) 1 + Finsupp.single (v i) 1) +
          ∑ j ∈ t, (Finsupp.single (u j) 1 + Finsupp.single (v j) 1)) (1 : R) =
        (X (u i) * X (v i)) *
          monomial (∑ j ∈ t, (Finsupp.single (u j) 1 + Finsupp.single (v j) 1)) (1 : R) := by
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
    rw [hfac]; exact Ideal.mul_mem_mul
      (mul_X_mem_edgeIdeal_of_adj R (hadj i (Finset.mem_cons_self i t)))
      (ih fun j hj ↦ hadj j (Finset.mem_cons_of_mem hj))
private lemma ringHom_mem_pow_of_mem {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {I : Ideal R} {J : Ideal S} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ (m : ℕ) {x : R}, x ∈ I ^ m → φ x ∈ J ^ m
  | 0, _, _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | m + 1, _, hx => by
    rw [pow_succ] at hx ⊢; refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_)
      (fun a b ha hb ↦ by rw [map_add]; exact (J ^ m * J).add_mem ha hb)
    rw [map_mul]; exact Ideal.mul_mem_mul (ringHom_mem_pow_of_mem φ hIJ m ha) (hIJ b hb)
private lemma rename_mem_edgeIdeal {U V R : Type*} [CommSemiring R] {H : SimpleGraph U}
    {G : SimpleGraph V} (f : U → V) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    {p : MvPolynomial U R} (hp : p ∈ H.edgeIdeal R) : rename f p ∈ G.edgeIdeal R := by
  refine (show H.edgeIdeal R ≤ Ideal.comap (rename f).toRingHom (G.edgeIdeal R) from ?_) hp
  rw [edgeIdeal_def, Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
  change rename f (X u * X v) ∈ G.edgeIdeal R; rw [map_mul, rename_X, rename_X]
  exact mul_X_mem_edgeIdeal_of_adj R (hf u v huv)

/-- An adjacency-preserving map `f : U → V` sends `(H.edgeIdeal R) ^ m * (Ideal.span {γ}) ^ t` into
`(G.edgeIdeal R) ^ m * (Ideal.span {rename f γ}) ^ t`. -/
lemma rename_mem_edgeIdeal_pow_mul_span_pow {U V R : Type*} [CommSemiring R]
    {H : SimpleGraph U} {G : SimpleGraph V} (f : U → V)
    (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) (γ : MvPolynomial U R) (m t : ℕ)
    {p : MvPolynomial U R} (hp : p ∈ (H.edgeIdeal R) ^ m * (Ideal.span {γ}) ^ t) :
    rename f p ∈ (G.edgeIdeal R) ^ m * (Ideal.span {rename f γ}) ^ t := by
  let φ := (rename (R := R) f).toRingHom
  have hspan : ∀ z ∈ Ideal.span ({γ} : Set (MvPolynomial U R)),
      φ z ∈ Ideal.span ({φ γ} : Set (MvPolynomial V R)) := fun z hz ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul]; exact Ideal.mem_span_singleton.mpr ⟨φ c, rfl⟩
  refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_)
    (fun a b ha hb ↦ by change φ (a + b) ∈ _; rw [map_add]; exact Ideal.add_mem _ ha hb)
  change φ (a * b) ∈ _; rw [map_mul]
  exact Ideal.mul_mem_mul (ringHom_mem_pow_of_mem φ (fun _ ↦ rename_mem_edgeIdeal f hf) m ha)
    (ringHom_mem_pow_of_mem φ hspan t hb)

/-- The `m`-th ordinary power of `symbolicPower I d` is contained in `symbolicPower I (d * m)`. -/
lemma symbolicPower_pow_le {R : Type*} [CommRing R] (I : Ideal R) (d : ℕ) :
    ∀ m : ℕ, (symbolicPower I d) ^ m ≤ symbolicPower I (d * m)
  | 0 => by rw [pow_zero, mul_zero, symbolicPower_zero, Ideal.one_eq_top]
  | m + 1 => by rw [pow_succ, Nat.mul_succ]; exact
      (Ideal.mul_mono (symbolicPower_pow_le I d m) le_rfl).trans (symbolicPower_mul_le I _ d)

/-- Any finite product `∏ i ∈ s, symbolicPower I (c i)` is contained in
`symbolicPower I (∑ i ∈ s, c i)`. -/
lemma finset_prod_symbolicPower_le {R ι : Type*} [CommRing R] (I : Ideal R)
    (s : Finset ι) (c : ι → ℕ) :
    (∏ i ∈ s, symbolicPower I (c i)) ≤ symbolicPower I (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => simp [Ideal.one_eq_top]
  | cons i t _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact
      (Ideal.mul_mono_right ih).trans (symbolicPower_mul_le I (c i) (∑ j ∈ t, c j))
end Preliminaries

section Bipartite

/-- Over a field `K` and a finite vertex type `V`, every symbolic power of the edge ideal of a
bipartite simple graph `G` coincides with the corresponding ordinary power:
$I(G)^{(k)} = I(G)^k$ for all $k \in \mathbb{N}$. -/
theorem symbolicPower_edgeIdeal_eq_pow_of_isBipartite {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) (k : ℕ) :
    symbolicPower (G.edgeIdeal K) k = (G.edgeIdeal K) ^ k := by
  classical
  cases nonempty_fintype V; refine le_antisymm ?_ (pow_le_symbolicPower (G.edgeIdeal K) k)
  rw [← (isMonomialIdeal_symbolicPower (isMonomialIdeal_edgeIdeal G) k).monomialUpperSet_subset_iff]
  intro a ha_mem; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha_mem ⊢; obtain ⟨col⟩ := hG
  let A : Finset V := Finset.univ.filter fun v ↦ col v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ col v = 1
  have hcol_or (v : V) : col v = 0 ∨ col v = 1 := match col v with
    | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl | ⟨_ + 2, hn⟩ => by omega
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ Fin.zero_ne_one (h0.symm.trans h1)
  have hAB_union : A ∪ B = Finset.univ := Finset.ext fun v ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    exact iff_of_true (hcol_or v) trivial
  have hadj_AB {u v : V} (huv : G.Adj u v) (hu : u ∈ A) : v ∈ B := (hcol_or v).elim
    (fun hv0 ↦ False.elim (col.valid huv (((Finset.mem_filter.mp hu).2).trans hv0.symm)))
    (fun hv1 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩)
  have hA_cov : G.IsVertexCover (A : Set V) := fun u v huv ↦
    (hcol_or u).elim (fun hu0 ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩)) fun hu1 ↦
      (hcol_or v).elim (fun hv0 ↦ Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩))
        fun hv1 ↦ False.elim (col.valid huv (hu1.trans hv1.symm))
  have ha_cov := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp ha_mem
  let cl (T : Finset V) : Finset (Σ _ : V, ℕ) := T.sigma fun v ↦ Finset.range (a v)
  have hcl_card (T : Finset V) : (cl T).card = ∑ v ∈ T, a v := by simp [cl]
  let X_A := {z // z ∈ cl A}
  have hcardX : Fintype.card X_A = ∑ v ∈ A, a v := (Fintype.card_coe (cl A)).trans (hcl_card A)
  have hkX : k ≤ Fintype.card X_A := hcardX ▸ ha_cov A hA_cov
  let d : ℕ := Fintype.card X_A - k; have hk_add_d : k + d = Fintype.card X_A := by omega
  let inL : (Σ _ : V, ℕ) ↪ (Σ _ : V, ℕ) ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
  let inR : Fin d ↪ (Σ _ : V, ℕ) ⊕ Fin d := ⟨Sum.inr, Sum.inr_injective⟩
  let N (x : X_A) : Finset ((Σ _ : V, ℕ) ⊕ Fin d) :=
    ((cl B).filter fun y ↦ G.Adj x.1.1 y.1).map inL ∪ Finset.univ.map inR
  have hHall : ∀ S : Finset X_A, S.card ≤ (S.biUnion N).card := fun S ↦ by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
    let S_A : Finset V := S.image fun x ↦ x.1.1
    have hSA_sub : S_A ⊆ A := fun _ hv ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_sigma.mp x.2).1
    have hScard : S.card ≤ ∑ v ∈ S_A, a v := by
      have hsub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ cl S_A := fun z hz ↦ by
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hxS, (Finset.mem_sigma.mp x.2).2⟩
      simpa [hcl_card] using Finset.card_le_card hsub
    let N_B : Finset V := B.filter fun w ↦ ∃ u ∈ S_A, G.Adj u w
    have hC_cov : G.IsVertexCover (((A \ S_A) ∪ N_B : Finset V) : Set V) := fun u v huv ↦ by
      rcases hA_cov huv with huA | hvA
      · by_cases huS : u ∈ S_A
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hadj_AB huv huA, u, huS, huv⟩)))
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨huA, huS⟩)))
      · by_cases hvS : v ∈ S_A
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hadj_AB huv.symm hvA, v, hvS, huv.symm⟩)))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hvA, hvS⟩)))
    have hcov_ineq : k ≤ (∑ v ∈ A \ S_A, a v) + ∑ w ∈ N_B, a w := by
      have hc := ha_cov ((A \ S_A) ∪ N_B) hC_cov
      rwa [Finset.sum_union (Disjoint.mono Finset.sdiff_subset (Finset.filter_subset _ B) hAB_disj)]
        at hc
    have hsplit_A : (∑ v ∈ A \ S_A, a v) + ∑ v ∈ S_A, a v = k + d := by
      rw [Finset.sum_sdiff hSA_sub, ← hcardX, hk_add_d]
    have hsub_bi : (cl N_B).map inL ∪ Finset.univ.map inR ⊆ S.biUnion N := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hzL | hzR
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hzL
        obtain ⟨hyN, hyi⟩ := Finset.mem_sigma.mp hy
        obtain ⟨hyB, u, huS, huw⟩ := Finset.mem_filter.mp hyN
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp huS
        have hy_cl : y ∈ cl B := Finset.mem_sigma.mpr ⟨hyB, hyi⟩
        exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_union_left _
          (Finset.mem_map_of_mem inL (Finset.mem_filter.mpr ⟨hy_cl, huw⟩))⟩
      · exact Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_union_right _ hzR⟩
    have hbi_ge : (∑ w ∈ N_B, a w) + d ≤ (S.biUnion N).card := by
      have hdisj : Disjoint ((cl N_B).map inL) (Finset.univ.map inR) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
          nomatch h
      simpa [Finset.card_union_of_disjoint hdisj, hcl_card] using Finset.card_le_card hsub_bi
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  let R_set : Finset X_A := Finset.univ.filter fun x ↦ ∃ r : Fin d, f x = Sum.inr r
  have hLR_sum : R_set.card + R_setᶜ.card = k + d :=
    (Finset.card_add_card_compl R_set).trans hk_add_d.symm
  have hR_le : R_set.card ≤ d := by
    choose r_of hr_of using fun x : R_set ↦ (Finset.mem_filter.mp x.2).2
    simpa using Fintype.card_le_of_injective r_of fun x₁ x₂ heq ↦
      Subtype.ext (hf_inj (by rw [hr_of x₁, hr_of x₂, heq]))
  obtain ⟨M, hML, hM_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ R_setᶜ.card)
  have hy_ex (x : X_A) (hx : x ∈ M) : ∃ y, f x = Sum.inl y := by
    rcases hfx : f x with y | r; · exact ⟨y, rfl⟩
    exact False.elim ((Finset.mem_compl.mp (hML hx))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, r, hfx⟩))
  choose yOf hyOf using fun x : M ↦ hy_ex x.1 x.2
  have hyOf_inj : Function.Injective yOf := fun x₁ x₂ heq ↦
    Subtype.ext (hf_inj (by rw [hyOf x₁, hyOf x₂, heq]))
  have hyOf_mem (x : M) : yOf x ∈ cl B ∧ G.Adj x.1.1.1 (yOf x).1 := by
    have hm := hf_mem x.1; rw [hyOf x] at hm
    rcases Finset.mem_union.mp hm with hmL | hmR
    · obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hmL
      cases Sum.inl.inj heq; exact Finset.mem_filter.mp hy
    · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hmR; nomatch heq
  have bound_side (p : {x // x ∈ M} → Σ _ : V, ℕ) (v : V) (hp : ∀ z, (p z).1 = v → (p z).2 < a v)
      (hinj_p : Function.Injective p) : (M.attach.filter fun z ↦ (p z).1 = v).card ≤ a v := by
    let F_v : Finset {x // x ∈ M} := M.attach.filter fun z ↦ (p z).1 = v
    have hsub : F_v.image (fun z ↦ (p z).2) ⊆ Finset.range (a v) := fun _ hi ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (hp z (Finset.mem_filter.mp hz).2)
    have hinj : (F_v : Set {x // x ∈ M}).InjOn (fun z ↦ (p z).2) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 : (p z₁).1 = v := (Finset.mem_filter.mp hz₁).2
      have h2 : (p z₂).1 = v := (Finset.mem_filter.mp hz₂).2
      exact hinj_p (Sigma.ext (h1.trans h2.symm) (heq_of_eq heq))
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (a v))
  have hexp_le : (∑ x ∈ M.attach,
      (Finsupp.single x.1.1.1 (1 : ℕ) + Finsupp.single (yOf x).1 (1 : ℕ))) ≤ a := fun v ↦ by
    rw [Finset.sum_apply']
    rcases Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ v) with hvA | hvB
    · have hsimp : ∑ x ∈ M.attach,
          (Finsupp.single x.1.1.1 (1 : ℕ) + Finsupp.single (yOf x).1 (1 : ℕ)) v =
          (M.attach.filter fun x ↦ x.1.1.1 = v).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hneB : (yOf x).1 ≠ v := fun h ↦
          Finset.disjoint_left.mp hAB_disj hvA (h ▸ (Finset.mem_sigma.mp (hyOf_mem x).1).1)
        simp [Finsupp.single_apply, hneB, eq_comm]
      rw [hsimp]; exact bound_side (fun z ↦ z.1.1) v
        (fun z h ↦ Finset.mem_range.mp (h ▸ (Finset.mem_sigma.mp z.1.2).2))
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    · have hsimp : ∑ x ∈ M.attach,
          (Finsupp.single x.1.1.1 (1 : ℕ) + Finsupp.single (yOf x).1 (1 : ℕ)) v =
          (M.attach.filter fun x ↦ (yOf x).1 = v).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hneA : x.1.1.1 ≠ v := fun h ↦
          Finset.disjoint_right.mp hAB_disj hvB (h ▸ (Finset.mem_sigma.mp x.1.2).1)
        simp [Finsupp.single_apply, hneA, eq_comm]
      rw [hsimp]; exact bound_side yOf v
        (fun z h ↦ Finset.mem_range.mp (h ▸ (Finset.mem_sigma.mp (hyOf_mem z).1).2)) hyOf_inj
  have hmem_pow := prod_edge_monomial_mem_pow (R := K) M.attach (fun x ↦ x.1.1.1)
    (fun x ↦ (yOf x).1) fun x _ ↦ (hyOf_mem x).2
  rw [Finset.card_attach, hM_card] at hmem_pow; exact monomial_one_mem_of_le hexp_le hmem_pow

/-- Formulation of `symbolicPower_edgeIdeal_eq_pow_of_isBipartite` in terms of `G.Colorable 2`. -/
theorem symbolicPower_edgeIdeal_eq_pow_of_colorable_two {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} (hG : G.Colorable 2) (k : ℕ) :
    symbolicPower (G.edgeIdeal K) k = (G.edgeIdeal K) ^ k :=
  symbolicPower_edgeIdeal_eq_pow_of_isBipartite hG k
end Bipartite

section UnicyclicOddCycle

/-- A simple graph `G` on `V` is unicyclic with odd cycle `c : Fin (2 * n + 1) ↪ V` (`1 ≤ n`) if `c`
maps cycle edges to edges of `G` and `G.deleteEdges {s(c 0, c 1)}` is a tree. -/
def IsUnicyclicWithOddCycle {V : Type*} (G : SimpleGraph V) (n : ℕ) (c : Fin (2 * n + 1) ↪ V) :
    Prop := 1 ≤ n ∧ (∀ i j, (cycleGraph (2 * n + 1)).Adj i j → G.Adj (c i) (c j)) ∧
      (G.deleteEdges {s(c 0, c 1)}).IsTree
/-- Definitional unfolding of `IsUnicyclicWithOddCycle`. -/
lemma isUnicyclicWithOddCycle_def {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (c : Fin (2 * n + 1) ↪ V) : IsUnicyclicWithOddCycle G n c =
      (1 ≤ n ∧ (∀ i j, (cycleGraph (2 * n + 1)).Adj i j → G.Adj (c i) (c j)) ∧
        (G.deleteEdges {s(c 0, c 1)}).IsTree) := rfl
/-- Characterization of `IsUnicyclicWithOddCycle`. -/
@[simp, grind =]
theorem isUnicyclicWithOddCycle_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} : IsUnicyclicWithOddCycle G n c ↔
      1 ≤ n ∧ (∀ i j, (cycleGraph (2 * n + 1)).Adj i j → G.Adj (c i) (c j)) ∧
        (G.deleteEdges {s(c 0, c 1)}).IsTree := Iff.rfl
private lemma fin_one_val_odd {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (2 * n + 1)).val = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)
private lemma fin_two_eq_one_add_one {n : ℕ} (hn : 1 ≤ n) : (2 : Fin (2 * n + 1)) = 1 + 1 :=
  Fin.ext (by rw [Fin.val_add, fin_one_val_odd hn]; change 2 % (2 * n + 1) = (1 + 1) % _; rfl)
private lemma val_nsmul_one_odd (n k : ℕ) : (k • (1 : Fin (2 * n + 1))).val = k % (2 * n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, Fin.val_add, ih]; rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [fin_one_val_odd (Nat.one_le_iff_ne_zero.mpr hn0), Nat.mod_add_mod]
private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj i (i + 1) :=
  cycleGraph_adj'.mpr (Or.inr (by rw [add_sub_cancel_left]; exact fin_one_val_odd hn))
private lemma cycleGraph_neighbors {n : ℕ} (hn : 1 ≤ n) {x y : Fin (2 * n + 1)}
    (hadj : (cycleGraph (2 * n + 1)).Adj x y) : y = x - 1 ∨ y = x + 1 := by
  have h1v := fin_one_val_odd hn; exact (cycleGraph_adj'.mp hadj).elim
    (fun h1 ↦ Or.inl ((sub_sub_cancel x y).symm.trans (by rw [Fin.ext (h1.trans h1v.symm)])))
    (fun h2 ↦ Or.inr ((add_sub_cancel x y).symm.trans (by rw [Fin.ext (h2.trans h1v.symm)])))
/-- Every finite graph satisfying `IsUnicyclicWithOddCycle G n c` is unicyclic
(`SimpleGraph.IsUnicyclic`). -/
theorem IsUnicyclicWithOddCycle.isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {c : Fin (2 * n + 1) ↪ V}
    (hG : IsUnicyclicWithOddCycle G n c) : G.IsUnicyclic := by
  classical
  obtain ⟨hn, hc_adj, htree⟩ := hG
  have hG_adj : G.Adj (c 0) (c 1) := hc_adj 0 1 (by simpa using cycleGraph_adj_add_one hn 0)
  have _ : Nonempty V := htree.connected.nonempty
  refine SimpleGraph.isUnicyclic_iff.mpr
    ⟨⟨htree.connected.preconnected.mono (SimpleGraph.deleteEdges_le _)⟩, ?_⟩
  have hcard_tree := htree.card_edgeFinset
  have hmem : s(c 0, c 1) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hG_adj
  have hdel : (G.deleteEdges {s(c 0, c 1)}).edgeFinset = G.edgeFinset.erase s(c 0, c 1) := by
    ext e; simp [SimpleGraph.mem_edgeFinset, and_comm]
  rw [hdel, Finset.card_erase_add_one hmem] at hcard_tree
  exact hcard_tree
/-- The model odd cycle `SimpleGraph.cycleGraph (2 * n + 1)` (`1 ≤ n`) is unicyclic with odd cycle
given by the identity embedding. -/
theorem isUnicyclicWithOddCycle_cycleGraph {n : ℕ} (hn : 1 ≤ n) :
    IsUnicyclicWithOddCycle (cycleGraph (2 * n + 1)) n (Function.Embedding.refl _) := by
  refine ⟨hn, fun _ _ h ↦ h, ?_⟩
  let e : Fin (2 * n + 1) ≃ Fin (2 * n + 1) := Equiv.addRight 1; have h1_val := fin_one_val_odd hn
  have he_val (i : Fin (2 * n + 1)) : (e i).val = if i.val = 2 * n then 0 else i.val + 1 := by
    change ((i + 1 : Fin (2 * n + 1))).val = _; rw [Fin.val_add, h1_val]
    split_ifs with hi; · rw [hi]; exact Nat.mod_self (2 * n + 1)
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hstep (i j : Fin (2 * n + 1)) :
      ((e j - e i).val = 1 ∧ s(e i, e j) ≠ s((0 : Fin (2 * n + 1)), 1)) ↔ i.val + 1 = j.val := by
    rw [show e j - e i = j - i from add_sub_add_right_eq_sub j i 1]
    refine ⟨fun ⟨hd, hne01⟩ ↦ ?_, fun hij ↦ ⟨?_, fun heq01 ↦ ?_⟩⟩
    · by_cases hle : i.val ≤ j.val; · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at hd; omega
      push Not at hle; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hle)] at hd
      have hij : i.val = 2 * n ∧ j.val = 0 := by have := i.isLt; omega
      have hei : e i = 0 := Fin.ext (by rw [he_val, ite_eq_left hij.1, Fin.val_zero])
      have hej : e j = 1 := Fin.ext (by rw [he_val, ite_eq_right (by omega), hij.2, h1_val])
      exact False.elim (hne01 (hei ▸ hej ▸ rfl))
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · have hei_val : (e i).val = i.val + 1 := by
        rw [he_val, ite_eq_right (by have := j.isLt; omega)]
      rcases Sym2.eq_iff.mp heq01 with ⟨hei0, _⟩ | ⟨hei1, hej0⟩
      · have h0 := congrArg Fin.val hei0; rw [Fin.val_zero] at h0; omega
      · have h1 := congrArg Fin.val hei1; rw [h1_val] at h1
        have hej_val : (e j).val = 2 := by rw [he_val, ite_eq_right (by omega)]; omega
        have h0 := congrArg Fin.val hej0; rw [Fin.val_zero] at h0; omega
  let iso : pathGraph (2 * n + 1) ≃g (cycleGraph (2 * n + 1)).deleteEdges {s(0, 1)} :=
    { toEquiv := e, map_rel_iff' := by
        intro i j; rw [deleteEdges_adj, cycleGraph_adj', pathGraph_adj, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hnot⟩ ↦ h.elim
            (fun h1 ↦ Or.inr ((hstep j i).mp ⟨h1, fun hs ↦ hnot (Sym2.eq_swap.trans hs)⟩))
            (fun h2 ↦ Or.inl ((hstep i j).mp ⟨h2, hnot⟩)),
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inr ((hstep i j).mpr h1).1, ((hstep i j).mpr h1).2⟩)
            (fun h2 ↦ ⟨Or.inl ((hstep j i).mpr h2).1,
              fun hs ↦ ((hstep j i).mpr h2).2 (Sym2.eq_swap.trans hs)⟩)⟩ }
  exact iso.isTree_iff.mp (isTree_pathGraph_add_one (2 * n))
private lemma card_indepSet_cycleGraph_le {n : ℕ} (hn : 1 ≤ n) {J : Finset (Fin (2 * n + 1))}
    (hJ : (cycleGraph (2 * n + 1)).IsIndepSet (J : Set (Fin (2 * n + 1)))) :
    J.card ≤ n := by
  let shift : Fin (2 * n + 1) ↪ Fin (2 * n + 1) := ⟨fun x ↦ x + 1, add_left_injective 1⟩
  have hdisj : Disjoint J (J.map shift) := Finset.disjoint_left.mpr fun _ hyJ hyS ↦ by
    obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.mp hyS
    have hadj := cycleGraph_adj_add_one hn x; exact hJ hxJ hyJ hadj.ne hadj
  have hcard := Finset.card_le_card (Finset.subset_univ (J ∪ J.map shift))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    at hcard; omega
private lemma card_vertexCover_cycleGraph_ge {n : ℕ} (hn : 1 ≤ n) {C : Finset (Fin (2 * n + 1))}
    (hC : (cycleGraph (2 * n + 1)).IsVertexCover (C : Set (Fin (2 * n + 1)))) :
    n + 1 ≤ C.card := by
  have hind : (cycleGraph (2 * n + 1)).IsIndepSet ((Cᶜ : Finset _) : Set _) := by
    rw [Finset.coe_compl]; exact isIndepSet_compl_iff_isVertexCover.mpr hC
  have hle := card_indepSet_cycleGraph_le hn hind
  have htot := Finset.card_add_card_compl C; rw [Fintype.card_fin] at htot; omega
private lemma cycleProd_mem_symbolicPower_of_oddCycle_embedding {V K : Type*} [Field K]
    [Finite V] {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n + 1) ↪ V)
    (hc : ∀ i j, (cycleGraph (2 * n + 1)).Adj i j → G.Adj (c i) (c j)) :
    (∏ i : Fin (2 * n + 1), (X (c i) : MvPolynomial V K)) ∈
      symbolicPower (G.edgeIdeal K) (n + 1) := by
  classical
  rw [prod_X_eq_monomial_sum_single, monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro C hC
  let C₀ : Finset (Fin (2 * n + 1)) := Finset.univ.filter fun i ↦ c i ∈ C
  have hC₀_cov : (cycleGraph (2 * n + 1)).IsVertexCover (C₀ : Set _) :=
    fun i j hij ↦ (hC (hc i j hij)).imp
      (fun hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      (fun hj ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  have hsub : C₀.map c ⊆ C := fun _ hv ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv; exact (Finset.mem_filter.mp hi).2
  calc n + 1 ≤ C₀.card := card_vertexCover_cycleGraph_ge hn hC₀_cov
    _ = ∑ i ∈ C₀, (∑ j : Fin (2 * n + 1), Finsupp.single (c j) (1 : ℕ)) (c i) := by
      simp [sum_univ_single_apply c]
    _ = ∑ v ∈ C₀.map c, (∑ j : Fin (2 * n + 1), Finsupp.single (c j) (1 : ℕ)) v :=
      (Finset.sum_map C₀ c _).symm
    _ ≤ ∑ v ∈ C, (∑ j : Fin (2 * n + 1), Finsupp.single (c j) (1 : ℕ)) v :=
      Finset.sum_le_sum_of_subset hsub

/-- For any odd-cycle embedding `c : Fin (2 * n + 1) ↪ V` (`1 ≤ n`) into a finite graph `G` over a
field `K`, `(Ideal.span {∏ i, X (c i)}) ^ k ≤ symbolicPower (G.edgeIdeal K) (k * (n + 1))`. -/
lemma span_cycleProd_pow_le_symbolicPower {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n + 1) ↪ V)
    (hc : ∀ i j, (cycleGraph (2 * n + 1)).Adj i j → G.Adj (c i) (c j)) (k : ℕ) :
    (Ideal.span {∏ i : Fin (2 * n + 1), (X (c i) : MvPolynomial V K)}) ^ k ≤
      symbolicPower (G.edgeIdeal K) (k * (n + 1)) := by
  rw [mul_comm k (n + 1)]
  exact (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (cycleProd_mem_symbolicPower_of_oddCycle_embedding hn c hc))) k).trans
    (symbolicPower_pow_le (G.edgeIdeal K) (n + 1) k)
private lemma isBipartite_cycleGraph_induce_ne {n : ℕ} (i₀ : Fin (2 * n + 1)) :
    ((cycleGraph (2 * n + 1)).induce ({i₀}ᶜ : Set (Fin (2 * n + 1)))).IsBipartite := by
  let U : Set (Fin (2 * n + 1)) := {i₀}ᶜ
  have hnonzero (x : U) : (x.1 - i₀).val ≠ 0 := (fun h0 ↦ x.2 (sub_eq_zero.mp (Fin.ext h0)))
  let hom : (cycleGraph (2 * n + 1)).induce U →g pathGraph (2 * n + 1) :=
    { toFun := fun x ↦ x.1 - i₀
      map_rel' := by
        intro x y hxy; rw [induce_adj, cycleGraph_adj'] at hxy; rw [pathGraph_adj]
        have key {a b : Fin (2 * n + 1)} (ha : a.val ≠ 0) (hd : (a - b).val = 1) :
            b.val + 1 = a.val := by
          by_cases hle : b.val ≤ a.val; · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at hd; omega
          push Not at hle; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hle)] at hd
          have := b.isLt; omega
        exact hxy.elim
          (fun h1 ↦ Or.inr (key (hnonzero x) ((sub_sub_sub_cancel_right x.1 y.1 i₀).symm ▸ h1)))
          (fun h2 ↦ Or.inl (key (hnonzero y) ((sub_sub_sub_cancel_right y.1 x.1 i₀).symm ▸ h2))) }
  exact Colorable.of_hom hom (isTree_pathGraph_add_one (2 * n)).isBipartite
private lemma monomial_mem_pow_cycleGraph_of_exists_zero {K : Type*} [Field K] {n s : ℕ}
    {a : Fin (2 * n + 1) →₀ ℕ} (ha : monomial a (1 : K) ∈
      symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) s)
    {i₀ : Fin (2 * n + 1)} (hi₀ : a i₀ = 0) :
    monomial a (1 : K) ∈ ((cycleGraph (2 * n + 1)).edgeIdeal K) ^ s := by
  let U : Set (Fin (2 * n + 1)) := {i₀}ᶜ
  let a' : U →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ a x.1
  have ha' := induce_compl_monomial_mem_symbolicPower hi₀ (fun _ _ ↦ Or.inl rfl) ha
  rw [symbolicPower_edgeIdeal_eq_pow_of_isBipartite (isBipartite_cycleGraph_induce_ne i₀) s] at ha'
  have hren := ringHom_mem_pow_of_mem (rename (R := K) (Subtype.val : U → _)).toRingHom
    (fun _ ↦ rename_mem_edgeIdeal Subtype.val fun _ _ h ↦ h) s ha'
  change rename Subtype.val (monomial a' (1 : K)) ∈ _ at hren; rw [rename_monomial] at hren
  have hmap : a'.mapDomain (Subtype.val : U → Fin (2 * n + 1)) = a := Finsupp.ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [hi₀, Finsupp.mapDomain_of_notMem_range]; rintro ⟨x, hx⟩; exact x.2 hx
    · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective a' ⟨i, hi⟩
  rwa [hmap] at hren
private lemma card_filter_even_range : ∀ k : ℕ, ((Finset.range k).filter Even).card = (k + 1) / 2
  | 0 => by simp
  | k + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]; split_ifs with hk
    · rw [Finset.card_insert_of_notMem (by simp), card_filter_even_range k]
      obtain ⟨m, rfl⟩ := hk; omega
    · rw [card_filter_even_range k]; rw [Nat.not_even_iff_odd] at hk; obtain ⟨m, rfl⟩ := hk; omega
private lemma max_indep_score_card_eq_n {n : ℕ} (hn : 1 ≤ n) {a : Fin (2 * n + 1) →₀ ℕ}
    (hpos : ∀ i, 1 ≤ a i) {α : ℕ}
    (hα_max : ∀ J : Finset (Fin (2 * n + 1)),
      (cycleGraph (2 * n + 1)).IsIndepSet (J : Set _) → ∑ x ∈ J, a x ≤ α)
    (hex_Je : ∀ i : Fin (2 * n + 1), ∃ J : Finset (Fin (2 * n + 1)),
      (cycleGraph (2 * n + 1)).IsIndepSet (J : Set _) ∧ (∑ x ∈ J, a x) = α ∧ i ∉ J ∧ i + 1 ∉ J)
    {J_star : Finset (Fin (2 * n + 1))}
    (hJ_star_ind : (cycleGraph (2 * n + 1)).IsIndepSet (J_star : Set _))
    (hf_max : ∀ J : Finset (Fin (2 * n + 1)), (cycleGraph (2 * n + 1)).IsIndepSet (J : Set _) →
      (∑ x ∈ J, a x) + (n - J.card) ≤ (∑ x ∈ J_star, a x) + (n - J_star.card))
    (hcard_max : ∀ J : Finset (Fin (2 * n + 1)), (cycleGraph (2 * n + 1)).IsIndepSet (J : Set _) →
      (∑ x ∈ J_star, a x) + (n - J_star.card) ≤ (∑ x ∈ J, a x) + (n - J.card) →
      J.card ≤ J_star.card) : J_star.card = n := by
  classical
  let G₀ := cycleGraph (2 * n + 1); let f_val (J : Finset _) : ℕ := (∑ x ∈ J, a x) + (n - J.card)
  have h2_fin := fin_two_eq_one_add_one hn; by_contra hne_n
  have hr_lt : J_star.card < n := lt_of_le_of_ne (card_indepSet_cycleGraph_le hn hJ_star_ind) hne_n
  have hmax_indep (v : Fin (2 * n + 1)) (hv : v ∉ J_star) :
      ¬ G₀.IsIndepSet ((insert v J_star : Finset _) : Set _) := fun hins ↦ by
    have hf_ins : f_val J_star ≤ f_val (insert v J_star) := by
      dsimp only [f_val]; rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
      have := hpos v; omega
    have hle_c := hcard_max (insert v J_star) hins hf_ins
    rw [Finset.card_insert_of_notMem hv] at hle_c; omega
  obtain ⟨x₀, hx₀_star⟩ : J_star.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hmax_indep 0 (by simp [hemp]) (by simp [hemp])
  obtain ⟨u, hu_mem, hu1_not, hu2_not⟩ : ∃ u ∈ J_star, u + 1 ∉ J_star ∧ u + 2 ∉ J_star := by
    by_contra hno; push Not at hno
    have hstep2 (z : Fin (2 * n + 1)) (hz : z ∈ J_star) : z + 2 ∈ J_star := hno z hz fun hz1 ↦
      hJ_star_ind hz hz1 (cycleGraph_adj_add_one hn z).ne (cycleGraph_adj_add_one hn z)
    have horb (m : ℕ) : x₀ + m • (2 : Fin (2 * n + 1)) ∈ J_star := by
      induction m with
      | zero => simpa using hx₀_star
      | succ m ih => rw [succ_nsmul, ← add_assoc]; exact hstep2 _ ih
    have hm1 : (n + 1) • (2 : Fin (2 * n + 1)) = 1 := Fin.ext (by
      rw [h2_fin, ← two_nsmul, ← mul_nsmul', val_nsmul_one_odd, fin_one_val_odd hn,
        show (n + 1) * 2 = (2 * n + 1) + 1 by ring, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)])
    exact hJ_star_ind hx₀_star (hm1 ▸ horb (n + 1))
      (cycleGraph_adj_add_one hn x₀).ne (cycleGraph_adj_add_one hn x₀)
  obtain ⟨J_e, hJe_ind, hJ_e_sum, hu_not_Je, hu1_not_Je⟩ := hex_Je u
  let p_seq : ℕ → Fin (2 * n + 1) := fun t ↦ u - t • (1 : Fin (2 * n + 1))
  have hp_zero : p_seq 0 = u := by simp [p_seq]
  have hp_succ (t : ℕ) : p_seq (t + 1) = p_seq t - 1 := by
    dsimp only [p_seq]; rw [succ_nsmul]; abel
  have hp_adj (t : ℕ) : G₀.Adj (p_seq t) (p_seq (t + 1)) := by
    have h := cycleGraph_adj_add_one hn (p_seq (t + 1))
    rw [hp_succ, sub_add_cancel] at h; rw [hp_succ]; exact h.symm
  have hp_2n : p_seq (2 * n) = u + 1 := by
    have h0 : (2 * n + 1) • (1 : Fin (2 * n + 1)) = 0 :=
      Fin.ext (by rw [val_nsmul_one_odd, Nat.mod_self, Fin.val_zero])
    rw [succ_nsmul] at h0; have h2n := add_right_cancel (b := 1) (h0.trans (neg_add_cancel 1).symm)
    dsimp only [p_seq]; rw [h2n, sub_neg_eq_add]
  have hp_2n_sub1 : p_seq (2 * n - 1) = u + 2 := by
    have h := congrArg (· + 1) (hp_succ (2 * n - 1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), hp_2n, sub_add_cancel] at h
    rw [h2_fin]; exact h.symm.trans (by abel)
  have hp_inj {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ 2 * n) (ht₂ : t₂ ≤ 2 * n) (heq : p_seq t₁ = p_seq t₂) :
      t₁ = t₂ := by
    have hsub := congrArg (fun z ↦ u - z) heq; dsimp only [p_seq] at hsub
    rw [sub_sub_cancel, sub_sub_cancel] at hsub; have hv := congrArg Fin.val hsub
    rwa [val_nsmul_one_odd, val_nsmul_one_odd, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
  let D := symmDiff J_star J_e
  have hp0_D : p_seq 0 ∈ D := by
    rw [hp_zero, Finset.mem_symmDiff]; exact Or.inl ⟨hu_mem, hu_not_Je⟩
  have hp2n_notD : p_seq (2 * n) ∉ D := by
    rw [hp_2n, Finset.mem_symmDiff]; push Not
    exact ⟨fun h ↦ False.elim (hu1_not h), fun h ↦ False.elim (hu1_not_Je h)⟩
  have hex_notD : ∃ t : ℕ, p_seq t ∉ D := ⟨2 * n, hp2n_notD⟩; let k := Nat.find hex_notD
  have hk_notD : p_seq k ∉ D := Nat.find_spec hex_notD
  have hk_le_2n : k ≤ 2 * n := Nat.find_min' hex_notD hp2n_notD
  have hk_min {t : ℕ} (ht : t < k) : p_seq t ∈ D := not_not.mp (Nat.find_min hex_notD ht)
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ hk_notD (hk0 ▸ hp0_D)
  have halt : ∀ t < k, (Even t → p_seq t ∈ J_star ∧ p_seq t ∉ J_e) ∧
      (¬ Even t → p_seq t ∈ J_e ∧ p_seq t ∉ J_star) := by
    intro t; induction t with
    | zero => exact fun _ ↦
        ⟨fun _ ↦ hp_zero ▸ ⟨hu_mem, hu_not_Je⟩, fun hne ↦ False.elim (hne Even.zero)⟩
    | succ t ih =>
      intro ht_succ; obtain ⟨ih_ev, ih_odd⟩ := ih (by omega)
      have ht_D := Finset.mem_symmDiff.mp (hk_min ht_succ); have hadj := hp_adj t
      by_cases hev : Even t
      · exact ⟨fun h ↦ False.elim ((by simp [Nat.even_add_one, hev] : ¬ Even (t + 1)) h),
          fun _ ↦ ht_D.elim (fun h ↦ False.elim (hJ_star_ind (ih_ev hev).1 h.1 hadj.ne hadj)) id⟩
      · exact ⟨fun _ ↦ ht_D.elim id (fun h ↦ False.elim (hJe_ind (ih_odd hev).1 h.1 hadj.ne hadj)),
          fun h ↦ False.elim (h (by simp [Nat.even_add_one, hev]))⟩
  have hpk_neither : p_seq k ∉ J_star ∧ p_seq k ∉ J_e := by
    have hadj_k : G₀.Adj (p_seq (k - 1)) (p_seq k) := by
      have := hp_adj (k - 1); rwa [Nat.sub_add_cancel hk_pos] at this
    refine ⟨fun hm1 ↦ ?_, fun hm2 ↦ ?_⟩
    · by_cases hm2 : p_seq k ∈ J_e
      · exact (em (Even (k - 1))).elim
          (fun hev ↦ hJ_star_ind ((halt (k - 1) (by omega)).1 hev).1 hm1 hadj_k.ne hadj_k)
          (fun hod ↦ hJe_ind ((halt (k - 1) (by omega)).2 hod).1 hm2 hadj_k.ne hadj_k)
      · exact hk_notD (Finset.mem_symmDiff.mpr (Or.inl ⟨hm1, hm2⟩))
    · by_cases hm1 : p_seq k ∈ J_star
      · exact (em (Even (k - 1))).elim
          (fun hev ↦ hJ_star_ind ((halt (k - 1) (by omega)).1 hev).1 hm1 hadj_k.ne hadj_k)
          (fun hod ↦ hJe_ind ((halt (k - 1) (by omega)).2 hod).1 hm2 hadj_k.ne hadj_k)
      · exact hk_notD (Finset.mem_symmDiff.mpr (Or.inr ⟨hm2, hm1⟩))
  let S : Finset (Fin (2 * n + 1)) := (Finset.range k).image p_seq
  have hp_injOn_k : ((Finset.range k : Finset ℕ) : Set ℕ).InjOn p_seq := fun _ ht₁ _ ht₂ heq ↦
    hp_inj (by have := Finset.mem_range.mp (Finset.mem_coe.mp ht₁); omega)
      (by have := Finset.mem_range.mp (Finset.mem_coe.mp ht₂); omega) heq
  have hJS_card : (J_star ∩ S).card = (k + 1) / 2 := by
    have heq : J_star ∩ S = ((Finset.range k).filter Even).image p_seq := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨hxJ, t, htk, hpt⟩ ↦
          ⟨t, ⟨htk, not_not.mp fun hodd ↦ ((halt t htk).2 hodd).2 (hpt ▸ hxJ)⟩, hpt⟩,
        fun ⟨t, ⟨htk, hev⟩, hpt⟩ ↦ ⟨hpt ▸ ((halt t htk).1 hev).1, t, htk, hpt⟩⟩
    rw [heq, Finset.card_image_of_injOn
      (hp_injOn_k.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      card_filter_even_range k]
  have hS_card : S.card = k := (Finset.card_image_of_injOn hp_injOn_k).trans (Finset.card_range k)
  have hSJ_card : (S \ J_star).card = k / 2 := by
    have := Finset.card_sdiff_add_card_inter S J_star
    rw [Finset.inter_comm, hJS_card, hS_card] at this; omega
  have hJS_le_r : (k + 1) / 2 ≤ J_star.card :=
    hJS_card ▸ Finset.card_le_card Finset.inter_subset_left
  have hk_le_2n_sub2 : k ≤ 2 * n - 2 := by omega
  have hS_sub_D : S ⊆ D := fun _ hx ↦ by
    obtain ⟨t, htk, rfl⟩ := Finset.mem_image.mp hx; exact hk_min (Finset.mem_range.mp htk)
  let A' := symmDiff J_star S; let B' := symmDiff J_e S
  have hmem_A' (x : Fin (2 * n + 1)) : x ∈ A' ↔ (x ∈ S ∧ x ∈ J_e) ∨ (x ∉ S ∧ x ∈ J_star) := by
    dsimp only [A']; rw [Finset.mem_symmDiff]; by_cases hxS : x ∈ S
    · rcases Finset.mem_symmDiff.mp (hS_sub_D hxS) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hxS, h1, h2]
    · simp [hxS]
  have hmem_B' (x : Fin (2 * n + 1)) : x ∈ B' ↔ (x ∈ S ∧ x ∈ J_star) ∨ (x ∉ S ∧ x ∈ J_e) := by
    dsimp only [B']; rw [Finset.mem_symmDiff]; by_cases hxS : x ∈ S
    · rcases Finset.mem_symmDiff.mp (hS_sub_D hxS) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hxS, h1, h2]
    · simp [hxS]
  have hpt_nbr {t : ℕ} (ht : t < k) {y : Fin (2 * n + 1)} (hadj : G₀.Adj (p_seq t) y)
      (hy_notS : y ∉ S) : (t = 0 ∧ y = u + 1) ∨ y = p_seq k := by
    rcases cycleGraph_neighbors hn hadj with hy_sub | hy_add
    · have hy_succ : y = p_seq (t + 1) := by rw [hp_succ, hy_sub]
      by_cases htk1 : t + 1 < k
      · exact False.elim
          (hy_notS (hy_succ ▸ Finset.mem_image_of_mem p_seq (Finset.mem_range.mpr htk1)))
      · exact Or.inr ((by omega : t + 1 = k) ▸ hy_succ)
    · rcases t with _ | t'
      · rw [hp_zero] at hy_add; exact Or.inl ⟨rfl, hy_add⟩
      · have hy_pred : y = p_seq t' := by rw [hp_succ] at hy_add; rw [hy_add, sub_add_cancel]
        exact False.elim
          (hy_notS (hy_pred ▸ Finset.mem_image_of_mem p_seq (Finset.mem_range.mpr (by omega))))
  have mk_ind {P Q R_s : Finset (Fin (2 * n + 1))} (hP : G₀.IsIndepSet (P : Set _))
      (hQ : G₀.IsIndepSet (Q : Set _)) (hmem : ∀ x, x ∈ R_s ↔ (x ∈ S ∧ x ∈ P) ∨ (x ∉ S ∧ x ∈ Q))
      (h0 : u ∉ P ∨ u + 1 ∉ Q) (hk_Q : p_seq k ∉ Q) : G₀.IsIndepSet (R_s : Set _) :=
    fun x hx y hy hxy hadj ↦ by
      rcases (hmem x).mp (Finset.mem_coe.mp hx) with ⟨hxS, hxP⟩ | ⟨hx_nS, hxQ⟩ <;>
        rcases (hmem y).mp (Finset.mem_coe.mp hy) with ⟨hyS, hyP⟩ | ⟨hy_nS, hyQ⟩
      · exact hP hxP hyP hxy hadj
      · obtain ⟨t, htk, rfl⟩ := Finset.mem_image.mp hxS
        rcases hpt_nbr (Finset.mem_range.mp htk) hadj hy_nS with ⟨rfl, rfl⟩ | rfl
        · rw [hp_zero] at hxP; exact h0.elim (· hxP) (· hyQ)
        · exact hk_Q hyQ
      · obtain ⟨t, htk, rfl⟩ := Finset.mem_image.mp hyS
        rcases hpt_nbr (Finset.mem_range.mp htk) hadj.symm hx_nS with ⟨rfl, rfl⟩ | rfl
        · rw [hp_zero] at hyP; exact h0.elim (· hyP) (· hxQ)
        · exact hk_Q hxQ
      · exact hQ hxQ hyQ hxy hadj
  have hA'_ind := mk_ind hJe_ind hJ_star_ind hmem_A' (Or.inl hu_not_Je) hpk_neither.1
  have hB'_ind := mk_ind hJ_star_ind hJe_ind hmem_B' (Or.inr hu1_not_Je) hpk_neither.2
  have hind_sum (g : Fin (2 * n + 1) → ℕ) :
      (∑ x ∈ A', g x) + (∑ x ∈ B', g x) = (∑ x ∈ J_star, g x) + (∑ x ∈ J_e, g x) := by
    have hrew (T : Finset (Fin (2 * n + 1))) :
        ∑ x ∈ T, g x = ∑ x : Fin (2 * n + 1), if x ∈ T then g x else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrew A', hrew B', hrew J_star, hrew J_e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; have hA := hmem_A' x; have hB := hmem_B' x
    by_cases hxS : x ∈ S
    · rcases Finset.mem_symmDiff.mp (hS_sub_D hxS) with ⟨hxJ, hxJe⟩ | ⟨hxJe, hxJ⟩ <;>
        simp [hA, hB, hxS, hxJ, hxJe, add_comm]
    · simp [hA, hB, hxS]
  have hsum_AB := hind_sum a
  have hcard_AB : A'.card + B'.card = J_star.card + J_e.card := by simpa using hind_sum (fun _ ↦ 1)
  have hA'_card_eq : A'.card + (k + 1) / 2 = J_star.card + k / 2 := by
    have h1 : A'.card = (J_star \ S).card + (S \ J_star).card := by
      dsimp only [A']; rw [Finset.symmDiff_def, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)]
    have h2 := Finset.card_sdiff_add_card_inter J_star S
    rw [hJS_card] at h2; rw [hSJ_card] at h1; omega
  have hcA' := card_indepSet_cycleGraph_le hn hA'_ind
  have hcB' := card_indepSet_cycleGraph_le hn hB'_ind
  have hcJe := card_indepSet_cycleGraph_le hn hJe_ind
  have hsumB'_le : ∑ x ∈ B', a x ≤ α := hα_max B' hB'_ind
  have hf_sum : f_val A' + f_val B' = f_val J_star + f_val J_e := by dsimp only [f_val]; omega
  by_cases hev_k : Even k
  · obtain ⟨m, hm⟩ := hev_k; have hcardA'_eq : A'.card = J_star.card := (by omega)
    have hcardB'_eq : B'.card = J_e.card := (by omega)
    have hfB'_le : f_val B' ≤ f_val J_e := (by dsimp only [f_val]; rw [hcardB'_eq, hJ_e_sum]; omega)
    have hfA'_ge : f_val J_star ≤ f_val A' := (by omega)
    have not_A'_of {z : Fin (2 * n + 1)} (hzJ : z ∉ J_star) {t₀ : ℕ} (ht₀_le : t₀ ≤ 2 * n)
        (hk_lt : k ≤ t₀) (hp_z : p_seq t₀ = z) : z ∉ A' := fun hz ↦
      ((hmem_A' z).mp hz).elim (fun ⟨hS, _⟩ ↦ by
          obtain ⟨t, htk, hpt⟩ := Finset.mem_image.mp hS
          have ht_lt : t < t₀ := (Finset.mem_range.mp htk).trans_le hk_lt
          exact ne_of_lt ht_lt (hp_inj (ht_lt.le.trans ht₀_le) ht₀_le (hpt.trans hp_z.symm)))
        (fun ⟨_, hJ⟩ ↦ hzJ hJ)
    have hu1_not_A' := not_A'_of hu1_not le_rfl (by omega) hp_2n
    have hu2_not_A' := not_A'_of hu2_not (by omega) (by omega) hp_2n_sub1
    have hu_not_A' : u ∉ A' := fun h ↦ ((hmem_A' u).mp h).elim (fun ⟨_, hJe⟩ ↦ hu_not_Je hJe)
      (fun ⟨hnS, _⟩ ↦ hnS (hp_zero ▸ Finset.mem_image_of_mem p_seq (Finset.mem_range.mpr hk_pos)))
    have hadd11 : u + 1 + 1 = u + 2 := (by rw [h2_fin]; abel)
    have hnot_adj_u1 {y : Fin (2 * n + 1)} (hyA : y ∈ A') (hadj : G₀.Adj (u + 1) y) : False := by
      rcases cycleGraph_neighbors hn hadj with hsub | hadd
      · rw [add_sub_cancel_right] at hsub; exact hu_not_A' (hsub ▸ hyA)
      · rw [hadd11] at hadd; exact hu2_not_A' (hadd ▸ hyA)
    have hins_ind : G₀.IsIndepSet ((insert (u + 1) A' : Finset _) : Set _) :=
      fun x hx y hy hxy hadj ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxA <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyA
        · exact hxy rfl
        · exact hnot_adj_u1 hyA hadj
        · exact hnot_adj_u1 hxA hadj.symm
        · exact hA'_ind hxA hyA hxy hadj
    have hf_ins_ge : f_val J_star ≤ f_val (insert (u + 1) A') := hfA'_ge.trans (by
      dsimp only [f_val]
      rw [Finset.sum_insert hu1_not_A', Finset.card_insert_of_notMem hu1_not_A', hcardA'_eq]
      have := hpos (u + 1); omega)
    have hle_c := hcard_max (insert (u + 1) A') hins_ind hf_ins_ge
    rw [Finset.card_insert_of_notMem hu1_not_A', hcardA'_eq] at hle_c; omega
  · rw [Nat.not_even_iff_odd] at hev_k; obtain ⟨m, hm⟩ := hev_k
    have hcardB'_eq : B'.card = J_e.card + 1 := (by omega)
    have hfB'_lt : f_val B' + 1 ≤ f_val J_e := by
      dsimp only [f_val]; rw [hcardB'_eq, hJ_e_sum]; omega
    have hle_f := hf_max A' hA'_ind; omega
private lemma cycleGraph_dichotomy_of_pos {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {s : ℕ} (hs : 1 ≤ s) {a : Fin (2 * n + 1) →₀ ℕ} (hpos : ∀ i, 1 ≤ a i)
    (ha : monomial a (1 : K) ∈ symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) s) :
    (∃ i : Fin (2 * n + 1), monomial (a - (Finsupp.single i 1 + Finsupp.single (i + 1) 1)) (1 : K) ∈
        symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) (s - 1)) ∨
    (n + 1 ≤ s ∧ monomial (a - ∑ i : Fin (2 * n + 1), Finsupp.single i 1) (1 : K) ∈
      symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) (s - (n + 1))) := by
  classical
  let G₀ := cycleGraph (2 * n + 1); let A_tot : ℕ := ∑ i : Fin (2 * n + 1), a i
  let Ind : Finset (Finset (Fin (2 * n + 1))) :=
    Finset.univ.filter fun J ↦ G₀.IsIndepSet (J : Set _)
  have h_empty_Ind : ∅ ∈ Ind := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  obtain ⟨J_α, hJ_α_mem, hJ_α_max⟩ := Ind.exists_max_image (fun J ↦ ∑ x ∈ J, a x) ⟨∅, h_empty_Ind⟩
  let α : ℕ := ∑ x ∈ J_α, a x
  have hα_le : α ≤ A_tot := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hC_α_cov : G₀.IsVertexCover ((J_αᶜ : Finset _) : Set _) := by
    rw [Finset.coe_compl, isVertexCover_compl]; exact (Finset.mem_filter.mp hJ_α_mem).2
  have hs₀_ge_n1 : n + 1 ≤ A_tot - α := by
    have hsplit : α + ∑ x ∈ J_αᶜ, a x = A_tot := Finset.sum_add_sum_compl J_α a
    have h1 := card_vertexCover_cycleGraph_ge hn hC_α_cov
    have h2 : J_αᶜ.card ≤ ∑ x ∈ J_αᶜ, a x := by
      simpa using Finset.sum_le_sum fun x (_ : x ∈ J_αᶜ) ↦ hpos x
    omega
  have hs_le_s₀ : s ≤ A_tot - α := by
    have hcov := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G₀)).mp ha J_αᶜ hC_α_cov
    have hsplit : α + ∑ x ∈ J_αᶜ, a x = A_tot := Finset.sum_add_sum_compl J_α a; omega
  have hedge_le_a (i : Fin (2 * n + 1)) : Finsupp.single i 1 + Finsupp.single (i + 1) 1 ≤ a :=
    pair_single_le (cycleGraph_adj_add_one hn i).ne (hpos i) (hpos (i + 1))
  by_cases hs_lt : s < A_tot - α
  · refine Or.inl ⟨0, (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G₀)).mpr fun C hC ↦ ?_⟩
    have hJ_le : ∑ x ∈ Cᶜ, a x ≤ α := hJ_α_max Cᶜ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_compl]; exact isIndepSet_compl_iff_isVertexCover.mpr hC⟩)
    have hsplit : (∑ x ∈ C, a x) + ∑ x ∈ Cᶜ, a x = A_tot := Finset.sum_add_sum_compl C a
    have hsum_sub := sum_sub_pair_single (hedge_le_a 0) C; split_ifs at hsum_sub <;> omega
  · have hs_eq : s = A_tot - α := (by omega)
    by_cases h_ok_edge : ∃ i : Fin (2 * n + 1),
        monomial (a - (Finsupp.single i 1 + Finsupp.single (i + 1) 1)) (1 : K) ∈
          symbolicPower (G₀.edgeIdeal K) (s - 1); · exact Or.inl h_ok_edge
    right; refine ⟨by omega, ?_⟩
    have hex_Je (i : Fin (2 * n + 1)) : ∃ J : Finset (Fin (2 * n + 1)),
        G₀.IsIndepSet (J : Set _) ∧ (∑ x ∈ J, a x) = α ∧ i ∉ J ∧ i + 1 ∉ J := by
      push Not at h_ok_edge
      have hnot := mt (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G₀)).mpr (h_ok_edge i)
      push Not at hnot; obtain ⟨C, hC_cov, hC_lt⟩ := hnot
      have hsum_sub := sum_sub_pair_single (hedge_le_a i) C
      have hJ_Ind : Cᶜ ∈ Ind := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.coe_compl]; exact isIndepSet_compl_iff_isVertexCover.mpr hC_cov⟩
      have hJ_le : ∑ x ∈ Cᶜ, a x ≤ α := hJ_α_max Cᶜ hJ_Ind
      have hsplit : (∑ x ∈ C, a x) + ∑ x ∈ Cᶜ, a x = A_tot := Finset.sum_add_sum_compl C a
      have hiC : i ∈ C ∧ i + 1 ∈ C ∧ ∑ x ∈ C, a x = s := by
        by_cases h12 : i ∈ C ∧ i + 1 ∈ C
        · exact ⟨h12.1, h12.2, by simp only [h12.1, h12.2, ↓reduceIte] at hsum_sub; omega⟩
        · exfalso; rw [not_and_or] at h12
          rcases h12 with h | h <;> simp only [h, ↓reduceIte] at hsum_sub <;>
            split_ifs at hsum_sub <;> omega
      exact ⟨Cᶜ, (Finset.mem_filter.mp hJ_Ind).2, by omega, by simp [hiC.1], by simp [hiC.2.1]⟩
    let f_val (J : Finset (Fin (2 * n + 1))) : ℕ := (∑ x ∈ J, a x) + (n - J.card)
    let score (J : Finset (Fin (2 * n + 1))) : ℕ := (n + 1) * f_val J + J.card
    obtain ⟨J_star, hJ_star_mem, hJ_star_max⟩ := Ind.exists_max_image score ⟨∅, h_empty_Ind⟩
    have hJ_star_ind := (Finset.mem_filter.mp hJ_star_mem).2
    have hf_max (J : Finset (Fin (2 * n + 1))) (hJ : G₀.IsIndepSet (J : Set _)) :
        f_val J ≤ f_val J_star := by
      have hsc := hJ_star_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)
      have hc2 := card_indepSet_cycleGraph_le hn hJ_star_ind; by_contra hgt
      have h2 : score J_star < (n + 1) * (f_val J_star + 1) := by
        have hmul : (n + 1) * (f_val J_star + 1) = (n + 1) * f_val J_star + (n + 1) := (by ring)
        change (n + 1) * f_val J_star + J_star.card < _; rw [hmul]; omega
      have h3 := (Nat.mul_le_mul_left (n + 1) (by omega : f_val J_star + 1 ≤ f_val J)).trans
        (Nat.le_add_right _ J.card)
      change _ ≤ score J at h3; omega
    have hcard_max (J : Finset (Fin (2 * n + 1))) (hJ : G₀.IsIndepSet (J : Set _))
        (hfJ : f_val J_star ≤ f_val J) : J.card ≤ J_star.card := by
      have hsc := hJ_star_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)
      change (n + 1) * f_val J + J.card ≤ (n + 1) * f_val J_star + J_star.card at hsc
      rw [le_antisymm (hf_max J hJ) hfJ] at hsc; exact Nat.le_of_add_le_add_left hsc
    have hJ_star_card := max_indep_score_card_eq_n hn hpos
      (fun J hJ ↦ hJ_α_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩))
      hex_Je hJ_star_ind hf_max hcard_max
    have hf_star_le_α : f_val J_star ≤ α := by
      dsimp only [f_val]; rw [hJ_star_card, Nat.sub_self, add_zero]
      exact hJ_α_max J_star hJ_star_mem
    rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro C hC
    let one_all : Fin (2 * n + 1) →₀ ℕ := ∑ i : Fin (2 * n + 1), Finsupp.single i 1
    have hone_apply (x : Fin (2 * n + 1)) : one_all x = 1 :=
      sum_univ_single_apply (Function.Embedding.refl _) x
    have hsum_C : (∑ x ∈ C, (a - one_all) x) + C.card = ∑ x ∈ C, a x := by
      rw [show C.card = ∑ x ∈ C, one_all x by simp [hone_apply], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (by rw [hone_apply]; exact hpos x)
    have hCc_ind : G₀.IsIndepSet ((Cᶜ : Finset _) : Set _) := by
      rw [Finset.coe_compl]; exact isIndepSet_compl_iff_isVertexCover.mpr hC
    have hf_Cc_le := (hf_max Cᶜ hCc_ind).trans hf_star_le_α
    have hCc_card_le := card_indepSet_cycleGraph_le hn hCc_ind
    have hcard_tot : C.card + Cᶜ.card = 2 * n + 1 := (by simp)
    have hsum_tot : (∑ x ∈ C, a x) + ∑ x ∈ Cᶜ, a x = A_tot := Finset.sum_add_sum_compl C a
    dsimp only [f_val] at hf_Cc_le; change s - (n + 1) ≤ ∑ x ∈ C, (a - one_all) x; omega
/-- Every monomial in `symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) s` (`1 ≤ n`) belongs to
`((cycleGraph (2 * n + 1)).edgeIdeal K) ^ (s - t * (n + 1)) * (Ideal.span {∏ i, X i}) ^ t` for some
`t ≤ s / (n + 1)`. -/
lemma cycleGraph_monomial_mem_exists_pow_mul {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∀ (s : ℕ) (a : Fin (2 * n + 1) →₀ ℕ), monomial a (1 : K) ∈
      symbolicPower ((cycleGraph (2 * n + 1)).edgeIdeal K) s → ∃ t ≤ s / (n + 1),
        monomial a (1 : K) ∈ ((cycleGraph (2 * n + 1)).edgeIdeal K) ^ (s - t * (n + 1)) *
            (Ideal.span {∏ i : Fin (2 * n + 1), (X i : MvPolynomial _ K)}) ^ t := by
  intro s; induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a ha; let γ₀ : MvPolynomial (Fin (2 * n + 1)) K := ∏ i : Fin (2 * n + 1), X i
    rcases eq_or_ne s 0 with rfl | hs0; · exact ⟨0, Nat.zero_le _, by simp [Ideal.one_eq_top]⟩
    by_cases hex0 : ∃ i₀ : Fin (2 * n + 1), a i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hex0; refine ⟨0, Nat.zero_le _, ?_⟩
      rw [zero_mul, Nat.sub_zero, pow_zero, Ideal.one_eq_top, Ideal.mul_top]
      exact monomial_mem_pow_cycleGraph_of_exists_zero ha hi₀
    · push Not at hex0; have hpos : ∀ i, 1 ≤ a i := fun i ↦ Nat.one_le_iff_ne_zero.mpr (hex0 i)
      rcases cycleGraph_dichotomy_of_pos hn (Nat.one_le_iff_ne_zero.mpr hs0) hpos ha with
        ⟨i, hb_edge⟩ | ⟨hs_n1, hb_gam⟩
      · obtain ⟨t, ht, hmem⟩ := ih (s - 1) (by omega) _ hb_edge
        have ht_mul := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp ht
        refine ⟨t, (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr (by omega), ?_⟩
        have hedge_le := pair_single_le (cycleGraph_adj_add_one hn i).ne (hpos i) (hpos (i + 1))
        have ha_eq : monomial a (1 : K) = (X i * X (i + 1)) *
            monomial (a - (Finsupp.single i 1 + Finsupp.single (i + 1) 1)) (1 : K) := by
          rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
            add_tsub_cancel_of_le hedge_le]
        rw [ha_eq, show s - t * (n + 1) = (s - 1 - t * (n + 1)) + 1 by omega, pow_succ', mul_assoc]
        exact Ideal.mul_mem_mul (mul_X_mem_edgeIdeal_of_adj K (cycleGraph_adj_add_one hn i)) hmem
      · obtain ⟨t', ht', hmem⟩ := ih (s - (n + 1)) (by omega) _ hb_gam
        have ht'_mul := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp ht'
        refine ⟨t' + 1, (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr
          (by calc (t' + 1) * (n + 1) = t' * (n + 1) + (n + 1) := by ring
            _ ≤ s := by omega), ?_⟩
        let one_all : Fin (2 * n + 1) →₀ ℕ := ∑ i : Fin (2 * n + 1), Finsupp.single i 1
        have hone_le : one_all ≤ a := fun x ↦ by
          have h1 := sum_univ_single_apply (Function.Embedding.refl _) x
          change (∑ i : Fin (2 * n + 1), Finsupp.single i (1 : ℕ)) x ≤ a x; simpa [h1] using hpos x
        have hexp_eq : s - (t' + 1) * (n + 1) = s - (n + 1) - t' * (n + 1) := by
          have : (t' + 1) * (n + 1) = (n + 1) + t' * (n + 1) := (by ring); omega
        have ha_eq : monomial a (1 : K) = monomial (a - one_all) (1 : K) * γ₀ := by
          dsimp only [γ₀]; rw [prod_X_eq_monomial_sum_single, monomial_mul_monomial, mul_one,
            tsub_add_cancel_of_le hone_le]
        rw [hexp_eq, pow_succ, ← mul_assoc, ha_eq]
        exact Ideal.mul_mem_mul hmem (Ideal.mem_span_singleton_self γ₀)
private lemma penultimate_concat {U : Type*} {H : SimpleGraph U} {a b c : U} (q : H.Walk a b)
    (hbc : H.Adj b c) : (q.concat hbc).penultimate = b := by
  induction q with
  | nil => simp [Walk.penultimate]
  | cons hab q' ih =>
    have hlen : 1 ≤ (q'.concat hbc).length := (by simp)
    simp only [Walk.penultimate, Walk.concat_cons, Walk.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [show (q'.concat hbc).length = ((q'.concat hbc).length - 1) + 1 by omega,
      Walk.getVert_cons_succ]; exact ih hbc
private lemma unicyclic_monomial_mem_exists_pow_mul {K : Type*} [Field K] {n : ℕ} :
    ∀ (m : ℕ) {V : Type*} [Fintype V], Fintype.card V = m → ∀ {G : SimpleGraph V}
      {c : Fin (2 * n + 1) ↪ V}, IsUnicyclicWithOddCycle G n c → ∀ (s : ℕ) (a : V →₀ ℕ),
      monomial a (1 : K) ∈ symbolicPower (G.edgeIdeal K) s → ∃ t ≤ s / (n + 1),
        monomial a (1 : K) ∈ (G.edgeIdeal K) ^ (s - t * (n + 1)) *
          (Ideal.span {∏ i : Fin (2 * n + 1), (X (c i) : MvPolynomial V K)}) ^ t := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih_card =>
    intro V _ hcard G c ⟨hn, hc_adj, htree⟩; classical
    let G₀ := cycleGraph (2 * n + 1)
    by_cases hsurj : ∀ x : V, x ∈ Set.range c
    · intro s a ha; let e : Fin (2 * n + 1) ≃ V := Equiv.ofBijective c ⟨c.injective, hsurj⟩
      let H : SimpleGraph (Fin (2 * n + 1)) := G.comap c
      let iso_T : H.deleteEdges {s(0, 1)} ≃g G.deleteEdges {s(c 0, c 1)} :=
        { toEquiv := e, map_rel_iff' := by
            intro i j; rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff,
              Set.mem_singleton_iff, Sym2.eq_iff, Sym2.eq_iff]
            simp only [show ∀ k, e k = c k from fun _ ↦ rfl, c.injective.eq_iff]; rfl }
      have heq_T : G₀.deleteEdges {s(0, 1)} = H.deleteEdges {s(0, 1)} :=
        (maximal_isAcyclic_iff_isTree.mpr (isUnicyclicWithOddCycle_cycleGraph hn).2.2).eq_of_le
          (iso_T.isTree_iff.mpr htree).isAcyclic (deleteEdges_mono hc_adj)
      have hadj_iff (i j : Fin (2 * n + 1)) : G.Adj (c i) (c j) ↔ G₀.Adj i j := by
        refine ⟨fun hij ↦ ?_, hc_adj i j⟩; by_cases he01 : s(i, j) = s((0 : Fin (2 * n + 1)), 1)
        · have hadj01 : G₀.Adj 0 1 := by simpa using cycleGraph_adj_add_one hn 0
          rcases Sym2.eq_iff.mp he01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj01
          · exact hadj01.symm
        · have hTH : (H.deleteEdges {s(0, 1)}).Adj i j := deleteEdges_adj.mpr ⟨hij, he01⟩
          rw [← heq_T] at hTH; exact (deleteEdges_adj.mp hTH).1
      let a₀ : Fin (2 * n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ a (c i)
      have ha₀_sym : monomial a₀ (1 : K) ∈ symbolicPower (G₀.edgeIdeal K) s := by
        rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro C₀ hC₀
        have hC_cov : G.IsVertexCover ((C₀.map c : Finset V) : Set V) := fun u v huv ↦ by
          obtain ⟨i, rfl⟩ := hsurj u; obtain ⟨j, rfl⟩ := hsurj v
          exact (hC₀ ((hadj_iff i j).mp huv)).imp
            (fun hi ↦ Finset.mem_coe.mpr (Finset.mem_map_of_mem c hi))
            (fun hj ↦ Finset.mem_coe.mpr (Finset.mem_map_of_mem c hj))
        have hge := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp ha _ hC_cov
        rwa [Finset.sum_map] at hge
      obtain ⟨t, ht, hmem₀⟩ := cycleGraph_monomial_mem_exists_pow_mul hn s a₀ ha₀_sym
      refine ⟨t, ht, ?_⟩
      have hren := rename_mem_edgeIdeal_pow_mul_span_pow c hc_adj
        (∏ i : Fin (2 * n + 1), (X i : MvPolynomial _ K)) (s - t * (n + 1)) t hmem₀
      have hren_mon : rename c (monomial a₀ (1 : K)) = monomial a (1 : K) := by
        rw [rename_monomial]; refine congrArg (fun d ↦ monomial d (1 : K)) (Finsupp.ext fun x ↦ ?_)
        obtain ⟨i, rfl⟩ := hsurj x; exact Finsupp.mapDomain_apply_of_injective c.injective a₀ i
      simpa [map_prod, rename_X, hren_mon] using hren
    · push Not at hsurj; obtain ⟨x_out, hx_out⟩ := hsurj; let T := G.deleteEdges {s(c 0, c 1)}
      choose p_of hp_of hp_uniq using htree.existsUnique_path (c 0)
      obtain ⟨v, hv_mem, hv_max⟩ := (Finset.univ.filter fun x ↦ x ∉ Set.range c).exists_max_image
        (fun x ↦ (p_of x).length) ⟨x_out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_out⟩⟩
      have hv_not : v ∉ Set.range c := (Finset.mem_filter.mp hv_mem).2
      obtain ⟨w₀, hw₀, q₀, hpv_eq⟩ := Walk.exists_eq_cons_of_ne (fun h ↦ hv_not ⟨0, h⟩) (p_of v)
      obtain ⟨u, q_u, huv_T, hcat_eq⟩ := Walk.exists_cons_eq_concat hw₀ q₀
      have huv_G : G.Adj v u := (deleteEdges_le _ huv_T).symm
      have hv_not01 (z : V) : s(v, z) ≠ s(c 0, c 1) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; · exact hv_not ⟨0, rfl⟩
        exact hv_not ⟨1, rfl⟩
      have hv_unique_nbr (w : V) : G.Adj v w ↔ w = u := by
        refine ⟨fun hvw_G ↦ ?_, fun hwu ↦ hwu ▸ huv_G⟩
        have hvw_T : T.Adj v w := deleteEdges_adj.mpr ⟨hvw_G, hv_not01 w⟩
        by_cases hw_supp : w ∈ (p_of v).support
        · have hpen := htree.isAcyclic.eq_penultimate_of_adj_end (hp_of v) hvw_T hw_supp
          rwa [hpv_eq, hcat_eq, penultimate_concat] at hpen
        · exfalso
          have hpw_eq : p_of w = (p_of v).concat hvw_T :=
            (hp_uniq w _ ((hp_of v).concat hw_supp hvw_T)).symm
          have hw_cyc : w ∈ Set.range c := by
            by_contra hw_not
            have hle := hv_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_not⟩)
            rw [hpw_eq, Walk.length_concat] at hle; omega
          obtain ⟨i, rfl⟩ := hw_cyc
          have hT₀ : (G₀.deleteEdges {s(0, 1)}).IsTree :=
            (isUnicyclicWithOddCycle_cycleGraph hn).2.2
          obtain ⟨q_cyc⟩ := hT₀.connected 0 i
          let hom_c : G₀.deleteEdges {s(0, 1)} →g T :=
            { toFun := c, map_rel' := by
                intro i₁ i₂ hadj₁₂
                rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj₁₂ ⊢
                simp only [c.injective.eq_iff]; exact ⟨hc_adj i₁ i₂ hadj₁₂.1, hadj₁₂.2⟩ }
          let r_walk : T.Walk (c 0) (c i) := q_cyc.map hom_c
          have hr_eq : r_walk.toPath.1 = (p_of v).concat hvw_T :=
            (hp_uniq (c i) r_walk.toPath.1 r_walk.toPath.2).trans hpw_eq
          have hv_in_cat : v ∈ ((p_of v).concat hvw_T).support := by
            rw [Walk.support_concat]; exact List.mem_append_left _ (p_of v).end_mem_support
          have hv_in_r := Walk.support_toPath_subset_support r_walk (hr_eq ▸ hv_in_cat)
          dsimp only [r_walk] at hv_in_r; rw [Walk.support_map, List.mem_map] at hv_in_r
          obtain ⟨j, _, hjv⟩ := hv_in_r; exact hv_not ⟨j, hjv⟩
      have hdeg_T_v : T.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr
        ⟨u, huv_T.symm, fun w hvw ↦ (hv_unique_nbr w).mp (deleteEdges_le _ hvw)⟩
      let S_v : Set V := {v}ᶜ; let V' := S_v; let G' : SimpleGraph V' := G.induce S_v
      let c' : Fin (2 * n + 1) ↪ V' := ⟨fun i ↦ ⟨c i, fun h : c i ∈ ({v} : Set V) ↦ hv_not ⟨i, h⟩⟩,
        fun _ _ hij ↦ c.injective (congrArg Subtype.val hij)⟩
      have hc'_val (i : Fin (2 * n + 1)) : (c' i : V) = c i := rfl
      have hT'_eq : G'.deleteEdges {s(c' 0, c' 1)} = T.induce S_v := by
        ext x y; simp [G', T, deleteEdges_adj, Subtype.ext_iff, hc'_val]
      have hG'_uni : IsUnicyclicWithOddCycle G' n c' := ⟨hn, fun i j hij ↦ hc_adj i j hij,
        hT'_eq ▸ ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hdeg_T_v,
          htree.isAcyclic.induce S_v⟩⟩
      have hcard_V' : Fintype.card V' < m := by
        have hc : Fintype.card V' = Fintype.card V - 1 := Set.card_ne_eq v
        have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega
      intro s; induction s using Nat.strongRecOn with
      | ind s ih_s =>
        intro a ha; let a' : V' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ a x.1
        have ha_decomp : monomial a (1 : K) = X v ^ a v *
            rename (Subtype.val : V' → V) (monomial a' (1 : K)) := by
          rw [X_pow_eq_monomial, rename_monomial, monomial_mul_monomial, mul_one]
          refine congrArg (fun d ↦ monomial d (1 : K)) (Finsupp.ext fun z ↦ ?_)
          rw [Finsupp.add_apply]; by_cases hzv : z = v
          · subst hzv; rw [Finsupp.single_eq_same, Finsupp.mapDomain_of_notMem_range, add_zero]
            rintro ⟨x, hx⟩; exact x.2 hx
          · rw [Finsupp.single_eq_of_ne' (Ne.symm hzv), zero_add]
            exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective a' ⟨z, hzv⟩).symm
        have push_from_G' (z₀ : V) (hz₀_a : a z₀ = 0) (hz₀_edge : z₀ = u ∨ z₀ = v) :
            ∃ t ≤ s / (n + 1), monomial a (1 : K) ∈ (G.edgeIdeal K) ^ (s - t * (n + 1)) *
              (Ideal.span {∏ i : Fin (2 * n + 1), (X (c i) : MvPolynomial V K)}) ^ t := by
          have ha' := induce_compl_monomial_mem_symbolicPower hz₀_a
            (fun y hvy ↦ hz₀_edge.elim (fun h ↦ Or.inr (((hv_unique_nbr y).mp hvy).trans h.symm))
              (fun h ↦ Or.inl h.symm)) ha
          obtain ⟨t, ht, hmem'⟩ := ih_card (Fintype.card V') hcard_V' rfl hG'_uni s a' ha'
          refine ⟨t, ht, ?_⟩
          have hren := rename_mem_edgeIdeal_pow_mul_span_pow (Subtype.val : V' → V) (fun _ _ h ↦ h)
            (∏ i : Fin (2 * n + 1), (X (c' i) : MvPolynomial V' K)) (s - t * (n + 1)) t hmem'
          have hren_gam : rename (Subtype.val : V' → V)
              (∏ i : Fin (2 * n + 1), (X (c' i) : MvPolynomial V' K)) =
              ∏ i : Fin (2 * n + 1), (X (c i) : MvPolynomial V K) := by
            simp [map_prod, rename_X, hc'_val]
          rw [hren_gam] at hren; rw [ha_decomp]; exact Ideal.mul_mem_left _ _ hren
        by_cases hau0 : a u = 0; · exact push_from_G' u hau0 (Or.inl rfl)
        by_cases hav0 : a v = 0; · exact push_from_G' v hav0 (Or.inr rfl)
        rcases eq_or_ne s 0 with rfl | hs0; · exact ⟨0, Nat.zero_le _, by simp [Ideal.one_eq_top]⟩
        have huv_ne : u ≠ v := huv_G.ne.symm
        have he_uv_le := pair_single_le huv_ne
          (Nat.one_le_iff_ne_zero.mpr hau0) (Nat.one_le_iff_ne_zero.mpr hav0)
        let b := a - (Finsupp.single u 1 + Finsupp.single v 1)
        have hb_sym : monomial b (1 : K) ∈ symbolicPower (G.edgeIdeal K) (s - 1) := by
          rw [monomial_mem_symbolicPower_edgeIdeal_iff_finset]; intro CF hCF_cov
          have hC₀_cov_if (huCF : u ∈ CF) : G.IsVertexCover ((CF.erase v : Finset V) : Set V) :=
            fun x y hxy ↦ by
              by_cases hxv : x = v
              · subst hxv; have hyu := (hv_unique_nbr y).mp hxy
                exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyu ▸ huv_ne, hyu ▸ huCF⟩))
              · by_cases hyv : y = v
                · subst hyv; have hxu := (hv_unique_nbr x).mp hxy.symm
                  exact Or.inl
                    (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu ▸ huv_ne, hxu ▸ huCF⟩))
                · exact (hCF_cov hxy).imp
                    (fun hx ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩))
                    (fun hy ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyv, hy⟩))
          have ha_CF := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp ha CF hCF_cov
          have hsum_sub := sum_sub_pair_single he_uv_le CF; dsimp only [b]
          by_cases huv_in : u ∈ CF ∧ v ∈ CF
          · have ha_C₀ := (monomial_mem_symbolicPower_edgeIdeal_iff_finset (G := G)).mp
              ha (CF.erase v) (hC₀_cov_if huv_in.1)
            have hadd_er := Finset.add_sum_erase CF a huv_in.2
            have hav_pos : 1 ≤ a v := Nat.one_le_iff_ne_zero.mpr hav0
            simp only [huv_in.1, huv_in.2, ↓reduceIte] at hsum_sub; omega
          · rw [not_and_or] at huv_in
            rcases huv_in with h | h <;> simp only [h, ↓reduceIte] at hsum_sub <;>
              split_ifs at hsum_sub <;> omega
        obtain ⟨t, ht, hmem_b⟩ := ih_s (s - 1) (by omega) b hb_sym
        have ht_mul := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp ht
        refine ⟨t, (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr (by omega), ?_⟩
        have ha_eq : monomial a (1 : K) = (X u * X v) * monomial b (1 : K) := by
          rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
            add_tsub_cancel_of_le he_uv_le]
        rw [ha_eq, show s - t * (n + 1) = (s - 1 - t * (n + 1)) + 1 by omega, pow_succ', mul_assoc]
        exact Ideal.mul_mem_mul (mul_X_mem_edgeIdeal_of_adj K huv_G.symm) hmem_b

/-- **Symbolic power decomposition for unicyclic graphs with an odd cycle.** Over a field `K` and a
finite vertex set `V`, if `G` satisfies `IsUnicyclicWithOddCycle G n c` (`C_{2n+1}`), then
$I(G)^{(s)} = \sum_{t = 0}^{\lfloor s / (n + 1) \rfloor} I(G)^{s - t(n + 1)} (\gamma)^t$. -/
theorem symbolicPower_edgeIdeal_eq_iSup_of_unicyclic {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c : Fin (2 * n + 1) ↪ V}
    (hG : IsUnicyclicWithOddCycle G n c) (s : ℕ) :
    symbolicPower (G.edgeIdeal K) s = ⨆ t ∈ Finset.Iic (s / (n + 1)),
      (G.edgeIdeal K) ^ (s - t * (n + 1)) * (Ideal.span {∏ i : Fin (2 * n + 1), X (c i)}) ^ t := by
  cases nonempty_fintype V
  have hmon := isMonomialIdeal_symbolicPower (isMonomialIdeal_edgeIdeal (R := K) G) s
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ ?_)
  · rw [← hmon.monomialUpperSet_subset_iff]
    intro a ha; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha ⊢
    obtain ⟨t, ht, hmem⟩ := unicyclic_monomial_mem_exists_pow_mul (Fintype.card V) rfl hG s a ha
    exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem (Finset.mem_Iic.mpr ht) hmem)
  · have ht_mul := (Nat.le_div_iff_mul_le (by have := hG.1; omega : 0 < n + 1)).mp
      (Finset.mem_Iic.mp ht)
    exact (Ideal.mul_mono (pow_le_symbolicPower (G.edgeIdeal K) _)
      (span_cycleProd_pow_le_symbolicPower hG.1 c hG.2.1 t)).trans
      ((symbolicPower_mul_le (G.edgeIdeal K) (s - t * (n + 1)) (t * (n + 1))).trans_eq
        (congrArg (symbolicPower (G.edgeIdeal K)) (Nat.sub_add_cancel ht_mul)))

/-- For a unicyclic graph `G` with odd cycle `C_{2n+1}`, $I(G)^{(k)} = I(G)^k$ for all $k \le n$. -/
theorem symbolicPower_edgeIdeal_eq_pow_of_unicyclic_le {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c)
    {k : ℕ} (hk : k ≤ n) : symbolicPower (G.edgeIdeal K) k = (G.edgeIdeal K) ^ k := by
  rw [symbolicPower_edgeIdeal_eq_iSup_of_unicyclic hG k,
    show k / (n + 1) = 0 from Nat.div_eq_of_lt (by omega),
    show Finset.Iic (0 : ℕ) = {0} from rfl]; simp [Ideal.one_eq_top]
/-- For a unicyclic graph `G` with odd cycle `C_{2n+1}`,
$I(G)^{(n + 1)} = I(G)^{n + 1} + (\prod_{i = 0}^{2n} X_{c(i)})$. -/
theorem symbolicPower_edgeIdeal_succ_of_unicyclic {V K : Type*} [Field K] [Finite V]
    {G : SimpleGraph V} {n : ℕ} {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) :
    symbolicPower (G.edgeIdeal K) (n + 1) =
      (G.edgeIdeal K) ^ (n + 1) ⊔ Ideal.span {∏ i : Fin (2 * n + 1), X (c i)} := by
  rw [symbolicPower_edgeIdeal_eq_iSup_of_unicyclic hG (n + 1),
    show (n + 1) / (n + 1) = 1 from Nat.div_self (by omega)]
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (sup_le
    (le_iSup₂_of_le 0 (Finset.mem_Iic.mpr (by omega)) (by simp [Ideal.one_eq_top]))
    (le_iSup₂_of_le 1 (Finset.mem_Iic.mpr le_rfl) (by simp [Ideal.one_eq_top])))
  have ht_le : t ≤ 1 := Finset.mem_Iic.mp ht
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [Ideal.one_eq_top]
end UnicyclicOddCycle

end Papers.arxiv_2006_16748
