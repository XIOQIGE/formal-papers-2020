module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Felix Christian Clemen, "On
   stability of the Erd\H{o}s-Rademacher Problem", arXiv:2003.12917,
   https://arxiv.org/abs/2003.12917. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12917.Defs

import Papers.arxiv_2003_12917.StructureHelpers
import Mathlib.Tactic.Linarith

/-!
# Construction 3 (`G₃`) and Extremal Lower Bound for `FamilyH r 2 1` (`Katona.tex:177-186, 314-380`)

Exact edge count, empty `(r + 1)`-clique intersection, covering number `τ_{r+1}(G₃) = 2`,
exact `(r + 1)`-clique formula `g3CliqueFormula n r` for Construction 3 (`graphG3 n r`), and
the structural lower bound `g3CliqueFormula n r ≤ #(H.cliqueFinset (r + 1))` for `FamilyH r 2 1 H`.
-/

public section

namespace Papers.arxiv_2003_12917

open Finset SimpleGraph

/-! ### 1. Clique-Extension Counting Helper -/

private def cpart {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (i : Fin r) : Finset V :=
  Finset.univ.filter fun v ↦ c v = i

private lemma mem_cpart_iff {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (i : Fin r) (v : V) :
    v ∈ cpart c i ↔ c v = i := by simp [cpart]

private lemma sum_cpart_card {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) :
    ∑ i : Fin r, #(cpart c i) = Fintype.card V := by
  classical
  rw [← card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
      hij ((mem_cpart_iff c i v).mp h1 |>.symm.trans ((mem_cpart_iff c j v).mp h2)),
    show (Finset.univ : Finset (Fin r)).biUnion (cpart c) = Finset.univ by
      ext v; simp [mem_cpart_iff], card_univ]

private abbrev ExtTuple {V : Type*} {r : ℕ} (α : Fin r) (B : Fin r → Finset V) :=
  (j : Finset.univ.erase α) → {v : V // v ∈ B j.1}

private def mkExtClique {V : Type*} [DecidableEq V] {r : ℕ} {α : Fin r}
    {B : Fin r → Finset V} (A : Finset V) (f : ExtTuple α B) : Finset V :=
  A ∪ Finset.univ.image fun j ↦ (f j).1

private noncomputable def cliqueExt {V : Type*} [DecidableEq V] {r : ℕ}
    (α : Fin r) (A : Finset V) (B : Fin r → Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset (ExtTuple α B)).image (mkExtClique A)

private lemma mkExtClique_inter_alpha {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (α : Fin r) (A : Finset V) (B : Fin r → Finset V)
    (hA : A ⊆ cpart c α) (hB : ∀ j ∈ Finset.univ.erase α, B j ⊆ cpart c j)
    (f : ExtTuple α B) : mkExtClique A f ∩ cpart c α = A := by
  ext w; simp only [mkExtClique, mem_inter, mem_union, mem_image, mem_univ, true_and, mem_cpart_iff]
  refine ⟨?_, fun hw ↦ ⟨Or.inl hw, (mem_cpart_iff c α w).mp (hA hw)⟩⟩
  rintro ⟨hw | ⟨j, rfl⟩, hcw⟩
  · exact hw
  · exact absurd (((mem_cpart_iff c j.1 _).mp (hB j.1 j.2 (f j).2)).symm.trans hcw)
      (mem_erase.mp j.2).1

private lemma mkExtClique_inter_part {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (α : Fin r) (A : Finset V) (B : Fin r → Finset V)
    (hA : A ⊆ cpart c α) (hB : ∀ j ∈ Finset.univ.erase α, B j ⊆ cpart c j)
    (f : ExtTuple α B) (j : Finset.univ.erase α) :
    mkExtClique A f ∩ cpart c j.1 = {(f j).1} := by
  ext w; simp only [mkExtClique, mem_inter, mem_union, mem_image, mem_univ, true_and, mem_cpart_iff,
    mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨j, rfl⟩, (mem_cpart_iff c j.1 _).mp (hB j.1 j.2 (f j).2)⟩⟩
  rintro ⟨hw | ⟨k, rfl⟩, hcw⟩
  · exact absurd (hcw.symm.trans ((mem_cpart_iff c α w).mp (hA hw))) (mem_erase.mp j.2).1
  · exact congrArg (fun x : Finset.univ.erase α ↦ (f x).1)
      (Subtype.ext (((mem_cpart_iff c k.1 _).mp (hB k.1 k.2 (f k).2)).symm.trans hcw))

private lemma cliqueExt_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (α : Fin r) (A : Finset V) (B : Fin r → Finset V)
    (hA : A ⊆ cpart c α) (hB : ∀ j ∈ Finset.univ.erase α, B j ⊆ cpart c j) :
    (cliqueExt α A B).card = ∏ j ∈ Finset.univ.erase α, (B j).card := by
  have hinj : Function.Injective (mkExtClique (α := α) (B := B) A) := fun f₁ f₂ heq ↦ by
    ext j; have h1 := mkExtClique_inter_part c α A B hA hB f₁ j
    have h2 := mkExtClique_inter_part c α A B hA hB f₂ j; rw [heq] at h1
    exact singleton_injective (h1.symm.trans h2)
  rw [cliqueExt, card_image_of_injective _ hinj, card_univ, Fintype.card_pi]
  simp only [Fintype.card_coe]; exact Finset.prod_coe_sort (Finset.univ.erase α) fun j ↦ (B j).card

private lemma cliqueExt_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (α : Fin r)
    (A : Finset V) (B : Fin r → Finset V) (hA : A ⊆ cpart c α) (hAc : A.card = 2)
    (hAcl : G.IsClique (A : Set V)) (hB : ∀ j ∈ Finset.univ.erase α, B j ⊆ cpart c j)
    (hAB : ∀ j ∈ Finset.univ.erase α, ∀ v ∈ B j, ∀ u ∈ A, G.Adj u v)
    (hBB : ∀ j₁ ∈ Finset.univ.erase α, ∀ j₂ ∈ Finset.univ.erase α, j₁ ≠ j₂ →
      ∀ v₁ ∈ B j₁, ∀ v₂ ∈ B j₂, G.Adj v₁ v₂) :
    cliqueExt α A B ⊆ G.cliqueFinset (r + 1) := by
  intro C hC; rw [cliqueExt, mem_image] at hC; obtain ⟨f, -, rfl⟩ := hC
  have hdisj : Disjoint A (Finset.univ.image fun j : Finset.univ.erase α ↦ (f j).1) :=
    Finset.disjoint_left.mpr fun w hwA hwI ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hwI
      exact (mem_erase.mp j.2).1 (((mem_cpart_iff c j.1 _).mp
        (hB j.1 j.2 (f j).2)).symm.trans ((mem_cpart_iff c α _).mp (hA hwA)))
  have hinj : Function.Injective (fun j : Finset.univ.erase α ↦ (f j).1) := fun j₁ j₂ heq ↦
    Subtype.ext (((mem_cpart_iff c j₁.1 _).mp (hB j₁.1 j₁.2 (f j₁).2)).symm.trans
      ((congrArg c heq).trans ((mem_cpart_iff c j₂.1 _).mp (hB j₂.1 j₂.2 (f j₂).2))))
  have hr1 : 1 ≤ r := Fin.pos α
  have hcard : (mkExtClique A f).card = r + 1 := by
    rw [mkExtClique, card_union_of_disjoint hdisj, card_image_of_injective _ hinj,
      card_univ, Fintype.card_coe, card_erase_of_mem (mem_univ α), card_univ,
      Fintype.card_fin, hAc]; omega
  refine mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
  rw [mem_coe, mkExtClique, mem_union, mem_image] at hx hy
  rcases hx with hx | ⟨jx, -, rfl⟩ <;> rcases hy with hy | ⟨jy, -, rfl⟩
  · exact hAcl hx hy hxy
  · exact hAB jy.1 jy.2 _ (f jy).2 x hx
  · exact (hAB jx.1 jx.2 _ (f jx).2 y hy).symm
  · exact hBB jx.1 jx.2 jy.1 jy.2 (fun h ↦ hxy (congrArg (fun k ↦ (f k).1) (Subtype.ext h)))
      _ (f jx).2 _ (f jy).2

private lemma mem_cliqueExt_of_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) (α : Fin r) (A : Finset V) (B : Fin r → Finset V)
    (hAc : A.card = 2) {C : Finset V} (hC : G.IsNClique (r + 1) C) (hCA : C ∩ cpart c α = A)
    (hCJ : ∀ j ∈ Finset.univ.erase α, (C ∩ cpart c j).card ≤ 1 ∧ C ∩ cpart c j ⊆ B j) :
    C ∈ cliqueExt α A B := by
  let J := Finset.univ.erase α; have hr1 : 1 ≤ r := Fin.pos α
  have hJcard : J.card = r - 1 := by
    rw [card_erase_of_mem (mem_univ α), card_univ, Fintype.card_fin]
  have hC_eq : C = (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ C ∩ cpart c i) := by
    ext w; simp [mem_cpart_iff]
  have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i ↦ C ∩ cpart c i) := fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w h1 h2 ↦ hij
        (((mem_cpart_iff c i w).mp (mem_inter.mp h1).2).symm.trans
          ((mem_cpart_iff c j w).mp (mem_inter.mp h2).2))
  have hsum : C.card = (C ∩ cpart c α).card + ∑ j ∈ J, (C ∩ cpart c j).card := by
    conv_lhs => rw [hC_eq, card_biUnion hdisj]
    exact (add_sum_erase Finset.univ (fun i ↦ (C ∩ cpart c i).card) (mem_univ α)).symm
  rw [hCA, hAc, hC.card_eq] at hsum
  have hcard1 : ∀ j ∈ J, (C ∩ cpart c j).card = 1 := fun j hj ↦ by
    have hle1 := (hCJ j hj).1; by_contra hne1
    have hlt : ∑ k ∈ J, (C ∩ cpart c k).card < J.card := by
      rw [← add_sum_erase J (fun k ↦ (C ∩ cpart c k).card) hj]
      have hs : ∑ k ∈ J.erase j, (C ∩ cpart c k).card ≤ ∑ _k ∈ J.erase j, 1 :=
        sum_le_sum fun k hk ↦ (hCJ k (mem_of_mem_erase hk)).1
      have hlt1 : (J.erase j).card < J.card := card_erase_lt_of_mem hj
      simp only [sum_const, smul_eq_mul, mul_one] at hs; omega
    rw [hJcard] at hlt; omega
  have hne : ∀ j : J, (C ∩ cpart c j.1).Nonempty :=
    fun j ↦ card_pos.mp (by rw [hcard1 j.1 j.2]; omega)
  let f : ExtTuple α B :=
    fun j ↦ ⟨Classical.choose (hne j), (hCJ j.1 j.2).2 (Classical.choose_spec (hne j))⟩
  refine mem_image.mpr ⟨f, mem_univ _, ?_⟩; ext w; rw [mkExtClique, mem_union, mem_image]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rcases hw with h | ⟨j, _, rfl⟩
    · exact (mem_inter.mp (hCA ▸ h)).1
    · exact (mem_inter.mp (Classical.choose_spec (hne j))).1
  by_cases hca : c w = α
  · exact Or.inl (hCA ▸ mem_inter.mpr ⟨hw, (mem_cpart_iff c α w).mpr hca⟩)
  · have hj : c w ∈ J := mem_erase.mpr ⟨hca, mem_univ _⟩
    have hwj : w ∈ C ∩ cpart c (c w) := mem_inter.mpr ⟨hw, (mem_cpart_iff c _ w).mpr rfl⟩
    exact Or.inr ⟨⟨c w, hj⟩, mem_univ _,
      (card_le_one.mp (hcard1 _ hj).le w hwj _ (Classical.choose_spec (hne ⟨c w, hj⟩))).symm⟩

private lemma disjoint_cliqueExt_same {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (c : V → Fin r) (α : Fin r) (A₁ A₂ : Finset V) (B₁ B₂ : Fin r → Finset V)
    (hA₁ : A₁ ⊆ cpart c α) (hA₂ : A₂ ⊆ cpart c α) (hne : A₁ ≠ A₂)
    (hB₁ : ∀ j ∈ Finset.univ.erase α, B₁ j ⊆ cpart c j)
    (hB₂ : ∀ j ∈ Finset.univ.erase α, B₂ j ⊆ cpart c j) :
    Disjoint (cliqueExt α A₁ B₁) (cliqueExt α A₂ B₂) :=
  Finset.disjoint_left.mpr fun _ hC₁ hC₂ ↦ by
    obtain ⟨f₁, -, rfl⟩ := mem_image.mp hC₁; obtain ⟨f₂, -, heq⟩ := mem_image.mp hC₂
    have h1 := mkExtClique_inter_alpha c α A₁ B₁ hA₁ hB₁ f₁
    have h2 := mkExtClique_inter_alpha c α A₂ B₂ hA₂ hB₂ f₂
    rw [← heq] at h1; exact hne (h1.symm.trans h2)

private lemma disjoint_cliqueExt_diff {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (c : V → Fin r) {α₁ α₂ : Fin r} (hne : α₁ ≠ α₂) (A₁ A₂ : Finset V)
    (B₁ B₂ : Fin r → Finset V) (hA₁ : A₁ ⊆ cpart c α₁) (hA₂ : A₂ ⊆ cpart c α₂)
    (hA₁c : A₁.card = 2) (hB₁ : ∀ j ∈ Finset.univ.erase α₁, B₁ j ⊆ cpart c j)
    (hB₂ : ∀ j ∈ Finset.univ.erase α₂, B₂ j ⊆ cpart c j) :
    Disjoint (cliqueExt α₁ A₁ B₁) (cliqueExt α₂ A₂ B₂) :=
  Finset.disjoint_left.mpr fun _ hC₁ hC₂ ↦ by
    obtain ⟨f₁, -, rfl⟩ := mem_image.mp hC₁; obtain ⟨f₂, -, heq⟩ := mem_image.mp hC₂
    have h1 := mkExtClique_inter_alpha c α₁ A₁ B₁ hA₁ hB₁ f₁
    have h2 := mkExtClique_inter_part c α₂ A₂ B₂ hA₂ hB₂ f₂ ⟨α₁, mem_erase.mpr ⟨hne, mem_univ _⟩⟩
    rw [← heq] at h1
    have hc1 : (mkExtClique A₂ f₂ ∩ cpart c α₁).card = 2 := by rw [h1, hA₁c]
    have hc2 : (mkExtClique A₂ f₂ ∩ cpart c α₁).card = 1 := by rw [h2, card_singleton]
    omega

/-! ### 2. Properties of Construction 3 (`graphG3 n r`) -/

private def c3 (n r : ℕ) (hr : 0 < r) (v : Fin n) : Fin r := ⟨v.1 % r, Nat.mod_lt v.1 hr⟩

private lemma card_cpart_c3 (n r : ℕ) (hr : 0 < r) (i : Fin r) :
    #(cpart (c3 n r hr) i) = turanPartSize n r i.1 := by
  rw [← Fintype.card_coe, ← Fintype.card_fin (turanPartSize n r i.1)]
  refine Fintype.card_congr ⟨fun v ↦ ⟨v.1.1 / r, ?_⟩, fun q ↦ ⟨⟨r * q.1 + i.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · have hvi : v.1.1 % r = i.1 := Fin.ext_iff.mp ((mem_cpart_iff (c3 n r hr) i v.1).mp v.2)
    have hdiv := Nat.div_add_mod v.1.1 r; have hndiv := Nat.div_add_mod n r
    rw [turanPartSize_def]; split_ifs with hi
    · exact Nat.lt_of_mul_lt_mul_left (by linarith [v.1.2, Nat.mod_lt n hr, i.2] :
        r * (v.1.1 / r) < r * (n / r + 1))
    · have : n % r ≤ i.1 := by omega
      exact Nat.lt_of_mul_lt_mul_left (by linarith [v.1.2] : r * (v.1.1 / r) < r * (n / r))
  · have hq : q.1 < n / r + if i.1 < n % r then 1 else 0 := by
      rw [← turanPartSize_def]; exact q.2
    have hndiv := Nat.div_add_mod n r; split_ifs at hq with hi
    · have hm : r * q.1 ≤ r * (n / r) := Nat.mul_le_mul_left r (by omega); linarith
    · have hm : r * (q.1 + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r (by omega)
      have hle : r * (n / r) ≤ n := by omega
      rw [mul_add, mul_one] at hm
      linarith [i.2, hle]
  · rw [mem_cpart_iff]; ext; simp only [c3, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.2]
  · intro v; ext
    have hvi : v.1.1 % r = i.1 := Fin.ext_iff.mp ((mem_cpart_iff (c3 n r hr) i v.1).mp v.2)
    simpa [hvi] using Nat.div_add_mod v.1.1 r
  · intro q; ext; simp only [Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]

/-- **Construction 3 edge count** (`Katona.tex:178`): `e(G₃) = t_r(n) + 1`. -/
theorem card_edgeFinset_graphG3 {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    #(graphG3 n r).edgeFinset = turanNumber n r + 1 := by
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  let vr : Fin n := ⟨r, by omega⟩; let vr1 : Fin n := ⟨r + 1, by omega⟩
  let e01 : Sym2 (Fin n) := s(v0, v1); let e0r : Sym2 (Fin n) := s(v0, vr)
  let e1r1 : Sym2 (Fin n) := s(v1, vr1)
  have hmod1 : 1 % r = 1 := Nat.mod_eq_of_lt hr
  have he01 : e01 ∈ (turanGraph n r).edgeFinset := by
    rw [mem_edgeFinset]; change (turanGraph n r).Adj v0 v1; rw [turanGraph_adj]; simp [v0, v1,
      hmod1]
  have he0r : e0r ∉ (turanGraph n r).edgeFinset := by
    rw [mem_edgeFinset]; change ¬ (turanGraph n r).Adj v0 vr; rw [turanGraph_adj]; simp [v0, vr]
  have he1r1 : e1r1 ∉ (turanGraph n r).edgeFinset := by
    rw [mem_edgeFinset]; change ¬ (turanGraph n r).Adj v1 vr1; rw [turanGraph_adj]
    simp [v1, vr1, hmod1, Nat.add_mod_left]
  have hne : e0r ≠ e1r1 := fun h ↦ by
    have hv : v0 ∈ e1r1 := h ▸ (by simp [e0r] : v0 ∈ e0r)
    simp only [e1r1, Sym2.mem_iff, Fin.ext_iff, v0, v1, vr1] at hv; omega
  have hedge : (graphG3 n r).edgeFinset =
      insert e0r (insert e1r1 ((turanGraph n r).edgeFinset.erase e01)) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_insert, mem_insert, mem_erase, mem_edgeFinset]
    change (graphG3 n r).Adj a b ↔ _
    have hs : ∀ x y : Fin n,
        s(a, b) = s(x, y) ↔ (a.1 = x.1 ∧ b.1 = y.1) ∨ (a.1 = y.1 ∧ b.1 = x.1) :=
      fun x y ↦ by simp only [Sym2.eq_iff, Fin.ext_iff]
    rw [ne_eq, hs v0 v1, hs v0 vr, hs v1 vr1]
    dsimp only [v0, v1, vr, vr1]
    change (a ≠ b ∧ (((turanGraph n r).Adj a b ∧ ¬ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0))) ∨
      ((a.1 = 0 ∧ b.1 = r) ∨ (a.1 = r ∧ b.1 = 0)) ∨
      ((a.1 = 1 ∧ b.1 = r + 1) ∨ (a.1 = r + 1 ∧ b.1 = 1)))) ↔
      ((a.1 = 0 ∧ b.1 = r) ∨ (a.1 = r ∧ b.1 = 0)) ∨
      ((a.1 = 1 ∧ b.1 = r + 1) ∨ (a.1 = r + 1 ∧ b.1 = 1)) ∨
      ¬ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0)) ∧ (turanGraph n r).Adj a b
    constructor
    · rintro ⟨_, ⟨ht, hn01⟩ | h0r | h1r1⟩
      · exact Or.inr (Or.inr ⟨hn01, ht⟩)
      · exact Or.inl h0r
      · exact Or.inr (Or.inl h1r1)
    · rintro (h0r | h1r1 | ⟨hn01, ht⟩)
      · exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, Or.inr (Or.inl h0r)⟩
      · exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, Or.inr (Or.inr h1r1)⟩
      · exact ⟨ht.ne, Or.inl ⟨ht, hn01⟩⟩
  have h1 : e1r1 ∉ (turanGraph n r).edgeFinset.erase e01 := fun h ↦ he1r1 (mem_of_mem_erase h)
  have h0 : e0r ∉ insert e1r1 ((turanGraph n r).edgeFinset.erase e01) :=
    fun h ↦ (mem_insert.mp h).elim hne fun h' ↦ he0r (mem_of_mem_erase h')
  rw [hedge, card_insert_of_notMem h0, card_insert_of_notMem h1, card_erase_of_mem he01]
  have hpos : 1 ≤ #(turanGraph n r).edgeFinset := Finset.card_pos.mpr ⟨e01, he01⟩
  change #(turanGraph n r).edgeFinset - 1 + 1 + 1 = #(turanGraph n r).edgeFinset + 1; omega

private lemma c3_val (n r : ℕ) (hr : 0 < r) (v : Fin n) : (c3 n r hr v).1 = v.1 % r := rfl

private def g3i0 (r : ℕ) (hr : 2 ≤ r) : Fin r := ⟨0, by omega⟩
private def g3i1 (r : ℕ) (hr : 2 ≤ r) : Fin r := ⟨1, by omega⟩
private def g3v0 (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) : Fin n := ⟨0, by omega⟩
private def g3v1 (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) : Fin n := ⟨1, by omega⟩
private def g3vr (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) : Fin n := ⟨r, by omega⟩
private def g3vr1 (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) : Fin n := ⟨r + 1, by omega⟩

private def g3B0 (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) (j : Fin r) : Finset (Fin n) :=
  let c := c3 n r (by omega)
  if j = g3i1 r hr then (cpart c j).erase (g3v1 n r hr hn) else cpart c j

private def g3B1 (n r : ℕ) (hr : 2 ≤ r) (hn : 2 * r ≤ n) (j : Fin r) : Finset (Fin n) :=
  let c := c3 n r (by omega)
  if j = g3i0 r hr then (cpart c j).erase (g3v0 n r hr hn) else cpart c j

private lemma g3A0_sub {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    ({g3v0 n r hr hn, g3vr n r hr hn} : Finset (Fin n)) ⊆
      cpart (c3 n r (by omega)) (g3i0 r hr) := by
  intro w hw
  rw [mem_cpart_iff]
  rcases mem_insert.mp hw with rfl | hw
  · rfl
  · rw [mem_singleton.mp hw]
    ext
    simp [c3_val, g3vr, g3i0]

private lemma g3A1_sub {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    ({g3v1 n r hr hn, g3vr1 n r hr hn} : Finset (Fin n)) ⊆
      cpart (c3 n r (by omega)) (g3i1 r hr) := by
  intro w hw
  rw [mem_cpart_iff]
  rcases mem_insert.mp hw with rfl | hw
  · ext
    simp [c3_val, g3v1, g3i1, Nat.mod_eq_of_lt hr]
  · rw [mem_singleton.mp hw]
    ext
    simp [c3_val, g3vr1, g3i1, Nat.add_mod_left, Nat.mod_eq_of_lt hr]

private lemma g3B0_sub {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    ∀ j ∈ Finset.univ.erase (g3i0 r hr), g3B0 n r hr hn j ⊆ cpart (c3 n r (by omega)) j := by
  intro j _ w hw
  dsimp only [g3B0] at hw
  split_ifs at hw
  · exact mem_of_mem_erase hw
  · exact hw

private lemma g3B1_sub {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    ∀ j ∈ Finset.univ.erase (g3i1 r hr), g3B1 n r hr hn j ⊆ cpart (c3 n r (by omega)) j := by
  intro j _ w hw
  dsimp only [g3B1] at hw
  split_ifs at hw
  · exact mem_of_mem_erase hw
  · exact hw

private lemma graphG3_cliqueFinset_eq {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    (graphG3 n r).cliqueFinset (r + 1) =
      cliqueExt (g3i0 r hr) {g3v0 n r hr hn, g3vr n r hr hn} (g3B0 n r hr hn) ∪
      cliqueExt (g3i1 r hr) {g3v1 n r hr hn, g3vr1 n r hr hn} (g3B1 n r hr hn) := by
  let c := c3 n r (by omega)
  let i0 := g3i0 r hr; let i1 := g3i1 r hr
  let v0 := g3v0 n r hr hn; let v1 := g3v1 n r hr hn
  let vr := g3vr n r hr hn; let vr1 := g3vr1 n r hr hn
  let B0 := g3B0 n r hr hn; let B1 := g3B1 n r hr hn
  have hmod1 : 1 % r = 1 := Nat.mod_eq_of_lt hr
  have hA0_sub : ({v0, vr} : Finset (Fin n)) ⊆ cpart c i0 := g3A0_sub hr hn
  have hA1_sub : ({v1, vr1} : Finset (Fin n)) ⊆ cpart c i1 := g3A1_sub hr hn
  have hB0_sub : ∀ j ∈ Finset.univ.erase i0, B0 j ⊆ cpart c j := g3B0_sub hr hn
  have hB1_sub : ∀ j ∈ Finset.univ.erase i1, B1 j ⊆ cpart c j := g3B1_sub hr hn
  have hB0_ne : ∀ j ∈ Finset.univ.erase i0, ∀ w ∈ B0 j, w.1 ≠ 0 ∧ w.1 ≠ 1 := fun j hj w hw ↦ by
    have hcw : w.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j w).mp (hB0_sub j hj hw))
    refine ⟨fun h0 ↦ (mem_erase.mp hj).1 (Fin.ext (by rw [← hcw, h0]; rfl)), fun h1 ↦ ?_⟩
    have hj1 : j = i1 := Fin.ext (by rw [← hcw, h1, hmod1]; rfl)
    dsimp only [B0, g3B0] at hw
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hj1).elim)] at hw
    exact (mem_erase.mp hw).1 (Fin.ext h1)
  have hB1_ne : ∀ j ∈ Finset.univ.erase i1, ∀ w ∈ B1 j, w.1 ≠ 0 ∧ w.1 ≠ 1 := fun j hj w hw ↦ by
    have hcw : w.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j w).mp (hB1_sub j hj hw))
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ (mem_erase.mp hj).1 (Fin.ext (by rw [← hcw, h1, hmod1]; rfl))⟩
    have hj0 : j = i0 := Fin.ext (by rw [← hcw, h0]; rfl)
    dsimp only [B1, g3B1] at hw
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hj0).elim)] at hw
    exact (mem_erase.mp hw).1 (Fin.ext h0)
  have hA0_card : ({v0, vr} : Finset (Fin n)).card = 2 :=
    card_pair (fun h ↦ by have hv := congrArg Fin.val h; simp [v0, vr, g3v0, g3vr] at hv; omega)
  have hA1_card : ({v1, vr1} : Finset (Fin n)).card = 2 :=
    card_pair (fun h ↦ by have hv := congrArg Fin.val h; simp [v1, vr1, g3v1, g3vr1] at hv; omega)
  have hsub0 : cliqueExt i0 {v0, vr} B0 ⊆ (graphG3 n r).cliqueFinset (r + 1) :=
    cliqueExt_subset (graphG3 n r) c i0 {v0, vr} B0 hA0_sub hA0_card
      (fun x hx y hy hxy ↦ by
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨hxy, Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
        · exact (hxy rfl).elim)
      hB0_sub
      (fun j hj w hw u hu ↦ by
        have hcw : c w = j := (mem_cpart_iff c j w).mp (hB0_sub j hj hw)
        have hcu : c u = i0 := (mem_cpart_iff c i0 u).mp (hA0_sub hu)
        have hne_uw : u ≠ w := fun h ↦ (mem_erase.mp hj).1 (hcw.symm.trans (h ▸ hcu))
        have hadj : (turanGraph n r).Adj u w := fun h ↦
          (mem_erase.mp hj).1 (hcw.symm.trans ((Fin.ext h).symm.trans hcu))
        have hu1 : u.1 ≠ 1 := fun h1 ↦ by
          have : u.1 % r = 0 := by simpa [c, c3_val, i0, g3i0] using congrArg Fin.val hcu
          rw [h1, hmod1] at this; omega
        exact ⟨hne_uw, Or.inl ⟨hadj,
          fun h ↦ h.elim (fun ⟨_, hw1⟩ ↦ (hB0_ne j hj w hw).2 hw1) (fun ⟨hu1', _⟩ ↦ hu1 hu1')⟩⟩)
      (fun j₁ hj₁ j₂ hj₂ hjne w₁ hw₁ w₂ hw₂ ↦ by
        have hcw₁ : c w₁ = j₁ := (mem_cpart_iff c j₁ w₁).mp (hB0_sub j₁ hj₁ hw₁)
        have hcw₂ : c w₂ = j₂ := (mem_cpart_iff c j₂ w₂).mp (hB0_sub j₂ hj₂ hw₂)
        exact ⟨fun h ↦ hjne (hcw₁.symm.trans (h ▸ hcw₂)), Or.inl ⟨fun h ↦
          hjne (hcw₁.symm.trans (Fin.ext h |>.trans hcw₂)),
          fun h ↦ h.elim (fun ⟨hw, _⟩ ↦ (hB0_ne j₁ hj₁ w₁ hw₁).1 hw)
            (fun ⟨hw, _⟩ ↦ (hB0_ne j₁ hj₁ w₁ hw₁).2 hw)⟩⟩)
  have hsub1 : cliqueExt i1 {v1, vr1} B1 ⊆ (graphG3 n r).cliqueFinset (r + 1) :=
    cliqueExt_subset (graphG3 n r) c i1 {v1, vr1} B1 hA1_sub hA1_card
      (fun x hx y hy hxy ↦ by
        simp only [mem_coe, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨hxy, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · exact (hxy rfl).elim)
      hB1_sub
      (fun j hj w hw u hu ↦ by
        have hcw : c w = j := (mem_cpart_iff c j w).mp (hB1_sub j hj hw)
        have hcu : c u = i1 := (mem_cpart_iff c i1 u).mp (hA1_sub hu)
        have hne_uw : u ≠ w := fun h ↦ (mem_erase.mp hj).1 (hcw.symm.trans (h ▸ hcu))
        have hadj : (turanGraph n r).Adj u w := fun h ↦
          (mem_erase.mp hj).1 (hcw.symm.trans ((Fin.ext h).symm.trans hcu))
        have hu0 : u.1 ≠ 0 := fun h0 ↦ by
          have : u.1 % r = 1 := by simpa [c, c3_val, i1, g3i1] using congrArg Fin.val hcu
          rw [h0, Nat.zero_mod] at this; omega
        exact ⟨hne_uw, Or.inl ⟨hadj,
          fun h ↦ h.elim (fun ⟨hu0', _⟩ ↦ hu0 hu0') (fun ⟨_, hw0⟩ ↦ (hB1_ne j hj w hw).1 hw0)⟩⟩)
      (fun j₁ hj₁ j₂ hj₂ hjne w₁ hw₁ w₂ hw₂ ↦ by
        have hcw₁ : c w₁ = j₁ := (mem_cpart_iff c j₁ w₁).mp (hB1_sub j₁ hj₁ hw₁)
        have hcw₂ : c w₂ = j₂ := (mem_cpart_iff c j₂ w₂).mp (hB1_sub j₂ hj₂ hw₂)
        exact ⟨fun h ↦ hjne (hcw₁.symm.trans (h ▸ hcw₂)), Or.inl ⟨fun h ↦
          hjne (hcw₁.symm.trans (Fin.ext h |>.trans hcw₂)),
          fun h ↦ h.elim (fun ⟨hw, _⟩ ↦ (hB1_ne j₁ hj₁ w₁ hw₁).1 hw)
            (fun ⟨hw, _⟩ ↦ (hB1_ne j₁ hj₁ w₁ hw₁).2 hw)⟩⟩)
  refine Subset.antisymm (fun C hC ↦ ?_) (union_subset hsub0 hsub1)
  rw [mem_cliqueFinset_iff] at hC
  have hlt : (Finset.univ : Finset (Fin r)).card < C.card := by
    rw [card_univ, Fintype.card_fin, hC.card_eq]; omega
  obtain ⟨u, hu, v, hv, huv, hceq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt fun x _ ↦ mem_univ (c x)
  have hmod : u.1 % r = v.1 % r := Fin.ext_iff.mp hceq
  rcases (hC.isClique hu hv huv).2 with ⟨htur, _⟩ | h0r | h1r1
  · exact absurd hmod htur
  · have hA0C : ({v0, vr} : Finset (Fin n)) ⊆ C := fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw
      · rcases h0r with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Fin.ext h1 : u = v0) ▸ hu
        · exact (Fin.ext h2 : v = v0) ▸ hv
      · rw [mem_singleton.mp hw]
        rcases h0r with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (Fin.ext h2 : v = vr) ▸ hv
        · exact (Fin.ext h1 : u = vr) ▸ hu
    have hv0C : v0 ∈ C := hA0C (mem_insert_self _ _)
    have hv1nC : v1 ∉ C := fun hv1C ↦ by
      have ha := hC.isClique hv0C hv1C (fun h ↦ by
        have hv' := congrArg Fin.val h; simp [v0, v1, g3v0, g3v1] at hv')
      rcases ha.2 with ⟨_, hn'⟩ | h | h
      · exact hn' (Or.inl ⟨rfl, rfl⟩)
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v0, v1, g3v0, g3v1] at h1 h2 <;> omega
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v0, v1, g3v0, g3v1] at h1 h2 <;> omega
    have hCA0 : C ∩ cpart c i0 = {v0, vr} := by
      refine Subset.antisymm (fun w hw ↦ ?_) (subset_inter hA0C hA0_sub)
      obtain ⟨hwC, hcw⟩ := mem_inter.mp hw
      have hw0 : w.1 % r = 0 := Fin.ext_iff.mp ((mem_cpart_iff c i0 w).mp hcw)
      by_cases hwv0 : w = v0
      · exact hwv0 ▸ mem_insert_self _ _
      · rcases (hC.isClique hwC hv0C hwv0).2 with ⟨ht, _⟩ | h | h
        · exact absurd (by simp [v0, g3v0, hw0]) ht
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (Fin.ext h1 : w = v0) hwv0
          · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h1 : w = vr))
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v0, g3v0] at h1 h2 <;> omega
    refine mem_union_left _ (mem_cliqueExt_of_inter (graphG3 n r) c i0 {v0, vr} B0
      hA0_card hC hCA0 fun j hj ↦ ⟨card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ ?_, ?_⟩)
    · obtain ⟨hxC, hcx⟩ := mem_inter.mp hx; obtain ⟨hyC, hcy⟩ := mem_inter.mp hy
      have hxj : x.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j x).mp hcx)
      have hyj : y.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j y).mp hcy)
      have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      rcases (hC.isClique hxC hyC hxy).2 with ⟨ht, _⟩ | h | h
      · exact ht (hxj.trans hyj.symm)
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hj0 (by rw [← hxj, h1, Nat.zero_mod])
        · exact hj0 (by rw [← hyj, h2, Nat.zero_mod])
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv1nC ((Fin.ext h1 : x = v1) ▸ hxC)
        · exact hv1nC ((Fin.ext h2 : y = v1) ▸ hyC)
    · dsimp only [B0, g3B0]; split_ifs with hj1
      · intro w hw; obtain ⟨hwC, hcw⟩ := mem_inter.mp hw
        exact mem_erase.mpr ⟨fun h ↦ hv1nC (by subst h; exact hwC), hcw⟩
      · exact inter_subset_right
  · have hA1C : ({v1, vr1} : Finset (Fin n)) ⊆ C := fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw
      · rcases h1r1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Fin.ext h1 : u = v1) ▸ hu
        · exact (Fin.ext h2 : v = v1) ▸ hv
      · rw [mem_singleton.mp hw]
        rcases h1r1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (Fin.ext h2 : v = vr1) ▸ hv
        · exact (Fin.ext h1 : u = vr1) ▸ hu
    have hv1C : v1 ∈ C := hA1C (mem_insert_self _ _)
    have hv0nC : v0 ∉ C := fun hv0C ↦ by
      have ha := hC.isClique hv0C hv1C (fun h ↦ by
        have hv' := congrArg Fin.val h; simp [v0, v1, g3v0, g3v1] at hv')
      rcases ha.2 with ⟨_, hn'⟩ | h | h
      · exact hn' (Or.inl ⟨rfl, rfl⟩)
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v0, v1, g3v0, g3v1] at h1 h2 <;> omega
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v0, v1, g3v0, g3v1] at h1 h2 <;> omega
    have hCA1 : C ∩ cpart c i1 = {v1, vr1} := by
      refine Subset.antisymm (fun w hw ↦ ?_) (subset_inter hA1C hA1_sub)
      obtain ⟨hwC, hcw⟩ := mem_inter.mp hw
      have hw1 : w.1 % r = 1 := Fin.ext_iff.mp ((mem_cpart_iff c i1 w).mp hcw)
      by_cases hwv1 : w = v1
      · exact hwv1 ▸ mem_insert_self _ _
      · rcases (hC.isClique hwC hv1C hwv1).2 with ⟨ht, _⟩ | h | h
        · exact absurd (by simp [v1, g3v1, hw1, hmod1]) ht
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [v1, g3v1] at h1 h2 <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (Fin.ext h1 : w = v1) hwv1
          · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext h1 : w = vr1))
    refine mem_union_right _ (mem_cliqueExt_of_inter (graphG3 n r) c i1 {v1, vr1} B1
      hA1_card hC hCA1 fun j hj ↦ ⟨card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ ?_, ?_⟩)
    · obtain ⟨hxC, hcx⟩ := mem_inter.mp hx; obtain ⟨hyC, hcy⟩ := mem_inter.mp hy
      have hxj : x.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j x).mp hcx)
      have hyj : y.1 % r = j.1 := Fin.ext_iff.mp ((mem_cpart_iff c j y).mp hcy)
      have hj1 : j.1 ≠ 1 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      rcases (hC.isClique hxC hyC hxy).2 with ⟨ht, _⟩ | h | h
      · exact ht (hxj.trans hyj.symm)
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hv0nC ((Fin.ext h1 : x = v0) ▸ hxC)
        · exact hv0nC ((Fin.ext h2 : y = v0) ▸ hyC)
      · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hj1 (by rw [← hxj, h1, hmod1])
        · exact hj1 (by rw [← hyj, h2, hmod1])
    · dsimp only [B1, g3B1]; split_ifs with hj0
      · intro w hw; obtain ⟨hwC, hcw⟩ := mem_inter.mp hw
        exact mem_erase.mpr ⟨fun h ↦ hv0nC (by subst h; exact hwC), hcw⟩
      · exact inter_subset_right

/-- **Construction 3 `(r + 1)`-clique count** (`Katona.tex:180`):
`#((graphG3 n r).cliqueFinset (r + 1)) = g3CliqueFormula n r`. -/
theorem card_cliqueFinset_graphG3 {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    #((graphG3 n r).cliqueFinset (r + 1)) = g3CliqueFormula n r := by
  let c := c3 n r (by omega)
  let i0 := g3i0 r hr; let i1 := g3i1 r hr
  let v0 := g3v0 n r hr hn; let v1 := g3v1 n r hr hn
  let vr := g3vr n r hr hn; let vr1 := g3vr1 n r hr hn
  let B0 := g3B0 n r hr hn; let B1 := g3B1 n r hr hn
  have hA0_sub : ({v0, vr} : Finset (Fin n)) ⊆ cpart c i0 := g3A0_sub hr hn
  have hA1_sub : ({v1, vr1} : Finset (Fin n)) ⊆ cpart c i1 := g3A1_sub hr hn
  have hB0_sub : ∀ j ∈ Finset.univ.erase i0, B0 j ⊆ cpart c j := g3B0_sub hr hn
  have hB1_sub : ∀ j ∈ Finset.univ.erase i1, B1 j ⊆ cpart c j := g3B1_sub hr hn
  have hi01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1, g3i0, g3i1] at hv
  have hA0_card : ({v0, vr} : Finset (Fin n)).card = 2 :=
    card_pair (fun h ↦ by have hv := congrArg Fin.val h; simp [v0, vr, g3v0, g3vr] at hv; omega)
  have hdisj := disjoint_cliqueExt_diff c hi01 {v0, vr} {v1, vr1} B0 B1
    hA0_sub hA1_sub hA0_card hB0_sub hB1_sub
  rw [graphG3_cliqueFinset_eq hr hn, card_union_of_disjoint hdisj,
    cliqueExt_card c i0 {v0, vr} B0 hA0_sub hB0_sub,
    cliqueExt_card c i1 {v1, vr1} B1 hA1_sub hB1_sub]
  have hv1_mem : v1 ∈ cpart c i1 := by
    rw [mem_cpart_iff]; ext; rw [c3_val]; simp [v1, i1, g3v1, g3i1, Nat.mod_eq_of_lt hr]
  have hv0_mem : v0 ∈ cpart c i0 := by rw [mem_cpart_iff]; rfl
  let J := (Finset.univ.erase i0).erase i1
  have hprod0 : ∏ j ∈ Finset.univ.erase i0, (B0 j).card =
      (turanPartSize n r 1 - 1) * ∏ j ∈ J, turanPartSize n r j.1 := by
    rw [← mul_prod_erase (Finset.univ.erase i0) (fun j ↦ (B0 j).card)
      (mem_erase.mpr ⟨hi01.symm, mem_univ _⟩)]
    congr 1
    · dsimp only [B0, g3B0, i1, v1]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), card_erase_of_mem hv1_mem, card_cpart_c3]
      rfl
    · refine prod_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ g3i1 r hr := (mem_erase.mp hj).1
      dsimp only [B0, g3B0]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim)]
      exact card_cpart_c3 n r (by omega) j
  have hprod1 : ∏ j ∈ Finset.univ.erase i1, (B1 j).card =
      (turanPartSize n r 0 - 1) * ∏ j ∈ J, turanPartSize n r j.1 := by
    rw [← mul_prod_erase (Finset.univ.erase i1) (fun j ↦ (B1 j).card)
      (mem_erase.mpr ⟨hi01, mem_univ _⟩)]
    congr 1
    · dsimp only [B1, g3B1, i0, v0]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), card_erase_of_mem hv0_mem, card_cpart_c3]
      rfl
    · rw [erase_right_comm]; refine prod_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ g3i0 r hr := (mem_erase.mp (mem_erase.mp hj).2).1
      dsimp only [B1, g3B1]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hj0 h).elim)]
      exact card_cpart_c3 n r (by omega) j
  have hprod_rest : ∏ j ∈ J, turanPartSize n r j.1 =
      ∏ i ∈ (Finset.range r).filter (2 ≤ ·), turanPartSize n r i :=
    prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ by
        rw [mem_erase, mem_erase] at hj
        exact mem_filter.mpr ⟨mem_range.mpr j.2, by
          have : j.1 ≠ 0 := fun h ↦ hj.2.1 (Fin.ext h)
          have : j.1 ≠ 1 := fun h ↦ hj.1 (Fin.ext h); omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ by
        rw [mem_filter, mem_range] at hi
        exact ⟨⟨i, hi.1⟩, mem_erase.mpr
          ⟨fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i1, g3i1]; omega),
          mem_erase.mpr ⟨fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i0, g3i0]; omega),
            mem_univ _⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hge0 : 1 ≤ turanPartSize n r 0 := by
    have := card_erase_add_one hv0_mem; rw [card_cpart_c3] at this
    change #( (cpart c i0).erase v0 ) + 1 = turanPartSize n r 0 at this; omega
  have hge1 : 1 ≤ turanPartSize n r 1 := by
    have := card_erase_add_one hv1_mem; rw [card_cpart_c3] at this
    change #( (cpart c i1).erase v1 ) + 1 = turanPartSize n r 1 at this; omega
  rw [hprod0, hprod1, hprod_rest, ← add_mul, g3CliqueFormula_def]; congr 1; omega

private lemma exists_disjoint_cliques_graphG3 {n r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n) :
    ∃ C₁ ∈ (graphG3 n r).cliqueFinset (r + 1), ∃ C₂ ∈ (graphG3 n r).cliqueFinset (r + 1),
      Disjoint C₁ C₂ := by
  have hn' : 2 * r ≤ n := by omega
  let i0 := g3i0 r hr; let i1 := g3i1 r hr
  let B0 := g3B0 n r hr hn'; let B1 := g3B1 n r hr hn'
  let w0 : Fin n := ⟨2 * r + 1, by omega⟩; let w1 : Fin n := ⟨2 * r, by omega⟩
  have hw0_mem : ∀ j : Finset.univ.erase i0,
      (if j.1 = i1 then w0 else ⟨j.1.1, by omega⟩) ∈ B0 j.1 := fun j ↦ by
    split_ifs with hj1
    · rw [hj1]; dsimp only [B0, g3B0]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mem_erase, mem_cpart_iff]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [w0, g3v1] at hv; omega, ?_⟩
      ext; rw [c3_val]; simp [w0, i1, g3i1, Nat.add_mod, Nat.mod_eq_of_lt hr]
    · dsimp only [B0, g3B0]; rw [ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim), mem_cpart_iff]
      ext; rw [c3_val]; simp [Nat.mod_eq_of_lt j.1.2]
  have hw1_mem : ∀ j : Finset.univ.erase i1,
      (if j.1 = i0 then w1 else ⟨r + j.1.1, by omega⟩) ∈ B1 j.1 := fun j ↦ by
    split_ifs with hj0
    · rw [hj0]; dsimp only [B1, g3B1]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mem_erase, mem_cpart_iff]
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; simp [w1, g3v0] at hv; omega, ?_⟩
      ext; rw [c3_val]; simp [w1, i0, g3i0]
    · dsimp only [B1, g3B1]; rw [ite_eq_right_iff.mpr (fun h ↦ (hj0 h).elim), mem_cpart_iff]
      ext; rw [c3_val]; simp [Nat.add_mod_left, Nat.mod_eq_of_lt j.1.2]
  let C₁ := mkExtClique (α := i0) (B := B0) {g3v0 n r hr hn', g3vr n r hr hn'}
    fun j ↦ ⟨_, hw0_mem j⟩
  let C₂ := mkExtClique (α := i1) (B := B1) {g3v1 n r hr hn', g3vr1 n r hr hn'}
    fun j ↦ ⟨_, hw1_mem j⟩
  have hge := graphG3_cliqueFinset_eq hr hn'
  refine ⟨C₁, hge ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    C₂, hge ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ _)),
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  have h1 : x.1 = 0 ∨ x.1 = r ∨ x.1 = 2 * r + 1 ∨ (2 ≤ x.1 ∧ x.1 < r) := by
    simp only [C₁, mkExtClique, mem_union, mem_image, mem_univ, true_and, mem_insert,
      mem_singleton] at hx1
    rcases hx1 with (rfl | rfl) | ⟨j, hj⟩
    · left; rfl
    · right; left; rfl
    · have hv := congrArg Fin.val hj
      split_ifs at hv with hj1
      · right; right; left; simpa [w0] using hv.symm
      · right; right; right
        have hj0 : j.1.1 ≠ 0 := fun h ↦ (mem_erase.mp j.2).1 (Fin.ext h)
        have hj1' : j.1.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        have hlt := j.1.2
        dsimp only at hv
        have hxv : x.1 = j.1.1 := hv.symm
        rw [hxv]; omega
  have h2 : x.1 = 1 ∨ x.1 = r + 1 ∨ x.1 = 2 * r ∨ (r + 2 ≤ x.1 ∧ x.1 < 2 * r) := by
    simp only [C₂, mkExtClique, mem_union, mem_image, mem_univ, true_and, mem_insert,
      mem_singleton] at hx2
    rcases hx2 with (rfl | rfl) | ⟨j, hj⟩
    · left; rfl
    · right; left; rfl
    · have hv := congrArg Fin.val hj
      split_ifs at hv with hj0
      · right; right; left; simpa [w1] using hv.symm
      · right; right; right
        have hj0' : j.1.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hj1 : j.1.1 ≠ 1 := fun h ↦ (mem_erase.mp j.2).1 (Fin.ext h)
        have hlt := j.1.2
        dsimp only at hv
        have hxv : x.1 = r + j.1.1 := hv.symm
        rw [hxv]; omega
  omega

/-- **Construction 3 empty `(r + 1)`-clique intersection** (`Katona.tex:185`):
for `2 ≤ r` and `3 * r ≤ n`, all `(r + 1)`-cliques of `G₃` have empty intersection. -/
theorem inter_cliqueFinset_graphG3_eq_empty {n r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n) :
    (⋂ C ∈ (graphG3 n r).cliqueFinset (r + 1), (C : Set (Fin n))) = ∅ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hdisj⟩ := exists_disjoint_cliques_graphG3 hr hn
  rw [Set.eq_empty_iff_forall_notMem]; intro v hv; rw [Set.mem_iInter₂] at hv
  exact Finset.disjoint_left.mp hdisj (hv C₁ hC₁) (hv C₂ hC₂)

/-- **Construction 3 clique covering number** (`Katona.tex:178`):
`τ_{r+1}(G₃) = 2` for `2 ≤ r` and `3 * r ≤ n`. -/
theorem cliqueCoveringNumber_graphG3 {n r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n) :
    cliqueCoveringNumber (graphG3 n r) (r + 1) = 2 := by
  obtain ⟨C₁, hC₁, _⟩ := exists_disjoint_cliques_graphG3 hr hn
  have hge : 2 ≤ cliqueCoveringNumber (graphG3 n r) (r + 1) :=
    (cliqueCoveringNumber_ge_two_iff_empty_inter (graphG3 n r)
      ⟨C₁, hC₁⟩).mpr (inter_cliqueFinset_graphG3_eq_empty hr hn)
  let v0 := g3v0 n r hr (by omega : 2 * r ≤ n)
  let v1 := g3v1 n r hr (by omega : 2 * r ≤ n)
  have hcov : IsCliqueCoveringSet (graphG3 n r) (r + 1) {v0, v1} := by
    rw [isCliqueCoveringSet_iff_cliqueFinset]; intro C hC
    rw [graphG3_cliqueFinset_eq hr (by omega)] at hC
    rcases mem_union.mp hC with hC0 | hC1
    · obtain ⟨f, -, rfl⟩ := mem_image.mp hC0
      exact ⟨v0, mem_inter.mpr ⟨mem_union_left _ (mem_insert_self _ _), mem_insert_self _ _⟩⟩
    · obtain ⟨f, -, rfl⟩ := mem_image.mp hC1
      exact ⟨v1, mem_inter.mpr ⟨mem_union_left _ (mem_insert_self _ _),
        mem_insert_of_mem (mem_singleton_self _)⟩⟩
  exact le_antisymm ((cliqueCoveringNumber_le_card (graphG3 n r) hcov).trans card_le_two) hge

/-! ### 3. Balanced-Partition Classification and Product Bounds -/

private lemma sum_sq_le_sq_of_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (h : ∑ i ∈ s, f i = n) : ∑ i ∈ s, f i ^ 2 ≤ n ^ 2 := calc
  ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, f i * f i := by simp [sq]
  _ ≤ ∑ i ∈ s, f i * n := sum_le_sum fun i hi ↦
      Nat.mul_le_mul_left _ (h ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  _ = n ^ 2 := by rw [← sum_mul, h, sq]

private lemma two_mul_turanNumber_eq (n r : ℕ) (hr : 0 < r) :
    2 * turanNumber n r = n ^ 2 - ∑ i : Fin r, (turanPartSize n r i.1) ^ 2 := by
  classical
  let c := c3 n r hr
  have hcomp : #(completeMultipartite c).edgeFinset = turanNumber n r :=
    card_bij (fun e _ ↦ e)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset] at he ⊢; change (completeMultipartite c).Adj u v at he
        rw [completeMultipartite_adj] at he; change (turanGraph n r).Adj u v; rw [turanGraph_adj]
        exact fun h ↦ he (Fin.ext h))
      (fun _ _ _ _ h ↦ h)
      (fun e he ↦ ⟨e, by
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset] at he ⊢; change (turanGraph n r).Adj u v at he
        rw [turanGraph_adj] at he; change (completeMultipartite c).Adj u v
        rw [completeMultipartite_adj]
        exact fun h ↦ he (congrArg Fin.val h), rfl⟩)
  rw [← hcomp, two_mul_card_edgeFinset_completeMultipartite c, Fintype.card_fin]
  congr 2; ext i; rw [← card_cpart_c3 n r hr i]; rfl

private lemma sum_quad_eq_of_completeMultipartite {V : Type*} [Fintype V] {r : ℕ} (hr : 0 < r)
    (c : V → Fin r) :
    let n := Fintype.card V; let m : ℤ := (n / r : ℕ)
    ∑ i : Fin r, ((#(cpart c i) : ℤ) - m) * ((#(cpart c i) : ℤ) - m - 1) =
      2 * ((turanNumber n r : ℤ) - (#(completeMultipartite c).edgeFinset : ℤ)) := by
  intro n m; let a (i : Fin r) := #(cpart c i); let b (i : Fin r) := turanPartSize n r i.1
  have hsum_a : ∑ i : Fin r, a i = n := sum_cpart_card c
  have hsum_b : ∑ i : Fin r, b i = n := by simpa [b, card_cpart_c3] using sum_cpart_card (c3 n r hr)
  have hsq_a := sum_sq_le_sq_of_sum_eq Finset.univ a n hsum_a
  have hsq_b := sum_sq_le_sq_of_sum_eq Finset.univ b n hsum_b
  have ha_eq := two_mul_card_edgeFinset_completeMultipartite c
  have hb_eq := two_mul_turanNumber_eq n r hr
  have haZ : (2 * #(completeMultipartite c).edgeFinset : ℤ) + ∑ i : Fin r, (a i : ℤ) ^ 2 =
    (n : ℤ) ^ 2 := by
    have ha' : 2 * #(completeMultipartite c).edgeFinset = n ^ 2 - ∑ i : Fin r, a i ^ 2 := ha_eq
    exact_mod_cast (by omega : 2 * #(completeMultipartite c).edgeFinset + ∑ i : Fin r, a i ^ 2 =
      n ^ 2)
  have hbZ : (2 * turanNumber n r : ℤ) + ∑ i : Fin r, (b i : ℤ) ^ 2 = (n : ℤ) ^ 2 := by
    have hb' : 2 * turanNumber n r = n ^ 2 - ∑ i : Fin r, b i ^ 2 := hb_eq
    exact_mod_cast (by omega : 2 * turanNumber n r + ∑ i : Fin r, b i ^ 2 = n ^ 2)
  have hb0 : ∀ i : Fin r, ((b i : ℤ) - m) * ((b i : ℤ) - m - 1) = 0 := fun i ↦ by
    dsimp only [b]; rw [turanPartSize_def]; split_ifs <;> simp [m]
  have hsum_aZ : ∑ i : Fin r, (a i : ℤ) = n := by exact_mod_cast hsum_a
  have hsum_bZ : ∑ i : Fin r, (b i : ℤ) = n := by exact_mod_cast hsum_b
  have hsq_diff : ∑ i : Fin r, (a i : ℤ) ^ 2 - ∑ i : Fin r, (b i : ℤ) ^ 2 =
      2 * ((turanNumber n r : ℤ) - (#(completeMultipartite c).edgeFinset : ℤ)) := by linarith
  calc ∑ i : Fin r, ((a i : ℤ) - m) * ((a i : ℤ) - m - 1)
      = ∑ i : Fin r, (((a i : ℤ) - m) * ((a i : ℤ) - m - 1) -
          ((b i : ℤ) - m) * ((b i : ℤ) - m - 1)) := by simp [hb0]
    _ = (∑ i : Fin r, (a i : ℤ) ^ 2 - ∑ i : Fin r, (b i : ℤ) ^ 2) -
          (2 * m + 1) * (∑ i : Fin r, (a i : ℤ) - ∑ i : Fin r, (b i : ℤ)) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = 2 * ((turanNumber n r : ℤ) - (#(completeMultipartite c).edgeFinset : ℤ)) := by
        rw [hsum_aZ, hsum_bZ, sub_self, mul_zero, sub_zero, hsq_diff]

private lemma int_quad_nonneg (x m : ℤ) : 0 ≤ (x - m) * (x - m - 1) := by
  rcases le_or_gt x m with h | h <;> nlinarith

private lemma balanced_zero_classify {r : ℕ} (hr : 0 < r) (a : Fin r → ℕ) (n : ℕ)
    (hsum : ∑ i : Fin r, a i = n)
    (hq : ∑ i : Fin r, ((a i : ℤ) - (n / r : ℕ)) * ((a i : ℤ) - (n / r : ℕ) - 1) = 0) :
    (∀ i : Fin r, a i = n / r + 1 ∨ a i = n / r) ∧
      (Finset.univ.filter fun i : Fin r ↦ a i = n / r + 1).card = n % r := by
  let m := n / r
  have ha : ∀ i : Fin r, a i = m + 1 ∨ a i = m := fun i ↦ by
    have h0 : ((a i : ℤ) - m) * ((a i : ℤ) - m - 1) = 0 :=
      le_antisymm (hq ▸ single_le_sum (fun j _ ↦ int_quad_nonneg (a j) m) (mem_univ i))
        (int_quad_nonneg (a i) m)
    rcases mul_eq_zero.mp h0 with h | h <;> omega
  refine ⟨ha, ?_⟩
  let S := Finset.univ.filter fun i : Fin r ↦ a i = m + 1
  have hn_eq : n = r * m + S.card := by
    calc n = ∑ i : Fin r, a i := hsum.symm
      _ = ∑ i : Fin r, (m + if i ∈ S then 1 else 0) :=
          sum_congr rfl fun i _ ↦ by rcases ha i with hi | hi <;> simp [S, hi]
      _ = r * m + S.card := by simp [sum_add_distrib, S]
  have hS_lt : S.card ≤ r := (card_filter_le _ _).trans (by simp)
  have hndiv := Nat.div_add_mod n r
  rcases eq_or_lt_of_le hS_lt with hSr | hSr
  · have h1 : n = r * (m + 1) := by rw [hn_eq, hSr]; ring
    have hm1 : n / r = m + 1 := by rw [h1, Nat.mul_div_right _ hr]
    change m = m + 1 at hm1; omega
  · change S.card = n % r; have : r * m + S.card = r * m + n % r := by rw [← hn_eq, hndiv]
    omega

private lemma balanced_two_classify {r : ℕ} (a : Fin r → ℕ) (n : ℕ) (hm : 2 ≤ n / r)
    (hsum : ∑ i : Fin r, a i = n)
    (hq : ∑ i : Fin r, ((a i : ℤ) - (n / r : ℕ)) * ((a i : ℤ) - (n / r : ℕ) - 1) = 2) :
    let m := n / r; let ℓ := n % r
    (2 ≤ ℓ ∧ ∃ i₀ : Fin r, a i₀ = m + 2 ∧
      (∀ i ∈ Finset.univ.erase i₀, a i = m + 1 ∨ a i = m) ∧
      ((Finset.univ.erase i₀).filter fun i ↦ a i = m + 1).card = ℓ - 2) ∨
    (ℓ ≤ r - 2 ∧ ∃ i₀ : Fin r, a i₀ = m - 1 ∧
      (∀ i ∈ Finset.univ.erase i₀, a i = m + 1 ∨ a i = m) ∧
      ((Finset.univ.erase i₀).filter fun i ↦ a i = m + 1).card = ℓ + 1) := by
  intro m ℓ; let g (i : Fin r) : ℤ := ((a i : ℤ) - m) * ((a i : ℤ) - m - 1)
  have hle2 : ∀ i : Fin r, g i ≤ 2 :=
    fun i ↦ hq ▸ single_le_sum (fun j _ ↦ int_quad_nonneg (a j) m) (mem_univ i)
  have hex : ∃ i₀ : Fin r, g i₀ ≠ 0 := by
    by_contra! h0; have hsum0 : ∑ i : Fin r, g i = 0 := sum_eq_zero fun i _ ↦ h0 i
    have hcontra : (0 : ℤ) = 2 := hsum0.symm.trans hq
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hval : ∀ i : Fin r, (g i = 0 ∧ (a i = m + 1 ∨ a i = m)) ∨
      (g i = 2 ∧ (a i = m + 2 ∨ a i = m - 1)) := fun i ↦ by
    have hle := hle2 i
    have hcases : (a i : ℤ) = m - 1 ∨ (a i : ℤ) = m ∨ (a i : ℤ) = m + 1 ∨ (a i : ℤ) = m + 2 := by
      by_cases h1 : (a i : ℤ) ≤ m - 2
      · have : 6 ≤ g i := by dsimp [g]; nlinarith
        omega
      · by_cases h2 : (m : ℤ) + 3 ≤ a i
        · have : 6 ≤ g i := by dsimp [g]; nlinarith
          omega
        · omega
    rcases hcases with h | h | h | h
    · right; refine ⟨by dsimp [g]; rw [h]; ring, Or.inr (by omega)⟩
    · left; refine ⟨by dsimp [g]; rw [h]; ring, Or.inr (by omega)⟩
    · left; refine ⟨by dsimp [g]; rw [h]; ring, Or.inl (by omega)⟩
    · right; refine ⟨by dsimp [g]; rw [h]; ring, Or.inl (by omega)⟩
  have hgi₀ := (hval i₀).resolve_left fun h ↦ hi₀ h.1
  have hrest : ∀ i ∈ Finset.univ.erase i₀, a i = m + 1 ∨ a i = m := fun i hi ↦
    (hval i).elim (·.2) fun h2 ↦ by
      have hle : g i₀ + g i ≤ 2 := by
        simpa only [g, m] using (add_le_sum (fun j _ ↦ int_quad_nonneg (a j) m)
          (mem_univ i₀) (mem_univ i) (mem_erase.mp hi).1.symm).trans_eq hq
      have h1 : g i₀ = 2 := hgi₀.1
      have h2' : g i = 2 := h2.1
      omega
  have hr1 : 1 ≤ r := Fin.pos i₀
  let S := (Finset.univ.erase i₀).filter fun i ↦ a i = m + 1
  have hS_le : S.card ≤ r - 1 :=
    (card_filter_le _ _).trans (by rw [card_erase_of_mem (mem_univ i₀), card_univ,
      Fintype.card_fin])
  have hsum_eq : n = a i₀ + (r - 1) * m + S.card := by
    calc n = ∑ i : Fin r, a i := hsum.symm
      _ = a i₀ + ∑ i ∈ Finset.univ.erase i₀, a i := (add_sum_erase Finset.univ a (mem_univ i₀)).symm
      _ = a i₀ + ∑ i ∈ Finset.univ.erase i₀, (m + if i ∈ S then 1 else 0) := by
          congr 1; exact sum_congr rfl fun i hi ↦ by rcases hrest i hi with h | h <;> simp [S, hi,
            h]
      _ = a i₀ + (r - 1) * m + S.card := by
          simp only [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i₀), card_univ,
            Fintype.card_fin, smul_eq_mul, sum_ite_mem]
          rw [inter_eq_right.mpr (filter_subset _ _)]; ring
  have hndiv : r * m + ℓ = n := Nat.div_add_mod n r
  have hrm : r * m = m + (r - 1) * m := by
    have : r = 1 + (r - 1) := by omega
    nth_rw 1 [this]; ring
  have hℓ : ℓ < r := Nat.mod_lt n hr1
  rcases hgi₀.2 with ha0 | ha0
  · left
    have h1 : n = r * m + (S.card + 2) := by rw [hsum_eq, ha0, hrm]; ring
    have h2 : S.card + 2 < r := by
      by_contra! hge; have hdiv_ge : m + 1 ≤ n / r :=
        Nat.le_div_iff_mul_le hr1 |>.mpr (by nlinarith)
      change m + 1 ≤ m at hdiv_ge; omega
    have hk : S.card + 2 = ℓ := by omega
    have hk' : ((Finset.univ.erase i₀).filter fun i ↦ a i = m + 1).card = ℓ - 2 := by
      change S.card = ℓ - 2; omega
    exact ⟨by omega, i₀, ha0, hrest, hk'⟩
  · right
    have hk_pos : 1 ≤ S.card := by
      by_contra! hk0; have hlt : n < r * m := by
        rw [hsum_eq, ha0, (by omega : S.card = 0), hrm]; omega
      have hdiv_lt : n / r < m := Nat.div_lt_iff_lt_mul hr1 |>.mpr (by nlinarith)
      change m < m at hdiv_lt; omega
    have h1 : n = r * m + (S.card - 1) := by rw [hsum_eq, ha0, hrm]; omega
    have hk : S.card = ℓ + 1 := by omega
    exact ⟨by omega, i₀, ha0, hrest, hk⟩

private lemma prod_two_vals {ι : Type*} (T : Finset ι) (f : ι → ℕ) (u v : ℕ)
    (hf : ∀ i ∈ T, f i = u ∨ f i = v) :
    ∏ i ∈ T, f i = u ^ (T.filter fun i ↦ f i = u).card *
      v ^ (T.card - (T.filter fun i ↦ f i = u).card) := by
  classical
  let T₁ := T.filter fun i ↦ f i = u; let T₂ := T.filter fun i ↦ ¬ (f i = u)
  have hcard : T₁.card + T₂.card = T.card := Finset.card_filter_add_card_filter_not _
  have hp1 : ∏ i ∈ T₁, f i = u ^ T₁.card := by
    rw [← prod_const]; exact prod_congr rfl fun i hi ↦ (mem_filter.mp hi).2
  have hp2 : ∏ i ∈ T₂, f i = v ^ T₂.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi ↦ (hf i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
  rw [← prod_filter_mul_prod_filter_not T (fun i ↦ f i = u), hp1, hp2,
    show T₂.card = T.card - T₁.card by omega]

private lemma pow_mono_k {m d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hd : k₂ ≤ d) :
    (m + 1) ^ k₁ * m ^ (d - k₁) ≤ (m + 1) ^ k₂ * m ^ (d - k₂) := by
  have hk' : k₂ = k₁ + (k₂ - k₁) := by omega
  have hd' : d - k₁ = (k₂ - k₁) + (d - k₂) := by omega
  calc (m + 1) ^ k₁ * m ^ (d - k₁)
      = (m + 1) ^ k₁ * (m ^ (k₂ - k₁) * m ^ (d - k₂)) := by rw [hd', pow_add]
    _ ≤ (m + 1) ^ k₁ * ((m + 1) ^ (k₂ - k₁) * m ^ (d - k₂)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = (m + 1) ^ k₂ * m ^ (d - k₂) := by rw [← mul_assoc, ← pow_add, ← hk']

private lemma g3CliqueFormula_eq_cases (n r : ℕ) (hr : 2 ≤ r) :
    let m := n / r; let ℓ := n % r
    g3CliqueFormula n r = if ℓ = 0 then (2 * m - 2) * m ^ (r - 2)
      else if ℓ = 1 then (2 * m - 1) * m ^ (r - 2) else 2 * m * (m +
        1) ^ (ℓ - 2) * m ^ (r - ℓ) := by
  intro m ℓ; have hℓ : ℓ < r := Nat.mod_lt n (by omega)
  let T := (Finset.range r).filter (2 ≤ ·)
  have hT_card : T.card = r - 2 := by
    rw [show T = Finset.Ico 2 r from by ext i; simp only [T, mem_filter, mem_range, mem_Ico]; omega,
      Nat.card_Ico]
  have hprod := prod_two_vals T (turanPartSize n r) (m + 1) m
    (fun i _ ↦ by dsimp only [m]; rw [turanPartSize_def]; split_ifs <;> simp)
  have hfilt : (T.filter fun i ↦ turanPartSize n r i = m + 1) = Finset.Ico 2 ℓ := by
    rw [Finset.ext_iff]
    intro i
    dsimp only [T, m, ℓ]
    rw [mem_filter, mem_filter, mem_range, mem_Ico, turanPartSize_def]
    constructor
    · rintro ⟨⟨_, h2⟩, hv⟩
      refine ⟨h2, ?_⟩
      by_contra hg
      rw [ite_eq_right_iff.mpr (fun h ↦ (hg h).elim)] at hv
      omega
    · rintro ⟨h2, hlt⟩
      refine ⟨⟨hlt.trans hℓ, h2⟩, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
  rw [g3CliqueFormula_def, hprod, hfilt, hT_card, Nat.card_Ico]
  split_ifs with h0 h1
  · have h0' : turanPartSize n r 0 = m := by
      rw [turanPartSize_def, show n % r = 0 from h0]; simp [m]
    have h1' : turanPartSize n r 1 = m := by
      rw [turanPartSize_def, show n % r = 0 from h0]; simp [m]
    rw [h0', h1', show m + m - 2 = 2 * m - 2 by omega, h0]; simp
  · have h0' : turanPartSize n r 0 = m + 1 := by
      rw [turanPartSize_def, show n % r = 1 from h1]; simp [m]
    have h1' : turanPartSize n r 1 = m := by
      rw [turanPartSize_def, show n % r = 1 from h1]; simp [m]
    rw [h0', h1', h1, show (1 : ℕ) - 2 = 0 by omega, pow_zero, one_mul, tsub_zero,
      show m + 1 + m - 2 = 2 * m - 1 by omega]
  · have h0' : turanPartSize n r 0 = m + 1 := by
      rw [turanPartSize_def, ite_eq_left_iff.mpr (fun h ↦ absurd (show 0 < n % r by omega) h)]
    have h1' : turanPartSize n r 1 = m + 1 := by
      rw [turanPartSize_def, ite_eq_left_iff.mpr (fun h ↦ absurd (show 1 < n % r by omega) h)]
    rw [h0', h1', show (m + 1) + (m + 1) - 2 = 2 * m by omega,
      show r - 2 - (ℓ - 2) = r - ℓ by omega]
    ring

private lemma lower_bound_by_g3 {n r m ℓ c0 c1 k : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) (hℓ : ℓ < r)
    (hc0 : c0 = m ∨ c0 = m + 1) (hc1 : c1 = m ∨ c1 = m + 1)
    (hsum : k + (if c0 = m + 1 then 1 else 0) + (if c1 = m + 1 then 1 else 0) = ℓ)
    (hk : k ≤ r - 2) (hdiv : n / r = m) (hmod : n % r = ℓ) :
    g3CliqueFormula n r ≤ (c0 + c1 - 2) * (m + 1) ^ k * m ^ (r - 2 - k) := by
  wlog hle : c0 ≤ c1 generalizing c0 c1
  · have hsum' : k + (if c1 = m + 1 then 1 else 0) + (if c0 = m + 1 then 1 else 0) = ℓ := by omega
    simpa [Nat.add_comm c0 c1] using this hc1 hc0 hsum' (by omega)
  rw [g3CliqueFormula_eq_cases n r hr, hdiv, hmod]
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · rw [h0, h1] at hsum ⊢; simp only [show m ≠ m + 1 by omega, ↓reduceIte, add_zero] at hsum
    rw [hsum]; split_ifs with hl0 hl1
    · rw [hl0, two_mul, pow_zero, mul_one, tsub_zero]
    · rw [hl1, show m ^ (r - 2) = m * m ^ (r - 3) by rw [← pow_succ', show r - 3 + 1 =
      r - 2 by omega]]
      have hmul : (2 * m - 1) * m ≤ (m + m - 2) * (m + 1) := by
        zify [show 1 ≤ 2 * m by omega, show 2 ≤ m + m by omega]; nlinarith
      calc (2 * m - 1) * (m * m ^ (r - 3)) = (2 * m - 1) * m * m ^ (r - 3) := by ring
        _ ≤ (m + m - 2) * (m + 1) * m ^ (r - 3) := Nat.mul_le_mul_right _ hmul
        _ = (m + m - 2) * (m + 1) ^ 1 * m ^ (r - 2 - 1) := by
            rw [show r - 2 - 1 = r - 3 by omega]; ring
    · have hp1 : (m + 1) ^ ℓ = (m + 1) ^ 2 * (m + 1) ^ (ℓ - 2) := by
        rw [← pow_add, show 2 + (ℓ - 2) = ℓ by omega]
      have hp2 : m ^ (r - ℓ) = m ^ 2 * m ^ (r - 2 - ℓ) := by
        rw [← pow_add, show 2 + (r - 2 - ℓ) = r - ℓ by omega]
      rw [hp2, hp1]
      have hmul : 2 * m * m ^ 2 ≤ (m + m - 2) * (m + 1) ^ 2 := by
        zify [show 2 ≤ m + m by omega]; nlinarith
      calc 2 * m * (m + 1) ^ (ℓ - 2) * (m ^ 2 * m ^ (r - 2 - ℓ))
          = 2 * m * m ^ 2 * (m + 1) ^ (ℓ - 2) * m ^ (r - 2 - ℓ) := by ring
        _ ≤ (m + m - 2) * (m + 1) ^ 2 * (m + 1) ^ (ℓ - 2) * m ^ (r - 2 - ℓ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
        _ = (m + m - 2) * ((m + 1) ^ 2 * (m + 1) ^ (ℓ - 2)) * m ^ (r - 2 - ℓ) := by ring
  · rw [h0, h1] at hsum ⊢; simp only [show m ≠ m + 1 by omega, ↓reduceIte, add_zero] at hsum
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; split_ifs with hl1
    · rw [show k = 0 by omega, pow_zero, mul_one, tsub_zero, show m + (m + 1) - 2 =
      2 * m - 1 by omega]
    · rw [show k = ℓ - 1 by omega]
      have hp1 : (m + 1) ^ (ℓ - 1) = (m + 1) * (m + 1) ^ (ℓ - 2) := by
        rw [← pow_succ', show ℓ - 2 + 1 = ℓ - 1 by omega]
      have hp2 : m ^ (r - ℓ) = m * m ^ (r - 2 - (ℓ - 1)) := by
        rw [← pow_succ', show r - 2 - (ℓ - 1) + 1 = r - ℓ by omega]
      rw [hp1, hp2]
      have hmul : 2 * m * m ≤ (m + (m + 1) - 2) * (m + 1) := by
        zify [show 2 ≤ m + (m + 1) by omega]; nlinarith
      calc 2 * m * (m + 1) ^ (ℓ - 2) * (m * m ^ (r - 2 - (ℓ - 1)))
          = 2 * m * m * (m + 1) ^ (ℓ - 2) * m ^ (r - 2 - (ℓ - 1)) := by ring
        _ ≤ (m + (m + 1) - 2) * (m + 1) * (m + 1) ^ (ℓ - 2) * m ^ (r - 2 - (ℓ - 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
        _ = (m + (m + 1) - 2) * ((m + 1) * (m + 1) ^ (ℓ - 2)) * m ^ (r - 2 - (ℓ - 1)) := by ring
  · omega
  · rw [h0, h1] at hsum ⊢; simp only [↓reduceIte] at hsum
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      show k = ℓ - 2 by omega, show m + 1 + (m + 1) - 2 = 2 * m by omega,
      show r - 2 - (ℓ - 2) = r - ℓ by omega]

private lemma case1_prod_lower_bound {n r : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ n / r)
    (a : Fin r → ℕ) (hsum : ∑ i : Fin r, a i = n)
    (hq : ∑ i : Fin r, ((a i : ℤ) - (n / r : ℕ)) * ((a i : ℤ) - (n / r : ℕ) - 1) = 2)
    (α β : Fin r) :
    g3CliqueFormula n r ≤ (∏ i ∈ Finset.univ.erase α, a i) + (∏ i ∈ Finset.univ.erase β, a i) := by
  let m := n / r; let ℓ := n % r; have hℓ : ℓ < r := Nat.mod_lt n (by omega)
  rcases balanced_two_classify a n hm hsum hq with ⟨h2ℓ, i₀, hi₀, hrest, hcard⟩ | ⟨hℓr, i₀, hi₀,
    hrest, hcard⟩
  · have hsingle : ∀ γ : Fin r, (m + 1) ^ (ℓ - 2) * m ^ (r - ℓ + 1) ≤
    ∏ i ∈ Finset.univ.erase γ, a i := by
      intro γ; let T := Finset.univ.erase γ
      have hTc : T.card = r - 1 := by
        rw [card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]
      by_cases hγ : γ = i₀
      · subst hγ; rw [prod_two_vals T a (m + 1) m hrest, hcard, hTc,
          show r - 1 - (ℓ - 2) = r - ℓ + 1 by omega]
      · have hi₀T : i₀ ∈ T := mem_erase.mpr ⟨Ne.symm hγ, mem_univ _⟩
        rw [← mul_prod_erase T a hi₀T, hi₀]; let T' := T.erase i₀
        have hT'c : T'.card = r - 2 := by rw [card_erase_of_mem hi₀T, hTc]; omega
        rw [prod_two_vals T' a (m + 1) m (fun i hi ↦ hrest i (mem_erase.mpr
          ⟨(mem_erase.mp hi).1, mem_univ _⟩)), hT'c]
        let S := (Finset.univ.erase i₀).filter fun i ↦ a i = m + 1
        by_cases hγS : γ ∈ S
        · have hf_eq : (T'.filter fun i ↦ a i = m + 1) = S.erase γ := by
            ext i; simp only [T', T, mem_filter, mem_erase, S]; tauto
          rw [hf_eq, card_erase_of_mem hγS, hcard]
          have h3ℓ : 3 ≤ ℓ := by
            have hScard : S.card = ℓ - 2 := hcard
            have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨γ, hγS⟩
            omega
          have h2 : (m + 1) * (m + 1) ^ (ℓ - 3) = (m + 1) ^ (ℓ - 2) := by
            rw [← pow_succ', show ℓ - 3 + 1 = ℓ - 2 by omega]
          calc (m + 1) ^ (ℓ - 2) * m ^ (r - ℓ + 1)
              = (m + 1) * ((m + 1) ^ (ℓ - 3) * m ^ (r - 2 - (ℓ - 3))) := by
                  rw [← mul_assoc, h2, show r - 2 - (ℓ - 3) = r - ℓ + 1 by omega]
            _ ≤ (m + 2) * ((m + 1) ^ (ℓ - 3) * m ^ (r - 2 - (ℓ - 3))) :=
                Nat.mul_le_mul_right _ (by omega)
        · have hf_eq : (T'.filter fun i ↦ a i = m + 1) = S := by
            ext i; simp only [T', T, mem_filter, mem_erase, S, mem_univ, and_true]
            refine ⟨fun ⟨⟨h1, _⟩, ha⟩ ↦ ⟨h1, ha⟩, fun ⟨h1, ha⟩ ↦ ⟨⟨h1, fun h ↦ hγS ?_⟩, ha⟩⟩
            subst h; exact mem_filter.mpr ⟨mem_erase.mpr ⟨h1, mem_univ _⟩, ha⟩
          rw [hf_eq, hcard]
          have h2 : m * m ^ (r - ℓ) = m ^ (r - ℓ + 1) := by rw [← pow_succ']
          calc (m + 1) ^ (ℓ - 2) * m ^ (r - ℓ + 1)
              = m * ((m + 1) ^ (ℓ - 2) * m ^ (r - 2 - (ℓ - 2))) := by
                  rw [show r - 2 - (ℓ - 2) = r - ℓ by omega, ← h2]; ring
            _ ≤ (m + 2) * ((m + 1) ^ (ℓ - 2) * m ^ (r - 2 - (ℓ - 2))) :=
                Nat.mul_le_mul_right _ (by omega)
    have h1 := hsingle α; have h2 := hsingle β
    rw [g3CliqueFormula_eq_cases n r hr]
    change (if ℓ = 0 then _ else if ℓ = 1 then _ else 2 * m * (m + 1) ^ (ℓ - 2) * m ^ (r - ℓ)) ≤ _
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hpow : 2 * ((m + 1) ^ (ℓ - 2) * m ^ (r - ℓ + 1)) =
        2 * m * (m + 1) ^ (ℓ - 2) * m ^ (r - ℓ) := by
      rw [show r - ℓ + 1 = (r - ℓ) + 1 by omega, pow_succ']; ring
    omega
  · have hsingle : ∀ γ : Fin r, (m - 1) * (m + 1) ^ ℓ * m ^ (r - 2 - ℓ) ≤
    ∏ i ∈ Finset.univ.erase γ, a i := by
      intro γ; let T := Finset.univ.erase γ
      have hTc : T.card = r - 1 := by
        rw [card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]
      by_cases hγ : γ = i₀
      · subst hγ; rw [prod_two_vals T a (m + 1) m hrest, hcard, hTc,
          show r - 1 - (ℓ + 1) = r - 2 - ℓ by omega]
        calc (m - 1) * (m + 1) ^ ℓ * m ^ (r - 2 - ℓ)
            ≤ (m + 1) * (m + 1) ^ ℓ * m ^ (r - 2 - ℓ) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = (m + 1) ^ (ℓ + 1) * m ^ (r - 2 - ℓ) := by rw [← pow_succ']
      · have hi₀T : i₀ ∈ T := mem_erase.mpr ⟨Ne.symm hγ, mem_univ _⟩
        rw [← mul_prod_erase T a hi₀T, hi₀]; let T' := T.erase i₀
        have hT'c : T'.card = r - 2 := by rw [card_erase_of_mem hi₀T, hTc]; omega
        rw [prod_two_vals T' a (m + 1) m (fun i hi ↦ hrest i (mem_erase.mpr
          ⟨(mem_erase.mp hi).1, mem_univ _⟩)), hT'c]
        let S := (Finset.univ.erase i₀).filter fun i ↦ a i = m + 1
        have hf_eq : (T'.filter fun i ↦ a i = m + 1) = S.erase γ := by
          ext i; simp only [T', T, mem_filter, mem_erase, S]; tauto
        have hk_ge : ℓ ≤ (T'.filter fun i ↦ a i = m + 1).card := by
          rw [hf_eq]
          have hScard : S.card = ℓ + 1 := hcard
          have hSle : S.card - 1 ≤ (S.erase γ).card := pred_card_le_card_erase
          omega
        have hk_le : (T'.filter fun i ↦ a i = m + 1).card ≤ r - 2 := by
          rw [← hT'c]; exact card_filter_le _ _
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (pow_mono_k hk_ge hk_le)
    have hlb := lower_bound_by_g3 (n := n) (r := r) (m := m) (ℓ := ℓ) (c0 := m) (c1 := m) (k := ℓ)
      hr hm hℓ (Or.inl rfl) (Or.inl rfl) (by simp) hℓr rfl rfl
    have h1 := hsingle α; have h2 := hsingle β
    have heq2 : (m + m - 2) * (m + 1) ^ ℓ * m ^ (r - 2 - ℓ) =
        2 * ((m - 1) * (m + 1) ^ ℓ * m ^ (r - 2 - ℓ)) := by
      have : m + m - 2 = 2 * (m - 1) := by omega
      rw [this]; ring
    omega

private lemma case2_prod_lower_bound {n r : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ n / r)
    (a : Fin r → ℕ) (hsum : ∑ i : Fin r, a i = n)
    (hq : ∑ i : Fin r, ((a i : ℤ) - (n / r : ℕ)) * ((a i : ℤ) - (n / r : ℕ) - 1) = 0)
    {α β : Fin r} (hαβ : α ≠ β) :
    g3CliqueFormula n r ≤ (a α + a β - 2) * ∏ i ∈ (Finset.univ.erase α).erase β, a i := by
  classical
  let m := n / r; let ℓ := n % r
  obtain ⟨ha, hS⟩ := balanced_zero_classify (by omega) a n hsum hq
  let T := (Finset.univ.erase α).erase β
  have hTc : T.card = r - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hαβ.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  rw [prod_two_vals T a (m + 1) m (fun i _ ↦ ha i), hTc, ← mul_assoc]
  let S := Finset.univ.filter fun i : Fin r ↦ a i = m + 1
  let k := (T.filter fun i ↦ a i = m + 1).card
  have hk_le : k ≤ r - 2 := (card_filter_le _ _).trans_eq hTc
  have hS_eq : S = (T.filter fun i ↦ a i = m + 1) ∪
      ((Finset.univ.filter fun i ↦ i = α ∨ i = β).filter fun i ↦ a i = m + 1) := by
    ext i; simp only [S, T, mem_union, mem_filter, mem_erase, mem_univ, true_and]; tauto
  have hdisj : Disjoint (T.filter fun i ↦ a i = m + 1)
      ((Finset.univ.filter fun i ↦ i = α ∨ i = β).filter fun i ↦ a i = m + 1) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [T, mem_filter, mem_erase, mem_univ,
        true_and] at h1 h2
      exact h2.1.elim h1.1.2.1 h1.1.1
  have hsub_p : (Finset.univ.filter fun i ↦ i = α ∨ i = β).filter (fun i ↦ a i = m + 1) =
      (if a α = m + 1 then {α} else ∅) ∪ (if a β = m + 1 then {β} else ∅) := by
    by_cases hα : a α = m + 1 <;> by_cases hβ : a β = m + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hα).elim), ite_eq_left_iff.mpr (fun h ↦ (h hβ).elim)]
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.elim (fun h1 ↦ h1 ▸ hα) (fun h2 ↦ h2 ▸ hβ)⟩⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hα).elim), ite_eq_right_iff.mpr (fun h ↦ (hβ h).elim),
        union_empty]
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h, ha⟩ ↦ h.elim id (fun h2 ↦ absurd (h2 ▸ ha) hβ), fun h ↦ ⟨Or.inl h, h ▸ hα⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hα h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hβ).elim),
        empty_union]
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h, ha⟩ ↦ h.elim (fun h1 ↦ absurd (h1 ▸ ha) hα) id, fun h ↦ ⟨Or.inr h, h ▸ hβ⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hα h).elim), ite_eq_right_iff.mpr (fun h ↦ (hβ h).elim),
        empty_union, eq_empty_iff_forall_notMem]
      intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      rcases hi with ⟨rfl | rfl, _⟩ <;> contradiction
  have hp_card : ((Finset.univ.filter fun i ↦ i = α ∨ i = β).filter fun i ↦ a i = m + 1).card =
      (if a α = m + 1 then 1 else 0) + (if a β = m + 1 then 1 else 0) := by
    rw [hsub_p, card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [hαβ]
  have hsum_k : k + (if a α = m + 1 then 1 else 0) + (if a β = m + 1 then 1 else 0) = ℓ := by
    change k + (if a α = m + 1 then 1 else 0) + (if a β = m + 1 then 1 else 0) = n % r
    rw [← hS, show (Finset.univ.filter fun i : Fin r ↦ a i = n / r + 1) = S from rfl,
      hS_eq, card_union_of_disjoint hdisj, hp_card, add_assoc]
  exact lower_bound_by_g3 hr hm (Nat.mod_lt n (by omega)) (ha α).symm (ha β).symm
    hsum_k hk_le rfl rfl

/-! ### 4. Structural Lower Bound for `FamilyH r 2 1 H` -/

private def missingB {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (c : V → Fin r)
    (x : V) (A : Finset V) (δ : Fin r) (y : V) (j : Fin r) : Finset V :=
  if x ∈ A ∧ j = δ then (cpart c δ).erase y else cpart c j

private lemma missingB_sub {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (c : V → Fin r)
    (x : V) (A : Finset V) (δ : Fin r) (y : V) (j : Fin r) :
    missingB c x A δ y j ⊆ cpart c j := fun _ hw ↦ by
  dsimp only [missingB] at hw
  split_ifs at hw with h
  · exact h.2 ▸ mem_of_mem_erase hw
  · exact hw

private lemma cliqueExt_missing_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℕ} (c : V → Fin r)
    {x y : V} (hmiss : missingCrossEdges H c = {s(x, y)})
    {γ δ : Fin r} (hγδ : γ ≠ δ) (hcγ : c x = γ) (hcδ : c y = δ)
    (A : Finset V) (hA : A ⊆ cpart c γ) (hAc : A.card = 2) (hAcl : H.IsClique (A : Set V)) :
    cliqueExt γ A (missingB c x A δ y) ⊆ H.cliqueFinset (r + 1) ∧
      (cliqueExt γ A (missingB c x A δ y)).card =
        (if x ∈ A then #(cpart c δ) - 1 else #(cpart c δ)) *
          ∏ j ∈ (Finset.univ.erase γ).erase δ, #(cpart c j) := by
  have hadj_of : ∀ u v : V, c u ≠ c v → s(u, v) ≠ s(x, y) → H.Adj u v := fun u v hc hne ↦
    by_contra fun hn ↦ hne (mem_singleton.mp (hmiss ▸ (mk'_mem_missingCrossEdges_iff H c).mpr ⟨hc,
      hn⟩))
  refine ⟨cliqueExt_subset H c γ A (missingB c x A δ y) hA hAc hAcl
    (fun j _ ↦ missingB_sub c x A δ y j)
    (fun j hj w hw u hu ↦ hadj_of u w
      (fun h ↦ (mem_erase.mp hj).1
        (((mem_cpart_iff c j w).mp (missingB_sub c x A δ y j hw)).symm.trans
          (h.symm.trans ((mem_cpart_iff c γ u).mp (hA hu)))))
      fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨hux, hwy⟩ | ⟨huy, _⟩
        · have hxA : x ∈ A := hux ▸ hu
          have hjδ : j = δ :=
            ((mem_cpart_iff c j w).mp (missingB_sub c x A δ y j hw)).symm.trans (hwy ▸ hcδ)
          dsimp only [missingB] at hw
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hxA, hjδ⟩).elim), mem_erase] at hw
          exact hw.1 hwy
        · exact hγδ (((mem_cpart_iff c γ u).mp (hA hu)).symm.trans (huy ▸ hcδ)))
    (fun j₁ hj₁ j₂ hj₂ hjne w₁ hw₁ w₂ hw₂ ↦ hadj_of w₁ w₂
      (fun h ↦ hjne (((mem_cpart_iff c j₁ w₁).mp (missingB_sub c x A δ y j₁ hw₁)).symm.trans
        (h.trans ((mem_cpart_iff c j₂ w₂).mp (missingB_sub c x A δ y j₂ hw₂)))))
      fun heq ↦ by
        have hmem : x ∈ s(w₁, w₂) := heq ▸ (by simp : x ∈ s(x, y))
        rcases Sym2.mem_iff.mp hmem with hxw | hxw
        · exact (mem_erase.mp hj₁).1
            (((mem_cpart_iff c j₁ w₁).mp (missingB_sub c x A δ y j₁ hw₁)).symm.trans (hxw ▸ hcγ))
        · exact (mem_erase.mp hj₂).1
            (((mem_cpart_iff c j₂ w₂).mp (missingB_sub c x A δ y j₂ hw₂)).symm.trans (hxw ▸ hcγ))),
    ?_⟩
  rw [cliqueExt_card c γ A (missingB c x A δ y) hA (fun j _ ↦ missingB_sub c x A δ y j),
    ← mul_prod_erase (Finset.univ.erase γ) (fun j ↦ (missingB c x A δ y j).card)
      (mem_erase.mpr ⟨hγδ.symm, mem_univ _⟩)]
  congr 1
  · dsimp only [missingB]; by_cases hxA : x ∈ A
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hxA, rfl⟩).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hxA).elim),
          card_erase_of_mem ((mem_cpart_iff c δ y).mpr hcδ)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hxA h.1).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hxA h).elim)]
  · exact prod_congr rfl fun j hj ↦ by simp [missingB, (mem_erase.mp hj).1]

/-- **Structural lower bound on `(r + 1)`-cliques in `FamilyH r 2 1`** (`Katona.tex:323-380`). -/
theorem g3CliqueFormula_le_card_cliqueFinset_of_familyH
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ Fintype.card V) (hH : FamilyH r 2 1 H) :
    g3CliqueFormula (Fintype.card V) r ≤ #(H.cliqueFinset (r + 1)) := by
  classical
  obtain ⟨c, hc⟩ := (familyH_def r 2 1 H).mp hH
  let n := Fintype.card V; let m := n / r
  have hm : 2 ≤ m := Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [Nat.mul_comm] using hn)
  obtain ⟨e₁, e₂, he12, hmono_eq⟩ := card_eq_two.mp hc.classEdges_card
  have he1 : e₁ ∈ H.monoEdges c := hmono_eq ▸ mem_insert_self _ _
  have he2 : e₂ ∈ H.monoEdges c := hmono_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hdisj_e := hc.classEdges_matching e₁ he1 e₂ he2 he12
  have unpack_ce : ∀ e ∈ H.monoEdges c,
      ∃ γ : Fin r, e.toFinset ⊆ cpart c γ ∧ e.toFinset.card = 2 ∧
        H.IsClique (e.toFinset : Set V) := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_monoEdges] at he
    refine ⟨c u, fun w hw ↦ ?_, by rw [Sym2.toFinset_mk_eq]; exact card_pair he.1.ne,
      fun x hx y hy hxy ↦ ?_⟩
    · rw [mem_cpart_iff]; rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
      · exact rfl
      · exact he.2.symm
    · rw [mem_coe, Sym2.mem_toFinset] at hx hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact he.1
      · exact he.1.symm
      · exact (hxy rfl).elim
  obtain ⟨α, hA1_sub, hA1_c, hA1_cl⟩ := unpack_ce e₁ he1
  obtain ⟨β, hA2_sub, hA2_c, hA2_cl⟩ := unpack_ce e₂ he2
  have hA_ne : e₁.toFinset ≠ e₂.toFinset := fun h ↦ by
    have := Disjoint.eq_bot_of_le hdisj_e (le_of_eq h); simp only [Finset.bot_eq_empty] at this
    rw [this, card_empty] at hA1_c; omega
  have hcev : ∀ v : V, v ∈ classEdgeVertices H c → c v = α ∨ c v = β := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ :=
      (mem_classEdgeVertices_iff H c).mp hv; rw [hmono_eq, mem_insert, mem_singleton] at he
    exact he.elim
      (fun h ↦ Or.inl ((mem_cpart_iff c α v).mp (hA1_sub (h ▸ Sym2.mem_toFinset.mpr hve))))
      (fun h ↦ Or.inr ((mem_cpart_iff c β v).mp (hA2_sub (h ▸ Sym2.mem_toFinset.mpr hve))))
  have hbal := card_edgeFinset_add_card_missingCrossEdges H c; rw [hc.edge_card,
    hc.classEdges_card] at hbal
  have hmiss_le : #(missingCrossEdges H c) ≤ 1 := by simpa using hc.missingCrossEdges_le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmiss_le with hm0 | hm1
  · have hadj_cross : ∀ u v : V, c u ≠ c v → H.Adj u v := fun u v hcol ↦ by_contra fun hn ↦ by
      have : s(u, v) ∈ missingCrossEdges H c := (mk'_mem_missingCrossEdges_iff H c).mpr ⟨hcol, hn⟩
      rw [card_eq_zero.mp hm0] at this; simp at this
    let fullB : Fin r → Finset V := fun j ↦ cpart c j
    have mkFull : ∀ γ (A : Finset V), A ⊆ cpart c γ → A.card = 2 → H.IsClique (A : Set V) →
        cliqueExt γ A fullB ⊆ H.cliqueFinset (r + 1) := fun γ A hA hAc hAcl ↦
      cliqueExt_subset H c γ A fullB hA hAc hAcl (fun _ _ ↦ Subset.rfl)
        (fun j hj w hw u hu ↦ hadj_cross u w fun h ↦ (mem_erase.mp hj).1
          (((mem_cpart_iff c j w).mp hw).symm.trans
            (h.symm.trans ((mem_cpart_iff c γ u).mp (hA hu)))))
        (fun j₁ _ j₂ _ hj w₁ hw₁ w₂ hw₂ ↦ hadj_cross w₁ w₂ fun h ↦ hj
          (((mem_cpart_iff c j₁ w₁).mp hw₁).symm.trans (h.trans ((mem_cpart_iff c j₂ w₂).mp hw₂))))
    have hdisjF : Disjoint (cliqueExt α e₁.toFinset fullB) (cliqueExt β e₂.toFinset fullB) := by
      by_cases hαβ : α = β
      · subst hαβ; exact disjoint_cliqueExt_same c α e₁.toFinset e₂.toFinset fullB fullB
          hA1_sub hA2_sub hA_ne (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl)
      · exact disjoint_cliqueExt_diff c hαβ e₁.toFinset e₂.toFinset fullB fullB
          hA1_sub hA2_sub hA1_c (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl)
    have hcardF : (cliqueExt α e₁.toFinset fullB).card +
        (cliqueExt β e₂.toFinset fullB).card ≤ #(H.cliqueFinset (r + 1)) := by
      rw [← card_union_of_disjoint hdisjF]
      exact card_le_card (union_subset (mkFull α e₁.toFinset hA1_sub hA1_c hA1_cl)
        (mkFull β e₂.toFinset hA2_sub hA2_c hA2_cl))
    rw [cliqueExt_card c α e₁.toFinset fullB hA1_sub (fun _ _ ↦ Subset.rfl),
      cliqueExt_card c β e₂.toFinset fullB hA2_sub (fun _ _ ↦ Subset.rfl)] at hcardF
    have hq : ∑ i : Fin r, ((#(cpart c i) : ℤ) - m) * ((#(cpart c i) : ℤ) - m - 1) = 2 := by
      rw [sum_quad_eq_of_completeMultipartite (by omega : 0 < r) c]
      have hbal0 : turanNumber n r + 1 + 0 = #(completeMultipartite c).edgeFinset + 2 := by
        simpa [n, hm0] using hbal
      exact_mod_cast (by omega : 2 * ((turanNumber n r : ℤ) -
        (#(completeMultipartite c).edgeFinset : ℤ)) = 2)
    exact (case1_prod_lower_bound hr hm (fun i ↦ #(cpart c i))
      (sum_cpart_card c) hq α β).trans hcardF
  · obtain ⟨f, hf⟩ := card_eq_one.mp hm1
    have hq : ∑ i : Fin r, ((#(cpart c i) : ℤ) - m) * ((#(cpart c i) : ℤ) - m - 1) = 0 := by
      rw [sum_quad_eq_of_completeMultipartite (by omega : 0 < r) c]
      have hbal1 : turanNumber n r + 1 + 1 = #(completeMultipartite c).edgeFinset + 2 := by
        simpa [n, hm1] using hbal
      rw [show #(completeMultipartite c).edgeFinset = turanNumber n r by omega, sub_self, mul_zero]
    have ha_b :=
      (balanced_zero_classify (by omega) (fun j ↦ #(cpart c j)) n (sum_cpart_card c) hq).1
    induction f using Sym2.ind with | _ x y =>
    have hf_mem : s(x, y) ∈ missingCrossEdges H c := hf ▸ mem_singleton_self _
    have hcxy : c x ≠ c y := ((mk'_mem_missingCrossEdges_iff H c).mp hf_mem).1
    by_cases hαβ : α = β
    · subst hαβ
      have hinc : c x = α ∨ c y = α := (hc.missing_incident_classEdge x y hf_mem).elim
        (fun hx ↦ Or.inl ((hcev x hx).elim id id)) (fun hy ↦ Or.inr ((hcev y hy).elim id id))
      wlog hcx : c x = α generalizing x y
      · rw [Sym2.eq_swap] at hf hf_mem
        exact this y x hf hf_mem hcxy.symm hinc.symm (hinc.resolve_left hcx)
      let γ := c y; have hαγ : α ≠ γ := hcx ▸ hcxy
      obtain ⟨hF₁, hcF₁⟩ :=
        cliqueExt_missing_one H c hf hαγ hcx rfl e₁.toFinset hA1_sub hA1_c hA1_cl
      obtain ⟨hF₂, hcF₂⟩ :=
        cliqueExt_missing_one H c hf hαγ hcx rfl e₂.toFinset hA2_sub hA2_c hA2_cl
      have hdisjF := disjoint_cliqueExt_same c α e₁.toFinset e₂.toFinset _ _ hA1_sub hA2_sub hA_ne
        (fun j _ ↦ missingB_sub c x e₁.toFinset γ y j)
          (fun j _ ↦ missingB_sub c x e₂.toFinset γ y j)
      have hcardF : (cliqueExt α e₁.toFinset (missingB c x e₁.toFinset γ y)).card +
          (cliqueExt α e₂.toFinset (missingB c x e₂.toFinset γ y)).card ≤
            #(H.cliqueFinset (r + 1)) := by
        rw [← card_union_of_disjoint hdisjF]; exact card_le_card (union_subset hF₁ hF₂)
      rw [hcF₁, hcF₂] at hcardF
      have hnot_both : ¬ (x ∈ e₁.toFinset ∧ x ∈ e₂.toFinset) :=
        fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hdisj_e h1 h2
      have hsum_coeff : #(cpart c α) + #(cpart c γ) - 2 ≤
          (if x ∈ e₁.toFinset then #(cpart c γ) - 1 else #(cpart c γ)) +
            (if x ∈ e₂.toFinset then #(cpart c γ) - 1 else #(cpart c γ)) := by
        have h1 : #(cpart c α) ≤ m + 1 := by rcases ha_b α with h | h <;> omega
        have h2 : m ≤ #(cpart c γ) := by rcases ha_b γ with h | h <;> omega
        by_cases hx1 : x ∈ e₁.toFinset <;> by_cases hx2 : x ∈ e₂.toFinset <;>
          [exact absurd ⟨hx1, hx2⟩ hnot_both; skip; skip; skip] <;> simp only [hx1, hx2,
            ↓reduceIte] <;> omega
      have hprod_le : (#(cpart c α) + #(cpart c γ) - 2) *
          ∏ j ∈ (Finset.univ.erase α).erase γ, #(cpart c j) ≤ #(H.cliqueFinset (r + 1)) :=
        (Nat.mul_le_mul_right _ hsum_coeff).trans (by rw [add_mul]; exact hcardF)
      exact (case2_prod_lower_bound hr hm (fun i ↦ #(cpart c i))
        (sum_cpart_card c) hq hαγ).trans hprod_le
    · have hnot_single : ¬ ∃ i : Fin r, ∀ u v : V, s(u, v) ∈ H.monoEdges c → c u = i := by
        rintro ⟨i, hi⟩; induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        have c1 : c u₁ = α := (mem_cpart_iff c α u₁).mp (hA1_sub (by simp))
        have c2 : c u₂ = β := (mem_cpart_iff c β u₂).mp (hA2_sub (by simp))
        exact hαβ ((c1.symm.trans (hi u₁ v₁ he1)).trans ((hi u₂ v₂ he2).symm.trans c2))
      obtain ⟨hx_cev, hy_cev⟩ := hc.missing_both_incident_if_mixed hnot_single x y hf_mem
      have hxy_cols : (c x = α ∧ c y = β) ∨ (c y = α ∧ c x = β) := by
        rcases hcev x hx_cev with hx | hx <;> rcases hcev y hy_cev with hy | hy
        · exact absurd (hx.trans hy.symm) hcxy
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hy, hx⟩
        · exact absurd (hx.trans hy.symm) hcxy
      wlog hcx : c x = α generalizing x y
      · rw [Sym2.eq_swap] at hf hf_mem
        exact this y x hf hf_mem hcxy.symm hy_cev hx_cev hxy_cols.symm
          (hxy_cols.resolve_left (fun h ↦ hcx h.1)).1
      have hcy : c y = β := (hxy_cols.resolve_right (fun h ↦ hαβ (hcx.symm.trans h.2))).2
      have hx_e1 : x ∈ e₁.toFinset := by
        obtain ⟨e, he, hxe⟩ := (mem_classEdgeVertices_iff H c).mp hx_cev
        rw [hmono_eq, mem_insert, mem_singleton] at he
        exact he.elim (fun h ↦ Sym2.mem_toFinset.mpr (h ▸ hxe)) fun h ↦
          absurd (hcx.symm.trans
            ((mem_cpart_iff c β x).mp (hA2_sub (h ▸ Sym2.mem_toFinset.mpr hxe)))) hαβ
      have hy_e2 : y ∈ e₂.toFinset := by
        obtain ⟨e, he, hye⟩ := (mem_classEdgeVertices_iff H c).mp hy_cev
        rw [hmono_eq, mem_insert, mem_singleton] at he
        exact he.elim
          (fun h ↦ absurd (((mem_cpart_iff c α y).mp
            (hA1_sub (h ▸ Sym2.mem_toFinset.mpr hye))).symm.trans hcy) hαβ)
          (fun h ↦ Sym2.mem_toFinset.mpr (h ▸ hye))
      obtain ⟨hF₁, hcF₁⟩ :=
        cliqueExt_missing_one H c hf hαβ hcx hcy e₁.toFinset hA1_sub hA1_c hA1_cl
      have hf' : missingCrossEdges H c = {s(y, x)} := by simpa [Sym2.eq_swap] using hf
      obtain ⟨hF₂, hcF₂⟩ :=
        cliqueExt_missing_one H c hf' (Ne.symm hαβ) hcy hcx e₂.toFinset hA2_sub hA2_c hA2_cl
      have hdisjF := disjoint_cliqueExt_diff c hαβ e₁.toFinset e₂.toFinset _ _ hA1_sub hA2_sub hA1_c
        (fun j _ ↦ missingB_sub c x e₁.toFinset β y j)
          (fun j _ ↦ missingB_sub c y e₂.toFinset α x j)
      have hcardF : (cliqueExt α e₁.toFinset (missingB c x e₁.toFinset β y)).card +
          (cliqueExt β e₂.toFinset (missingB c y e₂.toFinset α x)).card ≤
            #(H.cliqueFinset (r + 1)) := by
        rw [← card_union_of_disjoint hdisjF]; exact card_le_card (union_subset hF₁ hF₂)
      rw [hcF₁, hcF₂, ite_eq_left_iff.mpr (fun h ↦ (h hx_e1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hy_e2).elim),
        show (Finset.univ.erase β).erase α = (Finset.univ.erase α).erase β from
          erase_right_comm] at hcardF
      have hα_ge : 1 ≤ #(cpart c α) := by rcases ha_b α with h | h <;> omega
      have hβ_ge : 1 ≤ #(cpart c β) := by rcases ha_b β with h | h <;> omega
      have hsum_eq : (#(cpart c β) - 1) * (∏ j ∈ (Finset.univ.erase α).erase β, #(cpart c j)) +
          (#(cpart c α) - 1) * (∏ j ∈ (Finset.univ.erase α).erase β, #(cpart c j)) =
          (#(cpart c α) +
            #(cpart c β) - 2) * ∏ j ∈ (Finset.univ.erase α).erase β, #(cpart c j) := by
        rw [← add_mul]; congr 1; omega
      rw [hsum_eq] at hcardF
      exact (case2_prod_lower_bound hr hm (fun i ↦ #(cpart c i))
        (sum_cpart_card c) hq hαβ).trans hcardF

end Papers.arxiv_2003_12917
