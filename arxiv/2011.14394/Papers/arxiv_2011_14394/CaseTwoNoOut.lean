module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.Lemmas

/-!
# Case 2: $T_1 \supseteq x_1 \dots x_i$ with $b_1 = 1$ and $N^+(y_i) \cap T_2 = \emptyset$

Formalizes Case 2 ($b_1 = 1$, every copy $y_1 \dots y_i$ in $T_1$ has
$N^+(y_i) \cap T_2 = \emptyset$, `Thesis.tex` L251) of Theorem 4 from Charbel Bou Hanna,
"Paths in tournaments, a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 1: Basic Subset, Degree, and Path-Gluing Helpers -/

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] : Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inDegree_le_outDegree_of_min {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {v : V} (hv : D.inDegree v = D.minInDegree) (x : V) : D.inDegree x ≤ D.outDegree v := by
  have : Nonempty V := ⟨v⟩; have := D.inDegree_le_maxInDegree x
  have := hD.minInDegree_add_maxOutDegree; have := hD.outDegree_add_inDegree v; omega

private lemma disj_in_out {V : Type*} {D : Digraph V} (hD : D.IsTournament) {v x y : V}
    (hx : x ∈ D.inNeighborSet v) (hy : y ∈ D.outNeighborSet v) : x ≠ y :=
  fun h ↦ hD.isOriented.not_adj_symm hx (h ▸ hy)

private lemma ne_of_mem_in {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) : x ≠ v :=
  fun h ↦ hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma ne_of_mem_out {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) : x ≠ v :=
  fun h ↦ hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma cyc_adj_succ (j : Fin 3) : cycTournamentFinThree.Adj j (j + 1) := by
  fin_cases j <;> decide
private lemma cyc_adj_add2 (j : Fin 3) : cycTournamentFinThree.Adj (j + 2) j := by
  fin_cases j <;> decide
private lemma fin3_ne_succ (j : Fin 3) : j ≠ j + 1 := by fin_cases j <;> decide
private lemma fin3_ne_add2 (j : Fin 3) : j ≠ j + 2 := by fin_cases j <;> decide
private lemma fin3_add1_ne_add2 (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide

private lemma eq_rec_fin_bool_apply {m n : ℕ} (h : m = n) (f : Fin m → Bool)
    (g : Fin n → Bool) (heq : (h ▸ f) = g) (t : Fin n) : f (t.cast h.symm) = g t := by
  subst h; exact congrFun heq t

private lemma injective_fin3 {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Function.Injective ![x₀, x₁, x₂] := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma injective_fin6 {α : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄) (h05 : x₀ ≠ x₅)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅) (h23 : x₂ ≠ x₃)
    (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅) (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄, x₅] := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private def induceInsertComplIso {V : Type*} (D : Digraph V) {w : V} {A : Set V} (hw : w ∉ A) :
    ((D.induce (insert w A)).induce
      ({⟨w, Set.mem_insert w A⟩}ᶜ : Set (insert w A : Set V))).Iso (D.induce A) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, (Set.mem_insert_iff.mp x.1.2).elim
        (fun h ↦ (x.2 (Subtype.ext h)).elim) id⟩
      invFun := fun y ↦ ⟨⟨y.1, Set.mem_insert_of_mem w y.2⟩,
        fun h ↦ have hyw : y.1 = w := Subtype.ext_iff.mp h; hw (hyw ▸ y.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl

private lemma inDegree_insert_eq_zero {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {w : V} {A : Set V} [Fintype (insert w A : Set V)]
    (hadj : ∀ y ∈ A, D.Adj w y) :
    (D.induce (insert w A)).inDegree ⟨w, Set.mem_insert w A⟩ = 0 := by
  rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxw; rw [induce_adj] at hxw
  rcases Set.mem_insert_iff.mp hx with rfl | hxA
  · exact hD.isLoopless.not_adj_self x hxw
  · exact hD.isOriented.not_adj_symm (hadj x hxA) hxw

private def orientedPathSnoc {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (f : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy D)
    (w : V) (hbridge : D.orientedPathDirAdj (dirs ⟨k - 1, by omega⟩) (f (Fin.last (k - 1))) w)
    (hw : w ∉ Set.range f) : (orientedPath k dirs).Copy D :=
  orientedPathJoin (by omega : (k - 1) + 1 + 0 = k) f (orientedPathSingleton D w)
    (by simpa [orientedPathSingleton_apply] using hbridge)
    (fun i _ h ↦ hw ⟨i, by simpa [orientedPathSingleton_apply] using h⟩)
    (fun _ ↦ by simp) (fun i ↦ i.elim0)

private lemma exists_spanning_directedPath {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {m : ℕ} (hm : m + 1 = Fintype.card V) :
    Nonempty ((orientedPath m (directedDirs true m)).Copy D) := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hmax : ∀ t : Finset D.SCC, t.Nonempty → ∃ c ∈ t, ∀ x ∈ t, x ≤ c := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => exact fun h ↦ (Finset.not_nonempty_empty h).elim
    | @insert a u _ ihu =>
      intro _; by_cases hu : u.Nonempty
      · obtain ⟨c, hc, hcu⟩ := ihu hu
        rcases hD.scc_le_total a c with hac | hca
        · exact ⟨c, Finset.mem_insert_of_mem hc, fun x hx ↦
            (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hac) (hcu x)⟩
        · exact ⟨a, Finset.mem_insert_self a u, fun x hx ↦
            (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hcu x h).trans hca⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hu; subst hu
        exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ le_rfl⟩
  obtain ⟨C, _, hCmax⟩ := hmax Finset.univ ⟨D.toSCC v₀, Finset.mem_univ _⟩
  obtain ⟨x, hx⟩ := C.carrier_nonempty
  obtain ⟨r, f, hr, _, _⟩ := scc_initial_segment_directedPath_ending hD C hx
  have hrm : r = m := by
    have huniv : {v : V | D.toSCC v ≤ C} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun v ↦ hCmax (D.toSCC v) (Finset.mem_univ _)
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hr; omega
  exact ⟨orientedPathCast hrm (fun _ ↦ by simp) f⟩

private lemma containsCopy_of_antiDirected_four {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 5) {dirs : Fin 4 → Bool}
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath 4 dirs).IsAntiDirected))
    (hd0 : dirs ⟨0, by omega⟩ = false) (hd1 : dirs ⟨1, by omega⟩ = true)
    (hd2 : dirs ⟨2, by omega⟩ = false)
    (htail : sliceDirs dirs 3 4 le_rfl = directedDirs true (4 - 3)) :
    (orientedPath 4 dirs).ContainsCopy D := by
  have hd3 : dirs ⟨3, by omega⟩ = true := by
    simpa [sliceDirs_apply] using congrFun htail ⟨0, by omega⟩
  have had : (orientedPath 4 dirs).IsAntiDirected := by
    rw [isAntiDirected_orientedPath_iff]; intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp_all
  exact (hD.containsCopy_orientedPath_isAntiDirected_iff had (by omega)).mpr
    fun hex ↦ hnot ⟨hex, had⟩

/-! ### Section 2: Source-Inserted Path Avoiding Origin `v` -/

private lemma exists_copy_insert_source_directed_false {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} {A : Set V}
    (hv_not : v ∉ A) (hv_src : ∀ y ∈ A, D.Adj v y)
    {m : ℕ} (hm : A.ncard = m) (hm1 : 1 ≤ m) :
    ∃ g : (orientedPath m (directedDirs false m)).Copy (D.induce (insert v A)), (g 0).1 ≠ v := by
  let _ : Fintype A := Fintype.ofFinite A
  have hAcard : Fintype.card A = m := (card_coe_eq_ncard A).trans hm
  obtain ⟨q⟩ := exists_spanning_directedPath (hD.induce A)
    (by rw [hAcard]; omega : (m - 1) + 1 = Fintype.card A)
  let qRev := orientedPathReverse q
  let qD : (orientedPath (m - 1) (directedDirs false (m - 1))).Copy D :=
    orientedPathCast rfl (fun _ ↦ by simp) ((Copy.induce D A).comp qRev)
  have hqD_mem : ∀ t, qD t ∈ A := fun t ↦ by
    simp only [qD, orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply]; exact (qRev _).2
  let H := D.induce (insert v A)
  let qH : (orientedPath (m - 1) (sliceDirs (directedDirs false m) 0 (m - 1) (by omega))).Copy H :=
    ofOrientedPathDirAdj (fun t ↦ ⟨qD t, Set.mem_insert_of_mem v (hqD_mem t)⟩)
      (fun _ _ h ↦ qD.injective (congrArg Subtype.val h))
      (fun t ↦ by simpa [H, induce_adj, orientedPathDirAdj_false] using orientedPath_step qD t)
  have hqH_val : ∀ t, (qH t).1 = qD t := fun t ↦
    congrArg Subtype.val (ofOrientedPathDirAdj_apply _ _ _ t)
  let w : (insert v A : Set V) := ⟨v, Set.mem_insert v A⟩
  have hw_not : w ∉ Set.range qH := by
    rintro ⟨t, ht⟩
    have h' : qD t = v := (hqH_val t).symm.trans (congrArg Subtype.val ht)
    exact hv_not (h' ▸ hqD_mem t)
  let g := orientedPathSnoc hm1 qH w
    (by rw [directedDirs_apply, orientedPathDirAdj_false, induce_adj, hqH_val (Fin.last (m - 1))]
        exact hv_src _ (hqD_mem (Fin.last (m - 1))))
    hw_not
  refine ⟨g, fun h0 ↦ ?_⟩
  have hg0 : g 0 = qH 0 := by simp [g, orientedPathSnoc]
  have hq0 : (g 0).1 = qD 0 := (congrArg Subtype.val hg0).trans (hqH_val 0)
  exact hv_not ((hq0 ▸ h0) ▸ hqD_mem 0)

private lemma exists_copy_insert_source_card_two {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {v : V} {A : Set V}
    (hv_not : v ∉ A) (hv_src : ∀ y ∈ A, D.Adj v y)
    (hA : A.ncard = 2) {d : Fin 2 → Bool} (hndir : ¬ IsDirectedDirs 2 d) :
    ∃ g : (orientedPath 2 d).Copy (D.induce (insert v A)), (g 0).1 ≠ v := by
  obtain ⟨x, y, hxy, hAeq⟩ := Set.ncard_eq_two.mp hA
  obtain ⟨a, b, haA, hbA, hab⟩ : ∃ a b : V, a ∈ A ∧ b ∈ A ∧ D.Adj a b :=
    (hD.adj_or_adj hxy).elim (fun h ↦ ⟨x, y, by simp [hAeq], by simp [hAeq], h⟩)
      (fun h ↦ ⟨y, x, by simp [hAeq], by simp [hAeq], h⟩)
  have hd01 : d 0 ≠ d 1 := fun heq ↦ hndir <| isDirectedDirs_iff.mpr <| by
    cases h0 : d 0
    · exact .inr fun t ↦ by fin_cases t <;> simp [h0, ← heq]
    · exact .inl fun t ↦ by fin_cases t <;> simp [h0, ← heq]
  let H := D.induce (insert v A)
  let va : (insert v A : Set V) := ⟨a, Set.mem_insert_of_mem v haA⟩
  let vb : (insert v A : Set V) := ⟨b, Set.mem_insert_of_mem v hbA⟩
  let vv : (insert v A : Set V) := ⟨v, Set.mem_insert v A⟩
  have hvab : vb ≠ va := fun h ↦ have hba : b = a := Subtype.ext_iff.mp h
    hD.isLoopless.ne_of_adj hab hba.symm
  have hvbv : vb ≠ vv := fun h ↦ have hbv : b = v := Subtype.ext_iff.mp h; hv_not (hbv ▸ hbA)
  have hvav : va ≠ vv := fun h ↦ have hav : a = v := Subtype.ext_iff.mp h; hv_not (hav ▸ haA)
  have hav_ne : a ≠ v := fun h ↦ hv_not (h ▸ haA)
  have hbv_ne : b ≠ v := fun h ↦ hv_not (h ▸ hbA)
  cases hd0 : d 0
  · have hd1 : d 1 = true := by rw [hd0] at hd01; cases h : d 1 <;> simp_all
    refine ⟨ofOrientedPathDirAdj ![vb, vv, va] (injective_fin3 hvbv hvab hvav.symm)
      fun t ↦ by fin_cases t <;> dsimp
                 · rw [hd0, orientedPathDirAdj_false, induce_adj]; exact hv_src b hbA
                 · rw [hd1, orientedPathDirAdj_true, induce_adj]; exact hv_src a haA,
      fun h ↦ hbv_ne (by simpa using h)⟩
  · have hd1 : d 1 = false := by rw [hd0] at hd01; cases h : d 1 <;> simp_all
    refine ⟨ofOrientedPathDirAdj ![va, vb, vv] (injective_fin3 hvab.symm hvav hvbv)
      fun t ↦ by fin_cases t <;> dsimp
                 · rw [hd0, orientedPathDirAdj_true, induce_adj]; exact hab
                 · rw [hd1, orientedPathDirAdj_false, induce_adj]; exact hv_src b hbA,
      fun h ↦ hav_ne (by simpa using h)⟩

private lemma exists_copy_insert_source_avoiding {V : Type u} [Finite V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (v : V) (A : Set V)
    (hv_not : v ∉ A) (hv_src : ∀ y ∈ A, D.Adj v y) (hle : A.ncard + 1 ≤ n)
    (m : ℕ) (hm : A.ncard = m) (hm1 : 1 ≤ m) (d : Fin m → Bool) :
    (∃ g : (orientedPath m d).Copy (D.induce (insert v A)), (g 0).1 ≠ v) ∨
      d = directedDirs true m ∨
      (∃ hm3 : m = 3, (hm3 ▸ d) = pPlusOneTwo ∧
        Nonempty ((D.induce A).Iso cycTournamentFinThree)) := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype A := Fintype.ofFinite A
  classical
  by_cases ht : d = directedDirs true m
  · exact .inr (.inl ht)
  · by_cases hf : d = directedDirs false m
    · subst hf; exact .inl (exists_copy_insert_source_directed_false hD hv_not hv_src hm hm1)
    · have hndir : ¬ IsDirectedDirs m d := by
        rw [isDirectedDirs_iff_eq_directedDirs]; exact not_or.mpr ⟨ht, hf⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt; obtain rfl : m = 1 := by omega
        cases h0 : d ⟨0, by omega⟩
        · exact hf (funext fun t ↦ by fin_cases t; rw [directedDirs_apply]; exact h0)
        · exact ht (funext fun t ↦ by fin_cases t; rw [directedDirs_apply]; exact h0)
      by_cases hm_eq2 : m = 2
      · subst hm_eq2; exact .inl (exists_copy_insert_source_card_two hD hv_not hv_src hm hndir)
      · have hins_card : Fintype.card (insert v A : Set V) = m + 1 := by
          rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hv_not (Set.toFinite A), hm]
        let H := D.induce (insert v A)
        by_cases hex : ∃ h3 : m = 3, (h3 ▸ d) = pPlusOneTwo ∧ Nonempty
            ((H.induce ({⟨v, Set.mem_insert v A⟩}ᶜ : Set (insert v A : Set V))).Iso
              cycTournamentFinThree)
        · obtain ⟨h3, hd3, ⟨ψ⟩⟩ := hex
          exact .inr (.inr ⟨h3, hd3, ⟨(induceInsertComplIso D hv_not).symm.trans ψ⟩⟩)
        · obtain ⟨g, hg0⟩ := simple_lemma_part_one ih (hD.induce (insert v A)) (by omega)
            (by omega) (inDegree_insert_eq_zero hD hv_src) (by omega) hndir hex
          exact .inl ⟨g, fun h ↦ hg0 (Subtype.ext h)⟩

/-! ### Section 3: Unique Source and Prefix Structure of $T_1$ -/

private lemma inDegree_induce_inNeighborSet_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) {v : V} (hv : D.inDegree v = i)
    {d₁ : Fin (i - 1) → Bool}
    (hno_out : ∀ (g : (orientedPath (i - 1) d₁).Copy (D.induce (D.inNeighborSet v))),
      ∀ w ∈ D.outNeighborSet v, D.Adj w (g (Fin.last (i - 1))).1)
    [Fintype (D.inNeighborSet v)]
    (g : (orientedPath (i - 1) d₁).Copy (D.induce (D.inNeighborSet v))) :
    (D.induce (D.inNeighborSet v)).inDegree (g (Fin.last (i - 1))) = 0 := by
  classical
  let vi : V := (g (Fin.last (i - 1))).1
  have hle : (D.inNeighborSet vi).ncard ≤ (D.outNeighborSet v).ncard := by
    rw [← inDegree_eq_ncard, ← outDegree_eq_ncard]
    exact inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm) vi
  have heq : D.inNeighborSet vi = D.outNeighborSet v :=
    (Set.eq_of_subset_of_ncard_le (fun w hw ↦ hno_out g w hw) hle (Set.toFinite _)).symm
  rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxv; rw [induce_adj] at hxv
  exact disj_in_out hD hx (heq ▸ hxv) rfl

private lemma copy_inNeighborSet_last_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) {v : V} (hv : D.inDegree v = i)
    {d₁ : Fin (i - 1) → Bool}
    (hno_out : ∀ (g : (orientedPath (i - 1) d₁).Copy (D.induce (D.inNeighborSet v))),
      ∀ w ∈ D.outNeighborSet v, D.Adj w (g (Fin.last (i - 1))).1)
    (f₁ g : (orientedPath (i - 1) d₁).Copy (D.induce (D.inNeighborSet v))) :
    g (Fin.last (i - 1)) = f₁ (Fin.last (i - 1)) := by
  let _ : Fintype (D.inNeighborSet v) := Fintype.ofFinite (D.inNeighborSet v)
  have hT₁ := hD.induce (D.inNeighborSet v)
  have hf := inDegree_induce_inNeighborSet_eq_zero hD hmax hmin hv hno_out f₁
  have hg := inDegree_induce_inNeighborSet_eq_zero hD hmax hmin hv hno_out g
  by_contra hne
  exact absurd (hT₁.inDegree_eq_zero_iff_forall_ne_adj.mp hf (g (Fin.last (i - 1))) hne)
    (inDegree_eq_zero_iff.mp hg (f₁ (Fin.last (i - 1))))

private lemma prefix_structure_of_two_le {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi2 : 2 ≤ i) (hik : i ≤ k - i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hno_out : ∀ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
        (D.induce (D.inNeighborSet v))),
      ∀ w ∈ D.outNeighborSet v, D.Adj w (g (Fin.last (i - 1))).1) :
    dirs ⟨i - 2, by omega⟩ = false ∧
      (sliceDirs dirs 0 (i - 1) hi_le = directedDirs false (i - 1) ∨
        (i = 4 ∧ Nonempty
          (((D.induce (D.inNeighborSet v)).induce
            ({f₁ (Fin.last (i - 1))}ᶜ : Set (D.inNeighborSet v))).Iso
            cycTournamentFinThree))) := by
  classical
  let S₁ := D.inNeighborSet v; let T₁ := D.induce S₁
  have hT₁ : T₁.IsTournament := hD.induce S₁
  let vi : S₁ := f₁ (Fin.last (i - 1)); let vim1 : S₁ := f₁ ⟨i - 2, by omega⟩
  have hvi_src := inDegree_induce_inNeighborSet_eq_zero hD hmax hmin hv hno_out f₁
  have hne_vi : vim1 ≠ vi := fun h ↦ by
    have hval := congrArg Fin.val (f₁.injective h); simp only [Fin.val_last] at hval; omega
  have hvi_vim1 : T₁.Adj vi vim1 := hT₁.inDegree_eq_zero_iff_forall_ne_adj.mp hvi_src vim1 hne_vi
  have hd_im2 : dirs ⟨i - 2, by omega⟩ = false := by
    have hstep := orientedPath_step f₁ ⟨i - 2, by omega⟩; rw [sliceDirs_apply] at hstep
    cases hd : dirs ⟨i - 2, by omega⟩
    · rfl
    · exfalso; simp only [Nat.zero_add, hd, orientedPathDirAdj_true] at hstep
      have hs : (⟨i - 2, by omega⟩ : Fin (i - 1)).succ = Fin.last (i - 1) :=
        Fin.ext (by simp; omega)
      rw [hs] at hstep; exact hT₁.isOriented.not_adj_symm hvi_vim1 hstep
  refine ⟨hd_im2, ?_⟩
  let d₁ := sliceDirs dirs 0 (i - 1) hi_le
  by_cases hdir : d₁ = directedDirs false (i - 1)
  · exact .inl hdir
  · by_cases hi2_eq : i = 2
    · exfalso; apply hdir; subst hi2_eq; funext t; fin_cases t; simpa [d₁] using hd_im2
    · by_cases hi3_eq : i = 3
      · exfalso; subst hi3_eq
        have hd1_1 : d₁ 1 = false := by simpa [d₁] using hd_im2
        have hd1_0 : d₁ 0 = true := by
          by_contra hf0; have hf0' := Bool.eq_false_of_not_eq_true hf0
          apply hdir; funext t; fin_cases t <;> simp [hf0', hd1_1]
        have hv1_v2 : T₁.Adj (f₁ ⟨0, by omega⟩) (f₁ ⟨1, by omega⟩) := by
          have hstep := orientedPath_step f₁ ⟨0, by omega⟩
          rw [show sliceDirs dirs 0 (3 - 1) hi_le ⟨0, by omega⟩ = true from hd1_0,
            orientedPathDirAdj_true] at hstep; exact hstep
        have h12 : f₁ ⟨0, by omega⟩ ≠ f₁ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (f₁.injective h); simp at this
        have h23 : f₁ ⟨1, by omega⟩ ≠ f₁ (Fin.last 2) := fun h ↦ by
          have := congrArg Fin.val (f₁.injective h); simp at this
        have h13 : f₁ ⟨0, by omega⟩ ≠ f₁ (Fin.last 2) := fun h ↦ by
          have := congrArg Fin.val (f₁.injective h); simp at this
        let g : (orientedPath 2 d₁).Copy T₁ :=
          ofOrientedPathDirAdj ![f₁ (Fin.last 2), f₁ ⟨1, by omega⟩, f₁ ⟨0, by omega⟩]
            (injective_fin3 h23.symm h13.symm h12.symm) fun t ↦ by
              fin_cases t <;> dsimp
              · rw [hd1_0, orientedPathDirAdj_true]; exact hvi_vim1
              · rw [hd1_1, orientedPathDirAdj_false]; exact hv1_v2
        have hg2 : g (Fin.last 2) = f₁ ⟨0, by omega⟩ := by simp [g]
        exact h13 (hg2.symm.trans (copy_inNeighborSet_last_eq hD hmax hmin hv hno_out f₁ g))
      · have hS1_card : Fintype.card S₁ = i := by
          rw [card_coe_eq_ncard, ← inDegree_eq_ncard, hv]
        let d₁Rev := reverseDirs d₁
        have hd1Rev_0 : d₁Rev ⟨0, by omega⟩ = true := by
          simp only [d₁Rev, reverseDirs_apply, d₁, sliceDirs_apply, Nat.zero_add]
          rw [show (⟨0, by omega⟩ : Fin (i - 1)).rev = ⟨i - 2, by omega⟩ from
            Fin.ext (by simp; omega), hd_im2]; rfl
        have hndir : ¬ IsDirectedDirs (i - 1) d₁Rev := by
          rw [isDirectedDirs_iff]; rintro (ht | hf)
          · apply hdir; funext t; have ht' := ht t.rev
            simp only [d₁Rev, reverseDirs_apply, Fin.rev_rev, Bool.not_eq_true'] at ht'
            simp [ht']
          · have hf0 := hf ⟨0, by omega⟩; rw [hd1Rev_0] at hf0; cases hf0
        by_cases hex : ∃ h3 : i - 1 = 3, (h3 ▸ d₁Rev) = pPlusOneTwo ∧
            Nonempty ((T₁.induce ({vi}ᶜ : Set S₁)).Iso cycTournamentFinThree)
        · obtain ⟨h3, _, hcyc⟩ := hex; exact .inr ⟨by omega, hcyc⟩
        · exfalso
          obtain ⟨gRev, hgRev0⟩ := simple_lemma_part_one ih hT₁ (by omega) (by omega)
            hvi_src (by omega) hndir hex
          let g : (orientedPath (i - 1) d₁).Copy T₁ :=
            orientedPathCast rfl (fun _ ↦ by simp [d₁Rev]) (orientedPathReverse gRev)
          have hg_last : g (Fin.last (i - 1)) = gRev 0 := by simp [g]
          exact hgRev0
            (hg_last.symm.trans (copy_inNeighborSet_last_eq hD hmax hmin hv hno_out f₁ g))

/-! ### Section 4: Path Gluing Helpers for `case_two_no_out_or_symmetry` -/

private def prefixBeforeVi {V : Type*} {D : Digraph V} {k i : ℕ} (hi2 : 2 ≤ i)
    (hi_le : i - 1 ≤ k) {dirs : Fin k → Bool} {v : V}
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v))) :
    (orientedPath (i - 2)
      (sliceDirs (sliceDirs dirs 0 (i - 1) hi_le) 0 (i - 2) (by omega))).Copy D :=
  orientedPathSubslice ((Copy.induce D (D.inNeighborSet v)).comp f₁) 0 (i - 2)
    (Nat.zero_le _) (by omega)

private lemma prefixBeforeVi_apply {V : Type*} {D : Digraph V} {k i : ℕ} (hi2 : 2 ≤ i)
    (hi_le : i - 1 ≤ k) {dirs : Fin k → Bool} {v : V}
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v))) (t : Fin ((i - 2) + 1)) :
    prefixBeforeVi hi2 hi_le f₁ t = (f₁ ⟨t.val, by omega⟩).1 := by
  simp [prefixBeforeVi, orientedPathSubslice_apply]

private lemma prefixBeforeVi_range {V : Type*} {D : Digraph V} {k i : ℕ} (hi2 : 2 ≤ i)
    (hi_le : i - 1 ≤ k) {dirs : Fin k → Bool} {v : V}
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v))) :
    Set.range (prefixBeforeVi hi2 hi_le f₁) ⊆
      D.inNeighborSet v \ {(f₁ (Fin.last (i - 1))).1} := by
  rintro _ ⟨t, rfl⟩; rw [prefixBeforeVi_apply]
  refine ⟨(f₁ ⟨t.val, by omega⟩).2, fun heq ↦ ?_⟩
  have hval := congrArg Fin.val (f₁.injective (Subtype.ext heq))
  simp only [Fin.val_last] at hval; omega

private lemma glue_no_out_with_avoiding_suffix {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {k i : ℕ} (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) (dirs : Fin k → Bool)
    (hd_im1 : dirs ⟨i - 1, by omega⟩ = true) (hd_i : dirs ⟨i, by omega⟩ = false)
    {v : V} (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).Copy
      (D.induce (D.inNeighborSet v)))
    (hno_out_f1 : ∀ w ∈ D.outNeighborSet v, D.Adj w (f₁ (Fin.last (i - 1))).1)
    {a : V} (ha_S2 : a ∈ D.outNeighborSet v)
    (hpref_adj : ∀ hi2 : 2 ≤ i, D.Adj a (f₁ ⟨i - 2, by omega⟩).1 ∧
      dirs ⟨i - 2, by omega⟩ = false)
    (g : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (insert v (D.outNeighborSet v \ {a}))))
    (hg0 : (g 0).1 ≠ v) : (orientedPath k dirs).ContainsCopy D := by
  let S₁ := D.inNeighborSet v; let S₂ := D.outNeighborSet v
  let vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have havi_inj : Function.Injective (![a, vi] : Fin 2 → V) := fun p q h ↦ by
    fin_cases p <;> fin_cases q <;>
      simp_all [disj_in_out hD hvi_S1 ha_S2, (disj_in_out hD hvi_S1 ha_S2).symm]
  have havi_adj : ∀ t : Fin 1,
      D.orientedPathDirAdj (dirs ⟨i - 1, by omega⟩) (![a, vi] t.castSucc) (![a, vi] t.succ) :=
    fun t ↦ by fin_cases t; dsimp; rw [hd_im1, orientedPathDirAdj_true]; exact hno_out_f1 a ha_S2
  let avi : (orientedPath 1 (fun _ : Fin 1 ↦ dirs ⟨i - 1, by omega⟩)).Copy D :=
    ofOrientedPathDirAdj ![a, vi] havi_inj havi_adj
  have havi_apply : ∀ t : Fin 2, avi t = ![a, vi] t := fun t ↦
    ofOrientedPathDirAdj_apply ![a, vi] havi_inj havi_adj t
  have havi_mem : ∀ t, avi t ∈ ({a, vi} : Set V) := fun t ↦ by
    rw [havi_apply]; fin_cases t <;> simp [Set.mem_insert_iff]
  let gD := (Copy.induce D (insert v (S₂ \ {a}))).comp g
  have hgD_mem : ∀ t, gD t ∈ insert v (S₂ \ {a}) := fun t ↦ (g t).2
  have hgD0_S2 : gD 0 ∈ S₂ :=
    (Set.mem_insert_iff.mp (hgD_mem 0)).elim (fun h ↦ (hg0 h).elim) And.left
  let right := orientedPathJoin (dirs := sliceDirs dirs (i - 1) k le_rfl)
    (by omega : 1 + 1 + (k - (i + 1)) = k - (i - 1)) avi gD
    (by have h1 : avi (Fin.last 1) = vi := havi_apply (Fin.last 1)
        rw [sliceDirs_apply, show (⟨i - 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
          Fin.ext (by dsimp; omega), hd_i, orientedPathDirAdj_false, h1]
        exact hno_out_f1 (gD 0) hgD0_S2)
    (fun t₁ t₂ heq ↦ by
      have hm := heq ▸ hgD_mem t₂
      rcases havi_mem t₁ with ha | hvi
      · rcases Set.mem_insert_iff.mp (ha ▸ hm) with hv' | hS2
        · exact ne_of_mem_out hD ha_S2 hv'
        · exact hS2.2 rfl
      · rcases Set.mem_insert_iff.mp (hvi ▸ hm) with hv' | hS2
        · exact ne_of_mem_in hD hvi_S1 hv'
        · exact disj_in_out hD hvi_S1 hS2.1 rfl)
    (fun _ ↦ by simp)
    (fun t ↦ by simp [sliceDirs_apply, show i - 1 + (1 + 1 + t.val) = i + 1 + t.val by omega])
  by_cases hi_eq1 : i = 1
  · subst hi_eq1; exact ⟨orientedPathCast (by omega : k - (1 - 1) = k) (fun _ ↦ by simp) right⟩
  · have hi2 : 2 ≤ i := by omega
    obtain ⟨ha_vim1, hd_im2⟩ := hpref_adj hi2
    refine ⟨orientedPathJoin (by omega : (i - 2) + 1 + (k - (i - 1)) = k)
      (prefixBeforeVi hi2 (by omega) f₁) right ?_ ?_ (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + t.val = i - 2 + 1 + t.val by omega])⟩
    · have h0 : avi 0 = a := havi_apply 0
      rw [hd_im2, orientedPathDirAdj_false, prefixBeforeVi_apply, orientedPathJoin_zero, h0]
      exact ha_vim1
    · intro t₁ t₂ heq
      have h1 := prefixBeforeVi_range hi2 (by omega) f₁ ⟨t₁, rfl⟩
      have hm : right t₂ ∈ Set.range right := ⟨t₂, rfl⟩
      rw [range_orientedPathJoin, ← heq] at hm
      rcases hm with ⟨t, ht⟩ | ⟨t, ht⟩
      · rcases ht ▸ havi_mem t with ha | hvi
        · exact disj_in_out hD h1.1 ha_S2 ha
        · exact h1.2 (Set.mem_singleton_iff.mpr hvi)
      · rcases Set.mem_insert_iff.mp (ht ▸ hgD_mem t) with hv' | hS2
        · exact ne_of_mem_in hD h1.1 hv'
        · exact disj_in_out hD h1.1 hS2.1 rfl

private lemma glue_no_out_cyc_tthree_case {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {k i : ℕ} (hi2 : 2 ≤ i) (hk_eq : k - (i + 1) = 3) (dirs : Fin k → Bool)
    (hd_im2 : dirs ⟨i - 2, by omega⟩ = false) (hd_im1 : dirs ⟨i - 1, by omega⟩ = true)
    (hd_i : dirs ⟨i, by omega⟩ = false)
    (hd_tail : (hk_eq ▸ sliceDirs dirs (i + 1) k le_rfl) = pPlusOneTwo)
    {v : V} (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).Copy
      (D.induce (D.inNeighborSet v)))
    (hno_out_f1 : ∀ w ∈ D.outNeighborSet v, D.Adj w (f₁ (Fin.last (i - 1))).1)
    {a b : V} (ha_S2 : a ∈ D.outNeighborSet v) (hb_S2 : b ∈ D.outNeighborSet v \ {a})
    (ha_vim1 : D.Adj a (f₁ ⟨i - 2, by omega⟩).1) (hab : D.Adj a b)
    (φ : (D.induce (D.outNeighborSet v \ {a})).Iso cycTournamentFinThree) :
    (orientedPath k dirs).ContainsCopy D := by
  let S₁ := D.inNeighborSet v; let S₂ := D.outNeighborSet v
  let vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have hd_ip1 : dirs ⟨i + 1, by omega⟩ = true := by
    simpa [sliceDirs_apply, pPlusOneTwo_zero] using
      eq_rec_fin_bool_apply hk_eq _ pPlusOneTwo hd_tail 0
  have hd_ip2 : dirs ⟨i + 2, by omega⟩ = false := by
    simpa [sliceDirs_apply, pPlusOneTwo_one] using
      eq_rec_fin_bool_apply hk_eq _ pPlusOneTwo hd_tail 1
  have hd_ip3 : dirs ⟨i + 3, by omega⟩ = false := by
    simpa [sliceDirs_apply, pPlusOneTwo_two] using
      eq_rec_fin_bool_apply hk_eq _ pPlusOneTwo hd_tail 2
  let j : Fin 3 := φ ⟨b, hb_S2⟩
  let c : V := (φ.symm (j + 1)).1; let d : V := (φ.symm (j + 2)).1
  have hc_S2 : c ∈ S₂ \ {a} := (φ.symm (j + 1)).2
  have hd_S2 : d ∈ S₂ \ {a} := (φ.symm (j + 2)).2
  have hb_eq : (φ.symm j).1 = b := congrArg Subtype.val (φ.symm_apply_apply ⟨b, hb_S2⟩)
  have hdb : D.Adj d b := by
    simpa [induce_adj, d, hb_eq] using φ.symm.map_rel_iff.mpr (cyc_adj_add2 j)
  have hbc_ne : b ≠ c := fun h ↦ fin3_ne_succ j (φ.symm.injective (Subtype.ext (hb_eq.trans h)))
  have hbd_ne : b ≠ d := fun h ↦ fin3_ne_add2 j (φ.symm.injective (Subtype.ext (hb_eq.trans h)))
  have hcd_ne : c ≠ d := fun h ↦ fin3_add1_ne_add2 j (φ.symm.injective (Subtype.ext h))
  let gFun : Fin 6 → V := ![a, b, d, vi, c, v]
  have hginj : Function.Injective gFun :=
    injective_fin6 (Ne.symm hb_S2.2) (Ne.symm hd_S2.2) (disj_in_out hD hvi_S1 ha_S2).symm
      (Ne.symm hc_S2.2) (ne_of_mem_out hD ha_S2) hbd_ne (disj_in_out hD hvi_S1 hb_S2.1).symm
      hbc_ne (ne_of_mem_out hD hb_S2.1) (disj_in_out hD hvi_S1 hd_S2.1).symm hcd_ne.symm
      (ne_of_mem_out hD hd_S2.1) (disj_in_out hD hvi_S1 hc_S2.1) (ne_of_mem_in hD hvi_S1)
      (ne_of_mem_out hD hc_S2.1)
  let gSuf : (orientedPath 5 ![dirs ⟨i - 1, by omega⟩, dirs ⟨i, by omega⟩,
      dirs ⟨i + 1, by omega⟩, dirs ⟨i + 2, by omega⟩, dirs ⟨i + 3, by omega⟩]).Copy D :=
    ofOrientedPathDirAdj gFun hginj fun t ↦ by
      fin_cases t <;> dsimp
      · rw [hd_im1, orientedPathDirAdj_true]; exact hab
      · rw [hd_i, orientedPathDirAdj_false]; exact hdb
      · rw [hd_ip1, orientedPathDirAdj_true]; exact hno_out_f1 d hd_S2.1
      · rw [hd_ip2, orientedPathDirAdj_false]; exact hno_out_f1 c hc_S2.1
      · rw [hd_ip3, orientedPathDirAdj_false]; exact hc_S2.1
  refine ⟨orientedPathJoin (by omega : (i - 2) + 1 + 5 = k)
    (prefixBeforeVi hi2 (by omega) f₁) gSuf ?_ ?_ (fun _ ↦ by simp)
    (fun t ↦ by fin_cases t <;> exact congrArg dirs (Fin.ext (by dsimp; omega)))⟩
  · have hg0 : gSuf 0 = a := by simp [gSuf, gFun]
    rw [hd_im2, orientedPathDirAdj_false, prefixBeforeVi_apply, hg0]; exact ha_vim1
  · intro t₁ t₂ heq
    have h1 := prefixBeforeVi_range hi2 (by omega) f₁ ⟨t₁, rfl⟩
    have hm : gSuf t₂ = gFun t₂ := ofOrientedPathDirAdj_apply _ _ _ t₂
    rw [← heq] at hm; fin_cases t₂ <;> dsimp [gFun] at hm
    · exact disj_in_out hD h1.1 ha_S2 hm
    · exact disj_in_out hD h1.1 hb_S2.1 hm
    · exact disj_in_out hD h1.1 hd_S2.1 hm
    · exact h1.2 hm
    · exact disj_in_out hD h1.1 hc_S2.1 hm
    · exact ne_of_mem_in hD h1.1 hm

private lemma glue_no_out_directed_tail_ge_three {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k i : ℕ} (hi2 : 2 ≤ i) (hk_ge : i + 3 ≤ k) (dirs : Fin k → Bool)
    (hd_im2 : dirs ⟨i - 2, by omega⟩ = false) (hd_im1 : dirs ⟨i - 1, by omega⟩ = true)
    (hd_i : dirs ⟨i, by omega⟩ = false)
    (hd_tail : sliceDirs dirs (i + 1) k le_rfl = directedDirs true (k - (i + 1)))
    {v : V} (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).Copy
      (D.induce (D.inNeighborSet v)))
    (hno_out_f1 : ∀ w ∈ D.outNeighborSet v, D.Adj w (f₁ (Fin.last (i - 1))).1)
    {a b : V} (ha_S2 : a ∈ D.outNeighborSet v) (hb_S2 : b ∈ D.outNeighborSet v \ {a})
    (ha_vim1 : D.Adj a (f₁ ⟨i - 2, by omega⟩).1) (hab : D.Adj a b)
    (hS2_card : (D.outNeighborSet v).ncard = k - i) :
    (orientedPath k dirs).ContainsCopy D := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S₁ := D.inNeighborSet v; let S₂ := D.outNeighborSet v
  let vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have hd_true : ∀ m (hm1 : i + 1 ≤ m) (hm2 : m < k), dirs ⟨m, hm2⟩ = true := fun m hm1 hm2 ↦ by
    simpa [sliceDirs_apply, show i + 1 + (m - (i + 1)) = m by omega] using
      congrFun hd_tail ⟨m - (i + 1), by omega⟩
  let R : Set V := (S₂ \ {a}) \ {b}; let _ : Fintype R := Fintype.ofFinite R
  have hR_fcard : Fintype.card R = (k - i - 3) + 1 := by
    rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem hb_S2,
      Set.ncard_sdiff_singleton_of_mem ha_S2, hS2_card]; omega
  obtain ⟨Q⟩ := exists_spanning_directedPath (hD.induce R) hR_fcard.symm
  let QD := (Copy.induce D R).comp Q
  let QDC : (orientedPath ((k - (i + 2)) - 1)
      (sliceDirs (sliceDirs dirs (i + 2) k le_rfl) 0 ((k - (i + 2)) - 1) (by omega))).Copy D :=
    orientedPathCast (by omega : k - i - 3 = (k - (i + 2)) - 1)
      (fun t ↦ by simp only [directedDirs_apply, sliceDirs_apply, Nat.zero_add]
                  exact (hd_true (i + 2 + t.val) (by omega) (by omega)).symm) QD
  let Qvi := orientedPathSnoc (by omega : 1 ≤ k - (i + 2)) QDC vi
    (by rw [sliceDirs_apply, show (⟨i + 2 + ((k - (i + 2)) - 1), by omega⟩ : Fin k) =
          ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hd_true (k - 1) (by omega) (by omega), orientedPathDirAdj_true,
          orientedPathCast_last _ _ _]
        exact hno_out_f1 _ (Q _).2.1.1)
    (fun h ↦ by rw [range_orientedPathCast] at h; rcases h with ⟨t, ht⟩
                exact disj_in_out hD hvi_S1 (Q t).2.1.1 ht.symm)
  have hQvir : Set.range Qvi = Set.range QD ∪ {vi} := by
    have h1 : Set.range Qvi = Set.range QDC ∪ {vi} := by
      simp [Qvi, orientedPathSnoc, range_orientedPathJoin, range_orientedPathSingleton]
    rw [h1, range_orientedPathCast]
  let abv : (orientedPath 2 ![dirs ⟨i - 1, by omega⟩, dirs ⟨i, by omega⟩]).Copy D :=
    ofOrientedPathDirAdj ![a, b, v]
      (injective_fin3 (Ne.symm hb_S2.2) (ne_of_mem_out hD ha_S2) (ne_of_mem_out hD hb_S2.1))
      fun t ↦ by fin_cases t <;> dsimp
                 · rw [hd_im1, orientedPathDirAdj_true]; exact hab
                 · rw [hd_i, orientedPathDirAdj_false]; exact hb_S2.1
  have habv_mem : ∀ t, abv t ∈ ({a, b, v} : Set V) := fun t ↦ by fin_cases t <;> simp [abv]
  let right := orientedPathJoin (dirs := sliceDirs dirs (i - 1) k le_rfl)
    (by omega : 2 + 1 + (k - (i + 2)) = k - (i - 1)) abv Qvi
    (by have h2 : abv (Fin.last 2) = v := by simp [abv]
        have h0 : Qvi 0 = QD 0 := by simp [Qvi, orientedPathSnoc, QDC]
        rw [sliceDirs_apply, show (⟨i - 1 + 2, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hd_true (i + 1) le_rfl (by omega), orientedPathDirAdj_true,
          h2, h0]; exact (Q 0).2.1.1)
    (fun t₁ t₂ heq ↦ by
      have hm : Qvi t₂ ∈ Set.range Qvi := ⟨t₂, rfl⟩; rw [hQvir, ← heq] at hm
      rcases hm with ⟨t, ht⟩ | hvi
      · rcases habv_mem t₁ with ha | hb | hv'
        · exact (Q t).2.1.2 (ht.trans ha)
        · exact (Q t).2.2 (ht.trans hb)
        · exact ne_of_mem_out hD (Q t).2.1.1 (ht.trans hv')
      · rcases habv_mem t₁ with ha | hb | hv' <;>
          have hvi' : abv t₁ = vi := Set.mem_singleton_iff.mp hvi
        · exact disj_in_out hD hvi_S1 ha_S2 (ha.symm.trans hvi').symm
        · exact disj_in_out hD hvi_S1 hb_S2.1 (hb.symm.trans hvi').symm
        · exact ne_of_mem_in hD hvi_S1 (hv'.symm.trans hvi').symm)
    (fun t ↦ by fin_cases t <;> simp [sliceDirs_apply, show i - 1 + 1 = i by omega])
    (fun t ↦ by simp [sliceDirs_apply, show i - 1 + (2 + 1 + t.val) = i + 2 + t.val by omega])
  refine ⟨orientedPathJoin (by omega : (i - 2) + 1 + (k - (i - 1)) = k)
    (prefixBeforeVi hi2 (by omega) f₁) right ?_ ?_ (fun _ ↦ by simp)
    (fun t ↦ by simp [sliceDirs_apply, show i - 1 + t.val = i - 2 + 1 + t.val by omega])⟩
  · have h0 : abv 0 = a := by simp [abv]
    rw [hd_im2, orientedPathDirAdj_false, prefixBeforeVi_apply, orientedPathJoin_zero, h0]
    exact ha_vim1
  · intro t₁ t₂ heq
    have h1 := prefixBeforeVi_range hi2 (by omega) f₁ ⟨t₁, rfl⟩
    have hm : right t₂ ∈ Set.range right := ⟨t₂, rfl⟩
    rw [range_orientedPathJoin, hQvir, ← heq] at hm
    rcases hm with ⟨t, ht⟩ | ⟨t, ht⟩ | hvi
    · rcases ht ▸ habv_mem t with ha | hb | hv'
      · exact disj_in_out hD h1.1 ha_S2 ha
      · exact disj_in_out hD h1.1 hb_S2.1 hb
      · exact ne_of_mem_in hD h1.1 hv'
    · exact disj_in_out hD h1.1 (Q t).2.1.1 ht.symm
    · exact h1.2 (Set.mem_singleton_iff.mp hvi)

/-! ### Section 5: Main Theorem for Case 2 with $N^+(y_i) \cap T_2 = \emptyset$ -/

private lemma exists_good_erase_i_eq_one {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool) {v : V} (hv : D.inDegree v = 1)
    (htail : sliceDirs dirs 2 k (by omega) ≠ directedDirs true (k - 2)) :
    ∃ a ∈ D.outNeighborSet v,
      ∃ g : (orientedPath (k - 2) (sliceDirs dirs 2 k (by omega))).Copy
        (D.induce (insert v (D.outNeighborSet v \ {a}))), (g 0).1 ≠ v := by
  classical
  let S₂ := D.outNeighborSet v
  have hS2_card : S₂.ncard = k - 1 := by
    rw [← outDegree_eq_ncard]; have := hD.outDegree_add_inDegree v; omega
  obtain ⟨a, ha_S2, hnot_cyc⟩ :
      ∃ a ∈ S₂, ¬ Nonempty ((D.induce (S₂ \ {a})).Iso cycTournamentFinThree) := by
    by_cases hk4 : k = 4
    · obtain ⟨a, ha_S2⟩ :=
        Set.nonempty_of_ncard_ne_zero (by rw [hS2_card, hk4]; omega : S₂.ncard ≠ 0)
      refine ⟨a, ha_S2, fun ⟨φ⟩ ↦ ?_⟩
      have hc := Fintype.card_congr φ.toEquiv
      rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem ha_S2, hS2_card, hk4,
        Fintype.card_fin] at hc; omega
    · have hS2_ge4 : 4 ≤ S₂.ncard := by omega
      let T₂ := D.induce S₂
      obtain ⟨x, hx_not⟩ : ∃ x : S₂, ¬ (T₂.induce ({x}ᶜ : Set S₂)).IsGrunbaumException := by
        by_contra hall; push Not at hall
        have hle2 := lemma_one T₂ (hD.induce S₂)
        have huniv : {x : S₂ | ∃ _ : Fintype ↑({x}ᶜ : Set S₂),
            (T₂.induce ({x}ᶜ : Set S₂)).IsGrunbaumException} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun x ↦ ⟨inferInstance, hall x⟩
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, card_coe_eq_ncard S₂] at hle2; omega
      refine ⟨x.1, x.2, fun ⟨φ⟩ ↦ hx_not ((Digraph.Iso.isGrunbaumException_iff (φ.symm.trans
        { toEquiv :=
            { toFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩
              invFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          map_rel_iff' := fun {_ _} ↦ by simp only [T₂, induce_adj]; rfl })).mp
        isGrunbaumException_cycTournamentFinThree)⟩
  have hA_card : (S₂ \ {a}).ncard = k - 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha_S2, hS2_card]; omega
  rcases exists_copy_insert_source_avoiding ih hD v (S₂ \ {a})
      (fun hy ↦ ne_of_mem_out hD hy.1 rfl) (fun y hy ↦ hy.1) (by omega) (k - 2)
      hA_card (by omega) (sliceDirs dirs 2 k (by omega)) with ⟨g, hg0⟩ | ht | ⟨_, _, hcyc⟩
  · exact ⟨a, ha_S2, g, hg0⟩
  · exact (htail ht).elim
  · exact (hnot_cyc hcyc).elim

/-- **Case 2, `b₁ = 1`, `N⁺(yᵢ) ∩ T₂ = ∅`** (`Thesis.tex` L251): if `T₁` contains a copy `f₁` of
`x₁...xᵢ`, `firstBlockLen dirs (i - 1) = 1`, and **every** copy `g` of `x₁...xᵢ` in `T₁`
satisfies `N⁺(g_last) ∩ T₂ = ∅`, then either `D` contains a spanning copy of `orientedPath k dirs`
or we are in one of the path-reversal symmetry cases (`i = 1` with `dirs[2..k) = T...T`, or
`i = 2` with `dirs = ![F, T, F, T, F, F]` or `dirs = [F, T, F, T, ..., T]`). -/
theorem case_two_no_out_or_symmetry {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    (hno_out : ∀ (g : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
        (D.induce (D.inNeighborSet v))),
      ∀ w ∈ D.outNeighborSet v, D.Adj w (g (Fin.last (i - 1))).1) :
    (orientedPath k dirs).ContainsCopy D ∨
      (i = 1 ∧ sliceDirs dirs 2 k (by omega) = directedDirs true (k - 2)) ∨
      (i = 2 ∧
        ((∃ hk6 : k = 6,
            (hk6 ▸ dirs : Fin 6 → Bool) = ![false, true, false, true, false, false]) ∨
          (5 ≤ k ∧ dirs ⟨0, by omega⟩ = false ∧ dirs ⟨1, by omega⟩ = true ∧
            dirs ⟨2, by omega⟩ = false ∧
            sliceDirs dirs 3 k (by omega) = directedDirs true (k - 3)))) := by
  classical
  have : Nonempty V := ⟨v⟩; have := hmin ▸ hD.minInDegree_le_maxOutDegree
  have := hmin ▸ hcard ▸ hD.minInDegree_add_maxOutDegree
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  have h2i : 2 * i ≤ k := by omega
  have hd_im1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_i : dirs ⟨i, by omega⟩ = false := by
    simpa [hb1, Nat.sub_add_cancel hi1] using (firstBlockLen_spec dirs (i - 1)).2 (by omega)
  by_cases hi_eq1 : i = 1
  · subst hi_eq1
    by_cases htail : sliceDirs dirs 2 k (by omega) = directedDirs true (k - 2)
    · exact .inr (.inl ⟨rfl, htail⟩)
    · obtain ⟨a, ha_S2, g, hg0⟩ := exists_good_erase_i_eq_one ih hD hcard hn5 hk dirs hv htail
      exact .inl (glue_no_out_with_avoiding_suffix hD le_rfl (by omega) dirs hd_im1 hd_i
        f₁ (hno_out f₁) ha_S2 (fun h ↦ by omega) g hg0)
  · have hi2 : 2 ≤ i := by omega
    let S₁ := D.inNeighborSet v; let S₂ := D.outNeighborSet v
    have hS1_card : S₁.ncard = i := by rw [← inDegree_eq_ncard, hv]
    have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
    obtain ⟨hd_im2, hpref_struct⟩ := prefix_structure_of_two_le ih hD hk dirs hmax
      hmin hi2 (by omega) hi_le hv f₁ hno_out
    let vim1 : V := (f₁ ⟨i - 2, by omega⟩).1
    have hvim1_S1 : vim1 ∈ S₁ := (f₁ ⟨i - 2, by omega⟩).2
    let W : Set V := S₂ ∩ D.inNeighborSet vim1
    have hW_ne : W.Nonempty := by
      by_contra hWe; rw [Set.not_nonempty_iff_eq_empty] at hWe
      have hsub : D.inNeighborSet vim1 ⊆ S₁ \ {vim1} := fun x hx ↦ by
        have hxv : x ≠ v := fun h ↦ hD.isOriented.not_adj_symm hvim1_S1 (h ▸ hx)
        have h1 : x ∈ S₁ := (hD.adj_or_adj hxv).resolve_right fun h2 ↦ by
          have hm : x ∈ W := ⟨h2, hx⟩; rw [hWe] at hm; exact hm
        exact ⟨h1, hD.isLoopless.ne_of_adj hx⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_sdiff_singleton_of_mem hvim1_S1, hS1_card, ← inDegree_eq_ncard] at hle
      have := hmin ▸ D.minInDegree_le vim1; omega
    let dTail := sliceDirs dirs (i + 1) k le_rfl
    by_cases hA : ∃ a ∈ W, ∃ b ∈ S₂ \ {a}, D.Adj a b
    · obtain ⟨a, haW, b, hb_S2, hab⟩ := hA
      have hA_card : (S₂ \ {a}).ncard = k - (i + 1) := by
        rw [Set.ncard_sdiff_singleton_of_mem haW.1, hS2_card]; omega
      rcases exists_copy_insert_source_avoiding ih hD v (S₂ \ {a})
          (fun hy ↦ ne_of_mem_out hD hy.1 rfl) (fun y hy ↦ hy.1) (by omega) (k - (i + 1))
          hA_card (by omega) dTail with ⟨g, hg0⟩ | hdir_true | ⟨hm3, hd3, ⟨φ⟩⟩
      · exact .inl (glue_no_out_with_avoiding_suffix hD hi1 (by omega) dirs hd_im1 hd_i
          f₁ (hno_out f₁) haW.1 (fun _ ↦ ⟨haW.2, hd_im2⟩) g hg0)
      · by_cases hS2_eq2 : S₂.ncard = 2
        · obtain ⟨rfl, rfl⟩ : i = 2 ∧ k = 4 := ⟨by omega, by omega⟩
          exact .inl (containsCopy_of_antiDirected_four hD (by omega) hnot
            hd_im2 hd_im1 hd_i hdir_true)
        · exact .inl (glue_no_out_directed_tail_ge_three hD hi2 (by omega) dirs
            hd_im2 hd_im1 hd_i hdir_true f₁ (hno_out f₁) haW.1 hb_S2 haW.2 hab hS2_card)
      · exact .inl (glue_no_out_cyc_tthree_case hD hi2 hm3 dirs hd_im2 hd_im1 hd_i hd3
          f₁ (hno_out f₁) haW.1 hb_S2 haW.2 hab φ)
    · push Not at hA; obtain ⟨a, haW⟩ := hW_ne
      have ha_snk : ∀ b ∈ S₂ \ {a}, D.Adj b a := fun b hb ↦
        (hD.adj_or_adj hb.2).resolve_right (hA a haW b hb)
      have hW_eq : W = {a} := Set.eq_singleton_iff_unique_mem.mpr ⟨haW, fun x hx ↦
        by_contra fun hxa ↦ hD.isOriented.not_adj_symm (ha_snk x ⟨hx.1, hxa⟩)
          ((hD.adj_or_adj (Ne.symm hxa)).resolve_right (hA x hx a ⟨haW.1, Ne.symm hxa⟩))⟩
      have hS1_to_vim1 : ∀ y ∈ S₁ \ {vim1}, D.Adj y vim1 := by
        have hsub : D.inNeighborSet vim1 ⊆ insert a (S₁ \ {vim1}) := fun x hx ↦ by
          have hxv : x ≠ v := fun h ↦ hD.isOriented.not_adj_symm hvim1_S1 (h ▸ hx)
          rcases hD.adj_or_adj hxv with h1 | h2
          · exact Set.mem_insert_of_mem a ⟨h1, hD.isLoopless.ne_of_adj hx⟩
          · have hxW : x ∈ W := ⟨h2, hx⟩
            rw [hW_eq, Set.mem_singleton_iff] at hxW
            exact Set.mem_insert_iff.mpr (.inl hxW)
        have hins : (insert a (S₁ \ {vim1})).ncard = i := by
          rw [Set.ncard_insert_of_notMem
                (fun h ↦ disj_in_out hD ((Set.mem_sdiff _).mp h).1 haW.1 rfl) (Set.toFinite _),
              Set.ncard_sdiff_singleton_of_mem hvim1_S1, hS1_card]; omega
        have := (inDegree_eq_ncard D vim1).symm ▸ hmin ▸ D.minInDegree_le vim1
        intro y hy; change y ∈ D.inNeighborSet vim1
        rw [Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)]
        exact Set.mem_insert_of_mem a hy
      have hi_eq2 : i = 2 := by
        rcases hpref_struct with hdir | ⟨rfl, ⟨φ⟩⟩
        · by_contra hi_ne2; have hi3 : 3 ≤ i := by omega
          have hne_12 : (f₁ ⟨i - 3, by omega⟩).1 ≠ vim1 := fun h ↦ by
            have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h)); simp at hv'; omega
          have h2 : D.Adj vim1 (f₁ ⟨i - 3, by omega⟩).1 := by
            have hstep := orientedPath_step f₁ ⟨i - 3, by omega⟩
            have hd' : sliceDirs dirs 0 (i - 1) hi_le ⟨i - 3, by omega⟩ = false := by
              rw [hdir, directedDirs_apply]
            simp only [hd', Fin.castSucc_mk, Fin.succ_mk, orientedPathDirAdj_false,
              induce_adj] at hstep
            have hidx : (⟨i - 3 + 1, by omega⟩ : Fin ((i - 1) + 1)) =
                ⟨i - 2, by omega⟩ := Fin.ext (by simp; omega)
            rwa [hidx] at hstep
          exact hD.isOriented.not_adj_symm h2 (hS1_to_vim1 _ ⟨(f₁ ⟨i - 3, by omega⟩).2, hne_12⟩)
        · exfalso
          have hne_34 : f₁ ⟨2, by omega⟩ ≠ f₁ (Fin.last 3) := fun h ↦ by
            have hv' := congrArg Fin.val (f₁.injective h); simp at hv'
          let u : ↑({f₁ (Fin.last 3)}ᶜ : Set S₁) := ⟨f₁ ⟨2, by omega⟩, hne_34⟩
          have huw : D.Adj vim1 (φ.symm (φ u + 1)).1.1 := by
            simpa [induce_adj, φ.symm_apply_apply u, u, vim1] using
              φ.symm.map_rel_iff.mpr (cyc_adj_succ (φ u))
          exact hD.isOriented.not_adj_symm huw (hS1_to_vim1 _ ⟨(φ.symm (φ u + 1)).1.2,
            fun h ↦ hD.isLoopless.not_adj_self vim1 (h ▸ huw)⟩)
      subst hi_eq2
      have hA_card : (S₂ \ {a}).ncard = k - 3 := by
        rw [Set.ncard_sdiff_singleton_of_mem haW.1, hS2_card]; omega
      rcases exists_copy_insert_source_avoiding ih hD v (S₂ \ {a})
          (fun hy ↦ ne_of_mem_out hD hy.1 rfl) (fun y hy ↦ hy.1) (by omega) (k - 3)
          hA_card (by omega) dTail with ⟨g, hg0⟩ | hdir_true | ⟨hm3, hd3, _⟩
      · exact .inl (glue_no_out_with_avoiding_suffix hD (by omega : 1 ≤ 2) (by omega) dirs
          hd_im1 hd_i f₁ (hno_out f₁) haW.1 (fun _ ↦ ⟨haW.2, hd_im2⟩) g hg0)
      · by_cases hk4 : k = 4
        · subst hk4; exact .inl (containsCopy_of_antiDirected_four hD (by omega) hnot
            hd_im2 hd_im1 hd_i hdir_true)
        · exact .inr (.inr ⟨rfl, .inr ⟨by omega, hd_im2, hd_im1, hd_i,
            by simpa [dTail] using hdir_true⟩⟩)
      · have hk6 : k = 6 := by omega
        subst hk6
        refine .inr (.inr ⟨rfl, .inl ⟨rfl, funext fun t ↦ ?_⟩⟩)
        fin_cases t
        · exact hd_im2
        · exact hd_im1
        · exact hd_i
        · simpa [dTail, sliceDirs_apply] using congrFun hd3 0
        · simpa [dTail, sliceDirs_apply] using congrFun hd3 1
        · simpa [dTail, sliceDirs_apply] using congrFun hd3 2

end Papers.arxiv_2011_14394
