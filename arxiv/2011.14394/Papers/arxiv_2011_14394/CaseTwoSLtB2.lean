module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.CaseTwoA

/-!
# Case 2 (Part C): $T_1 \supseteq x_1 \dots x_i$ with $b_1 = 1, s \le b_2 - 1$ (`Thesis.tex` L250)

Formalizes the subcase $b_1 = 1$, $2 \le s \le b_2 - 1$ of Case 2 in the proof of Theorem 4
(`Thesis.tex` L250), from Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's
Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_two_s_lt_b2_of_s_ge_two`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 2, `L250`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 0: Internal Set, Degree, Hamiltonian-Path, and Slice-Gluing Helpers -/

section Helpers

private lemma cast_dir_apply {m n : ℕ} (h : m = n) (d : Fin m → Bool) (j : Fin n) :
    (h ▸ d) j = d (j.cast h.symm) := by subst h; rfl

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inDegree_le_outDegree_of_min {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {v : V} (hv : D.inDegree v = D.minInDegree) (x : V) :
    D.inDegree x ≤ D.outDegree v := by
  have : Nonempty V := ⟨v⟩
  have h1 : D.inDegree x ≤ D.maxInDegree := D.inDegree_le_maxInDegree x
  have h2 : D.minInDegree + D.maxOutDegree = Fintype.card V - 1 := hD.minInDegree_add_maxOutDegree
  have h3 : D.outDegree v + D.inDegree v = Fintype.card V - 1 := hD.outDegree_add_inDegree v
  omega

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_in_and_out {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x y : V} (hx : x ∈ D.inNeighborSet v) (hy : y ∈ D.outNeighborSet v) (h : x = y) :
    False :=
  hD.isOriented.not_adj_symm hy (h ▸ hx)

private lemma not_mem_out_of_in {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (hy : x ∈ D.outNeighborSet v) : False :=
  hD.isOriented.not_adj_symm hy hx

private lemma not_isGrunbaumException_of_card_even {V : Type*} [Fintype V] {D : Digraph V}
    (heven : Fintype.card V % 2 = 0) : ¬ D.IsGrunbaumException := fun hex ↦ by
  rcases hex.card_eq with h | h | h <;> omega

private lemma exists_hamiltonian_directedPath_true {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} (hm : m + 1 = S.ncard) :
    ∃ f : (orientedPath m (directedDirs true m)).Copy D, Set.range f = S := by
  let _ : Fintype S := Fintype.ofFinite S
  classical
  have hS_card : Fintype.card S = m + 1 := by rw [card_coe_eq_ncard, ← hm]
  obtain ⟨l, hl_nodup, hl_mem, hl_len, hl_chain⟩ := (hD.induce S).exists_hamiltonian_chain
  rw [List.isChain_iff_getElem] at hl_chain
  let g : Fin (m + 1) → S := fun t ↦ l[t.val]'(by omega)
  have hginj : Function.Injective g := fun t₁ t₂ h ↦ Fin.ext (by
    exact (hl_nodup.getElem_inj_iff (i := t₁.val) (hi := by omega)
      (j := t₂.val) (hj := by omega)).mp h)
  let f₀ : (orientedPath m (directedDirs true m)).Copy (D.induce S) :=
    ofOrientedPathDirAdj g hginj fun t ↦ by
      rw [directedDirs_apply, orientedPathDirAdj_true]
      exact hl_chain t.val (by omega)
  let f : (orientedPath m (directedDirs true m)).Copy D := (Copy.induce D S).comp f₀
  refine ⟨f, ?_⟩
  ext x
  simp only [Set.mem_range, f, f₀, Copy.comp_apply, Copy.induce_apply, ofOrientedPathDirAdj_apply]
  constructor
  · rintro ⟨t, rfl⟩; exact (g t).2
  · intro hx
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (hl_mem ⟨x, hx⟩)
    exact ⟨⟨idx, by omega⟩, congrArg Subtype.val hget⟩

private lemma exists_hamiltonian_directedPath_false {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} {m : ℕ} (hm : m + 1 = S.ncard) :
    ∃ f : (orientedPath m (directedDirs false m)).Copy D, Set.range f = S := by
  obtain ⟨f, hfr⟩ := exists_hamiltonian_directedPath_true hD hm
  refine ⟨orientedPathCast rfl (fun _ ↦ by simp) (orientedPathReverse f), ?_⟩
  rw [range_orientedPathCast, range_orientedPathReverse, hfr]

private lemma exists_subset_erase_not_isGrunbaumException {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {R : Set V} {t : ℕ} (ht1 : 1 ≤ t) (htR : t < R.ncard) :
    ∃ W ⊆ R, W.ncard = t ∧
      ∀ [Fintype ↑(R \ W)], ¬ (D.induce (R \ W)).IsGrunbaumException := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set m := R.ncard - t
  have hm1 : 1 ≤ m := by omega
  by_cases hm357 : m = 3 ∨ m = 5 ∨ m = 7
  · obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := Set.exists_subset_card_eq (by omega : t - 1 ≤ R.ncard)
    let R' : Set V := R \ W₀
    let _ : Fintype ↑R' := Subtype.fintype _
    have hR'_card : R'.ncard = m + 1 := by
      rw [Set.ncard_sdiff hW₀_sub (Set.toFinite W₀), hW₀_card]; omega
    have hR'_ge4 : 4 ≤ R'.ncard := by rcases hm357 with h | h | h <;> omega
    have hlem := lemma_one (D.induce R') (hD.induce R')
    let bad : Set R' := {x : R' | ∃ _ : Fintype ↑({x}ᶜ : Set R'),
      ((D.induce R').induce ({x}ᶜ : Set R')).IsGrunbaumException}
    change bad.ncard ≤ 2 at hlem
    have hlt : bad.ncard < (Set.univ : Set R').ncard := by
      rw [Set.ncard_univ, Nat.card_coe_set_eq]; omega
    obtain ⟨w, -, hw_not_bad⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    have hw_not_W0 : w.1 ∉ W₀ := w.2.2
    let W : Set V := insert w.1 W₀
    have hW_sub : W ⊆ R := Set.insert_subset w.2.1 hW₀_sub
    have hW_card : W.ncard = t := by
      rw [Set.ncard_insert_of_notMem hw_not_W0 (Set.toFinite W₀), hW₀_card]; omega
    refine ⟨W, hW_sub, hW_card, fun {_} hex ↦ ?_⟩
    let _ : Fintype ↑({w}ᶜ : Set R') := Subtype.fintype _
    let φ : ((D.induce R').induce ({w}ᶜ : Set R')).Iso (D.induce (R \ W)) :=
      { toEquiv :=
          { toFun := fun y ↦ ⟨y.1.1, y.1.2.1, fun hyW ↦ by
              rcases Set.mem_insert_iff.mp hyW with hyw | hyW₀
              · exact y.2 (Subtype.ext hyw)
              · exact y.1.2.2 hyW₀⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1, fun hyW₀ ↦ y.2.2 (Set.mem_insert_of_mem _ hyW₀)⟩,
              fun hyw ↦ y.2.2 (Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val hyw)))⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl }
    exact hw_not_bad ⟨inferInstance, φ.isGrunbaumException_iff.mpr hex⟩
  · obtain ⟨W, hW_sub, hW_card⟩ := Set.exists_subset_card_eq (by omega : t ≤ R.ncard)
    refine ⟨W, hW_sub, hW_card, fun {_} hex ↦ ?_⟩
    have hcard_rw : Fintype.card ↑(R \ W) = m := by
      rw [card_coe_eq_ncard, Set.ncard_sdiff hW_sub (Set.toFinite W), hW_card]
    rcases hex.card_eq with h | h | h <;> exact hm357 (by omega)

section SliceOps
variable {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}

private def sliceJoin {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    (f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂)) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathJoin (by omega) f₁ f₂
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hbridge)
    (fun i j h ↦ Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, h.symm⟩)
    (fun i ↦ by simp [sliceDirs_apply])
    (fun i ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)

private lemma sliceJoin_zero {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    {f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D}
    {hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0)}
    {hd : Disjoint (Set.range f₁) (Set.range f₂)} :
    sliceJoin ham hmb hbk f₁ f₂ hb hd 0 = f₁ 0 := by simp [sliceJoin]

private lemma sliceJoin_last {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    {f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D}
    {hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0)}
    {hd : Disjoint (Set.range f₁) (Set.range f₂)} :
    sliceJoin ham hmb hbk f₁ f₂ hb hd (Fin.last (b - a)) = f₂ (Fin.last (b - (m + 1))) := by
  simp [sliceJoin]

private lemma range_sliceJoin {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    {f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D}
    {hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0)}
    {hd : Disjoint (Set.range f₁) (Set.range f₂)} :
    Set.range (sliceJoin ham hmb hbk f₁ f₂ hb hd) = Set.range f₁ ∪ Set.range f₂ := by
  simp [sliceJoin, range_orientedPathJoin]

private def sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    (f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (w : V) (hw : w ∉ Set.range f)
    (hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w) :
    (orientedPath ((m + 1) - a) (sliceDirs dirs a (m + 1) hmk)).Copy D :=
  orientedPathJoin (by omega) f (orientedPathSingleton D w)
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hadj)
    (fun i j h ↦ hw ⟨i, h.trans (orientedPathSingleton_apply D w j)⟩)
    (fun i ↦ by simp [sliceDirs_apply]) (fun i ↦ i.elim0)

private lemma sliceSnoc_zero {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    sliceSnoc ham hmk f w hw hadj 0 = f 0 := by simp [sliceSnoc]

private lemma sliceSnoc_last {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    sliceSnoc ham hmk f w hw hadj (Fin.last ((m + 1) - a)) = w := by simp [sliceSnoc]

private lemma range_sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    Set.range (sliceSnoc ham hmk f w hw hadj) = insert w (Set.range f) := by
  simp [sliceSnoc, range_orientedPathJoin, range_orientedPathSingleton, Set.union_singleton]

private def sliceCons {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    (w : V) (f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D)
    (hw : w ∉ Set.range f)
    (hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathJoin (by omega) (orientedPathSingleton D w) f
    (by simpa [sliceDirs_apply] using hadj)
    (fun i j h ↦ hw ⟨j, h.symm.trans (orientedPathSingleton_apply D w i)⟩) (fun i ↦ i.elim0)
    (fun i ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)

private lemma sliceCons_zero {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    sliceCons hab hbk w f hw hadj 0 = w := by simp [sliceCons]

private lemma sliceCons_last {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    sliceCons hab hbk w f hw hadj (Fin.last (b - a)) = f (Fin.last (b - (a + 1))) := by
  simp [sliceCons]

private lemma range_sliceCons {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    Set.range (sliceCons hab hbk w f hw hadj) = insert w (Set.range f) := by
  simp [sliceCons, range_orientedPathJoin, range_orientedPathSingleton]

private lemma containsCopy_of_sliceZero
    (f : (orientedPath (k - 0) (sliceDirs dirs 0 k le_rfl)).Copy D) :
    (orientedPath k dirs).ContainsCopy D :=
  ⟨orientedPathCast (Nat.sub_zero k) (fun i ↦ by simp [sliceDirs_apply]) f⟩

private def sliceCast {a b m : ℕ} (hm : m = b - a) (hbk : b ≤ k) (d₀ : Fin m → Bool)
    (hd : ∀ t : Fin m, d₀ t = dirs ⟨a + t.val, by omega⟩)
    (f : (orientedPath m d₀).Copy D) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathCast hm (fun t ↦ by rw [sliceDirs_apply]; exact hd t) f

private lemma sliceCast_zero {a b m : ℕ} (hm : m = b - a) (hbk : b ≤ k) {d₀ : Fin m → Bool}
    (hd : ∀ t : Fin m, d₀ t = dirs ⟨a + t.val, by omega⟩) (f : (orientedPath m d₀).Copy D) :
    sliceCast hm hbk d₀ hd f 0 = f 0 := orientedPathCast_zero _ _ _

private lemma sliceCast_last {a b m : ℕ} (hm : m = b - a) (hbk : b ≤ k) {d₀ : Fin m → Bool}
    (hd : ∀ t : Fin m, d₀ t = dirs ⟨a + t.val, by omega⟩) (f : (orientedPath m d₀).Copy D) :
    sliceCast hm hbk d₀ hd f (Fin.last (b - a)) = f (Fin.last m) := by
  subst hm; exact orientedPathCast_last _ _ _

private lemma range_sliceCast {a b m : ℕ} (hm : m = b - a) (hbk : b ≤ k) {d₀ : Fin m → Bool}
    (hd : ∀ t : Fin m, d₀ t = dirs ⟨a + t.val, by omega⟩) (f : (orientedPath m d₀).Copy D) :
    Set.range (sliceCast hm hbk d₀ hd f) = Set.range f := range_orientedPathCast _ _ _

end SliceOps

private def orientedPathSnoc {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin (k + 1) → Bool}
    (f : (orientedPath k (fun i : Fin k ↦ dirs i.castSucc)).Copy D) (w : V) (hw : w ∉ Set.range f)
    (hbridge : D.orientedPathDirAdj (dirs (Fin.last k)) (f (Fin.last k)) w) :
    (orientedPath (k + 1) dirs).Copy D :=
  orientedPathJoin (by omega : k + 1 + 0 = k + 1) f (orientedPathSingleton D w)
    (by rw [orientedPathSingleton_apply]; exact hbridge)
    (fun i j h ↦ hw ⟨i, h.trans (orientedPathSingleton_apply D w j)⟩)
    (fun _ ↦ rfl) (fun i ↦ i.elim0)

private lemma orientedPathSnoc_zero {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin (k + 1) → Bool}
    {f : (orientedPath k (fun i : Fin k ↦ dirs i.castSucc)).Copy D} {w : V}
    {hw : w ∉ Set.range f}
    {hbridge : D.orientedPathDirAdj (dirs (Fin.last k)) (f (Fin.last k)) w} :
    orientedPathSnoc f w hw hbridge 0 = f 0 := orientedPathJoin_zero _ _ _ _ _ _ _

private lemma orientedPathSnoc_last {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin (k + 1) → Bool}
    {f : (orientedPath k (fun i : Fin k ↦ dirs i.castSucc)).Copy D} {w : V}
    {hw : w ∉ Set.range f}
    {hbridge : D.orientedPathDirAdj (dirs (Fin.last k)) (f (Fin.last k)) w} :
    orientedPathSnoc f w hw hbridge (Fin.last (k + 1)) = w :=
  (orientedPathJoin_last _ _ _ _ _ _ _).trans (orientedPathSingleton_apply D w 0)

private lemma range_orientedPathSnoc {V : Type*} {D : Digraph V} {k : ℕ}
    {dirs : Fin (k + 1) → Bool}
    {f : (orientedPath k (fun i : Fin k ↦ dirs i.castSucc)).Copy D} {w : V}
    {hw : w ∉ Set.range f}
    {hbridge : D.orientedPathDirAdj (dirs (Fin.last k)) (f (Fin.last k)) w} :
    Set.range (orientedPathSnoc f w hw hbridge) = insert w (Set.range f) := by
  simp [orientedPathSnoc, range_orientedPathJoin, range_orientedPathSingleton, Set.union_singleton]

private lemma copy_one_of_adj {V : Type*} {D : Digraph V} {d : Fin 1 → Bool} {x y : V}
    (hxy : x ≠ y) (h1 : D.orientedPathDirAdj (d 0) x y) :
    ∃ f : (orientedPath 1 d).Copy D, f 0 = x := by
  let f : Fin 2 → V := ![x, y]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hval : i.val = j.val := by
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij
      · rfl
      · exact (hxy hij).elim
      · exact (hxy hij.symm).elim
      · rfl
    exact Fin.ext hval
  refine ⟨ofOrientedPathDirAdj f hfinj fun t ↦ ?_, ofOrientedPathDirAdj_apply f hfinj _ 0⟩
  fin_cases t; exact h1

private lemma copy_two_of_adj {V : Type*} {D : Digraph V} {d : Fin 2 → Bool} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : D.orientedPathDirAdj (d 0) x y) (h2 : D.orientedPathDirAdj (d 1) y z) :
    ∃ f : (orientedPath 2 d).Copy D, f 0 = x := by
  let f : Fin 3 → V := ![x, y, z]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hval : i.val = j.val := by
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij
      · rfl
      · exact (hxy hij).elim
      · exact (hxz hij).elim
      · exact (hxy hij.symm).elim
      · rfl
      · exact (hyz hij).elim
      · exact (hxz hij.symm).elim
      · exact (hyz hij.symm).elim
      · rfl
    exact Fin.ext hval
  refine ⟨ofOrientedPathDirAdj f hfinj fun t ↦ ?_, ofOrientedPathDirAdj_apply f hfinj _ 0⟩
  fin_cases t
  · exact h1
  · exact h2

private lemma exists_pair_adj_of_ncard_eq_two {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} (hS : S.ncard = 2) :
    ∃ x y : V, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ D.Adj x y ∧ S = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hS
  rcases hD.adj_or_adj hab with h | h
  · exact ⟨a, b, by simp, by simp, hab, h, rfl⟩
  · exact ⟨b, a, by simp, by simp, hab.symm, h, Set.pair_comm a b⟩

private lemma exists_copy_insert_source_avoiding_of_zero_false {V : Type u} [Finite V]
    {D : Digraph V} {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament)
    {w : V} {S : Set V} (hw : w ∉ S) (hsrc : ∀ y ∈ S, D.Adj w y)
    (hS2 : 2 ≤ S.ncard) (hle : S.ncard + 1 ≤ n)
    {m : ℕ} (hm : m = S.ncard) {d : Fin m → Bool} (hd0 : d ⟨0, by omega⟩ = false) :
    ∃ g : (orientedPath m d).Copy (D.induce (insert w S)), (g 0).1 ≠ w := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  subst hm
  have hw_mem : w ∈ insert w S := Set.mem_insert w S
  by_cases hdirF : d = directedDirs false S.ncard
  · obtain ⟨Q, hQr⟩ :=
      exists_hamiltonian_directedPath_false hD (S := S) (m := S.ncard - 1) (by omega)
    have hm_eq : (S.ncard - 1) + 1 = S.ncard := by omega
    let d' : Fin ((S.ncard - 1) + 1) → Bool := fun t ↦ d (t.cast hm_eq)
    have hd'_false : ∀ t : Fin ((S.ncard - 1) + 1), d' t = false := fun t ↦ by simp [d', hdirF]
    let Q' : (orientedPath (S.ncard - 1) (fun t : Fin (S.ncard - 1) ↦ d' t.castSucc)).Copy D :=
      orientedPathCast rfl (fun t ↦ by rw [directedDirs_apply, hd'_false]) Q
    have hw_not_Q' : w ∉ Set.range Q' := by rw [range_orientedPathCast]; exact fun h ↦ hw (hQr ▸ h)
    have hlast_Q : Q (Fin.last (S.ncard - 1)) ∈ S :=
      hQr.subset ⟨Fin.last (S.ncard - 1), rfl⟩
    let Qw := orientedPathSnoc (dirs := d') Q' w hw_not_Q'
      (by rw [hd'_false _, orientedPathDirAdj_false, orientedPathCast_last]
          exact hsrc _ hlast_Q)
    let QwC : (orientedPath S.ncard d).Copy D := orientedPathCast hm_eq (fun _ ↦ rfl) Qw
    have hQwC_range : Set.range QwC ⊆ insert w S := by
      rw [range_orientedPathCast, range_orientedPathSnoc, range_orientedPathCast, hQr]
    let g : (orientedPath S.ncard d).Copy (D.induce (insert w S)) :=
      ofOrientedPathDirAdj (fun t ↦ ⟨QwC t, hQwC_range ⟨t, rfl⟩⟩)
        (fun t₁ t₂ h ↦ QwC.injective (congrArg Subtype.val h))
        (fun t ↦ by
          have hstep := orientedPath_step QwC t
          cases hdt : d t
          · rw [hdt, orientedPathDirAdj_false] at hstep
            rw [orientedPathDirAdj_false, induce_adj]; exact hstep
          · rw [hdt, orientedPathDirAdj_true] at hstep
            rw [orientedPathDirAdj_true, induce_adj]; exact hstep)
    refine ⟨g, fun h0 ↦ hw ?_⟩
    have hq0 : Q 0 = w := by
      have h' : QwC 0 = w :=
        (congrArg Subtype.val (ofOrientedPathDirAdj_apply _ _ _ 0)).symm.trans h0
      rwa [orientedPathCast_zero, orientedPathSnoc_zero, orientedPathCast_zero] at h'
    have hq0_mem : Q 0 ∈ S := hQr.subset ⟨0, rfl⟩
    exact hq0 ▸ hq0_mem
  · have hndir : ¬ IsDirectedDirs S.ncard d := by
      rw [isDirectedDirs_iff_eq_directedDirs]
      rintro (ht | hf)
      · have h0 := congrFun ht ⟨0, by omega⟩
        simp only [directedDirs_apply] at h0
        exact Bool.false_ne_true (hd0.symm.trans h0)
      · exact hdirF hf
    by_cases hm2 : S.ncard = 2
    · obtain ⟨y₁, y₂, hy1, hy2, hy12, hadj12, -⟩ := exists_pair_adj_of_ncard_eq_two hD hm2
      have hwy1 : w ≠ y₁ := fun h ↦ hw (h ▸ hy1)
      have hwy2 : w ≠ y₂ := fun h ↦ hw (h ▸ hy2)
      let d₂ : Fin 2 → Bool := fun t ↦ d (t.cast hm2.symm)
      have hd₂0 : d₂ 0 = false := hd0
      have hd₂1 : d₂ 1 = true := by
        by_contra h1
        have hf1 : d₂ 1 = false := Bool.eq_false_of_not_eq_true h1
        apply hdirF; funext t; rw [directedDirs_apply]
        have ht2 : t.val = 0 ∨ t.val = 1 := by omega
        rcases ht2 with h | h
        · rw [show t = ⟨0, by omega⟩ from Fin.ext h]; exact hd0
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h]; exact hf1
      obtain ⟨f₂, hf₂0⟩ := copy_two_of_adj (D := D.induce (insert w S)) (d := d₂)
        (x := ⟨y₂, Set.mem_insert_of_mem w hy2⟩) (y := ⟨w, hw_mem⟩)
        (z := ⟨y₁, Set.mem_insert_of_mem w hy1⟩)
        (fun h ↦ hwy2 (congrArg Subtype.val h).symm)
        (fun h ↦ hy12.symm (congrArg Subtype.val h))
        (fun h ↦ hwy1 (congrArg Subtype.val h))
        (by rw [hd₂0, orientedPathDirAdj_false, induce_adj]; exact hsrc y₂ hy2)
        (by rw [hd₂1, orientedPathDirAdj_true, induce_adj]; exact hsrc y₁ hy1)
      refine ⟨orientedPathCast hm2.symm (fun _ ↦ rfl) f₂, fun h0 ↦ hwy2 ?_⟩
      rw [orientedPathCast_zero] at h0
      exact ((congrArg Subtype.val hf₂0).symm.trans h0).symm
    · have hm3 : 3 ≤ S.ncard := by omega
      let _ : Fintype ↑(insert w S) := Subtype.fintype _
      have hins_card : Fintype.card ↑(insert w S) = S.ncard + 1 := by
        rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hw (Set.toFinite S)]
      have hin0 : (D.induce (insert w S)).inDegree ⟨w, hw_mem⟩ = 0 := by
        rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxw; rw [induce_adj] at hxw
        rcases Set.mem_insert_iff.mp hx with hxw_eq | hxS
        · exact hD.isLoopless.not_adj_self w (hxw_eq ▸ hxw)
        · exact hD.isOriented.not_adj_symm (hsrc x hxS) hxw
      obtain ⟨g, hg0⟩ := simple_lemma_part_one ih (hD.induce (insert w S)) (by omega)
        (by omega) hin0 hins_card.symm hndir
        (fun ⟨hm3', hd3, _⟩ ↦ by
          have h0 := (cast_dir_apply hm3' d 0).symm.trans (congrFun hd3 0)
          rw [pPlusOneTwo_zero] at h0
          exact Bool.false_ne_true (hd0.symm.trans h0))
      exact ⟨g, fun h ↦ hg0 (Subtype.ext h)⟩

end Helpers

/-! ### Section 1: Case 2, Subcase $b_1 = 1$, $2 \le s < b_2$ (`Thesis.tex` L250, 1st Half) -/

section CaseTwoSLtB2OfSGeTwo

private lemma case_two_s_lt_b2_exists_W {V : Type u} [Finite V] {D : Digraph V} {n k i s b₂ : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk_le : k + 1 ≤ n)
    (dirs : Fin k → Bool) {R : Set V}
    (hR_card : R.ncard = k - i - s) (hs_lt : s < b₂) (hb2_le : i + b₂ ≤ k) :
    ∃ W ⊆ R, W.ncard = b₂ - s ∧
      (i + b₂ < k →
        ∃ Q₁ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D,
          Set.range Q₁ = R \ W) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hfull : i + b₂ = k
  · refine ⟨R, Set.Subset.rfl, by omega, fun hlt ↦ (by omega : False).elim⟩
  · have hlt : i + b₂ < k := by omega
    obtain ⟨W, hW_sub, hW_card, hnot_ex⟩ :=
      exists_subset_erase_not_isGrunbaumException hD (R := R) (t := b₂ - s)
        (by omega) (by omega)
    refine ⟨W, hW_sub, hW_card, fun _ ↦ ?_⟩
    let _ : Fintype ↑(R \ W) := Subtype.fintype _
    have hcard_rw : Fintype.card ↑(R \ W) = k - (i + b₂) := by
      rw [card_coe_eq_ncard, Set.ncard_sdiff hW_sub (Set.toFinite W), hR_card, hW_card]; omega
    obtain ⟨Q₁⟩ := (rosenfeldIH_iff n).mp ih (D.induce (R \ W)) (by omega) (hD.induce _)
      (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl) (by omega)
      (fun h ↦ hnot_ex h.1)
    refine ⟨(Copy.induce D (R \ W)).comp Q₁, ?_⟩
    ext x; simp only [Set.mem_range, Copy.comp_apply, Copy.induce_apply]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ (Q₁ t).2, fun hx ↦ ?_⟩
    have hbij := (Fintype.bijective_iff_injective_and_card Q₁).mpr
      ⟨Q₁.injective, by rw [Fintype.card_fin, hcard_rw]; omega⟩
    obtain ⟨t, ht⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨t, congrArg Subtype.val ht⟩

private lemma case_two_s_lt_b2_attach {V : Type*} {D : Digraph V} {k i b₂ : ℕ}
    {dirs : Fin k → Bool} {v : V} {I W R : Set V}
    (hb2_eq : b₂ = firstBlockLen (flipDirs dirs) i) (hb2_le : i + b₂ ≤ k)
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hRW_sub : R ⊆ D.outNeighborSet v \ I)
    (hQ₁_ex : i + b₂ < k →
      ∃ Q₁ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D,
        Set.range Q₁ = R \ W)
    (pref : (orientedPath ((i + b₂) - 0) (sliceDirs dirs 0 (i + b₂) hb2_le)).Copy D)
    (hpref_last : pref (Fin.last ((i + b₂) - 0)) ∈ insert v I)
    (hpref_disj : Disjoint (Set.range pref) (R \ W)) :
    (orientedPath k dirs).ContainsCopy D := by
  by_cases hfull : i + b₂ = k
  · exact ⟨orientedPathCast (by omega : (i + b₂) - 0 = k)
      (fun t ↦ by simp only [sliceDirs_apply, Nat.zero_add]; rfl) pref⟩
  · have hlt : i + b₂ < k := by omega
    have hd_after : dirs ⟨i + b₂, hlt⟩ = true := by
      simpa [flipDirs_apply, hb2_eq] using (firstBlockLen_spec (flipDirs dirs) i).2 (hb2_eq ▸ hlt)
    obtain ⟨Q₁, hQ₁_range⟩ := hQ₁_ex hlt
    refine containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + b₂)
      (by omega : i + b₂ + 1 ≤ k) le_rfl pref Q₁ ?_ (hQ₁_range ▸ hpref_disj))
    rw [hd_after, orientedPathDirAdj_true]
    have hQ₁0_mem : Q₁ 0 ∈ R \ W := hQ₁_range ▸ ⟨0, rfl⟩
    rcases Set.mem_insert_iff.mp hpref_last with h | h
    · rw [h]; exact (hRW_sub hQ₁0_mem.1).1
    · exact hI_dom _ h (Q₁ 0) (hRW_sub hQ₁0_mem.1)

private lemma case_two_s_lt_b2_glue_u {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k i b₂ s : ℕ} {dirs : Fin k → Bool}
    (hb2_eq : b₂ = firstBlockLen (flipDirs dirs) i) (hb2_le : i + b₂ ≤ k)
    (hd_b2 : ∀ t, i ≤ t → t < i + b₂ → ∀ (htk : t < k), dirs ⟨t, htk⟩ = false)
    {v vi us usm1 : V} {I W : Set V}
    (hI_sub : I ⊆ D.outNeighborSet v) (hI_card : I.ncard = s) (hs2 : 2 ≤ s) (hs_lt : s < b₂)
    (hW_sub : W ⊆ D.outNeighborSet v \ I)
    (hQ₁_ex : i + b₂ < k →
      ∃ Q₁ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D,
        Set.range Q₁ = (D.outNeighborSet v \ I) \ W)
    {Q₀ : (orientedPath (b₂ - s - 1) (directedDirs false (b₂ - s - 1))).Copy D}
    (hQ₀_range : Set.range Q₀ = W)
    (Q : (orientedPath ((i + b₂ - s + 1) - (i + 2))
      (sliceDirs dirs (i + 2) (i + b₂ - s + 1) (by omega))).Copy D)
    (hQ_zero : Q 0 = Q₀ 0)
    (hQ_last : Q (Fin.last ((i + b₂ - s + 1) - (i + 2))) = Q₀ (Fin.last (b₂ - s - 1)))
    (hQ_range : Set.range Q = W)
    (hus_I : us ∈ I) (husm1_I : usm1 ∈ I)
    (qInitRevSlice : (orientedPath ((i + b₂) - (i + b₂ - s + 2))
      (sliceDirs dirs (i + b₂ - s + 2) (i + b₂) hb2_le)).Copy D)
    (hqInitRevSlice_zero : qInitRevSlice 0 = usm1)
    (hqInitRevSlice_range : Set.range qInitRevSlice = I \ {us})
    (hvi_S1 : vi ∈ D.inNeighborSet v)
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y vi)
    (u : V) (huI : u ∈ I)
    (pref : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D)
    (hvi_pref : D.Adj vi (pref (Fin.last (i - 0))))
    (hpref_range : Set.range pref ⊆ insert u (insert v (D.inNeighborSet v \ {vi})))
    (hdisj_I_us : u = us → Disjoint (Set.range pref) (I \ {us})) :
    (orientedPath k dirs).ContainsCopy D := by
  have hvi_ne_S2 : ∀ x ∈ D.outNeighborSet v, x ≠ vi :=
    fun x hx h ↦ not_mem_out_of_in hD hvi_S1 (h ▸ hx)
  have hW_sub_S2 : W ⊆ D.outNeighborSet v := hW_sub.trans Set.sdiff_subset
  have hvi_not : vi ∉ Set.range pref := fun h ↦ by
    rcases Set.mem_insert_iff.mp (hpref_range h) with h1 | h2
    · exact hvi_ne_S2 u (hI_sub huI) h1.symm
    · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
      · exact not_mem_in_of_eq hD hvi_S1 h2'
      · exact h2'.2 rfl
  have hdisj_W : Disjoint (Set.range pref) W :=
    Set.disjoint_left.mpr fun x hxP hxW ↦ by
      rcases Set.mem_insert_iff.mp (hpref_range hxP) with h1 | h2
      · exact (hW_sub hxW).2 (h1 ▸ huI)
      · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
        · exact not_mem_out_of_eq hD (hW_sub_S2 hxW) h2'
        · exact not_mem_out_of_in hD h2'.1 (hW_sub_S2 hxW)
  have hdisj_RW : Disjoint (Set.range pref) ((D.outNeighborSet v \ I) \ W) :=
    Set.disjoint_left.mpr fun x hxP hxRW ↦ by
      rcases Set.mem_insert_iff.mp (hpref_range hxP) with h1 | h2
      · exact hxRW.1.2 (h1 ▸ huI)
      · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
        · exact not_mem_out_of_eq hD hxRW.1.1 h2'
        · exact not_mem_out_of_in hD h2'.1 hxRW.1.1
  have hQ_tail_ex : ∃ Q_tail : (orientedPath ((i + b₂) - (i + b₂ - s + 2))
      (sliceDirs dirs (i + b₂ - s + 2) (i + b₂) (by omega))).Copy D,
      D.Adj (Q_tail 0) (Q₀ (Fin.last (b₂ - s - 1))) ∧
      Set.range Q_tail = I \ {u} ∧
      Disjoint (Set.range pref) (I \ {u}) := by
    by_cases hu_eq : u = us
    · subst hu_eq
      refine ⟨qInitRevSlice, ?_, hqInitRevSlice_range, hdisj_I_us rfl⟩
      rw [hqInitRevSlice_zero]
      exact hI_dom usm1 husm1_I _ (hW_sub (hQ₀_range ▸ ⟨Fin.last (b₂ - s - 1), rfl⟩))
    · have hI_er_card : (I \ {u}).ncard = s - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem huI, hI_card]
      obtain ⟨Q₂₀, hQ₂₀_range⟩ :=
        exists_hamiltonian_directedPath_false hD (S := I \ {u}) (m := s - 2) (by omega)
      let Q₂ := sliceCast (dirs := dirs) (a := i + b₂ - s + 2) (b := i + b₂)
        (by omega : s - 2 = (i + b₂) - (i + b₂ - s + 2)) (by omega)
        (directedDirs false (s - 2))
        (fun t ↦ by
          rw [directedDirs_apply]
          exact (hd_b2 ((i + b₂ - s + 2) + t.val) (by omega) (by omega) _).symm)
        Q₂₀
      refine ⟨Q₂, ?_, (range_sliceCast _ _ _ _).trans hQ₂₀_range, ?_⟩
      · rw [sliceCast_zero]
        have hQ₂0_mem : Q₂₀ 0 ∈ I \ {u} := hQ₂₀_range ▸ ⟨0, rfl⟩
        exact hI_dom (Q₂₀ 0) hQ₂0_mem.1 _ (hW_sub (hQ₀_range ▸ ⟨Fin.last (b₂ - s - 1), rfl⟩))
      · exact Set.disjoint_left.mpr fun x hxP hxI ↦ by
          rcases Set.mem_insert_iff.mp (hpref_range hxP) with h1 | h2
          · exact hxI.2 h1
          · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
            · exact not_mem_out_of_eq hD (hI_sub hxI.1) h2'
            · exact not_mem_out_of_in hD h2'.1 (hI_sub hxI.1)
  obtain ⟨Q_tail, hQ_tail_adj, hQ_tail_range, hpref_disj_I⟩ := hQ_tail_ex
  have hQ_disj_tail : Disjoint (Set.range Q) (Set.range Q_tail) := by
    rw [hQ_range, hQ_tail_range]
    exact Set.disjoint_left.mpr fun x hxW hxI ↦ (hW_sub hxW).2 hxI.1
  let Qq := sliceJoin (dirs := dirs) (a := i + 2) (m := i + b₂ - s + 1) (b := i + b₂)
    (by omega) (by omega) (by omega) Q Q_tail
    (by
      rw [hd_b2 (i + b₂ - s + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        hQ_last]
      exact hQ_tail_adj)
    hQ_disj_tail
  have hQq_range : Set.range Qq = W ∪ (I \ {u}) := by
    rw [range_sliceJoin, hQ_range, hQ_tail_range]
  have hvi_not_Qq : vi ∉ Set.range Qq := by
    rw [hQq_range]; rintro (hxW | hxI)
    · exact hvi_ne_S2 vi (hW_sub_S2 hxW) rfl
    · exact hvi_ne_S2 vi (hI_sub hxI.1) rfl
  let viQq := sliceCons (dirs := dirs) (a := i + 1) (b := i + b₂) (by omega) (by omega)
    vi Qq hvi_not_Qq
    (by
      rw [hd_b2 (i + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        sliceJoin_zero, hQ_zero]
      exact hR_dom (Q₀ 0) (hW_sub (hQ₀_range ▸ ⟨0, rfl⟩)))
  have hviQq_range : Set.range viQq = insert vi (W ∪ (I \ {u})) := by
    rw [range_sliceCons, hQq_range]
  have hpref_disj_viQq : Disjoint (Set.range pref) (Set.range viQq) := by
    rw [hviQq_range, Set.disjoint_insert_right]
    exact ⟨hvi_not, Set.disjoint_union_right.mpr ⟨hdisj_W, hpref_disj_I⟩⟩
  let fullPref := sliceJoin (dirs := dirs) (a := 0) (m := i) (b := i + b₂)
    (Nat.zero_le i) (by omega) (by omega) pref viQq
    (by
      rw [hd_b2 i le_rfl (by omega) (by omega), orientedPathDirAdj_false, sliceCons_zero]
      exact hvi_pref)
    hpref_disj_viQq
  refine case_two_s_lt_b2_attach hb2_eq hb2_le hI_dom Set.Subset.rfl hQ₁_ex fullPref ?_ ?_
  · rw [sliceJoin_last, sliceCons_last, sliceJoin_last]
    have hm : Q_tail (Fin.last ((i + b₂) - (i + b₂ - s + 2))) ∈ I \ {u} :=
      hQ_tail_range ▸ ⟨_, rfl⟩
    exact Set.mem_insert_of_mem v hm.1
  · rw [range_sliceJoin, hviQq_range]
    refine Set.disjoint_union_left.mpr ⟨hdisj_RW, Set.disjoint_insert_left.mpr
      ⟨fun h ↦ hvi_ne_S2 vi h.1.1 rfl, Set.disjoint_union_left.mpr
        ⟨Set.disjoint_left.mpr fun x hxW hxRW ↦ hxRW.2 hxW,
         Set.disjoint_left.mpr fun x hxI hxRW ↦ hxRW.1.2 hxI.1⟩⟩⟩

private lemma case_two_s_lt_b2_build_tail {V : Type*} {D : Digraph V} {k i b₂ s : ℕ}
    {dirs : Fin k → Bool} (hD : D.IsTournament) (hb2_le : i + b₂ ≤ k)
    (hd_b2 : ∀ t, i ≤ t → t < i + b₂ → ∀ (htk : t < k), dirs ⟨t, htk⟩ = false)
    {v : V} {I W : Set V}
    (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D)
    (hI_sub : I ⊆ D.outNeighborSet v) (hs2 : 2 ≤ s) (hs_lt : s < b₂)
    (hq_range : Set.range q = I) (hW_sub : W ⊆ D.outNeighborSet v \ I)
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    {Q₀ : (orientedPath (b₂ - s - 1) (directedDirs false (b₂ - s - 1))).Copy D}
    (hQ₀_range : Set.range Q₀ = W) :
    ∃ tail : (orientedPath ((i + b₂) - (i + b₂ - s + 2))
      (sliceDirs dirs (i + b₂ - s + 2) (i + b₂) (by omega))).Copy D,
      D.Adj (tail 0) (Q₀ (Fin.last (b₂ - s - 1))) ∧
      tail (Fin.last ((i + b₂) - (i + b₂ - s + 2))) = v ∧
      Set.range tail = insert v (I \ {q ⟨s - 2, by omega⟩, q (Fin.last (s - 1))}) := by
  let us : V := q (Fin.last (s - 1))
  let usm1 : V := q ⟨s - 2, by omega⟩
  have hv_ne_S2 : ∀ x ∈ D.outNeighborSet v, x ≠ v := fun _ hx h ↦ not_mem_out_of_eq hD hx h
  have hW_sub_S2 : W ⊆ D.outNeighborSet v := hW_sub.trans Set.sdiff_subset
  by_cases hs2' : s = 2
  · subst hs2'
    have hI_eq : I \ {usm1, us} = ∅ := by
      ext x; constructor
      · rintro ⟨hxI, hxnot⟩
        obtain ⟨t, rfl⟩ := hq_range.symm ▸ hxI
        have ht : t.val = 0 ∨ t.val = 1 := by omega
        rcases ht with h | h
        · exact hxnot (.inl (congrArg q (Fin.ext h)))
        · exact hxnot (.inr (congrArg q (Fin.ext (by simpa [Fin.val_last] using h))))
      · exact False.elim
    refine ⟨orientedPathCast (by omega : 0 = (i + b₂) - (i + b₂ - 2 + 2))
      (fun t ↦ t.elim0) (orientedPathSingleton D v), ?_, ?_, ?_⟩
    · simp only [orientedPathCast_zero, orientedPathSingleton_apply]
      exact hW_sub_S2 (hQ₀_range ▸ ⟨Fin.last (b₂ - 2 - 1), rfl⟩)
    · rw [orientedPathCast_last]; exact orientedPathSingleton_apply D v _
    · rw [hI_eq, range_orientedPathCast, range_orientedPathSingleton]; ext; simp
  · have hs3 : 3 ≤ s := by omega
    let qInit2 := orientedPathSubslice q 0 (s - 3) (Nat.zero_le _) (by omega)
    let qInit2Rev := orientedPathReverse qInit2
    have hqInit2Rev_zero : qInit2Rev 0 = q ⟨s - 3, by omega⟩ := by
      simp only [qInit2Rev, qInit2, orientedPathReverse_zero, orientedPathSubslice_last]
    have hqInit2Rev_range : Set.range qInit2Rev = I \ {usm1, us} := by
      rw [range_orientedPathReverse]
      ext x; constructor
      · rintro ⟨t, rfl⟩
        refine ⟨hq_range ▸ ⟨⟨0 + t.val, by omega⟩,
          (orientedPathSubslice_apply q 0 (s - 3) _ _ t).symm⟩, ?_⟩
        rintro (h | h)
        · simp only [qInit2, orientedPathSubslice_apply, usm1] at h
          have hv' := congrArg Fin.val (q.injective h)
          simp only [Nat.zero_add] at hv'; omega
        · simp only [qInit2, orientedPathSubslice_apply, us] at h
          have hv' := congrArg Fin.val (q.injective h)
          simp only [Nat.zero_add, Fin.val_last] at hv'; omega
      · rintro ⟨hxI, hxnot⟩
        obtain ⟨t, rfl⟩ := hq_range.symm ▸ hxI
        have h1 : t.val ≠ s - 2 := fun h ↦ hxnot (.inl (congrArg q (Fin.ext h)))
        have h2 : t.val ≠ s - 1 := fun h ↦
          hxnot (.inr (congrArg q (Fin.ext (by simpa [Fin.val_last] using h))))
        exact ⟨⟨t.val, by omega⟩, by simp [qInit2]⟩
    let dTail := sliceDirs dirs (i + b₂ - s + 2) (i + b₂) (by omega)
    let dTail0 : Fin ((s - 3) + 1) → Bool := fun t ↦ dTail (t.cast (by omega))
    let qInit2RevC : (orientedPath (s - 3) (fun t : Fin (s - 3) ↦ dTail0 t.castSucc)).Copy D :=
      orientedPathCast (by omega : (s - 3) - 0 = s - 3)
        (fun t ↦ by
          simp only [reverseDirs_apply, sliceDirs_apply, directedDirs_apply, Bool.not_true,
            dTail0, dTail]
          exact (hd_b2 ((i + b₂ - s + 2) + t.val) (by omega) (by omega) _).symm)
        qInit2Rev
    have hv_not_qInit2 : v ∉ Set.range qInit2RevC := by
      rw [range_orientedPathCast, hqInit2Rev_range]
      exact fun h ↦ hv_ne_S2 v (hI_sub h.1) rfl
    let tail0 := orientedPathSnoc (dirs := dTail0) qInit2RevC v hv_not_qInit2
      (by
        rw [orientedPathCast_last]
        have hlast : dTail0 (Fin.last (s - 3)) = false := by
          simp only [dTail0, dTail, sliceDirs_apply]
          exact hd_b2 ((i + b₂ - s + 2) + (s - 3)) (by omega) (by omega) _
        rw [hlast, orientedPathDirAdj_false]
        have hmem_last : qInit2Rev (Fin.last ((s - 3) - 0)) ∈ I \ {usm1, us} := by
          rw [← hqInit2Rev_range]; exact ⟨Fin.last ((s - 3) - 0), rfl⟩
        exact hI_sub hmem_last.1)
    let tail : (orientedPath ((i + b₂) - (i + b₂ - s + 2)) dTail).Copy D :=
      orientedPathCast (by omega : (s - 3) + 1 = (i + b₂) - (i + b₂ - s + 2))
        (fun _ ↦ rfl) tail0
    refine ⟨tail, ?_, ?_, ?_⟩
    · rw [orientedPathCast_zero, orientedPathSnoc_zero, orientedPathCast_zero, hqInit2Rev_zero]
      have hq3_mem : q ⟨s - 3, by omega⟩ ∈ I := by
        rw [← hq_range]; exact ⟨⟨s - 3, by omega⟩, rfl⟩
      exact hI_dom (q ⟨s - 3, by omega⟩) hq3_mem
        (Q₀ (Fin.last (b₂ - s - 1))) (hW_sub (hQ₀_range ▸ ⟨Fin.last (b₂ - s - 1), rfl⟩))
    · exact (orientedPathCast_last _ _ _).trans orientedPathSnoc_last
    · rw [range_orientedPathCast, range_orientedPathSnoc, range_orientedPathCast,
        hqInit2Rev_range]

private lemma case_two_s_lt_b2_subcase2b {V : Type*} {D : Digraph V} {k i b₂ s : ℕ}
    {dirs : Fin k → Bool} (hD : D.IsTournament) (hi2 : 2 ≤ i)
    (hb2_eq : b₂ = firstBlockLen (flipDirs dirs) i) (hb2_le : i + b₂ ≤ k)
    (hd_i1 : dirs ⟨i - 1, by omega⟩ = true)
    (hd_b2 : ∀ t, i ≤ t → t < i + b₂ → ∀ (htk : t < k), dirs ⟨t, htk⟩ = false)
    {v vi us usm1 : V} {I W : Set V}
    (hI_sub : I ⊆ D.outNeighborSet v) (hs2 : 2 ≤ s) (hs_lt : s < b₂)
    (hW_sub : W ⊆ D.outNeighborSet v \ I)
    (hQ₁_ex : i + b₂ < k →
      ∃ Q₁ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D,
        Set.range Q₁ = (D.outNeighborSet v \ I) \ W)
    {Q₀ : (orientedPath (b₂ - s - 1) (directedDirs false (b₂ - s - 1))).Copy D}
    (hQ₀_range : Set.range Q₀ = W)
    (hus_I : us ∈ I) (hvi_S1 : vi ∈ D.inNeighborSet v)
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (qInitRevSlice : (orientedPath ((i + b₂) - (i + b₂ - s + 2))
      (sliceDirs dirs (i + b₂ - s + 2) (i + b₂) hb2_le)).Copy D)
    (hqInitRevSlice_zero : qInitRevSlice 0 = usm1)
    (hqInitRevSlice_range : Set.range qInitRevSlice = I \ {us})
    (f₁SubUs : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D)
    (hf₁SubUs_last : f₁SubUs (Fin.last ((i - 1) - 0)) = us)
    (hf₁SubUs_range : Set.range f₁SubUs ⊆ insert us (D.inNeighborSet v \ {vi}))
    (husm1_vi : D.Adj usm1 vi) :
    (orientedPath k dirs).ContainsCopy D := by
  have hvi_ne_S2 : ∀ x ∈ D.outNeighborSet v, x ≠ vi :=
    fun x hx h ↦ not_mem_out_of_in hD hvi_S1 (h ▸ hx)
  have hW_sub_S2 : W ⊆ D.outNeighborSet v := hW_sub.trans Set.sdiff_subset
  let Q' := sliceCast (dirs := dirs) (a := i) (b := i + b₂ - s - 1)
    (by omega : b₂ - s - 1 = (i + b₂ - s - 1) - i) (by omega)
    (directedDirs false (b₂ - s - 1))
    (fun t ↦ by
      rw [directedDirs_apply]
      exact (hd_b2 (i + t.val) (Nat.le_add_right i t.val) (by omega) _).symm)
    Q₀
  have hQ'_zero : Q' 0 = Q₀ 0 := sliceCast_zero _ _ _ _
  have hQ'_last : Q' (Fin.last ((i + b₂ - s - 1) - i)) = Q₀ (Fin.last (b₂ - s - 1)) :=
    sliceCast_last _ _ _ _
  have hQ'_range : Set.range Q' = W := (range_sliceCast _ _ _ _).trans hQ₀_range
  have hv_not_Q' : v ∉ Set.range Q' := fun h ↦
    not_mem_out_of_eq hD (hW_sub_S2 (hQ'_range ▸ h)) rfl
  let Q'v := sliceSnoc (dirs := dirs) (a := i) (m := i + b₂ - s - 1) (by omega) (by omega)
    Q' v hv_not_Q'
    (by
      rw [hd_b2 (i + b₂ - s - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        hQ'_last]
      exact hW_sub_S2 (hQ₀_range ▸ ⟨Fin.last (b₂ - s - 1), rfl⟩))
  have hQ'v_range : Set.range Q'v = insert v W := by rw [range_sliceSnoc, hQ'_range]
  have hvi_not_Q'v : vi ∉ Set.range Q'v := by
    rw [hQ'v_range]; rintro (h | hW)
    · exact not_mem_in_of_eq hD hvi_S1 h
    · exact hvi_ne_S2 vi (hW_sub_S2 hW) rfl
  let Q'v0 := sliceCast (dirs := dirs) (a := i) (b := i + b₂ - s)
    (by omega : (i + b₂ - s - 1 + 1) - i = (i + b₂ - s) - i) (by omega) _
    (fun t ↦ by simp [sliceDirs_apply]) Q'v
  have hQ'v0_zero : Q'v0 0 = Q' 0 := (sliceCast_zero _ _ _ _).trans (sliceSnoc_zero _ _)
  have hQ'v0_last : Q'v0 (Fin.last ((i + b₂ - s) - i)) = v :=
    (sliceCast_last _ _ _ _).trans (sliceSnoc_last _ _)
  have hQ'v0_range : Set.range Q'v0 = insert v W := (range_sliceCast _ _ _ _).trans hQ'v_range
  let Q'vVi := sliceSnoc (dirs := dirs) (a := i) (m := i + b₂ - s) (by omega) (by omega)
    Q'v0 vi (by rwa [hQ'v0_range, ← hQ'v_range])
    (by
      rw [hd_b2 (i + b₂ - s) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        hQ'v0_last]
      exact hvi_S1)
  have hQ'vVi_range : Set.range Q'vVi = insert vi (insert v W) := by
    rw [range_sliceSnoc, hQ'v0_range]
  have hQ'vVi_disj_I : Disjoint (Set.range Q'vVi) (Set.range qInitRevSlice) := by
    rw [hQ'vVi_range, hqInitRevSlice_range]
    refine Set.disjoint_insert_left.mpr ⟨fun h ↦ hvi_ne_S2 vi (hI_sub h.1) rfl,
      Set.disjoint_insert_left.mpr ⟨fun h ↦ not_mem_out_of_eq hD (hI_sub h.1) rfl,
        Set.disjoint_left.mpr fun x hxW hxI ↦ (hW_sub hxW).2 hxI.1⟩⟩
  let right := sliceJoin (dirs := dirs) (a := i) (m := i + b₂ - s + 1) (b := i + b₂)
    (by omega) (by omega) (by omega) Q'vVi qInitRevSlice
    (by
      rw [hd_b2 (i + b₂ - s + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        sliceSnoc_last, hqInitRevSlice_zero]
      exact husm1_vi)
    hQ'vVi_disj_I
  have hright_range : Set.range right = insert vi (insert v W) ∪ (I \ {us}) := by
    rw [range_sliceJoin, hQ'vVi_range, hqInitRevSlice_range]
  let rightC := sliceCast (dirs := dirs) (a := i - 1 + 1) (b := i + b₂)
    (by omega : i + b₂ - i = i + b₂ - (i - 1 + 1)) (by omega)
    (sliceDirs dirs i (i + b₂) hb2_le)
    (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega) right
  have hrightC_range : Set.range rightC = Set.range right := range_sliceCast _ _ _ _
  have hdisj_left_right : Disjoint (Set.range f₁SubUs) (Set.range rightC) := by
    rw [hrightC_range, hright_range]
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases Set.mem_insert_iff.mp (hf₁SubUs_range hx1) with h1 | ⟨hxS1, hxne⟩
    · rcases hx2 with (h2 | h2 | hxW) | hxI
      · exact hvi_ne_S2 us (hI_sub hus_I) (h1 ▸ h2)
      · exact not_mem_out_of_eq hD (hI_sub hus_I) (h1 ▸ h2)
      · exact (hW_sub hxW).2 (h1 ▸ hus_I)
      · exact hxI.2 h1
    · rcases hx2 with (h2 | h2 | hxW) | hxI
      · exact hxne h2
      · exact not_mem_in_of_eq hD hxS1 h2
      · exact not_mem_out_of_in hD hxS1 (hW_sub_S2 hxW)
      · exact not_mem_out_of_in hD hxS1 (hI_sub hxI.1)
  let fullPref := sliceJoin (dirs := dirs) (a := 0) (m := i - 1) (b := i + b₂)
    (Nat.zero_le _) (by omega) (by omega) f₁SubUs rightC
    (by
      rw [hd_i1, orientedPathDirAdj_true, hf₁SubUs_last, sliceCast_zero, sliceJoin_zero,
        sliceSnoc_zero, hQ'v0_zero, hQ'_zero]
      exact hI_dom us hus_I (Q₀ 0) (hW_sub (hQ₀_range ▸ ⟨0, rfl⟩)))
    hdisj_left_right
  refine case_two_s_lt_b2_attach hb2_eq hb2_le hI_dom Set.Subset.rfl hQ₁_ex fullPref ?_ ?_
  · rw [sliceJoin_last, sliceCast_last, sliceJoin_last]
    have hm : qInitRevSlice (Fin.last ((i + b₂) - (i + b₂ - s + 2))) ∈ I \ {us} :=
      hqInitRevSlice_range ▸ ⟨_, rfl⟩
    exact Set.mem_insert_of_mem v hm.1
  · rw [range_sliceJoin, hrightC_range, hright_range]
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun x hx1 hxRW ↦ ?_,
      Set.disjoint_union_left.mpr ⟨Set.disjoint_insert_left.mpr
        ⟨fun h ↦ hvi_ne_S2 vi h.1.1 rfl, Set.disjoint_insert_left.mpr
          ⟨fun h ↦ not_mem_out_of_eq hD h.1.1 rfl,
            Set.disjoint_left.mpr fun x hxW hxRW ↦ hxRW.2 hxW⟩⟩,
        Set.disjoint_left.mpr fun x hxI hxRW ↦ hxRW.1.2 hxI.1⟩⟩
    rcases Set.mem_insert_iff.mp (hf₁SubUs_range hx1) with h1 | ⟨hxS1, _⟩
    · exact hxRW.1.2 (h1 ▸ hus_I)
    · exact not_mem_out_of_in hD hxS1 hxRW.1.1

private lemma case_two_s_lt_b2_subcase2c {V : Type*} {D : Digraph V} {k i b₂ s : ℕ}
    {dirs : Fin k → Bool} (hD : D.IsTournament) (hi2 : 2 ≤ i)
    (hb2_eq : b₂ = firstBlockLen (flipDirs dirs) i) (hb2_le : i + b₂ ≤ k)
    (hd_i2 : dirs ⟨i - 2, by omega⟩ = false) (hd_i1 : dirs ⟨i - 1, by omega⟩ = true)
    (hd_b2 : ∀ t, i ≤ t → t < i + b₂ → ∀ (htk : t < k), dirs ⟨t, htk⟩ = false)
    {v vi vim1 : V} {I W : Set V}
    (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D)
    (hI_sub : I ⊆ D.outNeighborSet v) (hs2 : 2 ≤ s) (hs_lt : s < b₂)
    (hq_range : Set.range q = I) (hW_sub : W ⊆ D.outNeighborSet v \ I)
    (hQ₁_ex : i + b₂ < k →
      ∃ Q₁ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D,
        Set.range Q₁ = (D.outNeighborSet v \ I) \ W)
    {Q₀ : (orientedPath (b₂ - s - 1) (directedDirs false (b₂ - s - 1))).Copy D}
    (hQ₀_range : Set.range Q₀ = W)
    (Q : (orientedPath ((i + b₂ - s + 1) - (i + 2))
      (sliceDirs dirs (i + 2) (i + b₂ - s + 1) (by omega))).Copy D)
    (hQ_zero : Q 0 = Q₀ 0)
    (hQ_last : Q (Fin.last ((i + b₂ - s + 1) - (i + 2))) = Q₀ (Fin.last (b₂ - s - 1)))
    (hQ_range : Set.range Q = W)
    (hvi_S1 : vi ∈ D.inNeighborSet v) (hq_last : D.Adj vi (q (Fin.last (s - 1))))
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y vi)
    (f₁Sub : (orientedPath ((i - 2) - 0) (sliceDirs dirs 0 (i - 2) (by omega))).Copy D)
    (hf₁Sub_last : f₁Sub (Fin.last ((i - 2) - 0)) = vim1)
    (hf₁Sub_range : Set.range f₁Sub ⊆ D.inNeighborSet v \ {vi})
    (husm1_vim1 : D.Adj (q ⟨s - 2, by omega⟩) vim1) :
    (orientedPath k dirs).ContainsCopy D := by
  let us : V := q (Fin.last (s - 1))
  let usm1 : V := q ⟨s - 2, by omega⟩
  have hus_I : us ∈ I := hq_range ▸ ⟨Fin.last (s - 1), rfl⟩
  have husm1_I : usm1 ∈ I := hq_range ▸ ⟨⟨s - 2, by omega⟩, rfl⟩
  have hus_ne_usm1 : us ≠ usm1 := fun h ↦ by
    have hv' := congrArg Fin.val (q.injective h)
    simp only [Fin.val_last] at hv'; omega
  have husm1_adj_us : D.Adj usm1 us := by
    have hstep := orientedPath_step q ⟨s - 2, by omega⟩
    simp only [directedDirs_apply, orientedPathDirAdj_true] at hstep
    rwa [show (⟨s - 2, by omega⟩ : Fin (s - 1)).castSucc = ⟨s - 2, by omega⟩ from rfl,
      show (⟨s - 2, by omega⟩ : Fin (s - 1)).succ = Fin.last (s - 1) from
        Fin.ext (by simp; omega)] at hstep
  have hvi_ne_S2 : ∀ x ∈ D.outNeighborSet v, x ≠ vi :=
    fun x hx h ↦ not_mem_out_of_in hD hvi_S1 (h ▸ hx)
  have hW_sub_S2 : W ⊆ D.outNeighborSet v := hW_sub.trans Set.sdiff_subset
  let f₁SubUsm10 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2) (Nat.zero_le _) (by omega)
    f₁Sub usm1 (fun h ↦ not_mem_out_of_in hD (hf₁Sub_range h).1 (hI_sub husm1_I))
    (by rw [hd_i2, orientedPathDirAdj_false, hf₁Sub_last]; exact husm1_vim1)
  let f₁SubUsm1 := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
    (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega) _
    (fun t ↦ by simp [sliceDirs_apply]) f₁SubUsm10
  have hf₁SubUsm1_last : f₁SubUsm1 (Fin.last ((i - 1) - 0)) = usm1 :=
    (sliceCast_last _ _ _ _).trans (sliceSnoc_last _ _)
  have hf₁SubUsm1_range : Set.range f₁SubUsm1 ⊆ insert usm1 (D.inNeighborSet v \ {vi}) := by
    rw [range_sliceCast, range_sliceSnoc]; exact Set.insert_subset_insert hf₁Sub_range
  have hus_not_f₁SubUsm1 : us ∉ Set.range f₁SubUsm1 := fun h ↦ by
    rcases Set.mem_insert_iff.mp (hf₁SubUsm1_range h) with h1 | h2
    · exact hus_ne_usm1 h1
    · exact not_mem_out_of_in hD h2.1 (hI_sub hus_I)
  let f₁SubUsm1Us0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 1) (Nat.zero_le _) (by omega)
    f₁SubUsm1 us hus_not_f₁SubUsm1
    (by rw [hd_i1, orientedPathDirAdj_true, hf₁SubUsm1_last]; exact husm1_adj_us)
  let f₁SubUsm1Us := sliceCast (dirs := dirs) (a := 0) (b := i)
    (by omega : (i - 1 + 1) - 0 = i - 0) (by omega) _
    (fun t ↦ by simp [sliceDirs_apply]) f₁SubUsm1Us0
  have hf₁SubUsm1Us_range :
      Set.range f₁SubUsm1Us ⊆ insert us (insert usm1 (D.inNeighborSet v \ {vi})) := by
    rw [range_sliceCast, range_sliceSnoc]; exact Set.insert_subset_insert hf₁SubUsm1_range
  let viQ := sliceCons (dirs := dirs) (a := i + 1) (b := i + b₂ - s + 1) (by omega) (by omega)
    vi Q (fun h ↦ hvi_ne_S2 vi (hW_sub_S2 (hQ_range ▸ h)) rfl)
    (by
      rw [hd_b2 (i + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false, hQ_zero]
      exact hR_dom (Q₀ 0) (hW_sub (hQ₀_range ▸ ⟨0, rfl⟩)))
  have hviQ_range : Set.range viQ = insert vi W := by rw [range_sliceCons, hQ_range]
  obtain ⟨tail, htail_adj, htail_last, htail_range⟩ :=
    case_two_s_lt_b2_build_tail hD hb2_le hd_b2 q hI_sub hs2 hs_lt hq_range hW_sub hI_dom hQ₀_range
  have hviQ_disj_tail : Disjoint (Set.range viQ) (Set.range tail) := by
    rw [hviQ_range, htail_range]
    refine Set.disjoint_insert_left.mpr ⟨?_, Set.disjoint_insert_right.mpr
      ⟨fun h ↦ not_mem_out_of_eq hD (hW_sub_S2 h) rfl,
       Set.disjoint_left.mpr fun x hxW hxI ↦ (hW_sub hxW).2 hxI.1⟩⟩
    rintro (h | hI)
    · exact not_mem_in_of_eq hD hvi_S1 h
    · exact hvi_ne_S2 vi (hI_sub hI.1) rfl
  let right := sliceJoin (dirs := dirs) (a := i + 1) (m := i + b₂ - s + 1) (b := i + b₂)
    (by omega) (by omega) (by omega) viQ tail
    (by
      rw [hd_b2 (i + b₂ - s + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
        sliceCons_last, hQ_last]
      exact htail_adj)
    hviQ_disj_tail
  have hright_range : Set.range right = insert vi W ∪ insert v (I \ {usm1, us}) := by
    rw [range_sliceJoin, hviQ_range, htail_range]
  have hdisj_left_right : Disjoint (Set.range f₁SubUsm1Us) (Set.range right) := by
    rw [hright_range]
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases Set.mem_insert_iff.mp (hf₁SubUsm1Us_range hx1) with h1 | h1'
    · rcases hx2 with (h2 | hxW) | (h2 | hxI)
      · exact hvi_ne_S2 us (hI_sub hus_I) (h1 ▸ h2)
      · exact (hW_sub hxW).2 (h1 ▸ hus_I)
      · exact not_mem_out_of_eq hD (hI_sub hus_I) (h1 ▸ h2)
      · exact hxI.2 (.inr h1)
    · rcases Set.mem_insert_iff.mp h1' with h1'' | ⟨hxS1, hxne⟩
      · rcases hx2 with (h2 | hxW) | (h2 | hxI)
        · exact hvi_ne_S2 usm1 (hI_sub husm1_I) (h1'' ▸ h2)
        · exact (hW_sub hxW).2 (h1'' ▸ husm1_I)
        · exact not_mem_out_of_eq hD (hI_sub husm1_I) (h1'' ▸ h2)
        · exact hxI.2 (.inl h1'')
      · rcases hx2 with (h2 | hxW) | (h2 | hxI)
        · exact hxne h2
        · exact not_mem_out_of_in hD hxS1 (hW_sub_S2 hxW)
        · exact not_mem_in_of_eq hD hxS1 h2
        · exact not_mem_out_of_in hD hxS1 (hI_sub hxI.1)
  let fullPref := sliceJoin (dirs := dirs) (a := 0) (m := i) (b := i + b₂)
    (Nat.zero_le i) (by omega) (by omega) f₁SubUsm1Us right
    (by
      rw [hd_b2 i le_rfl (by omega) (by omega), orientedPathDirAdj_false, sliceCast_last,
        sliceSnoc_last, sliceJoin_zero, sliceCons_zero]
      exact hq_last)
    hdisj_left_right
  refine case_two_s_lt_b2_attach hb2_eq hb2_le hI_dom Set.Subset.rfl hQ₁_ex fullPref ?_ ?_
  · rw [sliceJoin_last, sliceJoin_last, htail_last]
    exact Set.mem_insert v _
  · rw [range_sliceJoin, hright_range]
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun x hx1 hxRW ↦ ?_,
      Set.disjoint_union_left.mpr ⟨Set.disjoint_insert_left.mpr
        ⟨fun h ↦ hvi_ne_S2 vi h.1.1 rfl, Set.disjoint_left.mpr fun x hxW hxRW ↦ hxRW.2 hxW⟩,
        Set.disjoint_insert_left.mpr ⟨fun h ↦ not_mem_out_of_eq hD h.1.1 rfl,
          Set.disjoint_left.mpr fun x hxI hxRW ↦ hxRW.1.2 hxI.1⟩⟩⟩
    rcases Set.mem_insert_iff.mp (hf₁SubUsm1Us_range hx1) with h1 | h1'
    · exact hxRW.1.2 (h1 ▸ hus_I)
    · rcases Set.mem_insert_iff.mp h1' with h1'' | ⟨hxS1, _⟩
      · exact hxRW.1.2 (h1'' ▸ husm1_I)
      · exact not_mem_out_of_in hD hxS1 hxRW.1.1

/-- **Case 2, Subcase `b₁ = 1`, `2 ≤ s < b₂`** (`Thesis.tex` L250): given the condensation initial
segment `I ⊆ D.outNeighborSet v` of size `2 ≤ s < b₂` spanned by a directed path `q` ending in
`N^+(v_i)`, `D` contains a spanning copy of `orientedPath k dirs`. -/
theorem case_two_s_lt_b2_of_s_ge_two {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    {i : ℕ} (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    {I : Set V} {s : ℕ} (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D)
    (hI_sub : I ⊆ D.outNeighborSet v) (hI_card : I.ncard = s) (hs2 : 2 ≤ s)
    (hq_range : Set.range q = I)
    (hq_last : D.Adj (f₁ (Fin.last (i - 1))).1 (q (Fin.last (s - 1))))
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hs_lt : s < firstBlockLen (flipDirs dirs) i) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  have hi_le_k : i ≤ k := by have := hD.outDegree_add_inDegree v; omega
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hv_ne_S1 : ∀ x ∈ S₁, x ≠ v := fun _ hx h ↦ not_mem_in_of_eq hD hx h
  have hv_ne_S2 : ∀ x ∈ S₂, x ≠ v := fun _ hx h ↦ not_mem_out_of_eq hD hx h
  have hS1_disj_S2 : ∀ x ∈ S₁, x ∉ S₂ := fun _ hx h ↦
    Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hx h
  have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
  obtain ⟨b₂, hb2_eq⟩ : ∃ b₂, b₂ = firstBlockLen (flipDirs dirs) i := ⟨_, rfl⟩
  rw [← hb2_eq] at hs_lt
  have hb2_le : i + b₂ ≤ k := hb2_eq ▸ add_firstBlockLen_le (flipDirs dirs) i hi_le_k
  have hd_i1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_b2 : ∀ t (ht1 : i ≤ t) (ht2 : t < i + b₂) (htk : t < k), dirs ⟨t, htk⟩ = false := by
    intro t ht1 ht2 htk
    simpa [flipDirs_apply] using firstBlockLen_true_of_mem (flipDirs dirs) ht1 (hb2_eq ▸ ht2) htk
  let R : Set V := S₂ \ I
  have hR_card : R.ncard = k - i - s := by
    rw [Set.ncard_sdiff hI_sub (Set.toFinite I), hS2_card, hI_card]
  obtain ⟨W, hW_sub, _, hQ₁_ex⟩ :=
    case_two_s_lt_b2_exists_W ih hD (by omega) dirs hR_card hs_lt hb2_le
  obtain ⟨Q₀, hQ₀_range⟩ :=
    exists_hamiltonian_directedPath_false hD (S := W) (m := b₂ - s - 1) (by omega)
  let Q := sliceCast (dirs := dirs) (a := i + 2) (b := i + b₂ - s + 1)
    (by omega : b₂ - s - 1 = (i + b₂ - s + 1) - (i + 2)) (by omega)
    (directedDirs false (b₂ - s - 1))
    (fun t ↦ by rw [directedDirs_apply]; exact (hd_b2 (i + 2 + t.val) (by omega) (by omega) _).symm)
    Q₀
  have hQ_zero : Q 0 = Q₀ 0 := sliceCast_zero _ _ _ _
  have hQ_last : Q (Fin.last ((i + b₂ - s + 1) - (i + 2))) = Q₀ (Fin.last (b₂ - s - 1)) :=
    sliceCast_last _ _ _ _
  have hQ_range : Set.range Q = W := (range_sliceCast _ _ _ _).trans hQ₀_range
  let us : V := q (Fin.last (s - 1))
  let usm1 : V := q ⟨s - 2, by omega⟩
  have hus_I : us ∈ I := hq_range ▸ ⟨Fin.last (s - 1), rfl⟩
  have husm1_I : usm1 ∈ I := hq_range ▸ ⟨⟨s - 2, by omega⟩, rfl⟩
  have hus_ne_usm1 : us ≠ usm1 := fun h ↦ by
    have hv' := congrArg Fin.val (q.injective h)
    simp only [Fin.val_last] at hv'; omega
  let qInit := orientedPathSubslice q 0 (s - 2) (Nat.zero_le _) (by omega)
  let qInitRev := orientedPathReverse qInit
  have hqInitRev_zero : qInitRev 0 = usm1 := by
    simp only [qInitRev, qInit, orientedPathReverse_zero, orientedPathSubslice_last]; rfl
  have hqInitRev_range : Set.range qInitRev = I \ {us} := by
    rw [range_orientedPathReverse]
    ext x; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨hq_range ▸ ⟨⟨0 + t.val, by omega⟩,
        (orientedPathSubslice_apply q 0 (s - 2) _ _ t).symm⟩, fun h ↦ ?_⟩
      simp only [qInit, orientedPathSubslice_apply, Set.mem_singleton_iff, us] at h
      have hv' := congrArg Fin.val (q.injective h)
      simp only [Nat.zero_add, Fin.val_last] at hv'; omega
    · rintro ⟨hxI, hxne⟩
      obtain ⟨t, rfl⟩ := hq_range.symm ▸ hxI
      have ht_ne : t.val ≠ s - 1 := fun h ↦
        hxne (congrArg q (Fin.ext (by simpa [Fin.val_last] using h)))
      exact ⟨⟨t.val, by omega⟩, by simp [qInit]⟩
  let qInitRevSlice := sliceCast (dirs := dirs) (a := i + b₂ - s + 2) (b := i + b₂)
    (by omega : (s - 2) - 0 = (i + b₂) - (i + b₂ - s + 2)) (by omega) _
    (fun t ↦ by
      simp only [reverseDirs_apply, sliceDirs_apply, directedDirs_apply, Bool.not_true]
      exact (hd_b2 ((i + b₂ - s + 2) + t.val) (by omega) (by omega) _).symm)
    qInitRev
  have hqInitRevSlice_zero : qInitRevSlice 0 = usm1 :=
    (sliceCast_zero _ _ _ _).trans hqInitRev_zero
  have hqInitRevSlice_range : Set.range qInitRevSlice = I \ {us} :=
    (range_sliceCast _ _ _ _).trans hqInitRev_range
  let vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have hvi_ne_S2 : ∀ x ∈ S₂, x ≠ vi := fun x hx h ↦ hS1_disj_S2 vi hvi_S1 (h ▸ hx)
  have hglue_u : ∀ (u : V) (huI : u ∈ I)
      (pref : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D),
      D.Adj vi (pref (Fin.last (i - 0))) →
      Set.range pref ⊆ insert u (insert v (S₁ \ {vi})) →
      (u = us → Disjoint (Set.range pref) (I \ {us})) →
      (orientedPath k dirs).ContainsCopy D :=
    fun u huI pref hvi_pref hpref_range hdisj_I_us ↦
      case_two_s_lt_b2_glue_u hD hb2_eq hb2_le hd_b2 hI_sub hI_card hs2 hs_lt hW_sub hQ₁_ex
        hQ₀_range Q hQ_zero hQ_last hQ_range hus_I husm1_I qInitRevSlice hqInitRevSlice_zero
        hqInitRevSlice_range hvi_S1 hI_dom hR_dom u huI pref hvi_pref hpref_range hdisj_I_us
  have hglue_pref_v :
      ∀ (fPref : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D),
        D.Adj (fPref (Fin.last (i - 1))) us →
        Set.range fPref ⊆ insert v (S₁ \ {vi}) →
        (orientedPath k dirs).ContainsCopy D := by
    intro fPref hfPref_us hfPref_range
    let fPrefC := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
      (Nat.sub_zero (i - 1)).symm (by omega) (sliceDirs dirs 0 (i - 1) hi_le)
      (fun t ↦ by simp [sliceDirs_apply]) fPref
    have hus_not_fPrefC : us ∉ Set.range fPrefC := by
      rw [range_sliceCast]; intro hus
      rcases Set.mem_insert_iff.mp (hfPref_range hus) with h | h
      · exact hv_ne_S2 us (hI_sub hus_I) h
      · exact hS1_disj_S2 us h.1 (hI_sub hus_I)
    let pref0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 1) (Nat.zero_le _) (by omega)
      fPrefC us hus_not_fPrefC
      (by rw [hd_i1, orientedPathDirAdj_true, sliceCast_last]; exact hfPref_us)
    let pref := sliceCast (dirs := dirs) (a := 0) (b := i)
      (by omega : (i - 1 + 1) - 0 = i - 0) (by omega) _
      (fun t ↦ by simp [sliceDirs_apply]) pref0
    have hpref_range : Set.range pref ⊆ insert us (insert v (S₁ \ {vi})) := by
      rw [range_sliceCast, range_sliceSnoc, range_sliceCast]
      exact Set.insert_subset_insert hfPref_range
    refine hglue_u us hus_I pref (by rw [sliceCast_last, sliceSnoc_last]; exact hq_last)
      hpref_range fun _ ↦ Set.disjoint_left.mpr fun x hxP hxI ↦ by
        rcases Set.mem_insert_iff.mp (hpref_range hxP) with h1 | h2
        · exact hxI.2 h1
        · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
          · exact hv_ne_S2 x (hI_sub hxI.1) h2'
          · exact hS1_disj_S2 x h2'.1 (hI_sub hxI.1)
  let f₁D : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
    (Copy.induce D S₁).comp f₁
  by_cases hi1_eq : i = 1
  · subst hi1_eq
    refine hglue_pref_v (orientedPathCast rfl (fun t ↦ t.elim0) (orientedPathSingleton D v))
      (by rw [orientedPathCast_last, orientedPathSingleton_apply]; exact hI_sub hus_I) ?_
    rw [range_orientedPathCast, range_orientedPathSingleton]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert v _)
  have hi2 : 2 ≤ i := by omega
  by_cases hfwd : dirs ⟨i - 2, by omega⟩ = true
  · let f₁Sub := orientedPathSubslice f₁D 0 (i - 2) (Nat.zero_le _) (by omega)
    have hf₁Sub_range : Set.range f₁Sub ⊆ S₁ \ {vi} := by
      rintro _ ⟨t, rfl⟩
      refine ⟨by simp only [f₁Sub, f₁D, orientedPathSubslice_apply, Copy.comp_apply,
        Copy.induce_apply]; exact (f₁ _).2, fun h ↦ ?_⟩
      simp only [f₁Sub, f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply,
        Set.mem_singleton_iff] at h
      have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
      simp only [Fin.val_last] at hv'; omega
    let dPref := sliceDirs dirs 0 (i - 1) hi_le
    have hi_m1_eq : (i - 2) + 1 = i - 1 := by omega
    let dPref0 : Fin ((i - 2) + 1) → Bool := fun t ↦ dPref (t.cast hi_m1_eq)
    let f₁SubC0 : (orientedPath (i - 2) (fun t : Fin (i - 2) ↦ dPref0 t.castSucc)).Copy D :=
      orientedPathCast (Nat.sub_zero (i - 2)) (fun t ↦ by simp [dPref0, dPref, sliceDirs_apply])
        f₁Sub
    have hv_not_sub0 : v ∉ Set.range f₁SubC0 := by
      rw [range_orientedPathCast]; intro hv'
      exact hv_ne_S1 v (hf₁Sub_range hv').1 rfl
    let fPref0 := orientedPathSnoc (dirs := dPref0) f₁SubC0 v hv_not_sub0
      (by
        rw [orientedPathCast_last, orientedPathSubslice_last]
        have hlast : dPref0 (Fin.last (i - 2)) = true := by
          simp only [dPref0, dPref, sliceDirs_apply, Fin.val_cast, Fin.val_last, Nat.zero_add]
          exact hfwd
        rw [hlast, orientedPathDirAdj_true]
        exact (f₁ ⟨i - 2, by omega⟩).2)
    let fPref : (orientedPath (i - 1) dPref).Copy D :=
      orientedPathCast hi_m1_eq (fun _ ↦ rfl) fPref0
    refine hglue_pref_v fPref ?_ ?_
    · rw [orientedPathCast_last, orientedPathSnoc_last]; exact hI_sub hus_I
    · rw [range_orientedPathCast, range_orientedPathSnoc, range_orientedPathCast]
      rintro x (hx | hx)
      · rw [hx]; exact Set.mem_insert v _
      · exact Set.mem_insert_of_mem v (hf₁Sub_range hx)
  have hd_i2 : dirs ⟨i - 2, by omega⟩ = false := Bool.eq_false_of_not_eq_true hfwd
  let vim1 : V := (f₁ ⟨i - 2, by omega⟩).1
  have hvim1_S1 : vim1 ∈ S₁ := (f₁ ⟨i - 2, by omega⟩).2
  by_cases hvim1_us : D.Adj vim1 us
  · obtain ⟨f₁', hf₁'_last, hf₁'_range⟩ :=
      insert_sink_at_last_true_of_backward hD hi2 (by simpa [sliceDirs_apply] using hd_i2) f₁
    exact hglue_pref_v f₁' (hf₁'_last ▸ hvim1_us) hf₁'_range
  have hne_vim1_us : vim1 ≠ us := fun h ↦ hS1_disj_S2 vim1 hvim1_S1 (h ▸ hI_sub hus_I)
  have hus_vim1 : D.Adj us vim1 := (hD.adj_or_adj hne_vim1_us).resolve_left hvim1_us
  let f₁Sub := sliceCast (dirs := dirs) (a := 0) (b := i - 2) rfl (by omega)
    (sliceDirs (sliceDirs dirs 0 (i - 1) hi_le) 0 (i - 2) (by omega))
    (fun t ↦ by simp)
    (orientedPathSubslice f₁D 0 (i - 2) (Nat.zero_le _) (by omega))
  have hf₁Sub_last : f₁Sub (Fin.last ((i - 2) - 0)) = vim1 := by
    rw [sliceCast_last, orientedPathSubslice_last]; rfl
  have hf₁Sub_range : Set.range f₁Sub ⊆ S₁ \ {vi} := by
    rw [range_sliceCast]
    rintro _ ⟨t, rfl⟩
    refine ⟨by simp only [f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply]
               exact (f₁ _).2, fun h ↦ ?_⟩
    simp only [f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply,
      Set.mem_singleton_iff] at h
    have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
    simp only [Fin.val_last] at hv'; omega
  have hus_not_f₁Sub : us ∉ Set.range f₁Sub := fun h ↦
    hS1_disj_S2 us (hf₁Sub_range h).1 (hI_sub hus_I)
  let f₁SubUs0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2) (Nat.zero_le _) (by omega)
    f₁Sub us hus_not_f₁Sub
    (by rw [hd_i2, orientedPathDirAdj_false, hf₁Sub_last]; exact hus_vim1)
  let f₁SubUs := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
    (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega) _
    (fun t ↦ by simp [sliceDirs_apply]) f₁SubUs0
  have hf₁SubUs_last : f₁SubUs (Fin.last ((i - 1) - 0)) = us :=
    (sliceCast_last _ _ _ _).trans (sliceSnoc_last _ _)
  have hf₁SubUs_range : Set.range f₁SubUs ⊆ insert us (S₁ \ {vi}) := by
    rw [range_sliceCast, range_sliceSnoc]; exact Set.insert_subset_insert hf₁Sub_range
  by_cases husm1_vi : D.Adj usm1 vi
  · exact case_two_s_lt_b2_subcase2b hD hi2 hb2_eq hb2_le hd_i1 hd_b2 hI_sub hs2 hs_lt hW_sub
      hQ₁_ex hQ₀_range hus_I hvi_S1 hI_dom qInitRevSlice hqInitRevSlice_zero hqInitRevSlice_range
      f₁SubUs hf₁SubUs_last hf₁SubUs_range husm1_vi
  have hvi_usm1 : D.Adj vi usm1 :=
    (hD.adj_or_adj fun h ↦ hvi_ne_S2 usm1 (hI_sub husm1_I) h).resolve_left husm1_vi
  by_cases husm1_vim1 : D.Adj usm1 vim1
  · exact case_two_s_lt_b2_subcase2c hD hi2 hb2_eq hb2_le hd_i2 hd_i1 hd_b2 q hI_sub hs2 hs_lt
      hq_range hW_sub hQ₁_ex hQ₀_range Q hQ_zero hQ_last hQ_range hvi_S1 hq_last hI_dom hR_dom
      f₁Sub hf₁Sub_last hf₁Sub_range husm1_vim1
  have hne_vim1_usm1 : vim1 ≠ usm1 := fun h ↦ hS1_disj_S2 vim1 hvim1_S1 (h ▸ hI_sub husm1_I)
  have hvim1_usm1 : D.Adj vim1 usm1 := (hD.adj_or_adj hne_vim1_usm1).resolve_right husm1_vim1
  obtain ⟨f₁', hf₁'_last, hf₁'_range⟩ :=
    insert_sink_at_last_true_of_backward hD hi2 (by simpa [sliceDirs_apply] using hd_i2) f₁
  let f₁'C := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
    (Nat.sub_zero (i - 1)).symm (by omega) (sliceDirs dirs 0 (i - 1) hi_le)
    (fun t ↦ by simp [sliceDirs_apply]) f₁'
  have husm1_not_f₁' : usm1 ∉ Set.range f₁'C := by
    rw [range_sliceCast]; intro husm1
    rcases Set.mem_insert_iff.mp (hf₁'_range husm1) with h | h
    · exact hv_ne_S2 usm1 (hI_sub husm1_I) h
    · exact hS1_disj_S2 usm1 h.1 (hI_sub husm1_I)
  let pref0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 1) (Nat.zero_le _) (by omega)
    f₁'C usm1 husm1_not_f₁'
    (by rw [hd_i1, orientedPathDirAdj_true, sliceCast_last, hf₁'_last]; exact hvim1_usm1)
  let pref := sliceCast (dirs := dirs) (a := 0) (b := i)
    (by omega : (i - 1 + 1) - 0 = i - 0) (by omega) _
    (fun t ↦ by simp [sliceDirs_apply]) pref0
  have hpref_range : Set.range pref ⊆ insert usm1 (insert v (S₁ \ {vi})) := by
    rw [range_sliceCast, range_sliceSnoc, range_sliceCast]
    exact Set.insert_subset_insert hf₁'_range
  exact hglue_u usm1 husm1_I pref (by rw [sliceCast_last, sliceSnoc_last]; exact hvi_usm1)
    hpref_range fun h ↦ (hus_ne_usm1 h.symm).elim

end CaseTwoSLtB2OfSGeTwo

end Papers.arxiv_2011_14394
