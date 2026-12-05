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
# Case 2 (Part D): $T_1 \supseteq x_1 \dots x_i$ with $b_1 = 1, s = 1, (x_i, x_{i-1}) \in E(P)$

Formalizes the backward-arc subcase $b_1 = 1$, $s = 1$, $2 \le b_2$, $2 \le i$,
$(x_i, x_{i-1}) \in E(P)$ of Case 2 in the proof of Theorem 4 (`Thesis.tex` L250), from Charbel Bou
Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_two_s_eq_one_backward`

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

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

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
    have : Fintype ↑R' := Subtype.fintype _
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
    have : Fintype ↑({w}ᶜ : Set R') := Subtype.fintype _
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
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy hij).elim
    · exact (hxy hij.symm).elim
    · rfl
  refine ⟨ofOrientedPathDirAdj f hfinj fun t ↦ ?_, ofOrientedPathDirAdj_apply f hfinj _ 0⟩
  fin_cases t; exact h1

private lemma copy_two_of_adj {V : Type*} {D : Digraph V} {d : Fin 2 → Bool} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : D.orientedPathDirAdj (d 0) x y) (h2 : D.orientedPathDirAdj (d 1) y z) :
    ∃ f : (orientedPath 2 d).Copy D, f 0 = x := by
  let f : Fin 3 → V := ![x, y, z]
  have hfinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy hij).elim
    · exact (hxz hij).elim
    · exact (hxy hij.symm).elim
    · rfl
    · exact (hyz hij).elim
    · exact (hxz hij.symm).elim
    · exact (hyz hij.symm).elim
    · rfl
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

private lemma eq_rec_fin_bool_zero {m n : ℕ} (h : m = n) (d : Fin m → Bool) (hn : 0 < n) :
    (h ▸ d) ⟨0, hn⟩ = d ⟨0, h ▸ hn⟩ := by
  subst h; rfl

private lemma sliceSnoc_zero {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    sliceSnoc ham hmk f w hw hadj 0 = f 0 := by simp [sliceSnoc]

private def copyInduceSubset {V : Type*} {D : Digraph V} {k : ℕ} {d : Fin k → Bool}
    (f : (orientedPath k d).Copy D) (S : Set V) (hS : Set.range f ⊆ S) :
    (orientedPath k d).Copy (D.induce S) :=
  ofOrientedPathDirAdj (fun t ↦ ⟨f t, hS ⟨t, rfl⟩⟩)
    (fun _ _ h ↦ f.injective (congrArg Subtype.val h))
    (fun t ↦ by
      have hstep := orientedPath_step f t
      cases hdt : d t
      · rw [hdt, orientedPathDirAdj_false] at hstep
        rw [orientedPathDirAdj_false]; exact induce_adj.mpr hstep
      · rw [hdt, orientedPathDirAdj_true] at hstep
        rw [orientedPathDirAdj_true]; exact induce_adj.mpr hstep)

@[simp] private lemma copyInduceSubset_apply {V : Type*} {D : Digraph V} {k : ℕ} {d : Fin k → Bool}
    (f : (orientedPath k d).Copy D) (S : Set V) (hS : Set.range f ⊆ S) (t : Fin (k + 1)) :
    copyInduceSubset f S hS t = ⟨f t, hS ⟨t, rfl⟩⟩ :=
  ofOrientedPathDirAdj_apply _ _ _ t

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
    have hlast_Q : Q (Fin.last (S.ncard - 1)) ∈ S := by
      have : Q (Fin.last (S.ncard - 1)) ∈ Set.range Q := ⟨Fin.last (S.ncard - 1), rfl⟩
      rwa [hQr] at this
    let Qw := orientedPathSnoc (dirs := d') Q' w hw_not_Q'
      (by rw [hd'_false _, orientedPathDirAdj_false, orientedPathCast_last]
          exact hsrc _ hlast_Q)
    let QwC : (orientedPath S.ncard d).Copy D := orientedPathCast hm_eq (fun _ ↦ rfl) Qw
    have hQwC_range : Set.range QwC ⊆ insert w S := by
      rw [range_orientedPathCast, range_orientedPathSnoc, range_orientedPathCast, hQr]
    let g := copyInduceSubset QwC (insert w S) hQwC_range
    refine ⟨g, fun h0 ↦ hw ?_⟩
    have hq0 : Q 0 = w := by
      have h' : QwC 0 = w := (congrArg Subtype.val (copyInduceSubset_apply _ _ _ 0)).symm.trans h0
      rwa [orientedPathCast_zero, orientedPathSnoc_zero, orientedPathCast_zero] at h'
    have hq0_mem : Q 0 ∈ S := by
      have : Q 0 ∈ Set.range Q := ⟨0, rfl⟩
      rwa [hQr] at this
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
      have : Fintype ↑(insert w S) := Subtype.fintype _
      have hins_card : Fintype.card ↑(insert w S) = S.ncard + 1 := by
        rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hw (Set.toFinite S)]
      have hin0 : (D.induce (insert w S)).inDegree ⟨w, hw_mem⟩ = 0 := by
        rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxw; rw [induce_adj] at hxw
        rcases Set.mem_insert_iff.mp hx with hxw_eq | hxS
        · subst hxw_eq; exact hD.isLoopless.not_adj_self x hxw
        · exact hD.isOriented.not_adj_symm (hsrc x hxS) hxw
      obtain ⟨g, hg0⟩ := simple_lemma_part_one ih (hD.induce (insert w S)) (by omega)
        (by omega) hin0 hins_card.symm hndir
        (fun ⟨hm3', hd3, _⟩ ↦ by
          have h0 : (hm3' ▸ d) ⟨0, by omega⟩ = pPlusOneTwo 0 := congrFun hd3 0
          rw [pPlusOneTwo_zero, eq_rec_fin_bool_zero hm3' d (by omega)] at h0
          exact Bool.false_ne_true (hd0.symm.trans h0))
      exact ⟨g, fun h ↦ hg0 (Subtype.ext h)⟩

end Helpers

/-! ### Section 1: Case 2, Subcase $b_1 = 1, s = 1, 2 \le b_2, (x_i, x_{i-1}) \in E(P)$ -/

section CaseTwoSEqOneBackward

/-- **Case 2, Subcase `b₁ = 1`, `s = 1`, `2 ≤ b₂`, `(x_i, x_{i-1}) ∈ E(P)`** (`Thesis.tex` L250):
either reduces to `hfallback` (when an alternative prefix `f₁'` reaches `T₂ - {u₁}`) or constructs
a spanning copy of `orientedPath k dirs`. -/
theorem case_two_s_eq_one_backward {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi2 : 2 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    (hback : dirs ⟨i - 2, by omega⟩ = false)
    {u₁ : V} (hu₁ : u₁ ∈ D.outNeighborSet v)
    (hvi_u1 : D.Adj (f₁ (Fin.last (i - 1))).1 u₁)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hb2 : 2 ≤ firstBlockLen (flipDirs dirs) i)
    (hfallback : ∀ (f₁' : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
        (D.induce (D.inNeighborSet v))),
      (∃ w ∈ D.outNeighborSet v \ {u₁}, D.Adj (f₁' (Fin.last (i - 1))).1 w) →
      (orientedPath k dirs).ContainsCopy D) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  have hi_le_k : i ≤ k := by have := hD.outDegree_add_inDegree v; omega
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  let R : Set V := S₂ \ {u₁}
  have hv_ne_S1 : ∀ x ∈ S₁, x ≠ v := fun _ hx h ↦ not_mem_in_of_eq hD hx h
  have hv_ne_S2 : ∀ x ∈ S₂, x ≠ v := fun _ hx h ↦ not_mem_out_of_eq hD hx h
  have hS1_disj_S2 : ∀ x ∈ S₁, x ∉ S₂ := fun _ hx h ↦
    Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hx h
  have hS1_card : S₁.ncard = i := by rw [← inDegree_eq_ncard, hv]
  have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
  have hR_sub_S2 : R ⊆ S₂ := Set.sdiff_subset
  have hR_card : R.ncard = k - i - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu₁) (Set.toFinite {u₁}),
      Set.ncard_singleton, hS2_card]
  let vi : V := (f₁ (Fin.last (i - 1))).1
  let vim1 : V := (f₁ ⟨i - 2, by omega⟩).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have hvim1_S1 : vim1 ∈ S₁ := (f₁ ⟨i - 2, by omega⟩).2
  have hvim1_ne_vi : vim1 ≠ vi := fun h ↦ by
    have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
    simp only [Fin.val_last] at hv'; omega
  have hvi_vim1 : D.Adj vi vim1 := by
    have hstep := orientedPath_step f₁ ⟨i - 2, by omega⟩
    rw [sliceDirs_apply] at hstep
    have heq : (⟨0 + (⟨i - 2, by omega⟩ : Fin (i - 1)).val, by omega⟩ : Fin k) =
        ⟨i - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, hback, orientedPathDirAdj_false, induce_adj] at hstep
    have hc : (⟨i - 2, by omega⟩ : Fin (i - 1)).castSucc = ⟨i - 2, by omega⟩ := rfl
    have hs : (⟨i - 2, by omega⟩ : Fin (i - 1)).succ = Fin.last (i - 1) :=
      Fin.ext (by simp; omega)
    rwa [hc, hs] at hstep
  have hS2_ge3 : 3 ≤ S₂.ncard := by
    have hsub : {v, u₁, vim1} ⊆ D.outNeighborSet vi := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl
      exacts [hvi_S1, hvi_u1, hvi_vim1]
    have h3 : ({v, u₁, vim1} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (fun h ↦ by
        rcases h with h | h
        · exact hv_ne_S2 u₁ hu₁ h.symm
        · exact hv_ne_S1 vim1 hvim1_S1 h.symm) (Set.toFinite _),
        Set.ncard_pair (fun h : u₁ = vim1 ↦ hS1_disj_S2 vim1 hvim1_S1 (h ▸ hu₁))]
    have hout_vi : 3 ≤ D.outDegree vi := by
      rw [outDegree_eq_ncard, ← h3]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hin_vi : i ≤ D.inDegree vi := hmin ▸ D.minInDegree_le vi
    have hsum_vi : D.outDegree vi + D.inDegree vi = k := by
      have := hD.outDegree_add_inDegree vi; omega
    omega
  have hR_ge2 : 2 ≤ R.ncard := by omega
  obtain ⟨b₂, hb2_eq⟩ : ∃ b₂, b₂ = firstBlockLen (flipDirs dirs) i := ⟨_, rfl⟩
  rw [← hb2_eq] at hb2
  have hb2_le : i + b₂ ≤ k := hb2_eq ▸ add_firstBlockLen_le (flipDirs dirs) i hi_le_k
  have hd_i1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_b2 : ∀ t (ht1 : i ≤ t) (ht2 : t < i + b₂) (htk : t < k), dirs ⟨t, htk⟩ = false := by
    intro t ht1 ht2 htk
    simpa [flipDirs_apply] using firstBlockLen_true_of_mem (flipDirs dirs) ht1 (hb2_eq ▸ ht2) htk
  let f₁D : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
    (Copy.induce D S₁).comp f₁
  let f₁Sub := sliceCast (dirs := dirs) (a := 0) (b := i - 2) rfl (by omega)
    (sliceDirs (sliceDirs dirs 0 (i - 1) hi_le) 0 (i - 2) (by omega))
    (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
    (orientedPathSubslice f₁D 0 (i - 2) (Nat.zero_le _) (by omega))
  have hf₁Sub_last : f₁Sub (Fin.last ((i - 2) - 0)) = vim1 :=
    (sliceCast_last _ _ _ _).trans (orientedPathSubslice_last _ _ _ _ _)
  have hf₁Sub_range : Set.range f₁Sub ⊆ S₁ \ {vi} := by
    rw [range_sliceCast]
    rintro _ ⟨t, rfl⟩
    refine ⟨by simp only [f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply]
               exact (f₁ _).2, fun h ↦ ?_⟩
    simp only [f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply,
      Set.mem_singleton_iff] at h
    have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
    simp only [Fin.val_last] at hv'; omega
  -- Case 1: `∃ a ∈ R, D.Adj a vim1`
  by_cases ha_vim1 : ∃ a ∈ R, D.Adj a vim1
  · obtain ⟨a, haR, havim1⟩ := ha_vim1
    have hglue_a : ∀ (right : (orientedPath (k - (i + 1))
        (sliceDirs dirs (i + 1) k le_rfl)).Copy D),
        D.Adj (right 0) vi → vi ∉ Set.range right → a ∉ Set.range right →
        Disjoint (S₁ \ {vi}) (Set.range right) →
        (orientedPath k dirs).ContainsCopy D := by
      intro right hright_vi hvi_not ha_not hdisj_S1
      have ha_not_f₁Sub : a ∉ Set.range f₁Sub := fun h ↦
        hS1_disj_S2 a (hf₁Sub_range h).1 haR.1
      let f₁SubA0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2) (Nat.zero_le _) (by omega)
        f₁Sub a ha_not_f₁Sub
        (by rw [hback, orientedPathDirAdj_false, hf₁Sub_last]; exact havim1)
      let f₁SubA := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
        (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega) _
        (fun t ↦ by simp [sliceDirs_apply]) f₁SubA0
      have hf₁SubA_range : Set.range f₁SubA = insert a (Set.range f₁Sub) :=
        (range_sliceCast _ _ _ _).trans (range_sliceSnoc _ _)
      let viRight := sliceCons (dirs := dirs) (a := i) (b := k) (by omega) le_rfl
        vi right hvi_not
        (by rw [hd_b2 i le_rfl (by omega) (by omega), orientedPathDirAdj_false]; exact hright_vi)
      have hdisj : Disjoint (Set.range f₁SubA) (Set.range viRight) := by
        rw [hf₁SubA_range, range_sliceCons, Set.disjoint_insert_left, Set.disjoint_insert_right,
          Set.mem_insert_iff, not_or]
        refine ⟨⟨fun h ↦ hS1_disj_S2 vi hvi_S1 (h ▸ haR.1), ha_not⟩,
          ⟨fun h ↦ (hf₁Sub_range h).2 rfl,
            Set.disjoint_of_subset_left hf₁Sub_range hdisj_S1⟩⟩
      have hf₁SubA_last : f₁SubA (Fin.last (i - 1)) = a := by
        simpa only [Nat.sub_zero] using
          (sliceCast_last (dirs := dirs) (a := 0) (b := i - 1)
            (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega)
            (fun t ↦ by simp [sliceDirs_apply]) f₁SubA0).trans
            (sliceSnoc_last (Nat.zero_le _) (by omega))
      exact ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k)
        f₁SubA viRight
        (by rw [hd_i1, orientedPathDirAdj_true, hf₁SubA_last, sliceCons_zero]
            exact hR_dom a haR)
        (fun t₁ t₂ h ↦ Set.disjoint_left.mp hdisj ⟨t₁, rfl⟩ ⟨t₂, h.symm⟩)
        (fun t ↦ by simp [sliceDirs_apply])
        (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)⟩
    by_cases hfull : i + b₂ = k
    · have hRa_card : (R \ {a}).ncard = b₂ - 2 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR) (Set.toFinite {a}),
          Set.ncard_singleton, hR_card]; omega
      obtain ⟨Q₀, hQ₀_range⟩ :=
        exists_hamiltonian_directedPath_false hD (S := R \ {a}) (m := b₂ - 3) (by omega)
      let Q := sliceCast (dirs := dirs) (a := i + 1) (b := k - 2)
        (by omega : b₂ - 3 = (k - 2) - (i + 1)) (by omega)
        (directedDirs false (b₂ - 3))
        (fun t ↦ by rw [directedDirs_apply]; exact (hd_b2 (i + 1 +
          t.val) (by omega) (by omega) _).symm)
        Q₀
      have hQ_range : Set.range Q = R \ {a} := (range_sliceCast _ _ _ _).trans hQ₀_range
      have hu₁_not_Q : u₁ ∉ Set.range Q := fun h ↦ by
        rw [hQ_range] at h; exact h.1.2 rfl
      let Qu₁0 := sliceSnoc (dirs := dirs) (a := i + 1) (m := k - 2) (by omega) (by omega)
        Q u₁ hu₁_not_Q
        (by
          rw [hd_b2 (k - 2) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
            sliceCast_last]
          have hm : Q₀ (Fin.last (b₂ - 3)) ∈ R \ {a} := by
            rw [← hQ₀_range]; exact ⟨Fin.last (b₂ - 3), rfl⟩
          exact hu₁_dom _ hm.1)
      let Qu₁ := sliceCast (dirs := dirs) (a := i + 1) (b := k - 1)
        (by omega : (k - 2 + 1) - (i + 1) = (k - 1) - (i + 1)) (by omega) _
        (fun t ↦ by simp [sliceDirs_apply]) Qu₁0
      have hQu₁_range : Set.range Qu₁ = insert u₁ (R \ {a}) := by
        rw [range_sliceCast, range_sliceSnoc, hQ_range]
      have hv_not_Qu₁ : v ∉ Set.range Qu₁ := fun h ↦ by
        rw [hQu₁_range] at h
        rcases Set.mem_insert_iff.mp h with hu₁_eq | hR'
        · exact hv_ne_S2 u₁ hu₁ hu₁_eq.symm
        · exact hv_ne_S2 v hR'.1.1 rfl
      let right0 := sliceSnoc (dirs := dirs) (a := i + 1) (m := k - 1) (by omega) (by omega)
        Qu₁ v hv_not_Qu₁
        (by
          rw [hd_b2 (k - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
            sliceCast_last, sliceSnoc_last]
          exact hu₁)
      let right := sliceCast (dirs := dirs) (a := i + 1) (b := k)
        (by omega : (k - 1 + 1) - (i + 1) = k - (i + 1)) le_rfl _
        (fun t ↦ by simp [sliceDirs_apply]) right0
      have hright_range : Set.range right = insert v (insert u₁ (R \ {a})) := by
        rw [range_sliceCast, range_sliceSnoc, hQu₁_range]
      refine hglue_a right ?_ ?_ ?_ ?_
      · rw [sliceCast_zero, sliceSnoc_zero, sliceCast_zero, sliceSnoc_zero, sliceCast_zero]
        have hQ₀0 : Q₀ 0 ∈ R \ {a} := by rw [← hQ₀_range]; exact ⟨0, rfl⟩
        exact hR_dom (Q₀ 0) hQ₀0.1
      · rw [hright_range]; rintro (h | h | hR')
        · exact hv_ne_S1 vi hvi_S1 h
        · exact hS1_disj_S2 vi hvi_S1 (h ▸ hu₁)
        · exact hS1_disj_S2 vi hvi_S1 hR'.1.1
      · rw [hright_range]; rintro (h | h | hR')
        · exact hv_ne_S2 a haR.1 h
        · exact haR.2 h
        · exact hR'.2 rfl
      · rw [hright_range]
        refine Set.disjoint_insert_right.mpr ⟨fun h ↦ hv_ne_S1 v h.1 rfl,
          Set.disjoint_insert_right.mpr ⟨fun h ↦ hS1_disj_S2 u₁ h.1 hu₁,
            Set.disjoint_left.mpr fun x hx1 hx2 ↦ hS1_disj_S2 x hx1.1 hx2.1.1⟩⟩
    · have hlt : i + b₂ < k := by omega
      have hb2_2 : 2 ≤ b₂ := hb2
      have hd_after : dirs ⟨i + b₂, hlt⟩ = true := by
        simpa [flipDirs_apply, hb2_eq] using (firstBlockLen_spec (flipDirs dirs) i).2 (hb2_eq ▸ hlt)
      have hRa_card : (R \ {a}).ncard = k - i - 2 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR) (Set.toFinite {a}),
          Set.ncard_singleton, hR_card]; omega
      obtain ⟨W, hW_sub, hW_card⟩ :=
        Set.exists_subset_card_eq (by omega : b₂ - 1 ≤ (R \ {a}).ncard)
      have hW_sub_S2 : W ⊆ S₂ := hW_sub.trans (Set.sdiff_subset.trans hR_sub_S2)
      obtain ⟨Q₁₀, hQ₁₀_range⟩ :=
        exists_hamiltonian_directedPath_false hD (S := W) (m := b₂ - 2) (by omega)
      let Q₁ := sliceCast (dirs := dirs) (a := i + 1) (b := i + b₂ - 1)
        (by omega : b₂ - 2 = (i + b₂ - 1) - (i + 1)) (by omega)
        (directedDirs false (b₂ - 2))
        (fun t ↦ by rw [directedDirs_apply]; exact (hd_b2 (i + 1 +
          t.val) (by omega) (by omega) _).symm)
        Q₁₀
      have hQ₁_range : Set.range Q₁ = W := (range_sliceCast _ _ _ _).trans hQ₁₀_range
      let R₂ : Set V := insert u₁ ((R \ {a}) \ W)
      have hu₁_not_diff : u₁ ∉ (R \ {a}) \ W := fun h ↦ h.1.1.2 rfl
      have hR₂_sub_S2 : R₂ ⊆ S₂ := Set.insert_subset hu₁
        (Set.sdiff_subset.trans (Set.sdiff_subset.trans hR_sub_S2))
      have hR₂_card : R₂.ncard = k - (i + b₂) := by
        rw [Set.ncard_insert_of_notMem hu₁_not_diff (Set.toFinite _),
          Set.ncard_sdiff hW_sub (Set.toFinite W), hRa_card, hW_card]; omega
      have : Fintype ↑R₂ := Subtype.fintype _
      have hR₂_fcard : Fintype.card ↑R₂ = k - (i + b₂) := by rw [card_coe_eq_ncard, hR₂_card]
      have hu₁_inDeg0 : (D.induce R₂).inDegree ⟨u₁, Set.mem_insert u₁ _⟩ = 0 := by
        rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxu; rw [induce_adj] at hxu
        rcases Set.mem_insert_iff.mp hx with hxu₁ | hx'
        · subst hxu₁; exact hD.isLoopless.not_adj_self x hxu
        · exact hD.isOriented.not_adj_symm (hu₁_dom x hx'.1.1) hxu
      obtain ⟨Q₂₀⟩ := (rosenfeldIH_iff n).mp ih (D.induce R₂) (by omega) (hD.induce R₂)
        (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl) (by omega)
        (fun h ↦ not_isGrunbaumException_of_inDegree_eq_zero hu₁_inDeg0 h.1)
      let Q₂ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D :=
        (Copy.induce D R₂).comp Q₂₀
      have hQ₂_range : Set.range Q₂ = R₂ := by
        ext x; simp only [Set.mem_range, Q₂, Copy.comp_apply, Copy.induce_apply]
        refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ (Q₂₀ t).2, fun hx ↦ ?_⟩
        have hbij := (Fintype.bijective_iff_injective_and_card Q₂₀).mpr
          ⟨Q₂₀.injective, by rw [Fintype.card_fin, hR₂_fcard]; omega⟩
        obtain ⟨t, ht⟩ := hbij.2 ⟨x, hx⟩
        exact ⟨t, congrArg Subtype.val ht⟩
      have hv_not_Q₂ : v ∉ Set.range Q₂ := fun h ↦ hv_ne_S2 v (hR₂_sub_S2 (hQ₂_range ▸ h)) rfl
      let vQ₂ := sliceCons (dirs := dirs) (a := i + b₂) (b := k) hlt le_rfl
        v Q₂ hv_not_Q₂
        (by
          rw [hd_after, orientedPathDirAdj_true]
          exact hR₂_sub_S2 (hQ₂_range ▸ ⟨0, rfl⟩))
      have hvQ₂_range : Set.range vQ₂ = insert v R₂ := by rw [range_sliceCons, hQ₂_range]
      have hQ₁_disj_vQ₂ : Disjoint (Set.range Q₁) (Set.range vQ₂) := by
        rw [hQ₁_range, hvQ₂_range, Set.disjoint_insert_right]
        refine ⟨fun h ↦ hv_ne_S2 v (hW_sub_S2 h) rfl, Set.disjoint_left.mpr fun x hxW hxR₂ ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hxR₂ with rfl | hx'
        · exact (hW_sub hxW).1.2 rfl
        · exact hx'.2 hxW
      let right : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D :=
        orientedPathJoin (by omega : ((i + b₂ - 1) - (i + 1)) + 1 + (k - (i + b₂)) = k - (i + 1))
          Q₁ vQ₂
          (by
            rw [sliceDirs_apply, show (⟨(i + 1) + ((i + b₂ - 1) - (i + 1)), by omega⟩ : Fin k) =
              ⟨i + b₂ - 1, by omega⟩ from Fin.ext (by dsimp; omega),
              hd_b2 (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
              sliceCast_last, sliceCons_zero]
            exact hW_sub_S2 (hQ₁₀_range ▸ ⟨Fin.last (b₂ - 2), rfl⟩))
          (fun t₁ t₂ h ↦ Set.disjoint_left.mp hQ₁_disj_vQ₂ ⟨t₁, rfl⟩ ⟨t₂, h.symm⟩)
          (fun t ↦ by simp [sliceDirs_apply])
          (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      have hright_range : Set.range right = W ∪ insert v R₂ := by
        rw [range_orientedPathJoin, hQ₁_range, hvQ₂_range]
      refine hglue_a right ?_ ?_ ?_ ?_
      · rw [orientedPathJoin_zero, sliceCast_zero]
        exact hR_dom (Q₁₀ 0) (hW_sub (hQ₁₀_range ▸ ⟨0, rfl⟩)).1
      · rw [hright_range]; rintro (hxW | h | hxR₂)
        · exact hS1_disj_S2 vi hvi_S1 (hW_sub_S2 hxW)
        · exact hv_ne_S1 vi hvi_S1 h
        · exact hS1_disj_S2 vi hvi_S1 (hR₂_sub_S2 hxR₂)
      · rw [hright_range]; rintro (hxW | h | hxR₂)
        · exact (hW_sub hxW).2 rfl
        · exact hv_ne_S2 a haR.1 h
        · rcases Set.mem_insert_iff.mp hxR₂ with h' | hx'
          · exact haR.2 h'
          · exact hx'.1.2 rfl
      · rw [hright_range]
        refine Set.disjoint_union_right.mpr
          ⟨Set.disjoint_left.mpr fun x hx1 hxW ↦ hS1_disj_S2 x hx1.1 (hW_sub_S2 hxW),
           Set.disjoint_insert_right.mpr ⟨fun h ↦ hv_ne_S1 v h.1 rfl,
             Set.disjoint_left.mpr fun x hx1 hxR₂ ↦ hS1_disj_S2 x hx1.1 (hR₂_sub_S2 hxR₂)⟩⟩
  -- Case 2: `∀ y ∈ R, D.Adj vim1 y`
  push Not at ha_vim1
  have hvim1_R : ∀ y ∈ R, D.Adj vim1 y := fun y hy ↦
    (hD.adj_or_adj (fun h : vim1 = y ↦
      hS1_disj_S2 vim1 hvim1_S1 (h ▸ hy.1))).resolve_right (ha_vim1 y hy)
  have hvim1_in : D.Adj u₁ vim1 ∧ ∀ x ∈ S₁ \ {vim1}, D.Adj x vim1 := by
    have hsub : D.inNeighborSet vim1 ⊆ insert u₁ (S₁ \ {vim1}) := by
      intro x hx
      by_cases hxu : x = u₁
      · rw [hxu]; exact Set.mem_insert u₁ _
      · refine Set.mem_insert_of_mem u₁ ⟨?_, fun h ↦ hD.isLoopless.not_adj_self vim1 (h ▸ hx)⟩
        have hxv : x ≠ v := fun h ↦ hD.isOriented.not_adj_symm hvim1_S1 (h ▸ hx)
        rcases hD.adj_or_adj hxv with h | h
        · exact h
        · exact (ha_vim1 x ⟨h, hxu⟩ hx).elim
    have hu₁_not : u₁ ∉ S₁ \ {vim1} := fun h ↦ hS1_disj_S2 u₁ h.1 hu₁
    have hcard_rhs : (insert u₁ (S₁ \ {vim1})).ncard = i := by
      rw [Set.ncard_insert_of_notMem hu₁_not (Set.toFinite _),
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hvim1_S1) (Set.toFinite {vim1}),
        Set.ncard_singleton, hS1_card]; omega
    have hin_le : i ≤ (D.inNeighborSet vim1).ncard := by
      rw [← inDegree_eq_ncard]; exact hmin ▸ D.minInDegree_le vim1
    have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    exact ⟨(Set.ext_iff.mp heq u₁).mpr (Set.mem_insert u₁ _),
      fun x hx ↦ (Set.ext_iff.mp heq x).mpr (Set.mem_insert_of_mem u₁ hx)⟩
  have hu₁_in_S1 : ∀ x ∈ S₁ \ {vim1}, D.Adj x u₁ := by
    have hsub : insert vim1 R ⊆ D.outNeighborSet u₁ := by
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyR
      · exact hvim1_in.1
      · exact hu₁_dom y hyR
    have hvim1_not_R : vim1 ∉ R := fun h ↦ hS1_disj_S2 vim1 hvim1_S1 h.1
    have hcard_lhs : (insert vim1 R).ncard = k - i := by
      rw [Set.ncard_insert_of_notMem hvim1_not_R (Set.toFinite R), hR_card]; omega
    have hout_le : (D.outNeighborSet u₁).ncard ≤ k - i := by
      rw [← outDegree_eq_ncard]
      have h1 : i ≤ D.inDegree u₁ := hmin ▸ D.minInDegree_le u₁
      have h2 : D.outDegree u₁ + D.inDegree u₁ = k := by
        have := hD.outDegree_add_inDegree u₁; omega
      omega
    have heq := (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm
    intro x hx
    have hne : x ≠ u₁ := fun h ↦ hS1_disj_S2 x hx.1 (h ▸ hu₁)
    refine (hD.adj_or_adj hne).resolve_right fun hux ↦ ?_
    have hm : x ∈ insert vim1 R := (Set.ext_iff.mp heq x).mp hux
    rcases Set.mem_insert_iff.mp hm with h1 | hxR
    · exact hx.2 h1
    · exact hS1_disj_S2 x hx.1 hxR.1
  have hv_not_R : v ∉ R := fun h ↦ hv_ne_S2 v h.1 rfl
  obtain ⟨g₀, hg₀_ne⟩ := exists_copy_insert_source_avoiding_of_zero_false ih hD
    hv_not_R (fun _ hy ↦ hy.1) hR_ge2 (by omega)
    (m := k - (i + 1)) (d := sliceDirs dirs (i + 1) k le_rfl) (by omega)
    (by
      rw [sliceDirs_apply, show (⟨(i + 1) + 0, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ from rfl]
      exact hd_b2 (i + 1) (by omega) (by omega) (by omega))
  let g : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D :=
    (Copy.induce D (insert v R)).comp g₀
  have hg_range : Set.range g ⊆ insert v R := by rintro _ ⟨t, rfl⟩; exact (g₀ t).2
  have hg0_R : g 0 ∈ R := by
    rcases Set.mem_insert_iff.mp (g₀ 0).2 with h | h
    · exact (hg₀_ne h).elim
    · exact h
  -- Subcase 2a: `3 ≤ i`
  by_cases hi3 : 3 ≤ i
  · have hd_i3 : dirs ⟨i - 3, by omega⟩ = true := by
      let vim2 : V := (f₁ ⟨i - 3, by omega⟩).1
      have hvim2_S1 : vim2 ∈ S₁ := (f₁ ⟨i - 3, by omega⟩).2
      have hvim2_ne : vim2 ≠ vim1 := fun h ↦ by
        have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
        simp at hv'; omega
      have hadj : D.Adj vim2 vim1 := hvim1_in.2 vim2 ⟨hvim2_S1, hvim2_ne⟩
      have hstep := orientedPath_step f₁ ⟨i - 3, by omega⟩
      rw [sliceDirs_apply] at hstep
      have heq : (⟨0 + (⟨i - 3, by omega⟩ : Fin (i - 1)).val, by omega⟩ : Fin k) =
          ⟨i - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hstep
      cases hd : dirs ⟨i - 3, by omega⟩
      · rw [hd, orientedPathDirAdj_false, induce_adj] at hstep
        have hc : (⟨i - 3, by omega⟩ : Fin (i - 1)).castSucc = ⟨i - 3, by omega⟩ := rfl
        have hs : (⟨i - 3, by omega⟩ : Fin (i - 1)).succ = ⟨i - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hc, hs] at hstep
        exact (hD.isOriented.not_adj_symm hadj hstep).elim
      · rfl
    have hsolve_in_S1 : ∀ (vi' : V), vi' ∈ S₁ → vi' ≠ vim1 →
        (∀ y ∈ R, D.Adj y vi') → (∃ w ∈ S₁ \ {vim1, vi'}, D.Adj w vi') →
        (orientedPath k dirs).ContainsCopy D := by
      intro vi' hvi'_S1 hvi'_ne hR_vi' ⟨w, hw_mem, hw_vi'⟩
      have hw_S1 : w ∈ S₁ := hw_mem.1
      have hw_ne_vim1 : w ≠ vim1 := fun h ↦ hw_mem.2 (.inl h)
      have hw_ne_vi' : w ≠ vi' := fun h ↦ hw_mem.2 (.inr h)
      let S_rem : Set V := S₁ \ {vim1, vi', w}
      let W₁ : Set V := insert u₁ S_rem
      have hu₁_not_rem : u₁ ∉ S_rem := fun h ↦ hS1_disj_S2 u₁ h.1 hu₁
      have hsub3 : ({vim1, vi', w} : Set V) ⊆ S₁ := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl; exacts [hvim1_S1, hvi'_S1, hw_S1]
      have hc3 : ({vim1, vi', w} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hvi'_ne.symm, hw_ne_vim1.symm]) (Set.toFinite _),
          Set.ncard_pair hw_ne_vi'.symm]
      have hW₁_card : W₁.ncard = i - 2 := by
        rw [Set.ncard_insert_of_notMem hu₁_not_rem (Set.toFinite S_rem),
          Set.ncard_sdiff hsub3 (Set.toFinite _), hc3, hS1_card]; omega
      have : Fintype ↑W₁ := Subtype.fintype _
      have hW₁_fcard : Fintype.card ↑W₁ = i - 2 := by rw [card_coe_eq_ncard, hW₁_card]
      have hu₁_out0 : (D.induce W₁).outDegree ⟨u₁, Set.mem_insert u₁ _⟩ = 0 := by
        rw [outDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hux; rw [induce_adj] at hux
        rcases Set.mem_insert_iff.mp hx with hxu₁ | hx_rem
        · subst hxu₁; exact hD.isLoopless.not_adj_self x hux
        · exact hD.isOriented.not_adj_symm (hu₁_in_S1 x ⟨hx_rem.1, fun h ↦ hx_rem.2 (.inl h)⟩) hux
      obtain ⟨Q₀⟩ := (rosenfeldIH_iff n).mp ih (D.induce W₁) (by omega) (hD.induce W₁)
        (i - 3) (sliceDirs dirs 0 (i - 3) (by omega)) (by omega)
        (fun h ↦ not_isGrunbaumException_of_outDegree_eq_zero hu₁_out0 h.1)
      let Q := sliceCast (dirs := dirs) (a := 0) (b := i - 3) (Nat.sub_zero (i - 3)).symm
        (by omega) (sliceDirs dirs 0 (i - 3) (by omega)) (fun t ↦ by simp [sliceDirs_apply])
        ((Copy.induce D W₁).comp Q₀)
      have hQ_range : Set.range Q ⊆ W₁ := by
        rw [range_sliceCast]; rintro _ ⟨t, rfl⟩; exact (Q₀ t).2
      have hvim1_not_Q : vim1 ∉ Set.range Q := fun h ↦ by
        rcases Set.mem_insert_iff.mp (hQ_range h) with h1 | h2
        · exact hS1_disj_S2 vim1 hvim1_S1 (h1 ▸ hu₁)
        · exact h2.2 (.inl rfl)
      let Qvim1 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 3) (Nat.zero_le _) (by omega)
        Q vim1 hvim1_not_Q
        (by
          rw [hd_i3, orientedPathDirAdj_true]
          have hm : Q (Fin.last ((i - 3) - 0)) ∈ W₁ := hQ_range ⟨_, rfl⟩
          rcases Set.mem_insert_iff.mp hm with h1 | h2
          · rw [h1]; exact hvim1_in.1
          · exact hvim1_in.2 _ ⟨h2.1, fun h ↦ h2.2 (.inl h)⟩)
      have hQvim1_range : Set.range Qvim1 ⊆ insert vim1 W₁ := by
        rw [range_sliceSnoc]; exact Set.insert_subset_insert hQ_range
      let Qvim1C := sliceCast (dirs := dirs) (a := 0) (b := i - 2)
        (by omega : (i - 3 + 1) - 0 = (i - 2) - 0) (by omega) _
        (fun t ↦ by simp [sliceDirs_apply]) Qvim1
      have hw_not_Qvim1 : w ∉ Set.range Qvim1C := fun h ↦ by
        rw [range_sliceCast] at h
        rcases Set.mem_insert_iff.mp (hQvim1_range h) with h1 | h2
        · exact hw_ne_vim1 h1
        · rcases Set.mem_insert_iff.mp h2 with h2' | h2'
          · exact hS1_disj_S2 w hw_S1 (h2' ▸ hu₁)
          · exact h2'.2 (.inr (.inr rfl))
      let Qvim1W0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2) (Nat.zero_le _) (by omega)
        Qvim1C w hw_not_Qvim1
        (by
          rw [hback, orientedPathDirAdj_false, sliceCast_last, sliceSnoc_last]
          exact hvim1_in.2 w ⟨hw_S1, hw_ne_vim1⟩)
      let Qvim1W := sliceCast (dirs := dirs) (a := 0) (b := i - 1)
        (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega) _
        (fun t ↦ by simp [sliceDirs_apply]) Qvim1W0
      have hQvim1W_range : Set.range Qvim1W ⊆ insert w (insert vim1 W₁) := by
        rw [range_sliceCast, range_sliceSnoc, range_sliceCast]
        exact Set.insert_subset_insert hQvim1_range
      have hvi'_not_g : vi' ∉ Set.range g := fun h ↦ by
        rcases Set.mem_insert_iff.mp (hg_range h) with h1 | hR
        · exact hv_ne_S1 vi' hvi'_S1 h1
        · exact hS1_disj_S2 vi' hvi'_S1 hR.1
      let vi'G := sliceCons (dirs := dirs) (a := i) (b := k) (by omega) le_rfl
        vi' g hvi'_not_g
        (by
          rw [hd_b2 i le_rfl (by omega) (by omega), orientedPathDirAdj_false]
          exact hR_vi' (g 0) hg0_R)
      have hdisj : Disjoint (Set.range Qvim1W) (Set.range vi'G) := by
        rw [range_sliceCons]
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        have hx1' : x = u₁ ∨ x ∈ S₁ := by
          rcases Set.mem_insert_iff.mp (hQvim1W_range hx1) with rfl | h1'
          · exact .inr hw_S1
          · rcases Set.mem_insert_iff.mp h1' with rfl | h2'
            · exact .inr hvim1_S1
            · rcases Set.mem_insert_iff.mp h2' with rfl | h3'
              · exact .inl rfl
              · exact .inr h3'.1
        rcases Set.mem_insert_iff.mp hx2 with h2 | hg'
        · rcases Set.mem_insert_iff.mp (hQvim1W_range hx1) with h1' | h1'
          · exact hw_ne_vi' (h1'.symm.trans h2)
          · rcases Set.mem_insert_iff.mp h1' with h2' | h2'
            · exact hvi'_ne (h2.symm.trans h2')
            · rcases Set.mem_insert_iff.mp h2' with h3' | h3'
              · exact hS1_disj_S2 vi' hvi'_S1 (h2 ▸ h3' ▸ hu₁)
              · exact h3'.2 (.inr (.inl h2))
        · rcases Set.mem_insert_iff.mp (hg_range hg') with h2 | hR
          · rcases hx1' with hx_u1 | hxS1
            · exact hv_ne_S2 u₁ hu₁ (hx_u1.symm.trans h2)
            · exact hv_ne_S1 x hxS1 h2
          · rcases hx1' with hx_u1 | hxS1
            · exact hR.2 hx_u1
            · exact hS1_disj_S2 x hxS1 hR.1
      have hQvim1W_last : Qvim1W (Fin.last (i - 1)) = w := by
        simpa only [Nat.sub_zero] using
          (sliceCast_last (dirs := dirs) (a := 0) (b := i - 1)
            (by omega : (i - 2 + 1) - 0 = (i - 1) - 0) (by omega)
            (fun t ↦ by simp [sliceDirs_apply]) Qvim1W0).trans
            (sliceSnoc_last (Nat.zero_le _) (by omega))
      exact ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k)
        Qvim1W vi'G
        (by rw [hd_i1, orientedPathDirAdj_true, hQvim1W_last, sliceCons_zero]
            exact hw_vi')
        (fun t₁ t₂ h ↦ Set.disjoint_left.mp hdisj ⟨t₁, rfl⟩ ⟨t₂, h.symm⟩)
        (fun t ↦ by simp [sliceDirs_apply])
        (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)⟩
    by_cases hw_ex : ∃ w ∈ S₁ \ {vim1, vi}, D.Adj w vi
    · exact hsolve_in_S1 vi hvi_S1 hvim1_ne_vi.symm hR_dom hw_ex
    · push Not at hw_ex
      let v₁ : V := (f₁ 0).1
      have hv₁_S1 : v₁ ∈ S₁ := (f₁ 0).2
      have hv₁_ne_vim1 : v₁ ≠ vim1 := fun h ↦ by
        have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
        simp only [Fin.val_zero] at hv'; omega
      have hv₁_ne_vi : v₁ ≠ vi := fun h ↦ by
        have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
        simp only [Fin.val_zero, Fin.val_last] at hv'; omega
      let S_sub : Set V := S₁ \ {v₁, vim1}
      have hsub2 : ({v₁, vim1} : Set V) ⊆ S₁ := fun x hx ↦ by
        rcases hx with rfl | rfl; exacts [hv₁_S1, hvim1_S1]
      have hS_sub_card : S_sub.ncard = i - 2 := by
        rw [Set.ncard_sdiff hsub2 (Set.toFinite _), Set.ncard_pair hv₁_ne_vim1, hS1_card]
      have : Fintype ↑S_sub := Subtype.fintype _
      have hS_sub_fcard : Fintype.card ↑S_sub = i - 2 := by rw [card_coe_eq_ncard, hS_sub_card]
      have hvi_mem_sub : vi ∈ S_sub := ⟨hvi_S1, fun h ↦ by
        rcases h with h | h
        · exact hv₁_ne_vi h.symm
        · exact hvim1_ne_vi h.symm⟩
      have hvi_in0 : (D.induce S_sub).inDegree ⟨vi, hvi_mem_sub⟩ = 0 := by
        rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxvi; rw [induce_adj] at hxvi
        by_cases hx_vi : x = vi
        · exact hD.isLoopless.not_adj_self vi (hx_vi ▸ hxvi)
        · exact hw_ex x ⟨hx.1, fun h ↦ by
            rcases h with rfl | rfl
            · exact hx.2 (.inr rfl)
            · exact hx_vi rfl⟩ hxvi
      obtain ⟨Q₁₀⟩ := (rosenfeldIH_iff n).mp ih (D.induce S_sub) (by omega) (hD.induce S_sub)
        (i - 3) (sliceDirs dirs 0 (i - 3) (by omega)) (by omega)
        (fun h ↦ not_isGrunbaumException_of_inDegree_eq_zero hvi_in0 h.1)
      let Q₁ := sliceCast (dirs := dirs) (a := 0) (b := i - 3) (Nat.sub_zero (i - 3)).symm
        (by omega) (sliceDirs dirs 0 (i - 3) (by omega)) (fun t ↦ by simp [sliceDirs_apply])
        ((Copy.induce D S_sub).comp Q₁₀)
      have hQ₁_range : Set.range Q₁ ⊆ S_sub := by
        rw [range_sliceCast]; rintro _ ⟨t, rfl⟩; exact (Q₁₀ t).2
      have hvim1_not_Q₁ : vim1 ∉ Set.range Q₁ := fun h ↦ (hQ₁_range h).2 (.inr rfl)
      let Q₁vim1 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 3) (Nat.zero_le _) (by omega)
        Q₁ vim1 hvim1_not_Q₁
        (by
          rw [hd_i3, orientedPathDirAdj_true]
          have hm : Q₁ (Fin.last ((i - 3) - 0)) ∈ S_sub := hQ₁_range ⟨_, rfl⟩
          exact hvim1_in.2 _ ⟨hm.1, fun h ↦ hm.2 (.inr h)⟩)
      let Q₁vim1C := sliceCast (dirs := dirs) (a := 0) (b := i - 2)
        (by omega : (i - 3 + 1) - 0 = (i - 2) - 0) (by omega) _
        (fun t ↦ by simp [sliceDirs_apply]) Q₁vim1
      have hv₁_not_Q₁vim1 : v₁ ∉ Set.range Q₁vim1C := fun h ↦ by
        rw [range_sliceCast, range_sliceSnoc] at h
        rcases Set.mem_insert_iff.mp h with h1 | h2
        · exact hv₁_ne_vim1 h1
        · exact (hQ₁_range h2).2 (.inl rfl)
      let f₁'D := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2) (Nat.zero_le _) (by omega)
        Q₁vim1C v₁ hv₁_not_Q₁vim1
        (by
          rw [hback, orientedPathDirAdj_false, sliceCast_last, sliceSnoc_last]
          exact hvim1_in.2 v₁ ⟨hv₁_S1, hv₁_ne_vim1⟩)
      have hf₁'D_range : Set.range f₁'D ⊆ S₁ := by
        rw [range_sliceSnoc, range_sliceCast, range_sliceSnoc]
        rintro x (rfl | rfl | hx)
        · exact hv₁_S1
        · exact hvim1_S1
        · exact (hQ₁_range hx).1
      let f₁' : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy (D.induce S₁) :=
        orientedPathCast (by omega : (i - 2 + 1) - 0 = i - 1)
          (fun t ↦ by simp [sliceDirs_apply])
          (copyInduceSubset f₁'D S₁ hf₁'D_range)
      have hf₁'_last : (f₁' (Fin.last (i - 1))).1 = v₁ := by
        simp only [f₁', orientedPathCast_last, copyInduceSubset_apply]
        exact sliceSnoc_last _ _
      by_cases hv₁_out : ∃ w₂ ∈ R, D.Adj v₁ w₂
      · obtain ⟨w₂, hw₂R, hv₁w₂⟩ := hv₁_out
        exact hfallback f₁' ⟨w₂, hw₂R, hf₁'_last ▸ hv₁w₂⟩
      · push Not at hv₁_out
        have hR_v₁ : ∀ y ∈ R, D.Adj y v₁ := fun y hy ↦
          (hD.adj_or_adj fun h : v₁ = y ↦
            hS1_disj_S2 v₁ hv₁_S1 (h ▸ hy.1)).resolve_left (hv₁_out y hy)
        have hvi_v₁ : D.Adj vi v₁ :=
          (hD.adj_or_adj hv₁_ne_vi).resolve_left fun h ↦
            hw_ex v₁ ⟨hv₁_S1, fun h' ↦ by
              rcases h' with h' | h'
              · exact hv₁_ne_vim1 h'
              · exact hv₁_ne_vi h'⟩ h
        exact hsolve_in_S1 v₁ hv₁_S1 hv₁_ne_vim1 hR_v₁ ⟨vi, ⟨hvi_S1, fun h ↦ by
          rcases h with h | h
          · exact hvim1_ne_vi h.symm
          · exact hv₁_ne_vi h.symm⟩, hvi_v₁⟩
  -- Subcase 2b: `i = 2`
  have hi_eq2 : i = 2 := by omega
  subst hi_eq2
  by_cases hg₂_ex : ∃ a ∈ R,
      ∃ g₂ : (orientedPath (k - 4) (sliceDirs dirs 4 k (by omega))).Copy (D.induce (S₂ \ {a})),
        (g₂ 0).1 ≠ u₁
  · obtain ⟨a, haR, g₂, hg₂_ne⟩ := hg₂_ex
    let g₂D : (orientedPath (k - 4) (sliceDirs dirs 4 k (by omega))).Copy D :=
      (Copy.induce D (S₂ \ {a})).comp g₂
    have hg₂_range : Set.range g₂D ⊆ S₂ \ {a} := by rintro _ ⟨t, rfl⟩; exact (g₂ t).2
    have hvi_not_g₂ : vi ∉ Set.range g₂D := fun h ↦ hS1_disj_S2 vi hvi_S1 (hg₂_range h).1
    have hg₂0_R : g₂D 0 ∈ R := ⟨(g₂ 0).2.1, fun h ↦ hg₂_ne h⟩
    let viG₂ := sliceCons (dirs := dirs) (a := 3) (b := k) (by omega) le_rfl
      vi g₂D hvi_not_g₂
      (by rw [hd_b2 3 (by omega) (by omega) (by omega), orientedPathDirAdj_false]
          exact hR_dom (g₂D 0) hg₂0_R)
    have hviG₂_range : Set.range viG₂ = insert vi (Set.range g₂D) := range_sliceCons _ _
    have hv_not_viG₂ : v ∉ Set.range viG₂ := by
      rw [hviG₂_range]; rintro (h | h)
      · exact hv_ne_S1 vi hvi_S1 h.symm
      · exact hv_ne_S2 v (hg₂_range h).1 rfl
    let vViG₂ := sliceCons (dirs := dirs) (a := 2) (b := k) (by omega) le_rfl
      v viG₂ hv_not_viG₂
      (by rw [hd_b2 2 le_rfl (by omega) (by omega), orientedPathDirAdj_false, sliceCons_zero]
          exact hvi_S1)
    have hvViG₂_range : Set.range vViG₂ = insert v (insert vi (Set.range g₂D)) := by
      rw [range_sliceCons, hviG₂_range]
    have hvim1_not_vViG₂ : vim1 ∉ Set.range vViG₂ := by
      rw [hvViG₂_range]; rintro (h | h | h)
      · exact hv_ne_S1 vim1 hvim1_S1 h
      · exact hvim1_ne_vi h
      · exact hS1_disj_S2 vim1 hvim1_S1 (hg₂_range h).1
    let vim1VViG₂ := sliceCons (dirs := dirs) (a := 1) (b := k) (by omega) le_rfl
      vim1 vViG₂ hvim1_not_vViG₂
      (by rw [hd_i1, orientedPathDirAdj_true, sliceCons_zero]; exact hvim1_S1)
    have hvim1VViG₂_range :
        Set.range vim1VViG₂ = insert vim1 (insert v (insert vi (Set.range g₂D))) := by
      rw [range_sliceCons, hvViG₂_range]
    have ha_not_tail : a ∉ Set.range vim1VViG₂ := by
      rw [hvim1VViG₂_range]; rintro (h | h | h | h)
      · exact hS1_disj_S2 vim1 hvim1_S1 (h ▸ haR.1)
      · exact hv_ne_S2 a haR.1 h
      · exact hS1_disj_S2 vi hvi_S1 (h ▸ haR.1)
      · exact (hg₂_range h).2 rfl
    exact containsCopy_of_sliceZero (sliceCons (by omega : 0 + 1 ≤ k) le_rfl
      a vim1VViG₂ ha_not_tail
      (by
        rw [show (⟨0, by omega⟩ : Fin k) = ⟨2 - 2, by omega⟩ from rfl,
          hback, orientedPathDirAdj_false, sliceCons_zero]
        exact hvim1_R a haR))
  -- Branch 2: `sliceDirs dirs 4 k _ = directedDirs true (k - 4)` and `6 ≤ k`
  push Not at hg₂_ex
  have hd₄ : sliceDirs dirs 4 k (by omega) = directedDirs true (k - 4) := by
    by_contra hne
    by_cases hk5 : k = 5
    · subst hk5
      have hf4 : dirs ⟨4, by omega⟩ = false := by
        by_contra ht4
        apply hne; funext t; rw [directedDirs_apply]
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [ht0, sliceDirs_apply]; exact Bool.eq_true_of_not_eq_false ht4
      obtain ⟨a, haR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have hRa1 : (R \ {a}).ncard = 1 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR) (Set.toFinite {a}),
          Set.ncard_singleton, hR_card]
      obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hRa1
      have hbR : b ∈ R \ {a} := by rw [hb_eq]; simp
      have hbu₁ : b ≠ u₁ := fun h ↦ hbR.1.2 h
      let vb : ↑(S₂ \ {a}) := ⟨b, hbR.1.1, hbR.2⟩
      let vu : ↑(S₂ \ {a}) := ⟨u₁, hu₁, fun h ↦ haR.2 h.symm⟩
      obtain ⟨f, hf0⟩ := copy_one_of_adj (D := D.induce (S₂ \ {a}))
        (d := sliceDirs dirs 4 5 (by omega)) (x := vb) (y := vu)
        (fun h ↦ hbu₁ (congrArg Subtype.val h))
        (by
          rw [sliceDirs_apply, show (⟨4 + (0 : Fin (5 - 4)).val, by omega⟩ : Fin 5) =
            ⟨4, by omega⟩ from rfl, hf4, orientedPathDirAdj_false, induce_adj]
          exact hu₁_dom b hbR.1)
      exact hbu₁ ((congrArg Subtype.val hf0).symm.trans (hg₂_ex a haR f))
    · by_cases hk6 : k = 6
      · subst hk6
        obtain ⟨a, haR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        have hRa2 : (R \ {a}).ncard = 2 := by
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR) (Set.toFinite {a}),
            Set.ncard_singleton, hR_card]
        obtain ⟨b, c, hbRa, hcRa, hbc, hadj_bc, -⟩ := exists_pair_adj_of_ncard_eq_two hD hRa2
        have hbu₁ : b ≠ u₁ := hbRa.1.2
        have hcu₁ : c ≠ u₁ := hcRa.1.2
        let vb : ↑(S₂ \ {a}) := ⟨b, hbRa.1.1, hbRa.2⟩
        let vc : ↑(S₂ \ {a}) := ⟨c, hcRa.1.1, hcRa.2⟩
        let vu : ↑(S₂ \ {a}) := ⟨u₁, hu₁, fun h ↦ haR.2 h.symm⟩
        have hvbc : vb ≠ vc := fun h ↦ hbc (congrArg Subtype.val h)
        have hvbu : vb ≠ vu := fun h ↦ hbu₁ (congrArg Subtype.val h)
        have hvcu : vc ≠ vu := fun h ↦ hcu₁ (congrArg Subtype.val h)
        have hidx4 : (⟨4 + (0 : Fin (6 - 4)).val, by omega⟩ : Fin 6) = ⟨4, by omega⟩ := rfl
        have hidx5 : (⟨4 + (1 : Fin (6 - 4)).val, by omega⟩ : Fin 6) = ⟨5, by omega⟩ := rfl
        cases hd4 : dirs ⟨4, by omega⟩ <;> cases hd5 : dirs ⟨5, by omega⟩
        · obtain ⟨f, hf0⟩ := copy_two_of_adj (D := D.induce (S₂ \ {a}))
            (d := sliceDirs dirs 4 6 (by omega)) hvbc.symm hvcu hvbu
            (by rw [sliceDirs_apply, hidx4, hd4, orientedPathDirAdj_false, induce_adj]
                exact hadj_bc)
            (by rw [sliceDirs_apply, hidx5, hd5, orientedPathDirAdj_false, induce_adj]
                exact hu₁_dom b hbRa.1)
          exact hcu₁ ((congrArg Subtype.val hf0).symm.trans (hg₂_ex a haR f))
        · obtain ⟨f, hf0⟩ := copy_two_of_adj (D := D.induce (S₂ \ {a}))
            (d := sliceDirs dirs 4 6 (by omega)) hvcu hvbc.symm hvbu.symm
            (by rw [sliceDirs_apply, hidx4, hd4, orientedPathDirAdj_false, induce_adj]
                exact hu₁_dom c hcRa.1)
            (by rw [sliceDirs_apply, hidx5, hd5, orientedPathDirAdj_true, induce_adj]
                exact hu₁_dom b hbRa.1)
          exact hcu₁ ((congrArg Subtype.val hf0).symm.trans (hg₂_ex a haR f))
        · obtain ⟨f, hf0⟩ := copy_two_of_adj (D := D.induce (S₂ \ {a}))
            (d := sliceDirs dirs 4 6 (by omega)) hvbc hvbu hvcu
            (by rw [sliceDirs_apply, hidx4, hd4, orientedPathDirAdj_true, induce_adj]
                exact hadj_bc)
            (by rw [sliceDirs_apply, hidx5, hd5, orientedPathDirAdj_false, induce_adj]
                exact hu₁_dom c hcRa.1)
          exact hbu₁ ((congrArg Subtype.val hf0).symm.trans (hg₂_ex a haR f))
        · apply hne; funext t; rw [directedDirs_apply]
          fin_cases t
          · rw [sliceDirs_apply]; exact hd4
          · rw [sliceDirs_apply]; exact hd5
      · have hk7 : 7 ≤ k := by omega
        by_cases hdirF : sliceDirs dirs 4 k (by omega) = directedDirs false (k - 4)
        · obtain ⟨a, haR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
          have hRa_card : (R \ {a}).ncard = k - 4 := by
            rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR) (Set.toFinite {a}),
              Set.ncard_singleton, hR_card]; omega
          obtain ⟨Q, hQr⟩ :=
            exists_hamiltonian_directedPath_false hD (S := R \ {a}) (m := k - 5) (by omega)
          have hu₁_not_Q : u₁ ∉ Set.range Q := fun h ↦ (hQr ▸ h).1.2 rfl
          let d' := sliceDirs dirs 4 k (by omega)
          have hd'_false : ∀ t : Fin (k - 4), d' t = false := fun t ↦ by simp [d', hdirF]
          let d'0 : Fin ((k - 5) + 1) → Bool := fun t ↦ d' (t.cast (by omega))
          let QC : (orientedPath (k - 5) (fun t : Fin (k - 5) ↦ d'0 t.castSucc)).Copy D :=
            orientedPathCast rfl (fun t ↦ by simp only [directedDirs_apply, d'0, hd'_false]) Q
          have hu₁_not_QC : u₁ ∉ Set.range QC := by rw [range_orientedPathCast]; exact hu₁_not_Q
          let Qu₁0 := orientedPathSnoc (dirs := d'0) QC u₁ hu₁_not_QC
            (by
              have hlast : d'0 (Fin.last (k - 5)) = false := hd'_false _
              rw [hlast, orientedPathDirAdj_false, orientedPathCast_last]
              have hQ_last : Q (Fin.last (k - 5)) ∈ R \ {a} := by
                rw [← hQr]; exact ⟨Fin.last (k - 5), rfl⟩
              exact hu₁_dom _ hQ_last.1)
          let Qu₁ : (orientedPath (k - 4) d').Copy D :=
            orientedPathCast (by omega : (k - 5) + 1 = k - 4) (fun _ ↦ rfl) Qu₁0
          have hQu₁_range : Set.range Qu₁ ⊆ S₂ \ {a} := by
            rw [range_orientedPathCast, range_orientedPathSnoc, range_orientedPathCast, hQr]
            rintro x (rfl | hx)
            · exact ⟨hu₁, fun h ↦ haR.2 h.symm⟩
            · exact ⟨hx.1.1, hx.2⟩
          let g₂ : (orientedPath (k - 4) d').Copy (D.induce (S₂ \ {a})) :=
            copyInduceSubset Qu₁ (S₂ \ {a}) hQu₁_range
          have hq0 : Q 0 = u₁ := by
            have h' : Qu₁ 0 = u₁ :=
              (congrArg Subtype.val (copyInduceSubset_apply _ _ _ 0)).symm.trans
                (hg₂_ex a haR g₂)
            rwa [orientedPathCast_zero, orientedPathSnoc_zero, orientedPathCast_zero] at h'
          exact hu₁_not_Q ⟨0, hq0⟩
        · have hndir : ¬ IsDirectedDirs (k - 4) (sliceDirs dirs 4 k (by omega)) := by
            rw [isDirectedDirs_iff_eq_directedDirs]
            rintro (ht | hf) <;> contradiction
          obtain ⟨W, hW_sub, hW_card, ha_not_ex⟩ :=
            exists_subset_erase_not_isGrunbaumException hD (R := R) (t := 1) le_rfl (by omega)
          obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hW_card
          have haR : a ∈ R := Set.singleton_subset_iff.mp hW_sub
          have : Fintype ↑(S₂ \ {a}) := Subtype.fintype _
          have hSa_card : Fintype.card ↑(S₂ \ {a}) = k - 3 := by
            rw [card_coe_eq_ncard,
              Set.ncard_sdiff (Set.singleton_subset_iff.mpr haR.1) (Set.toFinite {a}),
              Set.ncard_singleton, hS2_card]; omega
          have hu₁_in0 :
              (D.induce (S₂ \ {a})).inDegree ⟨u₁, hu₁, fun h ↦ haR.2 h.symm⟩ = 0 := by
            rw [inDegree_eq_zero_iff]; rintro ⟨x, hx⟩ hxu; rw [induce_adj] at hxu
            by_cases hxu1 : x = u₁
            · subst hxu1; exact hD.isLoopless.not_adj_self _ hxu
            · exact hD.isOriented.not_adj_symm (hu₁_dom x ⟨hx.1, hxu1⟩) hxu
          have hnot_cyc : ¬ Nonempty (((D.induce (S₂ \ {a})).induce
              ({⟨u₁, hu₁, fun h ↦ haR.2 h.symm⟩}ᶜ : Set ↑(S₂ \ {a}))).Iso
              cycTournamentFinThree) := by
            rintro ⟨φ⟩
            have : Fintype ↑(R \ {a}) := Subtype.fintype _
            let ψ : ((D.induce (S₂ \ {a})).induce
                ({⟨u₁, hu₁, fun h ↦ haR.2 h.symm⟩}ᶜ : Set ↑(S₂ \ {a}))).Iso
                (D.induce (R \ {a})) :=
              { toEquiv :=
                  { toFun := fun y ↦ ⟨y.1.1, ⟨y.1.2.1, fun h ↦ y.2 (Subtype.ext h)⟩, y.1.2.2⟩
                    invFun := fun y ↦ ⟨⟨y.1, y.2.1.1, y.2.2⟩,
                      fun h ↦ y.2.1.2 (congrArg Subtype.val h)⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl }
            have hcard3 : Fintype.card ↑(R \ {a}) = 3 := by
              rw [Fintype.card_congr (ψ.symm.trans φ).toEquiv, Fintype.card_fin]
            exact ha_not_ex ((isGrunbaumException_iff).mpr (.inl ⟨hcard3, ⟨ψ.symm.trans φ⟩⟩))
          obtain ⟨g₂, hg₂⟩ := simple_lemma_part_one ih (hD.induce (S₂ \ {a})) (by omega)
            (by omega) hu₁_in0 (by omega) hndir
            (fun ⟨_, _, hcyc⟩ ↦ hnot_cyc hcyc)
          exact hg₂ (Subtype.ext (hg₂_ex a haR g₂))
  -- Now `hd₄` holds (`sliceDirs dirs 4 k _ = directedDirs true (k - 4)`)!
  have hd₄_true : ∀ (t : ℕ), 4 ≤ t → t < k → ∀ (htk : t < k), dirs ⟨t, htk⟩ = true := by
    intro t ht1 ht2 htk
    have h := congrFun hd₄ ⟨t - 4, by omega⟩
    simp only [sliceDirs_apply, directedDirs_apply] at h
    rwa [show (⟨4 + (t - 4), by omega⟩ : Fin k) = ⟨t, htk⟩ from Fin.ext (by dsimp; omega)] at h
  have hk6 : 6 ≤ k := by
    by_contra hklt
    have hk5 : k = 5 := by omega
    have hR2 : R.ncard = 2 := by omega
    obtain ⟨a, b, haR, hbR, hab, hadj_ab, -⟩ := exists_pair_adj_of_ncard_eq_two hD hR2
    have hsub4 : {v, u₁, a, vim1} ⊆ D.inNeighborSet b := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hbR.1, hu₁_dom b hbR, hadj_ab, hvim1_R b hbR]
    have h4 : ({v, u₁, a, vim1} : Set V).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (fun h ↦ by
        rcases h with h | h | h
        · exact hv_ne_S2 u₁ hu₁ h.symm
        · exact hv_ne_S2 a haR.1 h.symm
        · exact hv_ne_S1 vim1 hvim1_S1 h.symm) (Set.toFinite _),
        Set.ncard_insert_of_notMem (fun h ↦ by
        rcases h with h | h
        · exact haR.2 h.symm
        · exact hS1_disj_S2 vim1 hvim1_S1 (h ▸ hu₁)) (Set.toFinite _),
        Set.ncard_pair (fun h : a = vim1 ↦ hS1_disj_S2 vim1 hvim1_S1 (h ▸ haR.1))]
    have hin_b : 4 ≤ D.inDegree b := by
      rw [inDegree_eq_ncard, ← h4]; exact Set.ncard_le_ncard hsub4 (Set.toFinite _)
    have : Nonempty V := ⟨v⟩
    have hmax_out : D.maxOutDegree = 3 := by
      have := hD.minInDegree_add_maxOutDegree; omega
    have hle_max := (D.inDegree_le_maxInDegree b).trans hmax
    omega
  -- Finally, `3 ≤ R.ncard` (`k ≥ 6`): `v ← v₁ → b ← a ← u₁ → Q → v₂`
  obtain ⟨P, hP_sub, hP_card⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ R.ncard)
  obtain ⟨a, b, haP, hbP, hab, hadj_ab, -⟩ := exists_pair_adj_of_ncard_eq_two hD hP_card
  have haR : a ∈ R := hP_sub haP
  have hbR : b ∈ R := hP_sub hbP
  let W : Set V := R \ {a, b}
  have hsub_ab : ({a, b} : Set V) ⊆ R := fun x hx ↦ by rcases hx with rfl | rfl; exacts [haR, hbR]
  have hW_card : W.ncard = k - 5 := by
    rw [Set.ncard_sdiff hsub_ab (Set.toFinite _), Set.ncard_pair hab, hR_card]; omega
  obtain ⟨Q₀, hQ₀_range⟩ :=
    exists_hamiltonian_directedPath_true hD (S := W) (m := k - 6) (by omega)
  let Q := sliceCast (dirs := dirs) (a := 5) (b := k - 1)
    (by omega : k - 6 = (k - 1) - 5) (by omega)
    (directedDirs true (k - 6))
    (fun t ↦ by rw [directedDirs_apply]; exact (hd₄_true (5 + t.val) (by omega) (by omega) _).symm)
    Q₀
  have hQ_range : Set.range Q = W := (range_sliceCast _ _ _ _).trans hQ₀_range
  have hvi_not_Q : vi ∉ Set.range Q := fun h ↦ by
    rw [hQ_range] at h; exact hS1_disj_S2 vi hvi_S1 h.1.1
  let qVi0 := sliceSnoc (dirs := dirs) (a := 5) (m := k - 1) (by omega) (by omega)
    Q vi hvi_not_Q
    (by
      rw [hd₄_true (k - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_true,
        sliceCast_last]
      have hQ₀_last : Q₀ (Fin.last (k - 6)) ∈ W := hQ₀_range ▸ ⟨Fin.last (k - 6), rfl⟩
      exact hR_dom _ hQ₀_last.1)
  let qVi := sliceCast (dirs := dirs) (a := 5) (b := k)
    (by omega : (k - 1 + 1) - 5 = k - 5) le_rfl _
    (fun t ↦ by simp [sliceDirs_apply]) qVi0
  have hqVi_range : Set.range qVi = insert vi W := by
    rw [range_sliceCast, range_sliceSnoc, hQ_range]
  have hu₁_not_qVi : u₁ ∉ Set.range qVi := by
    rw [hqVi_range]; rintro (h | hW)
    · exact hS1_disj_S2 vi hvi_S1 (h ▸ hu₁)
    · exact hW.1.2 rfl
  let u₁QVi := sliceCons (dirs := dirs) (a := 4) (b := k) (by omega) le_rfl
    u₁ qVi hu₁_not_qVi
    (by
      rw [hd₄_true 4 le_rfl (by omega) (by omega), orientedPathDirAdj_true, sliceCast_zero,
        sliceSnoc_zero, sliceCast_zero]
      have hQ₀_0 : Q₀ 0 ∈ W := hQ₀_range ▸ ⟨0, rfl⟩
      exact hu₁_dom _ hQ₀_0.1)
  have hu₁QVi_range : Set.range u₁QVi = insert u₁ (insert vi W) := by
    rw [range_sliceCons, hqVi_range]
  have ha_not_u₁QVi : a ∉ Set.range u₁QVi := by
    rw [hu₁QVi_range]; rintro (h | h | hW)
    · exact haR.2 h
    · exact hS1_disj_S2 vi hvi_S1 (h ▸ haR.1)
    · exact hW.2 (.inl rfl)
  let aU₁QVi := sliceCons (dirs := dirs) (a := 3) (b := k) (by omega) le_rfl
    a u₁QVi ha_not_u₁QVi
    (by rw [hd_b2 3 (by omega) (by omega) (by omega), orientedPathDirAdj_false, sliceCons_zero]
        exact hu₁_dom a haR)
  have haU₁QVi_range : Set.range aU₁QVi = insert a (insert u₁ (insert vi W)) := by
    rw [range_sliceCons, hu₁QVi_range]
  have hb_not_aU₁QVi : b ∉ Set.range aU₁QVi := by
    rw [haU₁QVi_range]; rintro (h | h | h | hW)
    · exact hab h.symm
    · exact hbR.2 h
    · exact hS1_disj_S2 vi hvi_S1 (h ▸ hbR.1)
    · exact hW.2 (.inr rfl)
  let bAU₁QVi := sliceCons (dirs := dirs) (a := 2) (b := k) (by omega) le_rfl
    b aU₁QVi hb_not_aU₁QVi
    (by rw [hd_b2 2 le_rfl (by omega) (by omega), orientedPathDirAdj_false, sliceCons_zero]
        exact hadj_ab)
  have hbAU₁QVi_range : Set.range bAU₁QVi = insert b (insert a (insert u₁ (insert vi W))) := by
    rw [range_sliceCons, haU₁QVi_range]
  have hvim1_not_bAU₁QVi : vim1 ∉ Set.range bAU₁QVi := by
    rw [hbAU₁QVi_range]; rintro (h | h | h | h | hW)
    · exact hS1_disj_S2 vim1 hvim1_S1 (h ▸ hbR.1)
    · exact hS1_disj_S2 vim1 hvim1_S1 (h ▸ haR.1)
    · exact hS1_disj_S2 vim1 hvim1_S1 (h ▸ hu₁)
    · exact hvim1_ne_vi h
    · exact hS1_disj_S2 vim1 hvim1_S1 hW.1.1
  let vim1BAU₁QVi := sliceCons (dirs := dirs) (a := 1) (b := k) (by omega) le_rfl
    vim1 bAU₁QVi hvim1_not_bAU₁QVi
    (by rw [hd_i1, orientedPathDirAdj_true, sliceCons_zero]; exact hvim1_R b hbR)
  have hvim1BAU₁QVi_range :
      Set.range vim1BAU₁QVi = insert vim1 (insert b (insert a (insert u₁ (insert vi W)))) := by
    rw [range_sliceCons, hbAU₁QVi_range]
  have hv_not_tail : v ∉ Set.range vim1BAU₁QVi := by
    rw [hvim1BAU₁QVi_range]; rintro (h | h | h | h | h | hW)
    · exact hv_ne_S1 vim1 hvim1_S1 h.symm
    · exact hv_ne_S2 b hbR.1 h.symm
    · exact hv_ne_S2 a haR.1 h.symm
    · exact hv_ne_S2 u₁ hu₁ h.symm
    · exact hv_ne_S1 vi hvi_S1 h.symm
    · exact hv_ne_S2 v hW.1.1 rfl
  exact containsCopy_of_sliceZero (sliceCons (by omega : 0 + 1 ≤ k) le_rfl
    v vim1BAU₁QVi hv_not_tail
    (by
      rw [show (⟨0, by omega⟩ : Fin k) = ⟨2 - 2, by omega⟩ from rfl,
        hback, orientedPathDirAdj_false, sliceCons_zero]
      exact hvim1_S1))

end CaseTwoSEqOneBackward

end Papers.arxiv_2011_14394
